#!/usr/bin/env python3
"""
HOMELESS BEATER online room server.

Put this on the internet once (see "PUT THE SERVER ONLINE.txt") and players
anywhere in the world can play together with just a 9-digit room code.

One player hosts a room and gets a code. Friends type the code to join. The
server passes the games' messages between them (a relay), so no player has
to set anything up on their router.

Rooms remember which version of the game opened them, and only the same
version can join: version 1 games play 2 to a room, version 2 games (Red Guy,
Chris and Featarian) play up to 3, and version 3 games (Ms Grease-Monkey too)
play up to 4.

It speaks exactly the same language as the room server built into the game
(Scripts/room_host.gd), which is still used for "Wi-Fi Only" rooms.

Run it on your own computer to try it:
    py room_server.py               listens on port 8910 (or $PORT if it's set)
    py room_server.py --port 9000

Only uses Python's standard library (Python 3.8 or newer), so there's nothing
to install.
"""

import argparse
import asyncio
import base64
import hashlib
import json
import os
import secrets
import struct
import time

GUID = "258EAFA5-E914-47DA-95CA-C5AB0DC85B11"  # fixed value from the WebSocket standard
PROTOCOL_VERSION = 3
# Game versions this server still takes, and how many players each fits in a
# room. (Keeping 1 and 2 means copies of the old game still work with each other.)
PLAYERS_PER_ROOM = {1: 2, 2: 3, 3: 4}

# Limits that stop one person from hogging or flooding a public server.
MAX_ROOMS = 500
MAX_CONNECTIONS = 1000
MAX_CONNECTIONS_PER_ADDRESS = 8
MAX_MESSAGE_BYTES = 256 * 1024
MESSAGES_PER_SECOND = 600       # a game sends well under this (checked in tests)
MESSAGE_BURST = 2000
BYTES_PER_SECOND = 1024 * 1024
BYTES_BURST = 4 * 1024 * 1024
WRONG_CODES_ALLOWED = 20        # per address, per WRONG_CODE_WINDOW seconds
WRONG_CODE_WINDOW = 600
HOST_OR_JOIN_WITHIN_SECONDS = 20
SILENT_SECONDS_ALLOWED = 75     # we ping every 20 s, and games answer automatically
PING_INTERVAL_SECONDS = 20
SEND_TIMEOUT_SECONDS = 15

# Behind a hosting site's front door every player seems to come from the same
# address, so the real one is read from the X-Forwarded-For header there.
# Render sets RENDER=true; set TRUST_PROXY=1 on other hosts that add the header.
TRUST_PROXY = bool(os.environ.get("RENDER") or os.environ.get("TRUST_PROXY"))
# Print message-rate stats when a player leaves (for testing the limits).
SHOW_STATS = bool(os.environ.get("ROOM_SERVER_STATS"))

OP_CONTINUATION = 0x0
OP_TEXT = 0x1
OP_BINARY = 0x2
OP_CLOSE = 0x8
OP_PING = 0x9
OP_PONG = 0xA

rooms = {}                # code -> Room
connections_by_address = {}  # address -> count (addresses are never logged or saved)
wrong_codes = {}          # address -> [times]
connection_count = 0


def log(*parts):
    print(time.strftime("%H:%M:%S"), *parts, flush=True)


class TooMuch(Exception):
    pass


class Bucket:
    """Allows `rate` per second on average, and short bursts up to `burst`."""

    def __init__(self, rate, burst):
        self.rate = rate
        self.burst = burst
        self.level = burst
        self.time = time.monotonic()

    def take(self, amount):
        now = time.monotonic()
        self.level = min(self.burst, self.level + (now - self.time) * self.rate)
        self.time = now
        self.level -= amount
        return self.level >= 0


class Client:
    def __init__(self, reader, writer):
        self.reader = reader
        self.writer = writer
        self.address = ""
        self.room = None
        self.id = 0
        self.closed = False
        self.lock = asyncio.Lock()
        self.messages = Bucket(MESSAGES_PER_SECOND, MESSAGE_BURST)
        self.bytes = Bucket(BYTES_PER_SECOND, BYTES_BURST)
        self.started = time.monotonic()
        self.message_count = 0
        self.busiest_second = 0
        self._second = 0
        self._in_second = 0

    def count_message(self, size):
        if not self.messages.take(1) or not self.bytes.take(size):
            raise TooMuch()
        if SHOW_STATS:
            self.message_count += 1
            second = int(time.monotonic())
            if second != self._second:
                self._second = second
                self._in_second = 0
            self._in_second += 1
            self.busiest_second = max(self.busiest_second, self._in_second)

    async def send_frame(self, opcode, payload=b""):
        if self.closed:
            return
        header = bytearray([0x80 | opcode])
        length = len(payload)
        if length < 126:
            header.append(length)
        elif length < 65536:
            header.append(126)
            header += struct.pack(">H", length)
        else:
            header.append(127)
            header += struct.pack(">Q", length)
        try:
            async with self.lock:
                self.writer.write(bytes(header) + payload)
                await asyncio.wait_for(self.writer.drain(), SEND_TIMEOUT_SECONDS)
        except (ConnectionError, RuntimeError, OSError, asyncio.TimeoutError):
            # Too slow or gone: drop them so they can't hold up their friend.
            self.closed = True
            try:
                self.writer.close()
            except (ConnectionError, RuntimeError, OSError):
                pass

    async def send_json(self, message):
        await self.send_frame(OP_TEXT, json.dumps(message).encode("utf-8"))

    async def send_error(self, text):
        await self.send_json({"type": "error", "message": text})


class Room:
    def __init__(self, code, version):
        self.code = code
        self.version = version
        self.max_players = PLAYERS_PER_ROOM[version]
        self.members = {}  # peer id -> Client


def new_room_code():
    while True:
        code = str(100_000_000 + secrets.randbelow(900_000_000))
        if code not in rooms:
            return code


def new_peer_id(room):
    # Godot's multiplayer uses 1 for the host and any other positive number for guests.
    while True:
        peer_id = 2 + secrets.randbelow(2_147_483_645)
        if peer_id not in room.members:
            return peer_id


def too_many_wrong_codes(address):
    now = time.monotonic()
    recent = [t for t in wrong_codes.get(address, []) if now - t < WRONG_CODE_WINDOW]
    if recent:
        wrong_codes[address] = recent
    else:
        wrong_codes.pop(address, None)
    return len(recent) >= WRONG_CODES_ALLOWED


def note_wrong_code(address):
    wrong_codes.setdefault(address, []).append(time.monotonic())


def unmask(data, mask):
    if not data:
        return data
    length = len(data)
    key = (mask * (length // 4 + 1))[:length]
    return (int.from_bytes(data, "big") ^ int.from_bytes(key, "big")).to_bytes(length, "big")


async def read_message(client):
    """Reads one complete WebSocket message. Returns (opcode, payload)."""
    reader = client.reader
    message_opcode = None
    chunks = []
    total = 0
    while True:
        head = await reader.readexactly(2)
        final = head[0] & 0x80
        opcode = head[0] & 0x0F
        masked = head[1] & 0x80
        length = head[1] & 0x7F
        if length == 126:
            length = struct.unpack(">H", await reader.readexactly(2))[0]
        elif length == 127:
            length = struct.unpack(">Q", await reader.readexactly(8))[0]
        if length > MAX_MESSAGE_BYTES:
            raise TooMuch()
        mask = await reader.readexactly(4) if masked else None
        payload = await reader.readexactly(length) if length else b""
        if mask:
            payload = unmask(payload, mask)
        client.count_message(len(payload))
        if opcode >= OP_CLOSE:
            return opcode, payload
        if opcode != OP_CONTINUATION:
            message_opcode = opcode
        chunks.append(payload)
        total += len(payload)
        if total > MAX_MESSAGE_BYTES:
            raise TooMuch()
        if final:
            return message_opcode, b"".join(chunks)


async def plain_reply(client, status, text):
    body = text.encode("utf-8")
    client.writer.write(
        ("HTTP/1.1 %s\r\nContent-Type: text/plain; charset=utf-8\r\nContent-Length: %d\r\n"
         "Cache-Control: no-store\r\nConnection: close\r\n\r\n" % (status, len(body))).encode()
        + body
    )
    try:
        await asyncio.wait_for(client.writer.drain(), SEND_TIMEOUT_SECONDS)
    except (ConnectionError, OSError, asyncio.TimeoutError):
        pass

async def handshake(client):
    """Upgrades the web connection to a WebSocket. Plain web requests get a status page."""
    try:
        request = await asyncio.wait_for(client.reader.readuntil(b"\r\n\r\n"), timeout=10)
    except (asyncio.TimeoutError, asyncio.LimitOverrunError, asyncio.IncompleteReadError, ConnectionError, OSError):
        return False

    headers = {}
    for line in request.decode("latin-1").split("\r\n")[1:]:
        if ":" in line:
            name, value = line.split(":", 1)
            headers[name.strip().lower()] = value.strip()

    if TRUST_PROXY and headers.get("x-forwarded-for"):
        client.address = headers["x-forwarded-for"].split(",")[0].strip()

    if "websocket" not in headers.get("upgrade", "").lower() or "sec-websocket-key" not in headers:
        # A web browser, or the hosting site checking the server is alive (/health).
        await plain_reply(client, "200 OK", "HOMELESS BEATER room server is running.\n")
        return False

    if connections_by_address.get(client.address, 0) >= MAX_CONNECTIONS_PER_ADDRESS:
        await plain_reply(client, "429 Too Many Requests", "Too many connections.\n")
        return False

    accept = base64.b64encode(hashlib.sha1((headers["sec-websocket-key"] + GUID).encode()).digest()).decode()
    client.writer.write(
        (
            "HTTP/1.1 101 Switching Protocols\r\n"
            "Upgrade: websocket\r\n"
            "Connection: Upgrade\r\n"
            "Sec-WebSocket-Accept: " + accept + "\r\n\r\n"
        ).encode()
    )
    await client.writer.drain()
    return True


async def handle_text(client, payload):
    try:
        message = json.loads(payload.decode("utf-8"))
    except (ValueError, UnicodeDecodeError):
        return
    if not isinstance(message, dict):
        return

    kind = message.get("type")
    version = message.get("version")

    if kind in ("host", "join") and (type(version) is not int or version not in PLAYERS_PER_ROOM):
        await client.send_error("Your game is a different version from the online server. Download the newest version of the game.")
        return

    if kind == "host":
        if client.room is not None:
            return
        if len(rooms) >= MAX_ROOMS:
            await client.send_error("The online server is full right now. Try again in a little while.")
            return
        room = Room(new_room_code(), version)
        rooms[room.code] = room
        client.room = room
        client.id = 1
        room.members[1] = client
        log("room opened (%d open)" % len(rooms))
        await client.send_json({"type": "hosted", "code": room.code, "id": 1})

    elif kind == "join":
        if client.room is not None:
            return
        if too_many_wrong_codes(client.address):
            await client.send_error("Too many wrong codes. Wait a few minutes and try again.")
            return
        code = "".join(ch for ch in str(message.get("code", ""))[:32] if ch.isdigit())
        room = rooms.get(code)
        if room is None:
            note_wrong_code(client.address)
            await client.send_error("There's no room with that code. Check it and try again.")
            return
        if version != room.version:
            await client.send_error("You and your friend have different versions of the game. Use the same version.")
            return
        if len(room.members) >= room.max_players:
            await client.send_error("That room is already full.")
            return
        peer_id = new_peer_id(room)
        others = list(room.members.keys())
        client.room = room
        client.id = peer_id
        room.members[peer_id] = client
        log("player joined a room")
        await client.send_json({"type": "joined", "code": code, "id": peer_id, "peers": others})
        for other_id in others:
            await room.members[other_id].send_json({"type": "peer_joined", "id": peer_id})

    elif kind == "ping":
        await client.send_json({"type": "pong"})

async def handle_binary(client, payload):
    """Game data: [4-byte target][data]. Target 0 = everyone else, -N = everyone but N."""
    room = client.room
    if room is None or len(payload) < 4:
        return
    target = struct.unpack("<i", payload[:4])[0]
    outgoing = struct.pack("<i", client.id) + payload[4:]
    for peer_id, member in list(room.members.items()):
        if member is client:
            continue
        if target > 0 and peer_id != target:
            continue
        if target < 0 and peer_id == -target:
            continue
        await member.send_frame(OP_BINARY, outgoing)


async def leave_room(client):
    room = client.room
    if room is None:
        return
    client.room = None
    room.members.pop(client.id, None)

    if client.id == 1:
        # The host left: the room closes.
        rooms.pop(room.code, None)
        for member in list(room.members.values()):
            member.room = None
            await member.send_json({"type": "room_closed"})
            # Hang up on them too (the message is still delivered first).
            member.closed = True
            try:
                member.writer.close()
            except (ConnectionError, OSError, RuntimeError):
                pass
        log("room closed (%d open)" % len(rooms))
    else:
        for member in list(room.members.values()):
            await member.send_json({"type": "peer_left", "id": client.id})
        log("player left a room")


async def keep_alive(client):
    # Some hosting sites close quiet connections, so send a ping now and then.
    while not client.closed:
        await asyncio.sleep(PING_INTERVAL_SECONDS)
        await client.send_frame(OP_PING, b"hi")


async def handle_connection(reader, writer):
    global connection_count
    client = Client(reader, writer)
    peer = writer.get_extra_info("peername")
    client.address = peer[0] if peer else ""
    pinger = None
    counted = False
    try:
        if connection_count >= MAX_CONNECTIONS:
            return
        if not await handshake(client):
            return
        connection_count += 1
        connections_by_address[client.address] = connections_by_address.get(client.address, 0) + 1
        counted = True
        pinger = asyncio.create_task(keep_alive(client))
        while not client.closed:
            # Must host or join soon after connecting, and can't go silent for long.
            if client.room is None:
                left = HOST_OR_JOIN_WITHIN_SECONDS - (time.monotonic() - client.started)
                if client.id != 0 or left <= 0:
                    break  # never joined, or their room closed
                timeout = left
            else:
                timeout = SILENT_SECONDS_ALLOWED
            opcode, payload = await asyncio.wait_for(read_message(client), timeout)
            if opcode == OP_CLOSE:
                await client.send_frame(OP_CLOSE, payload[:2])
                break
            elif opcode == OP_PING:
                await client.send_frame(OP_PONG, payload)
            elif opcode == OP_TEXT:
                await handle_text(client, payload)
            elif opcode == OP_BINARY:
                await handle_binary(client, payload)
    except TooMuch:
        await client.send_error("Your game sent too much data, so the online server disconnected it.")
        # Throw away what they're still sending for a moment, so the message
        # above arrives instead of the connection just being cut.
        end = time.monotonic() + 1.0
        try:
            while time.monotonic() < end:
                if not await asyncio.wait_for(reader.read(65536), max(0.01, end - time.monotonic())):
                    break
        except (asyncio.TimeoutError, ConnectionError, OSError):
            pass
    except (asyncio.IncompleteReadError, asyncio.TimeoutError, ConnectionError, ValueError, OSError):
        pass
    finally:
        if pinger is not None:
            pinger.cancel()
        await leave_room(client)
        client.closed = True
        if counted:
            connection_count -= 1
            left = connections_by_address.get(client.address, 1) - 1
            if left > 0:
                connections_by_address[client.address] = left
            else:
                connections_by_address.pop(client.address, None)
            if SHOW_STATS and client.message_count:
                seconds = max(1.0, time.monotonic() - client.started)
                log("STATS player %d: %d messages in %.0f s (%.1f/s average, busiest second %d)"
                    % (client.id, client.message_count, seconds, client.message_count / seconds, client.busiest_second))
        try:
            writer.close()
        except (ConnectionError, OSError, RuntimeError):
            pass


async def main():
    parser = argparse.ArgumentParser(description="HOMELESS BEATER online room server")
    parser.add_argument("--port", type=int, default=None, help="port to listen on (default $PORT, or 8910)")
    args = parser.parse_args()
    port = args.port or int(os.environ.get("PORT", "8910"))

    server = await asyncio.start_server(handle_connection, host="0.0.0.0", port=port, limit=65536)
    log("HOMELESS BEATER room server listening on port", port)
    async with server:
        await server.serve_forever()


if __name__ == "__main__":
    try:
        asyncio.run(main())
    except KeyboardInterrupt:
        pass
