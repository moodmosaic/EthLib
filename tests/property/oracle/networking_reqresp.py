"""The response stream and the request of the req/resp domain."""

# reqresp_stream <reader> <cap> <context bytes> <table> <chunks> <hex>
#     The chunks that a requester reads from a response stream, and why it stops.
# reqresp_request <cap> <bounds> <hex>   What a responder does with the bytes of a request.
# reqresp_chunk <code> <context> <hex>   A response chunk, its payload framed by cramjam.

# The reader is written from two sections of the phase 0 networking specification.
# They are "Req/Resp interaction" and "SSZ-snappy encoding strategy".
# The context bytes are those of the Altair one, section "Req-Resp interaction".

import cramjam
from networking_codecs import read_varint
from networking_snappy import MalformedError, model_decompress, read_chunk, reqresp_payload
from networking_util import tohex, unhex

# ErrorMessage is `List[Byte]` with `LIMIT = 256`.
MAX_ERROR_MESSAGE = 256


class InvalidError(Exception):
    """A part of a chunk fails validation: its context bytes, its header or its payload."""


def read_header(data, pos, cap, low, high):
    """The length that the header at `pos` declares, and the position after it."""
    try:
        n, size, minimal = read_varint(data[pos:], 10)
    except Exception:
        raise InvalidError("header") from None
    # The prefix is at most ten bytes and decodes into the range of `Uint64`.
    # It SHOULD be minimal, and the reader here asks for that, as EthLib chooses to.
    if not minimal or n >= 2**64:
        raise InvalidError("header")
    # The length is within the bounds of the SSZ type or `MAX_PAYLOAD_SIZE`, whichever is smaller.
    if n > min(high, cap) or n < low:
        raise InvalidError("header")
    return n, pos + size


def read_payload(data, pos, cap, low, high, snap):
    """The SSZ bytes of the payload at `pos`, and the position after it.

    With `snap` a compressed chunk is read by cramjam, and a length of zero reads no byte.
    Without it the frames are read by the transcription of the format.
    The stream identifier is then read even for a length of zero, as EthLib documents for itself.
    """
    n, pos = read_header(data, pos, cap, low, high)
    if snap and n == 0:
        return b"", pos
    # A reader MUST NOT read more than `max_compressed_len(n)` bytes after the length prefix.
    window = data[: pos + 32 + n + n // 6]
    if pos >= len(window) or window[pos] != 0xFF:
        raise InvalidError("payload")
    decompress = cramjam.snappy.decompress_raw if snap else model_decompress
    out = bytearray()
    while True:
        try:
            chunk, pos = read_chunk(window, pos, lambda block: bytes(decompress(block)))
        except Exception:
            raise InvalidError("payload") from None
        out += chunk
        if len(out) >= n:
            break
        # An early EOF, before the declared length of SSZ bytes is read.
        if pos == len(window):
            raise InvalidError("payload")
    # Any remaining bytes, after the `n` SSZ bytes are read.
    if len(out) != n:
        raise InvalidError("payload")
    return bytes(out), pos


def read_stream(data, cap, context_len, table, limit, snap):
    """The successful chunks of a response stream, and why the requester stops."""
    chunks = []
    pos = 0
    while True:
        # 2. The responder closes the stream.
        if pos == len(data):
            return chunks, "end"
        # 4. The maximum number of requested chunks are read.
        if len(chunks) == limit:
            return chunks, "count"
        code = data[pos]
        pos += 1
        if code != 0:
            # 1. An error result is received, and its payload MAY be read before stopping.
            # On a non-zero result the context bytes are empty.
            try:
                message, _ = read_payload(data, pos, cap, 0, MAX_ERROR_MESSAGE, snap)
                text = tohex(message)
            except InvalidError as e:
                text = f"invalid-{e}"
            return chunks, f"code {code} {text}"
        # 3. Any part of the chunk fails validation.
        context = data[pos : pos + context_len]
        if len(context) < context_len or context not in table:
            return chunks, "invalid context"
        pos += context_len
        low, high = table[context]
        try:
            payload, pos = read_payload(data, pos, cap, low, high, snap)
        except InvalidError as e:
            return chunks, f"invalid {e}"
        chunks.append((context, payload))


def stream(reader, cap, context_len, table, limit, word):
    """The answer for a stream: its chunks as `context:payload`, then the reason."""
    bounds = {}
    for entry in [] if table == "-" else table.split(","):
        context, low, high = entry.split(":")
        bounds[unhex(context)] = (int(low), int(high))
    chunks, stop = read_stream(
        unhex(word), int(cap), int(context_len), bounds, int(limit), reader == "snap"
    )
    read = ",".join(f"{tohex(context)}:{tohex(payload)}" for context, payload in chunks)
    return f"{read or '-'} {stop}"


def request(cap, bounds, word):
    """The SSZ bytes of a request, or an error for a request that is answered in error."""
    # A protocol without request content: the requester writes no byte.
    if bounds == "-":
        if unhex(word):
            raise MalformedError("bytes in a request without content")
        return "-"
    low, high = bounds.split(":")
    # Steps 1 and 2 of the responder: the header, exactly `N` bytes, then the end of the stream.
    return reqresp_payload(cap, low, high, word)


def write_chunk(code, context, word):
    """A chunk as a buffered Snappy writer gives it: code, context bytes, length and frames."""
    payload = unhex(word)
    n = len(payload)
    prefix = bytearray()
    while n >= 0x80:
        prefix.append(n & 0x7F | 0x80)
        n >>= 7
    prefix.append(n)
    frames = bytes(cramjam.snappy.compress(payload))
    return tohex(bytes([int(code)]) + unhex(context) + bytes(prefix) + frames)


HANDLERS = {
    "reqresp_stream": stream,
    "reqresp_request": request,
    "reqresp_chunk": write_chunk,
}
