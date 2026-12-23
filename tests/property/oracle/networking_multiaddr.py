"""Address references: multiaddrs, multibase, base58, base36 and the texts of a peer ID."""

# multiaddr_text <text>         A multiaddr in text: its bytes and its canonical text.
# multiaddr_bytes <hex>         A multiaddr in binary: its canonical text.
# multibase_decode <text>       The bytes of a multibase text.
# multibase_encode <base> <hex> The multibase text of bytes, in a base named as the table does.
# base58_decode <text>          The bytes of a base58btc text.
# base58_encode <hex>           The base58btc text of bytes.
# peerid_text <text>            The multihash that the text of a peer ID names.
# peerid_write <hex>            The legacy text and the CID text of a multihash.
#
# A text is given, and answered, as the hexadecimal of its UTF-8.
#
# Each answer is that of a model written from the specifications, strict where they are.
# A refusal of the model is `error <part>`, the part of the input at fault.
# The last word says what a published library makes of the same input.
# It is `same`, `value`, `differs` or `refuses` after an answer.
# It is `accepts` or `refuses` after a refusal.
# `value` is the same value in another spelling: see `library_word`.
#
# The model is written from these texts, at the commits that EthLib cites.
# - multiaddr: multiformats/multiaddr, README.md and protocols.csv.
# - multibase: multiformats/multibase, multibase.csv and rfcs/Base36.md.
# - peer IDs: libp2p/specs, peer-ids/peer-ids.md and addressing/README.md.
# - base32: RFC 4648 section 6, without padding.
# - base58btc: draft-msporny-base58-03.
# - unsigned varints: multiformats/unsigned-varint.

import base64
import ipaddress
import re
import string

import base58 as base58_package
import cid as cid_package
import multibase as multibase_package
from multiaddr import Multiaddr
from networking_util import tohex, unhex


class RefusedError(Exception):
    """The model refuses an input: the message names the part at fault."""


def text_of(word):
    return unhex(word).decode("utf-8")


def word_of(text):
    return tohex(text.encode("utf-8"))


# Bases.

BASE58 = "123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz"
BASE36 = "0123456789abcdefghijklmnopqrstuvwxyz"
BASE32 = "ABCDEFGHIJKLMNOPQRSTUVWXYZ234567"

# Only the 26 letters change case: `str.upper` would also read U+0131 as `I`.
UPPER = str.maketrans(string.ascii_lowercase, string.ascii_uppercase)
LOWER = str.maketrans(string.ascii_uppercase, string.ascii_lowercase)

# The characters of multibase.csv that name an encoding; the reserved ones are left out.
TABLE = "079fFvVtTbBcChkKRzZmMuUp\U0001f680"

# The seven bases that the model reads and writes, by their names in multibase.csv.
PREFIXES = {
    "base16": "f",
    "base16upper": "F",
    "base32": "b",
    "base32upper": "B",
    "base36": "k",
    "base36upper": "K",
    "base58btc": "z",
}


def radix_encode(alphabet, data):
    """One digit zero for each leading zero byte, then the rest as one number."""
    number = int.from_bytes(data, "big")
    digits = ""
    while number:
        number, digit = divmod(number, len(alphabet))
        digits = alphabet[digit] + digits
    return alphabet[0] * (len(data) - len(data.lstrip(b"\x00"))) + digits


def radix_decode(alphabet, text):
    """One zero byte for each leading digit zero, then the number in the fewest bytes."""
    number = 0
    for char in text:
        digit = alphabet.find(char)
        if digit < 0:
            raise RefusedError("digits")
        number = number * len(alphabet) + digit
    zeros = len(text) - len(text.lstrip(alphabet[0]))
    return bytes(zeros) + number.to_bytes((number.bit_length() + 7) // 8, "big")


def base32_encode(data):
    return base64.b32encode(data).decode("ascii").rstrip("=")


def base32_decode(text):
    """The bytes of an uppercase text, which must be the one text of those bytes."""
    if any(char not in BASE32 for char in text) or len(text) % 8 in (1, 3, 6):
        raise RefusedError("digits")
    data = base64.b32decode(text + "=" * (-len(text) % 8))
    # RFC 4648 section 3.5 lets a decoder refuse unused bits that are not zero.
    if base32_encode(data) != text:
        raise RefusedError("digits")
    return data


def multibase_encode_model(base, data):
    prefix = PREFIXES[base]
    if base.startswith("base16"):
        digits = data.hex()
    elif base.startswith("base32"):
        digits = base32_encode(data).translate(LOWER)
    elif base.startswith("base36"):
        digits = radix_encode(BASE36, data)
    else:
        digits = radix_encode(BASE58, data)
    return prefix + (digits.translate(UPPER) if base.endswith("upper") else digits)


def multibase_decode_model(text):
    """The bytes of a multibase text; base16, base32 and base36 read either case."""
    if not text:
        raise RefusedError("prefix")
    prefix, digits = text[0], text[1:]
    if prefix in ("f", "F"):
        if not re.fullmatch("(?:[0-9a-fA-F]{2})*", digits):
            raise RefusedError("digits")
        return bytes.fromhex(digits)
    if prefix in ("b", "B"):
        return base32_decode(digits.translate(UPPER))
    if prefix in ("k", "K"):
        return radix_decode(BASE36, digits.translate(LOWER))
    if prefix == "z":
        return radix_decode(BASE58, digits)
    raise RefusedError("unsupported" if prefix in TABLE else "prefix")


# Unsigned varints, multihashes and peer IDs.


def read_uvarint(data, pos, part):
    """An unsigned varint: seven bits a byte, minimal, at most nine bytes."""
    value = 0
    for index in range(9):
        if pos + index >= len(data):
            break
        byte = data[pos + index]
        value |= (byte & 0x7F) << (7 * index)
        if byte < 0x80:
            if byte == 0 and index > 0:
                break
            return value, pos + index + 1
    raise RefusedError(part)


def write_uvarint(value):
    out = bytearray()
    while value >= 0x80:
        out.append(value & 0x7F | 0x80)
        value >>= 7
    out.append(value)
    return bytes(out)


def check_peer_multihash(data):
    """A peer ID is the identity multihash of at most 42 bytes, or a SHA-256 multihash."""
    code, pos = read_uvarint(data, 0, "multihash")
    size, pos = read_uvarint(data, pos, "multihash")
    if size != len(data) - pos:
        raise RefusedError("multihash")
    if not (code == 0x00 and size <= 42 or code == 0x12 and size == 32):
        raise RefusedError("peerid")


def peerid_multihash(text):
    """The multihash of the text of a peer ID, by the section on decoding of peer-ids."""
    if text.startswith("1") or text.startswith("Qm"):
        data = radix_decode(BASE58, text)
    else:
        cid = multibase_decode_model(text)
        version, pos = read_uvarint(cid, 0, "cid")
        if version != 1:
            raise RefusedError("version")
        codec, pos = read_uvarint(cid, pos, "cid")
        # The multicodec `libp2p-key`.
        if codec != 0x72:
            raise RefusedError("codec")
        data = cid[pos:]
    check_peer_multihash(data)
    return data


# Multiaddrs.

CODES = {"ip4": 4, "tcp": 6, "udp": 273, "ip6": 41, "p2p": 421, "quic-v1": 461}
NAMES = {code: name for name, code in CODES.items()}
SIZES = {"ip4": 4, "tcp": 2, "udp": 2, "ip6": 16, "quic-v1": 0}


def value_of_text(name, text):
    """The binary value of a component, from its text."""
    if name == "ip4":
        try:
            return ipaddress.IPv4Address(text).packed
        except ValueError:
            raise RefusedError("ip4") from None
    if name == "ip6":
        # A zone is no part of an address.
        if "%" in text:
            raise RefusedError("ip6")
        try:
            return ipaddress.IPv6Address(text).packed
        except ValueError:
            raise RefusedError("ip6") from None
    if name in ("tcp", "udp"):
        # One text for each port: decimal, without a sign or a leading zero.
        if not re.fullmatch("0|[1-9][0-9]{0,4}", text) or int(text) >= 2**16:
            raise RefusedError("port")
        return int(text).to_bytes(2, "big")
    try:
        return peerid_multihash(text)
    except RefusedError:
        raise RefusedError("p2p") from None


def text_of_value(name, value):
    """The canonical text of the value of a component."""
    if name == "ip4":
        return str(ipaddress.IPv4Address(value))
    if name == "ip6":
        return str(ipaddress.IPv6Address(value))
    if name in ("tcp", "udp"):
        return str(int.from_bytes(value, "big"))
    return radix_encode(BASE58, value)


def components_of_text(text):
    """The components of `(/<name>/<value>)+`; `quic-v1` has no value."""
    if text in ("", "/"):
        raise RefusedError("empty")
    if not text.startswith("/"):
        raise RefusedError("slash")
    fields = text.split("/")[1:]
    components = []
    index = 0
    while index < len(fields):
        name = fields[index]
        index += 1
        if name not in CODES:
            raise RefusedError("name")
        if name == "quic-v1":
            components.append((name, b""))
            continue
        if index == len(fields):
            raise RefusedError("missing")
        components.append((name, value_of_text(name, fields[index])))
        index += 1
    return components


def components_of_bytes(data):
    """The components of `(<code uvarint><value bytes>)+`."""
    if not data:
        raise RefusedError("empty")
    components = []
    pos = 0
    while pos < len(data):
        code, pos = read_uvarint(data, pos, "varint")
        if code not in NAMES:
            raise RefusedError("code")
        name = NAMES[code]
        if name == "p2p":
            size, pos = read_uvarint(data, pos, "varint")
        else:
            size = SIZES[name]
        if len(data) - pos < size:
            raise RefusedError("truncated")
        value = data[pos : pos + size]
        pos += size
        if name == "p2p":
            try:
                check_peer_multihash(value)
            except RefusedError:
                raise RefusedError("peerid") from None
        components.append((name, value))
    return components


def write_bytes(components):
    out = b""
    for name, value in components:
        out += write_uvarint(CODES[name])
        out += write_uvarint(len(value)) + value if name == "p2p" else value
    return out


def write_text(components):
    out = ""
    for name, value in components:
        out += "/" + name
        if name != "quic-v1":
            out += "/" + text_of_value(name, value)
    return out


# What the libraries say.


def library(read):
    """What a library reads, or `None` when it refuses."""
    try:
        return read()
    except Exception:
        return None


def library_word(model, theirs, same_value=lambda: False):
    """The last word of an answer: what a library makes of the input of the model."""
    if isinstance(model, RefusedError):
        return "refuses" if theirs is None else "accepts"
    if theirs is None:
        return "refuses"
    if theirs == model:
        return "same"
    return "value" if same_value() else "differs"


def multiaddr_library(source):
    def read():
        parsed = Multiaddr(source)
        return parsed.to_bytes(), str(parsed)

    return library(read)


def same_multiaddr(model, theirs):
    """Whether the text of py-multiaddr reads, by the model, as the bytes of the model.

    py-multiaddr keeps a CID as the value of `p2p`, where addressing keeps the multihash.
    It also writes `::102:304` as `::1.2.3.4`.
    """
    try:
        return write_bytes(components_of_text(theirs[1])) == model[0]
    except RefusedError:
        return False


def multiaddr_answer(source, read):
    try:
        components = read()
        model = (write_bytes(components), write_text(components))
    except RefusedError as refusal:
        return f"error {refusal} {library_word(refusal, multiaddr_library(source))}"
    theirs = multiaddr_library(source)
    word = library_word(model, theirs, lambda: same_multiaddr(model, theirs))
    return f"{tohex(model[0])} {word_of(model[1])} {word}"


def multiaddr_text(word):
    text = text_of(word)
    return multiaddr_answer(text, lambda: components_of_text(text))


def multiaddr_bytes(word):
    data = unhex(word)
    return multiaddr_answer(data, lambda: components_of_bytes(data))


def multibase_decode(word):
    text = text_of(word)
    theirs = library(lambda: multibase_package.decode(text))
    try:
        data = multibase_decode_model(text)
    except RefusedError as refusal:
        return f"error {refusal} {library_word(refusal, theirs)}"
    return f"{tohex(data)} {library_word(data, theirs)}"


def multibase_encode(base, word):
    data = unhex(word)
    text = multibase_encode_model(base, data)
    theirs = library(lambda: multibase_package.encode(base, data).decode("ascii"))
    return f"{word_of(text)} {library_word(text, theirs)}"


def base58_decode(word):
    text = text_of(word)
    theirs = library(lambda: base58_package.b58decode(text))
    try:
        data = radix_decode(BASE58, text)
    except RefusedError as refusal:
        return f"error {refusal} {library_word(refusal, theirs)}"
    return f"{tohex(data)} {library_word(data, theirs)}"


def base58_encode(word):
    data = unhex(word)
    text = radix_encode(BASE58, data)
    theirs = library(lambda: base58_package.b58encode(data).decode("ascii"))
    return f"{word_of(text)} {library_word(text, theirs)}"


def peerid_text(word):
    text = text_of(word)

    def read():
        # py-multiaddr keeps a CID whole, and its text of one is the legacy text.
        parsed = Multiaddr("/p2p/" + text)
        return str(parsed)

    theirs = library(read)
    try:
        data = peerid_multihash(text)
    except RefusedError as refusal:
        return f"error {refusal} {library_word(refusal, theirs)}"
    return f"{tohex(data)} {library_word('/p2p/' + radix_encode(BASE58, data), theirs)}"


def peerid_write(word):
    data = unhex(word)
    legacy = radix_encode(BASE58, data)
    text = multibase_encode_model("base32", b"\x01\x72" + data)
    theirs = library(
        lambda: cid_package.make_cid(1, "libp2p-key", data).encode("base32").decode("ascii")
    )
    return f"{word_of(legacy)} {word_of(text)} {library_word(text, theirs)}"


HANDLERS = {
    "multiaddr_text": multiaddr_text,
    "multiaddr_bytes": multiaddr_bytes,
    "multibase_decode": multibase_decode,
    "multibase_encode": multibase_encode,
    "base58_decode": base58_decode,
    "base58_encode": base58_encode,
    "peerid_text": peerid_text,
    "peerid_write": peerid_write,
}
