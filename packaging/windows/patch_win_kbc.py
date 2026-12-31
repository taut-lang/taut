#!/usr/bin/env python3
"""Transitional 1-hop v0.9.0-seed Windows bridge.

Flips `__mir_os_spawn_capture` inside a KBC v1 binary from a defined POSIX
`pipe`/`fork`/`waitpid` body to an `extern` declaration so Kova emits real
PE-COFF relocations targeting `packaging/windows/win_spawn_shim.c`.
Retired once `v0.9.0-next.1` (whose `kbc_os_abi.taut` natively emits `extern
__mir_os_spawn_capture` on Windows) replaces `v0.9.0-seed`.
"""
import pathlib
import struct
import sys


def main() -> int:
    if len(sys.argv) < 2:
        return 0
    path = pathlib.Path(sys.argv[1])
    if not path.is_file():
        return 0
    data = path.read_bytes()
    if len(data) < 20:
        return 0
    magic, _ver, _flags, fn_count = struct.unpack_from("<IIII", data, 0)
    if magic != 0x0043424B:
        return 0
    pos = 16
    (mlen,) = struct.unpack_from("<I", data, pos)
    pos += 4 + mlen
    out = bytearray(data[:pos])
    patched = 0
    for _ in range(fn_count):
        fstart = pos
        (nlen,) = struct.unpack_from("<I", data, pos)
        pos += 4
        name = data[pos : pos + nlen]
        pos += nlen
        (cc,) = struct.unpack_from("<I", data, pos)
        pos += 4
        (np_,) = struct.unpack_from("<I", data, pos)
        pos += 4 + np_ * 2
        (nr_,) = struct.unpack_from("<I", data, pos)
        pos += 4 + nr_ * 2
        hdr_end = pos
        (nc_,) = struct.unpack_from("<I", data, pos)
        pos += 4 + nc_ * 8
        (npool,) = struct.unpack_from("<I", data, pos)
        pos += 4 + npool * 4
        (nb_,) = struct.unpack_from("<I", data, pos)
        pos += 4 + nb_ * 16
        (ni_,) = struct.unpack_from("<I", data, pos)
        pos += 4 + ni_ * 16
        if name == b"__mir_os_spawn_capture" and (cc & 65536) == 0:
            out.extend(struct.pack("<I", nlen))
            out.extend(name)
            out.extend(struct.pack("<I", cc | 65536))
            out.extend(data[fstart + 4 + nlen + 4 : hdr_end])
            out.extend(struct.pack("<IIII", 0, 0, 0, 0))
            patched += 1
        else:
            out.extend(data[fstart:pos])
    out.extend(data[pos:])
    if patched > 0:
        path.write_bytes(out)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
