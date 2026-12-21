"""Patch one .symtab row of an x86-64 ELF image, for tests/link-image/commons.sh.

Usage: commons-patch.py IN OUT NAME FIELD VALUE
  FIELD bind|type: the row's st_info binding or type nibble;
  FIELD size: its st_size;
  FIELD palign: VALUE is ADDR=ALIGN, the p_align of the PT_LOAD containing ADDR (NAME unused).
Writes the patched copy to OUT; exits 1 unless NAME has exactly one row
(or ADDR is in no PT_LOAD), so that the patch is of the one row meant.
"""
import struct
import sys


def main():
    src, dst, name, field, value = sys.argv[1:6]
    b = bytearray(open(src, "rb").read())
    if field == "palign":
        addr, align = (int(v, 0) for v in value.split("="))
        phoff, = struct.unpack_from("<Q", b, 0x20)
        phentsize, phnum = struct.unpack_from("<HH", b, 0x36)
        for i in range(phnum):
            o = phoff + i * phentsize
            p_type, = struct.unpack_from("<I", b, o)
            vaddr, = struct.unpack_from("<Q", b, o + 16)
            memsz, = struct.unpack_from("<Q", b, o + 40)
            if p_type == 1 and vaddr <= addr < vaddr + memsz:
                struct.pack_into("<Q", b, o + 48, align)
                open(dst, "wb").write(b)
                return 0
        return 1
    shoff, = struct.unpack_from("<Q", b, 0x28)
    shentsize, shnum, _ = struct.unpack_from("<HHH", b, 0x3A)
    secs = [struct.unpack_from("<IIQQQQIIQQ", b, shoff + i * shentsize) for i in range(shnum)]
    rows = 0
    for s in secs:
        if s[1] != 2:  # SHT_SYMTAB
            continue
        strtab = secs[s[6]]
        for k in range(s[5] // 24):
            o = s[4] + 24 * k
            nm, info = struct.unpack_from("<IB", b, o)
            end = b.index(0, strtab[4] + nm)
            if b[strtab[4] + nm:end].decode() != name:
                continue
            rows += 1
            v = int(value, 0)
            if field == "bind":
                b[o + 4] = (v << 4) | (info & 0xF)
            elif field == "type":
                b[o + 4] = (info & 0xF0) | v
            elif field == "size":
                struct.pack_into("<Q", b, o + 16, v)
            else:
                return 2
    if rows != 1:
        print(f"commons-patch.py: {src}: {rows} .symtab rows named {name}, not one", file=sys.stderr)
        return 1
    open(dst, "wb").write(b)
    return 0


sys.exit(main())
