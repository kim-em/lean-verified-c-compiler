#!/usr/bin/env python3
# The line lean-cc's image check prints for a discarded unit (issue #244;
# original work, Apache-2.0), built from the record of SRC in an ELF
# file's .note.vcc.unit (an object, or the image, which carries every
# unit's): python3 -I record-line.py FILE IMAGE SRC. The record is the
# first whose path is SRC; its canonical path must be SRC resolved
# (os.path.realpath), or this exits 1.
import os, struct, sys

obj, image, src = sys.argv[1:4]
b = open(obj, "rb").read()
shoff, = struct.unpack_from("<Q", b, 0x28)
shentsize, shnum, shstrndx = struct.unpack_from("<HHH", b, 0x3A)
def sh(i):
    return struct.unpack_from("<IIQQQQIIQQ", b, shoff + i * shentsize)
stroff = sh(shstrndx)[4]
def name(off):
    return b[stroff + off: b.index(b"\0", stroff + off)].decode()
descs = []
for i in range(shnum):
    s = sh(i)
    if name(s[0]) == ".note.vcc.unit":
        off, end = s[4], s[4] + s[5]
        while off < end:
            namesz, descsz, ty = struct.unpack_from("<III", b, off)
            d = off + 12 + ((namesz + 3) & ~3)
            if b[off + 12: off + 12 + namesz].rstrip(b"\0") == b"VCC" and ty == 1:
                descs.append(b[d: d + descsz].decode())
            off = d + ((descsz + 3) & ~3)
fields = [d.split("\0") for d in descs]
f = next((f for f in fields if f[1] == src), None)
if f is None:
    sys.exit(f"{obj}: no record of {src!r} in .note.vcc.unit")
path, canonical, cwd, tag, hsh = f[1], f[2], f[3], f[4], f[5]
if canonical != os.path.realpath(src):
    sys.exit(f"{obj}: record canonical {canonical!r}; expected {os.path.realpath(src)!r}")
def one(s):
    return s.replace("\\", "\\\\").replace("\n", "\\n").replace("\r", "\\r")
print(f"lean-cc: {one(image)}: discarded unit {one(path)} (canonical {one(canonical)}, tag {tag}, "
      f"hash {hsh}, compiled in {one(cwd)}): none of its symbols is in the image, so it is not checked "
      f"and its record certifies nothing")
