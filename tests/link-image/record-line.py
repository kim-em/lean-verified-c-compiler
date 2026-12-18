#!/usr/bin/env python3
# The line lean-cc's image check prints for a discarded unit (issue #244;
# original work, Apache-2.0), built from the record in an object's
# .note.vcc.unit: python3 -I record-line.py OBJ IMAGE SRC. The record's
# path must be SRC, and its canonical path SRC resolved (os.path.realpath),
# or this exits 1.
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
for i in range(shnum):
    s = sh(i)
    if name(s[0]) == ".note.vcc.unit":
        off = s[4]
        namesz, descsz, _ = struct.unpack_from("<III", b, off)
        d = off + 12 + ((namesz + 3) & ~3)
        desc = b[d: d + descsz].decode()
        break
else:
    sys.exit(f"{obj}: no .note.vcc.unit")
f = desc.split("\0")
path, canonical, cwd, tag, hsh = f[1], f[2], f[3], f[4], f[5]
if path != src or canonical != os.path.realpath(src):
    sys.exit(f"{obj}: record path {path!r}, canonical {canonical!r}; expected {src!r}, {os.path.realpath(src)!r}")
def one(s):
    return s.replace("\\", "\\\\").replace("\n", "\\n").replace("\r", "\\r")
print(f"lean-cc: {one(image)}: discarded unit {one(path)} (canonical {one(canonical)}, tag {tag}, "
      f"hash {hsh}, compiled in {one(cwd)}): none of its symbols is in the image, so it is not checked "
      f"and its record certifies nothing")
