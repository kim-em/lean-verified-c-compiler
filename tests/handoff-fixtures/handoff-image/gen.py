"""Writes tests/lean/HandoffImage.lean from the linked image and its listing
(regen.sh): the image's bytes as hex, their sha256, the listing, the file
offset of the compiled f's first byte (for the corrupted-byte control) and
the tool versions; and versions.txt beside this script.

Usage: python3 -I gen.py IMAGE LISTING OUT.lean VERSIONS.txt TOOLS.txt
"""
import hashlib
import struct
import sys


def lean_str(s: str) -> str:
    out = []
    for c in s:
        if c == "\\":
            out.append("\\\\")
        elif c == '"':
            out.append('\\"')
        elif c == "\n":
            out.append("\\n")
        elif c == "\t":
            out.append("\\t")
        elif c == "{":
            out.append("{")
        elif 0x20 <= ord(c) < 0x7F:
            out.append(c)
        else:
            out.append("\\x%02x" % ord(c))
    return "".join(out)


def sym_offset(b: bytes, name: str) -> int:
    shoff, = struct.unpack_from("<Q", b, 0x28)
    shentsize, shnum = struct.unpack_from("<HH", b, 0x3A)
    secs = [struct.unpack_from("<IIQQQQIIQQ", b, shoff + i * shentsize) for i in range(shnum)]
    for s in secs:
        if s[1] == 2:  # SHT_SYMTAB
            strtab = secs[s[6]]
            for k in range(s[5] // 24):
                st_name, _info, _other, shndx, value, _size = struct.unpack_from("<IBBHQQ", b, s[4] + k * 24)
                o = strtab[4] + st_name
                if b[o:b.index(b"\0", o)].decode() == name:
                    sec = secs[shndx]
                    return value - sec[3] + sec[4]
    raise SystemExit(f"gen.py: no symbol {name}")


img, lst, out, vers, tools = sys.argv[1:6]
b = open(img, "rb").read()
listing = open(lst).read()
toolv = open(tools).read().strip()
sha = hashlib.sha256(b).hexdigest()
foff = sym_offset(b, "f")
hexs = b.hex()
rows = [hexs[i:i + 96] for i in range(0, len(hexs), 96)]
with open(out, "w") as f:
    f.write("""/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/

/-!
# The Handoff image fixture (generated; do not edit)

Written by `tests/handoff-fixtures/handoff-image/regen.sh` (`gen.py`): the bytes
of a static executable that GNU ld linked from the compiled unit of
`CompiledLoadedTests` (`void g(void); void f(void) {{ g(); }}`, unit tag
`u`, its assembly as the driver prints it) and the foreign startup code
`tests/handoff-fixtures/handoff-image/start.s` (`_start` calls `f`; `g` returns at
once), with `objdump`'s listing of it, as `lean-cc --check-image` reads
them. Nothing runs the image. `HandoffTests.image_check` checks, by
evaluation, that the bytes hash to `imageSha256`, and that the image
check passes on them.

The tools (`tests/handoff-fixtures/handoff-image/versions.txt`):

```
{toolv}
```
-/

namespace VerifiedCC.HandoffImage

/-- The image's bytes, in hex. -/
def imageHex : String :=
  "{rows}"

/-- The bytes of `imageHex` (two hex digits a byte; `0` for a digit that
is none). -/
def ofHex (s : String) : ByteArray := Id.run do
  let d (c : Char) : UInt8 :=
    if '0' ≤ c ∧ c ≤ '9' then (c.toNat - '0'.toNat).toUInt8
    else if 'a' ≤ c ∧ c ≤ 'f' then (c.toNat - 'a'.toNat + 10).toUInt8 else 0
  let cs := s.toList.toArray
  let mut out := ByteArray.empty
  for i in [0:cs.size / 2] do
    out := out.push (d cs[2 * i]! * 16 + d cs[2 * i + 1]!)
  return out

/-- The image. -/
def imageBytes : ByteArray := ofHex imageHex

/-- The sha256 of `imageBytes`, as `regen.sh` recorded it. -/
def imageSha256 : String := "{sha}"

/-- The file offset of the compiled `f`'s first byte in `imageBytes`. -/
def fOffset : Nat := {foff}

/-- `objdump -d -z -w --insn-width=16` of the image (`Disasm.listingArgs`),
in the C locale. -/
def listing : String := "{lst}"

end VerifiedCC.HandoffImage
""".format(toolv=toolv, rows="\\\n  ".join(rows), sha=sha, foff=foff, lst=lean_str(listing)))
with open(vers, "w") as f:
    f.write(toolv + "\n" + f"sha256 of the image: {sha}\nsize of the image: {len(b)} bytes\n")
