"""Writes tests/lean/HandoffCommonsImage.lean from the two links (regen.sh):
for the static executable, the image's bytes as hex, their sha256, the
listing, the file offset and address of the compiled f's first byte (for
the corrupted-byte control), the link's map and its two input objects (for
the evidence collection at test time), the unit's assembly with its note,
and the driver's evidence of the link as Lean terms; for the
position-independent executable linked from the same two objects, its own
bytes, sha256, f's offset and address, listing, map and evidence, prefixed
`pie` (it shares the input objects and the unit's assembly); and
versions.txt beside this script.

Usage: python3 -I gen.py LINKDIR LISTING INPUTS.txt PIEDIR PIELISTING PIEINPUTS.txt OUT.lean VERSIONS.txt TOOLS.txt
"""
import hashlib
import os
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
        elif 0x20 <= ord(c) < 0x7F:
            out.append(c)
        else:
            out.append("\\x%02x" % ord(c))
    return "".join(out)


def hex_rows(b: bytes) -> str:
    h = b.hex()
    return "\\\n  ".join(h[i:i + 96] for i in range(0, len(h), 96))


def sym_offset(b: bytes, name: str) -> tuple:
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
                    return value - sec[3] + sec[4], value
    raise SystemExit(f"gen.py: no symbol {name}")


link, lst, inputs, pie, pielst, pieinputs, out, vers, tools = sys.argv[1:10]
rd = lambda n: open(os.path.join(link, n), "rb").read()
b = rd("image")
listing = open(lst).read()
mapText = rd("map.txt").decode()
asm = rd("u.s").decode()
w, objs = [x.strip().replace("\n", "\n  ") for x in open(inputs).read().split("\n%%\n")]
toolv = open(tools).read().strip()
sha = hashlib.sha256(b).hexdigest()
foff, faddr = sym_offset(b, "f")
pb = open(os.path.join(pie, "image"), "rb").read()
if struct.unpack_from("<H", pb, 0x10)[0] != 3:  # ET_DYN
    raise SystemExit("gen.py: the PIE link is not ET_DYN")
pieListing = open(pielst).read()
pieMap = open(os.path.join(pie, "map.txt"), "rb").read().decode()
pw, pobjs = [x.strip().replace("\n", "\n  ") for x in open(pieinputs).read().split("\n%%\n")]
psha = hashlib.sha256(pb).hexdigest()
pfoff, pfaddr = sym_offset(pb, "f")
# Both outputs are written beside their destinations first and then moved
# into place, so that a failed write leaves the tracked files as they were.
with open(out + ".tmp", "w") as f:
    f.write(f"""/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import HandoffImage
import VerifiedCC.Target.ImageCommons

/-!
# The Handoff commons image fixture (generated; do not edit)

Written by `tests/handoff-fixtures/handoff-commons-image/regen.sh` (`gen.py`;
`regen.sh --check` regenerates it and compares, byte for byte): the
bytes of a static executable that GNU ld linked, with a link map, from
the compiled unit of `CompiledLoadedTests` (`void g(void); void f(void)
{{ g(); }}`, unit tag `u`) and the foreign startup code
`tests/handoff-fixtures/handoff-image/start.s`, with `objdump`'s listing of it;
the same for a position-independent executable (`ET_DYN`, with a program
interpreter; the `pie` definitions, issue #1179) that GNU ld linked from
the same two objects; the map and the two input objects; the unit's assembly as the driver
writes it, with its lean-cc unit note (`UnitRecord.noteAsm`,
`scripts/HandoffCommonsImageEmit.lean`); and the driver's evidence of the
link (`CheckImage.commonInputs`: the input witness and the replayed
object), with the unit replayed from its record and object
(`ReplaySrc.record`), as `lean-cc`'s checked link collects it for a link
with commons of ours. The
unit has no common: the fixture shows that the common check's hypotheses
can be met, not a common (issue #1167; a real common's fixture is
#1077's). Nothing runs either image. `HandoffCommonsTests` checks it, by
evaluation.

The tools (`tests/handoff-fixtures/handoff-commons-image/versions.txt`):

```
{toolv}
```
-/

namespace VerifiedCC.HandoffCommonsImage

open VerifiedCC.Target

/-- The image's bytes, in hex. -/
def imageHex : String :=
  "{hex_rows(b)}"

/-- The image. -/
def imageBytes : ByteArray := HandoffImage.ofHex imageHex

/-- The sha256 of `imageBytes`, as `regen.sh` recorded it. -/
def imageSha256 : String := "{sha}"

/-- The file offset of the compiled `f`'s first byte in `imageBytes`. -/
def fOffset : Nat := {foff}

/-- The address of the compiled `f`'s first byte (its symbol's value). -/
def fAddr : Nat := {faddr}

/-- `objdump -d -z -w --insn-width=16` of the image (`Disasm.listingArgs`),
in the C locale. -/
def listing : String := "{lean_str(listing)}"

/-- The link's map (`ld -Map`), which names its inputs relative to the
link directory. -/
def mapText : String := "{lean_str(mapText)}"

/-- The link's input object `start.o`, in hex. -/
def startObjHex : String :=
  "{hex_rows(rd("start.o"))}"

/-- The link's input object `u.o`, in hex. -/
def unitObjHex : String :=
  "{hex_rows(rd("u.o"))}"

/-- The unit's assembly, as the driver writes it, with its note. -/
def unitAsm : String := "{lean_str(asm)}"

/-- The input witness the driver collected (`CheckImage.commonInputs`). -/
def witness : CommonEvidence.InputWitness :=
  {w}

/-- The unit's replayed object the driver read back (`CheckImage.commonInputs`). -/
def unitObjs : List ImageCommons.UnitObj :=
  {objs}

/-! ## The position-independent executable (issue #1179) -/

/-- The PIE's bytes, in hex. -/
def pieImageHex : String :=
  "{hex_rows(pb)}"

/-- The PIE. -/
def pieImageBytes : ByteArray := HandoffImage.ofHex pieImageHex

/-- The sha256 of `pieImageBytes`, as `regen.sh` recorded it. -/
def pieImageSha256 : String := "{psha}"

/-- The file offset of the compiled `f`'s first byte in `pieImageBytes`. -/
def pieFOffset : Nat := {pfoff}

/-- The link address of the compiled `f`'s first byte in the PIE. -/
def pieFAddr : Nat := {pfaddr}

/-- `objdump -d -z -w --insn-width=16` of the PIE, in the C locale. -/
def pieListing : String := "{lean_str(pieListing)}"

/-- The PIE link's map; its inputs are `startObjHex` and `unitObjHex`. -/
def pieMapText : String := "{lean_str(pieMap)}"

/-- The input witness the driver collected for the PIE link. -/
def pieWitness : CommonEvidence.InputWitness :=
  {pw}

/-- The unit's replayed object the driver read back for the PIE link. -/
def pieUnitObjs : List ImageCommons.UnitObj :=
  {pobjs}

end VerifiedCC.HandoffCommonsImage
""")
with open(vers + ".tmp", "w") as f:
    f.write(toolv + "\n" + f"sha256 of the image: {sha}\nsize of the image: {len(b)} bytes\n" +
            f"sha256 of the PIE: {psha}\nsize of the PIE: {len(pb)} bytes\n")
os.replace(out + ".tmp", out)
os.replace(vers + ".tmp", vers)
