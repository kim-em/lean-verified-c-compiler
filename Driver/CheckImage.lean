/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Target.ImageUnits
import Driver.CUnit
import Driver.CLinkCheck
import Driver.ImageCert
import Driver.DebugRead
import Driver.CommonEvidence
import VerifiedCC.Target.ImageCommons

/-!
# The linked-image check in the driver (PLAN.md, *Testing*, item 6)

The check is part of the delivery path: `postLink` runs after a link the
driver performs of C units it compiled in the same invocation, on the
linked file, with those units, the foreign functions their prototyped
declarations name (`CUnit.foreignOf`) and their source interface
(`CUnit.ifaceOfTagged`), and fails the build when the image does not
match (`ImageCheck.checkFile`, which reads the file's code back with the
asm library's decoder and with `objdump`, the independent disassembler,
whose listing `listing` gets). The driver links freestanding C
(`-nostdlib`) statically without PIE (`-static -no-pie`) with its own
startup code (`Driver.startupAsm`, whose return site is
`defaultEnvRet`), and C with the host C library against the shared
library with eager binding (`dynLinkFlags`: `-Wl,-z,now`), a PIE or not
as gcc's own default gives it (`Driver.hostLinkArgs` adds neither
`-pie` nor `-no-pie`; a user's `-pie` or `-no-pie` selects the kind,
also checked),
both keeping the relocations (`-Wl,--emit-relocs`) and the symbol table.
Without `--env-ret`, the environment's return label is `__vcc_env_ret`
if the image defines it, else `_fini` for a shared object, else the
startup symbol (`envRetFor`). A link
the check cannot read (a user's `-static` with the C library, or lazy
binding, `-Wl,-z,lazy`) gets a note instead (`Driver/Main.lean`;
docs/TRUST.md records this temporary deviation from PLAN.md).

The check also runs on its own, on a file linked by hand, against
registered units (`ImageUnits.registry`):

```
lean-cc --check-image=FILE [--unit=NAME... | [[-O<level>]... --c-unit=FILE.c]... [-fcommon | -fno-common]... | --loader-only | --ast-record=REC... [--certificate=CERT]]
        [--foreign=NAME:N[+M][:sse|:int]]... [--env-ret=LABEL]
        [--start=SYMBOL] [--objdump=CMD] [--link-map=MAP] [--link-dir=DIR] [--loader=glibc|musl]
        [-DNAME[=VALUE] | -UNAME | -IDIR | -include FILE | -std=STD | -w]...
        [-fpie | -fPIE | -fpic | -fPIC | -fno-pie | -fno-PIE | -fno-pic | -fno-PIC]... [-fvisibility=hidden | -fvisibility=default]
lean-cc --emit-unit=NAME [-o FILE]
lean-cc --emit-c-unit=FILE.c [-o FILE] [-fpie | -fPIE | -fpic | -fPIC | -fno-pie | -fno-PIE | -fno-pic | -fno-PIC]...
        [-fvisibility=hidden | -fvisibility=default] [-fcommon | -fno-common]... [-O<level>]
```

The `--foreign` contracts (`parseForeign`) are read by the full model
check only: `--loader-only` parses them and checks none.

`--loader=` names the dynamic loader the image is checked for
(`Elf.Loader`; default `glibc`): with `musl`, a dynamically linked
executable must name musl's interpreter `/lib/ld-musl-x86_64.so.1`
(`Elf.Loader.interp`), and a dynamically linked file is refused with a
version table or count, an `R_X86_64_COPY`, no `DT_GNU_HASH` or `DT_HASH`
table, a name musl's lookup finds otherwise than the reader's walk, or
a name whose first entry is undefined with a nonzero value
(`Elf.File.dynamicErrors`, `Elf.File.muslLookupDiffers`; docs/TRUST.md,
*musl's dynamic loader*). The option chooses which loader's facts apply;
the file never does.

When a unit contributes a common symbol (`ImageCommons.ourCommonNames`),
the check is the common-aware one (`checkPathWith`,
docs/design/COMMON-EVIDENCE.md): `--link-map` names the link's GNU ld
map, and `--link-dir` the directory the link ran in, against which the
map's relative input paths are read (default: the current directory).
Without `--link-map` such a check is refused (`commonNoMap`), and with a
registered `--unit`, which has no source, too (`commonRegistered`,
first). The driver's own checked links pass their private map.

`--emit-c-unit` prints the verified pipeline's output on a C file
(`Driver/CUnit.lean`: `compileUnit` on the frontend's unit), or fails
with the reason it cannot be compiled; `--c-unit=FILE.c` checks the
image against that compiled unit (`CUnit.unitOfObj`: its sections,
symbols, writable objects, hidden symbols and volatile-access table, the
last carried unchecked), as `postLink` does with the units the
driver compiles. The frontend options given (`frontendArg`: `-D`, `-U`,
`-I`, `-include`, `-std`, `-w`, `-pthread`, the code-model flags
`pieArgs`, the visibility flags `visArgs`, the stack-clash flags
`stackClashArgs` and the common-symbol flags `commonArgs`, wherever they
appear; without a code-model flag, the host gcc's default; without a
visibility flag, the default visibility; without a stack-clash flag, no
dynamic-allocation gate (`CUnit.dynAllocGate`); without a common-symbol
flag, `-fno-common`; each
applies to every `--c-unit`, while a check from the unit records takes
each unit's own from its note) replay the units' compilation: every `--c-unit` is elaborated with the frontend options, and emitted with the visibility flag, as the driver
elaborated it (a unit compiled with `-DVAL=2` is checked with `-DVAL=2`).
An optimisation level (`levelArgs`: `-O`, `-O0`, `-O1`, `-O2`, `-O3`,
`-Os`, `-Og`) applies to every `--c-unit` after it, up to the next level
(the units of one image may be compiled at different levels, and each is
recompiled at its own); of consecutive levels the last applies (`-O1
-O0 --c-unit=a.c` checks `a.c` at `-O0`); without one, a unit is compiled
at `-O0`, the driver's default. Only a level after the last `--c-unit`,
or a level with no `--c-unit` at all, is refused.

Without `--unit`, `--c-unit` or `--loader-only`, the units are those
whose records the image carries (`UnitRecord`: every object lean-cc
writes records its unit, and the linker keeps the records of what it
links), each recompiled as it was compiled: a source unit from its
source (`CUnit.compileRecorded`), a frozen unit from its AST record,
given with `--ast-record=` (`sidecarOf`), never from source; with
`--certificate=`, every unit note the image carries is a frozen one (an
object without a note is foreign, as without it), and the kept ones, in the
image's note order, are compared with the certificate's
(`ImageCert.check`; docs/LVCC-COMPILE.md, *Checking an image of frozen
units*).
A unit the link discarded whole (`--gc-sections`; `ImageCheck.discards`),
established with a retained local anchor as the witness that the
image's local symbols were not
stripped, is named by its record on standard output (`discardedLine`)
and left out of the check, which runs over the units the link kept. A
unit it kept part of is refused (the established discards are still
listed). A link that seems to have discarded every unit, or some with no
witness, is refused, its units named on standard error and none on
standard output (docs/DRIVER.md, *Units the link discarded*).

The mode option comes first (`Driver/Main.lean` looks only there, so a
value of another option, such as `-o --emit-unit=x`, never selects a
mode). `--check-image` exits with status 0 when the image passes and 1
with every problem listed otherwise; `--emit-unit` prints a registered
unit as GNU `as` source. Without a unit with code or data (a `--unit`, a
`--c-unit` or a record) every allocated byte would be foreign, so the
comparisons with the model would be vacuous: the check then refuses to
run unless `--loader-only` asks for the loader's view alone (PR 18's first review: `ImageCheck.loaderProblems`, which builds no
model and runs no disassembler, so it needs neither `objdump` nor an
environment return label; PR 18's third review). `--start` names the
startup symbol the entry point must be (`--start=` for no startup
contract; without the option, `_start` for an executable and none for a
shared object, `startFor`). `--objdump` names the disassembler (default `objdump`, or
`$VCC_OBJDUMP`); the tests use it to substitute a wrong one.
-/

namespace Driver.CheckImage

open VerifiedCC.Target.ImageCheck

/-- The label of the return address the startup code's call to `main`
leaves (the environment's return, `Image.envRet`) unless `--env-ret`
names another. -/
def defaultEnvRet : String := "__vcc_env_ret"

/-- The startup symbol, where the loader enters the program (`e_entry`),
unless `--start` names another. -/
def defaultStart : String := "_start"

/-- The environment's return label of a shared object, a placeholder:
`crti.o`'s `_fini`, foreign code of the ordinary GCC link with its start
files (`-nostartfiles` leaves it out; `--env-ret` then names a foreign
code label the image has).
The check needs some foreign code label (`ImageCheck.model`,
`Link.link`, and `BoundaryAddrs.extRet`, which it checks for a shared
object as for an executable); the guarantee a shared object will have
(PR 5's) does not read it, since each call in has its own return address
(docs/design/CODE-MODELS.md, section 10, *The environment's return
label*). -/
def sharedEnvRet : String := "_fini"

/-- The independent disassembler: `$VCC_OBJDUMP`, else `objdump`. -/
def defaultObjdump : IO String := do
  return (← IO.getEnv "VCC_OBJDUMP").getD "objdump"

/-- `objdump`'s listing of the file (`Disasm.listingArgs`), or why there
is none. -/
def listing (objdump path : String) : IO (Except String String) := do
  try
    -- The C locale: `Disasm.parseListing` reads objdump's English headings
    -- (PR 18's second review).
    let r ← IO.Process.output
      { cmd := objdump, args := VerifiedCC.Target.Disasm.listingArgs path,
        env := #[("LC_ALL", some "C"), ("LANG", some "C"), ("LANGUAGE", none)] }
    if r.exitCode == 0 then return .ok r.stdout
    return .error s!"{objdump} exited with status {r.exitCode}: {r.stderr.trimAscii}"
  catch e => return .error s!"cannot run {objdump}: {e}"

/-! ## Dynamically linked images (lane D)

A link against the shared C library (`libc.so.6`) is checked like a
static one (`Elf.File.dynamicErrors`, docs/design/LINKING.md,
*Dynamically linked executables*). Two driver choices go with it, kept
here, apart from the link itself (`Driver/Build.lean`): -/

/-- The link flags the check needs of a link against the shared C
library: eager binding (the reader covers only `-z now`) and the
relocations kept. The kind is gcc's own default with the link's
options (`Driver.hostLinkArgs`): the check reads a PIE at its link addresses,
and `PieTransfer.checkFile_nil_at` carries the result to the load bias,
and an `ET_EXEC` as linked (docs/design/CODE-MODELS.md, section 6). -/
def dynLinkFlags : List String := ["-Wl,-z,now", "-Wl,--emit-relocs"]

/-- **The environment's return label** of the image parsed as `p`: `envRet` if one
is given (`--env-ret`), else `__vcc_env_ret` if the image defines it (the
tests' startup file), else for a shared object `_fini`
(`sharedEnvRet`), else the startup symbol `start` (`startFor`; `_start`
if none). With glibc's startup code, `main`'s caller is
`__libc_start_call_main`, whose return site has no symbol (and, linked
against `libc.so.6`, is outside the image). The label is sound to choose
freely: the milestone-3 semantics (`Open.lts`, `Open.closedLTS`) never
uses `Image.envRet` (a call in returns to an address of the
environment's choice, `Open.ForeignRet`); the label only has to satisfy
the loader assumption's `X64.Boundary` (a foreign code label with no
instruction of ours, not a foreign function's or an export's address),
which `ImageCheck.model` and `boundaryProblems` check of it. `p` is the
image's `Elf.parse` result (`checkPath` shares it with `startFor`). -/
def envRetOf (p : VerifiedCC.Target.Elf.R VerifiedCC.Target.Elf.File) (envRet : Option String)
    (start : Option String) : String :=
  match envRet with
  | some l => l
  | none =>
    let (defined, shared) := match p with
      | .ok f => (f.definedSymbols.any (·.name == defaultEnvRet), f.isShared)
      | .error _ => (true, false)
    if defined then defaultEnvRet else if shared then sharedEnvRet else start.getD defaultStart

/-- `listing` of the file `path`, or, with its bytes read already (`b`),
of a private copy of them in a directory `scratch` makes (the driver's
`mkTempDir`, with its `TMPDIR` fallback; #467's fifth review), removed
after, so that the disassembler sees the bytes the check reads (#467's
third review). -/
def listingOf (objdump path : String) : Option (ByteArray × IO String) → IO (Except String String)
  | none => listing objdump path
  | some (b, scratch) => do
    let dir ← scratch
    try
      let tmp := dir ++ "/image"
      CUnit.writeFileChecked tmp b
      listing objdump tmp
    finally
      IO.FS.removeDirAll dir

/-- `envRetOf` of the image `b`. -/
def envRetFor (b : ByteArray) (envRet : Option String) (start : Option String) : String :=
  envRetOf (VerifiedCC.Target.Elf.parse b) envRet start

/-- **The startup symbol** of the image parsed as `p` (`Elf.parse`'s
result: `checkPath` shares it with `envRetOf`, and `checkFile` parses the
bytes again; `--loader-only` shares it with the check), from the
`--start` option `opt` (`none`: no `--start`; `some none`: `--start=`, no
startup contract; `some (some l)`: `--start=l`). Without the option, an
executable's is `_start` (`defaultStart`), and a shared object, which has
no startup symbol and no single return address
(docs/design/CODE-MODELS.md, section 10), has none; a startup symbol
asked of a shared object, `_start` included, is kept, for the check to
refuse (`ImageCheck.sharedStartProblems`). -/
def startFor (p : VerifiedCC.Target.Elf.R VerifiedCC.Target.Elf.File) (opt : Option (Option String)) :
    Option String :=
  match opt with
  | some s => s
  | none =>
    match p with
    | .ok f => if f.isShared then none else some defaultStart
    | .error _ => some defaultStart

/-! ## Links with our commons (docs/design/COMMON-EVIDENCE.md, sections 2, 5.6 and 5.7)

When a unit contributes a common symbol (`ImageCommons.ourCommonNames`
nonempty), the check is `ImageCommons.checkFileCommons`, which reads,
beside the image, the link's input witness (`CommonEvidence.collectWitness`,
from GNU ld's map) and each unit's replayed object (`UnitObj`): the
replayed program printed as the compile prints it (`replayAsm`) and
assembled by the driver's own assembler (`assembleUnitObj`). The legacy
`ImageCheck.checkFile` refuses such units (`commonEntry`); a link
without a common of ours is checked by it as before. -/

/-- Where a unit's replayed object comes from, for a link with our
commons: a unit replayed from its record (a source record or a frozen
note: the record path, the driver's checked link) or compiled in the
invocation with that record; an explicit `--c-unit`, which has no record
and is identified by its tag (section 4); a structural fixture's own
assembly (the tests, `runWith`); or a registered `--unit`, which has no
source and is refused (`commonRegistered`). -/
inductive ReplaySrc where
  | record (record : String) (ob : VerifiedCC.Backend.X64.Obj)
  | explicit (tag : String) (ob : VerifiedCC.Backend.X64.Obj)
  | asm (text : String)
  | registered

/-- What `checkFileCommons` reads beside the image: the input witness and
the kept units' replayed objects, in unit order; or the problems that
stop the check before it runs (`commonInputs`). -/
abbrev CommonInputs :=
  Except (List Problem) (VerifiedCC.Target.CommonEvidence.InputWitness × List VerifiedCC.Target.ImageCommons.UnitObj)

/-- Whether `r` is a frozen unit's note (`UnitRecord.FrozenNote`), as the
driver tells it from a source record. -/
def frozenNote (r : String) : Bool :=
  r == UnitRecord.frozenVersion || r.startsWith (UnitRecord.frozenVersion ++ "\x00")

/-- **The replayed unit's assembly**, printed as the compile printed it:
the program's text (`Obj.asm.print`, `CUnit.emitText`), preceded for a
source unit by its `.file 0` line (`CUnit.file0Asm` of its record, as
`compileToAsm` writes it) and followed by its record's note
(`UnitRecord.noteAsm`), as the compile (`compileToAsm`) and the frozen
compile (`--compile-frozen`) append it. Not `CompiledUnit.asm`, whose
program prints a common as a label. -/
def replayAsm (record : String) (ob : VerifiedCC.Backend.X64.Obj) : Except String String :=
  if frozenNote record then .ok (ob.asm.print ++ UnitRecord.noteAsm record)
  else (UnitRecord.decode record).map fun d => CUnit.file0Asm d ob.asm.files ++ ob.asm.print ++ UnitRecord.noteAsm record

/-- **A unit's replayed object** (`UnitObj`): the assembly `text`
assembled by the driver's own assembler (`gcc -c -x assembler`, as for
the startup object) into a private directory `scratch` makes, removed
after, and read back: its sections and symbol rows
(`CommonEvidence.readRelObj`) and its one lean-cc unit note. Nothing
assumes this assembler is the compile's: `UnitIdentity` compares the
tables with the link's input, and a difference refuses the image. -/
def assembleUnitObj (scratch : IO String) (text : String) :
    IO (Except String VerifiedCC.Target.ImageCommons.UnitObj) := do
  let dir ← scratch
  try
    CUnit.writeFileChecked (dir ++ "/unit.s") text.toUTF8
    let r ← IO.Process.output { cmd := "gcc", args := #["-c", "-x", "assembler", dir ++ "/unit.s", "-o", dir ++ "/unit.o"] }
    if r.exitCode != 0 then
      return .error s!"the driver's assembler (gcc -c -x assembler) refused its replayed assembly: {r.stderr.trimAscii}"
    let b ← IO.FS.readBinFile (dir ++ "/unit.o")
    match Driver.CommonEvidence.readRelObj b, UnitRecord.notesOfElf b with
    | .error e, _ => return .error s!"its replayed object cannot be read: {e}"
    | _, .error e => return .error s!"its replayed object's notes cannot be read: {e}"
    | .ok (secs, syms), .ok [note] => return .ok { note, secs, syms }
    | .ok _, .ok ns => return .error s!"its replayed object carries {ns.length} lean-cc unit notes, not one"
  finally
    IO.FS.removeDirAll dir

/-- The record of an explicit `--c-unit` of tag `tag` (section 4: such a
unit has no record, and its input is the one whose note has its tag): the
one distinct source record among the witness's inputs' notes with that
tag, or why there is none. -/
def explicitRecord (w : VerifiedCC.Target.CommonEvidence.InputWitness) (tag : String) : Except String String :=
  let rs := ((w.inputs.flatMap (·.notes)).filter fun r =>
    !frozenNote r && (UnitRecord.decode r).toOption.any (·.tag == tag)).eraseDups
  match rs with
  | [r] => .ok r
  | [] => .error s!"no selected input carries a unit record with its tag {tag}"
  | _ => .error s!"{rs.length} different unit records among the selected inputs have its tag {tag}"

/-- **The evidence of a link with our commons** (`CommonInputs`), for
the units `units` (each with where its replayed object comes from), the
image's bytes `b`, the text of the link's map (`mapText`; `none`: no
`--link-map`) and the directory the link ran in (`linkDir`). In order:
a registered unit (`commonRegistered`, one per such unit: it has no
source; this precedes the map's absence); no map (`commonNoMap`); the
image's parse and its dynamic refusals (`ImageCommons.dynProblems`:
`commonShared`, `commonDynamic`, `commonCopy`, before any map row or
replay is read); the
witness (`CommonEvidence.collectWitness`; a map line it cannot read is
`commonMapUnreadable`, an input it cannot read or identify
`commonInputUnknown`); then each unit's replayed object
(`assembleUnitObj`; a replay that cannot be printed or assembled, or an
explicit unit with no record of its tag, is `commonUnitInput`). -/
def commonInputs (units : List (CompiledUnit × ReplaySrc)) (b : ByteArray) (mapText : Option String)
    (linkDir : Option String) (scratch : IO String) : IO CommonInputs := do
  let regs := units.filterMap fun (u, s) => match s with
    | .registered => some u.name
    | _ => none
  unless regs.isEmpty do return .error (regs.map .commonRegistered)
  let some text := mapText | return .error [.commonNoMap]
  let f ← match VerifiedCC.Target.Elf.parse b with
    | .ok f => pure f
    | .error e => return .error [.elf e]
  -- The parsed image's dynamic refusals (section 6), before the map and
  -- the replays are read: a map or replay error does not mask them.
  let dyn := VerifiedCC.Target.ImageCommons.dynProblems f
    (VerifiedCC.Target.ImageCommons.ourCommonNames (units.map (·.1)))
  unless dyn.isEmpty do return .error dyn
  let w ← match ← Driver.CommonEvidence.collectWitness text linkDir f with
    | .ok w => pure w
    | .error (.map m) => return .error [.commonMapUnreadable m]
    | .error (.input m) => return .error [.commonInputUnknown m]
  let mut objs : Array VerifiedCC.Target.ImageCommons.UnitObj := #[]
  for (u, src) in units do
    let text ← match src with
      | .record r ob => pure (replayAsm r ob)
      | .explicit tag ob => pure (explicitRecord w tag >>= (replayAsm · ob))
      | .asm t => pure (.ok t)
      | .registered => pure (.error "a registered unit")
    let text ← match text with
      | .ok t => pure t
      | .error e => return .error [.commonUnitInput u.name e]
    match ← assembleUnitObj scratch text with
    | .ok o => objs := objs.push o
    | .error e => return .error [.commonUnitInput u.name e]
  return .ok (w, objs.toList)

/-- **The common-aware discard classification** (section 5.6) of the
units `units`, all of them, before any is filtered out, in an image with
the symbol tables `syms` and `dynsyms` (`ImageCheck.discardsOf`'s):
anchored retention is decided as `ImageCheck.discards` decides it, on
each unit's pieces and regular definitions only (a common definition is
left out of `unitDiscarded`'s lookup, so a unit whose code is collected
while its merged common survives is not `discardDefined`; a common-only
unit, with no pieces, is kept); a unit so discarded whole that has a
common definition is refused (`commonDiscardedUnit`, before the other
problems), since its request took part in the link's resolution, and is
not flagged. The retention of each common is the common check's
(`commonDiscarded`, `commonAllocation`). -/
def commonDiscardsOf (hasSymtab : Bool) (syms dynsyms : List VerifiedCC.Target.Elf.Symbol) (units : List CompiledUnit)
    (copies : List Nat := []) : List Bool × List Problem :=
  let common (u : CompiledUnit) := u.defs.any (·.form != .regular)
  let (ds, ps) := discardsOf hasSymtab syms dynsyms
    (units.map fun u => { u with defs := u.defs.filter (·.form == .regular) }) copies
  let gone := ((units.zip ds).filter fun (u, d) => d && common u).map (·.1.name)
  ((units.zip ds).map fun (u, d) => d && !common u, gone.map .commonDiscardedUnit ++ ps)

/-- `commonDiscardsOf` the file's symbol tables, as `ImageCheck.discards`. -/
def commonDiscards (f : VerifiedCC.Target.Elf.File) (units : List CompiledUnit) (copies : List Nat := []) :
    List Bool × List Problem :=
  commonDiscardsOf f.hasSymtab f.definedSymbols f.dynsyms units copies

/-- **A link outside the check's scope with a unit that has a common**
(settled item 22): the refusal of the final link `out`, outside the
linked-image check's scope for the reason `why` (`uncheckedReason`: lazy
binding, `-static` with the C library), when one of its units `units`
(compiled in the invocation, or replayed from the image's records) has a
common-form definition: such a unit is checked or refused, never only
noted. `none` when no unit has one, and the link gets its note as
before. -/
def uncheckedCommonRefusal (out why : String) (units : List CompiledUnit) : Option String :=
  units.findSome? fun u => (u.defs.find? (·.form != .regular)).map fun d =>
    s!"lean-cc: {out}: the lean-cc unit {u.name} has a common definition ({d.name}), and the link is outside the linked-image check's scope ({why}): a link with a unit that contributes a common symbol is checked or refused, never only noted; link it in the check's scope (with -z now, and without -static)"

/-- Whether the relocatable object `b`'s symbol table has a common row
(`SHN_COMMON` or `SHN_X86_64_LCOMMON`, read by `CommonEvidence.readRelObj`),
or `none` when it cannot be read: the pre-scan's verdict on a record's
owner for a link outside the check's scope (`UnitRecord.prescan`'s
`walk`; settled item 23). An object with no `SHT_SYMTAB` section (one
`objcopy --strip-all` made, which keeps the record) has no table to read,
so `none`, not "no common row": `readRelObj` reads no rows from it, and
its section list says why (#1115's sixth review). -/
def commonRowsOf (b : ByteArray) : Option Bool :=
  match Driver.CommonEvidence.readRelObj b with
  | .ok (secs, syms) =>
    if secs.any (·.type == 2) then some (syms.any fun s => s.place matches .common ..) else none
  | .error _ => none

/-- **`commonUnchecked`** (settled items 22 and 23): the refusal of the
final link `out`, outside the check's scope for the reason `why`, whose
recorded unit `unit` cannot be replayed (`e`), judged by its owners'
verdicts `owners` (`commonRowsOf` of each object the pre-scan found
carrying its record; `none`, a table that cannot be read or a note with
no object): refused when an owner has a common row, when one's table
cannot be read, or when there is no owner; `none` (the link's note, as
before) when every owner was read and has no common row. `unsure`, when
given, says why owners the link may not have included are judged too
(settled item 25 (d): a link with no map the driver can read). -/
def uncheckedOwnersRefusal (out why unit e : String) (owners : List (Option Bool))
    (unsure : Option String := none) : Option String :=
  let what := if owners.isEmpty then some "no object of the link's inputs carrying its record was read"
    else if owners.any (· == some true) then some "an object carrying its record has a common symbol"
    else if owners.any (· == none) then some "the symbol table of an object carrying its record cannot be read, or its record is in assembly this link assembles"
    else none
  what.map fun w =>
    s!"lean-cc: {out}: commonUnchecked: the link is outside the linked-image check's scope ({why}), and the lean-cc unit {unit} it includes cannot be replayed ({e}), and {w}{(unsure.map (", " ++ ·)).getD ""}, so it may contribute a common symbol; a link that may hold a unit with a common symbol is checked or refused, never only noted"

/-- What replaying one record of a link outside the check's scope gave:
its unit, or the name of the unit and why it cannot be replayed. -/
inductive UncheckedReplay where
  | unit (u : CompiledUnit)
  | failed (unit e : String)

/-- **The verdict on a link outside the check's scope** (settled items
22, 23 and 25 of #1068): the refusal of the final link `out`, for the
reason `why`, with the units `here` compiled in the invocation and the
records `recs` of the inputs the link included, each with the verdicts
on the objects carrying it and why some of them are judged though the
link may not have included them (`uncheckedOwnersRefusal`), or `none`
(its note). Each record is replayed by `replay`: a unit that replays is
judged with `here` (`uncheckedCommonRefusal`); one that fails, or whose
replay throws, is judged by its owners. -/
def uncheckedVerdict (out why : String) (here : List CompiledUnit)
    (recs : List (String × List (Option Bool) × Option String)) (replay : String → IO UncheckedReplay) :
    IO (Option String) := do
  let mut seen := here.toArray
  for (r, owners, unsure) in recs do
    let res ← try replay r catch ex => pure (.failed (UnitRecord.recordName r) s!"its replay failed: {ex}")
    match res with
    | .unit u => seen := seen.push u
    | .failed unit e =>
      if let some m := uncheckedOwnersRefusal out why unit e owners unsure then return some m
  return uncheckedCommonRefusal out why seen.toList

/-- `checkPath`, with the image and model a link with our commons was
accepted with (`ImageCommons.checkFileCommonsWith`'s, from the run that
gave the verdict, `checkFileCommons_accepted`; `none` for any other
link). When a unit
contributes a common (`ourCommonNames units` nonempty) the check is
`checkFileCommons`, with the evidence `commons` (`commonInputs`; none
given: `commonNoMap`); otherwise it is `checkFile`, as before. -/
def checkPathWith (path : String) (units : List CompiledUnit) (foreign : List ForeignFn) (envRet : Option String)
    (start : Option (Option String)) (objdump : String) (iface : Option VerifiedCC.Target.Open.Iface := none)
    (protos : List ForeignFn := []) (snapshot : Option (ByteArray × IO String) := none)
    (commons : Option CommonInputs := none) (ld : VerifiedCC.Target.Elf.Loader := .glibc) :
    IO (List String × Option (VerifiedCC.Target.Elf.File × VerifiedCC.Target.Link.Linked)) := do
  let b ← match snapshot with
    | some (b, _) => pure b
    | none => IO.FS.readBinFile path
  -- One parse for both choices (the check parses the image itself).
  let p := VerifiedCC.Target.Elf.parse b
  let start := startFor p start
  let envRet := envRetOf p envRet start
  let (lst, err) := match ← listingOf objdump path snapshot with
    | .ok s => (s, [])
    | .error e => ("", [s!"independent disassembler: {e}"])
  if (VerifiedCC.Target.ImageCommons.ourCommonNames units).isEmpty then
    return (err ++ (checkFile b lst units foreign envRet start iface protos ld).map toString, none)
  match commons.getD (.error [.commonNoMap]) with
  | .error ps => return (err ++ ps.map toString, none)
  | .ok (w, objs) =>
    let (ps, acc) := VerifiedCC.Target.ImageCommons.checkFileCommonsWith b lst units foreign envRet start iface protos w objs ld
    return (err ++ ps.map toString, if err.isEmpty then acc else none)

/-- Check the linked file `path`, with the `--start` option `start`
(`startFor`); the problems, as lines. Without a
listing the independent comparison cannot run, and that is a problem.
Without an environment return label, `envRetFor` chooses one. -/
def checkPath (path : String) (units : List CompiledUnit) (foreign : List ForeignFn) (envRet : Option String)
    (start : Option (Option String)) (objdump : String) (iface : Option VerifiedCC.Target.Open.Iface := none)
    (protos : List ForeignFn := []) (snapshot : Option (ByteArray × IO String) := none)
    (commons : Option CommonInputs := none) (ld : VerifiedCC.Target.Elf.Loader := .glibc) : IO (List String) :=
  (·.1) <$> checkPathWith path units foreign envRet start objdump iface protos snapshot commons ld

/-- Is the image `b` a dynamically linked non-PIE executable (`ET_EXEC`
with a dynamic section, without `DF_1_PIE`)? Its C units' addresses of a
function none of them defines are refused (`FnAddr.linkNoPieRefusal`).
An image that does not parse is not, nor is a PIE GNU ld linked at a
fixed address (`ET_EXEC` with `DF_1_PIE`, `-pie -Wl,-Ttext-segment=`):
the check refuses each with its own diagnostic. -/
def dynamicNonPie (b : ByteArray) : Bool :=
  match VerifiedCC.Target.Elf.parse b with
  | .ok f => f.header.type == VerifiedCC.Target.Elf.ET_EXEC && !f.dynamic.isEmpty &&
      ((f.tag 0x6ffffffb).getD 0) &&& VerifiedCC.Target.Elf.File.DF_1_PIE == 0
  | .error _ => false

/-- Might the image `b` be a dynamically linked non-PIE executable, for
a link outside the check's scope, where no check refuses what this
does not see (`Driver/Main.lean`'s `-z lazy` guard)? Conservative: yes
unless the image parses and is a shared object or PIE (`ET_DYN`), or an
`ET_EXEC` with neither a program interpreter nor a dynamic segment
(`PT_INTERP`, `PT_DYNAMIC`: a static link), or one whose dynamic
section says `DF_1_PIE`. The ELF reader reads the dynamic table through
its section (`SHT_DYNAMIC`), so for an image without section headers
(`-z nosectionheader`), whose `PT_DYNAMIC` segment still holds the
table, it cannot recover `DF_1_PIE`, and such an `ET_EXEC` counts. -/
def mayBeDynamicNonPie (b : ByteArray) : Bool :=
  match VerifiedCC.Target.Elf.parse b with
  | .ok f => f.header.type == VerifiedCC.Target.Elf.ET_EXEC &&
      f.segments.any (fun g => g.type == VerifiedCC.Target.Elf.PT_INTERP || g.type == VerifiedCC.Target.Elf.PT_DYNAMIC) &&
      ((f.tag 0x6ffffffb).getD 0) &&& VerifiedCC.Target.Elf.File.DF_1_PIE == 0
  | .error _ => true

/-- Does the image `b` bind the executable's references to the symbol `s`
to a definition of its own, for a link outside the check's scope
(`Driver/Main.lean`'s `-z lazy` guard)? Not if its dynamic symbol table
holds `s` undefined (a shared library may supply it at load time: no input
the link kept defines it, even one whose unit note the image holds, as a
partial link that dropped its code leaves), nor the name `--wrap=s`
redirects an undefined reference to (`__wrap_s`), nor, for `__real_s`,
`s`. Conservative: not if the image does not parse or has no dynamic
symbol table the reader finds (`-z nosectionheader`). -/
def dynBound (b : ByteArray) : String → Bool :=
  match VerifiedCC.Target.Elf.parse b with
  | .ok f =>
    if f.dynsymSection.isNone then fun _ => false else
    let u : Std.HashSet String := Std.HashSet.ofList
      ((f.dynsyms.filter fun d => d.index != 0 && !d.defined).map (·.name))
    fun s => !(u.contains s || u.contains ("__wrap_" ++ s) || (s.startsWith "__real_" && u.contains (s.drop 7).toString))
  | .error _ => fun _ => false

/-- Is the image `b` a shared object (`Elf.File.isShared`, without
`DF_1_PIE`)? Its C units' addresses of a function with external linkage
are refused (`FnAddr.sharedRefusal`). An image that does not parse is
not, nor is a static PIE (`DF_1_PIE` without a program interpreter): the
check refuses each with its own diagnostic. -/
def sharedImage (b : ByteArray) : Bool :=
  match VerifiedCC.Target.Elf.parse b with
  | .ok f => f.isShared && ((f.tag 0x6ffffffb).getD 0) &&& VerifiedCC.Target.Elf.File.DF_1_PIE == 0
  | .error _ => false

/-- The bytes of the driver's startup code (`Driver.startupAsm`) after
its `call main` (`e8` and a 32-bit displacement): `movl %eax, %edi`,
`movl $231, %eax` (`exit_group`), `syscall`, `hlt`. -/
def startTail : List Nat := [0x89, 0xc7, 0xb8, 0xe7, 0, 0, 0, 0x0f, 0x05, 0xf4]

/-- **The freestanding startup calls the checked `main`** (PR 21's seventh
review): the image check treats the startup code as the environment's,
so it does not see where its call resolves; a link with
`-Wl,--wrap=main` and a foreign `__wrap_main` (or a `--defsym`) would
make it call other code. In the image `b`, the startup symbol `start`'s
code must be the driver's startup (`call`, then `startTail`), the
environment's return label `envRet` its return site, and the call's
destination the address of `main` in the model of the image with our
`units` (`ImageCheck.model`, here `L`), inside a piece of ours. The
reason it is not, if any. -/
def startCallProblemOf (f : VerifiedCC.Target.Elf.File) (L : VerifiedCC.Target.Link.Linked) (envRet : String)
    (start : String := defaultStart) : Option String :=
  open VerifiedCC.Target in
  let globals (n : String) := f.definedSymbols.filter fun s => s.name == n && s.isGlobal
  match globals start, f.definedSymbols.filter (·.name == envRet) with
  | [st], [er] =>
    let a := st.value
    let tail := (List.range startTail.length).map fun i => f.readAddr (a + 5 + i) 1
    if f.readAddr a 1 != some 0xe8 || tail != startTail.map some then
      some s!"the startup symbol {start} is not the driver's startup code (call main, then exit with its result)"
    else if er.value != a + 5 then
      some s!"the environment's return label {envRet} is not the return site of {start}'s call"
    else
      let d := (f.readAddr (a + 1) 4).getD 0
      let dest := (a + 5 + d + (if d < 2 ^ 31 then 0 else 2 ^ 64 - 2 ^ 32)) % 2 ^ 64
      match L.addr "main" with
      | some m =>
        let m := m.toBitVec.toNat
        if dest != m then
          some s!"the startup code calls {Elf.hex dest}, not the compiled main at {Elf.hex m} (a --wrap=main or --defsym?)"
        else if !(L.pieces.any fun p => !p.foreign && p.base ≤ m && m < p.hi) then
          some "the startup code's main is not in a unit compiled here"
        else none
      | none => some "the model has no main"
  | _, _ => some s!"the startup symbol {start} or the return label {envRet} is not one symbol of the image"

/-- `startCallProblemOf` in the model of the image `b` with our `units`. -/
def startCallProblem (b : ByteArray) (units : List CompiledUnit) (foreign : List ForeignFn) (envRet : String)
    (start : String := defaultStart) : Option String :=
  open VerifiedCC.Target in
  match Elf.parse b >>= fun f => f.toRawImage.map (f, ·) with
  | .error e => some s!"the image cannot be read: {e}"
  | .ok (f, R) =>
    match model f R units foreign envRet with
    | .error _ => some "the image has no model of our units"
    | .ok (_, L) => startCallProblemOf f L envRet start

/-- `startCallProblem` of the linked file `path`. -/
def checkStartCall (path : String) (units : List CompiledUnit) (foreign : List ForeignFn) (display : String) :
    IO Unit := do
  let b ← IO.FS.readBinFile path
  if let some e := startCallProblem b units foreign (envRetFor b none (some defaultStart)) then
    throw (IO.userError s!"lean-cc: {display}: {e}")

/-- **The post-link step**: check the linked image `out` against the units
the verified backend compiled for it (and, given their source interface
`iface`, the fit of the foreign definitions of their declarations,
`ImageCheck.ifaceProblems`), and fail if it does not match. With
no verified units there is no model to check, and nothing is done (the
driver calls it only with units). `display` names the output in the
diagnostic (the driver checks its staged file, `Driver.build`). The
startup symbol is `start`, `none` for a shared object, which has none
(`ImageCheck.sharedStartProblems`; the driver's `-shared` link, milestone
6, PIC PR 6b). With units that contribute a common (`commons`, the
link's evidence, `commonInputs`), the check is `checkFileCommons`, and
its accepted image and model are returned, for the freestanding
start-call check (`startCallProblemOf`; docs/design/COMMON-EVIDENCE.md,
section 5.7); otherwise `none`. `snapshot`, the image's bytes read once
with the scratch directory for the disassembler's copy (`checkPath`'s),
is given with `commons`, so that the evidence, the listing and the
verdict are about one byte snapshot. -/
def postLink (out : String) (units : List CompiledUnit) (foreign : List ForeignFn)
    (iface : Option VerifiedCC.Target.Open.Iface := none) (protos : List ForeignFn := [])
    (envRet : Option String := none) (start : Option String := some defaultStart) (display : String := out)
    (commons : Option CommonInputs := none) (snapshot : Option (ByteArray × IO String) := none) :
    IO (Option (VerifiedCC.Target.Elf.File × VerifiedCC.Target.Link.Linked)) := do
  if units.isEmpty then return none
  let (ps, acc) ← checkPathWith out units foreign envRet (some start) (← defaultObjdump) iface protos snapshot commons
  unless ps.isEmpty do
    throw (IO.userError (String.intercalate "\n"
      (s!"lean-cc: {display}: the linked image does not match the compiled program:" :: ps.map ("  " ++ ·))))
  return acc

/-- The targets of a shared object's initialisers and finalisers, as
`ImageCheck.initFiniProblems` reads them: `DT_INIT`, `DT_FINI`, and each
entry of `DT_INIT_ARRAY` and `DT_FINI_ARRAY` (the addend of the one
`R_X86_64_RELATIVE` at it), each with its name. An entry without exactly
one such relocation has no target here; that check refuses it. -/
def initFiniTargets (f : VerifiedCC.Target.Elf.File) : List (String × Nat) :=
  let rels : Std.HashMap Nat (List Int) :=
    f.biasRelocs.foldr (fun x m => m.insert x.1 (x.2 :: m.getD x.1 [])) {}
  let single (t : Nat) (nm : String) := match f.tag t with
    | some a => [(nm, a)]
    | none => []
  let table (t tsz : Nat) (nm : String) := match f.tag t, f.tag tsz with
    | some a, some n => (List.range (n / 8)).filterMap fun k =>
        match rels.getD (a + 8 * k) [] with
        | [v] => if v < 0 then none else some (s!"{nm} entry {k}", v.toNat)
        | _ => none
    | _, _ => []
  single 12 "DT_INIT" ++ table 25 27 "DT_INIT_ARRAY" ++ table 26 28 "DT_FINI_ARRAY" ++ single 13 "DT_FINI"

/-- **What a checked shared object is made of** (`link.shared.foreign`,
milestone 6, PIC PR 6b; docs/design/CODE-MODELS.md, section 10, D1), of
the image `f` the check passed, the sections `raw` its reader keeps
(`Elf.File.rawSections`), its model `L` with our units, and the
rows of its link map (`UnitRecord.mapRows`), where `recorded` holds of
the files with unit records and `crt` of GCC's authenticated CRT objects
(every other file the driver has refused already). The problems:
* the image is not a shared object (`ET_DYN` without `PT_INTERP`): a
  forwarded option made an executable;
* a file with records gave a nonempty input section that the link
  placed in an allocated output section and that our pieces do not tile
  exactly, piece after piece from its first byte to its last: the file
  holds more than its recorded units (a partial link with a foreign
  object, a common symbol), or a partial link of our units with padding
  between them; but for call frame information (`.eh_frame`,
  `.eh_frame_hdr`) in a kept section of its name mapped neither writable
  nor executable, which the image check reads as opaque foreign bytes;
* an initialiser's or finaliser's target (`initFiniTargets`) is not in a
  nonempty input section of a CRT object placed in an executable output
  section;
* the output `.init` or `.fini` is not `crti.o`'s part then `crtn.o`'s
  right after it, alone, with `DT_INIT` or `DT_FINI` at its start. -/
def sharedProvenanceProblems (f : VerifiedCC.Target.Elf.File) (raw : List VerifiedCC.Target.LinkCheck.RawSection)
    (L : VerifiedCC.Target.Link.Linked) (rows : Array UnitRecord.MapRow) (recorded : String → Bool) (crt : String → Option String) : List String :=
  if !f.isShared then ["the output is not a shared object (ET_DYN without PT_INTERP): an option made the link an executable"] else
  -- The allocated output section of a kept row. The map's name of a
  -- short output section is its column, trimmed, so a name ending in a
  -- space (`".pdata "`) reads as another (Codex round 6 on PR #667): the
  -- row's section is an allocated one whose name trims to the same,
  -- the one holding the row's bytes if there is one.
  let outSec (r : UnitRecord.MapRow) := r.out.bind fun o =>
    let cands := f.sections.filter fun s => s.alloc && s.name.trimAscii.toString == o.trimAscii.toString
    (cands.find? fun s => s.addr ≤ r.addr && r.addr + r.size ≤ s.addr + s.size) <|> cands.head?
  -- The map gives an output section's name by columns, so a name with
  -- a space or a control character (a leading space reads as an input
  -- row; Codex round 7 on PR #667) cannot be read with confidence: an
  -- image with one is refused.
  let oddNames := f.sections.filterMap fun s =>
    if s.name.toList.any (fun (c : Char) => c.toNat ≤ 0x20 || c.toNat == 0x7f) then
      some s!"link.shared.foreign: the output section {repr s.name} has a space or a control character in its name, for which the link map cannot be read with confidence"
    else none
  -- A kept, nonempty row of a file with records whose output section
  -- is neither an allocated section holding it nor a section of the
  -- image by name is one the map cannot be matched with: refused.
  let unmatched := rows.toList.filterMap fun r =>
    match r.out with
    | some o =>
      if r.size > 0 && recorded r.owner && (outSec r).isNone &&
          !(f.sections.any fun s => s.name.trimAscii.toString == o.trimAscii.toString) then
        some s!"link.shared.foreign: the input section {r.name} of '{r.owner}', at {VerifiedCC.Target.Elf.hex r.addr} of {r.size} bytes, is in an output section ({repr o}) the image does not have, so where its bytes are cannot be told"
      else none
    | none => none
  let ours := (L.pieces.filter fun p => !p.foreign && p.base < p.hi).map fun p => (p.base, p.hi)
  -- Our nonempty pieces are disjoint, so one starts at each base at most.
  let ends : Std.HashMap Nat Nat := ours.foldl (fun m (b, h) => m.insert b h) {}
  let rec tiles (fuel cur hi : Nat) : Bool := match fuel with
    | 0 => false
    | fuel + 1 => cur == hi || match ends[cur]? with
      | some h => h ≤ hi && tiles fuel h hi
      | none => false
  -- A unit's call frame information (`.eh_frame`, which GNU `as` builds
  -- from the CFI directives the backend emits, and the linker's
  -- `.eh_frame_hdr`) is not one of its pieces: the image check reads it
  -- as opaque foreign bytes (docs/TRUST.md, *Call frame information*),
  -- here too, when the row lies in a section the image reader keeps
  -- (`raw`), of the row's name, that the loader maps neither writable
  -- nor executable. The reader takes the permissions from the segment,
  -- not the section's flags (with `-z noseparate-code` a read-only
  -- `.eh_frame` is mapped with the code), and drops a read-only note
  -- (Codex round 10 on PR #667).
  let unwind (r : UnitRecord.MapRow) : Bool :=
    (r.name == ".eh_frame" || r.name == ".eh_frame_hdr") &&
      (match outSec r with
       | some s => s.name == r.name
       | none => false) &&
      raw.any fun s => s.name == r.name && !s.write && !s.exec && !s.nobits &&
        s.addr ≤ r.addr && r.addr + r.size ≤ s.addr + s.size
  let cover := rows.toList.filterMap fun r =>
    if r.size > 0 && recorded r.owner && (outSec r).isSome && !unwind r && !tiles (ours.length + 1) r.addr (r.addr + r.size) then
      some s!"link.shared.foreign: the input section {r.name} of '{r.owner}', at {VerifiedCC.Target.Elf.hex r.addr} of {r.size} bytes, is not exactly the pieces of the lean-cc units the file records: the file holds more than its units (a partial link with another object, a common symbol), which a checked shared object may not"
    else none
  let crtCode (a : Nat) := rows.any fun r =>
    r.size > 0 && (crt r.owner).isSome && r.addr ≤ a && a < r.addr + r.size &&
      match outSec r with
      | some s => s.exec
      | none => false
  let targets := (initFiniTargets f).filterMap fun (nm, a) =>
    if crtCode a then none
    else some s!"link.shared.foreign: the target {VerifiedCC.Target.Elf.hex a} of {nm} is not in the code of GCC's CRT objects (crti.o, crtbeginS.o, crtendS.o, crtn.o), the only initialiser and finaliser code a checked shared object may have"
  -- The CRT routines `_init` and `_fini` (`crti.o`'s prologue, then
  -- `crtn.o`'s epilogue): the output `.init` and `.fini` are those two
  -- nonempty input sections alone, `crti.o`'s first and `crtn.o`'s
  -- right after it, filling the output section, and `DT_INIT` and
  -- `DT_FINI` name their start.
  let routine (sec : String) (tag : Nat) (nm : String) : List String :=
    let rs := rows.toList.filter fun r => r.size > 0 && r.out == some sec
    match rs.filter (fun r => crt r.owner == some "crti.o"), rs.filter (fun r => crt r.owner == some "crtn.o") with
    | [i], [n] =>
      if rs.length != 2 then [s!"link.shared.foreign: the output {sec} has input sections other than crti.o's and crtn.o's"]
      else if n.addr != i.addr + i.size then [s!"link.shared.foreign: in the output {sec}, crtn.o's part does not follow crti.o's"]
      else if f.tag tag != some i.addr then [s!"link.shared.foreign: {nm} is not the start of crti.o's {sec}"]
      -- Nor bytes the map names no owner of (a script's data statement).
      else if !(f.sections.any fun s => s.name == sec && s.addr == i.addr && s.size == i.size + n.size) then
        [s!"link.shared.foreign: the output {sec} has bytes other than crti.o's and crtn.o's parts"]
      else []
    | _, _ => [s!"link.shared.foreign: the output {sec} does not have exactly one nonempty input section of crti.o and one of crtn.o"]
  oddNames ++ unmatched ++ cover ++ targets ++ routine ".init" 12 "DT_INIT" ++ routine ".fini" 13 "DT_FINI"

/-- `sharedProvenanceProblems` of the linked file `path` with our
`units`, or why the image cannot be read. -/
def sharedProvenance (path : String) (units : List CompiledUnit) (foreign : List ForeignFn)
    (rows : Array UnitRecord.MapRow) (recorded : String → Bool) (crt : String → Option String) : IO (List String) := do
  let b ← IO.FS.readBinFile path
  match VerifiedCC.Target.Elf.parse b >>= fun f => f.toRawImage.map (f, ·) with
  | .error e => return [s!"the image cannot be read: {e}"]
  | .ok (f, R) =>
    match modelFast f R units foreign sharedEnvRet with
    | .error _ => return ["the image has no model of our units"]
    | .ok (_, L) => return sharedProvenanceProblems f R.sections L rows recorded crt

/-- **The units the link discarded** (`--gc-sections`;
`ImageCheck.discards`) of the linked file's bytes `b`, one flag per unit,
with the problems found; `copies`, how many identical records of each
unit the image carries. A file that cannot be parsed discards nothing
here: the check reports it. When a unit contributes a common
(`ourCommonNames`, over every unit given, before any is filtered out),
the classification is the common-aware one (`commonDiscards`). -/
def discardFlags (b : ByteArray) (units : List CompiledUnit) (copies : List Nat := []) : List Bool × List Problem :=
  -- No unit to classify: the image is not parsed (#467's tenth review).
  if units.isEmpty then ([], []) else
  match VerifiedCC.Target.Elf.parse b with
  | .error _ => (units.map fun _ => false, [])
  | .ok f =>
    if (VerifiedCC.Target.ImageCommons.ourCommonNames units).isEmpty then discards f units copies
    else commonDiscards f units copies

/-- The distinct records `notes`, in the order first seen, each with how
many times it occurs: one pass (#467's fourth review). -/
def recordCounts (notes : List String) : List (String × Nat) := Id.run do
  let mut counts : Std.HashMap String Nat := {}
  let mut order : Array String := #[]
  for r in notes do
    match counts[r]? with
    | some n => counts := counts.insert r (n + 1)
    | none => counts := counts.insert r 1; order := order.push r
  return order.toList.map fun r => (r, counts.getD r 1)

/-- A field of a listing line, kept on one line: a backslash and a line
break are written `\\`, `\n` and `\r`. -/
def oneLine (s : String) : String :=
  s.foldl (fun acc c => acc ++ match c with
    | '\\' => "\\\\" | '\n' => "\\n" | '\r' => "\\r" | c => c.toString) ""

/-- The line, on standard output, naming a unit the link discarded by its
record (docs/DRIVER.md, *Units the link discarded*): the unit is no part
of the checked program, and its record certifies nothing. Each field is
kept on one line (`oneLine`). The record's assembly hash (`fnv1a64`, as in
the object's `.note.vcc.unit`) helps identify the record; it does not
tell apart two compiles whose options change nothing in the assembly
(docs/DRIVER.md: a consumer compares the descriptors). -/
def discardedLine (display : String) (d : UnitRecord.Record) : String :=
  s!"lean-cc: {oneLine display}: discarded unit {oneLine d.path} (canonical {oneLine d.canonical}, tag {d.tag}, " ++
    s!"hash {d.hash}, compiled in {oneLine d.cwd}): none of its symbols is in the image, so it is not checked and its record certifies nothing"

/-- `discardedLine` for a frozen unit, by its note (`UnitRecord.FrozenNote`). -/
def discardedFrozenLine (display : String) (d : UnitRecord.FrozenNote) : String :=
  s!"lean-cc: {oneLine display}: discarded frozen unit {oneLine d.root}/{oneLine d.path} (namespace {oneLine d.ns}, tag {d.tag}, " ++
    s!"hash {d.hash}): none of its symbols is in the image, so it is not checked and its record certifies nothing"

/-- A frozen unit's AST record given to the image check (`--ast-record=`),
replayed without its object (`AstRecord.checkParsed`): the file, the
note its object carries, and the replay. -/
structure Sidecar where
  file : String
  note : UnitRecord.FrozenNote
  ob : VerifiedCC.Backend.X64.Obj
  replay : ImageCert.Replay

/-- The replay of the frozen unit's AST record `text` (the file `file`)
by this `lean-cc` (`version`): the frozen replay of `lean-cc
--check-ast-record` (`AstRecord.checkParsed`) but for the object, which
the image check does not need; the note it would carry is compared with
the image's instead. A C source's record is refused: a source unit's
note is replayed from its source (`CUnit.compileRecorded`), not from a
record. With the result, the unit's name and recompiled object,
whenever the replay compiled the unit, accepted or not
(`AstRecord.replayFrozen`): the driver reports that compilation either
way (`--time-report`, `recordOutcomes`). -/
def replaySidecar (version file text : String) :
    Option (String × VerifiedCC.Backend.X64.Obj) × Except String Sidecar :=
  match AstRecord.producerOf text with
  | .error e => (none, .error e)
  | .ok (j, input) =>
    if input != "frozen-ast" then
      (none, .error "a C source's AST record, not a frozen unit's (--ast-record= takes the records of lean-cc --compile-frozen)")
    else
      let (compiled, res) := AstRecord.replayFrozen j input version
      (compiled.map fun (note, ob) => (note.root ++ "/" ++ note.path, ob), do
        let r ← res
        let some (note, ob, prof, _) := r.frozen | throw "no frozen replay"
        let replay : ImageCert.Replay :=
          { name := note.root ++ "/" ++ note.path, tag := note.tag, codeModel := CUnit.codeModelOf note.pie 0,
            doc := r.unitDoc, unit := r.unit, profile := prof, optLevel := note.level }
        return { file := file, note := note, ob := ob, replay := replay })

/-- `replaySidecar`'s result. -/
def sidecarOf (version file text : String) : Except String Sidecar :=
  (replaySidecar version file text).2

/-- The unit `n` of the registry `registry` (`--unit`, `--emit-unit`). -/
def lookupUnit (registry : List (String × CompiledUnit)) (n : String) : Except String CompiledUnit :=
  match registry.lookup n with
  | some u => .ok u
  | none => .error s!"lean-cc: unknown unit '{n}' (known: {registry.map (·.1)})"

/-- `NAME:SIG`, the contract `ForeignFn.sig` spells: `NAME:N`, with `N`
INTEGER arguments and an INTEGER or `void` result (the form of a
contract without floating point, unchanged since it had only this one);
`NAME:N+M`, with `M` SSE arguments (`float`, `double`) besides; and
either followed by `:sse`, for a result in `%xmm0` (a `float` or
`double`), or `:int`, the default. The counts are of the fixed
parameters the prototype specifies, so `printf` is `printf:1`. -/
def parseForeign (s : String) : Except String ForeignFn := do
  let (n, a, r) ← match s.splitOn ":" with
    | [n, a] => pure (n, a, false)
    | [n, a, "sse"] => pure (n, a, true)
    | [n, a, "int"] => pure (n, a, false)
    | _ => .error s!"lean-cc: --foreign={s}: expected NAME:N, NAME:N+M, or either followed by :sse or :int"
  if n.isEmpty then throw s!"lean-cc: --foreign={s}: empty name"
  let (k, m) ← match a.splitOn "+" with
    | [k] => pure (k, "0")
    | [k, m] => pure (k, m)
    | _ => .error s!"lean-cc: --foreign={s}: expected N or N+M arguments"
  match k.toNat?, m.toNat? with
  | some k, some m => pure { name := n, arity := k, sse := m, sseRet := r }
  | _, _ => .error s!"lean-cc: --foreign={s}: the argument counts are not numbers"

/-- The frontend options that `--check-image` takes for its `--c-unit`s,
with their operand in the next argument. -/
def frontendSeparate : List String := ["-D", "-U", "-I", "-include"]

/-- The code-model flags `--check-image` takes for its `--c-unit`s, as the
driver reads them (`Flags`, `Options.pieLevel`, `Options.picLevel`):
they set the code-model macros the unit is elaborated with (#187's first
review) and its code model (`CUnit.codeModelOf`). -/
def pieArgs : List String := ["-fpie", "-fPIE", "-fpic", "-fPIC", "-fno-pie", "-fno-PIE", "-fno-pic", "-fno-PIC"]

/-- The optimisation levels `--check-image` and `--emit-c-unit` take, as
the driver spells them (`Flags`: `-O` is `-O1`). A level applies to the
`--c-unit`s after it, up to the next level (`-O0` before the first), so
that an image linked from units compiled at different levels is checked
against each unit at its own level (docs/design/OPT.md, *Separate links
replay the level*). -/
def levelArgs : List String := ["-O", "-O0", "-O1", "-O2", "-O3", "-Os", "-Og"]

/-- The level `a` (one of `levelArgs`) selects. -/
def levelOf (a : String) : OptLevel :=
  match a with
  | "-O" | "-O1" => .O1 | "-O2" => .O2 | "-O3" => .O3 | "-Os" => .Os | "-Og" => .Og | _ => .O0
/-- The visibility flags `--check-image` and `--emit-c-unit` take for
their C units: the default visibility of the units' definitions
(`Compile.Opts.hiddenDefault`), which changes their symbol tables. -/
def visArgs : List String := ["-fvisibility=hidden", "-fvisibility=default"]

/-- The stack-clash flags (`Codegen.stackClashProtection`, the last
given), which change no code but under which the dynamic-allocation gate
runs (`CUnit.dynAllocGate`): the check of a `--c-unit` re-runs it under
the setting given, as one from the unit records does under each note's. -/
def stackClashArgs : List String := ["-fstack-clash-protection", "-fno-stack-clash-protection"]

/-- The common-symbol flags (`LeanCFrontend.Options.fcommon`, the last
given; `Driver.parse` keeps them with the preprocessor arguments), which
change whether a tentative definition is a common symbol: the check of a
`--c-unit` and `--emit-c-unit` compile under the one given, as the
driver did. -/
def commonArgs : List String := ["-fcommon", "-fno-common"]

/-- A frontend option that `--check-image` takes for its `--c-unit`s, in
one argument: `-DNAME[=VALUE]`, `-UNAME`, `-IDIR`, `-std=STD`, `-w`,
`-pthread` (`_REENTRANT`, `Driver.pthreadFirst`; PR 50's first review)
and the code-model flags (`pieArgs`)
(the options `frontendOptions` maps that change the elaborated unit),
and the visibility flags (`visArgs`), which change its symbol table,
and the stack-clash flags (`stackClashArgs`), the gate's setting,
the trailing-array level (`-fstrict-flex-arrays`, `flexArraysOf?`),
the profile's, which the link check compares across the units, and
the common-symbol flags (`commonArgs`).
The compilation of the units in the image is replayed with them, as the
driver ran it (`Driver.parse`, `frontendOptions`), so a unit compiled
with `-DVAL=2` is checked as compiled. -/
def frontendArg (a : String) : Bool :=
  (a.startsWith "-D" && a.length > 2) || (a.startsWith "-U" && a.length > 2) || (a.startsWith "-I" && a.length > 2) ||
    a.startsWith "-std=" || a == "-w" || a == "-pthread" || pieArgs.contains a || visArgs.contains a ||
    stackClashArgs.contains a || commonArgs.contains a || a == "-fstrict-flex-arrays" ||
    a == "-fno-strict-flex-arrays" || a.startsWith "-fstrict-flex-arrays="

/-- Whether the arguments ask for one of this file's modes: the first
argument is the mode option (only there, so that an option's value is
never taken for a mode). -/
def wants (args : List String) : Bool :=
  match args with
  | a :: _ => a.startsWith "--check-image=" || a.startsWith "--emit-unit=" || a.startsWith "--emit-c-unit="
  | [] => false

def valueOf (pre a : String) : Option String :=
  if a.startsWith pre then some (a.drop pre.length).toString else none

/-- The `--c-unit`s of `--check-image`'s arguments `args`, in order, each
with the level it is compiled at (`levelOf` of the last level before it,
`-O0` when none is), and whether a level is followed by no `--c-unit`.
It walks `args` as `main` does: the operand of a separate frontend
option (`frontendSeparate`) or of `-o` is not an option. `main`
compiles exactly these units at exactly these levels. -/
def cUnitLevels (args : List String) : Array (String × OptLevel) × Bool := Id.run do
  let mut cUnits : Array (String × OptLevel) := #[]
  let mut level : OptLevel := .O0
  let mut pending := false
  let mut rest := args
  while !rest.isEmpty do
    let a := rest.head!
    rest := rest.tail
    if let some v := valueOf "--c-unit=" a then cUnits := cUnits.push (v, level); pending := false
    else if levelArgs.contains a then level := levelOf a; pending := true
    else if (frontendSeparate.contains a || a == "-o") && !rest.isEmpty then rest := rest.tail
  return (cUnits, pending)

/-- The options each explicit `--c-unit` is compiled with (`main`, by
`CUnit.compileCSrc`, in order): the invocation's frontend and code-model
options `o`, at that unit's own level (`cUnitLevels`). -/
def cUnitOptions (o : Options) (cUnits : Array (String × OptLevel)) : Array (String × Options) :=
  cUnits.map fun (v, lvl) => (v, { o with codegen := { o.codegen with optLevel := lvl } })

/-- `--emit-c-unit=FILE.c [-o OUT] [CODE-MODEL FLAG…] [-fvisibility=hidden | -fvisibility=default] [-f[no-]stack-clash-protection] [-f[no-]common] [-O<level>]`
(`pieArgs`, `visArgs`, `stackClashArgs`, `commonArgs`: the stack-clash
flags are the dynamic-allocation gate's setting, `CUnit.dynAllocGate`): the verified pipeline's assembly
for a C file (`CUnit.compileC`) at the level given (`levelArgs`; `-O0`
when none is), its code-model macros (PIE or PIC) the host gcc's default's
(`hostPieLevel`, `Driver.pieLevelOf`: the bare baseline's default, read
once, whatever the unit's other options; #187's first review and #324),
unless a code-model flag (`pieArgs`) gives the level (#187's third
review). -/
def emitC (hostPieLevel : Options → IO Nat)
    (path : String) (args : List String) : IO UInt32 := do
  let fail (m : String) : IO UInt32 := do IO.eprintln m; return 1
  let mut out : Option String := none
  let mut flags : Array String := #[]
  let mut rest := args
  while !rest.isEmpty do
    match rest with
    | "-o" :: f :: more => out := some f; rest := more
    | a :: more =>
      if pieArgs.contains a || visArgs.contains a || levelArgs.contains a || stackClashArgs.contains a || commonArgs.contains a then flags := flags.push a; rest := more
      else return ← fail "lean-cc: --emit-c-unit=FILE takes only -o OUT, the code-model flags (-fpie, -fPIE, -fpic, -fPIC, -fno-pie, -fno-PIE, -fno-pic, -fno-PIC), -fvisibility=hidden or -fvisibility=default, -f[no-]stack-clash-protection, -fcommon or -fno-common, and an optimisation level (-O0, -O1, -O, -O2, -O3, -Os, -Og)"
    | [] => rest := []
  let o ← match Driver.parse flags.toList with
    | .ok o => pure o
    | .error e => return ← fail e
  let o ← if o.codegen.pie.isSome then pure o else pure { o with hostPieLevel := (← hostPieLevel o) }
  match ← CUnit.compileC path o with
  | .ok (_, s) =>
    -- `-o -` is standard output, as the driver's (#187's twenty-first
    -- review). The text is `emitText`'s, which `-S` writes followed by
    -- the unit's record note (`.note.vcc.unit`; #110): this output has no
    -- note, so an object assembled from it carries no record for a
    -- separate link's replay. Written checked (#385, a2).
    (match out with | some f => if f == "-" then CUnit.writeStdoutChecked s.toUTF8 else CUnit.writeFileChecked f s.toUTF8
                    | none => CUnit.writeStdoutChecked s.toUTF8)
    return 0
  | .error e => fail e

/-- The foreign functions a `--check-image` run declares: the explicit
ones (`--foreign`), and those the C units `ps` call with their
prototypes' contracts, `derived`, as the driver's post-link check derives
them (`CUnit.foreignOf`; PR 21's eleventh review: an image the driver checked
is checked again with no `--foreign`). A derived function given
explicitly too is declared as given, so that a contract that disagrees
with the prototype is refused by the prototype comparison
(`ImageCheck.arityProblems`, with the units' prototypes, `protos`,
whether or not the interface is given). In record mode (the image's own records)
the derived ones are in `foreign` already, appended after the replay, so
a disagreeing explicit contract arrives beside the derived one and may be
refused first as conflicting declarations; either way it is refused.
With registry units (`mixed`) nothing is
derived, only the explicit ones are declared (PR #43's first review: the
C sources do not show which of their external functions a registry unit
defines, so `CUnit.foreignOf` would declare a function of a checked unit
foreign, and the model would refuse the image). -/
def replayForeign (foreign derived : List ForeignFn) (mixed : Bool) : List ForeignFn :=
  if mixed then foreign else
  (foreign ++ derived.filter fun d => !foreign.any (·.name == d.name)).eraseDups

/-- Run `--check-image`, `--emit-unit` or `--emit-c-unit` (`main`), with
the registered units `registry` (`--unit`, `--emit-unit`) and the
structural units `injected`, each with its own assembly: checked as
replayed units (no record, not registered), whose replayed object is that
assembly assembled (`ReplaySrc.asm`). `main` passes the public registry
and none; the tests pass a registry or units holding a common, which the
public registry must not (`--emit-unit` prints through
`CompiledUnit.asm`, which prints a common as a label;
docs/design/COMMON-EVIDENCE.md, section 9). The exit
status. `scratch` makes the replay's private directory
(`CUnit.withReplayCpp`; the driver's `mkTempDir`); `hostPieLevel` reads the
host gcc's compile default (`Driver.pieLevelOf`: of the bare baseline,
as the driver reads it for a compile; #324), which a C unit
given none of the code-model flags is compiled with, as the driver
compiles it (#187's first review); a unit record carries its levels.
The image's source replays share their scripts where they can (`scripts`,
`CUnit.ReplayScripts`, which says where not), removed after the replay
loop, before the checks that follow it; `runWith` makes them, and removes
them again after the run, however it ends. -/
def runWithScripts (registry : List (String × CompiledUnit)) (injected : List (CompiledUnit × String))
    (scratch : IO String) (hostPieLevel : Options → IO Nat) (version : String) (args : List String)
    (scripts : CUnit.ReplayScripts) : IO UInt32 := do
  let fail (m : String) : IO UInt32 := do IO.eprintln m; return 1
  if let a :: rest := args then
    if let some v := valueOf "--emit-c-unit=" a then return ← emitC hostPieLevel v rest
  let mut image : Option String := none
  let mut emit : Option String := none
  let mut out : Option String := none
  let mut units : Array CompiledUnit := #[]
  -- Where each unit's replayed object comes from, aligned with `units`,
  -- for a link with our commons (`commonInputs`).
  let mut replays : Array ReplaySrc := #[]
  -- The link's map and the directory it ran in (`--link-map`,
  -- `--link-dir`; docs/design/COMMON-EVIDENCE.md, section 2).
  let mut linkMap : Option String := none
  let mut linkDir : Option String := none
  let mut foreign : Array ForeignFn := #[]
  let mut envRet : Option String := none
  -- The `--start` option, if given (`startFor`).
  let mut start : Option (Option String) := none
  let mut loaderOnly := false
  -- The dynamic loader the image is checked for (`--loader=`, `Elf.Loader`):
  -- the mode chooses it, never the file.
  let mut loader : VerifiedCC.Target.Elf.Loader := .glibc
  let mut loaderGiven := false
  -- The C units' sources, for the interface check (`ImageCheck.ifaceProblems`).
  let mut srcs : Array (LeanCFrontend.Ast.Program × String) := #[]
  -- Their profiles and names, aligned with `srcs`, for the link check
  -- (`CLinkCheck.problem`; `C.Linked.WF.flexLevel`).
  let mut srcProfiles : Array (VerifiedCC.C.Profile × String) := #[]
  let mut registryUnits := false
  let mut objdump ← defaultObjdump
  -- The C units, compiled after every option is read, with the frontend
  -- options given (`frontendArg`), which replay the unit's compilation,
  -- each at its level (`cUnitLevels`); a level not followed by a
  -- `--c-unit` is refused at the end.
  let (cUnits, levelPending) := cUnitLevels args
  let mut cOpts : Array String := #[]
  -- The image's bytes, once read for the discards, so that the check
  -- compares the same bytes.
  let mut imageBytes : Option ByteArray := none
  -- The frozen units' AST records (`--ast-record=`) and the certificate
  -- (`--certificate=`; docs/LVCC-COMPILE.md, *Checking an image of frozen
  -- units*).
  let mut astRecords : Array String := #[]
  let mut certificate : Option String := none
  let mut rest := args
  while !rest.isEmpty do
    let a := rest.head!
    rest := rest.tail
    if let some v := valueOf "--check-image=" a then image := some v
    else if let some v := valueOf "--emit-unit=" a then emit := some v
    else if let some v := valueOf "--unit=" a then
      match lookupUnit registry v with
      | .ok u => units := units.push u; replays := replays.push .registered; registryUnits := true
      | .error e => return ← fail e
    else if (valueOf "--c-unit=" a).isSome || levelArgs.contains a then pure ()  -- `cUnitLevels`
    else if frontendSeparate.contains a && !rest.isEmpty then
      cOpts := cOpts ++ #[a, rest.head!]; rest := rest.tail
    else if frontendArg a then cOpts := cOpts.push a
    else if let some v := valueOf "--foreign=" a then
      match parseForeign v with
      | .ok g => foreign := foreign.push g
      | .error e => return ← fail e
    else if let some v := valueOf "--env-ret=" a then envRet := some v
    else if let some v := valueOf "--link-map=" a then linkMap := some v
    else if let some v := valueOf "--link-dir=" a then linkDir := some v
    else if let some v := valueOf "--start=" a then start := some (if v.isEmpty then none else some v)
    else if a == "--loader-only" then loaderOnly := true
    else if let some v := valueOf "--loader=" a then
      loaderGiven := true
      if v == "glibc" then loader := .glibc
      else if v == "musl" then loader := .musl
      else return ← fail s!"lean-cc: --loader={v}: the loader is glibc or musl"
    else if let some v := valueOf "--objdump=" a then objdump := v
    else if let some v := valueOf "--ast-record=" a then astRecords := astRecords.push v
    else if let some v := valueOf "--certificate=" a then
      if certificate.isSome then return ← fail "lean-cc: --check-image: --certificate= is given more than once"
      certificate := some v
    else if a == "-o" && !rest.isEmpty then out := some rest.head!; rest := rest.tail
    else return ← fail s!"lean-cc: '{a}' is not an option of --check-image/--emit-unit"
  -- `--emit-unit` writes a registered unit (of the registry, not of C):
  -- a C unit would be compiled for nothing (#187's twenty-third review).
  if emit.isSome && !cUnits.isEmpty then
    return ← fail "lean-cc: --c-unit is an option of --check-image, not of --emit-unit"
  if emit.isSome && loaderGiven then
    return ← fail "lean-cc: --loader= is an option of --check-image, not of --emit-unit"
  -- The frozen units are the image's own (their notes, replayed from
  -- their AST records), and the certificate covers exactly those: given
  -- units, the loader's view alone and `--emit-unit` are other modes.
  if (certificate.isSome || !astRecords.isEmpty) && (!units.isEmpty || !cUnits.isEmpty || loaderOnly || emit.isSome || image.isNone) then
    return ← fail "lean-cc: --ast-record= and --certificate= check an image's own frozen units (--check-image=FILE alone): not with --unit, --c-unit, --loader-only or --emit-unit"
  if !cOpts.isEmpty && cUnits.isEmpty then
    return ← fail "lean-cc: the frontend options (-D, -U, -I, -include, -std, -w, -pthread, the code-model flags, -fvisibility=, -f[no-]stack-clash-protection, -f[no-]strict-flex-arrays and -f[no-]common) apply to --c-unit only"
  if levelPending then
    return ← fail "lean-cc: an optimisation level (-O0, -O1, …) applies to the --c-unit options after it only"
  if !cUnits.isEmpty then
    let o ← match Driver.parse cOpts.toList with
      | .ok o => pure o
      | .error e => return ← fail e
    -- What the frontend refuses (a newline in a `-D` operand), before
    -- the PIE probe, which runs gcc (#278's first review), as the
    -- driver does (`Driver.main`).
    if let .error e := Driver.frontendOptions o then return ← fail e
    let o ← if o.codegen.pie.isSome then pure o else pure { o with hostPieLevel := (← hostPieLevel o) }
    -- The units' tags as the driver allocates them for one invocation
    -- (`CUnit.uniqueTag`, in order), so that a file given twice is
    -- replayed at the anchors it was linked with (PR 21's fifth review).
    let mut used : List String := []
    for (v, ov) in cUnitOptions o cUnits do
      match ← CUnit.compileCSrc v ov used (memo := some scripts.probes) with
      | .ok (p, ob) =>
        units := units.push (CUnit.unitOfObj v ob); replays := replays.push (.explicit ob.tag ob)
        srcs := srcs.push (p, ob.tag); srcProfiles := srcProfiles.push (ov.cProfile, v); used := used ++ [ob.tag]
      | .error e => return ← fail e
  for (u, t) in injected do
    units := units.push u; replays := replays.push (.asm t)
  -- Without --unit or --c-unit, the units are the image's own records
  -- (`UnitRecord`, docs/DRIVER.md, *Checking separate links*): a source
  -- unit's recompiled as it was compiled (`CUnit.compileRecorded`), a
  -- frozen unit's replayed from its AST record (`--ast-record=`,
  -- `sidecarOf`).
  if let some path := image then
    if units.isEmpty && !loaderOnly && emit.isNone then
      -- One snapshot of the image (#467's third review): its records,
      -- the discards, the check, and the disassembler's view
      -- (`checkPath`) all come from these bytes, so a file replaced
      -- during the replay cannot pair one image's records with
      -- another's bytes.
      let b ← IO.FS.readBinFile path
      imageBytes := some b
      let notes ← if UnitRecord.isElf b then
          match UnitRecord.notesOfElf b with
          | .ok ns => pure ns
          | .error e => return ← fail s!"lean-cc: {path}: {e}"
        else pure []
      -- The frozen units' AST records, each replayed (never from source).
      -- Indexed by their notes' encodings (one note, one encoding), so
      -- that binding each image note is one lookup.
      let mut sidecars : Array Sidecar := #[]
      let mut byNote : Std.HashMap String Nat := {}
      for f in astRecords do
        let text ← try IO.FS.readFile f catch e => return ← fail s!"lean-cc: {f}: {e}"
        match sidecarOf version f text with
        | .ok s =>
          if let some i := byNote[s.note.encode]? then
            return ← fail s!"lean-cc: {f}: the AST record of the frozen unit {s.replay.name} is given twice (also {sidecars[i]?.map (·.file) |>.getD ""})"
          byNote := byNote.insert s.note.encode sidecars.size
          sidecars := sidecars.push s
        | .error e => return ← fail s!"lean-cc: {f}: {e}"
      let mut cert : Option (List ImageCert.Entry) := none
      if let some f := certificate then
        let text ← try IO.FS.readFile f catch e => return ← fail s!"lean-cc: {f}: {e}"
        match ImageCert.parse text with
        | .ok c => cert := some c
        | .error e => return ← fail s!"lean-cc: {f}: {e}"
      -- The distinct frozen notes, in the order of their first
      -- occurrences in the image. In the certificate's mode each is in
      -- the image once (repeats are refused below, before the comparison),
      -- so this is the image's order, which the certificate's is compared
      -- with.
      let mut frozenOrder : Array Sidecar := #[]
      let mut usedSidecars : Array Bool := Array.replicate sidecars.size false
      -- Each distinct record is replayed once, with how many times the
      -- image carries it (two copies of one object): a discarded unit is
      -- listed once per occurrence, and a kept one must be kept in every
      -- copy (`ImageCheck.copiesProblem`).
      let mut recs : Array (String × Nat) := #[]
      -- What each source unit's record says its debug sections are
      -- (`DebugRead.expectOf`), with its number of occurrences, aligned
      -- with `units` (`none` for a frozen unit), for the read-back below.
      let mut dbg : Array (Option (DebugRead.Expect × Nat)) := #[]
      for (r, n) in recordCounts notes do
        -- A frozen unit's note: bound to the AST record whose replay gives
        -- exactly it (its tag, assembly hash, PIE level, optimisation level, stack-clash
        -- setting and tag inputs).
        -- Told apart by the format word, so that a malformed frozen note
        -- is refused for what is wrong with it.
        if r == UnitRecord.frozenVersion || r.startsWith (UnitRecord.frozenVersion ++ "\x00") then
          let fz ← match UnitRecord.decodeFrozen r with
            | .ok fz => pure fz
            | .error e => return ← fail s!"lean-cc: {path}: {e}"
          let some (s, i) := (byNote[fz.encode]?).bind (fun i => sidecars[i]?.map (·, i))
            | -- A record of the same tag and hash differs in another field
              -- (its PIE level, say): named, as the likeliest mix-up.
              let near := match sidecars.find? (fun s => s.note.tag == fz.tag && s.note.hash == fz.hash) with
                | some o => s!"; {o.file} has its tag and hash, with PIE level {o.note.pie}, optimisation level {optLevelName o.note.level}, stack-clash setting {if o.note.stackClash then "on" else "off"}, namespace {o.note.ns}, root {o.note.root} and path {o.note.path}"
                | none => ""
              return ← fail s!"lean-cc: {path}: the frozen unit {fz.root}/{fz.path} (tag {fz.tag}, hash {fz.hash}, PIE level {fz.pie}, optimisation level {optLevelName fz.level}, stack-clash setting {if fz.stackClash then "on" else "off"}) has no AST record among the --ast-record= files whose replay gives its note (a frozen unit is replayed from its AST record, never from source; a stale record gives another tag or hash, a record compiled with another -fpie/-fPIE another PIE level, with another -O another optimisation level, with another -f[no-]stack-clash-protection another stack-clash setting){near}"
          usedSidecars := usedSidecars.set! i true
          frozenOrder := frozenOrder.push s
          units := units.push (CUnit.unitOfObj s.replay.name s.ob); replays := replays.push (.record r s.ob)
          srcs := srcs.push (s.replay.unit, s.note.tag); srcProfiles := srcProfiles.push (s.replay.profile, s.replay.name)
          recs := recs.push (discardedFrozenLine path fz, n)
          dbg := dbg.push none
          continue
        -- A source unit's note: in the certificate's mode, every unit
        -- note must be a frozen one the certificate covers, so it is refused,
        -- without the source replay.
        if cert.isSome then
          let what := match UnitRecord.decode r with
            | .ok d => s!"the source unit {d.path} (compiled in {d.cwd}, tag {d.tag})"
            | .error e => s!"a unit record that is not a frozen unit's ({e})"
          return ← fail s!"lean-cc: {path}: the image carries {what}, which an image certificate cannot cover: with --certificate=, every lean-cc unit note in the image must be a frozen one (an object without a note is foreign code)"
        let d ← match UnitRecord.decode r with
          | .ok d => pure d
          | .error e => return ← fail s!"lean-cc: {path}: {e}"
        match ← CUnit.compileRecorded scratch d (scripts := some scripts) with
        | .ok (p, ob, same) =>
          -- As after a link (PR 61's third review): a stale unit is refused.
          unless same do return ← fail (CUnit.staleMessage path d)
          units := units.push (CUnit.unitOfObj d.path ob); replays := replays.push (.record r ob)
          srcs := srcs.push (p, ob.tag); srcProfiles := srcProfiles.push ((CUnit.replayDriverOptions d).cProfile, d.path)
          recs := recs.push (discardedLine path d, n)
          dbg := dbg.push (some (DebugRead.expectOf d ob.asm.files, n))
        | .error e => return ← fail s!"lean-cc: {path}: the unit {d.path} (compiled in {d.cwd}) cannot be recompiled: {e}"
      -- The replays' scripts removed after the loop (its stale-unit
      -- refusals aside), before the checks that follow it; a failure is
      -- the check's (`runWith` removes them too, however it ends).
      scripts.cleanup
      -- Every AST record given is the record of a unit of the image.
      if let some s := (sidecars.toList.zip usedSidecars.toList).find? (!·.2) |>.map (·.1) then
        return ← fail s!"lean-cc: {s.file}: the frozen unit {s.replay.name} (tag {s.note.tag}) of this AST record is not in the image {path}"
      -- In the certificate's mode, each frozen unit is in the image once
      -- (two copies would be two units of one tag in the unit list).
      if cert.isSome then
        if let some (r, _) := (recordCounts notes).find? (·.2 > 1) then
          let what := match UnitRecord.decodeFrozen r with
            | .ok fz => s!"{fz.root}/{fz.path}" | .error _ => "a unit"
          return ← fail s!"lean-cc: {path}: the image carries the frozen unit {what} more than once, so its unit list would hold one tag twice"
      -- One tag per unit (two units of one tag would have ambiguous
      -- anchors), over every record, before the discards are read: the
      -- classification tells units apart by their anchors' names (#467's
      -- third review).
      if let some t := srcs.toList.map (·.2) |>.find? fun t => (srcs.toList.filter (·.2 == t)).length > 1 then
        return ← fail s!"lean-cc: {path}: two lean-cc units with the tag {t}: the same source compiled twice, or two frozen units of one package name, manifest and path"
      -- Which units the link kept (all, unless the discards say otherwise).
      let mut kept : List Bool := units.toList.map fun _ => true
      -- The units the link discarded whole (`--gc-sections`; issue #244)
      -- are no part of the checked program: each is named, by its record,
      -- on standard output, once per occurrence of its record in the
      -- image, and the check
      -- runs over the others. A unit the link kept part of is refused,
      -- after the established discards are listed (`ImageCheck.discards`).
      if !units.isEmpty then
        let (ds, ps) := discardFlags b units.toList (recs.toList.map (·.2))
        -- Written and flushed before the diagnostics of the checks that
        -- follow (#467's fifth review): a listing that cannot be written fails the check.
        let lines := (recs.toList.zip ds).flatMap fun ((l, n), gone) =>
          if gone then List.replicate n (l ++ "\n") else []
        unless lines.isEmpty do CUnit.writeStdoutChecked (String.join lines).toUTF8
        unless ps.isEmpty do
          IO.eprintln s!"lean-cc: {path}: the linked image does not match the model ({ps.length} problems):"
          for p in ps do IO.eprintln s!"  {p}"
          return 1
        units := ((units.toList.zip ds).filter (!·.2)).map (·.1) |>.toArray
        replays := ((replays.toList.zip ds).filter (!·.2)).map (·.1) |>.toArray
        srcs := ((srcs.toList.zip ds).filter (!·.2)).map (·.1) |>.toArray
        srcProfiles := ((srcProfiles.toList.zip ds).filter (!·.2)).map (·.1) |>.toArray
        kept := ds.map (!·)
      -- The debug-section read-back (D1b3b): the DWARF version is an
      -- assembler option outside the record's hash, so the image's
      -- compilation units are compared with the records of the source
      -- units the link kept, each once per occurrence (`DebugRead.verdict`);
      -- an image without debug sections that a unit expected is reported,
      -- with no verdict.
      let keptDbg := ((dbg.toList.zip kept).filterMap fun (e, k) => if k then e else none).flatMap
        fun (e, n) => List.replicate n e
      unless keptDbg.isEmpty do
        match DebugRead.read b >>= (DebugRead.verdict path · keptDbg false false) with
        | .error e => return ← fail (if e.startsWith "lean-cc: " then e else s!"lean-cc: {path}: its debug sections cannot be read: {e}")
        | .ok (some note) => IO.eprintln note
        | .ok none => pure ()
      -- Units with no code or data (declarations alone) leave nothing to
      -- compare with the image (PR 61's second review).
      if !units.isEmpty && !CUnit.hasCheckedBytes units.toList then
        return ← fail s!"lean-cc: {path}: the image's lean-cc units have no code or data (declarations alone), so nothing would be compared with a model"
      -- The certificate: the kept frozen units, in the image's order (all
      -- units are frozen ones here, each once), are its units, in order
      -- (`ImageCert.check`), before the image check, which then models
      -- exactly that list.
      if let some c := cert then
        let keptUnits := ((frozenOrder.toList.zip kept).filter (·.2)).map (·.1.replay)
        if let .error e := ImageCert.check c keptUnits then return ← fail s!"lean-cc: {path}: {e}"
      -- The foreign functions their declarations name, as the driver's
      -- check after a link has them (`postLink`).
      foreign := foreign ++ (CUnit.foreignOf (srcs.toList.map (·.1))).toArray
  match image, emit with
  | some path, none =>
    if units.isEmpty && !loaderOnly then
      return ← fail "lean-cc: --check-image needs a --unit or --c-unit, or an image with lean-cc's unit records (without a unit nothing is compared with a model), or --loader-only"
    if !units.isEmpty && loaderOnly then return ← fail "lean-cc: --loader-only takes no --unit"
    -- Given units (`--unit`, `--c-unit`) with no code or data (such as
    -- declarations alone, or units left empty after `Slice.prune`)
    -- leave nothing to compare either, as the image's records do above
    -- (#447).
    if !units.isEmpty && !CUnit.hasCheckedBytes units.toList then
      return ← fail "lean-cc: --check-image: the given units (--unit, --c-unit) have no code or data, so nothing would be compared with a model"
    -- In a dynamically linked non-PIE executable, the C units' addresses
    -- of a function none of them defines with external linkage
    -- (`FnAddr.linkNoPieRefusal`); in a shared object, their addresses of
    -- any function with external linkage (`FnAddr.sharedRefusal`), as a
    -- PIC compile refuses them. Of one snapshot of the image, which the
    -- check and the disassembler then read too; only when a C unit takes
    -- such an address (`FnAddr.firstExternalAddr`), as either refusal
    -- needs, so that other checks disassemble the file itself, needing
    -- no scratch directory (fn-ptr F3a's ninth review).
    if !loaderOnly && srcs.toList.any (fun s => (FnAddr.firstExternalAddr s.1).isSome) then
      let b ← match imageBytes with
        | some b => pure b
        | none => IO.FS.readBinFile path
      imageBytes := some b
      if dynamicNonPie b then
        if let some e := FnAddr.linkNoPieRefusal (srcs.toList.map (·.1)) then return ← fail e
      if sharedImage b then
        if let some e := FnAddr.sharedRefusal (srcs.toList.map (·.1)) then return ← fail e
    -- The loader's view alone needs no model (so no environment return
    -- label) and no objdump (PR 18's third review).
    let ifc : Option VerifiedCC.Target.Open.Iface := if registryUnits then none else some (CUnit.ifaceOfTagged srcs.toList)
    -- A link with our commons (`ourCommonNames`): one snapshot of the
    -- image for the evidence and the check, and the evidence
    -- (`commonInputs`: the link's map and inputs, the replayed objects),
    -- unless a registered unit (`commonRegistered`) or no map
    -- (`commonNoMap`) refuses it first.
    let common := !loaderOnly && !(VerifiedCC.Target.ImageCommons.ourCommonNames units.toList).isEmpty
    let snap ← if common && imageBytes.isNone then pure (some (← IO.FS.readBinFile path)) else pure imageBytes
    let mut commons : Option CommonInputs := none
    if common then
      let regs := replays.any fun r => match r with | .registered => true | _ => false
      let text ← match linkMap with
        | some m =>
          if regs then pure none else
          try pure (some (← IO.FS.readFile m)) catch e => return ← fail s!"lean-cc: --link-map={m}: {e}"
        | none => pure none
      commons := some (← commonInputs (units.toList.zip replays.toList) (snap.getD ByteArray.empty) text linkDir scratch)
    let ps ← if loaderOnly then
        -- One parse for the startup symbol and the check
        -- (`ImageCheck.loaderProblems` of the parsed file).
        let p := VerifiedCC.Target.Elf.parse (← IO.FS.readBinFile path)
        pure ((match p >>= fun f => (f.toRawImage loader).map (f, ·) with
          | .error e => [Problem.elf e]
          | .ok (f, R) => loaderFileProblems f R (startFor p start)).map toString)
      -- With C units only, their source interface is checked too (the
      -- foreign definitions of their declarations fit, `Open.objsFit`,
      -- `Open.declsFit`; PR 21's second review). A registry unit has no
      -- source, so a mix is checked without it.
      else do
        -- The C units link as C (`C.Linked.WF`, `CLinkCheck`), with
        -- registry units too (#1177). In a mixed run it covers the
        -- `--c-unit` sources alone: a symbol one of them declares and a
        -- registry unit defines is an unresolved external to it, which
        -- `C.Linked.WF` allows. So it refuses only a conflict among the
        -- C units themselves, or a member type of their declarations
        -- that the slice refuses (`enumUnitsOK`).
        let wf := ((CLinkCheck.problem ((srcProfiles.toList.map (·.1)).zip (srcs.toList.map (·.1))) ((srcProfiles.toList.map (·.2)).zip (srcs.toList.map (·.2)))).map (s!"the C units do not link: " ++ ·)).toList
        let fs := replayForeign foreign.toList (CUnit.foreignOf (srcs.toList.map (·.1))) registryUnits
        -- A function the C units declare `T f();` whose contract is
        -- withheld and that no declared contract names (issue #1437,
        -- `CUnit.unprotoMissing`), mentioned by the code or not.
        let need := CUnit.unprotoMissing (srcs.toList.map (·.1)) fs
        pure (wf ++ need ++ (← checkPath path units.toList fs
          envRet start objdump ifc (if registryUnits then [] else CUnit.protosOfTagged srcs.toList)
          (snap.map (·, scratch)) commons loader))
    if ps.isEmpty then return 0
    IO.eprintln s!"lean-cc: {path}: the linked image does not match the model ({ps.length} problems):"
    for p in ps do IO.eprintln s!"  {p}"
    return 1
  | none, some n =>
    match lookupUnit registry n >>= CompiledUnit.asm with
    | .ok s => (match out with | some f => CUnit.writeFileChecked f s.toUTF8 | none => CUnit.writeStdoutChecked s.toUTF8); return 0
    | .error e => fail e
  | _, _ => fail "lean-cc: give exactly one of --check-image=FILE and --emit-unit=NAME"

/-- `runWithScripts`, its replays' scripts (`CUnit.ReplayScripts`) made in
directories from `scratch` and removed after the run, however it ends. -/
def runWith (registry : List (String × CompiledUnit)) (injected : List (CompiledUnit × String))
    (scratch : IO String) (hostPieLevel : Options → IO Nat) (version : String) (args : List String) : IO UInt32 := do
  let scripts ← CUnit.ReplayScripts.new scratch
  try runWithScripts registry injected scratch hostPieLevel version args scripts
  finally scripts.cleanup

/-- `runWith` the public registry (`ImageUnits.registry`) and no injected
units: `lean-cc --check-image`, `--emit-unit` and `--emit-c-unit`. -/
def main (scratch : IO String) (hostPieLevel : Options → IO Nat) (version : String) (args : List String) : IO UInt32 :=
  runWith VerifiedCC.Target.ImageUnits.registry [] scratch hostPieLevel version args

end Driver.CheckImage
