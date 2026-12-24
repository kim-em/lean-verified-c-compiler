/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import Driver.Args
import VerifiedCC.Target.PrefixMap
import Std.Data.HashSet
import Std.Data.HashMap

/-!
# The unit records of lean-cc's objects (docs/DRIVER.md, *Checking separate links*)

Every unit lean-cc compiles carries a record of how it was compiled: one
ELF note (owner `VCC`, type `noteType`) in the section `.note.vcc.unit`,
which is not allocated (outside the loaded image and the linked-image
check's model) and has no relocations. The linker concatenates the notes
of exactly the inputs it links (archive members and partial links
included), so a linked executable lists its lean-cc units, and the driver
checks a separate link by recompiling each recorded source unit
(`Driver/Main.lean`, `CheckImage`); a frozen unit's note is recognised
there, and replayed from its AST record, by a checked link
(`-fvcc-frozen-record=`, docs/DRIVER.md, *Frozen units*) and by
`CheckImage` (`--ast-record=`, docs/LVCC-COMPILE.md, *Checking an image
of frozen units*; IMAGE-CHECK.md section 6), and refused without one. A frozen object and its
record alone are checked by `lean-cc --check-ast-record`
(docs/LVCC-COMPILE.md, *Frozen units*).

A source unit's record is its `--c-unit` data (`Record`; a frozen unit's,
`FrozenNote`, carries its tag's logical inputs instead, and no source
path, directory or preprocessor arguments): the source path
as given, its canonical path, the working directory of the compile, the
frontend options (`-std=`, `-w` and the preprocessor arguments the
frontend takes, `Driver.frontendOptions`), the profile's trailing-array
level (`VerifiedCC.C.Profile.flexArrays`), the code model (the PIE and
PIC levels), the optimisation level, whether the compile was under
`-fvisibility=hidden`, whether it was under `-fstack-clash-protection`
(which the replay re-checks the dynamic-allocation gate under,
`CUnit.dynAllocGate`), the debug level and DWARF version (whether
the level is above 0 decides whether the assembly carries line rows;
the version is an assembler option), the include-path variables (`CPATH`,
`C_INCLUDE_PATH`), the date and time of translation when the unit may
have used them (a file it read or a `-D` operand names `__DATE__` or
`__TIME__`, or the preprocessed output holds an expansion's text), the unit tag its anchors carry, and a hash of its
printed assembly (`fnv1a64`). The descriptor's wire order is
`Record.encode`'s, not `Record`'s: the format word, the source path,
canonical path, directory, tag, hash, the `-std=` value (`c17`, say, or
empty when none is given), the trailing-array level (`0` to `3`), `w`
(or empty without `-w`), the code-model
word (`codeModelWord`: `0`, `1`, `2`, `pic1` or `pic2`), the
optimisation level (`O0`, `O1`, …), the visibility (`hidden`, or
empty for the default) and the stack-clash setting (`stack-clash` under
`-fstack-clash-protection`, or empty), the debug setting (`debugWord`:
`g1:4`, say, or empty at level 0), the compilation directory (empty at
level 0; above it, empty only when a map gives it that spelling), then `CPATH` and `C_INCLUDE_PATH`, then the
expansions of `__DATE__` and `__TIME__` (both empty when both scans
miss: no file read or `-D` operand names either, and the output holds
neither expansion's text), then the count
of the preprocessor arguments (a decimal) and the arguments, then the
count of the debug prefix maps (a decimal) and each map's old and new
prefixes, each field NUL-terminated. The hash is a mandatory
check that the record is not stale, not a cryptographic one: a unit
whose recompiled assembly hashes otherwise is refused, by a link and by
`--check-image`, before the image is compared (PR 61's third and fourth
reviews). It is not what makes the check sound: the check never trusts
a record, it recompiles the unit and the image must match the recompiled
model.

This file reads records too: from an ELF file's sections (`notesOfElf`),
from the members of an archive (`notesOfArchive`), and so from any input
of a link (`notesOfFile`). Everything here is part of the trusted driver.
-/

namespace Driver.UnitRecord

/-- The section of the notes. -/
def sectionName : String := ".note.vcc.unit"

/-- The notes' owner. -/
def owner : String := "VCC"

/-- The notes' type. -/
def noteType : Nat := 1

/-- The first field of a record: its format. -/
def version : String := "vcc-unit-10"

/-- How a unit was compiled (the `--c-unit` data of the unit). -/
structure Record where
  /-- The source path as given to the compile. -/
  path : String
  /-- Its canonical path (`CUnit.canonical`). -/
  canonical : String
  /-- The working directory of the compile, against which `path` and the
  relative paths of the options are read. -/
  cwd : String
  /-- The unit tag (`Obj.tag`), which the unit's anchors carry. -/
  tag : String
  /-- `fnv1a64` of the unit's printed assembly, in hexadecimal. -/
  hash : String
  /-- `-std=`'s value, or empty. -/
  std : String
  /-- The profile's trailing-array level (`VerifiedCC.C.Profile.flexArrays`,
  the last `-fstrict-flex-arrays` spelling, 0 without one), which the
  replay compiles at again (`CUnit.replayDriverOptions`), so that a
  separate link rebuilds the unit at its own level. -/
  flexArrays : Fin 4
  /-- `-w` was given. -/
  noWarnings : Bool
  /-- The PIE level the compile predefined (`Options.pieLevel`: 0, 1 or
  2), resolved from the flags and the host gcc's default then, which the
  replay predefines again (#187's first review). -/
  pie : Nat := 0
  /-- The compile's PIC-only level (`Options.picLevel`: 0, or 1 for
  `-fpic` and 2 for `-fPIC`, which come with PIE level 0; when nonzero it
  seeds `__pic__` and `__PIC__` as it, at 0 the PIE level alone decides
  the macros), replayed with it: the code-model kind beside the
  level (docs/design/CODE-MODELS.md, section 10, PR 6). -/
  pic : Nat := 0
  /-- The optimisation level the unit was compiled at
  (`Codegen.optLevel`), which the replay compiles at again: a unit
  replayed at another level can emit other code (docs/design/OPT.md,
  *Separate links replay the level*). -/
  level : OptLevel := .O0
  /-- The compile was under `-fvisibility=hidden` (`Codegen.hidden`),
  which the replay compiles under again: it changes the unit's symbol
  table (`Compile.Opts.hiddenDefault`). -/
  hidden : Bool := false
  /-- The compile was under `-fstack-clash-protection`
  (`Codegen.stackClashProtection`, the last of `-f[no-]stack-clash-protection`),
  which the replay compiles under again (`CUnit.replayDriverOptions`), so
  that it re-checks the dynamic-allocation gate (`CUnit.dynAllocGate`)
  from the recorded setting. -/
  stackClash : Bool := false
  /-- The compile's effective debug level (`Codegen.debugLevel`: 0, 1 or
  2; level 3 is refused), which the replay compiles at again: above 0
  the unit's assembly carries line rows (`Compile.Opts.debugLines`), so
  a unit with code replayed at level 0 instead of above it, or the
  reverse, prints other assembly; levels 1 and 2 print the same, and a
  unit without code prints the same at every level. -/
  debugLevel : Nat := 0
  /-- The DWARF version the unit's object was assembled with
  (`Codegen.dwarfVersionOf`: `-gdwarf-N`'s, else 5), at a debug level
  above 0; 0 at level 0. An assembler option, outside the printed
  assembly: recorded for the read-back of the object's debug sections
  (D1b3b), and replayed with the level. -/
  dwarfVersion : Nat := 0
  /-- The debug prefix maps the unit was compiled with
  (`Codegen.debugPrefixMap`, `Compile.Opts.debugPrefixMap`), in
  command-line order: none at level 0. They decide the file names of the
  line rows, so the replay compiles with them again (a unit with code
  replayed under maps that rewrite one of its names otherwise prints
  another file table; maps that match none of them change no byte, which
  is why the AST record's check also compares the maps themselves). -/
  debugMaps : List (String × String) := []
  /-- The compilation directory the unit's debug information names
  (`CUnit.debugCompDir`: the physical working directory under the maps),
  at a debug level above 0, where a map can make it empty; empty at
  level 0. Outside the printed assembly: the assembler's rule
  (`Build.debugAsmArgs`) and, under DWARF 5, the `.file 0` line before
  the printed program (`CUnit.file0Asm`; the output is that line, the
  printed program, which alone is hashed, then the note), which the
  replay regenerates from it. Above level 0 it is checked against the
  working directory (`compDirProblem`). -/
  compDir : String := ""
  /-- The preprocessor arguments (`Options.cppArgs`), in order. -/
  cppArgs : List String
  /-- The values of `CPATH` and `C_INCLUDE_PATH` at the compile (empty
  when unset), whose directories the frontend searches, restored for the
  replay (`CUnit.includePathVars`; PR 61's third review). -/
  cpath : String := ""
  cIncludePath : String := ""
  /-- The expansions of `__DATE__` and `__TIME__` at the compile, as the
  built-in preprocessor spells them (quotes included: `"Dec 22 2026"`,
  `"21:15:00"`), when a file it read or a `-D` operand (name and value)
  names either macro
  (`namesTranslationTime`) or the preprocessed output holds an
  expansion's text (`expandsTranslationTime`; `Intake.transTime`); both
  empty otherwise. The
  replay expands the two macros with them (`CUnit.compileRecorded`), so
  that it translates as the compile did: C17 6.10.8.1p1 gives them the
  date and time of translation, which the replay's would not be. -/
  transDate : String := ""
  transTime : String := ""
  deriving Repr, BEq, Inhabited

/-- The month names of `__DATE__` (C17 6.10.8.1p1, as `asctime`'s). -/
def monthNames : List String :=
  ["Jan", "Feb", "Mar", "Apr", "May", "Jun", "Jul", "Aug", "Sep", "Oct", "Nov", "Dec"]

/-- `y` is a leap year of the Gregorian calendar. -/
def leapYear (y : Nat) : Bool := y % 4 == 0 && (y % 100 != 0 || y % 400 == 0)

/-- The days of the month of index `m` (0 for January) of the year `y`. -/
def monthDays (m y : Nat) : Nat :=
  match m with
  | 1 => if leapYear y then 29 else 28
  | 3 | 5 | 8 | 10 => 30
  | _ => 31

/-- `d` is a `__DATE__` expansion: `"Mmm dd yyyy"` with its quotes, the
day's first character a space when it is below 10 (C17 6.10.8.1p1), a
day of that month of that year, and the year in decimal of four or more
digits with no leading zero, as the frontend renders it. -/
def dateWordOk (d : String) : Bool :=
  match d.toList with
  | '"' :: m1 :: m2 :: m3 :: ' ' :: d1 :: d2 :: ' ' :: rest =>
    let mon := String.ofList [m1, m2, m3]
    -- `toNat?`: a day that is not digits (refused below) is no panic.
    let day := ((String.ofList (if d1 == ' ' then [d2] else [d1, d2])).toNat?).getD 0
    monthNames.contains mon && (d1 == ' ' || d1.isDigit) && d2.isDigit &&
      !(d1 == ' ' && d2 == '0') && d1 != '0' &&
      (match rest.reverse with
       | '"' :: ys =>
         let yd := ys.reverse
         yd.length ≥ 4 && yd.all Char.isDigit && yd.head? != some '0' &&
           day ≤ monthDays (monthNames.idxOf mon) (String.ofList yd).toNat!
       | _ => false)
  | _ => false

/-- `t` is a `__TIME__` expansion: `"hh:mm:ss"` with its quotes (C17
6.10.8.1p1), each field two digits in range, the seconds below 60 (the
frontend computes them modulo 60). -/
def timeWordOk (t : String) : Bool :=
  match t.toList with
  | ['"', h1, h2, ':', m1, m2, ':', s1, s2, '"'] =>
    [h1, h2, m1, m2, s1, s2].all Char.isDigit &&
      (String.ofList [h1, h2]).toNat! < 24 && (String.ofList [m1, m2]).toNat! < 60 &&
      (String.ofList [s1, s2]).toNat! < 60
  | _ => false

/-- FNV-1a, 64 bits, of the UTF-8 bytes of `s` (a diagnostic hash, not a
security one). -/
def fnv1a64 (s : String) : UInt64 :=
  s.toUTF8.foldl (fun h b => (h ^^^ b.toUInt64) * 0x100000001b3) 0xcbf29ce484222325

/-- `n` in lowercase hexadecimal, 16 digits. -/
def hex16 (n : UInt64) : String :=
  let d := Nat.toDigits 16 n.toNat
  String.ofList (List.replicate (16 - d.length) '0' ++ d)

/-- The code-model field of a descriptor: the PIE level (`0`, `1` or
`2`), or `pic1` or `pic2` for a PIC level without PIE. A pair that is
not one of those five (both levels nonzero, or a level above 2) gets a
word `codeModelOfWord` refuses, so that it cannot be read back as
another. -/
def codeModelWord (pie pic : Nat) : String :=
  if pic == 0 then toString pie else if pie == 0 then s!"pic{pic}" else s!"{pie}+pic{pic}"

/-- The PIE and PIC levels of a descriptor's code-model field
(`codeModelWord`), or none if it is not one. -/
def codeModelOfWord : String → Option (Nat × Nat)
  | "0" => some (0, 0) | "1" => some (1, 0) | "2" => some (2, 0)
  | "pic1" => some (0, 1) | "pic2" => some (0, 2)
  | _ => none

/-- The stack-clash field of a descriptor under `-fstack-clash-protection`
(empty without it), in both formats (`Record.encode`, `FrozenNote.encode`). -/
def stackClashWord : String := "stack-clash"

/-- The debug field of a descriptor: empty at level 0, else `gL:V` for
level `L` (1 or 2) and DWARF version `V` (2 to 5). A pair that is not
one of those (a level above 2, a version outside 2 to 5, or a version
at level 0) gets a word `debugOfWord` refuses, so that it cannot be read
back as another. -/
def debugWord (level version : Nat) : String :=
  if level == 0 && version == 0 then "" else s!"g{level}:{version}"

/-- The debug level and DWARF version of a descriptor's debug field
(`debugWord`), or none if it is not one. -/
def debugOfWord (w : String) : Option (Nat × Nat) :=
  if w.isEmpty then some (0, 0) else
    match w.splitOn ":" with
    | [l, v] =>
      match (if l.startsWith "g" then (l.drop 1).toString.toNat? else none), v.toNat? with
      | some l, some v => if (l == 1 || l == 2) && 2 ≤ v && v ≤ 5 && w == debugWord l v then some (l, v) else none
      | _, _ => none
    | _ => none

/-- The record's descriptor: its fields, each followed by a NUL byte (no
field contains one: they are paths and command-line words). -/
def Record.encode (r : Record) : String :=
  String.join (([version, r.path, r.canonical, r.cwd, r.tag, r.hash, r.std, toString r.flexArrays.val,
    if r.noWarnings then "w" else "",
    codeModelWord r.pie r.pic, optLevelName r.level, if r.hidden then "hidden" else "",
    if r.stackClash then stackClashWord else "", debugWord r.debugLevel r.dwarfVersion, r.compDir, r.cpath,
    r.cIncludePath, r.transDate, r.transTime, toString r.cppArgs.length] ++ r.cppArgs ++ [toString r.debugMaps.length] ++
    r.debugMaps.flatMap (fun (a, b) => [a, b])).map (· ++ "\x00"))

/-- The first field of the record of a frozen unit (`lean-cc
--compile-frozen`, docs/LVCC-COMPILE.md, *Frozen units*), compiled from an
AST without its source: `-2` since the record names the optimisation
level, `-3` since it names the stack-clash setting. -/
def frozenVersion : String := "vcc-unit-frozen-3"

/-- Why a frozen unit's record is not a source unit's (`decode`'s
refusal of one): a source unit is replayed from its source
(`CUnit.compileRecorded`), which a frozen unit does not have; the
driver's checked link and `--check-image` tell a frozen note apart
before `decode` and replay it from its AST record (`CheckImage.sidecarOf`). -/
def frozenRefusal : String :=
  s!"a unit record of a frozen-AST unit (format '{frozenVersion}', lean-cc --compile-frozen), which is compiled from an AST without its source, so it is not replayed from one: lean-cc's checked link replays it from its AST record (-fvcc-frozen-record=), lean-cc --check-image too (--ast-record=), and lean-cc --check-ast-record checks a frozen unit's object against its AST record"

/-- The record of a frozen unit (`frozenVersion`): the unit tag, the hash
of the printed assembly (as `Record`'s), the PIE level, the optimisation
level it was compiled at, whether it was compiled under
`-fstack-clash-protection` (`Frozen.Settings.stackClashProtection`, under
which its replays re-check the dynamic-allocation gate), and what the tag
is derived from (`Frozen.tagOf`: the namespace, the logical root and the
path in it). -/
structure FrozenNote where
  tag : String
  hash : String
  pie : Nat
  level : OptLevel := .O0
  stackClash : Bool := false
  ns : String
  root : String
  path : String
  deriving Repr, BEq, Inhabited

/-- A frozen unit's descriptor: its fields, each followed by a NUL byte
(none contains one: `Frozen.compile` refuses a namespace, root or path
with one). -/
def FrozenNote.encode (r : FrozenNote) : String :=
  String.join ([frozenVersion, r.tag, r.hash, toString r.pie, optLevelName r.level,
    if r.stackClash then stackClashWord else "", r.ns, r.root, r.path].map (· ++ "\x00"))

/-- A frozen unit's descriptor read back (`FrozenNote.encode`), or why it
is not one: a structural parse (its format word, nine terminated fields,
a PIE level of 0, 1 or 2, an optimisation level's spelling, a
stack-clash field that is `stackClashWord` or empty, and a
nonempty tag, namespace, root and path),
not a validation of its values. The hash and
the fields the tag is derived from are validated by the replay, which
compares the whole descriptor with the one its compilation gives
(`AstRecord.checkFrozen`). -/
def decodeFrozen (s : String) : Except String FrozenNote := do
  -- The format word first, whatever the layout after it, so that an
  -- older lean-cc's frozen note (`vcc-unit-frozen-2`, which has no
  -- stack-clash field) is named as one, not as a malformed current one.
  if let v :: _ := s.splitOn "\x00" then
    if v != frozenVersion && v.startsWith "vcc-unit-frozen-" && s.endsWith "\x00" then
      -- The earlier formats are an older lean-cc's; any other word is
      -- another lean-cc's, older or not.
      let who := if v == "vcc-unit-frozen-1" || v == "vcc-unit-frozen-2" then "an older" else "another"
      throw s!"a frozen unit record of format '{v}', not this lean-cc's '{frozenVersion}' (rebuild the frozen objects {who} lean-cc compiled)"
  match s.splitOn "\x00" with
  | [v, tag, hash, pie, level, scp, ns, root, path, ""] =>
    unless v == frozenVersion do throw s!"a unit record of format '{v}', not a frozen unit's '{frozenVersion}'"
    let some pie := (if pie == "0" || pie == "1" || pie == "2" then pie.toNat? else none)
      | throw "a frozen unit record whose PIE level is not 0, 1 or 2"
    let some level := optLevelOfName? level
      | throw "a frozen unit record whose optimisation level is not one this lean-cc knows"
    if scp != "" && scp != stackClashWord then throw "a frozen unit record with an unknown stack-clash field"
    if tag.isEmpty || ns.isEmpty || root.isEmpty || path.isEmpty then
      throw "a frozen unit record with an empty tag, namespace, root or path"
    pure { tag, hash, pie, level, stackClash := scp == stackClashWord, ns, root, path }
  | _ => throw "a frozen unit record without exactly its nine NUL-terminated fields"

/-- Adjacent fields as pairs: `[a, b, c, d]` is `[(a, b), (c, d)]` (a
trailing odd field dropped; `decode` checks the count first). -/
def pairsOf : List String → List (String × String)
  | a :: b :: rest => (a, b) :: pairsOf rest
  | _ => []

/-- Why a record's compilation directory is not one a compile gives, if
it is not (`CUnit.recordOf`): above level 0 it is the physical working
directory under the maps (`CUnit.debugCompDir`). The record's `cwd` is
that directory unless it is the `/` sentinel of an absolute source
(which a compile in `/` also writes), so the directory is then compared
with its mapped value; with the sentinel and no maps it is still an
absolute directory. At level 0 there is none, which `decode` checks. -/
def compDirProblem (debugLevel : Nat) (cwd : String) (maps : List (String × String)) (compDir : String) :
    Option String :=
  if debugLevel == 0 then none
  else if cwd != "/" && compDir != VerifiedCC.Target.mapName maps cwd then
    some "a unit record whose compilation directory is not its working directory under its debug prefix maps"
  else if cwd == "/" && maps.isEmpty && !compDir.startsWith "/" then
    some "a unit record with no debug prefix map whose compilation directory is not absolute"
  else none

/-- A descriptor read back (`Record.encode`), or why it is not one. -/
def decode (s : String) : Except String Record := do
  let fs := s.splitOn "\x00"
  -- Every field is terminated, so the last piece is empty.
  let some fs := (if fs.getLast? == some "" then some fs.dropLast else none)
    | throw "a unit record that does not end with a NUL byte"
  -- After the final NUL byte (above, so an unterminated descriptor is
  -- named as one whatever its format), the format word, whatever the
  -- layout after it (#187's second review): a record of an older lean-cc is named as one, and a frozen
  -- unit's (`frozenVersion`) as one, which no source replay takes.
  if let some v := fs.head? then
    if v == frozenVersion then throw frozenRefusal
    -- An older frozen format is named as a frozen one (`decodeFrozen`'s
    -- diagnostic), not as another lean-cc's source note.
    if v.startsWith "vcc-unit-frozen-" then
      match decodeFrozen s with
      | .error e => throw e
      | .ok _ => throw frozenRefusal
    if v != version then
      -- The earlier formats (`vcc-unit-1` to `vcc-unit-9`; `-7` added the
      -- debug field, `-8` the compilation directory and the debug prefix
      -- maps, `-9` the trailing-array level) are an older lean-cc's; any
      -- other word is another lean-cc's, older or not. The current one,
      -- `vcc-unit-10`, added the date and time of translation.
      let who := if ["vcc-unit-1", "vcc-unit-2", "vcc-unit-3", "vcc-unit-4", "vcc-unit-5", "vcc-unit-6", "vcc-unit-7", "vcc-unit-8", "vcc-unit-9"].contains v then "an older" else "another"
      throw s!"a unit record of format '{v}', not this lean-cc's '{version}' (rebuild the objects and archives {who} lean-cc compiled)"
  match fs with
  | _ :: path :: canonical :: cwd :: tag :: hash :: std :: fx :: w :: pie :: level :: vis :: scp :: dbg :: compDir :: cpath ::
      cIncludePath :: transDate :: transTime :: n :: rest =>
    let some k := n.toNat?
      | throw "a unit record whose argument count is not a number"
    let args := rest.take k
    let some (mn :: ms) := (if rest.length > k then some (rest.drop k) else none)
      | throw "a unit record whose argument count does not match"
    let some m := mn.toNat?
      | throw "a unit record whose debug prefix map count is not a number"
    if ms.length != 2 * m then throw "a unit record whose debug prefix map count does not match"
    let debugMaps := pairsOf ms
    -- A map's new prefix has no `=`: the flag is split at its last `=`
    -- (`Flags.debugMapOf?`), so only such a pair is one the replay's
    -- flags give again (`CUnit.replayDriverOptions`).
    if debugMaps.any (·.2.contains '=') then
      throw "a unit record with a debug prefix map whose new prefix contains '=', which no -fdebug-prefix-map= gives"
    let some flexArrays := (match fx with
        | "0" => some (0 : Fin 4) | "1" => some 1 | "2" => some 2 | "3" => some 3 | _ => none)
      | throw "a unit record whose trailing-array level is not 0, 1, 2 or 3"
    if w != "" && w != "w" then throw "a unit record with an unknown -w field"
    if vis != "" && vis != "hidden" then throw "a unit record with an unknown visibility field"
    if scp != "" && scp != stackClashWord then throw "a unit record with an unknown stack-clash field"
    let some (pie, pic) := codeModelOfWord pie
      | throw "a unit record whose code model is not 0, 1, 2, pic1 or pic2"
    let some level := optLevelOfName? level
      | throw "a unit record whose optimisation level is not one lean-cc accepts"
    let some (debugLevel, dwarfVersion) := debugOfWord dbg
      | throw "a unit record whose debug field is not empty or g1 or g2 with a DWARF version from 2 to 5"
    -- The compilation directory and the maps exist only above level 0.
    -- There the directory can be empty: a map can give it the empty
    -- spelling (`-fdebug-prefix-map=/build=` compiled in `/build`), which
    -- `as` writes as it is.
    if debugLevel == 0 && (!compDir.isEmpty || m != 0) then
      throw "a unit record with a compilation directory or debug prefix maps at debug level 0"
    if path.isEmpty || canonical.isEmpty || cwd.isEmpty || tag.isEmpty then
      throw "a unit record with an empty path, directory or tag"
    -- `CUnit.recordOf` records an absolute directory (the process's, or
    -- `/`), and the replay enters it (`CUnit.withRecordedCwd`): a
    -- relative one would be read against the caller's directory, not
    -- name the compile's.
    unless cwd.startsWith "/" do throw "a unit record whose working directory is not absolute"
    if let some e := compDirProblem debugLevel cwd debugMaps compDir then throw e
    -- Both or neither, each as the preprocessor spells it: the replay
    -- gives them to it as the two macros' expansions.
    unless (transDate.isEmpty && transTime.isEmpty) || (dateWordOk transDate && timeWordOk transTime) do
      throw "a unit record whose date and time of translation are not both empty or a __DATE__ and a __TIME__ expansion"
    pure { path, canonical, cwd, tag, hash, std, flexArrays, noWarnings := w == "w", pie, pic, level, hidden := vis == "hidden",
           stackClash := scp == stackClashWord, debugLevel, dwarfVersion, debugMaps, compDir, cppArgs := args, cpath,
           cIncludePath, transDate, transTime }
  | _ => throw "a unit record with too few fields"


/-- A record's unit by a short label, for a diagnostic: a frozen unit's
logical root and path, a source unit's path, or why the record cannot
be read. -/
def recordName (r : String) : String :=
  match decodeFrozen r, decode r with
  | .ok fz, _ => s!"the frozen unit {fz.root}/{fz.path}"
  | _, .ok d => d.path
  | _, .error e => e

/-- The bytes of `s`, as `as` source (`.byte`, 16 to a line). -/
def bytesAsm (b : ByteArray) : String := Id.run do
  let mut out := ""
  let l := b.toList
  let mut i := 0
  while i < l.length do
    let chunk := (l.drop i).take 16
    out := out ++ "\t.byte " ++ ", ".intercalate (chunk.map fun x => toString x.toNat) ++ "\n"
    i := i + 16
  return out

/-- The note holding the descriptor `desc`, as `as` source, appended to a
unit's assembly: a section of its own (`sectionName`, type `SHT_NOTE`, not
allocated), 4-byte aligned, with the owner `VCC` and the descriptor padded
to 4 bytes. -/
def noteAsm (desc : String) : String :=
  let d := desc.toUTF8
  s!"\n\t.section {sectionName},\"\",@note\n\t.balign 4\n\t.long 4\n\t.long {d.size}\n\t.long {noteType}\n" ++
    "\t.byte 86, 67, 67, 0\n" ++ bytesAsm d ++ "\t.balign 4\n"

/-! ## Reading notes -/

/-- The little-endian unsigned integer of `n` bytes at `off` of `b`, if
they are in it. -/
def readLE (b : ByteArray) (off n : Nat) : Option Nat :=
  if off + n ≤ b.size then
    some ((List.range n).foldr (fun i acc => acc * 256 + (b.get! (off + i)).toNat) 0)
  else none

/-- Starts with the ELF magic. -/
def isElf (b : ByteArray) : Bool :=
  b.size ≥ 4 && b.get! 0 == 0x7f && b.get! 1 == 0x45 && b.get! 2 == 0x4c && b.get! 3 == 0x46

/-- An ELF file for the target, as ld takes one for an x86-64 link: 64-bit
(`ELFCLASS64`), little-endian, machine `EM_X86_64` (62). -/
def elfForTarget (b : ByteArray) : Bool :=
  isElf b && b.size ≥ 20 && b.get! 4 == 2 && b.get! 5 == 1 && readLE b 18 2 == some 62

/-- Whether ld can link an archive whose ELF members are for the target
or not (`flags`, `elfForTarget`): one with all of them for it (or with
none) can, one with none of them for it cannot, and of a mix the scan
cannot tell (`none`). -/
def archiveCompat (flags : List Bool) : Option Bool :=
  if flags.all id then some true else if flags.all (!·) then some false else none

/-- The ELF type (`e_type`): 1 relocatable, 2 executable, 3 shared. -/
def elfType (b : ByteArray) : Option Nat := readLE b 16 2

/-- The NUL-terminated string at `off` of `b`. -/
def cstrAt (b : ByteArray) (off : Nat) : String := Id.run do
  let mut out : Array UInt8 := #[]
  let mut i := off
  while i < b.size && b.get! i != 0 do
    out := out.push (b.get! i); i := i + 1
  return String.fromUTF8! ⟨out⟩ |>.replace "\x00" ""

/-- The descriptors of the notes of owner `VCC` and type `noteType` in the
bytes `s` of a note section, or why they cannot be read (a truncated
note). Notes of another owner or type are skipped. -/
def notesOfSection (s : ByteArray) : Except String (List String) := do
  let mut out : Array String := #[]
  let mut off := 0
  let pad4 (n : Nat) := (n + 3) / 4 * 4
  while off < s.size do
    let some namesz := readLE s off 4 | throw "a truncated note"
    let some descsz := readLE s (off + 4) 4 | throw "a truncated note"
    let some ty := readLE s (off + 8) 4 | throw "a truncated note"
    let nameOff := off + 12
    let descOff := nameOff + pad4 namesz
    if descOff + descsz > s.size then throw "a truncated note"
    let name := cstrAt (s.extract nameOff (nameOff + namesz)) 0
    if name == owner && ty == noteType then
      match String.fromUTF8? (s.extract descOff (descOff + descsz)) with
      | some d => out := out.push d
      | none => throw "a unit record that is not UTF-8"
    off := descOff + pad4 descsz
  return out.toList

/-- The descriptors of the unit records in the ELF file `b` (64-bit,
little-endian): the notes of every section named `sectionName`, and
whether it has a section of GCC's LTO bytecode (`.gnu.lto_…`; PR 61's
fifth review). A file whose section headers cannot be read is an error,
not a file without records. -/
def elfScan (b : ByteArray) (strict : Bool := false) : Except String (List String × Bool) := do
  unless isElf b do throw "not an ELF file"
  unless b.get! 4 == 2 && b.get! 5 == 1 do throw "not a 64-bit little-endian ELF file"
  let some shoff := readLE b 0x28 8 | throw "a truncated ELF header"
  let some shentsize := readLE b 0x3a 2 | throw "a truncated ELF header"
  let some shnum0 := readLE b 0x3c 2 | throw "a truncated ELF header"
  let some shstrndx0 := readLE b 0x3e 2 | throw "a truncated ELF header"
  if shoff == 0 then return ([], false)
  if shentsize < 64 then throw "ELF section headers too small"
  -- Extended numbering (gABI), as `VerifiedCC.Target.Elf`'s header reader:
  -- with more sections than `e_shnum` holds, it is 0 and the count is
  -- section header 0's `sh_size`; an `e_shstrndx` of `SHN_XINDEX` means
  -- the index is its `sh_link` (PR 61's first review).
  let shnum ← if shnum0 == 0 then
      match readLE b (shoff + 32) 8 with
      | some n => pure n
      | none => throw "a truncated section header 0"
    else pure shnum0
  let shstrndx ← if shstrndx0 == 0xffff then
      match readLE b (shoff + 40) 4 with
      | some n => pure n
      | none => throw "a truncated section header 0"
    else pure shstrndx0
  if shnum == 0 then return ([], false)
  -- The table and the name table's index are checked before the headers
  -- are read, as `VerifiedCC.Target.Elf`'s reader does: an extended count
  -- is a 64-bit field of the input (PR 61's second review).
  if shoff + shnum * shentsize > b.size then throw "the section header table is outside the file"
  if shstrndx ≥ shnum then throw "the section name table's index is out of range"
  let hdr (i : Nat) : Except String (Nat × Nat × Nat × Nat) := do
    let h := shoff + i * shentsize
    let some nm := readLE b h 4 | throw "a truncated section header"
    let some ty := readLE b (h + 4) 4 | throw "a truncated section header"
    let some off := readLE b (h + 24) 8 | throw "a truncated section header"
    let some sz := readLE b (h + 32) 8 | throw "a truncated section header"
    pure (nm, ty, off, sz)
  let (_, _, stroff, strsz) ← hdr shstrndx
  if stroff + strsz > b.size then throw "the section name table is outside the file"
  let mut out : List String := []
  let mut lto := false
  let mut odd : Option String := none
  for i in List.range shnum do
    let (nm, ty, off, sz) ← hdr i
    let name := if nm < strsz then cstrAt b (stroff + nm) else ""
    if name.startsWith ".gnu.lto_" then lto := true
    if odd.isNone && name.toList.any (fun (c : Char) => c.toNat ≤ 0x20 || c.toNat == 0x7f) then odd := some name
    -- SHT_NOBITS (8) has no bytes in the file.
    if ty != 8 && nm < strsz && name == sectionName then
      if off + sz > b.size then throw s!"the section {sectionName} is outside the file"
      out := out ++ (← notesOfSection (b.extract off (off + sz)))
  -- A file with records whose section names have a space or a control
  -- character (a line break among them) is refused: GNU ld prints the
  -- names raw in its map, which the checks read by lines and columns, so
  -- such a name could make the map misplace the file's bytes (round 8 of
  -- the review of PR #667). lean-cc's own objects have none. Only with
  -- `strict` (the inputs of a `-shared` link, `prescan`).
  if let some nm := odd then
    unless out.isEmpty || !strict do
      throw s!"a file with lean-cc's unit records has a section named {repr nm}, with a space or a control character, for which the linker's map cannot be read with confidence"
  return (out, lto)

/-- The unit records in the ELF file `b` (`elfScan`). -/
def notesOfElf (b : ByteArray) : Except String (List String) :=
  (·.1) <$> elfScan b

/-- A member of an archive: its name and, for a regular archive, its
bytes (a thin archive's member is the file its name gives). -/
structure Member where
  name : String
  data : Option ByteArray
  /-- For a thin archive's reference into a regular archive (GNU `ar -T`
  of an archive: the name `/NAMEOFFSET:MEMBEROFFSET`), the offset of the
  member's header in the archive `name` names. -/
  nested : Option Nat := none

/-- The members of the archive `b` (`!<arch>` or GNU's thin `!<thin>`),
the symbol tables and the long-name table excluded, or why it cannot be
read. -/
def members (b : ByteArray) : Except String (List Member) := do
  let magic := String.fromUTF8? (b.extract 0 8)
  let thin ← match magic with
    | some "!<arch>\n" => pure false
    | some "!<thin>\n" => pure true
    | _ => throw "not an archive"
  let field (o n : Nat) : String :=
    ((String.fromUTF8? (b.extract o (o + n))).getD "").trimAsciiEnd.toString
  let mut off := 8
  let mut long : ByteArray := .empty
  let mut out : Array Member := #[]
  while off + 60 ≤ b.size do
    let name := field off 16
    let some size := (field (off + 48) 10).toNat? | throw "an archive member with a bad size"
    let dataOff := off + 60
    let special := name == "/" || name == "/SYM64/" || name == "//"
    -- A thin archive stores the long-name table and the symbol table, not
    -- the members.
    let stored := !thin || special
    if stored && dataOff + size > b.size then throw "a truncated archive member"
    if name == "//" then long := b.extract dataOff (dataOff + size)
    else if !special then
      let longName (k : Nat) : String :=
        let s := cstrAt long k
        (s.splitOn "/\n").headD s |>.replace "\n" ""
      let (n, nested) ← if name.startsWith "/" then
          match ((name.drop 1).toString.splitOn ":").map String.toNat? with
          | [some k] => pure (longName k, none)
          -- A thin archive's member of a regular archive (PR 61's first
          -- review): the archive's name, and the member's offset in it.
          | [some k, some m] =>
            if thin then pure (longName k, some m)
            else throw s!"an archive member name '{name}' outside a thin archive"
          | _ => throw s!"an archive member name '{name}' that is not a long-name reference"
        else pure (if name.endsWith "/" then (name.dropEnd 1).toString else name, none)
      out := out.push { name := n, data := if thin then none else some (b.extract dataOff (dataOff + size)), nested }
    off := if stored then dataOff + size + size % 2 else dataOff
  return out.toList

/-- The bytes of the member whose header is at `off` of the regular
archive `b` (a thin archive's nested reference, `Member.nested`). -/
def memberAt (b : ByteArray) (off : Nat) : Except String ByteArray := do
  unless String.fromUTF8? (b.extract 0 8) == some "!<arch>\n" do throw "a nested member outside a regular archive"
  let some size := ((String.fromUTF8? (b.extract (off + 48) (off + 58))).getD "").trimAscii.toString.toNat?
    | throw "a nested archive member with a bad size"
  if off < 8 || off + 60 + size > b.size then throw "a truncated nested archive member"
  pure (b.extract (off + 60) (off + 60 + size))

/-- The bytes of the member `m` of the archive at `path` (a thin
archive's members are the files their names give, relative to the
archive's directory). -/
def memberData (path : String) (m : Member) : IO ByteArray := do
  match m.data with
  | some d => pure d
  | none =>
    let dir := (System.FilePath.mk path).parent.getD "."
    let f := if m.name.startsWith "/" then m.name else (dir / m.name).toString
    let b ← IO.FS.readBinFile f
    match m.nested with
    | none => pure b
    | some off =>
      match memberAt b off with
      | .ok d => pure d
      | .error e => throw (IO.userError s!"lean-cc: {path}({m.name}): {e}")

/-- Is `b` an archive (`!<arch>` or `!<thin>`)? -/
def isArchive (b : ByteArray) : Bool :=
  let m := String.fromUTF8? (b.extract 0 8)
  m == some "!<arch>\n" || m == some "!<thin>\n"

/-- The file a thin archive's member `m` of the archive at `path` is read
from (none for a member held in the archive). -/
def memberFile (path : String) (m : Member) : Option String :=
  match m.data with
  | some _ => none
  | none =>
    let dir := (System.FilePath.mk path).parent.getD "."
    some (if m.name.startsWith "/" then m.name else (dir / m.name).toString)

/-- The lexer's state in a linker script (`scriptTokens`): in plain
text, a quoted name, a `/* … */` comment or a `#` comment. -/
inductive ScriptLex where
  | text | quote | block | line

/-- The pending word `cur` (reversed) pushed onto `acc` as an unquoted
token, if there is one. -/
def scriptFlush (cur : List Char) (acc : List (String × Bool)) : List (String × Bool) :=
  if cur.isEmpty then acc else (String.ofList cur.reverse, false) :: acc

/-- The tokens of a linker script, in order, each with whether it was
quoted (Codex round 1 on PR #128): words, quoted names (a quoted
`OUTPUT_FORMAT` is a file name, not the directive) and the punctuation
`( ) , ; { } =`, without `/* … */` comments and `#` comments to the end
of the line (outside quotes; an unterminated comment or quote runs to
the end). -/
def scriptTokens (t : String) : List (String × Bool) :=
  let rec go : List Char → ScriptLex → List Char → List (String × Bool) → List (String × Bool)
    | [], .quote, cur, acc => ((String.ofList cur.reverse, true) :: acc).reverse
    | [], _, cur, acc => (scriptFlush cur acc).reverse
    | '*' :: '/' :: r, .block, _, acc => go r .text [] acc
    | _ :: r, .block, _, acc => go r .block [] acc
    | '\n' :: r, .line, _, acc => go r .text [] acc
    | _ :: r, .line, _, acc => go r .line [] acc
    | '"' :: r, .quote, cur, acc => go r .text [] ((String.ofList cur.reverse, true) :: acc)
    | c :: r, .quote, cur, acc => go r .quote (c :: cur) acc
    | '/' :: '*' :: r, .text, cur, acc => go r .block [] (scriptFlush cur acc)
    | '#' :: r, .text, cur, acc => go r .line [] (scriptFlush cur acc)
    | '"' :: r, .text, cur, acc => go r .quote [] (scriptFlush cur acc)
    | c :: r, .text, cur, acc =>
      if c.isWhitespace then go r .text [] (scriptFlush cur acc)
      else if "(),;{}=".contains c then go r .text [] ((c.toString, false) :: scriptFlush cur acc)
      else go r .text (c :: cur) acc
  go t.toList .text [] []

/-- The arguments of each `OUTPUT_FORMAT` directive of a linker script,
in order, unquoted (`scriptTokens`: a directive is the unquoted word
`OUTPUT_FORMAT` followed by `(`; Codex round 1 on PR #128). -/
def scriptFormats (t : String) : List (List String) :=
  let rec go : List (String × Bool) → Option (List String) → List (List String) → List (List String)
    | [], some args, acc => (args.reverse :: acc).reverse
    | [], none, acc => acc.reverse
    | (")", false) :: r, some args, acc => go r none (args.reverse :: acc)
    | (",", false) :: r, some args, acc => go r (some args) acc
    | (w, _) :: r, some args, acc => go r (some (w :: args)) acc
    | ("OUTPUT_FORMAT", false) :: ("(", false) :: r, none, acc => go r (some []) acc
    | _ :: r, none, acc => go r none acc
  go (scriptTokens t) none []

/-- Whether ld links a linker script found for a `-l` into an x86-64
link, by the arguments of its `OUTPUT_FORMAT` directives (`fs`,
`scriptFormats`): only if every one's first argument, the format it
selects, is `elf64-x86-64`, the link's format; ld skips a script that
selects any other ("skipping incompatible", Codex round 6 on PR 61 and
round 1 on PR #128), whether BFD knows it or not. A script without the
directive is linked. Under `-EL` (`littleEndian`) a directive of three
arguments selects its third, little-endian, one: that is not modelled,
so the scan cannot tell (`none`). -/
def scriptFormatsCompat (fs : List (List String)) (littleEndian : Bool) : Option Bool :=
  if littleEndian && fs.any (·.length == 3) then none
  else some (fs.all fun args => args.head? == some "elf64-x86-64")

/-- A linker script's tokens (`scriptTokens`) outside parentheses, where
its commands are: inside them are operands, file names among them
(`INPUT(INCLUDE)`, `INPUT(INSERT AFTER)`; Codex round 5 on PR #128). -/
def scriptTopTokens (t : String) : List (String × Bool) :=
  let rec go : List (String × Bool) → Nat → List (String × Bool) → List (String × Bool)
    | [], _, acc => acc.reverse
    | ("(", false) :: r, d, acc => go r (d + 1) acc
    | (")", false) :: r, d, acc => go r (d - 1) acc
    | tok :: r, 0, acc => go r 0 (tok :: acc)
    | _ :: r, d, acc => go r d acc
  go (scriptTokens t) 0 []

/-- Whether a linker script has an `INSERT` command (`scriptTokens`):
given with `-T`, it augments ld's default script instead of replacing
it, which the scan does not model (Codex round 3 on PR #128). The
command is `INSERT AFTER` or `INSERT BEFORE`; an `INSERT` otherwise is a
file name, as in `INPUT(INSERT)` (Codex round 4 on PR #128), as is a
word inside parentheses (`scriptTopTokens`; round 5). -/
def scriptInserts (t : String) : Bool :=
  let ts := scriptTopTokens t
  (ts.zip (ts.drop 1)).any fun (a, b) =>
    a == ("INSERT", false) && (b == ("AFTER", false) || b == ("BEFORE", false))

/-- Why a linker script given with `-T` (its text `t`, named `s`) is one
the scan does not model: it has `INSERT` (`scriptInserts`), or an
`INCLUDE`, whose script the scan does not follow (Codex round 4 on PR
#128). -/
def scriptUnmodelled (s t : String) : Option String :=
  if scriptInserts t then
    some s!"the linker script '{s}' has INSERT, so it augments ld's default script, which the scan does not model with it"
  else if (scriptTopTokens t).any (· == ("INCLUDE", false)) then
    some s!"the linker script '{s}' has INCLUDE, whose script the scan does not follow"
  else none

/-- Whether ld can link the file at `path` into an x86-64 link, as it
decides for a `-l` candidate, which it skips when it cannot (PR 61's
second review): an ELF file if it is for the target (`elfForTarget`), an
archive by its ELF members (`archiveCompat`), and any other file (a
linker script, such as a `libc.so` that is one) can, unless an
`OUTPUT_FORMAT` of it selects another format (`scriptFormatsCompat`;
under `-EL`, `littleEndian`, a directive of three arguments cannot be
told; Codex round 6 on PR 61 and round 1 on PR #128). A thin archive's member whose file is gone is passed over, as
when the archive is named (`memberNotes`: an error only if the link
includes it), except the first, which ld probes to judge the archive
(Codex round 1 on PR #128): then the scan cannot tell. `none` when the
scan cannot tell (a file or member that cannot be read, an archive of
both, a thin archive whose first member is gone). -/
def compatible (path : String) (littleEndian : Bool := false) : IO (Option Bool) := do
  let b ← try IO.FS.readBinFile path catch _ => return none
  if isElf b then return some (elfForTarget b)
  if !isArchive b then
    match String.fromUTF8? b with
    | some s => return scriptFormatsCompat (scriptFormats s) littleEndian
    | none => return some true
  match members b with
  | .error _ => return none
  | .ok ms =>
    let mut flags : List Bool := []
    let mut first := true
    for m in ms do
      if let some f := memberFile path m then
        unless ← System.FilePath.pathExists f do
          if first then return none
          continue
      first := false
      let d ← try memberData path m catch _ => return none
      if isElf d then flags := elfForTarget d :: flags
    return archiveCompat flags

/-- The kind of a link input, as read from its bytes. -/
inductive Kind where
  | object | executable | shared | archive | other
  deriving BEq, Repr

/-- The unit records of the member `m` of the archive at `path`, and
whether it is GCC LTO bytecode, or `none` when it is a thin archive's
member whose file is gone (an error only if the link includes it, PR
61's fifth review: ld does not read a member it does not need). A member
that is no ELF file for the target (`elfForTarget`: a 32-bit object)
carries none, as ld skips it (PR 61's fifth review). -/
def memberNotes (path : String) (m : Member) (strict : Bool := false) : IO (Option (List String × Bool)) := do
  if let some f := memberFile path m then
    unless ← System.FilePath.pathExists f do return none
  let data ← memberData path m
  unless elfForTarget data do return some ([], false)
  match elfScan data strict with
  | .ok r => return some r
  | .error e => throw (IO.userError s!"lean-cc: {path}({m.name}): {e}")

/-- The unit records of the link input `path`, with its kind and whether
it holds GCC LTO bytecode (`scanFile`; `notesOfFile` without the latter):
those of an ELF file, or of every member of an archive (a thin archive's
members are read from the files they name, relative to the archive's
directory; one whose file is gone, or which is
not for the target, has none, `memberNotes`). Any other file (a linker
script) has none. -/
def scanFile (path : String) (strict : Bool := false) :
    IO (Kind × List String × Bool) := do
  let b ← IO.FS.readBinFile path
  if isElf b then
    let k := match elfType b with
      | some 1 => Kind.object | some 2 => .executable | some 3 => .shared | _ => .other
    match elfScan b strict with
    | .ok (ns, lto) => return (k, ns, lto)
    | .error e => throw (IO.userError s!"lean-cc: {path}: {e}")
  match members b with
  | .error _ => return (.other, [], false)
  | .ok ms =>
    let mut out : List String := []
    let mut lto := false
    for m in ms do
      match ← memberNotes path m strict with
      | some (ns, l) => out := out ++ ns; lto := lto || l
      | none => pure ()
    return (.archive, out, lto)

/-- The unit records of the link input `path`: those of an ELF file, or of
every member of an archive (a thin archive's members are read from the
files they name, relative to the archive's directory); with the input's
kind. Any other file (a linker script) has none. -/
def notesOfFile (path : String) :
    IO (Kind × List String) :=
  (fun (k, ns, _) => (k, ns)) <$> scanFile path

/-- One occurrence of a unit record in a link's inputs, for a link
outside the check's scope (settled items 23 and 25 of #1068): the
record, the verdict on the object that carries it (`walk`: whether its
symbol table has a common row, or `none` when it cannot be read, or for
a record of assembly this link assembles, which has no object), and,
for an archive's member, the archive's path and the member's name, by
which the link's map shows whether the link included it
(`selectedOwners`). -/
structure OwnerRow where
  record : String
  verdict : Option Bool
  member : Option (String × String) := none
  deriving BEq, Repr

/-- **Each record's owner, judged by `walk`** (settled item 22 of
#1068, as amended by items 23 and 25): for the link input `path`, an
object or an archive, each unit record its objects carry (`elfScan`),
with `walk` of the bytes of the object that carries it (the file, or the
archive's member, named in the row): for the driver,
`CheckImage.commonRowsOf`. A thin archive's member whose file is gone,
or one not for the target, has no records and gives none here, as
`memberNotes`. Read only for a link outside the check's scope. -/
def scanCommons (path : String) (walk : ByteArray → Option Bool) : IO (List OwnerRow) := do
  let b ← IO.FS.readBinFile path
  if isElf b then
    return match elfScan b with
      | .ok (ns, _) => ns.map fun r => { record := r, verdict := walk b }
      | .error _ => []
  match members b with
  | .error _ => return []
  | .ok ms =>
    let mut out : List OwnerRow := []
    for m in ms do
      if let some f := memberFile path m then
        unless ← System.FilePath.pathExists f do continue
      let data ← memberData path m
      unless elfForTarget data do continue
      if let .ok (ns, _) := elfScan data then
        out := out ++ ns.map fun r => { record := r, verdict := walk data, member := some (path, m.name) }
    return out

/-- **The occurrences the link included** (settled item 25 of #1068),
of the pre-scan's `rows`, by the names of the files its map lists
(`mapOwners`, kept and discarded input sections; `none` when the link
has no map that can be read): an object on the command line, or
assembly this link assembles, always. An archive's member when the map
names it as GNU ld spells it: a regular archive's as `ARCHIVE(MEMBER)`,
with `ARCHIVE` the same file (its real path) and `MEMBER` its name, at
any `(` of the name; a thin archive's by its file's path (P17;
`memberFile`, compared as `CommonEvidence.memberCandidates` does, and by
real path). Without a map, every member counts as possibly included;
and so does a member that cannot be told from the map's names: a thin
archive's member that names another archive's member, a member of an
archive that cannot be read, and every member of an archive the map
names with a member it does not have (#1115's seventh review: against
all its members, so that a member without records the link took does
not mark the others). Each fails closed: a member counted so is judged
as an included one. -/
def selectedOwners (rows : List OwnerRow) (owners : Option (Array String)) : IO (List OwnerRow) := do
  let some owners := owners | return rows
  let real (p : String) : IO String := do
    try pure (← IO.FS.realPath p).toString catch _ => pure p
  let norm (p : String) : String :=
    (if p.startsWith "/" then "/" else "") ++ "/".intercalate ((p.splitOn "/").filter fun c => c != "." && c != "")
  -- Each `ARCHIVE(MEMBER)` reading of the map's names, by the archive's
  -- real path (every `(` that leaves an existing file before it).
  let mut named : List (String × String) := []
  for n in owners do
    unless n.endsWith ")" do continue
    let parts := n.splitOn "("
    for i in List.range parts.length do
      if i == 0 then continue
      let ar := "(".intercalate (parts.take i)
      if (← System.FilePath.pathExists ar) && !(← System.FilePath.isDir ar) then
        named := named ++ [(← real ar, ("(".intercalate (parts.drop i)).dropEnd 1 |>.toString)]
  -- The map's names as paths: a thin member's spelling.
  let mut paths : List String := []
  for n in owners do
    paths := paths ++ [norm n, ← real n]
  -- Each archive's members, read once (`none`: it cannot be read).
  let mut cache : Std.HashMap String (Option (List Member)) := {}
  let mut out : List OwnerRow := []
  for row in rows do
    match row.member with
    | none => out := out ++ [row]
    | some (ar, m) =>
      let ms ← match cache.get? ar with
        | some ms => pure ms
        | none => do
          let ms ← try pure ((members (← IO.FS.readBinFile ar)).toOption) catch _ => pure none
          cache := cache.insert ar ms
          pure ms
      let some ms := ms | out := out ++ [row]; continue
      let ra ← real ar
      let ofAr := named.filter (·.1 == ra)
      let unresolved := ofAr.any fun (_, n) => !ms.any (·.name == n)
      let mine := ms.filter (·.name == m)
      let taken ← mine.anyM fun mem => do
        match memberFile ar mem with
        | none => pure (ofAr.any (·.2 == m))
        | some f =>
          if mem.nested.isSome then pure true
          else pure (paths.contains (norm f) || paths.contains (← real f))
      if mine.isEmpty || taken || unresolved then out := out ++ [row]
  return out

/-- The descriptors of the notes `noteAsm` wrote into the assembly `text`
(`lean-cc -S`'s output, assembled by the link that names it): each
`.section` line of `sectionName` followed by `noteAsm`'s lines, its
descriptor's bytes read back from the `.byte` lines. Assembly that writes
a note otherwise is not read here; what it puts in the image is checked
after the link (`prescan`). -/
def notesOfAsm (text : String) : List String := Id.run do
  -- An array, so that the lookahead is constant time and the scan linear
  -- in the lines (PR 61's first review: foreign assembly of 100,000 lines).
  let ls := ((text.splitOn "\n").map (·.trimAscii.toString)).toArray
  let head := s!".section {sectionName},\"\",@note"
  let mut out : Array String := #[]
  let mut i := 0
  while i < ls.size do
    if ls[i]! == head && ls[i+1]? == some ".balign 4" && ls[i+2]? == some ".long 4" &&
        ls[i+5]? == some ".byte 86, 67, 67, 0" then
      let n := ((ls[i+3]!.drop 6).toString.toNat?).getD 0
      let mut bytes : Array UInt8 := #[]
      let mut j := i + 6
      while j < ls.size && ls[j]!.startsWith ".byte " do
        for w in ((ls[j]!.drop 6).toString.splitOn ",") do
          bytes := bytes.push (w.trimAscii.toString.toNat?.getD 0).toUInt8
        j := j + 1
      if bytes.size == n && ls[i+4]? == some s!".long {noteType}" then
        if let some d := String.fromUTF8? ⟨bytes⟩ then out := out.push d
      i := j
    else i := i + 1
  return out.toList

/-! ## The pre-scan of a link -/

/-- The library directories of the host gcc (`gcc -print-search-dirs`,
its `libraries: =` line, with the user's `-B` and `--sysroot=`, `tools`),
searched after the `-L` directories. -/
def gccLibraryDirs (tools : Array String := #[]) : IO (List String) := do
  -- In the C locale, whose `libraries: =` is read (PR 61's fourth review).
  let out ← IO.Process.output { cmd := "gcc", args := tools ++ #["-print-search-dirs"], env := #[("LC_ALL", some "C")] }
  if out.exitCode != 0 then return []
  match (out.stdout.splitOn "\n").find? (·.startsWith "libraries: =") with
  | some l => return ((dropS l "libraries: =".length).splitOn ":").filter (· != "")
  | none => return []

/-- The directories of the `SEARCH_DIR` commands in GNU ld's default
linker script (`verbose`, its `--verbose` output), in order, which ld
searches for `-l` after every `-L` (Codex round 6 on PR 61:
`/usr/local/lib64`, say); a directory written `=DIR` is read against
`sysroot`. -/
def ldSearchDirs (verbose sysroot : String) : List String :=
  ((verbose.splitOn "SEARCH_DIR(\"").drop 1).filterMap fun piece =>
    match piece.splitOn "\")" with
    | d :: _ :: _ =>
      if d.isEmpty || d.contains '"' || d.contains '\n' then none
      else some (if d.startsWith "=" then sysroot ++ dropS d 1 else d)
    | _ => none

/-- Why the linker gcc names for this link (`prog`, the answer of `gcc
-print-prog-name=ld`) may not be the one it runs, given the `-fuse-ld=`
selector `fuseLd` (Codex round 2 on PR #128: on GCC 11, `-fuse-ld=lld`
names plain `ld` while collect2 runs `ld.lld`): unless the name is
`ld.X` for `-fuse-ld=X`, which linker runs, and so which default
directories it searches, is not known. -/
def linkerSelectionProblem (fuseLd : Option String) (prog : String) : Option String :=
  match fuseLd with
  | none => none
  | some x =>
    if (System.FilePath.mk prog).fileName == some s!"ld.{x}" then none
    else some s!"with -fuse-ld={x}, gcc names its linker '{prog}', not ld.{x}, so which linker the link runs, and where it searches for -l, is not known"

/-- Why the linker script `s` given with `-T` makes the link's search for
`-l` one the scan does not model: it is not a file as
named, so that ld looks for it in the `-L` directories, which is not
modelled (Codex round 4 on PR #128), it is not a regular file (a FIFO,
which reading would drain before ld opens it: it is not opened; round
5), it is not text, or its text is one the scan does not model
(`scriptUnmodelled`). -/
def scriptWhy (s : String) : IO (Option String) := do
  if !(← System.FilePath.pathExists s) || (← System.FilePath.isDir s) then
    return some s!"the linker script '{s}' is not a file as named, and ld's search for it through the -L directories is not modelled"
  let regular ← try pure ((← System.FilePath.metadata s).type == .file) catch _ => pure false
  if !regular then
    return some s!"the linker script '{s}' is not a regular file, so the scan cannot read it without consuming it"
  let text ← try pure (String.fromUTF8? (← IO.FS.readBinFile s)) catch _ => pure none
  match text with
  | some x => return scriptUnmodelled s x
  | none => return some s!"the linker script '{s}' cannot be read as text"

/-- The prefixes collect2 searches for the linker it runs: gcc's program
prefixes (`gcc -print-search-dirs`, its `programs: =` line, with the
user's `-B`, `--sysroot=` and `-fuse-ld=`, `tools`: the `-B` prefixes,
`COMPILER_PATH`'s and gcc's own; Codex round 4 on PR #128). Not `PATH`,
where collect2 looks for `ld` itself but not for `real-ld` or
`collect-ld` (round 5). -/
def linkerPrefixes (tools : Array String := #[]) : IO (List String) := do
  let out ← IO.Process.output { cmd := "gcc", args := tools ++ #["-print-search-dirs"], env := #[("LC_ALL", some "C")] }
  let progs := if out.exitCode != 0 then [] else
    match (out.stdout.splitOn "\n").find? (·.startsWith "programs: =") with
    | some l => ((dropS l "programs: =".length).splitOn ":").filter (· != "")
    | none => []
  return progs

/-- A `real-ld` or `collect-ld` under one of `prefixes`
(`linkerPrefixes`) that collect2 can run (a regular file this process
may execute), which it runs in preference to the `ld` that `gcc
-print-prog-name=ld` names (Codex rounds 3 and 4 on PR #128): which
linker the link runs is then not known, so the scan refuses rather than
guess. A prefix is joined to the name as given (`-B/x/pre-`) and as a
directory. -/
def linkerOverride (prefixes : List String) : IO (Option String) := do
  let r ← IO.Process.output { cmd := "sh", args := #["-c",
    "for p; do for n in real-ld collect-ld; do for f in \"$p$n\" \"$p/$n\"; do " ++
    "if [ -f \"$f\" ] && [ -x \"$f\" ]; then printf '%s' \"$f\"; exit 0; fi; done; done; done; exit 1",
    "sh"] ++ prefixes.toArray }
  return if r.exitCode == 0 && !r.stdout.isEmpty then some r.stdout else none

/-- GNU ld's default search directories for this link (`ldSearchDirs`):
from the default script of the linker gcc runs (`gcc -print-prog-name=ld`
with the user's `-B`, `--sysroot=` and `-fuse-ld=`, `tools`) for x86-64,
in the C locale, against the sysroot the link gives ld: the linker's own
`--sysroot=` (`ldSysroot`, `linkSysroot`), else the driver's last
`--sysroot=`, else the linker's default (`--print-sysroot`). None when
that linker reports no default script (not GNU ld). The second
component says why the linker gcc runs is not known
(`linkerSelectionProblem`, `linkerOverride`), when it is not: then no
directory is given. -/
def ldDefaultDirs (tools : Array String := #[]) (ldSysroot : Option String := none) :
    IO (List String × Option String) := do
  let env := #[("LC_ALL", some "C")]
  if let some f ← linkerOverride (← linkerPrefixes tools) then
    return ([], some s!"'{f}' is a linker gcc's collect2 runs in preference to the ld gcc names, so where the link searches for -l is not known")
  let p ← IO.Process.output { cmd := "gcc", args := tools ++ #["-print-prog-name=ld"], env }
  if p.exitCode != 0 then return ([], none)
  let ld := p.stdout.trimAscii.toString
  if ld.isEmpty then return ([], none)
  let fuseLd := (tools.toList.filterMap fun a =>
    if a.startsWith "-fuse-ld=" then some (dropS a "-fuse-ld=".length) else none).getLast?
  if let some why := linkerSelectionProblem fuseLd ld then return ([], some why)
  let v ← try IO.Process.output { cmd := ld, args := #["-m", "elf_x86_64", "--verbose"], env } catch _ => return ([], none)
  if v.exitCode != 0 then return ([], none)
  let sysroot ← match ldSysroot <|> (tools.toList.filterMap fun a =>
      if a.startsWith "--sysroot=" then some (dropS a "--sysroot=".length) else none).getLast? with
    | some r => pure r
    | none =>
      let r ← try IO.Process.output { cmd := ld, args := #["--print-sysroot"], env } catch _ => return ([], none)
      pure (if r.exitCode == 0 then r.stdout.trimAscii.toString else "")
  return (ldSearchDirs v.stdout sysroot, none)

/-- The file `-lNAME` (or `-l:FILE`) names, as ld finds it: in each
directory of `dirs` in order, `libNAME.so` then `libNAME.a`, or only
`libNAME.a` when linking statically (`-static`, `-Bstatic`); `-l:FILE` is
`FILE` itself. A candidate ld cannot link (`compatible`: a 32-bit
library, say) is skipped, as ld skips it; with a candidate of which the
scan cannot tell, the search stops at it, and the second component says
why. `littleEndian`: the link has `-EL` (`compatible`). -/
def findLib (dirs : List String) (static : Bool) (name : String) (littleEndian : Bool := false) :
    IO (Option String × Option String) := do
  let names := if name.startsWith ":" then [dropS name 1]
    else if static then [s!"lib{name}.a"] else [s!"lib{name}.so", s!"lib{name}.a"]
  for d in dirs do
    for n in names do
      let f := (System.FilePath.mk d / n).toString
      if ← System.FilePath.pathExists f then
        if !(← System.FilePath.isDir f) then
          match ← compatible f littleEndian with
          | some true => return (some f, none)
          | some false => pure ()
          | none => return (some f, some s!"whether ld can link '{f}' (for -l{name}) cannot be told")
  return (none, none)

/-- The linker's options after which it does not search its default
script's directories: a script of the link's own (`-T`, `--script`,
which replaces the default script) and `-nostdlib` (Codex round 1 on PR
#128). A default script of the link's own (`-dT`) is refused
(`ldUnmodelled`). -/
def ldScriptOptions : List String :=
  ["-T", "--script", "-script", "-nostdlib", "--nostdlib"]

/-- The options of `o` that select the tools gcc runs, which the
pre-scan's queries of gcc (`gccLibraryDirs`, `ldDefaultDirs`) are given:
`-B`, `--sysroot=` and the linker's selector `-fuse-ld=` (Codex round 1
on PR #128). -/
def scanTools (o : Options) : Array String :=
  (o.tools.filter fun ws => ws.any fun a =>
    a.startsWith "-B" || a.startsWith "--sysroot=" || a.startsWith "-fuse-ld=").flatten

/-- The linker's own sysroot (`ld`, its arguments): the last one
forwarded as `--sysroot=DIR`, which overrides gcc's (Codex round 1 on PR
#128). GNU ld honours only that spelling; another (`--sysroot DIR`,
`-sysroot=DIR`) is refused (`ldUnmodelled`). -/
def linkSysroot (ld : List Arg) : Option String :=
  (ld.filterMap fun a => match a.name?, a.words with
    | some "--sysroot", [w] => if w.startsWith "--sysroot=" then a.value? else none
    | _, _ => none).getLast?

/-- Why the linker's arguments `ld` make where it searches for `-l` a
matter the scan does not model, so that a link with records is refused
rather than guessed at (Codex rounds 2 and 3 on PR #128): a `-Y` path
(searched after the `-L` directories, before the default script's), or a
sysroot spelled otherwise than `--sysroot=DIR` (which GNU ld does not
honour as its sysroot), or a default script of the link's own (`-dT`,
with which ld still searches its built-in directories; Codex round 4 on
PR #128); a linker selector given to collect2 (`-Wl,-fuse-ld=`), and a
`--sysroot=` word that is not the option itself (another option's
operand), which GNU ld still takes for its sysroot (round 5). -/
def ldUnmodelled (ld : List Arg) : Option String :=
  ld.findSome? fun a => match a.name? with
    | some "-Y" => some s!"the linker's '{" ".intercalate a.words}' (a path ld searches before its default directories) is not modelled"
    | some "-dT" | some "--dT" | some "--default-script" | some "-default-script" =>
      some s!"the linker's default script '{" ".intercalate a.words}' (with which ld's search for -l is not modelled)"
    | some "--sysroot" | some "-sysroot" =>
      match a.words with
      | [w] => if w.startsWith "--sysroot=" then none
        else some s!"the linker's sysroot spelled '{w}' is not modelled (only --sysroot=DIR is)"
      | ws => some s!"the linker's sysroot spelled '{" ".intercalate ws}' is not modelled (only --sysroot=DIR is)"
    | _ =>
      if a.words.any fun w => w.startsWith "-fuse-ld" || w.startsWith "--fuse-ld" then
        some s!"the linker selector '{" ".intercalate a.words}' given to collect2 (which linker it runs is then not known to the scan) is not modelled"
      else if a.words.any (·.startsWith "--sysroot=") then
        some s!"'{" ".intercalate a.words}' has a --sysroot= word, which GNU ld takes for its sysroot wherever it is among its arguments, and the scan does not model"
      else none

/-- The linker scripts the link gives ld (`-T` of the driver or of the
linker, `--script`): those whose `INSERT` the scan reads
(`scriptInserts`). -/
def linkScripts (items : Array LinkItem) : List String :=
  ((driverLinkArgs items).filterMap fun (a, v) => if a == "-T" then v else none) ++
    (ldArgs items).filterMap fun a => match a.name? with
      | some "-T" | some "--script" | some "-script" => a.value?
      | _ => none

/-- Whether ld is given a linker script of the link's own (`-T`, the
driver's or the linker's: `ldScriptOptions`), which replaces its
default script, whose directories it then does not search, or the
linker's `-nostdlib`, which drops them too (Codex round 1 on PR #128). -/
def ownLinkScript (items : Array LinkItem) : Bool :=
  (driverLinkArgs items).any (fun (a, _) => a == "-T") ||
    (ldArgs items).any fun a => match a.name? with
      | some n => ldScriptOptions.contains n
      | none => false

/-- The linker options that set whether `-l` finds shared libraries, and
the state they set: `true` for static. -/
def staticFlags : List String := ["-Bstatic", "--Bstatic", "-dn", "--dn", "-non_shared", "--non_shared", "-static", "--static"]
def dynamicFlags : List String := ["-Bdynamic", "--Bdynamic", "-dy", "--dy", "-call_shared", "--call_shared"]

/-- What the pre-scan found: the records (`found`) and whether an input
holds GCC LTO bytecode (`lto`). -/
structure Prescan where
  found : List String := []
  lto : Bool := false
  /-- gcc's and ld's own library directories (`gccLibraryDirs`,
  `ldDefaultDirs`), read for a `-shared` link or one with `-l`: where
  the toolchain's linker scripts (`libc.so`) are. -/
  toolDirs : List String := []
  /-- Each occurrence of a record found, with its owner's verdict
  (`scanCommons`'s `walk`); a record of assembly this link assembles
  (`notesOfAsm`) has no object, and `none`. Kept only when `prescan` is
  given a `walk` (a link outside the check's scope: settled items 23
  and 25 of #1068). -/
  owners : List OwnerRow := []


/-- **The pre-scan** (docs/DRIVER.md, *Checking separate links*): the unit
records in the inputs of the link `o`, before it runs, so that a link
with lean-cc's units gets the check's link flags. It reads, in the
linker's order (`ldArgs`), every input that is not compiled here (an
object, an archive, a shared library) and every `-l` library, resolved as
ld resolves it: in the order of the `-L` options gcc gives ld, which
ld applies all of them to every `-l` in: the driver's `-L`, then the host
gcc's own directories (`gccLibraryDirs`, its `-B` directories among
them), then the linker's `-Wl,-L`, which gcc passes where they appear,
after its own (PR 61's third review), then the default script's
directories (`ldDefaultDirs`; Codex round 6 on PR 61), in the effective state of the link: static from the
start when `static0` (the driver's `-static`, or the `-static` that
`freestandingLink` adds), then `-Bstatic` and `-Bdynamic` (and their
other spellings) where they appear, `--push-state` saving the state and
`--pop-state` restoring it (PR 61's first review). What the scan cannot
model (a `--pop-state` without a `--push-state`, a `-L` read against the
sysroot, `=DIR` or `$SYSROOT…`) refuses a link with records. A shared
library's records, a checked library's included, are not the link's:
the library is foreign, part of the link's environment (PIC PR 6c,
#722; docs/design/CODE-MODELS.md section 10). A file that cannot be found
or read has no records here; the link's own map then decides
(`Driver/Main.lean`): every record in the output must be one this scan
found, and every record of an input the link included must be in the
output. Given `walk` (only for a link outside the check's scope), it
also keeps each record's owners' verdicts (`Prescan.owners`,
`scanCommons`). -/
def prescan (o : Options) (static0 : Bool) (walk : Option (ByteArray → Option Bool) := none) : IO Prescan := do
  -- C is compiled here (its units are known); assembly is assembled
  -- here, so its notes are read from its text (`notesOfAsm`).
  let compiledHere := (o.inputs.filter fun i => i.lang == .c || i.lang == .cpp_output).map (·.path)
  let asmHere := (o.inputs.filter fun i => i.lang == .asm || i.lang == .asmCpp).map (·.path)
  let ld := ldArgs o.items
  let driverL := (driverLinkArgs o.items).filterMap fun (a, v) =>
    if v.isNone && a.startsWith "-L" && a.length > 2 then some (dropS a 2) else none
  let ldL := ld.filterMap fun a => match a.name? with
    | some "-L" | some "--library-path" => a.value?
    | _ => none
  let needLibs := ld.any fun a => a.name? == some "-l" || a.name? == some "--library"
  let tools := scanTools o
  let ldSysroot := linkSysroot ld
  let littleEndian := ld.any fun a => a.name? == some "-EL" || a.name? == some "--EL"
  -- With a script of the link's own or ld's `-nostdlib` (`ownLinkScript`),
  -- the libraries are searched in the `-L` directories alone, and one not
  -- found there is refused below, since where ld then looks (the script's
  -- own `SEARCH_DIR`s) is not modelled.
  let ownScript := ownLinkScript o.items
  let needDirs := needLibs || o.shared
  let (defaults, defaultsWhy) ← if needDirs && !ownScript then ldDefaultDirs tools ldSysroot
    else pure ([], none)
  -- Then the default script's directories, after every `-L` (Codex
  -- round 6 on PR 61).
  let gccDirs ← if needDirs then gccLibraryDirs tools else pure []
  let dirs := driverL ++ gccDirs ++ ldL ++ defaults
  let mut unmodelled : Option String :=
    (driverL ++ ldL).find? (fun d => d.startsWith "=" || d.startsWith "$SYSROOT") |>.map
      fun d => s!"the library directory '{d}' is read against the sysroot"
  -- What makes the search for `-l` one the scan does not model is
  -- refused, not guessed at (Codex rounds 2 and 3 on PR #128): a `-Y`, a
  -- sysroot spelled otherwise than `--sysroot=`, a linker gcc may run
  -- other than the one it names, a `-T` script with `INSERT` or
  -- `INCLUDE`, one ld finds through its search path (Codex round 4).
  if needLibs then
    unmodelled := unmodelled <|> ldUnmodelled ld <|> defaultsWhy
    for s in linkScripts o.items do
      unmodelled := unmodelled <|> (← scriptWhy s)
  let mut static := static0 || hasDriverFlag o.items "-static"
  let mut saved : List Bool := []
  let mut out : List String := []
  let mut owners : List OwnerRow := []
  let mut lto := false
  for a in ld do
    let file ← match a with
      | .operand w => pure (if compiledHere.contains w then none else some w)
      | .opt s v _ =>
        if staticFlags.contains s.name then
          static := true; pure none
        else if dynamicFlags.contains s.name then
          static := false; pure none
        else if s.name == "--push-state" || s.name == "-push-state" then
          saved := static :: saved; pure none
        else if s.name == "--pop-state" || s.name == "-pop-state" then
          match saved with
          | b :: rest => static := b; saved := rest
          | [] => unmodelled := unmodelled <|> some "a --pop-state without a --push-state"
          pure none
        else if s.name == "-l" || s.name == "--library" then
          match v with
          | some n =>
            let (f, why) ← findLib dirs static n littleEndian
            let why := why <|> if f.isNone && ownScript then
              some s!"-l{n} is not in the -L directories, and with a linker script of the link's own (-T) or ld's -nostdlib, where ld looks for it next is not modelled"
              else none
            -- A candidate the scan cannot judge is not read (ld may not
            -- link it): with records elsewhere the link is refused, and a
            -- record of its in the image is one the scan did not find.
            if let some w := why then unmodelled := unmodelled <|> some w; pure none
            else
              -- Under `-shared`, a linker script the library options name
              -- is the link's own unless it is the toolchain's: found by
              -- `-lNAME` in gcc's or ld's own directories (libc's
              -- `libc.so`), not in a `-L` directory of the user's or by
              -- `-l:FILE`; one of the user's is refused, as `-T` is (D1).
              if let some p := f then
                -- (By real path, as the post-link check of the scripts
                -- the link loaded compares them, `Driver/Main.lean`.)
                let real (d : String) : IO String := do
                  try pure (← IO.FS.realPath d).toString catch _ => pure d
                let toolchain ← if !o.shared then pure false else do
                  let parent ← real (((System.FilePath.mk p).parent.map (·.toString)).getD "")
                  (gccDirs ++ defaults).anyM fun d => do pure ((← real d) == parent)
                if o.shared && !n.startsWith ":" && toolchain then pure ()
                else if o.shared then
                  let b ← try (do (← IO.FS.Handle.mk p .read).read 8) catch _ => pure ByteArray.empty
                  unless b.isEmpty || isElf b || isArchive b do
                    throw (IO.userError s!"lean-cc: '{p}' (for -l{n}) is not supported with -shared: it is neither an ELF file nor an archive, so GNU ld reads it as a linker script, and only the toolchain's own (found by -lNAME in gcc's and ld's directories, such as libc.so) is read for a checked shared object: a script of the link's own can place, add or move the bytes of its CRT objects (D1, docs/design/CODE-MODELS.md section 10)")
              pure f
          | none => pure none
        else pure none
    let some f := file | continue
    unless ← System.FilePath.pathExists f do continue
    if asmHere.contains f then
      let some text := String.fromUTF8? (← IO.FS.readBinFile f)
        | throw (IO.userError s!"lean-cc: {f}: the assembly is not UTF-8 text")
      out := out ++ notesOfAsm text
      if walk.isSome then owners := owners ++ (notesOfAsm text).map fun r => { record := r, verdict := none }
      continue
    if ← System.FilePath.isDir f then continue
    -- A shared library's records (a checked library's, or one `gcc
    -- -shared` made of recorded objects) stay in it: the library is
    -- foreign, part of this link's environment, its units neither
    -- replayed nor trusted (PIC PR 6c, #722; docs/design/CODE-MODELS.md
    -- section 10). Told from its ELF header (`ET_DYN`), before its notes
    -- or section names are read.
    let hd ← try (do (← IO.FS.Handle.mk f .read).read 64) catch _ => pure ByteArray.empty
    if isElf hd && elfType hd == some 3 then continue
    let (_, ns, l) ← scanFile f o.shared
    lto := lto || l
    out := out ++ ns
    if let some w := walk then
      unless ns.isEmpty do owners := owners ++ (← scanCommons f w)
  if let some why := unmodelled then
    -- A `-shared` link is always checked, its units compiled here or not.
    unless out.isEmpty && !o.shared do
      throw (IO.userError s!"lean-cc: the link has lean-cc's units, but which libraries it links cannot be known before it runs: {why}; not supported for a checked link")
  return { found := out, lto, toolDirs := gccDirs ++ defaults, owners }

/-! ## What the link included (its map) -/

/-- The line `l` of GNU ld's map by its bytes, one `Char` for each:
ld pads the map's columns by bytes, so a column is a byte offset (a
UTF-8 section name such as `.text.café` is longer in bytes than in
characters; Codex round 5 on PR #667). `ofMapCols` reads such a span
back as text. -/
def mapCols (l : String) : Array Char := l.toUTF8.data.map fun b => Char.ofNat b.toNat

/-- The text of the bytes `cs` (`mapCols`), decoded as UTF-8. -/
def ofMapCols (cs : List Char) : String :=
  (String.fromUTF8? ⟨(cs.map fun c => c.toNat.toUInt8).toArray⟩).getD (String.ofList cs)

/-- The file a line of GNU ld's map (`-Map`) names as an input section's
owner, read by the columns ld prints (PR 61's second review): an input
section's row is its name (from column 1, or alone on the line before
when it is long), its address at column 16 (`0x` and 16 hexadecimal
digits), its size (`0x` and hexadecimal digits, right-aligned to end at
column 45, or longer from column 35), then a space and the owner, the
rest of the line, as ld prints the file (an object's path, a thin
archive's member's path, or `ARCHIVE(MEMBER)`). A row with no owner (fill)
names none, nor do a symbol's or an assignment's row (an address, then
the text at column 50), an output section's row (from column 0), or a
line without an address at column 16. A line with an address at column
16 that is none of these cannot be read with confidence: `.error`. The
owner is never judged by its spelling (a relative path `0x1.o` is one). -/
def mapRowOwner (l : String) : Except Unit (Option String) := do
  let cs := mapCols l
  let hex (c : Char) := c.isDigit || ('a' ≤ c && c ≤ 'f')
  let addressAt16 := cs.size ≥ 34 && cs[16]! == '0' && cs[17]! == 'x' &&
    (List.range 16).all fun k => hex cs[18 + k]!
  if !addressAt16 || cs[0]! != ' ' then return none
  if cs.size == 34 || cs[34]! != ' ' then throw ()
  -- A symbol or an assignment: its text at column 50.
  if cs.size > 50 && (List.range 15).all (fun k => cs[35 + k]! == ' ') && cs[50]! != ' ' then return none
  let mut j := 35
  while j < cs.size && cs[j]! == ' ' do j := j + 1
  unless j + 2 < cs.size && cs[j]! == '0' && cs[j+1]! == 'x' && hex cs[j+2]! do throw ()
  let mut k := j + 2
  while k < cs.size && hex cs[k]! do k := k + 1
  unless (if j > 35 then k == 45 else k ≥ 45) do throw ()
  if k == cs.size then return none
  if cs[k]! != ' ' then throw ()
  let owner := ofMapCols (cs.toList.drop (k + 1))
  return if owner.isEmpty then none else some owner

/-- The names of the files that gave the link its input sections, kept or
discarded, read from GNU ld's map (`mapRowOwner`, from its list of
discarded input sections or its memory map on), or why they cannot be
read: a map without either, or a row that cannot be read with confidence
(the check then cannot know which inputs the link included). -/
def mapOwners (text : String) : Except String (Array String) := do
  let ls := text.splitOn "\n"
  let some start := ls.findIdx? (fun l => l == "Discarded input sections" || l == "Linker script and memory map")
    | throw "it lists no input sections (not GNU ld's map?)"
  let mut out : Std.HashSet String := {}
  let mut seen : Array String := #[]
  for l in ls.drop start do
    match mapRowOwner l with
    | .ok (some n) => if !out.contains n then out := out.insert n; seen := seen.push n
    | .ok none => pure ()
    | .error _ => throw s!"its line '{l}' cannot be read with confidence"
  return seen

/-- One input section named `sectionName` (exactly) in GNU ld's map: the
file that gave it (`mapRowOwner`), and the output section the map places
it in, `none` when the map lists it among the discarded input sections
(#467's eighth to tenth reviews). -/
structure NoteRow where
  owner : String
  out : Option String
  deriving Repr, BEq

/-- One input section's row in GNU ld's map (`mapRows`): its name, the
file that gave it (`mapRowOwner`), the output section the map places it
in (`none` when the map lists it among the discarded input sections),
and its address and size as the map prints them. -/
structure MapRow where
  name : String
  owner : String
  out : Option String
  addr : Nat
  size : Nat
  deriving Repr, BEq

/-- The value of the hexadecimal digits `cs` (no `0x`), lower case as ld
prints them. -/
def hexValue (cs : List Char) : Nat :=
  cs.foldl (fun n c => 16 * n + (if c.isDigit then c.toNat - '0'.toNat else c.toNat - 'a'.toNat + 10)) 0

/-- The rows of GNU ld's map for every input section with an owner
(`MapRow`), read as `mapNoteRows` reads those of `sectionName`; a row's
address is the one at column 16, its size the number after it; only the
rows of the names `keep` holds of are kept. A row that cannot be read
with confidence (`mapRowOwner`) is an error, kept or not. -/
def mapRows (text : String) (keep : String → Bool := fun _ => true) : Except String (Array MapRow) := do
  let ls := (text.splitOn "\n").toArray
  let hex (c : Char) := c.isDigit || ('a' ≤ c && c ≤ 'f')
  let addressAt16 (l : String) : Bool :=
    let cs := mapCols l
    cs.size ≥ 34 && cs[16]! == '0' && cs[17]! == 'x' && (List.range 16).all fun k => hex cs[18 + k]!
  let field (l : String) (a b : Nat) : String := (ofMapCols (((mapCols l).toList.drop a).take (b - a))).trimAscii.toString
  let mut discarded := false
  let mut started := false
  let mut current := ""
  let mut out : Array MapRow := #[]
  for i in [0:ls.size] do
    let l := ls[i]!
    if l == "Discarded input sections" then discarded := true; started := true; continue
    if l == "Memory Configuration" then discarded := false; continue
    if l == "Linker script and memory map" then discarded := false; started := true; continue
    if !started || l.isEmpty then continue
    if !l.startsWith " " then
      -- A long name alone on its line is the whole line, trailing
      -- spaces included (#467's eleventh review: `".note.vcc.unit "` is
      -- another section).
      current := if addressAt16 l then field l 0 16 else l
      continue
    match mapRowOwner l with
    | .error _ => throw s!"its line '{l}' cannot be read with confidence"
    | .ok none => pure ()
    | .ok (some owner) =>
      let short := field l 1 16
      -- A long input name is its line but for the map's one-space indent,
      -- trailing spaces included (#467's eleventh review).
      let name := if !short.isEmpty then short else if i > 0 then (ls[i - 1]!.drop 1).toString else ""
      unless keep name do continue
      let cs := (mapCols l).toList
      let addr := hexValue ((cs.drop 18).take 16)
      let size := hexValue (((cs.drop 34).dropWhile (· == ' ')).drop 2 |>.takeWhile hex)
      out := out.push { name, owner, out := if discarded then none else some current, addr, size }
  return out

/-- The rows of GNU ld's map for the input sections named `sectionName`
(`NoteRow`), each of them, so that one file included twice (directly and
as a thin archive's member) gives two. A row's input section name is the
text from column 1 to its address at column 16, or the line before it
alone when the name is long; an output section's name, in the memory
map, is the text from column 0 to its address at column 16, or its line
alone when long, so a name with spaces (`.note.vcc.unit backup`, from a
linker script) is read whole, and a long name keeps its trailing spaces
(`".note.vcc.unit "` is not the records' section). A row that cannot be read with confidence
(`mapRowOwner`) is an error, as in `mapOwners`. -/
def mapNoteRows (text : String) : Except String (Array NoteRow) := do
  return (← mapRows text (· == sectionName)).map fun r => { owner := r.owner, out := r.out }

/-- The files GNU ld's map says it loaded (its `LOAD` rows, which name
the shared libraries, and linker scripts, a linker script's `INPUT`
brought in, as well as the inputs given; PR 61's fourth review). -/
def mapLoads (text : String) : Array String :=
  ((text.splitOn "\n").filterMap fun l =>
    if l.startsWith "LOAD " then some (dropS l 5) else none).toArray

/-- Whether this process may read, write and search `d` (`access(d,
R_OK|W_OK|X_OK)`, as `test -r`, `-w` and `-x` decide it). -/
def accessRWX (d : String) : IO Bool := do
  let r ← IO.Process.output { cmd := "sh", args := #["-c", "test -r \"$1\" && test -w \"$1\" && test -x \"$1\"", "sh", d] }
  return r.exitCode == 0

/-- Whether GCC writes its temporary files in `d` (libiberty's
`try_dir`): a directory (GCC 12 and later check `S_ISDIR`; Codex round 1
on PR #128: a regular file this process may write is passed over) that
this process may read, write and search (`accessRWX`). -/
def tempDirUsable (d : String) : IO Bool := do
  return (← System.FilePath.isDir d) && (← accessRWX d)

/-- The directory GCC writes its temporary files to (libiberty's
`choose_tmpdir`): the first of `TMPDIR`, `TMP` and `TEMP`, then `/tmp`,
`/var/tmp` and `/usr/tmp`, that is `usable` (`tempDirUsable`: so an
unwritable `TMP` falls back to `/tmp`, as GCC's does; Codex round 6 on
PR 61), else `.`; the variables read by `getEnv` (`gccTempDir` reads the
process's). -/
def gccTempDirWith (getEnv : String → IO (Option String))
    (usable : String → IO Bool := tempDirUsable) : IO String := do
  for v in ["TMPDIR", "TMP", "TEMP"] do
    if let some d ← getEnv v then
      if !d.isEmpty && (← usable d) then return d
  for d in ["/tmp", "/var/tmp", "/usr/tmp"] do
    if ← usable d then return d
  return "."

/-- `gccTempDirWith` of this process's environment. -/
def gccTempDir : IO String := gccTempDirWith (fun v => IO.getEnv v)

/-- Whether `name` is GCC's name for an LTO partition's object in its
temporary directory `tmp` (`TMP/ccXXXXXX.ltransN.ltrans.o`, which
`lto-wrapper` removes before gcc returns; PR 61's fifth review). -/
def isLtransTemp (tmp name : String) : Bool :=
  let p := System.FilePath.mk name
  let dir := (p.parent.map (·.toString)).getD ""
  let base := (p.fileName.getD "").toList
  let trim (d : String) := if d.length > 1 && d.endsWith "/" then (d.dropEnd 1).toString else d
  let tag := base.take 8
  let rest := String.ofList (base.drop 8)
  trim dir == trim tmp && tag.length == 8 && tag.take 2 == ['c', 'c'] &&
    (tag.drop 2).all (fun c => c.isAlphanum) &&
    rest.startsWith ".ltrans" && rest.endsWith ".ltrans.o" &&
    (let n := (rest.drop 7).dropEnd 9 |>.toString
     !n.isEmpty && n.all Char.isDigit)

/-- An archive's members, in order, each with its unit records. -/
abbrev ArchiveIndex := Array (String × List String)

/-- The index of the archive at `path` (`ArchiveIndex`, `memberNotes`),
with the names of the thin members whose files are gone, or `none` if it
is not one that can be read. -/
def indexArchive (path : String) : IO (Option (ArchiveIndex × List String)) := do
  let b ← IO.FS.readBinFile path
  match members b with
  | .error _ => return none
  | .ok ms =>
    let mut out : ArchiveIndex := #[]
    let mut gone : List String := []
    for m in ms do
      match ← memberNotes path m with
      | some (ns, _) => out := out.push (m.name, ns)
      | none => out := out.push (m.name, []); gone := m.name :: gone
    return some (out, gone)

/-- The records of the member `mem` of the archive `ar` (indexed as
`idx`), as a map's `ar(mem)` names it. An archive with lean-cc's units
and two or more members of that name is refused: the map does not say
which of them the link included (PR 61's second review; GNU `ar` keeps
the base names of `dir1/common.o` and `dir2/common.o`). -/
def memberRecords (ar mem : String) (idx : ArchiveIndex) : Except String (List String) := do
  let ms := idx.filter (·.1 == mem)
  if ms.size > 1 && idx.any (!·.2.isEmpty) then
    throw s!"lean-cc: {ar}: the link included a member named {mem} of an archive that has {ms.size} members of that name and lean-cc's units; its map does not say which of them, so which units the image holds is not known; not supported (give the members distinct names)"
  return ms.toList.flatMap (·.2)

/-- The records of the map's owner `owner` (`ARCHIVE(MEMBER)`) from the
ways of reading it as an archive and a member of it that name an actual
member (`hits`: each archive with that member's records; PR 61's third
review): exactly one must, as `lib.a(debug).a(helper.o)` may read as a
member of `lib.a` or of `lib.a(debug).a`. With several, or with none
when the link has lean-cc units (`records`), which unit the owner is
cannot be known, and the check refuses the link. -/
def pickSplit (owner : String) (hits : List (String × List String)) (records : Bool) :
    Except String (List String) :=
  match hits with
  | [(_, ns)] => .ok ns
  | [] => if !records then .ok [] else .error s!"lean-cc: the link's map names {owner}, which is no member of an archive the driver can find, so which unit it is cannot be known; not supported for a checked link"
  | _ => .error s!"lean-cc: the link's map names {owner}, which reads as a member of more than one archive ({", ".intercalate (hits.map (·.1))}), so which unit it is cannot be known; not supported for a checked link"

/-- The unit records of each file the link's map names (`mapOwners`): an
ELF object's, or, for `ARCHIVE(MEMBER)`, those of that member
(`memberRecords`) of the one archive that has it (`pickSplit`, which
refuses an `ARCHIVE(MEMBER)` that several archives have, or none when
the link has lean-cc units, `records`). A name that is both an ELF file
and a member of an archive refuses the link (PR 61's fourth review). Each
archive is read once (PR 61's second review: a link that takes hundreds
of members of one archive). Any other name that is not a readable ELF
file has none. -/
def ownersRecords (owners : Array String) (records : Bool) : IO (Array (String × List String)) := do
  let mut cache : Std.HashMap String (Option (ArchiveIndex × List String)) := {}
  let mut out : Array (String × List String) := #[]
  for name in owners do
    -- The owner read as an ELF file of that name (PR 61's fourth review:
    -- the archive reading below is considered too, and both refuse).
    let literal ← if (← System.FilePath.pathExists name) && !(← System.FilePath.isDir name) then do
        let b ← IO.FS.readBinFile name
        if isElf b then
          match notesOfElf b with
          | .ok ns => pure (some ns)
          | .error e => throw (IO.userError s!"lean-cc: {name}: {e}")
        else pure none
      else pure none
    -- `ARCHIVE(MEMBER)`: every `(` after which an archive with that
    -- member exists.
    if name.endsWith ")" then
      let parts := name.splitOn "("
      let mut hits : List (String × List String) := []
      for i in List.range parts.length do
        if i == 0 then continue
        let ar := "(".intercalate (parts.take i)
        let mem := ("(".intercalate (parts.drop i)).dropEnd 1 |>.toString
        if (← System.FilePath.pathExists ar) && !(← System.FilePath.isDir ar) then
          let idx ← match cache.get? ar with
            | some idx => pure idx
            | none => do
              let idx ← indexArchive ar
              cache := cache.insert ar idx
              pure idx
          let some (idx, gone) := idx | continue
          unless idx.any (·.1 == mem) do continue
          -- A thin member whose file is gone, which the link included
          -- (PR 61's fifth review: refused only now).
          if gone.contains mem then
            throw (IO.userError s!"lean-cc: {ar}({mem}): the link included this member of a thin archive, whose file cannot be read, so its records cannot be known; not supported for a checked link")
          match memberRecords ar mem idx with
          | .ok ns => hits := hits ++ [(ar, ns)]
          | .error e => throw (IO.userError e)
      if let some ns := literal then
        unless hits.isEmpty do
          throw (IO.userError s!"lean-cc: the link's map names {name}, which is an object file of that name and also reads as a member of {", ".intercalate (hits.map (·.1))}, so which unit it is cannot be known; not supported for a checked link")
        out := out.push (name, ns); continue
      match pickSplit name hits records with
      | .ok ns => out := out.push (name, ns)
      | .error e => throw (IO.userError e)
    else if let some ns := literal then out := out.push (name, ns)
  return out

/-- The bytes of the map's owner `name` that has unit records
(`ownersRecords`, which has already refused an owner it cannot tell
apart): the ELF file of that name, or, for `ARCHIVE(MEMBER)`, the member
with records of the archive that has it; `none` if there is none (the
debug-section read-back, `DebugRead`). -/
def ownerBytes (name : String) : IO (Option ByteArray) := do
  if (← System.FilePath.pathExists name) && !(← System.FilePath.isDir name) then
    let b ← IO.FS.readBinFile name
    if isElf b then return some b
  if name.endsWith ")" then
    let parts := name.splitOn "("
    for i in List.range parts.length do
      if i == 0 then continue
      let ar := "(".intercalate (parts.take i)
      let mem := ("(".intercalate (parts.drop i)).dropEnd 1 |>.toString
      unless (← System.FilePath.pathExists ar) && !(← System.FilePath.isDir ar) do continue
      let .ok ms := members (← IO.FS.readBinFile ar) | continue
      for m in ms do
        unless m.name == mem do continue
        if let some (ns, _) ← memberNotes ar m then
          unless ns.isEmpty do return some (← memberData ar m)
  return none

end Driver.UnitRecord
