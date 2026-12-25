/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import Driver.Args
import Driver.Build
import Driver.Frontend
import Driver.CheckImage
import Driver.CLinkCheck
import Driver.UnitRecord
import Driver.AstRecord
import Driver.Frozen
import Driver.FnAddr
import Driver.DebugRead

/-!
# `lean-cc`, the compiler driver

A `.c` input goes through `lean-c-frontend` and the first-slice intake
(`Driver.Frontend`), then through the verified pipeline
(`Compile.compileUnit`, the function both main theorems are about:
lower, linearise, ssa, select, emit), whose program the asm library prints
as GNU `as` source (`Driver/CUnit.lean`). A unit outside the slice, or one
the compiler rejects (`CompileError.rejected`), gets its reasons and a
non-zero exit; an internal error (`CompileError.internal`, unreachable on
units in the slice) is reported as a bug of lean-cc. `-fsyntax-only` asks
for the intake alone. Preprocessed (`.i`) input is rejected.
Preprocessing (`-E`, `-M`, `-MM`) uses the external preprocessor (`gcc
-E`), which the trusted base lists. Assembly, objects and the link step
are handed to `gcc`, preserving argument order.

After a link that includes C compiled in this invocation (or units
recorded in its inputs, below), the
linked-image check (`Driver/CheckImage.lean`) runs on the linked file,
mandatory (lean-cc fails if the image does not match): a freestanding
link (`-nostdlib`), which the driver makes static and non-PIE with its
own startup code (`Driver.freestandingLink`), and a link with the host C
library, which gcc makes a PIE or not as its own default is (the
driver adds no `-pie` or `-no-pie`), with eager binding
(`Driver.hostLink`, `CheckImage.dynLinkFlags`; a user's `-pie` or
`-no-pie` selects the kind, also checked). Only a link the user asks to
be outside the check's scope (`uncheckedReason`: their `-static` or
`-z lazy`)
is not checked: the driver says so on standard error (`uncheckedNote`),
or, under `-fvcc-require-image-check`, refuses the link (`linkRefusal`).
This is a temporary deviation from PLAN.md (Testing, item 6), recorded
in `docs/TRUST.md`. The checked link is staged and published only after
the check, which also asks that the C units link as C (`C.Linked.WF`,
`CLinkCheck`), passes (`build`'s `stage`); a partial link (`-r`) is an
object, with no startup code and no check (`isPartialLink`). A final
link of an executable for which the build plan compiles no C here
(`uncheckedFinalLink`: objects of `lean-cc -c` or `-r`, archives, `-l`
libraries or assembly alone) is checked from the unit records lean-cc's
objects carry (docs/DRIVER.md, *Checking separate links*): the pre-scan
(`UnitRecord.prescan`) finds them in the inputs before the link, every
record in the output must be one it found or a unit compiled here, and
each other recorded unit is recompiled (`CUnit.compileRecorded`) for the
check. With no record it is not checked: it gets a note
(`uncheckedFinalNote`), and `-fvcc-require-image-check` refuses it
(PR 21's ninth and tenth reviews).
-/

open Driver VerifiedCC

def versionString : String := "0.1.0"

def versionBanner : String :=
  s!"lean-cc {versionString} (lean-verified-c-compiler)\n" ++
  "Milestone 3: C input in the slice is compiled by the verified pipeline (lean-c-frontend, compileUnit);\n" ++
  "the linked-image check runs on the final links, hosted or freestanding, that docs/DRIVER.md\n" ++
  "(Checking separate links) says it covers.\n" ++
  "Target: x86_64-pc-linux-gnu. Assembler and linker: the host gcc. Preprocessor: lean-c-frontend's\n" ++
  "for the C it compiles, the host gcc's for -E, -M and the other preprocessing-only modes,\n" ++
  "for the side pass of -save-temps and -H, and for assembly with preprocessing (.S).\n"

/-- Expand `@file` response files, recursively (GCC semantics: a missing
file leaves the argument as it is). A file that is already being expanded
(a cycle) is an error; there is no depth limit. The names of the files
read are added to `read` (for `frozenMain`: its outputs are not one). -/
partial def expandResponse (args : List String) (active : List String := [])
    (read : Option (IO.Ref (Array String)) := none) : IO (List String) := do
  let mut out := #[]
  for a in args do
    if a.startsWith "@" && a.length > 1 then
      let path := dropS a 1
      if ← System.FilePath.pathExists path then
        let real := (← IO.FS.realPath path).toString
        if active.contains real then die s!"lean-cc: response file '{path}' includes itself"
        let s ← IO.FS.readFile path
        if let some r := read then r.modify (·.push path)
        out := out ++ (← expandResponse (splitResponse s).toList (real :: active) read)
      else out := out.push a
    else out := out.push a
  return out.toList

/-- Elaborate a C input and check it against the first slice, or fail
with the frontend's diagnostics and the slice's rejections. -/
def checkC (ref : IO.Ref Timing) (fo : LeanCFrontend.Options) (i : Input) (macroMaps : List String := []) :
    IO Intake := do
  match ← timed ref s!"frontend+slice:{i.path}" (frontendSliceFull fo i.path (macroMaps := macroMaps)) with
  | .ok p => pure p
  | .error e => die e

/-- A C unit compiled in this invocation, or recompiled from the record
of an object being linked (docs/DRIVER.md, *Checking separate links*):
its source, its program, the compiled unit and its record's descriptor
(`UnitRecord.Record.encode`), for the linked-image check after the link;
of a unit compiled here, also its intake and printed assembly, for its
AST record (`-fvcc-ast-record=`). -/
structure Compiled where
  path : String
  prog : LeanCFrontend.Ast.Program
  obj : Backend.X64.Obj
  record : String
  intake : Option Intake := none
  asm : String := ""
  /-- The profile it was compiled under (`Codegen.profile` with the
  edition of its dialect, `Options.cProfile`; for a replayed unit, its
  record's, `CUnit.replayDriverOptions`). No default: every unit says. -/
  profile : VerifiedCC.C.Profile
  /-- The effective PIE level it was compiled at (`Options.pieLevel`, or
  its unit record's), and its PIC level (`Options.picLevel`, or the
  record's); its code model is `CUnit.codeModelOf` of the two. -/
  pie : Nat
  pic : Nat
  /-- The optimisation level it was compiled at (`Codegen.optLevel`, or
  the unit record's, `Record.level`, for a replayed unit): no default, so
  that every construction names it. -/
  optLevel : OptLevel
  /-- Whether it was compiled with line rows (`Codegen.debugLines`, or
  its unit record's debug level, for a replayed unit; `false` for a
  frozen unit): no default, as `optLevel`. -/
  debugLines : Bool
  /-- The debug prefix maps it was compiled with (`Codegen.debugPrefixMap`,
  or its unit record's, for a replayed unit; none for a frozen unit): no
  default, as `debugLines`. -/
  debugPrefixMap : List (String × String)

/-- Compile one compilable input to assembly text. `fo` are the
frontend's options for C inputs, or the reason they cannot be had (an
unsupported preprocessor flag), for a C input only; that reason is
reported before any step runs (`cPreflight`). The settings the verified
backend cannot honour were refused before anything ran (`verifiedRefusal`);
it honours all the others as it is. Each compiled unit is recorded in
`units`, for the linked-image check, and its assembly is the printed
program (`obj.asm.print`, whose digest the records keep), preceded under
DWARF 5 by the `.file 0` line (`CUnit.file0Asm`) and followed by its unit
record (`UnitRecord.noteAsm`, of `CUnit.recordOf` with the options `o`),
which every object made of it carries into the links it goes into. With
the assembly it gives the files the frontend's preprocessor read
(`Intake.reads`), from which the build writes a dependency file. -/
def compileToAsm (ref : IO.Ref Timing) (units : IO.Ref (Array Compiled)) (o : Options)
    (fo : Except String LeanCFrontend.Options) (settings : Codegen) (i : Input) : IO CompileOut := do
  match i.lang with
  | .c => do
    -- The frontend reads a file (C from standard input is refused before
    -- any step runs, `cPreflight`).
    if i.path == "-" then
      die "lean-cc: -: C from standard input is not supported yet (lean-c-frontend reads its input from a file)"
    let fo ← match fo with
      | .ok f => pure f
      | .error e => die e
    let ik ← checkC ref fo i (macroPrefixMaps o.codegen.prefixMaps)
    let p := ik.unit
    -- In a PIC compile, the address of a function with external linkage
    -- is refused (`Driver.FnAddr`, docs/design/CODE-MODELS.md §10).
    if let some e := FnAddr.addrRefusal (CUnit.codeModelOf o.pieLevel o.picLevel == .pic) p then die e
    -- The profile with the edition of the dialect the unit was elaborated
    -- under (`Options.cProfile`), whatever `settings` says of it.
    let profile := { settings.profile with std := o.cProfile.std }
    let tag := CUnit.uniqueTag ((← units.get).toList.map (·.obj.tag)) (← CUnit.canonical i.path)
    -- The dynamic-allocation gate under `-fstack-clash-protection`, from the
    -- setting the unit record names (`CUnit.recordOf`).
    if let some e := CUnit.dynAllocRefusal i.path o.codegen.stackClashProtection p then die e
    -- The object and its printed text, from one pure function
    -- (`CUnit.emitText`, `emitText_eq`): compiled and printed together.
    match ← timed ref s!"compileUnit:{i.path}" (IO.lazyPure fun _ => CUnit.emitText i.path tag profile (CUnit.codeModelOf o.pieLevel o.picLevel) o.codegen.hidden settings.optLevel settings.debugLines settings.debugPrefixMap p) with
    | .ok (obj, asm) =>
      recordOutcomes ref i.path false obj
      -- A definition of a name GNU ld assigns or makes (issue #984),
      -- then a hidden library or reserved name (issue #245).
      if let some n := CUnit.ldAssignedSymbol obj then die (CUnit.ldAssignedRefusal i.path n)
      if let some n := CUnit.hiddenLibrarySymbol obj then die (CUnit.hiddenLibraryRefusal i.path n)
      let rd ← CUnit.recordOf i.path o settings.optLevel tag asm ik.transTime
      -- A mapped name the assembler's compilation-directory rule would map
      -- again (`compDirFileRefusal?`): the file table's, and the unit's
      -- name when `.file 0` gives it (`CUnit.file0Names`).
      if let some e := compDirFileRefusal? { o with codegen := settings } i.path (obj.asm.files ++ CUnit.file0Names rd obj.asm.files) then die e
      let r := rd.encode
      -- The intake and the assembly are kept only for an AST record.
      let rec_ := o.astRecord.isSome
      units.modify (·.push { path := i.path, prog := p, obj, record := r, intake := if rec_ then some ik else none,
                             asm := if rec_ then asm else "", profile, pie := o.pieLevel, pic := o.picLevel,
                             optLevel := settings.optLevel, debugLines := settings.debugLines,
                             debugPrefixMap := settings.debugPrefixMap })
      -- The files the frontend's preprocessor read, for the dependency
      -- file (`Step.compile`; issue #540).
      let reads := if !hasDepFile o then none else ik.reads.map (·.toArray)
      return { asm := CUnit.file0Asm rd obj.asm.files ++ asm ++ UnitRecord.noteAsm r, reads }
    | .error e => die e
  | .cpp_output =>
    die s!"lean-cc: {i.path}: preprocessed (.i) input is not supported yet; pass the .c source"
  | _ => die s!"lean-cc: {i.path}: not a compilable input"

/-- Refuse to check C while `DEPENDENCIES_OUTPUT` or `SUNPRO_DEPENDENCIES`
is set, to any value (`depEnvSet`, the frontend's own guard; issue #65):
the frontend's host preprocessor inherits the environment, so it would
write (append to) the file named there, outside any plan, or fail on an
empty name. -/
def checkDepEnv : IO Unit := do
  if let some v ← depEnvSet then
    die s!"lean-cc: the environment variable {v} is set: lean-c-frontend's host preprocessor would write the dependency file it names, which lean-cc does not plan or check; it is not supported with C input (unset it, or use -MD/-MF)"

/-- Issue #19: a file-name map the frontend's preprocessor does not
apply, which C input refuses (`cPreflight`, and before the code-model
probe). -/
def macroMapRefusal? (o : Options) : Option String :=
  (macroPrefixMaps o.codegen.prefixMaps).head?.map fun m =>
    s!"lean-cc: '{m}' is not supported with C input: lean-c-frontend's preprocessor does not apply it to the names __FILE__ expands to (issue #19)"

/-- What compiling C is known to refuse, checked before any step runs
(`build`'s `preflight`), so that no host step writes a file for an
invocation that cannot succeed: options the frontend cannot take
(`frontendOptions`), and C from standard input. -/
def cPreflight (o : Options) (fo : Except String LeanCFrontend.Options) : IO Unit := do
  let cs := o.inputs.filter (·.lang == .c)
  if cs.isEmpty then return
  if let .error e := fo then die e
  unless o.dryRun do checkDepEnv
  -- (`-###` still shows how standard input would be read.)
  if cs.any (·.path == "-") && !o.dryRun then
    die "lean-cc: -: C from standard input is not supported yet (lean-c-frontend reads its input from a file)"
  if let some m := macroMapRefusal? o then die m
  -- Before the freestanding startup is assembled (#442's first review).
  if let some w := bareDepOption o then
    unless o.dryRun do die (bareDepMsg w)
  if mgWithDepFile o then
    unless o.dryRun do die mgDepMsg
  if let some w := emptyQuotedTarget o then
    unless o.dryRun do die (emptyTargetMsg w)


/-- The identity of the file at `path` (device, inode, size and
modification time), if there is one: whether a link wrote it. -/
def fileStamp (path : String) : IO (Option String) := do
  let out ← IO.Process.output { cmd := "stat", args := #["-L", "-c", "%d:%i:%s:%y", "--", path] }
  return if out.exitCode == 0 then some out.stdout else none

/-- Why `-fvcc-frozen-record=FILE` cannot be given with the options `o`,
if it cannot: the records are of the frozen units a final link includes,
which its linked-image check replays (docs/DRIVER.md, *Frozen units*),
so it needs a final link (not `-c`, `-S`, `-E` or `-r`), and a file name. -/
def frozenRecordRefusal? (o : Options) : Option String := do
  let f ← o.frozenRecords[0]?
  let no (f why : String) : Option String := some s!"lean-cc: -fvcc-frozen-record={f}: {why}"
  if let some g := o.frozenRecords.find? (fun g => g.isEmpty || g == "-") then no g "the record needs a file name" else
  if o.mode != .link || isPartialLink o then
    no f "only in a final link (the records are of the frozen units the link includes, replayed by its linked-image check)" else
  none

/-- Why `-fvcc-ast-record=FILE` cannot be given with the options `o`, if
it cannot: it records one unit compiled to an object, so it needs `-c`
of exactly one C file with `-o` naming the object, and it refuses the
options that would make the invocation write other outputs or none
(`-###`, `-fsyntax-only`, dependency files, the preprocessor-output
options `-H`, `-P`, `-C`, `-CC`, `-d…`, `-save-temps`, the time report,
queries). docs/LVCC-COMPILE.md, *The invocation*. -/
def astRecordRefusal? (o : Options) : Option String := do
  let f ← o.astRecord
  let no (why : String) : Option String := some s!"lean-cc: -fvcc-ast-record={f}: {why}"
  if f.isEmpty || f == "-" then no "the record needs a file name" else
  if o.mode != .compile then no "only with -c (the record names an object)" else
  match o.inputs.toList with
  | [i] =>
    if i.lang != .c || i.path == "-" then no s!"{i.path}: the input must be a C file" else
    if o.output.isNone || o.output == some "-" || o.output == some "" then no "the object must be named with -o" else
    if o.dryRun then no "not supported with -### (nothing is compiled)" else
    if o.syntaxOnly then no "not supported with -fsyntax-only" else
    if !o.queries.isEmpty then no "not supported with an informational query" else
    if o.depsOnly || !o.depArgs.isEmpty then no "not supported with dependency output (-M…)" else
    if !o.cppOutArgs.isEmpty then no s!"not supported with preprocessor output options ({" ".intercalate o.cppOutArgs.toList})" else
    if o.saveTemps.isSome then no "not supported with -save-temps" else
    if o.timeReport.isSome then no "not supported with --time-report" else none
  | _ => no "only with exactly one input, a C file"

/-- The real path `p` would have once its missing directories are made:
its components resolved left to right, each existing prefix by its real
path (so symbolic links are followed), `..` as the parent of what is
resolved so far, and empty and `.` components dropped. Two spellings of
a directory not yet made (`a/missing/../b`, `a/b/`) compare equal. -/
def resolveProspective (p : String) : IO String := do
  let real (q : String) : IO (Option String) := do
    try pure (some (← IO.FS.realPath (System.FilePath.mk q)).toString) catch _ => pure none
  let start ← if p.startsWith "/" then pure "/" else pure ((← real ".").getD ".")
  let mut cur := start
  for c in p.splitOn "/" do
    if c == "" || c == "." then continue
    if c == ".." then
      cur := ((System.FilePath.mk cur).parent.map (·.toString)).getD "/"
      if cur.isEmpty then cur := "/"
    else
      let next := (System.FilePath.mk cur / c).toString
      cur := (← real next).getD next
  return cur

/-- The file `p` names, by its directory's real path (resolved in this
process, so that `/proc/self/…` is this process's) and its last
component, if it can name a regular file to be written now: not ending
with `/`, `.` or `..`, its directory existing (no output is written into
a directory that does not exist: the assembler and the record's
publication both need it), and not an existing entry of another type
(a directory, a symbolic link or a device, which `astRecordDestRefusal?`
refuses with its own diagnostic). For comparing the record and the
object (#378's seventh to ninth reviews). -/
def writableFile (p : String) : IO (Option String) := do
  let fp := System.FilePath.mk p
  let some base := fp.fileName | return none
  if p.endsWith "/" || base == "." || base == ".." then return none
  -- Absent (`ENOENT`) or a regular file; any other answer (a name too
  -- long, say) is no name to compare (#378's tenth review).
  match ← fp.symlinkMetadata.toBaseIO with
  | .ok m => if m.type != .file then return none
  | .error (.noFileOrDirectory ..) => pure ()
  | .error _ => return none
  let dir := (fp.parent.map (·.toString)).getD ""
  let dir := if dir.isEmpty then "." else dir
  match ← (IO.FS.realPath (System.FilePath.mk dir)).toBaseIO with
  | .ok r => if (← r.isDir) then return some (r / base).toString else return none
  | .error _ => return none

/-- Why the destination `f` of an output of `-fvcc-ast-record=` (the
object, or the record) cannot be written, if it cannot: it must be absent
or a regular file, not a symbolic link or a device (`-o /dev/null` would
leave a record of no object); and an existing record destination must
begin with the record prefix (`{"format":"vcc-ast-record"`, `AstRecord.formatName`), so that a
record replaces only a file with the record prefix (a truncated record
with it too). An earlier record the
frontend read (an `#embed` of it) passes this test; `writeAstRecord`'s
check of `Intake.reads` keeps it. -/
def astRecordDestRefusal? (f : String) (isRecord : Bool) : IO (Option String) := do
  -- Not in the directory the frontend's preprocessor probe manages its
  -- own headers in (`LeanCFrontend.Headers.directory`: under `$XDG_CACHE_HOME`,
  -- or `$HOME/.cache`, `cfrontend/`), made before the compile if absent: a
  -- header it writes there could replace a record, and a record there
  -- could replace one of its headers.
  if isRecord then if let .ok hd ← LeanCFrontend.Headers.directory then
    let parent := ((System.FilePath.mk f).parent.map (·.toString)).getD ""
    let parent := if parent.isEmpty then "." else parent
    if (← resolveProspective parent) == (← resolveProspective hd.toString) then
        return some s!"lean-cc: -fvcc-ast-record={f}: the file is in the directory the frontend writes its own headers into ({hd}); a record is not written there"
  let some md ← (try some <$> (System.FilePath.mk f).symlinkMetadata catch _ => pure none) | return none
  if md.type != .file then
    return some s!"lean-cc: -fvcc-ast-record: '{f}' exists and is not a regular file (a symbolic link, a directory or a device); the object and the record must be regular files"
  if isRecord then
    -- Exactly the prefix's bytes, compared as bytes.
    let pre := ("{\"format\":\"" ++ AstRecord.formatName ++ "\"").toUTF8
    let h ← IO.FS.withFile f .read fun h => h.read pre.size.toUSize
    unless h == pre do
      return some s!"lean-cc: -fvcc-ast-record={f}: the file exists and is not an AST record; it is not replaced"
  return none

/-- Publish the record `text` at `f` (`writeAstRecord`), as
`Staging.publish` publishes a checked image: in `f`'s directory (by its
real path) a private directory is made under a fresh name (`mkdir -m
0700`), the record written to a new file in it
(`.writeNew`) through that one handle and flushed (an error writing or
flushing refuses), synchronised (`sync FILE`, which must succeed) and
read back exactly, the destination checked again
(`astRecordDestRefusal?`), and the file renamed over `f`; then the
directory is removed. The record is a new file, as GNU ld's output is: its mode is
that of a file created there (the umask, or the directory's default
access control list), whatever an existing `f`'s. On a failure what was
made is removed and the compile fails. (No check of the directory for
other users, as for a checked link's output: docs/DRIVER.md, *The threat
model*.) -/
def publishAstRecord (f text : String) : IO Unit := do
  let fp := System.FilePath.mk f
  let dir := (fp.parent.map (·.toString)).getD ""
  let dir := if dir.isEmpty then "." else dir
  let dir ← match ← (IO.FS.realPath dir).toBaseIO with
    | .ok r => pure r.toString
    | .error e => die s!"lean-cc: -fvcc-ast-record={f}: the directory {dir} cannot be resolved: {e}"
  let some base := fp.fileName | die s!"lean-cc: -fvcc-ast-record={f}: the name names no file"
  let dest := (System.FilePath.mk dir / base).toString
  let mut made : Option String := none
  for _ in [0:64] do
    let pd := (System.FilePath.mk dir / (← freshName)).toString
    let r ← IO.Process.output { cmd := "mkdir", args := #["-m", "0700", "--", pd], env := #[("LC_ALL", some "C")] }
    if r.exitCode != 0 then
      if (← entryInfo pd).isSome then continue
      die s!"lean-cc: -fvcc-ast-record={f}: cannot create a private directory in {dir}: {r.stderr.trimAscii}"
    made := some pd
    break
  let some pd := made | die s!"lean-cc: -fvcc-ast-record={f}: no fresh name for a private directory in {dir}"
  let tmp := (System.FilePath.mk pd / "record").toString
  let res : Except String Unit ← try
      match ← (IO.FS.withFile tmp .writeNew fun h => do h.putStr text; h.flush).toBaseIO with
      | .error e => pure (.error s!"the record cannot be written: {e}")
      | .ok _ =>
        -- The handle is closed, and its close status is not seen: so the
        -- rename requires a successful synchronisation (`sync FILE`,
        -- coreutils fsync) and an exact read-back. This narrows, without
        -- closing in general, the case of a write error reported only at
        -- close.
        let s ← IO.Process.output { cmd := "sync", args := #["--", tmp] }
        let back ← try some <$> IO.FS.readFile tmp catch _ => pure none
        if s.exitCode != 0 then pure (.error s!"the record cannot be written: {s.stderr.trimAscii}")
        else if back != some text then pure (.error "the record cannot be written: it reads back otherwise")
        else
        match ← astRecordDestRefusal? dest true with
        | some e => pure (.error e)
        | none =>
          match ← (IO.FS.rename tmp dest).toBaseIO with
          | .ok _ => pure (.ok ())
          | .error e => pure (.error s!"{tmp} to {f}: {e}")
    catch e => pure (.error (toString e))
  if res matches .error _ then try IO.FS.removeFile tmp catch _ => pure ()
  try IO.FS.removeDir pd catch _ => pure ()
  if let .error msg := res then
    die (if msg.startsWith "lean-cc:" then msg else s!"lean-cc: -fvcc-ast-record={f}: {msg}")

/-- Write the AST record (`AstRecord.encode`) of the one unit `us` holds,
compiled to the object `o.output`, to `f`; fail if it cannot be. -/
def writeAstRecord (o : Options) (f : String) (us : Array Compiled) : IO Unit := do
  let #[u] := us | die s!"lean-cc: -fvcc-ast-record={f}: the invocation compiled {us.size} units, not one"
  let some ik := u.intake | die s!"lean-cc: -fvcc-ast-record={f}: the unit has no intake"
  let some out := o.output | die s!"lean-cc: -fvcc-ast-record={f}: no object"
  -- Checked again now, before reading the object and writing the record.
  for (d, isRec) in [(out, false), (f, true)] do
    if let some e ← astRecordDestRefusal? d isRec then die e
  let doc ← match LeanCFrontend.Ast.JsonCodec.encodeChecked ik.unit with
    | .ok d => pure d
    | .error e => die s!"lean-cc: -fvcc-ast-record={f}: the unit cannot be encoded: {e}"
  let note ← match UnitRecord.decode u.record with
    | .ok n => pure n
    | .error e => die s!"lean-cc: -fvcc-ast-record={f}: {e}"
  -- No file the frontend's preprocessor read (an `#embed` of an earlier
  -- record, say) is replaced; with the host preprocessor, which does not
  -- report its reads, an existing record is not replaced at all.
  if ← System.FilePath.pathExists f then
    match ik.reads with
    | none => die s!"lean-cc: -fvcc-ast-record={f}: the file exists, and the files the host preprocessor read are not known; it is not replaced"
    | some rs =>
      -- Resolved in this process, so that a name such as `/dev/stdin`
      -- means this process's file, not the `stat` child's.
      -- A read with no real path (a pipe on standard input) is no file the
      -- record could replace.
      let rs ← rs.filterMapM fun (r : String) => do
        try pure (some (← IO.FS.realPath (System.FilePath.mk r)).toString) catch _ => pure none
      if ← isOneOf f rs then
        die s!"lean-cc: -fvcc-ast-record={f}: the compile read this file (lean-c-frontend's preprocessor read its contents: an #include, #embed or __has_embed of it); it is not replaced"
  -- The object, read once: its one unit record must be this compile's
  -- (another build may have written `out` since), and the digests are of
  -- these bytes.
  let bytes ← IO.FS.readBinFile out
  unless (UnitRecord.notesOfElf bytes).toOption == some [u.record] do
    die s!"lean-cc: -fvcc-ast-record={f}: the object {out} is not the one this compile wrote (it changed during the build); no record is written"
  let exe ← AstRecord.executableSha256
  let src : AstRecord.Source := {
    version := versionString, executableSha256 := exe, intake := ik,
    unitDocument := doc, opts := { unitTag := u.obj.tag, profile := u.profile, codeModel := CUnit.codeModelOf u.pie u.pic,
                                   hiddenDefault := o.codegen.hidden, optLevel := u.optLevel,
                                   debugLines := u.debugLines, debugPrefixMap := u.debugPrefixMap },
    tagPath := note.canonical, codegen := o.codegen, pieLevel := o.pieLevel, picLevel := o.picLevel,
    object := bytes, asm := u.asm, note }
  let text ← match AstRecord.encode src with
    | .ok text => pure text
    | .error e => die s!"lean-cc: -fvcc-ast-record={f}: {e}"
  publishAstRecord f text

/-- What `lean-cc --compile-frozen` is given (`frozenArgs`). -/
structure FrozenArgs where
  ast : String := ""
  record : String := ""
  manifest : String := ""
  package : String := ""
  output : String := ""
  astRecord : String := ""
  optLevel : OptLevel := .O0
  functionSections : Bool := false
  dataSections : Bool := false
  stackClashProtection : Bool := false
  pie : Option Nat := none

/-- The arguments of `lean-cc --compile-frozen` (docs/DRIVER.md, *Frozen
units*), or why they are not: the inputs (`--ast=`, `--pinned-record=`,
`--manifest=`, `--package=`), the outputs (`-o`, `-fvcc-ast-record=`),
the PIE level (`-fno-pie` and its spellings, `-fpie`, `-fPIE`, the last
given, which must be), the optimisation level (the last given, `-O0`
with none: the level the unit is compiled at), the section flags (as the
driver takes them: provenance), `-f[no-]stack-clash-protection` (the
last given: recorded in the note, and the dynamic-allocation gate's
setting, `CUnit.dynAllocGate`), and `-fvisibility=default`; nothing
else. -/
def frozenArgs (args : List String) : Except String FrozenArgs := do
  -- The documents, the package and the record are given once each (a
  -- repeat would leave an input named but unread, which the outputs
  -- could then overwrite); `-o`, the PIE level and the other settings,
  -- as on the source path, the last given.
  let once := ["--ast=", "--pinned-record=", "--manifest=", "--package=", "-fvcc-ast-record="]
  let rec go (a : FrozenArgs) (seen : List String) : List String → Except String FrozenArgs
    | [] => pure a
    | "-o" :: f :: rest => go { a with output := f } seen rest
    | ["-o"] => throw "lean-cc: --compile-frozen: -o is given without its file (-o FILE)"
    | x :: rest => do
      let val (p : String) : Option String := (x.dropPrefix? p).map (·.toString)
      if let some p := once.find? (x.startsWith ·) then
        if seen.contains p then
          throw s!"lean-cc: --compile-frozen: {p} is given more than once (each document, the package and the record are given once)"
      let seen := (once.filter (x.startsWith ·)) ++ seen
      if let some v := val "--ast=" then go { a with ast := v } seen rest
      else if let some v := val "--pinned-record=" then go { a with record := v } seen rest
      else if let some v := val "--manifest=" then go { a with manifest := v } seen rest
      else if let some v := val "--package=" then go { a with package := v } seen rest
      else if let some v := val "-fvcc-ast-record=" then go { a with astRecord := v } seen rest
      else if x.startsWith "-o" && x.length > 2 then go { a with output := (x.drop 2).toString } seen rest
      else if ["-fno-pie", "-fno-PIE", "-fno-pic", "-fno-PIC"].contains x then go { a with pie := some 0 } seen rest
      else if x == "-fpie" then go { a with pie := some 1 } seen rest
      else if x == "-fPIE" then go { a with pie := some 2 } seen rest
      else if x == "-fvisibility=default" then go a seen rest
      else if x == "-ffunction-sections" || x == "-fno-function-sections" then
        go { a with functionSections := x == "-ffunction-sections" } seen rest
      else if x == "-fdata-sections" || x == "-fno-data-sections" then
        go { a with dataSections := x == "-fdata-sections" } seen rest
      else if x == "-fstack-clash-protection" || x == "-fno-stack-clash-protection" then
        go { a with stackClashProtection := x == "-fstack-clash-protection" } seen rest
      else
        let lvl : Option OptLevel := match x with
          | "-O0" => some .O0 | "-O" | "-O1" => some .O1 | "-O2" => some .O2 | "-O3" => some .O3
          | "-Os" => some .Os | "-Og" => some .Og | _ => none
        match lvl with
        | some l => go { a with optLevel := l } seen rest
        | none => throw s!"lean-cc: --compile-frozen: '{x}' is not an option of a frozen compile (docs/DRIVER.md, *Frozen units*)"
  let a ← go {} [] args
  for (v, n) in [(a.ast, "--ast="), (a.record, "--pinned-record="), (a.manifest, "--manifest="),
                 (a.package, "--package="), (a.output, "-o"), (a.astRecord, "-fvcc-ast-record=")] do
    if v.isEmpty then throw s!"lean-cc: --compile-frozen: {n} is required"
  if a.output == "-" || a.astRecord == "-" then throw "lean-cc: --compile-frozen: the object and the record must be files"
  if a.pie.isNone then
    throw "lean-cc: --compile-frozen: the PIE level must be given (-fno-pie, -fpie or -fPIE): a frozen compile has no host compile whose default it would follow"
  return a

/-- The device and inode of the regular file `p` names in this process,
or `none` if it names none (confirmed absent, as an output not made yet:
the lookup reports no such file; or not a regular file: a pipe, a
terminal, a device, which no write truncates). The type is that of the
file opened through the name, in this process
(`System.FilePath.metadata`); a lookup that fails otherwise (`EACCES`,
`ELOOP`, `EIO`) is refused, not taken as absence, since the name may
still be one of the inputs. The identity is `stat`'s, in a child, of a
name that means the same there: for a descriptor of this process
(`/proc/self/`, `/dev/fd/`, `/dev/stdin` as `/proc/PID/...`, PID in the
namespace of the mounted `/proc`, the directory `/proc/self` resolves to
here), that spelling, which `stat -L` follows to the open file even when
it was unlinked (whose real path, `x (deleted)`, can name another file);
otherwise the real path (`IO.FS.realPath`). A regular
file whose identity cannot be found is refused, not skipped. (Only names
compared with an existing destination are looked up: `frozenSameFile`.) -/
def frozenFileId (p : String) : IO (Option String) := do
  let some md ← (try pure (some (← System.FilePath.metadata p)) catch e =>
      match e with
      | .noFileOrDirectory .. => pure none
      | _ => throw (IO.userError s!"lean-cc: --compile-frozen: {p}: its file type cannot be read ({e}), so it cannot be told apart from the inputs and outputs; refused")) | return none
  unless md.type == .file do return none
  -- This process's directory as the mounted `/proc` names it (its PID in
  -- the mount's PID namespace, which `getPID`'s need not be), as
  -- `AstRecord.executableSha256` finds it.
  let dir : Option String ←
    try pure (some (← IO.FS.realPath (System.FilePath.mk "/proc/self")).toString) catch _ => pure none
  let own : Option String := dir.bind fun d =>
    if let some r := p.dropPrefix? "/proc/self/" then some s!"{d}/{r.toString}"
    else if let some r := p.dropPrefix? "/dev/fd/" then some s!"{d}/fd/{r.toString}"
    else match p with
      | "/dev/stdin" => some s!"{d}/fd/0"
      | "/dev/stdout" => some s!"{d}/fd/1"
      | "/dev/stderr" => some s!"{d}/fd/2"
      | _ => none
  -- A descriptor of this process by its own spelling first: `stat -L` of
  -- `/proc/PID/fd/N` follows the descriptor to its file, while the real
  -- path of an unlinked one can name another file (`x (deleted)`).
  let name ← match own with
    | some o => pure (some o)
    | none => try pure (some (← IO.FS.realPath (System.FilePath.mk p)).toString) catch _ => pure none
  let unknown := s!"lean-cc: --compile-frozen: {p}: a regular file whose device and inode cannot be found, so it cannot be told apart from the outputs; refused"
  let some n := name | throw (IO.userError unknown)
  let r ← IO.Process.output { cmd := "stat", args := #["-L", "-c", "%d:%i", "--", n] }
  unless r.exitCode == 0 do throw (IO.userError unknown)
  return some r.stdout.trimAscii.toString

/-- Is the existing output `out` one of the files `others`, the inputs or
the other output, by device and inode (`frozenFileId`): the same file
under two names, two hard links, or a descriptor of this process? -/
def frozenSameFile (out : String) (others : List String) : IO Bool := do
  let some o ← frozenFileId out | return false
  for r in others do
    if (← frozenFileId r) == some o then return true
  return false

/-- `lean-cc --compile-frozen ...` (docs/DRIVER.md, *Frozen units*): the
frozen-AST compile (`Frozen.compile`) of the program `--ast=` (in the
frontend's encoding) elaborated in the pinned environment `--manifest=`
with the record `--pinned-record=`, for the package `--package=`; its
assembly, with its frozen unit record (`UnitRecord.FrozenNote`),
assembled by the host gcc to the object `-o`, then its AST record
(`AstRecord.frozenEncode`) published at `-fvcc-ast-record=`
(`publishAstRecord`). -/
def frozenMain (args : List String) (responseFiles : List String := []) : IO UInt32 := do
  try
    let a ← match frozenArgs args with
      | .ok a => pure a
      | .error e => die e
    let some pie := a.pie | die "lean-cc: --compile-frozen: no PIE level"
    let read (f : String) : IO String := do
      try IO.FS.readFile f catch e => die s!"lean-cc: --compile-frozen: {f}: {e}"
    let (p, caps) ← match LeanCFrontend.Ast.JsonCodec.decodeBytesWithCapabilities (← read a.ast).toUTF8 with
      | .ok pc => pure pc
      | .error e => die s!"lean-cc: --compile-frozen: {a.ast}: not a program in the frontend's encoding: {e}"
    -- The records lean-cc writes are encoded with every capability of the
    -- pinned encoder (`Frozen.roundTrip`), which a document that does not
    -- declare them, from an earlier frontend, does not guarantee
    -- (`erasedVM` marks, a complete `usedExternals`): it is refused.
    let missing := LeanCFrontend.Ast.JsonCodec.capabilities.filter (!caps.contains ·)
    unless missing.isEmpty do
      die s!"lean-cc: --compile-frozen: {a.ast}: the document does not declare the capabilities {missing.toList} of the pinned frontend's encoding; refused"
    let r ← match LeanCFrontend.Pinned.Record.parse (← read a.record) with
      | .ok r => pure r
      | .error e => die s!"lean-cc: --compile-frozen: {a.record}: {e}"
    let m ← match LeanCFrontend.Pinned.Manifest.parse (← read a.manifest) with
      | .ok m => pure m
      | .error e => die s!"lean-cc: --compile-frozen: {a.manifest}: {e}"
    -- As for `-fvcc-ast-record=` with `-c`: the executable's digest, the
    -- two outputs distinct, and each a regular file or absent.
    unless ← System.FilePath.pathExists "/proc/self/exe" do
      die "lean-cc: --compile-frozen: /proc/self/exe is not available (no procfs mounted), so the record cannot name this lean-cc's executable digest; refused"
    let same := match ← writableFile a.astRecord, ← writableFile a.output with
      | some x, some y => x == y
      | _, _ => false
    -- Also as one existing file by its device and inode (two hard links):
    -- the object's write would truncate the record (`frozenSameFile`).
    if same || (← frozenSameFile a.output [a.astRecord]) then
      die s!"lean-cc: -fvcc-ast-record={a.astRecord}: the record and the object (-o) name one file"
    -- No output is one of the inputs, by real path or by device and inode:
    -- the documents, and the response files the arguments came from.
    for (d, n) in [(a.output, "-o"), (a.astRecord, "-fvcc-ast-record=")] do
      if ← frozenSameFile d [a.ast, a.record, a.manifest] then
        die s!"lean-cc: --compile-frozen: {n} {d} names one of the inputs (--ast=, --pinned-record=, --manifest=); it is not overwritten"
      if ← frozenSameFile d responseFiles then
        die s!"lean-cc: --compile-frozen: {n} {d} names a response file the arguments were read from; it is not overwritten"
    for (d, isRec) in [(a.output, false), (a.astRecord, true)] do
      if let some e ← astRecordDestRefusal? d isRec then die e
    let input : Frozen.Input := { program := p, record := r, manifest := m, package := a.package }
    let settings : Frozen.Settings :=
      { pie, optLevel := a.optLevel, functionSections := a.functionSections, dataSections := a.dataSections,
        stackClashProtection := a.stackClashProtection }
    let out ← match Frozen.compile input settings with
      | .ok o => pure o
      | .error e => die (if e.startsWith "lean-cc:" then e else s!"lean-cc: --compile-frozen: {e}")
    let desc := out.note.encode
    let dir ← mkTempDir
    try
      let s := dir ++ "/unit.s"
      let o := dir ++ "/unit.o"
      CUnit.writeFileChecked s (out.asm ++ UnitRecord.noteAsm desc).toUTF8
      let r ← IO.Process.output { cmd := "gcc", args := #["-c", "-x", "assembler", s, "-o", o] }
      if r.exitCode != 0 then
        die s!"lean-cc: --compile-frozen: the host assembler failed: {r.stderr.trimAscii}"
      let bytes ← IO.FS.readBinFile o
      -- The object the checker takes (`AstRecord.checkWith`): an ELF64
      -- x86-64 relocatable object, carrying exactly the unit's record.
      unless AstRecord.isRelocatable bytes && UnitRecord.elfForTarget bytes do
        die "lean-cc: --compile-frozen: the host assembler did not make an ELF64 x86-64 relocatable object (is gcc a compiler for x86_64-linux?)"
      unless (UnitRecord.notesOfElf bytes).toOption == some [desc] do
        die "lean-cc: --compile-frozen: the assembled object does not carry exactly the unit's record"
      if let some e ← astRecordDestRefusal? a.output false then die e
      CUnit.writeFileChecked a.output bytes
      -- The record is published only for an object that synchronises
      -- (`sync FILE`, coreutils fsync of the file by its name, after the
      -- write's handle is closed) and reads back exactly, as
      -- `publishAstRecord` does for the record: the two conditions
      -- observed, not crash durability of a new name (its directory is
      -- not synchronised).
      -- The path resolved here, not in the child (whose descriptors
      -- differ: `/proc/self/fd/N/unit.o`).
      let synced ← IO.FS.realPath a.output
      let sy ← IO.Process.output { cmd := "sync", args := #["--", synced.toString] }
      if sy.exitCode != 0 then
        die s!"lean-cc: --compile-frozen: {a.output}: the object could not be synchronised ({sy.stderr.trimAscii}); no record is written"
      unless (← IO.FS.readBinFile a.output) == bytes do
        die s!"lean-cc: --compile-frozen: {a.output}: the object does not read back as written; no record is written"
      let exe ← AstRecord.executableSha256
      publishAstRecord a.astRecord (AstRecord.frozenEncode
        { version := versionString, executableSha256 := exe, out, object := bytes })
    finally
      IO.FS.removeDirAll dir
    return 0
  catch e =>
    IO.eprintln (toString e)
    return 1

def driver (ref : IO.Ref Timing) (o : Options) : IO Unit := do
  -- Informational queries are answered and nothing is compiled, as in GCC.
  if !o.queries.isEmpty then
    for q in o.queries do answerQuery versionBanner versionString o q
    return
  checkOutputNotInput o
  if o.mode == .preprocess || o.depsOnly then return (← preprocess ref o)
  let ins := o.inputs
  -- The frontend's options are needed only for C inputs; a mapping error
  -- (an unsupported preprocessor flag) is reported only if there is one.
  let fo := frontendOptions o
  -- `-fsyntax-only`, as in GCC: check the C inputs, produce nothing.
  if o.syntaxOnly then
    -- As in compilation, and as GCC: standard input needs `-x`.
    if o.stdinNoLang then die "lean-cc: -E or -x required when input is from standard input"
    let fo ← if ins.any (·.lang == .c) then
        match fo with
        | .ok f => pure f
        | .error e => die e
      else pure {}
    -- Preprocessed C is refused as in compilation, before the filtering
    -- below would drop it unchecked.
    if let some i := ins.find? (·.lang == .cpp_output) then
      die s!"lean-cc: {i.path}: preprocessed (.i) input is not supported yet; pass the .c source"
    -- Outputs that -fsyntax-only would have to write are refused, not dropped.
    if let some a := o.depArgs[0]? then
      die s!"lean-cc: '{a}' is not supported with -fsyntax-only (no dependency file would be written)"
    if o.saveTemps.isSome then
      die "lean-cc: '-save-temps' is not supported with -fsyntax-only (no intermediate file would be written)"
    -- Issue #19: GCC prints the include tree; the frontend's check does not.
    if o.cppOutArgs.contains "-H" then
      die "lean-cc: '-H' is not supported with -fsyntax-only (no include tree would be printed)"
    let cs := ins.filter (·.lang == .c)
    if cs.isEmpty then die "lean-cc: no C input files for -fsyntax-only"
    if cs.any (·.path == "-") then
      die "lean-cc: -: C from standard input is not supported yet (lean-c-frontend reads its input from a file)"
    -- Issue #19: refused before the dry run too.
    if let some m := (macroPrefixMaps o.codegen.prefixMaps).head? then
      die s!"lean-cc: '{m}' is not supported with C input: lean-c-frontend's preprocessor does not apply it to the names __FILE__ expands to (issue #19)"
    -- `-###` shows the check and runs nothing (no input need exist).
    if o.dryRun then
      for i in cs do
        IO.eprintln (" " ++ " ".intercalate (["lean-cc", "-cc1", "-fsyntax-only", i.path].map quoteWord))
      return
    checkDepEnv
    -- Every input is checked, then the driver fails if any was rejected.
    let mut failed := 0
    for i in cs do
      match ← timed ref s!"frontend+slice:{i.path}" (frontendSlice fo i.path (macroMaps := macroPrefixMaps o.codegen.prefixMaps)) with
      | .ok p =>
        -- The PIC refusal, as at the compile (`Driver.FnAddr`).
        if let some e := FnAddr.addrRefusal (CUnit.codeModelOf o.pieLevel o.picLevel == .pic) p then
          IO.eprintln e; failed := failed + 1
      | .error e => IO.eprintln e; failed := failed + 1
    if failed > 0 then die s!"lean-cc: {failed} of {cs.size} C inputs rejected"
    return
  -- `-S`, `-c` and linking (`Driver/Build.lean`), with the verified
  -- backend, then the linked-image check of a link of C compiled here.
  -- The unit records of the link's inputs (`UnitRecord.prescan`): a final
  -- link with lean-cc's units is checked like a link of C compiled here.
  -- A freestanding link of them is static from the start
  -- (`freestandingLink`), which decides the libraries `-l` finds.
  let finalLink := o.mode == .link && !isPartialLink o
  -- A link outside the check's scope also keeps each record's owners'
  -- common rows (`CheckImage.commonRowsOf`; settled item 23 of #1068),
  -- for a recorded unit whose replay fails there.
  let outOfScope := !isFreestanding o && (uncheckedReason o).isSome
  let pre ← if finalLink && !o.dryRun then
      UnitRecord.prescan o (isFreestanding o) (walk := if outOfScope then some CheckImage.commonRowsOf else none)
    else pure {}
  let scanned := pre.found
  if o.dryRun && uncheckedFinalLink o then
    -- `-###` reads no input, so whether the link has records is not
    -- known: the decision is conditional (PR 61's first review).
    match linkRefusal o false, linkRefusal o true with
    | some e, some _ => die e
    | r0, r1 =>
      IO.eprintln (if o.shared then
          "lean-cc: note: -###: the inputs are not read for lean-cc's unit records, so this plan is conditional: it is the checked shared link, which the link gets only with records in them"
        else "lean-cc: note: -###: the inputs are not read for lean-cc's unit records, so this plan is conditional: with records in them, the link gets the linked-image check and its link flags, which the plan does not show")
      if let some e := r0 then IO.eprintln s!"lean-cc: note: -###: without records, the link would be refused: {e}"
      if let some e := r1 then IO.eprintln s!"lean-cc: note: -###: with records, the link would be refused: {e}"
  else if let some e := linkRefusal o (!scanned.isEmpty) then die e
  -- The CRT search variables (`crtSearchVars`, D1) under `-shared`.
  if o.shared && finalLink then
    -- A linker input that is neither an ELF file nor an archive is a
    -- linker script of the user's (GNU ld reads it as one), refused as
    -- `-T` is (`sharedScriptOptions`, D1).
    unless o.dryRun do
      for i in o.inputs do
        if i.lang == .object || i.lang == .archive || i.lang == .sharedObject then
          let head ← try (do
              let h ← IO.FS.Handle.mk i.path .read
              h.read 8) catch _ => pure ByteArray.empty
          let elf := head.size ≥ 4 && head.extract 0 4 == ⟨#[0x7f, 0x45, 0x4c, 0x46]⟩
          let ar := head == "!<arch>\n".toUTF8 || head == "!<thin>\n".toUTF8
          unless elf || ar || head.isEmpty do
            die s!"lean-cc: '{i.path}' is not supported with -shared: it is neither an ELF file nor an archive, so GNU ld would read it as a linker script of the link's own, which can place, add or move the bytes of a checked shared object's CRT objects (D1, docs/design/CODE-MODELS.md section 10)"
    for v in crtSearchVars do
      if (← IO.getEnv v).isSome then
        let what := if v == "COMPILER_PATH" then "which programs gcc runs, the linker among them"
          else "which CRT objects (crti.o, crtbeginS.o, crtendS.o, crtn.o) gcc links"
        die s!"lean-cc: -shared: the environment sets {v}, which changes {what}; a checked shared object's CRT objects and link are compared with the host gcc's own (D1, docs/design/CODE-MODELS.md section 10); unset it"
  let scannedRecs := scanned
  let units ← IO.mkRef (#[] : Array Compiled)
  -- A partial link (`-r`) of C is an object: no startup code, no C
  -- library flags and no linked-image check (`isPartialLink`).
  -- Under `-###` with `-shared`, the plan shown is the checked shared
  -- link, the only one `-shared` makes (`sharedRefusal`).
  let exe := finalLink && (o.inputs.any (·.lang == .c) || !scanned.isEmpty || (o.dryRun && o.shared))
  let free := exe && isFreestanding o
  -- A link with the C library the user asked to be outside the check's
  -- scope (decided on the effective options of the link, `uncheckedReason`).
  let unchecked := if free then none else uncheckedReason o
  -- Only a link the check reads is staged (PR 21's eleventh review): one
  -- outside its scope writes its output in place.
  let staged := exe && unchecked.isNone
  -- The map of a checked link, which says which inputs ld included (PR
  -- 61's first review): always one in a private directory, given last
  -- (ld writes the last `-Map` only), and copied to the user's map file
  -- only after every check has passed (PR 61's third review). A map on standard
  -- output replaces the file (GNU ld), so it cannot be read.
  let ld := ldArgs o.items
  let userMap := (ld.filterMap fun a => match a with
    | .opt s (some v) _ => if s.slotName == "map" then some v else none
    | _ => none).getLast?
  -- Only a link the check reads the map of gets the private one (PR 61's
  -- fourth review): one outside its scope keeps the user's map as asked.
  let readsMap := exe && unchecked.isNone && !o.dryRun
  let printsMap := ld.any (fun a => ["-M", "-print-map", "--print-map"].contains (a.name?.getD "")) || userMap == some "-"
  -- The last of `--no-print-map-discarded` and `--print-map-discarded`.
  let pmd := ld.filterMap fun a => match a.name? with
    | some n => if ["-no-print-map-discarded", "--no-print-map-discarded"].contains n then some false
      else if ["-print-map-discarded", "--print-map-discarded"].contains n then some true else none
    | none => none
  -- A link outside the check's scope whose pre-scan found records in an
  -- archive's members gets the private map too (settled item 25 of
  -- #1068), for which members it included (`UnitRecord.selectedOwners`),
  -- copied to the user's `-Map` as ld wrote it; not with a map the
  -- driver cannot read (on standard output, a name with '%', the
  -- discarded sections left out), where every member counts as possibly
  -- included.
  -- A user's map named by a directory, which ld names after the output,
  -- is left to ld too.
  let userMapIsDir ← match userMap with
    | some m => System.FilePath.isDir m
    | none => pure false
  let uncheckedMap := exe && unchecked.isSome && !o.dryRun && pre.owners.any (·.member.isSome) &&
    !printsMap && !userMap.any (·.contains '%') && !userMapIsDir && pmd.getLast? != some false
  if readsMap then
    if printsMap then
      die "lean-cc: a checked link reads the linker's map to know which inputs it included; a map printed on standard output (-Wl,-M, --print-map, -Map=-) is not supported with it; name a map file (-Wl,-Map=FILE)"
    -- The map must name every input the link included, those it
    -- discarded whole too, for the records to be counted against them
    -- (#467's seventh review): `--no-print-map-discarded` (the last of
    -- it and `--print-map-discarded` wins) hides them.
    if pmd.getLast? == some false then
      die "lean-cc: a checked link reads the input sections the link discarded from the linker's map; --no-print-map-discarded, which leaves them out, is not supported with it"
    -- ld 2.39 reads no `%` in a map's name, newer ones replace it by the
    -- output's: which file that is cannot be told.
    if userMap.any (·.contains '%') then
      die "lean-cc: a checked link writes the linker's map where the user's -Map names it after the checks; a map name with '%' is not supported with it"
  -- A link outside the check's scope writes its output in place, and
  -- its refusals after the link (the common-symbol gate, a unit the scan
  -- missed, the non-PIE guard) remove it: with `--force-exe-suffix` ld
  -- also writes a copy, `OUT.exe`, which would outlive the refusal.
  if exe && unchecked.isSome && !o.dryRun &&
      ld.any (fun a => ["-force-exe-suffix", "--force-exe-suffix"].contains (a.name?.getD "")) then
    die "lean-cc: '--force-exe-suffix': the linker would also write its output with .exe appended, which a refusal of the link after it ran would leave behind; not supported for a link of lean-cc C units outside the linked-image check's scope"
  -- What compiling C is known to refuse, refused before the startup
  -- object is assembled and before any scratch directory is made
  -- (`cPreflight` runs again in `build`).
  if free then cPreflight o fo
  -- The private scratch directories (the map's, the freestanding
  -- startup's): the removal of each is attempted after the link however
  -- it ends, from the moment it is made, whether or not another's removal
  -- fails, and the first failure is reported (#385, a3).
  let scratchDirs ← IO.mkRef (#[] : Array String)
  -- The checked link's replay scripts (`CUnit.ReplayScripts`): shared by
  -- its replays where they can be, removed after its replay loop, before
  -- the checks that follow it, and again below however the link ends.
  let replayScripts ← CUnit.ReplayScripts.new mkTempDir
  try
    -- ld (2.40 and later) reads a `%` in a map's name as the output's
    -- name, so the private map's directory has none: in `/tmp` if
    -- `TMPDIR`'s path has one (#378's seventeenth review).
    -- Each directory is registered as soon as it is made (#442's first
    -- review: the one with `%` too, until it is removed).
    let mapDir ← if readsMap || uncheckedMap then do
        let d ← mkTempDir
        scratchDirs.modify (·.push d)
        if d.contains '%' then
          IO.FS.removeDir d
          scratchDirs.modify (·.pop)
          let d ← mkTempDir (tmpdir := some "/tmp")
          scratchDirs.modify (·.push d)
          pure (some d)
        else pure (some d)
      else pure none
    let mapFile := mapDir.map (· ++ "/link.map")
    -- Where the driver copies the private map to, for a link whose map it
    -- reads (`mapFile`, which ld writes): the user's effective `-Map`
    -- operand, which ld does not write in this link. A staged link
    -- reads the map (`readsMap`), and it refuses a map named by a
    -- directory (`checkStagedLink`); a link outside the check's scope
    -- reads it only for its archives' members (`uncheckedMap`), never
    -- with a map named by a directory; a link whose map the driver does
    -- not read passes `-Map` to ld, which writes it itself (#378's sixth
    -- to eleventh reviews).
    let userMapDest := if mapFile.isSome then userMap else none
    -- A link that is not staged writes its output in place: its records are
    -- read only if this link produced it (PR 61's first review: a linker
    -- query such as `-Wl,--version` writes nothing, and an existing output
    -- is not this link's).
    let before ← if finalLink && !staged && !o.dryRun then fileStamp (o.output.getD "a.out") else pure none
    -- A link to `/dev/null` in place changes no stamp (`linkProduced`).
    let discard ← if finalLink && !staged && !o.dryRun then discardsOutput (o.output.getD "a.out") else pure false
    -- Why the link, checked in scope, checked nothing (it included none of
    -- the recorded units, or none of its units has code or data).
    let notChecked ← IO.mkRef (none : Option String)
    -- A freestanding link gets the driver's startup object, assembled in a
    -- private directory (shown, not made, under `-###`).
    let startDir ← if free && !o.dryRun then some <$> mkTempDir else pure none
    if let some d := startDir then scratchDirs.modify (·.push d)
    let o ← if free then do
        let start := (startDir.getD dryRunScratch) ++ "/vcc-start.o"
        if let some d := startDir then
          CUnit.writeFileChecked (d ++ "/vcc-start.s") startupAsm.toUTF8
          timed ref "host:assemble-startup" (runOrDie "gcc" #["-c", "-x", "assembler", d ++ "/vcc-start.s", "-o", start])
        pure (freestandingLink o start)
      else if exe then pure (hostLink o)
      else pure o
    let o := match mapDir with
      | some d => { o with items := o.items ++ #[.arg "-Xlinker", .arg ("-Map=" ++ d ++ "/link.map")] }
      | none => o
    -- The executable is linked to a staging path and published only after
    -- the check passes (`build`'s `stage`); a link the check will not read
    -- (`unchecked`) is not staged, so the restrictions of staging
    -- (`checkStagedLink`) do not apply to it (PR 21's eleventh review).
    build ref o (compileToAsm ref units o fo)
      (fun c i => verifiedRefusal c i <|> if i.lang == .c then compDirRefusal? o else none)
      (preflight := cPreflight o fo)
      (stage := staged) (privateMap := mapFile)
      -- Every check passed: the user's map is copied out, before the
      -- output is published (PR 61's fourth review: a map that cannot be
      -- written leaves an existing output as it was).
      (beforePublish := do
        if let (some dest, some mf) := (userMapDest, mapFile) then
          CUnit.writeFileChecked dest (← IO.FS.readBinFile mf))
      (postLink := fun path out => do
        -- A linker query (`-Wl,--version`) writes no output.
        let produced := linkProduced staged discard (linkerNoOutput o) (← System.FilePath.pathExists path) before
          (← if staged || discard then pure none else fileStamp path)
        if exe && !produced then
          die s!"lean-cc: {out}: the linker wrote no output (a query such as -Wl,--version?), so there is nothing to check or publish"
        -- The records the link put in the output: each must be a unit
        -- compiled here or one the pre-scan found, so that no unit goes
        -- unchecked because the scan missed it (an unscanned library).
        let outRecs ← if finalLink && produced then (·.2) <$> UnitRecord.notesOfFile path
          else pure []
        let here := (← units.get).toList
        let extra := outRecs.filter fun r => !here.any (·.record == r)
        if let some r := extra.find? fun r => !scannedRecs.contains r then
          unless staged do IO.FS.removeFile path
          -- A frozen note by a short label: a frozen unit has no .c
          -- source to link here.
          match UnitRecord.decodeFrozen r with
          | .ok n =>
            -- Named on the command line, it is found by the pre-scan: a
            -- hosted link outside the check's scope then takes it, and a
            -- checked one replays it from its AST record
            -- (`-fvcc-frozen-record=`).
            let remedy := if unchecked.isSome && !isFreestanding o then "name the object or archive that holds it on the command line"
              else "name the object or archive that holds it on the command line, with its AST record (-fvcc-frozen-record=), from which the linked-image check replays it"
            die s!"lean-cc: {out}: the link put a lean-cc unit (a frozen-AST unit, {n.root}/{n.path}) into the image that the driver did not find in its inputs before the link, so it was not linked to be checked; {remedy}"
          | .error _ =>
            let what := UnitRecord.recordName r
            die s!"lean-cc: {out}: the link put a lean-cc unit ({what}) into the image that the driver did not find in its inputs before the link, so it was not linked to be checked; name the object or archive that holds it on the command line, or link its .c source here"
        if !exe then return
        -- A link outside the check's scope replays and checks nothing
        -- (PR 61's second review): it gets the note, and
        -- `-fvcc-require-image-check` refused it before it ran.
        if let some why := unchecked then
          -- Unless one of its units has a common definition (settled items
          -- 22, 23 and 25 of #1068; `CheckImage.uncheckedVerdict`): the
          -- recorded units are replayed for that alone, and one that has a
          -- common refuses the link. A unit whose replay fails is judged by
          -- its included owners' symbol tables, which the pre-scan read
          -- (`Prescan.owners`): a common row in any, a table that cannot be
          -- read, or no object (a note in assembly this link assembles),
          -- refuses it (`commonUnchecked`); otherwise the note, as before.
          -- The output, written in place (the link is not staged), is
          -- removed on a refusal, as for a unit the scan missed (not a
          -- discarding output, /dev/null).
          let refuse {α : Type} (m : String) : IO α := do
            if !discard && (← System.FilePath.pathExists path) then IO.FS.removeFile path
            die m
          -- The records to judge are the pre-scan's, of the occurrences
          -- the link included (settled item 25 of #1068): not the
          -- output's notes, which a link to /dev/null or a script that
          -- discards them does not keep; an archive's member by the
          -- private map (`uncheckedMap`), or, without one that can be
          -- read, possibly included, and so judged.
          let mapNames ← if !uncheckedMap then pure none else
            match mapFile with
            | none => pure none
            | some mf => do
              let text ← try some <$> IO.FS.readFile mf catch _ => pure none
              pure <| text.bind fun t => match UnitRecord.mapOwners t with
                | .ok ns => if ns.isEmpty then none else some ns
                | .error _ => none
          let rows ← UnitRecord.selectedOwners pre.owners mapNames
          let unsure := if mapNames.isNone && rows.any (·.member.isSome) then
              some "and the link has no map the driver can read (-M or --print-map, -Map=-, a '%' in the map's name, a map named by a directory, --no-print-map-discarded, or a map that cannot be read), so every archive member carrying its record counts as possibly included"
            else none
          let mut recs : Array (String × List (Option Bool) × Option String) := #[]
          for r in (rows.map (·.record)) ++ extra do
            if here.any (·.record == r) || recs.any (·.1 == r) then continue
            let own := rows.filter (·.record == r)
            -- A record of the output that no included occurrence carries
            -- is judged by every occurrence the pre-scan found.
            let own := if own.isEmpty then pre.owners.filter (·.record == r) else own
            recs := recs.push (r, own.map (·.verdict), if own.any (·.member.isSome) then unsure else none)
          -- The sources of the units replayed, by record, for the non-PIE
          -- guard below.
          let replayedProgs ← IO.mkRef (#[] : Array (String × LeanCFrontend.Ast.Program))
          let replay (r : String) : IO CheckImage.UncheckedReplay := do
            if CheckImage.frozenNote r then
              match UnitRecord.decodeFrozen r with
              | .error e => return .failed "(a frozen unit)" e
              | .ok fz =>
                let mut found : Option (Backend.X64.Obj × LeanCFrontend.Ast.Program) := none
                for f in o.frozenRecords do
                  let some text ← (try pure (some (← IO.FS.readFile f)) catch _ => pure none) | continue
                  if let .ok sc := (CheckImage.replaySidecar versionString f text).2 then
                    if sc.note == fz then found := some (sc.ob, sc.replay.unit)
                match found with
                  | some (ob, p) =>
                    replayedProgs.modify (·.push (r, p))
                    return .unit (CUnit.unitOfObj s!"{fz.root}/{fz.path}" ob)
                  | none => return .failed s!"{fz.root}/{fz.path}" "no -fvcc-frozen-record= AST record replays its note"
            match UnitRecord.decode r with
            | .error e => return .failed (UnitRecord.recordName r) e
            | .ok d =>
              -- A replay that throws (its scratch directory or script
              -- cannot be made, or removed) is a failed one too, decided
              -- after its cleanup (`withReplayCpp`'s `finally`; #1115's
              -- sixth review): so each replay here has its own script.
              let res ← try CUnit.compileRecorded mkTempDir d
                catch ex => pure (.error s!"its replay failed: {ex}")
              match res with
                | .error e => return .failed d.path e
                | .ok (p, ob, same) =>
                  if same then
                    replayedProgs.modify (·.push (r, p))
                    return .unit (CUnit.unitOfObj d.path ob)
                  else return .failed d.path "it recompiles to other assembly than its object's: its source, a header or an option changed since it was compiled"
          -- The replays that failed, named in the non-PIE guard's refusal.
          let failedReplays ← IO.mkRef (#[] : Array (String × String))
          let replay' (r : String) : IO CheckImage.UncheckedReplay := do
            let res ← replay r
            if let .failed u e := res then failedReplays.modify (·.push (u, e))
            return res
          let here' := here.map fun u => CUnit.unitOfObj u.path u.obj
          if let some e ← CheckImage.uncheckedVerdict out why here' recs.toList replay' then refuse e
          -- A dynamically linked non-PIE executable outside the check's
          -- scope (`-z lazy`; an image with no dynamic segment, a static one, is not judged) still
          -- gets the non-PIE guard (`FnAddr.linkNoPieRefusal`). Its address
          -- sites are those of the units compiled here and of every
          -- recorded unit replayed (the pre-scan's occurrences the link
          -- included, by its map, or, where no map that can be read settles
          -- an occurrence, every one possibly included). Its definitions are those of the units
          -- known to be in the image: the units compiled here, the
          -- replayed units of an object named on the command line, or of
          -- assembly the link assembles (which the link always includes),
          -- and those whose note the output
          -- holds (`outRecs`). So a unit the link may not have taken never
          -- supplies a definition, and a dropped note never hides an
          -- address. A definition counts only if the image binds the name
          -- in the executable (`CheckImage.dynBound`: not undefined in its
          -- dynamic symbol table, nor its `--wrap` name), which a unit's
          -- source alone does not establish (a partial link that dropped
          -- its code, `--wrap`). A recorded unit whose replay fails is not
          -- scanned (docs/TRUST.md, *The linked-image check in the
          -- driver*). The image's kind is read conservatively
          -- (`CheckImage.mayBeDynamicNonPie`).
          let replayed := (← replayedProgs.get).toList
          let addrs := here.map (·.prog) ++ replayed.map (·.2)
          if !discard && addrs.any (fun P => (FnAddr.firstDeclaredAddr P).isSome) && (← System.FilePath.pathExists path) then
            let direct := (rows.filter (·.member.isNone)).map (·.record)
            let defs := here.map (·.prog) ++
              (replayed.filter fun (r, _) => outRecs.contains r || direct.contains r).map (·.2)
            let img ← IO.FS.readBinFile path
            if CheckImage.mayBeDynamicNonPie img then
              let (how, remedy) := FnAddr.lazyNoPieWords (← failedReplays.get).toList
              if let some e := FnAddr.linkNoPieRefusal addrs defs (CheckImage.dynBound img) how remedy then refuse e
          IO.eprintln (uncheckedNote out why)
          return
        -- Every input the link included (its map) keeps its records in the
        -- output: a unit whose note the link dropped (a linker script
        -- discarding it) is not taken for foreign code (PR 61's first
        -- review). Without a map that can be read, the link fails.
        let some mf := mapFile | die s!"lean-cc: {out}: no linker map for the linked-image check"
        unless ← System.FilePath.pathExists mf do
          die s!"lean-cc: {out}: the linker wrote no map ({mf}), so which inputs it included is not known; the linked-image check cannot run"
        let mapText ← IO.FS.readFile mf
        let owners ← match UnitRecord.mapOwners mapText with
          | .ok ns => pure ns
          | .error e => die s!"lean-cc: {out}: the linker's map ({mf}) cannot be read: {e}; which inputs the link included is not known, so the linked-image check cannot run"
        if owners.isEmpty then
          die s!"lean-cc: {out}: the linker's map ({mf}) names no input file (not GNU ld's map?), so which inputs it included is not known; the linked-image check cannot run"
        let noteRows ← match UnitRecord.mapNoteRows mapText with
          | .ok rs => pure rs
          | .error e => die s!"lean-cc: {out}: the linker's map ({mf}) cannot be read: {e}; which inputs the link included is not known, so the linked-image check cannot run"
        let ownerRecs ← UnitRecord.ownersRecords owners (!scannedRecs.isEmpty || !here.isEmpty)
        let recsOf : Std.HashMap String (List String) := ownerRecs.foldl (fun m (n, rs) => m.insert n rs) {}
        -- `link.shared.foreign` (milestone 6, PIC PR 6b): a shared object's
        -- inputs are lean-cc's units (each with its records) and GCC's CRT
        -- objects alone (`sharedCrtObjects`), so the foreign code the check
        -- trusts as the environment's, the initialiser and finaliser
        -- targets included (`ImageCheck.initFiniProblems`), is GCC's.
        let mut crtOwners : Std.HashMap String String := {}
        if o.shared then
          let crts ← sharedCrtObjects
          for n in owners do
            if (recsOf.getD n []).isEmpty then
              let rp ← try pure (← IO.FS.realPath n).toString catch _ => pure n
              let some (k, _) := crts.find? (·.2 == rp)
                | die s!"lean-cc: {out}: link.shared.foreign: the shared object has input sections from '{n}', which is neither a lean-cc unit nor one of GCC's CRT objects (crti.o, crtbeginS.o, crtendS.o, crtn.o) as the host gcc finds them with no options; a checked shared object holds no other foreign object (docs/design/CODE-MODELS.md section 10)"
              if let some (m, _) := crtOwners.toList.find? (·.2 == k) then
                die s!"lean-cc: {out}: link.shared.foreign: GCC's {k} is in the link twice, as '{m}' and as '{n}'; a checked shared object has each CRT object once, as gcc links it"
              crtOwners := crtOwners.insert n k
          for (k, _) in crts do
            unless crtOwners.toList.any (·.2 == k) do
              die s!"lean-cc: {out}: link.shared.foreign: the link has no input section from GCC's {k}; a checked shared object has each of GCC's CRT objects (crti.o, crtbeginS.o, crtendS.o, crtn.o) once, as gcc links it"
        -- Each input section of unit records the map lists, one by one
        -- (#467's eighth to tenth reviews): one a linker script discarded
        -- (`/DISCARD/`) or placed in another output section, where it is
        -- not read, is refused, whatever file it came from; and
        -- each one kept counts its file's records once, so a file the
        -- link included twice (directly and as a thin archive's member)
        -- counts twice.
        let mut expected : Std.HashMap String (Nat × String) := {}
        let mut placed : Std.HashSet String := {}
        for row in noteRows do
          -- Only the shape the reader understands is accepted (#467's
          -- checkpoint ruling): every input section of that name, of any
          -- file, placed in the output section of that name.
          let rs := recsOf.getD row.owner []
          -- Why the shape is refused: a lost unit only for a file with
          -- records (#467's eleventh review).
          let why := if rs.isEmpty then
              s!"{row.owner} carries no lean-cc unit record, but the check reads only maps where every input section of that name is in the output section of that name"
            else "so a lean-cc unit would not be checked"
          match row.out with
          | none => die s!"lean-cc: {out}: the linker's map lists an input section {UnitRecord.sectionName} of {row.owner} among its discarded input sections (a linker script discarded it?); {why}; not supported"
          | some o =>
            if o != UnitRecord.sectionName then
              die s!"lean-cc: {out}: the linker's map shows an input section {UnitRecord.sectionName} of {row.owner} placed in another output section ({o}; a linker script moved it?), where it would not be read; {why}; not supported"
          if rs.isEmpty then continue
          placed := placed.insert row.owner
          for r in rs do
            expected := expected.insert r ((expected.getD r (0, row.owner)).1 + 1, row.owner)
        -- Every input the link included (its map) keeps its records in
        -- the output.
        for (n, rs) in ownerRecs do
          for r in rs do
            unless outRecs.contains r do
              let what := UnitRecord.recordName r
              die s!"lean-cc: {out}: the link included {n}, a lean-cc unit ({what}), but its unit record is not in the image (a linker script discarded it?), so the unit would not be checked; not supported"
          unless rs.isEmpty || placed.contains n do
            die s!"lean-cc: {out}: the link included {n}, which has unit records, but the linker's map shows no input section {UnitRecord.sectionName} of it placed in the output, so how many times the image must carry them is not known; not supported"
        let outCounts : Std.HashMap String Nat := (CheckImage.recordCounts outRecs).foldl (fun m (r, k) => m.insert r k) {}
        for (r, (k, n)) in expected.toList do
          if outCounts.getD r 0 < k then
            let what := UnitRecord.recordName r
            die s!"lean-cc: {out}: the inputs the link included carry the unit record of {what} {k} times ({n} among them), but the image carries it {outCounts.getD r 0} times (a linker script discarded one? or a partial link, ld -r, left one object more than one input section {UnitRecord.sectionName}, each counted as a copy of the object: not supported), so a unit would not be checked; not supported"
        -- A shared library the link loaded (named by a linker script's
        -- `INPUT`, which the pre-scan does not read) keeps its notes out
        -- of the image, and is foreign whatever it records, as when it is
        -- named (`prescan`; PIC PR 6c, #722). A loaded file that cannot be
        -- found refuses the link (PR 61's fourth review), but for GCC's LTO partitions,
        -- which it removes before it returns, in a link with LTO bytecode
        -- among its inputs (PR 61's fifth review): foreign code, as
        -- lean-cc's objects are never LTO bytecode.
        let tmp ← UnitRecord.gccTempDir
        -- Under `-shared`, a linker script the link loaded (by any
        -- library option, gcc's own `-lc` and `-lgcc_s` among them) is the
        -- toolchain's, in one of gcc's or ld's own directories (by real
        -- path): one a `-L` directory of the user's supplies, or a
        -- sysroot moved, is a script of the link's own (D1).
        let toolDirs ← if o.shared then
            List.filterMapM (fun (d : String) => do
              try pure (some (← IO.FS.realPath d).toString) catch _ => pure none) pre.toolDirs
          else pure []
        for l in UnitRecord.mapLoads mapText do
          unless ← System.FilePath.pathExists l do
            if pre.lto && UnitRecord.isLtransTemp tmp l then continue
            die s!"lean-cc: {out}: the linker's map says it loaded '{l}', which is no file the driver can find, so what the link read cannot be told; not supported for a checked link"
          if ← System.FilePath.isDir l then continue
          if o.shared then
            let head ← try (do (← IO.FS.Handle.mk l .read).read 8) catch _ => pure ByteArray.empty
            unless head.isEmpty || UnitRecord.isElf head || UnitRecord.isArchive head do
              let rp ← try pure (← IO.FS.realPath l).toString catch _ => pure l
              let dir := ((System.FilePath.mk rp).parent.map (·.toString)).getD ""
              unless toolDirs.contains dir do
                die s!"lean-cc: {out}: the link loaded the linker script '{l}', which is not one of the toolchain's (in gcc's or ld's own library directories): a script of the link's own can place, add or move the bytes of a checked shared object's CRT objects (D1, docs/design/CODE-MODELS.md section 10)"
        -- The recorded units, recompiled as they were compiled
        -- (`CUnit.compileRecorded`).
        let mut replayed : Array Compiled := #[]
        -- The frozen units' AST records (`-fvcc-frozen-record=`), each
        -- replayed once (never from source: `CheckImage.sidecarOf`), read
        -- only when the image carries a frozen note.
        let frozenNote (r : String) := r == UnitRecord.frozenVersion || r.startsWith (UnitRecord.frozenVersion ++ "\x00")
        let mut sidecars : Array CheckImage.Sidecar := #[]
        if extra.any frozenNote then
          for f in o.frozenRecords do
            let text ← try IO.FS.readFile f catch e => die s!"lean-cc: -fvcc-frozen-record={f}: {e}"
            let (ob, res) ← timed ref s!"replay:{f}" (IO.lazyPure fun _ => CheckImage.replaySidecar versionString f text)
            -- Its counts, whether or not the replay is accepted (a pass ran).
            if let some (name, ob) := ob then recordOutcomes ref name true ob
            match res with
            | .ok sc =>
              if let some p := sidecars.find? (·.note == sc.note) then
                die s!"lean-cc: -fvcc-frozen-record={f}: the AST record of the frozen unit {sc.replay.name} is given twice (also {p.file})"
              sidecars := sidecars.push sc
            | .error e => die s!"lean-cc: -fvcc-frozen-record={f}: {e}"
        for (r, _) in CheckImage.recordCounts extra do
          -- A frozen unit's note: bound to the AST record whose replay
          -- gives exactly it, as `--check-image --ast-record=` binds it.
          if frozenNote r then
            let fz ← match UnitRecord.decodeFrozen r with
              | .ok fz => pure fz
              | .error e => die s!"lean-cc: {out}: {e}"
            let some sc := sidecars.find? (·.note == fz)
              | die s!"lean-cc: {out}: the frozen unit {fz.root}/{fz.path} (tag {fz.tag}, hash {fz.hash}, PIE level {fz.pie}, optimisation level {optLevelName fz.level}, stack-clash setting {if fz.stackClash then "on" else "off"}) has no AST record among the -fvcc-frozen-record= files whose replay gives its note, so it cannot be checked (a frozen unit is replayed from its AST record, never from source; a stale record gives another tag or hash, a record compiled with another -fpie/-fPIE another PIE level, with another -O another optimisation level, with another -f[no-]stack-clash-protection another stack-clash setting): give its AST record with -fvcc-frozen-record="
            replayed := replayed.push { path := sc.replay.name, prog := sc.replay.unit, obj := sc.ob, record := r,
                                        pie := fz.pie, pic := 0, profile := sc.replay.profile, optLevel := fz.level,
                                        debugLines := false, debugPrefixMap := [] }
            continue
          let d ← match UnitRecord.decode r with
            | .ok d => pure d
            | .error e => die s!"lean-cc: {out}: {e}"
          -- Its counts, whether or not the image's object is its (a pass
          -- ran), recorded as soon as it compiled (`onCompiled`).
          match ← timed ref s!"replay:{d.path}" (CUnit.compileRecorded mkTempDir d (recordOutcomes ref d.path true) (scripts := some replayScripts)) with
          | .error e => die s!"lean-cc: {out}: the unit {d.path} (compiled in {d.cwd}) cannot be recompiled for the linked-image check: {e}"
          | .ok (p, obj, same) =>
            -- A unit that recompiles to other assembly than its object's
            -- is refused (PR 61's third review): the image holds the old
            -- object's bytes, and what the recompiled unit lacks (a
            -- definition removed since) would be taken for foreign code.
            unless same do
              die (CUnit.staleMessage out d)
            -- Recompiled under its record's profile and level, as `compileRecorded` does.
            replayed := replayed.push { path := d.path, prog := p, obj, record := r, pie := d.pie, pic := d.pic,
                                        profile := (CUnit.replayDriverOptions d).cProfile, optLevel := d.level,
                                        debugLines := (CUnit.replayDriverOptions d).codegen.debugLines,
                                        debugPrefixMap := (CUnit.replayDriverOptions d).codegen.debugPrefixMap }
        -- The replays' scripts removed after the loop (its stale-unit
        -- refusals aside), before the checks that follow it and the
        -- link's publication; a failure is the link's.
        replayScripts.cleanup
        let us := here ++ replayed.toList
        -- The debug-section read-back (D1b3b): each included input with
        -- source units' records, read from its own bytes (an archive's
        -- member's, `UnitRecord.ownerBytes`), against those records
        -- (`DebugRead.verdict`; exactly its units' for an input with one
        -- record), and the output: a link that removed the debug
        -- sections (`-Wl,--strip-debug`) is reported as delivering none.
        -- A frozen unit's note has no debug settings (frozen units are
        -- compiled at level 0) and is not a source record; every other
        -- record is decoded here, and one that does not decode is refused
        -- (the replayed ones were decoded above already; the units
        -- compiled in this invocation are decoded nowhere else).
        let mut expects : Std.HashMap String DebugRead.Expect := {}
        for u in us do
          if frozenNote u.record then continue
          match UnitRecord.decode u.record with
          | .ok d => expects := expects.insert u.record (DebugRead.expectOf d u.obj.asm.files)
          | .error e => die s!"lean-cc: {out}: the unit {u.path}'s record cannot be read for the debug-section check: {e}"
        for (n, rs) in ownerRecs do
          let es := rs.filterMap (expects.get? ·)
          if es.isEmpty then continue
          let some bytes ← UnitRecord.ownerBytes n
            | die s!"lean-cc: {out}: the link included {n}, which has lean-cc unit records, but its bytes cannot be read again for the debug-section check"
          match DebugRead.read bytes >>= (DebugRead.verdict n · es true (rs.length == 1)) with
          | .error e => die (if e.startsWith "lean-cc: " then e else s!"lean-cc: {n}: its debug sections cannot be read: {e}")
          | .ok _ => pure ()
        let allExp := expects.toList.map (·.2)
        if allExp.any (·.present) then
          -- Only the section headers: the output's other units' DWARF
          -- (a foreign compiler's forms) is not read here.
          match DebugRead.sections (← IO.FS.readBinFile path) (payloads := false) with
          | .ok secs =>
            unless secs.any (fun s => [".debug_info", ".debug_line", ".zdebug_info", ".zdebug_line"].contains s.name) do
              IO.eprintln s!"lean-cc: {out}: note: the image has no .debug_info or .debug_line section (the link removed them); its units' were checked in the link's inputs"
          | .error e => die s!"lean-cc: {out}: its section headers cannot be read: {e}"
        -- A shared object's units are all PIC (milestone 6, PIC PR 6b): a
        -- PIE or non-PIC unit's code may bind its calls to preemptible
        -- symbols or need text relocations.
        if o.shared then
          for u in us do
            unless CUnit.codeModelOf u.pie u.pic == .pic do
              die s!"lean-cc: {out}: -shared: the unit '{u.path}' was not compiled as PIC (-fpic or -fPIC); a shared object's units must all be"
        -- The freestanding startup calls `main` with no arguments: only
        -- `int main(void)` of a checked unit (PR 21's fifth review), decided
        -- before any way out of the check (PR 61's third review).
        if free then
          if let some e := CLinkCheck.mainProblem (us.map (·.prog)) then die s!"lean-cc: {out}: {e}"
        -- One tag per unit: two units with one tag (one file compiled
        -- twice) have ambiguous anchors. Over every unit, before the
        -- discards are read: the classification tells units apart by
        -- their anchors' names (#467's third review).
        if let some u := us.find? fun u => (us.filter (·.obj.tag == u.obj.tag)).length > 1 then
          die s!"lean-cc: {out}: two lean-cc units with the tag {u.obj.tag} ({", ".intercalate ((us.filter (·.obj.tag == u.obj.tag)).map (·.path))}): the same source compiled twice; their anchors would be ambiguous in the image"
        -- The units the link discarded whole (`--gc-sections`; issue
        -- #244) are no part of the checked program: each is named, by its
        -- record, on standard output, once per occurrence of its record in
        -- the image (two copies of one object), and the check runs over
        -- the others; a unit kept must be kept in every copy
        -- (`ImageCheck.copiesProblem`).
        -- A unit the link kept part of, or a link that seems to have
        -- discarded every unit, is refused, after the established
        -- discards are listed (`ImageCheck.discards`).
        let copies := outCounts
        -- A unit compiled in the invocation whose record is not in the
        -- image (a linker script discarded its note) is refused, as for a
        -- recorded input (#467's fifth review): its discard could not be
        -- listed by a record the image carries.
        if let some u := here.find? fun u => !copies.contains u.record then
          die s!"lean-cc: {out}: the unit {u.path}, compiled in this invocation, is linked but its unit record is not in the image (a linker script discarded it?), so the unit would not be checked; not supported"
        let (ds, ps) := CheckImage.discardFlags (← IO.FS.readBinFile path) (us.map fun u => CUnit.unitOfObj u.path u.obj)
          (us.map fun u => copies.getD u.record 1)
        let mut lines : Array String := #[]
        for (u, gone) in us.zip ds do
          if gone then
            let line ← match UnitRecord.decodeFrozen u.record, UnitRecord.decode u.record with
              | .ok fz, _ => pure (CheckImage.discardedFrozenLine out fz)
              | _, .ok d => pure (CheckImage.discardedLine out d)
              | _, .error e => die s!"lean-cc: {out}: {e}"
            lines := lines ++ (List.replicate (copies.getD u.record 1) (line ++ "\n")).toArray
        -- Written and flushed before the diagnostics of the checks that
        -- follow, and before the output
        -- is published (#467's fifth review).
        unless lines.isEmpty do CUnit.writeStdoutChecked (String.join lines.toList).toUTF8
        unless ps.isEmpty do
          die (String.intercalate "\n" (s!"lean-cc: {out}: the linked image does not match the compiled program:" :: ps.map fun p => s!"  {p}"))
        let us := ((us.zip ds).filter (!·.2)).map (·.1)
        -- No unit in the image (an archive of lean-cc's units of which the
        -- link took no member): nothing is checked, which
        -- `-fvcc-require-image-check` refuses (PR 61's first review).
        if us.isEmpty then
          if o.shared then
            die s!"lean-cc: {out}: -shared: the link included none of the lean-cc units its inputs carry (an archive of lean-cc's units of which it took no member?), so the shared object would not be checked; a checked shared object holds at least one lean-cc unit with code or data"
          if o.requireImageCheck then
            die s!"lean-cc: -fvcc-require-image-check: {out}: the link included none of the lean-cc units its inputs carry, so the linked-image check has no unit to check"
          notChecked.set (some "the link included none of the lean-cc units its inputs carry")
          return
        -- Units with no code or data (declarations alone) leave the check
        -- nothing to compare (PR 61's second review): not checked.
        let cus := us.map fun u => CUnit.unitOfObj u.path u.obj
        unless CUnit.hasCheckedBytes cus do
          if o.shared then
            die s!"lean-cc: {out}: -shared: the lean-cc units in the image have no code or data (declarations alone), so the linked-image check would compare nothing with the shared object; a checked shared object holds at least one lean-cc unit with code or data"
          if o.requireImageCheck then
            die s!"lean-cc: -fvcc-require-image-check: {out}: the lean-cc units in the image have no code or data (declarations alone), so the linked-image check would compare nothing with the image"
          notChecked.set (some "its lean-cc units have no code or data (declarations alone), so the check would compare nothing")
          return
        do
          -- The source units link (`C.Linked.WF`, a premise of the
          -- refinement theorem), checked by `CLinkCheck.wfCheck`
          -- (`wfCheck_sound`; `problem_eq_none`), which also refuses what
          -- `C.Linked.WF` cannot see (enumerated types in structures).
          -- Each unit with the profile it was compiled or replayed
          -- under (`Compiled.profile`), as `Main.srcOf` links them, so
          -- that the check sees their trailing-array levels
          -- (`C.Linked.WF.flexLevel`), named by their paths (and tags).
          if let some e := CLinkCheck.problem (us.map fun u => (u.profile, u.prog)) (us.map fun u => (u.path, u.obj.tag)) then
            die s!"lean-cc: {out}: the C units do not link: {e}"
          -- A link with our commons (`ourCommonNames`): the evidence the
          -- common-aware check reads (`CheckImage.commonInputs`), from
          -- this link's private map, its inputs read against the current
          -- directory, where the link ran (docs/design/COMMON-EVIDENCE.md,
          -- section 2), and each unit's replayed object, printed as it
          -- was compiled and assembled by the driver's assembler.
          -- In a dynamically linked non-PIE executable, the kept units'
          -- addresses of a function none of them defines with external
          -- linkage (`FnAddr.linkNoPieRefusal`), whatever code model they
          -- were compiled with (no -fno-pie or -fPIE compile refuses one);
          -- the image's kind is needed
          -- only when a kept unit takes such an address
          -- (`FnAddr.firstDeclaredAddr`).
          -- The staged image is read once when either needs it: the
          -- evidence, the non-PIE check, the disassembler's private copy
          -- and the verdict all read these bytes (`postLink`'s
          -- `snapshot`), as `--check-image` does, with no second read.
          let needCommons := !(VerifiedCC.Target.ImageCommons.ourCommonNames cus).isEmpty
          let needNoPie := !o.shared && us.any (fun u => (FnAddr.firstDeclaredAddr u.prog).isSome)
          let bytes? ← if needCommons || needNoPie then some <$> IO.FS.readBinFile path else pure none
          let snapshot := bytes?.map fun b => (b, mkTempDir)
          let commons ← match bytes? with
            | some b =>
              if needCommons then do
                let units := us.map fun u => (CUnit.unitOfObj u.path u.obj, CheckImage.ReplaySrc.record u.record u.obj)
                pure (some (← CheckImage.commonInputs units b (some mapText) none mkTempDir))
              else pure none
            | none => pure none
          if needNoPie then
            if let some b := bytes? then
              if CheckImage.dynamicNonPie b then
                if let some e := FnAddr.linkNoPieRefusal (us.map (·.prog)) then die e
          -- A function the units declare `T f();` whose contract
          -- `foreignOf` withholds and no prototype gives (issue #1437,
          -- `CUnit.unprotoMissing`), mentioned by the code or not.
          let miss := CUnit.unprotoMissing (us.map (·.prog)) (CUnit.foreignOf (us.map (·.prog)))
          unless miss.isEmpty do
            die (String.intercalate "\n" (s!"lean-cc: {out}: the linked image does not match the model ({miss.length} problems):" :: miss.map fun p => s!"  {p}"))
          -- The environment's return label: `__vcc_env_ret` (the driver's
          -- startup code), else `_start` (glibc's; `CheckImage.envRetFor`).
          let accepted ← timed ref "check-image" (CheckImage.postLink path
            (us.map fun u => CUnit.unitOfObj u.path u.obj) (CUnit.foreignOf (us.map (·.prog)))
            (iface := some (CUnit.ifaceOfTagged (us.map fun u => (u.prog, u.obj.tag))))
            (protos := CUnit.protosOfTagged (us.map fun u => (u.prog, u.obj.tag)))
            (envRet := if o.shared then some CheckImage.sharedEnvRet else none)
            (start := if o.shared then none else some CheckImage.defaultStart) (display := out) (commons := commons) (snapshot := snapshot))
          -- A shared object: each file with records is its units alone
          -- but for read-only call frame information, and the
          -- initialisers and finalisers are the CRT's
          -- (`CheckImage.sharedProvenanceProblems`).
          if o.shared then
            let rows ← match UnitRecord.mapRows mapText with
              | .ok rs => pure rs
              | .error e => die s!"lean-cc: {out}: the linker's map cannot be read: {e}"
            let ps ← CheckImage.sharedProvenance path (us.map fun u => CUnit.unitOfObj u.path u.obj)
              (CUnit.foreignOf (us.map (·.prog))) rows (fun n => !(recsOf.getD n []).isEmpty) (crtOwners[·]?)
            unless ps.isEmpty do
              die (String.intercalate "\n" (s!"lean-cc: {out}: the shared object is not one lean-cc checks:" :: ps.map fun p => s!"  {p}"))
          -- The freestanding startup's call reaches the checked main, not
          -- a wrapper or another definition (PR 21's seventh review).
          -- With our commons, on the image and model the check accepted,
          -- from the run that gave the verdict (`postLink` returns them for
          -- every passing link with commons; `Link.link`, which
          -- `checkStartCall` models with, has no common;
          -- docs/design/COMMON-EVIDENCE.md, section 5.7); without, as today.
          if free then
            match accepted with
            | some (f, L) =>
              if let some e := CheckImage.startCallProblemOf f L (CheckImage.envRetOf (.ok f) none (some CheckImage.defaultStart)) then
                die s!"lean-cc: {out}: {e}"
            | none =>
              CheckImage.checkStartCall path (us.map fun u => CUnit.unitOfObj u.path u.obj)
                (CUnit.foreignOf (us.map (·.prog))) out)
    -- A final link with no lean-cc unit checked is not checked: the driver
    -- says so (`-fvcc-require-image-check` refused it; PR 21's ninth and
    -- tenth reviews).
    if !o.dryRun then
      if let some why ← notChecked.get then
        IO.eprintln (uncheckedNote (o.output.getD "a.out") why)
      else if uncheckedFinalLink o && scanned.isEmpty then
        IO.eprintln (uncheckedFinalNote (o.output.getD "a.out"))
    -- The AST record, after the object it names (`astRecordRefusal?`
    -- admitted only `-c` of one C file to a named object).
    if let some f := o.astRecord then
      writeAstRecord o f (← units.get)
  finally
    let mut err : Option IO.Error := none
    try replayScripts.cleanup catch e => err := some e
    for d in (← scratchDirs.get).reverse do
      try IO.FS.removeDirAll d catch e => if err.isNone then err := some e
    if let some e := err then throw e

def main (args : List String) : IO UInt32 := do
  try
    let rsp ← IO.mkRef (#[] : Array String)
    let args ← expandResponse args (read := some rsp)
    -- `--check-image` and `--emit-unit` (Driver/CheckImage.lean), selected
    -- by the first argument only (so no option's value selects them).
    if CheckImage.wants args then return ← CheckImage.main mkTempDir pieLevelOf versionString args
    -- `--check-ast-record=REC OBJ` (Driver/AstRecord.lean), likewise.
    if args.head?.any (·.startsWith "--check-ast-record=") then return ← AstRecord.main versionString args
    -- `--compile-frozen ...` (`frozenMain`), likewise.
    if args.head? == some "--compile-frozen" then return ← frozenMain args.tail (← rsp.get).toList
    match parse args with
    | .error e => IO.eprintln e; return 1
    | .ok o =>
      -- The physical directory, read only where debug information names
      -- it (so `--version` works in a removed directory).
      let o ← if o.codegen.debugLines then pure { o with cwd := (← IO.currentDir).toString } else pure o
      if let some e := astRecordRefusal? o then IO.eprintln e; return 1
      if let some e := frozenRecordRefusal? o then IO.eprintln e; return 1
      if let some f := o.astRecord then
        -- The executable's digest is read through /proc/self (Linux): without
        -- it, refused before the compile, not after the object is written.
        unless ← System.FilePath.pathExists "/proc/self/exe" do
          IO.eprintln s!"lean-cc: -fvcc-ast-record={f}: /proc/self/exe is not available (no procfs mounted), so the record cannot name this lean-cc's executable digest; refused"
          return 1
        -- The record and the object named alike (`writableFile`: the real
        -- path of each one's directory, and its name): refused before anything is written, as GCC refuses an
        -- output named as an input. Other aliases (a hard link) are not
        -- followed (docs/DRIVER.md, *Inputs*).
        let out := o.output.getD ""
        let same := match ← writableFile f, ← writableFile out with
          | some a, some b => a == b
          | _, _ => false
        if same then
          IO.eprintln s!"lean-cc: -fvcc-ast-record={f}: the record and the object (-o) name one file"; return 1
        for (d, isRec) in [(o.output.getD "", false), (f, true)] do
          if let some e ← astRecordDestRefusal? d isRec then IO.eprintln e; return 1
      -- The host gcc's compile default, which lean-cc follows, read only
      -- when the invocation uses it (`Options.needsPieLevel`): for C the
      -- frontend compiles or checks without a code-model flag (#187's
      -- third and fourth reviews), not for the informational queries,
      -- which lean-cc answers itself (#187's first review). The link
      -- default is gcc's own: the driver adds no `-pie` or `-no-pie`
      -- (`hostLink`; #187's sixth review). Read in the build's `try`, so
      -- that its failure is reported in the time report too (#187's
      -- eighth review).
      let ref ← IO.mkRef ({} : Timing)
      try
        -- In the build's `try`, so that a host gcc that cannot give its
        -- version still gets the time report (#378's fourth review).
        if o.verbose || o.dryRun then verboseBanner versionString
        -- A pure linker query with C input links no image, so it is
        -- refused before the PIE probe runs (docs/DRIVER.md; #187's
        -- twenty-second review).
        if o.queries.isEmpty && o.needsPieLevel && !o.dryRun && !o.syntaxOnly && o.mode == .link &&
            !isPartialLink o && linkerQuery o then
          if let some e := linkRefusal o true then die e
        -- What C input refuses (an option the frontend cannot take, a
        -- macro prefix map) is refused before the PIE probe, which runs
        -- gcc: the build would refuse it anyway, so the frontend's
        -- diagnostic is the one given, and neither the PIE probe nor any
        -- build step runs for it (`-v`'s banner, which asks gcc for its
        -- version, comes before).
        -- A planning refusal first, as in `build`, whose planning
        -- refusals come before its preflight (`-c -o one.o a.c b.c`; a
        -- forwarded dependency output, `compileSteps`). `-fsyntax-only`
        -- plans no compile or link, so only its frontend refusals.
        if o.queries.isEmpty && o.needsPieLevel then
          let planErr := if o.syntaxOnly then none else
            match planBuild o hostCpp dryRunScratch with
            | .error e => some e
            | .ok _ => none
          let refusal := planErr <|> (match frontendOptions o with
            | .error r => some r
            | .ok _ => macroMapRefusal? o)
          if let some r := refusal then die r
        let o ← if o.queries.isEmpty && o.needsPieLevel then
            pure { o with hostPieLevel := (← pieLevelOf o) }
          else pure o
        driver ref o
      finally
        -- `-###` runs nothing, so it writes no time report either.
        if let some f := o.timeReport then
          unless o.dryRun do
            try writeTiming f args (← ref.get)
            catch e => IO.eprintln s!"lean-cc: {f}: the time report is not written: {e}"
      return 0
  catch e =>
    IO.eprintln (toString e)
    return 1
