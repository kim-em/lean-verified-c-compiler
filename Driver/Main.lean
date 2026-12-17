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
  "the linked-image check runs on freestanding (-nostdlib) links.\n" ++
  "Target: x86_64-pc-linux-gnu. Assembler, linker and preprocessor: the host gcc.\n"

/-- Expand `@file` response files, recursively (GCC semantics: a missing
file leaves the argument as it is). A file that is already being expanded
(a cycle) is an error; there is no depth limit. -/
partial def expandResponse (args : List String) (active : List String := []) : IO (List String) := do
  let mut out := #[]
  for a in args do
    if a.startsWith "@" && a.length > 1 then
      let path := dropS a 1
      if ← System.FilePath.pathExists path then
        let real := (← IO.FS.realPath path).toString
        if active.contains real then die s!"lean-cc: response file '{path}' includes itself"
        let s ← IO.FS.readFile path
        out := out ++ (← expandResponse (splitResponse s).toList (real :: active))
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
  /-- The profile it was compiled under (`Codegen.profile`). -/
  profile : VerifiedCC.C.Profile := VerifiedCC.C.Profile.base
  /-- The effective PIE level it was compiled at (`Options.pieLevel`, or
  its unit record's); its code model is `CUnit.codeModelOf` of it. -/
  pie : Nat
  /-- The optimisation level it was compiled at (`Codegen.optLevel`, or
  the unit record's, `Record.level`, for a replayed unit): no default, so
  that every construction names it. -/
  optLevel : OptLevel

/-- Compile one compilable input to assembly text. `fo` are the
frontend's options for C inputs, or the reason they cannot be had (an
unsupported preprocessor flag), for a C input only; that reason is
reported before any step runs (`cPreflight`). The settings the verified
backend cannot honour were refused before anything ran (`verifiedRefusal`);
it honours all the others as it is. Each compiled unit is recorded in
`units`, for the linked-image check, and its assembly ends with its unit
record (`UnitRecord.noteAsm`, of `CUnit.recordOf` with the options `o`),
which every object made of it carries into the links it goes into. -/
def compileToAsm (ref : IO.Ref Timing) (units : IO.Ref (Array Compiled)) (o : Options)
    (fo : Except String LeanCFrontend.Options) (settings : Codegen) (i : Input) : IO String := do
  match i.lang with
  | .c => do
    -- The frontend reads a file; standard input was consumed by the host
    -- preprocessor where a dependency file, -save-temps or -H asked for it.
    if i.path == "-" then
      die "lean-cc: -: C from standard input is not supported yet (lean-c-frontend reads its input from a file)"
    let fo ← match fo with
      | .ok f => pure f
      | .error e => die e
    let ik ← checkC ref fo i (macroPrefixMaps o.codegen.prefixMaps)
    let p := ik.unit
    let tag := CUnit.uniqueTag ((← units.get).toList.map (·.obj.tag)) (← CUnit.canonical i.path)
    -- The object and its printed text, from one pure function
    -- (`CUnit.emitText`, `emitText_eq`): compiled and printed together.
    match ← timed ref s!"compileUnit:{i.path}" (IO.lazyPure fun _ => CUnit.emitText i.path tag settings.profile o.pieLevel settings.optLevel p) with
    | .ok (obj, asm) =>
      let r := (← CUnit.recordOf i.path o settings.optLevel tag asm).encode
      -- The intake and the assembly are kept only for an AST record.
      let rec_ := o.astRecord.isSome
      units.modify (·.push { path := i.path, prog := p, obj, record := r, intake := if rec_ then some ik else none,
                             asm := if rec_ then asm else "", profile := settings.profile, pie := o.pieLevel,
                             optLevel := settings.optLevel })
      return asm ++ UnitRecord.noteAsm r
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
probes). -/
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


/-- The identity of the file at `path` (device, inode, size and
modification time), if there is one: whether a link wrote it. -/
def fileStamp (path : String) : IO (Option String) := do
  let out ← IO.Process.output { cmd := "stat", args := #["-L", "-c", "%d:%i:%s:%y", "--", path] }
  return if out.exitCode == 0 then some out.stdout else none

/-- The files the replay of the record `r` reads (`CUnit.compileRecorded`):
the source and the headers its preprocessing reads, as the frontend's own
preprocessing command lists them (`CUnit.replayDeps`, with the record's
options validated first), read from the driver's directory, each one a
file there is; or why they cannot be had (the record's options are not ones the frontend takes, its
preprocessing fails), when the replay cannot run either. -/
def recordedReads (r : UnitRecord.Record) : IO (Except String (List String)) := do
  match ← CUnit.replayDeps mkTempDir r with
  | .error e => return .error e
  | .ok deps =>
    let fs := (CUnit.underCwd r.cwd r.path :: (makePrereqs deps).map (CUnit.underCwd r.cwd)).eraseDups
    -- Each must be a file there is (PR 61's fourth review): a name the
    -- dependency output spells otherwise is not one the alias checks
    -- could compare.
    for f in fs do
      unless ← System.FilePath.pathExists f do
        return .error s!"its preprocessing reads '{f}', which is no file the driver can find (a name the dependency output cannot spell), so it cannot be checked not to be a write of this build; not supported"
    return .ok fs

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
real path, which must be stable, `stableDir`) a
private directory is made under a fresh name (`mkdir -m 0700`, checked
`privateStaging`), the record written to a new file in it
(`.writeNew`) through that one handle and flushed (an error writing or
flushing refuses), synchronised (`sync FILE`, which must succeed) and
read back exactly, the destination checked again
(`astRecordDestRefusal?`), and the file renamed over `f`; then the
directory is removed. No other user can open or replace the file before
the rename. The record is a new file, as GNU ld's output is: its mode is
that of a file created there (the umask, or the directory's default
access control list), whatever an existing `f`'s. On a failure what was
made is removed, if the directory is still the one made, and the
compile fails. -/
def publishAstRecord (f text : String) : IO Unit := do
  let fp := System.FilePath.mk f
  let dir := (fp.parent.map (·.toString)).getD ""
  let dir := if dir.isEmpty then "." else dir
  -- By its real path, which must be stable: no other user can rename or
  -- remove entries on the way to the private directory (`stableDir`).
  let dir ← match ← stableDir dir with
    | .ok r => pure r
    | .error why => die s!"lean-cc: -fvcc-ast-record={f}: an AST record is published only into a directory along whose real path no other user can rename or remove entries, and {why}; refused (docs/DRIVER.md, *The threat model*)"
  let some base := fp.fileName | die s!"lean-cc: -fvcc-ast-record={f}: the name names no file"
  let dest := (System.FilePath.mk dir / base).toString
  let euid ← effectiveUid
  let mut made : Option (String × EntryInfo) := none
  for _ in [0:64] do
    let pd := (System.FilePath.mk dir / (← freshName)).toString
    let r ← IO.Process.output { cmd := "mkdir", args := #["-m", "0700", "--", pd], env := #[("LC_ALL", some "C")] }
    if r.exitCode != 0 then
      if (← entryInfo pd).isSome then continue
      die s!"lean-cc: -fvcc-ast-record={f}: cannot create a private directory in {dir}: {r.stderr.trimAscii}"
    let some e ← entryInfo pd | die s!"lean-cc: -fvcc-ast-record={f}: the private directory {pd} is gone"
    unless privateStaging euid e do
      try IO.FS.removeDir pd catch _ => pure ()
      die s!"lean-cc: -fvcc-ast-record={f}: {pd} was not made private to this user"
    made := some (pd, e)
    break
  let some (pd, pid) := made | die s!"lean-cc: -fvcc-ast-record={f}: no fresh name for a private directory in {dir}"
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
  let ours ← try pure ((← entryInfo pd) == some pid) catch _ => pure false
  if ours then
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
    unitDocument := doc, opts := { unitTag := u.obj.tag, profile := u.profile, codeModel := CUnit.codeModelOf u.pie,
                                   optLevel := u.optLevel },
    tagPath := note.canonical, codegen := o.codegen, pieLevel := o.pieLevel,
    object := bytes, asm := u.asm, note }
  let text ← match AstRecord.encode src with
    | .ok text => pure text
    | .error e => die s!"lean-cc: -fvcc-ast-record={f}: {e}"
  publishAstRecord f text

def driver (ref : IO.Ref Timing) (o : Options) : IO Unit := do
  -- Informational queries are answered and nothing is compiled, as in GCC.
  if !o.queries.isEmpty then
    for q in o.queries do answerQuery versionBanner versionString o q
    return
  -- A refusal here comes before any read is known: no time report then
  -- (Codex round 13 on PR #155: `-o` naming the input, the report a header).
  let known := (← ref.get).readsKnown
  ref.modify fun t => { t with readsKnown := false }
  checkOutputNotInput o
  ref.modify fun t => { t with readsKnown := known }
  if o.mode == .preprocess || o.depsOnly then return (← preprocess ref o)
  let ins := o.inputs
  -- The frontend's options are needed only for C inputs; a mapping error
  -- (an unsupported preprocessor flag) is reported only if there is one.
  let fo := frontendOptions o
  -- `-fsyntax-only`, as in GCC: check the C inputs, produce nothing.
  if o.syntaxOnly then
    -- A refusal below comes before the check's reads are known: no time
    -- report then (`Timing.readsKnown`; Codex round 10 on PR #155).
    ref.modify fun t => { t with readsKnown := false }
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
    -- The files the check reads (a header too) are not known without a
    -- second preprocessing pass, so a time report could be written over
    -- one (Codex rounds 11 and 12 on PR #155).
    if o.timeReport.isSome then
      die "lean-cc: '--time-report' is not supported with -fsyntax-only (the files the check reads, which the report must not replace, are not known)"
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
      | .ok _ => pure ()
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
  -- The files the pre-scan read are reads of the build from here on, so
  -- a time report naming one is not written though the link is refused
  -- next (Codex round 6 on PR 61: then `-pie` under
  -- `-fvcc-require-image-check`; now `-static`), and none is written if the scan itself
  -- fails (`recordScan`; Codex round 1 on PR #128).
  let pre ← if finalLink && !o.dryRun then recordScan ref (fun p : UnitRecord.Prescan => p.files) (UnitRecord.prescan o (isFreestanding o))
    else pure {}
  let scanned := pre.found
  if o.dryRun && uncheckedFinalLink o then
    -- `-###` reads no input, so whether the link has records is not
    -- known: the decision is conditional (PR 61's first review).
    match linkRefusal o false, linkRefusal o true with
    | some e, some _ => die e
    | r0, r1 =>
      IO.eprintln "lean-cc: note: -###: the inputs are not read for lean-cc's unit records, so this plan is conditional: with records in them, the link gets the linked-image check and its link flags, which the plan does not show"
      if let some e := r0 then IO.eprintln s!"lean-cc: note: -###: without records, the link would be refused: {e}"
      if let some e := r1 then IO.eprintln s!"lean-cc: note: -###: with records, the link would be refused: {e}"
  else if let some e := linkRefusal o (!scanned.isEmpty) then die e
  let scannedRecs := scanned.map (·.record)
  let units ← IO.mkRef (#[] : Array Compiled)
  -- A partial link (`-r`) of C is an object: no startup code, no C
  -- library flags and no linked-image check (`isPartialLink`).
  let exe := finalLink && (o.inputs.any (·.lang == .c) || !scanned.isEmpty)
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
  -- only after every check has passed, so that the user's map cannot
  -- replace a file the check reads before the check knows it (PR 61's
  -- third review: a header of an archive member). A map on standard
  -- output replaces the file (GNU ld), so it cannot be read.
  let ld := ldArgs o.items
  let userMap := (ld.filterMap fun a => match a with
    | .opt s (some v) _ => if s.slotName == "map" then some v else none
    | _ => none).getLast?
  -- Only a link the check reads the map of gets the private one (PR 61's
  -- fourth review): one outside its scope keeps the user's map as asked.
  let readsMap := exe && unchecked.isNone && !o.dryRun
  if readsMap then
    if ld.any (fun a => ["-M", "-print-map", "--print-map"].contains (a.name?.getD "")) || userMap == some "-" then
      die "lean-cc: a checked link reads the linker's map to know which inputs it included; a map printed on standard output (-Wl,-M, --print-map, -Map=-) is not supported with it; name a map file (-Wl,-Map=FILE)"
    -- ld 2.39 reads no `%` in a map's name, newer ones replace it by the
    -- output's: which file that is cannot be told.
    if userMap.any (·.contains '%') then
      die "lean-cc: a checked link writes the linker's map where the user's -Map names it after the checks; a map name with '%' is not supported with it"
  -- What compiling C is known to refuse, refused before the startup
  -- object is assembled and before any scratch directory is made
  -- (`cPreflight` runs again in `build`).
  -- Before the alias checks, so a refusal here writes no time report
  -- (`Timing.readsKnown`; Codex round 9 on PR #155: `--time-report=x.c`
  -- over the source refused for a prefix map).
  if free then
    let known := (← ref.get).readsKnown
    ref.modify fun t => { t with readsKnown := false }
    cPreflight o fo
    ref.modify fun t => { t with readsKnown := known }
  let mapDir ← if readsMap then some <$> mkTempDir else pure none
  let mapFile := mapDir.map (· ++ "/link.map")
  -- Where the user's map goes (ld writes a map given a directory into
  -- it, named after the output): a write of the build, checked as the
  -- others are (`build`'s `deferred`).
  let userMapDest ← match userMap, mapFile with
    | some um, some _ =>
      if um.endsWith "/" || (← System.FilePath.isDir um) then
        pure (some (System.FilePath.mk um / (((System.FilePath.mk (o.output.getD "a.out")).fileName.getD "a.out") ++ ".map")).toString)
      else pure (some um)
    | _, _ => pure none
  -- Archive members' headers are known only after the link: an output of
  -- the build that exists already and is written before then (a
  -- dependency file, -save-temps' files) cannot be checked against them
  -- before it is written, so it is refused when the link may include
  -- such members (PR 61's third review). The user's map is deferred, and
  -- the time report is written last, against everything found read.
  let memberRecords := exe && unchecked.isNone && scanned.any (·.member)
  let auxWrites (ws : List String) : IO Unit := do
    if memberRecords then
      for w in ws do
        die s!"lean-cc: '{w}' exists already and this build writes it before its link, which may include archive members of lean-cc units whose headers are known only after it runs, so it cannot be checked not to be one of them; not supported (remove '{w}' first, or link without those archive members' records)"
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
  try
    let o ← if free then do
        let start := (startDir.getD dryRunScratch) ++ "/vcc-start.o"
        if let some d := startDir then
          IO.FS.writeFile (d ++ "/vcc-start.s") startupAsm
          timed ref "host:assemble-startup" (runOrDie "gcc" #["-c", "-x", "assembler", d ++ "/vcc-start.s", "-o", start])
        pure (freestandingLink o start)
      else if exe then pure (hostLink o)
      else pure o
    let o := match mapDir with
      | some d => { o with items := o.items ++ #[.arg "-Xlinker", .arg ("-Map=" ++ d ++ "/link.map")] }
      | none => o
    -- The sources and headers the check recompiles from the records are
    -- read by this build: no write may be one of them (PR 61's first
    -- review). Before the link, those of the objects it names, which it
    -- always includes: their records' options validated (`recordedReads`;
    -- a record whose options the frontend does not take refuses the
    -- link), and of archive members, which it may not include, the
    -- recorded sources only, with nothing run for them (their headers are
    -- checked after the link, for the members it included; PR 61's
    -- second review). A link outside the check's scope replays nothing.
    -- And every file the pre-scan read as an input (a library `-l`
    -- found, a thin archive's member; PR 61's fifth review), compared by
    -- file identity as the others are (`refuseOverwrites`).
    let replayReads : IO (List String) := do
      if unchecked.isSome then return pre.files
      let mut fs : List String := pre.files
      for f in scanned.eraseDups do
        match UnitRecord.decode f.record with
        | .error e => if !f.member then die s!"lean-cc: {e}"
        | .ok d =>
          -- Each file found read is kept at once (PR 61's fourth review),
          -- though a later probe fails (the time report is not written
          -- then either, `Timing.readsKnown`).
          if f.member then
            fs := fs ++ [CUnit.underCwd d.cwd d.path]
            ref.modify fun t => { t with reads := t.reads.push (CUnit.underCwd d.cwd d.path) }
          else match ← recordedReads d with
            | .ok rs =>
              fs := fs ++ rs
              ref.modify fun t => { t with reads := t.reads ++ rs.toArray }
            | .error e => die s!"lean-cc: the unit {d.path} (compiled in {d.cwd}) cannot be recompiled for the linked-image check: {e}"
      return fs
    -- The executable is linked to a staging path and published only after
    -- the check passes (`build`'s `stage`); a link the check will not read
    -- (`unchecked`) is not staged, so the restrictions of staging
    -- (`checkStagedLink`) do not apply to it (PR 21's eleventh review).
    build ref o (compileToAsm ref units o fo) verifiedRefusal (preflight := cPreflight o fo)
      (stage := staged)
      -- The AST record is written after the build too (`writeAstRecord`).
      -- It is checked against the build's writes, not its reads: it
      -- replaces only a file with the record prefix (`astRecordDestRefusal?`), and
      -- not one the frontend read (`writeAstRecord`, `Intake.reads`).
      (extraReads := replayReads) (auxWrites := auxWrites) (deferred := userMapDest.toList)
      (deferredUnread := o.astRecord.toList)
      -- The members' headers are found only after the link: until then
      -- the reads are not all known (PR 61's fifth review).
      (readsAfterLink := memberRecords)
      -- Every check passed: the user's map is copied out, before the
      -- output is published (PR 61's fourth review: a map that cannot be
      -- written leaves an existing output as it was).
      (beforePublish := do
        if let (some dest, some mf) := (userMapDest, mapFile) then
          IO.FS.writeBinFile dest (← IO.FS.readBinFile mf))
      (postLink := fun path out checkReads => do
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
          let what := match UnitRecord.decode r with
            | .ok d => d.path
            | .error e => e
          die s!"lean-cc: {out}: the link put a lean-cc unit ({what}) into the image that the driver did not find in its inputs before the link, so it was not linked to be checked; name the object or archive that holds it on the command line, or link its .c source here"
        if !exe then return
        -- A link outside the check's scope replays and checks nothing
        -- (PR 61's second review): it gets the note, and
        -- `-fvcc-require-image-check` refused it before it ran.
        if let some why := unchecked then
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
        for (n, rs) in ← UnitRecord.ownersRecords owners (!scannedRecs.isEmpty || !here.isEmpty) do
          for r in rs do
            unless outRecs.contains r do
              let what := match UnitRecord.decode r with
                | .ok d => d.path
                | .error e => e
              die s!"lean-cc: {out}: the link included {n}, a lean-cc unit ({what}), but its unit record is not in the image (a linker script discarded it?), so the unit would not be checked; not supported"
        -- A shared library the link loaded (named by a linker script's
        -- `INPUT`, which the pre-scan does not read) keeps its notes out
        -- of the image: one with records is refused, as when it is named
        -- (`prescan`), and a loaded file that cannot be found refuses the
        -- link (PR 61's fourth review), but for GCC's LTO partitions,
        -- which it removes before it returns, in a link with LTO bytecode
        -- among its inputs (PR 61's fifth review): foreign code, as
        -- lean-cc's objects are never LTO bytecode.
        let tmp ← UnitRecord.gccTempDir
        for l in UnitRecord.mapLoads mapText do
          unless ← System.FilePath.pathExists l do
            if pre.lto && UnitRecord.isLtransTemp tmp l then continue
            die s!"lean-cc: {out}: the linker's map says it loaded '{l}', which is no file the driver can find, so whether it is a shared library with lean-cc's units cannot be known; not supported for a checked link"
          if ← System.FilePath.isDir l then continue
          if ← UnitRecord.sharedWithRecords l then
            die s!"lean-cc: {l}: a shared library with lean-cc's units (loaded by the link, from a linker script): lean-cc makes no shared objects (milestone 6), so a link with one is outside the profile"
        -- The sources and headers of the archive members the link included
        -- are read by the replay: no write of the build may be one of
        -- them (before the link, only their sources were known).
        ref.modify fun t => { t with readsKnown := false }
        let mut memberReads : List String := []
        for r in extra.eraseDups do
          unless scanned.any fun f => f.record == r && !f.member do
            match UnitRecord.decode r with
            | .error e => die s!"lean-cc: {out}: {e}"
            | .ok d =>
              match ← recordedReads d with
              | .ok rs =>
                memberReads := memberReads ++ rs
                ref.modify fun t => { t with reads := t.reads ++ rs.toArray }
              | .error e => die s!"lean-cc: {out}: the unit {d.path} (compiled in {d.cwd}) cannot be recompiled for the linked-image check: {e}"
        checkReads memberReads
        -- The recorded units, recompiled as they were compiled
        -- (`CUnit.compileRecorded`).
        let mut replayed : Array Compiled := #[]
        for r in extra.eraseDups do
          let d ← match UnitRecord.decode r with
            | .ok d => pure d
            | .error e => die s!"lean-cc: {out}: {e}"
          match ← timed ref s!"replay:{d.path}" (CUnit.compileRecorded mkTempDir d) with
          | .error e => die s!"lean-cc: {out}: the unit {d.path} (compiled in {d.cwd}) cannot be recompiled for the linked-image check: {e}"
          | .ok (p, obj, same) =>
            -- A unit that recompiles to other assembly than its object's
            -- is refused (PR 61's third review): the image holds the old
            -- object's bytes, and what the recompiled unit lacks (a
            -- definition removed since) would be taken for foreign code.
            unless same do
              die (CUnit.staleMessage out d)
            replayed := replayed.push { path := d.path, prog := p, obj, record := r, pie := d.pie, optLevel := d.level }
        let us := here ++ replayed.toList
        -- The freestanding startup calls `main` with no arguments: only
        -- `int main(void)` of a checked unit (PR 21's fifth review), decided
        -- before any way out of the check (PR 61's third review).
        if free then
          if let some e := CLinkCheck.mainProblem (us.map (·.prog)) then die s!"lean-cc: {out}: {e}"
        -- No unit in the image (an archive of lean-cc's units of which the
        -- link took no member): nothing is checked, which
        -- `-fvcc-require-image-check` refuses (PR 61's first review).
        if us.isEmpty then
          if o.requireImageCheck then
            die s!"lean-cc: -fvcc-require-image-check: {out}: the link included none of the lean-cc units its inputs carry, so the linked-image check has no unit to check"
          notChecked.set (some "the link included none of the lean-cc units its inputs carry")
          return
        -- Units with no code or data (declarations alone) leave the check
        -- nothing to compare (PR 61's second review): not checked.
        let cus := us.map fun u => CUnit.unitOfObj u.path u.obj
        unless CUnit.hasCheckedBytes cus do
          if o.requireImageCheck then
            die s!"lean-cc: -fvcc-require-image-check: {out}: the lean-cc units in the image have no code or data (declarations alone), so the linked-image check would compare nothing with the image"
          notChecked.set (some "its lean-cc units have no code or data (declarations alone), so the check would compare nothing")
          return
        -- One tag per unit: two units with one tag (one file compiled
        -- twice) have ambiguous anchors.
        if let some u := us.find? fun u => (us.filter (·.obj.tag == u.obj.tag)).length > 1 then
          die s!"lean-cc: {out}: two lean-cc units with the tag {u.obj.tag} ({", ".intercalate ((us.filter (·.obj.tag == u.obj.tag)).map (·.path))}): the same source compiled twice; their anchors would be ambiguous in the image"
        do
          -- The source units link (`C.Linked.WF`, a premise of the
          -- refinement theorem), checked by `CLinkCheck.wfCheck`
          -- (`wfCheck_sound`; `problem_eq_none`), which also refuses what
          -- `C.Linked.WF` cannot see (enumerated types in structures).
          if let some e := CLinkCheck.problem (us.map (·.prog)) then
            die s!"lean-cc: {out}: the C units do not link: {e}"
          -- The environment's return label: `__vcc_env_ret` (the driver's
          -- startup code), else `_start` (glibc's; `CheckImage.envRetFor`).
          timed ref "check-image" (CheckImage.postLink path
            (us.map fun u => CUnit.unitOfObj u.path u.obj) (CUnit.foreignOf (us.map (·.prog)))
            (iface := some (CUnit.ifaceOfTagged (us.map fun u => (u.prog, u.obj.tag)))) (display := out))
          -- The freestanding startup's call reaches the checked main, not
          -- a wrapper or another definition (PR 21's seventh review).
          if free then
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
    if let some d := startDir then IO.FS.removeDirAll d
    if let some d := mapDir then IO.FS.removeDirAll d

def main (args : List String) : IO UInt32 := do
  try
    let args ← expandResponse args
    -- `--check-image` and `--emit-unit` (Driver/CheckImage.lean), selected
    -- by the first argument only (so no option's value selects them).
    if CheckImage.wants args then return ← CheckImage.main mkTempDir pieLevelOf isOneOf args
    -- `--check-ast-record=REC OBJ` (Driver/AstRecord.lean), likewise.
    if args.head?.any (·.startsWith "--check-ast-record=") then return ← AstRecord.main versionString args
    match parse args with
    | .error e => IO.eprintln e; return 1
    | .ok o =>
      if let some e := astRecordRefusal? o then IO.eprintln e; return 1
      if let some f := o.astRecord then
        -- The executable's digest is read through /proc/self (Linux): without
        -- it, refused before the compile, not after the object is written.
        unless ← System.FilePath.pathExists "/proc/self/exe" do
          IO.eprintln s!"lean-cc: -fvcc-ast-record={f}: /proc/self/exe is not available (no procfs mounted), so the record cannot name this lean-cc's executable digest; refused"
          return 1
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
      if o.verbose || o.dryRun then verboseBanner versionString
      let ref ← IO.mkRef ({} : Timing)
      -- The time report is written after the build, whatever its outcome:
      -- at the output, it would change the output after a failed check
      -- (PR 21's sixth review), so it is refused before anything runs.
      if let some f := o.timeReport then
        if !o.dryRun && (o.output.isSome || o.mode == .link) && (← samePath f (o.output.getD "a.out")) then
          IO.eprintln s!"lean-cc: {o.output.getD "a.out"}: the build also writes '{f}' there (an auxiliary output aliasing the output: the time report); it is refused"
          return 1
      try
        -- A pure linker query with C input links no image, so it is
        -- refused before the probes run (docs/DRIVER.md; #187's
        -- twenty-second review); the files the build reads are not known
        -- then, so no time report is written.
        if o.queries.isEmpty && o.needsPieLevel && !o.dryRun && !o.syntaxOnly && o.mode == .link &&
            !isPartialLink o && linkerQuery o then
          if let some e := linkRefusal o true then
            ref.modify fun t => { t with readsKnown := false }
            die e
        -- What C input refuses (an option the frontend cannot take, a
        -- macro prefix map) is refused before the probes, which run gcc
        -- and need a scratch directory: the build would refuse it anyway
        -- (an unwritable TMPDIR is then no failure of its own,
        -- `tests/driver/flags.sh`). No reads are known then.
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
          if let some r := refusal then
            ref.modify fun t => { t with readsKnown := false }
            die r
        let o ← if o.queries.isEmpty && o.needsPieLevel then
            try
              let (n, rs) ← pieLevelOf o
              -- The headers the probes read are reads of the build
              -- (#187's nineteenth review).
              ref.modify fun t => { t with reads := t.reads ++ rs.toArray }
              pure { o with hostPieLevel := n, probeReads := rs.toArray }
            catch e =>
              -- The build's reads are not known yet (its inputs'
              -- headers were not scanned), so the time report, which
              -- could land on one of them, is not written (#187's ninth
              -- and tenth reviews; `Timing.readsKnown`).
              ref.modify fun t => { t with readsKnown := false }
              if let some f := o.timeReport then
                unless o.dryRun do
                  IO.eprintln s!"lean-cc: {f}: the time report is not written: the host gcc's compile default could not be read or was refused, so the files the build reads are not known"
              throw e
          else pure o
        driver ref o
      finally
        -- `-###` runs nothing, so it writes no time report either.
        if let some f := o.timeReport then
          -- Not over a file the build was found to read (PR 61's third
          -- review: the check refused the build for it, or would have),
          -- nor where it aliases the output as `build` resolved it
          -- (`timeReportAllowed`; PR #74's first review).
          unless o.dryRun do
            if (← ref.get).readsKnown then
              unless ← isOneOf f (← ref.get).reads.toList do
                if ← timeReportAllowed f (← ref.get) then
                  -- Checked again on the file opened (issue #82).
                  let t ← ref.get
                  if let some why ← writeTiming f args t (forbidden := t.output.toList ++ t.reads.toList) then
                    IO.eprintln s!"lean-cc: {f}: the time report is not written: {why}"
                else IO.eprintln s!"lean-cc: {f}: the time report is not written: it names the output"
      return 0
  catch e =>
    IO.eprintln (toString e)
    return 1
