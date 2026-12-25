/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import Driver.Frontend
import Driver.Flags
import Driver.Build
import Driver.CUnit
import Driver.DebugRead
import VerifiedCC.Compile.Pipeline

/-!
# `vcc-line-rows`: one C unit's assembly with its line rows

Milestone 11, D1b2 (docs/design/HARDENING.md, *D: debug information*).
`lean-cc -S -g` prints the same assembly before the unit note, which
the driver appends (D1b3a); this test tool
compiles with line rows (`Compile.Opts.debugLines`) and also without, so
that it can check that the rows change nothing else, and the rows can
be assembled and their decoded line table compared with GCC's
(tests/lines/run.sh, the `lines` area of tests/run.sh).

`lake exe vcc-line-rows [OPTION...] FILE.c OUT.s` takes some of
`lean-cc`'s compile options (the level, the code-model flags, `-std=`,
`-w`, and joined `-D`, `-U` and `-I`), resolves them as `lean-cc -S`
does (the host's PIE default when no code-model flag is given), elaborates
`FILE.c` (`Driver.frontendSliceFull`) and runs the compiler's pipeline
(`Compile.compileWith`'s stages) with line rows,
then writes the printed assembly to `OUT.s` (which must not be
`FILE.c`). It also checks, and fails otherwise:

* that the assembly without its `.file` and `.loc` lines is
  `compileUnit`'s, byte for byte, and the sections' model (their kinds,
  start labels, alignments and directives' sizes) is the same: the rows
  change nothing else;
* that no row repeats the current one (coalescing), and each function's
  first instruction has a row of its own;
* that each function's position table is the shape of its blocks
  (`Mx.Func.posAligned`) and `codePos` gives one position per directive
  of its code (`emitFunc`).

tests/lines/run.sh runs it over the intake's accepted programs, as well
as on its fixtures.

`lake exe vcc-line-rows --replay-file0 FILE.s` (D1b3b) reads the unit
record of `lean-cc -S`'s output `FILE.s` (`UnitRecord.notesOfAsm`),
replays it as a checked link does (`CUnit.compileRecorded`: the source
recompiled under the recorded settings) and prints the `.file 0` line
the driver puts before the printed program (`CUnit.file0Asm`, of the record: its
DWARF version, compilation directory, source path and maps, and of the
replayed object's file table), with nothing after it but a newline, or nothing when it appends
none. It fails if the record cannot be read or the replay does not give
the record's assembly. tests/debug/run.sh compares its output with
`FILE.s`'s own `.file 0` line: the line, outside the record's hash, is
reproduced by the replay from the recorded settings.

`lake exe vcc-line-rows --as-file-ent V CD NAME` (D2e0) prints the
DWARF 5 directory 0 and the file table entry the line-row check expects
GNU `as` 2.41 to write for the `.file` name `NAME` in the compilation
directory `CD` at DWARF version `V` (`DebugRead.asDir0`,
`DebugRead.asFileEnt`), one per line: the directory 0, then the entry's
directory (`0` for directory 0, else `d:` and its name), then its name.
The first line is the DWARF 5 directory 0 whatever `V` is (the harness
drops it under DWARF 4).
tests/debug/run.sh compares them with what `as` writes, over a table of
path shapes.

It is a test tool, not `lean-cc`: the driver reaches the compiler only
through `compileProgram` (scripts/main-compiler.txt).
-/

open VerifiedCC VerifiedCC.Compile VerifiedCC.Backend

namespace LineRows

/-- The prepared unit of `compileWith x64`'s stages that produce the
assembly (not its pass report). -/
def prepLines (o : Opts) (p : LeanCFrontend.Ast.Program) : Except CompileError X64.Mx.Unit := do
  let lc ← lower p
  checkLowered p lc
  let r := Opt.runPasses (Opt.passesAt Opt.schedule o.optLevel) (ssa (IR.Cfg.prune (linearise lc)))
  let g := IR.Cfg.prune r.1
  checkLinearised x64 g
  return X64.prepare (X64.selectFor o g)

/-- What the model of a section is made of: its kind, start label,
alignment, and its directives' sizes (the directives themselves are the
assembly's, compared byte for byte). -/
def secKey (s : X64.ObjSection) : Target.Link.SecKind × String × Nat × List Nat :=
  (s.kind, s.start, s.align, s.dirs.map (·.size))

/-- Each `.loc` line changes the current row, within a function (a line
ending in `:` that starts with neither `.` nor a tab is a function's
label): emission coalesces the rows. -/
def coalesced (asm : String) : Bool := Id.run do
  let mut cur := ""
  for l in asm.splitOn "\n" do
    if l.endsWith ":" && !l.startsWith "." && !l.startsWith "\t" then cur := ""
    if l.startsWith "\t.loc " then
      if l == cur then return false
      cur := l
  return true

/-- The functions whose first instruction has no row of its own: a row
between its label and it (an instruction is a line starting with a tab
and no `.`). -/
def noFirstRow (asm : String) : List String := Id.run do
  let mut out : Array String := #[]
  let mut fn : Option String := none
  let mut seen := false
  for l in asm.splitOn "\n" do
    if l.endsWith ":" && !l.startsWith "." && !l.startsWith "\t" && !l.startsWith "__vcc_" then
      fn := some l; seen := false
    else if l.startsWith "\t.loc " then seen := true
    else if l.startsWith "\t" && !l.startsWith "\t." then
      if let some f := fn then
        unless seen do out := out.push f
      fn := none
  return out.toList

/-- The assembly without its `.file` and `.loc` lines. -/
def dropRows (s : String) : String :=
  "\n".intercalate ((s.splitOn "\n").filter fun l => !(l.startsWith "\t.file " || l.startsWith "\t.loc "))

def usage : String := "usage: vcc-line-rows [OPTION...] FILE.c OUT.s"

def takes (a : String) : Bool :=
  a.startsWith "-O" || a.startsWith "-std=" || a == "-w" ||
    ["-fpie", "-fPIE", "-fpic", "-fPIC", "-fno-pie", "-fno-PIE", "-fno-pic", "-fno-PIC"].contains a ||
    ((a.startsWith "-D" || a.startsWith "-U" || a.startsWith "-I") && a.length > 2)

def main (args : List String) : IO UInt32 := do
  let some out := args.getLast? | throw (IO.userError usage)
  let rest := args.dropLast
  let some path := rest.getLast? | throw (IO.userError usage)
  if path.startsWith "-" then throw (IO.userError usage)
  for a in rest.dropLast do
    unless takes a do throw (IO.userError s!"vcc-line-rows: {a}: not an option it takes")
  let o ← match Driver.parse ("-S" :: rest) with
    | .ok o => pure o
    | .error e => throw (IO.userError e)
  let i ← match o.inputs.toList with
    | [i] => if i.lang == .c && i.path == path then pure i else throw (IO.userError s!"vcc-line-rows: {i.path}: not a C file")
    | _ => throw (IO.userError usage)
  -- The output is not the input (the same real path, or a hard link).
  if ← Driver.isOneOf out [path] then throw (IO.userError s!"vcc-line-rows: {out}: the input file")
  -- The frontend's refusals (such as `-std=c2x`) before the host's PIE
  -- probe, as `lean-cc`'s; its options are then read with the probe's level.
  if let .error e := Driver.frontendOptions o then throw (IO.userError e)
  let o ← if o.needsPieLevel then pure { o with hostPieLevel := (← Driver.pieLevelOf o) } else pure o
  if let some e := Driver.verifiedRefusal o.codegen i then throw (IO.userError e)
  let fo ← match Driver.frontendOptions o with
    | .ok f => pure f
    | .error e => throw (IO.userError e)
  let ik ← match ← Driver.frontendSliceFull fo i.path (macroMaps := Driver.macroPrefixMaps o.codegen.prefixMaps) with
    | .ok ik => pure ik
    | .error e => throw (IO.userError e)
  let opts : Opts := { unitTag := Driver.CUnit.uniqueTag [] (← Driver.CUnit.canonical i.path),
                       profile := { o.codegen.profile with std := o.cProfile.std },
                       codeModel := Driver.CUnit.codeModelOf o.pieLevel o.picLevel,
                       hiddenDefault := o.codegen.hidden, optLevel := o.codegen.optLevel, debugLines := true, debugPrefixMap := [] }
  let u ← match prepLines opts ik.unit with
    | .ok u => pure u
    | .error e => throw (IO.userError s!"vcc-line-rows: {reprStr e}")
  let obj ← match X64.emit opts u X64.place with
    | .ok obj => pure obj
    | .error e => throw (IO.userError s!"vcc-line-rows: {reprStr e}")
  let plain ← match compileUnit { opts with debugLines := false } ik.unit with
    | .ok obj => pure obj
    | .error e => throw (IO.userError s!"vcc-line-rows: compileUnit: {reprStr e}")
  let asm := obj.asm.print
  unless dropRows asm == plain.asm.print do
    throw (IO.userError "vcc-line-rows: the assembly without its rows is not compileUnit's")
  unless obj.sections.map secKey == plain.sections.map secKey do
    throw (IO.userError "vcc-line-rows: the sections' model differs with rows")
  unless coalesced asm do
    throw (IO.userError "vcc-line-rows: a row repeats the current one")
  unless (noFirstRow asm).isEmpty do
    throw (IO.userError s!"vcc-line-rows: functions whose first instruction has no row: {noFirstRow asm}")
  let fns := X64.funcNames u
  for (f, fi) in u.funcs.zipIdx do
    unless f.posAligned do
      throw (IO.userError s!"vcc-line-rows: {f.name.name}: its position table is not the shape of its blocks")
    unless (X64.codePos opts fns fi f (X64.place f)).length == (X64.emitFunc opts fns fi f (X64.place f)).length do
      throw (IO.userError s!"vcc-line-rows: {f.name.name}: not one position per directive of its code")
  Driver.CUnit.writeFileChecked out asm.toUTF8
  return 0

end LineRows

/-- `--replay-file0 FILE.s`: the `.file 0` line the replay of `FILE.s`'s
unit record gives (see the module documentation). -/
def replayFile0 (s : String) : IO UInt32 := do
  let notes := Driver.UnitRecord.notesOfAsm (← IO.FS.readFile s)
  let [n] := notes | throw (IO.userError s!"vcc-line-rows: {s}: {notes.length} unit records, not one")
  let r ← match Driver.UnitRecord.decode n with
    | .ok r => pure r
    | .error e => throw (IO.userError s!"vcc-line-rows: {s}: {e}")
  -- The driver's allocator, which resolves the temporary root first: the
  -- replay enters the recorded directory, so a relative one would be lost.
  let scratch : IO String := Driver.mkTempDir
  match ← Driver.CUnit.compileRecorded scratch r with
  | .error e => throw (IO.userError s!"vcc-line-rows: {s}: the replay: {e}")
  | .ok (_, ob, same) =>
    unless same do throw (IO.userError s!"vcc-line-rows: {s}: the replay gives other assembly than the record's")
    IO.print (Driver.CUnit.file0Asm r ob.asm.files)
    return 0

/-- `--as-file-ent V CD NAME`: the directory 0 and the file entry the
line-row check expects (see the module documentation). -/
def asFileEnt (v cd n : String) : IO UInt32 := do
  let some v := v.toNat? | throw (IO.userError s!"vcc-line-rows: --as-file-ent: the version {v} is not a number")
  let e := Driver.DebugRead.asFileEnt v cd n
  let dir := match e.dir with
    | none => "0"
    | some d => "d:" ++ d.getD "(not UTF-8)"
  IO.println (Driver.DebugRead.asDir0 cd)
  IO.println dir
  IO.println (e.name.getD "(not UTF-8)")
  return 0

def main (args : List String) : IO UInt32 := do
  try
    if let ["--replay-file0", s] := args then return ← replayFile0 s
    if let ["--as-file-ent", v, cd, n] := args then return ← asFileEnt v cd n
    if args.head? == some "--as-file-ent" then
      IO.eprintln "usage: vcc-line-rows --as-file-ent V CD NAME"; return 2
    if args.head? == some "--replay-file0" then
      IO.eprintln "usage: vcc-line-rows --replay-file0 FILE.s (one operand)"; return 2
    LineRows.main args
  catch e =>
    IO.eprintln (toString e)
    return 1
