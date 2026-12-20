/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import Driver.Frontend
import Driver.Flags
import Driver.Build
import Driver.CUnit
import VerifiedCC.Compile.Pipeline

/-!
# `vcc-line-rows`: one C unit's assembly with its line rows

Milestone 11, D1b2 (docs/design/HARDENING.md, *D: debug information*).
Until D1b3 accepts `-g`, nothing in `lean-cc` asks emission for line
rows (`Mx.Unit.lines`); this test tool does, so that the rows can be
assembled and their decoded line table compared with GCC's
(tests/lines/run.sh, the `lines` area of tests/run.sh).

`lake exe vcc-line-rows [OPTION...] FILE.c OUT.s` takes some of
`lean-cc`'s compile options (the level, the code-model flags, `-std=`,
`-w`, and joined `-D`, `-U` and `-I`), resolves them as `lean-cc -S`
does (the host's PIE default when no code-model flag is given), elaborates
`FILE.c` (`Driver.frontendSliceFull`) and runs the compiler's pipeline
(`Compile.compileWith`'s stages) with the selected unit's `lines` set,
then writes the printed assembly to `OUT.s`. It also checks, and fails
otherwise, that the assembly without its `.file` and `.loc` lines is
`compileUnit`'s, byte for byte: the rows change nothing else.

It is a test tool, not `lean-cc`: the driver reaches the compiler only
through `compileProgram` (scripts/main-compiler.txt).
-/

open VerifiedCC VerifiedCC.Compile VerifiedCC.Backend

namespace LineRows

/-- `compileWith x64`, with the selected unit's line rows asked for. -/
def compileLines (o : Opts) (p : LeanCFrontend.Ast.Program) : Except CompileError X64.Obj := do
  let lc ← lower p
  checkLowered p lc
  let r := Opt.runPasses (Opt.passesAt Opt.schedule o.optLevel) (ssa (linearise lc))
  checkLinearised x64 r.1
  X64.emit o (X64.prepare { X64.selectFor o r.1 with lines := true }) X64.place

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
                       hiddenDefault := o.codegen.hidden, optLevel := o.codegen.optLevel }
  let obj ← match compileLines opts ik.unit with
    | .ok obj => pure obj
    | .error e => throw (IO.userError s!"vcc-line-rows: {reprStr e}")
  let plain ← match compileUnit opts ik.unit with
    | .ok obj => pure obj
    | .error e => throw (IO.userError s!"vcc-line-rows: compileUnit: {reprStr e}")
  let asm := obj.asm.print
  unless dropRows asm == plain.asm.print do
    throw (IO.userError "vcc-line-rows: the assembly without its rows is not compileUnit's")
  Driver.CUnit.writeFileChecked out asm.toUTF8
  return 0

end LineRows

def main (args : List String) : IO UInt32 := do
  try LineRows.main args
  catch e =>
    IO.eprintln (toString e)
    return 1
