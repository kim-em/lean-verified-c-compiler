/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import Driver.Args
import LeanCFrontend.Frontend
import VerifiedCC.Frontend.Slice1

/-!
# C input through `lean-c-frontend`

A `.c` input is preprocessed, parsed and elaborated by `lean-c-frontend`
(`LeanCFrontend.elaborateFile`, with the host `gcc` as its external
preprocessor), and the elaborated program is then checked against the
first slice (`VerifiedCC.Frontend.Slice1.check`).

A constant expression whose signed arithmetic overflows (the frontend's
warning `const.overflow`) violates the constraint of C11 6.6p4. The
frontend folds it modulo `2 ^ width`, so the elaborated program, an
`int x = 2147483647 + 1;` holding `intConst (-2147483648)`, no longer
shows the overflow to the semantics (`InitExprsOK`): `lean-cc` rejects
the file instead, with or without `-w`. (A warning inside a system header
is dropped by the frontend, so an overflow there is not seen: a known
restriction, docs/C-SEMANTICS.md.)

The preprocessor arguments that reach the frontend are mapped to its
options: `-I`, `-D`, `-U`, `-include` and `-std=`; `-w` suppresses its
warnings. `-Werror` (and `-Werror=…`, `-pedantic-errors`), which would
make warnings errors, is rejected with C input: the frontend cannot apply
it. So is `-ffreestanding`, which changes the standard macro
`__STDC_HOSTED__` that the frontend predefines as `1`. Any other preprocessor argument (`-isystem`, `-iquote`,
`-idirafter`, `-imacros`, `-Wp,`, `-Xpreprocessor`) is rejected with C
input until the frontend supports it, rather than dropped. The dependency
options (`-MD`, `-MMD`, `-MF`, ...), `-save-temps` and `-H` are carried
out by the host preprocessor in a step of their own (`Driver/Build.lean`),
the frontend still reading the C source; with `-fsyntax-only`, which
writes nothing, the dependency options and `-save-temps` are refused
(`Driver/Main.lean`). Flags that only
change the host compiler's own predefined macros (`-O…`, `-fpie`, ...) do
not reach the frontend, whose predefined macros are its own
(`docs/PREPROCESSING.md` of `lean-c-frontend`).
-/

namespace Driver

open LeanCFrontend

/-- The frontend's options for the C inputs of `o`. -/
def frontendOptions (o : Options) : Except String LeanCFrontend.Options := do
  let dialect ← match o.std with
    | none => pure Dialect.default
    | some s => match Dialect.parse? s with
      | some d => pure d
      | none => throw s!"lean-cc: '-std={s}' is not supported with C input by lean-c-frontend (it accepts c11, c17, c23 and their gnu forms)"
  let noWarnings := o.cppFlags.contains "-w"
  -- The frontend has no option making warnings errors; refuse the flags
  -- that would, rather than report success where GCC fails.
  if let some a := o.cppFlags.find? fun a => a == "-Werror" || a.startsWith "-Werror=" || a == "-pedantic-errors"
      || a == "--pedantic-errors" then
    throw s!"lean-cc: '{a}' is not supported with C input yet (lean-c-frontend cannot make warnings errors)"
  -- `-ffreestanding` asks for a freestanding implementation, which
  -- `__STDC_HOSTED__` (C17 6.10.8.1) reports; the frontend's predefined
  -- macros are a hosted implementation's, so the slice would be checked
  -- for another translation unit than the one asked for.
  if o.codegen.freestanding then
    throw (rejectMsg "-ffreestanding" "lean-c-frontend predefines __STDC_HOSTED__ as 1 (a hosted implementation), so C input would be checked as another translation unit than -ffreestanding selects")
  let rec go : List String → LeanCFrontend.Options → Except String LeanCFrontend.Options
    | [], f => pure f
    | a :: rest, f =>
      if a == "-I" || a == "-D" || a == "-U" || a == "-include" then
        match rest with
        | v :: rest' =>
          let f := if a == "-I" then { f with includeDirs := f.includeDirs.push v }
            else if a == "-D" then { f with macros := f.macros.push (.define v) }
            else if a == "-U" then { f with macros := f.macros.push (.undef v) }
            else { f with preIncludes := f.preIncludes.push v }
          go rest' f
        | [] => throw s!"lean-cc: missing argument to '{a}'"
      else if a.startsWith "-I" then go rest { f with includeDirs := f.includeDirs.push (dropS a 2) }
      else if a.startsWith "-D" then go rest { f with macros := f.macros.push (.define (dropS a 2)) }
      else if a.startsWith "-U" then go rest { f with macros := f.macros.push (.undef (dropS a 2)) }
      else throw s!"lean-cc: '{a}' is not supported with C input yet (lean-c-frontend does not take it)"
  go o.cppArgs.toList { dialect, noWarnings, hostCC := "gcc" }

/-- The frontend's diagnostics as it prints them, without warnings under
`-w` (and without the notes of a suppressed warning). -/
def shownDiagnostics (noWarnings : Bool) (ds : Array Diagnostic) : Array Diagnostic := Id.run do
  if !noWarnings then return ds
  let mut out := #[]
  let mut inWarning := false
  for d in ds do
    match d.severity with
    | .warning => inWarning := true
    | .note => if !inWarning then out := out.push d
    | .error => inWarning := false; out := out.push d
  return out

/-- Elaborate the C file `path` and check it against the first slice.
Diagnostics go to standard error. The result is the elaborated program
when it is in the slice, and an error otherwise. -/
def frontendSlice1 (fo : LeanCFrontend.Options) (path : String) :
    IO (Except String Ast.Program) := do
  let env ← match ← ExternalCpp.probe fo with
    | .error e => return .error s!"lean-cc: {path}: the frontend's preprocessor probe failed: {e}"
    | .ok env => pure env
  let checked ← match ExternalCpp.checkTarget env fo.target with
    | .error e => return .error s!"lean-cc: {path}: {e}"
    | .ok c => pure c
  -- The frontend always reports its warnings to us (it drops them under
  -- its `noWarnings`); `-w` only hides them from the output.
  let (ds, p?) ← elaborateFile checked { fo with noWarnings := false } path
  for d in shownDiagnostics fo.noWarnings ds do IO.eprintln d.render
  let some p := p? | return .error s!"lean-cc: {path}: rejected by lean-c-frontend"
  if ds.any (·.severity == .error) then return .error s!"lean-cc: {path}: rejected by lean-c-frontend"
  if ds.any (·.id == "const.overflow") then
    return .error s!"lean-cc: {path}: a constant expression overflows (C11 6.6p4); the frontend folded it, so it is outside the verified subset"
  let rs := VerifiedCC.Frontend.Slice1.check p
  if rs.isEmpty then return .ok p
  for r in rs do IO.eprintln r.render
  return .error s!"lean-cc: {path}: outside the first slice ({rs.size} {if rs.size == 1 then "reason" else "reasons"} above)"

end Driver
