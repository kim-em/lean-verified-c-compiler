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

The preprocessor arguments that reach the frontend are mapped to its
options: `-I`, `-D`, `-U`, `-include` and `-std=`; `-w` suppresses its
warnings. `-Werror` (and `-Werror=…`, `-pedantic-errors`), which would
make warnings errors, is rejected with C input: the frontend cannot apply
it. Any other preprocessor argument (`-isystem`, `-iquote`,
`-idirafter`, `-imacros`, `-Wp,`, the `-M` family) is rejected with C
input until the frontend supports it, rather than dropped. Flags that only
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
  if let some a := o.cppFlags.find? fun a => a == "-Werror" || a.startsWith "-Werror=" || a == "-pedantic-errors" then
    throw s!"lean-cc: '{a}' is not supported with C input yet (lean-c-frontend cannot make warnings errors)"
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
  let (ds, p?) ← elaborateFile checked fo path
  for d in shownDiagnostics fo.noWarnings ds do IO.eprintln d.render
  let some p := p? | return .error s!"lean-cc: {path}: rejected by lean-c-frontend"
  if ds.any (·.severity == .error) then return .error s!"lean-cc: {path}: rejected by lean-c-frontend"
  let rs := VerifiedCC.Frontend.Slice1.check p
  if rs.isEmpty then return .ok p
  for r in rs do IO.eprintln r.render
  return .error s!"lean-cc: {path}: outside the first slice ({rs.size} {if rs.size == 1 then "reason" else "reasons"} above)"

end Driver
