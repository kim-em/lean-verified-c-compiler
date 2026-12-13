/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Compile.Pipeline
import VerifiedCC.IR.Lc.LowerTests
import VerifiedCC.Target.LinkTests

/-!
# The compiled unit's writable objects reach the link (PR 21's first review)

`tests/link-image/rw-main.c` declares the object `y` without `const` and
`main` reads it. Compiled by `compileUnit` (through the frontend's parser,
as `Compile.PipelineTests` does), its `Obj.writable` lists `y`, and its
link component (`Obj.component`) linked with a foreign definition of `y`
in `.rodata` fails with `LinkError.readOnlyObject "y"`; against a foreign
`.data` definition of `y` it links. So emission's writable metadata
(`Emit.emitUnit`'s `writable`, `Obj.writable`) and `Obj.component`'s are
what the link model's read-only check sees, on the pipeline's output and
not only on the hand-written units of `tests/link-image.sh`, which runs
the same source end to end (`lean-cc --emit-c-unit`, `--c-unit`).
-/

namespace VerifiedCC.Compile.LinkPipelineTests

open VerifiedCC.Target VerifiedCC.Target.Link VerifiedCC.Target.LinkTests

/-- The foreign component: the environment's return label in `.text`
after our code, and `y` (4 bytes) in a piece of kind `k`. -/
def foreignY (k : SecKind) (base : Nat) : Component where
  foreign := true
  pieces := [opaquePiece .text 0x401800 16 [(envRetL, 0)], opaquePiece k base 4 [("y", 0)]]
  defs := [{ name := envRetL }, { name := "y", func := false, size := 4 }]

/-- `rw-main.c` compiled, with its link errors against a foreign `.rodata`
`y` and a foreign `.data` `y` (our only section, `.text`, at `0x401000`). -/
def rwMainLink : IO (List (String × Nat) × List LinkError × List LinkError) := do
  let src ← IO.FS.readFile "tests/link-image/rw-main.c"
  let p ← match IR.Lc.LowerTests.parse src with
    | .ok p => pure p
    | .error e => throw (IO.userError s!"rw-main.c: {e}")
  let o ← match compileUnit { unitTag := "rw" } p with
    | .ok o => pure o
    | .error e => throw (IO.userError s!"rw-main.c: compileUnit fails: {reprStr e}")
  let ours := o.component (o.sections.map fun _ => 0x401000)
  return (o.writable, errors (link [ours, foreignY .rodata 0x402000] envRetL),
    errors (link [ours, foreignY .data 0x403000] envRetL))

open Lean Elab Tactic in
def expectEq {α : Type} [BEq α] [Repr α] (a b : α) : TacticM Unit :=
  unless a == b do throwError m!"got {repr a}, want {repr b}"

theorem rw_main_writable_link : True := by
  run_tac do
    let (ws, ro, rw) ← rwMainLink
    expectEq (ws.map (·.1)) ["y"]
    expectEq ro [.readOnlyObject "y"]
    expectEq rw []
  trivial

end VerifiedCC.Compile.LinkPipelineTests
