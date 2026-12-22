/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Compile.Pipeline
import VerifiedCC.IR.Lc.LowerTests
import VerifiedCC.Target.LinkTests
import VerifiedCCSpec.Target.X64.Open

/-!
# The compiled unit's writable objects reach the link (PR 21's first review)

`tests/link-image/rw-main.c` declares the object `y` without `const` and
`main` reads it. Compiled by `compileUnit` (through the frontend's parser,
as `Compile.PipelineTests` does), its `Object.writable` lists `y`, and its
link component (`Object.component`) linked with a foreign definition of `y`
in `.rodata` fails with `LinkError.readOnlyObject "y"`; against a foreign
`.data` definition of `y` it links. So emission's writable metadata
(`Emit.emitUnit`'s `writable`, `Object.writable`) and `Object.component`'s are
what the link model's read-only check sees, on the pipeline's output and
not only on the hand-written units of `tests/link-image.sh`, which runs
the same source end to end (`lean-cc --emit-c-unit`, `--c-unit`).

`id_unit_premises` (PR 21's second review): a compiled unit satisfies the
computable parts of the main theorems' premises (see its section).
-/

namespace VerifiedCC.Compile.LinkPipelineTests

open VerifiedCC.Target VerifiedCC.Target.Link VerifiedCC.Target.LinkTests

/-- The foreign component: the environment's return label in `.text`
after our code, and `y` (4 bytes) in a piece of kind `k`. -/
def foreignY (k : SecKind) (base : Nat) : Component where
  relro := []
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
  let o ← match compileUnit { debugLines := false, debugPrefixMap := [], unitTag := "rw", profile := VerifiedCC.C.Profile.base, codeModel := .nonPic } p with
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

/-! ### A `const` common against a strong read-only provider

A common definition `y` (`GlobalVar.isCommonDef`), lowered by
`Lower.global` and emitted (`X64.emit`) as `.comm y, 4, 4`, linked
(`linkWith`) with a foreign strong definition of `y` in `.rodata`: a
`const int y;` is read-only in the unit's writable metadata (its flag is
a declaration's), so the link accepts it; an `int y;` is listed writable,
and the link refuses it (`LinkError.readOnlyObject "y"`), as for the
declaration of `rw_main_writable_link`. The intake refuses common
definitions until the intake lift (issue #1077), so the unit is built
from the lowered global, not compiled from source. -/

/-- The common `y` of type `ty` against a foreign `.rodata` `y`: the
unit's writable objects and contributions, the link errors, and, when
it links, the component whose definition provides `y`
(`Linked.resolution`). -/
def commonYLink (ty : LeanCFrontend.Ast.QualType) :
    IO (List (String × Nat) × List Contribution × List LinkError × Option Nat) := do
  let g ← match Lower.global LeanCFrontend.Target.x86_64_linux #[] { IR.Lc.LowerTests.constDecl .tentative ty with common := true } with
    | .ok g => pure g
    | .error e => throw (IO.userError s!"y: Lower.global fails: {reprStr e}")
  let u : Backend.X64.Mx.Unit := { target := "x86_64-linux", globals := [g], decls := [], funcs := [] }
  let o ← match Backend.X64.emit { debugLines := false, debugPrefixMap := [], unitTag := "c", profile := VerifiedCC.C.Profile.base, codeModel := .nonPic } u Backend.X64.spillAll with
    | .ok o => pure o
    | .error e => throw (IO.userError s!"y: emit fails: {reprStr e}")
  let ours := o.toObject.component (o.sections.map fun _ => 0x401000)
  let r := linkWith [] [ours, foreignY .rodata 0x402000] envRetL
  let prov := match r with
    | .ok L => match L.resolution "y" with
      | some (.regular p) => some p.comp
      | _ => none
    | .error _ => none
  return (o.writable, o.toObject.contributions, errors r, prov)

theorem const_common_rodata_link : True := by
  run_tac do
    let (ws, cs, es, prov) ← commonYLink IR.Lc.LowerTests.cintTy
    expectEq ws []
    expectEq cs [{ name := "y", func := false, form := .common 4 4 }]
    expectEq es []
    -- The foreign definition (component 1) provides `y`.
    expectEq prov (some 1)
    let (ws, cs, es, _) ← commonYLink IR.Lc.LowerTests.intTy
    expectEq (ws.map (·.1)) ["y"]
    expectEq cs [{ name := "y", func := false, form := .common 4 4 }]
    expectEq es [.readOnlyObject "y"]
  trivial

/-! ### A compiled unit and the main theorems' premises (PR 21's second review)

`int f(int x) { return x; }` compiled by `compileUnit` (tag `u`), its one
section placed at `0x401000` (a multiple of its alignment), linked before
a foreign startup component: the computable parts of the main theorems'
premises hold of the result. `LinkedFrom compileObj`'s clauses (every
unit compiles, one base per section, each aligned, the foreign component
foreign, `Link.link` succeeds), `Link.LinkLoaded.wf` (`wfErrors = []`),
`Open.LinkLoaded`'s `objsFit` and `declsFit` for the units' interface
`Open.ifaceOf`, which calls no function, and `f` at the address
`0x401000` its label `imageLabel` names, in our code (so a call in at
it, and the return, are the events of a call/return trace), and the
label that `Main.ImageMem` places `f`'s revealed block at.

What is not here, and why: the kernel cannot evaluate `compileUnit` (the
asm library's checker, `Program.check`, which emission runs, does not
reduce in the kernel; lowering, linearisation and selection do), so
`LinkedFrom compileObj …` cannot be proved for a concrete unit without
native evaluation, which the project forbids. These are therefore
checked by the interpreter when the file is elaborated (`run_tac`), as
`rw_main_writable_link` is. `X64.Loaded` of a machine state, the rest of
`Open.LinkLoaded`, is proved in the kernel for a hand-written linked
program (`Target.LinkTests.fixture_loaded`), and an initial state of the
statements (`Main.ImageStart`) with a defined start and a call/return
trace for a hand-written source in `tests/lean/ImageStartTests.lean`.
The whole of `Open.LinkLoaded`, the boundary's `Open.Boundary`
included, is inhabited for a hand-built linked program, from which the open process takes a call/return trace
(`Compile.OpenLoadedTests.id_loaded`, `id_call_return`; PR 21's fifth
review). -/

/-- The foreign startup component: the environment's return label in
`.text` after our code. -/
def startC : Component where
  relro := []
  foreign := true
  pieces := [opaquePiece .text 0x401800 16 [(envRetL, 0)]]
  defs := [{ name := envRetL }]

/-- The premises' computable parts for the compiled `f`. -/
def idPremises : IO (Bool × Bool × List LinkError × Bool × Bool × List Label × Option Nat × Bool) := do
  let p ← match IR.Lc.LowerTests.parse "int f(int x) { return x; }" with
    | .ok p => pure p
    | .error e => throw (IO.userError s!"f: {e}")
  let units : List (Opts × LeanCFrontend.Ast.Program) := [({ debugLines := false, debugPrefixMap := [], unitTag := "u", profile := VerifiedCC.C.Profile.base, codeModel := .nonPic }, p)]
  let objs ← match units.mapM (fun u => compileUnit u.1 u.2) with
    | .ok os => pure os
    | .error e => throw (IO.userError s!"f: compileUnit fails: {reprStr e}")
  let bases : List (List Nat) := objs.map fun o => o.sections.map fun _ => 0x401000
  let shape := bases.length == objs.length && (objs.zip bases).all fun (o, b) =>
    b.length == o.sections.length && (o.sections.zip b).all fun (s, base) => base % s.align == 0
  match link ((objs.zip bases).map (fun (o, b) => o.component b) ++ [startC]) envRetL with
  | .error es => return (shape, startC.foreign, es, false, false, [], none, false)
  | .ok L =>
    let F := Open.ifaceOf { target := LeanCFrontend.Target.x86_64_linux, profile := fun _ => VerifiedCC.C.Profile.base, units := units.map (·.2) } ["u"]
    let a := Open.addrNat L "f"
    return (shape, startC.foreign, L.wfErrors, Open.objsFit L F, Open.declsFit L F, F.extNames, a,
      (Open.ourTextOf L).any fun r => a.any fun a => r.1 ≤ a && a < r.2)

theorem id_unit_premises : True := by
  run_tac do
    let (shape, fgn, wf, fit, decls, extNames, addr, ours) ← idPremises
    expectEq shape true
    expectEq fgn true
    expectEq wf []
    expectEq fit true
    expectEq decls true
    expectEq extNames []
    expectEq addr (some 0x401000)
    expectEq ours true
  trivial

end VerifiedCC.Compile.LinkPipelineTests
