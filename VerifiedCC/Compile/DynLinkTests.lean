/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Compile.Pipeline
import VerifiedCC.IR.Lc.LowerTests
import VerifiedCC.Target.LinkTests
import VerifiedCC.C.SemTestsLinkAttrs
import VerifiedCCSpec.Correctness

/-!
# Theorem 2D's premises on a tiny two-image program (draft evidence)

The executable `int f(void) { return 1; } int main(void) { return f(); }`
and a one-unit stand-in library `int f(void) { return 2; } int g(void) {
return f(); }`, each compiled by `compileUnit`, placed apart (the
executable at `0x401000`, the library at `0x7f0000000000`), with a foreign
startup component holding the environment's return label. Checked by
evaluation, as `LinkPipelineTests.id_unit_premises` does, since the kernel
cannot evaluate the compiler:

* the joint link `DynLinkedFrom` asks of (`Link.demoteLosers` of the four
  components, linked as an executable) succeeds; without the demotion it
  fails with `multiplyDefined "f"`;
* the library's `f` is the one demoted;
* the source descriptor demotes the library's `f` too, and the demoted
  units resolve with one definition of `f`, the executable's;
* `Link.preHandoffData`'s `__environ` is not among the executable's
  definitions.
-/

namespace VerifiedCC.Compile.DynLinkTests

open VerifiedCC.Target VerifiedCC.Target.Link VerifiedCC.Target.LinkTests

def opts (tag : String) : Opts :=
  { debugLines := false, debugPrefixMap := [], unitTag := tag, profile := VerifiedCC.C.Profile.base,
    codeModel := .nonPic }

def startC : Component where
  relro := []
  foreign := true
  pieces := [opaquePiece .text 0x400800 16 [(envRetL, 0)]]
  defs := [{ name := envRetL }]

def parse (src : String) : IO LeanCFrontend.Ast.Program :=
  match IR.Lc.LowerTests.parse src with
  | .ok p => pure p
  | .error e => throw (IO.userError s!"parse: {e}")

def compile (tag : String) (p : LeanCFrontend.Ast.Program) : IO Backend.X64.Obj :=
  match compileUnit (opts tag) p with
  | .ok o => pure o
  | .error e => throw (IO.userError s!"compileUnit fails: {reprStr e}")

/-- Bases for an object's sections from `base`, a page apart. -/
def basesFrom (o : Backend.X64.Obj) (base : Nat) : List Nat :=
  (List.range o.sections.length).map fun k => base + 0x1000 * k

def run : IO (List LinkError × List LinkError × List (Nat × Label × Bool) × List Nat × Bool) := do
  let pe ← parse "int f(void) { return 1; } int main(void) { return f(); }"
  let pl ← parse "int f(void) { return 2; } int g(void) { return f(); }"
  let oe ← compile "e1" pe
  let ol ← compile "l1" pl
  let comps := [oe.component (basesFrom oe 0x401000), startC, ol.component (basesFrom ol 0x7f0000000000)]
  let img : Nat → Nat := fun j => if j < 2 then 0 else 1
  let dem := demoteLosers img comps
  let weakF := dem.zipIdx.flatMap fun (c, j) => (c.defs.filter (·.name == "f")).map fun d => (j, d.name, d.weak)
  let units : List (Opts × LeanCFrontend.Ast.Program) := [(opts "e1", pe), (opts "l1", pl)]
  let exe : Main.DynImage := { units := [(opts "e1", pe)], bases := [basesFrom oe 0x401000], foreign := [startC] }
  let lib : Main.DynImage := { units := [(opts "l1", pl)], bases := [basesFrom ol 0x7f0000000000], foreign := [] }
  let src := (Main.srcOf LeanCFrontend.Target.x86_64_linux units).demoteLosers (Main.dynImages exe lib)
  let srcDefs := VerifiedCC.C.SemTestsLinkAttrs.defUnits (Main.dynEnv exe lib) VerifiedCC.C.SemTestsLinkAttrs.noInl src
    ⟨none, "f"⟩
  return (errors (link dem envRetL), errors (link comps envRetL), weakF, srcDefs,
    !(Main.definedNames exe.units).contains "__environ")

open Lean Elab Tactic in
def expectEq {α : Type} [BEq α] [Repr α] (a b : α) : TacticM Unit :=
  unless a == b do throwError m!"got {repr a}, want {repr b}"

theorem tiny_dyn_premises : True := by
  run_tac do
    let (ok, plain, weakF, srcDefs, noEnv) ← run
    expectEq ok []
    expectEq plain [.multiplyDefined "f"]
    expectEq weakF [(0, "f", false), (2, "f", true)]
    expectEq srcDefs [0]
    expectEq noEnv true
  trivial

end VerifiedCC.Compile.DynLinkTests
