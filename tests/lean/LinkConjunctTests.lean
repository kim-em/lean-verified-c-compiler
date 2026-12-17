/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.Correctness
import VerifiedCC.Compile.LinkPipelineTests

/-!
# Totality's link conjunct: its premises (PR #234's first review)

* The compiler's namespace (`Main.Reserved`) holds the sections' start
  labels, not the rest of `__vcc_`: the driver's startup code defines
  `__vcc_env_ret`.
* `Main.Apart` reads its first piece as the one earlier in the link's
  list, which the linker's stable sort places first at equal bases: an
  empty `.text` piece then an empty `.rodata` piece at one base are
  apart in that order, not in the other, as `Link.Linked.wfErrors`'
  `layout` check reads them.
* The foreign labels that survive resolution (`Main.keptLabels`): of a
  weak foreign `helper` and a strong one, only the strong one's label,
  so `ForeignFor.labelsNodup` allows the pair, as `Link.link` does.
* `preempted_by_unit` (PR #234's second review): a compiled unit
  defining `helper` preempts a weak foreign `helper`. `keptLabels` of
  the unit drops the foreign label, and the unit's object links with the
  foreign components.
-/

namespace VerifiedCC.Tests.LinkConjunct

open VerifiedCC.Target VerifiedCC.Compile VerifiedCC.Main

instance (units : List (Opts × CFrontend.Ast.Program)) (l : Label) : Decidable (Reserved units l) := by
  unfold Reserved; infer_instance

instance (p q : Link.Piece) : Decidable (Apart p q) := by
  unfold Apart; infer_instance

#guard decide (Reserved [] "__vcc_text.Lvu") == true
#guard decide (Reserved [] "__vcc_bss.Lvu") == true
#guard decide (Reserved [] ".Lvu_0_t") == true
#guard decide (Reserved [] "__vcc_env_ret") == false
#guard decide (Reserved [] "helper") == false

def emptyAt (k : Link.SecKind) : Link.Piece := { foreign := true, kind := k, base := 0x1000, dirs := [] }

#guard decide (Apart (emptyAt .text) (emptyAt .rodata)) == true
#guard decide (Apart (emptyAt .rodata) (emptyAt .text)) == false

def helperComp (weak : Bool) (base : Nat) : Link.Component where
  foreign := true
  pieces := [{ foreign := true, kind := .text, base, dirs := [⟨.label "helper", 0⟩] }]
  defs := [{ name := "helper", weak, arity := some 0 }]

#guard keptLabels [] [helperComp true 0x1000, helperComp false 0x2000] == ["helper"]
#guard keptLabels [] [helperComp false 0x1000, helperComp true 0x2000] == ["helper"]
#guard (Link.link [helperComp true 0x1000, helperComp false 0x2000] "helper").toBool == true

def src : String := "void g(void);\nvoid helper(void) { g(); }\n"

def opts : Opts := { unitTag := "u" }

/-- A weak `helper`, which the unit's preempts; `g`; and the
environment's return label. -/
def env : List Link.Component :=
  [helperComp true 0x402000,
   { foreign := true, pieces := [Link.opaquePiece .text 0x403000 16 [("g", 0), ("__vcc_env_ret", 8)]],
     defs := [{ name := "g", size := 8, arity := some 0 }, { name := "__vcc_env_ret" }] }]

open VerifiedCC.Compile.LinkPipelineTests (expectEq) in
theorem preempted_by_unit : True := by
  run_tac do
    let p ← match IR.Lc.LowerTests.parse src with
      | .ok p => pure p
      | .error e => throw (.error .missing s!"{e}")
    expectEq (keptLabels [(opts, p)] env) ["g", "__vcc_env_ret"]
    expectEq (keptLabels [] env) ["helper", "g", "__vcc_env_ret"]
    match compileObj opts p with
    | .error e => throw (.error .missing s!"compileObj fails: {reprStr e}")
    | .ok o =>
      match Link.link (placedComps [o] [[0x401000]] ++ env) "__vcc_env_ret" with
      | .error e => throw (.error .missing s!"the object does not link: {reprStr e}")
      | .ok L => expectEq (L.exported, L.externs) (["helper"], [("g", 0)])
  trivial

end VerifiedCC.Tests.LinkConjunct
