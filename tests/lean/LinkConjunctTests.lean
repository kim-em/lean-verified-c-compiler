/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.Correctness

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

end VerifiedCC.Tests.LinkConjunct
