/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.VCG.PtrEq

/-!
# An ambiguous pointer against null

A pointer converted from an integer that is both one past the end of a
live block `b₁` and the start of the next, `b₂`, is `.amb b₁ b₂ i s`
(`IntToPtr.two`): `malloc`'s ABI return can be one (`OfAbi.ptr`), when two
distinct exposed live object blocks meet at the returned address. `Red.ptrEq` compares its
normal form (`Mem.norm`): the ambiguous pointer itself, `.blk b₁ (size)`
or `.blk b₂ 0`, by the recorded choice and the blocks' liveness. With
both blocks alive and neither block's address 0, at `b₁`'s end and `b₂`'s
start (`ambNonNullB`, `VerifiedCCLogic/Cond.lean`), all three forms are
unequal to null, so `ptrEqVal` gives `p == NULL` the outcome false
whatever the choice (`pe_ambNullR`, `pe_ambNullL`, `@[c_val]`). For
nauty's `(name = ALLOCS(..)) == NULL` this gives the comparison 0 once
the surrounding evaluation has made the store and handed its pointer
value to the comparison (`ptrVal` has no assignment arm).

`IntToPtr.two` makes an ambiguous pointer only of two live candidates
(`Cand`), and at nauty's tests nothing frees between the conversion and
the comparison, so both blocks are alive there. An ambiguous pointer
whose `b₁` was freed after the conversion has no outcome here (a stated
limit: its normal form then depends on the choice).

`ptrEq_ambNull` is the comparison as `Red.ptrEq` makes it: `Mem.PtrEq`
of the normal forms, false, in a memory with the same blocks.
-/

namespace VerifiedCC.Logic.VCG

open VerifiedCC VerifiedCC.C VerifiedCC.Logic

section
variable {m : Mem} {b₁ b₂ : BlockId} {i : Nat} {s : PtrSub}

theorem ambNonNullB_of {m : Mem} {b₁ b₂ : BlockId} (h₁ : m.isAlive b₁) (h₂ : m.isAlive b₂)
    (hn₁ : nonNullB m b₁ (m.blockSize b₁) = true) (hn₂ : nonNullB m b₂ 0 = true) : ambNonNullB m b₁ b₂ = true := by
  simp [ambNonNullB, aliveB_iff.mpr h₁, aliveB_iff.mpr h₂, hn₁, hn₂]

/-- **An ambiguous pointer of two live blocks, neither block's address 0
(at `b₁`'s end, at `b₂`'s start), and null**: unequal, for every normal
form. -/
@[c_val] theorem pe_ambNullR (h₁ : m.isAlive b₁) (h₂ : m.isAlive b₂) (hn₁ : nonNullB m b₁ (m.blockSize b₁) = true)
    (hn₂ : nonNullB m b₂ 0 = true) : ptrEqVal m (.amb b₁ b₂ i s) (.addr 0) = some false := by
  simp [ptrEqVal, ambNonNullB_of h₁ h₂ hn₁ hn₂]

@[c_val] theorem pe_ambNullL (h₁ : m.isAlive b₁) (h₂ : m.isAlive b₂) (hn₁ : nonNullB m b₁ (m.blockSize b₁) = true)
    (hn₂ : nonNullB m b₂ 0 = true) : ptrEqVal m (.addr 0) (.amb b₁ b₂ i s) = some false := by
  simp [ptrEqVal, ambNonNullB_of h₁ h₂ hn₁ hn₂]

/-- **The comparison `Red.ptrEq` makes**: the normal forms of the
ambiguous pointer and null are unequal (`Mem.PtrEq`), in every memory
`m₁` with the same blocks, whatever its choices. -/
theorem ptrEq_ambNull {m₁ : Mem} (hb : m₁.blocks = m.blocks) (h₁ : m.isAlive b₁) (h₂ : m.isAlive b₂)
    (hn₁ : nonNullB m b₁ (m.blockSize b₁) = true) (hn₂ : nonNullB m b₂ 0 = true) :
    m.PtrEq (m₁.norm (.amb b₁ b₂ i s)) (m₁.norm (.addr 0)) false :=
  ptrEqVal_ptrEq (ptrEqVal_norm hb (pe_ambNullR h₁ h₂ hn₁ hn₂))

/-- In a memory with a consistent placement (`MemOK`), both `nonNullB`
premises hold. -/
theorem pe_ambNullR_ok (hok : MemOK m) (h₁ : m.isAlive b₁) (h₂ : m.isAlive b₂) :
    ptrEqVal m (.amb b₁ b₂ i s) (.addr 0) = some false :=
  pe_ambNullR h₁ h₂ (hok.nonNullB _ _) (hok.nonNullB _ _)

end

end VerifiedCC.Logic.VCG
