/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.VCG.Examples.FnPtrStore

/-!
# `dispatch.refine = dispatch.refine1;` (nauty.c:277)

nauty.c:277 copies a function pointer from one member of the static
struct `dispatch` to another. The frontend gives it as
`.assign (member (var (.global "dispatch")) 41 3)
(conv .lvalue (member (var (.global "dispatch")) 41 4))`. In the
x86-64 layout of composite 41 (88 bytes), member 3 is at offset 24 and
member 4 at offset 32.

The example takes the facts about `dispatch` as nauty's seam states them,
in the frame's entry memory `m₀`:
* the static's block `b` (`refBlock`), below `m₀.next`, unshared and not
  protected;
* a live object of 88 bytes, with a writable 8-byte slot at offset 24;
* the pointer to a function `fb` at offset 32 (`PtrAt`).

It reaches the statement's end by `reach_vcg_assignLt` with `asgL_fnPtr`.
The right operand's value is `pv_memberPtr`'s at the function pointer
chunk. The continuation gets three facts: the frame over the entry memory
with the fragments written at offset 24, every block but `b` as it was
(`KeptOut [b]`), and offset 24 reading the pointer back.
-/

namespace VerifiedCC.Logic.VCG.Examples.FnPtrStaticEx

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast
  TrackerTheorems.Run VerifiedCC.Logic.VCG.Examples VerifiedCC.Logic.VCG.Examples.CallEx

/-- A pointer to a function of type `f`. -/
abbrev fpT (f : FunType) : QualType := .mk (.pointer (.mk (.function f) {} none)) {} none

/-- `dispatch`, of type `sT`. -/
abbrev dispV (sT : QualType) (l : SrcPos) : Ast.Expr := .mk (.var (.global "dispatch" none)) sT .lvalue l

/-- `dispatch.f`: member `i` of composite 41, a pointer to a function of type `f`. -/
abbrev dispM (sT : QualType) (i : Nat) (f : FunType) (l₀ l : SrcPos) : Ast.Expr :=
  .mk (.member (dispV sT l₀) 41 i) (fpT f) .lvalue l

/-- nauty.c:277, `dispatch.refine = dispatch.refine1;`. -/
abbrev asg277 (sT : QualType) (f : FunType) (l₀ l₁ l₂ l₃ l₄ : SrcPos) : Ast.Expr :=
  .mk (.assign (dispM sT 3 f l₀ l₁) (.mk (.conv .lvalue (dispM sT 4 f l₂ l₃) false false []) (fpT f) .rvalue l₃))
    (fpT f) .rvalue l₄

section
variable {L : Linked} {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop} {log : List Event}
  {heap : Bool} {m₀ : Mem} {A : Act} {S : List Scope} {M : Mem} {k : Cont} {stk : List Frame}
  {sT : QualType} {f : FunType} {l₀ l₁ l₂ l₃ l₄ : SrcPos} {b : BlockId}

/-- **`dispatch.refine = dispatch.refine1;`**, `refine1` holding the
pointer to a function `fb`: after the store, `refine` reads it back. -/
example (hT : L.target = Target.x86_64_linux) (hIK : IKeep I K) (hF : FrB heap L m₀ A S M)
    (hgb : refBlock ⟨L, A⟩ (.global "dispatch" none) = some b)
    (hv₃ : volFree ⟨L, A⟩ (dispM sT 3 f l₀ l₁) = true) (hv₄ : volFree ⟨L, A⟩ (dispM sT 4 f l₂ l₃) = true)
    {mb₃ mb₄ : Member} (hm₃ : memberOf (L.comps A.unit) 41 3 = some mb₃) (ho₃ : mb₃.offset = 24)
    (hm₄ : memberOf (L.comps A.unit) 41 4 = some mb₄) (ho₄ : mb₄.offset = 32)
    (hsz : compSize (L.comps A.unit) 41 = some 88)
    (hL : LiveObj m₀ b 88) (hs : SlotAt m₀ b 24 8 8) {fb : BlockId} (hp : PtrAt m₀ b 32 (.blk fb 0 .whole))
    (hb : b < m₀.next) (hsh : ∀ blk, m₀.blocks b = some blk → blk.shared = false) (hKb : ¬ K b)
    (hK : ∀ b, K b → b < m₀.next)
    (hI : I (.stmt (.expr (asg277 sT f l₀ l₁ l₂ l₃ l₄)) k A stk M, log))
    (h : ∀ M', FrB heap L (VerifiedCC.Logic.setMem m₀ b 24 (ptrFrags (.blk fb 0 .whole))) A S M' →
      KeptOut [b] M M' → PtrAt M' b 24 (.blk fb 0 .whole) →
      (∀ b', K b' → b' < (VerifiedCC.Logic.setMem m₀ b 24 (ptrFrags (.blk fb 0 .whole))).next) →
      I (.stmt .null k A stk M', log) → Reach (openLTS L E) I W Q (.stmt .null k A stk M', log)) :
    Reach (openLTS L E) I W Q (.stmt (.expr (asg277 sT f l₀ l₁ l₂ l₃ l₄)) k A stk M, log) := by
  have he := hF.base.chain.blocks_lt hb
  have hacc : accessOf L.target (L.enums A.unit) (fpT f) = some (.fnPtr, 8) := by rw [hT]; rfl
  obtain ⟨blk, hbk, h1, h2, h3⟩ := hL
  have hadd : (addPtr M (.blk b 0 .whole) 88).isSome := by simp [addPtr, he, hbk, h1, h2]; omega
  have hl₃ : locVal ⟨L, A⟩ M (dispM sT 3 f l₀ l₁) = some (.blk b 24 .whole) := by
    have := locVal_memberV (t := fpT f) (l := l₁) (locVal_var (t := sT) (l := l₀) hgb) hm₃ hsz (by omega) hadd
    rwa [ho₃] at this
  have hl₄ : locVal ⟨L, A⟩ M (dispM sT 4 f l₂ l₃) = some (.blk b 32 .whole) := by
    have := locVal_memberV (t := fpT f) (l := l₃) (locVal_var (t := sT) (l := l₂) hgb) hm₄ hsz (by omega) hadd
    rwa [ho₄] at this
  have hsM : SlotAt M b 24 8 8 := by obtain ⟨bk, hk, hr⟩ := hs; exact ⟨bk, he.trans hk, hr⟩
  have hpM : PtrAt M b 32 (.blk fb 0 .whole) := by unfold PtrAt; rw [ptrCellAt_of_blocks he]; exact hp
  exact reach_vcg_assignLt hIK hF (asgL_fnPtr hl₃ hv₃ rfl hacc hsM (pv_memberPtr hl₄ rfl hv₄ hacc (.inr rfl) hpM))
    hb (fun blk' h' => hsh blk' (by rw [← he]; exact h')) hKb hK hI
    fun M' hF' hko hK' hI' => h M' hF' hko (ptrAt_storeLt hF' hb (readAt_lt hF hb hsM)) hK' hI'

end

end VerifiedCC.Logic.VCG.Examples.FnPtrStaticEx
