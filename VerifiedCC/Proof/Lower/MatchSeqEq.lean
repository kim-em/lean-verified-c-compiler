/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.MatchExpr
import VerifiedCC.Proof.CStep.Plug

/-!
# The match does not look at the footprints of sequenced operators

`MRAt.seqEq`: a runtime expression matches the code still to run as
another one does that differs from it only in the footprints of the
first operands of sequenced operators (`CStep.SeqEq`). A returning
call's value fills its hole with those footprints settled
(`C.PlugRet`), and the match is the one of the plain `Plug`
(`PlugRet.plug`).

Owner: lane A (`Lower.correct`).
-/

namespace VerifiedCC.Proof.Lower

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.IR VerifiedCC.Compile VerifiedCC.Compile.Lower
open VerifiedCC.Proof.CStep

/-! ### Inversions of `SeqEq` -/

/-- A runtime expression that is its own leaf. -/
def Leafy : C.RExpr → Bool
  | .src _ | .val _ _ | .loc _ _ | .hole _ => true
  | _ => false

/-- A leaf, or a node whose operands are leaves. -/
def Flat : C.RExpr → Prop
  | .op _ _ ks => ∀ k ∈ ks, Leafy k = true
  | k => Leafy k = true

theorem seqEq_leafy {k k' : C.RExpr} (h : SeqEq k k') (hl : Leafy k = true) : k' = k := by
  cases h <;> simp_all [Leafy]

theorem seqEqL_leafy : ∀ {ks ks' : List C.RExpr}, SeqEqL ks ks' → (∀ k ∈ ks, Leafy k = true) → ks' = ks
  | _, _, .nil, _ => rfl
  | _, _, .cons h hs, hl => by
    rw [seqEq_leafy h (hl _ List.mem_cons_self), seqEqL_leafy hs fun k hk => hl k (List.mem_cons_of_mem _ hk)]

theorem seqEq_flat {e e' : C.RExpr} (h : SeqEq e e') (hf : Flat e) : e' = e := by
  cases h with
  | op hs => rw [seqEqL_leafy hs hf]
  | seqd => simp [Flat, Leafy] at hf
  | pend => simp [Flat, Leafy] at hf
  | _ => rfl

theorem seqEq_opL {n ty ks e'} (h : SeqEq (.op n ty ks) e') : ∃ ks', e' = .op n ty ks' ∧ SeqEqL ks ks' := by
  cases h with
  | op hs => exact ⟨_, rfl, hs⟩

theorem seqEq_op1 {n ty k e'} (h : SeqEq (.op n ty [k]) e') : ∃ k', e' = .op n ty [k'] ∧ SeqEq k k' := by
  obtain ⟨_, rfl, hs⟩ := seqEq_opL h
  cases hs with
  | cons h₁ hs => cases hs; exact ⟨_, rfl, h₁⟩

theorem seqEq_op2 {n ty ka kb e'} (h : SeqEq (.op n ty [ka, kb]) e') :
    ∃ ka' kb', e' = .op n ty [ka', kb'] ∧ SeqEq ka ka' ∧ SeqEq kb kb' := by
  obtain ⟨_, rfl, hs⟩ := seqEq_opL h
  cases hs with
  | cons h₁ hs => cases hs with
    | cons h₂ hs => cases hs; exact ⟨_, _, rfl, h₁, h₂⟩

theorem seqEq_op3 {n ty ka kb kc e'} (h : SeqEq (.op n ty [ka, kb, kc]) e') :
    ∃ ka' kb' kc', e' = .op n ty [ka', kb', kc'] ∧ SeqEq ka ka' ∧ SeqEq kb kb' ∧ SeqEq kc kc' := by
  obtain ⟨_, rfl, hs⟩ := seqEq_opL h
  cases hs with
  | cons h₁ hs => cases hs with
    | cons h₂ hs => cases hs with
      | cons h₃ hs => cases hs; exact ⟨_, _, _, rfl, h₁, h₂, h₃⟩

theorem seqEq_opCons {n ty k ks e'} (h : SeqEq (.op n ty (k :: ks)) e') :
    ∃ k' ks', e' = .op n ty (k' :: ks') ∧ SeqEq k k' ∧ SeqEqL ks ks' := by
  obtain ⟨_, rfl, hs⟩ := seqEq_opL h
  cases hs with
  | cons h₁ hs => exact ⟨_, _, rfl, h₁, hs⟩

/-- `SeqEq` keeps a node's held read (`C.heldRead`) absent: only an
evaluated operand can be the held bytes, and `SeqEq` keeps it. -/
theorem heldRead_seqEq {n p f y g k k'} (hh : C.heldRead n [.loc p f, .val y g, k] = false) (h : SeqEq k k') :
    C.heldRead n [.loc p f, .val y g, k'] = false := by
  cases h <;> simp_all [C.heldRead]

theorem seqEq_seqd {n ty fp k e'} (h : SeqEq (.seqd n ty fp k) e') :
    ∃ fp' k', e' = .seqd n ty fp' k' ∧ SeqEq k k' := by
  cases h with
  | seqd h => exact ⟨_, _, rfl, h⟩

theorem IsSrc.seqEq {k k' : C.RExpr} (h : IsSrc k) (hs : SeqEq k k') : IsSrc k' := by
  obtain ⟨e, rfl⟩ := h
  cases hs; exact ⟨e, rfl⟩

theorem allSrc_seqEqL : ∀ {ks ks' : List C.RExpr}, SeqEqL ks ks' → (∀ k ∈ ks, IsSrc k) → ∀ k ∈ ks', IsSrc k
  | _, _, .nil, _ => by simp
  | _, _, .cons h hs, hl => by
    intro k hk
    rcases List.mem_cons.1 hk with rfl | hk
    · exact (hl _ List.mem_cons_self).seqEq h
    · exact allSrc_seqEqL hs (fun k hk => hl k (List.mem_cons_of_mem _ hk)) k hk

theorem Seq2.seqEq {code : List St} {k k' : C.RExpr} (h : Seq2 code k) (hs : SeqEq k k') : Seq2 code k' :=
  h.imp id fun h => h.seqEq hs

theorem orSrc_seqEqL {α : Type} {c : List α} {ks ks' : List C.RExpr} (h : c = [] ∨ ∀ k ∈ ks, IsSrc k)
    (hs : SeqEqL ks ks') : c = [] ∨ ∀ k ∈ ks', IsSrc k :=
  h.imp id (allSrc_seqEqL hs)

/-! ### The match -/

variable {X : ECtx} {G : Cfg.Ctx} {ρ : Cfg.Temps} {m : C.Mem}

set_option maxHeartbeats 400000 in
mutual
/-- **The match of an operand ignores the footprints of sequenced
operators.** -/
theorem MRAt.seqEq {fl : Bool} : ∀ {e e' n code r n'}, MRAt X G ρ m fl e n code r n' → SeqEq e e' → MRAt X G ρ m fl e' n code r n'
  | _, _, _, _, _, _, h@(.src _), hs | _, _, _, _, _, _, h@(.val ..), hs | _, _, _, _, _, _, h@(.valSet ..), hs
  | _, _, _, _, _, _, h@(.trap), hs
  | _, _, _, _, _, _, h@(.logNotReady ..), hs | _, _, _, _, _, _, h@(.toBoolReady ..), hs
  | _, _, _, _, _, _, h@(.ptrAddTail ..), hs | _, _, _, _, _, _, h@(.logAndReady ..), hs
  | _, _, _, _, _, _, h@(.logOrReady ..), hs | _, _, _, _, _, _, h@(.condVoidReady ..), hs
  | _, _, _, _, _, _, h@(.condValReady ..), hs | _, _, _, _, _, _, h@(.ovfTail ..), hs
  | _, _, _, _, _, _, h@(.armwOldArm ..), hs | _, _, _, _, _, _, h@(.armwNewArm ..), hs
  | _, _, _, _, _, _, h@(.valSets ..), hs | _, _, _, _, _, _, h@(.valBfRead ..), hs => by
    rw [seqEq_flat hs (by simp [Flat, Leafy])]; exact h
  | _, _, _, _, _, _, .load h ht ha hv hen, hs => by
    obtain ⟨_, rfl, h₁⟩ := seqEq_op1 hs; exact .load (MLAt.seqEq h h₁) ht ha hv hen
  | _, _, _, _, _, _, .vload h ht ha hv hk, hs => by
    obtain ⟨_, rfl, h₁⟩ := seqEq_op1 hs; exact .vload (MLAt.seqEq h h₁) ht ha hv hk
  | _, _, _, _, _, _, .arrayDecay h, hs => by
    obtain ⟨_, rfl, h₁⟩ := seqEq_op1 hs; exact .arrayDecay (MLAt.seqEq h h₁)
  | _, _, _, _, _, _, .funDecay h, hs => by
    obtain ⟨_, rfl, h₁⟩ := seqEq_op1 hs; exact .funDecay (MLAt.seqEq h h₁)
  | _, _, _, _, _, _, .toVoid h, hs => by
    obtain ⟨_, rfl, h₁⟩ := seqEq_op1 hs; exact .toVoid (MRAt.seqEq h h₁)
  | _, _, _, _, _, _, .nullPtr h hp, hs => by
    obtain ⟨_, rfl, h₁⟩ := seqEq_op1 hs; exact .nullPtr (MRAt.seqEq h h₁) hp
  | _, _, _, _, _, _, .nullKeep h, hs => by
    obtain ⟨_, rfl, h₁⟩ := seqEq_op1 hs; exact .nullKeep (MRAt.seqEq h h₁)
  | _, _, _, _, _, _, .ptrPtr h, hs => by
    obtain ⟨_, rfl, h₁⟩ := seqEq_op1 hs; exact .ptrPtr (MRAt.seqEq h h₁)
  | _, _, _, _, _, _, .ptrToInt h ht, hs => by
    obtain ⟨_, rfl, h₁⟩ := seqEq_op1 hs; exact .ptrToInt (MRAt.seqEq h h₁) ht
  | _, _, _, _, _, _, .intToPtr h, hs => by
    obtain ⟨_, rfl, h₁⟩ := seqEq_op1 hs; exact .intToPtr (MRAt.seqEq h h₁)
  | _, _, _, _, _, _, .convInt hk h ht, hs => by
    obtain ⟨_, rfl, h₁⟩ := seqEq_op1 hs; exact .convInt hk (MRAt.seqEq h h₁) ht
  | _, _, _, _, _, _, .convPtr hk h ht, hs => by
    obtain ⟨_, rfl, h₁⟩ := seqEq_op1 hs; exact .convPtr hk (MRAt.seqEq h h₁) ht
  | _, _, _, _, _, _, .unary h hk, hs => by
    obtain ⟨_, rfl, h₁⟩ := seqEq_op1 hs; exact .unary (MRAt.seqEq h h₁) hk
  | _, _, _, _, _, _, .builtin h hb, hs => by
    obtain ⟨_, rfl, h₁⟩ := seqEq_op1 hs; exact .builtin (MRAt.seqEq h h₁) hb
  | _, _, _, _, _, _, .vaStart h, hs => by
    obtain ⟨_, rfl, h₁⟩ := seqEq_op1 hs; exact .vaStart (MRAt.seqEq h h₁)
  | _, _, _, _, _, _, .vaEnd h, hs => by
    obtain ⟨_, rfl, h₁⟩ := seqEq_op1 hs; exact .vaEnd (MRAt.seqEq h h₁)
  | _, _, _, _, _, _, .vaArg hs' hok h, hs => by
    obtain ⟨_, rfl, h₁⟩ := seqEq_op1 hs; exact .vaArg hs' hok (MRAt.seqEq h h₁)
  | _, _, _, _, _, _, .logNot h hc, hs => by
    obtain ⟨_, rfl, h₁⟩ := seqEq_op1 hs; exact .logNot (MRAt.seqEq h h₁) hc
  | _, _, _, _, _, _, .toBool h hc, hs => by
    obtain ⟨_, rfl, h₁⟩ := seqEq_op1 hs; exact .toBool (MRAt.seqEq h h₁) hc
  | _, _, _, _, _, _, .arith ha hb h2 hk hr, hs => by
    obtain ⟨_, _, rfl, h₁, h₂⟩ := seqEq_op2 hs
    exact .arith (MRAt.seqEq ha h₁) (MRAt.seqEq hb h₂) (h2.seqEq h₂) hk hr
  | _, _, _, _, _, _, .cmpPtr ha hb h2, hs => by
    obtain ⟨_, _, rfl, h₁, h₂⟩ := seqEq_op2 hs
    exact .cmpPtr (MRAt.seqEq ha h₁) (MRAt.seqEq hb h₂) (h2.seqEq h₂)
  | _, _, _, _, _, _, .cmpInt hc ha hb h2, hs => by
    obtain ⟨_, _, rfl, h₁, h₂⟩ := seqEq_op2 hs
    exact .cmpInt hc (MRAt.seqEq ha h₁) (MRAt.seqEq hb h₂) (h2.seqEq h₂)
  | _, _, _, _, _, _, .ptrAdd ha hb h2 hp hv, hs => by
    obtain ⟨_, _, rfl, h₁, h₂⟩ := seqEq_op2 hs
    exact .ptrAdd (MRAt.seqEq ha h₁) (MRAt.seqEq hb h₂) (h2.seqEq h₂) hp hv
  | _, _, _, _, _, _, .ptrDiff ha hb h2 ht, hs => by
    obtain ⟨_, _, rfl, h₁, h₂⟩ := seqEq_op2 hs
    exact .ptrDiff (MRAt.seqEq ha h₁) (MRAt.seqEq hb h₂) (h2.seqEq h₂) ht
  | _, _, _, _, _, _, .vlaSizeof h, hs => by
    obtain ⟨_, rfl, h₁⟩ := seqEq_op1 hs; exact .vlaSizeof (MRAt.seqEq h h₁)
  | _, _, _, _, _, _, .vmPtrAdd ha hb h2 hl, hs => by
    obtain ⟨_, _, rfl, h₁, h₂⟩ := seqEq_op2 hs
    exact .vmPtrAdd (MRAt.seqEq ha h₁) (MRAt.seqEq hb h₂) (h2.seqEq h₂) hl
  | _, _, _, _, _, _, .vmPtrDiff ha hb h2 hl ht, hs => by
    obtain ⟨_, _, rfl, h₁, h₂⟩ := seqEq_op2 hs
    exact .vmPtrDiff (MRAt.seqEq ha h₁) (MRAt.seqEq hb h₂) (h2.seqEq h₂) hl ht
  | _, _, _, _, _, _, .vmPtrAddSz ha hb hk, hs => by
    obtain ⟨_, _, _, rfl, h₁, h₂, h₃⟩ := seqEq_op3 hs
    cases h₁; cases h₂
    exact .vmPtrAddSz ha hb (MRAt.seqEq hk h₃)
  | _, _, _, _, _, _, .vmPtrDiffSz ha hb hk ht, hs => by
    obtain ⟨_, _, _, rfl, h₁, h₂, h₃⟩ := seqEq_op3 hs
    cases h₁; cases h₂
    exact .vmPtrDiffSz ha hb (MRAt.seqEq hk h₃) ht
  | _, _, _, _, _, _, .vmPtrCompound hv hl hr h2 hs ha, hs' => by
    obtain ⟨_, _, rfl, h₁, h₂⟩ := seqEq_op2 hs'
    exact .vmPtrCompound hv (MLAt.seqEq hl h₁) (MRAt.seqEq hr h₂) (h2.seqEq h₂) hs ha
  | _, _, _, _, _, _, .vmPtrCompoundSz hv hl hr hk ha hh, hs' => by
    obtain ⟨_, _, _, rfl, h₁, h₂, h₃⟩ := seqEq_op3 hs'
    cases h₁; cases h₂
    exact .vmPtrCompoundSz hv hl hr (MRAt.seqEq hk h₃) ha (heldRead_seqEq hh h₃)
  | _, _, _, _, _, _, .vmPtrIncDec hv hl hs ha, hs' => by
    obtain ⟨_, rfl, h₁⟩ := seqEq_op1 hs'; exact .vmPtrIncDec hv (MLAt.seqEq hl h₁) hs ha
  | _, _, _, _, _, _, .vmPtrIncDecSz hv hl hk ha, hs' => by
    obtain ⟨_, _, rfl, h₁, h₂⟩ := seqEq_op2 hs'
    cases h₁
    exact .vmPtrIncDecSz hv hl (MRAt.seqEq hk h₂) ha
  | _, _, _, _, _, _, .vlaBound h hx ha hl, hs => by
    obtain ⟨_, rfl, h₁⟩ := seqEq_op1 hs; exact .vlaBound (MRAt.seqEq h h₁) hx ha hl
  | _, _, _, _, _, _, .vlaBoundRight hn h, hs => by
    obtain ⟨_, _, rfl, h₁⟩ := seqEq_seqd hs; exact .vlaBoundRight hn (MRAt.seqEq h h₁)
  | _, _, _, _, _, _, .logAnd h hc hl ht, hs => by
    obtain ⟨_, rfl, h₁⟩ := seqEq_op1 hs; exact .logAnd (MRAt.seqEq h h₁) hc hl ht
  | _, _, _, _, _, _, .logOr h hc hl ht, hs => by
    obtain ⟨_, rfl, h₁⟩ := seqEq_op1 hs; exact .logOr (MRAt.seqEq h h₁) hc hl ht
  | _, _, _, _, _, _, .logRight hnd hn h ht, hs => by
    obtain ⟨_, _, rfl, h₁⟩ := seqEq_seqd hs; exact .logRight hnd hn (MRAt.seqEq h h₁) ht
  | _, _, _, _, _, _, .condVoid hv h hc hl₁ hl₂, hs => by
    obtain ⟨_, rfl, h₁⟩ := seqEq_op1 hs; exact .condVoid hv (MRAt.seqEq h h₁) hc hl₁ hl₂
  | _, _, _, _, _, _, .condVoidRight hv hn₁ hn₂ h, hs => by
    obtain ⟨_, _, rfl, h₁⟩ := seqEq_seqd hs; exact .condVoidRight hv hn₁ hn₂ (MRAt.seqEq h h₁)
  | _, _, _, _, _, _, .condVal hv h hc ht hl₁ hl₂, hs => by
    obtain ⟨_, rfl, h₁⟩ := seqEq_op1 hs; exact .condVal hv (MRAt.seqEq h h₁) hc ht hl₁ hl₂
  | _, _, _, _, _, _, .condValRight hv hn₁ hn₂ hn₃ h, hs => by
    obtain ⟨_, _, rfl, h₁⟩ := seqEq_seqd hs; exact .condValRight hv hn₁ hn₂ hn₃ (MRAt.seqEq h h₁)
  | _, _, _, _, _, _, .comma h hl, hs => by
    obtain ⟨_, rfl, h₁⟩ := seqEq_op1 hs; exact .comma (MRAt.seqEq h h₁) hl
  | _, _, _, _, _, _, .commaRight hn h, hs => by
    obtain ⟨_, _, rfl, h₁⟩ := seqEq_seqd hs; exact .commaRight hn (MRAt.seqEq h h₁)
  | _, _, _, _, _, _, .addrOf h, hs => by
    obtain ⟨_, rfl, h₁⟩ := seqEq_op1 hs; exact .addrOf (MLAt.seqEq h h₁)
  | _, _, _, _, _, _, .assign hl ht hr h2 ha hv, hs => by
    obtain ⟨_, _, rfl, h₁, h₂⟩ := seqEq_op2 hs
    exact .assign (MLAt.seqEq hl h₁) ht (MRAt.seqEq hr h₂) (h2.seqEq h₂) ha hv
  | _, _, _, _, _, _, .vassign hl ht hr h2 ha hv hk, hs => by
    obtain ⟨_, _, rfl, h₁, h₂⟩ := seqEq_op2 hs
    exact .vassign (MLAt.seqEq hl h₁) ht (MRAt.seqEq hr h₂) (h2.seqEq h₂) ha hv hk
  | _, _, _, _, _, _, .aload h ha ho, hs => by
    obtain ⟨_, rfl, h₁⟩ := seqEq_op1 hs; exact .aload (MLAt.seqEq h h₁) ha ho
  | _, _, _, _, _, _, .bfload h ha, hs => by
    obtain ⟨_, rfl, h₀⟩ := seqEq_op1 hs; obtain ⟨_, rfl, h₁⟩ := seqEq_op1 h₀; exact .bfload (MLAt.seqEq h h₁) ha
  | _, _, _, _, _, _, .bfincDec h ha hs' hk, hs => by
    obtain ⟨_, rfl, h₀⟩ := seqEq_op1 hs; obtain ⟨_, rfl, h₁⟩ := seqEq_op1 h₀; exact .bfincDec (MLAt.seqEq h h₁) ha hs' hk
  | _, _, _, _, _, _, .bfassign hl ha hr h2, hs => by
    obtain ⟨_, _, rfl, h₀, h₂⟩ := seqEq_op2 hs
    obtain ⟨_, rfl, h₁⟩ := seqEq_op1 h₀
    exact .bfassign (MLAt.seqEq hl h₁) ha (MRAt.seqEq hr h₂) (h2.seqEq h₂)
  | _, _, _, _, _, _, .bfcompound hl ha hr h2 hc hk har, hs => by
    obtain ⟨_, _, rfl, h₀, h₂⟩ := seqEq_op2 hs
    obtain ⟨_, rfl, h₁⟩ := seqEq_op1 h₀
    exact .bfcompound (MLAt.seqEq hl h₁) ha (MRAt.seqEq hr h₂) (h2.seqEq h₂) hc hk har
  | _, _, _, _, _, _, .astore hl ha ho hr h2, hs => by
    obtain ⟨_, _, rfl, h₁, h₂⟩ := seqEq_op2 hs
    exact .astore (MLAt.seqEq hl h₁) ha ho (MRAt.seqEq hr h₂) (h2.seqEq h₂)
  | _, _, _, _, _, _, .axchg hl ha hr h2, hs => by
    obtain ⟨_, _, rfl, h₁, h₂⟩ := seqEq_op2 hs
    exact .axchg (MLAt.seqEq hl h₁) ha (MRAt.seqEq hr h₂) (h2.seqEq h₂)
  | _, _, _, _, _, _, .armwOld h₁ h₂ h₃ h₄ h₅ h₆ hl hr h2, hs => by
    obtain ⟨_, _, rfl, e₁, e₂⟩ := seqEq_op2 hs
    exact .armwOld h₁ h₂ h₃ h₄ h₅ h₆ (MLAt.seqEq hl e₁) (MRAt.seqEq hr e₂) (h2.seqEq e₂)
  | _, _, _, _, _, _, .armwNew h₁ h₂ h₃ h₄ h₅ h₆ hl hr h2 h₇, hs => by
    obtain ⟨_, _, rfl, e₁, e₂⟩ := seqEq_op2 hs
    exact .armwNew h₁ h₂ h₃ h₄ h₅ h₆ (MLAt.seqEq hl e₁) (MRAt.seqEq hr e₂) (h2.seqEq e₂) h₇
  | _, _, _, _, _, _, .afence, hs => by
    obtain ⟨_, rfl, h₁⟩ := seqEq_opL hs; cases h₁; exact .afence
  | _, _, _, _, _, _, .asfence, hs => by
    obtain ⟨_, rfl, h₁⟩ := seqEq_opL hs; cases h₁; exact .asfence
  | _, _, _, _, _, _, .compound hl hr h2 h₃ h₄ h₅ h₆ h₇, hs => by
    obtain ⟨_, _, rfl, h₁, h₂⟩ := seqEq_op2 hs
    exact .compound (MLAt.seqEq hl h₁) (MRAt.seqEq hr h₂) (h2.seqEq h₂) h₃ h₄ h₅ h₆ h₇
  | _, _, _, _, _, _, .ptrCompound hl hr h2 ha hp hv, hs => by
    obtain ⟨_, _, rfl, h₁, h₂⟩ := seqEq_op2 hs
    exact .ptrCompound (MLAt.seqEq hl h₁) (MRAt.seqEq hr h₂) (h2.seqEq h₂) ha hp hv
  | _, _, _, _, _, _, .incDec hl h₂ h₃ h₄ h₅, hs => by
    obtain ⟨_, rfl, h₁⟩ := seqEq_op1 hs; exact .incDec (MLAt.seqEq hl h₁) h₂ h₃ h₄ h₅
  | _, _, _, _, _, _, .ptrIncDec hl ha, hs => by
    obtain ⟨_, rfl, h₁⟩ := seqEq_op1 hs; exact .ptrIncDec (MLAt.seqEq hl h₁) ha
  | _, _, _, _, _, _, .overflow hk ha h₃ h₄ h₅, hs => by
    obtain ⟨_, rfl, h₁⟩ := seqEq_opL hs; exact .overflow hk (MArgsAt.seqEq ha h₁) h₃ h₄ h₅
  | _, _, _, _, _, _, .memcpy hk ha, hs => by
    obtain ⟨_, rfl, h₁⟩ := seqEq_opL hs; exact .memcpy hk (MArgsAt.seqEq ha h₁)
  | _, _, _, _, _, _, .vaCopy ha, hs => by
    obtain ⟨_, rfl, h₁⟩ := seqEq_opL hs; exact .vaCopy (MArgsAt.seqEq ha h₁)
  | _, _, _, _, _, _, .assignAgg hk hl he hz, hs => by
    obtain ⟨_, _, rfl, h₁, h₂⟩ := seqEq_op2 hs
    rw [seqEq_flat h₂ (by simp [Flat, Leafy])]
    exact .assignAgg hk (MLAt.seqEq hl h₁) he hz
  | _, _, _, _, _, _, .assignAggOp hk hl he hz, hs => by
    obtain ⟨_, _, rfl, h₁, h₂⟩ := seqEq_op2 hs
    obtain ⟨_, rfl, h₃⟩ := seqEq_op1 h₂
    exact .assignAggOp hk (MLAt.seqEq hl h₁) (MLAt.seqEq he h₃) hz
  | _, _, _, _, _, _, .callVoid hc ha ho h₄ h₅ h₆ h₇, hs => by
    obtain ⟨_, _, rfl, h₁, h₂⟩ := seqEq_opCons hs
    exact .callVoid (MCalleeAt.seqEq hc h₁) (MArgsAt.seqEq ha h₂) (orSrc_seqEqL ho h₂) h₄ h₅ h₆ h₇
  | _, _, _, _, _, _, .callVal hc ha ho h₄ h₅ h₆ h₇, hs => by
    obtain ⟨_, _, rfl, h₁, h₂⟩ := seqEq_opCons hs
    exact .callVal (MCalleeAt.seqEq hc h₁) (MArgsAt.seqEq ha h₂) (orSrc_seqEqL ho h₂) h₄ h₅ h₆ h₇
  | _, _, _, _, _, _, .fltConv hk h ht hb hst hv, hs => by
    obtain ⟨_, rfl, h₁⟩ := seqEq_op1 hs; exact .fltConv hk (MRAt.seqEq h h₁) ht hb hst hv
  | _, _, _, _, _, _, .fneg h hk, hs => by
    obtain ⟨_, rfl, h₁⟩ := seqEq_op1 hs; exact .fneg (MRAt.seqEq h h₁) hk
  | _, _, _, _, _, _, .farith ha hb h2 hk ho, hs => by
    obtain ⟨_, _, rfl, h₁, h₂⟩ := seqEq_op2 hs
    exact .farith (MRAt.seqEq ha h₁) (MRAt.seqEq hb h₂) (h2.seqEq h₂) hk ho
  | _, _, _, _, _, _, .fcmp hc ha hb h2 hk, hs => by
    obtain ⟨_, _, rfl, h₁, h₂⟩ := seqEq_op2 hs
    exact .fcmp hc (MRAt.seqEq ha h₁) (MRAt.seqEq hb h₂) (h2.seqEq h₂) hk
  | _, _, _, _, _, _, .fcompound hl hr h2 h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀, hs => by
    obtain ⟨_, _, rfl, h₁, h₂⟩ := seqEq_op2 hs
    exact .fcompound (MLAt.seqEq hl h₁) (MRAt.seqEq hr h₂) (h2.seqEq h₂) h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀
  | _, _, _, _, _, _, .fincDec hl h₂ h₃ h₄ h₅, hs => by
    obtain ⟨_, rfl, h₁⟩ := seqEq_op1 hs; exact .fincDec (MLAt.seqEq hl h₁) h₂ h₃ h₄ h₅

theorem MLAt.seqEq {fl : Bool} : ∀ {e e' n code a n'}, MLAt X G ρ m fl e n code a n' → SeqEq e e' → MLAt X G ρ m fl e' n code a n'
  | _, _, _, _, _, _, h@(.src _), hs | _, _, _, _, _, _, h@(.loc ..), hs => by
    rw [seqEq_flat hs (by simp [Flat, Leafy])]; exact h
  | _, _, _, _, _, _, .deref h, hs => by
    obtain ⟨_, rfl, h₁⟩ := seqEq_op1 hs; exact .deref (MRAt.seqEq h h₁)
  | _, _, _, _, _, _, .member h hm, hs => by
    obtain ⟨_, rfl, h₁⟩ := seqEq_op1 hs; exact .member (MLAt.seqEq h h₁) hm

theorem MCalleeAt.seqEq {fl : Bool} : ∀ {e e' n code c n'}, MCalleeAt X G ρ m fl e n code c n' → SeqEq e e' →
    MCalleeAt X G ρ m fl e' n code c n'
  | _, _, _, _, _, _, h@(.src _), hs | _, _, _, _, _, _, h@(.val ..), hs => by
    rw [seqEq_flat hs (by simp [Flat, Leafy])]; exact h
  | _, _, _, _, _, _, .indirect h, hs => .indirect (MRAt.seqEq h hs)

theorem MArgsAt.seqEq {fl : Bool} : ∀ {ks ks' n code vs n'}, MArgsAt X G ρ m fl ks n code vs n' → SeqEqL ks ks' →
    MArgsAt X G ρ m fl ks' n code vs n'
  | _, _, _, _, _, _, .nil, hs => by cases hs; exact .nil
  | _, _, _, _, _, _, .cons h ha ho, hs => by
    cases hs with
    | cons h₁ h₂ => exact .cons (MRAt.seqEq h h₁) (MArgsAt.seqEq ha h₂) (orSrc_seqEqL ho h₂)
end

end VerifiedCC.Proof.Lower
