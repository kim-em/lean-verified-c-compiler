/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.ExprMidEnterBf

/-!
# A combined head's lowered load, at every head

`own_enter`, at any `bf`: a combined head's own code starts with its
lowered load, and each step of it gives C going wrong or the stage
beginning (`MidHAt`), after C catches up on the operands; with no step C
goes wrong. Its integer, pointer and floating cases (the floating ones of
ordinary lvalues) are `ExprMidEnter`'s entry lemmas; at `bf := true`
(BF-4b-iii-c-2) the bit-field compound assignment in an integer
computation type and `++`/`--` are `ExprMidEnterBf`'s (`enter_bfcompound`,
`enter_bfincDec`), a step of the lowered `bfload` beginning their state
`BfMidH` (carried by `MidHAt.bf`) or C going wrong, given the volatile
condition at that `bfload` (`hbfv`, `BfLoadVolOK`).
`midEnter_holds` (at `bf := false`, the seam `MidEnterAt`) and
`exprMatch_step_all` follow. They are here, not in `ExprMidEnter`, as the
bit-field entry lemmas import that module.

Owner: lane A (`Lower.correct`).
-/

namespace VerifiedCC.Proof.Lower

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.IR VerifiedCC.Compile VerifiedCC.Compile.Lower
open VerifiedCC.Sem VerifiedCC.C.Mem VerifiedCC.Proof.CStep VerifiedCC.Proof.Progress VerifiedCC.Frontend
variable {bf : Bool}

section
variable {L : C.Linked} {a : C.Act} {G : Cfg.Ctx} {ρ : Cfg.Temps} {m : C.Mem}

/-- The typing of a node of the integer slice at the flag (`node'`), at
any `bf` (as `tr_nodeAt`): a node that is no bit-field designator. -/
theorem tr_nodeAtB {am mem : Bool} {vo : Bool} {fl bf : Bool} {Y : Typed.Ctx} {nd ty ks}
    (h : TRAt Y ⟨fl, vo, false, am, mem⟩ (.op nd ty ks) bf)
    (hl : ∀ c l, Typed.lvalue Y (.mk nd ty c l) fl false vo am bf = false) (hc : ∀ c l, Typed.callee Y (.mk nd ty c l) = false)
    (hb : ∀ c l, Typed.bfLvalue Y (.mk nd ty c l) fl false vo am = false)
    (hf : Typed.fltNode ty nd = false)
    (ha : ∀ c l, ¬ AggSrcT Y ⟨fl, vo, false, am, mem⟩ (.mk nd ty c l) bf := by intro _ _; simp [AggSrcT]) :
    Typed.node' Y ty nd fl false vo am bf = true := by
  obtain ⟨⟨c, l, hst⟩, -⟩ := tr_op h
  rcases hst with h | h | h | h | ⟨-, h⟩
  · cases fl <;> simpa [Typed.expr, hf] using h
  · rw [hl] at h; cases h
  · rw [hc] at h; cases h
  · exact (ha c l h).elim
  · rw [hb] at h; cases h

/-- `Ent.op1L` with the operand a bit-field designator: its operand `k`
caught up to `.loc q fp`, or C goes wrong in it. -/
theorem Ent.bf1L {n ty x c i bty k p} {P : C.RExpr → Prop} (hk : CUL L a G ρ k m p)
    (h : ∀ q fp, RStar L a k m (.loc q fp) m → p.eval G ρ = some (.ptr q) →
      Ent L a (.op n ty [.op (.bitField x c i) bty [.loc q fp]]) m P) :
    Ent L a (.op n ty [.op (.bitField x c i) bty [k]]) m P := by
  have hK : IsCtx (fun z => C.RExpr.op n ty [.op (.bitField x c i) bty [z]]) :=
    (isCtx_one _ _).comp (isCtx_one _ _)
  rcases hk with ⟨q, fp, hs, hq⟩ | hw
  · exact Ent.pre (hs.ctx hK) (h q fp hs hq)
  · exact .inl (hw.ctx hK)

/-- `Ent.op2L` with the first operand a bit-field designator. -/
theorem Ent.bf2L {n ty x c i bty ka kb pa rb} {P : C.RExpr → Prop} (ha : CUL L a G ρ ka m pa) (hb : CU L a G ρ kb m rb)
    (h : ∀ q fx y fy, RStar L a ka m (.loc q fx) m → pa.eval G ρ = some (.ptr q) → ValR G ρ y rb →
      Ent L a (.op n ty [.op (.bitField x c i) bty [.loc q fx], .val y fy]) m P) :
    Ent L a (.op n ty [.op (.bitField x c i) bty [ka], kb]) m P := by
  have hKl : IsCtx (fun z => C.RExpr.op n ty [.op (.bitField x c i) bty [z], kb]) :=
    (isCtx_two_left _ _ _).comp (isCtx_one _ _)
  rcases ha with ⟨q, fx, hsa, hq⟩ | hw
  · have hKr : IsCtx (fun z => C.RExpr.op n ty [.op (.bitField x c i) bty [.loc q fx], z]) := isCtx_two_right _ _ _
    rcases hb with ⟨y, fy, hsb, hy⟩ | hw
    · exact Ent.pre ((hsa.ctx hKl).trans (hsb.ctx hKr)) (h q fx y fy hsa hq hy)
    · exact .inl (Wrongs.pre (hsa.ctx hKl) (hw.ctx hKr))
  · exact .inl (hw.ctx hKl)

/-- An `Ent` of a `BfMidH` is one of `MidHAt.bf`. -/
theorem Ent.bfMid {k : C.RExpr} {G' : Cfg.Ctx} {ρ₀ : Cfg.Temps} {es cs fl n₀ ρ' mL' code r₀ n₀'}
    (h : Ent L a k m (fun h' => BfMidH G' ρ₀ m Target.x86_64_linux es cs h' n₀ ρ' mL' code r₀ n₀')) :
    Ent L a k m (fun h' => MidHAt G' ρ₀ m es cs fl h' n₀ ρ' mL' code r₀ n₀') :=
  h.imp id fun ⟨h', hs, hp⟩ => ⟨h', hs, .bf hp⟩

variable {X : ECtx} {Y : Typed.Ctx} in
/-- **A combined head's load**, at any `bf`: the head's own code starts
with the load, and each step of it gives C going wrong or the stage
beginning (after C catches up on the operands); no step makes C go
wrong. At `bf := true`, for a bit-field compound assignment in an integer
computation type or a `++`/`--`, given the volatile condition at the
lowered `bfload` (`hbfv`, `BfLoadVolOK`, as `own_headOK`'s): a step of the
`bfload` begins `BfMidH` (`MidHAt.bf`) or C goes wrong (as for a settled
right operand that is no integer), and a `bfload` with no step (as at a
null designator, where `hbfv` holds vacuously) makes C go wrong
(`enter_bfcompound`, `enter_bfincDec`); at `bf := false` they have no
typing. -/
theorem own_enter {bf am mem : Bool} {fl : Bool} {vo : Bool} {h : C.RExpr} {n₀ c₀ r₀ n₀' mL} (hAt : AtomR X G L a) (hE : X.P.enums = Y.P.enums)
    (hcs : L.comps a.unit = X.P.composites)
    (hT : L.target = Target.x86_64_linux) (hg : GRAt L a bf h) (ht : TRAt Y ⟨fl, vo, false, am, mem⟩ h bf) (ho : OwnAt X G ρ m fl h n₀ c₀ r₀ n₀')
    (hcomb : CombinedHead h) (hm : MemEq m mL) (hw : C.MInv m) (hva : VolAccAt L a h m)
    (hbfv : bf = true → ∀ {op ty x c' i bty k₀ ks p bo sz w sg n₁ rest'},
      h = .op op ty (.op (.bitField x c' i) bty [k₀] :: ks) →
      c₀ = .instr (.bfload (⟨n₁⟩ : Temp (.int w sg)) p bo sz) :: rest' → BfLoadVolOK L a G ρ m x c' i k₀ p bo := by
      intro h; cases h) :
    ∃ i rest, c₀ = .instr i :: rest ∧ Cfg.isCall i = false ∧ Cfg.isVol i = false ∧ i.isVaArg = false ∧
      i.isAtomic = false ∧ (∀ ρ' mL', InstrStep G ρ i mL ρ' mL' →
        Ent L a h m (fun h' => MidHAt G ρ m X.P.enums X.P.composites fl h' n₀ ρ' mL' rest r₀ n₀')) ∧
      ((¬ ∃ ρ' mL', InstrStep G ρ i mL ρ' mL') → Wrongs L a h m) := by
  have hXT : X.T = Target.x86_64_linux := hAt.T
  cases bf <;> cases ho with
  | @compound _ _ _ _ _ _ tc fc _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hl hr h₁ h₂ hal hk har =>
    have hcl := MLAt.catchUp (m := m) hAt hE hl rfl (gr_kid hg (by simp)) (tr_kid ht (by simp))
    have hcr := MRAt.catchUp (m := m) hAt hE hr rfl (gr_kid hg (by simp)) (tr_kid ht (by simp))
    have bl := MLAt.bounds hl
    have br := MRAt.bounds hr
    have hns := nis_of_gr hg (fun _ _ _ _ h => by cases h) (fun _ _ h => by cases h)
    obtain ⟨hv, -, ⟨-, ⟨kl, hkl⟩, ⟨kc, hkc⟩⟩ | hflt⟩ := id hns
    rotate_left
    · unfold C.FltCompoundInSlice at hflt
      obtain ⟨-, ⟨_, _, -, -, hf⟩, -⟩ := hflt
      cases hk <;> simp [C.arithFltOf] at hf
    have hty := tr_nodeAtB ht (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (by simp [Typed.fltNode, flt?_none_of_int h₂])
    simp only [Typed.node', Bool.and_eq_true, Bool.not_eq_true'] at hty
    replace hty := hty.1
    replace h₁ := styOf?_unflag h₁ (fun _ h => by cases h)
    replace h₂ := styOf?_unflag h₂ (fun _ h => by cases h)
    rw [hAt.enums] at hkl
    replace hkl := int_of_intKindIn_sty hkl h₁
    have hconv : Typed.compoundConv tc fc = true := hty.2.1
    have hnbl : kl ≠ .bool := ne_bool_of_hl hty.1.1.1.1.1.1.2 hty.2.2 (by rw [← hE]; exact hkl)
    have hnbc : kc ≠ .bool := ne_bool_arithAt hty.1.1.1.1.1.1.1.1 hkc
    rw [hXT] at h₁ h₂ hal
    have hct : CompTy Target.x86_64_linux X.P.enums _ _ _ _ _ _ _ _ _ kl kc :=
      ⟨hkl, hkc, (styOf?_of_hl hkl).symm.trans h₁, by rw [← hkc]; exact h₂, hk, hnbl, hnbc, hconv⟩
    simp only [hXT]
    refine ⟨_, _, rfl, rfl, rfl, rfl, rfl, fun ρ' mL' hs => ?_, fun hn => ?_⟩
    · exact Ent.op2L hcl hcr fun q fx y fy hq hy hs₀ =>
        (enter_compound (cs := X.P.composites) hAt.enums hT hct hv hal har (br.2.2 _ rfl) (bl.2.2.mono br.1) (Nat.le_trans bl.1 br.1) hns hq hy hm
          (hva.star hs₀)).1 ρ' mL' hs
    · exact (Ent.op2L (P := fun _ => False) hcl hcr fun q fx y fy hq hy hs₀ => .inl
        ((enter_compound (cs := X.P.composites) (fl := fl) hAt.enums hT hct hv hal har (br.2.2 _ rfl) (bl.2.2.mono br.1) (Nat.le_trans bl.1 br.1) hns hq hy hm
          (hva.star hs₀)).2
          hn)).wrongs
  | incDec hl h₁ h₂ hal hk =>
    have hcl := MLAt.catchUp (m := m) hAt hE hl rfl (gr_kid hg (by simp)) (tr_kid ht (by simp))
    have bl := MLAt.bounds hl
    have hns := nis_of_gr hg (fun _ _ _ _ h => by cases h) (fun _ _ h => by cases h)
    obtain ⟨hv, -, ⟨-, ⟨kl, hkl⟩, ⟨kc, hkc⟩⟩ | hflt⟩ := id hns
    rotate_left
    · unfold C.FltIncDecInSlice at hflt
      obtain ⟨_, _, -, -, -, hf⟩ := hflt
      cases hk <;> simp [C.arithFltOf] at hf
    have hty := tr_nodeAtB ht (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
      (by simp [Typed.fltNode, Typed.isFlt, Typed.fltOf, flt?_none_of_int h₁])
    simp only [Typed.node', Bool.and_eq_true, Bool.not_eq_true'] at hty
    replace hty := hty.1
    replace h₁ := styOf?_unflag h₁ (fun _ h => by cases h)
    replace h₂ := styOf?_unflag h₂ (fun _ h => by cases h)
    rw [hAt.enums] at hkl
    replace hkl := int_of_intKindIn_sty hkl h₁
    have hnbl : kl ≠ .bool := ne_bool_of_hl hty.1.1.1.2 hty.2.2 (by rw [← hE]; exact hkl)
    have hnbc : kc ≠ .bool := ne_bool_arithAt hty.1.1.1.1.1 hkc
    rw [hXT] at h₁ h₂ hal
    have hit : IncTy Target.x86_64_linux X.P.enums _ _ _ _ _ _ _ kl kc :=
      ⟨hkl, hkc, (styOf?_of_hl hkl).symm.trans h₁, by rw [← hkc]; exact h₂, hk, hnbl, hnbc⟩
    simp only [hXT]
    refine ⟨_, _, rfl, rfl, rfl, rfl, rfl, fun ρ' mL' hs => ?_, fun hn => ?_⟩
    · exact Ent.op1L hcl fun q fp hq hs₀ => (enter_incDec (cs := X.P.composites) (fl := fl) hAt.enums hT hit hv hal bl.2.2 bl.1 hq hm (hva.star hs₀)).1 ρ' mL' hs
    · exact (Ent.op1L (P := fun _ => False) hcl fun q fp hq hs₀ => .inl
        ((enter_incDec (cs := X.P.composites) (fl := fl) hAt.enums hT hit hv hal bl.2.2 bl.1 hq hm (hva.star hs₀)).2 hn)).wrongs
  | @ptrCompound _ _ _ _ _ _ _ _ _ _ _ vi _ _ _ _ _ hl hr hal hx hvi =>
    have hcl := MLAt.catchUp (m := m) hAt hE hl rfl (gr_kid hg (by simp)) (tr_kid ht (by simp))
    have hcr := MRAt.catchUp (m := m) hAt hE hr rfl (gr_kid hg (by simp)) (tr_kid ht (by simp))
    have bl := MLAt.bounds hl
    have br := MRAt.bounds hr
    have hns := nis_of_gr hg (fun _ _ _ _ h => by cases h) (fun _ _ h => by cases h)
    obtain ⟨hv, hsome⟩ := hns
    have hty := tr_nodeAtB ht (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) rfl
    simp only [Typed.node', Bool.and_eq_true] at hty
    replace hty := hty.1
    obtain ⟨⟨⟨⟨⟨-, hptr⟩, -⟩, -⟩, -⟩, hsz⟩ := hty
    have hsz : 0 < _ := of_decide_eq_true hsz
    obtain ⟨τ, hτ, hnf⟩ := isPtr_invAt hptr
    rw [← hE] at hτ
    rw [hXT] at hal
    rw [hT, hAt.enums] at hsome
    obtain ⟨c, hacc, hcr⟩ := access_chunkR rfl (styOf?_sliceAt hτ) hal hsome
    rw [hcr.eq (by simp [sty]) (access_notFnAt hτ (isFnPtr_ptr_obj hnf) hacc)] at hacc
    obtain ⟨w, sg, ek, rfl⟩ : ∃ w sg ek, vi = (⟨.int w sg, ek⟩ : AExpr) := by cases hx <;> exact ⟨_, _, _, rfl⟩
    refine ⟨_, _, rfl, rfl, rfl, rfl, rfl, fun ρ' mL' hs => ?_, fun hn => ?_⟩
    · exact Ent.op2L hcl hcr fun q fx y fy hq hy hs₀ =>
        (enter_ptrCompound (cs := X.P.composites) hAt.enums hT hv hacc hx hsz hw (br.2.2 _ rfl) (bl.2.2.mono br.1) (Nat.le_trans bl.1 br.1)
          ⟨hv, by rw [hT, hAt.enums, hacc]; rfl⟩ hq hy hm (hva.star hs₀)).1 ρ' mL' hs
    · exact (Ent.op2L (P := fun _ => False) hcl hcr fun q fx y fy hq hy hs₀ => .inl
        ((enter_ptrCompound (cs := X.P.composites) (fl := fl) hAt.enums hT hv hacc hx hsz hw (br.2.2 _ rfl) (bl.2.2.mono br.1) (Nat.le_trans bl.1 br.1)
          ⟨hv, by rw [hT, hAt.enums, hacc]; rfl⟩ hq hy hm (hva.star hs₀)).2 hn)).wrongs
  | ptrIncDec hl hal =>
    have hcl := MLAt.catchUp (m := m) hAt hE hl rfl (gr_kid hg (by simp)) (tr_kid ht (by simp))
    have bl := MLAt.bounds hl
    have hns := nis_of_gr hg (fun _ _ _ _ h => by cases h) (fun _ _ h => by cases h)
    obtain ⟨hv, hsome⟩ := hns
    have hty := tr_nodeAtB ht (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) rfl
    simp only [Typed.node', Bool.and_eq_true] at hty
    replace hty := hty.1
    obtain ⟨⟨-, hptr⟩, -⟩ := hty
    obtain ⟨τ, hτ, hnf⟩ := isPtr_invAt hptr
    rw [← hE] at hτ
    rw [hXT] at hal
    rw [hT, hAt.enums] at hsome
    obtain ⟨c, hacc, hcr⟩ := access_chunkR rfl (styOf?_sliceAt hτ) hal hsome
    rw [hcr.eq (by simp [sty]) (access_notFnAt hτ (isFnPtr_ptr_obj hnf) hacc)] at hacc
    refine ⟨_, _, rfl, rfl, rfl, rfl, rfl, fun ρ' mL' hs => ?_, fun hn => ?_⟩
    · exact Ent.op1L hcl fun q fp hq hs₀ =>
        (enter_ptrIncDec (cs := X.P.composites) hAt.enums hT hv hacc bl.2.2 bl.1 ⟨hv, by rw [hT, hAt.enums, hacc]; rfl⟩ hq hm (hva.star hs₀)).1 ρ' mL' hs
    · exact (Ent.op1L (P := fun _ => False) hcl fun q fp hq hs₀ => .inl
        ((enter_ptrIncDec (cs := X.P.composites) (fl := fl) hAt.enums hT hv hacc bl.2.2 bl.1 ⟨hv, by rw [hT, hAt.enums, hacc]; rfl⟩ hq hm (hva.star hs₀)).2 hn)).wrongs
  | fcompound hl hr h₁ h₂ hnb hal hk ho hy hz =>
    have hcl := MLAt.catchUp (m := m) hAt hE hl rfl (gr_kid hg (by simp)) (tr_kid ht (by simp))
    have hcr := MRAt.catchUp (m := m) hAt hE hr rfl (gr_kid hg (by simp)) (tr_kid ht (by simp))
    have bl := MLAt.bounds hl
    have br := MRAt.bounds hr
    have hns := nis_of_gr hg (fun _ _ _ _ h => by cases h) (fun _ _ h => by cases h)
    obtain ⟨fk, hfk, -⟩ := styOf_flt_inv h₂
    obtain ⟨hv, -, ⟨-, -, ⟨kc, hkc⟩⟩ | hflt⟩ := id hns
    · rw [hfk] at hkc; cases hkc
    obtain ⟨⟨c, l, hsrc⟩, -⟩ := tr_op ht
    obtain ⟨htc, hfc⟩ := fcomp_kinds hsrc hfk
    rw [hXT] at h₁ h₂ hal hk
    rw [hT] at hflt
    have hty : FCompTy Target.x86_64_linux X.P.enums _ _ _ _ _ _ _ _ _ := ⟨h₁, h₂, hnb, hk, ho, htc, hfc, hAt.enums ▸ hflt⟩
    simp only [hXT]
    refine ⟨_, _, rfl, rfl, rfl, rfl, rfl, fun ρ' mL' hs => ?_, fun hn => ?_⟩
    · exact Ent.op2L hcl hcr fun q fx y fy hq hy' hs₀ =>
        (enter_fcompound (cs := X.P.composites) hAt.enums hT hty hv hal hy hz (br.2.2 _ rfl) (bl.2.2.mono br.1) (Nat.le_trans bl.1 br.1) hq hy'
          hm (hva.star hs₀)).1 ρ' mL' hs
    · exact (Ent.op2L (P := fun _ => False) hcl hcr fun q fx y fy hq hy' hs₀ => .inl
        ((enter_fcompound (cs := X.P.composites) hAt.enums hT hty hv hal hy hz (br.2.2 _ rfl) (bl.2.2.mono br.1) (Nat.le_trans bl.1 br.1) hq hy'
          hm (hva.star hs₀)).2 hn)).wrongs
  | fincDec hl h₁ h₂ hal hk =>
    have hcl := MLAt.catchUp (m := m) hAt hE hl rfl (gr_kid hg (by simp)) (tr_kid ht (by simp))
    have bl := MLAt.bounds hl
    have hns := nis_of_gr hg (fun _ _ _ _ h => by cases h) (fun _ _ h => by cases h)
    obtain ⟨fk, hfk, -⟩ := styOf_flt_inv h₁
    obtain ⟨hv, -, ⟨-, ⟨kl, hkl⟩, -⟩ | hflt⟩ := id hns
    · rw [hfk] at hkl; cases hkl
    rw [hXT] at h₁ hal hk
    rw [hT] at hflt
    have hacc := accessOf_styT h₁ (by rw [hfk]; exact fun h => by cases h) (fun h => by cases h) hal
      (fun _ h => nomatch hfk.symm.trans h)
    simp only [hXT]
    refine ⟨_, _, rfl, rfl, rfl, rfl, rfl, fun ρ' mL' hs => ?_, fun hn => ?_⟩
    · exact Ent.op1L hcl fun q fp hq hs₀ => (enter_fincDec (cs := X.P.composites) hAt.enums hT hv hacc hk hflt bl.2.2 bl.1 hq hm (hva.star hs₀)).1 ρ' mL' hs
    · exact (Ent.op1L (P := fun _ => False) hcl fun q fp hq hs₀ => .inl
        ((enter_fincDec (cs := X.P.composites) hAt.enums hT hv hacc hk hflt bl.2.2 bl.1 hq hm (hva.star hs₀)).2 hn)).wrongs
  | cond hc => cases hc <;> exact hcomb.elim
  | ptrConv hc => cases hc <;> exact hcomb.elim
  | ovf hc => cases hc <;> exact hcomb.elim
  | copy hc => cases hc <;> exact hcomb.elim
  | va hc => cases hc <;> exact hcomb.elim
  -- The bit-field accesses have no typing at `bf := false`; at `bf := true`
  -- they are the entry lemmas' (BF-4b-iii-c-2): the compound assignment in
  -- an integer computation type and `++`/`--`, each a step to `BfMidH` or
  -- C going wrong (`Wrongs`).
  | @bfcompound _ _ k _ ct tc fc _ _ x c' i bty _ _ kd kr _ a' _ _ n₂ bo sz w s wc sc _ hl hb hr h₂ hk har =>
    first
    | exact (not_tr_bfKid ht).elim
    | have hgd := gr_kid' hg (List.Mem.head _)
      have htd := tr_kid ht (List.Mem.head _)
      have hcl := MLAt.catchUp (m := m) hAt hE hl rfl (gr_kid' hgd (List.Mem.head _)) (tr_kid htd (List.Mem.head _))
      have hcr := MRAt.catchUp (m := m) hAt hE hr rfl (gr_kid hg (by simp)) (tr_kid ht (by simp))
      have bl := MLAt.bounds hl
      have br := MRAt.bounds hr
      obtain ⟨kb, hkb⟩ := gr_bfInt hg
      have hns := nis_of_gr hg (fun _ _ _ _ h => by cases h) (fun _ _ h => by cases h) (hnb := fun _ _ _ _ h => by cases h)
      obtain ⟨-, -, ⟨-, ⟨kl, hkl⟩, ⟨kc, hkc⟩⟩ | hflt⟩ := id hns
      rotate_left
      · unfold C.FltCompoundInSlice at hflt
        obtain ⟨-, ⟨_, _, -, -, hf⟩, -⟩ := hflt
        cases hk <;> simp [C.arithFltOf] at hf
      obtain ⟨-, -, -, -, h₁, -⟩ := bfAcc_spec hb
      have hty := tr_nodeAtB ht (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
        (by simp [Typed.fltNode, flt?_none_of_int h₂])
      simp only [Typed.node', Bool.and_eq_true, Bool.not_eq_true'] at hty
      replace hty := hty.1
      replace h₁ := styOf?_unflag h₁ (fun _ h => by cases h)
      replace h₂ := styOf?_unflag h₂ (fun _ h => by cases h)
      rw [hAt.enums] at hkl
      replace hkl := int_of_intKindIn_sty hkl h₁
      have hconv : Typed.compoundConv tc fc = true := hty.2.1
      have hnbl : kl ≠ .bool := ne_bool_of_hl hty.1.1.1.1.1.1.2 hty.2.2 (by rw [← hE]; exact hkl)
      have hnbc : kc ≠ .bool := ne_bool_arithAt hty.1.1.1.1.1.1.1.1 hkc
      have hkl' : bty.ty = .int kl := by
        rcases hkl with h | ⟨_, h, -⟩
        · exact h
        · change bty.ty = _ at h; rw [hkb] at h; cases h
      rw [hXT] at h₁ h₂ hb
      have hct : CompTy Target.x86_64_linux X.P.enums k (.mk (.bitField x c' i) bty _ _) ct tc fc w wc s sc kl kc :=
        ⟨hkl, hkc, (styOf?_of_hl hkl).symm.trans h₁, by rw [← hkc]; exact h₂, hk, hnbl, hnbc, hconv⟩
      have hvol := hbfv rfl rfl rfl
      refine ⟨_, _, rfl, rfl, rfl, rfl, rfl, fun ρ' mL' hs => ?_, fun hn => ?_⟩
      · exact Ent.bf2L hcl hcr fun q fx y fy hsa hq hy =>
          ((enter_bfcompound hcs hct hkl' hb ⟨kb, hkb⟩ har (br.2.2 _ rfl) (bl.2.2.mono br.1) (Nat.le_trans bl.1 br.1)
            hq hy hm (hvol.settle hsa)).1 ρ' mL' hs).bfMid
      · exact (Ent.bf2L (P := fun _ => False) hcl hcr fun q fx y fy hsa hq hy => .inl
          ((enter_bfcompound hcs hct hkl' hb ⟨kb, hkb⟩ har (br.2.2 _ rfl) (bl.2.2.mono br.1) (Nat.le_trans bl.1 br.1)
            hq hy hm (hvol.settle hsa)).2 hn)).wrongs
  | @bfincDec _ _ _ k ct _ _ x c' i bty _ _ kd _ a' n₁ bo sz w s wc sc hl hb h₂ hk =>
    first
    | exact (not_tr_bfKid ht).elim
    | have hgd := gr_kid' hg (List.Mem.head _)
      have htd := tr_kid ht (List.Mem.head _)
      have hcl := MLAt.catchUp (m := m) hAt hE hl rfl (gr_kid' hgd (List.Mem.head _)) (tr_kid htd (List.Mem.head _))
      have bl := MLAt.bounds hl
      obtain ⟨kb, hkb⟩ := gr_bfInt hg
      have hns := nis_of_gr hg (fun _ _ _ _ h => by cases h) (fun _ _ h => by cases h) (hnb := fun _ _ _ _ h => by cases h)
      obtain ⟨-, -, ⟨-, ⟨kl, hkl⟩, ⟨kc, hkc⟩⟩ | hflt⟩ := id hns
      rotate_left
      · unfold C.FltIncDecInSlice at hflt
        obtain ⟨_, _, -, -, -, hf⟩ := hflt
        cases hk <;> simp [C.arithFltOf] at hf
      obtain ⟨-, -, -, -, h₁, -⟩ := bfAcc_spec hb
      have hty := tr_nodeAtB ht (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
        (by simp [Typed.fltNode, Typed.isFlt, Typed.fltOf]; exact flt?_none_of_int h₁)
      simp only [Typed.node', Bool.and_eq_true, Bool.not_eq_true'] at hty
      replace hty := hty.1
      replace h₁ := styOf?_unflag h₁ (fun _ h => by cases h)
      replace h₂ := styOf?_unflag h₂ (fun _ h => by cases h)
      rw [hAt.enums] at hkl
      replace hkl := int_of_intKindIn_sty hkl h₁
      have hnbl : kl ≠ .bool := ne_bool_of_hl hty.1.1.1.2 hty.2.2 (by rw [← hE]; exact hkl)
      have hnbc : kc ≠ .bool := ne_bool_arithAt hty.1.1.1.1.1 hkc
      have hkl' : bty.ty = .int kl := by
        rcases hkl with h | ⟨_, h, -⟩
        · exact h
        · change bty.ty = _ at h; rw [hkb] at h; cases h
      rw [hXT] at h₁ h₂ hb
      have hit : IncTy Target.x86_64_linux X.P.enums k (.mk (.bitField x c' i) bty _ _) ct w wc s sc kl kc :=
        ⟨hkl, hkc, (styOf?_of_hl hkl).symm.trans h₁, by rw [← hkc]; exact h₂, hk, hnbl, hnbc⟩
      have hvol := hbfv rfl rfl rfl
      refine ⟨_, _, rfl, rfl, rfl, rfl, rfl, fun ρ' mL' hs => ?_, fun hn => ?_⟩
      · exact Ent.bf1L hcl fun q fp hs₀ hq =>
          ((enter_bfincDec hcs hit hkl' hb ⟨kb, hkb⟩ bl.2.2 bl.1 hq hm (hvol.settle hs₀)).1 ρ' mL' hs).bfMid
      · exact (Ent.bf1L (P := fun _ => False) hcl fun q fp hs₀ hq => .inl
          ((enter_bfincDec hcs hit hkl' hb ⟨kb, hkb⟩ bl.2.2 bl.1 hq hm (hvol.settle hs₀)).2 hn)).wrongs
  | _ => exact hcomb.elim

end

/-- **`MidEnterAt`**, at either flag: a combined head's load leads to the
mid-stage `MidMAt`, C having caught up on the operands (its steps before
the redex) but not taken the combined redex, or C silently goes wrong. -/
theorem midEnter_holds (fl : Bool) : MidEnterAt fl bf := by
  intro vo am ps us _ hS E log i S K a' stk' m' e c k a stk m l t' P X n code₀ r n' tail Kx h n₀ c₀ r₀ n₀' tail₀
    hx hinv hbv hnc hns hmr hcode hf hK hrs hc hlo ho hcomb hgh hth hmc hst
  have hAt := hx.act.atomR hS.lower
  rw [← hx.ctx] at hAt
  have hE : X.E.P.enums = (actY P a).P.enums := by rw [hx.ctx]; rfl
  have hcs : (srcL ps).comps a.unit = X.E.P.composites := by rw [CStep.comps_of_unit hx.act.prog, hx.ctx]; rfl
  obtain ⟨i₀, rest, rfl, hic, hiv, hiva, hiat, hstep, hstuck⟩ := own_enter hAt hE hcs hS.units.target hgh hth ho hcomb hx.mem hinv.sinv.1.1
    (((hinv.volAcc hS.novol).star hrs).ctx hK)
    (fun hb {_ _ _ _ _ _ _ _ _ _ _ _ _ _ _} hh _ => ((hbv hb) Kx _ _ _ _ _ _ _ _ hK (by rw [← hh]; exact hrs)).loadVolOK _ _ _ _)
  rw [hc] at hcode
  obtain ⟨rfl, hK₁⟩ := cfg_consD (by simpa using hcode) hns
  have hlt : meas .skip K < i := by have := hx.meas; simp only [meas, stSize] at *; omega
  cases hst with
  | instr hs =>
    rcases hstep _ _ hs with hw | ⟨h', hrs', hH⟩
    · exact .inl (.inl ((hw.ctx hK).pre hrs).bad)
    rcases RStar.star (E := E) (c := c) (k := k) (stk := stk) (log := log) (hrs.trans (hrs'.ctx hK)) with
      hstar | hbad
    rotate_left
    · exact .inl (.inl hbad)
    refine .inl (.inr ⟨meas .skip K, _, .inr ⟨hstar, hlt⟩, .inl ?_⟩)
    refine .expr (hx.stepAct (Lc.Step.instr (E := E) (log := log) (stk := stk') hs)) hx.ctx hx.vars (.inr (.inl ⟨n, rest ++ tail₀, r, n', tail,
      ⟨Kx, h', a'.temps, n₀, rest, r₀, n₀', tail₀, hK, rfl, rfl, hH, hmc⟩, ?_, hf⟩)) (Nat.le_refl _) hx.stk hx.dst hx.retRes
    simp [cfg, flatS, hK₁]
  | instrUB _ _ hn => exact .inl (.inl (((hstuck hn).ctx hK).pre hrs).bad)
  | vaArgPlacedUB hv => rw [hiva] at hv; cases hv
  | call hc' => cases hc' <;> simp [Cfg.isCall] at hic
  | callUB hc' => rw [hic] at hc'; cases hc'
  | vol hs => have h' := hs.isVol; rw [hiv] at h'; cases h'
  | atomVol hs => have h' := hs.isAtomic; rw [hiat] at h'; cases h'
  | volUB hv => rw [hiv] at hv; cases hv

/-- **The expression-step theorem** for the expression match, with every
part proved (`stepPartsAt`, `midStep_holds`, `midEnter_holds`), at
either flag. -/
theorem exprMatch_step_all {fl : Bool} {am vo : Bool} {ps us} [Profiles ps] (hS : SettingAt ⟨fl, vo, false, am, false⟩ ps us bf) {E log i S K a' stk' m' e c k a stk m l t'}
    (hms : MSAt (exprMatchAt fl us) ps us fl i (.stmt S K a' stk' m') (.expr e c k a stk m)) (hinv : InvAt ⟨fl, vo, false, am, false⟩ ps (.expr e c k a stk m) bf)
    (hbs : bf = true → BfVolAt (srcL ps) (.expr e c k a stk m) ∧ BfIndetAt (srcL ps) (.expr e c k a stk m))
    (hnc : NotCall S) (hlr : LcRes (.stmt S K a' stk' m')) (hst : Lc.Step us E log (.stmt S K a' stk' m') l t') :
    ReachAt fl (exprMatchAt fl us) ps us E i (.expr e c k a stk m, log) l t' ∨
      HandoffAt fl (exprMatchAt fl us) ps us E i (.expr e c k a stk m, log) (.stmt S K a' stk' m') :=
  exprMatch_step (midStep_holds fl) (midEnter_holds fl) hS hms hinv hbs hnc hlr hst

end VerifiedCC.Proof.Lower
