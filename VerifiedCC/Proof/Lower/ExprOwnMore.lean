/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.ExprOwn
import VerifiedCC.Proof.Lower.ExprIte
import VerifiedCC.Proof.Lower.ExprFlt
import VerifiedCC.Proof.Lower.BfHead

/-!
# One step of a head node's own code: the remaining heads

`HeadOKAt` (`ExprOwn.lean`) for the heads not done there:

* `!e` (`Own.logNot`, `Own.logNotReady`): the truth value's `CondRAt` code
  (a pointer's `ptrTruth` takes the node to its ready state; a floating
  value's `ftruth` has none), then the `set` of `lnot`, which is C's
  `Red.logNot`; and `(_Bool)e` the same way;
* the lowered `ptrAdd` of pointer arithmetic with its signed offset ready
  (`Own.ptrAddLast`), C's `Red.ptrAdd`;
* the truth value of the second operand of `&&` and `||`
  (`Own.logRight`; a floating one's `ftruth`), C's `Red.logR`;
* the copy of the chosen operand's value of a `?:` (`Own.condValRight`),
  C's `Red.valR`.

All of them hold at either flag (`HeadOKAt`). Then `OwnAt.toMR` (a head
matches its own code) and `own_headOK`: at either flag, every head
matched by `OwnAt` (a member designator's address is `OwnLAt`'s,
`ownL_step`) other than a combined redex (`CombinedHead`, whose load enters the mid-stage,
`MidHAt`) and `__builtin_trap()` (whose `trap` statement
`exprCode_step` takes apart, `RStar.trap`) and a volatile access (`hvl`, whose
`vload`/`vstore` takes a labelled step, `Lc.Step.vol`, or fails, `Lc.Step.volUB`) and an atomic
operation (`AtomHead`, whose step is `exprCode_atomStep`'s) has `HeadOKAt`,
the `set`s after an operate-then-fetch read-modify-write's `armw`
(`MRAt.valSets`) included; the floating
heads are `ExprFlt.lean`'s. These heads and `own_headOK` hold at any `bf`
of the invariant and the typing (BF-4b-iii-a-2): a bit-field load's head
is `BfHead.head_bfload`'s, given its volatile condition (`BfLoadVolOK`),
a bit-field store's `BfHead.head_bfassign`'s (BF-4b-iii-b), given its
volatile condition and, until ledger 236 is answered, that its value
is no indeterminate one, and its read-back's `head_valBfRead`'s.

Owner: lane A (`Lower.correct`).
-/

namespace VerifiedCC.Proof.Lower

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.IR VerifiedCC.Compile VerifiedCC.Compile.Lower
open VerifiedCC.Proof.CStep VerifiedCC.Proof.Progress VerifiedCC.Frontend
variable {bf : Bool}

section
variable {L : C.Linked} {a : C.Act} {X : ECtx} {G : Cfg.Ctx} {Y : Typed.Ctx} {ρ : Cfg.Temps} {m : C.Mem}

theorem truth_int (m : C.Mem) (z : Int) : C.truth m (.int z) = some (z != 0) := rfl

theorem eval_constOf_zero (w : Bits) (s : Bool) : (constOf w s 0).eval G ρ = some (.int 0) := by
  cases w <;> cases s <;> rfl

theorem tyOK_bool (b : Bool) : TyOK .cint (.int (if b then 1 else 0)) := by
  apply TyOK.int; cases b <;> decide

/-! ### `!e` -/

theorem logNot_wrongs {e ty} {w : C.Val} {fp} (ht : C.truth m w = none) :
    Wrongs L a (.op (.logNot e) ty [.val w fp]) m := by
  refine Wrongs.of_nored (inSlice1 rfl trivial) ?_
  rintro ⟨r', m', hr⟩
  cases hr with
  | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
  | logNot h => rw [ht] at h; cases h

/-- **`!e` at its `set`**, the truth value ready. -/
theorem head_logNotReady {fl : Bool} {e ty w fp n cv n₂} (hr : Ready G ρ m w cv) (hn : n ≤ n₂) :
    HeadOKAt L a X G ρ m fl (.op (.logNot e) ty [.val w fp]) n (.instr (.set (⟨n₂⟩ : Temp .cint) (.lnot cv.2.2))) []
      (some ⟨.cint, .temp ⟨n₂⟩⟩) (n₂ + 1) := by
  obtain ⟨z, b, hz, htz, hw⟩ := hr
  have hb : b = (z != 0) := by rw [truth_int] at htz; cases htz; rfl
  subst hb
  have hev : (Expr.lnot cv.2.2).eval G ρ = some (.int (if z = 0 then 1 else 0)) := by
    simp [Expr.eval, hz, IR.asInt]
  refine HeadOKAt.instr rfl (fun ρ' m' hi => ?_) (rb_temp (by omega)) (by omega)
    (fun h => (h ⟨_, _, .set hev⟩).elim)
  cases hi with
  | set he =>
    rw [hev] at he; cases he
    refine CUm.red (.logNot hw) ?_
    have : (if (z != 0) = true then (0 : Int) else 1) = if z = 0 then 1 else 0 := by
      by_cases h0 : z = 0 <;> simp [h0]
    rw [this]
    exact valR_set (by by_cases h0 : z = 0 <;> simp only [h0, ite_true, ite_false] <;> first
      | exact tyOK_bool true | exact tyOK_bool false)

/-- `head_of_readyD` (`ExprIte.lean`) for a node whose value-operand
form goes wrong at a value with no truth value (`hwr`). -/
theorem head_of_ready' {fl : Bool} {nd ty ka n va n₁ cc cv n₂ ite rr n'} {s : St} {rest : List St}
    (hwr : ∀ w fp, C.truth m w = none → Wrongs L a (.op nd ty [.val w fp]) m)
    (hmr : MRAt X G ρ m fl ka n [] (some va) n₁) (hcr : CondRAt fl va n₁ cc cv n₂) (hcu : CU L a G ρ ka m (some va))
    (hc : s :: rest = cc ++ [ite])
    (hready : ∀ w fp, Ready G ρ m w cv → n ≤ n₂ →
      (∀ ρ' m' s', CodeStep G ρ m ite ρ' m' s' → AdvAt X L a G fl ρ' (.op nd ty [.val w fp]) m m' n (flatS s' ++ []) rr n') ∧
        (CodeStuck G ρ m ite → Wrongs L a (.op nd ty [.val w fp]) m))
    (hmrR : ∀ ρ₁ w fp, Ready G ρ₁ m w cv → n ≤ n₂ → MRAt X G ρ₁ m fl (.op nd ty [.val w fp]) n [ite] rr n') :
    HeadOKAt L a X G ρ m fl (.op nd ty [ka]) n s rest rr n' := by
  have hb₁ := (MRAt.bounds hmr).1
  rcases hcu with ⟨w, fp, hs, hv⟩ | hw
  rotate_left
  · exact ⟨fun _ _ _ _ => .inl (hw.ctx (isCtx_one nd ty)), fun _ => hw.ctx (isCtx_one nd ty)⟩
  cases hcr with
  | @int _ wb sg ev =>
    simp only [List.nil_append, List.cons.injEq] at hc
    obtain ⟨rfl, rfl⟩ := hc
    cases ht : C.truth m w with
    | none =>
      exact ⟨fun _ _ _ _ => .inl ((hwr w fp ht).pre (hs.ctx (isCtx_one nd ty))),
        fun _ => (hwr w fp ht).pre (hs.ctx (isCtx_one nd ty))⟩
    | some b =>
      obtain ⟨z, rfl⟩ := int_of_truthD hv.2 ht
      obtain ⟨h₁, h₂⟩ := hready _ fp ⟨z, b, hv.1, ht, ht⟩ hb₁
      exact ⟨fun ρ' m' s' h => AdvAt.ctx1 hs (h₁ ρ' m' s' h), fun h => (h₂ h).pre (hs.ctx (isCtx_one nd ty))⟩
  | @flt f x _ =>
    simp only [List.nil_append, List.cons.injEq] at hc
    obtain ⟨rfl, rfl⟩ := hc
    cases ht : C.truth m w with
    | none =>
      exact ⟨fun _ _ _ _ => .inl ((hwr w fp ht).pre (hs.ctx (isCtx_one nd ty))),
        fun _ => (hwr w fp ht).pre (hs.ctx (isCtx_one nd ty))⟩
    | some b =>
      obtain ⟨h₁, h₂⟩ := hready _ fp (ready_ftruth hv ht) hb₁
      exact ⟨fun ρ' m' s' h => AdvAt.ctx1 hs (h₁ ρ' m' s' h), fun h => (h₂ h).pre (hs.ctx (isCtx_one nd ty))⟩
  | @ptr _ p =>
    simp only [List.singleton_append, List.cons.injEq] at hc
    obtain ⟨rfl, rfl⟩ := hc
    refine ⟨fun ρ' m' s' h => ?_, fun h => ?_⟩
    · cases h with
      | instr hi =>
        cases hi with
        | @ptrTruth _ _ _ v₀ b₀ he htr =>
          rw [hv.1] at he; cases he
          refine .inr ⟨_, (hs.ctx (isCtx_one nd ty)).toB, ?_⟩
          exact hmrR _ w fp ⟨if b₀ then 1 else 0, b₀, eval_temp_set, by cases b₀ <;> rfl, htr⟩ (by omega)
    · obtain ⟨-, hno⟩ := h
      cases ht : C.truth m w with
      | none => exact (hwr w fp ht).pre (hs.ctx (isCtx_one nd ty))
      | some b => exact absurd ⟨_, _, .ptrTruth hv.1 ht⟩ (hno.of_not_va rfl)

/-- **`!e` at its operand's truth value.** -/
theorem head_logNot {bf : Bool} {am mem : Bool} {fl : Bool} {vo : Bool} (hA : AtomR X G L a) (hE : X.P.enums = Y.P.enums) {e ty k n v n₁ cc cv n₂} {s : St} {rest : List St}
    (hg : GRAt L a bf (.op (.logNot e) ty [k])) (ht : TRAt Y ⟨fl, vo, false, am, mem⟩ (.op (.logNot e) ty [k]) bf)
    (hmr : MRAt X G ρ m fl k n [] (some v) n₁) (hcr : CondRAt fl v n₁ cc cv n₂)
    (hc : s :: rest = cc ++ [.instr (.set (⟨n₂⟩ : Temp .cint) (.lnot cv.2.2))]) :
    HeadOKAt L a X G ρ m fl (.op (.logNot e) ty [k]) n s rest (some ⟨.cint, .temp ⟨n₂⟩⟩) (n₂ + 1) := by
  obtain ⟨-, hg', ht'⟩ := kid1 hg ht
  exact head_of_ready' (fun _ _ h => logNot_wrongs h) hmr hcr (MRAt.catchUp hA hE hmr rfl hg' ht') hc
    (fun w fp hr hn => head_logNotReady hr hn) (fun _ w fp hr hn => .logNotReady hr hn)

/-! ### A conversion to `_Bool` -/

theorem toBool_wrongs {cf fe : Bool} {rp} {e ty} {w : C.Val} {fp} (hn : C.NodeInSlice L.target (L.enums a.unit) (.conv .toBool e cf fe rp) ty)
    (ht : C.truth m w = none) : Wrongs L a (.op (.conv .toBool e cf fe rp) ty [.val w fp]) m := by
  refine Wrongs.of_nored (inSlice1 rfl hn) ?_
  rintro ⟨r', m', hr⟩
  cases hr with
  | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
  | conv h => cases h with
    | toBool h => rw [ht] at h; cases h
    | int hk => rcases hk with h | h | h | h | h <;> cases h
    | intToFlt hk => rcases hk with h | h | h <;> cases h
    | fltToInt hk => rcases hk with h | h <;> cases h
    | fltToFlt hk => rcases hk with h | h | h | h <;> cases h
    | intToCplx hk | fltToCplx hk | cplxToCplx hk | wideToCplx hk => rcases hk with h | h | h <;> cases h
    | cplxToFlt hk | cplxToInt hk | cplxToWide hk => rcases hk with h | h <;> cases h
    | wideToFlt hk => rcases hk with h | h | h <;> cases h
    | fltToWide hk => rcases hk with h | h <;> cases h
    | toBoolEnum hk => rcases hk with h | h <;> cases h

/-- **A conversion to `_Bool` at its `set`**, the truth value ready:
the lowered `(v != 0)`, narrowed to the byte, is C's 0 or 1 (C17
6.3.1.2). -/
theorem head_toBoolReady {fl cf fe : Bool} {rp} {e ty w fp n cv n₂} (hr : Ready G ρ m w cv) (hn : n ≤ n₂) :
    HeadOKAt L a X G ρ m fl (.op (.conv .toBool e cf fe rp) ty [.val w fp]) n (.instr (.set (⟨n₂⟩ : Temp (.int .b8 false)) (.conv (.cmp .ne cv.2.2 (constOf _ _ 0))))) []
      (some ⟨.int .b8 false, .temp ⟨n₂⟩⟩) (n₂ + 1) := by
  obtain ⟨z, b, hz, htz, hw⟩ := hr
  have hb : b = (z != 0) := by rw [truth_int] at htz; cases htz; rfl
  subst hb
  have hev : (Expr.conv (w' := .b8) (s' := false) (.cmp .ne cv.2.2 (constOf _ _ 0))).eval G ρ =
      some (.int (if (z != 0) = true then 1 else 0)) := by
    have h0 := eval_constOf_zero (G := G) (ρ := ρ) cv.1 cv.2.1
    simp only [Expr.eval, hz, h0, IR.asInt]
    by_cases h : z = 0 <;> simp [h, C.cmpNum, convTo, Cmp.op, C.wrapU, Bits.n]
  refine HeadOKAt.instr rfl (fun ρ' m' hi => ?_) (rb_temp (by omega)) (by omega)
    (fun h => (h ⟨_, _, .set hev⟩).elim)
  cases hi with
  | set he =>
    rw [hev] at he; cases he
    refine CUm.red (.conv (.toBool hw)) ?_
    exact valR_set (TyOK.int (by by_cases h0 : z = 0 <;> simp [h0, Sty.IntFits, Bits.n]))

/-- **A conversion to `_Bool` at its operand's truth value.** -/
theorem head_toBool {bf : Bool} {am mem : Bool} {vo : Bool} {fl cf fe : Bool} {rp} (hA : AtomR X G L a) (hE : X.P.enums = Y.P.enums) {e ty k n v n₁ cc cv n₂} {s : St} {rest : List St}
    (hg : GRAt L a bf (.op (.conv .toBool e cf fe rp) ty [k])) (ht : TRAt Y ⟨fl, vo, false, am, mem⟩ (.op (.conv .toBool e cf fe rp) ty [k]) bf)
    (hmr : MRAt X G ρ m fl k n [] (some v) n₁) (hcr : CondRAt fl v n₁ cc cv n₂)
    (hc : s :: rest = cc ++ [.instr (.set (⟨n₂⟩ : Temp (.int .b8 false)) (.conv (.cmp .ne cv.2.2 (constOf _ _ 0))))]) :
    HeadOKAt L a X G ρ m fl (.op (.conv .toBool e cf fe rp) ty [k]) n s rest (some ⟨.int .b8 false, .temp ⟨n₂⟩⟩) (n₂ + 1) := by
  obtain ⟨-, hg', ht'⟩ := kid1 hg ht
  have hn := nis_of_gr hg (fun _ _ _ _ h => by cases h) (fun _ _ h => by cases h)
  exact head_of_ready' (fun _ _ h => toBool_wrongs hn h) hmr hcr (MRAt.catchUp hA hE hmr rfl hg' ht') hc
    (fun w fp hr hn => head_toBoolReady hr hn) (fun _ w fp hr hn => .toBoolReady hr hn)

/-! ### Sequenced nodes at their second operand -/

/-- The redex of a sequenced node, once its operand is a value. -/
theorem CUm.seqd {ρ' : Cfg.Temps} {m' : C.Mem} {nd ty fp kb r₁ r} (hk : CU L a G ρ kb m r₁)
    (h : ∀ v fp', ValR G ρ v r₁ → CUm L a G ρ' (.seqd nd ty fp (.val v fp')) m m' r) :
    CUm L a G ρ' (.seqd nd ty fp kb) m m' r := by
  rcases hk with ⟨v, fp', hs, hv⟩ | hw
  · exact CUm.pre (hs.ctx (IsCtx.seqd nd ty fp)) (h v fp' hv)
  · exact .inr (hw.ctx (IsCtx.seqd nd ty fp))

theorem logR_wrongs {nd ty fp} {w : C.Val} {fp'} (hnd : (∃ x y, nd = .logAnd x y) ∨ ∃ x y, nd = .logOr x y)
    (ht : C.truth m w = none) : Wrongs L a (.seqd nd ty fp (.val w fp')) m := by
  refine Wrongs.of_nored (x := .seqd nd ty fp (.val w fp')) rfl ?_
  rintro ⟨r', m', hr⟩
  cases hr with
  | logR _ h => rw [ht] at h; cases h
  | valR h _ =>
    rcases hnd with ⟨x, y, rfl⟩ | ⟨x, y, rfl⟩ <;> rcases h with ⟨_, _, _, h⟩ | ⟨_, _, h⟩ <;> cases h
  | litEval => rcases hnd with ⟨x, y, h⟩ | ⟨x, y, h⟩ <;> cases h
  | vlaBoundR => rcases hnd with ⟨x, y, h⟩ | ⟨x, y, h⟩ <;> cases h

section
variable (hA : AtomR X G L a)
include hA

/-- **The copy of a `?:`'s chosen operand's value** into the node's
temporary: C's `Red.valR`. -/
theorem head_condValRight {bf : Bool} {am mem : Bool} (hE : X.P.enums = Y.P.enums) {fl : Bool} {vo : Bool} {cnd x y ty fp kb n n₂ t n₅ eb n₃ n₄}
    (hg : GRAt L a bf (.seqd (.cond cnd x y) ty fp kb))
    (ht : TRAt Y ⟨fl, vo, false, am, mem⟩ (.seqd (.cond cnd x y) ty fp kb) bf) (hn : n ≤ n₂) (h₂₅ : n₂ < n₅) (h₃₄ : n₃ ≤ n₄)
    (hmr : MRAt X G ρ m fl kb n₅ [] (some ⟨t, eb⟩) n₃) :
    HeadOKAt L a X G ρ m fl (.seqd (.cond cnd x y) ty fp kb) n (.instr (.set (⟨n₂⟩ : Temp t) eb)) []
      (some ⟨t, .temp ⟨n₂⟩⟩) n₄ := by
  have hcu := MRAt.catchUp (m := m) hA hE hmr rfl (gr_seqd hg) (tr_seqd ht)
  have hb := (MRAt.bounds hmr).1
  refine HeadOKAt.instr rfl (fun ρ' m' hi => ?_) (rb_temp (by omega)) (by omega) (fun h => ?_)
  · cases hi with
    | set he =>
      refine CUm.seqd hcu fun v fp' hv => ?_
      have hv1 : eb.eval G ρ = some v := hv.1
      rw [he] at hv1; cases hv1
      obtain ⟨g, hg⟩ := tmpFp_exists (L.comps a.unit) ty.ty
      exact CUm.red (.valR (.inl ⟨_, _, _, rfl⟩) hg) (valR_set hv.2)
  · rcases hcu with ⟨v, fp', hs, hv⟩ | hw
    · exact (h ⟨_, _, .set hv.1⟩).elim
    · exact hw.ctx (IsCtx.seqd _ _ _)

/-- **The truth value of the second operand of `&&` or `||`**: C's
`Red.logR`. -/
theorem head_logRight {bf : Bool} {am mem : Bool} (hE : X.P.enums = Y.P.enums) {fl : Bool} {vo : Bool} {nd ty fp kb n n₂ vb n₃ sb} (hg : GRAt L a bf (.seqd nd ty fp kb))
    (ht : TRAt Y ⟨fl, vo, false, am, mem⟩ (.seqd nd ty fp kb) bf)
    (hnd : (∃ x y, nd = .logAnd x y) ∨ ∃ x y, nd = .logOr x y) (hn : n ≤ n₂)
    (hmr : MRAt X G ρ m fl kb (n₂ + 1) [] (some vb) n₃) (hsb : TruthRAt ⟨n₂⟩ fl vb sb) :
    HeadOKAt L a X G ρ m fl (.seqd nd ty fp kb) n sb [] (some ⟨.cint, .temp ⟨n₂⟩⟩) n₃ := by
  have hcu := MRAt.catchUp (m := m) hA hE hmr rfl (gr_seqd hg) (tr_seqd ht)
  have hb := (MRAt.bounds hmr).1
  cases hsb with
  | @int _ w s e =>
    refine HeadOKAt.instr rfl (fun ρ' m' hi => ?_) (rb_temp (by omega)) (by omega) (fun h => ?_)
    · cases hi with
      | set he =>
        refine CUm.seqd hcu fun v fp' hv => ?_
        have hv1 : e.eval G ρ = some v := hv.1
        rcases v with _ | z | _ <;> simp [Expr.eval, hv1, eval_constOf_zero, IR.asInt] at he
        all_goals try (cases (hv.2.notPtr _ rfl))
        subst he
        have e1 : (if C.cmpNum Cmp.ne.op z 0 = true then (1 : Int) else 0) = if (z != 0) = true then 1 else 0 := by
          by_cases h0 : z = 0 <;> simp [C.cmpNum, Cmp.op, h0]
        rw [e1]
        exact CUm.red (.logR hnd (truth_int m z)) (valR_set (tyOK_bool _))
    · rcases hcu with ⟨v, fp', hs, hv⟩ | hw
      · refine Wrongs.pre (hs.ctx (IsCtx.seqd _ _ _)) (logR_wrongs hnd ?_)
        have hv1 : e.eval G ρ = some v := hv.1
        rcases v with _ | z | _ <;> try rfl
        all_goals try exact (hv.2.2.2.1 _ rfl).elim
        all_goals try exact (hv.2.2.2.2.1 _ rfl).elim
        all_goals try exact (hv.2.2.2.2.2.1 _ _ rfl).elim
        all_goals try exact (hv.2.2.2.2.2.2 _ _ rfl).elim
        · exact (h ⟨_, _, .set (by simp [Expr.eval, hv1, eval_constOf_zero, IR.asInt]; rfl)⟩).elim
        · exact (hv.2.notPtr _ rfl).elim
      · exact hw.ctx (IsCtx.seqd _ _ _)
  | @ptr _ p =>
    refine HeadOKAt.instr rfl (fun ρ' m' hi => ?_) (rb_temp (by omega)) (by omega) (fun h => ?_)
    · cases hi with
      | @ptrTruth _ _ _ v b he htr =>
        refine CUm.seqd hcu fun v' fp' hv => ?_
        have hv1 : p.eval G ρ = some v' := hv.1
        rw [he] at hv1; cases hv1
        exact CUm.red (.logR hnd htr) (valR_set (tyOK_bool b))
    · rcases hcu with ⟨v, fp', hs, hv⟩ | hw
      · refine Wrongs.pre (hs.ctx (IsCtx.seqd _ _ _)) (logR_wrongs hnd ?_)
        cases htv : C.truth m v with
        | none => rfl
        | some b => exact (h ⟨_, _, .ptrTruth hv.1 htv⟩).elim
      · exact hw.ctx (IsCtx.seqd _ _ _)
  | @flt f e =>
    refine HeadOKAt.instr rfl (fun ρ' m' hi => ?_) (rb_temp (by omega)) (by omega) (fun h => ?_)
    · cases hi with
      | set he =>
        refine CUm.seqd hcu fun v fp' hv => ?_
        obtain ⟨b, htv, rfl⟩ := ftruth_eval (m := m) hv.1 he
        exact CUm.red (.logR hnd htv) (valR_set (tyOK_bool b))
    · rcases hcu with ⟨v, fp', hs, hv⟩ | hw
      · refine Wrongs.pre (hs.ctx (IsCtx.seqd _ _ _)) (logR_wrongs hnd ?_)
        cases htv : C.truth m v with
        | none => rfl
        | some b => exact (h ⟨_, _, .set (eval_ftruth hv htv)⟩).elim
      · exact hw.ctx (IsCtx.seqd _ _ _)

end

/-! ### The lowered `ptrAdd` -/

/-- **The `ptrAdd` of pointer arithmetic**, its signed offset ready: C's
`Red.ptrAdd`, unless it has no rule (the operands' accesses conflict, or
the result is outside the object). -/
theorem head_ptrAddLast {fl : Bool} {p i sz sub ty q f₁ j f₂ n n₀ vp o x n₃} (hv : vp.eval G ρ = some (.ptr q)) (h₀ : n ≤ n₀)
    (ho : (Expr.temp (⟨o⟩ : Temp .offset)).eval G ρ = some (.int (if sub then -j else j))) (hn : n₀ ≤ n₃)
    (hxr : ReadsBelow n₃ (.temp (⟨x⟩ : Temp .ptr))) :
    HeadOKAt L a X G ρ m fl (.op (.ptrAdd p i sz sub) ty [.val (.ptr q) f₁, .val (.int j) f₂]) n
      (.instr (.ptrAdd ⟨x⟩ vp (.temp ⟨o⟩) sz none)) [] (some ⟨.ptr, .temp ⟨x⟩⟩) n₃ := by
  refine HeadOKAt.instr rfl (fun ρ' m' hi => ?_) (.some hxr) (by omega) (fun h => ?_)
  · cases hi with
    | @ptrAdd _ _ _ _ q₁ k q' _ _ hp hk _ hpa =>
      rw [hv] at hp; cases hp
      rw [ho] at hk; cases hk
      by_cases hr : ∃ r' m'', C.Red ⟨L, a⟩ (.op (.ptrAdd p i sz sub) ty [.val (.ptr q) f₁, .val (.int j) f₂]) m r' m''
      · obtain ⟨r', m'', hr⟩ := hr
        cases hr with
        | ptrAdd hnc hpa' =>
          cases ptrAdd_det hpa hpa'
          exact CUm.red (.ptrAdd hnc hpa') ⟨eval_temp_set, fun z h => by cases h⟩
        | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
        | _ => simp_all [C.vmStride]
      · exact CUm.wrong (inSlice2 rfl rfl trivial) hr
  · refine Wrongs.of_nored (inSlice2 rfl rfl trivial) ?_
    rintro ⟨r', m'', hr⟩
    cases hr with
    | ptrAdd _ hpa => exact h ⟨_, _, .ptrAdd hv ho (fun _ h => by cases h) hpa⟩
    | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
    | _ => simp_all [C.vmStride]

/-! ### A head matches its own code -/

theorem CondHeadAt.toMR {fl : Bool} {k n c r n'} (h : CondHeadAt X G ρ m fl k n c r n') :
    MRAt X G ρ m fl k n c r n' := by
  cases h with
  | logAnd ha hc hy hs => simpa using MRAt.logAnd ha hc hy hs
  | logAndReady hr hn hy hs => exact .logAndReady hr hn hy hs
  | logOr ha hc hy hs => simpa using MRAt.logOr ha hc hy hs
  | logOrReady hr hn hy hs => exact .logOrReady hr hn hy hs
  | condVoid hv hk hc hx hy => simpa using MRAt.condVoid hv hk hc hx hy
  | condVoidReady hv hr hn hx hy => exact .condVoidReady hv hr hn hx hy
  | condVal hv hk hc hs hx hy => simpa using MRAt.condVal hv hk hc hs hx hy
  | condValReady hv hr hn hs hx hy => exact .condValReady hv hr hn hs hx hy

theorem PtrConvHeadAt.toMR {fl : Bool} {k n c r n'} (h : PtrConvHeadAt X G ρ m fl k n c r n') :
    MRAt X G ρ m fl k n c r n' := by
  cases h with
  | conv ha hb hx hvi => simpa using MRAt.ptrAdd ha hb (.inl rfl) hx hvi
  | neg hv h₀ hr hsub ho hf hn hw hxr => exact .ptrAddTail hv h₀ hr (.neg hsub ho hf) hn hw hxr

theorem OvfHeadAt.toMR {fl : Bool} {k n c r n'} (h : OvfHeadAt X G ρ m fl k n c r n') :
    MRAt X G ρ m fl k n c r n' := by
  cases h with
  | start hk ha hs hal hes => simpa using MRAt.overflow hk ha hs hal hes
  | tail hk hs hal ht => exact .ovfTail hk hs hal ht

theorem CopyHeadAt.toMR {fl : Bool} {k n c r n'} (h : CopyHeadAt X G ρ m fl k n c r n') :
    MRAt X G ρ m fl k n c r n' := by
  cases h with
  | start hv ha => simpa using MRAt.memcpy hv ha
  | agg hk hl he hz => simpa using MRAt.assignAgg hk hl he hz
  | aggOp hk hl he hz => simpa using MRAt.assignAggOp hk hl he hz

theorem VaHeadAt.toMR {fl : Bool} {k n c r n'} (h : VaHeadAt X G ρ m fl k n c r n') :
    MRAt X G ρ m fl k n c r n' := by
  cases h with
  | start h => simpa using MRAt.vaStart h
  | end_ h => simpa using MRAt.vaEnd h
  | arg hs hok h => simpa using MRAt.vaArg hs hok h
  | copy h => simpa using MRAt.vaCopy h

/-- **A head matches its own code.** -/
theorem OwnAt.toMR {fl : Bool} {k n c r n'} (h : OwnAt X G ρ m fl k n c r n') : MRAt X G ρ m fl k n c r n' := by
  cases h with
  | cond h => exact h.toMR
  | ptrConv h => exact h.toMR
  | ovf h => exact h.toMR
  | copy h => exact h.toMR
  | va h => exact h.toMR
  | valSet hv hty hx hx' => exact .valSet hv hty hx hx'
  | load hl hs hal hv hen => simpa using MRAt.load hl hs hal hv hen
  | ptrToInt h hs => simpa using MRAt.ptrToInt h hs
  | intToPtr h => simpa using MRAt.intToPtr h
  | convInt hck h hs => simpa using MRAt.convInt hck h hs
  | @unary _ op _ _ _ _ _ _ _ _ _ h hk => cases op <;> simpa using MRAt.unary h hk
  | builtin h hb => simpa using MRAt.builtin h hb
  | trap => exact .trap
  | logNot h hc => simpa using MRAt.logNot h hc
  | logNotReady hr hn => exact .logNotReady hr hn
  | toBool h hc => simpa using MRAt.toBool h hc
  | toBoolReady hr hn => exact .toBoolReady hr hn
  | arith ha hb hk har => simpa using MRAt.arith ha hb (.inl rfl) hk har
  | cmpPtr ha hb => simpa using MRAt.cmpPtr ha hb (.inl rfl)
  | cmpInt hck ha hb => simpa using MRAt.cmpInt hck ha hb (.inl rfl)
  | ptrAddLast hv h₀ hr ho hn hw hxr => exact .ptrAddTail hv h₀ hr (.last ho) hn hw hxr
  | ptrDiff ha hb hs => simpa using MRAt.ptrDiff ha hb (.inl rfl) hs
  | logRight hnd hn hb hsb => simpa using MRAt.logRight hnd hn hb hsb
  | condValRight hv hn h₅ h₃ hb => simpa using MRAt.condValRight hv hn h₅ h₃ hb
  | assign hl hs hr hal hv => simpa using MRAt.assign hl hs hr (.inl rfl) hal hv
  | vload hl hs hal hv hk => simpa using MRAt.vload hl hs hal hv hk
  | vstore hl hs hr hal hv hk => simpa using MRAt.vassign hl hs hr (.inl rfl) hal hv hk
  | compound hl hr hs₁ hs₂ hal hk har => simpa [compSets] using MRAt.compound hl hr (.inl rfl) hs₁ hs₂ hal hk har
  | ptrCompound hl hr hal hx hvi => simpa using MRAt.ptrCompound hl hr (.inl rfl) hal hx hvi
  | incDec hl hs₁ hs₂ hal hk => simpa [compSets, incEr] using MRAt.incDec hl hs₁ hs₂ hal hk
  | ptrIncDec hl hal => simpa using MRAt.ptrIncDec hl hal
  | call hcal hargs hsig hres hvo hco =>
    rcases hres with ⟨hret, rfl, rfl, rfl⟩ | ⟨t, hret, rfl, rfl, rfl⟩
    · simpa using MRAt.callVoid hcal hargs (.inl rfl) hsig hret hvo hco
    · simpa using MRAt.callVal hcal hargs (.inl rfl) hsig hret hvo hco
  | fltConv hck h hs hb hst hv => simpa using MRAt.fltConv hck h hs hb hst hv
  | fneg h hk => simpa using MRAt.fneg h hk
  | farith ha hb hk ho => simpa using MRAt.farith ha hb (.inl rfl) hk ho
  | fcmp hck ha hb hk => simpa using MRAt.fcmp hck ha hb (.inl rfl) hk
  | fcompound hl hr h₁ h₂ hb hal hk ho hy hz => simpa using MRAt.fcompound hl hr (.inl rfl) h₁ h₂ hb hal hk ho hy hz
  | fincDec hl h₁ h₂ hal hk => simpa using MRAt.fincDec hl h₁ h₂ hal hk
  | aload hl hA ho => simpa using MRAt.aload hl hA ho
  | astore hl hA ho hr => simpa using MRAt.astore hl hA ho hr (.inl rfl)
  | axchg hl hA hr => simpa using MRAt.axchg hl hA hr (.inl rfl)
  | armwOld hA hop hct hb hwc hk hl hr => simpa using MRAt.armwOld hA hop hct hb hwc hk hl hr (.inl rfl)
  | armwNew hA hop hct hb hwc hk hl hr har => simpa using MRAt.armwNew hA hop hct hb hwc hk hl hr (.inl rfl) har
  | afence => exact .afence
  | asfence => exact .asfence
  | armwOldArm hA hop hct hb hwc hk hp hrp hn h₂ => exact .armwOldArm hA hop hct hb hwc hk hp hrp hn h₂
  | armwNewArm hA hop hct hb hwc hk hp hrp hn h₂ hev hre har =>
    exact .armwNewArm hA hop hct hb hwc hk hp hrp hn h₂ hev hre har
  | valSets hs hty hw hx hn => exact .valSets hs hty hw hx hn
  | valBfRead h₁ h₂ h₃ h₄ h₅ h₆ => exact .valBfRead h₁ h₂ h₃ h₄ h₅ h₆
  | bfload hl hb => simpa using MRAt.bfload hl hb
  | bfassign hl hb hr => simpa using MRAt.bfassign hl hb hr (.inl rfl)
  | bfcompound hl hb hr h₂ hk har => simpa using MRAt.bfcompound hl hb hr (.inl rfl) h₂ hk har
  | bfincDec hl hb h₂ hk => simpa using MRAt.bfincDec hl hb h₂ hk

/-! ### Every `OwnAt` head but a combined redex, `__builtin_trap()`, a volatile access and an atomic operation -/

/-- The combined redexes (`compoundAssign`, `incDec` and their pointer
forms, floating ones included): their load enters the mid-stage
(`own_enter`, `EnterOK`, to `MidHAt` at the flag; lane A21). -/
def CombinedHead : C.RExpr → Prop
  | .op (.compoundAssign ..) _ _ | .op (.ptrCompoundAssign ..) _ _ | .op (.incDec ..) _ _
  | .op (.ptrIncDec ..) _ _ => True
  | _ => False

/-- The atomic operations (docs/design/ATOMICS.md, A5-4b): their own code
is matched by C's atomic steps (`exprCode_atomStep`), not by redex steps.
That includes the conversion (`set`) of a read-modify-write's operand
before its `armw`: where it steps, it is a stutter (`armwOldArm`,
`armwNewArm`); where it has no step, C's operation has no rule either and
C goes wrong (`Step.atomicUB`). -/
def AtomHead : C.RExpr → Prop
  | .op (.atomicLoad ..) _ _ | .op (.atomicStore ..) _ _ | .op (.atomicExchange ..) _ _
  | .op (.atomicRMW ..) _ _ | .op (.atomicFence ..) _ _ | .op (.atomicSignalFence ..) _ _ => True
  | _ => False

/-- **Every head matched by `OwnAt` other than a combined redex,
`__builtin_trap()` (`s ≠ .trap`) and a volatile access (`hvl`: its step is
a labelled `Lc.Step.vol` when the access succeeds, else `Lc.Step.volUB`,
which `exprCode_volStep` matches, including C's undefined or silent
failure when its own checks fail) and an atomic operation (`hna`,
`AtomHead`: `exprCode_atomStep`) has `HeadOKAt`**, at either flag (a member designator's
address is `OwnLAt`'s, `ownL_step`), and at any `bf` of the invariant and
the typing. At `bf := true` a bit-field load's head is `head_bfload`'s,
given its volatile condition (`hbfv`, `BfLoadVolOK`), a bit-field
store's (`OwnAt.bfassign`) is `head_bfassign`'s, given its volatile
condition and that its value is no indeterminate one (`hbfa`; the
latter, ledger 236's, temporary), and a read-back still to run
(`OwnAt.valBfRead`) is `head_valBfRead`'s; the bit-field compound
assignments and `++`/`--` are combined redexes (`hnc`). -/
theorem own_headOK {bf : Bool} {am mem : Bool} {fl : Bool} {vo : Bool} {fl₀ : Bool} (hP : StepPartsAt fl₀ bf) {k n s rest r n'} (henv : NodeEnv X G L a k m) (hE : X.P.enums = Y.P.enums) (hg : GRAt L a bf k)
    (ht : TRAt Y ⟨fl, vo, false, am, mem⟩ k bf) (ho : OwnAt X G ρ m fl k n (s :: rest) r n') (hnc : ¬ CombinedHead k) (hh : s ≠ .trap)
    (hvl : ∀ i, s = .instr i → Cfg.isVol i = false := by intro _ h; cases h; rfl)
    (hna : ¬ AtomHead k := by simp [AtomHead])
    (hbfv : bf = true → ∀ {cf fe : Bool} {rp ty x c' i bty c₀ l₀ k₀ p bo sz w sg n₁},
      k = .op (.conv .lvalue (.mk (.bitField x c' i) bty c₀ l₀) cf fe rp) ty [.op (.bitField x c' i) bty [k₀]] →
      s = .instr (.bfload (⟨n₁⟩ : Temp (.int w sg)) p bo sz) → BfLoadVolOK L a G ρ m x c' i k₀ p bo := by
      intro h; cases h)
    (hbfa : bf = true → ∀ {rv ty x c' i bty c₀ l₀ kl kr p bo sz w sg} {v : Expr (.int w sg)},
      k = .op (.assign (.mk (.bitField x c' i) bty c₀ l₀) rv) ty [.op (.bitField x c' i) bty [kl], kr] →
      s = .instr (.bfstore p v bo sz false) →
      BfLoadVolOK L a G ρ m x c' i kl p bo ∧ (∀ u f, RStar L a kr m (.val u f) m → C.bfIndetVal u = false) := by
      intro h; cases h) :
    HeadOKAt L a X G ρ m fl k n s rest r n' := by
  have hA := henv.atom
  have hT : X.T = L.target := hA.T.trans henv.T.symm
  generalize hc : s :: rest = code at ho
  cases ho with
  | cond h => subst hc; exact head_steps (hP.cond fl) henv hE hg ht h
  | ptrConv h => subst hc; exact head_steps (hP.ptrConv fl) henv hE hg ht h
  | ovf h => subst hc; exact head_steps (hP.ovf fl) henv hE hg ht h
  | copy h => subst hc; exact head_steps (hP.copy fl) henv hE hg ht h
  | va h => subst hc; exact head_steps (hP.va fl) henv hE hg ht h
  | valSet hv hty hx hx' =>
    simp only [List.cons.injEq] at hc; obtain ⟨rfl, rfl⟩ := hc; exact head_valSet hv hty hx hx'
  | load hl hs hal hv hen =>
    simp only [List.cons.injEq] at hc; obtain ⟨rfl, rfl⟩ := hc
    exact head_load hA hE hP hT henv.T henv.minv henv.pos henv.volAcc hg ht hl hs hal hv hen henv.volParam
  | ptrToInt h hs =>
    simp only [List.cons.injEq] at hc; obtain ⟨rfl, rfl⟩ := hc; exact head_ptrToInt hA hE hT hg ht h hs
  | intToPtr h =>
    simp only [List.cons.injEq] at hc; obtain ⟨rfl, rfl⟩ := hc; exact head_intToPtr hA hE hP hg ht h
  | convInt hck h hs =>
    simp only [List.cons.injEq] at hc; obtain ⟨rfl, rfl⟩ := hc; exact head_convInt hA hE hT hck hg ht h hs
  | @unary _ op _ _ _ _ _ _ _ _ _ h hk =>
    simp only [List.cons.injEq] at hc; obtain ⟨rfl, rfl⟩ := hc
    cases op <;> exact head_unary hA hE hP hg ht h hk
  | builtin h hb =>
    simp only [List.cons.injEq] at hc; obtain ⟨rfl, rfl⟩ := hc; exact head_builtin hA hE hg ht h hb
  | logNot h hcr => exact head_logNot hA hE hg ht h hcr hc
  | logNotReady hr hn =>
    simp only [List.cons.injEq] at hc; obtain ⟨rfl, rfl⟩ := hc; exact head_logNotReady hr hn
  | toBool h hcr => exact head_toBool hA hE hg ht h hcr hc
  | toBoolReady hr hn =>
    simp only [List.cons.injEq] at hc; obtain ⟨rfl, rfl⟩ := hc; exact head_toBoolReady hr hn
  | arith ha hb hk har =>
    simp only [List.cons.injEq] at hc; obtain ⟨rfl, rfl⟩ := hc; exact head_arith hA hE hg ht ha hb hk har
  | cmpPtr ha hb =>
    simp only [List.cons.injEq] at hc; obtain ⟨rfl, rfl⟩ := hc; exact head_cmpPtr hA hE hP hg ht ha hb
  | cmpInt hck ha hb =>
    simp only [List.cons.injEq] at hc; obtain ⟨rfl, rfl⟩ := hc; exact head_cmpInt hA hE hP hck hg ht ha hb
  | ptrAddLast hv h₀ _ ho hn _ hxr =>
    simp only [List.cons.injEq] at hc; obtain ⟨rfl, rfl⟩ := hc; exact head_ptrAddLast hv h₀ ho hn hxr
  | ptrDiff ha hb hs =>
    simp only [List.cons.injEq] at hc; obtain ⟨rfl, rfl⟩ := hc; exact head_ptrDiff hA hE hT hg ht ha hb hs
  | logRight hnd hn hb hsb =>
    simp only [List.cons.injEq] at hc; obtain ⟨rfl, rfl⟩ := hc; exact head_logRight hA hE hg ht hnd hn hb hsb
  | condValRight _ hn h₅ h₃ hb =>
    simp only [List.cons.injEq] at hc; obtain ⟨rfl, rfl⟩ := hc; exact head_condValRight hA hE hg ht hn h₅ h₃ hb
  | vload | vstore => simp only [List.cons.injEq] at hc; obtain ⟨rfl, rfl⟩ := hc; cases hvl _ rfl
  | assign hl hs hr hal hv =>
    simp only [List.cons.injEq] at hc; obtain ⟨rfl, rfl⟩ := hc; exact head_assign hA hE hP hT henv.T henv.volAcc hg ht hl hs hr hal hv
  | compound | ptrCompound | incDec | ptrIncDec | fcompound | fincDec => exact (hnc trivial).elim
  | call =>
    simp only [List.cons.injEq] at hc; obtain ⟨rfl, rfl⟩ := hc; exact head_call
  | trap => simp only [List.cons.injEq] at hc; obtain ⟨rfl, rfl⟩ := hc; exact (hh rfl).elim
  | fltConv hck h hs hnb hst hv =>
    simp only [List.cons.injEq] at hc; obtain ⟨rfl, rfl⟩ := hc; exact head_fltConv hA hE hck hg ht h hs hnb hst hv
  | fneg h hk =>
    simp only [List.cons.injEq] at hc; obtain ⟨rfl, rfl⟩ := hc; exact head_fneg hA hE hg ht h hk
  | farith ha hb hk ho =>
    simp only [List.cons.injEq] at hc; obtain ⟨rfl, rfl⟩ := hc; exact head_farith hA hE hg ht ha hb hk ho
  | fcmp _ ha hb hk =>
    simp only [List.cons.injEq] at hc; obtain ⟨rfl, rfl⟩ := hc; exact head_fcmp hA hE hg ht ha hb hk
  | aload | astore | axchg | armwOld | armwNew | afence | asfence | armwOldArm | armwNewArm =>
    exact (hna trivial).elim
  | valSets hs hty hw hx hn => exact head_valSets hs hty hw hx hn hc.symm
  | valBfRead h₁ h₂ h₃ h₄ h₅ h₆ =>
    simp only [List.cons.injEq] at hc; obtain ⟨rfl, rfl⟩ := hc; exact head_valBfRead h₁ h₂ h₃ h₄ h₅ h₆
  -- The bit-field accesses have no typing at `bf := false` (`not_tr_bfKid`).
  | bfload hl hb =>
    simp only [List.cons.injEq] at hc; obtain ⟨rfl, rfl⟩ := hc
    cases bf
    · exact (not_tr_bfKid ht).elim
    · exact head_bfload hA hE henv.comps hg ht hl hb (hbfv rfl rfl rfl)
  | bfassign hl hb hr =>
    simp only [List.cons.injEq] at hc; obtain ⟨rfl, rfl⟩ := hc
    cases bf
    · exact (not_tr_bfKid ht).elim
    · obtain ⟨hv, hni⟩ := hbfa rfl rfl rfl
      exact head_bfassign hA hE henv.comps hg ht hl hb hr hv hni
  | bfcompound | bfincDec => exact (hnc trivial).elim

end

end VerifiedCC.Proof.Lower
