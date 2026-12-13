/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.ExprDecomp

/-!
# One step of a head node's own code

For a head node (`Own`) whose own code starts with `s`: every step of
`s` gives an `Adv` (C goes wrong, or reaches an expression matching the
code after `s`), and an `s` with no step makes C go wrong (`HeadOK`).

Owner: lane A (`Lower.correct`).
-/

namespace VerifiedCC.Proof.Lower

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.IR VerifiedCC.Compile VerifiedCC.Compile.Lower
open VerifiedCC.Proof.CStep VerifiedCC.Proof.Progress VerifiedCC.Frontend

section
variable {L : C.Linked} {a : C.Act} {X : ECtx} {G : Cfg.Ctx} {Y : Typed1.Ctx} {ρ : Cfg.Temps} {m : C.Mem}

variable (X L a G ρ m) in
/-- **The steps of a head's first own statement `s`**. -/
def HeadOK (k : C.RExpr) (n : Nat) (s : St) (rest : List St) (r : Option AExpr) (n' : Nat) : Prop :=
  (∀ ρ' m' s', CodeStep G ρ m s ρ' m' s' → Adv X L a G ρ' k m m' n (flatS s' ++ rest) r n') ∧
    (CodeStuck G ρ m s → Wrongs L a k m)

/-- A catch-up to a value of the result is an advance with no code left. -/
theorem Adv.of_cum {ρ' : Cfg.Temps} {k : C.RExpr} {m' : C.Mem} {n n' : Nat} {r : Option AExpr}
    (h : CUm L a G ρ' k m m' r) (hr : RB n' r) (hn : n ≤ n') : Adv X L a G ρ' k m m' n [] r n' := by
  rcases h with ⟨v, fp, hs, hv⟩ | hw
  · exact .inr ⟨_, hs, .val hv hr hn⟩
  · exact .inl hw

/-- A head whose own code is one instruction other than a call. -/
theorem HeadOK.instr {k : C.RExpr} {n n' : Nat} {i : Instr} {r : Option AExpr} (hc : Cfg.isCall i = false)
    (hs : ∀ ρ' m', InstrStep G ρ i m ρ' m' → CUm L a G ρ' k m m' r) (hr : RB n' r) (hn : n ≤ n')
    (hw : (¬ ∃ ρ' m', InstrStep G ρ i m ρ' m') → Wrongs L a k m) :
    HeadOK L a X G ρ m k n (.instr i) [] r n' := by
  refine ⟨fun ρ' m' s' h => ?_, fun h => hw h.2⟩
  cases h with
  | instr h => simpa [flatS] using Adv.of_cum (hs _ _ h) hr hn

theorem nis_of_gr {nd ty ks} (hg : GR L a (.op nd ty ks)) (hnc : ∀ f args fty, nd ≠ .call f args fty) :
    C.NodeInSlice L.target nd ty :=
  (gr_op hg).1.resolve_right fun ⟨f, args, fty, h⟩ => hnc f args fty h |>.elim

theorem rb_temp {t : Sty} {x n' : Nat} (h : x < n') : RB n' (some ⟨t, .temp ⟨x⟩⟩) :=
  fun _ hv => by cases hv; exact ReadsBelow.temp h

/-! ### The heads with one instruction -/

theorem head_valSet {v fp n t x n'} {e : Expr t} (he : e.eval G ρ = some v) (hty : TyOK t v) (hx : n ≤ x)
    (hx' : x < n') : HeadOK L a X G ρ m (.val v fp) n (.instr (.set (⟨x⟩ : Temp t) e)) [] (some ⟨t, .temp ⟨x⟩⟩) n' :=
  HeadOK.instr rfl (fun ρ' m' h => by
      cases h with
      | set he' => rw [he] at he'; cases he'; exact .inl ⟨v, fp, .refl, valR_set hty⟩)
    (rb_temp hx') (by omega) fun h => (h ⟨_, _, .set he⟩).elim

section
variable (hA : AtomR X G L a)
include hA

theorem head_unary (hP : StepParts) {op ak e ty k n w s v n₁} (hg : GR L a (.op (.unary op ak e) ty [k]))
    (ht : TR Y (.op (.unary op ak e) ty [k])) (h : MR X G ρ m k n [] (some ⟨.int w s, v⟩) n₁)
    (hk : KindR ak (.int w s)) :
    HeadOK L a X G ρ m (.op (.unary op ak e) ty [k]) n
      (.instr (.set (⟨n₁⟩ : Temp (.int w s)) (.un (match (generalizing := false) op with | .neg => .neg | .bitNot => .not) v)))
      [] (some ⟨.int w s, .temp ⟨n₁⟩⟩) (n₁ + 1) := by
  have hcu := MR.catchUp (m := m) hA h rfl (gr_kid hg (by simp)) (tr_kid ht (by simp))
  have hb := MR.bounds h
  exact HeadOK.instr rfl (fun ρ' m' hi => by
      have h2 := step_unary (e := e) (ty := ty) hk hcu (hb.2.2 _ rfl) hi; rw [h2.1]; exact h2.2)
    (rb_temp (by omega)) (by omega) (hP.unaryStuck (nis_of_gr hg fun _ _ _ h => by cases h) hk hcu)

theorem head_arith {op ak x y ty ka kb n va n₁ vb n₂ r} (hg : GR L a (.op (.arith op ak x y) ty [ka, kb]))
    (ht : TR Y (.op (.arith op ak x y) ty [ka, kb])) (ha : MR X G ρ m ka n [] (some va) n₁)
    (hb : MR X G ρ m kb n₁ [] (some vb) n₂) (hk : KindR ak va.1) (har : ArithR op va vb r) :
    HeadOK L a X G ρ m (.op (.arith op ak x y) ty [ka, kb]) n (.instr (.set (⟨n₂⟩ : Temp r.1) r.2)) []
      (some ⟨r.1, .temp ⟨n₂⟩⟩) (n₂ + 1) := by
  have hca := MR.catchUp (m := m) hA ha rfl (gr_kid hg (by simp)) (tr_kid ht (by simp))
  have hcb := MR.catchUp (m := m) hA hb rfl (gr_kid hg (by simp)) (tr_kid ht (by simp))
  have ba := MR.bounds ha; have bb := MR.bounds hb
  have hn := nis_of_gr hg fun _ _ _ h => by cases h
  exact HeadOK.instr rfl (fun ρ' m' hi => by
      obtain ⟨rfl, h'⟩ := step_arith hn hk har hca hcb ((ba.2.2 _ rfl).mono bb.1) (bb.2.2 _ rfl) hi; exact h')
    (rb_temp (by omega)) (by omega) (step_arith_stuck hn hk har hca hcb)

theorem head_convInt {ck e ty k n w s v n₁ w' s'} (hT : X.T = L.target)
    (hck : ck = .intPromotion ∨ ck = .usualArith ∨ ck = .defaultArgPromotion ∨ ck = .assign ∨ ck = .cast)
    (hg : GR L a (.op (.conv ck e) ty [k])) (ht : TR Y (.op (.conv ck e) ty [k]))
    (h : MR X G ρ m k n [] (some ⟨.int w s, v⟩) n₁) (hs : styOf? X.T ty.ty = some (.int w' s')) :
    HeadOK L a X G ρ m (.op (.conv ck e) ty [k]) n (.instr (.set (⟨n₁⟩ : Temp (.int w' s')) (.conv v))) []
      (some ⟨.int w' s', .temp ⟨n₁⟩⟩) (n₁ + 1) := by
  have hcu := MR.catchUp (m := m) hA h rfl (gr_kid hg (by simp)) (tr_kid ht (by simp))
  have hb := MR.bounds h
  have hn := nis_of_gr hg fun _ _ _ h => by cases h
  obtain ⟨k₂, hk₂⟩ := styOf_int_inv hs
  rw [hk₂] at hs
  exact HeadOK.instr rfl (fun ρ' m' hi => by
      obtain ⟨rfl, h'⟩ := step_convInt hT.symm hck hn hk₂ hs hcu (hb.2.2 _ rfl) hi; exact h')
    (rb_temp (by omega)) (by omega) (step_convInt_stuck hck hn hk₂ hcu)

theorem head_ptrToInt {e ty k n p n₁ w s} (hT : X.T = L.target) (hg : GR L a (.op (.conv .pointerToInt e) ty [k]))
    (ht : TR Y (.op (.conv .pointerToInt e) ty [k])) (h : MR X G ρ m k n [] (some ⟨.ptr, p⟩) n₁)
    (hs : styOf? X.T ty.ty = some (.int w s)) :
    HeadOK L a X G ρ m (.op (.conv .pointerToInt e) ty [k]) n (.instr (.ptrToInt (⟨n₁⟩ : Temp (.int w s)) p)) []
      (some ⟨.int w s, .temp ⟨n₁⟩⟩) (n₁ + 1) := by
  have hcu := MR.catchUp (m := m) hA h rfl (gr_kid hg (by simp)) (tr_kid ht (by simp))
  have hb := MR.bounds h
  have hn := nis_of_gr hg fun _ _ _ h => by cases h
  obtain ⟨k₂, hk₂⟩ := styOf_int_inv hs
  rw [hk₂, hT] at hs
  exact HeadOK.instr rfl (fun ρ' m' hi => step_ptrToInt hk₂ hs hcu (hb.2.2 _ rfl) hi)
    (rb_temp (by omega)) (by omega) (step_ptrToInt_stuck hn hk₂ hs hcu)

theorem head_ptrDiff {x y sz ty ka kb n pa n₁ pb n₂} (hT : X.T = L.target)
    (hg : GR L a (.op (.ptrDiff x y sz) ty [ka, kb])) (ht : TR Y (.op (.ptrDiff x y sz) ty [ka, kb]))
    (ha : MR X G ρ m ka n [] (some ⟨.ptr, pa⟩) n₁) (hb : MR X G ρ m kb n₁ [] (some ⟨.ptr, pb⟩) n₂)
    (hs : styOf? X.T ty.ty = some .offset) :
    HeadOK L a X G ρ m (.op (.ptrDiff x y sz) ty [ka, kb]) n (.instr (.ptrDiff ⟨n₂⟩ pa pb sz)) []
      (some ⟨.offset, .temp ⟨n₂⟩⟩) (n₂ + 1) := by
  have hca := MR.catchUp (m := m) hA ha rfl (gr_kid hg (by simp)) (tr_kid ht (by simp))
  have hcb := MR.catchUp (m := m) hA hb rfl (gr_kid hg (by simp)) (tr_kid ht (by simp))
  have ba := MR.bounds ha; have bb := MR.bounds hb
  have hn := nis_of_gr hg fun _ _ _ h => by cases h
  obtain ⟨k₂, hk₂⟩ := styOf_int_inv hs
  rw [hk₂, hT] at hs
  exact HeadOK.instr rfl (fun ρ' m' hi =>
      step_ptrDiff hn hk₂ hs hca hcb ((ba.2.2 _ rfl).mono bb.1) (bb.2.2 _ rfl) hi)
    (rb_temp (by omega)) (by omega) (step_ptrDiff_stuck hn hk₂ hs hca hcb)

theorem head_cmpPtr (hP : StepParts) {op x y ty ka kb n pa n₁ pb n₂} (hg : GR L a (.op (.cmp op .pointer x y) ty [ka, kb]))
    (ht : TR Y (.op (.cmp op .pointer x y) ty [ka, kb])) (ha : MR X G ρ m ka n [] (some ⟨.ptr, pa⟩) n₁)
    (hb : MR X G ρ m kb n₁ [] (some ⟨.ptr, pb⟩) n₂) :
    HeadOK L a X G ρ m (.op (.cmp op .pointer x y) ty [ka, kb]) n (.instr (.ptrCmp ⟨n₂⟩ (cmpOf op) pa pb)) []
      (some ⟨.cint, .temp ⟨n₂⟩⟩) (n₂ + 1) := by
  have hca := MR.catchUp (m := m) hA ha rfl (gr_kid hg (by simp)) (tr_kid ht (by simp))
  have hcb := MR.catchUp (m := m) hA hb rfl (gr_kid hg (by simp)) (tr_kid ht (by simp))
  have ba := MR.bounds ha; have bb := MR.bounds hb
  have hn := nis_of_gr hg fun _ _ _ h => by cases h
  have hra := (ba.2.2 _ rfl).mono bb.1; have hrb := bb.2.2 _ rfl
  refine HeadOK.instr rfl (fun ρ' m' hi => ?_) (rb_temp (by omega)) (by omega) (hP.cmpPtrStuck hn hca hcb)
  cases op with
  | eq => exact step_ptrEq (.inl rfl) hn hca hcb hra hrb hi
  | ne => exact step_ptrEq (.inr rfl) hn hca hcb hra hrb hi
  | lt => exact step_ptrRel (.inl rfl) hn hca hcb hra hrb hi
  | gt => exact step_ptrRel (.inr (.inl rfl)) hn hca hcb hra hrb hi
  | le => exact step_ptrRel (.inr (.inr (.inl rfl))) hn hca hcb hra hrb hi
  | ge => exact step_ptrRel (.inr (.inr (.inr rfl))) hn hca hcb hra hrb hi

theorem head_cmpInt (hP : StepParts) {op ck x y ty ka kb n w s ea n₁ eb n₂} (hck : ck ≠ .pointer)
    (hg : GR L a (.op (.cmp op ck x y) ty [ka, kb])) (ht : TR Y (.op (.cmp op ck x y) ty [ka, kb]))
    (ha : MR X G ρ m ka n [] (some ⟨.int w s, ea⟩) n₁) (hb : MR X G ρ m kb n₁ [] (some ⟨.int w s, eb⟩) n₂) :
    HeadOK L a X G ρ m (.op (.cmp op ck x y) ty [ka, kb]) n (.instr (.set (⟨n₂⟩ : Temp .cint) (.cmp (cmpOf op) ea eb)))
      [] (some ⟨.cint, .temp ⟨n₂⟩⟩) (n₂ + 1) := by
  have hca := MR.catchUp (m := m) hA ha rfl (gr_kid hg (by simp)) (tr_kid ht (by simp))
  have hcb := MR.catchUp (m := m) hA hb rfl (gr_kid hg (by simp)) (tr_kid ht (by simp))
  have ba := MR.bounds ha; have bb := MR.bounds hb
  have hn := nis_of_gr hg fun _ _ _ h => by cases h
  have hci : C.cmpIsInt ck = true := by
    have : C.cmpIsInt ck = true ∨ ck = .pointer := hn
    exact this.resolve_right hck
  exact HeadOK.instr rfl (fun ρ' m' hi => by
      obtain ⟨rfl, h'⟩ := step_cmpInt hci hn hca hcb ((ba.2.2 _ rfl).mono bb.1) (bb.2.2 _ rfl) hi; exact h')
    (rb_temp (by omega)) (by omega) (hP.cmpIntStuck hck hn hca hcb)

end

end

end VerifiedCC.Proof.Lower
