/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.CodeRun

/-!
# Every successful lowering of an expression is described by `LowR`

`rvalue_inv`: if `rvalue X e` succeeds from state `s`, ending in `s'`,
it emitted some `code` after `s.out` with `LowR X e s.next code r
s'.next`; `lvalue_inv` and `list_inv` likewise for designators and
argument lists. The proof is one lemma per case of `rvalueNode`
(`inv_*`), from the primitives' inversions (`CodeRun.lean`), and a
mutual induction over expressions.

Owner: lane A (`Lower.correct`).
-/

namespace VerifiedCC.Proof.Lower

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.IR VerifiedCC.Compile VerifiedCC.Compile.Lower

variable {X : ECtx} {β : Type}

/-- The inversion property of an expression lowered as a value. -/
def RInv (X : ECtx) (e : Ast.Expr) : Prop :=
  ∀ s r s', (rvalue X e).run s = .ok (r, s') → ∃ code, Em s s' code ∧ LowR X e s.next code r s'.next

/-- The inversion property of a designator. -/
def LInv (X : ECtx) (e : Ast.Expr) : Prop :=
  ∀ s a s', (lvalue X e).run s = .ok (a, s') → ∃ code, Em s s' code ∧ LowL X e s.next code a s'.next

/-- The inversion property of an argument list. -/
def AInv (X : ECtx) (es : List Ast.Expr) : Prop :=
  ∀ s vs s', (rvalueList X es).run s = .ok (vs, s') → ∃ code, Em s s' code ∧ LowArgs X es s.next code vs s'.next

theorem bindR {e : Ast.Expr} {f : Option AExpr → LM β} (ih : RInv X e) {s b s''}
    (h : (rvalue X e >>= f).run s = .ok (b, s'')) :
    ∃ code r s', Em s s' code ∧ LowR X e s.next code r s'.next ∧ (f r).run s' = .ok (b, s'') := by
  obtain ⟨r, s', h₁, h⟩ := run_bind h
  obtain ⟨code, hem, hl⟩ := ih s r s' h₁
  exact ⟨code, r, s', hem, hl, h⟩

theorem bindRV {e : Ast.Expr} {f : AExpr → LM β} (ih : RInv X e) {s b s''}
    (h : (rvalue X e >>= fun r => needVal r >>= f).run s = .ok (b, s'')) :
    ∃ code v s', Em s s' code ∧ LowR X e s.next code (some v) s'.next ∧ (f v).run s' = .ok (b, s'') := by
  obtain ⟨code, r, s', hem, hl, h⟩ := bindR ih h
  obtain ⟨v, s₂, h₂, h⟩ := run_bind h
  obtain ⟨rfl, rfl⟩ := run_needVal h₂
  exact ⟨code, v, s₂, hem, hl, h⟩

theorem bindRP {e : Ast.Expr} {f : Expr .ptr → LM β} (ih : RInv X e) {s b s''}
    (h : (rvalue X e >>= fun r => needVal r >>= fun v => asTy .ptr v >>= f).run s = .ok (b, s'')) :
    ∃ code p s', Em s s' code ∧ LowR X e s.next code (some ⟨.ptr, p⟩) s'.next ∧ (f p).run s' = .ok (b, s'') := by
  obtain ⟨code, v, s', hem, hl, h⟩ := bindRV ih h
  obtain ⟨p, s₂, h₂, h⟩ := run_bind h
  obtain ⟨rfl, rfl⟩ := run_asTy h₂
  exact ⟨code, p, s₂, hem, hl, h⟩

theorem bindL {e : Ast.Expr} {f : Expr .ptr → LM β} (ih : LInv X e) {s b s''}
    (h : (lvalue X e >>= f).run s = .ok (b, s'')) :
    ∃ code a s', Em s s' code ∧ LowL X e s.next code a s'.next ∧ (f a).run s' = .ok (b, s'') := by
  obtain ⟨a, s', h₁, h⟩ := run_bind h
  obtain ⟨code, hem, hl⟩ := ih s a s' h₁
  exact ⟨code, a, s', hem, hl, h⟩

theorem inv_intConst {v ty c l} : RInv X (.mk (.intConst v) ty c l) := by
  intro s r s' h
  rw [rvalue, rvalueNode] at h
  obtain ⟨t, s₁, h₁, h⟩ := run_bind h
  obtain ⟨ht, rfl⟩ := run_styOf h₁
  cases t with
  | int w sg => obtain ⟨rfl, rfl⟩ := run_pure h; exact ⟨[], Em.refl rfl, .intConst ht⟩
  | ptr => exact (run_fail h).elim

theorem inv_load {e ty c l} (ih : LInv X e) : RInv X (.mk (.conv .lvalue e) ty c l) := by
  intro s r s' h
  rw [rvalue, rvalueNode] at h
  obtain ⟨code, a, s₁, hem, hl, k₁⟩ := bindL ih h
  obtain ⟨t, s₂, h₂, k₂⟩ := run_bind k₁
  obtain ⟨ht, rfl⟩ := run_styOf h₂
  obtain ⟨al, s₃, h₃, k₃⟩ := run_bind k₂
  obtain ⟨hal, rfl⟩ := run_alignOfQ h₃
  obtain ⟨x, s₄, h₄, k₄⟩ := run_bind k₃
  obtain ⟨rfl, hn₄, ho₄⟩ := run_fresh h₄
  obtain ⟨u, s₅, h₅, k₅⟩ := run_bind k₄
  obtain ⟨hn₅, ho₅⟩ := run_emitI h₅
  obtain ⟨rfl, rfl⟩ := run_pure k₅
  refine ⟨_, hem.trans (Em.push (by rw [ho₅, ho₄])), ?_⟩
  rw [hn₅, hn₄]; exact .load hl ht hal

theorem inv_arrayDecay {e ty c l} (ih : LInv X e) : RInv X (.mk (.conv .arrayDecay e) ty c l) := by
  intro s r s' h
  rw [rvalue, rvalueNode] at h
  obtain ⟨code, a, s₁, hem, hl, k₁⟩ := bindL ih h
  obtain ⟨rfl, rfl⟩ := run_pure k₁
  exact ⟨code, hem, .arrayDecay hl⟩

theorem inv_funDecay {e ty c l} (ih : LInv X e) : RInv X (.mk (.conv .functionDecay e) ty c l) := by
  intro s r s' h
  rw [rvalue, rvalueNode] at h
  obtain ⟨code, a, s₁, hem, hl, k₁⟩ := bindL ih h
  obtain ⟨rfl, rfl⟩ := run_pure k₁
  exact ⟨code, hem, .funDecay hl⟩

theorem inv_toVoid {e ty c l} (ih : RInv X e) : RInv X (.mk (.conv .toVoid e) ty c l) := by
  intro s r s' h
  rw [rvalue, rvalueNode] at h
  obtain ⟨code, r₁, s₁, hem, hl, k₁⟩ := bindR ih h
  obtain ⟨rfl, rfl⟩ := run_pure k₁
  exact ⟨code, hem, .toVoid hl⟩

theorem inv_nullPtr {e ty c l} (ih : RInv X e) : RInv X (.mk (.conv .nullToPointer e) ty c l) := by
  intro s r s' h
  rw [rvalue, rvalueNode] at h
  obtain ⟨code, r₁, s₁, hem, hl, k₁⟩ := bindR ih h
  obtain ⟨rfl, rfl⟩ := run_pure k₁
  exact ⟨code, hem, .nullPtr hl⟩

theorem inv_ptrPtr {e ty c l} (ih : RInv X e) : RInv X (.mk (.conv .pointerToPointer e) ty c l) := by
  intro s r s' h
  rw [rvalue, rvalueNode] at h
  obtain ⟨code, p, s₁, hem, hl, k₁⟩ := bindRP ih h
  obtain ⟨rfl, rfl⟩ := run_pure k₁
  exact ⟨code, hem, .ptrPtr hl⟩

theorem inv_ptrToInt {e ty c l} (ih : RInv X e) : RInv X (.mk (.conv .pointerToInt e) ty c l) := by
  intro s r s' h
  rw [rvalue, rvalueNode] at h
  obtain ⟨code, p, s₁, hem, hl, k₁⟩ := bindRP ih h
  obtain ⟨t, s₂, h₂, k₂⟩ := run_bind k₁
  obtain ⟨ht, rfl⟩ := run_styOf h₂
  cases t with
  | ptr => exact (run_fail k₂).elim
  | int w sg =>
    obtain ⟨x, s₃, h₃, k₃⟩ := run_bind k₂
    obtain ⟨rfl, hn₃, ho₃⟩ := run_fresh h₃
    obtain ⟨u, s₄, h₄, k₄⟩ := run_bind k₃
    obtain ⟨hn₄, ho₄⟩ := run_emitI h₄
    obtain ⟨rfl, rfl⟩ := run_pure k₄
    refine ⟨_, hem.trans (Em.push (by rw [ho₄, ho₃])), ?_⟩
    rw [hn₄, hn₃]; exact .ptrToInt hl ht

theorem inv_intToPtr {e ty c l} (ih : RInv X e) : RInv X (.mk (.conv .intToPointer e) ty c l) := by
  intro s r s' h
  rw [rvalue, rvalueNode] at h
  obtain ⟨code, ⟨tv, v⟩, s₁, hem, hl, k₁⟩ := bindRV ih h
  cases tv with
  | ptr => simp only [Lower.asInt] at k₁; exact (run_fail_bind k₁).elim
  | int w sg =>
    simp only [Lower.asInt, pure_bind] at k₁
    obtain ⟨x, s₃, h₃, k₃⟩ := run_bind k₁
    obtain ⟨rfl, hn₃, ho₃⟩ := run_fresh h₃
    obtain ⟨u, s₄, h₄, k₄⟩ := run_bind k₃
    obtain ⟨hn₄, ho₄⟩ := run_emitI h₄
    obtain ⟨rfl, rfl⟩ := run_pure k₄
    refine ⟨_, hem.trans (Em.push (by rw [ho₄, ho₃])), ?_⟩
    rw [hn₄, hn₃]; exact .intToPtr hl

/-- The integer conversions, after `rvalueNode`'s equation. -/
theorem inv_convBody {k e ty c l} (ih : RInv X e)
    (hk : k = .intPromotion ∨ k = .usualArith ∨ k = .defaultArgPromotion ∨ k = .assign ∨ k = .cast)
    {s r s'} {f : AExpr → LM (Option AExpr)}
    (hf : ∀ v, f v = (do
      let t ← styOf X.T ty
      match v.1, t with
      | .ptr, .ptr => pure (some v)
      | _, _ => some <$> convFresh t v))
    (h : (rvalue X e >>= fun r => needVal r >>= f).run s = .ok (r, s')) :
    ∃ code, Em s s' code ∧ LowR X (.mk (.conv k e) ty c l) s.next code r s'.next := by
  obtain ⟨code, ⟨tv, v⟩, s₁, hem, hl, k₁⟩ := bindRV ih h
  rw [hf] at k₁
  obtain ⟨t, s₂, h₂, k₂⟩ := run_bind k₁
  obtain ⟨ht, rfl⟩ := run_styOf h₂
  cases tv with
  | ptr =>
    cases t with
    | ptr =>
      obtain ⟨rfl, rfl⟩ := run_pure k₂
      exact ⟨code, hem, .convPtr hk hl ht⟩
    | int w sg =>
      obtain ⟨z, k₃, -⟩ := run_map k₂
      obtain ⟨_, _, _, _, _, hv, -⟩ := run_convFresh k₃
      cases hv
  | int w sg =>
    cases t with
    | ptr =>
      obtain ⟨z, k₃, -⟩ := run_map k₂
      obtain ⟨_, _, _, _, _, -, ht', -⟩ := run_convFresh k₃
      cases ht'
    | int w' sg' =>
      obtain ⟨z, k₃, rfl⟩ := run_map k₂
      obtain ⟨_, _, _, _, _, hv, ht', rfl, hn, hem'⟩ := run_convFresh k₃
      cases hv; cases ht'
      refine ⟨_, hem.trans hem', ?_⟩
      rw [hn]; exact .convInt hk hl ht

theorem inv_conv {k e ty c l} (ih : RInv X e)
    (hk : k = .intPromotion ∨ k = .usualArith ∨ k = .defaultArgPromotion ∨ k = .assign ∨ k = .cast) :
    RInv X (.mk (.conv k e) ty c l) := by
  intro s r s' h
  rw [rvalue, rvalueNode.eq_11] at h
  · exact inv_convBody ih hk (fun _ => rfl) h
  all_goals (intro hx; subst hx; rcases hk with h' | h' | h' | h' | h' <;> cases h')

theorem inv_unary {op k e ty c l} (ih : RInv X e) : RInv X (.mk (.unary op k e) ty c l) := by
  intro s r s' h
  cases op <;> rw [rvalue, rvalueNode] at h <;>
  · obtain ⟨code, ⟨tv, v⟩, s₁, hem, hl, k₁⟩ := bindRV ih h
    cases tv with
    | ptr => simp only [Lower.asInt] at k₁; exact (run_fail_bind k₁).elim
    | int w sg =>
      simp only [Lower.asInt, pure_bind] at k₁
      obtain ⟨u, s₂, h₂, k₂⟩ := run_bind k₁
      obtain ⟨hkr, rfl⟩ := run_checkKind h₂
      obtain ⟨z, k₃, rfl⟩ := run_map k₂
      obtain ⟨rfl, hn, hem'⟩ := run_setFresh k₃
      refine ⟨_, hem.trans hem', ?_⟩
      rw [hn]; exact .unary hl hkr

theorem inv_logNot {e ty c l} (ih : RInv X e) : RInv X (.mk (.logNot e) ty c l) := by
  intro s r s' h
  rw [rvalue, rvalueNode] at h
  obtain ⟨code, v, s₁, hem, hl, k₁⟩ := bindRV ih h
  obtain ⟨cv, s₂, h₂, k₂⟩ := run_bind k₁
  obtain ⟨cc, hemc, hc⟩ := run_condOf h₂
  obtain ⟨z, k₃, rfl⟩ := run_map k₂
  obtain ⟨rfl, hn, hem'⟩ := run_setFresh k₃
  refine ⟨_, (hem.trans hemc).trans hem', ?_⟩
  rw [hn]; exact .logNot hl hc

theorem inv_arith {op k a b ty c l} (iha : RInv X a) (ihb : RInv X b) : RInv X (.mk (.arith op k a b) ty c l) := by
  intro s r s' h
  rw [rvalue, rvalueNode] at h
  obtain ⟨ca, va, s₁, hema, hla, k₁⟩ := bindRV iha h
  obtain ⟨cb, vb, s₂, hemb, hlb, k₂⟩ := bindRV ihb k₁
  obtain ⟨u, s₃, h₃, k₃⟩ := run_bind k₂
  obtain ⟨hkr, rfl⟩ := run_checkKind h₃
  obtain ⟨ar, s₄, h₄, k₄⟩ := run_bind k₃
  obtain ⟨har, rfl⟩ := run_arithExpr h₄
  obtain ⟨z, k₅, rfl⟩ := run_map k₄
  obtain ⟨rfl, hn, hem'⟩ := run_setFresh k₅
  refine ⟨_, (hema.trans hemb).trans hem', ?_⟩
  rw [hn]; exact .arith hla hlb hkr har

theorem inv_cmpPtr {op a b ty c l} (iha : RInv X a) (ihb : RInv X b) :
    RInv X (.mk (.cmp op .pointer a b) ty c l) := by
  intro s r s' h
  rw [rvalue, rvalueNode] at h
  obtain ⟨ca, pa, s₁, hema, hla, k₁⟩ := bindRP iha h
  obtain ⟨cb, pb, s₂, hemb, hlb, k₂⟩ := bindRP ihb k₁
  obtain ⟨x, s₃, h₃, k₃⟩ := run_bind k₂
  obtain ⟨rfl, hn₃, ho₃⟩ := run_fresh h₃
  obtain ⟨u, s₄, h₄, k₄⟩ := run_bind k₃
  obtain ⟨hn₄, ho₄⟩ := run_emitI h₄
  obtain ⟨rfl, rfl⟩ := run_pure k₄
  refine ⟨_, (hema.trans hemb).trans (Em.push (by rw [ho₄, ho₃])), ?_⟩
  rw [hn₄, hn₃]; exact .cmpPtr hla hlb

theorem inv_cmpIntBody {op k a b ty c l} (hk : k ≠ .pointer) (iha : RInv X a) (ihb : RInv X b) {s r s'}
    {f : AExpr → AExpr → LM (Option AExpr)}
    (hf : ∀ va vb, f va vb = (do
      let ⟨w, s, ea⟩ ← Lower.asInt va
      let eb ← asTy (.int w s) vb
      some <$> setFresh ⟨.cint, .cmp (cmpOf op) ea eb⟩))
    (h : (rvalue X a >>= fun r => needVal r >>= fun va => rvalue X b >>= fun r' => needVal r' >>= fun vb =>
      f va vb).run s = .ok (r, s')) :
    ∃ code, Em s s' code ∧ LowR X (.mk (.cmp op k a b) ty c l) s.next code r s'.next := by
  obtain ⟨ca, ⟨ta, ea⟩, s₁, hema, hla, k₁⟩ := bindRV iha h
  obtain ⟨cb, vb, s₂, hemb, hlb, k₂⟩ := bindRV ihb k₁
  rw [hf] at k₂
  cases ta with
  | ptr => simp only [Lower.asInt] at k₂; exact (run_fail_bind k₂).elim
  | int w sg =>
    simp only [Lower.asInt, pure_bind] at k₂
    obtain ⟨eb, s₃, h₃, k₃⟩ := run_bind k₂
    obtain ⟨rfl, rfl⟩ := run_asTy h₃
    obtain ⟨z, k₄, rfl⟩ := run_map k₃
    obtain ⟨rfl, hn, hem'⟩ := run_setFresh k₄
    refine ⟨_, (hema.trans hemb).trans hem', ?_⟩
    rw [hn]; exact .cmpInt hk hla hlb

theorem inv_cmpInt {op k a b ty c l} (hk : k ≠ .pointer) (iha : RInv X a) (ihb : RInv X b) :
    RInv X (.mk (.cmp op k a b) ty c l) := by
  intro s r s' h
  cases k with
  | pointer => exact absurd rfl hk
  | _ =>
    rw [rvalue, rvalueNode] at h
    · exact inv_cmpIntBody hk iha ihb (fun _ _ => rfl) h
    all_goals exact hk

theorem inv_ptrAdd {p i sz sb ty c l} (ihp : RInv X p) (ihi : RInv X i) :
    RInv X (.mk (.ptrAdd p i sz sb) ty c l) := by
  intro s r s' h
  rw [rvalue, rvalueNode] at h
  obtain ⟨cp, vp, s₁, hemp, hlp, k₁⟩ := bindRP ihp h
  obtain ⟨ci, vi, s₂, hemi, hli, k₂⟩ := bindRV ihi k₁
  obtain ⟨x, s₃, h₃, k₃⟩ := run_bind k₂
  obtain ⟨cx, hemx, hx⟩ := run_ptrAddFresh h₃
  obtain ⟨rfl, rfl⟩ := run_pure k₃
  exact ⟨_, (hemp.trans hemi).trans hemx, .ptrAdd hlp hli hx⟩

theorem inv_ptrDiff {a b sz ty c l} (iha : RInv X a) (ihb : RInv X b) :
    RInv X (.mk (.ptrDiff a b sz) ty c l) := by
  intro s r s' h
  rw [rvalue, rvalueNode] at h
  obtain ⟨ca, pa, s₁, hema, hla, k₁⟩ := bindRP iha h
  obtain ⟨cb, pb, s₂, hemb, hlb, k₂⟩ := bindRP ihb k₁
  obtain ⟨x, s₃, h₃, k₃⟩ := run_bind k₂
  obtain ⟨rfl, hn₃, ho₃⟩ := run_fresh h₃
  obtain ⟨u, s₄, h₄, k₄⟩ := run_bind k₃
  obtain ⟨hn₄, ho₄⟩ := run_emitI h₄
  obtain ⟨t, s₅, h₅, k₅⟩ := run_bind k₄
  obtain ⟨ht, rfl⟩ := run_styOf h₅
  obtain ⟨y, s₆, h₆, k₆⟩ := run_bind k₅
  obtain ⟨hy, rfl⟩ := run_asTy h₆
  cases hy
  obtain ⟨rfl, rfl⟩ := run_pure k₆
  refine ⟨_, (hema.trans hemb).trans (Em.push (by rw [ho₄, ho₃])), ?_⟩
  rw [hn₄, hn₃]; exact .ptrDiff hla hlb ht

theorem em_nil {s s₁ : LState} {code} (h : Em { s with out := #[] } s₁ code) : s₁.out.toList = code := by
  simpa [Em] using h

theorem inv_logAnd {a b ty c l} (iha : RInv X a) (ihb : RInv X b) : RInv X (.mk (.logAnd a b) ty c l) := by
  intro s r s' h
  rw [rvalue, rvalueNode] at h
  obtain ⟨ca, va, s₁, hema, hla, k₁⟩ := bindRV iha h
  obtain ⟨⟨w, sg, ce⟩, s₂, h₂, k₂⟩ := run_bind k₁
  obtain ⟨cc, hemc, hc⟩ := run_condOf h₂
  obtain ⟨x, s₃, h₃, k₃⟩ := run_bind k₂
  obtain ⟨rfl, hn₃, ho₃⟩ := run_fresh h₃
  obtain ⟨⟨sb, u⟩, s₄, h₄, k₄⟩ := run_bind k₃
  obtain ⟨s₅, h₅, rfl, hn₄, ho₄⟩ := run_sub h₄
  obtain ⟨cb, vb, s₆, hemb, hlb, k₆⟩ := bindRV ihb h₅
  obtain ⟨st, hemt, ht, hn₆⟩ := run_truthInto k₆
  obtain ⟨u', s₇, h₇, k₇⟩ := run_bind k₄
  obtain ⟨hn₇, ho₇⟩ := run_emit h₇
  obtain ⟨rfl, rfl⟩ := run_pure k₇
  refine ⟨_, (hema.trans hemc).trans (Em.push (by rw [ho₇, ho₄, ho₃])), ?_⟩
  rw [em_nil (hemb.trans hemt), hn₇, hn₄, hn₆]
  exact .logAnd hla hc (by rw [hn₃] at hlb; exact hlb) ht

theorem inv_logOr {a b ty c l} (iha : RInv X a) (ihb : RInv X b) : RInv X (.mk (.logOr a b) ty c l) := by
  intro s r s' h
  rw [rvalue, rvalueNode] at h
  obtain ⟨ca, va, s₁, hema, hla, k₁⟩ := bindRV iha h
  obtain ⟨⟨w, sg, ce⟩, s₂, h₂, k₂⟩ := run_bind k₁
  obtain ⟨cc, hemc, hc⟩ := run_condOf h₂
  obtain ⟨x, s₃, h₃, k₃⟩ := run_bind k₂
  obtain ⟨rfl, hn₃, ho₃⟩ := run_fresh h₃
  obtain ⟨⟨sb, u⟩, s₄, h₄, k₄⟩ := run_bind k₃
  obtain ⟨s₅, h₅, rfl, hn₄, ho₄⟩ := run_sub h₄
  obtain ⟨cb, vb, s₆, hemb, hlb, k₆⟩ := bindRV ihb h₅
  obtain ⟨st, hemt, ht, hn₆⟩ := run_truthInto k₆
  obtain ⟨u', s₇, h₇, k₇⟩ := run_bind k₄
  obtain ⟨hn₇, ho₇⟩ := run_emit h₇
  obtain ⟨rfl, rfl⟩ := run_pure k₇
  refine ⟨_, (hema.trans hemc).trans (Em.push (by rw [ho₇, ho₄, ho₃])), ?_⟩
  rw [em_nil (hemb.trans hemt), hn₇, hn₄, hn₆]
  exact .logOr hla hc (by rw [hn₃] at hlb; exact hlb) ht

theorem inv_cond {cnd a b ty c l} (ihc : RInv X cnd) (iha : RInv X a) (ihb : RInv X b) :
    RInv X (.mk (.cond cnd a b) ty c l) := by
  intro s r s' h
  rw [rvalue, rvalueNode] at h
  obtain ⟨cc, vc, s₁, hemc, hlc, k₁⟩ := bindRV ihc h
  obtain ⟨⟨w, sg, ce⟩, s₂, h₂, k₂⟩ := run_bind k₁
  obtain ⟨ct, hemt, hct⟩ := run_condOf h₂
  dsimp only at k₂
  split at k₂
  · rename_i hv
    obtain ⟨⟨sa, u⟩, s₃, h₃, k₃⟩ := run_bind k₂
    obtain ⟨s₄, h₄, rfl, hn₃, ho₃⟩ := run_sub h₃
    obtain ⟨ca, hema, hla⟩ := iha _ _ _ h₄
    obtain ⟨⟨sb, u'⟩, s₅, h₅, k₅⟩ := run_bind k₃
    obtain ⟨s₆, h₆, rfl, hn₅, ho₅⟩ := run_sub h₅
    obtain ⟨cb, hemb, hlb⟩ := ihb _ _ _ h₆
    obtain ⟨u'', s₇, h₇, k₇⟩ := run_bind k₅
    obtain ⟨hn₇, ho₇⟩ := run_emit h₇
    obtain ⟨rfl, rfl⟩ := run_pure k₇
    refine ⟨_, (hemc.trans hemt).trans (Em.push (by rw [ho₇, ho₅, ho₃])), ?_⟩
    rw [em_nil hema, em_nil hemb, hn₇, hn₅]
    exact .condVoid hv hlc hct hla (by rw [hn₃] at hlb; exact hlb)
  · rename_i hv
    obtain ⟨t, s₃, h₃, k₃⟩ := run_bind k₂
    obtain ⟨ht, rfl⟩ := run_styOf h₃
    obtain ⟨x, s₄, h₄, k₄⟩ := run_bind k₃
    obtain ⟨rfl, hn₄, ho₄⟩ := run_fresh h₄
    obtain ⟨⟨sa, u⟩, s₅, h₅, k₅⟩ := run_bind k₄
    obtain ⟨s₆, h₆, rfl, hn₅, ho₅⟩ := run_sub h₅
    obtain ⟨ca, va, s₇, hema, hla, k₇⟩ := bindRV iha h₆
    obtain ⟨ea, s₈, h₈, k₈⟩ := run_bind k₇
    obtain ⟨hea, rfl⟩ := run_asTy h₈
    subst hea
    obtain ⟨hn₈, ho₈⟩ := run_emitI k₈
    obtain ⟨⟨sb, u'⟩, s₉, h₉, k₉⟩ := run_bind k₅
    obtain ⟨s₁₀, h₁₀, rfl, hn₉, ho₉⟩ := run_sub h₉
    obtain ⟨cb, vb, s₁₁, hemb, hlb, k₁₁⟩ := bindRV ihb h₁₀
    obtain ⟨eb, s₁₂, h₁₂, k₁₂⟩ := run_bind k₁₁
    obtain ⟨heb, rfl⟩ := run_asTy h₁₂
    subst heb
    obtain ⟨hn₁₂, ho₁₂⟩ := run_emitI k₁₂
    obtain ⟨u'', s₁₃, h₁₃, k₁₃⟩ := run_bind k₉
    obtain ⟨hn₁₃, ho₁₃⟩ := run_emit h₁₃
    obtain ⟨rfl, rfl⟩ := run_pure k₁₃
    refine ⟨_, (hemc.trans hemt).trans (Em.push (by rw [ho₁₃, ho₉, ho₅, ho₄])), ?_⟩
    rw [em_nil (hema.trans (Em.push ho₈)), em_nil (hemb.trans (Em.push ho₁₂)), hn₁₃, hn₉, hn₁₂]
    refine .condVal (fun e => hv e) hlc hct ht (by rw [hn₄] at hla; exact hla) ?_
    rw [hn₅, hn₈] at hlb; exact hlb

theorem inv_comma {a b ty c l} (iha : RInv X a) (ihb : RInv X b) : RInv X (.mk (.comma a b) ty c l) := by
  intro s r s' h
  rw [rvalue, rvalueNode] at h
  obtain ⟨ca, ra, s₁, hema, hla, k₁⟩ := bindR iha h
  obtain ⟨cb, hemb, hlb⟩ := ihb _ _ _ k₁
  exact ⟨_, hema.trans hemb, .comma hla hlb⟩

theorem inv_addrOf {e ty c l} (ih : LInv X e) : RInv X (.mk (.addrOf e) ty c l) := by
  intro s r s' h
  rw [rvalue, rvalueNode] at h
  obtain ⟨code, a, s₁, hem, hl, k₁⟩ := bindL ih h
  obtain ⟨rfl, rfl⟩ := run_pure k₁
  exact ⟨code, hem, .addrOf hl⟩

theorem inv_assign {lv rv ty c l} (ihl : LInv X lv) (ihr : RInv X rv) : RInv X (.mk (.assign lv rv) ty c l) := by
  intro s r s' h
  rw [rvalue, rvalueNode] at h
  obtain ⟨cl, a, s₁, heml, hll, k₁⟩ := bindL ihl h
  obtain ⟨t, s₂, h₂, k₂⟩ := run_bind k₁
  obtain ⟨ht, rfl⟩ := run_styOf h₂
  obtain ⟨cr, vr, s₃, hemr, hlr, k₃⟩ := bindRV ihr k₂
  obtain ⟨v, s₄, h₄, k₄⟩ := run_bind k₃
  obtain ⟨hv, rfl⟩ := run_asTy h₄
  subst hv
  obtain ⟨al, s₅, h₅, k₅⟩ := run_bind k₄
  obtain ⟨hal, rfl⟩ := run_alignOfQ h₅
  obtain ⟨u, s₆, h₆, k₆⟩ := run_bind k₅
  obtain ⟨hn₆, ho₆⟩ := run_emitI h₆
  obtain ⟨rfl, rfl⟩ := run_pure k₆
  refine ⟨_, (heml.trans hemr).trans (Em.push ho₆), ?_⟩
  rw [hn₆]; exact .assign hll ht hlr hal

theorem ArithR.int_res {op : ArithOp} {w s} {e : Expr (.int w s)} {b r} (h : ArithR op ⟨.int w s, e⟩ b r) :
    ∃ er : Expr (.int w s), r = ⟨.int w s, er⟩ := by
  cases h <;> exact ⟨_, rfl⟩

theorem inv_compound {op k lv rv ct tc fc ty c l} (ihl : LInv X lv) (ihr : RInv X rv) :
    RInv X (.mk (.compoundAssign op k lv rv ct tc fc) ty c l) := by
  intro s r s' h
  rw [rvalue, rvalueNode] at h
  obtain ⟨cl, a, s₁, heml, hll, k₁⟩ := bindL ihl h
  obtain ⟨cr, vr, s₂, hemr, hlr, k₂⟩ := bindRV ihr k₁
  obtain ⟨tl, s₃, h₃, k₃⟩ := run_bind k₂
  obtain ⟨htl, rfl⟩ := run_styOf h₃
  obtain ⟨tc', s₄, h₄, k₄⟩ := run_bind k₃
  obtain ⟨htc, rfl⟩ := run_styOf h₄
  obtain ⟨al, s₅, h₅, k₅⟩ := run_bind k₄
  obtain ⟨hal, rfl⟩ := run_alignOfQ h₅
  obtain ⟨x, s₆, h₆, k₆⟩ := run_bind k₅
  obtain ⟨rfl, hn₆, ho₆⟩ := run_fresh h₆
  obtain ⟨u, s₇, h₇, k₇⟩ := run_bind k₆
  obtain ⟨hn₇, ho₇⟩ := run_emitI h₇
  obtain ⟨y, s₈, h₈, k₈⟩ := run_bind k₇
  obtain ⟨w, sg, e, wc, sc, hy, rfl, rfl, hn₈, hem₈⟩ := run_convFresh h₈
  cases hy
  obtain ⟨u', s₉, h₉, k₉⟩ := run_bind k₈
  obtain ⟨hkr, rfl⟩ := run_checkKind h₉
  obtain ⟨ar, s₁₀, h₁₀, k₁₀⟩ := run_bind k₉
  obtain ⟨har, rfl⟩ := run_arithExpr h₁₀
  obtain ⟨er, rfl⟩ := har.int_res
  obtain ⟨z, s₁₁, h₁₁, k₁₁⟩ := run_bind k₁₀
  obtain ⟨rfl, hn₁₁, hem₁₁⟩ := run_setFresh h₁₁
  obtain ⟨z', s₁₂, h₁₂, k₁₂⟩ := run_bind k₁₁
  obtain ⟨w₂, sg₂, e₂, w₃, sg₃, hz, ht₃, rfl, hn₁₂, hem₁₂⟩ := run_convFresh h₁₂
  cases hz; cases ht₃
  obtain ⟨u'', s₁₃, h₁₃, k₁₃⟩ := run_bind k₁₂
  obtain ⟨hn₁₃, ho₁₃⟩ := run_emitI h₁₃
  obtain ⟨rfl, rfl⟩ := run_pure k₁₃
  refine ⟨_, (((((heml.trans hemr).trans (Em.push (by rw [ho₇, ho₆]))).trans hem₈).trans hem₁₁).trans
    hem₁₂).trans (Em.push ho₁₃), ?_⟩
  rw [hn₇, hn₆] at har
  have := LowR.compound (tc := tc) (fc := fc) (ty := ty) (c := c) (l := l) hll hlr htl htc hal hkr har
  simpa only [hn₁₃, hn₁₂, hn₁₁, hn₈, hn₇, hn₆, List.append_assoc, List.cons_append, List.nil_append,
    Nat.add_assoc, Nat.reduceAdd] using this

theorem inv_ptrCompound {lv i sz sb ty c l} (ihl : LInv X lv) (ihi : RInv X i) :
    RInv X (.mk (.ptrCompoundAssign lv i sz sb) ty c l) := by
  intro s r s' h
  rw [rvalue, rvalueNode] at h
  obtain ⟨cl, a, s₁, heml, hll, k₁⟩ := bindL ihl h
  obtain ⟨ci, vi, s₂, hemi, hli, k₂⟩ := bindRV ihi k₁
  obtain ⟨al, s₃, h₃, k₃⟩ := run_bind k₂
  obtain ⟨hal, rfl⟩ := run_alignOfQ h₃
  obtain ⟨q, s₄, h₄, k₄⟩ := run_bind k₃
  obtain ⟨rfl, hn₄, ho₄⟩ := run_fresh h₄
  obtain ⟨u, s₅, h₅, k₅⟩ := run_bind k₄
  obtain ⟨hn₅, ho₅⟩ := run_emitI h₅
  obtain ⟨q', s₆, h₆, k₆⟩ := run_bind k₅
  obtain ⟨cx, hemx, hx⟩ := run_ptrAddFresh h₆
  obtain ⟨u', s₇, h₇, k₇⟩ := run_bind k₆
  obtain ⟨hn₇, ho₇⟩ := run_emitI h₇
  obtain ⟨rfl, rfl⟩ := run_pure k₇
  refine ⟨_, (((heml.trans hemi).trans (Em.push (by rw [ho₅, ho₄]))).trans hemx).trans (Em.push ho₇), ?_⟩
  rw [hn₇]; rw [hn₅, hn₄] at hx
  exact .ptrCompound hll hli hal hx

end VerifiedCC.Proof.Lower
