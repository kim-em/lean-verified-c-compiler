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

end VerifiedCC.Proof.Lower
