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

open CFrontend CFrontend.Ast VerifiedCC.IR VerifiedCC.Compile VerifiedCC.Compile.Lower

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
  | flt _ => exact (run_fail h).elim

theorem inv_sizeofType {t v ty c l} : RInv X (.mk (.sizeofType t v) ty c l) := by
  intro s r s' h
  rw [rvalue, rvalueNode] at h
  obtain ⟨t, s₁, h₁, h⟩ := run_bind h
  obtain ⟨ht, rfl⟩ := run_styOf h₁
  cases t with
  | int w sg => obtain ⟨rfl, rfl⟩ := run_pure h; exact ⟨[], Em.refl rfl, .sizeofType ht⟩
  | ptr => exact (run_fail h).elim
  | flt _ => exact (run_fail h).elim

theorem inv_alignofType {t v ty c l} : RInv X (.mk (.alignofType t v) ty c l) := by
  intro s r s' h
  rw [rvalue, rvalueNode] at h
  obtain ⟨t, s₁, h₁, h⟩ := run_bind h
  obtain ⟨ht, rfl⟩ := run_styOf h₁
  cases t with
  | int w sg => obtain ⟨rfl, rfl⟩ := run_pure h; exact ⟨[], Em.refl rfl, .alignofType ht⟩
  | ptr => exact (run_fail h).elim
  | flt _ => exact (run_fail h).elim

theorem inv_load {cf fe : Bool} {e ty c l} (ih : LInv X e) : RInv X (.mk (.conv .lvalue e cf fe) ty c l) := by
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

theorem inv_arrayDecay {cf fe : Bool} {e ty c l} (ih : LInv X e) : RInv X (.mk (.conv .arrayDecay e cf fe) ty c l) := by
  intro s r s' h
  rw [rvalue, rvalueNode] at h
  obtain ⟨code, a, s₁, hem, hl, k₁⟩ := bindL ih h
  obtain ⟨rfl, rfl⟩ := run_pure k₁
  exact ⟨code, hem, .arrayDecay hl⟩

theorem inv_funDecay {cf fe : Bool} {e ty c l} (ih : LInv X e) : RInv X (.mk (.conv .functionDecay e cf fe) ty c l) := by
  intro s r s' h
  rw [rvalue, rvalueNode] at h
  obtain ⟨code, a, s₁, hem, hl, k₁⟩ := bindL ih h
  obtain ⟨rfl, rfl⟩ := run_pure k₁
  exact ⟨code, hem, .funDecay hl⟩

theorem inv_toVoid {cf fe : Bool} {e ty c l} (ih : RInv X e) : RInv X (.mk (.conv .toVoid e cf fe) ty c l) := by
  intro s r s' h
  rw [rvalue, rvalueNode] at h
  obtain ⟨code, r₁, s₁, hem, hl, k₁⟩ := bindR ih h
  obtain ⟨rfl, rfl⟩ := run_pure k₁
  exact ⟨code, hem, .toVoid hl⟩

theorem inv_nullPtr {cf fe : Bool} {e ty c l} (ih : RInv X e) : RInv X (.mk (.conv .nullToPointer e cf fe) ty c l) := by
  intro s r s' h
  rw [rvalue, rvalueNode] at h
  obtain ⟨code, r₁, s₁, hem, hl, k₁⟩ := bindR ih h
  match r₁, hl, k₁ with
  | some ⟨.ptr, p⟩, hl, k₁ =>
    obtain ⟨rfl, rfl⟩ := run_pure k₁
    exact ⟨code, hem, .nullKeep hl⟩
  | some ⟨.int _ _, _⟩, hl, k₁ =>
    obtain ⟨rfl, rfl⟩ := run_pure k₁
    exact ⟨code, hem, .nullPtr hl (fun _ h => by cases h)⟩
  | some ⟨.flt _, _⟩, hl, k₁ =>
    obtain ⟨rfl, rfl⟩ := run_pure k₁
    exact ⟨code, hem, .nullPtr hl (fun _ h => by cases h)⟩
  | none, hl, k₁ =>
    obtain ⟨rfl, rfl⟩ := run_pure k₁
    exact ⟨code, hem, .nullPtr hl (fun _ h => by cases h)⟩

theorem inv_ptrPtr {cf fe : Bool} {e ty c l} (ih : RInv X e) : RInv X (.mk (.conv .pointerToPointer e cf fe) ty c l) := by
  intro s r s' h
  rw [rvalue, rvalueNode] at h
  obtain ⟨code, p, s₁, hem, hl, k₁⟩ := bindRP ih h
  obtain ⟨rfl, rfl⟩ := run_pure k₁
  exact ⟨code, hem, .ptrPtr hl⟩

theorem inv_ptrToInt {cf fe : Bool} {e ty c l} (ih : RInv X e) : RInv X (.mk (.conv .pointerToInt e cf fe) ty c l) := by
  intro s r s' h
  rw [rvalue, rvalueNode] at h
  obtain ⟨code, p, s₁, hem, hl, k₁⟩ := bindRP ih h
  obtain ⟨t, s₂, h₂, k₂⟩ := run_bind k₁
  obtain ⟨ht, rfl⟩ := run_styOf h₂
  cases t with
  | ptr => exact (run_fail k₂).elim
  | flt _ => exact (run_fail k₂).elim
  | int w sg =>
    obtain ⟨x, s₃, h₃, k₃⟩ := run_bind k₂
    obtain ⟨rfl, hn₃, ho₃⟩ := run_fresh h₃
    obtain ⟨u, s₄, h₄, k₄⟩ := run_bind k₃
    obtain ⟨hn₄, ho₄⟩ := run_emitI h₄
    obtain ⟨rfl, rfl⟩ := run_pure k₄
    refine ⟨_, hem.trans (Em.push (by rw [ho₄, ho₃])), ?_⟩
    rw [hn₄, hn₃]; exact .ptrToInt hl ht

theorem inv_intToPtr {cf fe : Bool} {e ty c l} (ih : RInv X e) : RInv X (.mk (.conv .intToPointer e cf fe) ty c l) := by
  intro s r s' h
  rw [rvalue, rvalueNode] at h
  obtain ⟨code, ⟨tv, v⟩, s₁, hem, hl, k₁⟩ := bindRV ih h
  cases tv with
  | ptr => simp only [Lower.asInt] at k₁; exact (run_fail_bind k₁).elim
  | flt _ => simp only [Lower.asInt] at k₁; exact (run_fail_bind k₁).elim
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
theorem inv_convBody {cf fe : Bool} {k e ty c l} (ih : RInv X e)
    (hk : k = .intPromotion ∨ k = .usualArith ∨ k = .defaultArgPromotion ∨ k = .assign ∨ k = .cast)
    {s r s'} {f : AExpr → LM (Option AExpr)}
    (hf : ∀ v, f v = (do
      let t ← styOf X.T ty
      match v.1, t with
      | .ptr, .ptr => pure (some v)
      | _, _ => some <$> convFresh t v))
    (h : (rvalue X e >>= fun r => needVal r >>= f).run s = .ok (r, s')) :
    ∃ code, Em s s' code ∧ LowR X (.mk (.conv k e cf fe) ty c l) s.next code r s'.next := by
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
    | flt _ =>
      obtain ⟨z, k₃, -⟩ := run_map k₂
      obtain ⟨_, _, _, _, _, hv, -⟩ := run_convFresh k₃
      cases hv
  | flt _ =>
    obtain ⟨z, k₃, -⟩ := run_map k₂
    obtain ⟨_, _, _, _, _, hv, -⟩ := run_convFresh k₃
    cases hv
  | int w sg =>
    cases t with
    | ptr =>
      obtain ⟨z, k₃, -⟩ := run_map k₂
      obtain ⟨_, _, _, _, _, -, ht', -⟩ := run_convFresh k₃
      cases ht'
    | flt _ =>
      obtain ⟨z, k₃, -⟩ := run_map k₂
      obtain ⟨_, _, _, _, _, -, ht', -⟩ := run_convFresh k₃
      cases ht'
    | int w' sg' =>
      obtain ⟨z, k₃, rfl⟩ := run_map k₂
      obtain ⟨_, _, _, _, _, hv, ht', rfl, hn, hem'⟩ := run_convFresh k₃
      cases hv; cases ht'
      refine ⟨_, hem.trans hem', ?_⟩
      rw [hn]; exact .convInt hk hl ht

theorem inv_conv {cf fe : Bool} {k e ty c l} (ih : RInv X e)
    (hk : k = .intPromotion ∨ k = .usualArith ∨ k = .defaultArgPromotion ∨ k = .assign ∨ k = .cast) :
    RInv X (.mk (.conv k e cf fe) ty c l) := by
  intro s r s' h
  rw [rvalue, rvalueNode.eq_15] at h
  · exact inv_convBody ih hk (fun _ => rfl) h
  all_goals (intro hx; subst hx; rcases hk with h' | h' | h' | h' | h' <;> cases h')

theorem inv_unary {op k e ty c l} (ih : RInv X e) : RInv X (.mk (.unary op k e) ty c l) := by
  intro s r s' h
  cases op <;> rw [rvalue, rvalueNode] at h <;>
  · obtain ⟨code, ⟨tv, v⟩, s₁, hem, hl, k₁⟩ := bindRV ih h
    cases tv with
    | ptr => simp only [Lower.asInt] at k₁; exact (run_fail_bind k₁).elim
    | flt _ => simp only [Lower.asInt] at k₁; exact (run_fail_bind k₁).elim
    | int w sg =>
      simp only [Lower.asInt, pure_bind] at k₁
      obtain ⟨u, s₂, h₂, k₂⟩ := run_bind k₁
      obtain ⟨hkr, rfl⟩ := run_checkKind h₂
      obtain ⟨z, k₃, rfl⟩ := run_map k₂
      obtain ⟨rfl, hn, hem'⟩ := run_setFresh k₃
      refine ⟨_, hem.trans hem', ?_⟩
      rw [hn]; exact .unary hl hkr

theorem inv_builtin {nm : String} {fe : Bool} {b e ty c l} (ih : RInv X e) : RInv X (.mk (.builtin b ⟨[e]⟩ nm fe) ty c l) := by
  intro s r s' h
  rw [rvalue, rvalueNode] at h
  obtain ⟨code, ⟨tv, v⟩, s₁, hem, hl, k₁⟩ := bindRV ih h
  cases tv with
  | ptr => simp only [Lower.asInt] at k₁; exact (run_fail_bind k₁).elim
  | flt _ => simp only [Lower.asInt] at k₁; exact (run_fail_bind k₁).elim
  | int w sg =>
    simp only [Lower.asInt, pure_bind] at k₁
    split at k₁
    next r hr =>
      obtain ⟨z, k₃, rfl⟩ := run_map k₁
      obtain ⟨rfl, hn, hem'⟩ := run_setFresh k₃
      refine ⟨_, hem.trans hem', ?_⟩
      rw [hn]; exact .builtin hl hr
    next => exact (run_fail k₁).elim

theorem inv_unreachable {nm : String} {fe : Bool} {ty c l} : RInv X (.mk (.builtin .unreachable ⟨[]⟩ nm fe) ty c l) := by
  intro s r s' h
  rw [rvalue, rvalueNode] at h
  obtain ⟨rfl, rfl⟩ := run_pure h
  exact ⟨[], Em.refl rfl, .unreachable⟩

theorem inv_trap {nm : String} {fe : Bool} {ty c l} : RInv X (.mk (.builtin .trap ⟨[]⟩ nm fe) ty c l) := by
  intro s r s' h
  rw [rvalue, rvalueNode] at h
  obtain ⟨u, s₁, h₁, k₁⟩ := run_bind h
  obtain ⟨hn₁, ho₁⟩ := run_emit h₁
  obtain ⟨rfl, rfl⟩ := run_pure k₁
  refine ⟨_, Em.push ho₁, ?_⟩
  rw [hn₁]; exact .trap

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

theorem inv_toBool {cf fe : Bool} {e ty c l} (ih : RInv X e) : RInv X (.mk (.conv .toBool e cf fe) ty c l) := by
  intro s r s' h
  rw [rvalue, rvalueNode] at h
  obtain ⟨code, v, s₁, hem, hl, k₁⟩ := bindRV ih h
  obtain ⟨cv, s₂, h₂, k₂⟩ := run_bind k₁
  obtain ⟨cc, hemc, hc⟩ := run_condOf h₂
  obtain ⟨z, k₃, rfl⟩ := run_map k₂
  obtain ⟨rfl, hn, hem'⟩ := run_setFresh k₃
  refine ⟨_, (hem.trans hemc).trans hem', ?_⟩
  rw [hn]; exact .toBool hl hc

theorem inv_arith {fe : Bool} {op k a b ty c l} (iha : RInv X a) (ihb : RInv X b) : RInv X (.mk (.arith op k a b fe) ty c l) := by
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

theorem inv_cmpPtr {fe : Bool} {op a b ty c l} (iha : RInv X a) (ihb : RInv X b) :
    RInv X (.mk (.cmp op .pointer a b fe) ty c l) := by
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

theorem inv_cmpIntBody {fe : Bool} {op k a b ty c l} (hk : k ≠ .pointer) (iha : RInv X a) (ihb : RInv X b) {s r s'}
    {f : AExpr → AExpr → LM (Option AExpr)}
    (hf : ∀ va vb, f va vb = (do
      let ⟨w, s, ea⟩ ← Lower.asInt va
      let eb ← asTy (.int w s) vb
      some <$> setFresh ⟨.cint, .cmp (cmpOf op) ea eb⟩))
    (h : (rvalue X a >>= fun r => needVal r >>= fun va => rvalue X b >>= fun r' => needVal r' >>= fun vb =>
      f va vb).run s = .ok (r, s')) :
    ∃ code, Em s s' code ∧ LowR X (.mk (.cmp op k a b fe) ty c l) s.next code r s'.next := by
  obtain ⟨ca, ⟨ta, ea⟩, s₁, hema, hla, k₁⟩ := bindRV iha h
  obtain ⟨cb, vb, s₂, hemb, hlb, k₂⟩ := bindRV ihb k₁
  rw [hf] at k₂
  cases ta with
  | ptr => simp only [Lower.asInt] at k₂; exact (run_fail_bind k₂).elim
  | flt _ => simp only [Lower.asInt] at k₂; exact (run_fail_bind k₂).elim
  | int w sg =>
    simp only [Lower.asInt, pure_bind] at k₂
    obtain ⟨eb, s₃, h₃, k₃⟩ := run_bind k₂
    obtain ⟨rfl, rfl⟩ := run_asTy h₃
    obtain ⟨z, k₄, rfl⟩ := run_map k₃
    obtain ⟨rfl, hn, hem'⟩ := run_setFresh k₄
    refine ⟨_, (hema.trans hemb).trans hem', ?_⟩
    rw [hn]; exact .cmpInt hk hla hlb

theorem inv_cmpInt {fe : Bool} {op k a b ty c l} (hk : k ≠ .pointer) (iha : RInv X a) (ihb : RInv X b) :
    RInv X (.mk (.cmp op k a b fe) ty c l) := by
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

theorem inv_compound {fe1 : Bool} {op k lv rv ct tc fc ty c l} (ihl : LInv X lv) (ihr : RInv X rv) :
    RInv X (.mk (.compoundAssign op k lv rv ct tc fc fe1) ty c l) := by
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
  have := LowR.compound (fe := fe1) (tc := tc) (fc := fc) (ty := ty) (c := c) (l := l) hll hlr htl htc hal hkr har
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

theorem inv_incDec {fe1 : Bool} {pre inc lv k ct ty c l} (ihl : LInv X lv) :
    RInv X (.mk (.incDec pre inc lv k ct fe1) ty c l) := by
  intro s r s' h
  rw [rvalue, rvalueNode] at h
  obtain ⟨cl, a, s₁, heml, hll, k₁⟩ := bindL ihl h
  obtain ⟨tl, s₃, h₃, k₃⟩ := run_bind k₁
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
  obtain ⟨⟨w₁, sg₁, ey⟩, s₁₀, h₁₀, k₁₀⟩ := run_bind k₉
  obtain ⟨hy', rfl⟩ := run_asInt h₁₀
  simp only [Sigma.mk.injEq, Sty.int.injEq] at hy'
  obtain ⟨⟨rfl, rfl⟩, hh⟩ := hy'
  cases hh
  obtain ⟨z, s₁₁, h₁₁, k₁₁⟩ := run_bind k₁₀
  obtain ⟨rfl, hn₁₁, hem₁₁⟩ := run_setFresh h₁₁
  obtain ⟨z', s₁₂, h₁₂, k₁₂⟩ := run_bind k₁₁
  obtain ⟨w₂, sg₂, e₂, w₃, sg₃, hz, ht₃, rfl, hn₁₂, hem₁₂⟩ := run_convFresh h₁₂
  cases hz; cases ht₃
  obtain ⟨u'', s₁₃, h₁₃, k₁₃⟩ := run_bind k₁₂
  obtain ⟨hn₁₃, ho₁₃⟩ := run_emitI h₁₃
  obtain ⟨rfl, rfl⟩ := run_pure k₁₃
  refine ⟨_, (((((heml.trans (Em.push (by rw [ho₇, ho₆]))).trans hem₈).trans hem₁₁).trans
    hem₁₂).trans (Em.push ho₁₃)), ?_⟩
  have := LowR.incDec (fe := fe1) (pre := pre) (inc := inc) (ty := ty) (c := c) (l := l) hll htl htc hal hkr
  simpa only [hn₁₃, hn₁₂, hn₁₁, hn₈, hn₇, hn₆, List.append_assoc, List.cons_append, List.nil_append,
    Nat.add_assoc, Nat.reduceAdd] using this

theorem inv_ptrIncDec {pre inc lv sz ty c l} (ihl : LInv X lv) :
    RInv X (.mk (.ptrIncDec pre inc lv sz) ty c l) := by
  intro s r s' h
  rw [rvalue, rvalueNode] at h
  obtain ⟨cl, a, s₁, heml, hll, k₁⟩ := bindL ihl h
  obtain ⟨al, s₃, h₃, k₃⟩ := run_bind k₁
  obtain ⟨hal, rfl⟩ := run_alignOfQ h₃
  obtain ⟨q, s₄, h₄, k₄⟩ := run_bind k₃
  obtain ⟨rfl, hn₄, ho₄⟩ := run_fresh h₄
  obtain ⟨u, s₅, h₅, k₅⟩ := run_bind k₄
  obtain ⟨hn₅, ho₅⟩ := run_emitI h₅
  obtain ⟨q', s₆, h₆, k₆⟩ := run_bind k₅
  obtain ⟨rfl, hn₆, ho₆⟩ := run_fresh h₆
  obtain ⟨u', s₇, h₇, k₇⟩ := run_bind k₆
  obtain ⟨hn₇, ho₇⟩ := run_emitI h₇
  obtain ⟨u'', s₈, h₈, k₈⟩ := run_bind k₇
  obtain ⟨hn₈, ho₈⟩ := run_emitI h₈
  obtain ⟨rfl, rfl⟩ := run_pure k₈
  refine ⟨_, (heml.trans (Em.push (by rw [ho₅, ho₄]))).trans
    ((Em.push (by rw [ho₇, ho₆])).trans (Em.push ho₈)), ?_⟩
  have := LowR.ptrIncDec (pre := pre) (inc := inc) (sz := sz) (ty := ty) (c := c) (l := l) hll hal
  have e : (if pre then (⟨s₃.next + 1⟩ : Temp .ptr) else ⟨s₃.next⟩) = if pre then ⟨s₅.next⟩ else ⟨s₃.next⟩ := by
    rw [hn₅, hn₄]
  rw [e] at this
  simpa only [hn₈, hn₇, hn₆, hn₅, hn₄, List.append_assoc, List.cons_append, List.nil_append,
    Nat.add_assoc, Nat.reduceAdd] using this

theorem rvalueArgs_eq (X : ECtx) (args : Array Ast.Expr) : rvalueArgs X args = rvalueList X args.toList := by
  cases args; rfl

theorem directOf_some {fn : Ast.Expr} {f : String} (h : directOf fn = some f) :
    ∃ ty₁ c₁ l₁ cf fe ty₂ c₂ l₂, fn = .mk (.conv .functionDecay (.mk (.var (.global f)) ty₁ c₁ l₁) cf fe) ty₂ c₂ l₂ := by
  unfold directOf at h; split at h
  · cases h; exact ⟨_, _, _, _, _, _, _, _, rfl⟩
  · cases h

theorem inv_call {fn args fty ty c l} (ihf : RInv X fn) (iha : AInv X args.toList) :
    RInv X (.mk (.call fn args fty) ty c l) := by
  intro s r s' h
  rw [rvalue] at h
  cases hd : directOf fn with
  | some f =>
    obtain ⟨ty₁, c₁, l₁, cf, fe, ty₂, c₂, l₂, rfl⟩ := directOf_some hd
    rw [rvalueNode.eq_41] at h
    obtain ⟨rf, s₀, h₀, k₀⟩ := run_bind h
    obtain ⟨ln, hln, rfl, e₀⟩ := run_symRef h₀
    obtain ⟨cal, s₁, h₁, k₁⟩ := run_bind k₀
    obtain ⟨rfl, e₁⟩ := run_pure h₁
    have hemc : Em s s₁ [] := Em.refl (by rw [e₁, e₀])
    have hlc : CalleeR X (.mk (.conv .functionDecay (.mk (.var (.global f)) ty₁ c₁ l₁) cf fe) ty₂ c₂ l₂) s.next []
        (.direct (refOf f ln)) s₁.next := by rw [e₁, e₀]; exact .direct hd hln
    obtain ⟨vs, s₂, h₂, k₂⟩ := run_bind k₁
    rw [rvalueArgs_eq] at h₂
    obtain ⟨ca, hema, hla⟩ := iha _ _ _ h₂
    obtain ⟨sig, s₃, h₃, k₃⟩ := run_bind k₂
    obtain ⟨hsig, rfl⟩ := run_sigOf h₃
    split at k₃
    · rename_i hret
      obtain ⟨u, s₄, h₄, k₄⟩ := run_bind k₃
      obtain ⟨hn₄, ho₄⟩ := run_emitI h₄
      obtain ⟨rfl, rfl⟩ := run_pure k₄
      refine ⟨_, (hemc.trans hema).trans (Em.push ho₄), ?_⟩
      rw [hn₄]; exact .callVoid hlc hla hsig hret
    · rename_i t hret
      obtain ⟨x, s₄, h₄, k₄⟩ := run_bind k₃
      obtain ⟨rfl, hn₄, ho₄⟩ := run_fresh h₄
      obtain ⟨u, s₅, h₅, k₅⟩ := run_bind k₄
      obtain ⟨hn₅, ho₅⟩ := run_emitI h₅
      obtain ⟨rfl, rfl⟩ := run_pure k₅
      refine ⟨_, (hemc.trans hema).trans (Em.push (by rw [ho₅, ho₄])), ?_⟩
      rw [hn₅, hn₄]; exact .callVal hlc hla hsig hret

  | none =>
    rw [rvalueNode.eq_42] at h
    · obtain ⟨cc, p, s₀, hemc₀, hlp, k₀⟩ := bindRP ihf h
      obtain ⟨cal, s₁, h₁, k₁⟩ := run_bind k₀
      obtain ⟨rfl, e₁⟩ := run_pure h₁
      have hemc : Em s s₁ cc := by rw [e₁]; exact hemc₀
      have hlc : CalleeR X fn s.next cc (.indirect p) s₁.next := by rw [e₁]; exact .indirect hd hlp
      obtain ⟨vs, s₂, h₂, k₂⟩ := run_bind k₁
      rw [rvalueArgs_eq] at h₂
      obtain ⟨ca, hema, hla⟩ := iha _ _ _ h₂
      obtain ⟨sig, s₃, h₃, k₃⟩ := run_bind k₂
      obtain ⟨hsig, rfl⟩ := run_sigOf h₃
      split at k₃
      · rename_i hret
        obtain ⟨u, s₄, h₄, k₄⟩ := run_bind k₃
        obtain ⟨hn₄, ho₄⟩ := run_emitI h₄
        obtain ⟨rfl, rfl⟩ := run_pure k₄
        refine ⟨_, (hemc.trans hema).trans (Em.push ho₄), ?_⟩
        rw [hn₄]; exact .callVoid hlc hla hsig hret
      · rename_i t hret
        obtain ⟨x, s₄, h₄, k₄⟩ := run_bind k₃
        obtain ⟨rfl, hn₄, ho₄⟩ := run_fresh h₄
        obtain ⟨u, s₅, h₅, k₅⟩ := run_bind k₄
        obtain ⟨hn₅, ho₅⟩ := run_emitI h₅
        obtain ⟨rfl, rfl⟩ := run_pure k₅
        refine ⟨_, (hemc.trans hema).trans (Em.push (by rw [ho₅, ho₄])), ?_⟩
        rw [hn₅, hn₄]; exact .callVal hlc hla hsig hret

    · intro f _ _ _ _ _ _ _ _ he; subst he; cases hd

theorem linv_local {x ty c l} : LInv X (.mk (.var (.local x)) ty c l) := by
  intro s a s' h
  rw [lvalue, lvalueNode] at h
  split at h
  · obtain ⟨rfl, rfl⟩ := run_pure h; exact ⟨[], Em.refl rfl, .local (by assumption)⟩
  · exact (run_fail h).elim

theorem linv_global {g ty c l} : LInv X (.mk (.var (.global g)) ty c l) := by
  intro s a s' h
  rw [lvalue, lvalueNode] at h
  obtain ⟨rf, s₁, h₁, k₁⟩ := run_bind h
  obtain ⟨ln, hln, rfl, rfl⟩ := run_symRef h₁
  obtain ⟨rfl, rfl⟩ := run_pure k₁
  exact ⟨[], Em.refl rfl, .global hln⟩

theorem linv_deref {sb : Bool} {e ty c l} (ih : RInv X e) : LInv X (.mk (.deref e sb) ty c l) := by
  intro s a s' h
  rw [lvalue, lvalueNode] at h
  obtain ⟨code, v, s₁, hem, hl, k₁⟩ := bindRV ih h
  obtain ⟨hv, rfl⟩ := run_asTy k₁
  subst hv
  exact ⟨code, hem, .deref hl⟩

theorem linv_member {e c i ty cat l} (ih : LInv X e) : LInv X (.mk (.member e c i) ty cat l) := by
  intro s a s' h
  rw [lvalue, lvalueNode] at h
  obtain ⟨base, s₁, h₁, k₁⟩ := run_bind h
  obtain ⟨code, hem, hl⟩ := ih _ _ _ h₁
  split at k₁
  · rename_i mb hmb
    obtain ⟨x, s₂, h₂, k₂⟩ := run_bind k₁
    obtain ⟨rfl, hn₂, ho₂⟩ := run_fresh h₂
    obtain ⟨u, s₃, h₃, k₃⟩ := run_bind k₂
    obtain ⟨hn₃, ho₃⟩ := run_emitI h₃
    obtain ⟨rfl, rfl⟩ := run_pure k₃
    refine ⟨_, hem.trans (Em.push (by rw [ho₃, ho₂])), ?_⟩
    rw [hn₃, hn₂]; exact .member hl hmb
  · exact (run_fail k₁).elim

theorem linv_other {n ty c l} (h₁ : ∀ x, n ≠ .var (.local x)) (h₂ : ∀ g, n ≠ .var (.global g))
    (h₃ : ∀ e sb, n ≠ .deref e sb) (h₄ : ∀ e c i, n ≠ .member e c i) : LInv X (.mk n ty c l) := by
  intro s a s' h
  rw [lvalue, lvalueNode.eq_5 X n false h₁ h₂ h₃ h₄] at h
  exact (run_fail h).elim

theorem ainv_nil : AInv X [] := by
  intro s vs s' h
  rw [rvalueList] at h
  obtain ⟨rfl, rfl⟩ := run_pure h
  exact ⟨[], Em.refl rfl, .nil⟩

theorem ainv_cons {e es} (ih : RInv X e) (ihs : AInv X es) : AInv X (e :: es) := by
  intro s vs s' h
  rw [rvalueList] at h
  obtain ⟨c₁, v, s₁, hem, hl, k₁⟩ := bindRV ih h
  obtain ⟨vs', s₂, h₂, k₂⟩ := run_bind k₁
  obtain ⟨c₂, hem₂, hl₂⟩ := ihs _ _ _ h₂
  obtain ⟨rfl, rfl⟩ := run_pure k₂
  exact ⟨_, hem.trans hem₂, .cons hl hl₂⟩

theorem inv_fail {n ty c l} (h : ∀ s, ∀ p : Option AExpr × LState, (rvalueNode X ty n).run s = .ok p → False) :
    RInv X (.mk n ty c l) := by
  intro s r s' h'
  rw [rvalue] at h'
  exact (h s _ h').elim

theorem inv_overflow {nm : String} {fe : Bool} {o a b p ty c l} (iha : AInv X [a, b, p]) :
    RInv X (.mk (.builtin (.overflow o) ⟨[a, b, p]⟩ nm fe) ty c l) := by
  intro s r s' h
  rw [rvalue, rvalueNode] at h
  rotate_left
  · intro e he; simp at he
  split at h
  · exact (run_fail h).elim
  · rename_i k pq hov
    obtain ⟨vs, s₁, h₁, k₁⟩ := run_bind h
    rw [rvalueArgs_eq] at h₁
    obtain ⟨ca, hema, hla⟩ := iha _ _ _ h₁
    obtain ⟨t, s₂, h₂, k₂⟩ := run_bind k₁
    obtain ⟨ht, rfl⟩ := run_styOf h₂
    obtain ⟨al, s₃, h₃, k₃⟩ := run_bind k₂
    obtain ⟨hal, rfl⟩ := run_alignOfQ h₃
    split at k₃
    · have k₄ := run_get_bind k₃
      dsimp only at k₄
      split at k₄
      · exact (run_fail k₄).elim
      · rename_i es hes
        have k₅ := run_modify_bind k₄
        obtain ⟨u, s₆, h₆, k₆⟩ := run_bind k₅
        obtain ⟨hn₆, hem₆⟩ := run_emitList h₆
        obtain ⟨rfl, rfl⟩ := run_pure k₆
        refine ⟨_, hema.trans ((Em.refl rfl).trans hem₆), ?_⟩
        rw [hn₆]
        exact .overflow hov hla ht hal hes
    · exact (run_fail k₃).elim

theorem inv_memcpy {nm : String} {fe : Bool} {d s k ty c l} (ihd : RInv X d) (ihs : RInv X s) :
    RInv X (.mk (.builtin .memcpy ⟨[d, s, k]⟩ nm fe) ty c l) := by
  intro st r st' h
  rw [rvalue, rvalueNode] at h
  split at h
  · exact (run_fail h).elim
  · rename_i v hv
    obtain ⟨cd, pd, s₁, hemd, hld, k₁⟩ := bindRP ihd h
    obtain ⟨cs, ps, s₂, hems, hls, k₂⟩ := bindRP ihs k₁
    obtain ⟨u, s₃, h₃, k₃⟩ := run_bind k₂
    obtain ⟨hn₃, ho₃⟩ := run_emitI h₃
    obtain ⟨rfl, rfl⟩ := run_pure k₃
    refine ⟨_, (hemd.trans hems).trans (Em.push ho₃), ?_⟩
    rw [hn₃]
    have := LowR.memcpy (X := X) (ty := ty) (c := c) (l := l) (nm := nm) (fe := fe) hv
      (.cons hld (.cons hls (.cons (.memcpyLen (n := s₂.next) hv) .nil)))
    simpa using this

/-- A builtin with two operands or more: an overflow-checking one or
`__builtin_memcpy` with three is `inv_overflow` or `inv_memcpy`, every
other fails. -/
theorem inv_many {nm : String} {fe : Bool} {b x y tail ty c l} (ihx : RInv X x) (ihy : RInv X y)
    (iha : AInv X (x :: y :: tail)) :
    RInv X (.mk (.builtin b ⟨x :: y :: tail⟩ nm fe) ty c l) := by
  cases b
  case overflow o =>
    match tail with
    | [p] => exact inv_overflow iha
    | [] => exact inv_fail (fun _ _ h => by
        rw [rvalueNode] at h <;> simp [C.ovfTarget] at h ⊢ <;> exact run_fail h)
    | _ :: _ :: _ => exact inv_fail (fun _ _ h => by
        rw [rvalueNode] at h <;> simp [C.ovfTarget] at h ⊢ <;> exact run_fail h)
  case memcpy =>
    match tail with
    | [p] => exact inv_memcpy ihx ihy
    | [] => exact inv_fail (fun _ _ h => by rw [rvalueNode] at h <;> first | exact run_fail h | simp)
    | _ :: _ :: _ => exact inv_fail (fun _ _ h => by rw [rvalueNode] at h <;> first | exact run_fail h | simp)
  all_goals exact inv_fail (fun _ _ h => by rw [rvalueNode] at h <;> first | exact run_fail h | simp)

/-! ### The induction over expressions -/

mutual
/-- **Expressions**: every successful lowering of an expression as a
value is described by `LowR`. -/
theorem rvalue_inv : ∀ e : Ast.Expr, RInv X e
  | .mk n ty c l => node_inv ty c l n

theorem node_inv : ∀ (ty : QualType) (c : ValueCat) (l : SrcPos) (n : ExprNode), RInv X (.mk n ty c l)
  | _, _, _, .intConst _ => inv_intConst
  | _, _, _, .sizeofType .. => inv_sizeofType
  | _, _, _, .alignofType .. => inv_alignofType
  | _, _, _, .conv .lvalue e _ _ => inv_load (lvalue_inv e)
  | _, _, _, .conv .arrayDecay e _ _ => inv_arrayDecay (lvalue_inv e)
  | _, _, _, .conv .functionDecay e _ _ => inv_funDecay (lvalue_inv e)
  | _, _, _, .conv .toVoid e _ _ => inv_toVoid (rvalue_inv e)
  | _, _, _, .conv .nullToPointer e _ _ => inv_nullPtr (rvalue_inv e)
  | _, _, _, .conv .pointerToPointer e _ _ => inv_ptrPtr (rvalue_inv e)
  | _, _, _, .conv .pointerToInt e _ _ => inv_ptrToInt (rvalue_inv e)
  | _, _, _, .conv .intToPointer e _ _ => inv_intToPtr (rvalue_inv e)
  | _, _, _, .conv .intPromotion e _ _ => inv_conv (rvalue_inv e) (by simp)
  | _, _, _, .conv .usualArith e _ _ => inv_conv (rvalue_inv e) (by simp)
  | _, _, _, .conv .defaultArgPromotion e _ _ => inv_conv (rvalue_inv e) (by simp)
  | _, _, _, .conv .assign e _ _ => inv_conv (rvalue_inv e) (by simp)
  | _, _, _, .conv .cast e _ _ => inv_conv (rvalue_inv e) (by simp)
  | _, _, _, .conv .toTransparentUnion _ _ _ => inv_fail (fun _ _ h => by rw [rvalueNode] at h; exact run_fail h)
  | _, _, _, .conv .toBool e _ _ => inv_toBool (rvalue_inv e)
  | _, _, _, .unary _ _ e => inv_unary (rvalue_inv e)
  | _, _, _, .logNot e => inv_logNot (rvalue_inv e)
  | _, _, _, .arith _ _ a b _ => inv_arith (rvalue_inv a) (rvalue_inv b)
  | _, _, _, .cmp _ .pointer a b _ => inv_cmpPtr (rvalue_inv a) (rvalue_inv b)
  | _, _, _, .cmp _ (.signed _) a b _ => inv_cmpInt nofun (rvalue_inv a) (rvalue_inv b)
  | _, _, _, .cmp _ (.unsigned _) a b _ => inv_cmpInt nofun (rvalue_inv a) (rvalue_inv b)
  | _, _, _, .cmp _ .float a b _ => inv_cmpInt nofun (rvalue_inv a) (rvalue_inv b)
  | _, _, _, .cmp _ .double a b _ => inv_cmpInt nofun (rvalue_inv a) (rvalue_inv b)
  | _, _, _, .cmp _ .longDouble a b _ => inv_cmpInt nofun (rvalue_inv a) (rvalue_inv b)
  | _, _, _, .cmp _ .complexFloat a b _ => inv_cmpInt nofun (rvalue_inv a) (rvalue_inv b)
  | _, _, _, .cmp _ .complexDouble a b _ => inv_cmpInt nofun (rvalue_inv a) (rvalue_inv b)
  | _, _, _, .ptrAdd p i _ _ => inv_ptrAdd (rvalue_inv p) (rvalue_inv i)
  | _, _, _, .ptrDiff a b _ => inv_ptrDiff (rvalue_inv a) (rvalue_inv b)
  | _, _, _, .logAnd a b => inv_logAnd (rvalue_inv a) (rvalue_inv b)
  | _, _, _, .logOr a b => inv_logOr (rvalue_inv a) (rvalue_inv b)
  | _, _, _, .cond cnd a b => inv_cond (rvalue_inv cnd) (rvalue_inv a) (rvalue_inv b)
  | _, _, _, .comma a b => inv_comma (rvalue_inv a) (rvalue_inv b)
  | _, _, _, .addrOf e => inv_addrOf (lvalue_inv e)
  | _, _, _, .assign lv rv => inv_assign (lvalue_inv lv) (rvalue_inv rv)
  | _, _, _, .compoundAssign _ _ lv rv _ _ _ _ => inv_compound (lvalue_inv lv) (rvalue_inv rv)
  | _, _, _, .ptrCompoundAssign lv i _ _ => inv_ptrCompound (lvalue_inv lv) (rvalue_inv i)
  | _, _, _, .incDec _ _ lv _ _ _ => inv_incDec (lvalue_inv lv)
  | _, _, _, .ptrIncDec _ _ lv _ => inv_ptrIncDec (lvalue_inv lv)
  | _, _, _, .call fn args _ => inv_call (rvalue_inv fn) (args_inv args)
  | _, _, _, .var _ => inv_fail (fun _ _ h => by rw [rvalueNode] at h; exact run_fail h)
  | _, _, _, .deref _ _ => inv_fail (fun _ _ h => by rw [rvalueNode] at h; exact run_fail h)
  | _, _, _, .floatConst _ => inv_fail (fun _ _ h => by rw [rvalueNode] at h; exact run_fail h)
  | _, _, _, .stringLit _ => inv_fail (fun _ _ h => by rw [rvalueNode] at h; exact run_fail h)
  | _, _, _, .member _ _ _ => inv_fail (fun _ _ h => by rw [rvalueNode] at h; exact run_fail h)
  | _, _, _, .bitField _ _ _ => inv_fail (fun _ _ h => by rw [rvalueNode] at h; exact run_fail h)
  | _, _, _, .builtin _ ⟨[e]⟩ _ _ => inv_builtin (rvalue_inv e)
  | _, _, _, .builtin b ⟨[]⟩ _ _ => by
    cases b with
    | unreachable => exact inv_unreachable
    | trap => exact inv_trap
    | _ => exact inv_fail (fun _ _ h => by rw [rvalueNode] at h <;> first | exact run_fail h | simp)
  | _, _, _, .builtin _ ⟨x :: y :: tail⟩ _ _ => inv_many (rvalue_inv x) (rvalue_inv y) (list_inv (x :: y :: tail))
  | _, _, _, .vaArg _ => inv_fail (fun _ _ h => by rw [rvalueNode] at h; exact run_fail h)
  | _, _, _, .compoundLit _ _ => inv_fail (fun _ _ h => by rw [rvalueNode] at h; exact run_fail h)
  | _, _, _, .stmtExpr _ _ _ => inv_fail (fun _ _ h => by rw [rvalueNode] at h; exact run_fail h)
  | _, _, _, .complexConst .. => inv_fail (fun _ _ h => by rw [rvalueNode] at h; exact run_fail h)
  | _, _, _, .vlaSizeof .. => inv_fail (fun _ _ h => by rw [rvalueNode] at h; exact run_fail h)
  | _, _, _, .vmPtrAdd .. => inv_fail (fun _ _ h => by rw [rvalueNode] at h; exact run_fail h)
  | _, _, _, .vmPtrDiff .. => inv_fail (fun _ _ h => by rw [rvalueNode] at h; exact run_fail h)
  | _, _, _, .complexPart .. => inv_fail (fun _ _ h => by rw [rvalueNode] at h; exact run_fail h)
  | _, _, _, .intPtrAddAssign .. => inv_fail (fun _ _ h => by rw [rvalueNode] at h; exact run_fail h)
  | _, _, _, .atomicLoad .. => inv_fail (fun _ _ h => by rw [rvalueNode] at h; exact run_fail h)
  | _, _, _, .atomicStore .. => inv_fail (fun _ _ h => by rw [rvalueNode] at h; exact run_fail h)
  | _, _, _, .atomicExchange .. => inv_fail (fun _ _ h => by rw [rvalueNode] at h; exact run_fail h)
  | _, _, _, .atomicRMW .. => inv_fail (fun _ _ h => by rw [rvalueNode] at h; exact run_fail h)
  | _, _, _, .atomicCompareExchange .. => inv_fail (fun _ _ h => by rw [rvalueNode] at h; exact run_fail h)
  | _, _, _, .atomicFence .. => inv_fail (fun _ _ h => by rw [rvalueNode] at h; exact run_fail h)
  | _, _, _, .atomicSignalFence .. => inv_fail (fun _ _ h => by rw [rvalueNode] at h; exact run_fail h)

/-- **Designators**: every successful lowering of a designator is
described by `LowL`. -/
theorem lvalue_inv : ∀ e : Ast.Expr, LInv X e
  | .mk (.var (.local _)) _ _ _ => linv_local
  | .mk (.var (.global _)) _ _ _ => linv_global
  | .mk (.deref e _) _ _ _ => linv_deref (rvalue_inv e)
  | .mk (.intConst _) _ _ _ => linv_other (by intro _ h; cases h) (by intro _ h; cases h) (by intro _ _ h; cases h)
    (by intro _ _ _ h; cases h)
  | .mk (.floatConst _) _ _ _ => linv_other (by intro _ h; cases h) (by intro _ h; cases h) (by intro _ _ h; cases h)
    (by intro _ _ _ h; cases h)
  | .mk (.stringLit _) _ _ _ => linv_other (by intro _ h; cases h) (by intro _ h; cases h) (by intro _ _ h; cases h)
    (by intro _ _ _ h; cases h)
  | .mk (.conv _ _ _ _) _ _ _ => linv_other (by intro _ h; cases h) (by intro _ h; cases h) (by intro _ _ h; cases h)
    (by intro _ _ _ h; cases h)
  | .mk (.unary _ _ _) _ _ _ => linv_other (by intro _ h; cases h) (by intro _ h; cases h) (by intro _ _ h; cases h)
    (by intro _ _ _ h; cases h)
  | .mk (.logNot _) _ _ _ => linv_other (by intro _ h; cases h) (by intro _ h; cases h) (by intro _ _ h; cases h)
    (by intro _ _ _ h; cases h)
  | .mk (.arith _ _ _ _ _) _ _ _ => linv_other (by intro _ h; cases h) (by intro _ h; cases h) (by intro _ _ h; cases h)
    (by intro _ _ _ h; cases h)
  | .mk (.cmp _ _ _ _ _) _ _ _ => linv_other (by intro _ h; cases h) (by intro _ h; cases h) (by intro _ _ h; cases h)
    (by intro _ _ _ h; cases h)
  | .mk (.ptrAdd _ _ _ _) _ _ _ => linv_other (by intro _ h; cases h) (by intro _ h; cases h) (by intro _ _ h; cases h)
    (by intro _ _ _ h; cases h)
  | .mk (.ptrDiff _ _ _) _ _ _ => linv_other (by intro _ h; cases h) (by intro _ h; cases h) (by intro _ _ h; cases h)
    (by intro _ _ _ h; cases h)
  | .mk (.logAnd _ _) _ _ _ => linv_other (by intro _ h; cases h) (by intro _ h; cases h) (by intro _ _ h; cases h)
    (by intro _ _ _ h; cases h)
  | .mk (.logOr _ _) _ _ _ => linv_other (by intro _ h; cases h) (by intro _ h; cases h) (by intro _ _ h; cases h)
    (by intro _ _ _ h; cases h)
  | .mk (.cond _ _ _) _ _ _ => linv_other (by intro _ h; cases h) (by intro _ h; cases h) (by intro _ _ h; cases h)
    (by intro _ _ _ h; cases h)
  | .mk (.comma _ _) _ _ _ => linv_other (by intro _ h; cases h) (by intro _ h; cases h) (by intro _ _ h; cases h)
    (by intro _ _ _ h; cases h)
  | .mk (.addrOf _) _ _ _ => linv_other (by intro _ h; cases h) (by intro _ h; cases h) (by intro _ _ h; cases h)
    (by intro _ _ _ h; cases h)
  | .mk (.member e _ _) _ _ _ => linv_member (lvalue_inv e)
  | .mk (.bitField _ _ _) _ _ _ => linv_other (by intro _ h; cases h) (by intro _ h; cases h) (by intro _ _ h; cases h)
    (by intro _ _ _ h; cases h)
  | .mk (.assign _ _) _ _ _ => linv_other (by intro _ h; cases h) (by intro _ h; cases h) (by intro _ _ h; cases h)
    (by intro _ _ _ h; cases h)
  | .mk (.compoundAssign _ _ _ _ _ _ _ _) _ _ _ => linv_other (by intro _ h; cases h) (by intro _ h; cases h) (by intro _ _ h; cases h)
    (by intro _ _ _ h; cases h)
  | .mk (.ptrCompoundAssign _ _ _ _) _ _ _ => linv_other (by intro _ h; cases h) (by intro _ h; cases h) (by intro _ _ h; cases h)
    (by intro _ _ _ h; cases h)
  | .mk (.incDec _ _ _ _ _ _) _ _ _ => linv_other (by intro _ h; cases h) (by intro _ h; cases h) (by intro _ _ h; cases h)
    (by intro _ _ _ h; cases h)
  | .mk (.ptrIncDec _ _ _ _) _ _ _ => linv_other (by intro _ h; cases h) (by intro _ h; cases h) (by intro _ _ h; cases h)
    (by intro _ _ _ h; cases h)
  | .mk (.call _ _ _) _ _ _ => linv_other (by intro _ h; cases h) (by intro _ h; cases h) (by intro _ _ h; cases h)
    (by intro _ _ _ h; cases h)
  | .mk (.builtin _ _ _ _) _ _ _ => linv_other (by intro _ h; cases h) (by intro _ h; cases h) (by intro _ _ h; cases h)
    (by intro _ _ _ h; cases h)
  | .mk (.vaArg _) _ _ _ => linv_other (by intro _ h; cases h) (by intro _ h; cases h) (by intro _ _ h; cases h)
    (by intro _ _ _ h; cases h)
  | .mk (.compoundLit _ _) _ _ _ => linv_other (by intro _ h; cases h) (by intro _ h; cases h) (by intro _ _ h; cases h)
    (by intro _ _ _ h; cases h)
  | .mk (.stmtExpr _ _ _) _ _ _ => linv_other (by intro _ h; cases h) (by intro _ h; cases h) (by intro _ _ h; cases h)
    (by intro _ _ _ h; cases h)
  | .mk (.complexConst ..) _ _ _ => linv_other (by intro _ h; cases h) (by intro _ h; cases h) (by intro _ _ h; cases h)
    (by intro _ _ _ h; cases h)
  | .mk (.vlaSizeof ..) _ _ _ => linv_other (by intro _ h; cases h) (by intro _ h; cases h) (by intro _ _ h; cases h)
    (by intro _ _ _ h; cases h)
  | .mk (.vmPtrAdd ..) _ _ _ => linv_other (by intro _ h; cases h) (by intro _ h; cases h) (by intro _ _ h; cases h)
    (by intro _ _ _ h; cases h)
  | .mk (.vmPtrDiff ..) _ _ _ => linv_other (by intro _ h; cases h) (by intro _ h; cases h) (by intro _ _ h; cases h)
    (by intro _ _ _ h; cases h)
  | .mk (.complexPart ..) _ _ _ => linv_other (by intro _ h; cases h) (by intro _ h; cases h) (by intro _ _ h; cases h)
    (by intro _ _ _ h; cases h)
  | .mk (.intPtrAddAssign ..) _ _ _ => linv_other (by intro _ h; cases h) (by intro _ h; cases h) (by intro _ _ h; cases h)
    (by intro _ _ _ h; cases h)
  | .mk (.atomicLoad ..) _ _ _ => linv_other (by intro _ h; cases h) (by intro _ h; cases h) (by intro _ _ h; cases h)
    (by intro _ _ _ h; cases h)
  | .mk (.atomicStore ..) _ _ _ => linv_other (by intro _ h; cases h) (by intro _ h; cases h) (by intro _ _ h; cases h)
    (by intro _ _ _ h; cases h)
  | .mk (.atomicExchange ..) _ _ _ => linv_other (by intro _ h; cases h) (by intro _ h; cases h) (by intro _ _ h; cases h)
    (by intro _ _ _ h; cases h)
  | .mk (.atomicRMW ..) _ _ _ => linv_other (by intro _ h; cases h) (by intro _ h; cases h) (by intro _ _ h; cases h)
    (by intro _ _ _ h; cases h)
  | .mk (.atomicCompareExchange ..) _ _ _ => linv_other (by intro _ h; cases h) (by intro _ h; cases h) (by intro _ _ h; cases h)
    (by intro _ _ _ h; cases h)
  | .mk (.atomicFence ..) _ _ _ => linv_other (by intro _ h; cases h) (by intro _ h; cases h) (by intro _ _ h; cases h)
    (by intro _ _ _ h; cases h)
  | .mk (.atomicSignalFence ..) _ _ _ => linv_other (by intro _ h; cases h) (by intro _ h; cases h) (by intro _ _ h; cases h)
    (by intro _ _ _ h; cases h)
  | .mk (.sizeofType ..) _ _ _ => linv_other (by intro _ h; cases h) (by intro _ h; cases h) (by intro _ _ h; cases h)
    (by intro _ _ _ h; cases h)
  | .mk (.alignofType ..) _ _ _ => linv_other (by intro _ h; cases h) (by intro _ h; cases h) (by intro _ _ h; cases h)
    (by intro _ _ _ h; cases h)

theorem args_inv : ∀ args : Array Ast.Expr, AInv X args.toList
  | ⟨es⟩ => list_inv es

/-- **Arguments**: every successful lowering of an argument list is
described by `LowArgs`. -/
theorem list_inv : ∀ es : List Ast.Expr, AInv X es
  | [] => ainv_nil
  | e :: es => ainv_cons (rvalue_inv e) (list_inv es)
end

end VerifiedCC.Proof.Lower
