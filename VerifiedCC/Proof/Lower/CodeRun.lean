/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.Code

/-!
# Inverting runs of the lowering's primitives

What a successful run of each primitive of the lowering monad (`fresh`,
`emit`, `sub`, the type lookups, `condOf`, `setFresh`, ...) did to the
state, for the inversion theorems of `CodeInv.lean`.

Owner: lane A (`Lower.correct`).
-/

namespace VerifiedCC.Proof.Lower

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.IR VerifiedCC.Compile VerifiedCC.Compile.Lower

variable {α β : Type}

/-- From `s` to `s'` the lowering emitted `code`. -/
def Em (s s' : LState) (code : List St) : Prop := s'.out.toList = s.out.toList ++ code

theorem Em.refl {s s' : LState} (h : s'.out = s.out) : Em s s' [] := by simp [Em, h]

theorem Em.trans {s₁ s₂ s₃ : LState} {c₁ c₂} (h₁ : Em s₁ s₂ c₁) (h₂ : Em s₂ s₃ c₂) : Em s₁ s₃ (c₁ ++ c₂) := by
  simp only [Em] at *; rw [h₂, h₁, List.append_assoc]

theorem Em.push {s s' : LState} {st} (h : s'.out = s.out.push st) : Em s s' [st] := by simp [Em, h]

theorem Em.eq {s s' : LState} {c c'} (h : Em s s' c) (e : c = c') : Em s s' c' := e ▸ h

theorem ok_inj {ε γ : Type} {a b : γ} (h : (Except.ok a : Except ε γ) = .ok b) : a = b := by cases h; rfl

theorem run_bind {x : LM α} {f : α → LM β} {s b s''} (h : (x >>= f).run s = .ok (b, s'')) :
    ∃ a s', x.run s = .ok (a, s') ∧ (f a).run s' = .ok (b, s'') := by
  rw [StateT.run_bind] at h
  cases hx : x.run s with
  | error e => rw [hx] at h; cases h
  | ok p => rw [hx] at h; exact ⟨p.1, p.2, rfl, h⟩

theorem run_map {x : LM α} {f : α → β} {s b s'} (h : (f <$> x).run s = .ok (b, s')) :
    ∃ a, x.run s = .ok (a, s') ∧ b = f a := by
  rw [StateT.run_map] at h
  cases hx : x.run s with
  | error e => rw [hx] at h; cases h
  | ok p => rw [hx] at h; cases h; exact ⟨p.1, rfl, rfl⟩

theorem run_pure {a b : α} {s s'} (h : (pure a : LM α).run s = .ok (b, s')) : b = a ∧ s' = s := by
  cases h; exact ⟨rfl, rfl⟩

theorem run_fail {msg : String} {s} {p : α × LState} (h : (fail msg : LM α).run s = .ok p) : False := by
  cases h

theorem run_fail_bind {msg : String} {f : α → LM β} {s} {p : β × LState} (h : (fail msg >>= f).run s = .ok p) :
    False := by
  obtain ⟨_, _, h, -⟩ := run_bind h; exact run_fail h

theorem run_fail_map {msg : String} {f : α → β} {s} {p : β × LState} (h : (f <$> fail msg).run s = .ok p) :
    False := by
  obtain ⟨_, h, -⟩ := run_map h; exact run_fail h

theorem run_fresh {t : Sty} {s x s'} (h : (fresh t).run s = .ok (x, s')) :
    x = ⟨s.next⟩ ∧ s'.next = s.next + 1 ∧ s'.out = s.out := by
  cases h; exact ⟨rfl, rfl, rfl⟩

theorem run_emit {st : St} {s u s'} (h : (emit st).run s = .ok (u, s')) :
    s'.next = s.next ∧ s'.out = s.out.push st := by
  cases h; exact ⟨rfl, rfl⟩

theorem run_emitI {i : Instr} {s u s'} (h : (emitI i).run s = .ok (u, s')) :
    s'.next = s.next ∧ s'.out = s.out.push (.instr i) := run_emit h

/-- A read through an lvalue of type `q` emits `ldInstr` at `q`'s
volatility, a volatile one only in `volOk`. -/
theorem run_loadI {t : Sty} {x : Temp t} {a : Expr .ptr} {al : Nat} {k : LoadKind} {q : QualType}
    {rmw : Bool} {s u s'}
    (h : (loadI x a al k q rmw).run s = .ok (u, s')) :
    s'.next = s.next ∧ s'.out = s.out.push (.instr (ldInstr x a al k q.quals.volatile)) ∧
      (q.quals.volatile = true → volOk t k = true) := by
  unfold loadI at h; split at h
  · cases h
  · rename_i hc
    split at h
    · cases h
    obtain ⟨h₁, h₂⟩ := run_emitI h
    refine ⟨h₁, h₂, fun hv => ?_⟩
    simpa [hv] using hc

/-- A store through an lvalue of type `q` emits `stInstr` at `q`'s
volatility, a volatile one only in `volOk`. -/
theorem run_storeI {T : Target} {es : Array LeanCFrontend.Ast.EnumInfo} {t : Sty} {a : Expr .ptr} {v : Expr t} {al : Nat} {q : QualType} {s u s'}
    (h : (storeI T es a v al q).run s = .ok (u, s')) :
    s'.next = s.next ∧ s'.out = s.out.push (.instr (stInstr a v al q.quals.volatile)) ∧
      (q.quals.volatile = true → volOk t (readKind T es q) = true) := by
  unfold storeI at h; split at h
  · cases h
  · rename_i hc
    obtain ⟨h₁, h₂⟩ := run_emitI h
    refine ⟨h₁, h₂, fun hv => ?_⟩
    simpa [hv] using hc

/-- An initialisation of a subobject of type `q` emits `initInstr` at
`q`'s volatility, a volatile one only in `volOk`. -/
theorem run_initI {T : Target} {es : Array EnumInfo} {t : Sty} {a : Expr .ptr} {v : Expr t} {al : Nat} {q : QualType} {s u s'}
    (h : (initI T es a v al q).run s = .ok (u, s')) :
    s'.next = s.next ∧ s'.out = s.out.push (.instr (initInstr a v al q.quals.volatile)) ∧
      (q.quals.volatile = true → volOk t (readKind T es q) = true) := by
  unfold initI at h; split at h
  · cases h
  · rename_i hc
    obtain ⟨h₁, h₂⟩ := run_emitI h
    refine ⟨h₁, h₂, fun hv => ?_⟩
    simpa [hv] using hc

theorem run_emitList : ∀ {sts : List St} {s u s'}, (emitList sts).run s = .ok (u, s') →
    s'.next = s.next ∧ Em s s' sts
  | [], s, u, s', h => by
    obtain ⟨-, rfl⟩ := run_pure (show (pure () : LM Unit).run s = .ok (u, s') from h)
    exact ⟨rfl, Em.refl rfl⟩
  | st :: sts, s, u, s', h => by
    obtain ⟨u₁, s₁, h₁, k₁⟩ := run_bind (show (emit st >>= fun _ => emitList sts).run s = .ok (u, s') from h)
    obtain ⟨hn₁, ho₁⟩ := run_emit h₁
    obtain ⟨hn, hem⟩ := run_emitList k₁
    exact ⟨hn.trans hn₁, (Em.push ho₁).trans hem⟩

theorem run_get_bind {f : LState → LM β} {s b s'} (h : (get >>= f).run s = .ok (b, s')) :
    (f s).run s = .ok (b, s') := by
  simpa [StateT.run_bind, StateT.run_get] using h

theorem run_modify_bind {g : LState → LState} {f : PUnit → LM β} {s b s'}
    (h : (modify g >>= f).run s = .ok (b, s')) : (f ⟨⟩).run (g s) = .ok (b, s') := by
  simpa [StateT.run_bind, StateT.run_modify] using h

theorem run_sub {x : LM α} {s st a s'} (h : (sub x).run s = .ok ((st, a), s')) :
    ∃ s₁, x.run { s with out := #[] } = .ok (a, s₁) ∧ st = seqList s₁.out.toList ∧ s'.next = s₁.next ∧
      s'.out = s.out := by
  simp only [sub, StateT.run_bind, StateT.run_get, StateT.run_modify, StateT.run_pure] at h
  cases hx : x.run { s with out := #[] } with
  | error e => simp [hx] at h; cases h
  | ok p => simp [hx] at h; cases h; exact ⟨p.2, rfl, rfl, rfl, rfl⟩

theorem run_styOf {es : Array LeanCFrontend.Ast.EnumInfo} {T : Target} {q : QualType} {fl : Bool} {s t s'} (h : (styOf es T q fl).run s = .ok (t, s')) :
    styOf? es T q.ty fl = some t ∧ s' = s := by
  unfold styOf at h; split at h
  · cases h; exact ⟨by assumption, rfl⟩
  · cases h

theorem run_alignOfQ {T : Target} {es : Array LeanCFrontend.Ast.EnumInfo} {q : QualType} {s al s'} (h : (alignOfQ T es q).run s = .ok (al, s')) :
    C.alignOf T es q.ty = some al ∧ s' = s := by
  unfold alignOfQ at h; split at h
  · cases h; exact ⟨by assumption, rfl⟩
  · cases h

theorem run_sigOf {es : Array LeanCFrontend.Ast.EnumInfo} {T : Target} {f : FunType} {fl : Bool} {s sig s'} (h : (sigOf es T f fl).run s = .ok (sig, s')) :
    sigOf? es T f fl = some sig ∧ s' = s := by
  unfold sigOf at h; split at h
  · cases h; exact ⟨by assumption, rfl⟩
  · cases h

theorem run_asTy {t : Sty} {e : AExpr} {s x s'} (h : (asTy t e).run s = .ok (x, s')) :
    e = ⟨t, x⟩ ∧ s' = s := by
  obtain ⟨t', e'⟩ := e
  unfold asTy at h; split at h
  · rename_i ht; simp only at ht; subst ht; cases h; exact ⟨rfl, rfl⟩
  · cases h

theorem run_asInt {e : AExpr} {s a s'} (h : (Lower.asInt e).run s = .ok (a, s')) :
    e = ⟨.int a.1 a.2.1, a.2.2⟩ ∧ s' = s := by
  unfold Lower.asInt at h; split at h
  · cases h; exact ⟨rfl, rfl⟩
  · cases h

/-- The initialisation of a hidden bound object (`boundInit`): its slot,
`size_t`'s alignment, and the one `init`. -/
theorem run_boundInit {slotOf : String → Option SlotId} {T : Target} {es : Array EnumInfo} {x : String}
    {w : Bits} {sg : Bool} {e : Expr (.int w sg)} {s u s'} (h : (boundInit slotOf T es x e).run s = .ok (u, s')) :
    ∃ sl al, slotOf x = some sl ∧ C.alignOf T es (.int T.sizeT) = some al ∧ s'.next = s.next ∧
      s'.out = s.out.push (.instr (.init (.slot sl) (.conv e : Expr .size) al)) := by
  unfold boundInit at h; split at h
  · exact (run_fail h).elim
  · rename_i sl hsl
    split at h
    · rename_i al hal
      obtain ⟨h₁, h₂⟩ := run_emitI h
      exact ⟨sl, al, hsl, hal, h₁, h₂⟩
    · exact (run_fail h).elim

theorem run_needVal {r : Option AExpr} {s v s'} (h : (needVal r).run s = .ok (v, s')) : r = some v ∧ s' = s := by
  unfold needVal at h; split at h
  · cases h; exact ⟨rfl, rfl⟩
  · cases h

theorem run_checkKind {T : Target} {k t s u s'} (h : (checkKind T k t).run s = .ok (u, s')) :
    KindR k t ∧ s' = s := by
  unfold checkKind at h
  split at h
  · split at h
    · rename_i hw; subst hw; cases h; exact ⟨.signed, rfl⟩
    · cases h
  · split at h
    · rename_i hw; subst hw; cases h; exact ⟨.unsigned, rfl⟩
    · cases h
  · cases h

theorem run_symRef {X : ECtx} {g s r s'} (h : (symRef X g).run s = .ok (r, s')) :
    ∃ ln, X.P.linkage g = some ln ∧ r = refOf g ln ∧ s' = s := by
  unfold symRef at h; split at h
  · cases h; exact ⟨_, by assumption, rfl, rfl⟩
  · cases h

theorem run_condOf {v : AExpr} {fl : Bool} {s a s'} (h : (condOf v fl).run s = .ok (a, s')) :
    ∃ code, Em s s' code ∧ CondRAt fl v s.next code a s'.next := by
  cases fl <;> unfold condOf at h <;> dsimp only at h <;> split at h
  · cases h; exact ⟨[], Em.refl rfl, .int⟩
  · obtain ⟨x, s₁, h₁, h⟩ := run_bind h
    obtain ⟨rfl, hn₁, ho₁⟩ := run_fresh h₁
    obtain ⟨u, s₂, h₂, h⟩ := run_bind h
    obtain ⟨hn₂, ho₂⟩ := run_emitI h₂
    obtain ⟨rfl, rfl⟩ := run_pure h
    refine ⟨_, Em.push (by rw [ho₂, ho₁]), ?_⟩
    rw [hn₂, hn₁]; exact .ptr
  · exact (run_fail h).elim
  · cases h; exact ⟨[], Em.refl rfl, .int⟩
  · obtain ⟨x, s₁, h₁, h⟩ := run_bind h
    obtain ⟨rfl, hn₁, ho₁⟩ := run_fresh h₁
    obtain ⟨u, s₂, h₂, h⟩ := run_bind h
    obtain ⟨hn₂, ho₂⟩ := run_emitI h₂
    obtain ⟨rfl, rfl⟩ := run_pure h
    refine ⟨_, Em.push (by rw [ho₂, ho₁]), ?_⟩
    rw [hn₂, hn₁]; exact .ptr
  · cases h; exact ⟨[], Em.refl rfl, .flt⟩

theorem run_truthInto {x : Temp .cint} {v : AExpr} {fl : Bool} {s u s'} (h : (truthInto x v fl).run s = .ok (u, s')) :
    ∃ st, Em s s' [st] ∧ TruthRAt x fl v st ∧ s'.next = s.next := by
  cases fl <;> unfold truthInto at h <;> dsimp only at h <;> split at h
  · obtain ⟨hn, ho⟩ := run_emitI h; exact ⟨_, Em.push ho, .int, hn⟩
  · obtain ⟨hn, ho⟩ := run_emitI h; exact ⟨_, Em.push ho, .ptr, hn⟩
  · exact (run_fail h).elim
  · obtain ⟨hn, ho⟩ := run_emitI h; exact ⟨_, Em.push ho, .int, hn⟩
  · obtain ⟨hn, ho⟩ := run_emitI h; exact ⟨_, Em.push ho, .ptr, hn⟩
  · obtain ⟨hn, ho⟩ := run_emitI h; exact ⟨_, Em.push ho, .flt, hn⟩

theorem run_setFresh {e : AExpr} {s a s'} (h : (setFresh e).run s = .ok (a, s')) :
    a = ⟨e.1, .temp ⟨s.next⟩⟩ ∧ s'.next = s.next + 1 ∧ Em s s' [.instr (.set (⟨s.next⟩ : Temp e.1) e.2)] := by
  unfold setFresh at h
  obtain ⟨x, s₁, h₁, h⟩ := run_bind h
  obtain ⟨rfl, hn₁, ho₁⟩ := run_fresh h₁
  obtain ⟨u, s₂, h₂, h⟩ := run_bind h
  obtain ⟨hn₂, ho₂⟩ := run_emitI h₂
  obtain ⟨rfl, rfl⟩ := run_pure h
  exact ⟨rfl, by rw [hn₂, hn₁], Em.push (by rw [ho₂, ho₁])⟩

theorem run_convFresh {t : Sty} {v : AExpr} {s a s'} (h : (convFresh t v).run s = .ok (a, s')) :
    ∃ (w : Bits) (sg : Bool) (e : Expr (.int w sg)) (w' : Bits) (sg' : Bool), v = ⟨.int w sg, e⟩ ∧ t = .int w' sg' ∧
      a = ⟨.int w' sg', .temp ⟨s.next⟩⟩ ∧ s'.next = s.next + 1 ∧
      Em s s' [.instr (.set (⟨s.next⟩ : Temp (.int w' sg')) (.conv e))] := by
  obtain ⟨tv, e⟩ := v
  cases tv with
  | ptr => simp only [convFresh, Lower.asInt] at h; exact (run_fail_bind h).elim
  | flt _ => simp only [convFresh, Lower.asInt] at h; exact (run_fail_bind h).elim
  | int w sg =>
  simp only [convFresh, Lower.asInt, pure_bind] at h
  cases t with
  | int w' sg' =>
    obtain ⟨rfl, hn, hem⟩ := run_setFresh h
    exact ⟨_, _, _, _, _, rfl, rfl, rfl, hn, hem⟩
  | ptr => exact (run_fail h).elim
  | flt _ => exact (run_fail h).elim

theorem run_arithExpr {op : ArithOp} {a b : AExpr} {s r s'} (h : (arithExpr op a b).run s = .ok (r, s')) :
    ArithR op a b r ∧ s' = s := by
  obtain ⟨ta, ea⟩ := a
  cases ta with
  | ptr => simp only [arithExpr, Lower.asInt] at h; exact (run_fail_bind h).elim
  | flt _ => simp only [arithExpr, Lower.asInt] at h; exact (run_fail_bind h).elim
  | int w sg =>
  simp only [arithExpr, Lower.asInt, pure_bind] at h
  cases hs : shiftOf op with
  | some sh =>
    simp only [hs] at h
    obtain ⟨tb, eb⟩ := b
    cases tb with
    | ptr => simp only at h; exact (run_fail_bind h).elim
    | flt _ => simp only at h; exact (run_fail_bind h).elim
    | int w' sg' =>
    simp only [pure_bind] at h
    obtain ⟨rfl, rfl⟩ := run_pure h
    exact ⟨.shift hs, rfl⟩
  | none =>
    simp only [hs] at h
    cases ho : binOf op with
    | some o =>
      simp only [ho] at h
      obtain ⟨eb, s₂, h₂, h⟩ := run_bind h
      have h3 := run_pure h
      have h4 := run_asTy h₂
      exact ⟨h3.1 ▸ h4.1 ▸ .bin hs ho, h3.2.trans h4.2⟩
    | none => simp only [ho] at h; exact (run_fail h).elim

theorem run_ptrAddFresh {p : Expr .ptr} {k : AExpr} {scale : Nat} {sb : Bool} {s x s'}
    (h : (ptrAddFresh p k scale sb).run s = .ok (x, s')) :
    ∃ code, Em s s' code ∧ PtrAddR p scale k sb s.next code x s'.next := by
  obtain ⟨tk, ek⟩ := k
  cases tk with
  | ptr => simp only [ptrAddFresh, Lower.asInt] at h; exact (run_fail_bind h).elim
  | flt _ => simp only [ptrAddFresh, Lower.asInt] at h; exact (run_fail_bind h).elim
  | int w sg =>
  simp only [ptrAddFresh, Lower.asInt, pure_bind] at h
  obtain ⟨o, s₂, h₂, h⟩ := run_bind h
  obtain ⟨rfl, hn₂, ho₂⟩ := run_fresh h₂
  obtain ⟨u, s₃, h₃, h⟩ := run_bind h
  obtain ⟨hn₃, ho₃⟩ := run_emitI h₃
  obtain ⟨o', s₄, h₄, h⟩ := run_bind h
  obtain ⟨y, s₅, h₅, h⟩ := run_bind h
  obtain ⟨u', s₆, h₆, h⟩ := run_bind h
  obtain ⟨rfl, rfl⟩ := run_pure h
  obtain ⟨hn₆, ho₆⟩ := run_emitI h₆
  cases sb with
  | false =>
    obtain ⟨rfl, rfl⟩ := run_pure h₄
    obtain ⟨rfl, hn₅, ho₅⟩ := run_fresh h₅
    refine ⟨_, (Em.push (s := s) (by rw [ho₃, ho₂])).trans
      ((Em.refl ho₅).trans (Em.push ho₆)), ?_⟩
    simp only [List.nil_append, List.singleton_append]
    rw [hn₆, hn₅, hn₃, hn₂]; exact .add
  | true =>
    unfold negIf at h₄
    obtain ⟨o'', s₇, h₇, h₄⟩ := run_bind h₄
    obtain ⟨rfl, hn₇, ho₇⟩ := run_fresh h₇
    obtain ⟨u'', s₈, h₈, h₄⟩ := run_bind h₄
    obtain ⟨hn₈, ho₈⟩ := run_emitI h₈
    obtain ⟨rfl, rfl⟩ := run_pure h₄
    obtain ⟨rfl, hn₅, ho₅⟩ := run_fresh h₅
    refine ⟨_, (Em.push (s := s) (by rw [ho₃, ho₂])).trans
      ((Em.push (by rw [ho₈, ho₇])).trans ((Em.refl ho₅).trans (Em.push ho₆))), ?_⟩
    simp only [List.nil_append, List.singleton_append]
    rw [hn₆, hn₅, hn₈, hn₇, hn₃, hn₂]; exact .sub

/-! ### The floats slice's primitives -/

theorem run_checkFltKind {T : Target} {k : ArithKind} {f : C.FFmt} {s u s'}
    (h : (checkFltKind T k f).run s = .ok (u, s')) : C.arithFltOf T k = some f ∧ s' = s := by
  unfold checkFltKind at h; split at h
  · cases h; exact ⟨by assumption, rfl⟩
  · cases h

theorem run_fltConvFresh {t : Sty} {v : AExpr} {s a s'} (h : (fltConvFresh t v).run s = .ok (a, s')) :
    ∃ st, FltConvR v t s.next st ∧ a = ⟨t, .temp ⟨s.next⟩⟩ ∧ s'.next = s.next + 1 ∧ Em s s' [st] := by
  obtain ⟨tv, x⟩ := v
  cases tv with
  | ptr => cases t <;> exact (run_fail h).elim
  | int w sg =>
    cases t with
    | flt f =>
      obtain ⟨rfl, hn, hem⟩ := run_setFresh h
      exact ⟨_, .itof, rfl, hn, hem⟩
    | _ => exact (run_fail h).elim
  | flt f =>
    cases t with
    | ptr => exact (run_fail h).elim
    | int w sg =>
      obtain ⟨rfl, hn, hem⟩ := run_setFresh h
      exact ⟨_, .ftoi, rfl, hn, hem⟩
    | flt f' =>
      simp only [fltConvFresh] at h
      obtain ⟨y, s₁, h₁, h⟩ := run_bind h
      obtain ⟨rfl, hn₁, ho₁⟩ := run_fresh h₁
      obtain ⟨u, s₂, h₂, h⟩ := run_bind h
      obtain ⟨hn₂, ho₂⟩ := run_emitI h₂
      obtain ⟨rfl, rfl⟩ := run_pure h
      exact ⟨_, .fconv, rfl, by rw [hn₂, hn₁], Em.push (by rw [ho₂, ho₁])⟩

/-! ### The bit-field accesses (docs/design/BITFIELDS.md, BF-4a) -/

theorem ArithR.int_res {op : ArithOp} {w s} {e : Expr (.int w s)} {b r} (h : ArithR op ⟨.int w s, e⟩ b r) :
    ∃ er : Expr (.int w s), r = ⟨.int w s, er⟩ := by
  cases h <;> exact ⟨_, rfl⟩


theorem run_bfLoadI {a : Expr .ptr} {bf sz w sg} {s r s'} (h : (bfLoadI a bf sz w sg).run s = .ok (r, s')) :
    r = ⟨.int w sg, .temp ⟨s.next⟩⟩ ∧ s'.next = s.next + 1 ∧
      Em s s' [.instr (.bfload (⟨s.next⟩ : Temp (.int w sg)) a bf sz)] := by
  unfold bfLoadI at h
  obtain ⟨x, s₁, h₁, h⟩ := run_bind h
  obtain ⟨rfl, hn₁, ho₁⟩ := run_fresh h₁
  obtain ⟨u, s₂, h₂, h⟩ := run_bind h
  obtain ⟨hn₂, ho₂⟩ := run_emitI h₂
  obtain ⟨rfl, rfl⟩ := run_pure h
  exact ⟨rfl, by rw [hn₂, hn₁], Em.push (by rw [ho₂, ho₁])⟩

theorem run_bfStoreI {w sg} {a : Expr .ptr} {v : Expr (.int w sg)} {bf sz} {s r s'}
    (h : (bfStoreI a v bf sz).run s = .ok (r, s')) :
    r = ⟨.int w sg, .temp ⟨s.next⟩⟩ ∧ s'.next = s.next + 1 ∧
      Em s s' [.instr (.bfstore a v bf sz false), .instr (.bfload (⟨s.next⟩ : Temp (.int w sg)) a bf sz)] := by
  unfold bfStoreI at h
  obtain ⟨u, s₁, h₁, h⟩ := run_bind h
  obtain ⟨hn₁, ho₁⟩ := run_emitI h₁
  obtain ⟨rfl, hn, hem⟩ := run_bfLoadI h
  rw [hn₁] at hn hem ⊢
  exact ⟨rfl, hn, (Em.push ho₁).trans hem⟩

theorem run_bfCompoundI {T a bf sz w sg op k tc vr} {s r s'}
    (h : (bfCompoundI T a bf sz w sg op k tc vr).run s = .ok (r, s')) :
    ∃ wc sc er, tc = .int wc sc ∧ KindR k (.int wc sc) ∧ ArithR op ⟨.int wc sc, .temp ⟨s.next + 1⟩⟩ vr ⟨.int wc sc, er⟩ ∧
      r = ⟨.int w sg, .temp ⟨s.next + 4⟩⟩ ∧ s'.next = s.next + 5 ∧
      Em s s' [.instr (.bfload (⟨s.next⟩ : Temp (.int w sg)) a bf sz),
          .instr (.set (⟨s.next + 1⟩ : Temp (.int wc sc)) (.conv (.temp (⟨s.next⟩ : Temp (.int w sg))))),
          .instr (.set (⟨s.next + 2⟩ : Temp (.int wc sc)) er),
          .instr (.set (⟨s.next + 3⟩ : Temp (.int w sg)) (.conv (.temp (⟨s.next + 2⟩ : Temp (.int wc sc))))),
          .instr (.bfstore a (.temp (⟨s.next + 3⟩ : Temp (.int w sg))) bf sz false),
          .instr (.bfload (⟨s.next + 4⟩ : Temp (.int w sg)) a bf sz)] := by
  unfold bfCompoundI at h
  split at h
  · rename_i wc sc
    obtain ⟨x, s₁, h₁, k1⟩ := run_bind h
    obtain ⟨rfl, hn₁, hem₁⟩ := run_bfLoadI h₁
    obtain ⟨y, s₂, h₂, k2⟩ := run_bind k1
    obtain ⟨w₁, sg₁, e₁, w₂, sg₂, hx, ht, rfl, hn₂, hem₂⟩ := run_convFresh h₂
    cases hx; cases ht
    obtain ⟨u, s₃, h₃, k3⟩ := run_bind k2
    obtain ⟨hk, rfl⟩ := run_checkKind h₃
    obtain ⟨ar, s₄, h₄, k4⟩ := run_bind k3
    obtain ⟨har, rfl⟩ := run_arithExpr h₄
    obtain ⟨er, rfl⟩ := har.int_res
    obtain ⟨z, s₅, h₅, k5⟩ := run_bind k4
    obtain ⟨rfl, hn₅, hem₅⟩ := run_setFresh h₅
    obtain ⟨z', s₆, h₆, k6⟩ := run_bind k5
    obtain ⟨w₃, sg₃, e₃, w₄, sg₄, hz, ht₄, rfl, hn₆, hem₆⟩ := run_convFresh h₆
    cases hz; cases ht₄
    obtain ⟨v, s₇, h₇, k7⟩ := run_bind k6
    obtain ⟨hv, rfl⟩ := run_asTy h₇
    cases hv
    obtain ⟨rfl, hn₈, hem₈⟩ := run_bfStoreI k7
    rw [hn₁] at har
    refine ⟨_, _, _, rfl, hk, har, by simp only [hn₆, hn₅, hn₂, hn₁], by simp only [hn₈, hn₆, hn₅, hn₂, hn₁], ?_⟩
    refine Em.eq ((((hem₁.trans hem₂).trans hem₅).trans hem₆).trans hem₈) ?_
    simp only [hn₁, hn₂, hn₅, hn₆, List.cons_append, List.nil_append, Nat.add_assoc, Nat.reduceAdd]
  · exact (run_fail h).elim

theorem run_bfIncDecI {T a bf sz w sg pre inc k tc} {s r s'}
    (h : (bfIncDecI T a bf sz w sg pre inc k tc).run s = .ok (r, s')) :
    ∃ wc sc, tc = .int wc sc ∧ KindR k (.int wc sc) ∧
      r = (if pre then ⟨.int w sg, .temp ⟨s.next + 4⟩⟩ else ⟨.int w sg, .temp ⟨s.next⟩⟩) ∧ s'.next = s.next + 5 ∧
      Em s s' [.instr (.bfload (⟨s.next⟩ : Temp (.int w sg)) a bf sz),
          .instr (.set (⟨s.next + 1⟩ : Temp (.int wc sc)) (.conv (.temp (⟨s.next⟩ : Temp (.int w sg))))),
          .instr (.set (⟨s.next + 2⟩ : Temp (.int wc sc))
            (.bin (if inc then .add else .sub) (.temp ⟨s.next + 1⟩) (constOf wc sc 1))),
          .instr (.set (⟨s.next + 3⟩ : Temp (.int w sg)) (.conv (.temp (⟨s.next + 2⟩ : Temp (.int wc sc))))),
          .instr (.bfstore a (.temp (⟨s.next + 3⟩ : Temp (.int w sg))) bf sz false),
          .instr (.bfload (⟨s.next + 4⟩ : Temp (.int w sg)) a bf sz)] := by
  unfold bfIncDecI at h
  split at h
  · rename_i wc sc
    obtain ⟨x, s₁, h₁, k1⟩ := run_bind h
    obtain ⟨rfl, hn₁, hem₁⟩ := run_bfLoadI h₁
    obtain ⟨y, s₂, h₂, k2⟩ := run_bind k1
    obtain ⟨w₁, sg₁, e₁, w₂, sg₂, hx, ht, rfl, hn₂, hem₂⟩ := run_convFresh h₂
    cases hx; cases ht
    obtain ⟨u, s₃, h₃, k3⟩ := run_bind k2
    obtain ⟨hk, rfl⟩ := run_checkKind h₃
    obtain ⟨ai, s₄, h₄, k4⟩ := run_bind k3
    obtain ⟨hai, rfl⟩ := run_asInt h₄
    obtain ⟨w₅, sg₅, e₅⟩ := ai
    simp only at hai
    obtain ⟨⟨⟩, ⟨⟩⟩ : w₅ = wc ∧ sg₅ = sc := by cases hai; exact ⟨rfl, rfl⟩
    cases hai
    obtain ⟨z, s₅, h₅, k5⟩ := run_bind k4
    obtain ⟨rfl, hn₅, hem₅⟩ := run_setFresh h₅
    obtain ⟨z', s₆, h₆, k6⟩ := run_bind k5
    obtain ⟨w₃, sg₃, e₃, w₄, sg₄, hz, ht₄, rfl, hn₆, hem₆⟩ := run_convFresh h₆
    cases hz; cases ht₄
    obtain ⟨v, s₇, h₇, k7⟩ := run_bind k6
    obtain ⟨hv, rfl⟩ := run_asTy h₇
    cases hv
    obtain ⟨nv, s₈, h₈, k8⟩ := run_bind k7
    obtain ⟨rfl, hn₈, hem₈⟩ := run_bfStoreI h₈
    obtain ⟨rfl, rfl⟩ := run_pure k8
    refine ⟨_, _, rfl, hk, by simp only [hn₆, hn₅, hn₂, hn₁], by simp only [hn₈, hn₆, hn₅, hn₂, hn₁], ?_⟩
    refine Em.eq ((((hem₁.trans hem₂).trans hem₅).trans hem₆).trans hem₈) ?_
    simp only [hn₁, hn₂, hn₅, hn₆, List.cons_append, List.nil_append, Nat.add_assoc, Nat.reduceAdd]
  · exact (run_fail h).elim

end VerifiedCC.Proof.Lower
