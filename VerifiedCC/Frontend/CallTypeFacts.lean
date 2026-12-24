/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.Frontend.Slice

/-!
# Facts about `Slice.callType`

The type a call passes its arguments as (the varargs calls slice): its
result is the call's type's; its parameters are the call type's named
parameters followed, for a variadic type or one without a prototype, by
the trailing arguments' types (all the arguments' types, promoted by the
frontend, without a prototype); and it is always prototyped and not
variadic, so it is the call's type exactly when that is prototyped and
not variadic. Also the type a definition is
entered at (`Slice.defType`), and what a direct call's callee satisfies
(`Slice.CallDefOK`).
-/

namespace VerifiedCC.Frontend

section
open LeanCFrontend LeanCFrontend.Ast

/-! ### The type a call passes its arguments as (`Slice.callType`) -/

@[simp] theorem Slice.callType_ret (fty : FunType) (args : Array Expr) :
    (Slice.callType fty args).ret = fty.ret := by
  unfold Slice.callType; split <;> rfl

@[simp] theorem Slice.callType_prototyped (fty : FunType) (args : Array Expr) :
    (Slice.callType fty args).prototyped = true := by
  unfold Slice.callType; split
  · rfl
  · rename_i h; simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false] at h; exact h.2

@[simp] theorem Slice.callType_variadic' (fty : FunType) (args : Array Expr) :
    (Slice.callType fty args).variadic = false := by
  unfold Slice.callType; split
  · rfl
  · rename_i h; simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false] at h; simpa using h.1

theorem Slice.callType_of_not_variadic {fty : FunType} (h : fty.variadic = false) (hp : fty.prototyped = true)
    (args : Array Expr) : Slice.callType fty args = fty := by
  simp [Slice.callType, h, hp]

/-- A call through a type without a prototype that lists no parameters
(fn-ptr F3e, `Slice.unprotoIndirectOk`) passes its arguments at their
own types. -/
theorem Slice.callType_params_unproto {fty : FunType} (hp : fty.prototyped = false) (hn : fty.params = [])
    (args : Array Expr) : (Slice.callType fty args).params = args.toList.map (·.ty) := by
  simp only [Slice.callType, hp, hn, Bool.not_false, Bool.or_true, ↓reduceIte, List.length_nil, List.drop_zero,
    List.nil_append]
  rfl

/-- An argument `Slice.unprotoPtrArg` takes is a pointer to an object
type or to `void`. -/
theorem Slice.unprotoPtrArg_ptr {q : QualType} (h : Slice.unprotoPtrArg q = true) :
    ∃ t q' w, q.ty = .pointer (.mk t q' w) ∧ ∀ f, t ≠ .function f := by
  obtain ⟨c, qs, w⟩ := q
  cases c with
  | pointer p =>
    obtain ⟨t, q', w'⟩ := p
    cases t <;> simp_all [Slice.unprotoPtrArg, QualType.ty, Slice.CType.enumHeld]
  | _ => simp [Slice.unprotoPtrArg, QualType.ty, Slice.CType.enumHeld] at h

/-- What `Slice.unprotoIndirectOk` gives: not variadic, no listed
parameters, at most `Slice.maxCallArgs` arguments, each a pointer to an
object type or to `void`. -/
theorem Slice.unprotoIndirectOk_facts {fty : FunType} {args : Array Expr}
    (h : Slice.unprotoIndirectOk fty args = true) :
    fty.variadic = false ∧ fty.params = [] ∧ args.size ≤ Slice.maxCallArgs ∧
      ∀ a ∈ args.toList, ∃ t q w, a.ty.ty = .pointer (.mk t q w) ∧ ∀ f, t ≠ .function f := by
  simp only [Slice.unprotoIndirectOk, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_iff,
    decide_eq_true_eq, Array.all_eq_true_iff_forall_mem] at h
  obtain ⟨⟨⟨hv, hn⟩, hs⟩, ha⟩ := h
  exact ⟨hv, hn, hs, fun a hma => Slice.unprotoPtrArg_ptr (ha a (Array.mem_toList_iff.1 hma))⟩

/-- The arguments `Slice.unprotoIndirectOk` takes hold no enumerated type
(`Slice.CType.enumHeld`, `Slice.unprotoPtrArg`). -/
theorem Slice.unprotoIndirectOk_noEnum {fty : FunType} {args : Array Expr}
    (h : Slice.unprotoIndirectOk fty args = true) : ∀ a ∈ args.toList, Slice.CType.enumHeld a.ty.ty = false := by
  simp only [Slice.unprotoIndirectOk, Bool.and_eq_true, Array.all_eq_true_iff_forall_mem] at h
  intro a ha
  have := h.2 a (Array.mem_toList_iff.1 ha)
  simp only [Slice.unprotoPtrArg, Bool.and_eq_true, Bool.not_eq_true'] at this
  exact this.1

/-! ### The type a definition is entered at (`Slice.defType`) -/

@[simp] theorem Slice.defType_variadic (f : FunctionDecl) (b : FunctionBody) :
    (Slice.defType f b).variadic = f.type.variadic := by
  unfold Slice.defType; split <;> rfl

@[simp] theorem Slice.defType_ret (f : FunctionDecl) (b : FunctionBody) :
    (Slice.defType f b).ret = f.type.ret := by
  unfold Slice.defType; split <;> rfl

@[simp] theorem Slice.defType_prototyped (f : FunctionDecl) (b : FunctionBody) :
    (Slice.defType f b).prototyped = true := by
  unfold Slice.defType; split
  · assumption
  · rfl

theorem Slice.defType_of_prototyped {f : FunctionDecl} (h : f.type.prototyped = true) (b : FunctionBody) :
    Slice.defType f b = f.type := by
  simp [Slice.defType, h]

/-- A type that is not variadic is its own named-parameter type. -/
theorem Slice.namedType_of_not_variadic {f : FunType} (h : f.variadic = false) : Slice.namedType f = f := by
  obtain ⟨r, ps, v, p⟩ := f
  simp only [FunType.variadic] at h
  subst h; rfl

/-- The named-parameter type is not variadic. -/
@[simp] theorem Slice.namedType_variadic (f : FunType) : (Slice.namedType f).variadic = false := rfl

/-- The named-parameter type keeps the parameters, the result and the prototype. -/
@[simp] theorem Slice.namedType_params (f : FunType) : (Slice.namedType f).params = f.params := rfl
@[simp] theorem Slice.namedType_ret (f : FunType) : (Slice.namedType f).ret = f.ret := rfl
@[simp] theorem Slice.namedType_prototyped (f : FunType) : (Slice.namedType f).prototyped = f.prototyped := rfl

/-! ### A direct call's callee (`Slice.unprotoCallOk`) -/

/-- A direct call of a declaration `d` without a prototype (no definition
in the unit), through a type without one and with no parameter list,
passing no argument (`Slice.unprotoCallOk`'s third case). -/
def Slice.NoArgCall (d : FunctionDecl) (fty : FunType) (args : Array Expr) : Prop :=
  d.body = none ∧ d.type.prototyped = false ∧ fty.prototyped = false ∧ fty.params = [] ∧ args = #[]

/-- What a direct call of `d` through the type `fty` with the arguments
`args` satisfies (`Slice.unprotoCallOk`): both `d`'s type and `fty` are
prototyped, or `d` is a definition the call's type (`callType`) is
compatible with, at the type it is entered at (`defType`), or `d` is a
declaration (no body) without a prototype, called through a type `fty`
without one and with no parameter list, passing no argument
(`Slice.unprotoCallOk`'s declaration case). The proposition says nothing
of `d`'s own parameter list or result: `Slice.checkFunction` checks the
declaration separately (`Slice.unprotoDeclOk`). -/
def Slice.CallDefOK (d : FunctionDecl) (fty : FunType) (args : Array Expr) : Prop :=
  (d.type.prototyped = true ∧ fty.prototyped = true) ∨
    (∃ b, d.body = some b ∧ C.funCompat (Slice.defType d b) (Slice.callType fty args) = true) ∨
    Slice.NoArgCall d fty args

/-- The type a call with no argument through a type without a prototype
and with no parameter list passes its arguments as: `T (void)`. -/
theorem Slice.callType_noArg {fty : FunType} {args : Array Expr} (hp : fty.prototyped = false) (hn : fty.params = [])
    (ha : args = #[]) : Slice.callType fty args = .mk fty.ret [] false true := by
  subst ha
  obtain ⟨r, ps, v, p⟩ := fty
  simp only [FunType.prototyped, FunType.params] at hp hn
  subst hp hn
  simp [Slice.callType, FunType.ret, FunType.params, FunType.prototyped, FunType.variadic]

theorem Slice.callDefOK_of {fs : Array FunctionDecl} {fty : FunType} {args : Array Expr} {f : String}
    {ty₁ : QualType} {c₁ : ValueCat} {l₁ : SrcPos} {cf fe : Bool} {rp} {ty₂ : QualType} {c₂ : ValueCat}
    {l₂ : SrcPos} {d : FunctionDecl}
    (h : Slice.unprotoCallOk fs (.mk (.conv .functionDecay (.mk (.var (.global f)) ty₁ c₁ l₁) cf fe rp) ty₂ c₂ l₂)
      fty args = true)
    (hd : fs.toList.find? (·.symbol == f) = some d) : Slice.CallDefOK d fty args := by
  simp only [Slice.unprotoCallOk, hd, Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with h | ⟨⟨⟨hp, hdp⟩, -⟩, h⟩
  · exact .inl h
  · right
    split at h
    · exact .inl ⟨_, ‹_›, h⟩
    · right
      simp only [Bool.and_eq_true, Bool.not_eq_true', Array.isEmpty_iff] at h
      simp only [Bool.not_eq_true'] at hdp
      rw [h.1] at hp
      simp only [List.isEmpty_iff] at hp
      exact ⟨‹_›, hdp, h.1, hp.resolve_left (by decide), h.2⟩

/-- A direct call of `d` that is not through a prototype of a function
declared with one: its type is compatible with `d`'s (`C.funCompat`), and
without a prototype has no parameters. -/
theorem Slice.unprotoCall_compat {fs : Array FunctionDecl} {fty : FunType} {args : Array Expr} {f : String}
    {ty₁ : QualType} {c₁ : ValueCat} {l₁ : SrcPos} {cf fe : Bool} {rp} {ty₂ : QualType} {c₂ : ValueCat}
    {l₂ : SrcPos} {d : FunctionDecl}
    (h : Slice.unprotoCallOk fs (.mk (.conv .functionDecay (.mk (.var (.global f)) ty₁ c₁ l₁) cf fe rp) ty₂ c₂ l₂)
      fty args = true)
    (hd : fs.toList.find? (·.symbol == f) = some d) (hn : ¬ (d.type.prototyped = true ∧ fty.prototyped = true)) :
    (fty.prototyped = true ∨ fty.params = []) ∧ C.funCompat d.type fty = true := by
  simp only [Slice.unprotoCallOk, hd, Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with h | ⟨⟨⟨hp, -⟩, hc⟩, -⟩
  · exact absurd h hn
  · refine ⟨?_, hc⟩
    simpa [Bool.or_eq_true, List.isEmpty_iff] using hp
end


end VerifiedCC.Frontend
