/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.CodeStmt
import VerifiedCC.Proof.Lower.SwitchSeek
import VerifiedCC.Proof.Lower.Syms

/-!
# The lowering of a function definition, inverted

`func_inv`: the lowered function's body is the lowering of the
definition's body (`LowS`, from temporary 0) in the function's context
`funcCtx`, its signature that of the function type, and its slots and
parameters those of the definition's parameters and locals, in order.

Owner: lane A (`Lower.correct`).
-/

namespace VerifiedCC.Proof.Lower

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.IR VerifiedCC.Compile VerifiedCC.Compile.Lower

/-- The objects of a function: its parameters, then its locals. -/
def funcVars (body : FunctionBody) : List LocalVar := body.params.toList.map (·.var) ++ body.locals.toList

/-- The context `func` lowers a function's body in. -/
def funcCtx (T : Target) (P : Program) (body : FunctionBody) : SCtx :=
  { E := { T, P := P.view, slotOf := fun x => (funcVars body).findIdx? (·.name == x),
           lab := fun x => (labs body.body).idxOf? (some x) }, vars := funcVars body }

theorem liftOpt_ok {α : Type} {msg : String} {o : Option α} {a : α} (h : liftOpt msg o = .ok a) : o = some a := by
  cases o <;> cases h; rfl

/-- **Functions**: what `func` produced. -/
theorem func_inv {T : Target} {P : Program} {f : FunctionDecl} {body : FunctionBody} {fn : Lc.Func} {fl : Bool}
    (h : func T P.view f body fl = .ok fn) :
    fn.name = refOf f.symbol f.linkage ∧ sigOf? T (Frontend.Slice.defType f body) fl = some fn.sig ∧
      (funcVars body).zipIdx.mapM (fun (v, i) => do
        let size ← liftOpt s!"the object '{v.name}' has a type of no size" (C.objSize T P.composites v.type.ty)
        pure ({ id := i, size, align := C.localAlign T P.composites v, regLike := C.regLikeIn body v, type := v.type } : SlotDecl)) = .ok fn.slots ∧
      body.params.toList.zipIdx.mapM (fun (p, i) => do
        let t ← liftOpt s!"the parameter '{p.var.name}' has a type outside the lowering's" (styOf? T p.var.type.ty fl)
        pure (i, t)) = .ok fn.params ∧
      ∃ n, LowSAt fl (funcCtx T P body) body.body 0 fn.body n := by
  rw [func_eq_scalar] at h; unfold funcScalar at h
  obtain ⟨slots, hs, h⟩ := bind_ok h
  obtain ⟨params, hp, h⟩ := bind_ok h
  obtain ⟨sig, hsig, h⟩ := bind_ok h
  obtain ⟨_, -, h⟩ := bind_ok h
  obtain ⟨b, hb, h⟩ := bind_ok h
  cases h
  have hsig' := liftOpt_ok hsig
  refine ⟨rfl, hsig', hs, hp, ?_⟩
  unfold run at hb
  cases hr : (stmt (funcCtx T P body) body.body fl).run {} with
  | error e => rw [funcCtx] at hr; simp only [funcVars] at hr; rw [hr] at hb; cases hb
  | ok p =>
    have hr' := hr
    rw [funcCtx] at hr; simp only [funcVars] at hr; rw [hr] at hb; cases hb
    exact ⟨_, lowS_setPaths _ (stmt_inv _ _ _ _ _ hr').1⟩

/-- A lowered function's variadic record is `Lower.vaOf`'s. -/
theorem func_va {T : Target} {P : Program} {f : FunctionDecl} {body : FunctionBody} {fn : Lc.Func} {fl : Bool}
    (h : func T P.view f body fl = .ok fn) : vaOf f body = .ok fn.va := by
  rw [func_eq_scalar] at h; unfold funcScalar at h
  obtain ⟨slots, -, h⟩ := bind_ok h
  obtain ⟨params, -, h⟩ := bind_ok h
  obtain ⟨sig, -, h⟩ := bind_ok h
  obtain ⟨va, hva, h⟩ := bind_ok h
  obtain ⟨b, -, h⟩ := bind_ok h
  cases h; exact hva

/-- A definition's lowering records no variadic entry exactly when it
is not variadic (`Lower.vaOf`). -/
theorem vaOf_none_iff {f : FunctionDecl} {body : FunctionBody} : vaOf f body = .ok none ↔ f.type.variadic = false := by
  unfold vaOf
  cases hv : f.type.variadic
  · simp; rfl
  · simp only [↓reduceIte, reduceCtorEq, iff_false]
    split <;> simp [pure, Except.pure]

/-- A lowered function records no variadic entry exactly when its
definition is not variadic. -/
theorem func_va_none {T : Target} {P : Program} {f : FunctionDecl} {body : FunctionBody} {fn : Lc.Func} {fl : Bool}
    (h : func T P.view f body fl = .ok fn) : fn.va = none ↔ f.type.variadic = false := by
  rw [← vaOf_none_iff, func_va h]
  constructor
  · intro h'; rw [h']
  · intro h'; injection h'

/-- A lowered function has no dynamic slot (milestone 9: the lowering
makes no dynamic form yet). -/
theorem func_dyns {T : Target} {P : Program} {f : FunctionDecl} {body : FunctionBody} {fn : Lc.Func} {fl : Bool}
    (h : func T P.view f body fl = .ok fn) : fn.dyns = [] := by
  rw [func_eq_scalar] at h; unfold funcScalar at h
  obtain ⟨slots, -, h⟩ := bind_ok h
  obtain ⟨params, -, h⟩ := bind_ok h
  obtain ⟨sig, -, h⟩ := bind_ok h
  obtain ⟨_, -, h⟩ := bind_ok h
  obtain ⟨b, -, h⟩ := bind_ok h
  cases h; rfl

/-- A lowered function has no temp entry parameter (Quake Q5 PR R0: the
lowering does not use one yet). -/
theorem func_resParam {T : Target} {P : Program} {f : FunctionDecl} {body : FunctionBody} {fn : Lc.Func} {fl : Bool}
    (h : func T P.view f body fl = .ok fn) : fn.resParam = none := by
  rw [func_eq_scalar] at h; unfold funcScalar at h
  obtain ⟨slots, -, h⟩ := bind_ok h
  obtain ⟨params, -, h⟩ := bind_ok h
  obtain ⟨sig, -, h⟩ := bind_ok h
  obtain ⟨_, -, h⟩ := bind_ok h
  obtain ⟨b, -, h⟩ := bind_ok h
  cases h; rfl

/-- A lowered function's object tables are its unit's. -/
theorem func_tables {T : Target} {P : Program} {f : FunctionDecl} {body : FunctionBody} {fn : Lc.Func} {fl : Bool}
    (h : func T P.view f body fl = .ok fn) : fn.tables = { target := T, comps := P.composites, enums := P.enums } := by
  rw [func_eq_scalar] at h; unfold funcScalar at h
  obtain ⟨slots, hs, h⟩ := bind_ok h
  obtain ⟨params, hp, h⟩ := bind_ok h
  obtain ⟨sig, hsig, h⟩ := bind_ok h
  obtain ⟨_, -, h⟩ := bind_ok h
  obtain ⟨b, hb, h⟩ := bind_ok h
  cases h
  rfl

end VerifiedCC.Proof.Lower
