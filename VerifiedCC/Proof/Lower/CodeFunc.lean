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

/-- What `funcMem` produced: the function's own slots and parameters,
`resTemp` as the temp entry parameter (`Lc.Func.resParam`), the
signature of `entryType`, no variadic record, and the body lowered from
temporary 1. -/
theorem funcMem_inv {T : Target} {P : Program} {fl : Bool} {f : FunctionDecl} {b : FunctionBody} {fn : Lc.Func}
    (h : Lower.funcMem T P.view f b fl = .ok fn) :
    ∃ slots params sig bd, ((funcVars b).zipIdx.mapM fun (v, i) => do
        let size ← Lower.liftOpt s!"the object '{v.name}' has a type of no size" (C.objSize T P.composites P.enums v.type.ty)
        pure ({ id := i, size, align := C.localAlign T P.composites P.enums v, regLike := C.regLikeIn b v,
                   type := v.type } : SlotDecl)) = .ok slots ∧
      (b.params.toList.zipIdx.mapM fun (p, i) => do
        let t ← Lower.liftOpt s!"the parameter '{p.var.name}' has a type outside the lowering's"
          (Lower.styOf? P.view.enums T p.var.type.ty fl)
        pure (i, t)) = .ok params ∧
      Lower.sigOf? P.view.enums T (Lower.entryType T P.view f b) fl = some sig ∧ f.type.variadic = false ∧
      fn.name = Lower.refOf f.symbol f.linkage ∧ fn.sig = sig ∧ fn.slots = slots ∧
      fn.tables = { target := T, comps := P.composites, enums := P.enums } ∧
      fn.params = params ∧ fn.resParam = some ⟨.ptr, Lower.resTemp⟩ ∧ fn.va = none ∧ fn.dyns = [] ∧
      fn.body = Lower.setPaths bd bd ∧
      Lower.runFrom 1 (Lower.stmt (funcCtx T P b) b.body fl) = .ok bd := by
  unfold Lower.funcMem at h
  obtain ⟨slots, hs, h⟩ := bind_ok h
  obtain ⟨params, hp, h⟩ := bind_ok h
  obtain ⟨sig, hsig, h⟩ := bind_ok h
  split at h
  · cases h
  rename_i hv
  obtain ⟨bd, hbd, h⟩ := bind_ok h
  cases h
  exact ⟨slots, params, sig, bd, hs, hp, liftOpt_ok hsig, by simpa using hv, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, hbd⟩

/-- **Functions**: what `func` produced for a definition whose result is
not returned in memory (`funcScalar`; `funcMem_inv` for the others). -/
theorem func_inv {T : Target} {P : Program} {f : FunctionDecl} {body : FunctionBody} {fn : Lc.Func} {fl : Bool}
    (h : func T P.view f body fl = .ok fn) (hm : C.retInMem T P.composites P.enums f.type.ret.ty = false) :
    fn.name = refOf f.symbol f.linkage ∧ sigOf? P.enums T (Frontend.Slice.defType f body) fl = some fn.sig ∧
      (funcVars body).zipIdx.mapM (fun (v, i) => do
        let size ← liftOpt s!"the object '{v.name}' has a type of no size" (C.objSize T P.composites P.enums v.type.ty)
        pure ({ id := i, size, align := C.localAlign T P.composites P.enums v, regLike := C.regLikeIn body v, type := v.type } : SlotDecl)) = .ok fn.slots ∧
      body.params.toList.zipIdx.mapM (fun (p, i) => do
        let t ← liftOpt s!"the parameter '{p.var.name}' has a type outside the lowering's" (styOf? P.view.enums T p.var.type.ty fl)
        pure (i, t)) = .ok fn.params ∧
      ∃ n, LowSAt fl (funcCtx T P body) body.body 0 fn.body n := by
  rw [func_eq_scalar hm] at h; unfold funcScalar at h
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

/-- **The body of a lowering by `funcMem`**: the source body lowered
from temporary 1, described by `LowSAt`. -/
theorem funcMem_body {T : Target} {P : Program} {f : FunctionDecl} {body : FunctionBody} {fn : Lc.Func} {fl : Bool}
    (h : func T P.view f body fl = .ok fn) (hm : C.retInMem T P.composites P.enums f.type.ret.ty = true) :
    ∃ n, LowSAt fl (funcCtx T P body) body.body 1 fn.body n := by
  rw [func_eq_mem hm] at h
  obtain ⟨-, -, -, bd, -, -, -, -, -, -, -, -, -, -, -, -, hb, hr⟩ := funcMem_inv h
  rw [hb]
  unfold runFrom at hr
  cases hr' : (stmt (funcCtx T P body) body.body fl).run { next := 1 } with
  | error e => rw [hr'] at hr; cases hr
  | ok p =>
    rw [hr'] at hr; cases hr
    exact ⟨_, lowS_setPaths _ (stmt_inv _ _ _ _ _ hr').1⟩

/-- **The lowered body's jump targets**, of either lowering: those of
the source body's lowering (from temporary 0 by `funcScalar`, from 1 by
`funcMem`). -/
theorem func_body_seek {T : Target} {P : Program} {f : FunctionDecl} {body : FunctionBody} {fn : Lc.Func} {fl : Bool}
    (h : func T P.view f body fl = .ok fn) :
    ∃ n₀ S n, LowSAt fl (funcCtx T P body) body.body n₀ S n ∧ ∀ J, Lc.seek J fn.body = Lc.seek J S := by
  cases hm : C.retInMem T P.composites P.enums f.type.ret.ty
  · obtain ⟨-, -, -, -, n, hS⟩ := func_inv h hm
    exact ⟨0, fn.body, n, hS, fun _ => rfl⟩
  · obtain ⟨n, hS⟩ := funcMem_body h hm
    exact ⟨1, fn.body, n, hS, fun _ => rfl⟩

/-- A lowered function's slots: the declarations of the function's own
objects, in order. -/
theorem func_slots {T : Target} {P : Program} {f : FunctionDecl} {body : FunctionBody} {fn : Lc.Func} {fl : Bool}
    (h : func T P.view f body fl = .ok fn) :
    (funcVars body).zipIdx.mapM (fun (v, i) => do
        let size ← liftOpt s!"the object '{v.name}' has a type of no size" (C.objSize T P.composites P.enums v.type.ty)
        pure ({ id := i, size, align := C.localAlign T P.composites P.enums v, regLike := C.regLikeIn body v, type := v.type } : SlotDecl)) = .ok fn.slots := by
  cases hm : C.retInMem T P.composites P.enums f.type.ret.ty
  · exact (func_inv h hm).2.2.1
  · rw [func_eq_mem hm] at h
    obtain ⟨slots, -, -, -, hs, -, -, -, -, -, hsl, -⟩ := funcMem_inv h
    rw [hsl]; exact hs

/-- A lowered function's variadic record is `Lower.vaOf`'s. -/
theorem func_va {T : Target} {P : Program} {f : FunctionDecl} {body : FunctionBody} {fn : Lc.Func} {fl : Bool}
    (h : func T P.view f body fl = .ok fn) : vaOf f body = .ok fn.va := by
  cases hm : C.retInMem T P.composites P.enums f.type.ret.ty
  · rw [func_eq_scalar hm] at h; unfold funcScalar at h
    obtain ⟨slots, -, h⟩ := bind_ok h
    obtain ⟨params, -, h⟩ := bind_ok h
    obtain ⟨sig, -, h⟩ := bind_ok h
    obtain ⟨va, hva, h⟩ := bind_ok h
    obtain ⟨b, -, h⟩ := bind_ok h
    cases h; exact hva
  · rw [func_eq_mem hm] at h
    obtain ⟨-, -, -, -, -, -, -, hv, -, -, -, -, -, -, hva, -⟩ := funcMem_inv h
    rw [hva]; unfold vaOf; simp [hv]; rfl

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
  cases hm : C.retInMem T P.composites P.enums f.type.ret.ty
  · rw [func_eq_scalar hm] at h; unfold funcScalar at h
    obtain ⟨slots, -, h⟩ := bind_ok h
    obtain ⟨params, -, h⟩ := bind_ok h
    obtain ⟨sig, -, h⟩ := bind_ok h
    obtain ⟨_, -, h⟩ := bind_ok h
    obtain ⟨b, -, h⟩ := bind_ok h
    cases h; rfl
  · rw [func_eq_mem hm] at h
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hd, -⟩ := funcMem_inv h
    exact hd

/-- A function lowered by `funcScalar` has no temp entry parameter. -/
theorem func_resParam {T : Target} {P : Program} {f : FunctionDecl} {body : FunctionBody} {fn : Lc.Func} {fl : Bool}
    (h : func T P.view f body fl = .ok fn) (hm : C.retInMem T P.composites P.enums f.type.ret.ty = false) :
    fn.resParam = none := by
  rw [func_eq_scalar hm] at h; unfold funcScalar at h
  obtain ⟨slots, -, h⟩ := bind_ok h
  obtain ⟨params, -, h⟩ := bind_ok h
  obtain ⟨sig, -, h⟩ := bind_ok h
  obtain ⟨_, -, h⟩ := bind_ok h
  obtain ⟨b, -, h⟩ := bind_ok h
  cases h; rfl

/-- A function lowered by `funcMem` receives the result object's address
in `resTemp`, its temp entry parameter. -/
theorem funcMem_resParam {T : Target} {P : Program} {f : FunctionDecl} {body : FunctionBody} {fn : Lc.Func} {fl : Bool}
    (h : func T P.view f body fl = .ok fn) (hm : C.retInMem T P.composites P.enums f.type.ret.ty = true) :
    fn.resParam = some ⟨.ptr, resTemp⟩ := by
  rw [func_eq_mem hm] at h
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hr, -⟩ := funcMem_inv h
  exact hr

/-- A lowered function's slot parameters: the source parameters', in
order, by either lowering. -/
theorem func_params {T : Target} {P : Program} {f : FunctionDecl} {body : FunctionBody} {fn : Lc.Func} {fl : Bool}
    (h : func T P.view f body fl = .ok fn) :
    body.params.toList.zipIdx.mapM (fun (p, i) => do
        let t ← liftOpt s!"the parameter '{p.var.name}' has a type outside the lowering's" (styOf? P.enums T p.var.type.ty fl)
        pure (i, t)) = .ok fn.params := by
  cases hm : C.retInMem T P.composites P.enums f.type.ret.ty
  · exact (func_inv h hm).2.2.2.1
  · rw [func_eq_mem hm] at h
    obtain ⟨-, params, -, -, -, hp, -, -, -, -, -, -, hps, -⟩ := funcMem_inv h
    rw [hps]; exact hp

/-- A lowered function's object tables are its unit's. -/
theorem func_tables {T : Target} {P : Program} {f : FunctionDecl} {body : FunctionBody} {fn : Lc.Func} {fl : Bool}
    (h : func T P.view f body fl = .ok fn) : fn.tables = { target := T, comps := P.composites, enums := P.enums } := by
  cases hm : C.retInMem T P.composites P.enums f.type.ret.ty
  · rw [func_eq_scalar hm] at h; unfold funcScalar at h
    obtain ⟨slots, hs, h⟩ := bind_ok h
    obtain ⟨params, hp, h⟩ := bind_ok h
    obtain ⟨sig, hsig, h⟩ := bind_ok h
    obtain ⟨_, -, h⟩ := bind_ok h
    obtain ⟨b, hb, h⟩ := bind_ok h
    cases h
    rfl
  · rw [func_eq_mem hm] at h
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, ht, -⟩ := funcMem_inv h
    exact ht

end VerifiedCC.Proof.Lower
