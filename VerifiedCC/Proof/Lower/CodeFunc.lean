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
  { E := { T, P, slotOf := fun x => (funcVars body).findIdx? (·.name == x),
           lab := fun x => (labs body.body).idxOf? (some x) }, vars := funcVars body }

theorem liftOpt_ok {α : Type} {msg : String} {o : Option α} {a : α} (h : liftOpt msg o = .ok a) : o = some a := by
  cases o <;> cases h; rfl

/-- **Functions**: what `func` produced. -/
theorem func_inv {T : Target} {P : Program} {f : FunctionDecl} {body : FunctionBody} {fn : Lc.Func} {fl : Bool}
    (h : func T P f body fl = .ok fn) :
    fn.name = refOf f.symbol f.linkage ∧ sigOf? T f.type fl = some fn.sig ∧
      (funcVars body).zipIdx.mapM (fun (v, i) => do
        let size ← liftOpt s!"the object '{v.name}' has a type of no size" (C.objSize T P.composites v.type.ty)
        pure ({ id := i, size, align := C.localAlign T P.composites v, writable := !C.constObj v.type, volatile := C.volRanges T P.composites size v.type, regLike := C.regLikeIn body v } : SlotDecl)) = .ok fn.slots ∧
      body.params.toList.zipIdx.mapM (fun (p, i) => do
        let t ← liftOpt s!"the parameter '{p.var.name}' has a type outside the lowering's" (styOf? T p.var.type.ty fl)
        pure (i, t)) = .ok fn.params ∧
      ∃ n, LowSAt fl (funcCtx T P body) body.body 0 fn.body n := by
  unfold func at h
  obtain ⟨slots, hs, h⟩ := bind_ok h
  obtain ⟨params, hp, h⟩ := bind_ok h
  obtain ⟨sig, hsig, h⟩ := bind_ok h
  obtain ⟨b, hb, h⟩ := bind_ok h
  cases h
  have hsig' := liftOpt_ok hsig
  split at hsig'
  · cases hsig'
  refine ⟨rfl, hsig', hs, hp, ?_⟩
  unfold run at hb
  cases hr : (stmt (funcCtx T P body) body.body fl).run {} with
  | error e => rw [funcCtx] at hr; simp only [funcVars] at hr; rw [hr] at hb; cases hb
  | ok p =>
    have hr' := hr
    rw [funcCtx] at hr; simp only [funcVars] at hr; rw [hr] at hb; cases hb
    exact ⟨_, lowS_setPaths _ (stmt_inv _ _ _ _ _ hr').1⟩

/-- A function `func` lowers returns no pointer to a function. -/
theorem func_retFnPtr {T : Target} {P : Program} {f : FunctionDecl} {body : FunctionBody} {fn : Lc.Func} {fl : Bool}
    (h : func T P f body fl = .ok fn) : retFnPtr f.type.ret = false := by
  unfold func at h
  obtain ⟨_, -, h⟩ := bind_ok h
  obtain ⟨_, -, h⟩ := bind_ok h
  obtain ⟨_, hsig, -⟩ := bind_ok h
  have hsig' := liftOpt_ok hsig
  cases hr : retFnPtr f.type.ret
  · rfl
  · rw [hr] at hsig'; cases hsig'

end VerifiedCC.Proof.Lower
