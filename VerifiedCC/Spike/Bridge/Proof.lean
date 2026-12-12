/-
Copyright (c) 2026 the lean-verified-c-compiler contributors.
Released under the MIT licence; see LICENSE.
-/
import VerifiedCC.Spike.Bridge.Access

/-!
# The memory bridge: the simulation

A lockstep backward simulation from `Flat.lts` to `lts`: every flat step is
matched by exactly one source step with the same label, unless the source
silently reaches undefined behaviour. The flat stack-exhaustion fault is
matched by the source `scope` step (anything is related to `fault`).
-/

namespace VerifiedCC.Spike.Bridge

open VerifiedCC.Sem Flat

variable {ta : TA} {m : Mem}

/-! ### Expressions and locals -/

theorem LocRel.set {env : Locals} {env' : FLocals} (h : LocRel ta m env env') {v : Val} {w : BitVec 64}
    (hv : ValRel ta m v w) (x : Var) : LocRel ta m (env.set x v) (env'.set x w) := by
  intro y
  simp only [Locals.set, FLocals.set]
  split
  · exact hv
  · exact h y

theorem evalExpr_rel {env : Locals} {env' : FLocals} (h : LocRel ta m env env') :
    ∀ (e : Expr) (v : Val), evalExpr env e = some v → ValRel ta m v (Flat.evalExpr env' e)
  | .const c, v, hv => by simp [evalExpr] at hv; subst hv; rfl
  | .var x, v, hv => by simp [evalExpr] at hv; subst hv; exact h x
  | .binop op a b, v, hv => by
    simp only [evalExpr] at hv
    cases ha : evalExpr env a with
    | none => simp [ha] at hv
    | some va =>
      cases hb : evalExpr env b with
      | none => simp [ha, hb] at hv
      | some vb =>
        simp only [ha, hb, Option.bind_eq_bind, Option.bind_some] at hv
        cases va <;> cases vb <;> simp at hv
        subst hv
        have h1 := evalExpr_rel h a _ ha
        have h2 := evalExpr_rel h b _ hb
        simp only [ValRel] at h1 h2
        simp [ValRel, Flat.evalExpr, h1, h2]

theorem evalInt_rel {env : Locals} {env' : FLocals} (h : LocRel ta m env env') {e : Expr} {v : BitVec 64}
    (hv : evalInt env e = some v) : Flat.evalExpr env' e = v := by
  simp only [evalInt] at hv
  split at hv
  · rename_i x hx; cases hv; exact evalExpr_rel h e _ hx
  · cases hv

theorem evalPtr_rel {env : Locals} {env' : FLocals} (h : LocRel ta m env env') {e : Expr} {p : Ptr}
    (hv : evalPtr env e = some p) : ∃ t, PtrTgt ta m p t ∧ Flat.evalExpr env' e = BitVec.ofNat 64 t := by
  simp only [evalPtr] at hv
  split at hv
  · rename_i x hx; cases hv; exact evalExpr_rel h e _ hx
  · cases hv

theorem mapM_rel {env : Locals} {env' : FLocals} (h : LocRel ta m env env') :
    ∀ (args : List Expr) (vs : List Val), args.mapM (evalExpr env) = some vs →
      LRel (ValRel ta m) vs (args.map (Flat.evalExpr env'))
  | [], vs, hv => by simp at hv; subst hv; exact .nil
  | e :: es, vs, hv => by
    rw [List.mapM_cons] at hv
    cases he : evalExpr env e with
    | none => simp [he] at hv
    | some v =>
      cases hes : es.mapM (evalExpr env) with
      | none => simp [he, hes] at hv
      | some vs' =>
        simp [he, hes] at hv; subst hv
        exact .cons (evalExpr_rel h e v he) (mapM_rel h es vs' hes)

theorem mapM_length {α β : Type} {g : α → Option β} {l : List α} {bs : List β} (h : l.mapM g = some bs) :
    bs.length = l.length :=
  ((mapM_eq_some_iff g l bs).1 h).1

theorem foldl_set_rel : ∀ (ps : List Var) (vs : List Val) (ws : List (BitVec 64)) (env : Locals) (env' : FLocals),
    LRel (ValRel ta m) vs ws → LocRel ta m env env' →
    LocRel ta m ((ps.zip vs).foldl (fun env (x, v) => env.set x v) env)
      ((ps.zip ws).foldl (fun env (x, v) => env.set x v) env')
  | [], _, _, _, _, _, h => h
  | _ :: _, [], [], _, _, _, h => h
  | p :: ps, v :: vs, w :: ws, env, env', hr, h => by
    cases hr with
    | cons hvw hr => exact foldl_set_rel ps vs ws _ _ hr (h.set hvw p)
  | _ :: _, [], _ :: _, _, _, hr, _ => by cases hr
  | _ :: _, _ :: _, [], _, _, hr, _ => by cases hr

theorem bindParams_rel {ps : List Var} {vs : List Val} {ws : List (BitVec 64)}
    (hr : LRel (ValRel ta m) vs ws) : LocRel ta m (bindParams ps vs) (Flat.bindParams ps ws) :=
  foldl_set_rel ps vs ws _ _ hr fun _ => trivial

theorem lrel_int (args : List (BitVec 64)) : LRel (ValRel ta m) (args.map Val.int) args := by
  induction args with
  | nil => exact .nil
  | cons a as ih => exact .cons rfl ih

theorem ContRel.base_eq {sp base : Nat} {k : Cont} {k' : FCont} (h : ContRel ta m sp base k k') :
    k'.base = base := by
  induction h with
  | stop => rfl
  | seq _ ih | loop _ ih | endScope _ _ _ _ _ ih => exact ih

theorem StackRel.noInt {top sp : Nat} {stk : List Frame} {stk' : List FFrame}
    (h : StackRel ta m top sp stk stk') :
    (∀ x k env s, stk ≠ .internal x k env :: s) → (∀ x k env s, stk' ≠ .internal x k env :: s) := by
  cases h with
  | nil => intro _; simp
  | internal => intro h; exact (h _ _ _ _ rfl).elim
  | pending => intro _; simp

theorem StackRel.noInt' {top sp : Nat} {stk : List Frame} {stk' : List FFrame}
    (h : StackRel ta m top sp stk stk') :
    (∀ x k env s, stk' ≠ .internal x k env :: s) → (∀ x k env s, stk ≠ .internal x k env :: s) := by
  cases h with
  | nil => intro _; simp
  | internal => intro h; exact (h _ _ _ _ rfl).elim
  | pending => intro _; simp

end VerifiedCC.Spike.Bridge
