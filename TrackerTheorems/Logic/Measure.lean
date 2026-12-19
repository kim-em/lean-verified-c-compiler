/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCLogic

/-!
# The work left in an expression with calls and conditionals

`μ` extends #241's `W` (which it equals on partly evaluated pure
expressions, `PE.μ_eq`) to calls and `?:`: a call's source counts its
designator and arguments, and a conditional counts both branches until
it picks one. The call case decreases for pure arguments only: a call
among the arguments counts 1 in the source (`ew`) and more once unfolded,
so for an outer call with a call in its arguments (`main`'s
`print_ulong((unsigned long)fib(i))`) the proofs use `μo`
(`Fib.MainForms`).
-/

namespace VerifiedCC.Logic

open VerifiedCC.C LeanCFrontend LeanCFrontend.Ast

/-- The work left in a source expression. -/
def esz : Ast.Expr → Nat
  | .mk (.conv _ e _ _) _ _ _ => esz e + 2
  | .mk (.arith _ _ a b _) _ _ _ => esz a + esz b + 2
  | .mk (.cmp _ _ a b _) _ _ _ => esz a + esz b + 2
  | .mk (.cond c t e) _ _ _ => esz c + esz t + esz e + 3
  | .mk (.call f args _ _) _ _ _ => esz f + (args.toList.map ew).sum + 3
  | _ => 1

mutual
/-- The work left in a runtime expression. -/
def μ : RExpr → Nat
  | .src e => esz e
  | .op (.cond _ t e) _ kids => μl kids + esz t + esz e + 2
  | .op _ _ kids => μl kids + 1
  | .seqd _ _ _ e => μ e + 1
  | .pend _ e => μ e + 1
  | _ => 0

def μl : List RExpr → Nat
  | [] => 0
  | k :: ks => μ k + μl ks
end

theorem esz_eq_ew {X : Ctx} {m : Mem} {e : Ast.Expr} (h : (pureVal X m e).isSome) : esz e = ew e := by
  fun_induction pureVal X m e <;> simp_all [esz, ew]

theorem PE.μ_eq {X : Ctx} {m : Mem} {e : Ast.Expr} {r : RExpr} (h : PE X m e r) : μ r = W r := by
  induction h with
  | src hg =>
    rcases hg with hv | ⟨_, _, _, rfl, _⟩
    · simp [μ, W, esz_eq_ew hv]
    · simp [μ, W, esz, ew]
  | val => simp [μ, W]
  | loc => simp [μ, W]
  | load _ _ ih => simp [μ, μl, W, Wl, ih]
  | arith _ _ _ iha ihb => simp [μ, μl, W, Wl, iha, ihb]
  | cmp _ _ _ iha ihb => simp [μ, μl, W, Wl, iha, ihb]
  | conv _ _ _ ih => simp [μ, μl, W, Wl, ih]

theorem μl_set {kids : List RExpr} {i : Nat} {k k' : RExpr} (hk : kids[i]? = some k) (h : μ k' < μ k) :
    μl (kids.set i k') < μl kids := by
  induction kids generalizing i with
  | nil => simp at hk
  | cons x xs ih =>
    cases i with
    | zero => simp at hk; subst hk; simp [μl]; omega
    | succ i => simp at hk; have := ih hk; simp [μl]; omega

/-- A step at a position decreases the work of the whole. -/
theorem plug_μ {r r₀ x r' : RExpr} (hp : Plug r r₀ x r') (h : μ x < μ r₀) : μ r' < μ r := by
  induction hp with
  | here => exact h
  | @kid n ty kids i k r₀ x k' hk _ ih =>
    have := μl_set hk (ih h)
    cases n <;> simp only [μ] <;> omega
  | seqd _ ih => simp only [μ]; have := ih h; omega
  | pend _ ih => simp only [μ]; have := ih h; omega

/-- **A step inside a partly evaluated pure expression**, at any position:
the memory is unchanged and the work decreases. -/
theorem pe_plug_red {X : Ctx} {m m' : Mem} {e : Ast.Expr} {r r₀ x r' : RExpr} (h : PE X m e r)
    (hp : Plug r r₀ x r') (hr : Red X r₀ m x m') : m' = m ∧ PE X m e r' ∧ μ r' < μ r := by
  obtain ⟨e₀, he₀, hback⟩ := plug_PE hp h
  obtain ⟨rfl, hx, hlt⟩ := red_PE he₀ hr
  have hr' := hback hx
  refine ⟨rfl, hr', ?_⟩
  rw [hr'.μ_eq, h.μ_eq]
  exact plug_W hp hlt

/-! ### Memories that read alike -/

/-- Every variable reads alike in `m'` and `m`. -/
def ReadsAlike (X : Ctx) (m' m : Mem) : Prop := ∀ r t, readVal X m' r t = readVal X m r t

theorem readsAlike_of_cells {X : Ctx} {m' m : Mem}
    (h : ∀ r b, refBlock X r = some b → ∀ n s al, cellVal m' b n s al = cellVal m b n s al) : ReadsAlike X m' m := by
  intro r t
  unfold readVal; split
  · split
    · rename_i b n s al hb _; exact h r b hb n s al
    · rfl
  · rfl

theorem pureVal_alike {X : Ctx} {m' m : Mem} (h : ReadsAlike X m' m) (e : Ast.Expr) :
    pureVal X m' e = pureVal X m e := by
  fun_induction pureVal X m e <;> simp_all [pureVal, h _ _]

theorem PE.alike {X : Ctx} {m' m : Mem} (h : ReadsAlike X m' m) {e : Ast.Expr} {r : RExpr} (hp : PE X m e r) :
    PE X m' e r := by
  have hv := pureVal_alike h
  induction hp with
  | src hg =>
    refine .src ?_
    rcases hg with hg | hg
    · exact .inl (by rw [hv]; exact hg)
    · exact .inr hg
  | val hp hr => exact .val (by rw [hv]; exact hp) hr
  | loc hb => exact .loc hb
  | load hp _ ih => exact .load (by rw [hv]; exact hp) ih
  | arith hp _ _ iha ihb => exact .arith (by rw [hv]; exact hp) iha ihb
  | cmp hp _ _ iha ihb => exact .cmp (by rw [hv]; exact hp) iha ihb
  | conv hk hp _ ih => exact .conv hk (by rw [hv]; exact hp) ih

end VerifiedCC.Logic
