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
  | .mk (.conv _ e _ _ _) _ _ _ => esz e + 2
  | .mk (.arith _ _ a b _) _ _ _ => esz a + esz b + 2
  | .mk (.cmp _ _ a b _) _ _ _ => esz a + esz b + 2
  | .mk (.ptrAdd a i _ _) _ _ _ => esz a + esz i + 2
  | .mk (.deref e _) _ _ _ => esz e + 2
  | .mk (.unary _ _ e) _ _ _ => esz e + 2
  | .mk (.logNot e) _ _ _ => esz e + 2
  | .mk (.ptrDiff a b _) _ _ _ => esz a + esz b + 2
  | .mk (.cond c t e) _ _ _ => esz c + esz t + esz e + 3
  | .mk (.call f args _ _) _ _ _ => esz f + (args.toList.map ew).sum + 3
  | .mk (.member e _ _) _ _ _ => esz e + 2
  | .mk (.addrOf e) _ _ _ => esz e + 2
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

theorem esz_eq_ew_all (X : Ctx) (m : Mem) :
    (∀ e, (pureVal X m e).isSome → esz e = ew e) ∧ (∀ e, (locVal X m e).isSome → esz e = ew e) ∧
      ∀ e, (ptrVal X m e).isSome → esz e = ew e := by
  apply pureVal.mutual_induct X m (fun e => (pureVal X m e).isSome → esz e = ew e)
    (fun e => (locVal X m e).isSome → esz e = ew e) (fun e => (ptrVal X m e).isSome → esz e = ew e)
  all_goals intros
  all_goals rename_i hv
  all_goals first
    | (obtain ⟨v, hv⟩ := isSome_iff.mp hv
       rcases pureVal_cases hv with ⟨_, _, _, h⟩ | ⟨_, _, _, _, _, _, _, _, _, h, -⟩ |
         ⟨_, _, _, _, _, _, _, _, _, _, _, _, h, hta, htb, hk, hx, hy, -⟩ |
         ⟨_, _, _, _, _, _, _, _, _, _, h, hk, hta, htb, hx, hy, -⟩ |
         ⟨_, _, _, _, _, _, _, _, _, _, h, hk, hte, htk, hx, -⟩ |
         ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, hit, hvf, hp, ha, -⟩ |
         ⟨_, _, _, _, _, _, _, _, _, h, hta, hk, hx, -⟩ | ⟨_, _, _, _, _, h, hta, hx, -⟩ |
         ⟨_, _, _, _, _, _, _, _, _, h, htk, hp, hq, -⟩ |
         ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, hit, hvf, hp, ha, -⟩ | ⟨_, _, _, _, _, _, h, -⟩ <;> cases h <;>
         first | (exfalso; solve_by_elim) | simp_all [esz, ew, intConvKind])
    | (obtain ⟨q, hq⟩ := isSome_iff'.mp hv
       rcases locVal_cases hq with ⟨_, _, _, _, h, -⟩ | ⟨_, _, _, _, h, hp⟩ | ⟨_, _, _, _, _, h⟩ <;> cases h <;>
         first
           | (exfalso; solve_by_elim)
           | (obtain ⟨_, ha, -⟩ := locVal_member_inv hq
              simp only [ha, Option.isSome_some, forall_const] at *; simp_all [esz, ew]; done)
           | (simp only [hp, Option.isSome_some, forall_const] at *; simp_all [esz, ew]; done)
           | (simp_all [esz, ew]; done))
    | (obtain ⟨q, hq⟩ := isSome_iff'.mp hv
       rcases ptrVal_cases hq with ⟨a, cst, fe, _, ty, cat, loc, h, hd⟩ | ⟨a, i, sz, sub, ty, cat, loc, q, n, h, hq, hn, -⟩ |
         ⟨_, _, _, _, _, _, _, _, _, h, -⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, hpt, hvf, hl, -⟩ |
         ⟨_, _, _, _, _, _, _, _, h, hq, -⟩ | ⟨_, _, _, _, h, hl⟩ | ⟨_, _, _, _, _, _, _, h, hq, -⟩ |
         ⟨_, _, _, _, _, _, _, h, -, hq | ⟨-, hq, -⟩⟩ <;>
         cases h <;>
         first
           | (rcases decayPtr_some ‹decayPtr _ _ _ = _› with ⟨r, t, l, b, blk, rfl, -⟩ | ⟨r, tv, lv, c, i, t, l, b, blk, rfl, -⟩ |
                ⟨s, t, l, b, blk, rfl, -⟩ <;>
              simp [esz, ew])
           | (exfalso; solve_by_elim)
           | simp_all [esz, ew])

theorem esz_eq_ew_both (X : Ctx) (m : Mem) :
    (∀ e, (pureVal X m e).isSome → esz e = ew e) ∧ ∀ e, (ptrVal X m e).isSome → esz e = ew e :=
  ⟨(esz_eq_ew_all X m).1, (esz_eq_ew_all X m).2.2⟩

theorem esz_eq_ew {X : Ctx} {m : Mem} {e : Ast.Expr} (h : (pureVal X m e).isSome) : esz e = ew e :=
  (esz_eq_ew_both X m).1 e h

theorem esz_eq_ew_ptr {X : Ctx} {m : Mem} {e : Ast.Expr} (h : (ptrVal X m e).isSome) : esz e = ew e :=
  (esz_eq_ew_both X m).2 e h

theorem PE.μ_eq {X : Ctx} {m : Mem} {e : Ast.Expr} {r : RExpr} (h : PE X m e r) : μ r = W r := by
  induction h with
  | src hg =>
    rcases hg with hv | ⟨_, _, _, rfl, _⟩ | hv | ⟨_, _, _, _, rfl, hv⟩ | ⟨_, _, _, _, _, rfl, hv⟩ |
      ⟨_, _, _, rfl, _⟩
    · simp [μ, W, esz_eq_ew hv]
    · simp [μ, W, esz, ew]
    · simp [μ, W, esz_eq_ew_ptr hv]
    · simp [μ, W, esz, ew, esz_eq_ew_ptr hv]
    · simp [μ, W, (esz_eq_ew_all X m).2.1 _ hv]
    · simp [μ, W, esz, ew]
  | val => simp [μ, W]
  | loc => simp [μ, W]
  | sloc => simp [μ, W]
  | load _ _ ih => simp [μ, μl, W, Wl, ih]
  | pload _ _ ih => simp [μ, μl, W, Wl, ih]
  | arith _ _ _ iha ihb => simp [μ, μl, W, Wl, iha, ihb]
  | cmp _ _ _ iha ihb => simp [μ, μl, W, Wl, iha, ihb]
  | conv _ _ _ ih => simp [μ, μl, W, Wl, ih]
  | ptr => simp [μ, W]
  | dloc => simp [μ, W]
  | decay _ _ ih => simp [μ, μl, W, Wl, ih]
  | deref _ _ ih => simp [μ, μl, W, Wl, ih]
  | dload _ _ ih => simp [μ, μl, W, Wl, ih]
  | ptrAdd _ _ _ iha ihb => simp [μ, μl, W, Wl, iha, ihb]
  | unary _ _ ih => simp [μ, μl, W, Wl, ih]
  | logNot _ _ ih => simp [μ, μl, W, Wl, ih]
  | ptrDiff _ _ _ iha ihb => simp [μ, μl, W, Wl, iha, ihb]
  | mloc => simp [μ, W]
  | member _ _ ih => simp [μ, μl, W, Wl, ih]
  | mload _ _ ih => simp [μ, μl, W, Wl, ih]
  | mpload _ _ ih => simp [μ, μl, W, Wl, ih]
  | addrOf _ _ ih => simp [μ, μl, W, Wl, ih]
  | pconv _ _ ih => simp [μ, μl, W, Wl, ih]
  | pcast _ _ ih => simp [μ, μl, W, Wl, ih]
  | pnull _ _ ih => simp [μ, μl, W, Wl, ih]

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

/-- Every read of the pure expressions of context `X` sees `m'` as it
sees `m`: every live block is alike in both (`LiveAlike`, which does not
depend on `X`: a pointer read from a variable may point to any object).
So every pure expression has the same value in both (`pureVal_alike`). -/
def ReadsAlike (_X : Ctx) (m' m : Mem) : Prop := LiveAlike m' m

theorem pureVal_alike {X : Ctx} {m' m : Mem} (h : ReadsAlike X m' m) (e : Ast.Expr) :
    pureVal X m' e = pureVal X m e := (vals_liveAlike h).1 e

theorem ptrVal_alike {X : Ctx} {m' m : Mem} (h : ReadsAlike X m' m) (e : Ast.Expr) :
    ptrVal X m' e = ptrVal X m e := (vals_liveAlike h).2 e

theorem PE.alike {X : Ctx} {m' m : Mem} (h : ReadsAlike X m' m) {e : Ast.Expr} {r : RExpr} (hp : PE X m e r) :
    PE X m' e r := hp.liveAlike h

end VerifiedCC.Logic
