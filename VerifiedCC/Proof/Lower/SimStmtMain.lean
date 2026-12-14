/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.SimStmtBlock

/-!
# The statement step lemmas

**`stmt_reach`**: every step of the target from a state matched to a C
statement is matched (`Reach`), by recursion on C's measure (`CMeas`)
through C's silent statement steps and the expression match's hand-offs
(`StmtIH`), from the step lemmas of `SimStmt*.lean`, of the expression
match (`ExprFacts`), of calls (`CallH`) and of the start of a zero
initialisation (`ZeroH`).

Owner: lane A (`Lower.correct`).
-/

namespace VerifiedCC.Proof.Lower

open CFrontend CFrontend.Ast VerifiedCC.IR VerifiedCC.Compile VerifiedCC.Compile.Lower
open VerifiedCC.Sem VerifiedCC.C.Mem VerifiedCC.Proof.CStep

variable {ps : List Program} {us : List Lc.Unit} {E : C.EnvSpec}

/-- **The start of a zero initialisation**: C zero-initialises the
subobject (`C.Step.initZero`), and the lowered code of the step (the
subobject's address, `OffR`, and the zero stores, `ZeroR`) runs to C's
memory (`ZeroRun`). -/
def ZeroH (ps : List Program) (us : List Lc.Unit) (E : C.EnvSpec) : Prop :=
  ∀ {log : List C.Event} {a' : Lc.Act} {X : SCtx} {P s b ty path rest k a stk m m' off sty kk es co base n n₁ cs n₂},
    ActR ps us P a a' → X.E = (funcCtx Target.x86_64_linux P a.body).E → (a'.ctx us).slot s = some b →
    Inv ps (.stmt .null (.initRest b ty (.zero path :: rest) k) a stk m) → MemEq m m' →
    C.subobject X.E.T ty path.toList = some (off, sty) → ZeroSize X.E.T sty kk es →
    OffR (.slot s) off n co base n₁ → ZeroR base es 0 kk n₁ cs n₂ →
    ∃ m₂, C.Step (srcL ps) E log (.stmt .null (.initRest b ty (.zero path :: rest) k) a stk m) none
      (.stmt .null (.initRest b ty rest k) a stk m₂) ∧ ZeroRun (a'.ctx us) a'.temps m' (co ++ cs) m₂

theorem zeroR_atoms {base : Expr .ptr} {es : Nat} :
    ∀ {off kk n cs n'}, ZeroR base es off kk n cs n' → Atoms cs
  | _, _, _, _, _, .nil => .nil
  | _, _, _, _, _, .cons _ ho h => ((offR_atoms ho).append (.instr _)).append (zeroR_atoms h)

/-- The remaining initialisation steps, in the slot whose instance is the
object's block. -/
theorem init_case (F : ExprFacts) (hS : Setting ps us) (hcall : CallH (F.EM ps us) ps us E) (hZ : ZeroH ps us E)
    {n : Nat} (IH : StmtIH (F.EM ps us) ps us E n)
    {log i S K a' stk' m' b ty steps k a stk m l t' P X s n₀ sts n₁ L B}
    (hA : ActR ps us P a a') (hX : X.E = (funcCtx Target.x86_64_linux P a.body).E) (hV : X.vars = funcVars a.body)
    (hb : (a'.ctx us).slot s = some b) (his : LowIs X s ty steps n₀ sts n₁) (hk : LowK X k L B)
    (hc : cfg S K = (sts.flatMap flatS ++ L, B)) (hm : MemEq m m') (hi : meas S K ≤ i)
    (hstk : StkR (F.EM ps us) ps us stk stk') (hd : DstChain a'.fn.sig.ret stk')
    (hlt : CMeas (.stmt .null (.initRest b ty steps k) a stk m) ≤ n)
    (hinv : Inv ps (.stmt .null (.initRest b ty steps k) a stk m))
    (h : Lc.Step us E log (.stmt S K a' stk' m') l t') :
    Reach (F.EM ps us) ps us E i (.stmt .null (.initRest b ty steps k) a stk m, log) l t' := by
  cases his with
  | nil => exact initNil_init hS IH hA hX hV hk (by simpa using hc) hm hi hstk hd hlt hinv h
  | cons hI his' =>
    cases hI with
    | store hsub ht hal hl ho => exact initStore_init F hS hcall IH hA hX hV hb hsub ht hal hl ho his' hk hc hm hi hstk hd hlt hinv h
    | @zero _ _ _ _ _ _ co _ _ cs _ hsub hz ho hzr =>
      obtain ⟨m₂, hst, hrun⟩ := hZ (log := log) hA hX hb hinv hm hsub hz ho hzr
      have hat : Atoms (co ++ cs) := (offR_atoms ho).append (zeroR_atoms hzr)
      refine IH.via hS hst ?_ (.stmt hA hX hV (.zero hb his' hk (by rw [List.flatMap_cons, hat.seqList] at hc; simpa using hc) hrun) hi hstk hd)
        hinv h
      simp only [CMeas, kMeas] at hlt ⊢; simp at hlt ⊢; omega

theorem not_typed_of {s k a stk m} (hinv : Inv ps (.stmt s k a stk m)) (hs : ∀ Y ret, Frontend.Typed1.stmt Y ret s = false) :
    False := by
  obtain ⟨-, -, P₀, B₀, -, hg, -⟩ := hinv.sinv
  have h1 := hg.1; rw [hs] at h1; cases h1

/-- **The statement step lemmas**, for the C states of every measure. -/
theorem stmt_reach (F : ExprFacts) (hS : Setting ps us) (hcall : CallH (F.EM ps us) ps us E) (hZ : ZeroH ps us E) :
    ∀ n, StmtIH (F.EM ps us) ps us E n := by
  intro n
  induction n with
  | zero => intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ hlt; exact absurd hlt (Nat.not_lt_zero _)
  | succ n ih =>
    intro log i S K a' stk' m' s k a stk m l t' hlt hms hinv h
    have hle : CMeas (.stmt s k a stk m) ≤ n := Nat.lt_succ_iff.1 hlt
    by_cases hst : Stutter S K
    · exact (stmt_stutter hms h hst).2
    cases hms with
    | stmt hA hX hV hs hi hstk hd =>
      cases hs with
      | run hl hk hc hm =>
        cases hl with
        | expr hl => exact expr_run F hS hcall ih hA hX hV hl hk hc hm hi hstk hd hle hinv h
        | init hsl hlv his => exact init_run hS ih hA hX hV hsl hlv his hk hc hm hi hstk hd hle hinv h
        | block hxs hb => exact block_run hS hA hX hV hxs hb hk (by simpa [flatS] using hc) hm hstk hd hst hinv h
        | ite hcs ht he => exact ite_run F hS hcall ih hA hX hV hcs ht he hk hc hm hi hstk hd hle hinv h
        | «while» ht hb => exact while_run F hS hA hX hV ht hb hk (by simpa [flatS] using hc) hm hstk hd hinv hst h
        | doWhile hb ht => exact doWhile_run hA hX hV hb ht hk (by simpa [flatS] using hc) hm hstk hd hst h
        | forTest ht hb hs =>
          exact forTest_run F hS hA hX hV ht hb hs hk (by simpa [flatS] using hc) hm hstk hd hinv hst h
        | forNone hb hs => exact forNone_run hA hX hV hb hs hk (by simpa [flatS] using hc) hm hstk hd hst h
        | brk hb => exact brk_run hA hX hV hb hk (by simpa [flatS] using hc) hm hstk hd hst h
        | cont hb => exact cont_run hA hX hV hb hk (by simpa [flatS] using hc) hm hstk hd hst h
        | retSome hl => exact retSome_run F hS hcall ih hA hX hV hl hk hc hm hi hstk hd hle hinv h
        | retNone => exact retNone_run hA hk (by simpa [flatS] using hc) hm hstk hd hst h
        | null => exact null_run hS ih hA hX hV hk (by simpa [flatS] using hc) hm hi hstk hd hle hinv hst h
      | ahead hk hlk hc hm => exact null_ahead F hS hcall ih hA hX hV hk hlk hc hm hi hstk hd hle hinv hst h
      | enter hs hk hc hm => exact enter_run hA hX hV hs hk hc hm hi hstk hd hst h
      | init hb his hk hc hm => exact init_case F hS hcall hZ ih hA hX hV hb his hk hc hm hi hstk hd hle hinv h
      | zero hb his hk hc hz =>
        cases hz with
        | done hm => exact init_case F hS hcall hZ ih hA hX hV hb his hk (by simpa using hc) hm hi hstk hd hle hinv h
        | step hnc hex hall =>
          exact zero_instr hA hX hV hb his hk hc (.step hnc hex hall) hi hstk hd hst h

/-- **`StmtFacts.stmt`**, from the step lemmas of calls (`StmtFacts.call`)
and of the start of a zero initialisation (`ZeroH`). -/
theorem stmtFacts_stmt (F : ExprFacts) (hcall : ∀ {ps us}, Setting ps us → ∀ {E}, CallH (F.EM ps us) ps us E)
    (hZ : ∀ {ps us}, Setting ps us → ∀ {E}, ZeroH ps us E) :
    ∀ {ps us}, Setting ps us → ∀ {E log i S K a' stk' m' s k a stk m l t'},
      MS (F.EM ps us) ps us i (.stmt S K a' stk' m') (.stmt s k a stk m) → Inv ps (.stmt s k a stk m) →
      Lc.Step us E log (.stmt S K a' stk' m') l t' → Reach (F.EM ps us) ps us E i (.stmt s k a stk m, log) l t' :=
  by
  intro ps us hS E log i S K a' stk' m' s k a stk m l t' hms hinv h
  exact stmt_reach F hS (hcall hS) (hZ hS) _ (Nat.lt_succ_self _) hms hinv h

end VerifiedCC.Proof.Lower
