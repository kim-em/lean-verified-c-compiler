/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.StmtAt

/-!
# Tests of the statement simulation at the flag

Regressions for the assembly's first PR, the statement step lemmas with
the floats slice (`fl = true`):

- the statement simulation at `true` (`stmtAt_reach`) is about the
  expression match at `true` (`exprMatchAt true`), the relations at
  `true` (`MSAt`, `InvAt true`, `ReachAt true`) and the setting at `true`
  (`SettingAt true`). Its only hypotheses are the code's first statement
  (`ExprCodeOKH true`), the calls' readiness (`ExprCallH true`) and the
  step of a ready call (`CallHAt true`); the same theorem is the
  statement simulation at `false` (`exprMatch`, `MS`, `Inv`, `Reach`);
- the facts of the expression match at `true` (`exprFactsAt`) take only
  the same two facts: their start and step are the flag's;
- an initialiser's step at `true` (`initStore_init`) takes a floating
  subobject: a `double`'s type lowers at `true` only (`styOf?`), its
  subobject is one an initialiser matches (`initTy`), and it is not a
  structure or union (`initTy_notComp`), so the premise of C's
  `initStore` about a composite subobject's volatility holds vacuously;
- a ready call at `true` (`CallReadyAt true`) has its arguments related
  at `true` (`AbiTyRAt true`, which relates a `double` at `true` only)
  and its signature from `sigOf?` at `true`;
- the zero initialisations hold at `true` with no hypothesis but the
  setting (`zeroH`).
-/

namespace VerifiedCC.Proof.Lower.StmtAtTests

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.IR VerifiedCC.Compile VerifiedCC.Compile.Lower VerifiedCC.Proof.Lower
open VerifiedCC VerifiedCC.Sem

/-! ### The statement simulation at `true` -/

example (hcode : ExprCodeOKH true) (hcall : ExprCallH true)
    (hready : ∀ {ps us} [Profiles ps], SettingAt true ps us → ∀ {E}, CallHAt true (exprMatchAt true us) ps us E)
    {ps us} [Profiles ps] (hS : SettingAt true ps us) {E log i S K a' stk' m' s k a stk m l t'}
    (hms : MSAt (exprMatchAt true us) ps us true i (.stmt S K a' stk' m') (.stmt s k a stk m))
    (hinv : InvAt true ps (.stmt s k a stk m)) (h : Lc.Step us E log (.stmt S K a' stk' m') l t') :
    ReachAt true (exprMatchAt true us) ps us E i (.stmt s k a stk m, log) l t' :=
  stmtAt_reach hcode hcall hready hS hms hinv h

/-- The statement simulation at `false` too, for the expression match at
`false`. -/
example (hcode : ExprCodeOKH false) (hcall : ExprCallH false)
    (hready : ∀ {ps us} [Profiles ps], SettingAt false ps us → ∀ {E}, CallHAt false (exprMatchAt false us) ps us E)
    {ps us} [Profiles ps] (hS : Setting ps us) {E log i S K a' stk' m' s k a stk m l t'}
    (hms : MS (exprMatch us) ps us i (.stmt S K a' stk' m') (.stmt s k a stk m))
    (hinv : Inv ps (.stmt s k a stk m)) (h : Lc.Step us E log (.stmt S K a' stk' m') l t') :
    Reach (exprMatch us) ps us E i (.stmt s k a stk m, log) l t' :=
  stmtAt_reach hcode hcall hready hS hms hinv h

example (hcode : ExprCodeOKH true) (hcall : ExprCallH true) :
    ∃ F : ExprFactsAt true, ∀ ps us, F.EM ps us = exprMatchAt true us :=
  ⟨exprFactsAt hcode hcall, fun _ _ => rfl⟩

/-- The zero initialisations at `true`, from the setting alone. -/
example {ps us} [Profiles ps] (hS : SettingAt true ps us) {E : C.EnvSpec} : ZeroHAt true ps us E :=
  zeroH hS

/-! ### A floating initialiser -/

/-- An unqualified `double`. -/
def dblQ : QualType := .mk (.float .double) {} none

/-- **A `double`'s type lowers at the flag only**, to binary64. -/
example : styOf? Target.x86_64_linux dblQ.ty true = some (.flt .f64) ∧
    styOf? Target.x86_64_linux dblQ.ty false = none := by decide

/-- **A `double` subobject is one an initialiser's step matches at the
flag**, and it is not a structure or union. -/
example : initTy true dblQ = true ∧ ∀ c, dblQ.ty ≠ .composite c :=
  have h : initTy true dblQ = true := by decide
  ⟨h, initTy_notComp h⟩

/-- An initialiser's step at `true` takes the `styOf?` at `true` of the
subobject: a `double` subobject's lowered store is one it covers. -/
example {ps : List Program} [Profiles ps] {us : List Lc.Unit} {E : C.EnvSpec} (F : ExprFactsAt true)
    (hS : SettingAt true ps us) (hcall : CallHAt true (F.EM ps us) ps us E) {n : Nat}
    (IH : StmtIHAt true (F.EM ps us) ps us E n)
    {log i S K a' stk' m' b ty path ex rest k a stk m l t' P X s n₀ off al code v n₁ co addr n₂ sts n₃ L B}
    (hA : ActRAt true ps us P a a') (hX : X.E = (funcCtx Target.x86_64_linux P a.body).E)
    (hV : X.vars = funcVars a.body) (hT : X.E.T = Target.x86_64_linux)
    (hb : (a'.ctx us).slot s = some b) (hsub : C.subobject X.E.T X.E.P.composites ty path.toList = some (off, dblQ))
    (hal : C.alignOf X.E.T dblQ.ty = some al)
    (hl : LowRAt X.E true ex n₀ code (some ⟨.flt .f64, v⟩) n₁) (ho : OffR (.slot s) off n₁ co addr n₂)
    (his : LowIsAt true X s ty rest n₂ sts n₃) (hk : LowKAt true X k L B)
    (hc : cfg S K = ((seqList (code ++ co ++ [.instr (.init addr v al)]) :: sts).flatMap flatS ++ L, B))
    (hm : C.Mem.MemEq m m') (hi : meas S K ≤ i) (hstk : StkRAt (F.EM ps us) ps us true stk stk')
    (hd : DstChain a'.fn.sig.ret stk')
    (hlt : CMeas (.stmt .null (.initRest b ty (.store path ex :: rest) k) a stk m) ≤ n)
    (hinv : InvAt true ps (.stmt .null (.initRest b ty (.store path ex :: rest) k) a stk m))
    (h : Lc.Step us E log (.stmt S K a' stk' m') l t') :
    ReachAt true (F.EM ps us) ps us E i (.stmt .null (.initRest b ty (.store path ex :: rest) k) a stk m, log) l t' :=
  initStore_init F hS hcall IH hA hX hV hb hsub (by rw [hT]; decide) hal hl ho his hk hc hm hi hstk hd hlt hinv h

/-! ### A ready call at `true` -/

/-- **A ready call at `true` relates its arguments at `true` and takes its
signature from `sigOf?` at `true`.** -/
example {EM : EMatch} {ps : List Program} [Profiles ps] {us : List Lc.Unit} {E : C.EnvSpec} {log dst f sig args K a' m'
      e c k a stk m}
    (h : CallReadyAt true EM ps us E log dst f sig args K a' m' e c k a stk m)
    (hb : ¬ SilentBad (C.openLTS (srcL ps) E) (.expr e c k a stk m, log)) :
    ∃ (tys : List CType) (fty : FunType),
      Pw (AbiTyRAt true Target.x86_64_linux) tys (args.map (·.1)) ∧
      sigOf? Target.x86_64_linux fty true = some sig := by
  rcases h with h | ⟨-, -, -, cargs, fty, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hpw, -, hsig, -⟩
  · exact absurd h hb
  · exact ⟨_, fty, hpw, hsig⟩

/-- A `double` argument is related at `true` only. -/
example : AbiTyRAt true Target.x86_64_linux dblQ.ty (.flt .f64) ∧
    ¬ AbiTyRAt false Target.x86_64_linux dblQ.ty (.flt .f64) := by
  refine ⟨⟨by decide, ?_, by decide⟩, fun h => absurd h.1 (by decide)⟩
  intro q h; cases h

end VerifiedCC.Proof.Lower.StmtAtTests
