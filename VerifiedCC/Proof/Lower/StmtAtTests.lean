/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.StmtAt

/-!
# Tests of the statement simulation at the flag

Regressions for the assembly's first two PRs, the statement step lemmas,
the calls, the returns and the environment with the floats slice
(`fl = true`):

- the statement simulation at `true` (`stmtAt_reach`) is about the
  expression match at `true` (`exprMatchAt true`), the relations at
  `true` (`MSAt`, `InvAt true`, `ReachAt true`) and the setting at `true`
  (`SettingAt true`). Its only hypothesis is the code's first statement
  (`ExprCodeOKH true`); the same theorem is the statement simulation at
  `false` (`exprMatch`, `MS`, `Inv`, `Reach`). So are the steps of every
  matched state (`msAt_reach`): at an expression, a return or the
  environment;
- the facts of the expression match at `true` (`exprFactsAt`) take only
  the same fact: their start, step and calls (`exprMatch_call`) are the
  flag's;
- the step of a ready call (`call_reach`) holds at `true` from the
  setting, and the returns' (`ret_step`) and the environment's
  (`wait_step`) from the setting, for the expression match at `true`
  (`exprMatchAt true`, with its resumptions `exprMatch_resumesInt`,
  `exprMatch_resumesExt`);
- a call's floating argument and result at `true`: a `double` argument
  becomes the same ABI value in C and in the target (`toAbiList_c`,
  `toAbiList_lc` at `true`); a prototype `double (double)` passes
  `funTypeOk` at `true` only, lowers at `true` only, and its result is
  related at `true` (`retTyR_of_sig`); `EntryId` holds at a parameter
  received and declared as `double`;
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
open VerifiedCC VerifiedCC.Sem VerifiedCC.Frontend

/-! ### The statement simulation at `true` -/

example (hcode : ExprCodeOKH true)
    {ps us} [Profiles ps] (hS : SettingAt true ps us) {E log i S K a' stk' m' s k a stk m l t'}
    (hms : MSAt (exprMatchAt true us) ps us true i (.stmt S K a' stk' m') (.stmt s k a stk m))
    (hinv : InvAt true ps (.stmt s k a stk m)) (h : Lc.Step us E log (.stmt S K a' stk' m') l t') :
    ReachAt true (exprMatchAt true us) ps us E i (.stmt s k a stk m, log) l t' :=
  stmtAt_reach hcode hS hms hinv h

/-- The statement simulation at `false` too, for the expression match at
`false`. -/
example (hcode : ExprCodeOKH false)
    {ps us} [Profiles ps] (hS : Setting ps us) {E log i S K a' stk' m' s k a stk m l t'}
    (hms : MS (exprMatch us) ps us i (.stmt S K a' stk' m') (.stmt s k a stk m))
    (hinv : Inv ps (.stmt s k a stk m)) (h : Lc.Step us E log (.stmt S K a' stk' m') l t') :
    Reach (exprMatch us) ps us E i (.stmt s k a stk m, log) l t' :=
  stmtAt_reach hcode hS hms hinv h

example (hcode : ExprCodeOKH true) :
    ∃ F : ExprFactsAt true, ∀ ps us, F.EM ps us = exprMatchAt true us :=
  ⟨exprFactsAt hcode, fun _ _ => rfl⟩

/-- **The steps of every matched state at `true`**, from the code's
first statement alone. -/
example (hcode : ExprCodeOKH true) {ps us} [Profiles ps] (hS : SettingAt true ps us) {E log i t s₁ l t'}
    (hms : MSAt (exprMatchAt true us) ps us true i t s₁) (hinv : InvAt true ps s₁) (h : Lc.Step us E log t l t') :
    ReachAt true (exprMatchAt true us) ps us E i (s₁, log) l t' :=
  msAt_reach hcode hS hms hinv h

/-- The steps of every matched state at `false` too. -/
example (hcode : ExprCodeOKH false) {ps us} [Profiles ps] (hS : Setting ps us) {E log i t s₁ l t'}
    (hms : MS (exprMatch us) ps us i t s₁) (hinv : Inv ps s₁) (h : Lc.Step us E log t l t') :
    Reach (exprMatch us) ps us E i (s₁, log) l t' :=
  msAt_reach hcode hS hms hinv h

/-! ### Calls, returns and the environment at `true` -/

/-- The step of a ready call at `true`, from the setting alone. -/
example {EM : EMatch} {ps us} [Profiles ps] (hS : SettingAt true ps us) {E : C.EnvSpec} : CallHAt true EM ps us E := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hms hinv hR h
  exact call_reach hS hms hinv hR h

/-- The calls' readiness at `true`, from the setting alone. -/
example {ps us} [Profiles ps] (hS : SettingAt true ps us) {E log i dst f sig args K a' stk' m' e c k a stk m}
    (hms : MSAt (exprMatchAt true us) ps us true i (.stmt (.instr (.call dst f sig args)) K a' stk' m')
      (.expr e c k a stk m))
    (hinv : InvAt true ps (.expr e c k a stk m)) :
    CallReadyAt true (exprMatchAt true us) ps us E log dst f sig args K a' m' e c k a stk m ∨
      HandoffAt true (exprMatchAt true us) ps us E i (.expr e c k a stk m, log)
        (.stmt (.instr (.call dst f sig args)) K a' stk' m') :=
  exprMatch_call hS hms hinv

/-- A return's step at `true`, from the setting. -/
example {ps us} [Profiles ps] (hS : SettingAt true ps us) {E log i v k a stk m K a' stk' m' l t'}
    (hms : MSAt (exprMatchAt true us) ps us true i (.ret v K a' stk' m') (.ret v k a stk m))
    (hinv : InvAt true ps (.ret v k a stk m)) (h : Lc.Step us E log (.ret v K a' stk' m') l t') :
    MatchedAt (exprMatchAt true us) ps us true E log (.ret v k a stk m) l t' :=
  ret_step hS.units hS.rets (exprMatch_resumesInt us) hms hinv h

/-- The environment's step at `true`, from the setting. -/
example {ps us} [Profiles ps] (hS : SettingAt true ps us) {E log i stk m stk' m' l t'}
    (hms : MSAt (exprMatchAt true us) ps us true i (.wait stk' m') (.wait stk m)) (hinv : InvAt true ps (.wait stk m))
    (h : Lc.Step us E log (.wait stk' m') l t') : MatchedAt (exprMatchAt true us) ps us true E log (.wait stk m) l t' :=
  wait_step hS.units hS.lower hS.defs (exprMatch_resumesExt us) hms hinv h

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

/-! ### A call's floating argument and result -/

/-- The prototype `double (double)`. -/
def dblFn : FunType := .mk dblQ [dblQ] false true

/-- An unqualified `float`. -/
def fltQ : QualType := .mk (.float .float) {} none

/-- **A `float` and a `double` argument become the same ABI values in C
and in the target** at `true`, both ways, in order. -/
example {tb : Array Composite} {te : Array EnumInfo} {m m' : C.Mem} {v w : C.Val} {as : List C.AbiVal} :
    (C.ToAbiList Target.x86_64_linux tb te m [(fltQ.ty, v), (dblQ.ty, w)] m' as →
      Cfg.ToAbiList m [(.flt .f32, v), (.flt .f64, w)] m' as) ∧
    (Cfg.ToAbiList m [(.flt .f32, v), (.flt .f64, w)] m' as →
      C.ToAbiList Target.x86_64_linux tb te m [(fltQ.ty, v), (dblQ.ty, w)] m' as) := by
  have hf : AbiTyRAt true Target.x86_64_linux fltQ.ty (.flt .f32) := by
    refine ⟨by decide, ?_, by decide⟩
    intro q h; cases h
  have hd : AbiTyRAt true Target.x86_64_linux dblQ.ty (.flt .f64) := by
    refine ⟨by decide, ?_, by decide⟩
    intro q h; cases h
  have hab : Pw (AbiTyRAt true Target.x86_64_linux) [fltQ.ty, dblQ.ty] [.flt .f32, .flt .f64] := .cons hf (.cons hd .nil)
  exact ⟨fun h => toAbiList_c (vs := [v, w]) hab h, fun h => toAbiList_lc (vs := [v, w]) hab h⟩

/-- A `float` is not compatible with a `double` (C17 6.2.7p1), so
prototypes that differ in them are not compatible (6.7.6.3p15). -/
example {R : Nat → Nat → Bool} {E : C.EnumCmp} : C.tyCompatIn R E fltQ.ty dblQ.ty = false := by
  simp [C.tyCompatIn, fltQ, dblQ, QualType.ty]; decide

/-- **Compatible prototyped function types have one signature at
`true`** (`Common.sigOf?_compatIn`): here `double (double)` with
itself, across units. -/
example {R : Nat → Nat → Bool} {E : C.EnumCmp} : C.funCompatIn R E dblFn dblFn = true ∧
    ∀ {s : Sig}, sigOf? Target.x86_64_linux dblFn true = some s → s = ⟨[.flt .f64], some (.flt .f64)⟩ := by
  have hc : C.funCompatIn R E dblFn dblFn = true := by
    simp [C.funCompatIn, dblFn, dblQ, C.qtCompatIn, C.tyCompatIn, C.paramsCompatIn]
  exact ⟨hc, fun hs => Proof.Common.sigOf?_compatIn Target.x86_64_linux hc rfl rfl hs (by decide)⟩

/-- Prototypes that differ in a parameter's or in the result's floating
kind are not compatible (C17 6.7.6.3p15). -/
example {R : Nat → Nat → Bool} {E : C.EnumCmp} :
    C.funCompatIn R E dblFn (.mk dblQ [fltQ] false true) = false ∧
      C.funCompatIn R E dblFn (.mk fltQ [dblQ] false true) = false := by
  constructor <;> simp [C.funCompatIn, dblFn, dblQ, fltQ, C.qtCompatIn, C.tyCompatIn, C.paramsCompatIn] <;> decide

/-- **A `double` argument becomes the same ABI value in C and in the
target** at `true`, both ways. -/
example {tb : Array Composite} {te : Array EnumInfo} {m m' : C.Mem} {v : C.Val} {as : List C.AbiVal} :
    (C.ToAbiList Target.x86_64_linux tb te m [(dblQ.ty, v)] m' as → Cfg.ToAbiList m [(.flt .f64, v)] m' as) ∧
      (Cfg.ToAbiList m [(.flt .f64, v)] m' as → C.ToAbiList Target.x86_64_linux tb te m [(dblQ.ty, v)] m' as) := by
  have hd : AbiTyRAt true Target.x86_64_linux dblQ.ty (.flt .f64) := by
    refine ⟨by decide, ?_, by decide⟩
    intro q h; cases h
  have hab : Pw (AbiTyRAt true Target.x86_64_linux) [dblQ.ty] [.flt .f64] := .cons hd .nil
  exact ⟨fun h => toAbiList_c (vs := [v]) hab h, fun h => toAbiList_lc (vs := [v]) hab h⟩

/-- **`double (double)` passes `Typed.funTypeOk` at `true` only**, and
`sigOf?` lowers it at `true` only, to a binary64 parameter and result. -/
example : Typed.funTypeOk dblFn true = true ∧ Typed.funTypeOk dblFn false = false ∧
    sigOf? Target.x86_64_linux dblFn true = some ⟨[.flt .f64], some (.flt .f64)⟩ ∧
    sigOf? Target.x86_64_linux dblFn false = none := by decide

/-- **Its result is related at `true`** (`retTyR_of_sig`): a call's
`double` result to the signature's binary64. -/
example : RetTyRAt true Target.x86_64_linux dblFn.ret (some (.flt .f64)) :=
  retTyR_of_sig (sig := ⟨[.flt .f64], some (.flt .f64)⟩) (by decide) (by decide)

/-- And not at `false`: `styOf?` has no floating type there. -/
example : ¬ RetTyRAt false Target.x86_64_linux dblFn.ret (some (.flt .f64)) := by
  rintro (⟨h, -⟩ | ⟨t, ht, h, -⟩)
  · cases h
  · cases ht; exact absurd h (by decide)

/-- **`EntryId` at a parameter received and declared as `double`**:
`C.entryVal` is the identity there. -/
example (p : Param) (hi : p.incoming = dblQ) (hv : p.var.type = dblQ) (x : C.Val) :
    EntryId Target.x86_64_linux p x := by
  unfold EntryId; rw [hi, hv]; cases x <;> rfl

end VerifiedCC.Proof.Lower.StmtAtTests
