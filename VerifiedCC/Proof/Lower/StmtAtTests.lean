/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.StmtAt

/-!
# Tests of the statement simulation at the flag

Regressions for the assembly's PRs, the statement step lemmas, the
calls, the returns, the environment and the code's first statement with
the floats slice (`fl = true`):

- the statement simulation at `true` (`stmtAt_reach`) is about the
  expression match at `true` (`exprMatchAt true`), the relations at
  `true` (`MSAt`, `InvAt true`, `ReachAt true`) and the setting at `true`
  (`SettingAt true`), which supplies the global facts: besides the
  state's match, its invariant and the target's step, it takes no
  separate premise (no `CodeOK` hypothesis); the same theorem is the
  statement simulation at
  `false` (`exprMatch`, `MS`, `Inv`, `Reach`). So are the steps of every
  matched state (`msAt_reach`): at an expression, a return or the
  environment;
- the facts of the expression match at `true` (`exprFactsAt`) take no
  hypothesis: their start, step, code (`exprMatch_codeOK`) and calls
  (`exprMatch_call`) are the flag's;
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
  setting (`zeroH`);
- at the bit level: a mixed `int`, binary32 `-0.0` and binary64 NaN
  argument list becomes one ordered ABI list in C and in the target,
  the memory unchanged, and no other on either side (`toAbiList_c`,
  `toAbiList_lc`); a binary32
  `-0.0` result and a `float` function's missing result (`missingFlt`,
  any 32 bits of class SSE, C17 6.9.1p12) are encoded alike in C and in the
  target (`toAbiRetAt_c`), and bits of class INTEGER are neither; a
  pending `float` call's SSE response resumes its caller with its bits
  in the destination (`Lc.Step.extRet`), an INTEGER one of the same
  width fits no shape (`RetShape`), so it is neither a step nor a
  violation whatever the operations, and an SSE one with bad operations
  is a violation (`Lc.Step.envBad`);
  a mixed callback's arguments fit (`ArgsFit`) and read alike in C and
  in the target (`ofAbiListAt_c`), and a callback made during a pending
  call (`Lc.Step.callIn`) ends its history with the `callIn` event
  (`recordEv`); a mixed `float`, `int`, `double`
  prototype and a compatible one lower to one signature
  (`Common.sigOf?_compatIn`), and `extSigOK_of_extCallOK` is
  instantiated at it;
- a refusal of the target (`.refused`) matches every C state, at the
  index `0` (`MSAt.refused`): `.halted`, which has not gone wrong,
  matches it, so the refusal is matched by no C step (`reach_refused`).
  `.halted` has every invariant (`halted_inv`), and the full relation
  from it at the index `1` through a refusal (`RelAt.refused_step`) keeps
  the log, the invariants and C's state, at the index `0`; at the index
  `0` a refusal is matched by a silent C step (`reach_refused_plus`).
  `RelAt.refused_stmt` applies at a matched statement, whose index is
  positive (`MSAt.stmt_pos`), and at the index `0` the route through
  `MatchedAt.refused` and `RelAt.step` gives a C `Plus`.
-/

namespace VerifiedCC.Proof.Lower.StmtAtTests

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.IR VerifiedCC.Compile VerifiedCC.Compile.Lower VerifiedCC.Proof.Lower
open VerifiedCC VerifiedCC.Sem VerifiedCC.Frontend

/-! ### The statement simulation at `true` -/

example {vo : Bool} {ps us} [Profiles ps] (hS : SettingAt true vo ps us)
    {E log i S K a' stk' m' s k a stk m l t'}
    (hms : MSAt (exprMatchAt true us) ps us true i (.stmt S K a' stk' m') (.stmt s k a stk m))
    (hinv : InvAt true vo ps (.stmt s k a stk m)) (hlr : LcRes (.stmt S K a' stk' m'))
    (h : Lc.Step us E log (.stmt S K a' stk' m') l t') :
    ReachAt true (exprMatchAt true us) ps us E i (.stmt s k a stk m, log) l t' :=
  stmtAt_reach hS hms hinv hlr h

/-- The statement simulation at `false` too, for the expression match at
`false`. -/
example {ps us} [Profiles ps] (hS : Setting ps us) {E log i S K a' stk' m' s k a stk m l t'}
    (hms : MS (exprMatch us) ps us i (.stmt S K a' stk' m') (.stmt s k a stk m))
    (hinv : Inv ps (.stmt s k a stk m)) (hlr : LcRes (.stmt S K a' stk' m'))
    (h : Lc.Step us E log (.stmt S K a' stk' m') l t') :
    Reach (exprMatch us) ps us E i (.stmt s k a stk m, log) l t' :=
  stmtAt_reach hS hms hinv hlr h

example :
    ∃ F : ExprFactsAt true, ∀ ps us, F.EM ps us = exprMatchAt true us :=
  ⟨exprFactsAt true, fun _ _ => rfl⟩

/-- **The steps of every matched state at `true`**: from the setting,
the match, the source invariant, the target's `LcRes` and the target's
step, with no separate `CodeOK` premise. -/
example {vo : Bool} {ps us} [Profiles ps] (hS : SettingAt true vo ps us)
    {E log i t s₁ l t'}
    (hms : MSAt (exprMatchAt true us) ps us true i t s₁) (hinv : InvAt true vo ps s₁) (hlr : LcRes t)
    (h : Lc.Step us E log t l t') :
    ReachAt true (exprMatchAt true us) ps us E i (s₁, log) l t' :=
  msAt_reach hS hms hinv hlr h

/-- The steps of every matched state at `false` too (with `LcRes`). -/
example {ps us} [Profiles ps] (hS : Setting ps us) {E log i t s₁ l t'}
    (hms : MS (exprMatch us) ps us i t s₁) (hinv : Inv ps s₁) (hlr : LcRes t) (h : Lc.Step us E log t l t') :
    Reach (exprMatch us) ps us E i (s₁, log) l t' :=
  msAt_reach hS hms hinv hlr h

/-- **The constructor and dispatch of the last window of a return of a
result in memory** (`MSAt.retMem` at `RetWin.ret`): `msAt_reach` takes
the window's data to `retMemWin_reach`. This checks the constructor's
and the dispatcher's shapes only, and exercises no transition. The
transition itself, with satisfiable premises, is `SimRetMemTests`; under
`UnitsAt` and `InvAt`, with an admitted unit, Quake Q5 PR 4b's
whole-invariant tests. -/
example {vo : Bool} {ps us} [Profiles ps] (hS : SettingAt true vo ps us)
    {E log i l t' bs k a stk m a' stk' P p n al bs' b off mS K mX mL}
    (hinv : InvAt true vo ps (.ret (.agg bs) k a stk m)) (hp : a.resDest = some p)
    (hA : ActRAt true ps us P a a')
    (hn : C.objSize (srcL ps).target ((srcL ps).comps a.unit) ((srcL ps).enums a.unit) a.fn.type.ret.ty = some n)
    (hal : C.objAlign (srcL ps).target ((srcL ps).comps a.unit) ((srcL ps).enums a.unit) a.fn.type.ret.ty = some al)
    (hps : C.PadStore (srcL ps).target ((srcL ps).comps a.unit) ((srcL ps).enums a.unit) a.fn.type.ret.ty bs bs')
    (hst : m.StoreAgg n al p bs' b off mS) (hs : StkRAt (exprMatchAt true us) ps us true stk stk')
    (hdc : DstChain a'.fn.sig.ret stk') (hk : K.scopes = k.scopes) (hef : mS.ExposeFrags bs' mX)
    (hm : C.Mem.MemEq mX mL) (hi : 0 < i) (hlr : LcRes (.ret (.ptr p) K a' stk' mL))
    (h : Lc.Step us E log (.ret (.ptr p) K a' stk' mL) l t') :
    ReachAt true (exprMatchAt true us) ps us E i (.ret (.agg bs) k a stk m, log) l t' :=
  msAt_reach hS (.retMem hp hA hn hal hps hst hs hdc (.ret hk hef hm hi)) hinv hlr h

/-! ### Calls, returns and the environment at `true` -/

/-- The step of a ready call at `true`, from the setting alone. -/
example {vo : Bool} {EM : EMatch} {ps us} [Profiles ps] (hS : SettingAt true vo ps us) {E : C.EnvSpec} : CallHAt true vo EM ps us E := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hms hinv hR h
  exact call_reach hS hms hinv hR h

/-- The calls' readiness at `true`, from the setting alone. -/
example {vo : Bool} {ps us} [Profiles ps] (hS : SettingAt true vo ps us) {E log i dst f sig args K a' stk' m' e c k a stk m}
    (hms : MSAt (exprMatchAt true us) ps us true i (.stmt (.instr (.call dst f sig args)) K a' stk' m')
      (.expr e c k a stk m))
    (hinv : InvAt true vo ps (.expr e c k a stk m)) :
    CallReadyAt ((srcL ps).enums a.unit) true (exprMatchAt true us) ps us E log dst f sig args K a' m' e c k a stk m ∨
      HandoffAt true (exprMatchAt true us) ps us E i (.expr e c k a stk m, log)
        (.stmt (.instr (.call dst f sig args)) K a' stk' m') :=
  exprMatch_call hS hms hinv

/-- A return's step at `true`, from the setting. -/
example {vo : Bool} {ps us} [Profiles ps] (hS : SettingAt true vo ps us)
    {E log i v k a stk m K a' stk' m' l t'}
    (hms : MSAt (exprMatchAt true us) ps us true i (.ret v K a' stk' m') (.ret v k a stk m))
    (hinv : InvAt true vo ps (.ret v k a stk m)) (hlr : LcRes (.ret v K a' stk' m'))
    (h : Lc.Step us E log (.ret v K a' stk' m') l t') :
    MatchedAt (exprMatchAt true us) ps us true vo E log (.ret v k a stk m) l t' :=
  ret_step hS.units hS.novol hS.autoNoVol hS.rets (exprMatch_resumesInt us) hms hinv hlr h

/-- A return's step at `vol := true`: `ret_step` from unit typing,
invariant and result at the volatile flag, none of them from the
setting's flags-off typing. `hAN` (`AutoNoVol`: no parameter and no
automatic object has a volatile subobject, so the example does not apply
to a unit with volatile locals) is read only at the volatile entry steps
of `statePT_step` (labels 17–19), for its parameter consequence
(`def_noVolParam`), until c-2a-iii-2d. -/
example {ps us} [Profiles ps] (hU : Progress.UnitsAt ⟨true, true, false⟩ (srcL ps)) (hV : ObjsVolOK ps)
    (hAN : ∀ P ∈ (srcL ps).units, Progress.AutoNoVol (srcL ps).target P) (hR : RetsOKAt true ps)
    {E log i v k a stk m K a' stk' m' l t'}
    (hms : MSAt (exprMatchAt true us) ps us true i (.ret v K a' stk' m') (.ret v k a stk m))
    (hinv : InvAt true true ps (.ret v k a stk m)) (hlr : LcRes (.ret v K a' stk' m'))
    (h : Lc.Step us E log (.ret v K a' stk' m') l t') :
    MatchedAt (exprMatchAt true us) ps us true true E log (.ret v k a stk m) l t' :=
  ret_step hU hV hAN hR (exprMatch_resumesInt us) hms hinv hlr h

/-- The target's progress at `vol := true`: `rel_progress` from the
return facts and code legality, with no setting (so no flags-off typing
or lowering) and no units' facts (a result object at a return is
covered, `MSAt.retMem`). -/
example {ps us} [Profiles ps] (hR : RetsOKAt true ps)
    (hcode : ∀ {P X e c k a m mL code B a'}, ActRAt true ps us P a a' →
      X.E = (funcCtx Target.x86_64_linux P a.body).E → (exprMatchAt true us).cur X e c k a m mL code B a' →
      CodeOK a'.fn code B)
    {E i t s} (h : RelAt (exprMatchAt true us) ps us true true E i t s) (hf : ¬ (Lc.lts us E).final t) :
    SilentBad (C.openLTS (srcL ps) E) s ∨ (∃ s', Star (C.openLTS (srcL ps) E) s [] s' ∧ (C.openLTS (srcL ps) E).Stuck s') ∨
      (Lc.lts us E).fault t ∨ (Lc.lts us E).trap t ∨ ∃ l t', (Lc.lts us E).step t l t' :=
  rel_progress hR hcode h hf

/-- The environment's step at `true`, from the setting. -/
example {vo : Bool} {ps us} [Profiles ps] (hS : SettingAt true vo ps us)
    {E log i stk m stk' m' l t'}
    (hms : MSAt (exprMatchAt true us) ps us true i (.wait stk' m') (.wait stk m)) (hinv : InvAt true vo ps (.wait stk m))
    (hlr : LcRes (.wait stk' m'))
    (h : Lc.Step us E log (.wait stk' m') l t') : MatchedAt (exprMatchAt true us) ps us true vo E log (.wait stk m) l t' :=
  wait_step hS.units hS.novol hS.autoNoVol hS.lower hS.defs (exprMatch_resumesExt us) hms hinv hlr h

/-- The zero initialisations at `true`, from the setting alone. -/
example {vo : Bool} {ps us} [Profiles ps] (hS : SettingAt true vo ps us) {E : C.EnvSpec} : ZeroHAt true vo ps us E :=
  zeroH hS

/-! ### A floating initialiser -/

/-- An unqualified `double`. -/
def dblQ : QualType := .mk (.float .double) {} none

/-- **A `double`'s type lowers at the flag only**, to binary64. -/
example {es : Array EnumInfo} : styOf? es Target.x86_64_linux dblQ.ty true = some (.flt .f64) ∧
    styOf? es Target.x86_64_linux dblQ.ty false = none := ⟨rfl, rfl⟩

/-- **A `double` subobject is one an initialiser's step matches at the
flag**, and it is not a structure or union. -/
example {es : Array EnumInfo} : initTy es true dblQ = true ∧ ∀ c, dblQ.ty ≠ .composite c :=
  have h : initTy es true dblQ = true := by simp [initTy, dblQ, VerifiedCC.Frontend.Slice.QualType.flt?, VerifiedCC.Frontend.Slice.sliceQuals]
  ⟨h, initTy_notComp h⟩

/-- An initialiser's step at `true` takes the `styOf?` at `true` of the
subobject: a `double` subobject's lowered store is one it covers. -/
example {vo : Bool} {ps : List Program} [Profiles ps] {us : List Lc.Unit} {E : C.EnvSpec} (F : ExprFactsAt true)
    (hS : SettingAt true vo ps us) (hcall : CallHAt true vo (F.EM ps us) ps us E) {n : Nat}
    (IH : StmtIHAt true vo (F.EM ps us) ps us E n)
    {log i S K a' stk' m' b ty path ex rest k a stk m l t' P X s n₀ off al code v n₁ co addr n₂ sts n₃ L B}
    (hA : ActRAt true ps us P a a') (hX : X.E = (funcCtx Target.x86_64_linux P a.body).E)
    (hV : X.vars = funcVars a.body) (hT : X.E.T = Target.x86_64_linux)
    (hb : (a'.ctx us).slot s = some b) (hsub : C.subobject X.E.T X.E.P.composites X.E.P.enums ty path.toList = some (off, dblQ))
    (hal : C.alignOf X.E.T X.E.P.enums dblQ.ty = some al)
    (hl : LowRAt X.E true ex n₀ code (some ⟨.flt .f64, v⟩) n₁) (ho : OffR (.slot s) off n₁ co addr n₂)
    (his : LowIsAt true X s ty rest n₂ sts n₃) (hk : LowKAt true X k L B)
    (hc : cfg S K = ((seqList (code ++ co ++ [.instr (.init addr v al)]) :: sts).flatMap flatS ++ L, B))
    (hm : C.Mem.MemEq m m') (hi : meas S K ≤ i) (hstk : StkRAt (F.EM ps us) ps us true stk stk')
    (hd : DstChain a'.fn.sig.ret stk')
    (hlt : CMeas (.stmt .null (.initRest b ty (.store path ex :: rest) k) a stk m) ≤ n)
    (hinv : InvAt true vo ps (.stmt .null (.initRest b ty (.store path ex :: rest) k) a stk m))
    (hlr : LcRes (.stmt S K a' stk' m')) (h : Lc.Step us E log (.stmt S K a' stk' m') l t') :
    ReachAt true (F.EM ps us) ps us E i (.stmt .null (.initRest b ty (.store path ex :: rest) k) a stk m, log) l t' :=
  initStore_init F hS hcall IH hA hX hV hb hsub (by rw [hT]; rfl) hal hl ho his hk hc hm hi hstk hd hlt hinv hlr h

/-! ### A ready call at `true` -/

/-- **A ready call at `true` relates its arguments at `true` and takes its
signature from `sigOf?` at `true`** (its trailing arguments' C types
aside, `Sig.vaTys`). -/
example {es : Array EnumInfo} {EM : EMatch} {ps : List Program} [Profiles ps] {us : List Lc.Unit} {E : C.EnvSpec} {log dst f sig args K a' m'
      e c k a stk m}
    (h : CallReadyAt es true EM ps us E log dst f sig args K a' m' e c k a stk m)
    (hb : ¬ SilentBad (C.openLTS (srcL ps) E) (.expr e c k a stk m, log)) :
    ∃ (tys : List CType) (fty : FunType) (cargs : Array Ast.Expr),
      Pw (AbiTyRAt es true Target.x86_64_linux) tys (args.map (·.1)) ∧
      sigOf? es Target.x86_64_linux (Frontend.Slice.callType fty cargs) true = some { sig with vaTys := [], va := false } := by
  rcases h with h | ⟨-, -, -, cargs, fty, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hpw, -, hsig, -⟩
  · exact absurd h hb
  · exact ⟨_, fty, cargs, hpw, hsig⟩

/-- A `double` argument is related at `true` only. -/
example {es : Array EnumInfo} : AbiTyRAt es true Target.x86_64_linux dblQ.ty (.flt .f64) ∧
    ¬ AbiTyRAt es false Target.x86_64_linux dblQ.ty (.flt .f64) := by
  exact ⟨⟨rfl, by decide⟩, fun h => nomatch h.1⟩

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
  have hf : AbiTyRAt te true Target.x86_64_linux fltQ.ty (.flt .f32) := by
    exact ⟨rfl, by decide⟩
  have hd : AbiTyRAt te true Target.x86_64_linux dblQ.ty (.flt .f64) := by
    exact ⟨rfl, by decide⟩
  have hab : Pw (AbiTyRAt te true Target.x86_64_linux) [fltQ.ty, dblQ.ty] [.flt .f32, .flt .f64] := .cons hf (.cons hd .nil)
  exact ⟨fun h => toAbiList_c (vs := [v, w]) hab h, fun h => toAbiList_lc (vs := [v, w]) hab h⟩

/-- A `float` is not compatible with a `double` (C17 6.2.7p1), so
prototypes that differ in them are not compatible (6.7.6.3p15). -/
example {R : Nat → Nat → Bool} {E : C.EnumCmp} : C.tyCompatIn R E fltQ.ty dblQ.ty = false := by
  simp [C.tyCompatIn, fltQ, dblQ, QualType.ty]; decide

/-- **Compatible prototyped function types have one signature at
`true`** (`Common.sigOf?_compatWithin`): here `double (double)` with
itself, within a unit. -/
example {es : Array EnumInfo} {R : Nat → Nat → Bool} : C.funCompatIn R (C.EnumCmp.within es) dblFn dblFn = true ∧
    ∀ {s : Sig}, sigOf? es Target.x86_64_linux dblFn true = some s → s = { params := [.flt .f64], ret := some (.flt .f64), fnParams := [false] } := by
  have hc : C.funCompatIn R (C.EnumCmp.within es) dblFn dblFn = true := by
    simp [C.funCompatIn, dblFn, dblQ, C.qtCompatIn, C.tyCompatIn, C.paramsCompatIn]
  exact ⟨hc, fun hs => Proof.Common.sigOf?_compatWithin Target.x86_64_linux hc rfl rfl hs rfl⟩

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
  have hd : AbiTyRAt te true Target.x86_64_linux dblQ.ty (.flt .f64) := by
    exact ⟨rfl, by decide⟩
  have hab : Pw (AbiTyRAt te true Target.x86_64_linux) [dblQ.ty] [.flt .f64] := .cons hd .nil
  exact ⟨fun h => toAbiList_c (vs := [v]) hab h, fun h => toAbiList_lc (vs := [v]) hab h⟩

/-- **`double (double)` passes `Typed.funTypeOk` at `true` only**, and
`sigOf?` lowers it at `true` only, to a binary64 parameter and result. -/
example : Typed.funTypeOk #[] dblFn true = true ∧ Typed.funTypeOk #[] dblFn false = false ∧
    sigOf? #[] Target.x86_64_linux dblFn true = some { params := [.flt .f64], ret := some (.flt .f64), fnParams := [false] } ∧
    sigOf? #[] Target.x86_64_linux dblFn false = none := by decide

/-- `const double (const float)`: a prototype whose AST keeps the
qualifiers of its result and parameter. The pinned frontend strips a
top-level result qualifier (C17 6.7.6.3p15 compares the unqualified
types), so no C source reaches this case; the lowering takes it as
written. -/
def cdFn : FunType := .mk (.mk (.float .double) { const := true } none) [.mk (.float .float) { const := true } none] false true

/-- **A qualified floating result and parameter are admitted and lowered
as the unqualified ones** (#870; Codex #1016 round 5): `Typed.funTypeOk`
at `true` only, the call's unqualified `double` result matches
(`retMatches`), and `sigOf?` gives the SSE signature of `double (float)`,
whose result is related at `true` (`retTyR_of_sig`). -/
example : Typed.funTypeOk #[] cdFn true = true ∧ Typed.funTypeOk #[] cdFn false = false ∧
    Typed.retMatches #[] cdFn dblQ true = true ∧
    sigOf? #[] Target.x86_64_linux cdFn true = some { params := [.flt .f32], ret := some (.flt .f64), fnParams := [false] } ∧
    sigOf? #[] Target.x86_64_linux cdFn false = none := by decide

example : RetTyRAt #[] true Target.x86_64_linux cdFn.ret (some (.flt .f64)) :=
  retTyR_of_sig (vo := false) (sig := { params := [.flt .f32], ret := some (.flt .f64), fnParams := [false] }) (by decide)
    (by decide)

/-- **Its result is related at `true`** (`retTyR_of_sig`): a call's
`double` result to the signature's binary64. -/
example : RetTyRAt #[] true Target.x86_64_linux dblFn.ret (some (.flt .f64)) :=
  retTyR_of_sig (vo := false) (sig := { params := [.flt .f64], ret := some (.flt .f64), fnParams := [false] }) (by decide)
    (by decide)

/-- And not at `false`: `styOf?` has no floating type there. -/
example {es : Array EnumInfo} : ¬ RetTyRAt es false Target.x86_64_linux dblFn.ret (some (.flt .f64)) := by
  rintro (⟨h, -⟩ | ⟨t, ht, h, -⟩)
  · cases h
  · cases ht; exact nomatch h

/-- **`EntryId` at a parameter received and declared as `double`**:
`C.entryVal` is the identity there. -/
example (p : Param) (hi : p.incoming = dblQ) (hv : p.var.type = dblQ) (x : C.Val) :
    EntryId Target.x86_64_linux #[] p x := by
  unfold EntryId; rw [hi, hv]; cases x <;> rfl

/-! ### Mixed argument lists, returns and responses at the bit level -/

/-- The bits of binary32 `-0.0` and of a binary64 quiet NaN with a
payload. -/
def negZero32 : BitVec 32 := 0x80000000
def nanPay64 : BitVec 64 := 0x7ff8000000000123

/-- `int`, `float`, `double`: the C argument list, its lowered types and
the ABI values both sides give it. -/
def mixC : List (CType × C.Val) := [(.int .int, .int (-7)), (fltQ.ty, .f32 negZero32), (dblQ.ty, .f64 nanPay64)]
def mixLc : List (Sty × C.Val) := [(.int .b32 true, .int (-7)), (.flt .f32, .f32 negZero32), (.flt .f64, .f64 nanPay64)]
def mixAbi : List C.AbiVal := [.mk 32 (BitVec.ofInt 32 (-7)), .sse 32 negZero32, .sse 64 nanPay64]
/-- The ABI types `Lc` reads them at: none is a pointer to a function. -/
def mixAbiTy : List AbiTy := [⟨.int .b32 true, false⟩, ⟨.flt .f32, false⟩, ⟨.flt .f64, false⟩]

theorem mix_abiOfs : abiOfs (mixC.map (·.1)) (mixLc.map (·.1)) = mixAbiTy := rfl

theorem mix_abiTy {es : Array EnumInfo} : Pw (AbiTyRAt es true Target.x86_64_linux) (mixC.map (·.1)) (mixLc.map (·.1)) :=
  .cons ⟨rfl, by decide⟩ (.cons ⟨rfl, by decide⟩ (.cons ⟨rfl, by decide⟩ .nil))

/-- **A mixed `int`, binary32 `-0.0`, binary64 NaN argument list** becomes
the same ordered ABI list in C and in the target at `true`, the floating
values' exact bits (a NaN keeps its payload, a zero its sign) of class
SSE and the integer INTEGER, with the memory unchanged on both sides;
neither side gives another, and the bridges (`toAbiList_c`,
`toAbiList_lc`) carry each over. -/
example {tb : Array Composite} {te : Array EnumInfo} {m : C.Mem} :
    C.ToAbiList Target.x86_64_linux tb te m mixC m mixAbi ∧ Cfg.ToAbiList m mixLc m mixAbi ∧
      (∀ {m' as}, C.ToAbiList Target.x86_64_linux tb te m mixC m' as → m' = m ∧ as = mixAbi ∧
        Cfg.ToAbiList m mixLc m' as) ∧
      (∀ {m' as}, Cfg.ToAbiList m mixLc m' as → m' = m ∧ as = mixAbi ∧
        C.ToAbiList Target.x86_64_linux tb te m mixC m' as) := by
  have hc : C.ToAbiList Target.x86_64_linux tb te m mixC m mixAbi :=
    .cons (.int (n := 4) rfl) (.cons (.f32 (by decide)) (.cons (.f64 (by decide)) .nil))
  refine ⟨hc, .cons .int (.cons .f32 (.cons .f64 .nil)), fun {m' as} h => ?_, fun {m' as} h => ?_⟩
  rotate_left
  · have hl := toAbiList_lc (tb := tb) (te := te) (vs := mixLc.map (·.2)) mix_abiTy h
    refine ⟨?_, ?_, hl⟩ <;>
    · rcases h with _ | ⟨h1, h⟩; rcases h with _ | ⟨h2, h⟩; rcases h with _ | ⟨h3, h⟩; cases h
      cases h1; cases h2; cases h3; rfl
  have hl := toAbiList_c (vs := mixC.map (·.2)) mix_abiTy h
  refine ⟨?_, ?_, hl⟩ <;>
  · rcases h with _ | ⟨h1, h⟩; rcases h with _ | ⟨h2, h⟩; rcases h with _ | ⟨h3, h⟩; cases h
    cases h1 with | int hn => ?_
    cases h2
    cases h3
    simp only [C.scalarSize] at hn
    first | rfl | (cases hn; rfl)

/-- The integer is INTEGER: a binary32 SSE value of the same width in its
place is no ABI value of an `int`, so C relates no such list. -/
example {tb : Array Composite} {te : Array EnumInfo} {m m' : C.Mem} :
    ¬ C.ToAbiList Target.x86_64_linux tb te m mixC m' [.sse 32 (BitVec.ofInt 32 (-7)), .sse 32 negZero32, .sse 64 nanPay64] := by
  intro h
  rcases h with _ | ⟨h1, -⟩
  cases h1

/-- **A binary32 `-0.0` result's ABI encoding**: as SSE with its sign,
in C and in the target at `true` (`toAbiRetAt_c`). This checks the
encoding relation (`ToAbiRet`), not a `retOut` transition. -/
example {ps : List Program} [Profiles ps] {tb : Array Composite} {te : Array EnumInfo} {m : C.Mem} :
    C.ToAbiRet (srcL ps) tb te m fltQ.ty (.f32 negZero32) m (some (.sse 32 negZero32)) ∧
      Cfg.ToAbiRet m (some (.flt .f32)) (.f32 negZero32) m (some (.sse 32 negZero32)) := by
  have hc : C.ToAbiRet (srcL ps) tb te m fltQ.ty (.f32 negZero32) m (some (.sse 32 negZero32)) := .val (.f32 rfl)
  exact ⟨hc, toAbiRetAt_c (fl := true) (rt := fltQ) (.inr ⟨_, rfl, rfl, by decide⟩) hc⟩

/-- **The ABI encoding of a `float` function's missing result** (the
`.void` its closing brace returns, a result the caller must not use,
C17 6.9.1p12): any 32 bits of class SSE (`missingFlt`), in C and in the
target, for every payload `a`; bits of class INTEGER are no such
result. This checks the encoding relation (`ToAbiRet`), not the
fallthrough transition. -/
example {ps : List Program} [Profiles ps] {tb : Array Composite} {te : Array EnumInfo} {m : C.Mem} (a : BitVec 32) :
    C.ToAbiRet (srcL ps) tb te m fltQ.ty .void m (some (.sse 32 a)) ∧
      Cfg.ToAbiRet m (some (.flt .f32)) .void m (some (.sse 32 a)) ∧
      ¬ Cfg.ToAbiRet m (some (.flt .f32)) .void m (some (.mk 32 a)) ∧
      ¬ C.ToAbiRet (srcL ps) tb te m fltQ.ty .void m (some (.mk 32 a)) := by
  have hc : C.ToAbiRet (srcL ps) tb te m fltQ.ty .void m (some (.sse 32 a)) :=
    .missingFlt (k := .float) (f := .f32) rfl
  refine ⟨hc, toAbiRetAt_c (fl := true) (rt := fltQ) (.inr ⟨_, rfl, rfl, by decide⟩) hc,
    fun h => ?_, fun h => ?_⟩
  · cases h with
    | val h => cases h
    | missing h => cases h
  · cases h with
    | val h => cases h
    | missing _ hw => cases hw

/-- **A pending `float` call's result**: an SSE value of 32 bits fits
and resumes the caller with its bits in the call's destination temporary
`x` (`Lc.Step.extRet`). The history of the call is not empty here. -/
example {us : List Lc.Unit} {E : C.EnvSpec} {log : List C.Event} {f : String} {args : List C.AbiVal} {ev : C.Event}
    {x : ATemp} {k : Lc.Cont} {a : Lc.Act} {stk : List Lc.Frame} {m m₁ : C.Mem} {ops} (b : BitVec 32)
    (hops : m.EnvOps (E.area log) ops m₁) (hbr : ¬ C.RetBreach log m₁) :
    Lc.Step us E log (.wait (.pending f args [ev] (some ⟨.flt .f32, false⟩) (some x) k a :: stk) m)
        (some (.extRet (some (.sse 32 b)) ops)) (.stmt .skip k { a with temps := a.temps.set x (.f32 b) } stk m₁.popView) ∧
      Lc.RetShape (.pending f args [ev] (some ⟨.flt .f32, false⟩) (some x) k a :: stk) (some (.sse 32 b)) :=
  ⟨.extRet hops (.val .f32) hbr, by simp [Lc.RetShape, Cfg.RetFits, Cfg.shapeOf, C.AbiVal.shape]⟩

/-- **An INTEGER response of the same width to a pending `float` call**
does not fit (`RetShape`), whatever the environment's operations, so it
is neither an environment violation nor any step; an SSE response with
bad operations (`EnvBadOps`) is a violation (`Lc.Step.envBad`). -/
example {us : List Lc.Unit} {E : C.EnvSpec} {log : List C.Event} {f : String} {args : List C.AbiVal} {ev : C.Event}
    {dst : Option ATemp} {k : Lc.Cont} {a : Lc.Act} {stk : List Lc.Frame} {m : C.Mem} {ops} (b : BitVec 32) :
    ¬ Lc.RetShape (.pending f args [ev] (some ⟨.flt .f32, false⟩) dst k a :: stk) (some (.mk 32 b)) ∧
      ¬ Lc.EnvViolation us E log (.pending f args [ev] (some ⟨.flt .f32, false⟩) dst k a :: stk) m (.extRet (some (.mk 32 b)) ops) ∧
      (∀ s', ¬ Lc.Step us E log (.wait (.pending f args [ev] (some ⟨.flt .f32, false⟩) dst k a :: stk) m)
        (some (.extRet (some (.mk 32 b)) ops)) s') ∧
      (m.EnvBadOps (E.area log) ops → Lc.Step us E log (.wait (.pending f args [ev] (some ⟨.flt .f32, false⟩) dst k a :: stk) m)
        (some (.extRet (some (.sse 32 b)) ops)) .envWrong) := by
  have hno : ¬ Lc.RetShape (.pending f args [ev] (some ⟨.flt .f32, false⟩) dst k a :: stk) (some (.mk 32 b)) := by
    simp [Lc.RetShape, Cfg.RetFits, Cfg.shapeOf, C.AbiVal.shape]
  refine ⟨hno, fun h => hno h.1, fun s' h => ?_, fun hbad => .envBad ⟨by simp [Lc.RetShape, Cfg.RetFits, Cfg.shapeOf,
    C.AbiVal.shape], .inl hbad⟩⟩
  cases h with
  | extRet _ hr => cases hr with | val hr => cases hr
  | envBad hv => exact hno hv.1

/-- **A callback with mixed INTEGER and SSE arguments**: an `int`, a
binary32 `-0.0` and a binary64 NaN fit `(int, float, double)`
(`ArgsFit`), and read as those values, bits unchanged, in C and in the
target (`ofAbiListAt_c`), the target reading no others (the NaN keeps
its payload); with the binary32 value as INTEGER they do not fit. The
transition-level shape rule of a call in (`CallInShape` in
`EnvViolation`) is not exercised here. -/
example {m : C.Mem} {tb : Array Composite} {te : Array EnumInfo} :
    Cfg.ArgsFit (mixLc.map (·.1)) mixAbi ∧
      ¬ Cfg.ArgsFit (mixLc.map (·.1)) [.mk 32 (BitVec.ofInt 32 (-7)), .mk 32 negZero32, .sse 64 nanPay64] ∧
      Cfg.OfAbiList m mixAbiTy mixAbi m (mixLc.map (·.2)) ∧
      C.OfAbiList Target.x86_64_linux tb te m (mixC.map (·.1)) mixAbi m (mixC.map (·.2)) ∧
      (∀ {m' vs}, Cfg.OfAbiList m mixAbiTy mixAbi m' vs → m' = m ∧ vs = mixLc.map (·.2)) := by
  have hc : C.OfAbiList Target.x86_64_linux tb te m (mixC.map (·.1)) mixAbi m (mixC.map (·.2)) :=
    .cons (.int (n := 4) (by decide) (by decide) rfl) (.cons (.f32 rfl) (.cons (.f64 rfl) .nil))
  refine ⟨by decide, by decide, mix_abiOfs ▸ ofAbiListAt_c mix_abiTy hc, hc, fun {m' vs} h => ?_⟩
  rcases h with _ | ⟨h1, h⟩; rcases h with _ | ⟨h2, h⟩; rcases h with _ | ⟨h3, h⟩; cases h
  cases h1; cases h2; cases h3
  exact ⟨rfl, by decide⟩

/-- **The callback, during a pending call**: a function of the units at
`fa` with parameters `(int, float, double)` is called in with the mixed
arguments (`Lc.Step.callIn`), and the new pending frame's history ends
with that `callIn` event (`recordEv`). -/
example {us : List Lc.Unit} {E : C.EnvSpec} {log : List C.Event} {f : String} {args : List C.AbiVal} {ev : C.Event}
    {rt : Option AbiTy} {dst : Option ATemp} {k : Lc.Cont} {a : Lc.Act} {stk : List Lc.Frame} {m m₁ m₃ : C.Mem}
    {fa u : Nat} {fn : Lc.Func} {ops} {σ' bs}
    (ht : Lc.CallInTarget us m₁ fa u fn) (hops : m.EnvOps (E.area log) ops m₁)
    (hp : fn.abiParams = mixAbiTy)
    (hb : BindParams fn.slots (fn.tables.declTy u) (fun _ => none) m₁ fn.params (fn.slotArgs (mixLc.map (·.2))) σ' m₃ bs) :
    Lc.Step us E log (.wait (.pending f args [ev] rt dst k a :: stk) m) (some (.callIn fa mixAbi ops 0 0))
      (.stmt fn.body (.scope bs .stop) { Lc.Act.start u fn (mixLc.map (·.2)) with slots := σ' }
        (.pending f args [ev, .callIn fa mixAbi ops 0 0] rt dst k a :: stk) m₃) := by
  have hl : Cfg.OfAbiList m₁ fn.abiParams mixAbi m₁ (mixLc.map (·.2)) := by
    rw [hp, ← mix_abiOfs]
    exact ofAbiListAt_c (tb := #[]) (te := #[]) mix_abiTy
      (.cons (.int (n := 4) (by decide) (by decide) (by decide)) (.cons (.f32 rfl) (.cons (.f64 rfl) .nil)))
  exact .callIn trivial ht hops hl hb (C.Mem.not_envMeets_zero _ _)

/-- `double h(float, int, double)`, and the same type with its `int`
parameter `const` (a parameter's top-level qualifiers are ignored when
the compatibility and the composite type of function types are
determined, C17 6.7.6.3p15). -/
def mixFn : FunType := .mk dblQ [fltQ, .mk (.int .int) {} none, dblQ] false true
def mixFnC : FunType := .mk dblQ [fltQ, .mk (.int .int) { const := true } none, dblQ] false true

/-- **Cross-unit signature agreement with mixed `float`, `int`, `double`
parameters**: the two declarations are compatible, and both lower at
`true` to one signature (`Common.sigOf?_compatIn`); with `double` in
place of the prototyped `float` parameter they are not compatible
(6.7.6.3p15). -/
example {R : Nat → Nat → Bool} {E : C.EnumCmp} :
    C.funCompatIn R E mixFn mixFnC = true ∧
      sigOf? #[] Target.x86_64_linux mixFn true = some { params := [.flt .f32, .int .b32 true, .flt .f64], ret := some (.flt .f64), fnParams := [false, false, false] } ∧
      sigOf? #[] Target.x86_64_linux mixFnC true = some { params := [.flt .f32, .int .b32 true, .flt .f64], ret := some (.flt .f64), fnParams := [false, false, false] } ∧
      (∀ {s s' : Sig}, sigOf? #[] Target.x86_64_linux mixFn true = some s → sigOf? #[] Target.x86_64_linux mixFnC true = some s' →
        s = s') ∧
      C.funCompatIn R E mixFn (.mk dblQ [dblQ, .mk (.int .int) {} none, dblQ] false true) = false := by
  have hc : C.funCompatIn R E mixFn mixFnC = true := by
    simp [C.funCompatIn, mixFn, mixFnC, dblQ, fltQ, C.qtCompatIn, C.tyCompatIn, C.paramsCompatIn]
  have hcw : C.funCompatIn R (C.EnumCmp.within #[]) mixFn mixFnC = true := by
    simp [C.funCompatIn, mixFn, mixFnC, dblQ, fltQ, C.qtCompatIn, C.tyCompatIn, C.paramsCompatIn]
  refine ⟨hc, by decide, by decide, fun hs hs' => Proof.Common.sigOf?_compatWithin Target.x86_64_linux hcw rfl rfl hs hs', ?_⟩
  simp [C.funCompatIn, mixFn, dblQ, fltQ, C.qtCompatIn, C.tyCompatIn, C.paramsCompatIn]; decide

/-- **The external declaration check** (`Common.extSigOK_of_extCallOK`)
instantiated at the mixed signature: this checks the theorem's statement
at `double (float, int, double)` and `true`, with C's check of the call
(`C.ExtCallOK`) and the lowered declarations' provenance (`hd`) as
premises. `ClosedAtTests` checks a concrete lowered unit's declarations
of an external `g` against its call's signature. -/
example {L : C.Linked} {E : C.EnvSpec} {m : C.Mem} {u : Nat} {argTys : List CType} {vs : List C.Val} {h' : Nat}
    {t : FunType} {knr : Bool} (h : C.ExtCallOK L E m u "h" mixFn argTys vs h' t knr)
    (decls : List (List Lc.FuncDecl))
    (hd : ∀ ds ∈ decls, ∀ d ∈ ds, d.name = { name := "h", internal := false } →
      ∃ x ∈ L.funDecls ⟨none, "h"⟩, (x.2.type.prototyped = true ∨ x.2.type.params = []) ∧
        sigOf? (L.enums x.1) Target.x86_64_linux x.2.type true = some d.sig ∧ d.variadic = declVariadic x.2.type)
    (hes : L.enums u = #[]) :
    Lc.ExtSigOK decls "h" { params := [.flt .f32, .int .b32 true, .flt .f64], ret := some (.flt .f64), fnParams := [false, false, false] } :=
  Proof.Common.extSigOK_of_extCallOK (fl := true) Target.x86_64_linux h (args := #[]) (.inl rfl) (by decide)
    (fun _ => rfl) (fun _ => rfl) decls hd hes

/-! ### A refusal of the target -/

/-- **A refusal of the target is matched by a C state that has neither
refused nor gone wrong**: `.halted`, which has no step, is not
`SilentBad`, and matches `.refused` at the index `0` (`MSAt.refused`, at
every C state), and `reach_refused` gives the stutter at the index `1`
(`ReachAt`): the stutter is not one through C's going wrong. This checks
`MSAt` and `ReachAt` only; the examples below check the full relation
(`RelAt.refused_step`) and the index-`0` route. -/
example {ps : List Program} [Profiles ps] {us : List Lc.Unit} {EM : EMatch} {E : C.EnvSpec} {log : List C.Event} :
    ¬ SilentBad (C.openLTS (srcL ps) E) (.halted, log) ∧
      ReachAt true EM ps us E 1 (.halted, log) none .refused ∧ MSAt EM ps us true 0 .refused .halted := by
  refine ⟨?_, reach_refused Nat.one_pos, .refused⟩
  rintro ⟨s', hs, hb⟩
  have hst : ∀ {t tr u}, Star (C.openLTS (srcL ps) E) t tr u → t = (.halted, log) → u = t := by
    intro t tr u h
    induction h with
    | refl => intro _; rfl
    | step h _ _ => intro he; subst he; obtain ⟨h, -⟩ := h; cases h
  rw [hst hs rfl] at hb
  rcases hb with h | h <;> exact h

/-- `.halted` has every invariant, given a well-formed linked source:
it has no memory, no activation and no expression. -/
theorem halted_inv {ps : List Program} [Profiles ps] {vo : Bool} (hwf : (srcL ps).WF) : InvAt true vo ps .halted where
  sinv := by simp [Progress.SInvAt]
  pos := by simp [memOf]
  acts := by simp [ActsOK]
  typed := by simp [TInvAt]
  objs := by simp [StateObjs]
  funs := by simp [memOf]
  vdecl := by simp [memOf]
  globalTys := by simp [memOf]
  volSyms := by simp [memOf]
  desig := by simp [StateDesig]
  paths := by simp [StatePT]
  wf := hwf
  expAddr := by simp [memOf]
  resDests := by simp [memOf]
  intRes := trivial
  localTys := by simp [StateLocalTys]

/-- C's `.halted` takes no step: every run from it stays there. -/
theorem halted_star {ps : List Program} [Profiles ps] {E : C.EnvSpec} {log : List C.Event} {tr : List C.Event}
    {u : C.State × List C.Event} (h : Star (C.openLTS (srcL ps) E) (.halted, log) tr u) : u = (.halted, log) := by
  have hst : ∀ {t tr u}, Star (C.openLTS (srcL ps) E) t tr u → t = (.halted, log) → u = t := by
    intro t tr u h
    induction h with
    | refl => intro _; rfl
    | step h _ _ => intro he; subst he; obtain ⟨h, -⟩ := h; cases h
  exact hst h rfl

/-- ... and no step at all. -/
theorem halted_plus {ps : List Program} [Profiles ps] {E : C.EnvSpec} {log : List C.Event} {tr : List C.Event}
    {u : C.State × List C.Event} (h : Plus (C.openLTS (srcL ps) E) (.halted, log) tr u) : False := by
  have hst : ∀ {t tr u}, Plus (C.openLTS (srcL ps) E) t tr u → t = (.halted, log) → False := by
    intro t tr u h
    cases h with
    | step h _ => intro he; subst he; obtain ⟨h, -⟩ := h; cases h
  exact hst h rfl

/-- **The relation helper of a refusal at a positive index**
(`RelAt.refused_step`, which takes no target step premise): the full
relation from the target's `.halted` to C's `.halted`, with its
invariants, at the index `1`, gives one at `.refused`. It keeps the log,
C stays at `.halted`, the index drops to `0`, and the match is the
invariant-bearing one, not `SilentBad`. -/
example {ps : List Program} [Profiles ps] {us : List Lc.Unit} {EM : EMatch} {E : C.EnvSpec} {vo : Bool}
    {log : List C.Event} (hwf : (srcL ps).WF) :
    ∃ i' s', RelAt EM ps us true vo E i' (.refused, log) s' ∧ s' = (.halted, log) ∧ i' = 0 ∧
      ∃ s₁, Star (C.openLTS (srcL ps) E) s' [] (s₁, s'.2) ∧ MSAt EM ps us true 0 .refused s₁ ∧ InvAt true vo ps s₁ := by
  have hrel : RelAt EM ps us true vo E 1 (.halted, log) (.halted, log) :=
    ⟨rfl, .inr ⟨.halted, .refl _, .halted, halted_inv hwf, trivial⟩⟩
  obtain ⟨i', s', hr, hrun⟩ := RelAt.refused_step hrel Nat.one_pos
  have hs' : s' = (.halted, log) := by
    rcases hrun with h | ⟨h, -⟩
    · exact (halted_plus h).elim
    · exact halted_star h
  subst hs'
  have hi' : i' = 0 := by
    rcases hrun with h | ⟨-, h⟩
    · exact (halted_plus h).elim
    · omega
  subst hi'
  obtain ⟨-, hb | ⟨s₁, hs, hms, hinv, -⟩⟩ := hr
  · obtain ⟨s'', hs, hb⟩ := hb
    rw [halted_star hs] at hb
    rcases hb with h | h <;> exact h.elim
  · exact ⟨0, _, ⟨rfl, .inr ⟨s₁, hs, hms, hinv, trivial⟩⟩, rfl, rfl, s₁, hs, hms, hinv⟩

/-- **A refusal at the index `0`** is matched through a silent C step
(`reach_refused_plus`): here C's `null` statement at the end of a
sequence steps to the statement after it (`C.Step.nullSeqEnd`). -/
example {ps : List Program} [Profiles ps] {us : List Lc.Unit} {EM : EMatch} {E : C.EnvSpec} {log : List C.Event}
    (a : C.Act) (m : C.Mem) :
    ReachAt true EM ps us E 0 (.stmt .null (.seq [] .stop) a [] m, log) none .refused :=
  reach_refused_plus (Plus.step (l := none) (s' := (.stmt .null .stop a [] m, log ++ [])) ⟨.nullSeqEnd, rfl⟩ (.refl _))

/-- **The statement helper** (`RelAt.refused_stmt`) at a matched target
statement with its invariants: the index is positive (`MSAt.stmt_pos`),
and the refusal is related with the same log, C taking no step, at a
smaller index. The relation is in the invariant-bearing arm, so
`SilentBad` is not what the helper needs here. -/
example {ps : List Program} [Profiles ps] {us : List Lc.Unit} {EM : EMatch} {E : C.EnvSpec} {vo : Bool}
    {log : List C.Event} {i : Nat} {S K a' stk' m'} {s₁ : C.State}
    (hms : MSAt EM ps us true i (.stmt S K a' stk' m') s₁) (hinv : InvAt true vo ps s₁)
    (hres : LcRes (.stmt S K a' stk' m')) :
    0 < i ∧ (SilentBad (C.openLTS (srcL ps) E) (s₁, log) ∨ ∃ i' s', RelAt EM ps us true vo E i' (.refused, log) s' ∧
      (Plus (C.openLTS (srcL ps) E) (s₁, log) [] s' ∨ (Star (C.openLTS (srcL ps) E) (s₁, log) [] s' ∧ i' < i))) :=
  ⟨hms.stmt_pos, RelAt.refused_stmt ⟨rfl, .inr ⟨s₁, .refl _, hms, hinv, hres⟩⟩⟩

/-- **The `MatchedAt` route at the index `0`** (`MatchedAt.refused`
through `RelAt.step`): where every matching C state takes a silent step
to a state with the invariants, a refusal of the target from a relation
at the index `0` is matched by a C `Plus`, since no index is below `0`. -/
example {ps : List Program} [Profiles ps] {us : List Lc.Unit} {EM : EMatch} {E : C.EnvSpec} {vo : Bool}
    {log : List C.Event} {t : Lc.State} {s : C.State × List C.Event}
    (h : RelAt EM ps us true vo E 0 (t, log) s)
    (hm : ∀ s₁, MSAt EM ps us true 0 t s₁ → InvAt true vo ps s₁ →
      ∃ s', C.Step (srcL ps) E log s₁ none s' ∧ InvAt true vo ps s') :
    SilentBad (C.openLTS (srcL ps) E) s ∨
      ∃ i' s', RelAt EM ps us true vo E i' (.refused, log) s' ∧ Plus (C.openLTS (srcL ps) E) s [] s' := by
  rcases RelAt.step (l := none) (t' := .refused) h (fun _ => trivial) (fun s₁ hms hinv _ => by
      obtain ⟨s', hst, hinv'⟩ := hm s₁ hms hinv
      exact MatchedAt.refused hst hinv') with hb | ⟨i', s', hr, hp | ⟨-, hi⟩⟩
  · exact .inl hb
  · exact .inr ⟨i', s', by simpa using hr, hp⟩
  · omega

end VerifiedCC.Proof.Lower.StmtAtTests
