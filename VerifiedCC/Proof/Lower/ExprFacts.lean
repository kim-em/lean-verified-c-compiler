/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.SimRet
import VerifiedCC.Proof.Lower.ProgressCode

/-!
# What the assembly of `Lower.correct` takes of the expression match

`Lower.correct_of (h : ExprFacts) : CorrectStatement` (`Correct.lean`)
assembles the backward simulation from the step lemmas of statements,
calls, returns and the environment; what it needs of full expressions
in mid-evaluation is collected here, as the fields of `ExprFacts`:

* `EM`: the expression match (`EMatch`, `Frame.lean`), for the C units
  `ps` and their lowerings `us` (its `cur` and `susp` may read the
  evaluation context `a'.ctx us` and the linked C units `srcL ps`);
* `resumesExt`, `resumesInt`: a suspended caller resumes when its call
  returns (`SimEnv.lean`, `SimRet.lean`);
* `start`: a full expression whose evaluation C starts (`Start`, one
  case per way a statement starts one) matches the lowered code that
  evaluates it, uses its value and runs the C continuation;
* `step`: **the expression-step theorem.** Every step of `Lc` from a
  state matched to a C expression, other than a call instruction, is
  matched (`Reach`: C silently goes wrong, or reaches a matching state
  by at least one step with the target's label, or by none with a smaller
  index), or C hands the same target state off to the statements
  (`Handoff`: it uses the expression's value, and the target's step is
  the continuation's);
* `call`: at a call instruction, C catches up on the call's operands
  (`CallReady`): it goes wrong, or reaches the call node with its
  operands' values those the instruction evaluates, and the expression
  suspended at the call matches the code after the instruction. Or the
  call is not the expression's but the continuation's (an expression
  statement whose code has all run, followed by a statement starting
  with a call): C hands the same target state off to the statements
  (`Handoff`);
* `codeOK`: the first statement of the code the match runs, if any, is
  `StOK` (`CodeOK`, `ProgressCode.lean`), for the target's progress.

The fields take the setting of the theorem (`Setting`): the units
lower, satisfy the first slice's facts (`Progress.UnitsAt`, `DefsOKAt`,
`RetsOKAt`, `ObjsPos`) and link. `Reach` does not ask for the invariants (`Inv`) of
the C state reached: the assembly gets them from their preservation by
every C step.

Owner: lane A (`Lower.correct`).
-/

namespace VerifiedCC.Proof.Lower

variable {mem : Bool}

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.IR VerifiedCC.Compile VerifiedCC.Compile.Lower
open VerifiedCC.Sem VerifiedCC.C.Mem VerifiedCC.Proof.CStep

/-- **The objects of the units' definitions have positive sizes** (a fact
of the first slice): the parameters and automatic objects of every
definition. -/
def ObjsPos (ps : List Program) [Profiles ps] : Prop :=
  ∀ u sym d body, (srcL ps).funDefIn u sym = some (d, body) →
    ∀ v ∈ body.params.toList.map (·.var) ++ body.locals.toList, ∀ n,
      C.objSize Target.x86_64_linux ((srcL ps).comps u) ((srcL ps).enums u) v.type.ty = some n → 0 < n

/-- **Transitional (Quake Q5 PR C2-low-1b-iii-A; 1b-iii-B discharges
it):** every function a unit declares with a structure or union result
has a definition in the linked program. It excludes a call returned in
memory to a function of the environment (`LcEnvCallee`; such as a C
library function with a structure result), whose steps
(`CallMemStep.external`, `placeRefused`, `placeMemRefused`) are
1b-iii-B's. `SettingAt.memDefs` asks it at `mem := true` only; with
`callTarget_env` it refutes `LcEnvCallee` at a direct call (`callMem_reach`). -/
def MemDefsIn (ps : List Program) [Profiles ps] : Prop :=
  ∀ u P d, ps[u]? = some P → d ∈ P.functions.toList → (∃ k, d.type.ret.ty = .composite k) →
    (srcL ps).funDefs (C.symOf u d.symbol d.linkage) ≠ []

/-- The setting of `Lower.correct`, at the flag `fl` of the lowering
and the flag `vo` of volatile lvalues: the units `ps` lower to `us`, each
retaining its retained list (`LowersAt ⟨fl, vo, false, false, false⟩ (Profiles.retained ps)`),
are of the first slice with its facts at the flags, and link: the
progress invariant's facts of the units
(`Progress.UnitsAt ⟨fl, vo, false, false, mem⟩`, of `Typed.checkAt fl · false vo am false mem`), the definitions'
(`DefsOKAt fl`: their parameters' ABI types by `AbiTyRAt fl`, so at
`true` a floating parameter lowers to its floating IR type), and the
results' (`RetsOKAt fl`, which holds at either flag, `retsOKAt`). -/
structure SettingAt (F : Progress.Flags) (ps : List Program) [Profiles ps] (us : List Lc.Unit) : Prop where
  lower : LowersAt F (Profiles.retained ps) ps us
  units : Progress.UnitsAt F (srcL ps)
  defs : DefsOKAt F.fl ps
  rets : RetsOKAt F.fl ps
  objs : ObjsPos ps
  wf : (srcL ps).WF
  /-- The objects of the definitions are free of volatile bits or
  automatic volatile objects (`ObjsVolOK`; `objsVolOK_objs_of_lower`,
  `autoVolOK_of_lower`). -/
  novol : ObjsVolOK ps
  /-- At `mem := true`, the transitional `MemDefsIn` (1b-iii-B discharges
  it); `settingAt`, at `mem := false`, has it trivially. -/
  memDefs : F.mem = true → MemDefsIn ps

/-- `SettingAt` without the floats slice. -/
abbrev Setting := SettingAt ⟨false, false, false, false, false⟩

/-- **The ways a statement starts a full expression**, with the code
the lowering runs for the expression, its use and the C continuation,
then a boundary (`MatchCont.lean`). `G` is the evaluation context of the
`Lc` activation (for the slot of an initialised object). At the flag
`fl` of the lowering, of the statement relations at that flag; `Start`
is the `false` instance. -/
inductive StartAt (fl : Bool) (G : Cfg.Ctx) : SCtx → Ast.Expr → C.ExprCont → C.Cont → List St → Lc.Cont → Prop
  /-- An expression statement (`C.Step.exprS`). -/
  | discard {X e k n code r n₁ L B} : LowRAt X.E fl e n code r n₁ → LowKAt fl X k L B →
      StartAt fl G X e .discard k (code ++ L) B
  /-- The condition of `if` (`C.Step.iteS`). -/
  | ite {X c t e k n sc cv n₁ st n₂ se n₃ L B} : CondSAt fl X c n sc cv n₁ → LowSAt fl X t n₁ st n₂ →
      LowSAt fl X e n₂ se n₃ → LowKAt fl X k L B → StartAt fl G X c (.ite t e) k (flatS sc ++ .ite cv.2.2 st se :: L) B
  /-- The condition of `while`, inside the loop the `while` is lowered
  to, after its `Lc.Step.loop` (`C.Step.whileS`). -/
  | whileCond {X c body k n test n₁ b n₂ K} : TestSAt fl X c n test n₁ → LowSAt fl X.loopBody body n₁ b n₂ →
      LowKAt fl X k (kflat K).1 (kflat K).2 →
      StartAt fl G X.loopBody c (.whileCond c body) k (flatS test ++ [.block b]) (.loop (.seq test (.block b)) K)
  /-- The condition of `do … while`, after the body's `block`
  (`C.Step.nullDo`). -/
  | doCond {X body c k n b n₁ test n₂ K} : LowSAt fl X.loopBody body n b n₁ → TestSAt fl X c n₁ test n₂ →
      LowKAt fl X k (kflat K).1 (kflat K).2 →
      StartAt fl G X.loopBody c (.doCond body c) k (flatS test) (.loop (.seq (.block b) test) K)
  /-- The condition of `for`, inside its loop (`C.Step.forS`). -/
  | forCond {X c step body k n test n₁ b n₂ st n₃ K fi} : TestSAt fl X c n test n₁ → LowSAt fl X.loopBody body n₁ b n₂ →
      LowStepAt fl X step n₂ st n₃ → LowKAt fl X k (kflat K).1 (kflat K).2 →
      StartAt fl G X.loopBody c (.forCond (some c) step body fi) k (flatS test ++ .block b :: flatS st)
        (.loop (.seq test (.seq (.block b) st)) K)
  /-- The step of `for`, after the body's `block` (`C.Step.nullForStep`). -/
  | forStep {X cond e body k n code r n₁ n₀ body' n' K fi} : LowRAt X.E fl e n code r n₁ →
      LowSAt fl X (.for cond (some e) body fi) n₀ (.loop body') n' → LowKAt fl X k (kflat K).1 (kflat K).2 →
      StartAt fl G X e (.forStep cond (some e) body fi) k code (.loop body' K)
  /-- The value of `return` (`C.Step.retSome`). -/
  | ret {X e k n code r n₁ L B} : (∀ k, e.ty.ty ≠ .composite k) → LowRAt X.E fl e n code r n₁ → LowKAt fl X k L B →
      StartAt fl G X e .ret k (code ++ .ret r :: L) B
  /-- The first remaining initialiser of an automatic object, in slot
  `s` of block `b` (`C.Step.initStore` of the first step). An `_Atomic`
  subobject is stored at its non-atomic type (`Frontend.Typed.atomBase`; a
  scalar's initialisation is a store of its value, C17 6.7.9p11, not an
  atomic operation). The match excludes a volatile atomic destination
  (the last premise; `Typed.atomVolInit` and `Lower.initStep` refuse one,
  volatility inherited from an enclosing object included, 6.5.2.3p3). -/
  | init {X b ty} {path : Array SubobjectStep} {e rest k s n off sty t al code v n₁ co addr n₂ sts n₃ L B} : G.slot s = some b →
      C.subobject X.E.T X.E.P.composites X.E.P.enums ty path.toList = some (off, sty) → styOf? X.E.P.enums X.E.T sty.ty.nonAtomic fl = some t →
      C.alignOf X.E.T X.E.P.enums sty.ty = some al → LowRAt X.E fl e n code (some ⟨t, v⟩) n₁ → OffR (.slot s) off n₁ co addr n₂ →
      LowIsAt fl X s ty rest n₂ sts n₃ → LowKAt fl X k L B → initTy X.E.P.enums fl (Frontend.Typed.atomBase sty) = true →
      (sty.ty.isAtomic = true → sty.quals.volatile = false) →
      StartAt fl G X e (.init b off sty) (.initRest b ty rest k)
        (code ++ co ++ [.instr (initInstr addr v al sty.quals.volatile)] ++ sts.flatMap flatS ++ L) B
  /-- The controlling expression of `switch` (`C.Step.switchS`), of
  integer result `x`. -/
  | switchCond {X e body k n code w sg x n₁ b n₂ L B} : LowRAt X.E fl e n code (some ⟨.int w sg, x⟩) n₁ →
      LowSAt fl X.switchBody body n₁ b n₂ → LowKAt fl X k L B → StartAt fl G X e (.switchCond body) k (code ++ .switch x b :: L) B

/-- `StartAt` without the floats slice. -/
abbrev Start := StartAt false
abbrev Start.ite := @StartAt.ite false
abbrev Start.whileCond := @StartAt.whileCond false
abbrev Start.doCond := @StartAt.doCond false
abbrev Start.forCond := @StartAt.forCond false
abbrev Start.forStep := @StartAt.forStep false
abbrev Start.ret := @StartAt.ret false
abbrev Start.init := @StartAt.init false
abbrev Start.switchCond := @StartAt.switchCond false

/-- **What a target step is matched by**, from the C state `s` (with
its trace): C silently goes wrong; or it reaches, with the target's
label, by at least one step, or by none and with a smaller index, a
state that matches the target's (`MSAt` at the flag `fl`) or has gone
wrong silently. -/
def ReachAt (fl : Bool) (EM : EMatch) (ps : List Program) [Profiles ps] (us : List Lc.Unit) (E : C.EnvSpec) (i : Nat)
    (s : C.State × List C.Event) (l : Option C.Event) (t' : Lc.State) : Prop :=
  SilentBad (C.openLTS (srcL ps) E) s ∨ ∃ i' s',
    (Plus (C.openLTS (srcL ps) E) s l.toList s' ∨ (Star (C.openLTS (srcL ps) E) s l.toList s' ∧ i' < i)) ∧
    (MSAt EM ps us fl i' t' s'.1 ∨ SilentBad (C.openLTS (srcL ps) E) s')

/-- `ReachAt` without the floats slice. -/
abbrev Reach := ReachAt false

section
noncomputable section

/-- The measure of a C continuation, for `CMeas`. -/
def kMeas : C.Cont → Nat
  | .stop => 0
  | .seq rest k => 2 * sizeOf rest + kMeas k
  | .endBlock _ k => kMeas k + 1
  | .loopWhile c body k => 2 * sizeOf (Stmt.while c body) + kMeas k + 1
  | .loopDo _ _ k | .loopFor _ _ _ _ k | .endSwitch k => kMeas k + 1
  | .initRest _ _ steps k => 4 * steps.length + kMeas k + 1
  | .initSlots _ _ slots k => 4 * slots.length + kMeas k + 1
  | .stmtExpr _ _ _ _ _ k => kMeas k + 1

/-- The measure of what C does with a full expression's value, for
`CMeas`. -/
def cMeas : C.ExprCont → Nat
  | .discard | .ret | .init .. => 3
  | .ite t e => 2 * sizeOf t + 2 * sizeOf e + 3
  | .whileCond c body => 2 * sizeOf body + 2 * sizeOf (Stmt.while c body) + 2
  | _ => 0

/-- **The measure of C's silent statement steps** while the target stays
put: it decreases from a statement to the full expression it starts
(`C.Step.exprS`, `iteS`, `retSome`, `initStore`), from one statement to
the next (`nullSeq`, `nullSeqEnd`, `initS`, `initNil`), and from a full
expression's value to the statement C continues with (`discardV`,
`iteV`, `whileV`, `initV`). The statement step lemmas recurse on it,
through the hand-offs of the expression match (`Handoff`). -/
def CMeas : C.State → Nat
  | .stmt s k .. => 2 * sizeOf s + kMeas k
  | .expr _ c k .. => cMeas c + kMeas k
  | _ => 0

end
end

/-- **A hand-off to the statements**: C silently reaches a statement
state that matches the same target state (the next target statement is
the continuation's, after C has used the expression's value), of a
smaller measure (`CMeas`), at the flag `fl` (`MSAt`). -/
def HandoffAt (fl : Bool) (EM : EMatch) (ps : List Program) [Profiles ps] (us : List Lc.Unit) (E : C.EnvSpec) (i : Nat)
    (s : C.State × List C.Event) (t : Lc.State) : Prop :=
  ∃ s₁, Star (C.openLTS (srcL ps) E) s [] s₁ ∧ MSAt EM ps us fl i t s₁.1 ∧ (∃ s k a stk m, s₁.1 = .stmt s k a stk m) ∧
    CMeas s₁.1 < CMeas s.1

/-- `HandoffAt` without the floats slice. -/
abbrev Handoff := HandoffAt false

/-- An argument value that is its own value at entry: an integer of
lowered type `int w s` fits it (C's values of integer type are in their
type's range). -/
def ArgFits : Sty → C.Val → Prop
  | .int w s, .int z => if s then C.FitsSigned w.n z else 0 ≤ z ∧ z < 2 ^ w.n
  | _, _ => True

/-- **A call ready to be made.** At the instruction `call dst f sig args`
of the lowered code (in continuation `K`, activation `a'`), C, at the
full expression `e`, silently goes wrong, or catches up, to a memory
equal to the target's but for `extCalls`, to `e₁` whose redex is the call's node: its operands are
values, the callee's that of `f`, the arguments' those of `args` (of
their lowered types: `AbiTyR`, `ArgFits`); it is the only call node at
an evaluable position of `e₁` with evaluated operands (so a call C can
make from `e₁`, or C's undefined call `C.Step.callUB`, is this one's;
no read-modify-write is in progress in `e₁` (`C.RExpr.rmwOpen`, so the
call may start); C's catch-up evaluates no operand the lowered code evaluates after the
call); the call's type lowers to
`sig` (`sigOf?`, so its result type to `sig.ret`, which the result's
destination has, `DstTy`), but for the C types of the trailing arguments
`sig` records (`Sig.vaTys`, `vaTysOf`) and whether the type is a
variadic prototype (`Sig.va`, `vaCallOf`); a direct callee is the one its source
expression names (`CalleeOf`); and the expression
suspended at the call matches the code after the instruction. At the
flag `fl` of the lowering (`AbiTyRAt fl`, `sigOf?` at `fl`). -/
def CallReadyAt (es : Array EnumInfo) (fl : Bool) (EM : EMatch) (ps : List Program) [Profiles ps] (us : List Lc.Unit) (E : C.EnvSpec) (log : List C.Event)
    (dst : Option ATemp) (f : Callee) (sig : Sig) (args : List AExpr) (K : Lc.Cont) (a' : Lc.Act) (m' : C.Mem)
    (e : C.RExpr) (c : C.ExprCont) (k : C.Cont) (a : C.Act) (stk : List C.Frame) (m : C.Mem) : Prop :=
  SilentBad (C.openLTS (srcL ps) E) (.expr e c k a stk m, log) ∨
  ∃ e₁ m₁ fn cargs fty gen ty kids vp vs fps X,
    Star (C.openLTS (srcL ps) E) (.expr e c k a stk m, log) [] (.expr e₁ c k a stk m₁, log) ∧ MemEq m₁ m' ∧
    ¬ C.ExprConflict e₁ ∧ e₁.rmwOpen = false ∧ (∀ x, ∃ e', C.Plug e₁ (.op (.call fn cargs fty gen) ty kids) x e') ∧
    C.valsOf kids = some (vp :: vs, fps) ∧
    (∀ fn' cargs' fty' gen' ty' kids' x e'', C.Plug e₁ (.op (.call fn' cargs' fty' gen') ty' kids') x e'' →
      (∀ k ∈ kids', k.done.isSome) → fn' = fn ∧ cargs' = cargs ∧ fty' = fty ∧ gen' = gen ∧ ty' = ty ∧ kids' = kids) ∧
    Cfg.calleeVal instrSem (a'.ctx us) a'.temps f = some vp ∧
    Cfg.evalList instrSem (a'.ctx us) a'.temps args = some vs ∧
    Pw (AbiTyRAt es fl Target.x86_64_linux) (cargs.toList.map (·.ty.ty)) (args.map (·.1)) ∧
    Pw ArgFits (args.map (·.1)) vs ∧
    sigOf? es Target.x86_64_linux (Frontend.Slice.callType fty cargs) fl = some { sig with vaTys := [], va := false } ∧
    sig.vaTys = vaTysOf fty cargs ∧ sig.va = vaCallOf fty ∧ DstTy dst sig.ret ∧ CalleeOf X.E fn f ∧
    (∀ P, ps[a.unit]? = some P → X.E = (funcCtx Target.x86_64_linux P a.body).E) ∧ X.vars = funcVars a.body ∧
    ∀ e', C.Plug e₁ (.op (.call fn cargs fty gen) ty kids) (.hole fps.flatten) e' →
      EM.susp X e' c k a dst (kflat K).1 (kflat K).2 a'

/-- `CallReadyAt` without the floats slice. -/
abbrev CallReady (es : Array EnumInfo) := CallReadyAt es false

/-- A statement other than a call instruction. -/
def NotCall (S : St) : Prop := ∀ i, S = .instr i → Cfg.isCall i = false

/-- **What the assembly takes of the expression match**, of the lowering
at the flag `fl` and the atomic flag `am` (`SettingAt ⟨fl, vo, false, am, false⟩`, `MSAt`,
`InvAt ⟨fl, vo, false, am, false⟩`, at the setting's `vo`). The record built from the
expression match, `exprFactsAt`, is at either `am`. -/
structure ExprFactsAt (fl am : Bool) where
  /-- The expression match, for the C units `ps` and their lowerings `us`. -/
  EM : List Program → List Lc.Unit → EMatch
  resumesExt : ∀ ps us, ResumesExt (EM ps us)
  resumesInt : ∀ ps us, ResumesInt (EM ps us)
  /-- A full expression C starts matches its lowered code. -/
  start : ∀ {vo mem : Bool} {ps us} [Profiles ps], SettingAt ⟨fl, vo, false, am, mem⟩ ps us → ∀ {P X e c k code B a a' stk m mL}, ActRAt fl ps us P a a' →
    X.E = (funcCtx Target.x86_64_linux P a.body).E → InvAt ⟨fl, vo, false, am, mem⟩ ps (.expr (.src e) c k a stk m) →
    StartAt fl (a'.ctx us) X e c k code B → MemEq m mL → (EM ps us).cur X (.src e) c k a m mL code B a'
  /-- **The expression-step theorem.** -/
  step : ∀ {vo mem : Bool} {ps us} [Profiles ps], SettingAt ⟨fl, vo, false, am, mem⟩ ps us → ∀ {E log i S K a' stk' m' e c k a stk m l t'},
    MSAt (EM ps us) ps us fl i (.stmt S K a' stk' m') (.expr e c k a stk m) → InvAt ⟨fl, vo, false, am, mem⟩ ps (.expr e c k a stk m) →
    NotCall S → LcRes (.stmt S K a' stk' m') → Lc.Step us E log (.stmt S K a' stk' m') l t' →
    ReachAt fl (EM ps us) ps us E i (.expr e c k a stk m, log) l t' ∨
      HandoffAt fl (EM ps us) ps us E i (.expr e c k a stk m, log) (.stmt S K a' stk' m')
  /-- The first statement of the code an expression match runs, if
  any, is `StOK` (`CodeOK`: an `exit` leaves an enclosing construct, a
  `scope`'s slots are declared), for the target's progress
  (`rel_progress`). -/
  codeOK : ∀ {vo mem : Bool} {ps us} [Profiles ps], SettingAt ⟨fl, vo, false, am, mem⟩ ps us → ∀ {P X e c k a m mL code B a'}, ActRAt fl ps us P a a' →
    X.E = (funcCtx Target.x86_64_linux P a.body).E → (EM ps us).cur X e c k a m mL code B a' → CodeOK a'.fn code B
  /-- A call instruction's operands are ready in C, or the call is the
  continuation's and C hands off to the statements. -/
  call : ∀ {vo mem : Bool} {ps us} [Profiles ps], SettingAt ⟨fl, vo, false, am, mem⟩ ps us → ∀ {E log i dst f sig args K a' stk' m' e c k a stk m},
    MSAt (EM ps us) ps us fl i (.stmt (.instr (.call dst f sig args)) K a' stk' m') (.expr e c k a stk m) →
    InvAt ⟨fl, vo, false, am, mem⟩ ps (.expr e c k a stk m) → CallReadyAt ((srcL ps).enums a.unit) fl (EM ps us) ps us E log dst f sig args K a' m' e c k a stk m ∨
      HandoffAt fl (EM ps us) ps us E i (.expr e c k a stk m, log) (.stmt (.instr (.call dst f sig args)) K a' stk' m')

/-- `ExprFactsAt` without the floats slice. -/
abbrev ExprFacts := ExprFactsAt false false

end VerifiedCC.Proof.Lower
