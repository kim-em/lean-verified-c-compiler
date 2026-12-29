/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.Frame
import VerifiedCC.Proof.Lower.MemMatch
import VerifiedCC.Proof.Lower.SimCtl
import VerifiedCC.Proof.CStep.SimCombined
import VerifiedCC.Proof.Progress.Pres
import VerifiedCC.Proof.Lower.Acts
import VerifiedCC.Proof.Lower.TInvStep
import VerifiedCC.Proof.Lower.ScopeObjs
import VerifiedCC.Proof.Lower.FunBlocks
import VerifiedCC.Proof.CStep.ExpAddr
import VerifiedCC.Proof.Lower.NoVol
import VerifiedCC.Proof.Lower.VolAccess
import VerifiedCC.Proof.Lower.DesigMem
import VerifiedCC.Proof.Lower.DesigSyms
import VerifiedCC.Proof.Lower.PathTypedState
import VerifiedCC.Proof.Lower.DesigAcc
import VerifiedCC.Proof.Lower.ResTemps
import VerifiedCC.Proof.Lower.ResDest

/-!
# The overall relation of `Lower.correct`

The backward simulation from the lowered units' `Lc.lts` to the C units'
`C.openLTS` relates an `Lc` state to a C state (`Rel`) when their trace
logs are equal and either C has already gone wrong (silently reaches
undefined behaviour or a contract violation of the environment,
`Sem.SilentBad`), or C silently reaches a state that matches (`MS`) and
satisfies the invariants (`Inv`). C may lag behind: it evaluates the
operands that have no lowered code by silent steps (`CatchUp.lean`).

`MS i t s` relates states of the same shape (but for the return of a
result in memory, below), the index `i` bounding the
`Lc` code still to run in the current activation (`meas`, which the
target's stuttering steps decrease), but for a refusal of the target:
`Lc`'s `.refused` matches every C state (`MSAt.refused`), as
`Beh.Improves` permits a target fault after any trace of the source:

* statements (`StR`): the C statement is lowered (`LowS`) to code that
  the `Lc` state runs (`cfg`), then the lowered C continuation (`LowK`);
  or the `Lc` code has already left the `block` around the body of a
  loop that C has just ended (`StR.ahead`, after `loopWhile_skipBlock`
  or a `continue`); or C has started the body of a `do` or of a `for`
  without a condition and the `Lc` code is about to enter the `block`
  around it (`StR.enter`); or C runs the remaining initialisation steps of an
  object, in the slot whose instance is its block (`StR.init`), possibly
  with the lowered store of an initialiser C has already made still to
  run (`StR.zero`, `ZeroRun`: the memories differ until it has run), or
  the lowered zeroing C has already made (`StR.zeroS`, `ZeroRunS`, whose
  fuel bounds the index: the steps of its loop do not decrease `meas`);
* full expressions: the expression match (`EMatch.cur`, a parameter: see
  `Frame.lean`) of the code still to run for the expression, its use and
  the C continuation; for the memory statements `f(args);` and
  `x = f(args);` with a result returned in memory, the memory match
  instead (`MSAt.memExpr`, the call in its context, `MemCtx`; and
  `MSAt.memLv`, the assignment's destination before the call);
* returns: the same value, of the function's lowered result type
  (`RetVal`), the same blocks to free; with a result object, the
  relation asks the value be `.void`. In supported typed source that
  value comes from falling through the closing `}`: C17 6.8.6.4p1
  excludes a bare `return;` in a function with a result, and 6.9.1p12
  makes the caller's use of the missing result undefined;
* the return of a result in memory (`MSAt.retMem`): C at
  `.ret (.agg bs)`, with its store into the result object still to make
  (`StoreAgg`, of the padded bytes `bs'`), and `Lc` in one of two
  windows (`RetWin`): after its `copy`, with its memory that of C's
  store (`copied`), and at its return of the object's address (`ret`),
  which exposes the stored pointer fragments as C's does;
* the environment in control; termination.

In each, the activations are related (`ActR`), the stacks (`StkR`), the
destinations of the `Lc` stack's calls fit their results (`DstChain`:
an internal caller's that of the activation above it; in the
environment's states, whatever that is, as no internal caller is on
top), and the memories are equal but for `extCalls` (`MemEq`; for statements and full expressions, as `StR` and `EM.cur` say;
for the return of a result in memory, `Lc`'s memory is compared with
the memory after C's pending store,
not with C's state memory). The trace logs are
equal (`Rel`), which the environment's contracts see. The invariants
(`Inv`): the C semantics' progress invariant (`Progress.SInvAt`, which
includes `MInv`), live objects of positive size (`ObjPos`), activations running definitions
of the units (`ActsOK`, `Acts.lean`), the typing facts of `Typed` of
their code (`TInv`, `TInv.lean`), the blocks of the scopes being
objects (`StateObjs`, `ScopeObjs.lean`), the slot
declarations describing the functions' objects (`SlotsOK`, part of
`ActR`), the result objects having no volatile bit where they resolve
(`InvAt.resDests`, `ResDest.lean`), and the result objects of the activations
above internal frames (`InvAt.intRes`, `Progress.RInv`, `Progress/ResInv.lean`):
none at `mem = false` (`intRes_none`), and at `mem = true` possibly one, among
the temporaries of a caller suspended in a call returned in memory.

`RelAt.step` turns a step lemma's result (`MatchedAt fl`: C takes a step with
the target's label, to undefined behaviour, a contract violation, or a
matching state with the invariants) into the step clause of `Sem.BSim`.

Owner: lane A (`Lower.correct`).
-/

namespace VerifiedCC.Proof.Lower

variable {mem : Bool}

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.IR VerifiedCC.Compile VerifiedCC.Compile.Lower
open VerifiedCC.Sem VerifiedCC.C.Mem

/-! ### Statements -/

/-- **A run of stores that cannot go wrong.** The lowered code `rem`, a
list of instructions other than calls, run in the evaluation context `G`
from the temporaries `ρ` and the memory `mL`: each has a step, and every
step leads to a run of the rest; at the end, the memory is `mC` but for
`extCalls`. The initialisation of a scalar subobject from an expression
is one C step and an address and a store of the lowered code
(`ExprInit.lean`); C takes its step first, and the lowered code catches
up (`StR.zero`). -/
inductive ZeroRun (G : Cfg.Ctx) : Cfg.Temps → C.Mem → List St → C.Mem → Prop
  | done {ρ mL mC} : MemEq mC mL → ZeroRun G ρ mL [] mC
  | step {ρ mL i rest mC} : Cfg.isCall i = false → i.isVaArg = false → i.isAtomic = false → (∃ ρ' mL', InstrStep G ρ i mL ρ' mL') →
      (∀ ρ' mL', InstrStep G ρ i mL ρ' mL' → ZeroRun G ρ' mL' rest mC) → ZeroRun G ρ mL (.instr i :: rest) mC

/-- **A run of lowered code that reaches C's memory**, without C: the
loop of a zero initialisation (`zeroLoop`), after C's one step
(`C.Step.initZero`, `C.Step.initAgg`). From `S` in `K` with the
temporaries `ρ` and the memory `mL`, in the evaluation context `G`:
either the code is at the target `tgt` (`cfg`) with the memory `mC` but
for `extCalls`, or the state has a step, and every step is silent, keeps
the activation but for its temporaries, and leads to a run of smaller
fuel. The fuel bounds `meas`, so the relation's index can be the fuel
(`StR.zeroS`). -/
inductive ZeroRunS (G : Cfg.Ctx) (tgt : List St × Lc.Cont) (mC : C.Mem) :
    Nat → St → Lc.Cont → Cfg.Temps → C.Mem → Prop
  | done {N S K ρ mL} : cfg S K = tgt → MemEq mC mL → meas S K ≤ N → ZeroRunS G tgt mC N S K ρ mL
  | step {N S K ρ mL} : meas S K ≤ N + 1 →
      (∀ (us : List Lc.Unit) (E : C.EnvSpec) (log : List C.Event) (a : Lc.Act) (stk : List Lc.Frame),
        a.ctx us = G → a.temps = ρ → ∃ l t, Lc.Step us E log (.stmt S K a stk mL) l t) →
      (∀ (us : List Lc.Unit) (E : C.EnvSpec) (log : List C.Event) (a : Lc.Act) (stk : List Lc.Frame),
        a.ctx us = G → a.temps = ρ → ∀ l t, Lc.Step us E log (.stmt S K a stk mL) l t →
          l = none ∧ ∃ S' K' ρ' mL', t = .stmt S' K' { a with temps := ρ' } stk mL') →
      (∀ (us : List Lc.Unit) (E : C.EnvSpec) (log : List C.Event) (a : Lc.Act) (stk : List Lc.Frame),
        a.ctx us = G → a.temps = ρ → ∀ l S' K' ρ' mL',
          Lc.Step us E log (.stmt S K a stk mL) l (.stmt S' K' { a with temps := ρ' } stk mL') →
          ZeroRunS G tgt mC N S' K' ρ' mL') →
      ZeroRunS G tgt mC (N + 1) S K ρ mL

theorem ZeroRunS.meas_le {G tgt mC N S K ρ mL} (h : ZeroRunS G tgt mC N S K ρ mL) : meas S K ≤ N := by
  cases h <;> assumption

/-- C at statement `s` with continuation `k` and memory `m`, `Lc` at `S`
with continuation `K` and memory `m'`, both of a function lowered in
context `X`; `G` and `ρ` are the `Lc` activation's evaluation context
and temporaries, `i` the index of the match (`MS`). At the flag `fl`,
of the statement relations at that flag (`LowSAt`, `LowKAt`, `LowIsAt`). -/
inductive StRAt (fl : Bool) (G : Cfg.Ctx) (ρ : Cfg.Temps) (X : SCtx) : Nat → Ast.Stmt → C.Cont → C.Mem → St → Lc.Cont → C.Mem → Prop
  /-- `S` in `K` runs the lowering of `s`, then the lowered `k`. -/
  | run {i s k m n S₀ n' L B S K m'} : LowSAt fl X s n S₀ n' → LowKAt fl X k L B → cfg S K = (flatS S₀ ++ L, B) →
      MemEq m m' → StRAt fl G ρ X i s k m S K m'
  /-- C has ended a loop's body; `Lc` has left the `block` around it
  (`K₀`, `loopWhile_skipBlock`), or a `continue` has. -/
  | ahead {i k m K₀ S K m'} : LowKAt fl X k [] (.block K₀) → LoopK k → cfg S K = kflat K₀ →
      MemEq m m' → StRAt fl G ρ X i .null k m S K m'
  /-- C has started a loop's body (`C.Step.doS`, `forNone`); `Lc` is
  about to enter the `block` around it. -/
  | enter {i s k m n S₀ n' K₀ S K m'} : LowSAt fl X s n S₀ n' → LowKAt fl X k [] (.block K₀) →
      cfg S K = (.block S₀ :: (kflat K₀).1, (kflat K₀).2) → MemEq m m' → StRAt fl G ρ X i s k m S K m'
  /-- The remaining initialisation steps of the object of slot `s`, whose
  current instance is `b`, then the continuation. -/
  | init {i b ty steps k m s n sts n₁ L B S K m'} : G.slot s = some b → LowIsAt fl X s ty steps n sts n₁ →
      LowKAt fl X k L B → cfg S K = (sts.flatMap flatS ++ L, B) → MemEq m m' →
      StRAt fl G ρ X i .null (.initRest b ty steps k) m S K m'
  /-- C has zero-initialised a subobject (`C.Step.initZero`); the lowered
  code still runs the rest `rem` of its stores, which reach C's memory
  (`ZeroRun`), then the remaining steps. -/
  | zero {i b ty steps k m s n sts n₁ L B rem S K m'} : G.slot s = some b → LowIsAt fl X s ty steps n sts n₁ →
      LowKAt fl X k L B → cfg S K = (rem ++ sts.flatMap flatS ++ L, B) → ZeroRun G ρ m' rem m →
      StRAt fl G ρ X i .null (.initRest b ty steps k) m S K m'
  /-- C has zero-initialised a subobject, or a whole structure or union;
  the lowered loop of its zero stores still runs (`ZeroRunS`, of fuel at
  most the index), to the remaining steps. -/
  | zeroS {i b ty steps k m s n sts n₁ L B N S K m'} : G.slot s = some b → LowIsAt fl X s ty steps n sts n₁ →
      LowKAt fl X k L B → ZeroRunS G (sts.flatMap flatS ++ L, B) m N S K ρ m' → N ≤ i →
      StRAt fl G ρ X i .null (.initRest b ty steps k) m S K m'

/-- `StRAt` without the floats slice. -/
abbrev StR := StRAt false
abbrev StR.run {G : Cfg.Ctx} {ρ : Cfg.Temps} {X : SCtx} := @StRAt.run false G ρ X
abbrev StR.ahead {G : Cfg.Ctx} {ρ : Cfg.Temps} {X : SCtx} := @StRAt.ahead false G ρ X
abbrev StR.enter {G : Cfg.Ctx} {ρ : Cfg.Temps} {X : SCtx} := @StRAt.enter false G ρ X
abbrev StR.init {G : Cfg.Ctx} {ρ : Cfg.Temps} {X : SCtx} := @StRAt.init false G ρ X
abbrev StR.zero {G : Cfg.Ctx} {ρ : Cfg.Temps} {X : SCtx} := @StRAt.zero false G ρ X
abbrev StR.zeroS {G : Cfg.Ctx} {ρ : Cfg.Temps} {X : SCtx} := @StRAt.zeroS false G ρ X

/-! ### States -/

/-- The memory of a C state. -/
def memOf : C.State → Option C.Mem
  | .stmt _ _ _ _ m | .expr _ _ _ _ _ m | .ret _ _ _ _ m | .wait _ m => some m
  | .emit _ s => memOf s
  | _ => none

/-- The invariants of C states, with the progress invariant
(`Progress.SInvAt`) and the typing invariant (`TInvAt`) at the flags
`F` (at `F.mem`, calls returned in memory at statement position, Quake
Q5 PR C2-low-1b), kept by every step (`InvAt.step`). The relation
`RelAt` uses it at its flags `F`, at any `mem`; the shipped entry point
(`Lower.total`) stays at `mem := false`, where the intake refuses the
memory statements. -/
structure InvAt (F : Progress.Flags) (ps : List Program) [Profiles ps] (s : C.State) : Prop where
  sinv : Progress.SInvAt F (srcL ps) s
  pos : ∀ m, memOf s = some m → CStep.ObjPos m
  acts : ActsOK (srcL ps) s
  typed : TInvAt ps F s
  /-- The blocks of the scopes are objects (`ScopeObjs.lean`). -/
  objs : StateObjs s
  /-- Every function block is its symbol's (`FunBlocks.lean`). -/
  funs : ∀ m, memOf s = some m → FunBlocks (srcL ps) m
  /-- D1: every declared block has no volatile bit or a declared type
  with a volatile part (`VolDeclOK`, `Desig.lean`). -/
  vdecl : ∀ m, memOf s = some m → VolDeclOK m
  /-- Each symbol's block keeps the declared type the initial memory
  gave it (`GlobalTys`). -/
  globalTys : ∀ m, memOf s = some m → GlobalTys (srcL ps) m
  /-- Every block with a volatile bit is a symbol's, of a declared type
  whose size covers the block, or an automatic volatile object's block
  (`AutoVolBlk`, of an `AutoVolTy` declared type whose size is the
  block's extent) (`VolSyms`, `DesigSyms.lean`; c-2a-ii settled item 30),
  for `VolAccAt`'s aggregate fallback (`Block.VolAggAt`). -/
  volSyms : ∀ m, memOf s = some m → VolSyms (srcL ps) m
  /-- D2: the full expression being evaluated and the suspended ones of
  the call stack keep their named operands at their roots' blocks
  (`StateDesig`, `Desig.lean`; kept by `stateDesig_step`). -/
  desig : StateDesig (srcL ps) s
  /-- `PathTyped`: every source expression of the state has its member
  operands typed where the root is volatile, names only globals its
  unit uses, has no member operand rooted at a local whose declared type
  has `C.hasVolatile` (`LocalMembersOK`); the one
  body-indexed clause (`LocalMembersOK`) is indexed by the active
  activation's body, and by each suspended activation's for its frame,
  the others by the linked unit (`StatePT`, `PathTypedState.lean`;
  kept by `statePT_step`; c-2a-ii settled item 26). -/
  paths : StatePT (srcL ps) s
  /-- The linked source is well formed (`Linked.WF`), a constant of the
  run (from `SettingAt.wf`, `Statement`'s top-level hypothesis), for
  `VolAccAt`'s global case: the block's declared type agrees with each
  using unit's declaration (`objTypes`; c-2a-ii settled item 28, gap 2). -/
  wf : (srcL ps).WF
  /-- Every exposed block has an address (`ExpAddr.lean`), for the placed
  lemmas of `va_arg` (`Placed.lean`). -/
  expAddr : ∀ m, memOf s = some m → CStep.ExpAddr m
  /-- The result object of every activation returning its result in
  memory has no volatile bit where its pointer resolves (`ResDests`,
  `ResDest.lean`; kept by `resDests_step`), for the lowered return's
  `copy` (`InvAt.resNoVolHit`). -/
  resDests : ∀ m, memOf s = some m → ResDests (srcL ps) m s
  /-- The result invariant of the progress proof (`Progress.RInv`,
  `Progress/ResInv.lean`; kept by `Progress.RInv.step`): the activation
  directly above an internal frame has no result object or one of the
  frame's temporaries, and a waiting stack has no internal frame on top.
  With the typing invariant (`TInvAt`, no temporaries in the slice), the
  first is none (`intRes_none`): a returning activation with a result
  object returns to the environment. -/
  intRes : Progress.RInv (srcL ps) s
  /-- Every block an activation names is writable storage of the
  declared type of the activation's object by that name (`StateLocalTys`,
  `DesigMem.lean`; kept by `localTys_step`), for the volatile
  initialisation of an automatic object (`InvAt.initWritable`). -/
  localTys : StateLocalTys (srcL ps) s

/-- `InvAt` without the floats slice, at `vol := false`. -/
abbrev Inv := InvAt ⟨false, false, false, false, false⟩

/-! ### The objects of the units' definitions -/

/-- **The objects of the units' definitions are free of volatile bits or
automatic volatile objects** (c-2a-iii-2d-2b, in place of `ObjsNoVol`; a
fact of the intake, `objsVolOK_objs_of_lower` and
`autoVolOK_of_lower`, VolFree.lean): the declared type of every parameter and
automatic object of every definition has no volatile bit (`TyNoVol`) or
is an automatic volatile object (`AutoVolTy`), so that allocating it adds
volatile bits only of that shape; their bodies have `PathTyped`'s facts
(`paths`); the units' definitions have `AutoVolOK` (`auto`); and a
definition's objects have distinct names (`names`, from the typing,
`Progress.func_facts`), so an activation's object by a name is the one
`C.Act.localVar` finds. -/
structure ObjsVolOK (ps : List Program) [Profiles ps] : Prop where
  objs : ∀ u sym d body, (srcL ps).funDefIn u sym = some (d, body) →
    ∀ v ∈ bodyVars body, C.TyNoVol ((srcL ps).comps u) v.type ∨ AutoVolTy v.type
  paths : BodiesPT (srcL ps)
  auto : ∀ P ∈ (srcL ps).units, AutoVolOK (srcL ps).target P
  names : ∀ u sym d body, (srcL ps).funDefIn u sym = some (d, body) → ((bodyVars body).map (·.name)).Nodup

theorem ObjsVolOK.locals {ps : List Program} [Profiles ps] (h : ObjsVolOK ps) {a : C.Act} (ha : ActIn (srcL ps) a) :
    ∀ x lv, a.localVar x = some lv → C.TyNoVol ((srcL ps).comps a.unit) lv.type ∨ AutoVolTy lv.type := by
  intro x lv hlv
  obtain ⟨sym, hd⟩ := ha
  exact h.objs _ _ _ _ hd lv (List.mem_of_find?_eq_some hlv)

theorem ObjsVolOK.params {ps : List Program} [Profiles ps] (h : ObjsVolOK ps) {u sym d body}
    (hd : (srcL ps).funDefIn u sym = some (d, body)) :
    ∀ p ∈ body.params.toList, C.TyNoVol ((srcL ps).comps u) p.var.type ∨ AutoVolTy p.var.type :=
  fun p hp => h.objs _ _ _ _ hd p.var (List.mem_append_left _ (List.mem_map_of_mem hp))

/-- **A volatile parameter of an activation is an integer other than
`_Bool`** (`AutoVolOK`: its type is `AutoVolTy`, a scalar one): the
type a volatile parameter's entry read (`C.paramRead`) reads through,
with `volatile` removed, has an integer chunk, `Cfg`'s of the lowered
type (`head_load`'s `entry` case). -/
theorem ObjsVolOK.volParam {ps : List Program} [Profiles ps] (h : ObjsVolOK ps) {a : C.Act} (ha : ActIn (srcL ps) a) :
    ∀ p ∈ a.body.params.toList, p.var.type.quals.volatile = true →
      ∃ k q w, p.var.type = .mk (.int k) q w ∧ k ≠ .bool := by
  intro p hp hv
  obtain ⟨sym, hd⟩ := ha
  obtain ⟨P, hP⟩ := Progress.funDefIn_unit hd
  obtain ⟨hmem, hb⟩ := Progress.funDefIn_mem hP hd
  have hA := h.auto P (List.mem_of_getElem? hP) _ hmem _ hb
  rcases hA.1 p.var (List.mem_append_left _ (List.mem_map_of_mem hp)) with h0 | h0
  · have := h0 [] 0 p.var.type (by simp [C.subobject])
    rw [hv] at this; cases this
  · obtain ⟨k, q, w, he⟩ := hA.2.1 p hp h0
    refine ⟨k, q, w, he, ?_⟩
    rw [he] at h0; exact h0.2.2.2.2

/-- The objects of a typed unit's definitions have distinct names. -/
theorem bodyVars_nodup {am mem : Bool} {fl vo : Bool} {L : C.Linked} (hU : Progress.UnitsAt ⟨fl, vo, false, am, mem⟩ L) {u sym d body}
    (hd : L.funDefIn u sym = some (d, body)) : ((bodyVars body).map (·.name)).Nodup := by
  obtain ⟨P, hP⟩ := Progress.funDefIn_unit hd
  have hPm : P ∈ L.units := List.mem_of_getElem? hP
  obtain ⟨hmem, hb⟩ := Progress.funDefIn_mem hP hd
  exact (Progress.func_facts (Progress.defFacts (hU.typed P hPm) (hU.scope P hPm) hmem hb).func).1

/-! ### The volatility facts of the sites

Every site uses `VolAccAt` and `LocalNoVol` (VolAccess.lean): the first
from the designation invariant (`volAccAt_of`, DesigAcc.lean), the
second from the activations' blocks' declared types (`InvAt.localTys`,
`LocalTys.noVol`): a block an activation names for an object that is not
an automatic volatile object has no volatile bit. -/

/-- **The object an activation names**: the block an activation of a
definition names by `x` is of the declared type of the definition's
object by that name, which has no volatile part or is an automatic
volatile object (`ObjsVolOK`). -/
theorem LocalTys.localVar {ps : List Program} [Profiles ps] (hV : ObjsVolOK ps) {m : C.Mem} {a : C.Act}
    (hL : LocalTys (srcL ps) m a) (ha : ActIn (srcL ps) a) {x : String} {b : C.BlockId}
    (hb : a.locals x = some b) :
    ∃ blk lv, m.blocks b = some blk ∧ a.localVar x = some lv ∧ blk.ty = (srcL ps).declTy a.unit lv.type ∧
      (C.TyNoVol ((srcL ps).comps a.unit) lv.type ∨ AutoVolTy lv.type) := by
  obtain ⟨blk, hblk, -, v, hv, hn, hty⟩ := hL x b hb
  obtain ⟨sym, hdef⟩ := ha
  have hfv := CStep.find_name (hV.names _ _ _ _ hdef) hv
  exact ⟨blk, v, hblk, by rw [← hn]; exact hfv, hty, hV.objs _ _ _ _ hdef v hv⟩

/-- **A block an activation names for an object that is not an automatic
volatile object has no volatile bit**, for an activation of a
definition of the units (`ActIn`), whose objects `ObjsVolOK` gives
`TyNoVol` or `AutoVolTy`: excluding `AutoVolTy` leaves `TyNoVol`. -/
theorem LocalTys.noVol {ps : List Program} [Profiles ps] (hV : ObjsVolOK ps) {m : C.Mem} {a : C.Act}
    (hL : LocalTys (srcL ps) m a) (ha : ActIn (srcL ps) a) {x : String} {b : C.BlockId} {lv : LocalVar}
    (hb : a.locals x = some b) (hlv : a.localVar x = some lv) (hn : ¬ AutoVolTy lv.type) : LocalNoVol m b := by
  obtain ⟨blk, lv', hblk, hlv', hty, hv⟩ := hL.localVar hV ha hb
  rw [hlv] at hlv'; cases hlv'
  intro blk' hb' j k
  rw [hblk] at hb'; cases hb'
  exact IR.NoVolTy.block (by rw [hty]; exact (hv.resolve_right hn) _ _ _) j k

/-- **The access-level fact at a state's expression.** -/
theorem InvAt.volAcc {am : Bool} {vo mem : Bool} {fl : Bool} {ps : List Program} [Profiles ps] (hV : ObjsVolOK ps) {e c k a stk m}
    (h : InvAt ⟨fl, vo, false, am, mem⟩ ps (.expr e c k a stk m)) : VolAccAt (srcL ps) a e m := by
  refine volAccAt_of (fl := fl) (vo := vo) (am := am) (mem := mem) h.wf (h.vdecl m rfl) (h.globalTys m rfl) (h.volSyms m rfl)
    (fun _ _ hb => h.localTys.1.localVar hV h.acts.1 hb) h.desig.1 h.paths.1 ?_
  cases mem with
  | false =>
    rcases h.typed.1 with ⟨P, hP, ht, -⟩ | ⟨-, P, hP, -, ⟨E, body, hp, hv, -⟩ | hp⟩
    · exact .inl ⟨P, hP, ht⟩
    · exact .inr (.inl (.inl ⟨E, body, hp, hv⟩))
    · exact .inr (.inl (.inr (.inl hp)))
  | true =>
    rcases h.typed.1 with ⟨P, hP, ht, -⟩ | ⟨-, P, hP, -, ⟨E, body, hp, hv, -⟩ | hp⟩ | ⟨-, P, hP, -, hm⟩
    · exact .inl ⟨P, hP, ht⟩
    · exact .inr (.inl (.inl ⟨E, body, hp, hv⟩))
    · exact .inr (.inl (.inr (.inl hp)))
    · exact .inr (.inr ⟨P, hP, hm⟩)

/-- **A block a statement state's activation names** for an object that
is not an automatic volatile object has no volatile byte, given
`ObjsVolOK` (`LocalTys.noVol`). -/
theorem InvAt.stmtNoVol {am mem : Bool} {vo : Bool} {fl : Bool} {ps : List Program} [Profiles ps] (hV : ObjsVolOK ps)
    {s k a stk m x b lv} (h : InvAt ⟨fl, vo, false, am, mem⟩ ps (.stmt s k a stk m)) (hb : a.locals x = some b)
    (hlv : a.localVar x = some lv) (hn : ¬ AutoVolTy lv.type) : LocalNoVol m b :=
  h.localTys.1.noVol hV h.acts.1 hb hlv hn

/-- **The object a non-volatile initialiser initialises** has no
volatile byte: an initialised scalar of an automatic volatile object is
volatile (`AutoVolTy.subobject_access`). -/
theorem InvAt.initNoVol {am mem : Bool} {vo : Bool} {fl : Bool} {ps : List Program} [Profiles ps] (hV : ObjsVolOK ps)
    {e b off ty k a stk m} (h : InvAt ⟨fl, vo, false, am, mem⟩ ps (.expr e (.init b off ty) k a stk m))
    (hvol : ty.quals.volatile = false) : LocalNoVol m b := by
  obtain ⟨_, _, _, _, _, _, _, _, hgc, _⟩ := h.sinv
  obtain ⟨hc, -, x, lv, path, -, hxb, hlv, hsub⟩ := hgc.resolve_right (fun h => nomatch h.1)
  refine h.localTys.1.noVol hV h.acts.1 hxb hlv fun hA => ?_
  rw [hA.subobject_access hsub hc] at hvol; cases hvol

/-! ### The result object of an activation -/

/-- An access of `n > 0` bytes of an activation's result object hits no
volatile bit (`NoVolHit`), where its pointer resolves. -/
theorem ResDestOK.noVolHit {L : C.Linked} {m : C.Mem} {a : C.Act} (h : ResDestOK L m a) {p : C.Ptr} {n al : Nat}
    {b : C.BlockId} {off : Nat} (hp : a.resDest = some p)
    (hn : C.objSize L.target (L.comps a.unit) (L.enums a.unit) a.fn.type.ret.ty = some n) (hpos : 0 < n)
    (hr : C.Mem.Resolve m (m.norm p) n al b off) : NoVolHit m b off n :=
  fun blk hb => (h p hp n hn b off (resPos_of_resolve hr hpos)).2 blk hb

/-- **The result object of a returning activation** has no volatile bit
where its pointer resolves (`NoVolHit`), for the lowered return's `copy`. -/
theorem InvAt.resNoVolHit {am mem : Bool} {vo : Bool} {fl : Bool} {ps : List Program} [Profiles ps] {v k a stk m}
    (h : InvAt ⟨fl, vo, false, am, mem⟩ ps (.ret v k a stk m)) {p : C.Ptr} {n al : Nat} {b : C.BlockId} {off : Nat}
    (hp : a.resDest = some p)
    (hn : C.objSize (srcL ps).target ((srcL ps).comps a.unit) ((srcL ps).enums a.unit) a.fn.type.ret.ty = some n) (hpos : 0 < n)
    (hr : C.Mem.Resolve m (m.norm p) n al b off) : NoVolHit m b off n :=
  (h.resDests m rfl).1.noVolHit hp hn hpos hr

/-! ### `resTemp` in an activation with a result object -/

/-- `lowS_noSetRes`, for the entry statement's lowering. -/
theorem LowEntryAt.noSetRes {fl : Bool} {X : SCtx} {body S n'} (h : LowEntryAt fl X body 1 S n') :
    resTemp.idx ∉ stWrites S := by
  rcases h with ⟨-, h⟩ | ⟨-, h⟩ <;> exact lowS_noSetRes h

/-- A related activation with a result object runs a body lowered by
`funcMem` (`ActRAt.res`), which sets no `resTemp`. -/
theorem ActRAt.memBody {fl : Bool} {ps : List Program} [Profiles ps] {us : List Lc.Unit} {P : Program} {a : C.Act}
    {a' : Lc.Act} (hA : ActRAt fl ps us P a a') {p : C.Ptr} (hp : a.resDest = some p) : MemBody a'.fn := by
  have hm : C.retInMem Target.x86_64_linux P.composites P.enums a.fn.type.ret.ty = true := by rw [hA.res, hp]; rfl
  obtain ⟨n, hS⟩ := funcMem_body hA.fn hm
  exact hS.noSetRes

/-- In a related activation with a result object the code sets no
`resTemp` (`ActRes`). -/
theorem ActRAt.resW {fl : Bool} {ps : List Program} [Profiles ps] {us : List Lc.Unit} {P : Program} {a : C.Act}
    {a' : Lc.Act} {S : St} {K : Lc.Cont} (hA : ActRAt fl ps us P a a') (hr : ActRes a'.fn S K) {p : C.Ptr}
    (hp : a.resDest = some p) : resTemp.idx ∉ stWrites S ∧ resTemp.idx ∉ contWrites K :=
  (hr (hA.memBody hp)).symm

/-- So a step of it, other than a call, keeps `resTemp` (`lcStep_resTemp`). -/
theorem ActRAt.step_resTemp {fl : Bool} {ps : List Program} [Profiles ps] {us : List Lc.Unit} {P : Program} {a : C.Act}
    {a' : Lc.Act} {S : St} {K : Lc.Cont} (hA : ActRAt fl ps us P a a') (hr : ActRes a'.fn S K)
    {us' : List Lc.Unit} {E : C.EnvSpec} {log : List C.Event} {stk m l S' K' a'' stk' m'}
    (hst : Lc.Step us' E log (.stmt S K a' stk m) l (.stmt S' K' a'' stk' m'))
    (hnc : ∀ i, S = .instr i → Cfg.isCall i = false)
    (hcm : ∀ d f sg n al args, S ≠ .callMem d f sg n al args := by intro _ _ _ _ _ _; nofun) :
    ∀ p, a.resDest = some p → a''.temps ⟨.ptr, resTemp⟩ = a'.temps ⟨.ptr, resTemp⟩ :=
  fun _ hp => lcStep_resTemp hst hnc (hA.resW hr hp).1 hcm

/-- So does a step that keeps the stack (`lcStep_resTemp_stk`). -/
theorem ActRAt.stepStk_resTemp {fl : Bool} {ps : List Program} [Profiles ps] {us : List Lc.Unit} {P : Program} {a : C.Act}
    {a' : Lc.Act} {S : St} {K : Lc.Cont} (hA : ActRAt fl ps us P a a') (hr : ActRes a'.fn S K)
    {us' : List Lc.Unit} {E : C.EnvSpec} {log : List C.Event} {stk m l S' K' a'' m'}
    (hst : Lc.Step us' E log (.stmt S K a' stk m) l (.stmt S' K' a'' stk m')) :
    ∀ p, a.resDest = some p → a''.temps ⟨.ptr, resTemp⟩ = a'.temps ⟨.ptr, resTemp⟩ :=
  fun _ hp => lcStep_resTemp_stk hst (hA.resW hr hp).1

/-- A suspended caller with a result object stores the call's result in
a destination other than `resTemp` (`FrameRes`). -/
theorem ActRAt.frameDst {fl : Bool} {ps : List Program} [Profiles ps] {us : List Lc.Unit} {P : Program} {a : C.Act}
    {a' : Lc.Act} {dst : Option ATemp} {k : Lc.Cont} (hA : ActRAt fl ps us P a a') (hf : FrameRes a'.fn dst k) :
    ∀ p, a.resDest = some p → ∀ d ∈ dst, d.2.idx ≠ resTemp.idx :=
  fun _ hp => (hf (hA.memBody hp)).2

/-- **The `Lc` states of a lowered `return x;` past its `copy`**
(`LowSAt.retMem`; `MSAt.retMem`), of the activation `a'` on the stack
`stk'`, whose result object is at `p` (`resTemp`), of `n` bytes; the
scopes to free are `sc`, and `bs'` are the bytes C stores, into the
memory `mS`. In both, `Lc`'s memory is equal up to `extCalls` (`MemEq`)
to `mS`, the result of C's store still pending, not to C's state memory:
the code exposes nothing, and `Lc`'s return to the environment exposes
the stored fragments (`Cfg.RetExpose`) as C's `retOutMem` does.
`copied`: before the `return` of the address; `ret`: the return of the
address, at a positive index (so that a refusal of `Lc` there is a
stutter, `reach_refused`). -/
inductive RetWin (p : C.Ptr) (n : Nat) (sc : List C.BlockId) (bs' : List C.AByte) (mS : C.Mem) (a' : Lc.Act)
    (stk' : List Lc.Frame) : Nat → Lc.State → Prop
  | copied {i S K L B mL} :
      cfg S K = (.ret (some ⟨.ptr, .temp resTemp⟩) :: L, B) →
      B.scopes = sc → MemEq mS mL → meas S K ≤ i → RetWin p n sc bs' mS a' stk' i (.stmt S K a' stk' mL)
  | ret {i K mL} : K.scopes = sc → MemEq mS mL → 0 < i →
      RetWin p n sc bs' mS a' stk' i (.ret (.ptr p) K a' stk' mL)

section
variable (EM : EMatch) (ps : List Program) [Profiles ps] (us : List Lc.Unit)

/-- **The match of states**, of the functions lowered at the flag `fl`
(`ActRAt`, `StRAt`, `StkRAt`). -/
inductive MSAt (fl : Bool) : Nat → Lc.State → C.State → Prop
  | stmt {i s k a stk m S K a' stk' m' P X} : ActRAt fl ps us P a a' →
      X.E = (funcCtx Target.x86_64_linux P a.body).E → X.vars = funcVars a.body → StRAt fl (a'.ctx us) a'.temps X i s k m S K m' → meas S K ≤ i →
      StkRAt EM ps us fl stk stk' → DstChain a'.fn stk' → MSAt fl i (.stmt S K a' stk' m') (.stmt s k a stk m)
  | expr {i e c k a stk m S K a' stk' m' P X} : ActRAt fl ps us P a a' →
      X.E = (funcCtx Target.x86_64_linux P a.body).E → X.vars = funcVars a.body → EM.cur X e c k a m m' (cfg S K).1 (cfg S K).2 a' →
      meas S K ≤ i →
      StkRAt EM ps us fl stk stk' → DstChain a'.fn stk' → (c = .ret → a.resDest = none) →
      MSAt fl i (.stmt S K a' stk' m') (.expr e c k a stk m)
  | ret {i v k a stk m K a' stk' m' P} : ActRAt fl ps us P a a' → k.scopes = K.scopes → RetVal a'.fn.sig.ret v →
      StkRAt EM ps us fl stk stk' → DstChain a'.fn stk' → MemEq m m' → (a.resDest = none ∨ v = .void) →
      MSAt fl i (.ret v K a' stk' m') (.ret v k a stk m)
  | wait {i stk m stk' m'} : StkRAt EM ps us fl stk stk' → (∀ rt, DstChain rt stk') → MemEq m m' →
      MSAt fl i (.wait stk' m') (.wait stk m)
  /-- **The return of a result in memory** (`LowSAt.retMem`): C has
read `x`'s bytes `bs` and is at the return (`C.Step.retOutMem`), whose
store of `bs'` (a padding store of them, `PadStore`) into the result
object at `p` gives `mS`; `Lc` is past its `copy` into the object
(`RetWin`). -/
  | retMem {i t bs k a stk m a' stk' P p n al bs' b off mS} : a.resDest = some p → ActRAt fl ps us P a a' →
      C.objSize (srcL ps).target ((srcL ps).comps a.unit) ((srcL ps).enums a.unit) a.fn.type.ret.ty = some n →
      C.objAlign (srcL ps).target ((srcL ps).comps a.unit) ((srcL ps).enums a.unit) a.fn.type.ret.ty = some al →
      C.PadStore (srcL ps).target ((srcL ps).comps a.unit) ((srcL ps).enums a.unit) a.fn.type.ret.ty bs bs' →
      m.StoreAgg n al p bs' b off mS → StkRAt EM ps us fl stk stk' → DstChain a'.fn stk' →
      RetWin p n k.scopes bs' mS a' stk' i t → MSAt fl i t (.ret (.agg bs) k a stk m)
  /-- **A call returned in memory at statement position** (`MemMRAt`;
Quake Q5 PR C2-low-1b-iii): C evaluates the call `e` in its context `W`
(`MemCtx`: `f(args);`, `LowSAt.callMem`, or the right operand of
`x = f(args);` once its destination is evaluated, `LowSAt.assignMem`).
The full expression's value is discarded: for `f(args);` the call's, for
`x = f(args);` the assignment's, the call's value feeding its store. Its
temporaries `bs` are none while the call's operands are evaluated, and
the call's result object once the call has returned (`.tmps`, also in
the activation's base, `Cont.addBases`); `Lc` lists them in its
activation (`Lc.Act.tmps`). (While the caller is suspended in the call,
the frame relations hold instead: `FrameRAt.internalMem`, `pendingMem`.)
`Lc` runs the rest of the call's code (`code`), the code after it
(`post`: none, or the assignment's `copy`, `MemCtxAt`), then `endFull`
and the lowered continuation. Once an assignment's call has returned a
structure value, the result object holds its bytes (`MemEAt`,
`MemValAt`). The activations are related without the temporaries
(`ActRAt` asks none). -/
  | memExpr {i W e c k bs a stk m S K a' stk' m' P X n code n' post L B} : ActRAt fl ps us P a { a' with tmps := [] } →
      a'.tmps = bs → X.E = (funcCtx Target.x86_64_linux P a.body).E → X.vars = funcVars a.body →
      MemMRAt X.E (a'.ctx us) a'.temps m fl e n code n' → MemCtxAt X.E (a'.ctx us) a'.temps W n n' post →
      MemEAt a'.temps m bs post e →
      ((c = .discard ∧ bs = [] ∧ ∀ v fp, e ≠ .val v fp) ∨ (bs ≠ [] ∧ c = .tmps bs .discard)) →
      LowKAt fl X k L B → cfg S K = (code ++ post ++ .endFull :: L, B) → MemEq m m' → meas S K ≤ i →
      StkRAt EM ps us fl stk stk' → DstChain a'.fn stk' →
      MSAt fl i (.stmt S K a' stk' m') (.expr (W.plug e) c (k.addBases bs) a stk m)
  /-- **The destination of `x = f(args);`** (`LowSAt.assignMem`; Quake Q5
PR C2-low-1b-iii-B-2) while C evaluates it, before the call: the left
operand `kl` against the rest of its lowered code `cl` for its address
`aa` (`MLAt`), of no effect, then the call's lowering (`MemMRAt.src`,
whose result temporary is `p`), the `copy` from the result object, then
`endFull` and the lowered continuation. C's assignment operands are
unsequenced, and the simulation takes the order that evaluates the left
one first, as the lowering does (`MemCtx`). -/
  | memLv {i lv r ty kl k a stk m S K a' stk' m' P X n cl aa n₁ code p kk sz L B} : ActRAt fl ps us P a a' →
      X.E = (funcCtx Target.x86_64_linux P a.body).E → X.vars = funcVars a.body →
      MLAt X.E (a'.ctx us) a'.temps m fl kl n cl aa n₁ → CallFree cl → NoEffR kl →
      MemMRAt X.E (a'.ctx us) a'.temps m fl (.src r) n₁ code (p + 1) →
      lv.ty.ty = .composite kk → lv.ty.quals.volatile = false → AggCopy X.E kk sz →
      LowKAt fl X k L B →
      cfg S K = (cl ++ code ++ .instr (.copy aa (.temp ⟨p⟩) sz (Compile.aggPad X.E.T X.E.P.composites X.E.P.enums kk sz)) ::
        .endFull :: L, B) →
      MemEq m m' → meas S K ≤ i → StkRAt EM ps us fl stk stk' → DstChain a'.fn stk' →
      MSAt fl i (.stmt S K a' stk' m') (.expr (.op (.assign lv r) ty [kl, .src r]) .discard k a stk m)
  | halted {i} : MSAt fl i .halted .halted
  | trapped {i} : MSAt fl i .trapped .trapped
  /-- A refusal of the target matches every C state: the target has
  stopped with a fault (`Sem.LTS.fault`), which C need not match; the
  index is free, for a stutter (`RelAt.refused_step`). -/
  | refused {i s} : MSAt fl i .refused s

/-- `MSAt` without the floats slice. -/
abbrev MS := MSAt EM ps us false

/-- **The overall relation**, at the flag `fl` of the lowering. The
trace logs are equal, and C silently reaches undefined behaviour or an
environment contract violation (`SilentBad`), or silently reaches a
matching state with the invariants. -/
def RelAt (F : Progress.Flags) (E : C.EnvSpec) (i : Nat) (t : Lc.State × List C.Event) (s : C.State × List C.Event) : Prop :=
  t.2 = s.2 ∧ (SilentBad (C.openLTS (srcL ps) E) s ∨
    ∃ s₁, Star (C.openLTS (srcL ps) E) s [] (s₁, s.2) ∧ MSAt EM ps us F.fl i t.1 s₁ ∧ InvAt F ps s₁ ∧ LcRes t.1)

/-- `RelAt` without the floats slice. -/
abbrev Rel := RelAt EM ps us ⟨false, false, false, false, false⟩

/-- What a step lemma gives for the target's step to `t'` with label
`l`, from a C state `s`: a C step with the same label, to undefined
behaviour, to a contract violation of the environment, or to a state
that matches `t'` and has the invariants. -/
def MatchedAt (F : Progress.Flags) (E : C.EnvSpec) (log : List C.Event) (s : C.State) (l : Option C.Event) (t' : Lc.State) : Prop :=
  ∃ s', C.Step (srcL ps) E log s l s' ∧ (s' = .wrong ∨ s' = .envWrong ∨ ∃ i', MSAt EM ps us F.fl i' t' s' ∧ InvAt F ps s')

/-- `MatchedAt` without the floats slice. -/
abbrev Matched := MatchedAt EM ps us ⟨false, false, false, false, false⟩

end

variable {EM : EMatch} {ps : List Program} [Profiles ps] {us : List Lc.Unit} {E : C.EnvSpec} {vo : Bool}

abbrev MS.stmt := @MSAt.stmt EM ps _ us false
abbrev MS.expr := @MSAt.expr EM ps _ us false
abbrev MS.ret := @MSAt.ret EM ps _ us false

/-- A state that has gone wrong is related to every target state. -/
theorem RelAt.bad {am mem : Bool} {fl : Bool} {i t} {s : C.State × List C.Event} (ht : t.2 = s.2) (h : SilentBad (C.openLTS (srcL ps) E) s) :
    RelAt EM ps us ⟨fl, vo, false, am, mem⟩ E i t s := ⟨ht, .inl h⟩

theorem silentBad_wrong (log : List C.Event) : SilentBad (C.openLTS (srcL ps) E) (.wrong, log) :=
  ⟨_, .refl _, .inl trivial⟩

theorem silentBad_envWrong (log : List C.Event) : SilentBad (C.openLTS (srcL ps) E) (.envWrong, log) :=
  ⟨_, .refl _, .inr trivial⟩

/-- **From a step lemma to the simulation's step.** If every matching C
state with the invariants has a matched step for the target's step
`t ⟶ t'`, then the related states' step is matched as `Sem.BSim.step`
asks: C has gone wrong, or C takes at least one step, with the target's
label, to a related state. -/
theorem RelAt.step {am mem : Bool} {fl : Bool} {i : Nat} {t : Lc.State} {log : List C.Event} {s : C.State × List C.Event}
    {l : Option C.Event} {t' : Lc.State}
    (h : RelAt EM ps us ⟨fl, vo, false, am, mem⟩ E i (t, log) s) (hres' : LcRes t → LcRes t')
    (hm : ∀ s₁, MSAt EM ps us fl i t s₁ → InvAt ⟨fl, vo, false, am, mem⟩ ps s₁ → LcRes t → MatchedAt EM ps us ⟨fl, vo, false, am, mem⟩ E log s₁ l t') :
    SilentBad (C.openLTS (srcL ps) E) s ∨ ∃ i' s', RelAt EM ps us ⟨fl, vo, false, am, mem⟩ E i' (t', log ++ l.toList) s' ∧
      (Plus (C.openLTS (srcL ps) E) s l.toList s' ∨ (Star (C.openLTS (srcL ps) E) s l.toList s' ∧ i' < i)) := by
  obtain ⟨hlog, hb | ⟨s₁, hs, hms, hinv, hres⟩⟩ := h
  · exact .inl hb
  · obtain ⟨s₂, hst, hr⟩ := hm s₁ hms hinv hres
    dsimp only at hlog; subst hlog
    have hp : Plus (C.openLTS (srcL ps) E) s l.toList (s₂, s.2 ++ l.toList) := by
      have := hs.trans_plus (Plus.step (l := l) (s' := (s₂, s.2 ++ l.toList)) ⟨hst, rfl⟩ (.refl _))
      simpa using this
    rcases hr with rfl | rfl | ⟨i', hms', hinv'⟩
    · exact .inr ⟨i, _, ⟨rfl, .inl (silentBad_wrong _)⟩, .inl hp⟩
    · exact .inr ⟨i, _, ⟨rfl, .inl (silentBad_envWrong _)⟩, .inl hp⟩
    · exact .inr ⟨i', _, ⟨rfl, .inr ⟨s₂, .refl _, hms', hinv', hres' hres⟩⟩, .inl hp⟩

/-- **A refusal of the target** (a silent step to `.refused`, such as a
placement refusal at a return, `Lc.Step.retOutRefused`) is matched by no C step: the
refused state matches every C state (`MSAt.refused`), at the index `0`,
below every positive index. -/
theorem RelAt.refused_step {am mem : Bool} {fl : Bool} {i : Nat} {t : Lc.State} {log : List C.Event} {s : C.State × List C.Event}
    (h : RelAt EM ps us ⟨fl, vo, false, am, mem⟩ E i (t, log) s) (hi : 0 < i) :
    ∃ i' s', RelAt EM ps us ⟨fl, vo, false, am, mem⟩ E i' (.refused, log) s' ∧
      (Plus (C.openLTS (srcL ps) E) s [] s' ∨ (Star (C.openLTS (srcL ps) E) s [] s' ∧ i' < i)) := by
  obtain ⟨hlog, hb | ⟨s₁, hs, -, hinv⟩⟩ := h
  · exact ⟨0, s, RelAt.bad hlog hb, .inr ⟨.refl _, hi⟩⟩
  · exact ⟨0, s, ⟨hlog, .inr ⟨s₁, hs, .refused, hinv.1, trivial⟩⟩, .inr ⟨.refl _, hi⟩⟩

/-- A silent C step, to a state with the invariants, matches a refusal
of the target (for `RelAt.step`, at the index `0`, whatever the target's). -/
theorem MatchedAt.refused {am mem : Bool} {fl : Bool} {log : List C.Event} {s s' : C.State}
    (hst : C.Step (srcL ps) E log s none s') (hinv : InvAt ⟨fl, vo, false, am, mem⟩ ps s') :
    MatchedAt EM ps us ⟨fl, vo, false, am, mem⟩ E log s none .refused :=
  ⟨s', hst, .inr (.inr ⟨0, .refused, hinv⟩)⟩

/-- No matching state of `Lc` is undefined or a contract violation. -/
theorem msAt_bad {fl : Bool} {i : Nat} {t : Lc.State} {s : C.State} (h : MSAt EM ps us fl i t s) :
    t ≠ .wrong ∧ t ≠ .envWrong := by
  cases h <;> (try (rename_i hw; cases hw)) <;> exact ⟨nofun, nofun⟩

/-- **Undefined behaviour of the target** is matched: no state of `Lc`
that matches is undefined, so C has gone wrong. -/
theorem RelAt.ub {am mem : Bool} {fl : Bool} {i : Nat} {t : Lc.State × List C.Event} {s : C.State × List C.Event}
    (h : RelAt EM ps us ⟨fl, vo, false, am, mem⟩ E i t s) (hu : (Lc.lts us E).ub t) : SilentBad (C.openLTS (srcL ps) E) s := by
  obtain ⟨_, hb | ⟨s₁, _, hms, _⟩⟩ := h
  · exact hb
  · obtain ⟨t, log⟩ := t
    cases t <;> first | exact absurd rfl (msAt_bad hms).1 | exact absurd rfl (msAt_bad hms).2 | cases hu

/-- The same for the environment's contract violations. -/
theorem RelAt.envBad {am mem : Bool} {fl : Bool} {i : Nat} {t : Lc.State × List C.Event} {s : C.State × List C.Event}
    (h : RelAt EM ps us ⟨fl, vo, false, am, mem⟩ E i t s) (hu : (Lc.lts us E).envBad t) : SilentBad (C.openLTS (srcL ps) E) s := by
  obtain ⟨_, hb | ⟨s₁, _, hms, _⟩⟩ := h
  · exact hb
  · obtain ⟨t, log⟩ := t
    cases t <;> first | exact absurd rfl (msAt_bad hms).1 | exact absurd rfl (msAt_bad hms).2 | cases hu

/-- **A trap of the target** is matched by C's. -/
theorem RelAt.trap {am mem : Bool} {fl : Bool} {i : Nat} {t : Lc.State × List C.Event} {s : C.State × List C.Event}
    (h : RelAt EM ps us ⟨fl, vo, false, am, mem⟩ E i t s) (ht : (Lc.lts us E).trap t) :
    SilentBad (C.openLTS (srcL ps) E) s ∨ ∃ s', Star (C.openLTS (srcL ps) E) s [] s' ∧ (C.openLTS (srcL ps) E).trap s' := by
  obtain ⟨_, hb | ⟨s₁, hs, hms, _⟩⟩ := h
  · exact .inl hb
  · obtain ⟨t, log⟩ := t
    refine .inr ⟨(s₁, s.2), hs, ?_⟩
    cases t with
    | trapped => cases hms with | trapped => trivial | retMem _ _ _ _ _ _ _ _ hw => cases hw
    | _ => cases ht

/-- **Termination of the target** is matched: by the environment with no
pending call (the stacks are related, so C's is empty too), or by a
terminated process. -/
theorem RelAt.final {am mem : Bool} {fl : Bool} {i : Nat} {t : Lc.State × List C.Event} {s : C.State × List C.Event}
    (h : RelAt EM ps us ⟨fl, vo, false, am, mem⟩ E i t s) (hf : (Lc.lts us E).final t) :
    SilentBad (C.openLTS (srcL ps) E) s ∨ ∃ s', Star (C.openLTS (srcL ps) E) s [] s' ∧ (C.openLTS (srcL ps) E).final s' := by
  obtain ⟨_, hb | ⟨s₁, hs, hms, _⟩⟩ := h
  · exact .inl hb
  · obtain ⟨t, log⟩ := t
    refine .inr ⟨(s₁, s.2), hs, ?_⟩
    cases t with
    | wait stk' m' =>
      cases hms with
      | wait hstk _ =>
        cases stk' with
        | nil => cases hstk; trivial
        | cons => cases hf
      | retMem _ _ _ _ _ _ _ _ hw => cases hw
    | halted => cases hms with | halted => trivial | retMem _ _ _ _ _ _ _ _ hw => cases hw
    | _ => first | cases hf | cases hms

/-- In the slice, an activation returning to an internal caller has no
result object: the result-object invariant (`Progress.RInv`) allows only
a temporary of the caller's full expression, and the typing has no
temporaries (`TypedCAt`). -/
theorem intRes_none {ps : List Program} {fl vl vo am : Bool} {L : C.Linked} {v : C.Val} {k k' : C.Cont} {a a' : C.Act}
    {e : C.RExpr} {c : C.ExprCont} {stk : List C.Frame} {m : C.Mem}
    (hr : Progress.RInv L (.ret v k a (.internal e c k' a' :: stk) m))
    (ht : TInvAt ps ⟨fl, vo, vl, am, false⟩ (.ret v k a (.internal e c k' a' :: stk) m)) : a.resDest = none := by
  rcases hr.1 with h | ⟨b, -, hb, -⟩
  · exact h
  · obtain ⟨P, -, -, hc, -⟩ := ht _ (List.mem_cons_self ..)
    cases c <;> first | exact hc.elim | simp [C.ExprCont.tmpsOf] at hb

/-- In the slice, a pending call out has no result temporary
(`Act.outDest`): the frame's `PendOutAt` allows only a temporary of its
full expression, and the typing has no temporaries (`TypedCAt`). -/
theorem pend_outDest_none {ps : List Program} {F : Progress.Flags} {fl vo vl am : Bool} {L : C.Linked} {m : C.Mem}
    {f : String} {args : List C.AbiVal} {hist : List C.Event} {rt : QualType} {e : C.RExpr} {c : C.ExprCont} {k : C.Cont}
    {a : C.Act} (hf : Progress.FrameOKAt F L m (.pending f args hist rt e c k a))
    (ht : TypedFAt ps ⟨fl, vo, vl, am, false⟩ (.pending f args hist rt e c k a)) : a.outDest = none := by
  rcases hf.2 with ⟨h, -⟩ | ⟨b, -, -, hb, -⟩
  · exact h
  · obtain ⟨_, -, -, hc, -⟩ := ht
    cases c <;> first | exact hc.elim | simp [C.ExprCont.tmpsOf] at hb

/-- A pending call out whose result type is not returned in memory has
no result temporary (`Act.outDest`), at any `mem`: the frame's
`PendOutAt` gives one only to a result returned in memory. -/
theorem pend_outDest_none_of {F : Progress.Flags} {L : C.Linked} {m : C.Mem}
    {f : String} {args : List C.AbiVal} {hist : List C.Event} {rt : QualType} {e : C.RExpr} {c : C.ExprCont} {k : C.Cont}
    {a : C.Act} (hf : Progress.FrameOKAt F L m (.pending f args hist rt e c k a))
    (hr : C.retInMem L.target (L.comps a.unit) (L.enums a.unit) rt.ty = false) : a.outDest = none := by
  rcases hf.2 with ⟨h, -⟩ | ⟨b, -, h, -⟩
  · exact h
  · rw [hr] at h; cases h

/-! ### No state of the typing invariant at `mem := false` matches a call returned in memory

`MSAt.memExpr` relates the states of a call returned in memory at
statement position (`MemMRAt`). At `mem := false` the typing invariant
has none (`memMR_not_tinvAt`): before the call, its source is not typed
as an expression (`Typed.expr` refuses the call, `srcT_call_notComp`) and
is no statement expression; after it, the full expression has
temporaries (`tinv_no_tmps`). -/

section
open VerifiedCC.Frontend

/-- A call typed as a source expression returns no structure or union
(`Typed.expr` asks `funTypeOk` of its type). -/
theorem srcT_call_notComp {Y : Typed.Ctx} {fl vo am : Bool} {fn args fty gen ty c l}
    (h : SrcTAt Y ⟨fl, vo, false, am, mem⟩ (.mk (.call fn args fty gen) ty c l)) : ∀ c, fty.ret.ty ≠ .composite c := by
  rcases h with h | h | h | ⟨_, _, _, _, _, _, _, _, heq, -⟩ | ⟨⟨⟩, -⟩
  · have hft : Typed.funTypeOk Y.P.enums (Frontend.Slice.callType fty args) fl vo = true := by
      cases fl <;> simp only [Typed.expr, Typed.fltNode, Bool.false_eq_true, ↓reduceIte, Typed.node',
        Bool.and_eq_true, and_assoc] at h <;> exact h.2.1
    exact Frontend.Slice.callType_ret fty args ▸ funTypeOk_notComp hft
  · cases fl <;> simp [Typed.lvalue] at h
  · simp [Typed.callee] at h
  · cases heq

/-- **No state of the typing invariant at `mem := false` is of
`MemMRAt`** under the continuation `MSAt.memExpr` asks. -/
theorem memMR_not_tinvAt {ps : List Program} {X : ECtx} {G : Cfg.Ctx} {ρ : Cfg.Temps} {m₀ : C.Mem} {fl fl' vo am : Bool}
    {e n code n' c k a stk m} {bs : List C.BlockId} (hm : MemMRAt X G ρ m₀ fl e n code n')
    (hc : (c = .discard ∧ bs = [] ∧ ∀ v fp, e ≠ .val v fp) ∨ (bs ≠ [] ∧ c = .tmps bs .discard))
    (ht : TInvAt ps ⟨fl', vo, false, am, false⟩ (.expr e c k a stk m)) : False := by
  rcases hc with ⟨rfl, -, hv⟩ | ⟨-, rfl⟩
  · cases hm with
    | src _ _ hr =>
      obtain ⟨c₀, hc₀⟩ := C.comp_of_retInMem hr
      rcases ht.1 with ⟨P, -, ht, -, -⟩ | ⟨-, P, -, -, ⟨E, body, hpre, hve, -⟩ | hpost⟩
      · cases ht with
        | src h => exact srcT_call_notComp h c₀ hc₀
      · cases hpre
        rcases view_shape hve with ⟨_, _, _, h⟩ | ⟨_, _, _, _, _, _, _, _, _, h⟩ |
          ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h⟩ <;> cases h
      · cases hpost
    | op _ _ _ hr =>
      obtain ⟨c₀, hc₀⟩ := C.comp_of_retInMem hr
      exact tinv_call_notComp (r' := .hole []) ht .here c₀ hc₀
    | done => exact hv _ _ rfl
  · exact tinv_no_tmps ht

/-- `MSAt.memExpr`'s states are of no `InvAt`. -/
theorem InvAt.not_memMR {ps : List Program} [Profiles ps] {X : ECtx} {G : Cfg.Ctx} {ρ : Cfg.Temps} {m₀ : C.Mem}
    {fl fl' vo am : Bool} {e n code n' c k a stk m} {bs : List C.BlockId} (hinv : InvAt ⟨fl', vo, false, am, false⟩ ps (.expr e c k a stk m))
    (hm : MemMRAt X G ρ m₀ fl e n code n')
    (hc : (c = .discard ∧ bs = [] ∧ ∀ v fp, e ≠ .val v fp) ∨ (bs ≠ [] ∧ c = .tmps bs .discard)) : False :=
  memMR_not_tinvAt hm hc hinv.typed


/-- A caller of `TypedFAt` at `mem := false` is suspended in no call
returned in memory (`MemSuspRAt`: its full expression has temporaries,
which `TypedCAt` refuses). -/
theorem typedF_not_memSusp {ps : List Program} [Profiles ps] {us : List Lc.Unit} {fl fl' vo am : Bool}
    {e c k a dst K a'} (h : TypedFAt ps ⟨fl', vo, false, am, false⟩ (.internal e c k a)) (hm : MemSuspRAt ps us fl e c k a dst K a') :
    False := by
  obtain ⟨-, _, _, _, _, _, _, _, -, -, -, -, -, -, -, rfl, -⟩ := hm
  obtain ⟨_, -, -, hc, -⟩ := h
  exact hc

end

end VerifiedCC.Proof.Lower
