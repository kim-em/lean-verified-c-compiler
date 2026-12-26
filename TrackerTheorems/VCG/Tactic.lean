/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.VCG.Eval
import TrackerTheorems.VCG.Body

/-!
# `c_val` and `c_vcg`

* `c_side` discharges a side condition: by `rfl`, `decide`, an
  assumption, the target's facts, `omega` or `bomega`, exactly as listed
  under "What the side tactics match" below. It is extended by adding
  rules for `c_side_ext`.
* `c_val` proves a goal `f .. = v` or `CS X m v r` whose `v` it computes,
  `f` one of `pureVal`, `ptrVal`, `locVal`, `intArith`, `intUnary`,
  `convInt`, `wrapInt`, `condVal`, `opVal`, `ptrEqVal`, `ptrTruthVal`, by the lemmas tagged `@[c_expr]`, then `@[c_val]`,
  then `@[c_val_low]`, in that order within each transparency pass
  (instance transparency; then, for the arithmetic goals `intArith`,
  `intUnary`, `convInt` and `wrapInt` only, default transparency; a
  `pureVal`, `ptrVal`, `locVal` or `CS` goal has the instance pass only),
  so an instance-transparency `@[c_val_low]` rule can be taken before a
  default-transparency `@[c_val]` one. An `@[c_expr]` rule (a whole expression, such as
  `FIRSTBITNZ`) that matches is taken, its side conditions left as goals.
  Otherwise it prefers a lemma whose side conditions `c_side` discharges;
  failing that, the first that applies, the side conditions left as goals;
  a match that would leave a closed goal (no variable) that `decide`
  refutes does not apply. `&&` and `||` compute the left operand once and
  then the rest (`andRest`, `orRest`): the short-circuit case first, taken
  only when its side condition is discharged (`completeOnly`), otherwise
  the right operand's evaluation, with its obligations.
  A goal under hypotheses (`x ≠ 0 → CS ..`) is introduced first; a goal
  whose `v` is given and that no lemma closes at instance transparency
  is tried again as `e = ?r`, taking the first complete candidate (a
  hypothesis, as written or reversed, then the lemmas) whose `?r` is
  shown equal to `v` (a goal `CS X m v r` as `CS X m ?z r`, then `?z = v`).
* `c_first | t₁ | t₂ ..` tries each alternative on the main goal alone,
  taking the first that closes it; the other goals are kept.
* `c_vcg` runs a statement goal `Exec L E log Q (.stmt s k A stk M)` over
  the frame: it applies the rules tagged `@[c_stmt]`, their value premises
  by `c_val` and other premises by `c_side`, and goes on into each rule's
  continuations, introducing the new memory and frame and normalising the
  frame (`c_norm` and the slot updates). It stops at a statement no rule
  covers (a loop's head, `return`'s value given to the caller), and leaves
  the side conditions it could not discharge.
* `c_loop I μ a₀` cuts the loop at the current statement (`vcg_loop`), `a₀` the ghost
  state at entry.

## Limits

These shapes are not covered; on them the tactics fail or leave goals,
by design.
* A body comes through `c_body` (`VCG.Body`), which writes the AST's
  constructors out. An expression behind an ordinary `def` (not an
  `abbrev`) is not unfolded by `c_val`.
* The expressions `c_val` covers are exactly: integer constants; reads
  of a local's slot; `p[i]` for a pointer `p` whose value is
  `.blk b off .whole` (no subobject designation), an `IntsAt` region
  starting at `off`, and a nonnegative index, and
  `a[i]` for a global array; integer arithmetic, comparisons, `!`, unary
  `-` and `~`, and integer conversions over these (`pureVal`); and, as a
  `CS` goal, a conditional `c ? t : e` whose condition `c` is itself of
  that pure kind (`CS.cond'`) and binary integer arithmetic over
  conditionals, which `c_vcg` uses only for a `return`'s value
  (`exec_retCS`). Operands are of integer
  types other than `_Bool` in the frontend's `.int` form, not volatile
  (`intTy`; an enumerated type is not covered). An integer conversion node
  (`intConvKind`: promotions, usual arithmetic conversions, assignment
  conversions and casts) is covered, also to `_Bool`; the frontend's
  `.toBool` node is not, and the frontend emits it for every conversion
  of a non-`_Bool` value to `_Bool` (a cast, an assignment, an
  initialisation, an argument or a `return`), so those are not covered. Anything else (a
  `sizeof`, a read of a scalar global, a conversion or unary operator
  around a conditional, `&&`, `||`, `&x`, a call) is not covered.
* `c_val` evaluates both arms of a conditional: every read on either arm
  needs a value proof from the frame or another hypothesis, also on the
  arm not taken, so an arm that reads through a null pointer, or a local
  whose slot is undefined, is not covered even when it is dead.
* A global subscript's array is named by the reference form
  `.global s none` (a reference `.global s (some name)` through a shared
  symbol is not covered) and is a fixed-length array of integers, so
  typed at the subscript (an `int g[];` declared external and seen before the
  definition is not covered), its element type at the subscript exactly
  the declaration's (a redeclaration through a typedef, `I g[3]`, is not
  covered): its decay's alignment is computed (`decay_intArr`) and the block-alignment
  premise (`BlkAligned`) follows from a hypothesis `∀ blk, m.blocks b =
  some blk → d ∣ blk.align`, or `.. → BlkAligned blk d`, with `d` a
  multiple of it.
* An array read takes the first `IntsAt` fact for its block (pointer or
  global): a context with several regions at one block is not covered.
* Side conditions are left as goals when `c_side` cannot prove them,
  by design. Its arithmetic (`c_arith`) does not bound a product of two
  variables, reason about a quotient or remainder by a variable beyond
  the bounds `c_mod_facts` adds (`a / b ≤ a`, `a % b ≤ a` for naturals),
  or collect bounds (`%`, `/`,
  `c_bound`) from hypotheses rather than the goal.
* The frame is one: when a statement introduces a new memory, `c_vcg`,
  `c_enter` and `c_step` clear the older `Fr` facts (those nothing else
  depends on) and keep the newest, and `c_side`'s frame rules (`IntsAt.ofFr`,
  `IntsAt.blockOfFr`, ..) take the first `Fr` they find; a context with
  several frames is not covered.
* An empty block exits by `vcg_endNil`, which keeps the frame's scopes:
  when the frame tracks that block's scope as an empty innermost scope,
  the enclosing block's exit after it (`vcg_end`, which pops the
  innermost scope) is not covered.
* `locVal` goals are dispatched, but no `locVal` rule is built in; `&x`
  is not covered.
* `vcg_iteInc` covers `if (++x == y)` (and the other increments and
  comparisons) only with the increment's value compared unconverted (an
  integer promotion or usual arithmetic conversion around it is not
  matched). Its premises are discharged as listed under `c_side` below.
* Slots are writable, non-`const`, non-volatile objects aligned to
  their type on x86-64 (`layOf`, `LocalObj`), of a pointer type to an object
  or `void *` (the `.ptr` chunk; a function pointer is not covered) or of
  `char`, `signed char`, `unsigned char`, `short`, `int`, `long`,
  `long long` or their unsigned versions (`kindLay`): a floating local,
  an `__int128` or `_Bool` local, a `const` local and an `_Alignas`
  object are not covered. Values of other integer types supplied by
  hypotheses are still computed with.
* Facts of a function's frame and its activations are found only as
  listed under "What the side tactics match".

## What the side tactics match

Goals and hypotheses are matched after `instantiateMVars` and the removal
of annotations only: any other preprocessing a user does before calling a
tactic (`show`, `change`, a `refine` whose named holes `?x` become parts
of the goal, as in a layout list `?tail` of `ParamsOK` or `DeclsOK`) is
not covered.

Each tactic below reads hypotheses only of the heads listed, as written
(the head constant of the hypothesis's type, not unfolded: a definition
or `abbrev` of its own, `abbrev FnSame := SameFn` say, is not seen), and
proves goals only of the forms listed. A hypothesis or goal outside these
lists is a stated limit, not a defect. "Reversed" means an equation
`a = b` used as `b = a`, or `a ≠ b` as `b ≠ a`. "Up to bindings" means
the activations compared after removing `bindFrom` on both sides. A
"bare read of `y`" is the expression
`.mk (.conv .lvalue (.mk (.var (.local y)) ty .lvalue l) f₁ f₂ []) ty' cat l'`.

* Assumption (`c_assum`, in `c_side` and `c_ret`): a hypothesis
  equal to the goal at reducible transparency, or, for a goal `a = b` or
  `a ≠ b`, its reverse.
* The target (`c_tgt`, in `c_side`, `c_val` and `c_arith`): the
  hypotheses `L.target = T` and `T = L.target` (head `Eq`, one side
  `Linked.target L`, the other not a `Linked.target`), and through one
  hypothesis `K.target = L.target` (either orientation) the fact
  `L.target = T` from `K.target = T` (and the other way), rewritten with.
  Covered: a closed `T` (a term with no free variable or metavariable,
  such as `.x86_64_linux`), and an open `T` (a
  variable or other term) only as the sole fact of its link (directly or
  through one link equation), each fact's left-hand side `L.target`
  mentioning no other link's target (`(K L.target).target = T` is not
  covered). A link with several facts of which one is open, and two
  steps of link equations, are not covered. `c_tgt` only
  rewrites; its callers then normalise (`c_norm` and the width lemmas in
  `c_side` and `c_arith`, the value check in `c_val`).
* `c_arith`, a goal decided by `omega` (or `bomega`, or `split` then
  `omega`) after `simp only` over the target, `Fits`, `FitsSigned`,
  `cmpNum` and numeral reduction. It keeps the hypotheses whose type is,
  as written: `a = b` with `a b` of type `Nat`, `Int`, `Bool` or `Target`
  after reducible unfolding (so `BlockId`); `a < b`, `a ≤ b`, `a > b`,
  `a ≥ b`, `a ≠ b`; `¬ p` for any `p`; `Fits ..`, `FitsSigned ..`; and
  `p ∧ q`, `p ∨ q`, `p ↔ q` whose two sides are each of these; and,
  from a hypothesis `p ∧ q` not kept whole, each conjunct of these kinds
  (recursively). Every other hypothesis is cleared before `omega` (a
  fact behind `→`, a `∀`, a `∃`, an `∨`/`↔` with a side of another kind;
  propositions only: data declarations and implementation details stay)
  where the goal and the later hypotheses do not depend on it; one they
  depend on stays. `c_mod_facts` adds facts for terms of the goal only
  with no loose bound variable (a subterm under a binder that mentions
  none of its bound variables is collected): natural `%`, `/`, `>>>` and
  `&&&` (of type `Nat` after reducible unfolding, so `BlockId`) bounded by
  their left operand (`&&&` by both), `Int.tdiv`/`Int.tmod` by the Euclidean ones (`tdiv_cases`,
  `tmod_cases`), `BitVec.toNat` bounds, and the `@[c_bound]` lemmas.
* Not covered anywhere in this list: a fact whose other side mentions
  the projection it rewrites (a target `T` that mentions a
  `Linked.target`, as in `L.target = if c then .x86_64_linux else
  L.target`; a `SameFn` activation, or a fact's activation, that mentions
  the goal activation's `unit`, `fn`, `localVar` or `declVol`, as in
  `SameFn (Act.start (A.unit / 1) d fb) A`). On it the tactics may fail
  or exhaust their recursion depth.
* `c_side`, for `vcg_iteInc`'s agreement premise
  `∀ e₀, Sub e₀ R → ValsAgree X (storeMem M s.b n v) M e₀` and avoidance
  premise `LoadsAvoid X M s.b R`, only when `R` is a bare read of a local
  `y`: from a hypothesis `Fr L m₀ A S M` (the one `‹Fr _ _ _ _ _›`
  finds) and either the slots' lookups reducing by `rfl` (a frame written
  out), or hypotheses `look S x = some s` (the stored slot, `s` a
  variable or a `Slot` constructor; each such hypothesis tried, newest
  first) and `look S y = some t` (found by `c_assum`), with `x ≠ y` by
  `decide` or `c_assum`. A constant, arithmetic or a converted read as
  `R` is not covered.
* `c_side`, block alignment: a goal `∀ blk, m.blocks b = some blk → d ∣
  blk.align` from a hypothesis of that form (lookup written
  `m.blocks b = some blk`, each such hypothesis tried) with `d ∣ d'` by
  `decide` or an assumption, or through the frame from a hypothesis
  `IntsAt ..` (each tried) and one of that form (`IntsAt.blockOfFr`);
  a goal `∀ blk, m.blocks b = some blk → BlkAligned blk d` the same way
  into its first case (recorded alignment), or from a hypothesis of that
  form (a fixed address, say) with `d` dividing its alignment, directly or
  through the frame (`BlkAligned.mono`); the decay alignment by
  `decay_intArr`.
* `c_side`, regions: a goal `IntsAt M b ..` by `IntsAt.ofFr` from an
  `IntsAt` of the frame's base memory, every premise an assumption; a
  goal `∀ blk, M.blocks b = some blk → P blk` by `IntsAt.blockOfFr` from
  such an `IntsAt` and the same property at the base memory, every
  premise an assumption.
* `c_side`, activation facts: at the goal's activation up to bindings
  (`bindFrom_localVar`, `declVol_bindFrom` for locals and globals, `bindFrom_unit`,
  `bindFrom_fn`, `bindFrom_body`), an assumption or a reversed one; and
  across one hypothesis `SameFn A B` (each tried, in either direction,
  its endpoints up to bindings) the goals `A.localVar x = some lv`,
  `declVol ⟨L, A⟩ (.local x) = false` and those about `A.unit`, from a
  hypothesis of the same form at the other activation (or reversed), or
  by `rfl`/`decide`/the target after rewriting (the target also for the
  declaration and volatility goals): the target closes the rewritten
  goal by `rfl`/`decide`, and is not used to match a hypothesis (a goal
  that needs the target, the `SameFn` fact and another fact together is
  one from several hypotheses; the same for the goal's own activation up
  to bindings). Not covered: other facts
  across `SameFn` (the function or body, a global's volatility, another
  activation's `DeclsOK`), two `SameFn` steps, and a fact that follows
  only from several hypotheses together.
* `c_side`, the rest, as listed in its rules: `rfl`; `decide`; `∃ x, _ =
  _` by `⟨_, rfl⟩`; `ParamsOK`/`DeclsOK` over a list one element at a
  time (`c_spine`), the rest of the list possibly an assumption;
  `IntParam`/`PtrParam` on x86-64 by `rfl` premises; `volFree` and the
  object predicates by `simp`; a structure of propositions by
  `constructor`; `Fits` with no free variable by `decide`; then
  `c_arith`.
* `c_ret hk`: a goal `Exec L E log Q (.ret (.int v) k A stk M)` with a
  hypothesis `Fr L m₀ A S M`; the scopes `k.scopes = scopes S` by
  `c_assum` or by `simp` over `Cont.scopes` and `scopes` (a continuation
  written out); the function `A.fn = d` by `c_assum`, by `bindFrom_fn`
  and `Act.start` then `c_assum` (also in the hypotheses), or across one
  hypothesis `SameFn A B` (each tried, in either direction, endpoints up
  to bindings) from `B.fn = d` (or reversed) or `Act.start` reducing. The
  value's equation `v = R` is left.
* `layOf` (a block's local layouts in `c_vcg`, `c_enter`, `c_step`): the
  declaration of `x` at `A` up to bindings, from `A.localVar x` reducing
  by `whnf` to `some lv`, or a hypothesis `A'.localVar x = some lv` (or
  reversed) with `A'` equal to `A` up to bindings; failing both, through
  hypotheses `SameFn A B` (either direction, up to bindings, several
  steps: within an activation the first declaration found is taken, and
  if no layout follows from it the search goes on to the next related
  activation). The layout is that of the
  first of these types that determines one: `lv.type` itself, then the
  `T` of each hypothesis `lv.type = T` (or reversed); a type determines
  one when it reduces by `whnf` to `QualType.mk ct ..` with `ct`
  reducing to `.pointer _` (the `.ptr` layout) or `.int k` with `k`
  reducing to one of the `kindLay` kinds.
-/

namespace VerifiedCC.Logic.VCG

open Lean Meta Elab Tactic
open VerifiedCC.C VerifiedCC.Logic LeanCFrontend

initialize registerTraceClass `c_vcg

/-- Fails (an exception) if goals are left. Unlike `done`, which logs
the goals and admits them, it assigns nothing: inside `Tactic.run`,
which swallows `done`'s abort, `done` would report success. -/
elab "c_done" : tactic => do
  unless (← getUnsolvedGoals).isEmpty do throwError "c_done: goals left"

/-- A target `v` followed along the rewrites `rew` (`(U, U = V)`), with
the proof `v = v'`. -/
def followTgt (rew : Array (Expr × Expr)) (v : Expr) : MetaM (Expr × Expr) := do
  let mut v := v
  let mut pf ← mkEqRefl v
  for _ in [0:rew.size + 1] do
    let mut moved := false
    for (u, e) in rew do
      if ← withNewMCtxDepth (withReducible (isDefEq u v)) then
        pf ← mkEqTrans pf e
        let some (_, _, w) := (← inferType e).eq? | break
        v := w; moved := true; break
    unless moved do break
  return (v, pf)

/-- The hypotheses `L.target = T` of the context, every link's, `T` not
another link's target (`T = L.target` reversed); and, through one
equation `K.target = L.target` (either orientation), `L.target = T` from
`K.target = T` (and the other way); then one representative per link
(module documentation, "The target"). An equation between two links'
targets is not itself a rewrite: oriented one way, it would compete with
`K.target = T`. -/
def targetHyps : MetaM (Array Expr) := do
  let mut out := #[]
  let mut links := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let t := (← instantiateMVars d.type).cleanupAnnotations
    unless t.isAppOfArity ``Eq 3 do continue
    let lhs := t.appFn!.appArg!; let rhs := t.appArg!
    let pl := lhs.isAppOfArity ``Linked.target 1; let pr := rhs.isAppOfArity ``Linked.target 1
    if pl && pr then links := links.push d.toExpr
    else if pl then out := out.push d.toExpr
    -- Reversed, `T = L.target`.
    else if pr then out := out.push (← mkEqSymm d.toExpr)
  let direct := out
  for h in links do
    for h' in [h, ← mkEqSymm h] do
      -- `h' : K.target = L.target`: `L.target = T` from `K.target = T`.
      let some (_, k, _) := (← inferType h').eq? | continue
      for q in direct do
        let some (_, k', _) := (← inferType q).eq? | continue
        if ← withNewMCtxDepth (withReducible (isDefEq k k')) then
          out := out.push (← mkEqTrans (← mkEqSymm h') q)
  -- One representative per link: its first closed target if it has one,
  -- else its first fact. The link's other facts `K.target = U` with `U`
  -- open become `U = R` (rewriting `U` to the representative's `R`); its
  -- other closed ones are dropped (equal to `R`, or the context false).
  let mut res := #[]
  let mut reps : Array (Expr × Expr) := #[]
  let closed (q : Expr) : MetaM Bool := do
    let some (_, _, v) := (← inferType q).eq? | return false
    let v ← instantiateMVars v
    return !(v.hasFVar || v.hasMVar)
  for pass in [true, false] do
    for q in out do
      if (← closed q) != pass then continue
      let some (_, k, _) := (← inferType q).eq? | continue
      if ← reps.anyM (fun (k', _) => withNewMCtxDepth (withReducible (isDefEq k k'))) then continue
      reps := reps.push (k, q)
      res := res.push q
  -- The rewrites `U = R` between targets, kept acyclic: each side first
  -- followed along the rewrites already chosen, and none added between
  -- targets already the same.
  let mut rew : Array (Expr × Expr) := #[]
  for q in out do
    if res.contains q then continue
    if ← closed q then continue
    let some (_, k, _) := (← inferType q).eq? | continue
    for (k', r) in reps do
      if ← withNewMCtxDepth (withReducible (isDefEq k k')) then
        -- `e : U = R`.
        let e ← mkEqTrans (← mkEqSymm q) r
        let some (_, u, v) := (← inferType e).eq? | break
        let (u', pu) ← followTgt rew u
        let (v', pv) ← followTgt rew v
        if ← withNewMCtxDepth (withReducible (isDefEq u' v')) then break
        if v'.hasFVar && !(u'.hasFVar) then break
        -- `u' = v'` from `u = u'`, `u = v` and `v = v'`.
        let e' ← mkEqTrans (← mkEqTrans (← mkEqSymm pu) e) pv
        rew := rew.push (u', e')
        break
  return res ++ rew.map (·.2)

/-- `simp only` with the rewrites `targetHyps` selects (one representative
fact per link, the others as rewrites into it; module documentation, "The
target"), at the goal; `c_tgt_all` at every hypothesis too. Fails if
there is no target hypothesis, or if `simp only` fails (nothing changes
and the goal is not closed; it can close a goal such as `1 = 1`). -/
elab "c_tgt" : tactic => withMainContext do
  let hs ← targetHyps
  if hs.isEmpty then throwError "c_tgt: no target hypothesis"
  -- Pre-rewrites (`↓`): an outer link's target before its argument's.
  let ids ← hs.mapM fun h => do `(Lean.Parser.Tactic.simpLemma| ↓ $(← Term.exprToSyntax h):term)
  evalTactic (← `(tactic| simp only [$ids,*]))

/-- `c_tgt` at every hypothesis too. -/
elab "c_tgt_all" : tactic => withMainContext do
  let hs ← targetHyps
  if hs.isEmpty then throwError "c_tgt_all: no target hypothesis"
  let ids ← hs.mapM fun h => do `(Lean.Parser.Tactic.simpLemma| ↓ $(← Term.exprToSyntax h):term)
  evalTactic (← `(tactic| simp only [$ids,*] at *))

/-- Extension point of `c_side`: add `macro_rules | `(tactic| c_side_ext) => ..`. -/
syntax "c_side_ext" : tactic
macro_rules | `(tactic| c_side_ext) => `(tactic| fail "c_side_ext: no rule")

/-- A truncated remainder by the Euclidean one (`%`), which `omega`
handles for a literal divisor. -/
theorem tmod_cases (a b : Int) : (0 ≤ a → a.tmod b = a % b) ∧ (a < 0 → a.tmod b = -((-a) % b)) :=
  ⟨Int.tmod_eq_emod_of_nonneg, fun h => by
    rw [← Int.tmod_eq_emod_of_nonneg (by omega), Int.neg_tmod, Int.neg_neg]⟩

/-- A truncated quotient by the Euclidean one (`/`), which `omega`
handles for a literal divisor. -/
theorem tdiv_cases (a b : Int) : (0 ≤ a → a.tdiv b = a / b) ∧ (a < 0 → a.tdiv b = -((-a) / b)) :=
  ⟨Int.tdiv_eq_ediv_of_nonneg, fun h => by
    rw [← Int.tdiv_eq_ediv_of_nonneg (by omega), Int.neg_tdiv, Int.neg_neg]⟩

/-- Add bounds for `omega` on the goal's terms it takes as atoms or
cannot bound: `a % b ≤ a` and `a / b ≤ a` for naturals, a truncated
quotient and remainder by the Euclidean ones (`tdiv_cases`, `tmod_cases`), and those of shifts, masks,
`BitVec.toNat` and the registered `@[c_bound]` facts. -/
elab "c_mod_facts" : tactic => withMainContext do
  let t ← instantiateMVars (← getMainTarget)
  let r ← IO.mkRef (#[] : Array Expr)
  -- A subterm under a binder (with loose bound variables) is skipped:
  -- the traversal is raw (`Expr.forEach`), binders not opened.
  t.forEach fun e => do
    if e.hasLooseBVars then return
    if (e.isAppOfArity ``HMod.hMod 6 || e.isAppOfArity ``HDiv.hDiv 6 || e.isAppOfArity ``HShiftRight.hShiftRight 6
        || e.isAppOfArity ``HAnd.hAnd 6) then
      -- Up to reducible unfolding (`BlockId` is `Nat`).
      if (← whnfR e.getAppArgs[0]!).isConstOf ``Nat then r.modify (·.push e)
    if e.isAppOfArity ``BitVec.toNat 2 || e.isAppOfArity ``Int.tdiv 2 || e.isAppOfArity ``Int.tmod 2 then
      r.modify (·.push e)
  -- The `@[c_bound]` lemmas of the goal's applications.
  let bounds ← labelled `c_bound
  let r2 ← IO.mkRef (#[] : Array Expr)
  t.forEach fun e => do
    if e.hasLooseBVars then return
    if let .const _ _ := e.getAppFn then
      unless bounds.isEmpty || e.getAppNumArgs == 0 do r2.modify (·.push e)
  for e in ← r2.get do
    for nm in bounds do
      let s ← saveState
      try
        let lem ← mkConstWithFreshMVarLevels nm
        let (xs, _, concl) ← forallMetaTelescopeReducing (← inferType lem)
        let lhs := concl.appFn!.appArg!
        -- Heads compared by name: a universe-polymorphic lemma's fresh level
        -- metavariables are instantiated by `isDefEq` below.
        unless lhs.getAppFn.constName? == e.getAppFn.constName? do s.restore; continue
        unless ← isDefEq lhs e do s.restore; continue
        let pf ← instantiateMVars (mkAppN lem xs)
        if pf.hasExprMVar then s.restore; continue
        let g ← getMainGoal
        let g ← g.assert `hbd (← inferType pf) pf
        let (_, g) ← g.intro1P
        replaceMainGoal [g]
      catch _ => s.restore
  for e in ← r.get do
    if e.isAppOfArity ``BitVec.toNat 2 then
      let pf ← mkAppM ``BitVec.isLt #[e.appArg!]
      let g ← getMainGoal
      let g ← g.assert `hbv (← inferType pf) pf
      let (_, g) ← g.intro1P
      replaceMainGoal [g]
      continue
    if e.isAppOfArity ``Int.tdiv 2 || e.isAppOfArity ``Int.tmod 2 then
      let pf ← mkAppM (if e.isAppOfArity ``Int.tdiv 2 then ``tdiv_cases else ``tmod_cases) #[e.appFn!.appArg!, e.appArg!]
      let g ← getMainGoal
      let g ← g.assert `htd (← inferType pf) pf
      let (_, g) ← g.intro1P
      replaceMainGoal [g]
      continue
    let a := e.getAppArgs[4]!
    let b := e.getAppArgs[5]!
    let pf ← if e.isAppOfArity ``HMod.hMod 6 then mkAppM ``Nat.mod_le #[a, b]
      else if e.isAppOfArity ``HDiv.hDiv 6 then mkAppM ``Nat.div_le_self #[a, b]
      else if e.isAppOfArity ``HShiftRight.hShiftRight 6 then mkAppM ``Nat.shiftRight_le #[a, b]
      else mkAppOptM ``Nat.and_le_left #[a, b]
    if e.isAppOfArity ``HAnd.hAnd 6 then
      let pf' ← mkAppOptM ``Nat.and_le_right #[a, b]
      let g ← getMainGoal
      let g ← g.assert `hmod (← inferType pf') pf'
      let (_, g) ← g.intro1P
      replaceMainGoal [g]
    let g ← getMainGoal
    let g ← g.assert `hmod (← inferType pf) pf
    let (_, g) ← g.intro1P
    replaceMainGoal [g]

/-- A hypothesis `c_arith` keeps (`c_arith_prep`). -/
partial def arithKeep (t : Expr) : MetaM Bool := do
  let t := (← instantiateMVars t).cleanupAnnotations
  if t.isAppOfArity ``Eq 3 then
    -- Up to reducible unfolding (`BlockId` is `Nat`).
    let ty ← whnfR (← instantiateMVars t.appFn!.appFn!.appArg!)
    return ty.isConstOf ``Nat || ty.isConstOf ``Int || ty.isConstOf ``Target || ty.isConstOf ``Bool
  if t.isAppOfArity ``LT.lt 4 || t.isAppOfArity ``LE.le 4 || t.isAppOfArity ``GT.gt 4 ||
    t.isAppOfArity ``GE.ge 4 || t.isAppOfArity ``Ne 3 then return true
  if t.isAppOfArity ``Not 1 then return true
  if t.isAppOfArity ``Fits 3 || t.isAppOfArity ``FitsSigned 2 then return true
  if t.isAppOfArity ``And 2 || t.isAppOfArity ``Or 2 || t.isAppOfArity ``Iff 2 then
    return (← arithKeep t.appFn!.appArg!) && (← arithKeep t.appArg!)
  return false

/-- The conjuncts of each conjunction `c_arith_prep` would not keep whole,
those it keeps as hypotheses of their own (`h : n < 4 ∧ p` gives
`n < 4`). -/
elab "c_arith_split" : tactic => withMainContext do
  let mut g ← getMainGoal
  let mut work : List (Expr × Expr) := []
  for d in (← getLCtx).decls.toList do
    let some d := d | continue
    if d.isImplementationDetail then continue
    unless (← instantiateMVars d.type).cleanupAnnotations.isAppOfArity ``And 2 do continue
    work := work ++ [(d.toExpr, d.type)]
  -- Each expansion is of a strict subterm: the work ends.
  let mut fuel := 1000000
  while fuel > 0 do
    fuel := fuel - 1
    let (pf, t) :: rest := work | break
    work := rest
    let t := (← instantiateMVars t).cleanupAnnotations
    unless t.isAppOfArity ``And 2 do continue
    if ← arithKeep t then continue
    let a := t.appFn!.appArg!; let b := t.appArg!
    for (q, u) in [(mkApp3 (mkConst ``And.left) a b pf, a), (mkApp3 (mkConst ``And.right) a b pf, b)] do
      if ← arithKeep u then
        let g' ← g.assert `hand u q
        let (_, g'') ← g'.intro1P
        g := g''
      else work := work ++ [(q, u)]
  replaceMainGoal [g]

/-- Clear the hypotheses `c_arith` does not use (`arithKeep`: any but
equalities of naturals (block numbers too), integers, Booleans and targets, relations,
negations, `Fits` and `FitsSigned`, and their `∧`, `∨`, `↔`), where
the goal's dependencies allow, so that its `simp at *` sees few
statements or frames. A negation is kept whatever it negates. -/
elab "c_arith_prep" : tactic => withMainContext do
  let mut g ← getMainGoal
  for d in (← getLCtx).decls.toList.reverse do
    let some d := d | continue
    if d.isImplementationDetail then continue
    unless ← isProp d.type do continue
    unless ← arithKeep d.type do
      try g ← g.clear d.fvarId catch _ => pure ()
  replaceMainGoal [g]

/-- Fails unless the goal is `Fits ..` with no free variable (a constant
reached by name, `Fits true 4 vidT`, say: `omega` takes it as an atom). -/
elab "c_is_closed_fits" : tactic => do
  let ty := (← instantiateMVars (← getMainTarget)).cleanupAnnotations
  unless ty.isAppOfArity ``Fits 3 && !ty.hasFVar && !ty.hasMVar do throwError "c_is_closed_fits: no"

/-- The elements of a list literal, up to `whnf`. -/
partial def listElems (e : Expr) : MetaM (List Expr) := do
  let e ← whnf e
  if e.isAppOfArity ``List.cons 3 then return e.appFn!.appArg! :: (← listElems e.appArg!)
  if e.isAppOfArity ``List.nil 1 then return []
  throwError "c_vcg: not a list{indentExpr e}"

/-- Fails unless the goal, under its `∀`s and `→`s, is an application of
`n` (a cheap guard before a search over the hypotheses). -/
elab "c_target_is " n:ident : tactic => do
  let mut ty := (← instantiateMVars (← getMainTarget)).cleanupAnnotations
  -- Annotations (`noImplicitLambda`, say) stripped at each binder.
  while ty.isForall do ty := ty.bindingBody!.cleanupAnnotations
  unless ty.getAppFn.isConstOf (← realizeGlobalConstNoOverload n) do throwError "c_target_is: no"

/-- For the scopes `S` of the newest `Fr _ _ _ S _` or `FrB _ _ _ _ S _` written out (a list of
`Scope` literals of `Slot` literals), a hypothesis `look S x = some s` for
each slot's name `x` (by `rfl`), for the lookup-hypothesis route of
`c_side`. -/
elab "c_frame_looks" : tactic => withMainContext do
  let mut fr? : Option Expr := none
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let t := (← instantiateMVars d.type).cleanupAnnotations
    if t.isAppOfArity ``Fr 5 then fr? := some (t.getAppArgs[3]!)
    if t.isAppOfArity ``FrB 6 then fr? := some (t.getAppArgs[4]!)
  let some S := fr? | throwError "c_frame_looks: no frame"
  let mut names : Array Expr := #[]
  for sc in ← listElems S do
    for sl in ← listElems (← whnf (mkApp (mkConst ``Scope.σ) sc)) do
      -- The slot's name as written in its literal (any term).
      names := names.push (← whnfR (mkApp (mkConst ``Slot.x) sl))
  if names.isEmpty then throwError "c_frame_looks: no slot"
  for x in names do
    let Sx ← Term.exprToSyntax S
    let xx ← Term.exprToSyntax x
    try evalTactic (← `(tactic| have _ : look $Sx $xx = some _ := rfl)) catch _ => pure ()

/-- Extension point of `c_side`, tried first after the frame-read rules
(`FrB.agreeRd`, `FrB.avoidRd`), the closed `Fits` check and the list
normalisation: add
`macro_rules | `(tactic| c_side_pre) => ..`. -/
syntax "c_side_pre" : tactic
macro_rules | `(tactic| c_side_pre) => `(tactic| fail "c_side_pre: no rule")

/-- The ambiguities of integers and block pointers join any memory
(`AmbJoin`, `amb_none`): an entry's arguments, a store's bytes. Only an
`AmbJoin` goal: `amb_none` tries a hypothesis first. -/
macro_rules | `(tactic| c_side_pre) => `(tactic| (show AmbJoin _ _; amb_none))

/-- The arithmetic of a side condition, the target's widths evaluated by the
registered `c_norm` width lemmas (shipped for the x86-64 integer kinds
other than `_Bool`; another target or kind leaves the width an atom). -/
syntax "c_arith" : tactic
macro_rules
  | `(tactic| c_arith) => `(tactic| focus (
      c_arith_split
      c_arith_prep
      (try c_tgt_all)
      (try simp only [c_norm, FitsSigned, Fits, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, Nat.reduceSub, Nat.reducePow, Nat.reduceMul, Nat.reduceAdd,
        Int.reducePow, Int.reduceNeg, Int.reduceToNat, ne_eq, ← Int.natCast_emod, ← Int.natCast_ediv,
        Int.tdiv_one, Int.tmod_one, cmpNum, decide_eq_true_eq] at *)
      all_goals (try c_mod_facts)
      -- The last `omega` only reports the arithmetic failure.
      all_goals first | omega | bomega | (split <;> omega) | omega))

/-- `constructor` on a goal of a structure of propositions (not `∃`, no
data fields). -/
elab "c_prop_ctor" : tactic => do
  let g ← getMainGoal
  let ty := (← instantiateMVars (← g.getType)).cleanupAnnotations
  let .const n _ := ty.getAppFn | throwError "c_prop_ctor: not a structure"
  unless isStructure (← getEnv) n || n == ``And do throwError "c_prop_ctor: not a structure"
  unless ← isProp ty do throwError "c_prop_ctor: not a proposition"
  let gs ← g.constructor
  for g' in gs do
    unless ← isProp (← g'.getType) do throwError "c_prop_ctor: a data field"
  replaceMainGoal gs

/-- `lhs = ?x`, `?x` not yet known: `?x` is `lhs` reduced (a list of
names), or, `lhs` closed, its constructor form (`ctorForm`, by the
kernel; the right side then any pattern with unknowns, `some ?g`). -/
elab "c_eval_rfl" : tactic => withMainContext do
  let g ← getMainGoal
  let ty := (← instantiateMVars (← g.getType)).cleanupAnnotations
  unless ty.isAppOfArity ``Eq 3 do throwError "c_eval_rfl: not an equation"
  let rhs := ty.appArg!
  unless rhs.hasExprMVar do throwError "c_eval_rfl: the right side is known"
  let lhs := ty.appFn!.appArg!
  -- A closed left side (a lookup in the program, say): its constructor
  -- form, by the kernel.
  if !lhs.hasFVar && !lhs.hasMVar then
    let v ← ctorForm lhs
    unless ← isDefEq rhs v do throwError "c_eval_rfl: cannot assign"
    g.assign (← mkEqRefl v)
    replaceMainGoal []; return
  unless rhs.isMVar do throwError "c_eval_rfl: the right side is known"
  unless (← instantiateMVars (← inferType rhs)) == mkApp (mkConst ``List [0]) (mkConst ``String) do
    throwError "c_eval_rfl: not a list of names"
  let v ← Meta.reduce lhs (explicitOnly := false)
  unless ← isDefEq rhs v do throwError "c_eval_rfl: cannot assign"
  g.assign (← mkEqRefl v)
  replaceMainGoal []

/-- Fails unless the goal is an `∃`. -/
elab "c_is_exists" : tactic => do
  let ty := (← instantiateMVars (← getMainTarget)).cleanupAnnotations
  unless ty.isAppOf ``Exists do throwError "c_is_exists: not an ∃"

/-- `first` over alternatives that must close the goal, each without
error recovery, and a runtime exception of an alternative (the
recursion depth reached in unfolding a large program, say) its failure,
not the whole tactic's. -/
syntax "c_first " withPosition((ppDedent(ppLine) colGe "| " tacticSeq)+) : tactic
elab_rules : tactic
  | `(tactic| c_first $[| $tacs]*) => do
    -- The main goal alone: the siblings are restored after it closes.
    let (g, rest) ← match ← getUnsolvedGoals with
      | g :: rest => pure (g, rest)
      | [] => throwError "c_first: no goals"
    for t in tacs do
      let s ← saveState
      let ok ← tryCatchRuntimeEx (do
          setGoals [g]
          withoutRecover (evalTactic t)
          unless (← getUnsolvedGoals).isEmpty do throwError "c_first: goals left"
          pure true)
        fun _ => do s.restore; pure false
      if ok then setGoals rest; return
    throwError "c_first: no alternative applies"

/-- A side goal about the goal's activation by the newest `SameFn`
hypothesis (`c_side`): a declaration, its volatility or the unit,
through any block bindings. -/
macro "c_samefn_side" : tactic => `(tactic| first
  | ((try simp only [bindFrom_localVar, declVol_bindFrom]); rw [‹SameFn _ _›.localVar] <;>
      first | rfl | c_assum | (c_tgt <;> first | rfl | c_assum))
  | ((try simp only [bindFrom_localVar, declVol_bindFrom]); rw [‹SameFn _ _›.declVol] <;>
      first | rfl | c_assum | (c_tgt <;> first | rfl | c_assum))
  | (simp only [VerifiedCC.Logic.declVol]; (try simp only [bindFrom_localVar]); rw [‹SameFn _ _›.localVar] <;>
      first | rfl | c_assum | (c_tgt <;> first | rfl | c_assum))
  -- The rewrite may close the goal: what follows runs on the goals left.
  | (simp only [bindFrom_unit, ‹SameFn _ _›.unit, VerifiedCC.C.Act.start] <;> first | rfl | decide)
  | ((try simp only [bindFrom_unit, ‹SameFn _ _›.unit]) <;> c_tgt <;> first | rfl | decide)
  | (simp only [bindFrom_unit, ‹SameFn _ _›.unit] <;> c_assum)
  | (simp only [‹SameFn _ _›.unit, bindFrom_unit, VerifiedCC.C.Act.start] <;> c_assum)
  | (simp only [bindFrom_localVar, declVol_bindFrom, bindFrom_unit, ‹SameFn _ _›.localVar, ‹SameFn _ _›.declVol,
      ‹SameFn _ _›.unit] at * <;> c_assum))

/-- A side condition (module documentation). -/
syntax "c_side" : tactic

/-- `ParamsOK`/`DeclsOK` over a list, one element at a time (not by
nested `c_side`: the recursion depth grows with the list's length): each
step's other premises by `c_side`. -/
elab "c_spine" : tactic => do
  let rules : List (Name × List Name × List Name) :=
    [(``ParamsOK, [``ParamsOK.nil'], [``ParamsOK.consInt, ``ParamsOK.consPtr]),
     (``DeclsOK, [``DeclsOK.nil'], [``DeclsOK.cons'])]
  let mut g ← getMainGoal
  -- The caller's other goals, restored at the end.
  let rest0 := (← getUnsolvedGoals).drop 1
  let head (g : MVarId) : MetaM Name := do
    return (← instantiateMVars (← g.getType)).cleanupAnnotations.getAppFn.constName?.getD .anonymous
  let some (H, nils, conss) := rules.find? (·.1 == (← head g)) | throwError "c_spine: not a list condition"
  -- A closed list (`b.params.toList` of a large unit, say) in constructor
  -- form first, by the kernel: matching `p :: ps` against it in `whnf`
  -- unfolds the unit.
  let ty := (← instantiateMVars (← g.getType)).cleanupAnnotations
  let xs := ty.getAppArgs[2]!
  if !xs.hasFVar && !xs.hasMVar && !xs.isAppOf ``List.cons && !xs.isAppOf ``List.nil then
    try
      let xs' ← ctorForm xs
      g ← g.replaceTargetDefEq (mkAppN ty.getAppFn (ty.getAppArgs.set! 2 xs'))
    catch _ => pure ()
  let mut fuel := 10000
  while fuel > 0 do
    fuel := fuel - 1
    if ← g.isAssigned then break
    -- The rest of the list given by a hypothesis.
    let s₀ ← saveState
    try
      if ← withReducible g.assumptionCore then break
      s₀.restore
    catch _ => s₀.restore
    let s ← saveState
    let mut closed := false
    for nm in nils do
      try
        let gs ← g.apply (← mkConstWithFreshMVarLevels nm)
        if gs.isEmpty then closed := true; break
        s.restore
      catch _ => s.restore
    if closed then break
    let mut next : Option MVarId := none
    for nm in conss do
      let s ← saveState
      try
        let gs ← g.apply (← mkConstWithFreshMVarLevels nm)
        let mut rest := none
        for g' in gs do
          if ← g'.isAssigned then continue
          let ty ← instantiateMVars (← g'.getType)
          unless ← isProp ty do continue
          if (← head g') == H then rest := some g'; continue
          setGoals [g']
          withoutRecover (evalTactic (← `(tactic| c_side)))
          unless (← getUnsolvedGoals).isEmpty do throwError "c_spine: a premise"
        let some r := rest | throwError "c_spine: no rest"
        next := some r
        break
      catch _ => s.restore
    let some r := next | throwError "c_spine: no rule for{indentExpr (← g.getType)}"
    g := r
  unless ← g.isAssigned do throwError "c_spine: the list is longer than its fuel"
  setGoals rest0
macro_rules
  | `(tactic| c_side) => `(tactic| c_first
    -- Before any `simp` (which would reduce the slot's `s.b` the lemmas match).
    | (refine FrB.agreeRd ‹FrB _ _ _ _ _ _› (by rfl) (by rfl) (by simp))
    | (refine FrB.avoidRd ‹FrB _ _ _ _ _ _› (by rfl) (by rfl) (by simp))
    -- The slots' lookups given as hypotheses.
    -- The stored slot's lookup chosen first, so that a slot given as a
    -- constructor is matched through it.
    | (c_target_is ValsAgree; c_each_hyp (look _ _ = some _) =>
        exact FrB.agreeRd' ‹FrB _ _ _ _ _ _› $(Lean.mkIdent `_hsel):ident (by c_assum) (by first | c_assum | decide))
    | (c_target_is LoadsAvoid; c_each_hyp (look _ _ = some _) =>
        exact FrB.avoidRd' ‹FrB _ _ _ _ _ _› $(Lean.mkIdent `_hsel):ident (by c_assum) (by first | c_assum | decide))
    -- A frame written out: its lookups as hypotheses, then the same.
    | (c_target_is ValsAgree; c_frame_looks; c_each_hyp (look _ _ = some _) =>
        exact FrB.agreeRd' ‹FrB _ _ _ _ _ _› $(Lean.mkIdent `_hsel):ident (by first | c_assum | rfl)
          (by first | c_assum | decide))
    | (c_target_is LoadsAvoid; c_frame_looks; c_each_hyp (look _ _ = some _) =>
        exact FrB.avoidRd' ‹FrB _ _ _ _ _ _› $(Lean.mkIdent `_hsel):ident (by first | c_assum | rfl)
          (by first | c_assum | decide))
    | (c_is_closed_fits; simp only [Fits, Bool.false_eq_true, ↓reduceIte]; decide)
    | (try simp only [List.toList_toArray] at ⊢) <;> c_first
      | c_side_pre
      | c_eval_rfl
      -- A global array's decay, its alignment closed (`decay_intArr`), and
      -- the block-alignment premise over it.
      | (apply decay_intArr <;> first | (c_tgt; rfl) | rfl)
      | (c_each_hyp (∀ blk, _ = some blk → _ ∣ _) => intro blk hb; refine Nat.dvd_trans ?_ (‹∀ blk, _ = some blk → _ ∣ _› blk hb); first | decide | assumption)
      | (c_each_hyp (IntsAt _ _ _ _ _ _ _) => c_each_hyp (∀ blk, _ = some blk → _ ∣ _) =>
          refine IntsAt.blockOfFr ‹FrB _ _ _ _ _ _› ‹IntsAt _ _ _ _ _ _ _›
            (fun blk hb => Nat.dvd_trans ?_ (‹∀ blk, _ = some blk → _ ∣ _› blk hb)); first | decide | assumption)
      -- The same into `BlkAligned` (its recorded-alignment case).
      | (c_each_hyp (∀ blk, _ = some blk → _ ∣ _) => intro blk hb; refine Or.inl (Nat.dvd_trans ?_ (‹∀ blk, _ = some blk → _ ∣ _› blk hb)); first | decide | assumption)
      | (c_each_hyp (IntsAt _ _ _ _ _ _ _) => c_each_hyp (∀ blk, _ = some blk → _ ∣ _) =>
          refine IntsAt.blockOfFr ‹FrB _ _ _ _ _ _› ‹IntsAt _ _ _ _ _ _ _›
            (fun blk hb => Or.inl (Nat.dvd_trans ?_ (‹∀ blk, _ = some blk → _ ∣ _› blk hb))); first | decide | assumption)
      -- From a `BlkAligned` hypothesis (a fixed address, say) to a divisor of its alignment.
      | (c_each_hyp (∀ blk, _ = some blk → BlkAligned blk _) => intro blk hb; refine BlkAligned.mono (‹∀ blk, _ = some blk → BlkAligned blk _› blk hb) ?_; first | decide | assumption)
      | (c_each_hyp (IntsAt _ _ _ _ _ _ _) => c_each_hyp (∀ blk, _ = some blk → BlkAligned blk _) =>
          refine IntsAt.blockOfFr ‹FrB _ _ _ _ _ _› ‹IntsAt _ _ _ _ _ _ _›
            (fun blk hb => BlkAligned.mono (‹∀ blk, _ = some blk → BlkAligned blk _› blk hb) ?_); first | decide | assumption)
      | rfl
      | c_assum
      | decide
      | (apply IntsAt.ofFr <;> assumption)
      | (apply IntsAt.blockOfFr <;> assumption)
      | (c_is_exists; exact ⟨_, rfl⟩)
      | (c_tgt; first | rfl | decide)
      | (refine ⟨?_, ?_⟩ <;> first | rfl | (c_tgt; rfl))
      | (c_tgt; (try simp only [c_norm]); c_done)
      | (simp only [volFree, namedObj, ptrObj, pendAcc, subscriptObj]; c_done)
      | (simp only [bindFrom_unit, bindFrom_fn, bindFrom_body] <;> c_assum)
      | (simp only [bindFrom_unit, VerifiedCC.C.Act.start] <;> c_assum)
      -- A declaration's facts through a block's bindings, in the goal and
      -- the hypotheses.
      | (simp only [bindFrom_localVar, declVol_bindFrom, declVol_bindFrom_global, bindFrom_unit, bindFrom_fn,
          bindFrom_body] at * <;> c_assum)
      -- Facts of an activation `SameFn` relates to the goal's, each
      -- `SameFn` hypothesis tried in either direction.
      | (c_each_hyp (SameFn _ _) =>
          (try simp only [sameFn_bindFrom_left, sameFn_bindFrom_right] at $(Lean.mkIdent `_hsel):ident); first
          | c_samefn_side
          | (have _hsym := (‹SameFn _ _›).symm; c_samefn_side))
      | c_spine
      | (exact IntParam.x86' rfl rfl rfl rfl)
      | (exact PtrParam.x86 rfl rfl rfl)
      | (c_tgt; exact IntParam.x86' rfl rfl rfl rfl)
      | (c_tgt; exact PtrParam.x86 rfl rfl rfl)
      | (simp only [Fits, Bool.false_eq_true, ↓reduceIte]; c_arith)
      | (apply IntDecl.mk' <;> c_side)
      | (c_prop_ctor <;> c_side)
      | (intros; c_tgt; rfl)
      | (intros; rfl)
      | (intro _ _ h; cases h)
      | (simp [flat]; c_done)
      | c_arith
      | c_side_ext)

/-- The size and signedness of an integer kind on x86-64. -/
def kindLay : Name → Option (Nat × Bool)
  | ``LeanCFrontend.IntKind.int => some (4, true) | ``LeanCFrontend.IntKind.uint => some (4, false)
  | ``LeanCFrontend.IntKind.long => some (8, true) | ``LeanCFrontend.IntKind.ulong => some (8, false)
  | ``LeanCFrontend.IntKind.llong => some (8, true) | ``LeanCFrontend.IntKind.ullong => some (8, false)
  | ``LeanCFrontend.IntKind.short => some (2, true) | ``LeanCFrontend.IntKind.ushort => some (2, false)
  | ``LeanCFrontend.IntKind.char => some (1, true) | ``LeanCFrontend.IntKind.schar => some (1, true)
  | ``LeanCFrontend.IntKind.uchar => some (1, false)
  | _ => none

/-- An activation with its block bindings (`bindFrom`) removed. -/
partial def stripBind (A : Expr) : MetaM Expr := do
  let A' := (← instantiateMVars A).cleanupAnnotations
  if A'.isAppOfArity ``bindFrom 3 then stripBind A'.appFn!.appFn!.appArg! else return A'

/-- The layout of the local `x` of the activation `A`, from its declared
type (an x86-64 integer kind or a pointer). -/
partial def layOf (A x : Expr) (seen : List Expr := []) : MetaM Expr := do
  -- A block's bindings keep the locals (`bindFrom_localVar`).
  let A' := (← instantiateMVars A).cleanupAnnotations
  if A'.isAppOfArity ``bindFrom 3 then return ← layOf A'.appFn!.appFn!.appArg! x seen
  let o ← whnf (mkApp2 (mkConst ``Act.localVar) A x)
  let mut lv? := if o.isAppOfArity ``Option.some 2 then some o.appArg! else none
  -- A hypothesis `A.localVar x = some lv` (either side), the activation
  -- up to block bindings.
  if lv?.isNone then
    for d in ← getLCtx do
      if d.isImplementationDetail then continue
      let t ← instantiateMVars d.type
      unless t.isAppOfArity ``Eq 3 do continue
      for (lhs, rhs) in [(t.appFn!.appArg!, t.appArg!), (t.appArg!, t.appFn!.appArg!)] do
        if lv?.isSome then break
        let rhs ← whnf rhs
        unless lhs.isAppOfArity ``Act.localVar 2 && rhs.isAppOfArity ``Option.some 2 do continue
        if ← withNewMCtxDepth (isDefEq (← stripBind lhs.appFn!.appArg!) A <&&> isDefEq lhs.appArg! x) then
          lv? := some rhs.appArg!
      if lv?.isSome then break
  -- `A` a loop's activation: its locals are those of an activation
  -- `SameFn` relates it to (either direction), each tried.
  let neighbours : MetaM Expr := do
    for d in ← getLCtx do
      let t ← instantiateMVars d.type
      unless t.isAppOfArity ``SameFn 2 do continue
      for (this, other) in [(t.appArg!, t.appFn!.appArg!), (t.appFn!.appArg!, t.appArg!)] do
        let other ← stripBind other
        unless ← withNewMCtxDepth (isDefEq (← stripBind this) A) do continue
        if ← withNewMCtxDepth (isDefEq other A) then continue
        if ← seen.anyM (fun s => withNewMCtxDepth (isDefEq s other)) then continue
        try return ← layOf other x (A :: seen) catch _ => pure ()
    throwError "c_vcg: no local{indentExpr x}"
  let some lv := lv? | neighbours
  -- The layout of a type, if it determines one.
  let classify (q : Expr) : MetaM (Option Expr) := do
    let q ← whnf q
    unless q.isAppOfArity ``LeanCFrontend.Ast.QualType.mk 3 do return none
    let ct ← whnf q.getAppArgs[0]!
    if ct.isAppOf ``LeanCFrontend.Ast.CType.pointer then return some (mkConst ``Lay.ptr)
    if ct.isAppOf ``LeanCFrontend.Ast.CType.int then
      let k ← whnf ct.appArg!
      if let some (n, sg) := kindLay k.constName then
        return some (mkApp3 (mkConst ``Lay.int) (mkNatLit n) (toExpr sg) (mkNatLit n))
    return none
  let qt := mkApp (mkConst ``LeanCFrontend.Ast.LocalVar.type) lv
  if let some l ← classify qt then return l
  -- Otherwise a hypothesis `lv.type = T` (either side) whose `T`
  -- determines the layout, each tried.
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let t ← instantiateMVars d.type
    unless t.isAppOfArity ``Eq 3 do continue
    for (lhs, rhs) in [(t.appFn!.appArg!, t.appArg!), (t.appArg!, t.appFn!.appArg!)] do
      unless lhs.isAppOfArity ``LeanCFrontend.Ast.LocalVar.type 1 do continue
      if ← withNewMCtxDepth (isDefEq lhs.appArg! lv) then
        if let some l ← classify rhs then return l
  -- No layout from this activation's declaration: the related ones.
  try neighbours catch _ =>
    throwError "c_vcg: no scalar layout for the local (its type not known, or not a scalar){indentExpr x}"

/-- Give a goal `DeclsOK L A xs ?ds` its layouts: those of a hypothesis
`DeclsOK L A xs ds` if there is one, else computed (`layOf`); if neither,
left to `c_side`. -/
def assignDecls (ty : Expr) : MetaM Unit := do
  let ty ← instantiateMVars ty
  unless ty.isAppOfArity ``DeclsOK 4 do return
  let args := ty.getAppArgs
  let ds := args[3]!
  unless ds.isMVar do return
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let t ← instantiateMVars d.type
    if t.isAppOfArity ``DeclsOK 4 then
      let s ← saveState
      if ← isDefEq t ty then return
      s.restore
  try
    let xs ← listElems args[2]!
    let ls ← xs.mapM (layOf args[1]!)
    let _ ← isDefEq ds (← mkListLit (mkConst ``Lay) ls)
  catch _ => pure ()

/-- The heads of the goals `c_val` computes. -/
def valHeads : List Name :=
  [``VerifiedCC.Logic.pureVal, ``VerifiedCC.Logic.ptrVal, ``VerifiedCC.Logic.locVal, ``VerifiedCC.C.intArith,
    ``VerifiedCC.C.intUnary, ``VerifiedCC.C.convInt, ``VerifiedCC.Logic.wrapInt, ``VerifiedCC.Logic.VCG.CS,
    ``VerifiedCC.Logic.condVal, ``VerifiedCC.Logic.opVal, ``VerifiedCC.Logic.ptrEqVal, ``VerifiedCC.Logic.ptrTruthVal,
    -- The rest of `&&` and `||` once the left operand has a value (`VCG.PtrEq`, imported later).
    `VerifiedCC.Logic.VCG.andRest, `VerifiedCC.Logic.VCG.orRest]

/-- Whether `ty` (under its hypotheses) is a goal `c_val` computes. -/
def isValGoal (ty : Expr) : MetaM Bool := do
  forallTelescope ty.cleanupAnnotations fun _ b => do
    let b := (← instantiateMVars b).cleanupAnnotations
    let h := if b.isAppOfArity ``Eq 3 then b.appFn!.appArg!.getAppFn else b.getAppFn
    match h with
    | .const n _ => return valHeads.contains n
    | _ => return false

/-- Whether `ty` (under its hypotheses) is an execution goal. -/
def isExecGoal (ty : Expr) : MetaM Bool := do
  forallTelescope ty.cleanupAnnotations fun _ b => do
    let b := (← instantiateMVars b).cleanupAnnotations
    let h := b.getAppFn
    if h.isConstOf ``VerifiedCC.Logic.Exec then return true
    match h with
    | .const n _ => return (← labelled `c_cont).contains n
    | _ => return false

/-- Discharge `g` by `c_side`: the goals left. -/
def side (g : MVarId) : TacticM (List MVarId) := do
  let s ← saveState
  tryCatchRuntimeEx (do
    let gs ← Tactic.run g (withoutRecover (evalTactic (← `(tactic| c_side))))
    if gs.isEmpty then return [] else s.restore; return [g])
    fun ex => do
      s.restore
      g.withContext do trace[c_vcg] "c_side failed on {← g.getType}: {ex.toMessageData}"
      return [g]

/-- The lemma names, in order. -/
def valLemmas : CoreM (Array Name) := return (← labelled `c_expr) ++ (← labelled `c_val) ++ (← labelled `c_val_low)

/-- The check of a computed value `v` against the given `v'` (`c_val`'s
retry): a proof of `v = v'` stored in `out`, or `false`. -/
def valCheck (v v' : Expr) (out : IO.Ref (Option Expr)) : TacticM Bool := do
  let s ← saveState
  tryCatchRuntimeEx (do
      let g₂ ← mkFreshExprMVar (← mkEq (← instantiateMVars v) v')
      let gs ← Tactic.run g₂.mvarId! (withoutRecover <| evalTactic (← `(tactic| first | rfl | decide | (simp; c_done) | c_side | ((try c_tgt); simp [c_norm, convInt, wrapS, wrapU, cmpNum]; c_done) | ((try c_tgt); simp [c_norm, convInt, wrapS, wrapU, cmpNum] at ⊢; c_side) | ((try c_tgt); simp only [c_norm, convInt, wrapS, wrapU, cmpNum, Bool.false_eq_true, ↓reduceIte, reduceCtorEq]; c_side) | ((try c_tgt); simp only [c_norm, convInt, wrapS, wrapU, wrapInt, cmpNum, Bool.false_eq_true, ↓reduceIte, reduceCtorEq, Option.some.injEq, BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofInt]; split <;> c_side))))
      unless gs.isEmpty do throwError "c_val: the value differs"
      out.set (some g₂)
      pure true)
    fun ex => do
      trace[c_vcg] "c_val check of {← instantiateMVars v}: {ex.toMessageData}"
      s.restore; pure false

/-- The rules `c_val` takes only as complete matches: the short-circuit
cases of `&&` and `||` (`VCG.PtrEq`, imported later), whose side condition
(`x = 0`, `x ≠ 0`) left as a goal would hide the full evaluation's. -/
def completeOnly : List Name := [`VerifiedCC.Logic.VCG.ar_zero, `VerifiedCC.Logic.VCG.or_nz]

/-- Whether the goal `g` is closed (no free variable or metavariable) and
false by `decide`: a rule that leaves it does not apply (a short-circuit
rule's `x = 0` with `x` the numeral 1, say). -/
def closedFalse (g : MVarId) : TacticM Bool := do
  let t ← instantiateMVars (← g.getType)
  if t.hasFVar || t.hasExprMVar || !(← isProp t) then return false
  let s ← saveState
  try
    let ng ← mkFreshExprMVar (mkNot t)
    let gs ← Tactic.run ng.mvarId! (withoutRecover <| evalTactic (← `(tactic| decide)))
    s.restore
    return gs.isEmpty
  catch _ => s.restore; return false

mutual
/-- `c_val` on `g`: the side conditions left. A goal `e = v` with `v`
given that no lemma closes (a lemma's result form, such as
`if x = 0 then 1 else 0`, matched against `v` before its premises
determine `x`) is tried again as `e = ?r` and then `?r = v`. -/
partial def cval (g : MVarId) : TacticM (List MVarId) := g.withContext do
  let ty := (← instantiateMVars (← g.getType)).cleanupAnnotations
  if ty.isForall then
    let (_, g') ← g.intro1
    return ← cval g'
  let lhsHead := if ty.isAppOfArity ``Eq 3 then ty.appFn!.appArg!.getAppFn.constName? else none
  let given := ty.isAppOfArity ``Eq 3 && !ty.appArg!.hasMVar && !ty.appArg!.isFVar &&
    (valHeads.any (lhsHead == some ·))
  -- A result hole the user made (`refine ⟨?_, ?_⟩`, synthetic opaque):
  -- computed into a fresh one, then assigned.
  if ty.isAppOfArity ``Eq 3 && (valHeads.any (lhsHead == some ·)) then
    let rhs := ty.appArg!
    let hasOpq ← (rhs.collectMVars {}).result.anyM fun m => return (← m.getKind).isSyntheticOpaque
    if hasOpq then
      let lhs := ty.appFn!.appArg!
      let v ← mkFreshExprMVar (← inferType lhs)
      let g₁ ← mkFreshExprMVar (← mkEq lhs v)
      let left ← cvalCore g₁.mvarId!
      unless ← withAssignableSyntheticOpaque (isDefEq rhs v) do
        throwError "c_val: the value does not fit{indentExpr rhs}"
      g.assign g₁
      return left
  -- `CS X m v r`, `v` given: as `CS X m ?z r`, then `?z = v`.
  let givenCS := ty.isAppOfArity ``VerifiedCC.Logic.VCG.CS 4 && !ty.getAppArgs[2]!.hasMVar &&
    !ty.getAppArgs[2]!.isFVar
  if givenCS then
    let s₀ ← saveState
    let r ← try some <$> cvalCore g catch _ => pure none
    if r == some [] then return []
    let s₁ ← saveState
    s₀.restore
    let ok ← tryCatchRuntimeEx (do
        let args := ty.getAppArgs
        let z ← mkFreshExprMVar (mkConst ``Int)
        let g₁ ← mkFreshExprMVar (mkAppN ty.getAppFn (args.set! 2 z))
        let g₂ref ← IO.mkRef (none : Option Expr)
        let left ← cvalCore g₁.mvarId! (accept := some (valCheck z args[2]! g₂ref))
        unless left.isEmpty do throwError "c_val: goals left"
        let some g₂ ← g₂ref.get | throwError "c_val: the value differs"
        let motive ← withLocalDeclD `z (mkConst ``Int) fun w => mkLambdaFVars #[w] (mkAppN ty.getAppFn (args.set! 2 w))
        g.assign (← mkEqMP (← mkCongrArg motive g₂) g₁)
        pure true)
      fun _ => pure false
    if ok then return []
    s₁.restore
    match r with
    | some left => return left
    | none => throwError "c_val: no lemma gives the value in{indentExpr ty}"
  unless given do return ← cvalCore g
  -- The lemmas at instance transparency, then the retry, then all of
  -- them for the goals left: matching a given value at default
  -- transparency can unfold it at length.
  let s₀ ← saveState
  let r₀ ← try some <$> cvalCore g (onlyFirst := true) catch _ => pure none
  if r₀ == some [] then return []
  s₀.restore
  let ok ← tryCatchRuntimeEx (do
      let lhs := ty.appFn!.appArg!
      let v ← mkFreshExprMVar (← inferType lhs)
      let g₁ ← mkFreshExprMVar (← mkEq lhs v)
      let g₂ref ← IO.mkRef (none : Option Expr)
      let left ← cvalCore g₁.mvarId! (accept := some (valCheck v ty.appArg! g₂ref))
      unless left.isEmpty do throwError "c_val: goals left"
      let some g₂ ← g₂ref.get | throwError "c_val: the value differs"
      g.assign (← mkEqTrans g₁ g₂)
      pure true)
    fun _ => pure false
  if ok then return []
  s₀.restore
  let r ← try some <$> cvalCore g catch _ => pure none
  if r == some [] then return []
  let s₁ ← saveState
  -- A final definitional simplification of a given arithmetic or unary
  -- result (a bitwise one in closed form, `x & 0`, say).
  if lhsHead == some ``VerifiedCC.C.intArith || lhsHead == some ``VerifiedCC.C.intUnary then
    s₀.restore
    let ok' ← tryCatchRuntimeEx (do
        let gs ← Tactic.run g (withoutRecover <| evalTactic (← `(tactic| (simp [intArith, intUnary]; c_done))))
        pure gs.isEmpty)
      fun ex => do trace[c_vcg] "c_val bitwise: {ex.toMessageData}"; pure false
    if ok' then return []
  s₁.restore
  match r with
  | some left => return left
  | none => throwError "c_val: no lemma gives the value in{indentExpr ty}"

/-- `cval`'s matching (`cval`). -/
partial def cvalCore (g : MVarId) (accept : Option (TacticM Bool) := none) (onlyFirst := false) :
    TacticM (List MVarId) := g.withContext do
  let ty := (← instantiateMVars (← g.getType)).cleanupAnnotations
  -- Whether a complete match is taken: with `accept` (the retry's check
  -- of the computed value), a match it rejects gives way to the next.
  let ok : TacticM Bool := match accept with | some c => c | none => pure true
  -- A hypothesis that gives the value.
  let s₀ ← saveState
  -- Each hypothesis that matches, in turn (newest first), until one is
  -- accepted.
  for d in (← getLCtx).decls.toList.reverse do
    let some d := d | continue
    if d.isImplementationDetail then continue
    -- As written, and an equation reversed.
    let dty ← instantiateMVars d.type
    let pfs ← if dty.isAppOfArity ``Eq 3 then pure [d.toExpr, ← mkEqSymm d.toExpr] else pure [d.toExpr]
    for pf in pfs do
      try
        if ← withReducible (isDefEq ty (← inferType pf)) then
          g.assign pf
          if ← ok then return []
        s₀.restore
      catch _ => s₀.restore
  let mut fallback : Option (Tactic.SavedState × List MVarId) := none
  -- Each lemma's conclusion matched first at instance transparency (a
  -- lemma for another operator fails at once), then at default.
  -- An expression's value or place (`pureVal`, `ptrVal`, `locVal`, `CS`)
  -- has no second pass at all: its lemmas match the expression's
  -- constructors, and unfolding `pureVal` against a lemma that does not
  -- match is costly. A partial match (side goals left) is kept as the
  -- fallback; a later complete match wins. For arithmetic
  -- (`intArith`, `convInt`, ..) the second pass runs even after a partial
  -- match: a lemma that matches only at default can still give a
  -- complete match where an earlier one left a false side goal.
  let lhsHead := if ty.isAppOfArity ``Eq 3 then ty.appFn!.appArg!.getAppFn.constName? else none
  let exprGoal := [``VerifiedCC.Logic.pureVal, ``VerifiedCC.Logic.ptrVal, ``VerifiedCC.Logic.locVal,
      ``VerifiedCC.Logic.condVal, ``VerifiedCC.Logic.opVal,
      `VerifiedCC.Logic.VCG.andRest, `VerifiedCC.Logic.VCG.orRest].any
    (lhsHead == some ·) || ty.isAppOf ``VerifiedCC.Logic.VCG.CS
  let arithGoal := [``VerifiedCC.C.intArith, ``VerifiedCC.C.intUnary, ``VerifiedCC.C.convInt,
    ``VerifiedCC.Logic.wrapInt].any (lhsHead == some ·)
  let exprRules := (← labelled `c_expr).toList
  let lemmas := (← valLemmas).toList
  let second := if exprGoal || onlyFirst then [] else lemmas.map (false, ·)
  for (red, nm) in lemmas.map (true, ·) ++ second do
    if fallback.isSome && !red && !arithGoal then break
    let s ← saveState
    let r ← tryCatchRuntimeEx (do
        let gs ← if red then withTransparency .instances (g.apply (← mkConstWithFreshMVarLevels nm))
          else g.apply (← mkConstWithFreshMVarLevels nm)
        let (left, conts) ← premises gs (keepData := exprRules.contains nm)
        unless conts.isEmpty do throwError "c_val: a continuation"
        pure (some left))
      fun ex => do
        s.restore
        g.withContext do trace[c_vcg] "c_val {nm} ({red}): {ex.toMessageData}"
        pure none
    -- A match leaving a closed goal `decide` refutes is no match; nor is a
    -- partial match of a short-circuit rule (`completeOnly`): its side
    -- condition not shown, the full evaluation's obligations are the ones
    -- left.
    let r ← match r with
      | some left@(_ :: _) =>
        if completeOnly.contains nm || (← left.anyM closedFalse) then s.restore; pure none else pure (some left)
      | r => pure r
    match r with
    | some [] => if ← ok then return [] else s.restore
    | some left =>
      -- An expression rule's match is taken, its side goals left: the
      -- other lemmas would take the expression apart.
      if exprRules.contains nm then return left
      if fallback.isNone then fallback := some (← saveState, left)
      s.restore
    | none => pure ()
  match fallback with
  | some (st, left) => st.restore; return left
  | none => throwError "c_val: no lemma gives the value in{indentExpr ty}"

/-- The premises `gs` of a rule or lemma: value goals by `c_val`, others
by `c_side`; execution goals are the continuations. Returns the goals
left and the continuations; an argument not determined fails, or, if
`keepData` (an expression rule's), is left too. -/
partial def premises (gs : List MVarId) (keepData : Bool := false) : TacticM (List MVarId × List MVarId) := do
  let mut left := []
  let mut conts := []
  let mut data := []
  let mut deferred := []
  for g in gs do
    if ← g.isAssigned then continue
    let ty := (← instantiateMVars (← g.getType)).cleanupAnnotations
    if !(← isProp ty) then data := data ++ [g]; continue
    g.withContext (assignDecls ty)
    if ← isExecGoal ty then conts := conts ++ [g]
    else if ← isValGoal ty then
      -- An expression rule's value premise no lemma gives: left as a goal.
      if keepData then
        let s ← saveState
        try left := left ++ (← cval g) catch _ => s.restore; left := left ++ [g]
      else left := left ++ (← cval g)
    else
      let r ← side g
      -- A side condition over a value not yet computed: tried again last.
      if !r.isEmpty && ty.hasExprMVar then deferred := deferred ++ [g]
      else left := left ++ r
  for g in deferred do
    if ← g.isAssigned then continue
    left := left ++ (← side g)
  for g in data do
    unless ← g.isAssigned do
      if keepData then left := left ++ [g] else throwError "c_val: an argument not determined"
  return (left, conts)
end

/-- `c_val`: compute the value of the main goal (module documentation). -/
elab "c_val" : tactic => do
  let g ← getMainGoal
  let left ← cval g
  replaceMainGoal left

/-- A frame hypothesis's head: `Fr` or `FrB` (a rule generic in the
frame's mode gives `FrB false ..` for `Fr ..`). -/
def isFrameHead (f : Expr) : Bool := f.isConstOf ``Fr || f.isConstOf ``FrB

/-- The normalisation of a new frame or branch hypothesis. -/
def normHyp (g : MVarId) (h : FVarId) : TacticM (Option MVarId) := do
  let s ← saveState
  try
    let (n, isFr) ← g.withContext do
      return (mkIdent (← h.getUserName), isFrameHead (← instantiateMVars (← h.getType)).getAppFn)
    let tac ← if isFr then `(tactic|
      simp only [upd, updL, List.toList_toArray, List.length_cons, List.length_nil, List.map_cons, List.map_nil, newSlots, entrySlots, namedSlots, svOf, flat_cons, flat_nil,
        List.cons_append, List.nil_append, List.append_nil, c_norm, Nat.add_assoc, Nat.reduceAdd, ↓reduceIte,
        Int.reduceNeg, String.reduceEq, String.reduceNe, ite_true, ite_false] at $n:ident) else
      `(tactic| simp [cmpNum, cmpRes, incVal] at $n:ident)
    let gs ← Tactic.run g (withoutRecover (evalTactic tac))
    match gs with
    | [] => return none
    | [g'] => return some g'
    | _ => s.restore; return some g
  catch _ => s.restore; return some g

/-- A branch's condition (`x ≠ 0`, `x = 0`, `¬ ..`), which `enter`
normalises. -/
def isBranchHyp (t : Expr) : Bool :=
  let t := t.cleanupAnnotations
  t.isAppOfArity ``Eq 3 || t.isAppOfArity ``Ne 3 || t.isAppOfArity ``Not 1

/-- Introduce a continuation's binders and normalise its frame and branch
hypotheses. `none` when simplifying one of those hypotheses (the frame,
or one headed `Eq`, `Ne` or `Not`) closes the goal; another contradictory
hypothesis is kept. -/
def enter (g : MVarId) : TacticM (Option MVarId) := do
  let ty := (← instantiateMVars (← g.getType)).cleanupAnnotations
  if !ty.isForall then return some g
  let names ← g.withContext do
    let bases ← forallTelescope ty fun xs _ => xs.toList.mapM fun x => do
      let t ← instantiateMVars (← inferType x)
      if t.isConstOf ``VerifiedCC.C.Mem then return `M
      if isFrameHead t.getAppFn then return `hF
      if isBranchHyp t then return `h
      if ← isProp t then return `hI
      return `h
    let mut lctx ← getLCtx
    let mut out := []
    for b in bases do
      let n := lctx.getUnusedName b
      out := out ++ [n]
      lctx := lctx.mkLocalDecl ⟨n⟩ n (mkConst ``Unit)
    return out
  let (fvs, g) ← g.introN names.length names
  let mut g := g
  for fv in fvs do
    let ok ← g.withContext do
      let t ← instantiateMVars (← fv.getType)
      -- Only the frame and a hypothesis headed `Eq`, `Ne` or `Not` (a
      -- branch's condition, or an invariant written as one) are
      -- normalised; any other (an invariant `I c`, `hI`) is kept as it is.
      return isFrameHead t.getAppFn || isBranchHyp t
    if ok then
      match ← normHyp g fv with
      | none => return none
      | some g' => g := g'
  -- A new frame supersedes the earlier ones: they are cleared, with the
  -- memories nothing else mentions.
  let frs ← g.withContext do
    (← getLCtx).foldlM (init := #[]) fun acc d => do
      if d.isImplementationDetail then return acc
      if isFrameHead (← instantiateMVars d.type).getAppFn then return acc.push d.fvarId
      return acc
  let newMem ← fvs.anyM fun fv => g.withContext do
    match (← getLCtx).find? fv with
    | some d => return (← instantiateMVars d.type).isConstOf ``VerifiedCC.C.Mem
    | none => return false
  if frs.size > 1 && newMem then
    for h in frs.pop do
      try g := ← g.clear h catch _ => pure ()
    let mems ← g.withContext do
      (← getLCtx).foldlM (init := #[]) fun acc d => do
        if d.isImplementationDetail then return acc
        if (← instantiateMVars d.type).isConstOf ``VerifiedCC.C.Mem then return acc.push d.fvarId
        return acc
    for h in mems do
      try g := ← g.clear h catch _ => pure ()
  -- The goal's array literals as lists (a block's names).
  let s ← saveState
  try
    match ← Tactic.run g (withoutRecover <| evalTactic (← `(tactic|
        simp only [List.toList_toArray, List.length_cons, List.length_nil, Nat.reduceAdd] at ⊢))) with
    | [g'] => g := g'
    | _ => s.restore
  catch _ => s.restore
  return some g

/-- The rules, in order. -/
def stmtRules : CoreM (Array Name) := labelled `c_stmt

/-- One step of `c_vcg` on `g`: the continuations and the goals left, or
`none` when no rule applies. -/
def step (g : MVarId) : TacticM (Option (List MVarId × List MVarId)) := g.withContext do
  let mut fallback : Option (Tactic.SavedState × List MVarId × List MVarId) := none
  for nm in ← stmtRules do
    let s ← saveState
    let r ← tryCatchRuntimeEx (do
        let gs ← g.apply (← mkConstWithFreshMVarLevels nm)
        pure (some (← premises gs)))
      fun ex => do s.restore; trace[c_vcg] "{nm}: {ex.toMessageData}"; pure none
    match r with
    | some (left, conts) =>
      if left.isEmpty then return some (conts, [])
      if fallback.isNone then fallback := some (← saveState, conts, left)
      s.restore
    | none => pure ()
  match fallback with
  | some (st, conts, left) => st.restore; return some (conts, left)
  | none => return none

/-- `g` with its closed parameter lists `b.params.toList` in constructor
form (`ctorForm`, by the kernel): the entry's rules then match them, and
the parameters' names reduce, without unfolding the program in `whnf`. -/
def normParams (g : MVarId) : MetaM MVarId := g.withContext do
  let ty ← instantiateMVars (← g.getType)
  let mut found : Array Expr := #[]
  for e in go ty #[] do
    unless found.contains e do found := found.push e
  if found.isEmpty then return g
  let mut ty' := ty
  for e in found do
    try
      let e' ← ctorForm e
      ty' := ty'.replace fun x => if x == e then some e' else none
    catch _ => pure ()
  if ty' == ty then return g
  g.replaceTargetDefEq ty'
where
  /-- The subterms `Array.toList (FunctionBody.params b)`, `b` closed. -/
  go (e : Expr) (acc : Array Expr) : Array Expr :=
    let acc := if e.isAppOfArity ``Array.toList 2 && !e.hasFVar && !e.hasMVar &&
        (e.appArg!.isAppOfArity ``LeanCFrontend.Ast.FunctionBody.params 1 ||
          e.appArg!.isProj) then acc.push e else acc
    match e with
    | .app f a => go a (go f acc)
    | .lam _ t b _ | .forallE _ t b _ => go b (go t acc)
    | .letE _ t v b _ => go b (go v (go t acc))
    | .mdata _ b | .proj _ _ b => go b acc
    | _ => acc

/-- `c_vcg` from `g`: the goals left. -/
partial def vcg (g : MVarId) (fuel : Nat := 1000000) : TacticM (List MVarId) := do
  let some g ← enter g | return []
  let g ← normParams g
  if fuel = 0 then return [g]
  let ty := (← instantiateMVars (← g.getType)).cleanupAnnotations
  unless ← isExecGoal ty do return [g]
  match ← step g with
  | none => return [g]
  | some (conts, left) =>
    let mut out := []
    for c in conts do out := out ++ (← vcg c (fuel - 1))
    return out ++ left

/-- `c_vcg`: run the statements of the main goal over the frame (module
documentation); `c_vcg n`, at most `n` statement rules on each path. -/
elab "c_vcg" n:(num)? : tactic => do
  let g ← getMainGoal
  replaceMainGoal (← vcg g (n.map (·.getNat) |>.getD 1000000))

/-- `c_step`: one statement rule at the main goal (`c_vcg`'s step,
`step`), its continuations entered. Unlike `c_vcg`, it does not first
normalise a closed parameter list (`normParams`: `b.params.toList` put in
constructor form). -/
elab "c_step" : tactic => do
  let g ← getMainGoal
  let some g ← enter g | replaceMainGoal []; return
  match ← step g with
  | none => throwError "c_step: no rule applies"
  | some (conts, left) =>
    let mut out := []
    for c in conts do
      match ← enter c with
      | some c' => out := out ++ [c']
      | none => pure ()
    replaceMainGoal (out ++ left)

/-- `c_enter`: one pass into the loop at the current statement (`while`,
`for`), then `c_vcg`. -/
elab "c_enter" : tactic => do
  let g ← getMainGoal
  let some g ← enter g | replaceMainGoal []; return
  let mut res : Option (List MVarId × List MVarId) := none
  -- A rule that matched but whose premises failed: its error reported.
  let mut premErr : Option MessageData := none
  for nm in ← labelled `c_enter_rule do
    let s ← saveState
    let gs ← try some <$> g.apply (← mkConstWithFreshMVarLevels nm) catch _ => s.restore; pure none
    let some gs := gs | continue
    try
      res := some (← premises gs)
      break
    catch ex =>
      if premErr.isNone then premErr := some m!"{nm}: {ex.toMessageData}"
      s.restore
  let some (left, conts) := res | match premErr with
    | some e => throwError "c_enter: a loop rule matched, its premises failed: {e}"
    | none => throwError "c_enter: not a loop"
  let mut out := []
  for c in conts do out := out ++ (← vcg c)
  replaceMainGoal (out ++ left)

/-- `c_loop I μ a₀`: cut the loop at the current statement (`vcg_loop`),
the invariant `I` of ghost values, activation and memory and the measure
`μ` of the ghost values, from the ghost value `a₀`. The goals: `start`,
the invariant now; `pass`, a pass from the invariant (`ih` for the way
back to the statement). -/
syntax "c_loop" term:max term:max term:max : tactic
elab_rules : tactic
  | `(tactic| c_loop $I $μ $a) => do
    let s ← saveState
    for nm in ← labelled `c_loop_rule do
      try
        let r := mkIdent nm
        Term.withoutErrToSorry <| withoutRecover <|
          evalTactic (← `(tactic| refine $r $I $μ ?pass $a _ _ ?start))
        return
      catch _ => s.restore
    throwError "c_loop: no rule applies"

attribute [c_enter_rule] exec_while exec_for exec_forNone
attribute [c_loop_rule] vcg_loop
attribute [c_stmt] vcg_entry exec_nullSeq exec_nullSeqEnd vcg_endNil vcg_end exec_nullWhile exec_nullFor exec_block_nil
  vcg_block vcg_initNone vcg_init vcg_assign vcg_iteInc exec_ite exec_ret exec_retCS exec_label

end VerifiedCC.Logic.VCG
