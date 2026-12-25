/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.C.SemTestsR1

/-!
# Regression tests of the C semantics: `switch`, labels and `goto`

Definitions-only tests of the jumps of milestone 4 (`C.seek`,
`C.selectCase`, `C.keptPart`, `C.Enter`, the `switch`, `case`, `goto`
rules of `C.Step`; docs/C-SEMANTICS.md, *`switch`, labels and `goto`*).
`scripts/mutation_check.py` checks that they reject their mutations.

* `switch` (C11 6.8.4.2): the `case` label whose value matches, in a
  loop inside the body (Duff's device: `duff_case_in_loop`), wins over
  an earlier `default` (`case_before_default`); without a match the
  `default` label (`no_match_default`), without either nothing
  (`no_match_no_default`, `switch_skip_step`); a GNU range holds its ends
  (`case_range`); the labels of a nested `switch` are its own
  (`nested_case_hidden`), but a `goto` finds a label inside it
  (`goto_into_nested_switch`); a `switch` on an indeterminate value is
  undefined (`switch_indet_ub`), and so is one on the missing value of
  a call (`switch_void_ub`) or on a pointer (`switch_ptr_ub`); the jump
  enters the blocks on its way with new, indeterminate objects, past
  their initialisers
  (`switch_enters_scope`), and where they can be placed it is not also
  undefined (`switch_placed_defined`); from the statement, the
  controlling expression is evaluated, then the jump made
  (`switch_entry_skip`, `switch_entry_case`);
* `break` inside a `switch` leaves only the `switch`, `continue` inside
  one continues the enclosing loop (`break_leaves_switch`,
  `continue_skips_switch`); a `case` label reached in order falls
  through (`case_falls_through`);
* `continue` in a `do` loop goes to its condition (`continue_do_cond`),
  in a `for` loop with a step but no condition to the step, which
  `break` skips (`for_no_cond_step`);
* `goto` (C11 6.8.6.1): back within the block it is in, it leaves and
  enters nothing, so the block's object keeps its value
  (`goto_back_keeps`); out of a block, it first ends the block's object
  (`goto_out_frees`); into a block, it enters it, and a dead instance of
  its object from an earlier entry is not reused (`goto_in_enters`,
  `goto_dead_instance_not_kept`).
-/

namespace VerifiedCC.C.SemTestsJump

open LeanCFrontend LeanCFrontend.Ast
open VerifiedCC.C.SemTests VerifiedCC.C.SemTestsR1

variable (log : List Event)

/-- `1;`, a placeholder statement of the tests (its contents do not matter). -/
def sx : Stmt := .expr (ex (.intConst 1))

/-- `--n > 0`, the condition of the loop (its contents do not matter). -/
def cn : Ast.Expr := ex (.intConst 0)

/-! ### `switch` -/

/-- The body of a `do` loop with `case` labels inside it, as in Duff's
device: `{ x; case 3: x; case 2: x; case 1: x; }`. -/
def duffLoop : Stmt := .block #[] #[sx, .case 3 3 sx, .case 2 2 sx, .case 1 1 sx]

/-- `switch (n % 4) { case 0: do duffLoop while (cn); }` -/
def duffBody : Stmt := .block #[] #[.case 0 0 (.doWhile duffLoop cn)]

/-- `case 2:` is inside the `do` loop: the jump enters the switch body's
block, then the loop, then the loop body's block, with the rest of each
compound statement after it. -/
theorem duff_case_in_loop :
    selectCase 2 duffBody = some ([.block [], .seq [], .loopDo duffLoop cn, .block [], .seq [.case 1 1 sx]],
      .case 2 2 sx) := rfl

/-- `case 0:` is the first statement, outside the loop. -/
theorem duff_case_zero :
    selectCase 0 duffBody = some ([.block [], .seq []], .case 0 0 (.doWhile duffLoop cn)) := rfl

/-- No `case` matches 7, and there is no `default`: no statement of the
body runs (6.8.4.2p5). -/
theorem no_match_no_default : selectCase 7 duffBody = none := rfl

/-- `{ default: x; case 1: x; }` -/
def dfltFirst : Stmt := .block #[] #[.default sx, .case 1 1 sx]

/-- A matching `case` wins over a `default` that comes first. -/
theorem case_before_default : selectCase 1 dfltFirst = some ([.block [], .seq []], .case 1 1 sx) := rfl

/-- Without a match, the `default` label. -/
theorem no_match_default : selectCase 5 dfltFirst = some ([.block [], .seq [.case 1 1 sx]], .default sx) := rfl

/-- A GNU range `case 1 ... 3` holds its ends and what is between them,
nothing else. -/
theorem case_range : (JumpTo.case 1).hits (.case 1 3 sx) = true ∧ (JumpTo.case 3).hits (.case 1 3 sx) = true ∧
    (JumpTo.case 4).hits (.case 1 3 sx) = false ∧ (JumpTo.case 0).hits (.case 1 3 sx) = false := by decide

/-- `{ switch (c) { case 1: L: x; } }` -/
def nested : Stmt := .block #[] #[.switch cn (.case 1 1 (.label "L" sx))]

/-- The `case 1` of the nested `switch` is not the outer `switch`'s
(6.8.4.2p3). -/
theorem nested_case_hidden : selectCase 1 nested = none := rfl

/-- A `goto` reaches a label inside a nested `switch`, inside its body
(a `break` there leaves the nested `switch`). -/
theorem goto_into_nested_switch :
    seek (.label "L") nested = some ([.block [], .seq [], .endSwitch], .label "L" sx) := rfl

/-- `break` inside a `switch` inside a loop leaves the `switch`, not the
loop. -/
theorem break_leaves_switch (k : Cont) :
    (Cont.seq [] (.endSwitch (.loopWhile cn sx k))).breakOut = some ([], .loopWhile cn sx k) := rfl

/-- `continue` there continues the loop. -/
theorem continue_skips_switch (k : Cont) :
    (Cont.seq [] (.endSwitch (.loopWhile cn sx k))).continueAt = some ([], .loopWhile cn sx k) := by rfl

/-- `continue` inside a `switch` outside any loop has nowhere to go
(a constraint violation, 6.8.6.2p1). -/
theorem continue_no_loop : (Cont.seq [] (.endSwitch .stop)).continueAt = none := rfl

/-- `continue` in the body block of a `do` loop leaves the block and
then evaluates the loop's condition (C11 6.8.6.2p2: the jump is to the
end of the body, 6.8.5.2: the condition is evaluated after each
execution of the body), rather than leaving the loop or running the body
again unconditionally. -/
theorem continue_do_cond (E : EnvSpec) (k : Cont) (a : Act) (stk : List Frame) (m : Mem) :
    Step LU E log (.stmt .continue (.seq [sx] (.endBlock [5] (.loopDo sx cn k))) a stk m) none
      (.stmt .null (.loopDo sx cn k) a stk (m.freeAll [5])) ∧
    Step LU E log (.stmt .null (.loopDo sx cn k) a stk (m.freeAll [5])) none
      (.expr (.src cn) (.doCond sx cn) k a stk (m.freeAll [5])) :=
  ⟨.continueS rfl, .nullDo⟩

/-- In `for (; ; e) body`, `continue` runs the step `e` (6.8.5.3p1: the
step is evaluated after each execution of the body, which `continue`
ends), and `break` leaves the loop without running it. -/
theorem for_no_cond_step (E : EnvSpec) (k : Cont) (a : Act) (stk : List Frame) (m : Mem) :
    Step LU E log (.stmt .continue (.seq [sx] (.loopFor none (some cn) sx .none k)) a stk m) none
      (.stmt .null (.loopFor none (some cn) sx .none k) a stk (m.freeAll [])) ∧
    Step LU E log (.stmt .null (.loopFor none (some cn) sx .none k) a stk (m.freeAll [])) none
      (.expr (.src cn) (.forStep none (some cn) sx .none) k a stk (m.freeAll [])) ∧
    (Cont.seq [sx] (.loopFor none (some cn) sx .none k)).breakOut = some ([], k) :=
  ⟨.continueS rfl, .nullForStep, rfl⟩

/-- A `case` label reached in order falls through to its statement. -/
theorem case_falls_through (E : EnvSpec) (k : Cont) (a : Act) (stk : List Frame) (m : Mem) :
    Step LU E log (.stmt (.case 2 2 sx) k a stk m) none (.stmt sx k a stk m) := .caseS

/-- No `case` matches and no `default`: the `switch` continues after
its body. -/
theorem switch_skip_step (E : EnvSpec) (fp : Footprint) (k : Cont) (a : Act) (stk : List Frame) (m : Mem) :
    Step LU E log (.expr (.val (.int 7) fp) (.switchCond duffBody) k a stk m) none (.stmt .null k a stk m) :=
  .switchSkip rfl

/-- A `switch` on an indeterminate value is undefined. -/
theorem switch_indet_ub (E : EnvSpec) (fp : Footprint) (k : Cont) (a : Act) (stk : List Frame) (m : Mem) :
    Step LU E log (.expr (.val .undef fp) (.switchCond duffBody) k a stk m) none .wrong := .switchUB fun _ h => by cases h

/-- A `switch` on the missing value of a call that reached the `}` of
an `int` function (`switch (f())` with `int f(void) {}`) is undefined
(6.9.1p12): the value is `.void`, as no promotion applies to an `int`
result. -/
theorem switch_void_ub (E : EnvSpec) (fp : Footprint) (k : Cont) (a : Act) (stk : List Frame) (m : Mem) :
    Step LU E log (.expr (.val .void fp) (.switchCond duffBody) k a stk m) none .wrong := .switchUB fun _ h => by cases h

/-- A `switch` on a pointer is undefined (C11 6.8.4.2p1 makes it a
constraint violation; a well-typed program has none). -/
theorem switch_ptr_ub (E : EnvSpec) (fp : Footprint) (p : Ptr) (k : Cont) (a : Act) (stk : List Frame) (m : Mem) :
    Step LU E log (.expr (.val (.ptr p) fp) (.switchCond duffBody) k a stk m) none .wrong :=
  .switchUB fun _ h => by cases h

/-- The jump to `case 2` enters the switch body as `Enter` says: on top
of the end of the `switch`, the blocks without objects, the rest of
each compound statement, the end of the loop's body. -/
theorem duff_enter (a : Act) (m : Mem) (k : Cont) :
    Enter LU a m [.block [], .seq [], .loopDo duffLoop cn, .block [], .seq [.case 1 1 sx]] (.endSwitch k) a m
      (.seq [.case 1 1 sx] (.endBlock [] (.loopDo duffLoop cn (.seq [] (.endBlock [] (.endSwitch k)))))) :=
  .block .nil (.seq (.loopDo (.block .nil (.seq .nil))))

/-! ### `goto` -/

def lvx : LocalVar := { name := "x", type := intTy, align := 4, loc := default }
def lvy : LocalVar := { name := "y", type := intTy, align := 4, loc := default }

/-- `{ int x; B: x; { int y; L: x; goto B; } goto L; }`, the body of
`f`: `goto B` leaves `y`'s block, `goto L` enters it. -/
def inner : Stmt := .block #["y"] #[.label "L" sx, .goto "B"]
def fBody : Stmt := .block #["x"] #[.label "B" sx, inner, .goto "L"]

def fb : FunctionBody := { params := #[], locals := #[lvx, lvy], body := fBody }

/-- `f`'s activation: `x` in block 0, `y` (an earlier, dead instance) in
block 5. -/
def actF : Act :=
  { unit := 0, fn := mainFd fb, body := fb, locals := fun v => if v = "x" then some 0 else if v = "y" then some 5 else none, va := none }

/-- The continuation at the `goto L` at the end of the outer block. -/
def kOuter : Cont := .seq [] (.endBlock [0] (.endBlock [] .stop))

/-- `goto B` from the end of the outer block: the label is in the block
the `goto` is in, so it leaves and enters nothing; `x` keeps its block
(and so its value), and control continues at `B` with the rest of the
block after it. -/
theorem goto_back_keeps (E : EnvSpec) (stk : List Frame) (m : Mem) :
    Step LU E log (.stmt (.goto "B") kOuter actF stk m) none
      (.stmt (.label "B" sx) (.seq [inner, .goto "L"] (.endBlock [0] (.endBlock [] .stop))) actF stk m) := by
  have h := @Step.gotoS LU E log "B" kOuter actF stk m [.block ["x"], .seq [inner, .goto "L"]] (.label "B" sx)
    (.seq [inner, .goto "L"] (.endBlock [0] (.endBlock [] .stop))) [] actF m
    (.seq [inner, .goto "L"] (.endBlock [0] (.endBlock [] .stop))) rfl rfl (by decide) .nil
  exact h

/-- `goto L` from the end of the outer block enters `y`'s block: the
dead instance of `y` (block 5, not a scope of the jump) is not kept, so
the jump keeps only `x`'s block and has the inner block still to enter. -/
theorem goto_dead_instance_not_kept :
    keptPart actF kOuter.scopes [.block ["x"], .seq [.goto "L"], .block ["y"], .seq [.goto "B"]] kOuter.base =
      (.seq [.goto "L"] (.endBlock [0] (.endBlock [] .stop)), [.block ["y"], .seq [.goto "B"]]) := rfl

/-- So `goto L` leaves no block, and every step it takes enters `y`'s
block (with a new instance of `y`, by `AllocLocals`), to `L`, or is
undefined because `y` cannot be placed. -/
theorem goto_in_enters (E : EnvSpec) (stk : List Frame) (m : Mem) (s' : State)
    (h : Step LU E log (.stmt (.goto "L") kOuter actF stk m) none s') :
    s' = .wrong ∨ ∃ a' m' k', Enter LU actF m [.block ["y"], .seq [.goto "B"]]
      (.seq [.goto "L"] (.endBlock [0] (.endBlock [] .stop))) a' m' k' ∧
      s' = .stmt (.label "L" sx) k' a' stk m' := by
  have hs : seek (.label "L") (if hasVolParam actF.body then volEntry actF.body else actF.body.body) =
      some ([.block ["x"], .seq [.goto "L"], .block ["y"], .seq [.goto "B"]], .label "L" sx) := rfl
  cases h with
  | gotoLeave h₁ h₂ h₃ =>
    rw [hs] at h₁; cases h₁
    rw [goto_dead_instance_not_kept] at h₂; cases h₂
    obtain ⟨b, hb, hb'⟩ := h₃
    exact absurd (by simpa [kOuter, Cont.scopes] using hb) hb'
  | gotoS h₁ h₂ _ hen =>
    rw [hs] at h₁; cases h₁
    rw [goto_dead_instance_not_kept] at h₂; cases h₂
    exact .inr ⟨_, _, _, hen, rfl⟩
  | gotoUB => exact .inl rfl
  | gotoInLeave h₁ | gotoInS h₁ | gotoInUB h₁ => simp [kOuter, Cont.seekIn] at h₁

/-- The continuation at the `goto B` inside the inner block, with `y`
in block 1. -/
def kInner : Cont := .seq [] (.endBlock [1] (.seq [.goto "L"] (.endBlock [0] (.endBlock [] .stop))))

def actF' : Act := { actF with locals := fun v => if v = "x" then some 0 else if v = "y" then some 1 else none }

/-- `goto B` from inside the inner block first leaves it: `y`'s block 1
ends, and the `goto` continues from the outer block. -/
theorem goto_out_frees (E : EnvSpec) (stk : List Frame) (m : Mem) :
    Step LU E log (.stmt (.goto "B") kInner actF' stk m) none
      (.stmt (.goto "B") (.seq [inner, .goto "L"] (.endBlock [0] (.endBlock [] .stop))) actF' stk (m.freeAll [1])) := by
  have h := @Step.gotoLeave LU E log "B" kInner actF' stk m [.block ["x"], .seq [inner, .goto "L"]] (.label "B" sx)
    (.seq [inner, .goto "L"] (.endBlock [0] (.endBlock [] .stop))) [] rfl rfl ⟨1, by decide, by decide⟩
  exact h

/-! ### `switch` entering a block -/

/-- `{ int y = 1; case 2: x; ; }`, a `switch` body with its `case`
label past a local initialiser. -/
def sw2 : Stmt := .block #["y"] #[.init "y" #[.store #[] (ex (.intConst 1))], .case 2 2 sx, .null]

/-- `case 2` is inside `y`'s block, with the rest of the block after it. -/
theorem sw2_select : selectCase 2 sw2 = some ([.block ["y"], .seq [.null]], .case 2 2 sx) := rfl

/-- A value is its own only evaluable subexpression. -/
theorem plug_val {v fp r r' e'} (h : Plug (.val v fp) r r' e') : r = .val v fp := by cases h; rfl
theorem plugRet_val {v fp r r' e'} (h : PlugRet (.val v fp) r r' e') : r = .val v fp := by cases h; rfl

/-- `switch (2)` on that body (`Step.switchV`) enters `y`'s block
without running its initialiser: `y` is a new object (block `m.next`),
alive, of indeterminate contents (6.8.4.2p4, 6.2.4p6, 6.8p3), and
control continues at the `case` label, with the rest of the block, the
block's end and the end of the `switch` after it; every other step is
undefined. -/
theorem switch_enters_scope (E : EnvSpec) (fp : Footprint) (k : Cont) (stk : List Frame) (m : Mem) (s' : State)
    (h : Step LU E log (.expr (.val (.int 2) fp) (.switchCond sw2) k actF stk m) none s') :
    s' = .wrong ∨
      (s' = .stmt (.case 2 2 sx) (.seq [.null] (.endBlock [m.next] (.endSwitch k))) (actF.bind "y" m.next) stk
          (m.alloc 4 4 (LU.declTy actF.unit lvy.type) (.object true) .unit false).1 ∧
        ∃ blk, (m.alloc 4 4 (LU.declTy actF.unit lvy.type) (.object true) .unit false).1.blocks m.next = some blk ∧ blk.alive = true ∧ ∀ i, blk.contents i = .undef) := by
  cases h
  case switchV hsel hen =>
    rw [sw2_select] at hsel; cases hsel
    cases hen with
    | block hal hen =>
      cases hal with
      | cons hlv hsz _ hal =>
        cases hal
        cases hen with
        | seq hen =>
          cases hen
          have h1 : actF.localVar "y" = some lvy := rfl
          rw [h1] at hlv; cases hlv
          have h2 : objSize LU.target (LU.comps actF.unit) (LU.enums actF.unit) lvy.type.ty = some 4 := rfl
          rw [h2] at hsz; cases hsz
          have h3 : localAlign LU.target (LU.comps actF.unit) (LU.enums actF.unit) lvy = 4 := rfl
          rw [h3]
          refine .inr ⟨rfl, ?_⟩
          simp [Mem.alloc, Mem.update]
  case switchSkip hsel => rw [sw2_select] at hsel; cases hsel
  case stmtExprS => cases plug_val ‹Plug _ _ _ _›
  all_goals first | exact .inl rfl | skip
  case exprStep hp hr => cases hp.val; cases hr
  case call hc => cases hc <;> exact absurd (plug_val ‹Plug _ _ _ _›) (by simp)
  case trap => cases plug_val ‹Plug _ _ _ _›
  case volRMW => cases plug_val ‹Plug2 _ _ _ _ _ _›.plug; cases ‹VolRMW _ _ _ _ _ _ _ _›
  case volRMWReadConflictUB => cases plug_val ‹Plug2 _ _ _ _ _ _›.plug; cases ‹VolRMW _ _ _ _ _ _ _ _›
  case volRMWUB => cases plug_val ‹Plug _ _ _ _›; exfalso; assumption
  case alloca => first | (cases plugRet_val ‹PlugRet _ _ _ _›) | (cases plug_val ‹Plug _ _ _ _›)
  case atomic => cases ‹PlugRet _ _ _ _›; cases ‹AtomicStep _ _ _ _ _ _›

/-- The memory after `y`'s allocation in `switch_enters_scope`. -/
def mY (m : Mem) (L : Linked := LU) : Mem := (m.alloc 4 4 (L.declTy actF.unit lvy.type) (.object true) .unit false).1

/-- The jump of `switch_enters_scope` where `y` can be placed: then it
is not also undefined. Its one step is the jump (`switchV`), not
`switchEnterUB` (which needs that no entry exists), `switchUB` (the
value is an integer) nor any expression rule (a value is no redex). -/
theorem switch_placed_defined (E : EnvSpec) (fp : Footprint) (k : Cont) (stk : List Frame) (m : Mem) (s' : State)
    (hc : ∃ pl, (mY m).Consistent pl)
    (h : Step LU E log (.expr (.val (.int 2) fp) (.switchCond sw2) k actF stk m) none s') :
    s' = .stmt (.case 2 2 sx) (.seq [.null] (.endBlock [m.next] (.endSwitch k))) (actF.bind "y" m.next) stk (mY m) := by
  have hen : Enter LU actF m [.block ["y"], .seq [.null]] (.endSwitch k) (actF.bind "y" m.next) (mY m)
      (.seq [.null] (.endBlock [m.next] (.endSwitch k))) :=
    .block (.cons (lv := lvy) rfl rfl hc .nil) (.seq .nil)
  cases h
  case switchV hsel hen' =>
    rw [sw2_select] at hsel; cases hsel
    cases hen' with
    | block hal hen' =>
      cases hal with
      | cons hlv hsz _ hal =>
        cases hal
        cases hen' with
        | seq hen' =>
          cases hen'
          have h1 : actF.localVar "y" = some lvy := rfl
          rw [h1] at hlv; cases hlv
          have h2 : objSize LU.target (LU.comps actF.unit) (LU.enums actF.unit) lvy.type.ty = some 4 := rfl
          rw [h2] at hsz; cases hsz
          rfl
  case switchSkip hsel => rw [sw2_select] at hsel; cases hsel
  case switchEnterUB hsel _ hno => rw [sw2_select] at hsel; cases hsel; exact absurd ⟨_, _, _, hen⟩ hno
  case switchUB hv => exact absurd rfl (hv 2)
  case exprStep hp hr => cases hp.val; cases hr
  case exprUB => cases plug_val ‹Plug _ _ _ _›; have hr := ‹RedInSlice _ _ _›; simp [RedInSlice] at hr
  case exprUBSome hr => cases plug_val ‹Plug _ _ _ _›; cases hr with
    | placed _ hr _ => simp [RedInSlice] at hr
    | picked _ _ _ hr _ => simp [RedInSlice] at hr
    | nullptrAccess h _ _ => exact h.elim
    | bitField _ hr _ => cases hr
    | volObj ha => simp [accessed] at ha
    | volBitField ha => simp [bfAccessed] at ha
    | volVa ha => cases ha
    | volAgg ha _ _ hc => cases ha <;> cases hc
  case exprConflictUB hx => obtain ⟨_, _, _, _, _, hp, -⟩ := hx; cases plug_val hp
  case callUB => cases plug_val ‹Plug _ _ _ _›
  case callPreUB => cases plug_val ‹Plug _ _ _ _›
  case callPreCompUB => cases plug_val ‹Plug _ _ _ _›
  case volUB => cases plug_val ‹Plug _ _ _ _›; exact absurd ‹VolRedex _ _ _› id
  case stmtExprS => cases plug_val ‹Plug _ _ _ _›
  case stmtExprUB => cases plug_val ‹Plug _ _ _ _›
  case atomicUB => cases plug_val ‹Plug _ _ _ _›; exact absurd ‹AtomicRedex _ _ _› id
  case atomicVolUB | atomicHitUB => cases plug_val ‹Plug _ _ _ _›; exact absurd ‹AtomicRedex _ _ _› id
  case atomicUBSome => cases plug_val ‹Plug _ _ _ _›; cases ‹AtomicUBSome _ _ _›
  case exprAggUB => cases plug_val ‹Plug _ _ _ _›
  case condUB hc' _ => rcases hc' with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, _, _, h⟩ <;> cases h
  case call hc' => cases hc' <;> exact absurd (plug_val ‹Plug _ _ _ _›) (by simp)
  case trap => cases plug_val ‹Plug _ _ _ _›
  case volRMW => cases plug_val ‹Plug2 _ _ _ _ _ _›.plug; cases ‹VolRMW _ _ _ _ _ _ _ _›
  case volRMWReadConflictUB => cases plug_val ‹Plug2 _ _ _ _ _ _›.plug; cases ‹VolRMW _ _ _ _ _ _ _ _›
  case volRMWUB => cases plug_val ‹Plug _ _ _ _›; exfalso; assumption
  case alloca => first | (cases plugRet_val ‹PlugRet _ _ _ _›) | (cases plug_val ‹Plug _ _ _ _›)
  case allocaUB => cases plug_val ‹Plug _ _ _ _›
  case atomic => cases ‹PlugRet _ _ _ _›; cases ‹AtomicStep _ _ _ _ _ _›

/-! ### `switch` from its statement -/

/-- A source expression has no unsequenced conflict: it is no node yet. -/
theorem src_no_conflict (e : Ast.Expr) : ¬ ExprConflict (.src e) := by
  rintro ⟨_, _, _, _, _, hp, _⟩; cases hp

/-- `switch (7)` on Duff's body, from the statement: the controlling
expression is evaluated as a full expression (`switchS`, then the
constant's step), and with no `case` 7 nor `default` the `switch` runs
none of its body (`switchSkip`). -/
theorem switch_entry_skip (E : EnvSpec) (k : Cont) (a : Act) (stk : List Frame) (m : Mem) :
    Step LU E log (.stmt (.switch (ex (.intConst 7)) duffBody) k a stk m) none
        (.expr (.src (ex (.intConst 7))) (.switchCond duffBody) k a stk m) ∧
      Step LU E log (.expr (.src (ex (.intConst 7))) (.switchCond duffBody) k a stk m) none
        (.expr (.val (.int 7) []) (.switchCond duffBody) k a stk m) ∧
      Step LU E log (.expr (.val (.int 7) []) (.switchCond duffBody) k a stk m) none (.stmt .null k a stk m) :=
  ⟨.switchS, .exprStep (src_no_conflict _) (.of_plug (by rfl) .here) .intConst, .switchSkip rfl⟩

/-- `switch (2)` on Duff's body, from the statement: after the same
evaluation, the jump enters the body, the loop and the loop body's block
and continues at `case 2` (`switchV`, `duff_enter`). -/
theorem switch_entry_case (E : EnvSpec) (k : Cont) (a : Act) (stk : List Frame) (m : Mem) :
    Step LU E log (.stmt (.switch (ex (.intConst 2)) duffBody) k a stk m) none
        (.expr (.src (ex (.intConst 2))) (.switchCond duffBody) k a stk m) ∧
      Step LU E log (.expr (.src (ex (.intConst 2))) (.switchCond duffBody) k a stk m) none
        (.expr (.val (.int 2) []) (.switchCond duffBody) k a stk m) ∧
      Step LU E log (.expr (.val (.int 2) []) (.switchCond duffBody) k a stk m) none
        (.stmt (.case 2 2 sx)
          (.seq [.case 1 1 sx] (.endBlock [] (.loopDo duffLoop cn (.seq [] (.endBlock [] (.endSwitch k)))))) a stk m) :=
  ⟨.switchS, .exprStep (src_no_conflict _) (.of_plug (by rfl) .here) .intConst,
    .switchV duff_case_in_loop (duff_enter a m k)⟩

/-! ### GNU labels as values have no rule (lean-c-frontend#283)

The intake refuses them (`slice.label-address`, `slice.computed-goto`);
the semantics gives them no behaviour (docs/C-SEMANTICS.md, *`switch`,
labels and `goto`*). -/

/-- A computed `goto` is stuck at its statement: no step of any kind, its
operand not evaluated. -/
theorem computed_goto_stuck (L : Linked) (E : EnvSpec) (log : List Event) (e : Ast.Expr) (k : Cont) (a : Act)
    (stk : List Frame) (m : Mem) (ev : Option Event) (s' : State) :
    ¬ Step L E log (.stmt (.computedGoto e) k a stk m) ev s' := by
  intro h; cases h

/-- A label's address is stuck as a source expression: `kidsOf` does not
unfold it, no `Red` step, no `RedUB`, and it is not in `NodeInSlice` at
any type. -/
theorem label_addr_stuck (X : Ctx) (f l : String) (ty : QualType) (cat : ValueCat) (loc : SrcPos) (m : Mem) :
    kidsOf (.labelAddr f l) = none ∧
      ¬ NodeInSlice X.L.target (X.L.enums X.act.unit) (.labelAddr f l) ty ∧
      (¬ ∃ r m', Red X (.src (.mk (.labelAddr f l) ty cat loc)) m r m') ∧
      ¬ RedUB X (.src (.mk (.labelAddr f l) ty cat loc)) m := by
  refine ⟨rfl, fun h => by simp [NodeInSlice] at h, ?_, ?_⟩
  · rintro ⟨r, m', h⟩
    cases h with
    | unfold hk => cases hk
    | vmUnfold hk => cases hk
  · intro h
    cases h with
    | placed _ hs _ => exact hs
    | nullptrAccess hn _ _ => exact hn
    | bitField _ hb _ => cases hb
    | picked _ _ _ hs _ => exact hs
    | volObj ha => simp [accessed] at ha
    | volBitField ha => simp [bfAccessed] at ha
    | volVa ha => simp [vaAccessed] at ha
    | volAgg ha => simp [accessed] at ha

/-- A label address in a flattened static initialiser has no startup
bytes (`initItemBytes`). -/
theorem label_addr_item_no_bytes (L : Linked) (u : Nat) (f l : String) :
    initItemBytes L u (.labelAddr f l) = none := rfl

end VerifiedCC.C.SemTestsJump
