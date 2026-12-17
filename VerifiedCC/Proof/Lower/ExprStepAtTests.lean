/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.ExprMidEnter
import VerifiedCC.Proof.Lower.StepAtTests

/-!
# Tests of the expression step at the flag

Regressions for floats PR 3b-2h4, the expression step with the floats
slice (`fl = true`):

- the parts of the expression step (`stepPartsAt`) and its seams
  (`midStep_holds`, `midEnter_holds`) hold at `true`, so no part or seam
  is a hypothesis of the expression-step theorem at `true`
  (`exprMatch_step_all`): only its premises, the setting, the match, the
  invariant, and a target step (`Lc.Step`) that is not a call
  (`NotCall`);
- a floating condition is related at `true` only (`CondRAt.flt`), and its
  truth value is ready from the value's (`ready_ftruth`), the case
  `done_cond` adds;
- a floating subobject is one an initialiser's step matches at `true`
  only (`initTy`), with its format's chunk as its access
  (`accessOf_initTy`);
- sources with a floating condition and a floating initialiser lower at
  the flag, and the intake refuses them without it;
- a `switch` jumps into a `while`, a `for` and a `do` with a floating
  condition, and into a `for` with a floating step, along related paths in C and in the lowering at the flag;
  the `for`'s path resumes at its step, then its test, a `for` with no
  test at its floating step, and the `do`'s at its floating test;
- a `double` member at a nonzero offset is initialised by a `ptrAdd` to
  its offset and a floating `init` of its value's bits, the object's only
  floating `init`.

Owner: lane A (`Lower.correct`).
-/

namespace VerifiedCC.Proof.Lower.ExprStepAtTests

open CFrontend CFrontend.Ast VerifiedCC.IR VerifiedCC.Compile VerifiedCC.Compile.Lower VerifiedCC.Proof.Lower
open VerifiedCC VerifiedCC.IR.Lc.LowerTests VerifiedCC.Proof.Lower.StepAtTests

/-! ### The parts and the seams at the flag -/

example : StepPartsAt true := stepPartsAt true
example : MidStepAt true := midStep_holds true
example : MidEnterAt true := midEnter_holds true

/-- **The expression-step theorem at the flag**, with every part and
seam proved at `true`. -/
example {ps : List Program} {us : List Lc.Unit} (hS : SettingAt true ps us) {E : C.EnvSpec} {log : List C.Event}
    {i S K a' stk' m' e c k a stk m l t'}
    (hms : MSAt (exprMatchAt true us) ps us true i (.stmt S K a' stk' m') (.expr e c k a stk m))
    (hinv : InvAt true ps (.expr e c k a stk m)) (hnc : NotCall S) (hst : Lc.Step us E log (.stmt S K a' stk' m') l t') :
    ReachAt true (exprMatchAt true us) ps us E i (.expr e c k a stk m, log) l t' ∨
      HandoffAt true (exprMatchAt true us) ps us E i (.expr e c k a stk m, log) (.stmt S K a' stk' m') :=
  exprMatch_step_all hS hms hinv hnc hst

/-! ### A floating condition -/

/-- **A floating condition is related at the flag**, with no code
(`CondRAt.flt`), and its truth value is ready when the value's truth is
(`ready_ftruth`). -/
example {G : Cfg.Ctx} {ρ : Cfg.Temps} {m : C.Mem} {f : C.FFmt} {x : Expr (.flt f)} {w : C.Val} {b : Bool} {n : Nat}
    (hv : ValR G ρ w (some ⟨.flt f, x⟩)) (ht : C.truth m w = some b) :
    CondRAt true ⟨.flt f, x⟩ n [] ⟨.b32, true, .ftruth x⟩ n ∧ Ready G ρ m w ⟨.b32, true, .ftruth x⟩ :=
  ⟨.flt, ready_ftruth hv ht⟩

/-- Without the flag a floating value is no condition (`CondR`). -/
example {f : C.FFmt} {x : Expr (.flt f)} {n : Nat} {cc : List St} {cv n'} : ¬ CondR ⟨.flt f, x⟩ n cc cv n' := by
  intro h; cases h

/-! ### A floating initialiser -/

/-- **A `double` subobject is matched by an initialiser's step at the
flag only.** -/
example : initTy true dblTy = true ∧ initTy false dblTy = false := by decide

/-- Its access is not volatile, and is its format's chunk. -/
example {t : Sty} {al : Nat} (ht : styOf? Target.x86_64_linux dblTy.ty true = some t)
    (ha : C.alignOf Target.x86_64_linux dblTy.ty = some al) :
    dblTy.quals.volatile = false ∧ ∃ c, C.accessOf Target.x86_64_linux dblTy = some (c, al) ∧ ChunkR c t :=
  accessOf_initTy rfl ht ha

/-! ### Sources with these cases -/

/- A floating condition, and a floating initialiser, lower at the flag;
the intake refuses them without it. -/
#guard lowersAt "int f(void) { double d = 1; if (d) return 1; return 0; }" = some (true, false)
#guard lowersAt "int f(void) { double d = 1; while (d) d = 0; return 0; }" = some (true, false)
#guard lowersAt "int f(void) { double d = 1.0; return 0; }" = some (true, false)

/-! ### A `switch` into a loop with a floating condition -/

/-- The body of the first `switch` of a C statement. -/
partial def cSwitch : Ast.Stmt → Option Ast.Stmt
  | .switch _ b => some b
  | .block _ ss => ss.toList.findSome? cSwitch
  | .ite _ t e => (cSwitch t).orElse fun _ => cSwitch e
  | .while _ b | .doWhile b _ | .for _ _ b _ | .case _ _ b | .default b | .label _ b => cSwitch b
  | _ => none

/-- The body of the first `switch` of a lowered statement. -/
def lcSwitch : Lc.Stmt → Option Lc.Stmt
  | .switch _ b => some b
  | .seq a b | .ite _ a b => (lcSwitch a).orElse fun _ => lcSwitch b
  | .block b | .loop b | .scope _ b | .label _ b | .case _ _ _ b | .dflt _ b => lcSwitch b
  | _ => none

def cTag : C.PathFrame → String
  | .seq _ => "seq" | .block _ => "block" | .loopWhile _ _ => "loopWhile" | .loopDo _ _ => "loopDo"
  | .loopFor .. => "loopFor" | .endSwitch => "endSwitch"

/-- A lowered frame; a `loop` whose body is its test then its body's
`block` is the lowered `while` (`PathRAt.loopWhile`), and one whose body
is its test, its body's `block` then its step the lowered `for`
(`PathRAt.loopForTest`; with no test, `PathRAt.loopForNone`), and one whose body is its body's `block` then
its test the lowered `do` (`PathRAt.loopDo`). -/
def lcTag : Lc.PathFrame → String
  | .seq _ => "seq" | .block => "block"
  | .loop (.seq .skip (.seq (.block _) _)) => "loop(body;step)"
  | .loop (.seq _ (.seq (.block _) _)) => "loop(test;body;step)"
  | .loop (.seq _ (.block _)) => "loop(test;body)" | .loop (.seq (.block _) _) => "loop(body;test)"
  | .loop _ => "loop"
  | .scope _ => "scope"

def cTgt : Ast.Stmt → String
  | .case lo hi _ => s!"case {lo} {hi}" | .default _ => "default" | _ => "other"

def lcTgt : Lc.Stmt → String
  | .case _ lo hi _ => s!"case {lo} {hi}" | .dflt _ _ => "default" | _ => "other"

/-- The straight-line instructions of a lowered statement. -/
def instrs : Lc.Stmt → List Instr
  | .instr i => [i]
  | .seq a b | .ite _ a b => instrs a ++ instrs b
  | .block b | .loop b | .scope _ b | .label _ b | .case _ _ _ b | .dflt _ b | .switch _ b => instrs b
  | _ => []

/-- What the first `switch` of a source's first function selects on `v`,
in C (`C.selectCase`) and in its lowering at the flag (`Lc.selectCase`):
the frames of the paths, and the targets. -/
def sel (src : String) (v : Int) : Option ((List String × String) × (List String × String)) := do
  let .ok p := parse src | none
  let fd ← p.functions[0]?
  let b ← fd.body
  let cb ← cSwitch b.body
  let .ok u := Lower.unit Target.x86_64_linux p true | none
  let fn ← u.funcs.head?
  let lb ← lcSwitch fn.body
  let (cf, ct) ← C.selectCase v cb
  let (lf, lt) ← Lc.selectCase v lb
  pure ((cf.map cTag, cTgt ct), (lf.map lcTag, lcTgt lt))

/-- A `case` inside a `while` whose condition is floating, reached from
the enclosing `switch` (C17 6.8.4.2p4: control jumps to the matched
`case` label, into the loop's body), lowered at the flag only. -/
def swSrc : String :=
  "int f(int x) { double d = 0; switch (x) { case 0: return 0; while (d) { case 1: return 1; } } return 2; }"

#guard lowersAt swSrc = some (true, false)

/- `switch (x)` on `1` jumps into the loop's body, past its floating test,
in C (a `loopWhile` frame) and in the lowering (into the `block` of the
lowered loop's body, after its test), to the same `case`; on `0`, to the
`case` before the loop. These are the paths `lowS_selectCase` relates
(`PathRAt.loopWhile` at `true`). -/
#guard sel swSrc 1 = some ((["block", "seq", "loopWhile", "block", "seq"], "case 1 1"),
  (["scope", "loop(test;body)", "block", "scope"], "case 1 1"))
#guard sel swSrc 0 = some ((["block", "seq"], "case 0 0"), (["scope", "seq"], "case 0 0"))

/-- The instructions of the `seq` frames of the lowered path the first
`switch` of a source's first function selects on `v`. -/
def selSeqs (src : String) (v : Int) : Option (List (List Instr)) := do
  let .ok p := parse src | none
  let .ok u := Lower.unit Target.x86_64_linux p true | none
  let fn ← u.funcs.head?
  let lb ← lcSwitch fn.body
  let (lf, _) ← Lc.selectCase v lb
  pure (lf.filterMap fun (f : Lc.PathFrame) => match f with | .seq s => some (instrs s) | _ => none)

/-- Whether the instructions store to slot `sl`. -/
def storesTo (sl : Nat) (is : List Instr) : Bool :=
  is.any fun i => match i with | .store (.slot s) _ _ => s == sl | _ => false

/-- A `case` inside a `for` whose floating condition is false on entry,
with an observable step (`n++`). -/
def forSrc : String :=
  "int f(int x) { double d = 0; int n = 0; switch (x) { for (; d; n++) { case 1: n += 10; } } return n; }"

#guard lowersAt forSrc = some (true, false)

/- `switch (x)` on `1` jumps into the `for`'s body, past its test, in C (a
`loopFor` frame) and in the lowering (`PathRAt.loopForTest`: the `loop`
of the test, the body's `block` and the step, then a `seq` of the step,
then the body's `block`). Entering the path (`Lc.Enter`, `C.Enter`,
related by `enterR`) makes those frames the continuation: after the
body, the step runs once (the `seq` frame's instructions, which store
`n`), then the loop, whose floating test is false, exits. -/
#guard sel forSrc 1 = some ((["block", "seq", "loopFor", "block", "seq"], "case 1 1"),
  (["scope", "loop(test;body;step)", "seq", "block", "scope"], "case 1 1"))
/-- Whether the instructions add the constant `c` (`n++` adds `1`,
`n += 10` adds `10`). -/
def addsConst (c : Nat) (is : List Instr) : Bool :=
  is.any fun i => match i with | .set _ (.bin .add _ (.const k)) => k.toNat == c | _ => false

/- The `seq` frame is the step `n++`: it adds `1` and stores `n`, and it
is not the body's `n += 10`. -/
#guard (selSeqs forSrc 1).map (·.map fun is => storesTo 2 is && addsConst 1 is && !addsConst 10 is) = some [true]

/-- A `case` inside a `do` whose floating test is false, with an
observable body (`n += 10`). -/
def doSrc : String :=
  "int f(int x) { double d = 0; int n = 0; switch (x) { do { case 1: n += 10; } while (d); } return n; }"

#guard lowersAt doSrc = some (true, false)

/-- The `seq` frames of the lowered path the first `switch` of a source's
first function selects on `v`. -/
def selSeqStmts (src : String) (v : Int) : Option (List Lc.Stmt) := do
  let .ok p := parse src | none
  let .ok u := Lower.unit Target.x86_64_linux p true | none
  let fn ← u.funcs.head?
  let lb ← lcSwitch fn.body
  let (lf, _) ← Lc.selectCase v lb
  pure (lf.filterMap fun (f : Lc.PathFrame) => match f with | .seq s => some s | _ => none)

/-- Whether a lowered statement is the floating test of a loop: the load
of the `double` in slot `sl` into a temporary, then an `ite` on the
`ftruth` of that temporary that leaves the loop (`exit 0`) when it is
false. -/
def fltTest (sl : Nat) : Lc.Stmt → Bool
  | .seq (.instr (.load x (.slot s) 8)) (.ite (.ftruth (.temp y)) .skip (.exit 0)) => s == sl && x.idx == y.idx
  | _ => false

/- `switch (x)` on `1` jumps into the `do`'s body, in C (a `loopDo` frame)
and in the lowering (`PathRAt.loopDo`: the `loop` of the body's `block`
and the test, then a `seq` of the test, then the body's `block`). After
the body the continuation runs the floating test of `d` (C17 6.8.5.2p1:
the test follows each execution of the body), which leaves the loop,
rather than the body again. -/
#guard sel doSrc 1 = some ((["block", "seq", "loopDo", "block", "seq"], "case 1 1"),
  (["scope", "loop(body;test)", "seq", "block", "scope"], "case 1 1"))
#guard (selSeqStmts doSrc 1).map (·.map (fltTest 1)) = some [true]

/-- Whether the instructions add the `double` constant of bits `b`
(`farith .add`) and store a value to slot `sl` at alignment `8`. -/
def faddsStores (sl b : Nat) (is : List Instr) : Bool :=
  is.any (fun i => match i with | .farith _ .add _ (.fconst v) => v.toNat == b | _ => false) &&
    is.any fun i => match i with | .store (.slot s) _ 8 => s == sl | _ => false

/-- A `case` inside a `for` with no controlling expression and a floating
step (`d += 1.0`, a `LowStepAt true`), whose body ends the loop. -/
def forNoneSrc : String :=
  "int f(int x) { double d = 0; switch (x) { for (;; d += 1.0) { case 1: if (d > 1.5) return 1; } } return 0; }"

#guard lowersAt forNoneSrc = some (true, false)

/- `switch (x)` on `1` jumps into the body (C: `loopFor`; lowered:
`PathRAt.loopForNone`, the `loop` of no test, the body's `block` and the
step, then a `seq` of the step). After the body the continuation runs
the floating step, adding `1.0` (`0x3FF0000000000000`) to `d` and storing
it, before the loop starts the body again (C17 6.8.5.3p1-2: with no
controlling expression, the step follows each execution of the body). -/
#guard sel forNoneSrc 1 = some ((["block", "seq", "loopFor", "block", "seq"], "case 1 1"),
  (["scope", "loop(body;step)", "seq", "block", "scope"], "case 1 1"))
#guard (selSeqs forNoneSrc 1).map (·.map (faddsStores 1 0x3FF0000000000000)) = some [true]

/-! ### A floating member at a nonzero offset -/

/-- The instructions of the lowering at the flag of a source's first
function. -/
def fnInstrs (src : String) : Option (List Instr) := do
  let .ok p := parse src | none
  let .ok u := Lower.unit Target.x86_64_linux p true | none
  let fn ← u.funcs.head?
  pure (instrs fn.body)

/-- Whether the instructions compute the address of slot `0` at byte
`off` into a temporary, then initialise through it the floating bits `b`
at alignment `al` (`StRAt.zero`'s `OffR.pos` and `init`). -/
def fltInitAt (off b al : Nat) : List Instr → Bool
  | .ptrAdd x (.slot 0) (.const k) 1 none :: (.init (.temp y) (.fconst v) al') :: rest =>
      (k.toNat == off && y.idx == x.idx && v.toNat == b && al' == al) || fltInitAt off b al rest
  | _ :: rest => fltInitAt off b al rest
  | [] => false

/-- A `double` member after an `int` one, initialised to `1.5`. -/
def memSrc : String := "struct s { int y; double x; }; int f(void) { struct s v = { 2, 1.5 }; return v.y; }"

#guard lowersAt memSrc = some (true, false)

/- Its initialiser stores the bits of `1.5` (`0x3FF8000000000000`) at byte
`8` of the object, aligned to `8`: the address's `ptrAdd` (the nonzero
offset of `zeroRun_offInit`), then the floating `init`. -/
#guard (fnInstrs memSrc).map (fltInitAt 8 0x3FF8000000000000 8) = some true

/-- The number of floating `init`s among the instructions: of a value
of floating type, whatever its form. -/
def fltInits (is : List Instr) : Nat :=
  (is.filter fun i => match i with | @Instr.init (.flt _) _ _ _ => true | _ => false).length

/- It is the object's only floating `init`: none stores directly into
slot `0` (offset `0`, the base, `v.y`'s bytes). -/
#guard (fnInstrs memSrc).map fltInits = some 1

end VerifiedCC.Proof.Lower.ExprStepAtTests
