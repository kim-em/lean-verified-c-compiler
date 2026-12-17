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
  `done_cond` adds: in binary64 and binary32, on `-0.0` false, on a
  quiet NaN and the smallest subnormal true; an indeterminate value has
  none in C, and its lowered `ftruth` no value, so both sides are
  undefined (`reach_condUBD`, `iteUB`);
- a floating subobject is one an initialiser's step matches at `true`
  only (`initTy`; unqualified `float` and `double`, not `const` or
  `volatile` ones), with its format's chunk as its access
  (`accessOf_initTy`; concretely binary64 at `8`, binary32 at `4`);
- sources with a floating condition and a floating initialiser lower at
  the flag, and the intake refuses them without it (`slice.type`);
- a `switch` jumps into a `while`, a `for` and a `do` with a floating
  condition, and into a `for` with a floating step, along related paths
  in C and in the lowering at the flag (`lowS_selectCase`), with a block
  object's `scope` (the same object's slot) on the way, and into either
  arm of a floating `if`; a jump past an initialised declaration is
  refused (`slice.jump-init`); the lowered loop's test is the floating
  test of the condition, and the continuation runs the `for`'s step
  (exactly `n++`, or `d += 1.0`) and the `do`'s floating test;
- a `switch` on `(int)(d + 1.0)` reads the `ftoi` of the floating sum
  (`done_switch`'s catch-up at the flag);
- a `double` member at offset `8`, and a `float` member at offset `4`,
  are initialised straight-line by a `ptrAdd` to the offset and a
  floating `init` of the value's bits in its format: the object's whole
  write sequence is the `int` member's `init`, then that one.

The tests check these cases at the level of values, lowered instructions
and paths. A closed end-to-end instance at `true` (a closed
`SettingAt true` and a matched state with `InvAt true` on which the
expression step runs) is the assembly PR's open item (`FLOATS.md`).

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

/-- **The branch `done_cond` takes on a floating `-0.0`** (C17 6.8.4.1p2,
6.8.5p4: the condition compares equal to `0`): its truth value is
ready, false, and the lowered `ftruth` is `0`, so the `ite` takes its
`else` arm as C does. -/
example {G : Cfg.Ctx} {ρ : Cfg.Temps} {m : C.Mem} :
    C.truth m (.f64 0x8000000000000000) = some false ∧
      Ready G ρ m (.f64 0x8000000000000000) ⟨.b32, true, .ftruth (.fconst (f := .f64) 0x8000000000000000)⟩ := by
  have h : C.truth m (.f64 0x8000000000000000) = some false := by unfold C.truth; dsimp only; decide +kernel
  exact ⟨h, ready_ftruth ⟨rfl, by simp [TyOK]⟩ h⟩

/-- **And on a quiet NaN**, which compares unequal to `0` (C17 6.5.9p3
with Annex F.9.3, for quiet NaNs; the dialect extends it to signaling
ones, `docs/PROFILE.md`): true, the `then` arm. -/
example {G : Cfg.Ctx} {ρ : Cfg.Temps} {m : C.Mem} :
    C.truth m (.f64 0x7FF8000000000000) = some true ∧
      Ready G ρ m (.f64 0x7FF8000000000000) ⟨.b32, true, .ftruth (.fconst (f := .f64) 0x7FF8000000000000)⟩ := by
  have h : C.truth m (.f64 0x7FF8000000000000) = some true := by unfold C.truth; dsimp only; decide +kernel
  exact ⟨h, ready_ftruth ⟨rfl, by simp [TyOK]⟩ h⟩

/-- **In binary32 too**: `-0.0f` is false, the smallest positive
subnormal (`0x00000001`) and a quiet NaN true, in C and in the lowered
`ftruth`. -/
example {G : Cfg.Ctx} {ρ : Cfg.Temps} {m : C.Mem} :
    C.truth m (.f32 0x80000000) = some false ∧ C.truth m (.f32 0x00000001) = some true ∧
      C.truth m (.f32 0x7FC00000) = some true ∧
      Ready G ρ m (.f32 0x80000000) ⟨.b32, true, .ftruth (.fconst (f := .f32) 0x80000000)⟩ ∧
      Ready G ρ m (.f32 0x00000001) ⟨.b32, true, .ftruth (.fconst (f := .f32) 0x00000001)⟩ ∧
      Ready G ρ m (.f32 0x7FC00000) ⟨.b32, true, .ftruth (.fconst (f := .f32) 0x7FC00000)⟩ := by
  have h₁ : C.truth m (.f32 0x80000000) = some false := by unfold C.truth; dsimp only; decide +kernel
  have h₂ : C.truth m (.f32 0x00000001) = some true := by unfold C.truth; dsimp only; decide +kernel
  have h₃ : C.truth m (.f32 0x7FC00000) = some true := by unfold C.truth; dsimp only; decide +kernel
  exact ⟨h₁, h₂, h₃, ready_ftruth ⟨rfl, by simp [TyOK]⟩ h₁, ready_ftruth ⟨rfl, by simp [TyOK]⟩ h₂,
    ready_ftruth ⟨rfl, by simp [TyOK]⟩ h₃⟩

/-- **And on an indeterminate value**, `.undef` or a `.mixed` one (of
bytes not those of one value): it has no truth value in C, so
`done_cond` takes its undefined case (`reach_condUBD`); and the lowered
`ftruth` of a floating temporary holding it has no value, so the
target's `ite` has no step but `iteUB`, whose premise holds. That a
condition with no truth value is undefined is the repository's rule
(`docs/C-SEMANTICS.md`; C17 6.3.2.1p2 and 6.2.6.1p5 give particular
undefined reads, and the informative J.2 lists the use of an
indeterminate automatic object). -/
example {G : Cfg.Ctx} {m : C.Mem} (bs : List C.AByte) :
    C.truth m .undef = none ∧ C.truth m (.mixed bs) = none ∧
      (Expr.ftruth (.temp (⟨0⟩ : Temp (.flt .f64)))).eval G Cfg.Temps.init = none ∧
      (Expr.ftruth (.temp (⟨0⟩ : Temp (.flt .f64)))).eval G
        (Cfg.Temps.init.set ⟨.flt .f64, ⟨0⟩⟩ (.mixed bs)) = none ∧
      ∀ v, (Expr.ftruth (.temp (⟨0⟩ : Temp (.flt .f64)))).eval G Cfg.Temps.init = some v → C.truth m v = none :=
  ⟨rfl, rfl, rfl, by simp [Expr.eval, Cfg.Temps.set, VerifiedCC.IR.isFltOf], fun _ h => by cases h⟩

/-! ### A floating initialiser -/

/-- **A `double` subobject is matched by an initialiser's step at the
flag only**, and an unqualified `float` one too; a `const` or
`volatile` `double` is not (`flt?` takes unqualified floating types). -/
example : initTy true dblTy = true ∧ initTy false dblTy = false ∧
    initTy true (.mk (.float .float) {} none) = true ∧
    initTy true (.mk (.float .double) { const := true } none) = false ∧
    initTy true (.mk (.float .double) { volatile := true } none) = false := by decide

/-- The concrete accesses: a `double`'s is the binary64 chunk at
alignment `8`, a `float`'s the binary32 chunk at alignment `4`, the
chunks of their lowered types (`Cfg.chunkOf`). -/
example : C.accessOf Target.x86_64_linux dblTy = some (.flt .f64, 8) ∧
    C.accessOf Target.x86_64_linux (.mk (.float .float) {} none) = some (.flt .f32, 4) ∧
    Cfg.chunkOf (.flt .f64) = .flt .f64 ∧ Cfg.chunkOf (.flt .f32) = .flt .f32 ∧
    styOf? Target.x86_64_linux dblTy.ty true = some (.flt .f64) ∧
    styOf? Target.x86_64_linux (.float .float) true = some (.flt .f32) := by decide

/-- Its access is not volatile, and is its format's chunk. -/
example {t : Sty} {al : Nat} (ht : styOf? Target.x86_64_linux dblTy.ty true = some t)
    (ha : C.alignOf Target.x86_64_linux dblTy.ty = some al) :
    dblTy.quals.volatile = false ∧ ∃ c, C.accessOf Target.x86_64_linux dblTy = some (c, al) ∧ ChunkR c t :=
  accessOf_initTy rfl ht ha

/-! ### Sources with these cases -/

/-- The intake's rejections without the flag of a source
(`sourceRejectionsAt false`). -/
def rejectsFalse (src : String) : Option (Array String) :=
  match parse src with
  | .ok p => some ((sourceRejectionsAt false p).map (·.id))
  | .error _ => none

/- A floating condition, and a floating initialiser, lower at the flag;
without it the intake refuses them, for their floating types
(`slice.type`, and `slice.expr` for the floating constant), and their
integer twin is accepted. -/
def ifSrc : String := "int f(void) { double d = 1; if (d) return 1; return 0; }"
def whileSrc : String := "int f(void) { double d = 1; while (d) d = 0; return 0; }"
def initSrc : String := "int f(void) { double d = 1.0; return 0; }"
#guard lowersAt ifSrc = some (true, false)
#guard lowersAt whileSrc = some (true, false)
#guard lowersAt initSrc = some (true, false)
#guard rejectsFalse ifSrc = some #["slice.type", "slice.type", "slice.type"]
#guard rejectsFalse whileSrc = some #["slice.type", "slice.type", "slice.type", "slice.type"]
#guard rejectsFalse initSrc = some #["slice.type", "slice.expr"]
#guard rejectsFalse "int f(void) { int n = 1; if (n) return 1; return 0; }" = some #[]

/-! ### Lowered code -/

/-- The straight-line instructions of a lowered statement, and whether
control can reach its end: those it runs in order, through `seq`,
`block`, `scope` and labels, not those of an `ite`'s arms or a `loop`'s
or `switch`'s body (which control passes, unless every arm of an `ite`
transfers control away), and none after a `ret`, `exit` or `goto`. -/
def line : Lc.Stmt → List Instr × Bool
  | .instr i => ([i], true)
  | .seq a b =>
    let (ia, fa) := line a
    if fa then let (ib, fb) := line b; (ia ++ ib, fb) else (ia, false)
  | .block b | .scope _ b | .label _ b | .case _ _ _ b | .dflt _ b => line b
  | .ite _ a b => ([], (line a).2 || (line b).2)
  | .ret _ | .exit _ | .goto .. => ([], false)
  | _ => ([], true)

/-- `line`'s instructions. -/
def lineInstrs (s : Lc.Stmt) : List Instr := (line s).1

/- `line` stops at a control transfer: an initialisation after a `ret`
is not run. -/
#guard lineInstrs (.seq (.ret none) (.instr (.init (.slot 0) (.const (w := .b32) (s := true) 2) 4))) = []
#guard (lineInstrs (.seq (.instr (.init (.slot 0) (.const (w := .b32) (s := true) 2) 4)) (.ret none))).length == 1

/-- Two temporaries, of types `t` and `t'`, are the same (`ATemp`, which
`Cfg.Temps` keys on, type included). -/
def sameT {t t' : Sty} (x : Temp t) (y : Temp t') : Bool := decide ((⟨t, x⟩ : ATemp) = ⟨t', y⟩)

/-- Whether a lowered statement is the floating test of a loop on the
`double` in slot `sl`: its binary64 load into a temporary, then an `ite`
on the `ftruth` of that same temporary that leaves the loop (`exit 0`)
when it is false. -/
def fltTest (sl : Nat) : Lc.Stmt → Bool
  | .seq (.instr (@Instr.load t x (.slot s) 8)) (.ite (@Expr.ftruth f (.temp y)) .skip (.exit 0)) =>
      s == sl && t == .flt .f64 && sameT x y && f == .f64
  | _ => false

/-- Whether the instructions are exactly `n += c` on the `int` in slot
`sl` (`n++` for `c = 1`): its load, conversion, addition of `c`,
conversion back and store, each on the previous one's temporary, every
one of them of the signed 32-bit type of `int` (C17 6.5.2.4p2,
6.5.16.2p3, 6.3.1.8). -/
def intAdd (sl c : Nat) : List Instr → Bool
  | [@Instr.load t₁ a (.slot s) 4, @Instr.set (.int w₂ g₂) b (.conv (.temp a')),
      @Instr.set (.int w₃ g₃) e (.bin .add (.temp b') (.const k)), @Instr.set (.int w₄ g₄) d (.conv (.temp e')),
      @Instr.store t₅ (.slot s') (.temp d') 4] =>
      s == sl && s' == sl && sameT a a' && sameT b b' && sameT e e' && sameT d d' && k.toNat == c &&
        [t₁, .int w₂ g₂, .int w₃ g₃, .int w₄ g₄, t₅].all (· == .int .b32 true)
  | _ => false

/-- `n++`. -/
def intIncr (sl : Nat) : List Instr → Bool := intAdd sl 1

/-- Whether the instructions are exactly `d += k` on the `double` in slot
`sl`, with `k` the binary64 constant of bits `bits`: its load,
conversion to the computation type, `farith .add`, conversion back and
store, each on the previous one's temporary, all in binary64 (the
computation type of `double += double`, C17 6.5.16.2p3, 6.3.1.8). -/
def fltIncr (sl bits : Nat) : List Instr → Bool
  | [@Instr.load t₁ a (.slot s) 8, .fconv (f := f₁) (f' := f₂) b (.temp a'),
      .farith (f := f₃) c .add (.temp b') (.fconst k), .fconv (f := f₄) (f' := f₅) d (.temp c'),
      @Instr.store t₂ (.slot s') (.temp d') 8] =>
      s == sl && s' == sl && sameT a a' && sameT b b' && sameT c c' && sameT d d' && k.toNat == bits &&
        t₁ == .flt .f64 && t₂ == .flt .f64 && [f₁, f₂, f₃, f₄, f₅].all (· == .f64)
  | _ => false

/-- The instructions of the lowering at the flag of a source's first
function, straight-line from its body. -/
def fnLine (src : String) : Option (List Instr) := do
  let .ok p := parse src | none
  let .ok u := Lower.unit Target.x86_64_linux p true | none
  let fn ← u.funcs.head?
  pure (lineInstrs fn.body)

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

/-- A C frame, with the number of a block's objects. -/
def cTag : C.PathFrame → String
  | .seq _ => "seq" | .block xs => s!"block{xs.length}" | .loopWhile _ _ => "loopWhile"
  | .loopDo _ _ => "loopDo" | .loopFor .. => "loopFor" | .endSwitch => "endSwitch"

/-- A lowered frame, with the number of a scope's slots; a `loop` whose
body is its test then its body's `block` is the lowered `while`
(`PathRAt.loopWhile`), one whose body is its test, its body's `block`
then its step the lowered `for` (`PathRAt.loopForTest`; with no test,
`PathRAt.loopForNone`), and one whose body is its body's `block` then
its test the lowered `do` (`PathRAt.loopDo`). -/
def lcTag : Lc.PathFrame → String
  | .seq _ => "seq" | .block => "block"
  | .loop (.seq .skip (.seq (.block _) _)) => "loop(body;step)"
  | .loop (.seq _ (.seq (.block _) _)) => "loop(test;body;step)"
  | .loop (.seq _ (.block _)) => "loop(test;body)" | .loop (.seq (.block _) _) => "loop(body;test)"
  | .loop _ => "loop"
  | .scope ss => s!"scope{ss.length}"

/-- The test of a lowered loop frame: first in a `while`'s and a `for`'s
body, last in a `do`'s. -/
def loopTest : Lc.PathFrame → Option Lc.Stmt
  | .loop (.seq .skip (.seq (.block _) _)) => none
  | .loop (.seq t (.seq (.block _) _)) | .loop (.seq t (.block _)) | .loop (.seq (.block _) t) => some t
  | _ => none

def cTgt : Ast.Stmt → String
  | .case lo hi _ => s!"case {lo} {hi}" | .default _ => "default" | _ => "other"

def lcTgt : Lc.Stmt → String
  | .case _ lo hi _ => s!"case {lo} {hi}" | .dflt _ _ => "default" | _ => "other"

/-- The selected target of the first `switch` of a source's first
function on `v`, in C (`C.selectCase`) and in its lowering at the flag
(`Lc.selectCase`), each on its own: `none` where that side selects
nothing. -/
def selAll (src : String) (v : Int) :
    Option (Option (List C.PathFrame × Ast.Stmt) × Option (List Lc.PathFrame × Lc.Stmt)) := do
  let .ok p := parse src | none
  let fd ← p.functions[0]?
  let b ← fd.body
  let cb ← cSwitch b.body
  let .ok u := Lower.unit Target.x86_64_linux p true | none
  let fn ← u.funcs.head?
  let lb ← lcSwitch fn.body
  pure (C.selectCase v cb, Lc.selectCase v lb)

/-- `selAll`'s paths as tags and targets. -/
def sel (src : String) (v : Int) : Option (Option (List String × String) × Option (List String × String)) :=
  (selAll src v).map fun (c, l) =>
    (c.map fun (fs, t) => (fs.map cTag, cTgt t), l.map fun (fs, t) => (fs.map lcTag, lcTgt t))

/-- The lowered path's loop tests, and the straight-line instructions of
its `seq` frames and of its target. -/
def lcParts (src : String) (v : Int) : Option (List Lc.Stmt × List (List Instr) × List Instr) := do
  let (_, some (fs, t)) ← selAll src v | none
  pure (fs.filterMap loopTest, fs.filterMap (fun f => match f with | .seq s => some (lineInstrs s) | _ => none),
    lineInstrs t)

/-- A `case` inside a `while` whose condition is floating, reached from
the enclosing `switch` (C17 6.8.4.2p4-5: control jumps to the matched
`case` label, here into the loop's body, past its controlling
expression, 6.8.5p4 and footnote 157), lowered at the flag only. The
`case` falls through, adding `10` to `n`, then the loop's test runs. -/
def swSrc : String :=
  "int f(int x) { double d = 0; int n = 0; switch (x) { case 0: return 0; while (d) { case 1: n += 10; } } return n; }"

#guard lowersAt swSrc = some (true, false)

/- `switch (x)` on `1` jumps into the loop's body, past its floating test,
in C (a `loopWhile` frame) and in the lowering (into the `block` of the
lowered loop's body, after its test), to the same `case`; on `0`, to the
`case` before the loop. These are the paths `lowS_selectCase` relates
(`PathRAt.loopWhile` at `true`). The lowered loop's test, which the
continuation runs after the body, is the floating test of `d` (slot `1`),
and the target's code adds `10` to `n` (slot `2`). -/
#guard sel swSrc 1 = some (some (["block0", "seq", "loopWhile", "block0", "seq"], "case 1 1"),
  some (["scope0", "loop(test;body)", "block", "scope0"], "case 1 1"))
#guard sel swSrc 0 = some (some (["block0", "seq"], "case 0 0"), some (["scope0", "seq"], "case 0 0"))
#guard (lcParts swSrc 1).map (fun (ts, _, _) => ts.map (fltTest 1)) = some [true]

#guard (lcParts swSrc 1).map (fun (_, _, t) => intAdd 2 10 t) = some true

/-- **A block object on the path**: C's path enters the loop body's
block with its object `t`, and the lowering's the `scope` of its slot
(the allocation `enterR` relates, `PathRAt.block`; C17 6.2.4p6, 6.8p3: a
jump past the declaration leaves `t` indeterminate, which the body does
not read). -/
def blkSrc : String :=
  "int f(int x) { double d = 0; int n = 0; switch (x) { while (d) { int t; case 1: n += 10; } } return n; }"

#guard lowersAt blkSrc = some (true, false)
#guard sel blkSrc 1 = some (some (["block0", "seq", "loopWhile", "block1", "seq"], "case 1 1"),
  some (["scope0", "loop(test;body)", "block", "scope1"], "case 1 1"))

/-- The objects of the C path's blocks, by their slots in the function's
context (`funcCtx`), and the slots of the lowered path's scopes. -/
def blockSlots (src : String) (v : Int) : Option (List (List String) × List (List (Option Nat)) × List (List Nat)) := do
  let .ok p := parse src | none
  let fd ← p.functions[0]?
  let b ← fd.body
  let (some (cf, _), some (lf, _)) ← selAll src v | none
  let X := funcCtx Target.x86_64_linux p b
  let xs := cf.filterMap fun f => match f with | .block xs => some xs | _ => none
  pure (xs, xs.map (·.map X.E.slotOf), lf.filterMap fun f => match f with | .scope ss => some ss | _ => none)

/- The block's object is `t`, at slot `3` (after `x`, `d`, `n`), and the
lowered scope's slot is that slot. -/
#guard blockSlots blkSrc 1 = some ([[], ["t"]], [[], [some 3]], [[], [3]])

/- A jump past an initialised declaration (`int t = 5;`) is refused at the
flag (`slice.jump-init`), so no path skips an initialiser. -/
#guard rejectsAt "int f(int x) { double d = 0; int n = 0; switch (x) { while (d) { int t = 5; case 1: n += 10; } } return n; }" =
  some #["slice.jump-init"]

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
body, the `seq` frame runs the step, exactly `n++`, then the loop starts
with its test, the floating test of `d`, which is false and leaves it
(C17 6.8.5.3p1). -/
#guard sel forSrc 1 = some (some (["block0", "seq", "loopFor", "block0", "seq"], "case 1 1"),
  some (["scope0", "loop(test;body;step)", "seq", "block", "scope0"], "case 1 1"))
#guard (lcParts forSrc 1).map (fun (ts, ss, t) => (ts.map (fltTest 1), ss.map (intIncr 2), intAdd 2 10 t)) =
  some ([true], [true], true)

/-- A `case` inside a `do` whose floating test is false, with an
observable body (`n += 10`). -/
def doSrc : String :=
  "int f(int x) { double d = 0; int n = 0; switch (x) { do { case 1: n += 10; } while (d); } return n; }"

#guard lowersAt doSrc = some (true, false)

/- `switch (x)` on `1` jumps into the `do`'s body, in C (a `loopDo` frame)
and in the lowering (`PathRAt.loopDo`: the `loop` of the body's `block`
and the test, then a `seq` of the test, then the body's `block`). After
the body the continuation runs the `seq` frame's copy of the floating
test of `d` (C17 6.8.5.2p1: the test follows each execution of the
body); with `d == 0` it leaves the loop, rather than running the body
again. The copy inside the loop runs only after a later execution of the
body, when that first test is true. -/
#guard sel doSrc 1 = some (some (["block0", "seq", "loopDo", "block0", "seq"], "case 1 1"),
  some (["scope0", "loop(body;test)", "seq", "block", "scope0"], "case 1 1"))
#guard (selAll doSrc 1).map (fun (_, l) => l.map fun (fs, _) =>
  fs.filterMap (fun f => match f with | .seq s => some (fltTest 1 s) | _ => none) ++ (fs.filterMap loopTest).map (fltTest 1)) =
  some (some [true, true])
#guard (lcParts doSrc 1).map (fun (_, _, t) => intAdd 2 10 t) = some true

/-- A `case` inside a `for` with no controlling expression and a floating
step (`d += 1.0`, a `LowStepAt true`), whose body ends the loop. -/
def forNoneSrc : String :=
  "int f(int x) { double d = 0; switch (x) { for (;; d += 1.0) { case 1: if (d > 1.5) return 1; } } return 0; }"

#guard lowersAt forNoneSrc = some (true, false)

/- `switch (x)` on `1` jumps into the body (C: `loopFor`; lowered:
`PathRAt.loopForNone`, the `loop` of no test, the body's `block` and the
step, then a `seq` of the step). When the body falls through (or on a
`continue`), the continuation runs the floating step, exactly
`d += 1.0` (`0x3FF0000000000000`), then starts the body again: with no
controlling expression, the step follows each such execution of the body
(C17 6.8.5.3p1-2, 6.8.6.2); a `return` from the body runs neither
(6.8.6.4). -/
#guard sel forNoneSrc 1 = some (some (["block0", "seq", "loopFor", "block0", "seq"], "case 1 1"),
  some (["scope0", "loop(body;step)", "seq", "block", "scope0"], "case 1 1"))
#guard (lcParts forNoneSrc 1).map (fun (ts, ss, _) => (ts.length, ss.map (fltIncr 1 0x3FF0000000000000))) =
  some (0, [true])

/-- Whether a lowered statement holds an `ite` one of whose arms returns
`1` (the body's `if (d > 1.5) return 1;`, which ends the loop). -/
def condRet1 : Lc.Stmt → Bool
  | .ite _ a b => retConst a || retConst b || condRet1 a || condRet1 b
  | .seq a b => condRet1 a || condRet1 b
  | .block b | .scope _ b | .label _ b | .case _ _ _ b | .dflt _ b => condRet1 b
  | _ => false
where
  retConst : Lc.Stmt → Bool
    | .ret (some ⟨.int .b32 true, .const k⟩) => k.toNat == 1
    | .seq _ b | .block b | .scope _ b => retConst b
    | _ => false

#guard (selAll forNoneSrc 1).map (fun (_, l) => l.map fun (_, t) => condRet1 t) = some (some true)

/-- **Cases in both arms of a floating `if`** (`lowS_seek`'s `ite` case at
the flag, past the floating condition's jump-free code, `condS_jf`): the
`switch` jumps straight into the selected arm, the condition not
evaluated (C17 6.8.4.1p2, 6.8.4.2p5). -/
def ifSwSrc : String :=
  "int f(int x) { double d = 0; int n = 0; switch (x) { if (d) { case 1: n += 10; } else { case 2: n += 20; } } return n; }"

#guard lowersAt ifSwSrc = some (true, false)
#guard sel ifSwSrc 1 = some (some (["block0", "seq", "block0", "seq"], "case 1 1"), some (["scope0", "scope0"], "case 1 1"))
#guard sel ifSwSrc 2 = some (some (["block0", "seq", "block0", "seq"], "case 2 2"), some (["scope0", "scope0"], "case 2 2"))
#guard (lcParts ifSwSrc 1).map (fun (_, _, t) => intAdd 2 10 t) = some true
#guard (lcParts ifSwSrc 2).map (fun (_, _, t) => intAdd 2 20 t) = some true

/-! ### A `switch` on a floating-derived selector -/

/-- The controlling expression is an integer computed from floating work,
`(int)(d + 1.0)` (C17 6.8.4.2p1: the controlling expression has integer
type), which `done_switch` catches up on at the flag. -/
def fselSrc : String :=
  "int f(int x) { double d = 0.5; switch ((int)(d + 1.0)) { case 1: return 1; default: return 0; } }"

#guard lowersAt fselSrc = some (true, false)

/-- The temporary of the selector computed by the instructions, if they
compute it: the binary64 load of the `double` in slot `sl`, `farith .add`
of the constant of bits `bits` on it, and the `ftoi` of the sum into a
signed 32-bit temporary, each on the previous one's temporary. -/
def fltSel (sl bits : Nat) : List Instr → Option ATemp
  | @Instr.load t a (.slot s) 8 :: .farith (f := f) c .add (.temp a') (.fconst k) ::
      @Instr.set (.int w g) e (.ftoi (.temp c')) :: rest =>
      if s == sl && t == .flt .f64 && f == .f64 && sameT a a' && sameT c c' && k.toNat == bits && w == .b32 && g
      then some ⟨.int w g, e⟩ else fltSel sl bits rest
  | _ :: rest => fltSel sl bits rest
  | [] => none

/-- The temporary the first `switch` of a lowered statement reads, if it
reads one. -/
def switchOn : Lc.Stmt → Option ATemp
  | @Lc.Stmt.switch w s (.temp x) _ => some ⟨.int w s, x⟩
  | .seq a b | .ite _ a b => (switchOn a).orElse fun _ => switchOn b
  | .block b | .loop b | .scope _ b | .label _ b | .case _ _ _ b | .dflt _ b => switchOn b
  | _ => none

/-- The selector's temporary, and the one the lowered `switch` reads. -/
def selRead (src : String) : Option (Option ATemp × Option ATemp) := do
  let .ok p := parse src | none
  let .ok u := Lower.unit Target.x86_64_linux p true | none
  let fn ← u.funcs.head?
  pure (fltSel 1 0x3FF0000000000000 (lineInstrs fn.body), switchOn fn.body)

/- The `switch` reads the `ftoi` of the sum, a signed 32-bit temporary
(C17 6.3.1.4p1, 6.8.4.2p5: selection on the converted value). -/
#guard (selRead fselSrc).map (fun (a, b) => a.isSome && a == b) = some true
#guard sel fselSrc 1 = some (some (["block0", "seq"], "case 1 1"), some (["scope0", "seq"], "case 1 1"))

/-! ### A floating member at a nonzero offset -/

/-- Whether the straight-line instructions compute the address of slot
`0` at byte `off` into a temporary, then initialise through it the
floating bits `b` of the format `fm` at alignment `al` (`StRAt.zero`'s
`OffR.pos` and `init`), with no store or initialisation after it. -/
def fltInitAt (fm : C.FFmt) (off b al : Nat) : List Instr → Bool
  | .ptrAdd x (.slot 0) (.const k) 1 none :: (@Instr.init t (.temp y) v al') :: rest =>
      (k.toNat == off && sameT x y && al' == al &&
        (match t, v with | .flt f, .fconst v => f == fm && v.toNat == b | _, _ => false) &&
        rest.all fun i => match i with | .store .. | .init .. => false | _ => true) ||
      fltInitAt fm off b al rest
  | _ :: rest => fltInitAt fm off b al rest
  | [] => false

/-- The number of floating `init`s among the instructions: of a value of
floating type, whatever its form. -/
def fltInits (is : List Instr) : Nat :=
  (is.filter fun i => match i with | @Instr.init (.flt _) _ _ _ => true | _ => false).length

/-- The writes among the instructions (`init`, `store`), each with what
it writes through (a slot, or a temporary from `ptrAdd` on a slot at a
constant offset), its type, its value's bits if a constant, and its
alignment. -/
def writes (is : List Instr) : List String :=
  let tyS : Sty → String
    | .int .b32 true => "int" | .flt .f64 => "f64" | .flt .f32 => "f32" | _ => "other"
  let base (offs : List (Nat × Nat × Nat)) : Expr .ptr → String
    | .slot s => s!"slot {s}"
    | .temp x => match offs.find? (·.1 == x.idx) with
      | some (_, s, o) => s!"slot {s}+{o}" | none => "?"
    | _ => "?"
  let val {t : Sty} : Expr t → String
    | .const k => s!"{k.toNat}" | .fconst k => s!"{k.toNat}" | _ => "?"
  let rec go (offs : List (Nat × Nat × Nat)) : List Instr → List String
    | [] => []
    | .ptrAdd x (.slot s) (.const k) 1 _ :: rest => go ((x.idx, s, k.toNat) :: offs) rest
    | @Instr.init t p v al :: rest => s!"init {base offs p} {tyS t} {val v} {al}" :: go offs rest
    | @Instr.store t p v al :: rest => s!"store {base offs p} {tyS t} {val v} {al}" :: go offs rest
    | _ :: rest => go offs rest
  go [] is

/-- A `double` member after an `int` one, initialised to `1.5`, and the
same with a `float` member. -/
def memSrc : String := "struct s { int y; double x; }; int f(void) { struct s v = { 2, 1.5 }; return v.y; }"
def memFSrc : String := "struct s { int y; float x; }; int f(void) { struct s v = { 2, 1.5f }; return v.y; }"

#guard lowersAt memSrc = some (true, false)
#guard lowersAt memFSrc = some (true, false)

/- The initialiser runs, straight-line (no arm of an `ite`, no loop body),
the `int` member's `init` of `2` at the object's start, then the address
of byte `8` and the binary64 `init` of `1.5` (`0x3FF8000000000000`)
through it at alignment `8`, with no store or initialisation after it
(C17 6.7.9p17, p19: each member initialised once, in order). It is the
object's only floating `init`, so none stores into `v.y`'s bytes. For the
`float` member: byte `4`, the binary32 bits of `1.5f`
(`0x3FC00000`), alignment `4`. -/
#guard (fnLine memSrc).map (fun is => (fltInitAt .f64 8 0x3FF8000000000000 8 is, fltInits is)) = some (true, 1)
#guard (fnLine memSrc).map (fltInitAt .f64 0 0x3FF8000000000000 8) = some false
#guard (fnLine memFSrc).map (fun is => (fltInitAt .f32 4 0x3FC00000 4 is, fltInits is)) = some (true, 1)

/- The whole straight-line write sequence of each initialiser: the `int`
member's `init` of `2` at the object's start, then the floating member's
at its offset, and nothing else (C17 6.7.9p17, p19: in declaration
order). -/
#guard (fnLine memSrc).map writes = some ["init slot 0 int 2 4", s!"init slot 0+8 f64 {0x3FF8000000000000} 8"]
#guard (fnLine memFSrc).map writes = some ["init slot 0 int 2 4", s!"init slot 0+4 f32 {0x3FC00000} 4"]

end VerifiedCC.Proof.Lower.ExprStepAtTests
