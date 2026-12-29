/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.ExprMidEnterAll
import VerifiedCC.Proof.Lower.StepAtTests

/-!
# Tests of the expression step at the flag

Regressions for floats PR 3b-2h4, the expression step with the floats
slice (`fl = true`):

- the parts of the expression step (`stepPartsAt`) and its seams
  (`midStep_holds`, `midEnter_holds`) hold at `true`, so no part or seam
  is a hypothesis of the expression-step theorem at `true`
  (`exprMatch_step_all`): only its premises, the setting, the match, the
  invariant, and a target step (`Lc.Step`) from a statement `S` with
  `NotCall S` (no call instruction's step, `callUB` included);
- a floating condition is related at `true` only (`CondRAt.flt`), and its
  truth value is ready from the value's (`ready_ftruth`), the case
  `done_cond` adds: in binary64 and binary32, both zeros false, NaNs
  (quiet and signalling), infinities and the smallest subnormal true,
  the lowered `ftruth` exactly `0` or `1`; an indeterminate value has
  none in C, and its lowered `ftruth` no value, so both sides go wrong
  (`reach_condUBD`, `C.Step.condUB`, `Lc.Step.iteUB`);
- a floating subobject is one an initialiser's step matches at `true`
  only (`initTy`; unqualified `float` and `double`, not `const` or
  `volatile` ones), with its format's chunk as its access
  (`accessOf_initTy`; concretely binary64 at `8`, binary32 at `4`);
- sources with a floating condition and a floating initialiser lower at
  the flag, and the intake refuses them without it (`slice.type`); their
  whole lowered bodies are checked, and the lowered `if` on a floating
  temporary takes the `else` arm on `-0.0` and the `then` arm on a
  quiet NaN (`Lc.Step.ite`);
- a `switch` jumps into a `while`, a `for` and a `do` with a floating
  condition, and into a `for` with a floating step, along related paths
  in C and in the lowering at the flag (`lowS_selectCase`), with a block
  object's `scope` (the same object's slot) on the way, and into either
  arm of a floating `if` whose condition (`++d`) is not evaluated on the
  way; every frame of both paths is checked with its payload (C's
  conditions, steps, bodies and remaining statements, and its loops
  against the source's own, whole; the lowered loops, `seq`
  continuations and scopes), and, for the fixtures with a `bodyP`
  guard, the lowered bodies whole;
  a jump past the initialised declaration of an automatic object whose
  scope includes the target is refused (`slice.jump-init`), and one
  whose scope ends before it accepted;
- a `switch` on `(int)(d + 1.0)` reads the `ftoi` of the floating sum,
  defined just before it, whose dispatch `done_switch` takes once that
  lowered code has run (at the flag); each
  side's selector, computed on its own from every sum it permits (in C
  `C.FltArith` and `C.fltToInt`, in the lowering `InstrStep.farith` and
  `ftoi`), is `1` for `d = 0.5`, which selects `case 1`, and `2` for
  `d = 1.5`, which selects `default`;
- a `double` member at offset `8`, and a `float` member at offset `4`,
  are initialised by a `ptrAdd` to the offset and a floating `init` of
  the value's bits in its format, after the object's zero-fill and the
  `int` member's `init`, with no other write (the whole lowered body);
  and a `float` member initialised from `a + 1.5f` is written from the
  `farith`'s temporary and read back at its offset by the `return`.

The tests check these cases at the level of values, single lowered
steps, whole lowered statements and paths. A closed end-to-end instance at `true` (a closed
`SettingAt true` and a matched state with `InvAt true` on which the
expression step runs) is the assembly PR's open item (`FLOATS.md`).

Owner: lane A (`Lower.correct`).
-/

namespace VerifiedCC.Proof.Lower.ExprStepAtTests

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.IR VerifiedCC.Compile VerifiedCC.Compile.Lower VerifiedCC.Proof.Lower
open VerifiedCC VerifiedCC.IR.Lc.LowerTests VerifiedCC.Proof.Lower.StepAtTests
variable {bf : Bool}

/-! ### The parts and the seams at the flag -/

example : StepPartsAt true bf := stepPartsAt true
example : MidStepAt true bf := midStep_holds true
example : MidEnterAt true bf := midEnter_holds true

/-- **The expression-step theorem at the flag**, with every part and
seam proved at `true`. -/
example {vo : Bool} {ps : List Program} [Profiles ps] {us : List Lc.Unit} (hS : SettingAt ⟨true, vo, false, false, false⟩ ps us bf) {E : C.EnvSpec} {log : List C.Event}
    {i S K a' stk' m' e c k a stk m l t'}
    (hms : MSAt (exprMatchAt true us) ps us true i (.stmt S K a' stk' m') (.expr e c k a stk m))
    (hinv : InvAt ⟨true, vo, false, false, false⟩ ps (.expr e c k a stk m) bf)
    (hbs : bf = true → BfVolAt (srcL ps) (.expr e c k a stk m) ∧ BfIndetAt (srcL ps) (.expr e c k a stk m)) (hnc : NotCall S) (hlr : LcRes (.stmt S K a' stk' m'))
    (hst : Lc.Step us E log (.stmt S K a' stk' m') l t') :
    ReachAt true (exprMatchAt true us) ps us E i (.expr e c k a stk m, log) l t' ∨
      HandoffAt true (exprMatchAt true us) ps us E i (.expr e c k a stk m, log) (.stmt S K a' stk' m') :=
  exprMatch_step_all hS hms hinv hbs hnc hlr hst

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

/-- **And on the smallest positive binary64 subnormal**
(`0x0000000000000001`), which is not zero: true, and the lowered
`ftruth` is exactly `1`. -/
example {G : Cfg.Ctx} {ρ : Cfg.Temps} {m : C.Mem} :
    C.truth m (.f64 0x0000000000000001) = some true ∧
      (Expr.ftruth (.fconst (f := .f64) 0x0000000000000001)).eval G ρ = some (.int 1) ∧
      Ready G ρ m (.f64 0x0000000000000001) ⟨.b32, true, .ftruth (.fconst (f := .f64) 0x0000000000000001)⟩ := by
  have h : C.truth m (.f64 0x0000000000000001) = some true := by unfold C.truth; dsimp only; decide +kernel
  exact ⟨h, by simp only [Expr.eval]; decide +kernel, ready_ftruth ⟨rfl, by simp [TyOK]⟩ h⟩

/-- **In binary32 too**: `-0.0f` is false, the smallest positive
subnormal (`0x00000001`) and a quiet NaN true, in C and in the lowered
`ftruth` (exactly `0`, `1` and `1`). -/
example {G : Cfg.Ctx} {ρ : Cfg.Temps} {m : C.Mem} :
    C.truth m (.f32 0x80000000) = some false ∧ C.truth m (.f32 0x00000001) = some true ∧
      C.truth m (.f32 0x7FC00000) = some true ∧
      (Expr.ftruth (.fconst (f := .f32) 0x80000000)).eval G ρ = some (.int 0) ∧
      (Expr.ftruth (.fconst (f := .f32) 0x00000001)).eval G ρ = some (.int 1) ∧
      (Expr.ftruth (.fconst (f := .f32) 0x7FC00000)).eval G ρ = some (.int 1) ∧
      Ready G ρ m (.f32 0x80000000) ⟨.b32, true, .ftruth (.fconst (f := .f32) 0x80000000)⟩ ∧
      Ready G ρ m (.f32 0x00000001) ⟨.b32, true, .ftruth (.fconst (f := .f32) 0x00000001)⟩ ∧
      Ready G ρ m (.f32 0x7FC00000) ⟨.b32, true, .ftruth (.fconst (f := .f32) 0x7FC00000)⟩ := by
  have h₁ : C.truth m (.f32 0x80000000) = some false := by unfold C.truth; dsimp only; decide +kernel
  have h₂ : C.truth m (.f32 0x00000001) = some true := by unfold C.truth; dsimp only; decide +kernel
  have h₃ : C.truth m (.f32 0x7FC00000) = some true := by unfold C.truth; dsimp only; decide +kernel
  exact ⟨h₁, h₂, h₃, by simp only [Expr.eval]; decide +kernel, by simp only [Expr.eval]; decide +kernel,
    by simp only [Expr.eval]; decide +kernel, ready_ftruth ⟨rfl, by simp [TyOK]⟩ h₁,
    ready_ftruth ⟨rfl, by simp [TyOK]⟩ h₂, ready_ftruth ⟨rfl, by simp [TyOK]⟩ h₃⟩

/-- **Every class of floating value, in both formats**: both zeros are
false; a signalling NaN, a quiet NaN, both infinities, normal values of
both signs (`1.0`, `-1.0`) and the smallest positive subnormal are
true (C17 6.8.4.1p2, 6.8.5p4: comparison with
`0`; for the NaNs, Annex F.9.3 and the dialect, `docs/PROFILE.md`), in
C (`C.truth`) and in the lowered `ftruth`, which is exactly `0` or
`1`. -/
example {G : Cfg.Ctx} {ρ : Cfg.Temps} {m : C.Mem} :
    [(0x0000000000000000, false), (0x8000000000000000, false), (0x7FF4000000000000, true),
      (0x7FF8000000000000, true), (0x7FF0000000000000, true), (0xFFF0000000000000, true),
      (0x0000000000000001, true), (0x3FF0000000000000, true), (0xBFF0000000000000, true)].all
      (fun (p : BitVec 64 × Bool) =>
        C.truth m (.f64 p.1) == some p.2 &&
          (Expr.ftruth (.fconst (f := .f64) p.1)).eval G ρ == some (.int (if p.2 then 1 else 0))) ∧
    [(0x00000000, false), (0x80000000, false), (0x7FA00000, true), (0x7FC00000, true),
      (0x7F800000, true), (0xFF800000, true), (0x00000001, true), (0x3F800000, true), (0xBF800000, true)].all
      (fun (p : BitVec 32 × Bool) =>
        C.truth m (.f32 p.1) == some p.2 &&
          (Expr.ftruth (.fconst (f := .f32) p.1)).eval G ρ == some (.int (if p.2 then 1 else 0))) := by
  simp only [C.truth, Expr.eval]; decide +kernel

/-- **And on an indeterminate value**, `.undef` or a `.mixed` one (a
read containing an indeterminate byte, as a wider load over one,
`docs/C-SEMANTICS.md`): it has no truth value in C, so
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

/-- **Both sides go wrong on it**: C's `if` on an `.undef` or `.mixed`
value, or on the missing result `.void` of a floating call that reached
its function's `}` (C17 6.9.1p12), steps to `.wrong` (`C.Step.condUB`),
and so does the lowered `if` on the `ftruth` of a temporary holding one
(`Lc.Step.iteUB`). -/
example {L : C.Linked} {E : C.EnvSpec} {log : List C.Event} {fp t e k a stk m} (bs : List C.AByte) :
    C.Step L E log (.expr (.val .undef fp) (.ite t e) k a stk m) none .wrong ∧
      C.Step L E log (.expr (.val (.mixed bs) fp) (.ite t e) k a stk m) none .wrong ∧
      C.Step L E log (.expr (.val .void fp) (.ite t e) k a stk m) none .wrong :=
  ⟨.condUB (.inl ⟨_, _, rfl⟩) rfl, .condUB (.inl ⟨_, _, rfl⟩) rfl, .condUB (.inl ⟨_, _, rfl⟩) rfl⟩

example {us : List Lc.Unit} {E : C.EnvSpec} {log : List C.Event} {A B : Lc.Stmt} {k stk m} (a : Lc.Act)
    (bs : List C.AByte) (ha : a.temps = Cfg.Temps.init ∨ a.temps = Cfg.Temps.init.set ⟨.flt .f64, ⟨0⟩⟩ (.mixed bs) ∨
      a.temps = Cfg.Temps.init.set ⟨.flt .f64, ⟨0⟩⟩ .void) :
    Lc.Step us E log (.stmt (.ite (.ftruth (.temp (⟨0⟩ : Temp (.flt .f64)))) A B) k a stk m) none .wrong :=
  .iteUB fun v h => by
    rcases ha with ha | ha | ha <;> rw [ha] at h <;> simp [Expr.eval, Cfg.Temps.set, Cfg.Temps.init, VerifiedCC.IR.isFltOf] at h

/-! ### A floating initialiser -/

/-- **A `double` subobject is matched by an initialiser's step at the
flag only**, and a `float` one too, `const` or not (since #870); a
`volatile` `double` or `float` is not, nor a `double` of an explicit
alignment (`flt?` takes floating types with the slice's qualifiers,
`sliceQuals`, of default alignment), and without the flag neither a
`double` nor a `float` is, `const` or not. -/
example : initTy #[] true dblTy = true ∧ initTy #[] false dblTy = false ∧
    initTy #[] true (.mk (.float .float) {} none) = true ∧
    initTy #[] true (.mk (.float .double) { const := true } none) = true ∧
    initTy #[] true (.mk (.float .double) { volatile := true } none) = false ∧
    initTy #[] false (.mk (.float .float) {} none) = false ∧
    initTy #[] true (.mk (.float .float) { const := true } none) = true ∧
    initTy #[] true (.mk (.float .float) { volatile := true } none) = false ∧
    initTy #[] true (.mk (.float .double) { align := 16 } none) = false ∧
    initTy #[] false (.mk (.float .double) { const := true } none) = false ∧
    initTy #[] false (.mk (.float .float) { const := true } none) = false := by decide

/-- The concrete accesses: a `double`'s is the binary64 chunk at
alignment `8`, a `float`'s the binary32 chunk at alignment `4`, the
chunks of their lowered types (`Cfg.chunkOf`). -/
example : C.accessOf Target.x86_64_linux #[] dblTy = some (.flt .f64, 8) ∧
    C.accessOf Target.x86_64_linux #[] (.mk (.float .float) {} none) = some (.flt .f32, 4) ∧
    Cfg.chunkOf (.flt .f64) = .flt .f64 ∧ Cfg.chunkOf (.flt .f32) = .flt .f32 ∧
    styOf? #[] Target.x86_64_linux dblTy.ty true = some (.flt .f64) ∧
    styOf? #[] Target.x86_64_linux (.float .float) true = some (.flt .f32) := by decide

/-- Its access is its format's chunk. -/
example {t : Sty} {al : Nat} (ht : styOf? #[] Target.x86_64_linux dblTy.ty true = some t)
    (ha : C.alignOf Target.x86_64_linux #[] dblTy.ty = some al) :
    ∃ c, C.accessOf Target.x86_64_linux #[] dblTy = some (c, al) ∧ ChunkR c t :=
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

/-! ### Lowered code

The tests below compare whole printed statements: a lowered function's
body (for the fixtures with a `bodyP` guard; `blkSrc` and `nestSrc` have
path guards only), and the paths of a `switch`'s jumps in C and in the
lowering with every frame's payload. -/


/-- A number in hexadecimal. -/
def hex (n : Nat) : String := "0x" ++ String.ofList (Nat.toDigits 16 n)

/-- The last component of a constructor's name. -/
def ctor (s : String) : String := (s.splitOn ".").getLast!

/-- An IR type: `i32` for `int`, `u8` for `unsigned char`, `f64`, `ptr`. -/
def tyS : Sty → String
  | .int w s => s!"{if s then "i" else "u"}{w.n}"
  | .ptr => "ptr"
  | .flt .f32 => "f32"
  | .flt .f64 => "f64"

/-- An IR expression, every constructor, each temporary with its type
(`t3:f64`) and each constant with its type and bit pattern (hexadecimal
for a floating one). -/
def ppE : {t : Sty} → Expr t → String
  | t, .temp x => s!"t{x.idx}:{tyS t}"
  | _, .const (w := w) (s := s) v => s!"{v.toNat}:{tyS (.int w s)}"
  | _, .bin op a b => s!"{ctor (reprStr op)}({ppE a}, {ppE b})"
  | _, .shift op a n => s!"{ctor (reprStr op)}({ppE a}, {ppE n})"
  | _, .un op a => s!"{ctor (reprStr op)}({ppE a})"
  | _, .cmp op a b => s!"cmp {ctor (reprStr op)}({ppE a}, {ppE b})"
  | _, .lnot a => s!"lnot({ppE a})"
  | _, .conv (w' := w') (s' := s') a => s!"conv<{tyS (.int w' s')}>({ppE a})"
  | _, .sym g => s!"sym {g.name}{if g.internal then "(internal)" else ""}"
  | _, .slot s => s!"slot {s}"
  | _, .null => "null"
  | _, .fconst (f := f) b => s!"{hex b.toNat}:{tyS (.flt f)}"
  | _, .fneg a => s!"fneg({ppE a})"
  | _, .fcmp op a b => s!"fcmp {ctor (reprStr op)}({ppE a}, {ppE b})"
  | _, .ftruth a => s!"ftruth({ppE a})"
  | _, .itof (f := f) a => s!"itof<{tyS (.flt f)}>({ppE a})"
  | _, .ftoi (w := w) (s := s) a => s!"ftoi<{tyS (.int w s)}>({ppE a})"

/-- An expression of some type. -/
def ppA : AExpr → String
  | ⟨_, e⟩ => ppE e

/-- An instruction, every constructor and every field but a call's: of
a call, its result temporary, the callee's name and the arguments, not
the callee's linkage or the signature (the fixtures make no call). -/
def ppI : Instr → String
  | .set (t := t) x e => s!"t{x.idx}:{tyS t} := {ppE e}"
  | .load (t := t) x p al ch =>
    s!"t{x.idx}:{tyS t} := load{match ch with | .char => " char" | .fnPtr => " fnptr" | .entry => " entry" | .plain => ""} {ppE p} @{al}"
  | .store (t := t) p v al => s!"store<{tyS t}> {ppE p} {ppE v} @{al}"
  | .init (t := t) p v al => s!"init<{tyS t}> {ppE p} {ppE v} @{al}"
  | .ptrAdd x p k sc wh => s!"t{x.idx}:ptr := ptrAdd {ppE p} {ppE k} *{sc} whole {wh}"
  | .ptrCmp x op p q => s!"t{x.idx}:i32 := ptrCmp {ctor (reprStr op)}({ppE p}, {ppE q})"
  | .ptrDiff x p q sc => s!"t{x.idx}:i64 := ptrDiff({ppE p}, {ppE q}) /{sc}"
  | .ptrToInt (w := w) (s := s) x p => s!"t{x.idx}:{tyS (.int w s)} := ptrToInt({ppE p})"
  | .intToPtr x e => s!"t{x.idx}:ptr := intToPtr({ppE e})"
  | .ptrTruth x p => s!"t{x.idx}:i32 := ptrTruth({ppE p})"
  | .copy d s n pad => s!"copy {ppE d} {ppE s} {n}{if pad.isEmpty then "" else s!" pad {pad}"}"
  | .call dst f _ args =>
    let d := match dst with | some ⟨t, x⟩ => s!"t{x.idx}:{tyS t} := " | none => ""
    let c := match f with | .direct g => g.name | .indirect p => ppE p
    s!"{d}call {c}({", ".intercalate (args.map ppA)})"
  | .farith (f := f) x op a b => s!"t{x.idx}:{tyS (.flt f)} := farith {ctor (reprStr op)}({ppE a}, {ppE b})"
  | .fconv (f' := f') x a => s!"t{x.idx}:{tyS (.flt f')} := fconv({ppE a})"
  | .vload (t := t) x p al ch =>
    s!"t{x.idx}:{tyS t} := vload{match ch with | .char => " char" | .fnPtr => " fnptr" | .entry => " entry" | .plain => ""} {ppE p} @{al}"
  | .vstore (t := t) p v al => s!"vstore<{tyS t}> {ppE p} {ppE v} @{al}"
  | .ptrAddDyn x p k sub st => s!"t{x.idx}:ptr := ptrAddDyn {ppE p} {ppE k} sub {sub} *{ppE st}"
  | .ptrDiffDyn x p q st => s!"t{x.idx}:i64 := ptrDiffDyn({ppE p}, {ppE q}) /{ppE st}"
  | .aload (t := t) x p al o ch =>
    s!"t{x.idx}:{tyS t} := aload{match ch with | .char => " char" | .fnPtr => " fnptr" | .entry => " entry" | .plain => ""} {ctor (reprStr o)} {ppE p} @{al}"
  | .astore (t := t) p v al o => s!"astore<{tyS t}> {ctor (reprStr o)} {ppE p} {ppE v} @{al}"
  | .armw (t := t) op x p v al o ch =>
    s!"t{x.idx}:{tyS t} := armw{match ch with | .char => " char" | .fnPtr => " fnptr" | .entry => " entry" | .plain => ""} {ctor (reprStr op)} {ctor (reprStr o)} {ppE p} {ppE v} @{al}"
  | .afence o => s!"afence {ctor (reprStr o)}"
  | .asfence o => s!"asfence {ctor (reprStr o)}"
  | .vaStart p => s!"vaStart {ppE p}"
  | .vaEnd p => s!"vaEnd {ppE p}"
  | .vaCopy d q => s!"vaCopy {ppE d} {ppE q}"
  | .vaArg (t := t) x p fn => s!"t{x.idx}:{tyS t} := vaArg {ppE p} fn {fn}"
  | .bfload (w := w) (s := s) x p bf sz => s!"t{x.idx}:{tyS (.int w s)} := bfload {ppE p} {reprStr bf} {sz}"
  | .bfstore p v bf sz ini => s!"bfstore {ppE p} {ppE v} {reprStr bf} {sz} init {ini}"

/-- A braced statement. -/
def br (s : String) : String := "{" ++ s ++ "}"

/-- A lowered statement, every constructor, with every field of the
fixtures' statements (calls are printed as `ppI` says; the fixtures
make none). A `seq` prints as its two parts joined by `;`, so the
comparisons check the order of the statements and every transfer of
control, but not how nested `seq`s associate (which does not change
what runs). -/
def ppS : Lc.Stmt → String
  | .skip => "skip"
  | .instr i => ppI i
  | .seq a b => s!"{ppS a}; {ppS b}"
  | .ite c a b => s!"if {ppE c} {br (ppS a)} else {br (ppS b)}"
  | .block b => s!"block {br (ppS b)}"
  | .loop b => s!"loop {br (ppS b)}"
  | .exit n => s!"exit {n}"
  | .scope ss b => s!"scope {ss} {br (ppS b)}"
  | .ret none => "ret"
  | .ret (some v) => s!"ret {ppA v}"
  | .label l b => s!"label {l} {br (ppS b)}"
  | .case l lo hi b => s!"case {l} [{lo}, {hi}] {br (ppS b)}"
  | .dflt l b => s!"default {l} {br (ppS b)}"
  | .goto l path => s!"goto {l} {path}"
  | .switch e b => s!"switch {ppE e} {br (ppS b)}"
  | .trap => "trap"
  | .dynAlloc sl n dims => s!"dynAlloc {sl} {ppE n} [{", ".intercalate (dims.map ppE)}]"
  | .dynFree ss => s!"dynFree {ss}"
  | .dynExit ss j => s!"dynExit {ss} {br (ppS j)}"
  | .alloca x n => s!"t{x.idx}:ptr := alloca {ppE n}"
  | .callMem x .. => s!"t{x.idx}:ptr := callMem"
  | .endFull => "endFull"

-- The printer keeps the dimensions, in order.
#guard ppS (.dynAlloc 1 (.const 24) [.const 2, .const 3]) == "dynAlloc 1 24:u64 [2:u64, 3:u64]"

/-- A lowered path frame, with its payload. -/
def ppF : Lc.PathFrame → String
  | .seq b => s!"seq {br (ppS b)}"
  | .block => "block"
  | .loop b => s!"loop {br (ppS b)}"
  | .scope ss => s!"scope {ss}"

/-- A C expression: its variables, constants, conversions (by kind) and
operators; `?` and the constructor for any other node. -/
partial def ppCE : Ast.Expr → String
  | .mk n _ _ _ => match n with
    | .var (.local x) => x
    | .var (.global x) => "@" ++ x
    | .intConst v => toString v
    | .floatConst v => hex v.toNat
    | .conv k e _ _ _ => s!"{ctor (reprStr k)}({ppCE e})"
    | .arith op _ l r _ => s!"{ctor (reprStr op)}({ppCE l}, {ppCE r})"
    | .cmp op _ l r _ => s!"{ctor (reprStr op)}({ppCE l}, {ppCE r})"
    | .logNot e => s!"!({ppCE e})"
    | .assign l r => s!"{ppCE l} = {ppCE r}"
    | .compoundAssign op _ l r _ _ _ _ => s!"{ppCE l} {ctor (reprStr op)}= {ppCE r}"
    | .incDec pre inc l _ _ _ =>
      let o := if inc then "++" else "--"
      if pre then o ++ ppCE l else ppCE l ++ o
    | .member e _ i => s!"{ppCE e}.#{i}"
    | n => s!"?{(reprStr n).takeWhile (· != ' ')}"

/-- The first clause of a `for`: none, an expression (the statement
before the loop), or the objects it declares. -/
def ppInit : ForInit → String
  | .none => "none"
  | .expr => "expr"
  | .decl xs => s!"decl {xs.toList}"

/-- A subobject path: `.i` for member `i`, `[i]` for element `i`. -/
def ppPath (ps : Array SubobjectStep) : String :=
  String.join (ps.toList.map fun | .member _ i => s!".{i}" | .element i => s!"[{i}]")

/-- An initialisation step, with its value. -/
def ppStep : InitStep → String
  | .store ps v => s!"{ppPath ps}= {ppCE v}"
  | .zero ps => s!"{ppPath ps}= zero"
  | .string ps us n => s!"{ppPath ps}= string {us.toList} {n}"

/-- A C statement: every statement form of these fixtures, with its
expressions, initialisation steps and a `for`'s first clause; `?` for
any other. Expressions' types and source positions are left out; the
loop frames are also compared with the source's own loops whole
(`cLoopsExact`). -/
partial def ppCS : Ast.Stmt → String
  | .expr e => ppCE e ++ ";"
  | .init x steps => s!"init {x} {steps.toList.map ppStep}"
  | .block xs ss => s!"block {xs.toList} {br ("; ".intercalate (ss.toList.map ppCS))}"
  | .ite c t e => s!"if {ppCE c} {br (ppCS t)} else {br (ppCS e)}"
  | .while c b => s!"while {ppCE c} {br (ppCS b)}"
  | .doWhile b c => s!"do {br (ppCS b)} while {ppCE c}"
  | .for c st b i => s!"for {ppInit i} ({(c.map ppCE).getD ""}; {(st.map ppCE).getD ""}) {br (ppCS b)}"
  | .switch e b => s!"switch {ppCE e} {br (ppCS b)}"
  | .case lo hi s => s!"case [{lo}, {hi}] {br (ppCS s)}"
  | .default s => s!"default {br (ppCS s)}"
  | .label l s => s!"label {l} {br (ppCS s)}"
  | .goto l => s!"goto {l}"
  | .break => "break"
  | .continue => "continue"
  | .ret none => "ret"
  | .ret (some e) => s!"ret {ppCE e}"
  | .null => "null"
  | _ => "?"

/-- A C path frame, with its payload (the `seq` frame's remaining
statements, the loops' controlling expressions, step and body). -/
def ppCF : C.PathFrame → String
  | .seq rest => s!"seq [{"; ".intercalate (rest.map ppCS)}]"
  | .block xs => s!"block {xs}"
  | .loopWhile c b => s!"while {ppCE c} {br (ppCS b)}"
  | .loopDo b c => s!"do {br (ppCS b)} while {ppCE c}"
  | .loopFor c st b i =>
    s!"for {ppInit i} ({(c.map ppCE).getD ""}; {(st.map ppCE).getD ""}) {br (ppCS b)}"
  | .endSwitch => "endSwitch"

/-- The body of the lowering at the flag of a source's first function,
printed. -/
def bodyP (src : String) : Option String := do
  let .ok p := parse src | none
  let .ok u := Lower.unit Target.x86_64_linux p true | none
  let fn ← u.funcs.head?
  pure (ppS fn.body)

/-- The lowering of `n += c` on the `int` in slot `sl`, from temporary
`t` on: its load, conversion, addition of `c`, conversion back and
store, each on the previous one's temporary, all of `int`'s signed
32-bit type (C17 6.5.16.2p3, 6.3.1.8). -/
def nAdd (sl c t : Nat) : String :=
  s!"t{t}:i32 := load char slot {sl} @4; t{t+1}:i32 := conv<i32>(t{t}:i32); " ++
    s!"t{t+2}:i32 := add(t{t+1}:i32, {c}:i32); t{t+3}:i32 := conv<i32>(t{t+2}:i32); " ++
    s!"store<i32> slot {sl} t{t+3}:i32 @4"

/-- The floating test of a loop on the `double` in slot `sl`, into
temporary `t`: its binary64 load, then an `ite` on its `ftruth` that
leaves the loop (`exit 0`) when it is false (C17 6.8.5p4). -/
def fTest (sl t : Nat) : String :=
  s!"t{t}:f64 := load char slot {sl} @8; if ftruth(t{t}:f64) " ++ "{skip} else {exit 0}"

/-- The start of the `switch` fixtures' lowered bodies: `double d = 0;`
(slot `1`), `int n = 0;` (slot `2`), then the load of `x` (slot `0`),
the `switch`'s selector. -/
def pro : String :=
  "t0:f64 := itof<f64>(0:i32); init<f64> slot 1 t0:f64 @8; init<i32> slot 2 0:i32 @4; t1:i32 := load char slot 0 @4"

/- A floating condition: `if (d)` loads `d` and branches on the `ftruth`
of that same binary64 temporary, `return 1` in its `then` arm and
nothing in its `else` arm; `while (d)` tests it first in the loop, and
leaves the loop when it is false. -/
#guard bodyP ifSrc = some ("scope [0] {t0:f64 := itof<f64>(1:i32); init<f64> slot 0 t0:f64 @8; " ++
  "t1:f64 := load char slot 0 @8; if ftruth(t1:f64) {skip; ret 1:i32} else {skip}; skip; ret 0:i32}")
#guard bodyP whileSrc = some ("scope [0] {t0:f64 := itof<f64>(1:i32); init<f64> slot 0 t0:f64 @8; loop {" ++
  fTest 0 1 ++ "; block {t2:f64 := itof<f64>(0:i32); store<f64> slot 0 t2:f64 @8}}; skip; ret 0:i32}")
#guard bodyP initSrc = some "scope [0] {init<f64> slot 0 0x3ff0000000000000:f64 @8; skip; ret 0:i32}"

/-- **The lowered `if (d)` picks the arm C picks** (`Lc.Step.ite`, C17
6.8.4.1p2): with `d`'s temporary holding `-0.0` the `else` arm, and
with a quiet NaN the `then` arm, whatever the arms. -/
example {us : List Lc.Unit} {E : C.EnvSpec} {log : List C.Event} {A B : Lc.Stmt} {k stk m} (a : Lc.Act)
    (ha : a.temps = Cfg.Temps.init.set ⟨.flt .f64, ⟨1⟩⟩ (.f64 0x8000000000000000)) :
    Lc.Step us E log (.stmt (.ite (.ftruth (.temp (⟨1⟩ : Temp (.flt .f64)))) A B) k a stk m) none
      (.stmt B k a stk m) := by
  have h : C.truth m (.int 0) = some false := rfl
  have he : (Expr.ftruth (.temp (⟨1⟩ : Temp (.flt .f64)))).eval (a.ctx us) a.temps = some (.int 0) := by
    rw [ha]; simp only [Expr.eval, Cfg.Temps.set, VerifiedCC.IR.isFltOf]; decide +kernel
  exact Lc.Step.ite he h

example {us : List Lc.Unit} {E : C.EnvSpec} {log : List C.Event} {A B : Lc.Stmt} {k stk m} (a : Lc.Act)
    (ha : a.temps = Cfg.Temps.init.set ⟨.flt .f64, ⟨1⟩⟩ (.f64 0x7FF8000000000000)) :
    Lc.Step us E log (.stmt (.ite (.ftruth (.temp (⟨1⟩ : Temp (.flt .f64)))) A B) k a stk m) none
      (.stmt A k a stk m) := by
  have h : C.truth m (.int 1) = some true := rfl
  have he : (Expr.ftruth (.temp (⟨1⟩ : Temp (.flt .f64)))).eval (a.ctx us) a.temps = some (.int 1) := by
    rw [ha]; simp only [Expr.eval, Cfg.Temps.set, VerifiedCC.IR.isFltOf]; decide +kernel
  exact Lc.Step.ite he h

/-! ### Switch paths through floating tests and steps -/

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

/-- `selAll`'s paths and targets, printed, every frame with its payload:
in C a `seq` frame's remaining statements, a block's objects, a loop's
controlling expression, step and body; in the lowering a `seq` frame's
remaining statement, a `loop`'s body, a `scope`'s slots. -/
def paths (src : String) (v : Int) : Option (Option (List String × String) × Option (List String × String)) :=
  (selAll src v).map fun (c, l) =>
    (c.map fun (fs, t) => (fs.map ppCF, ppCS t), l.map fun (fs, t) => (fs.map ppF, ppS t))

/-- The loops of a C statement, nested ones included. -/
partial def cLoops : Ast.Stmt → List Ast.Stmt
  | s@(.while _ b) | s@(.doWhile b _) | s@(.for _ _ b _) => s :: cLoops b
  | .block _ ss => ss.toList.flatMap cLoops
  | .ite _ t e => cLoops t ++ cLoops e
  | .case _ _ b | .default b | .label _ b | .switch _ b => cLoops b
  | _ => []

/-- Whether every loop frame of the C path is one of the `switch` body's
own loops, whole (`BEq` on the syntax: its controlling expression with
its type and position, its step, its body and its first clause). -/
def cLoopsExact (src : String) (v : Int) : Option Bool := do
  let .ok p := parse src | none
  let fd ← p.functions[0]?
  let b ← fd.body
  let cb ← cSwitch b.body
  let (some (fs, _), _) ← selAll src v | none
  let ls := cLoops cb
  pure (!ls.isEmpty && fs.all fun
    | .loopWhile c body => ls.any (· == .while c body)
    | .loopDo body c => ls.any (· == .doWhile body c)
    | .loopFor c st body i => ls.any (· == .for c st body i)
    | _ => true)

/-- A `case` inside a `while` whose condition is floating, reached from
the enclosing `switch` (C17 6.8.4.2p4-5: control jumps to the matched
`case` label, here into the loop's body, past its controlling
expression, 6.8.5p4 and footnote 157), lowered at the flag only. The
`case` falls through, adding `10` to `n`, then the loop's test runs. -/
def swSrc : String :=
  "int f(int x) { double d = 0; int n = 0; switch (x) { case 0: return 0; while (d) { case 1: n += 10; } } return n; }"

#guard lowersAt swSrc = some (true, false)

/-- The lowered `while`: its floating test, then its body's `block`. -/
def swLoop : String := "loop {" ++ fTest 1 2 ++ "; block {scope [] {case 1 [1, 1] {" ++ nAdd 2 10 3 ++ "}}}}"

#guard bodyP swSrc = some ("scope [1, 2] {" ++ pro ++ "; switch t1:i32 {scope [] {case 0 [0, 0] {skip; ret 0:i32}; " ++
  swLoop ++ "}}; t7:i32 := load char slot 2 @4; ret t7:i32}")

/- `switch (x)` on `1` jumps into the loop's body, past its floating test,
in C (a `while` frame, of the condition `d` and the loop's body) and in
the lowering (into the `block` of the lowered loop's body, after its
test: the `loop` frame is the whole lowered loop, which the continuation
runs again after the body), to the same `case`, whose code is exactly
`n += 10`. These are the paths `lowS_selectCase` relates
(`PathRAt.loopWhile` at `true`). On `0`, both jump to the `case` before
the loop, with the loop as the rest of the `seq`. -/
#guard paths swSrc 1 = some
  (some (["block []", "seq []", "while lvalue(d) {block [] {case [1, 1] {n add= 10;}}}", "block []", "seq []"],
    "case [1, 1] {n add= 10;}"),
   some (["scope []", swLoop, "block", "scope []"], "case 1 [1, 1] {" ++ nAdd 2 10 3 ++ "}"))
#guard paths swSrc 0 = some
  (some (["block []", "seq [while lvalue(d) {block [] {case [1, 1] {n add= 10;}}}]"], "case [0, 0] {ret 0}"),
   some (["scope []", "seq {" ++ swLoop ++ "}"], "case 0 [0, 0] {skip; ret 0:i32}"))

/-- **A block object on the path**: C's path enters the loop body's
block with its object `t`, and the lowering's the `scope` of its slot
(the allocation `enterR` relates, `PathRAt.block`; C17 6.2.4p6, 6.8p3: a
jump past the declaration leaves `t` indeterminate, which the body does
not read). -/
def blkSrc : String :=
  "int f(int x) { double d = 0; int n = 0; switch (x) { while (d) { int t; case 1: n += 10; } } return n; }"

#guard lowersAt blkSrc = some (true, false)
#guard paths blkSrc 1 = some
  (some (["block []", "seq []", "while lvalue(d) {block [t] {init t []; case [1, 1] {n add= 10;}}}", "block [t]",
      "seq []"], "case [1, 1] {n add= 10;}"),
   some (["scope []", "loop {" ++ fTest 1 2 ++ "; block {scope [3] {skip; case 0 [1, 1] {" ++ nAdd 2 10 3 ++ "}}}}",
      "block", "scope [3]"], "case 0 [1, 1] {" ++ nAdd 2 10 3 ++ "}"))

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

/- A jump past the declaration of an initialised automatic object (whose
initialisation runs when the declaration is reached, C17 6.8p3; a
`static` one's is before startup, 6.2.4p3) whose scope includes the
jump's target (`int t = 5;` before `case 1` in the same
block) is refused at the flag (`slice.jump-init`). A jump past an
initialised object whose scope ends before the target (`{ int t = 5; }`
in a nested block) is accepted, and skips the initialisation: no object
in scope at the target is left uninitialised by it (C17 6.8p3,
6.8.4.2p4-5). -/
#guard rejectsAt "int f(int x) { double d = 0; int n = 0; switch (x) { while (d) { int t = 5; case 1: n += 10; } } return n; }" =
  some #["slice.jump-init"]

def nestSrc : String :=
  "int f(int x) { double d = 0; int n = 0; switch (x) { while (d) { { int t = 5; } case 1: n += 10; } } return n; }"

#guard rejectsAt nestSrc = some #[]
#guard lowersAt nestSrc = some (true, false)
#guard paths nestSrc 1 = some
  (some (["block []", "seq []", "while lvalue(d) {block [] {block [t] {init t [= 5]}; case [1, 1] {n add= 10;}}}",
      "block []", "seq []"], "case [1, 1] {n add= 10;}"),
   some (["scope []", "loop {" ++ fTest 1 2 ++ "; block {scope [] {scope [3] {init<i32> slot 3 5:i32 @4}; case 0 [1, 1] {" ++
      nAdd 2 10 3 ++ "}}}}", "block", "scope []"], "case 0 [1, 1] {" ++ nAdd 2 10 3 ++ "}"))

/-- A `case` inside a `for` with a floating condition, with an
observable step (`n++`): on `x == 1` the jump enters the body before
any evaluation of `d`, and the first test, after the body and `n++`, is
false (C17 6.8.5p4 and its footnote). -/
def forSrc : String :=
  "int f(int x) { double d = 0; int n = 0; switch (x) { for (; d; n++) { case 1: n += 10; } } return n; }"

#guard lowersAt forSrc = some (true, false)

/-- The lowered `for`: its floating test, its body's `block`, then its
step, exactly `n++`. -/
def forLoop : String :=
  "loop {" ++ fTest 1 2 ++ "; block {scope [] {case 0 [1, 1] {" ++ nAdd 2 10 3 ++ "}}}; " ++ nAdd 2 1 7 ++ "}"

#guard bodyP forSrc = some ("scope [1, 2] {" ++ pro ++ "; switch t1:i32 {scope [] {" ++ forLoop ++
  "}}; t11:i32 := load char slot 2 @4; ret t11:i32}")

/- `switch (x)` on `1` jumps into the `for`'s body, past its test, in C (a
`for` frame, with its condition `d`, its step `n++` and its body) and in
the lowering (`PathRAt.loopForTest`: the `loop` of the test, the body's
`block` and the step, then a `seq` of the step, then the body's
`block`). Entering the path (`Lc.Enter`, `C.Enter`, related by `enterR`)
makes those frames the continuation: after the body, the `seq` frame
runs the step, exactly `n++`, then the loop starts with its test, the
floating test of `d`, which is false and leaves it (C17 6.8.5.3p1). -/
#guard paths forSrc 1 = some
  (some (["block []", "seq []", "for none (lvalue(d); n++) {block [] {case [1, 1] {n add= 10;}}}", "block []",
      "seq []"], "case [1, 1] {n add= 10;}"),
   some (["scope []", forLoop, "seq {" ++ nAdd 2 1 7 ++ "}", "block", "scope []"],
      "case 0 [1, 1] {" ++ nAdd 2 10 3 ++ "}"))

/-- A `case` inside a `do` whose floating test is false, with an
observable body (`n += 10`). -/
def doSrc : String :=
  "int f(int x) { double d = 0; int n = 0; switch (x) { do { case 1: n += 10; } while (d); } return n; }"

#guard lowersAt doSrc = some (true, false)

/-- The lowered `do`: its body's `block`, then its floating test. -/
def doLoop : String := "loop {block {scope [] {case 0 [1, 1] {" ++ nAdd 2 10 2 ++ "}}}; " ++ fTest 1 6 ++ "}"

#guard bodyP doSrc = some ("scope [1, 2] {" ++ pro ++ "; switch t1:i32 {scope [] {" ++ doLoop ++
  "}}; t7:i32 := load char slot 2 @4; ret t7:i32}")

/- `switch (x)` on `1` jumps into the `do`'s body, in C (a `do` frame, of
the body and the condition `d`) and in the lowering (`PathRAt.loopDo`:
the `loop` of the body's `block` and the test, then a `seq` of the test,
then the body's `block`). After the body the continuation runs the `seq`
frame's copy of the floating test of `d` (C17 6.8.5.2p1: the test
follows each execution of the body); with `d == 0` it leaves the loop,
rather than running the body again. The copy inside the loop runs only
after a later execution of the body, when that first test is true. -/
#guard paths doSrc 1 = some
  (some (["block []", "seq []", "do {block [] {case [1, 1] {n add= 10;}}} while lvalue(d)", "block []", "seq []"],
      "case [1, 1] {n add= 10;}"),
   some (["scope []", doLoop, "seq {" ++ fTest 1 6 ++ "}", "block", "scope []"],
      "case 0 [1, 1] {" ++ nAdd 2 10 2 ++ "}"))

/-- A `case` inside a `for` with no controlling expression and a floating
step (`d += 1.0`, a `LowStepAt true`), whose body ends the loop when
`d > 1.5`. -/
def forNoneSrc : String :=
  "int f(int x) { double d = 0; switch (x) { for (;; d += 1.0) { case 1: if (d > 1.5) return 1; } } return 0; }"

#guard lowersAt forNoneSrc = some (true, false)

/-- The body's `case`: the binary64 load of `d`, its comparison with
`1.5` (`0x3FF8000000000000`), and `return 1` in the `then` arm only. -/
def forNoneCase : String :=
  "case 0 [1, 1] {t2:f64 := load char slot 1 @8; t3:i32 := fcmp gt(t2:f64, 0x3ff8000000000000:f64); " ++
    "if t3:i32 {skip; ret 1:i32} else {skip}}"

/-- The step `d += 1.0`: the load of `d`, its conversion to the
computation type, `farith .add` of `1.0` (`0x3FF0000000000000`), the
conversion back and the store, all binary64 (C17 6.5.16.2p3, 6.3.1.8). -/
def fStep : String :=
  "t4:f64 := load char slot 1 @8; t5:f64 := fconv(t4:f64); t6:f64 := farith add(t5:f64, 0x3ff0000000000000:f64); " ++
    "t7:f64 := fconv(t6:f64); store<f64> slot 1 t7:f64 @8"

def forNoneLoop : String := "loop {skip; block {scope [] {" ++ forNoneCase ++ "}}; " ++ fStep ++ "}"

#guard bodyP forNoneSrc = some ("scope [1] {t0:f64 := itof<f64>(0:i32); init<f64> slot 1 t0:f64 @8; " ++
  "t1:i32 := load char slot 0 @4; switch t1:i32 {scope [] {" ++ forNoneLoop ++ "}}; skip; ret 0:i32}")

/- `switch (x)` on `1` jumps into the body (C: a `for` frame with no
condition and the step `d += 1.0`; lowered: `PathRAt.loopForNone`, the
`loop` of no test, the body's `block` and the step, then a `seq` of the
step). When the body falls through (or on a `continue`), the
continuation runs the floating step, then starts the body again: with
no controlling expression, the step follows each such execution of the
body (C17 6.8.5.3p1-2, 6.8.6.2); a `return` from the body runs neither
(6.8.6.4). -/
#guard paths forNoneSrc 1 = some
  (some (["block []", "seq []",
      "for none (; d add= 0x3ff0000000000000) {block [] {case [1, 1] {if gt(lvalue(d), 0x3ff8000000000000) {ret 1} else {null}}}}",
      "block []", "seq []"], "case [1, 1] {if gt(lvalue(d), 0x3ff8000000000000) {ret 1} else {null}}"),
   some (["scope []", forNoneLoop, "seq {" ++ fStep ++ "}", "block", "scope []"], forNoneCase))

/- Every loop frame of the C paths above is the source's own loop, whole
(`cLoopsExact`). -/
#guard [(swSrc, 1), (blkSrc, 1), (nestSrc, 1), (forSrc, 1), (doSrc, 1), (forNoneSrc, 1)].all
  (fun (p : String × Int) => cLoopsExact p.1 p.2 == some true)

/-- **Cases in both arms of a floating `if`** (`lowS_seek`'s `ite` case at
the flag, past the floating condition's jump-free code, `condS_jf`): the
`switch` jumps straight into the selected arm, the condition not
evaluated (C17 6.8.4.1p2, 6.8.4.2p5). The condition `++d` has code of
its own (the load, `farith` and store of `d`), so the lowered body and
paths below show where it runs: only inside the `switch`'s body, before
the `ite`, and not on the jump's path or in its target. -/
def ifSwSrc : String :=
  "int f(int x) { double d = 0; int n = 0; switch (x) { if (++d) { case 1: n += 10; } else { case 2: n += 20; } } return n; }"

#guard lowersAt ifSwSrc = some (true, false)

/-- The lowered `if (++d)`: `++d` (load, `farith .add` of `1.0`, store)
before the `ite` on its result, inside the `switch`'s body. -/
def ifSwBody : String :=
  "t2:f64 := load char slot 1 @8; t3:f64 := farith add(t2:f64, 0x3ff0000000000000:f64); store<f64> slot 1 t3:f64 @8; " ++
    "if ftruth(t3:f64) {scope [] {case 0 [1, 1] {" ++ nAdd 2 10 4 ++ "}}} else {scope [] {case 1 [2, 2] {" ++
    nAdd 2 20 8 ++ "}}}"

/- The dispatch is `pro`'s load of `x` then the `switch` on it, with
`++d` only inside the `switch`'s body; the selected paths hold only the
`switch` body's `scope` and the arm's, with no frame of the condition's
code or of the `ite`, and the targets are exactly `n += 10` and
`n += 20`, so `++d` runs neither before the jump nor after it. -/
#guard bodyP ifSwSrc = some ("scope [1, 2] {" ++ pro ++ "; switch t1:i32 {scope [] {" ++ ifSwBody ++
  "}}; t12:i32 := load char slot 2 @4; ret t12:i32}")
#guard paths ifSwSrc 1 = some (some (["block []", "seq []", "block []", "seq []"], "case [1, 1] {n add= 10;}"),
  some (["scope []", "scope []"], "case 0 [1, 1] {" ++ nAdd 2 10 4 ++ "}"))
#guard paths ifSwSrc 2 = some (some (["block []", "seq []", "block []", "seq []"], "case [2, 2] {n add= 20;}"),
  some (["scope []", "scope []"], "case 1 [2, 2] {" ++ nAdd 2 20 8 ++ "}"))

/-! ### A `switch` on a floating-derived selector -/

/-- The controlling expression is an integer computed from floating work,
`(int)(d + 1.0)` (C17 6.8.4.2p1: the controlling expression has integer
type): its addition and cast are their expression heads' (`farith`,
`ftoi`), and `done_switch`, at the flag, takes the dispatch with the
operand's code all run, catching up on what has no code; `d` is `0.5`,
and in `fselSrc'` `1.5`. -/
def fselSrc : String :=
  "int f(int x) { double d = 0.5; switch ((int)(d + 1.0)) { case 1: return 1; default: return 0; } }"
def fselSrc' : String :=
  "int f(int x) { double d = 1.5; switch ((int)(d + 1.0)) { case 1: return 1; default: return 0; } }"

#guard lowersAt fselSrc = some (true, false)
#guard lowersAt fselSrc' = some (true, false)

/-- The lowered body of either, with `d`'s bits: the `switch` reads the
`ftoi` of the sum, a signed 32-bit temporary defined by the instruction
just before it (C17 6.3.1.4p1, 6.8.4.2p5: selection on the converted
value). -/
def fselBody (d : String) : String :=
  "scope [1] {init<f64> slot 1 " ++ d ++ ":f64 @8; t0:f64 := load char slot 1 @8; " ++
    "t1:f64 := farith add(t0:f64, 0x3ff0000000000000:f64); t2:i32 := ftoi<i32>(t1:f64); " ++
    "switch t2:i32 {scope [] {case 0 [1, 1] {skip; ret 1:i32}; default 1 {skip; ret 0:i32}}}}"

#guard bodyP fselSrc = some (fselBody "0x3fe0000000000000")
#guard bodyP fselSrc' = some (fselBody "0x3ff8000000000000")

/-- The sums: `0.5 + 1.0` is `1.5`, `1.5 + 1.0` is `2.5`
(`InstrStep.farith`, as `C.FltArith`). -/
example {G : Cfg.Ctx} {ρ : Cfg.Temps} (m : C.Mem) :
    InstrStep G ρ (.farith ⟨1⟩ .add (.fconst (f := .f64) 0x3FE0000000000000) (.fconst 0x3FF0000000000000)) m
      (ρ.set ⟨.flt .f64, ⟨1⟩⟩ (.f64 0x3FF8000000000000)) m ∧
    InstrStep G ρ (.farith ⟨1⟩ .add (.fconst (f := .f64) 0x3FF8000000000000) (.fconst 0x3FF0000000000000)) m
      (ρ.set ⟨.flt .f64, ⟨1⟩⟩ (.f64 0x4004000000000000)) m :=
  ⟨.farith rfl rfl (.f64 rfl (by decide +kernel)), .farith rfl rfl (.f64 rfl (by decide +kernel))⟩

/-- **They are the only results the C view permits**: neither operand is
a signalling NaN, the sum is no `fmin`/`fmax` tie, and the reference sum
is not a NaN, so a permitted result is the reference exactly. -/
theorem sum_half {r : BitVec 64}
    (h : X86Float.C.Double.BinPermitted .add (.ofBits 0x3FE0000000000000) (.ofBits 0x3FF0000000000000) (.ofBits r)) : r = 0x3FF8000000000000 := by
  unfold X86Float.C.Double.BinPermitted IEEEFloat.C.BinOp.Permitted IEEEFloat.C.BinOp.PermittedBy at h
  split at h
  · rename_i hs; exact absurd hs (by decide +kernel)
  split at h
  · rename_i hz; exact absurd hz (by decide +kernel)
  exact (h.1 (by decide +kernel)).trans (of_decide_eq_true (inst := instDecidableEqBitVec _ _) (by decide +kernel))

theorem sum_threeHalves {r : BitVec 64}
    (h : X86Float.C.Double.BinPermitted .add (.ofBits 0x3FF8000000000000) (.ofBits 0x3FF0000000000000) (.ofBits r)) : r = 0x4004000000000000 := by
  unfold X86Float.C.Double.BinPermitted IEEEFloat.C.BinOp.Permitted IEEEFloat.C.BinOp.PermittedBy at h
  split at h
  · rename_i hs; exact absurd hs (by decide +kernel)
  split at h
  · rename_i hz; exact absurd hz (by decide +kernel)
  exact (h.1 (by decide +kernel)).trans (of_decide_eq_true (inst := instDecidableEqBitVec _ _) (by decide +kernel))

/-- **The lowered selector, from every step of the lowered sum**: whatever
temporaries the lowered `farith` of `0.5 + 1.0` (`1.5 + 1.0`) steps to,
it keeps the memory, and the `ftoi` to `int` of its result temporary,
the `switch`'s selector, is `1` (`2`): truncation toward zero (C17
6.3.1.4p1). -/
example {G : Cfg.Ctx} {ρ ρ' : Cfg.Temps} {m m' : C.Mem}
    (h : InstrStep G ρ (.farith ⟨1⟩ .add (.fconst (f := .f64) 0x3FE0000000000000) (.fconst 0x3FF0000000000000))
      m ρ' m') :
    m' = m ∧ (Expr.ftoi (w := .b32) (s := true) (.temp (⟨1⟩ : Temp (.flt .f64)))).eval G ρ' = some (.int 1) := by
  cases h with
  | farith ha hb hA =>
    simp only [Expr.eval, Option.some.injEq] at ha hb; subst ha hb
    cases hA with
    | f64 hop hp =>
      cases hop; rw [sum_half hp]
      refine ⟨rfl, ?_⟩
      simp only [Expr.eval, Cfg.Temps.set, ite_true]; decide +kernel

example {G : Cfg.Ctx} {ρ ρ' : Cfg.Temps} {m m' : C.Mem}
    (h : InstrStep G ρ (.farith ⟨1⟩ .add (.fconst (f := .f64) 0x3FF8000000000000) (.fconst 0x3FF0000000000000))
      m ρ' m') :
    m' = m ∧ (Expr.ftoi (w := .b32) (s := true) (.temp (⟨1⟩ : Temp (.flt .f64)))).eval G ρ' = some (.int 2) := by
  cases h with
  | farith ha hb hA =>
    simp only [Expr.eval, Option.some.injEq] at ha hb; subst ha hb
    cases hA with
    | f64 hop hp =>
      cases hop; rw [sum_threeHalves hp]
      refine ⟨rfl, ?_⟩
      simp only [Expr.eval, Cfg.Temps.set, ite_true]; decide +kernel

/-- **C's selector, on its own**: every sum C permits (`C.FltArith`) of
`d + 1.0`, converted to `int` (`C.fltToInt`, C17 6.3.1.4p1), is `1` for
`d = 0.5` and `2` for `d = 1.5`. -/
example {r : C.Val} (h : C.FltArith .f64 .add (.f64 0x3FE0000000000000) (.f64 0x3FF0000000000000) r) :
    C.fltToInt Target.x86_64_linux .int .f64 r = some 1 := by
  cases h with
  | f64 hop hp => cases hop; rw [sum_half hp]; decide +kernel

example {r : C.Val} (h : C.FltArith .f64 .add (.f64 0x3FF8000000000000) (.f64 0x3FF0000000000000) r) :
    C.fltToInt Target.x86_64_linux .int .f64 r = some 2 := by
  cases h with
  | f64 hop hp => cases hop; rw [sum_threeHalves hp]; decide +kernel

/-- The selectors computed: in C, `C.fltToInt` of the sum; in the
lowering, the `ftoi` of the temporary holding it. -/
def selC (sum : BitVec 64) : Option Int := C.fltToInt Target.x86_64_linux .int .f64 (.f64 sum)

def selLc (sum : BitVec 64) : Option Int :=
  match (Expr.ftoi (w := .b32) (s := true) (.temp (⟨1⟩ : Temp (.flt .f64)))).eval
      { sym := fun _ => none, slot := fun _ => none } (Cfg.Temps.init.set ⟨.flt .f64, ⟨1⟩⟩ (.f64 sum)) with
  | some (.int v) => some v
  | _ => none

/-- The selected targets, each side on its own selector. -/
def pathsOn (src : String) (vc vl : Int) : Option (Option (List String × String) × Option (List String × String)) := do
  let (c, _) ← selAll src vc
  let (_, l) ← selAll src vl
  pure (c.map fun (fs, t) => (fs.map ppCF, ppCS t), l.map fun (fs, t) => (fs.map ppF, ppS t))

/- The paths on the computed selectors, each side's from its own
computation on the sum it permits: `1` selects `case 1` with `d = 0.5`,
and `2` the `default` with `d = 1.5`, in C and in the lowering. -/
#guard (do pathsOn fselSrc (← selC 0x3FF8000000000000) (← selLc 0x3FF8000000000000)) = some
  (some (["block []", "seq [default {ret 0}]"], "case [1, 1] {ret 1}"),
   some (["scope []", "seq {default 1 {skip; ret 0:i32}}"], "case 0 [1, 1] {skip; ret 1:i32}"))
#guard (do pathsOn fselSrc' (← selC 0x4004000000000000) (← selLc 0x4004000000000000)) = some
  (some (["block []", "seq []"], "default {ret 0}"), some (["scope []"], "default 1 {skip; ret 0:i32}"))

/-! ### A floating member at a nonzero offset -/

/-- A `double` member after an `int` one, initialised to `1.5`, and the
same with a `float` member. -/
def memSrc : String := "struct s { int y; double x; }; int f(void) { struct s v = { 2, 1.5 }; return v.y; }"
def memFSrc : String := "struct s { int y; float x; }; int f(void) { struct s v = { 2, 1.5f }; return v.y; }"

#guard lowersAt memSrc = some (true, false)
#guard lowersAt memFSrc = some (true, false)

/-- The zero-fill of the `n` bytes of the object in slot `sl`, a loop of
byte `init`s: the repository's prefill of an automatic structure with
an initialiser list (`C.Step.initAgg`, `docs/C-SEMANTICS.md`), which
the lowering emits too (`Lower.zeroLoop`). C17 leaves the padding's
values unspecified (6.2.6.1p6); the dialect zeroes the whole object
first, and the scalar member stores of these fixtures keep the bytes
outside the members they write. (A whole-value initialisation of a
structure member can write that member's own padding, `Step.initAggV`,
`docs/C-SEMANTICS.md`.) -/
def zeroFill (sl n : Nat) : String :=
  s!"t0:i64 := 0:i64; loop " ++ "{" ++ s!"if cmp lt(t0:i64, {n}:i64) " ++ "{skip} else {exit 0}; " ++
    s!"t1:ptr := ptrAdd slot {sl} t0:i64 *1 whole none; init<u8> t1:ptr 0:u8 @1; t0:i64 := add(t0:i64, 1:i64)" ++ "}"

/- The whole lowered body: the zero-fill, the `int` member's `init` of
`2` at the object's start, then the address of byte `8` and the binary64
`init` of `1.5` (`0x3FF8000000000000`) through it at alignment `8`, and
no other write before the `return` reads `v.y`: after the prefill, one
explicit store for each member, in the initialiser list's order (C17
6.7.9p17: the undesignated initialisers go to the members in order;
p19: the order of the initialisation). For the `float` member: byte `4`,
the binary32 bits of `1.5f` (`0x3FC00000`), alignment `4`. -/
#guard bodyP memSrc = some ("scope [0] {" ++ zeroFill 0 16 ++ "; init<i32> slot 0 2:i32 @4; " ++
  "t2:ptr := ptrAdd slot 0 8:i64 *1 whole none; init<f64> t2:ptr 0x3ff8000000000000:f64 @8; " ++
  "t3:ptr := ptrAdd slot 0 0:i64 *1 whole (some 16); t4:i32 := load char t3:ptr @4; ret t4:i32}")
#guard bodyP memFSrc = some ("scope [0] {" ++ zeroFill 0 8 ++ "; init<i32> slot 0 2:i32 @4; " ++
  "t2:ptr := ptrAdd slot 0 4:i64 *1 whole none; init<f32> t2:ptr 0x3fc00000:f32 @4; " ++
  "t3:ptr := ptrAdd slot 0 0:i64 *1 whole (some 8); t4:i32 := load char t3:ptr @4; ret t4:i32}")

/-- **A computed floating member, read back**: the `float` member is
initialised from `a + 1.5f` and returned. -/
def memASrc : String :=
  "float f(float a) { struct S { int y; float x; }; struct S s = {2, a + 1.5f}; return s.x; }"

#guard lowersAt memASrc = some (true, false)

/- The binary32 `farith` of `a` (slot `0`) and `1.5f` is the temporary the
`init` at byte `4` of `s` (slot `1`) writes, after the address of that
byte; and the `return` gives the binary32 load from byte `4` (C17
6.7.9p11, p17; 6.5.2.3p3; 6.8.6.4p3). -/
#guard bodyP memASrc = some ("scope [1] {" ++ zeroFill 1 8 ++ "; init<i32> slot 1 2:i32 @4; " ++
  "t2:f32 := load char slot 0 @4; t3:f32 := farith add(t2:f32, 0x3fc00000:f32); " ++
  "t4:ptr := ptrAdd slot 1 4:i64 *1 whole none; init<f32> t4:ptr t3:f32 @4; " ++
  "t5:ptr := ptrAdd slot 1 4:i64 *1 whole (some 8); t6:f32 := load char t5:ptr @4; ret t6:f32}")

end VerifiedCC.Proof.Lower.ExprStepAtTests
