/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.ExprStepOf
import VerifiedCC.Proof.Lower.MatchAtTests

/-!
# Tests of the relations of the step at the flag

Regressions for floats PR 3b-2h2's relations with the floats slice
(`fl = true`):

- the intake's decision and the lowering at `true` are `sourceCheck`
  and `lower` (`sourceCheckAt_true`, `lowerAt_true`);
- `double f(void) { return 1.0; }` is accepted by `lower`, which is
  `lowerAt true` since #692's S3b, and refused by `lowerAt false` (the
  intake's decision at the flag, `sourceCheckAt`);
- `lowerAt true` keeps the intake's decision: a unit that `Lower.unit`
  lowers at the flag, with a floating comparison after
  `#pragma STDC FENV_ACCESS OFF`, is refused (`slice.fenv`, the
  intake's blanket refusal of the pragma with floats, `Slice.fenvPragmas`);
- `lowerAt true` keeps the intake's bounds (`bounds.params`);
- what `Typed` at `false` admits and lowers at the flag, and
  `SettingAt true` lowers, each unit retaining its retained list
  (`LowersAt ⟨true, (Profiles.retained ps), false, false⟩`);
- `RetsOKAt true` holds (`retsOKAt`), and applies to `int f(double x)`,
  which lowers at the flag only, and to a `double` result;
- an expression state is matched at the flag through `ExprAtAt.ms` and
  `StepOutAt`'s reach (`return 1.0;`, `FullMAt true`);
- a suspended caller is matched at the flag (`StkRAt`, `FrameRAt`,
  `SuspRAt` at `true`);
- the start of its body is matched at the flag (`MSAt … true`, through
  `StRAt.run` of `LowSAt true` and `ActRAt true`), which `MS` cannot
  relate: no function of it lowers without the flag.

Owner: lane A (`Lower.correct`).
-/

namespace VerifiedCC.Proof.Lower.StepAtTests

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.IR VerifiedCC.Compile VerifiedCC.Compile.Lower VerifiedCC.Proof.Lower
open VerifiedCC.IR.Lc.LowerTests VerifiedCC.Proof.Lower.TInvTests VerifiedCC.Proof.Lower.MatchAtTests
variable {bf : Bool}

example : (sourceCheckAt ⟨true, true, false, false, false⟩ · false) = sourceCheck := sourceCheckAt_true
example : (lowerAt true · true) = lower := lowerAt_true

/-- Whether a source lowers at the flag (`lowerAt true`, which is `lower`),
and without it (`lowerAt false`). -/
def lowersAt (src : String) : Option (Bool × Bool) :=
  match parse src with
  | .ok p => some ((lower p).isOk, (lowerAt false p).isOk)
  | .error _ => none

/- `double f(void) { return 1.0; }` lowers by `lower` (at the flag), and
the intake refuses it without the flag (`Typed.checkAt false` refuses a
floating result); an `int` function lowers at both. -/
#guard lowersAt "double f(void) { return 1.0; }" = some (true, false)
#guard lowersAt "int f(void) { double d = 1; return !d; }" = some (true, false)
#guard lowersAt "int f(int x) { return x + 1; }" = some (true, true)

/-- Whether a source's unit lowers at the flag without the intake's
decision (`Lower.unit … true`). -/
def unitLowersAt (src : String) : Option Bool :=
  match parse src with
  | .ok p => some (Lower.unit Target.x86_64_linux p true).isOk
  | .error _ => none

/-- The intake's rejections at the flag of a source (`sourceRejectionsAt
true`). -/
def rejectsAt (src : String) : Option (Array String) :=
  match parse src with
  | .ok p => some ((sourceRejectionsAt true p).map (·.id))
  | .error _ => none

/- `lowerAt true` keeps the intake's decision: a unit that `Lower.unit … true`
lowers, a floating comparison after `#pragma STDC FENV_ACCESS OFF`, is
refused by the intake at the flag (`slice.fenv`), so by `lowerAt true`.
The refusal is deliberate and blanket: with `floats`, the intake refuses
every file-scope `FENV_ACCESS` pragma, whatever its state
(`Slice.fenvPragmas`), since the frontend does not flag the implicit
truth tests of a floating value in the scope of `FENV_ACCESS ON`. -/
def fenvSrc : String := "#pragma STDC FENV_ACCESS OFF\nint f(double x) { return x > 1.0; }"
#guard unitLowersAt fenvSrc = some true
#guard lowersAt fenvSrc = some (false, false)
#guard rejectsAt fenvSrc = some #["slice.fenv"]

/- The case the blanket refusal is for: under `FENV_ACCESS ON`, an
implicit truth test `if (x)` carries no `fenvAccess` flag. -/
def fenvOnSrc : String := "#pragma STDC FENV_ACCESS ON\nint f(double x) { if (x) return 1; return 0; }"
#guard unitLowersAt fenvOnSrc = some true
#guard rejectsAt fenvOnSrc = some #["slice.fenv"]

/-- Whether a source passes `Typed` without the flag and lowers at it. -/
def typedFalseLowersAt (src : String) : Option (Bool × Bool) :=
  match parse src with
  | .ok p => some (Frontend.Typed.checkAt false p, (lowerAt true p).isOk)
  | .error _ => none

/- What `Typed` at `false` (so `Progress.Units`) does not check, and
lowers at the flag: a floating object no expression uses, with a static
initialiser, and a prototype the unit does not use. -/
#guard typedFalseLowersAt "double g = 1.0; int f(void) { return 0; }" = some (true, true)
#guard typedFalseLowersAt "double ext(double); int f(void) { return 0; }" = some (true, true)

/- `lowerAt true` keeps the intake's bounds (`Bounds.check`), counted per
register class: nine `double` parameters, which `Lower.unit … true`
lowers, are refused (`bounds.params`), and so are 23; eight, which the
eight vector argument registers pass, are not. -/
def nineSrc : String :=
  "int f(double a, double b, double c, double d, double e, double g, double h, double i, double j) { return 0; }"
#guard unitLowersAt nineSrc = some true
#guard lowersAt nineSrc = some (false, false)
#guard rejectsAt nineSrc = some #["bounds.params"]
def eightSrc : String :=
  "int f(double a, double b, double c, double d, double e, double g, double h, double i) { return 0; }"
#guard lowersAt eightSrc = some (true, false)
#guard rejectsAt eightSrc = some #[]
def manySrc : String :=
  "int f(" ++ ", ".intercalate ((List.range 23).map fun i => s!"double a{i}") ++ ") { return 0; }"
#guard unitLowersAt manySrc = some true
#guard lowersAt manySrc = some (false, false)
#guard rejectsAt manySrc = some #["bounds.params"]

/- The accepted side of the bounds, per class: 22 `int` and eight
`double` parameters (30 in all) lower at the flag (`lower`), and without
it are refused only for their type (`slice.type`), not by the count. -/
def many22Src : String :=
  "int f(" ++ ", ".intercalate ((List.range 22).map (fun i => s!"int a{i}") ++
    (List.range 8).map fun i => s!"double d{i}") ++ ") { return 0; }"
#guard unitLowersAt many22Src = some true
#guard lowersAt many22Src = some (true, false)
#guard rejectsAt many22Src = some #[]
#guard (match parse many22Src with
  | .ok p => some (let ids := (sourceRejectionsAt false p).map (·.id); !ids.isEmpty && ids.all (· == "slice.type"))
  | .error _ => none) = some true

/-- **The setting at the flags lowers at the flags** (`SettingAt.lower`,
`LowersAt ⟨true, vo, false, false, false⟩`, retaining the instance's lists). -/
example {vo : Bool} {ps : List Program} [Profiles ps] {us : List Lc.Unit} (h : SettingAt ⟨true, vo, false, false, false⟩ ps us false) :
    LowersAt ⟨true, vo, false, false, false⟩ (Profiles.retained ps) ps us false :=
  h.lower

/-- **The start of `f`'s body is matched at the flag**: the lowered body,
in an activation of `f` lowered at `true` (`dbl_fn`), against C at the
body statement. -/
example {EM : EMatch} {us : List Lc.Unit} {fn : Lc.Func}
    (h : Lower.func Target.x86_64_linux dblUnit.view dblFn dblAct.body true = .ok fn) {ρ : Cfg.Temps} {σ : Slots}
    {m : C.Mem} :
    MSAt EM [dblUnit] us true (meas fn.body .stop) (.stmt fn.body .stop { unit := 0, fn, slots := σ, temps := ρ } [] m)
      (.stmt dblAct.body.body .stop dblAct [] m) := by
  obtain ⟨n, hb⟩ := (func_inv h (by decide)).2.2.2.2
  exact .stmt (dbl_actR h us ρ σ) rfl rfl (.run (hb.noVol (by decide)) (.stop rfl rfl) rfl (C.Mem.MemEq.refl m)) (Nat.le_refl _) .nil trivial

/-- An expression match whose suspended callers are any (`susp`), to
build a call stack in the state match below. -/
def anyEM : EMatch := ⟨fun _ _ _ _ _ _ _ _ _ _ => True, fun _ _ _ _ _ _ _ _ _ => True⟩

/-- **A suspended caller is matched at the flag**: `f`'s body starts
above an internal caller, also an activation of `f` lowered at `true`.
The stack goes through `StkRAt`, `FrameRAt.internal` and `SuspRAt` at
`true`, whose `ActRAt true` no activation of `f` has without the flag. -/
example {us : List Lc.Unit} {fn : Lc.Func}
    (h : Lower.func Target.x86_64_linux dblUnit.view dblFn dblAct.body true = .ok fn) {ρ ρ' : Cfg.Temps} {σ σ' : Slots}
    {m : C.Mem} {X : SCtx} (hX : X.E = (funcCtx Target.x86_64_linux dblUnit dblAct.body).E)
    (hv : X.vars = funcVars dblAct.body) {e : C.RExpr} {c : C.ExprCont} {k : C.Cont} {dst : Option ATemp}
    {K : Lc.Cont} (hd : DstTy dst fn.sig.ret) :
    MSAt anyEM [dblUnit] us true (meas fn.body .stop)
      (.stmt fn.body .stop { unit := 0, fn, slots := σ, temps := ρ }
        [.internal dst K { unit := 0, fn, slots := σ', temps := ρ' }] m)
      (.stmt dblAct.body.body .stop dblAct [.internal e c k dblAct] m) := by
  obtain ⟨n, hb⟩ := (func_inv h (by decide)).2.2.2.2
  exact .stmt (dbl_actR h us ρ σ) rfl rfl (.run (hb.noVol (by decide)) (.stop rfl rfl) rfl (C.Mem.MemEq.refl m)) (Nat.le_refl _)
    (.cons (.internal ⟨dblUnit, X, dbl_actR h us ρ' σ', hX, hv, trivial⟩) .nil) ⟨hd, trivial⟩

/-- **The results' fact holds at the flag** (`retsOKAt`), so it does not
restrict `SettingAt true`. -/
example : RetsOKAt true [dblUnit] := retsOKAt true _

/-- Whether a source's unit lowers at the flag and without it
(`Lower.unit`). -/
def unitLowersBoth (src : String) : Option (Bool × Bool) :=
  match parse src with
  | .ok p => some ((Lower.unit Target.x86_64_linux p true).isOk, (Lower.unit Target.x86_64_linux p false).isOk)
  | .error _ => none

/- `int f(double x) { return 0; }` lowers at the flag only, with an `int`
result. -/
#guard unitLowersBoth "int f(double x) { return 0; }" = some (true, false)

/-- **The results' fact applies to a function that lowers at the flag
only**: `int f(double x)` has its result type related (`RetTyRAt true`)
through `RetsOKAt true`, which a pin of its lowering at `false` could
not give (`f` does not lower without the flag). -/
example {P : Program} {d : FunctionDecl} {body : FunctionBody} {fn : Lc.Func}
    (hf : Lower.func Target.x86_64_linux P.view d body true = .ok fn)
    (hm : C.retInMem Target.x86_64_linux P.composites P.enums d.type.ret.ty = false) :
    RetTyRAt P.enums true Target.x86_64_linux d.type.ret fn.sig.ret :=
  retsOKAt true [P] 0 P d body fn rfl hm hf

/-- **And to a floating result**: a function that lowers at the flag with
a `double` result returns its lowered floating type, the result type
`RetsOKAt true` relates (`AbiTyRAt true`, of `styOf?` at the flag). -/
example {P : Program} {d : FunctionDecl} {body : FunctionBody} {fn : Lc.Func}
    (hf : Lower.func Target.x86_64_linux P.view d body true = .ok fn) (hr : d.type.ret.ty = .float .double) :
    fn.sig.ret = (C.fltFmt Target.x86_64_linux .double).map Sty.flt := by
  rcases retsOKAt true [P] 0 P d body fn rfl (by rw [hr]; rfl) hf with ⟨h, -⟩ | ⟨t, ht, hs, -⟩
  · rw [hr] at h; cases h
  · rw [ht, ← hs, hr]; rfl

/- `double f(double x) { return x; }` lowers at the flag only. -/
#guard unitLowersBoth "double f(double x) { return x; }" = some (true, false)

/-- **An expression state is matched through `ExprAtAt` and `StepOutAt`
at the flag**: `return 1.0;` at its start (`exprMatch_start`, `FullMAt
true`), through `ExprAtAt.ms`, reached in no step at a smaller index
(`ReachAt true`). The code still to run is that of the start, whatever
statement and continuation lay it out (`cfg`). Either `vo` supplies the
invariant. -/
example {vo : Bool} {fn : Lc.Func} (h : Lower.func Target.x86_64_linux dblUnit.view dblFn dblAct.body true = .ok fn)
    {us : List Lc.Unit} {ρ : Cfg.Temps} {σ : Slots} {m : C.Mem} {n code r n₁}
    (hl : LowRAt dblX.E true oneD n code r n₁) {S : St} {K : Lc.Cont}
    (hcfg : cfg S K = (code ++ [.ret r], .stop)) {E : C.EnvSpec} {log : List C.Event} {i : Nat}
    (hi : meas S K < i) (hr : ActRes fn S K) :
    StepOutAt true [dblUnit] us E i (.src oneD) .ret .stop dblAct [] m log S K
      { unit := 0, fn, slots := σ, temps := ρ } [] m none (.stmt S K { unit := 0, fn, slots := σ, temps := ρ } [] m) := by
  have hA := dbl_actR h us ρ σ
  have hf : FullMAt true us dblX (.src oneD) .ret .stop m (cfg S K).1 (cfg S K).2
      { unit := 0, fn, slots := σ, temps := ρ } := by
    rw [hcfg]; exact exprMatch_start hA rfl (ret_tinv (vo := vo) m) (.ret (fun _ h => nomatch h) hl (.stop rfl rfl))
  have hE : ExprAtAt true [dblUnit] us (meas S K) S K { unit := 0, fn, slots := σ, temps := ρ } [] m dblAct [] m
      dblUnit dblX .ret := ⟨hA, rfl, rfl, Nat.le_refl _, .nil, trivial, C.Mem.MemEq.refl m, hr, fun _ => rfl⟩
  exact .inl (.inr ⟨meas S K, (.expr (.src oneD) .ret .stop dblAct [] m, log), .inr ⟨.refl _, hi⟩, .inl (hE.ms hf)⟩)

/-- Without the flag no function of `dblUnit` lowers, so `MS` relates no
activation of it (`ActR`). -/
example {us : List Lc.Unit} {a' : Lc.Act} : ¬ ActR [dblUnit] us dblUnit dblAct a' := fun h => by
  have hf : Lower.func Target.x86_64_linux dblUnit.view dblFn dblAct.body = .ok a'.fn := h.fn
  have hl : (match Lower.func Target.x86_64_linux dblUnit.view dblFn dblAct.body with
    | .ok _ => true | .error _ => false) = false := congrArg Prod.snd dbl_lowers
  rw [hf] at hl
  cases hl

end VerifiedCC.Proof.Lower.StepAtTests
