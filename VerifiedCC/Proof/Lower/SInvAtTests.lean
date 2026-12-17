/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.TInvTests
import VerifiedCC.Proof.Lower.SimEnv
import VerifiedCC.Proof.Lower.SliceFacts
import VerifiedCC.Proof.Lower.StepAtTests
import VerifiedCC.Proof.Progress.Main

/-!
# Tests of the progress invariant at the flag

Regressions for `Progress.UnitsAt`, `Progress.SInvAt` and the ABI facts
with the floats slice (`fl = true`), on `double f(void) { return 1.0; }`
(`dblUnit`), whose unit has `TypedAt true` but not `Typed`:

- the unit has `Progress.UnitsAt true` and not `Progress.Units`;
- it does not get stuck (`C.progress` at `true`);
- every C step from a waiting state with `SInvAt true` keeps it
  (`SInvAt.step`), a call in to `f` among them;
- the start of `f`'s body has the statement facts at `true`
  (`GoodSAt true`) and has no `SInv` at `false`;
- the floating constant `1.0` has the expression facts (`GE.floatConst`),
  and `f`'s returning state has `SInvAt true`;
- a `double` crosses the ABI boundary at `true` (`AbiTyRAt true`,
  `RetTyRAt true`) and not at `false`, and a pending external call with
  a `double` result is a frame at `true` (`FrameRAt.pending`); a
  `long double` of the format of a `double` does not cross it;
- `ParamOK` refuses a K&R `float` parameter passed as a `double`, which C
  converts at entry, and admits a `double` parameter passed as a
  `double`. The intake at the flag refuses a K&R definition with a
  floating parameter (`slice.function`), so no unit it admits needs that
  conversion;
- the definitions' facts at the flag are satisfiable: `f` lowers at
  `true`, and every definition of the unit is `DefOKAt true` with its
  lowering (`DefsOKAt true [dblUnit]`).

Owner: lane A (`Lower.correct`).
-/

namespace VerifiedCC.Proof.Lower.SInvAtTests

open CFrontend CFrontend.Ast VerifiedCC.Frontend VerifiedCC.Proof.Lower VerifiedCC.Proof.Lower.TInvTests
open VerifiedCC.IR VerifiedCC.IR.Lc.LowerTests VerifiedCC.Sem

/-- `dblUnit` has the progress invariant's facts of the units at `true`. -/
theorem dblUnit_unitsAt : Progress.UnitsAt true (srcL [dblUnit]) where
  target := rfl
  typed := dblUnit_typedAt
  scope := by
    intro P hP
    simp only [List.mem_singleton] at hP; subst hP
    show Progress.Scoped.check dblUnit = true
    decide

/-- And not at `false`. -/
example : ¬ Progress.Units (srcL [dblUnit]) := fun h => by
  have h₁ : Typed dblUnit := h.typed dblUnit (by simp)
  have := congrArg Prod.fst typed_check_pin
  simp only at this; rw [show Typed.check dblUnit = true from h₁] at this; cases this

/-- **Progress at `true`**: the linked unit of `double f(void) { return
1.0; }` never gets stuck from a startup memory. -/
example (E : C.EnvSpec) {m₀ : C.Mem} (h₀ : C.InitMem (srcL [dblUnit]) m₀) (tr : List C.Event) :
    ¬ Behaves (C.openLTS (srcL [dblUnit]) E) (.wait [] m₀, []) (.stuck tr) :=
  C.progress E _ dblUnit_unitsAt h₀ tr

/-- Every C step from a waiting state of `dblUnit` with `SInvAt true`, a
call in to `f` among them, keeps `SInvAt true`. -/
example {E : C.EnvSpec} {log : List C.Event} {m : C.Mem} {l} {s' : C.State}
    (hs : Progress.SInvAt true (srcL [dblUnit]) (.wait [] m)) (h : C.Step (srcL [dblUnit]) E log (.wait [] m) l s') :
    Progress.SInvAt true (srcL [dblUnit]) s' :=
  Progress.SInvAt.step dblUnit_unitsAt h hs

/-- The start of `f`'s body has the statement facts at `true`. -/
example : Progress.GoodSAt true dblUnit dblAct [] (.block #[] #[.ret (some oneD)]) := by
  unfold Progress.GoodSAt; decide

/-- And no `SInv` without the flag: `return 1.0;` is untyped at `false`. -/
example {a' : C.Act} (hu : a'.unit = 0) (hf : a'.fn = dblFn)
    (hb : a'.body = jumpBody (.block #[] #[.ret (some oneD)])) {k stk m} :
    ¬ Progress.SInv (srcL [dblUnit]) (.stmt (.block #[] #[.ret (some oneD)]) k a' stk m) := by
  rintro ⟨-, -, P, B, hP, ⟨h, -⟩, -⟩
  rw [hu] at hP; cases hP
  have he : Progress.ctxOf dblUnit a' = Progress.ctxOf dblUnit dblAct := by
    simp [Progress.ctxOf, hb, dblAct]
  rw [he, hf] at h; revert h; decide

/-- The floating constant `1.0` has the expression facts. -/
example : Progress.GE (srcL [dblUnit]) dblAct oneD := .floatConst (fk := .double) rfl rfl rfl

/-- `f`'s returning state has the result type facts: `double` has an ABI
value, and is no structure or union. -/
example : C.noAbiTy (srcL [dblUnit]).target dblFn.type.ret.ty = false ∧
    ∀ c, dblFn.type.ret.ty ≠ .composite c :=
  ⟨rfl, fun c h => by cases h⟩

/-- A `double` crosses the ABI boundary at `true`, to its floating IR
type, and not at `false`. -/
example {f : C.FFmt} (hf : C.fltFmt Target.x86_64_linux .double = some f) :
    AbiTyRAt true Target.x86_64_linux (.float .double) (.flt f) :=
  ⟨by simp [Compile.Lower.styOf?, hf], (fun q h => by cases h), rfl⟩

example {t : IR.Sty} : ¬ AbiTyR Target.x86_64_linux (.float .double) t := fun h => by
  simp [AbiTyRAt, Compile.Lower.styOf?] at h

/-- On a target where `long double` has the format of a `double`, the
lowering gives it the floating IR type of its storage (`styOf?`), but it
does not cross the ABI boundary (`C.abiFmt`, `C.noAbiTy`): no IR type
relates to it. -/
example : Compile.Lower.styOf? Target.x86_64_linux_ldbl64 (.float .longDouble) true =
    (C.fltFmt Target.x86_64_linux_ldbl64 .double).map IR.Sty.flt := rfl

example {t : IR.Sty} : ¬ AbiTyRAt true Target.x86_64_linux_ldbl64 (.float .longDouble) t :=
  fun h => absurd h.2.2 (by decide)

/-- A `double` result relates to its floating IR type at `true`, not at
`false`. -/
example {f : C.FFmt} (hf : C.fltFmt Target.x86_64_linux .double = some f) :
    RetTyRAt true Target.x86_64_linux dblTy (some (.flt f)) :=
  .inr ⟨_, rfl, by simp [Compile.Lower.styOf?, dblTy, QualType.ty, hf], (fun q h => by cases h), rfl⟩

example {rt' : Option IR.Sty} : ¬ RetTyR Target.x86_64_linux dblTy rt' := by
  rintro (⟨h, -⟩ | ⟨t, -, h, -⟩)
  · cases h
  · simp [Compile.Lower.styOf?, dblTy, QualType.ty] at h

/-- **A pending external call with a floating result** is a frame at
`true`, its result type related to the floating IR type. -/
example {EM : EMatch} {ps : List Program} {us : List Lc.Unit} {f args hist e c k a dst K a'} {fm : C.FFmt}
    (hf : C.fltFmt Target.x86_64_linux .double = some fm) (hs : SuspRAt EM ps us true e c k a dst K a') :
    FrameRAt EM ps us true (.pending f args hist dblTy e c k a) (.pending f args hist (some (.flt fm)) dst K a') :=
  .pending hs (.inr ⟨_, rfl, by simp [Compile.Lower.styOf?, dblTy, QualType.ty, hf], (fun q h => by cases h), rfl⟩)

/-- **The returning state of `f`** has `SInvAt true` with its memory's
facts: its result type `double` passes the return clause. -/
example {v : C.Val} {m : C.Mem} (hm : Progress.MemOKAt true (srcL [dblUnit]) m [] []) :
    Progress.SInvAt true (srcL [dblUnit]) (.ret v .stop dblAct [] m) :=
  ⟨hm, rfl, fun c h => by cases h⟩

/-- A parameter `x` of declared type `t`, passed as `inc`. -/
def param (inc t : QualType) : Param := { incoming := inc, var := { name := "x", type := t, align := 8, loc := pos0 } }

/-- `ParamOK` refuses a K&R `float` parameter passed as a `double`. -/
example {T slotOf decls st} :
    ¬ ParamOK T slotOf decls (param dblTy (.mk (.float .float) {} none)) st :=
  fun h => by have := h.2.2.2 .double .float rfl rfl; cases this

/-- And admits a `double` parameter passed as a `double`, bound to a
slot of the floating IR type: its slot, of the size, alignment and
access of a `double`. -/
example {fm : C.FFmt} (ha : C.accessOf Target.x86_64_linux dblTy = some (Cfg.chunkOf (.flt fm), 8)) :
    ParamOK Target.x86_64_linux (fun n => if n = "x" then some 0 else none) [{ id := 0, size := 8, align := 8 }]
      (param dblTy dblTy) (0, .flt fm) := by
  refine ⟨rfl, rfl, ⟨_, rfl, rfl, rfl, ha, rfl⟩, ?_⟩
  intro fk₁ fk₂ h₁ h₂
  simp only [param, dblTy, QualType.ty, CType.nonAtomic] at h₁ h₂
  cases h₁; cases h₂; rfl

/-- Its access hypothesis holds: a `double` is read and written by the
chunk of its floating IR type. -/
example : ∃ fm, C.fltFmt Target.x86_64_linux .double = some fm ∧
    C.accessOf Target.x86_64_linux dblTy = some (Cfg.chunkOf (.flt fm), 8) := ⟨_, rfl, rfl⟩

/- The intake at the flag refuses a K&R definition with a floating
parameter, whose argument C converts at entry (`C.BindParams.consFlt`),
and admits a prototyped `float` parameter. -/
#guard StepAtTests.lowersAt "int f(x) float x; { return 0; }" = some (false, false)
#guard StepAtTests.rejectsAt "int f(x) float x; { return 0; }" =
  some #["slice.function", "slice.function", "slice.function"]
#guard StepAtTests.lowersAt "int f(float x) { return 0; }" = some (true, false)

/-! ### The definitions' facts at the flag -/

/-- `f` lowers at the flag. -/
theorem dblFn_lowers : ∃ fn, Compile.Lower.func Target.x86_64_linux dblUnit dblFn
    (jumpBody (.block #[] #[.ret (some oneD)])) true = .ok fn := by
  have hok : (Compile.Lower.func Target.x86_64_linux dblUnit dblFn
      (jumpBody (.block #[] #[.ret (some oneD)])) true).isOk = true := by decide
  cases h : Compile.Lower.func Target.x86_64_linux dblUnit dblFn (jumpBody (.block #[] #[.ret (some oneD)])) true with
  | ok fn => exact ⟨fn, rfl⟩
  | error e => rw [h] at hok; cases hok

/-- **`DefsOKAt true` holds of `dblUnit`**: every definition of the unit
is `DefOKAt true` with its lowering at the flag. -/
theorem dblUnit_defsOKAt : DefsOKAt true [dblUnit] := by
  intro u sym P d body fn hP hdef hf
  obtain ⟨hmem, hb⟩ := Progress.funDefIn_mem (L := srcL [dblUnit]) hP hdef
  cases u with
  | succ u => simp at hP
  | zero =>
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hP; subst hP
    have hd : d = dblFn := by simpa [dblUnit] using hmem
    subst hd
    have hbody : body = jumpBody (.block #[] #[.ret (some oneD)]) := by
      simp only [dblFn, Option.some.injEq] at hb; exact hb.symm
    subst hbody
    have hp : fn.params = [] := List.eq_nil_of_length_eq_zero (by rw [SF.params_length hf]; rfl)
    exact ⟨rfl, by rw [hp]; exact .nil, ⟨by rw [hp]; exact .nil, SF.func_slotsOK hf⟩,
      fun p hp => by simp [jumpBody] at hp⟩

/-- So `f` and its lowering at the flag are `DefOKAt true`. -/
example : ∃ fn, Compile.Lower.func Target.x86_64_linux dblUnit dblFn (jumpBody (.block #[] #[.ret (some oneD)])) true =
    .ok fn ∧ DefOKAt true dblUnit dblFn (jumpBody (.block #[] #[.ret (some oneD)])) fn := by
  obtain ⟨fn, hf⟩ := dblFn_lowers
  refine ⟨fn, hf, dblUnit_defsOKAt 0 dblFn.symbol dblUnit dblFn _ fn rfl ?_ hf⟩
  simp [C.Linked.funDefIn, dblUnit, dblFn]

end VerifiedCC.Proof.Lower.SInvAtTests
