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
(`dblUnit`), whose unit has `TypedAt true` (`Typed`, since #692's S3b)
but not `TypedAt false`:

- the unit has `Progress.UnitsAt ⟨true, vo, false⟩` and not `Progress.UnitsAt ⟨false, vo, false⟩`
  (`Progress.Units`);
- it does not get stuck (`C.progress` at `true`);
- every C step from a waiting state with `SInvAt ⟨true, vo, false⟩` keeps it
  (`SInvAt.step`), a call in to `f` among them;
- the start of `f`'s body has the statement facts at `true`
  (`GoodSAt ⟨true, vo, false⟩`) and has no `SInv` at `false`; entering a function of
  the unit, and the body of any activation of it, have the facts at
  `vol := true` too (`enter_fun`, `body_good`);
- the floating constant `1.0` has the expression facts (`GE.floatConst`),
  and `f`'s returning state has `SInvAt ⟨true, vo, false⟩`;
- a `double` crosses the ABI boundary at `true` (`AbiTyRAt true`,
  `RetTyRAt true`) and not at `false`, and a pending external call with
  a `double` result is a frame at `true` (`FrameRAt.pending`); a
  `long double` of the format of a `double` does not cross it;
- `ParamOK` refuses a K&R `float` parameter passed as a `double`, which C
  converts at entry, and admits a `double` parameter passed as a
  `double`. The intake at the flag refuses a K&R definition with a
  `float` parameter (`slice.function`), so no unit it admits needs that
  conversion; it admits a static K&R definition with a `double` one,
  and a direct call of it;
- the definitions' facts at the flag are satisfiable: `f` lowers at
  `true`, and every definition of the unit is `DefOKAt true` with its
  lowering (`DefsOKAt true [dblUnit]`), and so is
  `double g(double x) { return 1.0; }`, whose `double` parameter lowers
  to a floating slot (`DefsOKAt true [gUnit]`);
- a call `g(1.0)` passing and returning a `double` has the expression
  facts (`GE`, and `GR` once its operands are values).

Owner: lane A (`Lower.correct`).
-/

namespace VerifiedCC.Proof.Lower.SInvAtTests

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.Frontend VerifiedCC.Proof.Lower VerifiedCC.Proof.Lower.TInvTests
open VerifiedCC.IR VerifiedCC.IR.Lc.LowerTests VerifiedCC.Sem

/-- `dblUnit` is typed at `vol := true` too (it has no volatile lvalue). -/
theorem dblUnit_typedV : ∀ P ∈ [dblUnit], Typed.checkAt true P false true = true := by
  intro P hP
  simp only [List.mem_singleton] at hP; subst hP
  decide +kernel

/-- `dblUnit` has the progress invariant's facts of the units at `true`,
at either flag `vo`. -/
theorem dblUnit_unitsAt {vo : Bool} : Progress.UnitsAt ⟨true, vo, false⟩ (srcL [dblUnit]) where
  target := rfl
  typed := dblUnit_checkAt
  scope := by
    intro P hP
    simp only [List.mem_singleton] at hP; subst hP
    show Progress.Scoped.check dblUnit = true
    decide +kernel
  incoming := by
    intro P hP d hd b hb p hp
    simp only [List.mem_singleton] at hP; subst hP
    have hd' : d = dblFn := by simpa [dblUnit] using hd
    subst hd'
    simp only [dblFn, Option.some.injEq] at hb; subst hb
    simp [jumpBody] at hp
  memRes := fun P hP d hd b hb hr => by rw [dblUnit_retInMem P hP d hd b hb] at hr; cases hr
  incomingTy := by
    intro P hP d hd b hb p hp
    simp only [List.mem_singleton] at hP; subst hP
    have hd' : d = dblFn := by simpa [dblUnit] using hd
    subst hd'
    simp only [dblFn, Option.some.injEq] at hb; subst hb
    simp [jumpBody] at hp

/-- And not at `false`. -/
example : ¬ Progress.Units (srcL [dblUnit]) := fun h => by
  have h₁ : TypedAt false dblUnit := h.typed dblUnit (by simp)
  have := congrArg Prod.fst typed_check_pin
  simp only at this; unfold TypedAt at h₁; rw [h₁] at this; cases this

/-- **Progress at `true`**: the linked unit of `double f(void) { return
1.0; }` never gets stuck from a startup memory, from the units' facts
at either `vol`. -/
example {vo : Bool} (E : C.EnvSpec) {m₀ : C.Mem} (h₀ : C.InitMem (srcL [dblUnit]) m₀) (tr : List C.Event) :
    ¬ Behaves (C.openLTS (srcL [dblUnit]) E) (.wait [] m₀, []) (.stuck tr) :=
  C.progress E _ (dblUnit_unitsAt (vo := vo)) (Progress.InitMemUpTo.of_initMem h₀) tr

/-- Every C step from a waiting state of `dblUnit` with `SInvAt ⟨true, vo, false⟩`, a
call in to `f` among them, keeps `SInvAt ⟨true, vo, false⟩`, at either `vol`. -/
example {vo : Bool} {E : C.EnvSpec} {log : List C.Event} {m : C.Mem} {l} {s' : C.State}
    (hs : Progress.SInvAt ⟨true, vo, false⟩ (srcL [dblUnit]) (.wait [] m)) (h : C.Step (srcL [dblUnit]) E log (.wait [] m) l s') :
    Progress.SInvAt ⟨true, vo, false⟩ (srcL [dblUnit]) s' :=
  Progress.SInvAt.step dblUnit_unitsAt h hs

/-- The start of `f`'s body has the statement facts at `true`. -/
example {vo : Bool} : Progress.GoodSAt ⟨true, vo, false⟩ dblUnit dblAct [] (.block #[] #[.ret (some oneD)]) := by
  cases vo <;> (unfold Progress.GoodSAt; decide +kernel)

/-- **Entering a function of `dblUnit` at `vol := true`**: the start of
its body has `SInvAt ⟨true, true, false⟩` (`enter_fun`, generic in `vo` since
c-2a-iii-2b-1, through `UnitsAt ⟨true, true, false⟩`, at the entry statement
`entryS`, which is the body itself: `f` has no volatile parameter). -/
example {u : Nat} {sym : String} {d : FunctionDecl} {body : FunctionBody}
    (hdef : (srcL [dblUnit]).funDefIn u sym = some (d, body)) {m m' : C.Mem} {stk : List C.Frame}
    {vs : List C.Val} {a' : C.Act} {bs : List C.BlockId}
    (hm : Progress.MemOKAt ⟨true, true, false⟩ (srcL [dblUnit]) m [] stk)
    (hb : C.BindParams (srcL [dblUnit]) (C.Act.start u d body) m body.params.toList vs a' m' bs) :
    Progress.SInvAt ⟨true, true, false⟩ (srcL [dblUnit]) (.stmt body.body (.endBlock bs .stop) a' stk m') := by
  obtain ⟨P, hP⟩ := Progress.funDefIn_unit hdef
  obtain ⟨hd, hbd⟩ := Progress.funDefIn_mem hP hdef
  have hns := dblUnit_retInMem P (List.mem_of_getElem? hP) _ hd _ hbd
  rw [← (dblUnit_unitsAt (vo := true)).target, ← CStep.comps_of_unit hP] at hns
  have hnv : C.hasVolParam body = false := by
    have hPm := List.mem_of_getElem? hP
    simp only [List.mem_singleton] at hPm; subst hPm
    have hd' : d = dblFn := by simpa [dblUnit] using hd
    subst hd'
    simp only [dblFn, Option.some.injEq] at hbd; subst hbd
    rfl
  have := Progress.enter_fun dblUnit_unitsAt hdef hm hb hns
  rwa [Progress.entryS_of_noVol hnv] at this

/-- **The body of any activation of `dblUnit`** has the statement facts at
`vol := true` (`body_good`, which a `goto` needs). -/
example {a : C.Act} {m : C.Mem} (hact : Progress.ActOK (srcL [dblUnit]) a m)
    (hP : (srcL [dblUnit]).units[a.unit]? = some dblUnit) :
    Progress.GoodSAt ⟨true, true, false⟩ dblUnit a (Progress.pnames a.body) a.body.body :=
  (Progress.body_good dblUnit_unitsAt (by simp) hact hP).1

/-- And no `SInv` without the flag: `return 1.0;` is untyped at `false`. -/
example {a' : C.Act} (hu : a'.unit = 0) (hf : a'.fn = dblFn)
    (hb : a'.body = jumpBody (.block #[] #[.ret (some oneD)])) {k stk m} :
    ¬ Progress.SInv (srcL [dblUnit]) (.stmt (.block #[] #[.ret (some oneD)]) k a' stk m) := by
  rintro ⟨-, -, P, B, hP, ⟨h, -⟩, -⟩
  rw [hu] at hP; cases hP
  have he : Progress.ctxOf dblUnit a' = Progress.ctxOf dblUnit dblAct := by
    simp [Progress.ctxOf, hb, dblAct]
  rw [he, hf] at h; revert h; decide +kernel

/-- The floating constant `1.0` has the expression facts. -/
example : Progress.GE (srcL [dblUnit]) dblAct oneD := .floatConst (fk := .double) rfl rfl rfl

/-- `f`'s returning state has the result type facts: `double` has an ABI
value, and is no structure or union. -/
example : C.noAbiTy (srcL [dblUnit]).target dblFn.type.ret.ty = false ∧
    ∀ c, dblFn.type.ret.ty ≠ .composite c :=
  ⟨rfl, fun c h => by cases h⟩

/-- A `double` crosses the ABI boundary at `true`, to its floating IR
type, and not at `false`. -/
example  {es : Array EnumInfo}{f : C.FFmt} (hf : C.fltFmt Target.x86_64_linux .double = some f) :
    AbiTyRAt es true Target.x86_64_linux (.float .double) (.flt f) :=
  ⟨by simp [Compile.Lower.styOf?, hf], rfl⟩

example  {es : Array EnumInfo}{t : IR.Sty} : ¬ AbiTyR es Target.x86_64_linux (.float .double) t := fun h => by
  simp [AbiTyRAt, Compile.Lower.styOf?] at h

/-- On a target where `long double` has the format of a `double`, the
lowering gives it the floating IR type of its storage (`styOf?`), but it
does not cross the ABI boundary (`C.abiFmt`, `C.noAbiTy`): no IR type
relates to it. -/
example  {es : Array EnumInfo}: Compile.Lower.styOf? es Target.x86_64_linux_ldbl64 (.float .longDouble) true =
    (C.fltFmt Target.x86_64_linux_ldbl64 .double).map IR.Sty.flt := rfl

example  {es : Array EnumInfo}{t : IR.Sty} : ¬ AbiTyRAt es true Target.x86_64_linux_ldbl64 (.float .longDouble) t :=
  fun h => absurd h.2 (by decide)

/-- A `double` result relates to its floating IR type at `true`, not at
`false`. -/
example  {es : Array EnumInfo}{f : C.FFmt} (hf : C.fltFmt Target.x86_64_linux .double = some f) :
    RetTyRAt es true Target.x86_64_linux dblTy (some (.flt f)) :=
  .inr ⟨_, rfl, by simp [Compile.Lower.styOf?, dblTy, QualType.ty, hf], rfl⟩

example  {es : Array EnumInfo}{rt' : Option IR.Sty} : ¬ RetTyR es Target.x86_64_linux dblTy rt' := by
  rintro (⟨h, -⟩ | ⟨t, -, h, -⟩)
  · cases h
  · simp [Compile.Lower.styOf?, dblTy, QualType.ty] at h

/-- **A pending external call with a floating result** is a frame at
`true`, its result type related to the floating IR type. -/
example {EM : EMatch} {ps : List Program} {us : List Lc.Unit} {f args hist e c k a dst K a'} {fm : C.FFmt}
    (hf : C.fltFmt Target.x86_64_linux .double = some fm) (hs : SuspRAt EM ps us true e c k a dst K a') :
    FrameRAt EM ps us true (.pending f args hist dblTy e c k a) (.pending f args hist ((some (.flt fm)).map (abiOf dblTy.ty)) dst K a') :=
  .pending hs (.inr ⟨_, rfl, by simp [Compile.Lower.styOf?, dblTy, QualType.ty, hf], rfl⟩)

/-- **The returning state of `f`** has `SInvAt ⟨true, vo, false⟩` with its memory's
facts: its result type `double` passes the return clause. -/
example {vo : Bool} {v : C.Val} {m : C.Mem} (hm : Progress.MemOKAt ⟨true, vo, false⟩ (srcL [dblUnit]) m [] []) :
    Progress.SInvAt ⟨true, vo, false⟩ (srcL [dblUnit]) (.ret v .stop dblAct [] m) :=
  ⟨hm, .inl ⟨rfl, (fun c h => by cases h), rfl⟩⟩

/-- A parameter `x` of declared type `t`, passed as `inc`. -/
def param (inc t : QualType) : Param := { incoming := inc, var := { name := "x", type := t, align := 8, loc := pos0 } }

/-- `ParamOK` refuses a K&R `float` parameter passed as a `double`. -/
example {T cs es slotOf decls st} :
    ¬ ParamOK T cs es slotOf decls (param dblTy (.mk (.float .float) {} none)) st :=
  fun h => by have := h.2.2.2 .double .float rfl rfl; cases this

/-- And admits a `double` parameter passed as a `double`, bound to a
slot of the floating IR type: its slot, of the size, alignment and
access of a `double`. -/
example {fm : C.FFmt} (ha : C.accessOf Target.x86_64_linux #[] dblTy = some (Cfg.chunkOf (.flt fm), 8)) :
    ParamOK Target.x86_64_linux #[] #[] (fun n => if n = "x" then some 0 else none)
      [{ id := 0, size := 8, align := 8, type := dblTy }] (param dblTy dblTy) (0, .flt fm) := by
  refine ⟨rfl, fun _ => rfl, ⟨_, rfl, rfl, rfl, ⟨_, ha, .inl rfl⟩, rfl⟩, ?_⟩
  intro fk₁ fk₂ h₁ h₂
  simp only [param, dblTy, QualType.ty, CType.nonAtomic] at h₁ h₂
  cases h₁; cases h₂; rfl

/-- Its access hypothesis holds: a `double` is read and written by the
chunk of its floating IR type. -/
example : ∃ fm, C.fltFmt Target.x86_64_linux .double = some fm ∧
    C.accessOf Target.x86_64_linux #[] dblTy = some (Cfg.chunkOf (.flt fm), 8) := ⟨_, rfl, rfl⟩

/- The intake at the flag refuses a K&R definition with a `float`
parameter, whose argument C converts at entry (C17 6.9.1p10,
`C.BindParams.consFlt`): a static or external one for that parameter
alone (passed as a `double`; a definition without a prototype is
admitted at any linkage); and admits a prototyped `float` parameter, and
a static or external K&R definition with a `double` one, which comes in
as itself (the static one also with a direct call passing it a `float`,
promoted to `double`, 6.5.2.2p6). -/
#guard StepAtTests.lowersAt "int f(x) float x; { return 0; }" = some (false, false)
#guard StepAtTests.rejectsAt "int f(x) float x; { return 0; }" = some #["slice.function"]
#guard StepAtTests.lowersAt "int f(x) double x; { return 0; }" = some (true, false)
#guard StepAtTests.lowersAt "static int f(x) float x; { return 0; }" = some (false, false)
#guard StepAtTests.rejectsAt "static int f(x) float x; { return 0; }" = some #["slice.function"]
#guard StepAtTests.lowersAt "int f(float x) { return 0; }" = some (true, false)
#guard StepAtTests.lowersAt "static int f(x) double x; { return 0; }" = some (true, false)
#guard StepAtTests.lowersAt "static double f(x) double x; { return x; } double g(float x) { return f(x); }" =
  some (true, false)

/-- The lowered signatures at the flag of a unit's definitions (their
parameters and result). -/
def knrSigsAt (src : String) : Option (List (List IR.Sty × Option IR.Sty)) :=
  match parse src with
  | .ok p => match lowerAt true p with
    | .ok U => some (U.funcs.map fun fn => (fn.sig.params, fn.sig.ret))
    | .error _ => none
  | .error _ => none

/-- The calls of a statement: each one's direct callee's name (`none`
for an indirect call), signature (its parameters and result) and
arguments' types. -/
def knrCalls : Lc.Stmt → List (Option String × (List IR.Sty × Option IR.Sty) × List IR.Sty)
  | .instr (.call _ f sig args) =>
    [((match f with | .direct r => some r.name | .indirect _ => none), (sig.params, sig.ret), args.map (·.1))]
  | .seq a b | .ite _ a b => knrCalls a ++ knrCalls b
  | .block b | .loop b | .scope _ b | .label _ b | .case _ _ _ b | .dflt _ b | .switch _ b => knrCalls b
  | _ => []

/-- The calls in function `f` of a unit lowered at the flag. -/
def knrCallsAt (src f : String) : Option (List (Option String × (List IR.Sty × Option IR.Sty) × List IR.Sty)) :=
  match parse src with
  | .ok p => match lowerAt true p with
    | .ok U => (U.funcs.find? (·.name.name == f)).map (knrCalls ·.body)
    | .error _ => none
  | .error _ => none

/-- The temporary an expression reads, if it is one. -/
def knrTempOf {t : IR.Sty} : IR.Expr t → Option Nat
  | .temp x => some x.idx
  | _ => none

/-- The loads of a statement from a slot (the slot and the temporary
written), its `float`-to-`double` conversions (`fconv`: the temporary
read, if one, and the one written), and the temporaries its calls pass
(`none` for an argument that is no temporary). -/
def knrFlow : Lc.Stmt → List (Nat × Nat) × List (Option Nat × Nat) × List (List (Option Nat))
  | .instr (.load x (.slot s) _ _) => ([(s, x.idx)], [], [])
  | .instr (.fconv (f := f) (f' := f') x a) =>
    ([], if f == .f32 && f' == .f64 then [(knrTempOf a, x.idx)] else [], [])
  | .instr (.call _ _ _ args) => ([], [], [args.map fun e => knrTempOf e.2])
  | .seq a b | .ite _ a b =>
    let (l, c, d) := knrFlow a; let (l', c', d') := knrFlow b; (l ++ l', c ++ c', d ++ d')
  | .block b | .loop b | .scope _ b | .label _ b | .case _ _ _ b | .dflt _ b | .switch _ b => knrFlow b
  | _ => ([], [], [])

/-- Whether function `f` of a unit lowered at the flag passes, as the one
argument of its one call, the `float`-to-`double` conversion of a value
loaded from its first parameter's slot. -/
def knrPromotedAt (src f : String) : Bool :=
  match parse src with
  | .ok p => match lowerAt true p with
    | .ok U => match U.funcs.find? (·.name.name == f) with
      | some fn =>
        let (ls, cs, calls) := knrFlow fn.body
        match calls, fn.params with
        | [[some i]], (s0, _) :: _ =>
          cs.any fun (src, dst) => dst == i && match src with
            | some j => ls.any fun (s, t) => s == s0 && t == j
            | none => false
        | _, _ => false
      | none => false
    | .error _ => false
  | .error _ => false

/- The K&R `double` definition is lowered at `double` (`.flt .f64`),
parameter and result, as the call passing a promoted `float` is: `g`'s
call of `f` has the signature `(double) -> double` and passes a `double`
(the promoted `float`, C17 6.5.2.2p6), the result of converting `x`
(`knrPromotedAt`: loaded from `x`'s slot and converted; a constant, or
another `float` local, fails it). -/
#guard knrSigsAt "static double f(x) double x; { return x; } double g(float x) { return f(x); }" =
  some [([.flt .f64], some (.flt .f64)), ([.flt .f32], some (.flt .f64))]
#guard knrCallsAt "static double f(x) double x; { return x; } double g(float x) { return f(x); }" "g" =
  some [(some "f", ([.flt .f64], some (.flt .f64)), [.flt .f64])]
#guard knrPromotedAt "static double f(x) double x; { return x; } double g(float x) { return f(x); }" "g"
#guard !knrPromotedAt "static double f(x) double x; { return x; } double g(float x) { return f(1.0); }" "g"
#guard !knrPromotedAt "static double f(x) double x; { return x; } double g(float x) { float y = 1.0f; return f(y); }" "g"

/- The SSE bound of a static K&R definition and its direct call: eight
`double` parameters are admitted and lowered at the flag; nine get
`bounds.params` at the definition and at the call. -/
#guard StepAtTests.rejectsAt ("static double f(" ++ ",".intercalate ((List.range 8).map (s!"a{·}")) ++ ") " ++
  String.join ((List.range 8).map (s!"double a{·}; ")) ++ "{ return a7; } double g(double x) { return f(" ++
  ",".intercalate ((List.range 8).map fun _ => "x") ++ "); }") = some #[]
#guard StepAtTests.lowersAt ("static double f(" ++ ",".intercalate ((List.range 8).map (s!"a{·}")) ++ ") " ++
  String.join ((List.range 8).map (s!"double a{·}; ")) ++ "{ return a7; } double g(double x) { return f(" ++
  ",".intercalate ((List.range 8).map fun _ => "x") ++ "); }") = some (true, false)
#guard StepAtTests.rejectsAt ("static double f(" ++ ",".intercalate ((List.range 9).map (s!"a{·}")) ++ ") " ++
  String.join ((List.range 9).map (s!"double a{·}; ")) ++ "{ return a8; }\ndouble g(double x) { return f(" ++
  ",".intercalate ((List.range 9).map fun _ => "x") ++ "); }") = some #["bounds.params", "bounds.params"]

/-- The intake's refusals at the flag, each with its line. -/
def rejectLinesAt (src : String) : Option (Array (String × Option Nat)) :=
  match parse src with
  | .ok p => some ((sourceRejectionsAt true p).map fun r => (r.id, r.loc.map (·.line)))
  | .error _ => none

/- The nine-SSE refusals are one at the definition (line 1) and one at
the call (line 2). -/
#guard (rejectLinesAt ("static double f(" ++ ",".intercalate ((List.range 9).map (s!"a{·}")) ++ ") " ++
  String.join ((List.range 9).map (s!"double a{·}; ")) ++ "{ return a8; }\ndouble g(double x) { return f(" ++
  ",".intercalate ((List.range 9).map fun _ => "x") ++ "); }")).map (·.qsort (fun a b => a.2.getD 0 < b.2.getD 0)) =
  some #[("bounds.params", some 1), ("bounds.params", some 2)]

/-! ### The definitions' facts at the flag -/

/-- `f` lowers at the flag. -/
theorem dblFn_lowers : ∃ fn, Compile.Lower.func Target.x86_64_linux dblUnit.view dblFn
    (jumpBody (.block #[] #[.ret (some oneD)])) true = .ok fn := by
  have hok : (Compile.Lower.func Target.x86_64_linux dblUnit.view dblFn
      (jumpBody (.block #[] #[.ret (some oneD)])) true).isOk = true := by decide +kernel
  cases h : Compile.Lower.func Target.x86_64_linux dblUnit.view dblFn (jumpBody (.block #[] #[.ret (some oneD)])) true with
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
    refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
    have hp : fn.params = [] := List.eq_nil_of_length_eq_zero (by rw [SF.params_length hf]; rfl)
    exact ⟨by rw [hp]; exact .nil, ⟨by rw [hp]; exact .nil, fun a ha => slotsOK_of_func hf ha⟩,
      fun p hp => by simp [jumpBody] at hp, by decide,
      by rw [Lc.Func.abiParams, Lc.Func.paramTys, func_resParam hf (by decide), hp]; rfl, (fun _ h => nomatch h),
      fun p hp => by simp [jumpBody] at hp, func_resParam hf (by decide)⟩

/-- So `f` and its lowering at the flag are `DefOKAt true`. -/
example : ∃ fn, Compile.Lower.func Target.x86_64_linux dblUnit.view dblFn (jumpBody (.block #[] #[.ret (some oneD)])) true =
    .ok fn ∧ DefOKAt true dblUnit dblFn (jumpBody (.block #[] #[.ret (some oneD)])) fn := by
  obtain ⟨fn, hf⟩ := dblFn_lowers
  refine ⟨fn, hf, (dblUnit_defsOKAt 0 dblFn.symbol dblUnit dblFn _ fn rfl ?_ hf).1 (by decide)⟩
  simp [C.Linked.funDefIn, dblUnit, dblFn]

/-! ### A definition with a floating parameter -/

/-- The parameter `double x`. -/
def xParam : Param := param dblTy dblTy

/-- The body of `double g(double x) { return 1.0; }`. -/
def gBody : FunctionBody := { params := #[xParam], locals := #[], body := .block #[] #[.ret (some oneD)] }

/-- `double g(double x) { return 1.0; }`. -/
def gFn : FunctionDecl :=
  { constFn with name := "g", symbol := "g", type := FunType.mk dblTy [dblTy] false true, body := some gBody }

/-- Its unit. -/
def gUnit : Program := { (default : Program) with functions := #[gFn] }

/-- `g` lowers at the flag, its parameter to slot 0 of the floating IR
type of a `double`, an object of 8 bytes. -/
theorem gFn_lowers : ∃ fn, Compile.Lower.func Target.x86_64_linux gUnit.view gFn gBody true = .ok fn ∧
    fn.params = [(0, .flt .f64)] ∧ fn.slots = [{ id := 0, size := 8, align := 8, type := dblTy }] := by
  have hok : (match Compile.Lower.func Target.x86_64_linux gUnit.view gFn gBody true with
      | .ok fn => fn.params == [(0, .flt .f64)] && fn.slots == [{ id := 0, size := 8, align := 8, type := dblTy }]
      | .error _ => false) = true := by decide +kernel
  cases h : Compile.Lower.func Target.x86_64_linux gUnit.view gFn gBody true with
  | ok fn =>
    rw [h] at hok
    simp only [Bool.and_eq_true, beq_iff_eq] at hok
    exact ⟨fn, rfl, hok.1, hok.2⟩
  | error e => rw [h] at hok; cases hok

/-- **`DefsOKAt true` of a definition with a floating parameter**: the
incoming `double` crosses the ABI boundary as the lowered parameter's
floating IR type (`DefOKAt.abi`, `AbiTyRAt true`), and the parameter is
bound to its floating slot (`EntryOK.params`, `ParamOK`). -/
theorem gUnit_defsOKAt : DefsOKAt true [gUnit] := by
  intro u sym P d body fn hP hdef hf
  obtain ⟨hmem, hb⟩ := Progress.funDefIn_mem (L := srcL [gUnit]) hP hdef
  cases u with
  | succ u => simp at hP
  | zero =>
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hP; subst hP
    have hd : d = gFn := by simpa [gUnit] using hmem
    subst hd
    have hbody : body = gBody := by simp only [gFn, Option.some.injEq] at hb; exact hb.symm
    subst hbody
    obtain ⟨fn', hf', hp, hsl⟩ := gFn_lowers
    rw [hf] at hf'; cases hf'
    refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
    refine ⟨?_, ⟨?_, fun a ha => slotsOK_of_func hf ha⟩, ?_, ?_, ?_, ?_, ?_, func_resParam hf (by decide)⟩
    · rw [hp]; exact .cons ⟨rfl, rfl⟩ .nil
    · rw [hp]
      refine .cons ⟨rfl, fun _ => rfl, ⟨_, by rw [hsl]; rfl, rfl, rfl, ⟨_, rfl, .inl rfl⟩, rfl⟩, ?_⟩ .nil
      intro fk₁ fk₂ h₁ h₂
      simp only [xParam, param, dblTy, QualType.ty, CType.nonAtomic] at h₁ h₂
      cases h₁; cases h₂; rfl
    · intro p hp n hn
      simp only [gBody, List.mem_singleton] at hp
      subst hp
      cases hn; decide
    · -- `g` is covered: a `double` parameter and result are in the ABI
      -- relation's domain.
      decide
    · -- Its `double` parameter is read from the ABI unmarked.
      rw [Lc.Func.abiParams, Lc.Func.paramTys, func_resParam hf (by decide), hp, sigOf?_fnParams (func_inv hf (by decide)).2.1]; rfl
    · exact fun _ h => nomatch h
    · -- Its `double` parameter has no volatile bit.
      intro p hp
      simp only [gBody, List.mem_singleton] at hp
      subst hp
      exact C.VolFree.noVolTy_nil (fun _ => False) (fun _ _ h => h.elim) rfl
        (by simp [xParam, param, dblTy, C.topComps])

/-! ### A call with a floating argument and result -/

/-- `double g(double)`, a function type. -/
def gTy : FunType := .mk dblTy [dblTy] false true

/-- The call `g(1.0)`. -/
def gCall : Ast.Expr :=
  .mk (.call (.mk (.var (.global "g")) (.mk (.function gTy) {} none) .lvalue pos0) #[oneD] gTy false) dblTy .rvalue pos0

/-- **A call passing and returning a `double`** has the expression facts
of the progress invariant (`NodeOK`'s call, `noAbiTy` of `double`
being `false`), in an activation of `g`'s unit, where `g` resolves. -/
example {a : C.Act} (ha : a.unit = 0) : Progress.GE (srcL [gUnit]) a gCall := by
  refine .node rfl (.inr (.inl ⟨_, _, _, _, rfl, ?_, ?_, rfl, (fun _ h => by cases h), fun x hx => by
    simp only [Array.toList, List.mem_singleton] at hx; subst hx; exact ⟨rfl, rfl⟩⟩)) ?_ (fun e h => by cases h)
    nofun
  · intro x hx; simp only [List.mem_singleton] at hx; subst hx; rfl
  · intro x hx c hc; simp only [List.mem_singleton] at hx; subst hx; cases hc
  · intro e he
    simp only [List.mem_cons, Array.toList, List.mem_singleton] at he
    rcases he with rfl | rfl | he
    · exact .globalVar (by rw [ha]; decide)
    · exact .floatConst (fk := .double) rfl rfl rfl
    · cases he

/-- The suspended call, its operands evaluated: a runtime expression
with the facts (`GR.op`). -/
example {a : C.Act} {vf vx : C.Val} {fp₁ fp₂ : C.Footprint} :
    Progress.GR (srcL [gUnit]) a
      (.op (.call (.mk (.var (.global "g")) (.mk (.function gTy) {} none) .lvalue pos0) #[oneD] gTy false) dblTy
        [.val vf fp₁, .val vx fp₂]) := by
  refine .op (.inr (.inl ⟨_, _, _, _, rfl, ?_, ?_, rfl, (fun _ h => by cases h), fun x hx => by
    simp only [Array.toList, List.mem_singleton] at hx; subst hx; exact ⟨rfl, rfl⟩⟩)) (fun e h => by cases h) ?_ (fun _ _ h => by cases h)
    nofun
  · intro x hx; simp only [Array.toList, List.mem_singleton] at hx; subst hx; rfl
  · intro x hx c hc; simp only [Array.toList, List.mem_singleton] at hx; subst hx; cases hc
  · intro k hk; simp only [List.mem_cons, List.mem_singleton] at hk
    rcases hk with rfl | rfl | hk
    · exact .val
    · exact .val
    · cases hk

end VerifiedCC.Proof.Lower.SInvAtTests
