/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.Rel
import VerifiedCC.IR.Lc.LowerTests

/-!
# The third flip's local intake, on two units (c-2a-iii-2d-2d)

The third flip (TRUSTED, after 2d) admits volatile parameters and
automatic objects. Its rules R1 to R4 (the c-2a-iii-2d
design): R1 admits a parameter or automatic object with a volatile
part exactly when `Slice.checkObjTyV` admits the type (`Slice.volObjTy`),
R2 refuses `const volatile`, R3 is the initialisers' (not restated here),
and R4 asks an automatic object with a volatile part to be initialised
at its declaration (`Slice.stmtInits`). `checkLocalFlip` restates R1, R2
and R4 locally, in place of `Slice.checkLocal`'s `slice.volatile`
refusal, and keeps every other refusal of `Slice.checkLocal` (alignment,
explicit register variables, range temporaries).

The two units the third flip's non-vacuity instance is about are
`int f(volatile int x) { volatile int y = x; return y; }` (`fUnit`) and
`int g(void) { volatile int a[2] = {1, 2}; return a[1]; }` (`gUnit`).
They are hand-built fixtures; `parsedObjs` checks that their parameters',
locals' and initialised objects' projections (names, types, received
types, alignments, `notRegisterable`, explicit registers, the
initialised names) are the frontend's (`parse`), and `onParsed` runs the
checks below on the parsed units themselves.

* both are typed at `vol := true` and not at `false`
  (`Typed.checkAt true _ false true`);
* today's slice refuses each of their objects with `slice.volatile`
  (`volRefused`), and `checkLocalFlip` admits them; it refuses the R1,
  R2 (scalar and array), N2 and R4 controls, each of which today's check
  refuses with `slice.volatile` alone (`onlyVolRefusals`), and the
  alignment, explicit register and range-temporary controls;
* both have the facts the Lower proof assumes of their
  objects: `AutoVolOK` and `ObjsVolOK`.
-/

namespace VerifiedCC.Proof.Lower.LocalFlipTests

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.Frontend VerifiedCC.Proof.Lower
open VerifiedCC.IR.Lc.LowerTests (pos0 intTy constFn parse)

/-- The qualifiers of an array type's innermost element (of any other
type, its own). -/
def leafQuals : QualType → Quals
  | .mk (.array e _) _ _ => leafQuals e
  | .mk _ q _ => q

/-- **The flip's local check** (R1, R2, R4, N2), at the floats flag `fl`
(`Slice.checkLocal`'s; `true` by default, as `onParsed`'s typing): every
refusal `Slice.checkLocal` makes of an object of `b`, if any, is
`slice.volatile`, and an object with a volatile part has a type of the
slice's volatile objects (R1), with no `const` at any level (R2:
`Slice.volObjTy` admits `const`; `AutoVolTy` does not), with `volatile`
on its innermost element (N2: `volObjTy` admits a `volatile`-qualified
array of plain `int`; `AutoVolTy` does not), and is a parameter or
initialised at its declaration (R4). -/
def checkLocalFlip (es : Array EnumInfo) (fn : String) (b : FunctionBody) (fl : Bool := true) : Bool :=
  (b.params.toList.map (·.var) ++ b.locals.toList).all fun v =>
    (Slice.checkLocal es fn v fl).rejections.all (·.id == "slice.volatile") &&
    (!C.hasVolatile v.type ||
      Slice.volObjTy v.type && !(C.arrayQuals v.type).const && !v.type.quals.const && (leafQuals v.type).volatile &&
        (b.params.toList.any (·.var.name == v.name) || (Slice.stmtInits b.body).contains v.name))

/-- For each parameter and local of `b`, in order: today's check (at the
floats flag `fl`) refuses it with `slice.volatile`. -/
def volRefused (es : Array EnumInfo) (fn : String) (b : FunctionBody) (fl : Bool := true) : List Bool :=
  (b.params.toList.map (·.var) ++ b.locals.toList).map fun v =>
    (Slice.checkLocal es fn v fl).rejections.any (·.id == "slice.volatile")

/-- Today's check (at `fl`) refuses each object of `b` with a volatile
part with exactly `slice.volatile`, and the others not at all: so a
control on `b` that `checkLocalFlip` refuses is refused by a flip rule,
not by another of `Slice.checkLocal`'s refusals, and today's
`slice.volatile` refusal of it is still there. -/
def onlyVolRefusals (es : Array EnumInfo) (fn : String) (b : FunctionBody) (fl : Bool := true) : Bool :=
  (b.params.toList.map (·.var) ++ b.locals.toList).all fun v =>
    (Slice.checkLocal es fn v fl).rejections.toList.map (·.id) == if C.hasVolatile v.type then ["slice.volatile"] else []

def vq : Quals := { volatile := true }
def vInt : QualType := .mk (.int .int) vq none
def vArr : QualType := .mk (.array vInt (.fixed 2)) {} none

def lvx (x : String) (t : QualType) : Ast.Expr := .mk (.var (.local x)) t .lvalue pos0
def rd (x : String) : Ast.Expr := .mk (.conv .lvalue (lvx x vInt) false false []) intTy .rvalue pos0
def ic (n : Int) : Ast.Expr := .mk (.intConst n) intTy .rvalue pos0

/-! ### `f` -/

def px : Param := { var := { name := "x", source := "x", type := vInt, align := 4, loc := pos0 }, incoming := vInt }
def ly : LocalVar := { name := "y", source := "y", type := vInt, align := 4, loc := pos0 }
def fBody : FunctionBody :=
  { params := #[px], locals := #[ly],
    body := .block #["y"] #[.init "y" #[.store #[] (rd "x")], .ret (some (rd "y"))] }
def fFn : FunctionDecl := { constFn with type := .mk intTy [intTy] false true, body := some fBody }
def fUnit : Program := { (default : Program) with functions := #[fFn] }

/-! ### `g` -/

def la : LocalVar := { name := "a", source := "a", type := vArr, align := 4, loc := pos0, notRegisterable := true }
def vPtr : QualType := .mk (.pointer vInt) {} none
/-- `a[1]`: `*(a + 1)`, the array decayed. -/
def a1 : Ast.Expr :=
  .mk (.deref (.mk (.ptrAdd (.mk (.conv .arrayDecay (lvx "a" vArr) false false []) vPtr .rvalue pos0) (ic 1) 4 false)
    vPtr .rvalue pos0) true) vInt .lvalue pos0
def gBody : FunctionBody :=
  { params := #[], locals := #[la],
    body := .block #["a"] #[.init "a" #[.store #[.element 0] (ic 1), .store #[.element 1] (ic 2)],
      .ret (some (.mk (.conv .lvalue a1 false false []) intTy .rvalue pos0))] }
def gFn : FunctionDecl := { constFn with name := "g", symbol := "g", body := some gBody }
def gUnit : Program := { (default : Program) with functions := #[gFn] }

/-! ### Typed at `vol := true` only -/

theorem fUnit_checkAt : (Typed.checkAt true fUnit false true, Typed.checkAt true fUnit false false) = (true, false) := by
  decide +kernel
theorem gUnit_checkAt : (Typed.checkAt true gUnit false true, Typed.checkAt true gUnit false false) = (true, false) := by
  decide +kernel

/-! ### Refused today, admitted by the flip's check -/

example : volRefused #[] "f" fBody = [true, true] ∧ checkLocalFlip #[] "f" fBody = true := by decide +kernel
example : volRefused #[] "g" gBody = [true] ∧ checkLocalFlip #[] "g" gBody = true := by decide +kernel

/-- The same on the frontend's own elaboration of the two sources
(`parse`), positions included: each object refused today with
`slice.volatile`, admitted by the flip's check, typed at `vol := true`
only. -/
def onParsed (src fn : String) : Option (List Bool × Bool × Bool × Bool) :=
  match parse src with
  | .ok p => (p.functions.toList.find? (·.symbol == fn)).bind fun d => d.body.map fun b =>
      (volRefused p.enums fn b, checkLocalFlip p.enums fn b, Typed.checkAt true p false true, Typed.checkAt true p false false)
  | .error _ => none
#guard onParsed "int f(volatile int x) { volatile int y = x; return y; }" "f" = some ([true, true], true, true, false)
#guard onParsed "int g(void) { volatile int a[2] = {1, 2}; return a[1]; }" "g" = some ([true], true, true, false)

/-- The projections of a body's objects the checks and the invariant
proofs below read: each parameter's name, type, received type, alignment
and explicit register, each local's name, type, alignment,
`notRegisterable` and explicit register, and the names the body
initialises at their declarations. -/
def objsOf (b : FunctionBody) :=
  (b.params.toList.map fun p => (p.var.name, p.var.type, p.incoming, p.var.align, p.var.asmRegister),
   b.locals.toList.map fun v => (v.name, v.type, v.align, v.notRegisterable, v.asmRegister),
   Slice.stmtInits b.body)

/-- The hand-built bodies agree with the frontend's on `objsOf`. -/
def parsedObjs (src fn : String) (b : FunctionBody) : Bool :=
  match parse src with
  | .ok p => match (p.functions.toList.find? (·.symbol == fn)).bind (·.body) with
    | some b' => objsOf b' == objsOf b
    | none => false
  | .error _ => false
#guard parsedObjs "int f(volatile int x) { volatile int y = x; return y; }" "f" fBody
#guard parsedObjs "int g(void) { volatile int a[2] = {1, 2}; return a[1]; }" "g" gBody

/-- R4: `g` without its initialiser (the frontend's empty `.init` node) is
refused ... -/
example : onlyVolRefusals #[] "g" { gBody with body := .block #["a"] #[.init "a" #[], .ret (some (ic 0))] } ∧
    checkLocalFlip #[] "g" { gBody with body := .block #["a"] #[.init "a" #[], .ret (some (ic 0))] } = false := by
  decide +kernel
/-- ... and R2: a `const volatile int` local, initialised ... -/
example : onlyVolRefusals #[] "f" { fBody with locals := #[{ ly with type := .mk (.int .int) { const := true, volatile := true } none }] } ∧
    checkLocalFlip #[] "f"
    { fBody with locals := #[{ ly with type := .mk (.int .int) { const := true, volatile := true } none }] } = false := by
  decide +kernel
/-- ... and an array of `const volatile int`, initialised (the qualifier
on the element type only) ... -/
example : onlyVolRefusals #[] "g"
      { gBody with locals := #[{ la with type := .mk (.array (.mk (.int .int) { const := true, volatile := true } none) (.fixed 2)) {} none }] } ∧
    checkLocalFlip #[] "g"
      { gBody with locals := #[{ la with type := .mk (.array (.mk (.int .int) { const := true, volatile := true } none) (.fixed 2)) {} none }] } = false := by
  decide +kernel
/-- ... and the refusals other than `slice.volatile` stay: a volatile
local at an alignment the slice refuses ... -/
example : checkLocalFlip #[] "f" { fBody with locals := #[{ ly with align := 16 }] } = false := by decide +kernel
/-- ... and an explicit register variable. -/
example : checkLocalFlip #[] "f" { fBody with locals := #[{ ly with asmRegister := some "rbx" }] } = false := by
  decide +kernel
/-- R1: a volatile `_Bool` parameter is outside the slice's volatile objects. -/
example : onlyVolRefusals #[] "f" { fBody with params := #[{ px with var := { px.var with type := .mk (.int .bool) vq none, align := 1 } }] } ∧
    checkLocalFlip #[] "f" { fBody with params := #[{ px with var := { px.var with type := .mk (.int .bool) vq none, align := 1 } }] } = false := by
  decide +kernel
/-- N2: an initialised array that is `volatile` while its elements are
plain `int` (not the frontend's shape, which puts `volatile` on the
element) is refused. -/
example : onlyVolRefusals #[] "g" { gBody with locals := #[{ la with type := .mk (.array intTy (.fixed 2)) vq none }] } ∧
    checkLocalFlip #[] "g" { gBody with locals := #[{ la with type := .mk (.array intTy (.fixed 2)) vq none }] } = false := by
  decide +kernel
/-- The floats flag reaches `Slice.checkLocal`: `f` with a plain `double`
local is admitted at `true` and refused at `false` (`slice.float`). -/
example : (checkLocalFlip #[] "f" { fBody with locals := #[ly, { name := "d", source := "d", type := .mk (.float .double) {} none, align := 8, loc := pos0 }] } true,
    checkLocalFlip #[] "f" { fBody with locals := #[ly, { name := "d", source := "d", type := .mk (.float .double) {} none, align := 8, loc := pos0 }] } false) =
    (true, false) := by
  decide +kernel

-- The K&R boundary of the received type: for `void f(p) volatile int p;
-- { }` the frontend gives the parameter object the type `volatile int`
-- and the received type unqualified `int` (`ProgressVolTests`,
-- `volParam_not_incomingOK`), while a prototyped definition receives
-- `volatile int` (`parsedObjs`).
#guard (match parse "void f(p) volatile int p; { }" with
  | .ok p => (p.functions.toList.find? (fun (d : FunctionDecl) => d.symbol == "f")).bind (·.body) |>.map fun b =>
      b.params.toList.map fun q => (q.var.type, q.incoming)
  | .error _ => none) =
  some [(vInt, intTy)]
-- ... and such a K&R parameter's declared type is refused today by the
-- separate check of K&R parameter types too (`Slice.checkSigTy`), at
-- both flags, besides `slice.volatile`.
#guard [false, true].map (fun fl => (Slice.checkSigTy #[] pos0 "p" vInt fl).rejections.isEmpty) = [false, false]

/-- `slice.range` stays: a (plain) GNU range temporary is refused. -/
example : checkLocalFlip #[] "f"
    { fBody with locals := #[ly, { name := "__range.0", source := "", type := intTy, align := 4, loc := pos0 }] } = false := by
  decide +kernel

/-! ### `AutoVolOK` and `ObjsVolOK` -/

theorem autoVol_vInt : AutoVolTy vInt := by
  simp [AutoVolTy, vInt, vq, Frontend.Slice.sliceQualsAt, Frontend.Slice.intKindOk]
theorem autoVol_vArr : AutoVolTy vArr := by
  simp [AutoVolTy, vArr, vInt, vq, Frontend.Slice.sliceQualsAt, Frontend.Slice.intKindOk]

theorem fUnit_autoVolOK : AutoVolOK Target.x86_64_linux fUnit := by
  intro d hd b hb
  have hd' : d = fFn := by simpa [fUnit] using hd
  subst hd'; simp only [fFn, Option.some.injEq] at hb; subst hb
  refine ⟨fun v hv => .inr ?_, fun p hp _ => ?_, fun v hv _ => ?_⟩
  · simp [fBody] at hv; rcases hv with rfl | rfl <;> exact autoVol_vInt
  · simp [fBody] at hp; subst hp; exact ⟨_, _, _, rfl⟩
  · simp [fBody] at hv; subst hv; decide +kernel

theorem gUnit_autoVolOK : AutoVolOK Target.x86_64_linux gUnit := by
  intro d hd b hb
  have hd' : d = gFn := by simpa [gUnit] using hd
  subst hd'; simp only [gFn, Option.some.injEq] at hb; subst hb
  refine ⟨fun v hv => .inr ?_, fun p hp _ => by simp [gBody] at hp, fun v hv _ => ?_⟩
  · simp [gBody] at hv; subst hv; exact autoVol_vArr
  · simp [gBody] at hv; subst hv; decide +kernel

/-- **`ObjsVolOK` of a one-unit program** from its `AutoVolOK`, with its
bodies' objects of an admitted shape, path-typed and distinctly named. -/
theorem objsVolOK_one {P : Program} [Profiles [P]] (hA : AutoVolOK Target.x86_64_linux P)
    (hB : ∀ d ∈ P.functions.toList, ∀ b, d.body = some b →
      (∀ v ∈ bodyVars b, AutoVolTy v.type) ∧ StmtPT (srcL [P]) 0 b b.body ∧ ((bodyVars b).map (·.name)).Nodup) :
    ObjsVolOK [P] := by
  have hu : ∀ {u sym d body}, (srcL [P]).funDefIn u sym = some (d, body) →
      u = 0 ∧ d ∈ P.functions.toList ∧ d.body = some body := by
    intro u sym d body h
    obtain ⟨P', hP'⟩ := Progress.funDefIn_unit h
    have hu0 : u = 0 := by
      rcases u with _ | u
      · rfl
      · simp at hP'
    subst hu0
    have : P' = P := by simpa [srcL] using hP'.symm
    subst this
    exact ⟨rfl, Progress.funDefIn_mem hP' h⟩
  refine ⟨fun u sym d body h v hv => .inr ((hB d (hu h).2.1 body (hu h).2.2).1 v hv), fun u sym d body h => ?_,
    fun P' hP' => ?_, fun u sym d body h => (hB d (hu h).2.1 body (hu h).2.2).2.2⟩
  · obtain ⟨rfl, hd, hb⟩ := hu h; exact (hB d hd body hb).2.1
  · have : P' = P := by simpa [srcL] using hP'
    subst this; exact hA

instance : Profiles [fUnit] := { profile := fun _ => C.Profile.base }
instance : Profiles [gUnit] := { profile := fun _ => C.Profile.base }

theorem fUnit_objsVolOK : ObjsVolOK [fUnit] := objsVolOK_one fUnit_autoVolOK fun d hd b hb => by
  have hd' : d = fFn := by simpa [fUnit] using hd
  subst hd'; simp only [fFn, Option.some.injEq] at hb; subst hb
  refine ⟨fun v hv => ?_, ⟨?_, ?_⟩, by decide +kernel⟩
  · simp [bodyVars, fBody] at hv; rcases hv with rfl | rfl <;> exact autoVol_vInt
  · simp [fBody, rd, lvx, stmtMems, stmtArrMems, stmtListMems, stepArrMems, stepListMems, optMems, exprMems, nodeMems]
  · simp [fBody, rd, lvx, C.stmtRefs, C.stmtArrRefs, C.stmtListRefs, C.stepArrRefs, C.stepListRefs, C.optRefs,
      C.exprRefs, C.nodeRefs]

theorem gUnit_objsVolOK : ObjsVolOK [gUnit] := objsVolOK_one gUnit_autoVolOK fun d hd b hb => by
  have hd' : d = gFn := by simpa [gUnit] using hd
  subst hd'; simp only [gFn, Option.some.injEq] at hb; subst hb
  refine ⟨fun v hv => ?_, ⟨?_, ?_⟩, by decide +kernel⟩
  · simp [bodyVars, gBody] at hv; subst hv; exact autoVol_vArr
  · simp [gBody, a1, ic, lvx, stmtMems, stmtArrMems, stmtListMems, stepArrMems, stepListMems, optMems, exprMems, nodeMems]
  · simp [gBody, a1, ic, lvx, C.stmtRefs, C.stmtArrRefs, C.stmtListRefs, C.stepArrRefs, C.stepListRefs, C.optRefs,
      C.exprRefs, C.nodeRefs]

end VerifiedCC.Proof.Lower.LocalFlipTests
