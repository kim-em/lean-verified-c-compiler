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
refusal.

On the two units the third flip's non-vacuity instance is about,
`int f(volatile int x) { volatile int y = x; return y; }` (`fUnit`) and
`int g(void) { volatile int a[2] = {1, 2}; return a[1]; }` (`gUnit`),
written as the frontend elaborates them (`parse`; positions aside):

* both are typed at `vol := true` and not at `false`
  (`Typed.checkAt true _ false true`);
* today's slice refuses their objects (`Slice.checkLocal`) and
  `checkLocalFlip` admits them, and refuses the R2 and R4 controls;
* both have the facts the Lower proof assumes of them in place of
  `Progress.AutoNoVol`: `AutoVolOK` and `ObjsVolOK`.
-/

namespace VerifiedCC.Proof.Lower.LocalFlipTests

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.Frontend VerifiedCC.Proof.Lower
open VerifiedCC.IR.Lc.LowerTests (pos0 intTy constFn parse)

/-- **The flip's local check** (R1, R2, R4): an object with a volatile
part has a type of the slice's volatile objects (R1), with no `const`
at any level (R2: `Slice.volObjTy` admits `const`; `AutoVolTy` does not),
and is a parameter or initialised at its declaration (R4); the others
are `Slice.checkLocal`'s. -/
def checkLocalFlip (es : Array EnumInfo) (fn : String) (b : FunctionBody) : Bool :=
  (b.params.toList.map (·.var) ++ b.locals.toList).all fun v =>
    if C.hasVolatile v.type then
      Slice.volObjTy v.type && !(C.arrayQuals v.type).const && !v.type.quals.const &&
        (b.params.toList.any (·.var.name == v.name) || (Slice.stmtInits b.body).contains v.name)
    else (Slice.checkLocal es fn v).rejections.isEmpty

/-- Today's check refuses an object of `b` (`slice.volatile`). -/
def refusedNow (es : Array EnumInfo) (fn : String) (b : FunctionBody) : Bool :=
  (b.params.toList.map (·.var) ++ b.locals.toList).any fun v => !(Slice.checkLocal es fn v).rejections.isEmpty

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

example : refusedNow #[] "f" fBody = true ∧ checkLocalFlip #[] "f" fBody = true := by decide +kernel
example : refusedNow #[] "g" gBody = true ∧ checkLocalFlip #[] "g" gBody = true := by decide +kernel

/-- The same on the frontend's own elaboration of the two sources
(`parse`), positions included: refused today, admitted by the flip's
check, typed at `vol := true` only. -/
def onParsed (src fn : String) : Option (Bool × Bool × Bool × Bool) :=
  match parse src with
  | .ok p => (p.functions.toList.find? (·.symbol == fn)).bind fun d => d.body.map fun b =>
      (refusedNow p.enums fn b, checkLocalFlip p.enums fn b, Typed.checkAt true p false true, Typed.checkAt true p false false)
  | .error _ => none
#guard onParsed "int f(volatile int x) { volatile int y = x; return y; }" "f" = some (true, true, true, false)
#guard onParsed "int g(void) { volatile int a[2] = {1, 2}; return a[1]; }" "g" = some (true, true, true, false)

/-- R4: `g` without its initialiser is refused ... -/
example : checkLocalFlip #[] "g" { gBody with body := .block #["a"] #[.ret (some (ic 0))] } = false := by decide +kernel
/-- ... and R2: a `const volatile int` local, initialised. -/
example : checkLocalFlip #[] "f"
    { fBody with locals := #[{ ly with type := .mk (.int .int) { const := true, volatile := true } none }] } = false := by
  decide +kernel
/-- R1: a volatile `_Bool` parameter is outside the slice's volatile objects. -/
example : checkLocalFlip #[] "f" { fBody with params := #[{ px with var := { px.var with type := .mk (.int .bool) vq none } }] } = false := by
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
