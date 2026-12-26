/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.Total
import VerifiedCC.IR.Lc.LowerTestsVolatile

/-!
# The lowering's totality at `vol := true` (c-2a-iii-2e, c-2a-iii-2d)

The definition of

```c
volatile int v = 7;
int f(volatile int *p) { v = 3; *p = v; return *p; }
```

as the frontend elaborates it (written out here, locations dropped):
a store to and a load of a volatile global, and a store to and a load
through a pointer to volatile parameter. `Typed.func` accepts it at
`vol := true` and refuses it at `vol := false`, both by the kernel, and
`func_ok` at `vol := true` gives its lowering with `fn.check`, at either
value of the floats flag. Its volatile loads and stores are lowered
through `ldInstr`/`stInstr`'s `vload`/`vstore` branch.

The whole unit's totality (`unit_ok`) is not the test's: `Lower.global`
refuses a global with a volatile part until c-2c.
-/

namespace VerifiedCC.Proof.Lower.TotalVolTests

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.IR VerifiedCC.Compile
open VerifiedCC.IR.Lc.LowerTestsVolatile (acc)

def pos0 : SrcPos := ⟨"t.c", 0, 0, 0⟩
def intTy : QualType := .mk (.int .int) {} none
def vIntTy : QualType := .mk (.int .int) { volatile := true } none
def pvIntTy : QualType := .mk (.pointer vIntTy) {} none

def rv (n : ExprNode) (ty : QualType) : Expr := .mk n ty .rvalue pos0
def lv (n : ExprNode) (ty : QualType) : Expr := .mk n ty .lvalue pos0
/-- The volatile global `v`. -/
def gv : Expr := lv (.var (.global "v" none)) vIntTy
/-- `*p`, a volatile lvalue. -/
def dp : Expr := lv (.deref (rv (.conv .lvalue (lv (.var (.local "p")) pvIntTy) false false []) pvIntTy) false) vIntTy
/-- The value of the volatile lvalue `e` (a volatile load). -/
def rd (e : Expr) : Expr := rv (.conv .lvalue e false false []) intTy

def vBody : FunctionBody :=
  { params := #[{ var := { name := "p", source := "p", type := pvIntTy, align := 8, loc := pos0 }, incoming := pvIntTy }],
    locals := #[],
    body := .block #[] #[
      -- `v = 3;`
      .expr (rv (.assign gv (rv (.intConst 3) intTy)) intTy),
      -- `*p = v;`
      .expr (rv (.assign dp (rd gv)) intTy),
      -- `return *p;`
      .ret (some (rd dp))] }

def vF : FunctionDecl :=
  { name := "f", symbol := "f", type := .mk intTy [pvIntTy] false true, linkage := .external,
    definition := .external, isInline := false, noreturn := false, body := some vBody, loc := pos0 }

def vG : GlobalVar :=
  { name := "v", symbol := "v", type := vIntTy, linkage := .external, status := .definition, threadLocal := false,
    align := 4, loc := pos0 }

def vUnit : Program :=
  { (default : Program) with target := "x86_64-linux", globals := #[vG], functions := #[vF] }

theorem vF_typed (fl : Bool) : Frontend.Typed.func Target.x86_64_linux vUnit vF vBody fl false true = true := by
  cases fl <;> decide +kernel
theorem vF_refused (fl : Bool) : Frontend.Typed.func Target.x86_64_linux vUnit vF vBody fl false false = false := by
  cases fl <;> decide +kernel
theorem vBody_erase : ∀ q ∈ vBody.params.toList, q.incoming.ty.erase = q.var.type.ty.erase := by
  decide +kernel

/-- **The lowering's totality at `vol := true`** (`func_ok`): `f`, with
its volatile loads and stores, lowers, at either floats flag, to a
function that passes its checks. -/
theorem vol_func_ok (fl : Bool) :
    ∃ fn, Lower.func Target.x86_64_linux vUnit.view vF vBody fl = .ok fn ∧ fn.check = true :=
  (func_ok (vo := true) (vF_typed fl) vBody_erase).imp fun _ h => ⟨h.1, h.2.1⟩

-- The lowered body, at either floats flag: the store to and the read of
-- `v` are a `vstore` and a `vload` at `&v`, those through `p` at `p`'s
-- value (`acc`, `LowerTestsVolatile`).
#guard [false, true].map (fun fl => match Lower.func Target.x86_64_linux vUnit.view vF vBody fl with
  | .ok fn => acc fn.body | .error _ => []) =
  List.replicate 2 ["scope []", "vstore i32 @&v 3:i32 al4", "t0 := load ptr @&slot0 al8 char",
    "t1 := vload i32 @&v al4 char", "vstore i32 @t0 t1 al4", "t2 := load ptr @&slot0 al8 char", "t3 := vload i32 @t2 al4 char", "ret t3", "end"]

/-! ### A store alone

`volatile int v; void f(void) { v = 3; }`: the store to `v` alone, with a
plain signature, is typed at `vol := true` only, and lowered there. -/

def voidTy : QualType := .mk .void {} none

def sBody : FunctionBody :=
  { params := #[], locals := #[], body := .block #[] #[.expr (rv (.assign gv (rv (.intConst 3) intTy)) intTy)] }

def sF : FunctionDecl :=
  { name := "f", symbol := "f", type := .mk voidTy [] false true, linkage := .external,
    definition := .external, isInline := false, noreturn := false, body := some sBody, loc := pos0 }

def sUnit : Program :=
  { (default : Program) with target := "x86_64-linux", globals := #[vG], functions := #[sF] }

theorem sF_typed (fl : Bool) : Frontend.Typed.func Target.x86_64_linux sUnit sF sBody fl false true = true := by
  cases fl <;> decide +kernel
theorem sF_refused (fl : Bool) : Frontend.Typed.func Target.x86_64_linux sUnit sF sBody fl false false = false := by
  cases fl <;> decide +kernel

theorem vol_store_ok (fl : Bool) :
    ∃ fn, Lower.func Target.x86_64_linux sUnit.view sF sBody fl = .ok fn ∧ fn.check = true :=
  (func_ok (vo := true) (sF_typed fl) (by decide +kernel)).imp fun _ h => ⟨h.1, h.2.1⟩

#guard [false, true].map (fun fl => match Lower.func Target.x86_64_linux sUnit.view sF sBody fl with
  | .ok fn => acc fn.body | .error _ => []) = List.replicate 2 ["scope []", "vstore i32 @&v 3:i32 al4", "end"]

/-! ### A variadic definition

`int f(volatile int *p, ...) { return *p; }`: its named pointer-to-volatile
parameter has a `va_list` layout (`vaFixed_typed`), one general-purpose
register: the variadic record is `(8, 48, 0)`. -/

def aBody : FunctionBody :=
  { params := #[{ var := { name := "p", source := "p", type := pvIntTy, align := 8, loc := pos0 }, incoming := pvIntTy }],
    locals := #[], body := .block #[] #[.ret (some (rd dp))] }

def aF : FunctionDecl :=
  { name := "f", symbol := "f", type := .mk intTy [pvIntTy] true true, linkage := .external,
    definition := .external, isInline := false, noreturn := false, body := some aBody, loc := pos0 }

def aUnit : Program := { (default : Program) with target := "x86_64-linux", functions := #[aF] }

theorem aF_typed (fl : Bool) : Frontend.Typed.func Target.x86_64_linux aUnit aF aBody fl false true = true := by
  cases fl <;> decide +kernel
theorem aF_refused (fl : Bool) : Frontend.Typed.func Target.x86_64_linux aUnit aF aBody fl false false = false := by
  cases fl <;> decide +kernel

theorem vol_va_ok (fl : Bool) :
    ∃ fn, Lower.func Target.x86_64_linux aUnit.view aF aBody fl = .ok fn ∧ fn.check = true :=
  (func_ok (vo := true) (aF_typed fl) (by decide +kernel)).imp fun _ h => ⟨h.1, h.2.1⟩

#guard [false, true].map (fun fl => match Lower.func Target.x86_64_linux aUnit.view aF aBody fl with
  | .ok fn => fn.va | .error _ => none) = [some (8, 48, 0), some (8, 48, 0)]

/-! ### Volatile automatic objects (c-2a-iii-2d)

`int f(void) { volatile int x = 3; x = x; return x; }`: an initialised
volatile automatic object, written to and read. `Typed.func` accepts it
at `vol := true` and refuses it at `vol := false`; `func_ok` at
`vol := true` gives its lowering, at either floats flag. The
initialisation is a `vstore` into the object's slot (`Lower.initI`, as
`C.Step.initVol` is a volatile write), and every access of the object a
`vload` or `vstore`. The intake admits the object since the third
volatile flip (`Slice.checkLocal`; `tests/lean/VolLocalTests.lean`'s
instance goes through Theorem 2'); `func_ok` does not ask it. -/

def xLv : Expr := lv (.var (.local "x")) vIntTy

def xBody : FunctionBody :=
  { params := #[], locals := #[{ name := "x", source := "x", type := vIntTy, align := 4, loc := pos0 }],
    body := .block #["x"] #[
      -- `volatile int x = 3;`
      .init "x" #[.store #[] (rv (.intConst 3) intTy)],
      -- `x = x;`
      .expr (rv (.assign xLv (rd xLv)) intTy),
      -- `return x;`
      .ret (some (rd xLv))] }

def xF : FunctionDecl :=
  { name := "f", symbol := "f", type := .mk intTy [] false true, linkage := .external,
    definition := .external, isInline := false, noreturn := false, body := some xBody, loc := pos0 }

def xUnit : Program := { (default : Program) with target := "x86_64-linux", functions := #[xF] }

theorem xF_typed (fl : Bool) : Frontend.Typed.func Target.x86_64_linux xUnit xF xBody fl false true = true := by
  cases fl <;> decide +kernel
theorem xF_refused (fl : Bool) : Frontend.Typed.func Target.x86_64_linux xUnit xF xBody fl false false = false := by
  cases fl <;> decide +kernel

/-- **The lowering's totality covers an initialised volatile automatic
object** (`func_ok` at `vol := true`, through `succ_initStep`'s
`vstore` branch, `volOk_sliceAt`). -/
theorem vol_local_ok (fl : Bool) :
    ∃ fn, Lower.func Target.x86_64_linux xUnit.view xF xBody fl = .ok fn ∧ fn.check = true :=
  (func_ok (vo := true) (xF_typed fl) (by decide +kernel)).imp fun _ h => ⟨h.1, h.2.1⟩

#guard [false, true].map (fun fl => match Lower.func Target.x86_64_linux xUnit.view xF xBody fl with
  | .ok fn => acc fn.body | .error _ => []) =
  List.replicate 2 ["scope [0]", "vstore i32 @&slot0 3:i32 al4", "t0 := vload i32 @&slot0 al4 char",
    "vstore i32 @&slot0 t0 al4", "t1 := vload i32 @&slot0 al4 char", "ret t1", "end"]

/-! ### The entry-only marker (ruling (iii))

`int f(int p) { return p; }`, with `p`'s read by an unmarked lvalue
conversion, as the frontend elaborates it, is typed at each of the 16
values of `Typed.func`'s flags (`floats`, `vla`, `vol`, `atom`); the same
body with the read marked `fromCast` (`Typed.entryMark`, the marker of
`C.paramRead`'s read, which source never carries) is refused at each of
them, in each of `Typed.func`'s three arms. -/

def pParam : Param := { var := { name := "p", source := "p", type := intTy, align := 4, loc := pos0 }, incoming := intTy }

def mBody (cst : Bool) : FunctionBody :=
  { params := #[pParam], locals := #[],
    body := .block #[] #[.ret (some (rv (.conv .lvalue (lv (.var (.local "p")) intTy) cst false []) intTy))] }

def mF (cst : Bool) : FunctionDecl :=
  { name := "f", symbol := "f", type := .mk intTy [intTy] false true, linkage := .external,
    definition := .external, isInline := false, noreturn := false, body := some (mBody cst), loc := pos0 }

def mUnit (cst : Bool) : Program := { (default : Program) with target := "x86_64-linux", functions := #[mF cst] }

theorem typed_entryMark_refused :
    (∀ fl va vo am, Frontend.Typed.func Target.x86_64_linux (mUnit false) (mF false) (mBody false) fl va vo am = true) ∧
      ∀ fl va vo am, Frontend.Typed.func Target.x86_64_linux (mUnit true) (mF true) (mBody true) fl va vo am = false := by
  decide +kernel

/-- Mark the lvalue conversions of the local `p` in `e`, through
conversions (the elaborated operand of an initialiser or a bound). -/
def markP : Expr → Expr
  | .mk (.conv .lvalue x@(.mk (.var (.local "p")) _ _ _) _ fe rp) T c l => .mk (.conv .lvalue x true fe rp) T c l
  | .mk (.conv k x fc fe rp) T c l => .mk (.conv k (markP x) fc fe rp) T c l
  | e => e

/-- `markP` in an initialisation's stores and a bound, in the statements
of a function body's block. -/
def markStmt : Ast.Stmt → Ast.Stmt
  | .init n steps => .init n (steps.map fun | .store path e => .store path (markP e) | st => st)
  | .vlaBound n e => .vlaBound n (markP e)
  | st => st

def markBody : Ast.Stmt → Ast.Stmt
  | .block ls ss => .block ls (ss.map markStmt)
  | st => st

/-- `Typed.func` of `src`'s definition `f`, at each of the 16 flag values,
of its body and of the body with `p`'s reads marked (`markBody`), and
whether the marked body carries the marker. -/
def markTyped (src : String) : Option (List Bool × List Bool × Bool) := match VerifiedCC.IR.Lc.LowerTests.parse src with
  | .ok p => match p.functions.toList.filterMap (fun f => f.body.map (f, ·)) with
    | (f, b) :: _ =>
      let flags := [false, true].flatMap fun fl => [false, true].flatMap fun va =>
        [false, true].flatMap fun vo => [false, true].map fun am => (fl, va, vo, am)
      let ty (b : FunctionBody) := flags.map fun (fl, va, vo, am) => Frontend.Typed.func Target.x86_64_linux p f b fl va vo am
      some (ty b, ty { b with body := markBody b.body }, Frontend.Slice.Stmt.anyNode Frontend.Typed.entryMark (markBody b.body))
    | [] => none
  | .error _ => none

-- **The refusal looks inside an initialiser and a bound**: with the only
-- marked conversion in a local's initialiser, or in a variable length
-- array's bound (`vlaBound`, typed at `vla := true`), the body is refused
-- at every flag, where the unmarked body is typed at some.
#guard (markTyped "int f(int p) { int x = p; return x; }").map (fun (t, m, k) => (t.any id, m.any id, k)) =
  some (true, false, true)
#guard (markTyped "int f(int p) { int a[p]; return 0; }").map (fun (t, m, k) => (t.any id, m.any id, k)) =
  some (true, false, true)

/-- `Typed.func` of `src`'s `f` at the 16 flag values, and whether its body
has a conversion marked `fromCast` and one carrying the entry-only marker. -/
def castTyped (src : String) : Option (List Bool × Bool × Bool) := match VerifiedCC.IR.Lc.LowerTests.parse src with
  | .ok p => match p.functions.toList.filterMap (fun f => f.body.map (f, ·)) with
    | (f, b) :: _ =>
      let flags := [false, true].flatMap fun fl => [false, true].flatMap fun va =>
        [false, true].flatMap fun vo => [false, true].map fun am => (fl, va, vo, am)
      some (flags.map (fun (fl, va, vo, am) => Frontend.Typed.func Target.x86_64_linux p f b fl va vo am),
        Frontend.Slice.Stmt.anyNode (fun | .conv _ _ true _ _ => true | _ => false) b.body,
        Frontend.Slice.Stmt.anyNode Frontend.Typed.entryMark b.body)
    | [] => none
  | .error _ => none

-- **A cast is not the marker**: `(int)p` is a conversion marked
-- `fromCast` (a `cast`, C17 6.5.4), of the unmarked lvalue conversion of
-- `p`; the body is typed at every flag.
#guard castTyped "int f(int p) { return (int)p; }" = some (List.replicate 16 true, true, false)

end VerifiedCC.Proof.Lower.TotalVolTests
