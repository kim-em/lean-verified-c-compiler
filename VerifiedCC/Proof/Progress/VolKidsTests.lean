/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Progress.Expr
import VerifiedCC.C.SemTestsVolatile

/-!
# Tests of the operand shape of a volatile access (`VolKids`)

Concrete volatile accesses (`VolOK`), independent of `NodeOK`: the
lvalue conversion of `volatile int x` and the assignment `x = 5`. Their
operands start as source expressions of the shape `GEAt.node` and
`GRAt.op` ask (`VolKids`); each operand's `Red` step keeps the shape
(`red_isLv`, `red_notLv`, `VolKids.set`); once both are evaluated the
access is a `VolRedex`, the redex `VolStep` and `Step.volUB` apply to
(`VolOK.volRedex`). An indirection `*p` as the lvalue keeps the shape
through its unfolding.
-/

namespace VerifiedCC.Proof.Progress.VolKidsTests

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.C
open VerifiedCC.C.SemTestsVolatile (T intTy vintTy)

/-- An activation whose local `x` is block 0. -/
def act : Act :=
  { unit := 0, fn := default, body := default, locals := fun x => if x = "x" then some 0 else none, va := none }

def X : Ctx := ⟨SemTestsVolatile.L, act⟩

/-- `x`, a `volatile int` lvalue. -/
def xv : Ast.Expr := .mk (.var (.local "x")) vintTy .lvalue default

/-- `5`. -/
def five : Ast.Expr := .mk (.intConst 5) intTy .rvalue default

/-- The lvalue conversion of `x`. -/
def load : ExprNode := .conv .lvalue xv false false []

/-- `x = 5`. -/
def store : ExprNode := .assign xv five

theorem load_volOK : VolOK T #[] load intTy := ⟨rfl, ⟨_, rfl, rfl⟩, rfl, fun h => h.elim⟩

theorem store_volOK : VolOK T #[] store intTy := ⟨rfl, ⟨_, rfl, rfl⟩, rfl, fun h => h.elim⟩

theorem xv_red (m : Mem) : Red X (.src xv) m (.loc (.blk 0 0 .whole) []) m := .localVar rfl

theorem five_red (m : Mem) : Red X (.src five) m (.val (.int 5) []) m := .intConst

/-! ### The load -/

/-- Before: the operand is `x`'s source expression. -/
theorem load_kids₀ : VolKids load [.src xv] := IsLv.src .var

/-- After its step: a designator, kept by `red_isLv`. -/
theorem load_kids₁ (m : Mem) : VolKids load [.loc (.blk 0 0 .whole) []] := by
  simpa using VolKids.set (i := 0) load_kids₀ rfl (fun h => red_isLv (xv_red m) h) (fun h => red_notLv (xv_red m) h)

theorem load_redex : VolRedex T #[] (.op load intTy [.loc (.blk 0 0 .whole) []]) :=
  load_volOK.volRedex (load_kids₁ Mem.empty) (by simp [RExpr.done])

/-! ### The assignment -/

theorem store_kids₀ : VolKids store [.src xv, .src five] := ⟨IsLv.src .var, trivial⟩

theorem store_kids₁ (m : Mem) : VolKids store [.loc (.blk 0 0 .whole) [], .src five] := by
  simpa using VolKids.set (i := 0) store_kids₀ rfl (fun h => red_isLv (xv_red m) h) (fun h => red_notLv (xv_red m) h)

/-- The right operand's step to a value keeps it not a designator
(`red_notLv`). -/
theorem store_kids₂ (m : Mem) : VolKids store [.loc (.blk 0 0 .whole) [], .val (.int 5) []] := by
  simpa using VolKids.set (i := 1) (store_kids₁ m) rfl (fun h => red_isLv (five_red m) h)
    (fun h => red_notLv (five_red m) h)

theorem store_redex : VolRedex T #[] (.op store intTy [.loc (.blk 0 0 .whole) [], .val (.int 5) []]) :=
  store_volOK.volRedex (store_kids₂ Mem.empty) (by simp [RExpr.done])

/-! ### An indirection -/

/-- `*p`, of a pointer `p`, as the lvalue: its unfolding keeps the shape. -/
def pv : Ast.Expr := .mk (.var (.local "x")) (.mk (.pointer vintTy) {} none) .lvalue default

def dv : Ast.Expr := .mk (.deref (.mk (.conv .lvalue pv false false []) (.mk (.pointer vintTy) {} none) .rvalue default) false)
  vintTy .lvalue default

theorem deref_unfold (m : Mem) :
    IsLv (.op (.deref (.mk (.conv .lvalue pv false false []) (.mk (.pointer vintTy) {} none) .rvalue default) false) vintTy
      [.src (.mk (.conv .lvalue pv false false []) (.mk (.pointer vintTy) {} none) .rvalue default)]) :=
  red_isLv (X := X) (m := m) (m' := m) (r := .src dv) (.unfold (n := dv.node) rfl) (IsLv.src .deref)

/-- `*f()`: a call under the indirection is no designator, and the
indirection keeps the shape when the call is replaced by its result
(`plugRet_isLv`, the `PlugRet.kid` path of a call's return). -/
theorem deref_call_ret {fn : Ast.Expr} {args : Array Ast.Expr} {fty : Ast.FunType} {gen : Bool} {ty : QualType}
    {kids : List RExpr} {v : Val} {de : Ast.Expr} :
    IsLv (.op (.deref de false) vintTy [.val v []]) :=
  plugRet_isLv (e := .op (.deref de false) vintTy [.op (.call fn args fty gen) ty kids])
    (r := .op (.call fn args fty gen) ty kids) (.kid (i := 0) rfl .here) .deref nofun

/-- The call's argument stepping under the indirection keeps the shape
(`plug_isLv`, the `Plug.kid` path). -/
theorem deref_call_arg {fn : Ast.Expr} {args : Array Ast.Expr} {fty : Ast.FunType} {gen : Bool} {ty : QualType}
    {de : Ast.Expr} (m : Mem) :
    IsLv (.op (.deref de false) vintTy [.op (.call fn args fty gen) ty [.loc (.blk 0 0 .whole) []]]) :=
  plug_isLv (e := .op (.deref de false) vintTy [.op (.call fn args fty gen) ty [.src xv]]) (r := .src xv)
    (.kid (i := 0) rfl (.kid (i := 0) rfl .here)) .deref (red_isLv (xv_red m))

/-- A pending store over the lvalue: its operand's step under the store
keeps the shape (`Plug.pend`), and a load of it is of the shape. -/
theorem pend_kids (st) (m : Mem) : VolKids load [.pend st (.loc (.blk 0 0 .whole) [])] :=
  plug_isLv (.pend .here) (IsLv.pend (IsLv.src .var)) (red_isLv (xv_red m))

/-- A value is not of the shape: a load whose operand evaluated to one has
no `VolKids`. -/
theorem not_kids_val : ¬ VolKids load [.val (.int 5) []] := nofun

/-- A designator on the right is not of the shape: an assignment whose
right operand is a designator has no `VolKids`. -/
theorem not_kids_loc_right : ¬ VolKids store [.loc (.blk 0 0 .whole) [], .loc (.blk 0 0 .whole) []] := fun h => h.2

/-- The shape fixes the operand count: one operand for a load, two for an
assignment. -/
theorem not_kids_count : ¬ VolKids load [] ∧ ¬ VolKids load [.loc (.blk 0 0 .whole) [], .loc (.blk 0 0 .whole) []] ∧
    ¬ VolKids store [.loc (.blk 0 0 .whole) []] ∧ ¬ VolKids store [.loc (.blk 0 0 .whole) [], .val (.int 5) [], .val (.int 5) []] ∧
    ¬ VolKids load [.loc (.blk 0 0 .whole) [], .val (.int 5) []] := ⟨nofun, nofun, nofun, nofun, nofun⟩

/-! ### A volatile pointer object -/

/-- `int *volatile`, and the local `x` at that type. -/
def vptrTy : QualType := .mk (.pointer intTy) { volatile := true } none
def qv : Ast.Expr := .mk (.var (.local "x")) vptrTy .lvalue default
def nullp : Ast.Expr := .mk (.intConst 0) (.mk (.pointer intTy) {} none) .rvalue default

/-- Its load and its assignment are volatile accesses of the shape
`VolRedex` asks for, as `int`'s are. -/
theorem ptr_load_redex :
    VolRedex T #[] (.op (.conv .lvalue qv false false []) (.mk (.pointer intTy) {} none) [.loc (.blk 0 0 .whole) []]) :=
  (show VolOK T #[] (.conv .lvalue qv false false []) (.mk (.pointer intTy) {} none) from
    ⟨rfl, ⟨_, rfl, rfl⟩, rfl, fun h => h.elim⟩).volRedex (IsLv.loc) (by simp [RExpr.done])

theorem ptr_store_redex :
    VolRedex T #[] (.op (.assign qv nullp) vptrTy [.loc (.blk 0 0 .whole) [], .val (.ptr (.blk 0 0 .whole)) []]) :=
  (show VolOK T #[] (.assign qv nullp) vptrTy from ⟨rfl, ⟨_, rfl, rfl⟩, rfl, fun h => h.elim⟩).volRedex
    ⟨IsLv.loc, trivial⟩ (by simp [RExpr.done])

/-! ### A pointee with a typedef spelling

`VolOK` asks the node's type and the lvalue's for one slice type
(`sliceV?`), as `Typed` does at `vol := true`: the load of a volatile
pointer declared `myint *volatile` (`typedef int myint;`), whose
result type is written `int *`, is a volatile access, and so is an
assignment to it, though the two `CType`s differ in the pointee's
spelling. A volatile `float` load at a `double` result, neither of a
slice type, is not one. -/

/-- `int`, written `myint`. -/
def myintTy : QualType := .mk (.int .int) {} (some "myint")
/-- `myint *volatile`, and the local `x` at that type. -/
def qvN : Ast.Expr := .mk (.var (.local "x")) (.mk (.pointer myintTy) { volatile := true } none) .lvalue default

theorem named_load_volOK :
    VolOK T #[] (.conv .lvalue qvN false false []) (.mk (.pointer intTy) {} none) ∧
      (QualType.mk (.pointer intTy) {} none).ty ≠ qvN.ty.ty :=
  ⟨⟨rfl, ⟨_, rfl, rfl⟩, rfl, fun h => h.elim⟩, by decide⟩

theorem named_store_volOK :
    VolOK T #[] (.assign qvN nullp) (.mk (.pointer intTy) {} none) ∧
      (QualType.mk (.pointer intTy) {} none).ty ≠ qvN.ty.ty :=
  ⟨⟨rfl, ⟨_, rfl, rfl⟩, rfl, fun h => h.elim⟩, by decide⟩

/-- A `volatile float`, and the local `y` at that type. -/
def qvF : Ast.Expr := .mk (.var (.local "y")) (.mk (.float .float) { volatile := true } none) .lvalue default

theorem float_double_not_volOK :
    ¬ VolOK T #[] (.conv .lvalue qvF false false []) (.mk (.float .double) {} none) := by
  rintro ⟨-, ⟨τ, h, -⟩, -⟩
  simp [VerifiedCC.Frontend.Slice.QualType.sliceV?, VerifiedCC.Frontend.Slice.CType.sliceV?] at h

end VerifiedCC.Proof.Progress.VolKidsTests
