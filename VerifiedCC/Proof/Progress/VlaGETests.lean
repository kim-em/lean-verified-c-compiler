/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Progress.Static

/-!
# The expression invariant at `vla := true`

VLA PR 2b-p-2a (docs/design/VLA.md, section 10): an expression `Typed`
accepts at `vla := true`, with none of the forms the progress invariant
excludes at `va` (`Expr.hasVlaStore`), has a rule at every node (`GE`,
`ge_exprAt`). One instance for each arm of `Typed.node'` and
`Typed.lvalue` that the flag splits, in the function `f` of the unit
`wUnit`, with the locals `int n; int (*p)[b];` (`b` the bound's hidden
object), and a callee `void g(int (*)[*])`:

- the lvalue conversion of `p`, a pointer to a variable length array
  (`ge_pR`), and `*p` and its decay (`ge_decay`);
- a null pointer constant converted to `p`'s type (`ge_null`), and `p`
  converted to `void *` (`ge_toVoid`);
- an integer cast (`ge_cast`), a pointer comparison of `p` with itself
  (`ge_cmpP`), an integer comparison (`ge_cmpI`) and `&n` (`ge_addr`);
- the assignment `p = p` (`ge_assign`) and the call `g(p)` through its
  type with a parameter `int (*)[*]`, its argument at the parameter's view
  (`ge_call`).

The typing refuses a function designator's decay at `vla := true`
(`functionDecay_refused`); it accepts the VLA nodes (`sizeof` of a
variably modified type, pointer arithmetic on `p`), which the guard
excludes (`vlaSizeof_excluded`, `vmPtrAdd_excluded`): `ge_exprAt` asks
for the guard, so it does not apply to them.

Owner: the VLA lane (2b-p-2a).
-/

namespace VerifiedCC.Proof.Progress.VlaGETests

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.C VerifiedCC.Frontend VerifiedCC.Proof.CStep

private def pos : SrcPos := { file := "t.c", line := 1, col := 1 }
private def intQ : QualType := .mk (.int .int) {} none
private def longQ : QualType := .mk (.int .long) {} none
private def ulQ : QualType := .mk (.int .ulong) {} none
private def voidQ : QualType := .mk .void {} none
/-- `int [b]` and `int [*]`. -/
private def vlaQ : QualType := .mk (.array intQ (.variable "b")) {} none
private def uvlaQ : QualType := .mk (.array intQ .unspecified) {} none
/-- `int (*)[b]`, `int (*)[*]`, `int *`, `void *`. -/
private def vptrQ : QualType := .mk (.pointer vlaQ) {} none
private def uvptrQ : QualType := .mk (.pointer uvlaQ) {} none
private def intPtrQ : QualType := .mk (.pointer intQ) {} none
private def voidPtrQ : QualType := .mk (.pointer voidQ) {} none

def nVar : LocalVar := { name := "n", source := "n", type := intQ, align := 4, loc := pos }
def pVar : LocalVar := { name := "p", source := "p", type := vptrQ, align := 8, loc := pos }

/-- `g`'s type: `void (int (*)[*])`. -/
def gTy : FunType := .mk voidQ [uvptrQ] false true
private def gFnQ : QualType := .mk (.function gTy) {} none

private def i0 : Ast.Expr := .mk (.intConst 0) intQ .rvalue pos
private def nL : Ast.Expr := .mk (.var (.local "n")) intQ .lvalue pos
private def nR : Ast.Expr := .mk (.conv .lvalue nL false false []) intQ .rvalue pos
private def pL : Ast.Expr := .mk (.var (.local "p")) vptrQ .lvalue pos
/-- `p`, a value of type `int (*)[b]`. -/
def pR : Ast.Expr := .mk (.conv .lvalue pL false false []) vptrQ .rvalue pos
private def gDes : Ast.Expr := .mk (.var (.global "g" none)) gFnQ .lvalue pos
/-- `g` decayed, the callee of `g(p)`. -/
def gFn : Ast.Expr := .mk (.conv .functionDecay gDes false false []) (.mk (.pointer gFnQ) {} none) .rvalue pos
/-- `g(p)`. -/
def callG : Ast.Expr := .mk (.call gFn #[pR] gTy false) voidQ .rvalue pos

def fBody : FunctionBody :=
  { params := #[], locals := #[nVar, pVar], body := .block #["n", "p"] #[.expr callG, .ret none] }

def fFn : FunctionDecl :=
  { name := "f", symbol := "f", type := .mk voidQ [] false true, linkage := .external,
    definition := .external, isInline := false, noreturn := false, body := some fBody, align := none,
    loc := pos }

def gBody : FunctionBody :=
  { params := #[{ var := { name := "q", source := "q", type := uvptrQ, align := 8, loc := pos }, incoming := uvptrQ }],
    locals := #[], body := .block #[] #[.ret none] }

def gFnDecl : FunctionDecl :=
  { fFn with name := "g", symbol := "g", type := gTy, body := some gBody }

def wUnit : Program :=
  { target := "x86_64-linux", composites := #[], enums := #[], globals := #[], functions := #[fFn, gFnDecl],
    strings := #[] }

def LW : Linked := { target := Target.x86_64_linux, units := [wUnit], profile := fun _ => .base }

/-- `f`'s activation, `n` and `p` bound. -/
def aW : Act :=
  { unit := 0, fn := fFn, body := fBody, va := none,
    locals := fun x => if x = "n" then some 0 else if x = "p" then some 1 else none }

theorem usedSyms_wUnit : usedSyms wUnit = ["g"] := by decide +kernel

/-- The context of the expression facts, with `n` and `p` in scope. -/
theorem hcW : SCtx LW aW wUnit ["n", "p"] where
  target := rfl
  bound x hx := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> rfl
  resolve s _ hu := by
    rw [usedSyms_wUnit, List.mem_singleton] at hu
    subst hu; decide +kernel
  str s h := by simp [wUnit] at h
  comps := rfl
  enums := rfl

private def X : Typed.Ctx := ctxOf wUnit aW

/-! ### Each arm `vla := true` splits -/

theorem ge_pR : GE LW aW pR :=
  ge_exprAt hcW false true false pR (by decide +kernel) (fun _ => rfl) (by decide +kernel) (by decide +kernel)

/-- `*p` (`Typed.lvalue`'s `deref` at `vla`: through a pointer to a
variable length array) and its decay to `int *`. -/
def decayP : Ast.Expr :=
  .mk (.conv .arrayDecay (.mk (.deref pR false) vlaQ .lvalue pos) false false []) intPtrQ .rvalue pos

theorem ge_decay : GE LW aW decayP :=
  ge_exprAt hcW false true false decayP (by decide +kernel) (fun _ => rfl) (by decide +kernel) (by decide +kernel)

def nullP : Ast.Expr := .mk (.conv .nullToPointer i0 false false []) vptrQ .rvalue pos

theorem ge_null : GE LW aW nullP :=
  ge_exprAt hcW false true false nullP (by decide +kernel) (fun _ => rfl) (by decide +kernel) (by decide +kernel)

def toVoidP : Ast.Expr := .mk (.conv .pointerToPointer pR false false []) voidPtrQ .rvalue pos

theorem ge_toVoid : GE LW aW toVoidP :=
  ge_exprAt hcW false true false toVoidP (by decide +kernel) (fun _ => rfl) (by decide +kernel) (by decide +kernel)

def castN : Ast.Expr := .mk (.conv .cast nR true false []) longQ .rvalue pos

theorem ge_cast : GE LW aW castN :=
  ge_exprAt hcW false true false castN (by decide +kernel) (fun _ => rfl) (by decide +kernel) (by decide +kernel)

def cmpP : Ast.Expr := .mk (.cmp .eq .pointer pR pR false) intQ .rvalue pos

theorem ge_cmpP : GE LW aW cmpP :=
  ge_exprAt hcW false true false cmpP (by decide +kernel) (fun _ => rfl) (by decide +kernel) (by decide +kernel)

def cmpI : Ast.Expr := .mk (.cmp .lt (.signed 32) nR nR false) intQ .rvalue pos

theorem ge_cmpI : GE LW aW cmpI :=
  ge_exprAt hcW false true false cmpI (by decide +kernel) (fun _ => rfl) (by decide +kernel) (by decide +kernel)

def addrN : Ast.Expr := .mk (.addrOf nL) intPtrQ .rvalue pos

theorem ge_addr : GE LW aW addrN :=
  ge_exprAt hcW false true false addrN (by decide +kernel) (fun _ => rfl) (by decide +kernel) (by decide +kernel)

def assignP : Ast.Expr := .mk (.assign pL pR) vptrQ .rvalue pos

theorem ge_assign : GE LW aW assignP :=
  ge_exprAt hcW false true false assignP (by decide +kernel) (fun _ => rfl) (by decide +kernel) (by decide +kernel)

theorem ge_call : GE LW aW callG :=
  ge_exprAt hcW false true false callG (by decide +kernel) (fun _ => rfl) (by decide +kernel) (by decide +kernel)

/-- The instances above that involve `p`'s variably modified type are not
typed at `vla := false` (`int (*)[b]` has no slice type there), so they
use the arms at `vla := true`. -/
theorem vm_refused_at_false :
    (Typed.expr X pR false false false || Typed.expr X decayP false false false ||
      Typed.expr X nullP false false false || Typed.expr X toVoidP false false false ||
      Typed.expr X cmpP false false false || Typed.expr X assignP false false false ||
      Typed.expr X callG false false false) = false := by
  decide +kernel

/-! ### Forms outside `ge_exprAt` at `vla := true` -/

/-- A function designator's decay is not typed at `vla` (until the VLA
lift). -/
theorem functionDecay_refused : Typed.expr X gFn false true false = false := by decide +kernel

/-- `sizeof(int[b])`, from the saved bound `b` (a `size_t` value). -/
def vlaSz : Ast.Expr :=
  .mk (.vlaSizeof vlaQ (.mk (.intConst 4) ulQ .rvalue pos)) ulQ .rvalue pos

/-- `p + 1`, scaled by the row's run-time size. -/
def vmAdd : Ast.Expr :=
  .mk (.vmPtrAdd pR (.mk (.intConst 1) intQ .rvalue pos) (.mk (.intConst 4) ulQ .rvalue pos) false) vptrQ .rvalue pos

/-- The typing accepts both at `vla`; the guard excludes them, so
`ge_exprAt`'s hypothesis fails. -/
theorem vlaSizeof_excluded : Typed.expr X vlaSz false true false = true ∧ Expr.hasVlaStore vlaSz = true := by
  decide +kernel

theorem vmPtrAdd_excluded : Typed.expr X vmAdd false true false = true ∧ Expr.hasVlaStore vmAdd = true := by
  decide +kernel

end VerifiedCC.Proof.Progress.VlaGETests
