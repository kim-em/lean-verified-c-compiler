/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Progress.Static

/-!
# The expression invariant at `vla := true`

VLA PR 2b-p-2a (docs/design/VLA.md, section 10): an expression `Typed`
accepts at `vla := true`, with none of the forms the progress invariant
excludes at `va` (`Expr.hasVlaStore`), whose locals are in scope (`scE`)
and whose references are used, in a context with the names in scope
bound and the used globals resolved (`SCtx`), has a rule at every node
(`GE`, `ge_exprAt`).

The fixture is hand-built, not an elaborated C program: expressions in
the context of the function `f` of the unit `wUnit`, whose locals are
`int n; int (*p)[b]; int (*p2)[b][b];` (`b` names a bound's hidden
object), with a callee `g` of type `void (int (*)[*])` (the signature's
view, with a stub body). The context `hcW` binds `n`, `p` and `p2`.
One instance for each arm of `Typed.node'` and `Typed.lvalue` that the
flag splits (the scalar alternative of the assignment; the structure
assignment's proof is the one at `vla := false`):

- the lvalue conversion of `p`, a pointer to a variable length array
  (`ge_pR`); `*p` and its decay to `int *` (`ge_decay`), and `*p2` and
  its decay to `int (*)[b]`, a pointer to a variable length array
  (`ge_decay2`);
- a null pointer constant converted to `p`'s type (`ge_null`), and `p`
  converted to `void *` (`ge_toVoid`);
- an integer cast (`ge_cast`), a pointer comparison of `p` with itself
  (`ge_cmpP`), an integer comparison (`ge_cmpI`) and `&n` (`ge_addr`);
- the assignment `p = p` (`ge_assign`) and the call `g(p)` through its
  type with a parameter `int (*)[*]`, its argument at the parameter's view
  (`ge_call`).

The instances over variably modified types are not typed at `vla :=
false` (`vm_refused_at_false`). The decay of the designator `f` (of
`void (void)`) is typed at `vla := false` and not at `true`
(`functionDecay_refused`). The VLA nodes (`vlaSizeof`, `sizeof` of a variable length array type,
and pointer arithmetic on `p`: `p + 1`, `p - p`, `p += 1`, `p++`), here
with constant operands standing in for the size and the stride, have a
rule (`GEAt.vm`; 2b-p-3: `ge_vlaSz`, `ge_vmAdd`, `ge_vmDiff`, `ge_vmCAdd`,
`ge_vmInc`), also as a call's argument and as the sequenced operand of
`&&` (`ge_callAdd`, `ge_andAdd`); they are not typed at `vla := false`
(`vmNodes_refused_at_false`).

Owner: the VLA lane (2b-p-2a, 2b-p-3).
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
/-- `int [b][b]` and `int (*)[b][b]`. -/
private def vla2Q : QualType := .mk (.array vlaQ (.variable "b")) {} none
private def vptr2Q : QualType := .mk (.pointer vla2Q) {} none
def p2Var : LocalVar := { name := "p2", source := "p2", type := vptr2Q, align := 8, loc := pos }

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
  { params := #[], locals := #[nVar, pVar, p2Var], body := .block #["n", "p", "p2"] #[.expr callG, .ret none] }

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
    locals := fun x => if x = "n" then some 0 else if x = "p" then some 1 else if x = "p2" then some 2 else none }

theorem usedSyms_wUnit : usedSyms wUnit = ["g"] := by decide +kernel

/-- The context of the expression facts, with `n` and `p` in scope. -/
theorem hcW : SCtx LW aW wUnit ["n", "p", "p2"] where
  target := rfl
  bound x hx := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> rfl
  resolve s _ hu := by
    rw [usedSyms_wUnit, List.mem_singleton] at hu
    subst hu; decide +kernel
  str s h := by simp [wUnit] at h
  comps := rfl
  enums := rfl

private def X : Typed.Ctx := ctxOf wUnit aW

/-! ### Each arm `vla := true` splits -/

theorem ge_pR : GE LW aW pR :=
  (ge_exprAt (bf := false) hcW false true false false pR (by decide +kernel) (fun _ => rfl) (by decide +kernel) (by decide +kernel)).1

/-- `*p` (`Typed.lvalue`'s `deref` at `vla`: through a pointer to a
variable length array) and its decay to `int *`. -/
def decayP : Ast.Expr :=
  .mk (.conv .arrayDecay (.mk (.deref pR false) vlaQ .lvalue pos) false false []) intPtrQ .rvalue pos

theorem ge_decay : GE LW aW decayP :=
  (ge_exprAt (bf := false) hcW false true false false decayP (by decide +kernel) (fun _ => rfl) (by decide +kernel) (by decide +kernel)).1

private def p2R : Ast.Expr :=
  .mk (.conv .lvalue (.mk (.var (.local "p2")) vptr2Q .lvalue pos) false false []) vptr2Q .rvalue pos

/-- `*p2`, of type `int [b][b]`, decayed to `int (*)[b]`. -/
def decayP2 : Ast.Expr :=
  .mk (.conv .arrayDecay (.mk (.deref p2R false) vla2Q .lvalue pos) false false []) vptrQ .rvalue pos

theorem ge_decay2 : GE LW aW decayP2 :=
  (ge_exprAt (bf := false) hcW false true false false decayP2 (by decide +kernel) (fun _ => rfl) (by decide +kernel) (by decide +kernel)).1

def nullP : Ast.Expr := .mk (.conv .nullToPointer i0 false false []) vptrQ .rvalue pos

theorem ge_null : GE LW aW nullP :=
  (ge_exprAt (bf := false) hcW false true false false nullP (by decide +kernel) (fun _ => rfl) (by decide +kernel) (by decide +kernel)).1

def toVoidP : Ast.Expr := .mk (.conv .pointerToPointer pR false false []) voidPtrQ .rvalue pos

theorem ge_toVoid : GE LW aW toVoidP :=
  (ge_exprAt (bf := false) hcW false true false false toVoidP (by decide +kernel) (fun _ => rfl) (by decide +kernel) (by decide +kernel)).1

def castN : Ast.Expr := .mk (.conv .cast nR true false []) longQ .rvalue pos

theorem ge_cast : GE LW aW castN :=
  (ge_exprAt (bf := false) hcW false true false false castN (by decide +kernel) (fun _ => rfl) (by decide +kernel) (by decide +kernel)).1

def cmpP : Ast.Expr := .mk (.cmp .eq .pointer pR pR false) intQ .rvalue pos

theorem ge_cmpP : GE LW aW cmpP :=
  (ge_exprAt (bf := false) hcW false true false false cmpP (by decide +kernel) (fun _ => rfl) (by decide +kernel) (by decide +kernel)).1

def cmpI : Ast.Expr := .mk (.cmp .lt (.signed 32) nR nR false) intQ .rvalue pos

theorem ge_cmpI : GE LW aW cmpI :=
  (ge_exprAt (bf := false) hcW false true false false cmpI (by decide +kernel) (fun _ => rfl) (by decide +kernel) (by decide +kernel)).1

def addrN : Ast.Expr := .mk (.addrOf nL) intPtrQ .rvalue pos

theorem ge_addr : GE LW aW addrN :=
  (ge_exprAt (bf := false) hcW false true false false addrN (by decide +kernel) (fun _ => rfl) (by decide +kernel) (by decide +kernel)).1

def assignP : Ast.Expr := .mk (.assign pL pR) vptrQ .rvalue pos

theorem ge_assign : GE LW aW assignP :=
  (ge_exprAt (bf := false) hcW false true false false assignP (by decide +kernel) (fun _ => rfl) (by decide +kernel) (by decide +kernel)).1

theorem ge_call : GE LW aW callG :=
  (ge_exprAt (bf := false) hcW false true false false callG (by decide +kernel) (fun _ => rfl) (by decide +kernel) (by decide +kernel)).1

/-- The instances above that involve `p`'s variably modified type are not
typed at `vla := false` (`int (*)[b]` has no slice type there), so they
use the arms at `vla := true`. -/
theorem vm_refused_at_false :
    (Typed.expr X pR false false false || Typed.expr X decayP false false false ||
      Typed.expr X nullP false false false || Typed.expr X toVoidP false false false ||
      Typed.expr X cmpP false false false || Typed.expr X assignP false false false ||
      Typed.expr X decayP2 false false false ||
      Typed.expr X callG false false false) = false := by
  decide +kernel

/-! ### A form outside `ge_exprAt` at `vla := true` -/

/-- `f` decayed, to a pointer to `void (void)`. -/
def fDecay : Ast.Expr :=
  .mk (.conv .functionDecay (.mk (.var (.global "f" none)) (.mk (.function (.mk voidQ [] false true)) {} none) .lvalue pos)
    false false []) (.mk (.pointer (.mk (.function (.mk voidQ [] false true)) {} none)) {} none) .rvalue pos

/-- A function designator's decay is typed at `vla := false` and not at
`true` (until the VLA lift). -/
theorem functionDecay_refused :
    Typed.expr X fDecay false false false = true ∧ Typed.expr X fDecay false true false = false := by decide +kernel

/-- `sizeof(int[b])`, with a constant `size_t` operand standing in for the
canonical size (which reads the saved bound). -/
def vlaSz : Ast.Expr :=
  .mk (.vlaSizeof vlaQ (.mk (.intConst 4) ulQ .rvalue pos)) ulQ .rvalue pos

/-- `p + 1`, with a constant `size_t` stride standing in for the row's
run-time size. -/
def vmAdd : Ast.Expr :=
  .mk (.vmPtrAdd pR (.mk (.intConst 1) intQ .rvalue pos) (.mk (.intConst 4) ulQ .rvalue pos) false) vptrQ .rvalue pos

/-! ### The VLA nodes (2b-p-3) -/

/-- `p - p`, with the same stand-in stride. -/
def vmDiff : Ast.Expr :=
  .mk (.vmPtrDiff pR pR (.mk (.intConst 4) ulQ .rvalue pos)) longQ .rvalue pos

/-- `p += 1`. -/
def vmCAdd : Ast.Expr :=
  .mk (.vmPtrCompoundAssign pL (.mk (.intConst 1) intQ .rvalue pos) (.mk (.intConst 4) ulQ .rvalue pos) false) vptrQ .rvalue pos

/-- `p++`. -/
def vmInc : Ast.Expr :=
  .mk (.vmPtrIncDec false true pL (.mk (.intConst 4) ulQ .rvalue pos)) vptrQ .rvalue pos

/-- The VLA nodes have a rule (`GEAt.vm`, `Red.vmUnfold`; 2b-p-3). -/
theorem ge_vlaSz : GE LW aW vlaSz :=
  (ge_exprAt (bf := false) hcW false true false false vlaSz (by decide +kernel) (fun _ => rfl) (by decide +kernel) (by decide +kernel)).1

theorem ge_vmAdd : GE LW aW vmAdd :=
  (ge_exprAt (bf := false) hcW false true false false vmAdd (by decide +kernel) (fun _ => rfl) (by decide +kernel) (by decide +kernel)).1

theorem ge_vmDiff : GE LW aW vmDiff :=
  (ge_exprAt (bf := false) hcW false true false false vmDiff (by decide +kernel) (fun _ => rfl) (by decide +kernel) (by decide +kernel)).1

theorem ge_vmCAdd : GE LW aW vmCAdd :=
  (ge_exprAt (bf := false) hcW false true false false vmCAdd (by decide +kernel) (fun _ => rfl) (by decide +kernel) (by decide +kernel)).1

theorem ge_vmInc : GE LW aW vmInc :=
  (ge_exprAt (bf := false) hcW false true false false vmInc (by decide +kernel) (fun _ => rfl) (by decide +kernel) (by decide +kernel)).1

/-- Also nested in otherwise typed expressions: `g(p + 1)`, and
`n && p + 1 == p` (a sequenced operand). -/
def callAdd : Ast.Expr := .mk (.call gFn #[vmAdd] gTy false) voidQ .rvalue pos
def andAdd : Ast.Expr := .mk (.logAnd nR (.mk (.cmp .eq .pointer vmAdd pR false) intQ .rvalue pos)) intQ .rvalue pos

theorem ge_callAdd : GE LW aW callAdd :=
  (ge_exprAt (bf := false) hcW false true false false callAdd (by decide +kernel) (fun _ => rfl) (by decide +kernel) (by decide +kernel)).1

theorem ge_andAdd : GE LW aW andAdd :=
  (ge_exprAt (bf := false) hcW false true false false andAdd (by decide +kernel) (fun _ => rfl) (by decide +kernel) (by decide +kernel)).1

/-- The nodes are not typed at `vla := false`. -/
theorem vmNodes_refused_at_false :
    Typed.expr X vlaSz false false false = false ∧ Typed.expr X vmAdd false false false = false ∧
      Typed.expr X vmDiff false false false = false ∧ Typed.expr X vmCAdd false false false = false ∧
      Typed.expr X vmInc false false false = false := by
  decide +kernel

/-- The same constructors over operands typed at `vla := false` (`&n`,
of `int *`): the arms at `vla := false` refuse the node itself, not only
its operands. -/
def fixAdd : Ast.Expr :=
  .mk (.vmPtrAdd addrN (.mk (.intConst 1) intQ .rvalue pos) (.mk (.intConst 4) ulQ .rvalue pos) false) intPtrQ .rvalue pos
def fixDiff : Ast.Expr := .mk (.vmPtrDiff addrN addrN (.mk (.intConst 4) ulQ .rvalue pos)) longQ .rvalue pos

theorem fixed_operands_typed_refused :
    Typed.expr X addrN false false false = true ∧
      Typed.expr X fixAdd false false false = false ∧ Typed.expr X fixDiff false false false = false := by
  decide +kernel

/-- A volatile pointer object to a variable length array has no
variably modified view, so `isVPtr` refuses it (the update forms'
`vmPtrCompoundAssign`, `vmPtrIncDec` operand; `vm_access`). -/
theorem volatile_vptr_refused :
    Typed.qIsVPtr wUnit.enums (.mk (.pointer vlaQ) { volatile := true } none) = false ∧
      Typed.qIsVPtr wUnit.enums vptrQ = true := by
  decide +kernel

end VerifiedCC.Proof.Progress.VlaGETests
