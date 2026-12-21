/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.Admit
import VerifiedCC.Proof.Lower.VolAccess

/-!
# The designation invariant (statement)

The invariant that replaces `InvAt.novol` (volatile part (c), c-2a-ii).
It has two parts, with a third fact for the scopes:

* **D1, the blocks** (`VolDeclOK`): every block with a declared type
  either has no volatile bit, or its type has a volatile part
  (`C.hasVolatile`: a volatile-qualified type, or an array of volatile
  elements), so that it is volatile throughout (`VolWhole.sub_volatile`).
  Nothing here mentions a pointer, so #1037's pointers leave it alone.
* **D2, the named lvalues** (`DesigOK`): in a state's expression, each
  operand of a node whose source names an object by its root variable
  (`rootL` for an lvalue, `rootP` for a pointer: the variable `namedObj`
  and `ptrObj` reach) is at that variable's block (`RootAt`): a location
  (for an lvalue) or a pointer value (for a pointer) into the block
  itself; an operand not yet evaluated, by its own source's root. It is
  stated over the source's root variable only, not over pointer values'
  provenance, so #1037's pointers do not enter it.
* **The scopes** (`LocalNoVolAt`): the blocks of a state's scopes and
  the object being initialised have no volatile bit.

Together, at a redex C reaches, they give `VolAccAt`: an ordinary access
that hits a volatile byte is in a block that is volatile throughout
(D1), and when its lvalue names an object, the object is that block's
(D2 and the instance bounds), so the object, or one it is in, is
declared `volatile`, or its type has a volatile part.

## Design rulings

The coordinator's rulings on the invariant (c-2a-ii settled items),
recorded so that they need not be derived again:

* **17** `rootP` stops at every integer↔pointer conversion, and `RootAt`
  of an evaluated operand is exactly a `.blk` location or pointer into the
  root's block (no `Ptr.amb`, no address, no integer): `Mem.Resolve` of
  `.amb b₁ b₂` may land at `b₂`, so an address-range form would let a
  named access be judged by `x`'s designation while it hits an adjacent
  volatile block.
* **19** Two semantics tests pin both sides of `IntToPtr`:
  `*(int *)((uintptr_t)&x + sizeof x)` with the next block volatile is
  `RedUB` by the touched volatile bits; `*(int *)(uintptr_t)&x` resolves
  to `x` and is defined.
* **20** `rootP (.conv k p ty) = if isPtrTy ty && k != .toBool then
  rootP p else none`: a `toBool` value is an integer whatever the node's
  type. Typing facts of the path (`ChainL`, `ChainP`, member typing) are
  taken from the typing invariant only inside `VolAccAt`'s proof, so
  `DesigOK`'s preservation needs no typing.
* **21** `RootAt` extends to operands not yet evaluated (`.src`, `.op`,
  `.seqd` by their node's root, through `.pend`), so that `DesigOK` is
  kept by every redex step and closed under `Plug` with no typing;
  `DesigOK` has no memory argument.
* **22** `RootAt L a lv b` is split by category: an lvalue root
  (`lv = true`, `rootL`) needs a `.loc (.blk b _)`, a pointer root a
  `.val (.ptr (.blk b _))`, so an ill-typed node (a load of a pointer
  value) is vacuous. Of the values, only the pointer-free ones (`void`,
  `f32`, `f64`, `c32`, `c64`) are at every root; `int`, `undef`, `mixed`,
  `agg` (which may hold pointer fragments), `amb` and address pointers,
  and `.hole` are at none.
* **23** `StateDesig` tracks the full expression being evaluated and the
  call stack's suspended ones, not the enclosing expression a statement
  expression's continuation holds: in the slice that hole is filled only
  with `void` (the `SEHole` forms), which is at every root, because no
  statement expression gives a value (`stmtVal_excluded`, used by
  `stateDesig_step`, so admitting one breaks the build).
* **24** A global whose type has a volatile part (`hasVolatile`) has a
  size (`nameSize` some) in every unit that declares it: an untrusted
  `Admit` conjunct, a completeness limit (it refuses
  `extern volatile T a[];`). Without it, `VolTouch`'s by-designation
  ranges of an unsized array cover only `blk.size / sz * sz` bytes, with
  `sz` the accessing unit's element size, and the block's size is the
  defining unit's. Recovering it is a follow-up.
* **26** The root-volatility lemma needs, at every `.member e c i` of a
  root path, `namedObj X e` of a structure or union type (`NInv.member`):
  without it `(a).x` over `volatile int a[2]` designates a non-volatile
  `int` with `v = false` while its bytes are volatile. The typing
  invariant does not give it (`Typed.lvalue`'s member case asks only
  `memberOk`; #1208). It is `PathTyped`: an untrusted `Admit` conjunct
  over each unit's function bodies, and an `InvAt` field over every
  source expression of the state, kept by C's steps. `Admit.globals`
  stays `Good ∨ hasVolatile`.
* **27** `KidOK` is not vacuous when the root variable has no block
  (`varBlock` none, e.g. `.global _ (some _)`): an evaluated operand of a
  rooted source is at `∃ b, varBlock L a r = some b ∧ RootAt b k`
  (`Red.var` supplies the block). Stated by giving `RootOf` and `RootAt`
  an optional block `ob` (`RootOf … ob e` iff `varBlock L a r = ob`): a
  `.blk` location or pointer is at `ob` only when `ob = some b`, so at
  `ob = none` only unevaluated operands and pointer-free values are
  (PROPOSED: pointer-free values stay at every root, as in item 22).
-/

namespace VerifiedCC.Proof.Lower

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.C VerifiedCC.C.Mem

/-! ### D1: the blocks -/

/-- **D1**: every block with a declared type has no volatile bit, or is
of a type with a volatile part. -/
def VolDeclOK (m : C.Mem) : Prop :=
  ∀ b blk O, m.blocks b = some blk → blk.ty = .declared O →
    (∀ j k, ¬ blk.VolatileAt j k) ∨ hasVolatile O.type = true

/-! ### D2: the named lvalues -/

mutual
/-- The root variable of a named lvalue, through the nodes `namedObj`
follows: a variable, a member, a dereference of a pointer `rootP` roots. -/
def rootL : Ast.Expr → Option VarRef
  | .mk (.var r) _ _ _ => some r
  | .mk (.member e _ _) _ _ _ => rootL e
  | .mk (.deref p _) _ _ _ => rootP p
  | _ => none

/-- The root variable of a pointer expression, through the nodes
`ptrObj` follows: an array's decay, pointer arithmetic, `&*p`, `&e`, a
conversion to a pointer type other than `toBool`, a comma expression's
right operand, a `vlaBoundExpr`'s rest. It stops at a conversion to a
type that is not a pointer, so at every pointer-to-integer conversion,
and so an integer operand of an integer-to-pointer conversion has no
root (c-2a-ii settled item 17): `ptrObj` gives such a node no object
either (`ptrObj_root`). It stops at `toBool`, whose value is an integer
whatever the node's type; a typed one is not of a pointer type
(`ChainT`). -/
def rootP : Ast.Expr → Option VarRef
  | .mk (.conv .arrayDecay a _ _ _) _ _ _ => rootL a
  | .mk (.ptrAdd p _ _ _) _ _ _ => rootP p
  | .mk (.addrOf (.mk (.deref p _) _ _ _)) _ _ _ => rootP p
  | .mk (.addrOf e) _ _ _ => rootL e
  | .mk (.conv k p _ _ _) ty _ _ => if isPtrTy ty && k != .toBool then rootP p else none
  | .mk (.comma _ b) _ _ _ => rootP b
  | .mk (.vlaBoundExpr _ _ b) _ _ _ => rootP b
  | _ => none
end

mutual
/-- **The typing facts of a root path** (`ChainT`), taken from the
typing invariant inside `VolAccAt`'s proof (c-2a-ii settled items 12,
20), over the nodes `rootL` and `rootP` follow: a `toBool` conversion
on the path is not of a pointer type (`Typed.expr`: of `_Bool`). -/
def ChainL : Ast.Expr → Prop
  | .mk (.member e _ _) _ _ _ => ChainL e
  | .mk (.deref p _) _ _ _ => ChainP p
  | _ => True

/-- `ChainL` of a pointer expression. -/
def ChainP : Ast.Expr → Prop
  | .mk (.conv .arrayDecay a _ _ _) _ _ _ => ChainL a
  | .mk (.ptrAdd p _ _ _) _ _ _ => ChainP p
  | .mk (.addrOf (.mk (.deref p _) _ _ _)) _ _ _ => ChainP p
  | .mk (.addrOf e) _ _ _ => ChainL e
  | .mk (.conv k p _ _ _) ty _ _ => (k = .toBool → isPtrTy ty = false) ∧ ChainP p
  | .mk (.comma _ b) _ _ _ => ChainP b
  | .mk (.vlaBoundExpr _ _ b) _ _ _ => ChainP b
  | _ => True
end

/-- The block of the variable `r` in activation `a` of `L`. -/
def varBlock (L : C.Linked) (a : C.Act) : VarRef → Option C.BlockId
  | .local x => a.locals x
  | .global s none => L.resolve a.unit s
  | .global _ (some _) => none

/-- **`e`'s root variable's block is `ob`**: as an lvalue's (`lv`,
`rootL`) or as a pointer's (`rootP`); `ob = none` when the root has no
block (c-2a-ii settled item 27). -/
def RootOf (L : C.Linked) (a : C.Act) (lv : Bool) (ob : Option C.BlockId) (e : Ast.Expr) : Prop :=
  ∃ r, (if lv then rootL e else rootP e) = some r ∧ varBlock L a r = ob

/-- **An operand at a root's block `b`**, of an lvalue (`lv`) or of a
pointer. Evaluated: a location (for an lvalue) or pointer value (for a
pointer) into `b`, exactly (c-2a-ii settled item 17), so `b` is the
root's block (`b = some _`: a root with no block has no evaluated
operand, settled item 27). An ambiguous
pointer (`Ptr.amb`), an address, an integer, an indeterminate value, a
value of bytes (`mixed`, `agg`, which may hold pointer fragments) and a
call in progress are at no root; a pointer-free value (`void`, the
floating and complex ones) is at every root. Not yet evaluated (`.src`,
`.op`, `.seqd`): its own source has its root in `b`, so its value will
be (c-2a-ii settled item 21: so that `DesigOK` holds along every redex
step with no typing). Seen through `.pend`. -/
def RootAt (L : C.Linked) (a : C.Act) (lv : Bool) (b : Option C.BlockId) : C.RExpr → Prop
  | .loc (.blk b' _) _ => lv = true ∧ b = some b'
  | .val (.ptr (.blk b' _)) _ => lv = false ∧ b = some b'
  | .loc _ _ | .val (.ptr _) _ | .val (.int _) _ | .val .undef _ | .val (.mixed _) _ | .val (.agg _) _ | .hole _ => False
  | .val .void _ | .val (.f32 _) _ | .val (.f64 _) _ | .val (.c32 ..) _ | .val (.c64 ..) _ => True
  | .pend _ e => RootAt L a lv b e
  | .src e => RootOf L a lv b e
  | .op n ty _ => ∃ c l, RootOf L a lv b ⟨n, ty, c, l⟩
  | .seqd n ty _ rest => (∃ c l, RootOf L a lv b ⟨n, ty, c, l⟩) ∧ RootAt L a lv b rest

/-- An operand `k` of the source operand `e` is at `e`'s root variable's
block, when `e` has a root; evaluated, it is a location or pointer, so
the root has a block (settled item 27). -/
def KidOK (L : C.Linked) (a : C.Act) (e : Ast.Expr) (k : C.RExpr) : Prop :=
  ∀ lv b, RootOf L a lv b e → RootAt L a lv b k

/-- **D2**, of a runtime expression: at every node, each evaluated
operand lies in its source's root variable's block (`KidOK`, the
operands paired with `kidsOf` or `vmKids`). -/
def DesigOK (L : C.Linked) (a : C.Act) : C.RExpr → Prop
  | .op n _ kids =>
    (∀ es, (kidsOf n = some es ∨ vmKids n = some es) →
      ∀ (i : Nat) e k, es[i]? = some e → kids[i]? = some k → KidOK L a e k) ∧
    DesigOKs L a kids
  | .seqd _ _ _ rest => DesigOK L a rest
  | .pend _ e => DesigOK L a e
  | _ => True
where
  DesigOKs (L : C.Linked) (a : C.Act) : List C.RExpr → Prop
  | [] => True
  | k :: ks => DesigOK L a k ∧ DesigOKs L a ks

/-- D2 of a call-stack frame: its suspended full expression, in its
activation. -/
def FrameDesig (L : C.Linked) : C.Frame → Prop
  | .internal e _ _ a | .pending _ _ _ _ e _ _ a => DesigOK L a e
  | .asm .. => True

/-- **D2 of a state**: its full expression being evaluated, and the
suspended ones of its call stack (`InvAt.desig`). The enclosing
expression a statement expression's continuation holds is not tracked:
it is filled only with `void` (`Step.stmtExprVoid`, the slice's
`SEHole`), which is at every root. -/
def StateDesig (L : C.Linked) : C.State → Prop
  | .stmt _ _ _ stk _ | .ret _ _ _ stk _ | .wait stk _ => ∀ f ∈ stk, FrameDesig L f
  | .expr e _ _ a stk _ => DesigOK L a e ∧ ∀ f ∈ stk, FrameDesig L f
  | .emit _ s => StateDesig L s
  | _ => True

/-! ### The symbols' blocks -/

/-- **Each symbol's block keeps the declared type the startup memory gave
it** (`C.InitBlock`), so that a global's block is of the type of one of
its symbol's declarations (c-2a-ii settled item 13). Memory-level, and
orthogonal to D1. -/
def GlobalTys (L : C.Linked) (m : C.Mem) : Prop :=
  ∀ b s, L.syms[b]? = some s → ∃ blk, m.blocks b = some blk ∧ ∃ blk₀, C.InitBlock L s blk₀ ∧ blk.ty = blk₀.ty

/-! ### The scopes -/

/-- **The scopes' blocks have no volatile bit**: of the blocks `bs`
(a state's scopes and the object being initialised). Approved in
principle (c-2a-ii settled item 1). -/
def LocalNoVolAt (m : C.Mem) (bs : List C.BlockId) : Prop := ∀ b ∈ bs, LocalNoVol m b

end VerifiedCC.Proof.Lower
