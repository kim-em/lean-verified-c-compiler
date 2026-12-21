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
  evaluated operand of a node, a location, a pointer or an integer, whose
  source names an object by its root variable (`rootL`, `rootP`: the
  variable `namedObj` and `ptrObj` reach), lies in that variable's block
  (`RootAt`): the block itself for a location or a pointer into a block,
  and the block's address range, ends included, for an address or an
  integer (a pointer that went through an integer conversion, which
  `ptrObj` follows). It is stated over the source's root variable only,
  not over pointer values' provenance, so #1037's pointers do not enter it.
* **The scopes** (`LocalNoVolAt`): the blocks of a state's scopes and
  the object being initialised have no volatile bit.

Together, at a redex C reaches, they give `VolAccAt`: an ordinary access
that hits a volatile byte is in a block that is volatile throughout
(D1), and when its lvalue names an object, the object is that block's
(D2 and the instance bounds), so the object, or one it is in, is
declared `volatile`, or its type has a volatile part.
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

/-- **`e`'s root variable's block is `b`**: as an lvalue's (`lv`,
`rootL`) or as a pointer's (`rootP`). -/
def RootOf (L : C.Linked) (a : C.Act) (lv : Bool) (b : C.BlockId) (e : Ast.Expr) : Prop :=
  ∃ r, (if lv then rootL e else rootP e) = some r ∧ varBlock L a r = some b

/-- **An operand at a root's block `b`**, of an lvalue (`lv`) or of a
pointer. Evaluated: a location (for an lvalue) or pointer value (for a
pointer) into `b`, exactly (c-2a-ii settled item 17). An ambiguous
pointer (`Ptr.amb`), an address, an integer, an indeterminate value, a
value of bytes (`mixed`, `agg`, which may hold pointer fragments) and a
call in progress are at no root; a pointer-free value (`void`, the
floating and complex ones) is at every root. Not yet evaluated (`.src`,
`.op`, `.seqd`): its own source has its root in `b`, so its value will
be (c-2a-ii settled item 21: so that `DesigOK` holds along every redex
step with no typing). Seen through `.pend`. -/
def RootAt (L : C.Linked) (a : C.Act) (lv : Bool) (b : C.BlockId) : C.RExpr → Prop
  | .loc (.blk b' _) _ => lv = true ∧ b' = b
  | .val (.ptr (.blk b' _)) _ => lv = false ∧ b' = b
  | .loc _ _ | .val (.ptr _) _ | .val (.int _) _ | .val .undef _ | .val (.mixed _) _ | .val (.agg _) _ | .hole _ => False
  | .val .void _ | .val (.f32 _) _ | .val (.f64 _) _ | .val (.c32 ..) _ | .val (.c64 ..) _ => True
  | .pend _ e => RootAt L a lv b e
  | .src e => RootOf L a lv b e
  | .op n ty _ => ∃ c l, RootOf L a lv b ⟨n, ty, c, l⟩
  | .seqd n ty _ rest => (∃ c l, RootOf L a lv b ⟨n, ty, c, l⟩) ∧ RootAt L a lv b rest

/-- An operand `k` of the source operand `e` is at `e`'s root variable's
block, when `e` has one. -/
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
