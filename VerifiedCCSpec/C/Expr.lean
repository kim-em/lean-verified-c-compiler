/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.C.Program
import VerifiedCCSpec.C.Env
import VerifiedCCSpec.C.Builtins
import VerifiedCCSpec.C.Subobject
import VerifiedCCSpec.C.Varargs
import LeanCFrontend.Check.WellTyped
import VerifiedCCSpec.C.FltCompound
import VerifiedCCSpec.C.BitField
import VerifiedCCSpec.C.EvalOrder

/-!
# Expressions

Expressions are evaluated by small steps over the frontend's elaborated
expressions (`LeanCFrontend.Ast.Expr`), in the style of Plotkin's
structural operational semantics. A runtime expression (`RExpr`) is the
frontend's expression as far as it has been evaluated: an untouched
subexpression (`src`), a value or a designated object (`val`, `loc`), or
a node of the frontend's AST (`op`) whose operands are runtime
expressions. Any operand of a node may take the next step
(`Plug`), so the nondeterminism of unsequenced evaluation is the choice of
operand (C11 6.5p3, 5.1.2.3p3: unsequenced evaluations may interleave).
Sequenced operators (`&&`, `||`, `?:`, the comma) evaluate their first
operand alone, then continue with the chosen remainder (`seqd`).

Each value carries the footprint of the accesses its evaluation made
in the current full expression (`Footprint`), each marked with whether it
is sequenced before the value computation of the expression (`settled`:
it happened before a sequence point inside it). When a node with
unsequenced operands combines them, a side effect on a scalar object in
one operand together with an access to the same object in another is
undefined (C11 6.5p2: `NoConflict`), sequence points inside the operands
notwithstanding; a store, or the update of `++`/`--`, unsequenced with a
side effect of its operands on the same object is undefined too
(`WriteClash`, for `i = i++`), unless a sequence point inside the operand
orders that side effect before the operand's value (`i = (i++, i)`).

`Red` is the rule for one redex. A redex of the slice that has every
operand evaluated and no `Red` step is undefined behaviour
(`RedInSlice`, used by `Step.exprUB`); the reason is given at each rule,
with the clause of the standard. Function calls are handled by the state
rules (`VerifiedCCSpec/C/Step.lean`).
-/

namespace VerifiedCC.C

open LeanCFrontend LeanCFrontend.Ast

/-! ### Footprints -/

/-- A pointer conversion from `src` to `dst` between pointers to the
same integer type, or the same structure or union, that changes only its
qualifiers: the result points to the same object as the operand, with
the same type (6.3.2.3p2). Integer pointees cover the byte types, which
`Touch.repr` matters for, and structures and unions the bases of member
accesses (`ptrCast`); any other conversion is treated as possibly
changing the type. -/
def qualOnlyPtrConv (src dst : QualType) : Bool :=
  match src.ty, dst.ty with
  | .pointer (.mk (.int a) _ _), .pointer (.mk (.int b) _ _) => decide (a = b)
  | .pointer (.mk (.composite a) _ _), .pointer (.mk (.composite b) _ _) => decide (a = b)
  | _, _ => false

/-- Whether a pointer conversion to `dst` of the pointer `x` changes only
qualifiers once the chain of conversions `x` ends is followed back to
where it starts. `pointerToPointer` conversions and identity casts
(`.cast` of a pointer to its own type) are passed through, a comma
expression is taken to its right operand, whose value it is (C17
6.5.17p2), an assignment to its converted right operand, whose value it
stores and is (6.5.16p3, `Red.assign`), a conditional to both of its arms, one of whose values it
is (6.5.15p4), each judged on its own, `&*q` to `q`, which it is
(6.5.3.2p3), and `q + 0` to `q`, which it is when it is defined (6.5.6p8:
`q` points into an object or is one past it; for a null `q` it is
undefined, whatever its classification): so `&u` for `(union U *)(void *)&u`,
`(union U *)(0, (void *)&u)`, `(union U *)(k ? (void *)&u : (void
*)&u)`, `(union U *)&*(unsigned char *)(void *)&u` and `(union U
*)((unsigned char *)&u + 0)`. A pointer converted to another type and
back compares equal to the original (C17 6.3.2.3p1, p7; equality alone
does not fix which object it designates, 6.5.9p6), and in this model
each conversion keeps the pointer's value (`Conv.ptrToPtr`,
`Conv.castPtr`), so the object such a chain points to is the one its
start points to, with the start's type:
whether the chain changes more than qualifiers is decided against the
start (`qualOnlyPtrConv`), not against the last conversion's operand.
Syntactic and conservative: `qualOnlyPtrConv` recognises integer and
composite pointees only, so a round trip such as `(int **)(void *)&p`
counts as changing the type.
(Void-pointer intake, #221: `((union U *)(void *)&u)->c` is a member
access, as `u.c` is, while `(unsigned char *)(void *)&u.i` is still a
character view of `u.i`.) This syntactic classification is replaced by
subobject provenance (ledger decision 52, after the C17-profile
redesign). -/
def ptrConvQualOnly (dst : QualType) : Ast.Expr → Bool
  | .mk (.conv .pointerToPointer x _ _ _) .. => ptrConvQualOnly dst x
  | .mk (.conv .cast x _ _ _) .. => ptrConvQualOnly dst x
  | .mk (.comma _ r) .. => ptrConvQualOnly dst r
  | .mk (.assign _ r) .. => ptrConvQualOnly dst r
  | .mk (.cond _ t e) .. => ptrConvQualOnly dst t && ptrConvQualOnly dst e
  | .mk (.addrOf (.mk (.deref q _) ..)) .. => ptrConvQualOnly dst q
  | .mk (.ptrAdd q (.mk (.intConst 0) ..) _ _) .. => ptrConvQualOnly dst q
  | e => qualOnlyPtrConv e.ty dst

mutual
/-- Whether the pointer `q` is, syntactically, a conversion of a pointer to
another type (`(union U *)&x`): a pointer-to-pointer conversion that
changes more than qualifiers (`qualOnlyPtrConv`) or one from an integer
(`(union U *)(unsigned long)&x`), through identity casts
(`.cast`: a cast of a pointer to its own type), conditionals,
comma expressions (and a VLA type name's `vlaBoundExpr`, whose value is
its `rest`'s), pointer arithmetic and assignments (whose value is the
stored one, 6.5.16p3), or the address or decay of an
lvalue whose structure or union is reached through one
(`memberBaseCast`: `&*q` is `q`, 6.5.3.2p3; `&((struct S *)&x)->m`,
`((struct S *)&x)->a` decayed). -/
def ptrCast : Ast.Expr → Bool
  | .mk (.conv .pointerToPointer x _ _ _) ty .. => !ptrConvQualOnly ty x || ptrCastBase x
  | .mk (.conv .cast x _ _ _) .. => ptrCast x
  | .mk (.conv .intToPointer _ _ _ _) .. => true
  | .mk (.cond _ t e) .. => ptrCast t || ptrCast e
  | .mk (.comma _ r) .. => ptrCast r
  | .mk (.vlaBoundExpr _ _ r) .. => ptrCast r
  | .mk (.ptrAdd q _ _ _) .. => ptrCast q
  | .mk (.assign _ r) .. => ptrCast r
  | .mk (.addrOf a) .. => memberBaseCast a
  | .mk (.conv .arrayDecay a _ _ _) .. => memberBaseCast a
  | _ => false

/-- `ptrCast` of the starts of the chain `q` (as `ptrConvQualOnly`
follows it), structurally: the pointer conversions and identity casts of
the chain, the right operands of its comma expressions and assignments,
both arms of its conditionals and the operand `q'` of its `&*q'` and
`q' + 0` are
passed through without a check of their own, and each start is checked
by `ptrCast`. Whether the chain changes more than qualifiers, its starts
against its destination type, is `ptrConvQualOnly`'s part of the
`pointerToPointer` arm of `ptrCast`. -/
def ptrCastBase : Ast.Expr → Bool
  | .mk (.conv .pointerToPointer x' _ _ _) .. => ptrCastBase x'
  | .mk (.conv .cast x' _ _ _) .. => ptrCastBase x'
  | .mk (.conv .intToPointer _ _ _ _) .. => true  -- as in `ptrCast`
  | .mk (.cond _ t' e') .. => ptrCastBase t' || ptrCastBase e'
  | .mk (.comma _ r') .. => ptrCastBase r'
  | .mk (.ptrAdd q' (.mk (.intConst 0) ..) _ _) .. => ptrCastBase q'
  | .mk (.ptrAdd q' _ _ _) .. => ptrCast q'
  | .mk (.assign _ r') .. => ptrCastBase r'
  | .mk (.addrOf (.mk (.deref q' _) ..)) .. => ptrCastBase q'
  | .mk (.addrOf a') .. => memberBaseCast a'
  | .mk (.conv .arrayDecay a' _ _ _) .. => memberBaseCast a'
  | _ => false

/-- Whether the lvalue `e`, or the structure or union a member access goes
through, is reached through such a conversion (`((union U *)&x)->c`,
`((struct S *)&x)->a[0].c`). C17 makes the access undefined unless such
an object is there (6.5.2.3p4); the semantics does not check that
(`Red.member` checks the offset and size only), so as a model rule the
access is taken as one that may be to the representation of whatever
object the bytes belong to (here `x`'s). The rule is syntactic, so a
conversion back to an enclosing union (`((union U *)&g.i)->c`, with `g` a
`union U`, 6.7.2.1p16) is flagged too, conservatively. -/
def memberBaseCast : Ast.Expr → Bool
  | .mk (.member e ..) .. => memberBaseCast e
  | .mk (.deref q _) .. => ptrCast q
  | _ => false
end

mutual
/-- Whether an access through the lvalue `e` may be an access to the
representation of an object of another type (`Touch.repr`): it is not
known, from the syntax, to designate a declared object. A variable
designates its object (6.5.1p2), a compound literal its unnamed object
(6.5.2.5p4), a member access (`.`, `->`) that member
(C17 6.5.2.3p3, p4), unless its structure or union is reached through a
pointer converted from another type (`memberBaseCast`), and an element of an array one of these designates
(`u.b[1]`, `*u.b`) that element (6.5.2.1p2, 6.3.2.1p3, 6.5.6p8), and
`*&e` what `e` designates (6.5.3.2p3). Such an
object is a declared object of its own type, distinct from any other
member of a union it overlaps (6.2.5p20, 6.7.2.1p6). Any other lvalue
may be such an access: a dereferenced pointer (`*(unsigned char *)&x`,
6.3.2.3p7, 6.5p7), and the rest, conservatively. -/
def lvRepr : Ast.Expr → Bool
  | .mk (.var _) .. | .mk (.compoundLit ..) .. => false
  | .mk (.member e ..) .. => memberBaseCast e
  | .mk (.deref q _) .. => elemRepr q
  | _ => true
/-- `lvRepr` of `*q`: false when `q` is the address of an lvalue that
`lvRepr` does not flag (`*&g.c` designates `g.c`, 6.5.3.2p3), points into
an array designated by such an lvalue (as for `arrRepr`), or is a conditional
whose two arms are such pointers (6.5.15p4, p6), a comma expression whose
right operand is one (6.5.17p2), an assignment that stores one (its
value, 6.5.16p3), or a conversion of such a
pointer that changes only qualifiers (`*(const char *)&g.c`) or nothing
(an identity cast, `*(unsigned char *)g.b`), or the
such a pointer plus the constant 0 (`*(&g.c + 0)`, `*((&g.c + 0) + 0)`,
6.5.6p7, p8). -/
def elemRepr : Ast.Expr → Bool
  | .mk (.addrOf a) .. => lvRepr a
  | .mk (.cond _ t e) .. => elemRepr t || elemRepr e
  | .mk (.comma _ r) .. => elemRepr r
  | .mk (.assign _ r) .. => elemRepr r
  | .mk (.vlaBoundExpr _ _ r) .. => elemRepr r
  | .mk (.conv .pointerToPointer x _ _ _) ty .. => !ptrConvQualOnly ty x || elemReprBase x
  | .mk (.conv .cast x _ _ _) .. => elemRepr x
  | .mk (.conv .arrayDecay a _ _ _) .. => lvRepr a
  | .mk (.ptrAdd q (.mk (.intConst 0) ..) _ _) .. => elemRepr q
  | .mk (.ptrAdd q _ _ _) .. => arrRepr q
  | _ => true
/-- `elemRepr` of the starts of the chain `q`, structurally (as `ptrCastBase`). -/
def elemReprBase : Ast.Expr → Bool
  | .mk (.conv .pointerToPointer x' _ _ _) .. => elemReprBase x'
  | .mk (.conv .cast x' _ _ _) .. => elemReprBase x'
  | .mk (.addrOf (.mk (.deref q' _) ..)) .. => elemReprBase q'
  | .mk (.addrOf a') .. => lvRepr a'
  | .mk (.cond _ t' e') .. => elemReprBase t' || elemReprBase e'
  | .mk (.comma _ r') .. => elemReprBase r'
  | .mk (.assign _ r') .. => elemReprBase r'
  | .mk (.conv .arrayDecay a' _ _ _) .. => lvRepr a'
  | .mk (.ptrAdd q' (.mk (.intConst 0) ..) _ _) .. => elemReprBase q'
  | .mk (.ptrAdd q' _ _ _) .. => arrRepr q'
  | _ => true
/-- False when the pointer `q` points into an array designated by an
lvalue that `lvRepr` does not flag: its decay, plus an index, or the
address of such an element (`&g.b[0] + 1`, `&*q` being `q`, 6.5.3.2p3),
through conditionals, comma expressions, assignments, qualifier-only
conversions and identity casts. An index added to
the address of a non-array (`&g.c + 1`) is flagged: the result does not
point into `g.c` (6.5.6p7, p8). -/
def arrRepr : Ast.Expr → Bool
  | .mk (.conv .arrayDecay a _ _ _) .. => lvRepr a
  | .mk (.ptrAdd q _ _ _) .. => arrRepr q
  | .mk (.addrOf (.mk (.deref q _) ..)) .. => arrRepr q
  | .mk (.cond _ t e) .. => arrRepr t || arrRepr e
  | .mk (.comma _ r) .. => arrRepr r
  | .mk (.assign _ r) .. => arrRepr r
  | .mk (.vlaBoundExpr _ _ r) .. => arrRepr r
  | .mk (.conv .pointerToPointer x _ _ _) ty .. => !ptrConvQualOnly ty x || arrReprBase x
  | .mk (.conv .cast x _ _ _) .. => arrRepr x
  | _ => true
/-- `arrRepr` of the starts of the chain `q`, structurally (as `ptrCastBase`). -/
def arrReprBase : Ast.Expr → Bool
  | .mk (.conv .pointerToPointer x' _ _ _) .. => arrReprBase x'
  | .mk (.conv .cast x' _ _ _) .. => arrReprBase x'
  | .mk (.conv .arrayDecay a' _ _ _) .. => lvRepr a'
  | .mk (.ptrAdd q' (.mk (.intConst 0) ..) _ _) .. => arrReprBase q'
  | .mk (.ptrAdd q' _ _ _) .. => arrRepr q'
  | .mk (.addrOf (.mk (.deref q' _) ..)) .. => arrReprBase q'
  | .mk (.cond _ t' e') .. => arrReprBase t' || arrReprBase e'
  | .mk (.comma _ r') .. => arrReprBase r'
  | .mk (.assign _ r') .. => arrReprBase r'
  | _ => true
end

mutual
/-- Whether the pointer `q` that a member path starts from (`memberPath`,
`((S *)q)->c`) is one the syntax ties to an object, as far as it can: a
chain of pointer conversions down to a pointer read from an object
(`((const struct normal_encoding *)enc)->type[i]`, `enc` a parameter),
or the address or the decay of an lvalue `lvRepr` does not flag whose
base is itself such a root (`lvBase`: `((union u *)&g.i)->c`). A pointer
read from an object records nothing of how its value was formed
(docs/C-SEMANTICS.md, `c17-171` (c)). Pointer arithmetic (`(union u *)(&g.c
+ 2 - 2)`, past `g.c`, C17 6.5.6p8), also below a member access
(`(union u *)&(&g.s + 2 - 2)->b`), the address of a member reached
through a converted pointer (`(union u *)&((struct fake *)&g.i)->first`,
6.5.2.3p4) or a call's result (`(union u *)&f()->b`), an integer
converted to a pointer and any other form are not: their paths keep
`lvRepr`'s flag. Nor is the decay of an array with no element, of
length 0 (GNU C) or of no fixed length (a flexible array member, a
variable length array): its decay points at no element whose members
could be designated (C17 6.7.6.2p1, 6.7.2.1p18). -/
def ptrRoot : Ast.Expr → Bool
  | .mk (.conv .pointerToPointer x _ _ _) .. => ptrRoot x
  | .mk (.conv .cast x _ _ _) .. => ptrRoot x
  | .mk (.conv .lvalue _ _ _ _) .. => true
  | .mk (.addrOf a) .. => !lvRepr a && lvBase a
  | .mk (.conv .arrayDecay a _ _ _) .. =>
    !lvRepr a && lvBase a && (a.ty.ty matches .array _ (.fixed (_ + 1)))
  | _ => false
/-- Whether the lvalue `a` is a variable, a compound literal, or a member
of one, or of `*q` with `q` a `ptrRoot`, to any depth: the base an
address or a decay `ptrRoot` accepts. -/
def lvBase : Ast.Expr → Bool
  | .mk (.var _) .. | .mk (.compoundLit ..) .. => true
  | .mk (.member a _ _) .. => lvBase a
  | .mk (.deref q _) .. => ptrRoot q
  | _ => false
end

mutual
/-- The member path an lvalue `e` names, if it is a member access or an
element of an array a member access names, with no pointer conversion
after the first member access: the composite the first access selects
from, and each step after it, `some i` for member `i` and `none` for an
element (`p->c`: `p`'s composite, `[some c]`; `((struct S *)q)->b[i]`:
`S`, `[some b, none]`; `*&p->c` as `p->c`). A path starts only at a
member access of a variable, a compound literal or `*q` with `q` a
`ptrRoot`; a member access of anything else with no path has none, so a
rejected step is not dropped by a later member access
(`(((union z *)&k.i)->arr + 2 - 2)->b`). An index is a step only on the
decay of a member array: not on the address of a scalar member
(`*(&g.s.a + 1)`, one past `a`, C17 6.5.6p8) nor after another index
(`*(g.s.a + 2 - 2)`). Syntax only; `MemberRepr` checks the path against
the block's declared layout (`pathAt`). -/
def memberPath : Ast.Expr → Option (CompositeId × List (Option Nat))
  | .mk (.member a c i) .. =>
    match memberPath a with
    | some (r, s) => some (r, s ++ [some i])
    | none =>
      match a with
      | .mk (.var _) .. | .mk (.compoundLit ..) .. => some (c, [some i])
      | .mk (.deref q _) .. => if ptrRoot q then some (c, [some i]) else none
      | _ => none
  | .mk (.deref q _) .. => addrPath q
  | _ => none
/-- `memberPath` of `*q`: `q` is the address of a member lvalue, the
decay of a member array (its element 0), or that decay plus an index. -/
def addrPath : Ast.Expr → Option (CompositeId × List (Option Nat))
  | .mk (.addrOf a) .. => memberPath a
  | .mk (.conv .arrayDecay a _ _ _) .. => (memberPath a).map fun (r, s) => (r, s ++ [none])
  | .mk (.ptrAdd (.mk (.conv .arrayDecay a _ _ _) ..) _ _ _) .. =>
    (memberPath a).map fun (r, s) => (r, s ++ [none])
  | _ => none
end

/-- Whether, in an object of type `t` with the composite table `cs`, the
member path `s` (`memberPath`) leads from offset 0 to byte offset `off`
and ends at a scalar of type `a`: each member step selects that member,
no bit-field, whose bytes hold `off` (C17 6.7.2.1p6, p15, p16), and
each element step an element of that array (6.5.2.1p2; the member's
bytes already bound it, 6.5.6p8). -/
def pathAt (T : Target) (cs : Array Composite) (es : Array EnumInfo) : CType → Nat → List (Option Nat) → CType → Bool
  | t, off, [], a => off == 0 && t == a
  | .composite c, off, some i :: s, a =>
    match cs[c]? with
    | some d =>
      match d.members[i]? with
      | some mb =>
        mb.bitField.isNone && mb.offset ≤ off &&
          (match objSize T cs es mb.type.ty with
           | some sz => off < mb.offset + sz
           | none => false) &&
          pathAt T cs es mb.type.ty (off - mb.offset) s a
      | none => false
    | none => false
  | .array (.mk el _ _) (.fixed _), off, none :: s, a =>
    match objSize T cs es el with
    | some sz => sz != 0 && pathAt T cs es el (off % sz) s a
    | none => false
  | _, _, _, _ => false

/-- The representation flag (`Touch.repr`) of a scalar access through
the lvalue `e` at offset `off` of block `b` in `m` (decision 52, ledger
182 (a)): `lvRepr e`, except for a member path (`memberPath`), which
`lvRepr` flags when its first structure or union is reached through a
converted pointer (`memberBaseCast`). The flag is cleared where the
block's declared type (`Block.ty`) is the path's first composite and
the block has its size, so that the composite, which the member access
fits in the block (`Red.member`), is the whole declared object, the path
has at most one element step, which its member's bytes then bound (an
index of `a[0][2]` or `r[0].a[1]` could cross into the next row or
element, C17 6.5.6p8), and the path, member by member, ends at `off` at a
scalar of the access's type
(`pathAt`: `((const struct normal_encoding *)enc)->type[i]` for a
declared `struct normal_encoding`, `((union u *)&g.i)->c` for a declared
`union u g`; not `((struct fake *)&g.i)->c`, with no `struct fake`
there, nor a member of a `union u` that is itself a member or element
of the declared object, whose instance the offset does not determine).
It is also cleared in storage with no declared type or none available
(`untyped`, `unknown`), where the model does not consult C17's
effective-type rules (6.5p6). Both are more defined than `lvRepr`
(docs/C-SEMANTICS.md, `c17-171`). Any other lvalue keeps `lvRepr`'s
answer. Never `true` where `lvRepr e` is `false`
(`Frontend.MemberReprFacts`). -/
def MemberRepr (m : Mem) (b : BlockId) (off : Nat) (e : Ast.Expr) : Bool :=
  lvRepr e && !(match memberPath e with
    | none => false
    | some (c, s) =>
      match m.blocks b with
      | some blk =>
        match blk.ty with
        | .declared O =>
          O.type.ty == .composite c && objSize O.target O.comps O.enums O.type.ty == some blk.size &&
            s.count none ≤ 1 && pathAt O.target O.comps O.enums O.type.ty off s e.ty.ty
        | .untyped | .unknown => true
      | none => true)

/-- What an access is of, for C11 6.5p2 (`Touch.Same`): a whole complex
object (`whole`, a load or store of a complex chunk), a part of one
designated by `__real__` or `__imag__` (`part`, an element of the
complex object, 6.2.5p13), or anything else (`plain`). -/
inductive TouchKind where
  | plain
  | whole
  | part
  /-- An access whose object the semantics cannot determine: through an
  lvalue that does not name its object from a declared one (`rootedLv`),
  on bytes that two members of one union may share in the block's
  declared layout, or where that layout is not known for certain
  (`SharedBytes`, `unionShared`, which then answer `true` even in a
  block with no union). Recorded so by the scalar and aggregate
  producers (`touchKindAt`, `aggKindAt`) and for the touches a block's
  entry makes for an inline-asm register output through such an lvalue
  (`asmKindAt`; memory operands make none, and register inputs are
  evaluated as expressions); direct bit-field accesses keep their kind. Such an access may be to any of the
  union's members there, distinct objects (C17 6.2.5p20), so it is not
  taken for the same scalar object as any other access (`Touch.Same`):
  more defined than C17 where it is in fact to the same member
  (docs/C-SEMANTICS.md, *Unsequenced accesses*, `touchKindAt`). `k` is
  the kind the access would have otherwise (`touchKind`), which
  `TouchKind.base` recovers. -/
  | opaque (k : TouchKind)
  deriving DecidableEq, Repr

/-- Whether the kind is `TouchKind.opaque`. -/
@[simp] def TouchKind.isOpaque : TouchKind → Bool
  | .opaque _ => true
  | _ => false

/-- The kind with `TouchKind.opaque` taken off: the kind the access
would have if no access were opaque. -/
@[simp] def TouchKind.base : TouchKind → TouchKind
  | .opaque k => k.base
  | k => k

/-- One access, by an evaluation, to `size` bytes at offset `off` of
object `blk`: a read (value computation) or a write (side effect).
`settled`: the access is sequenced before the value computation of the
expression whose footprint it is in, because a sequence point inside
that expression comes after it (the first operand of `,`, `&&`, `||`,
`?:`, C11 6.5.17p2, 6.5.13p4, 6.5.14p4, 6.5.15p4; a call's designator and
arguments, 6.5.2.2p10). A read is a value computation of an operand, so
it always precedes the value computation of the node using it; a write
that is not settled may still be pending (6.5.2.4p2, 6.5.16p3).
`byCall`: the access was settled by a completed call, as a designator's
or argument's access when the call returns (6.5.2.2p10: the sequence
point before the actual call; `Footprint.settleCall`), and so it comes
before the execution of that call's body. A later comma or other
sequence point keeps the marker. Only the read of a compound assignment
tells the two kinds of settling apart (`CompoundNoConflict`).
`repr`: the access is through an lvalue that may access the
representation of another object (`lvRepr`); used only for a byte
access (`Touch.Same`).
`kind`: what the access is of, for `Touch.Same` (`touchKindAt`). -/
structure Touch where
  write : Bool
  blk : BlockId
  off : Nat
  size : Nat
  settled : Bool := false
  byCall : Bool
  repr : Bool
  kind : TouchKind
  deriving DecidableEq, Repr

/-- A pointer-to-pointer conversion from `src` to `dst` that changes
only the pointed-to type's qualifiers (`(const double *)p`). -/
def ptrQualOnly (src dst : QualType) : Bool :=
  match src.ty, dst.ty with
  | .pointer a, .pointer b => CType.same a.ty b.ty
  | _, _ => false

/-- Whether `e` designates an lvalue that `base` accepts, as an lvalue
(`ptr = false`) or as a pointer to it (`ptr = true`), through the forms
that designate what their operand does: a statement expression whose
value is one (a GNU extension, which `Step.stmtExprLoc` leaves for the
enclosing expression to access), as an lvalue or as a pointer, `*p` of
such a pointer, and as pointers `&e`, `p + 0` (C11 6.5.3.2p4 and its
footnote: `*&E` is `E`; 6.5.6p8), a cast that changes only the
pointed-to type's qualifiers or nothing (6.3.2.3p2), a comma expression
whose right operand is such a pointer (6.5.17p2), an assignment of such a
pointer (`p = &s.z`, whose value is the pointer stored, 6.5.16p3, not a
read of `p`), and a conditional both
of whose arms are (6.5.15p4: the result is one of them); and, as a
pointer into what it designates, the decayed array `a` plus any index
(`a[i]`, 6.5.2.1p2, 6.3.2.1p3: an element of the array `a` designates,
for a member array `s.z[1]`, within the member; no part of a complex
object is an array, so for `isPartLv` it never applies). A pointer read
from an object, or converted to another pointed-to type, is not
followed (`isPartLv`, `isMemberLv`). -/
def lvThrough (base : Ast.Expr → Bool) : Bool → Ast.Expr → Bool
  | false, .mk (.stmtExpr _ _ (some v)) _ _ _ => lvThrough base false v
  | false, .mk (.deref p _) _ _ _ => lvThrough base true p
  | false, e => base e
  | true, .mk (.stmtExpr _ _ (some v)) _ _ _ => lvThrough base true v
  | true, .mk (.addrOf v) _ _ _ => lvThrough base false v
  | true, .mk (.ptrAdd (.mk (.conv .arrayDecay a _ _ _) _ _ _) _ _ _) _ _ _ => lvThrough base false a
  | true, .mk (.ptrAdd q (.mk (.intConst 0) _ _ _) _ _) _ _ _ => lvThrough base true q
  | true, .mk (.conv .pointerToPointer x _ _ _) ty _ _ => ptrQualOnly x.ty ty && lvThrough base true x
  | true, .mk (.conv .cast x _ _ _) _ _ _ => lvThrough base true x
  | true, .mk (.comma _ r) _ _ _ => lvThrough base true r
  | true, .mk (.vlaBoundExpr _ _ r) _ _ _ => lvThrough base true r
  | true, .mk (.assign _ r) _ _ _ => lvThrough base true r
  | true, .mk (.cond _ t e) _ _ _ => lvThrough base true t && lvThrough base true e
  | true, _ => false

/-- Whether the lvalue `e` designates a part of a complex object:
`__real__` or `__imag__`, through the forms of `lvThrough`
(`({ __real__ z; })`, `*&__real__ z`, `*(const double *)&__real__ z`). -/
def isPartLv (e : Ast.Expr) : Bool :=
  lvThrough (fun | .mk (.complexPart ..) _ _ _ => true | _ => false) false e

/-- Whether the lvalue `e` is a member designator (`s.m`, `p->m`), or
an element of a member array (`s.z[1]`), through the forms of
`lvThrough` (`({ s.z; })`, `*&s.z`, `*((&s.z + 0) + 0)`;
`Red.complexPartLoc`). -/
def isMemberLv (e : Ast.Expr) : Bool :=
  lvThrough (fun | .mk (.member ..) _ _ _ => true | _ => false) false e

/-- The kind of an access of chunk `c` through the lvalue `e`. -/
def touchKind (c : Chunk) (e : Ast.Expr) : TouchKind :=
  if c.isCplx then .whole else if isPartLv e then .part else .plain

mutual
/-- Whether the lvalue `e` names its object from a declared one by its
syntax alone: a variable (6.5.1p2) or a compound literal (6.5.2.5p4), a
member of such an lvalue (6.5.2.3p3), an element of an array such an
lvalue designates (`a[k]`, `*a`: 6.5.2.1p2, 6.3.2.1p3), a part of a
complex such an lvalue designates (`__real__ z`, a GNU extension whose
part is an element of the complex object, 6.2.5p13), or `*&a` for such
an `a` (6.5.3.2p3). An index is recognised in the form `.ptrAdd` of an
array decay only: a `.vmPtrAdd` (a row of a variably modified array) is
not rooted. The object designated is then fixed by the
lvalue, a member of a union included, whatever the union holds: for a
C17-valid access, an index within the array (6.5.6p8). Anything else is
not: below a dereference of a pointer read from an object or returned
by a call, a conversion, a conditional, a comma or an assignment, pointer
arithmetic other than that `.ptrAdd` index, or a statement
expression (all classified as not rooted, conservatively: an access that
is not rooted may only become `TouchKind.opaque`, which removes
conflicts). -/
def rootedLv : Ast.Expr → Bool
  | .mk (.var _) .. | .mk (.compoundLit ..) .. => true
  | .mk (.member a _ _) .. => rootedLv a
  | .mk (.complexPart _ a) .. => rootedLv a
  | .mk (.deref q _) .. => rootedPtr q
  | _ => false
/-- `rootedLv` of `*q`: `q` is `&a`, the decay of an array `a`, or that
decay plus an index, for a rooted `a`. -/
def rootedPtr : Ast.Expr → Bool
  | .mk (.addrOf a) .. => rootedLv a
  | .mk (.conv .arrayDecay a _ _ _) .. => rootedLv a
  | .mk (.ptrAdd (.mk (.conv .arrayDecay a _ _ _) ..) _ _ _) .. => rootedLv a
  | _ => false
end

/-- The size of member `mb`'s storage, if the layout gives one
(`layoutSize`). -/
def memberExtent (T : Target) (cs : Array Composite) (es : Array EnumInfo) (mb : Member) : Option Nat :=
  layoutSize T cs es mb.type.ty

/-- Whether byte `off` of an object of type `t` (with the unit's
composite table `cs`) may lie in two or more members of one union, at any
depth: a union two or more of whose members cover the byte (their whole
extent, padding included), or a member or element the byte lies in that
has such a byte at the corresponding offset. A byte one member chain alone
covers, or a structure's padding, is not. Wherever the layout is not
known for certain, the answer is `true`: a composite missing from the
table, a member of unknown extent (a flexible array member), a union
with a bit-field member, an array element of unknown or zero size, and fuel
running out (a traversal budget for the composite and array nesting
together). A
structure's bit-fields are left out: adjacent bit-fields may share a
byte (6.7.2.1p11), but a bit-field is of integer type, so it contains no
union, and the structure's members are distinct objects, not members of
one union; any union sharing of those bytes comes from an enclosing
union, which that union's own level answers (`true` for a union with a
bit-field member).
An
answer of `true` only removes conflicts (`TouchKind.opaque`). -/
def unionShared (T : Target) (cs : Array Composite) (es : Array EnumInfo) : Nat → CType → Nat → Bool
  | 0, _, _ => true
  | fuel + 1, .composite c, off =>
    match cs[c]? with
    | none => true
    | some d =>
      let ms := if d.isUnion then d.members.toList else d.members.toList.filter (·.bitField.isNone)
      if ms.any (fun mb => mb.bitField.isSome || (memberExtent T cs es mb).isNone) then true
      else
        let cover := ms.filter fun mb =>
          mb.offset ≤ off && (match memberExtent T cs es mb with
            | some sz => off < mb.offset + sz
            | none => true)
        match cover with
        | [] => false
        | [mb] => unionShared T cs es fuel mb.type.ty (off - mb.offset)
        | _ :: _ :: _ => true
  | fuel + 1, .array (.mk el _ _) _, off =>
    match layoutSize T cs es el with
    | some (sz + 1) => unionShared T cs es fuel el (off % (sz + 1))
    | _ => true
  | _ + 1, _, _ => false

/-- Whether one of the `n` bytes at offset `off` of block `b` in `m` may lie
in two members of a union in the block's declared layout (`unionShared`,
with fuel the composite table's size plus the block's size plus one: a
traversal budget, which nesting can exceed (`unsigned char a[1][1][1][1]`
needs more than its fuel of 2), and running out answers `true`). A block
whose declared type does not have its size answers `true`. Storage with no declared type, or whose declaration is not
available (`untyped`, `unknown`), and a block that is not there, answer
`false`: the semantics does not know their layout, and keeps the
syntactic classification there (docs/C-SEMANTICS.md, *Not yet kept out*). -/
def SharedBytes (m : Mem) (b : BlockId) (off n : Nat) : Bool :=
  match m.blocks b with
  | some blk =>
    match blk.ty with
    | .declared O =>
      !(objSize O.target O.comps O.enums O.type.ty == some blk.size) ||
        (List.range n).any fun i =>
          unionShared O.target O.comps O.enums (O.comps.size + blk.size + 1) O.type.ty (off + i)
    | .untyped | .unknown => false
  | none => false

/-- The kind of an access of chunk `c` through the lvalue `e` at offset
`off` of block `b` in `m`: `TouchKind.opaque` when `e` is not rooted
(`rootedLv`) and one of the accessed bytes may lie in two members of a
union (`SharedBytes`), and `touchKind c e` otherwise. -/
def touchKindAt (m : Mem) (b : BlockId) (off : Nat) (c : Chunk) (e : Ast.Expr) : TouchKind :=
  if !rootedLv e && SharedBytes m b off c.size then .opaque (touchKind c e) else touchKind c e

/-- The kind of the byte `off` of an aggregate access through the lvalue
`e` in block `b` of `m` (`aggTouchesAt`, `aggBitsAt`): `TouchKind.opaque` as for
`touchKindAt`, and `plain` otherwise. -/
def aggKindAt (m : Mem) (b : BlockId) (e : Ast.Expr) (off : Nat) : TouchKind :=
  if !rootedLv e && SharedBytes m b off 1 then .opaque .plain else .plain

abbrev Footprint := List Touch

/-- The footprint after a sequence point: every access in it is
sequenced before what follows. -/
def Footprint.settle (fp : Footprint) : Footprint := fp.map fun t => { t with settled := true }

/-- The footprint of a call's designator and arguments when the call
returns (C17 6.5.2.2p10): settled, and settled by that call. -/
def Footprint.settleCall (fp : Footprint) : Footprint :=
  fp.map fun t => { t with settled := true, byCall := true }

/-- Two accesses are to the same scalar object (C11 6.5p2): neither is
`TouchKind.opaque` (an access whose object, among the members of a union
sharing its bytes, the semantics cannot determine, `touchKindAt`), and the same
bytes of the same object, accessed with the same size, or one of them a
byte access (through a character type, 6.5p7, or `_Bool`) that may be to
the representation of another object (`repr`) to a byte of the scalar
the other accesses: `(x = 1) + (*(unsigned char *)&x = 2)` modifies the
representation of `x` twice, unsequenced. A byte access through a
declared member is to that member, another object than an overlapping
member of a union (6.2.5p20): `((u.i = 2) != 0) + u.c` is defined. An
access of a whole complex object (`whole`) and an access of a part
(`part`) at one of its parts' places (its first or second half) are to
the same object, the part being an element of the complex object
(6.2.5p13): `z + (__real__ z = 3.0)`. Other accesses are to different
objects: to different bytes, to distinct elements of an array, and to
overlapping union members of other types (`(u.l = 1) + u.a[1]`, for an
`int a[2]` over a `long l`; a `double _Complex` member and an `unsigned
long` or `double` one; a `double _Complex d` and a part of a `float
_Complex f`, so `(u.d = 2.0) + __imag__ u.f`; a `float _Complex f` and a
part of a `double _Complex d`, of the same bytes, so `(u.f = 1.0f) +
__real__ u.d`; a `float _Complex z` and an `unsigned long bits` of the
same bytes, so `(u.z = 2.0f) + u.bits`; 6.5.2.3p3): a whole complex
access and another access of the same bytes and size are the same
object only if that one is of a whole complex object too, and a whole
access and a part access are related only by the part's place.
Otherwise the scalar object is identified by its place and size: a part
of a complex member at the place of a part of another complex member of
the same type is the same scalar object. -/
def Touch.Same (x y : Touch) : Prop :=
  x.kind.isOpaque = false ∧ y.kind.isOpaque = false ∧ x.blk = y.blk ∧ ((x.off = y.off ∧ x.size = y.size ∧ (x.kind = .whole ↔ y.kind = .whole)) ∨
    (x.size = 1 ∧ x.repr ∧ y.off ≤ x.off ∧ x.off < y.off + y.size) ∨
    (y.size = 1 ∧ y.repr ∧ x.off ≤ y.off ∧ y.off < x.off + x.size) ∨
    (x.kind = .whole ∧ y.kind = .part ∧ x.size = 2 * y.size ∧ (y.off = x.off ∨ y.off = x.off + y.size)) ∨
    (x.kind = .part ∧ y.kind = .whole ∧ y.size = 2 * x.size ∧ (x.off = y.off ∨ x.off = y.off + x.size)))

/-- A side effect in one footprint and an access to the same scalar
object in the other (C11 6.5p2). Settled or not: a sequence point inside
one operand does not order it with another operand. -/
def Conflict (f g : Footprint) : Prop := ∃ x ∈ f, ∃ y ∈ g, x.Same y ∧ (x.write ∨ y.write)

/-- The footprints of unsequenced operands do not conflict. -/
def NoConflict (fs : List Footprint) : Prop :=
  ∀ (i j : Nat) (f g : Footprint), i ≠ j → fs[i]? = some f → fs[j]? = some g → ¬ Conflict f g

/-- A store's side effect on `t` and a side effect on the same object
among its operands' evaluations that is not settled: the store is
sequenced after their value computations only, not after their side
effects (C11 6.5.16p3, 6.5.2.4p2), so this is undefined (6.5p2). A
settled side effect precedes a sequence point that precedes the
operand's value computation, hence the store (`i = (i++, i)`,
`i = f(i++)` are defined). The same holds when `t` is the read of an
lvalue conversion and `fp` its designator's footprint (`Red.load`,
`Red.loadNullptr`, `VolStep.load`): the read is a value computation
using the object's value, unsequenced with those side effects
(`a[a[0]++]`). -/
def WriteClash (fp : Footprint) (t : Touch) : Prop := ∃ x ∈ fp, x.write ∧ x.settled = false ∧ x.Same t

/-- The conflict check of a compound assignment `l op= r` whose read of
`l` is `t` (C17 6.5.16.2p3): the operands do not conflict, and `t` does
not conflict with the right operand's accesses, except those settled by
a call. The read fetches the value stored in the object `l` designates,
which C17 5.1.2.3p2 distinguishes from the evaluation of `l` that
determines that object. It is unsequenced with the side effects of `r`
(6.5p2), so `x += (x = 3, 4)` is undefined: the comma orders the write
only within `r`. But with respect to an indeterminately sequenced call,
the compound assignment's operation (this read and the store) is a
single evaluation (6.5.16.2p3), and the store needs the value of `r`,
so the operation comes after any call evaluated in `r`, and so after
that call's arguments (6.5.2.2p10): `x += f(x = 4)` and `i += f(i++)`
are defined. The evaluation of `l` itself is not ordered by the call.
The operands' own accesses still conflict as for any unsequenced
operands: in `a[i] += f(i++)` the read of `i` in `l` is unsequenced with
the increment. -/
def CompoundNoConflict (f₁ : Footprint) (t : Touch) (f₂ : Footprint) : Prop :=
  NoConflict [f₁, f₂] ∧ ¬ Conflict [t] (f₂.filter (·.byCall = false))

/-! ### Runtime expressions -/

-- Evaluation order (docs/C-SEMANTICS.md, *Deferred stores and early reads*).
/-- A store not yet made (`RExpr.pend`): the bytes `bytes` to be written
at offset `off` of block `blk`; `rmw` if it is the store of a
read-modify-write (`rmwNode`), whose read has been made. -/
structure PendStore where
  blk : BlockId
  off : Nat
  bytes : List AByte
  rmw : Bool
  deriving DecidableEq, Repr

/-- An expression as far as it has been evaluated. -/
inductive RExpr where
  /-- Not yet evaluated. -/
  | src (e : Ast.Expr)
  /-- An rvalue, with the footprint of its evaluation. -/
  | val (v : Val) (fp : Footprint)
  /-- An lvalue or function designator: the object or function at `p`. -/
  | loc (p : Ptr) (fp : Footprint)
  /-- The frontend's node `n` of type `ty`, with its operands as far as
  evaluated (for a sequenced operator, only the first). -/
  | op (n : ExprNode) (ty : QualType) (kids : List RExpr)
  /-- A sequenced operator `n` whose first operand has been evaluated
  (footprint `fp`), evaluating the operand it chose. -/
  | seqd (n : ExprNode) (ty : QualType) (fp : Footprint) (rest : RExpr)
  /-- A function call in progress: the caller waits for its value. The
  footprint is that of the call's operands. -/
  | hole (fp : Footprint)
  -- Evaluation order (docs/C-SEMANTICS.md, *Deferred stores and early reads*).
  /-- `e`, evaluated with the store `st` of an assignment or `++`/`--` in
  it not yet made (`Red.defer`): the store is made at any later point
  (`Red.pendFire`), before the value of `e` is used past a sequence
  point, a call or a builtin (`Red.pendLift`). Its write is already in
  the footprint of `e`. -/
  | pend (st : PendStore) (e : RExpr)

/-- The footprint of an evaluated operand. -/
def RExpr.done : RExpr → Option Footprint
  | .val _ fp | .loc _ fp => some fp
  | _ => none

mutual
/-- The accesses that the evaluation of `e` has made so far: those of its
evaluated operands, of the first operand of a sequenced operator and of
the operand it continues with, and of a call's operands while the call
is in progress. The accesses of a callee are not included (they are
indeterminately sequenced with the caller's, C11 6.5.2.2p10). -/
def RExpr.touched : RExpr → Footprint
  | .src _ => []
  | .val _ fp | .loc _ fp | .hole fp => fp
  | .op _ _ kids => touchedList kids
  | .seqd _ _ fp rest => fp ++ rest.touched
  | .pend _ e => e.touched

/-- The accesses made so far by a list of runtime expressions. -/
def touchedList : List RExpr → Footprint
  | [] => []
  | k :: ks => k.touched ++ touchedList ks
end

-- Evaluation order (docs/C-SEMANTICS.md, *Deferred stores and early reads*).
/-- `exprEarlyOk` of the value expressions of a compound literal's pending
stores `steps` whose slot `hs` (`LitSlots`) holds no value yet: a store
whose value is held is evaluated, calls included. -/
def litSlotsEarlyOk (calls : Bool) : List InitStep → List RExpr → Bool
  | .store _ e :: sts, h :: hs => (h.done.isSome || exprEarlyOk calls e) && litSlotsEarlyOk calls sts hs
  | _ :: sts, _ :: hs => litSlotsEarlyOk calls sts hs
  | _, _ => true

/-- A compound assignment's read held (`Red.compoundRead`): the node's
third operand, followed, for `+=` on a pointer to a variable length
array, by its element size once that is started
(`Red.vmCompoundStrideHeld`). -/
def heldRead (n : ExprNode) : List RExpr → Bool
  | [.loc _ _, _, .val (.agg _) []] => (compoundLhs n).isSome
  | [.loc _ _, .val _ _, .val (.agg _) [], _] => match n with
    | .vmPtrCompoundAssign .. => true
    | _ => false
  | _ => false

mutual
/-- What remains of the evaluation of `e` evaluates no builtin, and makes
no call unless `calls` (`exprEarlyOk`): no call in progress (`hole`), no
unevaluated operand with one, no node that is one but a call or
`__builtin_alloca` (if `calls`). A sequenced operator whose first operand is still running is
checked on that operand as it is now and on its later operands
(`seqRestEarlyOk`). A compound literal under initialisation is checked on
its status (the store being evaluated, as it is now) and on the stores
whose value is not held (`litSlotsEarlyOk`), the one being evaluated
among them as written, conservatively. A node of a variable length array
(`vmKids`: `vlaSizeof`, `vmPtrAdd`, `vmPtrDiff`, `vmPtrCompoundAssign`,
`vmPtrIncDec`) is checked on its operands, and, before its element size
is started (`Red.vmStride`, `Red.vmCompoundStride`, `Red.vmIncDecStride`: as many
operands as `vmKids` has), on that size, as written; with a held read
(`heldRead`), on that size as written too, also once it is started,
conservatively (the frontend's element sizes read only saved bounds). -/
def RExpr.earlyOk (calls : Bool) : RExpr → Bool
  | .src e => exprEarlyOk calls e
  | .val .. | .loc .. => true
  | .hole _ => false
  | .op (.call ..) _ kids => calls && earlyOkList calls kids
  -- `__builtin_alloca` (`IsAlloca`) is a call (`nodeEarlyOk`).
  | .op (.builtin (.alloca none none) ..) _ kids => calls && earlyOkList calls kids
  | .op (.compoundLit _ ⟨steps⟩) _ (k :: hs) => k.earlyOk calls && litSlotsEarlyOk calls steps hs
  | .op (.compoundLit _ _) _ [] => true
  | .op n _ kids => (liftThrough n || (vmKids n).isSome || (liftSeqd n && seqRestEarlyOk calls n)) &&
      earlyOkList calls kids && (vmStride n).all (fun sz =>
        (kids.length != ((vmKids n).getD []).length && !heldRead n kids) || exprEarlyOk calls sz)
  | .seqd _ _ _ rest => rest.earlyOk calls
  | .pend _ e => e.earlyOk calls

/-- `RExpr.earlyOk` of every element. -/
def earlyOkList (calls : Bool) : List RExpr → Bool
  | [] => true
  | k :: ks => k.earlyOk calls && earlyOkList calls ks
end

/-- The bytes a compound assignment's early read holds (`Red.compoundRead`)
of the bytes `raw` read as `c`: as they are, except that bytes read as a
pointer (`.ptr`, `.fnPtr`) are held only when they are a pointer copied
whole (`Mem.wholePtr`), whose decoding depends on nothing else. Other bytes
read as a pointer are an integer's (`Mem.Decode.ptrInts`,
`Mem.Decode.fnInts`), whose decoding depends on the memory when it is
made: on the bytes' own fragments, whose referents, for a fragment
whose normalised pointer designates a block, must be placed for the
bytes to have an integer value (`RevealFrags`, `intBytes`), and on the candidates for the resulting pointer (the
objects, or for a function pointer the functions, exposed and alive, and
for an object pointer the ambiguity identifier it takes), or
indeterminate: none, conservatively, so that read is made when the
compound steps (for an object pointer; no compound assignment reads a
function pointer, C17 6.5.16.2p1, so the `.fnPtr` case is only this
helper's conservative answer). -/
def heldBytes (c : Chunk) (raw : List AByte) : Option (List AByte) :=
  match c with
  | .ptr | .fnPtr => (Mem.wholePtr raw).map fun _ => raw
  | _ => some raw

/-- A read-modify-write in progress at the root of `e`: a pending store
of one (`PendStore.rmw`), or a compound assignment with its read held. -/
def RExpr.rmwHere : RExpr → Bool
  | .pend st _ => st.rmw
  | .op n _ kids => heldRead n kids
  | _ => false

mutual
/-- A read-modify-write in progress anywhere in `e` (`RExpr.rmwHere`): its
read has been made and its store not. No call starts then (`Step.call`):
with respect to the call the read-modify-write is a single evaluation
(C17 6.5.2.4p2, 6.5.16.2p3), and its value is already used or its read
already made, so it cannot come after the call. -/
def RExpr.rmwOpen : RExpr → Bool
  | .pend st e => st.rmw || e.rmwOpen
  | .op n _ kids => heldRead n kids || rmwOpenList kids
  | .seqd _ _ _ r => r.rmwOpen
  | _ => false

/-- `RExpr.rmwOpen` of some element. -/
def rmwOpenList : List RExpr → Bool
  | [] => false
  | k :: ks => k.rmwOpen || rmwOpenList ks
end

/-- Two operands of the node `.op n ty kids`, which are unsequenced (the
operands of a node whose evaluation is sequenced are not both in its
`kids`: a sequenced operator has only its first), have already made
conflicting accesses (C11 6.5p2: a side effect on a scalar object and
another access to it, unsequenced). This is undefined as soon as both
have been made (`Step.exprConflictUB`), not only when the node combines
the operands' values: in `(i++, f()) + (i++, g())`, both increments may
happen before either call. -/
def KidsConflict (kids : List RExpr) : Prop :=
  ∃ (i j : Nat) (ki kj : RExpr), i ≠ j ∧ kids[i]? = some ki ∧ kids[j]? = some kj ∧ Conflict ki.touched kj.touched

/-- The operands of a builtin, if it has a semantics (the byte swaps and
bit counts at this slice's widths, `bitWidthOk`; the overflow-checking
builtins; `__builtin_memcpy`; the overflow predicates, without their
third operand, and `__builtin_fabs` and `__builtin_sqrt` (builtins2);
`__builtin_unreachable`; and
`__builtin_trap`, which has none: it unfolds so that `Step.trap` sees
it). Another builtin's operands are
not evaluated, so an execution that reaches it is stuck, not undefined
behaviour in an operand. -/
def builtinKids : Builtin → Array Ast.Expr → Option (List Ast.Expr)
  | .unreachable, args | .trap, args | .overflow _, args => some args.toList
  | .memcpy, args => some args.toList
  | .complex, args => some args.toList
  -- builtins2: an overflow predicate evaluates `a` and `b`; its `c` only
  -- when it has a side effect, which is outside the semantics (stuck).
  | .overflowP .., args => match args.toList with
    | [a, b, c] => if c.effectFree then some [a, b] else none
    | _ => none
  | .fabs, args | .sqrt, args => some args.toList
  -- Varargs: `va_start`, `va_end`, `va_copy` (`Red.vaStart`, `Red.vaEnd`, `Red.vaCopy`).
  | .vaStart, args | .vaEnd, args | .vaCopy, args => some args.toList
  | b, args => if bitWidthOk b then some args.toList else none

/-- The object an overflow-checking builtin stores to: the third operand
is a pointer to an integer type other than `_Bool` (lean-c-frontend
refuses the others, and enumerated types), whose kind and pointee type
this gives. -/
def ovfTarget : List Ast.Expr → Option (IntKind × QualType)
  | [_, _, .mk _ (.mk (.pointer pq) _ _) _ _] =>
    match pq with
    | .mk (.int k) _ _ => if k = .bool then none else some (k, pq)
    | _ => none
  | _ => none

/-- The operands of a node, in order, that are evaluated before the node
itself (for a sequenced operator, only the first). `none` for the leaves,
which have their own rules, and for the nodes outside the slice. -/
def kidsOf : ExprNode → Option (List Ast.Expr)
  | .conv _ e _ _ _ | .unary _ _ e | .logNot e | .deref e _ | .addrOf e | .member e _ _ => some [e]
  | .incDec _ _ e _ _ _ | .ptrIncDec _ _ e _ => some [e]
  | .arith _ _ a b _ | .cmp _ _ a b _ | .ptrAdd a b _ _ | .ptrDiff a b _ | .assign a b => some [a, b]
  | .compoundAssign _ _ a b _ _ _ _ | .ptrCompoundAssign a b _ _ => some [a, b]
  | .intPtrAddAssign a b _ _ => some [a, b]
  | .logAnd a _ | .logOr a _ | .cond a _ _ | .comma a _ => some [a]
  -- The size of a variable length array in a type name, sequenced
  -- before the expression that uses the type (`Red.vlaBoundL`).
  | .vlaBoundExpr _ size _ => some [size]
  | .call f args _ _ => some (f :: args.toList)
  | .builtin b args _ _ => builtinKids b args
  | .complexPart _ e => some [e]
  -- Varargs: `va_arg(ap, T)` (`Red.vaArgReg` ... `Red.vaArgSseOvf`).
  | .vaArg ap => some [ap]
  -- A bit-field member: its operand, the structure or union designator
  -- (`Red.bfLoad` and the other bit-field rules consume the node).
  | .bitField e _ _ => some [e]
  -- Atomics (`AtomicStep`, `VerifiedCCSpec/C/Atomic.lean`): the object,
  -- then the value operands, unsequenced; a fence has none.
  -- Only the value forms (`buffer = false`), a compare-exchange with
  -- write-back or not (`AtomicStep.casOkWB`); GCC's generic byte-copy
  -- forms (`buffer = true`) have no semantics yet (the slice refuses every
  -- atomic operation, `slice.atomic`).
  | .atomicLoad obj _ false => some [obj]
  | .atomicStore obj v _ false | .atomicExchange obj v _ false | .atomicRMW _ obj v _ _ => some [obj, v]
  | .atomicCompareExchange obj ex d _ _ _ false _ => some [obj, ex, d]
  | .atomicFence _ | .atomicSignalFence _ => some []
  | _ => none

/-- `Plug e r r' e'`: `r` is a subexpression of `e` that may be evaluated
next, and `e'` is `e` with it replaced by `r'`. Any operand of a node may
be evaluated next; within a sequenced operator, only the operand being
evaluated. -/
inductive Plug : RExpr → RExpr → RExpr → RExpr → Prop
  | here {r r'} : Plug r r r' r'
  | kid {n ty kids i k r r' k'} : kids[i]? = some k → Plug k r r' k' →
      Plug (.op n ty kids) r r' (.op n ty (kids.set i k'))
  | seqd {n ty fp e r r' e'} : Plug e r r' e' → Plug (.seqd n ty fp e) r r' (.seqd n ty fp e')
  -- Evaluation order: the expression under a pending store evaluates on.
  | pend {st e r r' e'} : Plug e r r' e' → Plug (.pend st e) r r' (.pend st e')

-- Evaluation order (docs/C-SEMANTICS.md, *Deferred stores and early reads*).
/-- A call ready to be made in `r`: a call node, or a call of
`__builtin_alloca` (`IsAlloca`: a function call in GCC's manual,
sequenced as one, `Step.alloca`), with its operands evaluated, at an
evaluable position (`Plug`). A compound assignment's early read is given
up when its right operand has one (`Red.compoundDrop`), and made only
when it has none (`Red.compoundRead`): the read is sequenced after the
call (C17 6.5.16.2p3, 6.5.2.2p10). -/
def CallReadyIn (r : RExpr) : Prop :=
  (∃ f args fty gen ty kids x e', Plug r (.op (.call f args fty gen) ty kids) x e' ∧ ∀ k ∈ kids, k.done.isSome) ∨
    ∃ b args nm fe ty kids x e', IsAlloca b ∧ Plug r (.op (.builtin b args nm fe) ty kids) x e' ∧
      ∀ k ∈ kids, k.done.isSome

-- Returning from a call (docs/C-SEMANTICS.md, *Unsequenced accesses*).
/-- `PlugRet e r r' e'`: `Plug` for the value of a returning call (and
of a builtin, `PlugRed`), which also settles, as that call's (`Footprint.settleCall`), the evaluated
first operand of each sequenced operator on the path from the root of
`e` to `r` whose remaining operand is running (a `.seqd`). The call is
evaluated within that remaining operand, after the sequence point that
follows the first operand (C17 6.5.17p2, 6.5.13p4, 6.5.14p4, 6.5.15p4),
so the first operand's accesses come before the execution of the call's
body (5.1.2.3p3: sequenced before is transitive), as its own
designator's and arguments' do (6.5.2.2p10). A sequenced operator whose
first operand is still running, with the call in it (the outer comma of
`((x = 3, f()), 0)`), has nothing settled yet. The operands of an
unsequenced node on the path are not settled either: they are only
indeterminately sequenced with the call's body (6.5.2.2p10), so not
ordered before it (in `x += (x = 3) + f()` the store to `x` may come
after it). -/
inductive PlugRet : RExpr → RExpr → RExpr → RExpr → Prop
  | here {r r'} : PlugRet r r r' r'
  | kid {n ty kids i k r r' k'} : kids[i]? = some k → PlugRet k r r' k' →
      PlugRet (.op n ty kids) r r' (.op n ty (kids.set i k'))
  | seqd {n ty fp e r r' e'} : PlugRet e r r' e' → PlugRet (.seqd n ty fp e) r r' (.seqd n ty fp.settleCall e')
  -- Evaluation order: a call under a pending store returns into it.
  | pend {st e r r' e'} : PlugRet e r r' e' → PlugRet (.pend st e) r r' (.pend st e')

/-- A builtin's redex: a builtin is sequenced as a call is (GCC documents
the builtins as functions; *Builtins*), so its value fills its position
as a returning call's does (`PlugRed`). -/
def RExpr.isBuiltin : RExpr → Bool
  | .op (.builtin _ _ _ _) _ _ => true
  | _ => false

/-- `PlugRed e r r' e'`: the result `r'` of the redex `r` fills its
position in `e`: a builtin's value as a returning call's does
(`PlugRet`: `x += (x = 3, __builtin_popcount(15u))` is defined), any
other result by `Plug`. -/
def PlugRed (e r r' e' : RExpr) : Prop := if r.isBuiltin then PlugRet e r r' e' else Plug e r r' e'

/-- An integer comparison kind. -/
def cmpIsInt : CmpKind → Bool
  | .signed _ | .unsigned _ => true
  | _ => false

/-! ### Activations -/

/-- A function activation: the unit and the definition it runs, and the
blocks of its automatic objects (parameters and locals; the frontend
makes their names unique within the function). -/
structure Act where
  unit : Nat
  fn : FunctionDecl
  body : FunctionBody
  locals : String → Option BlockId
  -- Varargs.
  /-- For an activation of a variadic definition, its register save area
  and overflow area, which hold its variadic arguments, and the initial
  offsets `va_start` writes (`CallStep.internalVa`); `none` for any other
  activation (docs/C-SEMANTICS.md, *Variadic functions*). -/
  va : Option VaFrame
  /-- For an activation the environment started by a call in to a
  definition whose result is returned in memory (`retInMem`), the object
  the caller provided for the result, at the address the call passed
  first (`InArgs.mem`); its return to the environment stores the value
  there (`Step.retOutMem`). `none` for any other activation, every one
  the units start included (`Act.start`), whose return passes the value
  as it is (`Step.retInternal`). -/
  resDest : Option Ptr := none
  /-- While a call out from this activation to a function whose result
  is returned in memory (`retInMem`) is pending, the temporary the call
  passed for the result (`CallStep.externalMem`); `Step.extRet` reads
  the result from it and sets this back to `none`. -/
  outDest : Option Ptr := none

/-- The declaration of an automatic object of the activation. -/
def Act.localVar (a : Act) (x : String) : Option LocalVar :=
  (a.body.params.toList.map (·.var) ++ a.body.locals.toList).find? (·.name == x)

/-- Give the local `x` the block `b`. -/
def Act.bind (a : Act) (x : String) (b : BlockId) : Act :=
  { a with locals := fun y => if y = x then some b else a.locals y }

/-- What a redex needs to know. -/
structure Ctx where
  L : Linked
  act : Act

/-- The chunk and alignment of an access through an lvalue of type `t`. -/
def accessOf (T : Target) (es : Array EnumInfo) (t : QualType) : Option (Chunk × Nat) :=
  match chunkOf T es t.ty, alignOf T es t.ty with
  | some c, some al => some (c, al)
  | _, _ => none

/-- The size of a row of an array: of an element (`objSize`, or the
frontend's layout of the unit `P` for an element the slice has no values
of, `sizeOfTy`: `long double[2]` is 32 bytes), or of an array of fixed
length of such rows, at any depth (`int[2][3]` is 24 bytes); none for
one with a run-time length. -/
def rowSize (T : Target) (P : Program) : CType → Option Nat
  | .array (.mk t _ _) (.fixed n) => (rowSize T P t).map (n * ·)
  | .array .. => none
  | t => (objSize T P.composites P.enums t).orElse fun _ => LeanCFrontend.Check.sizeOfTy T P t
  termination_by structural t => t

/-- The size and alignment of an array type for its decay
(`Red.arrayDecay`, `decayExtent`): `decayExtent` asks this size only for
a type with a run-time length at some depth (`runtimeArray`: `int[n]`,
`int[2][n]`, `int[][n]`), as the fallback where the saved bounds give no
exact size; for every other array type it asks no bytes (an empty
flexible array member's as-if element, C17 6.7.2.1p18, `c17-160`) and
only the alignment here. The alignment is that of the innermost element
and of the element types' kept alignments (`rowAlign`, `Quals.align`).
The size is the array type's when its rows have a static
size (`rowSize`: elements, structures or unions of the unit's table
`cs`, or arrays of fixed length of them); for an array of variable or
unknown length, the size of one row (its length is unknown here, but an
array object has at least one element, C11 6.2.5p20, 6.7.6.2p1), and at
least one byte, for rows of no static size or of size 0 (a GNU
extension). An array of fixed length whose rows have a run-time length
(`int[2][n]`) asks one byte (none for length 0): enough that a
designator one past the end of the object, which designates no array,
does not decay (docs/C-SEMANTICS.md, *Variable length arrays and
`alloca`*). Nothing is asked (size 0) for an array of fixed length of a
type nothing sizes, and (size 0, alignment 1) for a type that is no
array. -/
def arrayExtent (T : Target) (P : Program) : CType → Nat × Nat
  | .array (.mk t q _) (.fixed n) => match rowSize T P t, t with
    | some sz, _ => (n * sz, max q.align (rowAlign T P t))
    | none, .array .. => (min n 1, max q.align (rowAlign T P t))
    | none, _ => (0, (objAlign T P.composites P.enums t).getD 1)
  | .array (.mk t q _) _ => (max ((rowSize T P t).getD 1) 1, max q.align (rowAlign T P t))
  | _ => (0, 1)

/-- The writes of `n` bytes of block `b` from `off`, one byte each,
settled: a compound literal's zero step (`Red.litZero`) or string step
(`Red.litString`), which writes every scalar subobject it covers, so that
an access to any of them conflicts with it (`Touch.Same` matches a byte
with the scalar holding it: the writes are of the representation,
`Touch.repr`). -/
def byteWrites (b : BlockId) (off n : Nat) : Footprint :=
  (List.range n).map fun j => ⟨true, b, off + j, 1, true, false, true, .plain⟩

/-- The size of the complex elements of `t`, a complex type or an array
(of arrays) of one. -/
def cplxElemSize (T : Target) : CType → Option Nat
  | .complex k => scalarSize T #[] (.complex k)
  | .array (.mk t _ _) _ => cplxElemSize T t
  | _ => none

/-- The writes of a zero step (`Red.litZero`) over `n` bytes of block `b`
from `off`, of a subobject of type `t`, settled: one write of each whole
complex object for a complex type or an array of one, so that they are
to the same objects as the complex objects' stores (`Touch.Same`, as
`Red.litStore`: not to a union member of another type over the same
bytes), and otherwise `byteWrites`. -/
def zeroWrites (T : Target) (t : CType) (b : BlockId) (off n : Nat) : Footprint :=
  match cplxElemSize T t with
  | some es => (List.range (n / es)).map fun j => ⟨true, b, off + j * es, es, true, false, false, .whole⟩
  | none => byteWrites b off n
/-- The bit-field member `i` of the structure or union of entry `c` of
`cs`, at the object `p` designates (C17 6.5.2.3p3, p4): its layout `bf`,
and the block `b` and offset `o` of the whole structure or union, which
must lie within a live object (`Mem.Resolve` of its size, at alignment
1: no alignment is checked, docs/C-SEMANTICS.md, *Bit-fields*); a null,
dangling or too short `p` designates no such object, and the access is
undefined, as for `Red.member`. The member's declared type is an integer
type (an enumerated one is outside the semantics). -/
def BFAt (cs : Array Composite) (m : Mem) (c : CompositeId) (i : Nat) (p : Ptr) (bf : BitFieldLayout)
    (b : BlockId) (o : Nat) : Prop :=
  ∃ mb sz k, memberOf cs c i = some mb ∧ mb.bitField = some bf ∧ mb.type.ty = .int k ∧
    compSize cs c = some sz ∧ m.Resolve (m.norm p) sz 1 b o

/-- Where the footprints of bit-field accesses lie (`bfTouch`): above
every byte offset of every object (objects are below `2 ^ 47` bytes,
`Mem.addrBound`), so that a bit-field's footprint entry never overlaps
an ordinary access's. -/
def bfTouchBase : Nat := 2 ^ 64

/-- A bit-field access (`write` or a read) to the field `bf` of the
structure or union at offset `o` of block `b`, as a footprint entry
(C17 6.5p2): the field's own bits, numbered from `bfTouchBase` (bit `n`
of the object at `bfTouchBase + n`), as `width` positions, a member
access (`Touch.repr` false). The bit-field is its own scalar object.
`Touch.Same` compares ranges, not members: the touch matches another
bit-field access with the same range (the same field, or, a known
imprecision, a distinct member of a union with the same first bit and
width), and a one-bit representation touch inside its range (a whole
access to a structure or union whose storage holds it, `aggBits`,
`aggBitWrites`: the object holding it, or, a known imprecision, an
aggregate member of a union overlapping it). It matches nothing else:
not an access to another member, a bit-field sharing its byte or memory
location (3.14 concerns data races between threads, 5.1.2.4p4, not
unsequenced evaluation) or an overlapping scalar member of a union of
another layout (distinct declared members are distinct objects); and,
a model choice, not a character access to a byte holding it, which the
semantics cannot tell from an access to a declared character member
through a pointer (docs/C-SEMANTICS.md, *Bit-fields*, *Known
imprecisions*). Each store is one read-modify-write
step of its bits, so two of them compose in either order. -/
def bfTouch (bf : BitFieldLayout) (write : Bool) (b : BlockId) (o : Nat) : Touch :=
  ⟨write, b, bfTouchBase + 8 * (o + bf.unitOffset) + bf.bitPos, bf.width, false, false, false, .plain⟩

/-- The footprint of a bit-field access: its own bits (`bfTouch`). -/
def bfFoot (bf : BitFieldLayout) (write : Bool) (b : BlockId) (o : Nat) : Footprint :=
  [bfTouch bf write b o]

/-- A store to the field `bf` clashes with an unsettled side effect among
its operands' (`WriteClash`) on the same bit-field, or by a whole store
to a structure or union holding it (C17 6.5.16p3, 6.5p2). -/
def BFClash (fp : Footprint) (bf : BitFieldLayout) (b : BlockId) (o : Nat) : Prop :=
  ∃ t ∈ bfFoot bf true b o, WriteClash fp t

/-- The conflict check of a compound assignment to the field `bf`, as
`CompoundNoConflict` for an ordinary one: the operands do not conflict,
and the field's read (`bfFoot bf false b o`) does not conflict with the
right operand's accesses, except those settled by a call, which precede
the compound's operation (C17 6.5.16.2p3, 6.5.2.2p10): `s.a += f(s.a = 3)`
is defined, `s.a += (s.a = 3, 4)` is not. -/
def BFCompoundNoConflict (f₁ : Footprint) (bf : BitFieldLayout) (b : BlockId) (o : Nat) (f₂ : Footprint) : Prop :=
  NoConflict [f₁, f₂] ∧ ¬ Conflict (bfFoot bf false b o) (f₂.filter (·.byCall = false))
/-! ### Structures and unions as values (milestone 4, the ABI step) -/

/-- The accesses of a whole access to the `n` bytes at offset `off` of
object `b`: one byte access per byte, so that it conflicts (`Touch.Same`)
with an access to any scalar member or element it overlaps (C11 6.5p2:
copying a structure reads, and assigning one modifies, each of its
members). The bytes are accessed as a representation (`Touch.repr`), so
that each meets a wider member. -/
def aggTouches (write : Bool) (b : BlockId) (off n : Nat) : Footprint :=
  (List.range n).map fun i => { write, blk := b, off := off + i, size := 1, byCall := false, repr := true, kind := .plain }

/-- The bits of a whole read of the `n` bytes at offset `off` of object
`b`, numbered as bit-field accesses number them (`bfTouch`): one read per
bit, so that the read conflicts (`Touch.Same`: one bit inside the
field's range) with a write to any bit-field member it overlaps (C17
6.5p2: `g(s, s.b = 1)`). A bit-field access's footprint has no byte
entries (`bfFoot`), so the byte reads (`aggTouches`) alone miss it. A
whole write's clash check (`WriteClash`, with an unsettled bit-field
store among its operands) takes them too. The entries are marked
`Touch.repr`, for the one-bit clause of `Touch.Same`. -/
def aggBits (b : BlockId) (off n : Nat) : Footprint :=
  (List.range (8 * n)).map fun j => ⟨false, b, bfTouchBase + 8 * off + j, 1, false, false, true, .plain⟩

/-- The bits of a whole write of the `n` bytes at offset `off` of object
`b` (`Red.assignAgg`), as `aggBits` numbers them: one write per bit, so
that the store conflicts with an unsequenced access to any bit-field
member it overlaps (C17 6.5p2: `g(s = t, s.a)`). -/
def aggBitWrites (b : BlockId) (off n : Nat) : Footprint :=
  (List.range (8 * n)).map fun j => ⟨true, b, bfTouchBase + 8 * off + j, 1, false, false, true, .plain⟩

/-- `aggTouches` for an access through the lvalue `e` in `m`: each byte
access `TouchKind.opaque` where `aggKindAt` says so (`Red.loadAgg`,
`Red.assignAgg`). -/
def aggTouchesAt (m : Mem) (e : Ast.Expr) (write : Bool) (b : BlockId) (off n : Nat) : Footprint :=
  (List.range n).map fun i =>
    { write, blk := b, off := off + i, size := 1, byCall := false, repr := true, kind := aggKindAt m b e (off + i) }

/-- `aggBits` (`aggBitWrites` for `write`) for an access through the
lvalue `e` in `m`: bit `j` is `TouchKind.opaque` where `aggKindAt` says
so of the byte it lies in. -/
def aggBitsAt (m : Mem) (e : Ast.Expr) (write : Bool) (b : BlockId) (off n : Nat) : Footprint :=
  (List.range (8 * n)).map fun j => ⟨write, b, bfTouchBase + 8 * off + j, 1, false, false, true, aggKindAt m b e (off + j / 8)⟩

/-- The footprint `f` with `TouchKind.opaque` taken off its accesses'
kinds (`TouchKind.base`): where an aggregate's bytes were read from,
whatever their opacity (`aggSrc`, `AggSrcOverlap`). -/
def Footprint.base (f : List Touch) : List Touch :=
  f.map fun t => { t with kind := t.kind.base }

/-- The object a structure or union value of `N` bytes was read from, if
its footprint `f` ends with that read (`Red.loadAgg`, unsettled, the
accesses' opacity aside, `Footprint.base`): its block and offset. -/
def aggSrc (f : Footprint) (N : Nat) : Option (BlockId × Nat) :=
  match f.drop (f.length - N) with
  | t :: _ => if Footprint.base (f.drop (f.length - N)) = aggTouches false t.blk t.off N then some (t.blk, t.off) else none
  | [] => none

/-- The footprint of the member at offset `o` (of `n` bytes) of a value of
`N` bytes with footprint `f`: `f`, and, if the value was read from an
object (`aggSrc`), the read of the member's bytes in it, last, so that
an assignment from the member finds where its value comes from
(`AggSrcOverlap`: `u.a = (0, u.b).s`). The reads are already in `f`
(they are copied from it, their kinds included): repeating them changes
no conflict. -/
def memberFp (f : Footprint) (N o n : Nat) : Footprint :=
  match aggSrc f N with
  | some _ => f ++ ((f.drop (f.length - N)).drop o).take n
  | none => f

/-- The value stored by an assignment of a structure or union to the
`n` bytes at offset `off` of object `b` is read from an object that
overlaps it, not exactly (C11 6.5.16.1p3, undefined): the right
operand's footprint `f` ends with the unsettled whole read of `n` bytes
(`Red.loadAgg`) at an offset `off'` of `b` other than `off` within `n`
bytes of it. A structure or union value is read by `Red.loadAgg` only,
and the operators that pass one on (`?:`, the comma, `Red.valR`) append
nothing after their chosen operand's footprint, so the read found is the
one the value comes from (`u.a = (0, u.b.s)` too; a member of a value,
`memberFp`, `u.a = (0, u.b).s`); a call's footprint is
settled, and a call's value is read from no object. An exact overlap
(`s = s`) is defined: the types are compatible (6.5.16.1p1). A value
through an object of temporary lifetime ends with its mark (`tmpMark`,
`TmpFp`), so no read is found: it is read from the temporary. -/
def AggSrcOverlap (f : Footprint) (b : BlockId) (off n : Nat) : Prop :=
  ∃ off', Footprint.base (f.drop (f.length - n)) = aggTouches false b off' n ∧ off' ≠ off ∧ off' < off + n ∧ off < off' + n

/-- The type `t` has an array part: it is an array, or a member of it
at any depth (through structures and unions) is (C11 6.2.4p8). -/
inductive ArrIn (cs : Array Composite) : CType → Prop
  | here {e n} : ArrIn cs (.array e n)
  | member {c i} {mb : Member} : memberOf cs c i = some mb → ArrIn cs mb.type.ty → ArrIn cs (.composite c)

/-- The mark of a value through an object of temporary lifetime (C11
6.2.4p8): a read of no byte, so it conflicts with no access
(`Touch.Same`), but, last in a footprint, it hides the read the value
came from (`aggSrc`, `AggSrcOverlap`): the value is read from the
temporary, which overlaps nothing. -/
def tmpMark : Touch := { write := false, blk := 0, off := 0, size := 0, byCall := false, repr := false, kind := .plain }

/-- What a non-lvalue of type `t` adds to its value's footprint: the
mark (`tmpMark`) if `t` has an array part (`ArrIn`), so the expression
refers to an object of temporary lifetime (C11 6.2.4p8: `(0, u.b)` with
an array member in `u.b`), else nothing. -/
def TmpFp (cs : Array Composite) (t : CType) (g : Footprint) : Prop :=
  (ArrIn cs t ∧ g = [tmpMark]) ∨ (¬ ArrIn cs t ∧ g = [])

/-- The value held by the bound object `b` of a variable length array:
its eight bytes, as `vlaBoundV` stores them, read as an unsigned integer
without an access (the bound is a hidden object, and reading it here is
no evaluation). -/
def boundVal (m : Mem) (b : BlockId) : Option Nat := do
  let blk ← m.blocks b
  let bs ← (Mem.getBytes blk 0 8).mapM fun | .int v => some v | _ => none
  pure (natOfBytes bs)

/-- The exact size in bytes of an array type with variable lengths in
the activation `a` of a function of the unit `P`: the product of the
saved bounds and the constant lengths, and the size of the innermost
element in the frontend's layout (`sizeOfTy`, which sizes every complete
object type, `long double` included), computed in ℕ, without the wrap of
the frontend's `size_t` size expression. -/
def vlaExact (T : Target) (P : Program) (a : Act) (m : Mem) : CType → Option Nat
  | .array (.mk e _ _) (.variable bnd) => do
    let b ← a.locals bnd
    let n ← boundVal m b
    let s ← vlaExact T P a m e
    pure (n * s)
  | .array (.mk e _ _) (.fixed n) => (vlaExact T P a m e).map (n * ·)
  | t => LeanCFrontend.Check.sizeOfTy T P t
  termination_by structural t => t

/-- The extent a decay of the designator `e` checks in the activation
`a` (`Red.arrayDecay`). For an array type with no run-time length (of
fixed length, or of incomplete length with rows of static size), no
size: the decay reads nothing (6.3.2.1p3), and the designator may be an
empty flexible array member's as-if element (C11 6.7.2.1p18: a
structure's member of incomplete array type with no element behaves as
if it had one, and only an access of that element or a pointer one past
it is undefined), wherever a pointer to it puts it: at the end of the
structure's block (`int (*p)[1]` for `struct S { long tag; int data[];
}`), or a few bytes before the end of an allocation too small for one
element. No pointer value records that it points into such a member,
so the decay checks only what every such designator meets: a live
object, in it or one past its end, aligned (`Mem.Resolve` of 0 bytes).
More defined than C17 for a designator one past an object or with only
part of its row in the object (`a[2]` for `int a[2][3]`, 6.5.6p8,
6.5.3.2p4: docs/C-SEMANTICS.md, `c17-160`); an access of an element
through the resulting pointer is checked by the access. For an array
type with a run-time length, its exact size from the saved bounds
(`vlaExact`; C11 6.3.2.1p1: the designator must designate an object of
that size, checked as a range of that many bytes, not that an array
starts there), when known, and otherwise, for an array of incomplete or
unknown length (`[]`, a callee's `[*]` or a bound not known here) whose
rows have a run-time length, the exact size of one row when known (an
array object has at least one element, 6.2.5p20, 6.7.6.2p1); in both, at least one byte,
so that a designator one past the end of an object does not decay even
when the size is 0 (rows of no size, a GNU extension; the block of such
an array has a byte, `vlaBytes`); otherwise `arrayExtent`'s size. Less
defined than C17 for an empty flexible member's as-if element designated
through a pointer to a variable length array (`int (*p)[n]` with `n`
1 for `int data[]`), refused with VLAs (docs/C-SEMANTICS.md,
*Intake refusals for VLAs*, and case 6 of *Lifting `slice.vla`*). The alignment is the designator type's
natural one in every case: `arrayExtent`'s, and at least the one the
frontend keeps on the type (`Quals.align`, an `aligned` typedef).
**Refused:** a designator that a
packed or under-aligned member places below that alignment (GCC places
`R a[1]` for `typedef char R[32] __attribute__((aligned(32)))` at offset
1 after a `char` in a packed structure) is not modelled: its decay asks
the natural alignment, so it is undefined here where GCC reads it
(docs/C-SEMANTICS.md, *Variable length arrays and `alloca`*, packed
members); the intake refuses packed structures and VLAs. Only the
designator's type matters, so `*(&s.data)`, `*((void)0, &s.data)` and
`*(flag ? &s.data : &s.data)` decay as `s.data` does (C17 6.5.17p2 and
6.5.15p4 give the address, 6.5.3.2p3, p4 the designator). -/
def decayExtent (L : Linked) (a : Act) (m : Mem) (e : Expr) : Nat × Nat :=
  let P := L.prog a.unit
  let t := e.ty.ty
  let al := max e.ty.quals.align (arrayExtent L.target P t).2
  if runtimeArray t then
    match vlaExact L.target P a m t, t with
    | some s, _ => (max s 1, al)
    | none, .array (.mk r _ _) _ => match vlaExact L.target P a m r with
      | some s => (max s 1, al)
      | none => ((arrayExtent L.target P t).1, al)
    | none, _ => ((arrayExtent L.target P t).1, al)
  else (0, al)

/-- The footprint of the initialisation of the bit-field `bf` of a
compound literal (`Red.litStoreBF` to `Red.litZeroBF`): a store's
(`bfFoot`), settled. -/
def bfInitFoot (bf : BitFieldLayout) (b : BlockId) (o : Nat) : Footprint :=
  (bfFoot bf true b o).settle

/-! ### Compound literals: pending steps and held values

The runtime form of a compound literal under initialisation
(`Red.litStart` to `Red.litZeroBF`, docs/C-SEMANTICS.md, *Compound
literals*): one slot per pending step, for the value of a store once it
is evaluated and before its write. -/

/-- The slot of a pending step of the literal `x` of type `ty` whose
value is not held: a store not yet evaluated, or a zero or string step.
No rule takes it, and it is no redex of the slice (`NodeInSlice`), so it
is inert where it sits among the literal's operands. -/
def litOpen (x : String) (ty : QualType) : RExpr := .op (.compoundLit x #[]) ty []

/-- The slots `hs` of a literal's pending steps are slots: not held
(`litOpen`) or a held value, with no footprint of its own (the
evaluation's accesses are in the literal's status). -/
def LitSlots (x : String) (ty : QualType) (hs : List RExpr) : Prop :=
  ∀ h ∈ hs, h = litOpen x ty ∨ ∃ v, h = .val v []

/-- The slots of the steps `steps`, none held. -/
def litSlots (x : String) (ty : QualType) (steps : List InitStep) : List RExpr :=
  steps.map fun _ => litOpen x ty

/-- The slots `hs` of the pending steps `steps` once the value `v` of the
expression `e` is evaluated: held for every store whose value expression
is `e` (equal as terms; the frontend's `BEq` on expressions is opaque to
the logic, so it is not used). The frontend gives each element of a GNU
range designator whose value has no side effects and reads no object,
for each expression leaf of the value, a store of the same expression, at the same source position (`[0 ... 1] =
7`; a leaf of a range of more than one element that reads an object or
has side effects it holds in a `__range.N` temporary, assigned at its
first surviving store, since its decision 56), whose value GCC's range
shares (it may compute an address again at each store, with the same
result). This is the hold step's sharing rule (`Red.litHold`). Two
expressions written separately differ in their positions (`Expr.loc`),
but terms the frontend synthesizes at the default position can be equal
without a range, and are shared too, with no change in value. -/
noncomputable def litHold (v : Val) (e : Ast.Expr) : List InitStep → List RExpr → List RExpr
  | .store _ e' :: sts, h :: hs =>
    (open Classical in if e' = e then .val v [] else h) :: litHold v e sts hs
  | _ :: sts, h :: hs => h :: litHold v e sts hs
  | _, hs => hs

/-! ### Redexes -/

/-- The length of an array, evaluated in the activation `a`: a constant
one, or the value its bound holds (`boundVal`); none for an incomplete
or unspecified one, or a bound the activation does not have. -/
def lenVal (a : Act) (m : Mem) : ArrayLen → Option Nat
  | .fixed n => some n
  | .variable bnd => (a.locals bnd).bind (boundVal m)
  | _ => none

/-- Two array types have the same evaluated lengths, dimension by
dimension, where both are known here, also behind pointers, atomic types
and function return types (`int (*[2])[n]` against `int (*[2])[3]`), but
not in parameter types (C17 6.7.6.2p6: corresponding lengths that
evaluate to unequal values make the types' use undefined where they must
be compatible). -/
def SameShape (a : Act) (m : Mem) : CType → CType → Prop
  | .array (.mk t _ _) l, .array (.mk t' _ _) l' =>
      (∀ x y, lenVal a m l = some x → lenVal a m l' = some y → x = y) ∧ SameShape a m t t'
  | .pointer (.mk t _ _), .pointer (.mk t' _ _) => SameShape a m t t'
  | .atomic t _ _, .atomic t' _ _ => SameShape a m t t'
  | .function (.mk (.mk t _ _) _ _ _), .function (.mk (.mk t' _ _) _ _ _) => SameShape a m t t'
  | _, _ => True

/-- A variadic argument's type with the variable lengths that the caller's
activation `a` knows (`lenVal`) replaced by their values, through
pointers, arrays, atomic types and function return types (not parameter
types, which `VaShape` does not compare either): the type a call records for the argument's slot
(`CallStep.internalVa`, `Mem.vaSlots`), so that a `va_arg` in the callee
compares its own saved lengths with the caller's evaluated ones
(`VaShape`; C17 7.16.1.1p2, 6.7.6.2p6). -/
def snapLens (a : Act) (m : Mem) : CType → CType
  | .pointer (.mk t q w) => .pointer (.mk (snapLens a m t) q w)
  | .array (.mk t q w) l =>
      .array (.mk (snapLens a m t) q w) (match l, lenVal a m l with
        | .variable _, some n => .fixed n
        | l, _ => l)
  | .atomic t sz al => .atomic (snapLens a m t) sz al
  | .function (.mk (.mk t q w) ps v pr) => .function (.mk (.mk (snapLens a m t) q w) ps v pr)
  | t => t

/-- The type of a variable length array object at its declaration in
the activation `a`: each variable length with a saved bound replaced by
its value, also behind pointers, atomic types and function return types
(`snapLens`: `int (*a[m])[n]` gets both), the constant lengths kept
(C17 6.7.6.2p5: the size of each instance of a variable length array
type does not change during its lifetime). The declared type of its
block (`Block.ty`). -/
def vlaTy (a : Act) (m : Mem) : QualType → QualType
  | .mk t q w => .mk (snapLens a m t) q w

/-- The type `T` of a `va_arg(ap, T)` in the activation `a` agrees, in its
evaluated lengths, with the type `t` the caller passed, where both are
known: a length of `T` from its saved bound in `a` (`lenVal`), against a
constant length of `t`, dimension by dimension, also behind pointers,
atomic types and function return types (C17 7.16.1.1p2, 6.7.6.2p6:
`va_arg(ap, P)` for `typedef int (*P)[n]` with `n = 2` of an argument
`&row` for `int row[3]` is undefined). The call records `t` with the
caller's evaluated lengths (`snapLens`), so `&a` for `int a[m]` with `m
== 3` is recorded as `int (*)[3]`. A `[*]` length, and a variable length
whose bound the caller did not know, agree with any. -/
def VaShape (a : Act) (m : Mem) : CType → CType → Prop
  | .array (.mk T _ _) l, .array (.mk t _ _) l' =>
      (∀ x y, lenVal a m l = some x → (match l' with | .fixed n => some n | _ => none) = some y → x = y) ∧
        VaShape a m T t
  | .pointer (.mk T _ _), .pointer (.mk t _ _) => VaShape a m T t
  | .atomic T _ _, .atomic t _ _ => VaShape a m T t
  | .function (.mk (.mk T _ _) _ _ _), .function (.mk (.mk t _ _) _ _ _) => VaShape a m T t
  | _, _ => True

/-- The pointee types of two pointer types have the same evaluated
lengths, dimension by dimension (`SameShape`): the subtraction of
pointers to `int[3]` and to `int[n]` with `n = 2`, or to `int[2][6]`
and to `int[n][4]` with `n = 3` (of one size, 48 bytes), is undefined
(C17 6.5.6p3 asks compatible pointee types, and 6.7.6.2p6 makes the
evaluated lengths' mismatch undefined there). -/
def SameVmSize (X : Ctx) (m : Mem) (ta tb : CType) : Prop :=
  ∀ qa qb, ta = .pointer qa → tb = .pointer qb → SameShape X.act m qa.ty qb.ty

/-- One step of a redex. Silent; it may change memory. -/
inductive Red (X : Ctx) : RExpr → Mem → RExpr → Mem → Prop
  /-- A local variable designates its object in the activation. -/
  | localVar {x ty cat loc b m} : X.act.locals x = some b →
      Red X (.src (.mk (.var (.local x)) ty cat loc)) m (.loc (.blk b 0 .whole) []) m
  /-- A global designates its symbol's block (`Linked.resolve`), referred to
  through the symbol's own name (`name = none`). A reference through another
  `__asm__` name of the symbol (`some n`) has no rule yet: the intake refuses
  it in what it checks (`slice.asm-shared`; docs/C-SEMANTICS.md, *Names
  sharing a symbol*). -/
  | globalVar {s ty cat loc b m} : X.L.resolve X.act.unit s = some b →
      Red X (.src (.mk (.var (.global s none)) ty cat loc)) m (.loc (.blk b 0 .whole) []) m
  /-- An integer constant (its value is representable in its type). -/
  | intConst {v ty cat loc m} : Red X (.src (.mk (.intConst v) ty cat loc)) m (.val (.int v) []) m
  /-- `sizeof` of a type that is not a variable length array (C11
  6.5.3.4p2): an integer constant, the size the frontend computed, of
  type `size_t`. The operand is not evaluated. The marker `e` (`erasedVM`:
  the operand as written, which the frontend dropped, had a variable
  length array declarator's size expression, whose evaluation C17
  6.7.6.2p5 leaves unspecified where it cannot change the result (and
  6.5.3.4p2 evaluates the operand of a `sizeof` of a variable length
  array type; `_Alignof`'s, 6.5.3.4p3, is not evaluated), or a variably
  modified operand of GNU `typeof`, the frontend's extension) changes neither; the intake refuses a marked node
  (`slice.vla`). -/
  | sizeofType {t v e ty cat loc m} : Red X (.src (.mk (.sizeofType t v e) ty cat loc)) m (.val (.int v) []) m
  /-- `_Alignof` (C11 6.5.3.4p3): an integer constant, the alignment the
  frontend computed, of type `size_t`. -/
  | alignofType {t v e ty cat loc m} : Red X (.src (.mk (.alignofType t v e) ty cat loc)) m (.val (.int v) []) m
  /-- A floating constant (C11 6.4.4.2): the bit pattern the frontend
  gives it, in its type's format (`fltConst`; a pattern of another
format has no rule). -/
  | floatConst {n ty cat loc m fk f v} : ty.ty = .float fk → fltFmt X.L.target fk = some f →
      fltConst f n = some v → Red X (.src (.mk (.floatConst n) ty cat loc)) m (.val v []) m
  /-- Start evaluating a node: its operands become runtime expressions. -/
  | unfold {n ty cat loc es m} : kidsOf n = some es →
      Red X (.src (.mk n ty cat loc)) m (.op n ty (es.map .src)) m
  /-- Lvalue conversion (C11 6.3.2.1p2): read the object (`Mem.LoadV`:
  a character read of an indeterminate (`.undef`) byte of an object
  that is not `register`-like picks the byte, `Mem.LoadChar`, and a wide
  read, `Chunk.wide`, picks each such byte it reads,
  `Mem.LoadV.wide`). Undefined if
  the access is (`Mem.Load`: dead object, out of bounds, misaligned,
  empty provenance, a `_Bool` holding neither 0 nor 1). Undefined too if
  the designator's evaluation has a side effect on the object read that
  is not settled (`WriteClash`, C17 6.5p2): the read is a value
  computation of the conversion, and an operand's side effects are not
  sequenced before it (6.5p1, 6.5.2.4p2), so `a[a[0]++]` with `a[0]` zero
  is undefined, and `a[i++]` or `a[(a[0]++, 0)]` is not. -/
  | load {e cst fe ty p fp m c al b off m' v rp} : e.ty.quals.volatile = false → accessOf X.L.target (X.L.enums X.act.unit) e.ty = some (c, al) →
      m.LoadV c al p b off m' v → ¬ WriteClash fp ⟨false, b, off, c.size, false, false, MemberRepr m b off e, touchKindAt m b off c e⟩ →
      Red X (.op (.conv .lvalue e cst fe rp) ty [.loc p fp]) m (.val v (fp ++ [⟨false, b, off, c.size, false, false, MemberRepr m b off e, touchKindAt m b off c e⟩])) m'
  /-- Array-to-pointer decay (C11 6.3.2.1p3): a pointer to the initial
  element, which has the array's address. The designator of an
  evaluated `*e` of array type (as in `*p` for `int (*p)[2]`) is not
  checked by any access, so the decay checks it (`decayExtent`,
  `Mem.Resolve`): a null, dangling, misaligned designator, or one beyond
  one past the end of its object, is an invalid indirection (6.5.3.2p4).
  For an array type with no run-time length it asks no bytes, so a
  designator one past the end of an object decays (an empty flexible
  array member's as-if element may be there, 6.7.2.1p18; more defined
  than C17's 6.5.6p8 otherwise, docs/C-SEMANTICS.md, `c17-160`); for a
  type with a run-time length it asks the byte extent `decayExtent`
  gives (the exact size when the saved bounds give it, otherwise a row's
  or a fallback), a range of bytes, not that an array starts there.
  `&*e` is not a decay, and stays defined (6.5.3.2p3, `Red.addrOf`). -/
  | arrayDecay {e cst fe ty p fp m n al b off rp} : decayExtent X.L X.act m e = (n, al) →
      m.Resolve (m.norm p) n al b off →
      Red X (.op (.conv .arrayDecay e cst fe rp) ty [.loc p fp]) m (.val (.ptr p) fp) m
  /-- Function-to-pointer decay (C11 6.3.2.1p4). -/
  | funDecay {e cst fe ty p fp m rp} : Red X (.op (.conv .functionDecay e cst fe rp) ty [.loc p fp]) m (.val (.ptr p) fp) m
  /-- A value conversion (`Conv`). Undefined if it has no result: an
  indeterminate operand, a pointer to a dead object converted to an
  integer or tested, a pointer whose address does not fit the integer
  type (C11 6.3.2.3p6). -/
  | conv {k e cst fe ty v fp m m' v' rp} : Conv X.L.target (X.L.prog X.act.unit) m k e.ty.ty ty.ty v m' v' →
      Red X (.op (.conv k e cst fe rp) ty [.val v fp]) m (.val v' fp) m'
  /-- An implicit (`cst = false`) pointer-to-pointer conversion between
  pointers to the same type with the same GNU alignment (`qualsOnly`)
  keeps the value, aligned or not. One that adds qualifiers also has
  `Conv.ptrToPtr`'s step (`addsQuals`). The driver's frontend makes one
  that removes a qualifier only for an operand of a comparison
  (docs/TRUST.md): `p == q` for `int *p` and `const int *q`, whose result
  C17 defines with no alignment requirement (6.5.9p2, p6; `p < q`,
  6.5.8p2, p5). A cast takes `Conv.ptrToPtr`'s step, which checks one
  that removes a qualifier (6.3.2.3p7). -/
  | convQualImplicit {e fe ty p fp m rp} : qualsOnly e.ty.ty ty.ty = true →
      Red X (.op (.conv .pointerToPointer e false fe rp) ty [.val (.ptr p) fp]) m (.val (.ptr p) fp) m
  /-- `-e`, `~e` (C11 6.5.3.3), undefined on overflow (`intUnary`). -/
  | unary {o k e ty a fp m s w r} : arithIntOf k = some (s, w) → intUnary o s w a = some r →
      Red X (.op (.unary o k e) ty [.val (.int a) fp]) m (.val (.int r) fp) m
  /-- `-e` on a floating operand (C11 6.5.3.3p3, `fltNeg`): the sign bit
  flipped, exactly; never undefined, except on an indeterminate operand. -/
  | fneg {k e ty a fp m f r} : arithFltOf X.L.target k = some f → fltNeg f a = some r →
      Red X (.op (.unary .neg k e) ty [.val a fp]) m (.val r fp) m
  /-- A byte swap or bit count (`bitBuiltin`, GCC's builtins), on an
  integer operand; undefined for `clz` and `ctz` of zero. GCC documents
  these as functions, so they are sequenced as calls are: the operand's
  accesses are settled when the value is returned, as a call's
  (C17 6.5.2.2p10, `Footprint.settleCall`, as in `Step.retInternal`), and
  `x = __builtin_popcount(x++)` is defined. -/
  | builtin {b args nm fe ty a fp m r} : bitBuiltin b a = some r →
      Red X (.op (.builtin b args nm fe) ty [.val (.int a) fp]) m (.val (.int r) fp.settleCall) m
  /-- `__builtin_add_overflow(a, b, p)`, `sub` and `mul` (GCC's manual,
  *Integer Overflow Builtins*): the infinitely precise result `ovfOp o x y`
  is wrapped into the type of `*p` (`convInt`) and stored there, and the
  value, a `_Bool`, is whether it did not fit (`InRange`). Undefined if the
  store is (`Mem.Store`: a null, dead, misaligned or out-of-bounds pointer,
  a read-only object) or an operand is not an integer. The operands are
  unsequenced with each other, as a call's arguments are, and settled when
  the builtin returns (C17 6.5.2.2p10). The builtin is a function call in
  the syntax and in GCC's manual, so we read its store as a callee's
  access: indeterminately sequenced with every evaluation of the caller
  not otherwise sequenced before or after the call (6.5.2.2p10; the
  operands come before it, an operation using its value after it), not
  unsequenced, so it is not in the value's footprint. `x = __builtin_add_overflow(a, b, &x)` is defined, and in
  `*p + __builtin_add_overflow(a, b, p)` the read of `*p` may come before
  or after the store (either plug order). -/
  | overflow {o args nm fe ty x y p f₁ f₂ f₃ m k pq c al b off m'} : ovfTarget args.toList = some (k, pq) →
      pq.quals.volatile = false → accessOf X.L.target (X.L.enums X.act.unit) pq = some (c, al) → NoConflict [f₁, f₂, f₃] →
      m.Store c al p (.int (convInt X.L.target k (ovfOp o x y))) b off m' →
      Red X (.op (.builtin (.overflow o) args nm fe) ty [.val (.int x) f₁, .val (.int y) f₂, .val (.ptr p) f₃]) m
        (.val (.int (if InRange X.L.target k (ovfOp o x y) then 0 else 1)) (f₁ ++ f₂ ++ f₃).settleCall) m'
  /-- `__builtin_memcpy(d, s, n)` (C17 7.24.2.1; GCC's manual, *Library
  Builtins*, which gives it the library function's meaning): the `n`
  bytes at `s` are copied, as abstract bytes, to `d`, so pointer
  fragments keep their provenance, indeterminate bytes stay indeterminate
  and nothing is exposed; the value is `d`. Both pointers
  must reach `n` bytes of a live object (`Mem.Resolve`, at alignment 1);
  the destination is writable (6.7.3p6), and the two ranges do not
  overlap (7.24.2.1p2). Anything else is undefined (`RedUB.placed`). Both
  uses pick the block of an ambiguous pointer (`Mem.commit`), as an
  access does. A copy of 0 bytes is `memcpyZero`. The operands are unsequenced with
  each other, as a call's arguments are, and settled when the builtin
  returns. As for `Red.overflow`, the copy is a callee's accesses,
  indeterminately sequenced with every evaluation of the caller not
  otherwise sequenced before or after it (6.5.2.2p10), and not in the
  value's footprint. A copy that reads or writes a byte of a volatile
  subobject is undefined (`RedUB.volCopy`): the function accesses the bytes as
  `unsigned char` objects (as the model reads C17 7.24.1p3), through non-volatile lvalues
  (6.7.3p6). -/
  | memcpy {args nm fe ty d s n fd fs fn m bd od bs os blkd blks} :
      NoConflict [fd, fs, fn] → 0 < n.toNat →
      Mem.Resolve m (m.norm d) n.toNat 1 bd od → Mem.Resolve m (m.norm s) n.toNat 1 bs os →
      m.blocks bd = some blkd → blkd.WritableBytes od n.toNat → m.blocks bs = some blks →
      (bd ≠ bs ∨ od + n.toNat ≤ os ∨ os + n.toNat ≤ od) →
      Red X (.op (.builtin .memcpy args nm fe) ty [.val (.ptr d) fd, .val (.ptr s) fs, .val (.int n) fn]) m
        (.val (.ptr d) (fd ++ fs ++ fn).settleCall)
        (((m.commit d true).commit s true).update bd (Mem.setBytes blkd od (Mem.getBytes blks os n.toNat)))
  /-- `__builtin_memcpy(d, s, 0)` copies nothing. The pointers must still
  be valid (C17 7.24.1p2: a null or dangling pointer is undefined; a
  pointer just past an object is not, by the model's reading,
  `Mem.ZeroArg`), and the operands
  are settled as for `memcpy`, but no byte is accessed. Validity is
  judged on the pointer as memory interprets it (`Mem.norm`): an
  ambiguous pointer with no recorded choice is valid if either of its
  blocks makes it so. The destination must still be writable: a pointer
  to storage that cannot be modified is an invalid argument for the
  builtin's `void *` destination (7.1.4p1), even when nothing is written
  (`Mem.ZeroDst`, which judges a pointer just past an object by that
  object's writability, the model's reading). An unresolved ambiguous
  pointer valid under both candidates keeps both; one valid under only
  one has had this use tell them apart, and the pick is recorded
  (`Mem.ZeroPick`, `Mem.commit`, TS 6010 user disambiguation): the
  destination's first, then the source's, normalised in the memory after
  it, so a pick through the destination reaches a source with the same
  ambiguity identifier or one in the same representative class (not an
  unlinked one that merely compares equal). -/
  | memcpyZero {args nm fe ty d s n fd fs fn m bd bs m₁ m₂} :
      NoConflict [fd, fs, fn] → n.toNat = 0 →
      Mem.ZeroPick m (Mem.ZeroDst m) (m.norm d) bd m₁ → Mem.ZeroPick m₁ (Mem.ZeroArg m₁) (m₁.norm s) bs m₂ →
      Red X (.op (.builtin .memcpy args nm fe) ty [.val (.ptr d) fd, .val (.ptr s) fs, .val (.int n) fn]) m
        (.val (.ptr d) (fd ++ fs ++ fn).settleCall) m₂
  -- builtins2: `__builtin_object_size`, the overflow predicates, and
  -- `__builtin_fabs` and `__builtin_sqrt`
  -- (docs/C-SEMANTICS.md, *Object sizes, overflow predicates and the
  -- checking functions*, *Floating builtins*).
  /-- `__builtin_object_size(p, type)` and `__builtin_dynamic_object_size(p,
  type)` (GCC's manual, *Object Size Checking*): GCC's "unknown" answer,
  `(size_t)-1` for `type` 0 and 1 and 0 for 2 and 3 (`objSizeUnknown`),
  which is always a correct answer. The operand is not evaluated (GCC
  evaluates none of its side effects), so the node steps as a whole, like
  `sizeof`, with no accesses. -/
  | objectSize {t dyn args nm fe ty cat loc k v m} : ty.ty = .int k → objSizeUnknown X.L.target k t = some v →
      Red X (.src (.mk (.builtin (.objectSize t dyn) args nm fe) ty cat loc)) m (.val (.int v) []) m
  /-- `__builtin_add_overflow_p(a, b, c)`, `sub` and `mul` (GCC's manual,
  *Integer Overflow Builtins*): whether the infinitely precise result
  `ovfOp o x y` does not fit the `width`-bit signed or unsigned range
  that `c` gives (`FitsBits`), a `_Bool`; nothing is stored. `c` is not
  evaluated (`builtinKids`: only one without side effects is in the
  semantics). The operands are unsequenced with each other, as a call's
  arguments are, and settled when the builtin returns (C17 6.5.2.2p10). -/
  | overflowP {o sg w args nm fe ty x y f₁ f₂ m} : NoConflict [f₁, f₂] →
      Red X (.op (.builtin (.overflowP o sg w) args nm fe) ty [.val (.int x) f₁, .val (.int y) f₂]) m
        (.val (.int (if FitsBits sg w (ovfOp o x y) then 0 else 1)) (f₁ ++ f₂).settleCall) m
  /-- `__builtin_fabs(x)` and `__builtin_sqrt(x)` on a `double` (GCC's
  manual, *Other Builtins*: the library functions' meaning; C17 7.12.7.2,
  7.12.7.5, F.10.4.2, F.10.4.5): a result the C view permits
  (`X86Float.C.Double.UnPermitted`, `fltBuiltinOp`). `fabs` is exact, the
  sign bit cleared, NaNs included (a signalling one stays signalling);
  `sqrt` is correctly rounded, `sqrt(-0.0)` is `-0.0`, `sqrt(+inf)` is
  `+inf`, a quiet NaN gives any quiet NaN (any sign and payload), a
  signalling NaN anything. A `sqrt` with a domain error (a negative
  operand, `sqrtDomainError`) sets `errno` (7.12.1p2), which is not
  modelled: it has no step, and is outside the semantics (stuck: `sqrt` is
  not in `NodeInSlice`; an indeterminate operand is undefined,
  `RedUB.sqrtOperand`). The operand's accesses are settled when the
  builtin returns, as for the other builtins (C17 6.5.2.2p10). The node's
  type is `double`: `fabsf` and `fabsl` (the `fabs` node at `float` and
  `long double`, lean-c-frontend#230) have no step once their operand is
  a value (the operand is evaluated first, and may itself step or be
  undefined), also where `long
  double` has `double`'s format and its value is a `.f64`
  (`Target.x86_64_linux_ldbl64`). There `fabsl` of a `.f64` would compute
  the right value, so the premise makes the rule more conservative, not more
  correct: it is restricted to `double` until a `long double` `fabs` is
  admitted, which the intake does not do (it refuses `fabs` at every type,
  `slice.expr`). A change that admits `fabsl` revisits this premise. -/
  | fltBuiltin {b args nm fe ty a fp m op r} : fltBuiltinOp b = some op →
      (b = .sqrt → sqrtDomainError a = false) → X86Float.C.Double.UnPermitted op (.ofBits a) (.ofBits r) →
      ty.ty = .float .double →
      Red X (.op (.builtin b args nm fe) ty [.val (.f64 a) fp]) m (.val (.f64 r) fp.settleCall) m
  /-- `!e` (C11 6.5.3.3p5). -/
  | logNot {e ty v fp m t} : truth m v = some t →
      Red X (.op (.logNot e) ty [.val v fp]) m (.val (.int (if t then 0 else 1)) fp) m
  /-- Integer arithmetic (C11 6.5.5–6.5.7, 6.5.10–6.5.12), undefined in
  the cases of `intArith`. -/
  | arith {o k a b fe ty x y f₁ f₂ m s w r} : arithIntOf k = some (s, w) → NoConflict [f₁, f₂] →
      intArith o s w x y = some r →
      Red X (.op (.arith o k a b fe) ty [.val (.int x) f₁, .val (.int y) f₂]) m (.val (.int r) (f₁ ++ f₂)) m
  /-- Floating arithmetic (C11 6.5.5, 6.5.6, F.3, `FltArith`): the
  result is chosen here, among those the C view permits, and is then an
  ordinary value (PLAN.md, *Nondeterminism*). Never undefined, except on
  an indeterminate operand: division by zero, overflow and invalid
  operations have their IEEE 754 results. -/
  | farith {o k a b fe ty x y f₁ f₂ m f r} : arithFltOf X.L.target k = some f → NoConflict [f₁, f₂] →
      FltArith f o x y r →
      Red X (.op (.arith o k a b fe) ty [.val x f₁, .val y f₂]) m (.val r (f₁ ++ f₂)) m
  /-- Floating comparison (C11 6.5.8p6, 6.5.9p3, F.3, `fltCmp`): false for
  every ordered comparison with a NaN, true for `!=`. -/
  | cmpFlt {o k a b fe ty x y f₁ f₂ m f t} : cmpFltOf X.L.target k = some f → NoConflict [f₁, f₂] →
      fltCmp f o x y = some t →
      Red X (.op (.cmp o k a b fe) ty [.val x f₁, .val y f₂]) m (.val (.int (if t then 1 else 0)) (f₁ ++ f₂)) m
  /-- Integer comparison (C11 6.5.8p6, 6.5.9p3). -/
  | cmpInt {o k a b fe ty x y f₁ f₂ m} : cmpIsInt k → NoConflict [f₁, f₂] →
      Red X (.op (.cmp o k a b fe) ty [.val (.int x) f₁, .val (.int y) f₂]) m
        (.val (.int (if cmpNum o x y then 1 else 0)) (f₁ ++ f₂)) m
  /-- Pointer equality (C11 6.5.9p6, `Mem.PtrEq`); an unspecified outcome
  is recorded as a placement constraint (`Mem.observe`). Undefined for a
  pointer to a dead object (6.2.4p2). -/
  | ptrEq {o a b fe ty p q f₁ f₂ m} {r : Bool} : (o = .eq ∨ o = .ne) → NoConflict [f₁, f₂] →
      m.PtrEq (m.norm p) (m.norm q) r →
      Red X (.op (.cmp o .pointer a b fe) ty [.val (.ptr p) f₁, .val (.ptr q) f₂]) m
        (.val (.int (if r = (o == .eq) then 1 else 0)) (f₁ ++ f₂)) (m.observe (m.norm p) (m.norm q) r)
  /-- Relational pointer comparison: defined within one object only
  (C11 6.5.8p5, `Mem.SameObj`). -/
  | ptrRel {o a b fe ty p q f₁ f₂ m m' bk} {o₁ o₂ : Nat} : (o = .lt ∨ o = .gt ∨ o = .le ∨ o = .ge) →
      NoConflict [f₁, f₂] → m.SameObj (m.norm p) (m.norm q) m' bk o₁ o₂ →
      Red X (.op (.cmp o .pointer a b fe) ty [.val (.ptr p) f₁, .val (.ptr q) f₂]) m
        (.val (.int (if cmpNum o (o₁ : Int) (o₂ : Int) then 1 else 0)) (f₁ ++ f₂)) m'
  /-- Pointer plus or minus an integer, scaled (C11 6.5.6p8, `Mem.PtrAdd`):
  undefined outside the object and one past its end. -/
  | ptrAdd {a i sz sub ty p n f₁ f₂ m p'} : NoConflict [f₁, f₂] →
      m.PtrAdd (m.norm p) ((if sub then -n else n) * sz) p' →
      Red X (.op (.ptrAdd a i sz sub) ty [.val (.ptr p) f₁, .val (.int n) f₂]) m (.val (.ptr p') (f₁ ++ f₂))
        (m.commitAdd p ((if sub then -n else n) * sz))
  /-- Pointer difference (C11 6.5.6p9): both into one object, the byte
  distance a multiple of the element size, the result representable in
  `ptrdiff_t` (the node's type); otherwise undefined. -/
  | ptrDiff {a b ty p q f₁ f₂ m m' bk k} {sz o₁ o₂ : Nat} : NoConflict [f₁, f₂] →
      m.SameObj (m.norm p) (m.norm q) m' bk o₁ o₂ → 0 < sz → ((o₁ : Int) - o₂) % (sz : Int) = 0 →
      ty.ty = .int k → InRange X.L.target k (((o₁ : Int) - o₂) / sz) →
      Red X (.op (.ptrDiff a b sz) ty [.val (.ptr p) f₁, .val (.ptr q) f₂]) m
        (.val (.int (((o₁ : Int) - o₂) / sz)) (f₁ ++ f₂)) m'
  /-- `a && b`: if `a` is 0 the result is 0 and `b` is not evaluated
  (C11 6.5.13p4); otherwise `b` is evaluated after `a`. Either way there
  is a sequence point after `a` (6.5.13p4), so its accesses are settled,
  also when `b` is skipped (`x = (x++ && 1)` is defined). -/
  | logAndL {a b ty v fp m t} : truth m v = some t →
      Red X (.op (.logAnd a b) ty [.val v fp]) m
        (if t then .seqd (.logAnd a b) ty fp.settle (.src b) else .val (.int 0) fp.settle) m
  /-- `a || b` (C11 6.5.14p4), with the same sequence point after `a`. -/
  | logOrL {a b ty v fp m t} : truth m v = some t →
      Red X (.op (.logOr a b) ty [.val v fp]) m
        (if t then .val (.int 1) fp.settle else .seqd (.logOr a b) ty fp.settle (.src b)) m
  /-- `c ? t : e`: exactly one of `t` and `e` is evaluated (C11 6.5.15p4). -/
  | condL {c t e ty v fp m b} : truth m v = some b →
      Red X (.op (.cond c t e) ty [.val v fp]) m (.seqd (.cond c t e) ty fp.settle (.src (if b then t else e))) m
  /-- `a, b`: `a` is evaluated as a void expression first (C11 6.5.17p2). -/
  | commaL {a b ty k fp m} : k.done = some fp →
      Red X (.op (.comma a b) ty [k]) m (.seqd (.comma a b) ty fp.settle (.src b)) m
  /-- The second operand of `&&` or `||`: the result is 1 if it compares
  unequal to 0. -/
  | logR {n ty fp v fp' m t} : ((∃ a b, n = .logAnd a b) ∨ ∃ a b, n = .logOr a b) → truth m v = some t →
      Red X (.seqd n ty fp (.val v fp')) m (.val (.int (if t then 1 else 0)) (fp ++ fp')) m
  /-- The chosen operand of `?:`, the second of `,`: its value, from an
  object of temporary lifetime if the type has an array part (`TmpFp`,
  C11 6.2.4p8). -/
  | valR {n ty fp v fp' m g} : ((∃ c t e, n = .cond c t e) ∨ ∃ a b, n = .comma a b) →
      TmpFp (X.L.comps X.act.unit) ty.ty g →
      Red X (.seqd n ty fp (.val v fp')) m (.val v (fp ++ fp' ++ g)) m
  /-- `*e` designates the object (or function) `e` points to (C11
  6.5.3.2p4). Whether it may be accessed is decided by the access, or for
  an array by its decay (`arrayDecay`). -/
  | deref {e sb ty p fp m} : Red X (.op (.deref e sb) ty [.val (.ptr p) fp]) m (.loc p fp) m
  /-- `&e` (C11 6.5.3.2p3). -/
  | addrOf {e ty p fp m} : Red X (.op (.addrOf e) ty [.loc p fp]) m (.val (.ptr p) fp) m
  /-- `e.f`, and `p->f`, which the frontend gives as `(*p).f` (C11
  6.5.2.3p3, p4): the member `i` of the structure or union `e`
  designates, at the offset its unit's table entry gives (6.7.2.1p15:
  the members of a structure at increasing addresses, p16: those of a
  union at its start). The member is found by pointer arithmetic within
  the object (`Mem.PtrAdd`, 6.5.6p8 with the object as an array of
  bytes): undefined if `e` designates no live object (a null or dangling
  `p` in `p->f`, 6.5.2.3p4: the member of an object that does not exist)
  or the member is beyond the end of the object (`p` points into an
  object too small for its structure). `e` must designate a structure or
  union object (6.5.2.3p4, p3): the whole of one fits from `p` within the
  object (`Mem.PtrAdd` by the size), so that a pointer one past the end of
  an array of structures designates none, even for the member at offset
  0 (`&p->x`; `&*p` cancels, 6.5.3.2p3, but a member access does not).
  So an ambiguous `p` (one past the end of one object and the start of
  the next) is committed to the object after it, the only one that holds
  a whole structure or union from `p` (`Mem.commitAdd` by the size, as
  arithmetic of that size would): the member is one of that object, also
  at offset 0, so `&p->x - 1` cannot reach back into the object before
  it (6.5.6p8). This holds for a structure or union of positive size; one
  of size 0 (a GNU extension outside the slice, `struct { int a[0]; }`)
  commits nothing, as it holds no object to choose. The member starts
  within its structure or union, or at its end for a flexible array
  member (its offset is at most the size, 6.7.2.1p15, p16, p18, as every
  table the frontend gives has it). Only the start is checked: that a
  member of fixed size lies within the structure's size is the
  frontend's layout invariant, a flexible array member's extent is that
  of the object it is in (p18), and an access of either is bounded by
  the object (`Mem.Load`, `Mem.Store`). Whether the member may be
  accessed is decided by the access. A member the table does not have (which the frontend never
  gives) is undefined too. -/
  | member {e c i ty p fp m mb p' sz q} : memberOf (X.L.comps X.act.unit) c i = some mb →
      compSize (X.L.comps X.act.unit) c = some sz → m.PtrAdd (m.norm p) sz q → mb.offset ≤ sz →
      m.PtrAdd (m.norm p) mb.offset p' →
      Red X (.op (.member e c i) ty [.loc p fp]) m (.loc p' fp) (m.commitAdd p sz)
  /-- Simple assignment (C11 6.5.16.1p2): store the converted right
  operand; the value is the stored value. Undefined if the store is
  (`Mem.Store`: dead, out of bounds, misaligned, read-only), or
  unsequenced with a side effect of an operand on the same object. -/
  | assign {l r ty p v f₁ f₂ m c al b off m'} : l.ty.quals.volatile = false →
      accessOf X.L.target (X.L.enums X.act.unit) l.ty = some (c, al) → NoConflict [f₁, f₂] → m.Store c al p v b off m' →
      ¬ WriteClash (f₁ ++ f₂) ⟨true, b, off, c.size, false, false, MemberRepr m b off l, touchKindAt m b off c l⟩ →
      Red X (.op (.assign l r) ty [.loc p f₁, .val v f₂]) m (.val v (f₁ ++ f₂ ++ [⟨true, b, off, c.size, false, false, MemberRepr m b off l, touchKindAt m b off c l⟩])) m'
  /-- Compound assignment `l op= r` (C11 6.5.16.2p3): `l` is read once,
  converted to the computation type, combined with `r`, converted back
  and stored. The read of `l` is a value computation of the left operand,
  unsequenced with the right operand's side effects (6.5p2, 6.5.16.2p3),
  so it takes part in the conflict check (`x += (x = 3, 4)` is
  undefined: the comma orders the write only within the right operand),
  except with the accesses settled by a call in the right operand, which
  precede the compound's operation, its read and store, though not the
  evaluation of the left operand (`x += f(x = 4)` is defined, and
  `a[i] += f(i++)` is not; `CompoundNoConflict`). -/
  | compound {o k l r ct tc fc fe ty p y f₁ f₂ m c al b off m₁ x m₂ a s w z m₃ m₄ z'} :
      l.ty.quals.volatile = false → accessOf X.L.target (X.L.enums X.act.unit) l.ty = some (c, al) →
      CompoundNoConflict f₁ ⟨false, b, off, c.size, false, false, MemberRepr m b off l, touchKindAt m b off c l⟩ f₂ → m.LoadV c al p b off m₁ x → Conv X.L.target (X.L.prog X.act.unit) m₁ tc l.ty.ty ct.ty x m₂ (.int a) → arithIntOf k = some (s, w) →
      intArith o s w a y = some z → Conv X.L.target (X.L.prog X.act.unit) m₂ fc ct.ty l.ty.ty (.int z) m₃ z' →
      m₃.Store c al p z' b off m₄ → ¬ WriteClash (f₁ ++ f₂) ⟨true, b, off, c.size, false, false, MemberRepr m b off l, touchKindAt m b off c l⟩ →
      Red X (.op (.compoundAssign o k l r ct tc fc fe) ty [.loc p f₁, .val (.int y) f₂]) m
        (.val z' (f₁ ++ f₂ ++ [⟨false, b, off, c.size, false, false, MemberRepr m b off l, touchKindAt m b off c l⟩, ⟨true, b, off, c.size, false, false, MemberRepr m b off l, touchKindAt m b off c l⟩])) m₄
  /-- `l += n`, `l -= n` on a pointer (C11 6.5.16.2p3, 6.5.6p8), with the
  read of `l` in the conflict check as for `compound`. -/
  | ptrCompound {l i} {sz : Nat} {sub ty p n f₁ f₂ m al b off m₁ q q' m₂} : l.ty.quals.volatile = false →
      accessOf X.L.target (X.L.enums X.act.unit) l.ty = some (.ptr, al) → CompoundNoConflict f₁ ⟨false, b, off, 8, false, false, MemberRepr m b off l, touchKindAt m b off .ptr l⟩ f₂ →
      m.LoadV .ptr al p b off m₁ (.ptr q) → m₁.PtrAdd (m₁.norm q) ((if sub then -n else n) * sz) q' →
      (m₁.commitAdd q ((if sub then -n else n) * sz)).Store .ptr al p (.ptr q') b off m₂ →
      ¬ WriteClash (f₁ ++ f₂) ⟨true, b, off, 8, false, false, MemberRepr m b off l, touchKindAt m b off .ptr l⟩ →
      Red X (.op (.ptrCompoundAssign l i sz sub) ty [.loc p f₁, .val (.int n) f₂]) m
        (.val (.ptr q') (f₁ ++ f₂ ++ [⟨false, b, off, 8, false, false, MemberRepr m b off l, touchKindAt m b off .ptr l⟩, ⟨true, b, off, 8, false, false, MemberRepr m b off l, touchKindAt m b off .ptr l⟩])) m₂
  /-- `++`/`--` on an integer lvalue, or an enumerated one as its
  compatible integer type (`intKindIn`, C17 6.7.2.2p4) (C11 6.5.2.4,
  6.5.3.1): computed in `k` on the promoted value and converted back; a prefix operator's
  value is the new value, a postfix one's the old (6.5.2.4p2). The update
  is unsequenced with the side effects of the lvalue operand
  (`WriteClash`: `a[a[0]++]++`, 6.5p2). -/
  | incDec {pre inc l k ct fe ty p fp m c al b off m₁ x kl kc s w r m₂} : l.ty.quals.volatile = false →
      accessOf X.L.target (X.L.enums X.act.unit) l.ty = some (c, al) → intKindIn (X.L.enums X.act.unit) l.ty.ty = some kl → ct.ty = .int kc → arithIntOf k = some (s, w) →
      m.LoadV c al p b off m₁ (.int x) → intArith (if inc then .add else .sub) s w (convInt X.L.target kc x) 1 = some r →
      m₁.Store c al p (.int (convInt X.L.target kl r)) b off m₂ → ¬ WriteClash fp ⟨true, b, off, c.size, false, false, MemberRepr m b off l, touchKindAt m b off c l⟩ →
      Red X (.op (.incDec pre inc l k ct fe) ty [.loc p fp]) m
        (.val (.int (if pre then convInt X.L.target kl r else x)) (fp ++ [⟨false, b, off, c.size, false, false, MemberRepr m b off l, touchKindAt m b off c l⟩, ⟨true, b, off, c.size, false, false, MemberRepr m b off l, touchKindAt m b off c l⟩])) m₂
  -- The complex slice (C11 6.2.5p11–p13, 6.5.5–6.5.9, Annex G;
  -- docs/C-SEMANTICS.md, *Complex types*).
  /-- A complex constant (`complexConst re im`, a GNU imaginary constant
  or a folded constant): the frontend's two bit patterns, in the format
  of the type's parts (`cplxConst`). -/
  | complexConst {re im ty cat loc m fk f v} : ty.ty = .complex fk → cplxFmt X.L.target fk = some f →
      cplxConst f re im = some v → Red X (.src (.mk (.complexConst re im) ty cat loc)) m (.val v []) m
  /-- `__real__ e` and `__imag__ e` of a complex lvalue (GNU C; lean-c-frontend
  `docs/AST.md`, *Parts*): the part's object, the real part at offset 0
  and the imaginary part after it (C11 6.2.5p13: a complex type has the
  representation and alignment of an array of two elements of the real
  type). As for a member (`Red.member`), the part is found by pointer
  arithmetic within the object, and `e` must designate a whole complex
  object (`Mem.PtrAdd` by its size), aligned for its type in every
  placement (C11 6.3.2.3p7, 6.5.3.2p4: a misaligned `p` designates no
  complex object, even where no access follows, as in `&__real__ *p`):
  undefined otherwise. A member operand, or a statement expression whose
  value is one, or `*&` of one (`isMemberLv`), is not checked for
  alignment, as `Red.member` checks none: a member of a GNU packed
  structure may be placed off its type's alignment, and `&__real__ s.z`,
  `&__real__ ({ s.z; })` and `&__real__ *&s.z` are then its address (an
  access of the part is decided by the access, as for any packed member). That check
  commits an ambiguous `p` (one past one object and the start of
  another) to the object after it, for either part (`commitAdd` by the
  size). Whether the part may be accessed is decided by the access. -/
  | complexPartLoc {imag e ty p fp m fk f sz q p' al} : e.ty.ty = .complex fk → cplxFmt X.L.target fk = some f →
      scalarSize X.L.target (X.L.enums X.act.unit) e.ty.ty = some sz → m.PtrAdd (m.norm p) sz q →
      scalarAlign X.L.target (X.L.enums X.act.unit) e.ty.ty = some al → (m.Aligned (m.norm p) al ∨ isMemberLv e = true) →
      m.PtrAdd (m.norm p) (if imag then f.bytes else 0) p' →
      Red X (.op (.complexPart imag e) ty [.loc p fp]) m (.loc p' fp) (m.commitAdd p sz)
  /-- `__real__ e` and `__imag__ e` of a complex rvalue: the part's value. -/
  | complexPartVal {imag e ty v fp m r} : (if imag then cplxIm v else cplxRe v) = some r →
      Red X (.op (.complexPart imag e) ty [.val v fp]) m (.val r fp) m
  /-- `__builtin_complex(re, im)` (GCC's manual, *Other Builtins*): the
  complex value with these parts, without any arithmetic. The operands
  are unsequenced, as a call's arguments are, so a conflict between them
  is undefined (C11 6.5p2), and, as for the other builtins (sequenced as
  calls, `RExpr.isBuiltin`), they are settled when the builtin returns
  (`Footprint.settleCall`, as `Red.memcpy`): `x += __real__
  __builtin_complex(x = 3.0, 0.0)` reads `x` after its write. -/
  | builtinComplex {args nm fe ty x y f₁ f₂ m r} : NoConflict [f₁, f₂] → cplxOfParts x y = some r →
      Red X (.op (.builtin .complex args nm fe) ty [.val x f₁, .val y f₂]) m (.val r (f₁ ++ f₂).settleCall) m
  /-- Complex arithmetic (C11 6.5.5, 6.5.6, G.5.1, G.5.2, `CplxArith`): the
  result is chosen among those the C view permits for GCC's computation,
  and is then an ordinary value (PLAN.md, *Nondeterminism*). Never
  undefined, except on an indeterminate operand. Not a `double _Complex`
  quotient by a complex value off x86-64 (`CplxOpOk`). -/
  | carith {o k a b fe ty x y f₁ f₂ m f r} : cplxArithOf X.L.target k = some f → NoConflict [f₁, f₂] →
      CplxOpOk X.L.target o k b.ty.ty → CplxArith f o x y r →
      Red X (.op (.arith o k a b fe) ty [.val x f₁, .val y f₂]) m (.val r (f₁ ++ f₂)) m
  /-- `-z` (C11 6.5.3.3p3, `cplxNeg`): both parts negated. -/
  | cneg {k e ty v fp m f r} : cplxArithOf X.L.target k = some f → f.partsOf v ≠ none → cplxNeg v = some r →
      Red X (.op (.unary .neg k e) ty [.val v fp]) m (.val r fp) m
  /-- `z == w` and `z != w` (C11 6.5.9p4, `cplxEq`): equal when both
  parts are. -/
  | cmpCplx {o k a b fe ty x y f₁ f₂ m f t} : (o = .eq ∨ o = .ne) → cmpCplxOf X.L.target k = some f →
      NoConflict [f₁, f₂] → cplxEq f x y = some t →
      Red X (.op (.cmp o k a b fe) ty [.val x f₁, .val y f₂]) m
        (.val (.int (if t = (o == .eq) then 1 else 0)) (f₁ ++ f₂)) m
  /-- `++`/`--` on a pointer lvalue (C11 6.5.2.4, 6.5.6p8), with the
  same check of the operand's side effects. -/
  | ptrIncDec {pre inc l sz ty p fp m al b off m₁ q q' m₂} : l.ty.quals.volatile = false →
      accessOf X.L.target (X.L.enums X.act.unit) l.ty = some (.ptr, al) →
      m.LoadV .ptr al p b off m₁ (.ptr q) → m₁.PtrAdd (m₁.norm q) ((if inc then 1 else -1) * sz) q' →
      (m₁.commitAdd q ((if inc then 1 else -1) * sz)).Store .ptr al p (.ptr q') b off m₂ →
      ¬ WriteClash fp ⟨true, b, off, 8, false, false, MemberRepr m b off l, touchKindAt m b off .ptr l⟩ →
      Red X (.op (.ptrIncDec pre inc l sz) ty [.loc p fp]) m
        (.val (.ptr (if pre then q' else q)) (fp ++ [⟨false, b, off, 8, false, false, MemberRepr m b off l, touchKindAt m b off .ptr l⟩, ⟨true, b, off, 8, false, false, MemberRepr m b off l, touchKindAt m b off .ptr l⟩])) m₂
  /- Compound literals (C17 6.5.2.5; docs/C-SEMANTICS.md, *Compound literals*)

  A block-scope compound literal is the automatic object `x` that the
  frontend makes a local of the enclosing block (6.5.2.5p5: its lifetime
  is the enclosing block's), allocated on entry to that block like any
  other of its objects (`AllocLocals`). Evaluating the literal
  initialises it (6.5.2.5p5: "the value of the compound literal is that
  of an unnamed object initialized by the initializer list", with the
  rules of 6.7.9, p6) and designates it, an lvalue (p4). Its
  initialisers are not full expressions (6.8p4), so their accesses are in
  the enclosing expression's footprint and are unsequenced with its other
  operands (6.5p2).

  The evaluations of the initialisers are indeterminately sequenced
  (6.7.9p23), and the initialisation occurs in initialiser list order
  (p19), the frontend's order being the list's for the explicit
  initialisers (since lean-c-frontend 63fa194), an implicit zero step at
  its place among them (docs/C-SEMANTICS.md, *Known imprecisions*). So the
  evaluations and the writes are split: any pending store's value may be
  evaluated, at any time before its write (`Red.litPick`; one with the
  implicit conversion as if by assignment, `convAtWrite`, only as the
  first pending step's), and is then
  held (`Red.litEval`, `Red.litHold`); the writes are made one at a
  time, the first pending step's first (`Red.litStore`, `Red.litZero`,
  ...), each once its value is held. A pending store whose expression
  term equals the one just evaluated, source positions included, holds
  that value too (`litHold`): the model's sharing rule, which is how a GNU
  range designator's replicated value is evaluated once. Which stores
  carry such terms is the frontend's elaboration: it gives an expression
  its conservative classifier deems effectful (`++i`, `next()`, a
  statement expression), in a range over more than one element, a
  temporary instead, each such expression its own, and a literal with a
  retained store assigning one does not start (`RangeTemp`, for
  `litStart` and `litStartAgg`), so none of its terms is evaluated.
  Terms the frontend synthesizes at the default position, such as the
  remaining characters of two overridden string members, can be equal
  without a range and are shared too, with no change in value. GCC's
  documentation promises only that, when the range's value is
  evaluated, its side effects are not repeated for each element (an overridden one's may be omitted altogether: GCC 11.5 makes no call of `bump` for `int a[2] = {[0 ... 1] = bump(), [0] = 0, [1] = 1};`, as C17 6.7.9p19's footnote allows),
  and GCC can compute a value with none again for each element (GCC 11.5 at `-O0 -fPIE`
  computes `&x` four times for `(int *[4]){[0 ... 3] = &x}`).

  `.op (.compoundLit x pending) ty (k :: hs)` holds the steps not yet
  written, in order, one slot `hs[i]` for each (`litOpen` while the value
  of a store is not held, `.val v []` once it is), and a status `k`:
  `.val .void fp` when no evaluation is in progress (`fp` is the
  footprint so far, with the writes of the initialisation, which are
  settled: the object is initialised before the literal's value
  computation, so `++(int){1}` is defined, while the writes still
  conflict with unsequenced siblings, `Conflict`), `.seqd (.compoundLit x
  [st]) ty fp e` while the value of the store `st` is evaluated (the
  footprint of the steps before it settled, sequenced before it), and
  `.op (.compoundLit x [st]) ty [.val v fp]` once it is evaluated. A
  write is made only with no evaluation in progress.

  A literal with a volatile part, or a store the semantics cannot make
  (no access of the subobject's type, a misaligned packed member, stored,
  zeroed or initialised from a string, a flexible array member), is stuck
  (outside the domain), not undefined. A named bit-field member is stored
  or zeroed by the rules after `Red.litDone` (`Red.litPickBF` to
  `Red.litZeroBF`). -/
  /-- Start evaluating a compound literal of a type that is not a
  structure or union (or an array of them): its steps are all pending,
  no value held. It may be evaluated again in its object's lifetime (a
  backward `goto`, 6.5.2.5p15, or a loop's controlling expression): its
  writes are made in list order whatever the evaluation, so the earlier
  instance's values are seen until each write. No store assigns a range
  designator's temporary (`RangeTemp`: a later store reads it, and could
  be evaluated first). -/
  | litStart {x steps ty cat loc m b lv} : X.act.locals x = some b → X.act.localVar x = some lv →
      holdsComp lv.type.ty = false → ¬ VolPart (X.L.comps X.act.unit) lv.type → ¬ RangeTemp steps.toList →
      Red X (.src (.mk (.compoundLit x steps) ty cat loc)) m
        (.op (.compoundLit x steps) ty (.val .void [] :: litSlots x ty steps.toList)) m
  /-- Start evaluating a compound literal of a structure or union type (or
  an array of them): first the bytes that no step initialises (padding,
  and the bytes of the other members of a union) and that are
  indeterminate are set to zero, as `Step.initAgg` sets them for a
  declared object (they take unspecified values, 6.2.6.1p6, p7, and zero
  is this semantics' choice). On a first evaluation every byte is
  indeterminate (`AllocLocals`). A literal evaluated again keeps the
  determinate bytes of the earlier instance (unspecified values too), so
  the bits of a byte that a bit-field shares with another are not
  changed before that field's write. No member is written and no scalar
  is modified (no footprint). A literal with a
  volatile part at any depth (`VolPart`) has no start, nor one with a
  `const` member at any depth that is not itself `const` (`ConstPart`:
  a refusal kept until the intake lifts #222's refusal of `const`
  members, docs/design/C17-PROFILE.md section 4.4; the member's bits are
  read-only by the block's type, `Block.ConstAt`),
  nor one with a member that may be misplaced for its type's alignment
  (`MisalignedPart`: a packed structure or union; a later access to the
  member, initialised or not, could not be made), nor one with a store
  that assigns a range temporary (`RangeTemp`, as `Red.litStart`), nor
  one holding a structure with a flexible array member (`FlexPart`: the
  member's pointer, which C allows, could not be formed). -/
  | litStartAgg {x steps ty cat loc m b lv n blk} : X.act.locals x = some b → X.act.localVar x = some lv →
      holdsComp lv.type.ty = true → ¬ VolPart (X.L.comps X.act.unit) lv.type →
      (constObj lv.type = true ∨ ¬ ConstPart (X.L.comps X.act.unit) lv.type) →
      objSize X.L.target (X.L.comps X.act.unit) (X.L.enums X.act.unit) lv.type.ty = some n → m.blocks b = some blk → blk.alive →
      n ≤ blk.size →
      ¬ MisalignedPart X.L.target (X.L.comps X.act.unit) (X.L.enums X.act.unit) lv.type →
      ¬ RangeTemp steps.toList → ¬ FlexPart (X.L.comps X.act.unit) lv.type →
      Red X (.src (.mk (.compoundLit x steps) ty cat loc)) m
        (.op (.compoundLit x steps) ty (.val .void [] :: litSlots x ty steps.toList))
        (m.update b (Mem.setBytes blk 0 ((List.range n).map fun j =>
          if stepsCover X.L.target (X.L.comps X.act.unit) (X.L.enums X.act.unit) lv.type steps.toList j || blk.contents j != .undef
          then blk.contents j else .int 0)))
  /-- Evaluate the value of a pending store whose value is not held, any
  of them (6.7.9p23: the initialisers' evaluations are indeterminately
  sequenced; the effects of the steps taken settled before it). Its
  subobject has no volatile part, has an access (`accessOf`: not an
  atomic or a structure value, which `Red.litStore` cannot store) and is
  aligned for it (not a member of a packed structure placed off its
  alignment). A value with the frontend's implicit conversion as if by
  assignment (`convAtWrite`) is picked only as the first pending
  step's, whose write may follow at once (`Step.initEarly`; issue #812). -/
  | litPick {x steps hs ty fp m lv path e off sty} {i : Nat} : X.act.localVar x = some lv →
      steps.toList[i]? = some (InitStep.store path e) → hs[i]? = some (litOpen x ty) →
      (∀ b, X.act.locals x = some b → ∃ c al, accessOf X.L.target (X.L.enums X.act.unit) sty = some (c, al) ∧ m.Aligned (.blk b off .whole) al) →
      subobject X.L.target (X.L.comps X.act.unit) (X.L.enums X.act.unit) lv.type path.toList = some (off, sty) → hasVolatile sty = false →
      LitSlots x ty hs → (convAtWrite e = true → i = 0) →
      Red X (.op (.compoundLit x steps) ty (.val .void fp :: hs)) m
        (.op (.compoundLit x steps) ty (.seqd (.compoundLit x ⟨[.store path e]⟩) ty fp.settle (.src e) :: hs)) m
  /-- The value of the store being evaluated is ready: it is kept, with
  the footprint so far, for `Red.litHold`. -/
  | litEval {x path e ty fp v fp' m} :
      Red X (.seqd (.compoundLit x ⟨[.store path e]⟩) ty fp (.val v fp')) m
        (.op (.compoundLit x ⟨[.store path e]⟩) ty [.val v (fp ++ fp')]) m
  /-- Hold the value just evaluated for its store, and for every pending
  store with the same expression term, source positions included
  (`litHold`, the model's sharing rule: a GNU range designator's
  replicated value, where GCC promises only that the value's side
  effects, when it is evaluated, are not repeated for each element;
  expressions written separately differ in their source positions,
  though terms the frontend synthesizes at the default position can be
  equal). No evaluation is then in
  progress. -/
  | litHold {x steps ty path e v fp hs m} :
      LitSlots x ty hs →
      Red X (.op (.compoundLit x steps) ty (.op (.compoundLit x ⟨[.store path e]⟩) ty [.val v fp] :: hs)) m
        (.op (.compoundLit x steps) ty (.val .void fp :: litHold v e steps.toList hs)) m
  /-- Write the held value of the first pending step, a store, into its
  subobject (6.7.9p11, p17, in list order, p19), as an initialisation
  (`Mem.Initialise`: also into a `const` literal, whose block is
  read-only, 6.7.3p6 forbidding only its modification), with the write in
  the footprint (of a whole complex object for a complex subobject,
  `TouchKind.whole`). A value that cannot be stored is undefined
  (`RedUB.litStoreUB`), as `Step.initUB`. The subobject is not volatile,
  nor inside a volatile object (`volAbove` false, asked directly). No
  such state is reached: `Red.litStart` and `Red.litStartAgg` already
  refuse a literal with a volatile part (`VolPart`), so a store inside a
  volatile literal has no rule twice. -/
  | litStore {x steps rest ty fp v hfp hs m b lv path e off sty c al m'} : X.act.locals x = some b →
      X.act.localVar x = some lv → steps.toList = .store path e :: rest →
      subobject X.L.target (X.L.comps X.act.unit) (X.L.enums X.act.unit) lv.type path.toList = some (off, sty) →
      accessOf X.L.target (X.L.enums X.act.unit) sty = some (c, al) → sty.quals.volatile = false →
      volAbove (X.L.comps X.act.unit) lv.type path.toList = false →
      m.Initialise c al (.blk b off .whole) v b off m' →
      LitSlots x ty hs →
      Red X (.op (.compoundLit x steps) ty (.val .void fp :: .val v hfp :: hs)) m
        (.op (.compoundLit x ⟨rest⟩) ty (.val .void (fp ++ [⟨true, b, off, c.size, true, false, false, if c.isCplx then .whole else .plain⟩]) :: hs)) m'
  /-- Zero the subobject of the first pending step, a zero step (6.7.9p10,
  p21: every byte zero, which is arithmetic zero and the null pointer),
  of a scalar or an array of them, with the writes in the footprint,
  byte by byte (`byteWrites`), so that they meet an access to any scalar
  they cover, or for a complex type or an array of one, one write of each
  whole complex object (`zeroWrites`). The subobject is aligned for its type (not a member of a
  packed structure placed off its alignment, which `Red.litPick` refuses
  for a store: so a zero step, as for `y` in `(struct P){.x = 1}` with
  `P` packed, is refused too, and leaving the member out of the list
  cannot turn the refusal into undefined behaviour at a later load). Not
  inside a volatile object (`volAbove`, as `Red.litStore`). -/
  | litZero {x steps rest ty fp h hs m b lv path off sty n blk} : X.act.locals x = some b → X.act.localVar x = some lv →
      steps.toList = .zero path :: rest →
      subobject X.L.target (X.L.comps X.act.unit) (X.L.enums X.act.unit) lv.type path.toList = some (off, sty) → hasVolatile sty = false →
      volAbove (X.L.comps X.act.unit) lv.type path.toList = false →
      objSize X.L.target (X.L.comps X.act.unit) (X.L.enums X.act.unit) sty.ty = some n → m.blocks b = some blk → blk.alive →
      off + n ≤ blk.size → holdsComp sty.ty = false →
      (∃ al, objAlign X.L.target (X.L.comps X.act.unit) (X.L.enums X.act.unit) sty.ty = some al ∧ m.Aligned (.blk b off .whole) al) →
      LitSlots x ty hs →
      Red X (.op (.compoundLit x steps) ty (.val .void fp :: h :: hs)) m
        (.op (.compoundLit x ⟨rest⟩) ty (.val .void (fp ++ zeroWrites X.L.target sty.ty b off n) :: hs))
        (m.update b (Mem.setBytes blk off (List.replicate n (.int 0))))
  /-- A zero step over a subobject that holds a structure or union
  (6.7.9p10, p21: its members zero, recursively, a union's first named
  member, and its padding zero bits), all its bytes at once, with the
  writes in the footprint, byte by byte (`byteWrites`), so that they meet
  an access to any scalar or bit-field they cover. One step: no
  initialiser is evaluated between the writes, so on a re-evaluation of
  the literal (through a pointer to its earlier instance) none sees a
  part zeroed and then zeroed again after it writes it, nor a union's
  member zeroed in part, and the padding is zeroed too. The literal's
  start refuses a misaligned part (`MisalignedPart`), so no member
  zeroed here is one. Not inside a volatile object (`volAbove`, as
  `Red.litStore`). -/
  | litZeroAgg {x steps rest ty fp h hs m b lv path off sty n blk} : X.act.locals x = some b →
      X.act.localVar x = some lv → steps.toList = .zero path :: rest →
      subobject X.L.target (X.L.comps X.act.unit) (X.L.enums X.act.unit) lv.type path.toList = some (off, sty) → hasVolatile sty = false →
      volAbove (X.L.comps X.act.unit) lv.type path.toList = false →
      objSize X.L.target (X.L.comps X.act.unit) (X.L.enums X.act.unit) sty.ty = some n → m.blocks b = some blk → blk.alive →
      off + n ≤ blk.size → holdsComp sty.ty = true →
      LitSlots x ty hs →
      Red X (.op (.compoundLit x steps) ty (.val .void fp :: h :: hs)) m
        (.op (.compoundLit x ⟨rest⟩) ty (.val .void (fp ++ byteWrites b off n) :: hs))
        (m.update b (Mem.setBytes blk off (List.replicate n (.int 0))))
  /-- Initialise the character (or wide character) array of the first
  pending step from a string literal (6.7.9p14, p15; the frontend's
  `InitStep.string path units count`), all its elements in one step, as
  `Step.initString` does for a declared array (`strInitBytes`: the units
  copied, then zeros), with the writes in the footprint, byte by byte.
  The array is aligned for its element type, as `Red.litZero` requires
  (a wide string into a misaligned packed member is refused, not
  undefined at a later access). -/
  | litString {x steps rest ty fp h hs m b lv path units count off sty q n ek blk} : X.act.locals x = some b →
      X.act.localVar x = some lv → steps.toList = .string path units count :: rest →
      subobject X.L.target (X.L.comps X.act.unit) (X.L.enums X.act.unit) lv.type path.toList = some (off, sty) →
      sty.ty = .array q (.fixed n) → q.ty = .int ek → hasVolatile sty = false →
      count = min n units.size → units.size ≤ n + 1 →
      m.blocks b = some blk → blk.alive → off + n * unitSize X.L.target ek ≤ blk.size →
      (∃ al, objAlign X.L.target (X.L.comps X.act.unit) (X.L.enums X.act.unit) sty.ty = some al ∧ m.Aligned (.blk b off .whole) al) →
      LitSlots x ty hs →
      Red X (.op (.compoundLit x steps) ty (.val .void fp :: h :: hs)) m
        (.op (.compoundLit x ⟨rest⟩) ty (.val .void (fp ++ byteWrites b off (n * unitSize X.L.target ek)) :: hs))
        (m.update b (Mem.setBytes blk off (strInitBytes (unitSize X.L.target ek) units count n)))
  /-- Every step taken: the literal designates its object (an lvalue,
  6.5.2.5p4), with the footprint of its initialisation. -/
  | litDone {x ty fp m b} : X.act.locals x = some b →
      Red X (.op (.compoundLit x ⟨[]⟩) ty [.val .void fp]) m (.loc (.blk b 0 .whole) fp) m
  /- Bit-fields of compound literals (C17 6.5.2.5, 6.7.9, 6.7.2.1p10;
  docs/C-SEMANTICS.md, *Compound literals*, *Bit-fields*). The steps of
  a literal at a path that ends at a named bit-field member
  (`bfSubobject`: through elements and members, a non-volatile field of
  an integer type), as `Step.initStoreBF` to `Step.initZeroBF` are for a
  declared object, the writes in the footprint as a bit-field store's
  (`bfFoot`), settled as `Red.litStore`'s write is. -/
  /-- Evaluate the value of a pending store to a bit-field whose value is
  not held, any of them (6.7.9p23), as `Red.litPick` (a converted value
  only as the first pending step's); the value is held
  by `Red.litEval` and `Red.litHold`. A bit-field is written byte by byte
  (`Mem.BFWrite`), so no access or alignment is asked. -/
  | litPickBF {x steps hs ty fp m lv path e off bf} {i : Nat} : X.act.localVar x = some lv →
      steps.toList[i]? = some (InitStep.store path e) → hs[i]? = some (litOpen x ty) →
      bfSubobject X.L.target (X.L.comps X.act.unit) (X.L.enums X.act.unit) lv.type path.toList = some (off, bf) →
      LitSlots x ty hs → (convAtWrite e = true → i = 0) →
      Red X (.op (.compoundLit x steps) ty (.val .void fp :: hs)) m
        (.op (.compoundLit x steps) ty (.seqd (.compoundLit x ⟨[.store path e]⟩) ty fp.settle (.src e) :: hs)) m
  /-- Write the held value of the first pending step, a store to a
  bit-field, already converted to the field's declared type (6.7.9p11,
  p17, in list order, p19), in the field's width (`Mem.BFWrite`, as
  `Step.initBFV`: also into a `const` literal, initialisation being no
  modification, 6.7.3p6), with the field's store footprint (`bfFoot`),
  settled. A floating initialiser (`bfFromFloat`) must fit the field's
  width (6.3.1.4p1), and the unit must lie within the object (`BFInit`).
  Otherwise, and for a value that is neither an integer nor indeterminate
  (the missing value of a call, 6.9.1p12), it is undefined
  (`RedUB.litStoreBFUB`), as `Step.initBFUB`. -/
  | litStoreBF {x steps rest ty fp z hfp hs m b lv path e off bf m'} : X.act.locals x = some b →
      X.act.localVar x = some lv → steps.toList = .store path e :: rest →
      bfSubobject X.L.target (X.L.comps X.act.unit) (X.L.enums X.act.unit) lv.type path.toList = some (off, bf) → BFInit m b off bf →
      (bfFromFloat e = true → bfWrap bf z = z) → m.BFWrite bf b off z m' →
      LitSlots x ty hs →
      Red X (.op (.compoundLit x steps) ty (.val .void fp :: .val (.int z) hfp :: hs)) m
        (.op (.compoundLit x ⟨rest⟩) ty (.val .void (fp ++ bfInitFoot bf b off) :: hs)) m'
  /-- A held indeterminate value of the first pending step, a store to a
  bit-field (`bfIndetVal`), which the frontend gives without a conversion
  when it has the field's declared type, is copied into the bit-field, as
  `Step.initBFIndet`: the field's bits take an arbitrary value of its
  width (a model choice, more defined than C). -/
  | litBFIndet {x steps rest ty fp v hfp hs m b lv path e off bf z m'} : X.act.locals x = some b →
      X.act.localVar x = some lv → steps.toList = .store path e :: rest →
      bfSubobject X.L.target (X.L.comps X.act.unit) (X.L.enums X.act.unit) lv.type path.toList = some (off, bf) → bfIndetVal v = true →
      BFInit m b off bf → bfWrap bf z = z → m.BFWrite bf b off z m' →
      LitSlots x ty hs →
      Red X (.op (.compoundLit x steps) ty (.val .void fp :: .val v hfp :: hs)) m
        (.op (.compoundLit x ⟨rest⟩) ty (.val .void (fp ++ bfInitFoot bf b off) :: hs)) m'
  /-- The first pending step, a zero step of a bit-field (6.7.9p10, p21:
  a member not explicitly initialised), as `Step.initZeroBF` (see
  `BFInit` and `RedUB.litZeroBFUB`). -/
  | litZeroBF {x steps rest ty fp h hs m b lv path off bf m'} : X.act.locals x = some b →
      X.act.localVar x = some lv → steps.toList = .zero path :: rest →
      bfSubobject X.L.target (X.L.comps X.act.unit) (X.L.enums X.act.unit) lv.type path.toList = some (off, bf) → BFInit m b off bf →
      m.BFWrite bf b off 0 m' →
      LitSlots x ty hs →
      Red X (.op (.compoundLit x steps) ty (.val .void fp :: h :: hs)) m
        (.op (.compoundLit x ⟨rest⟩) ty (.val .void (fp ++ bfInitFoot bf b off) :: hs)) m'
  -- Floating compound assignment and `++`/`--` (docs/C-SEMANTICS.md,
  -- *Floating compound assignment and `++`/`--`*).
  /-- Compound assignment `l op= r` with a floating computation type `ct`
  (C11 6.5.16.2p3, 6.3.1.8): `l` is read once and converted to `ct`
  (`tc`; exactly when the value is representable in `ct`, otherwise
  rounded to nearest, 6.3.1.4p2: `16777217` to `float`),
  combined with `r` (already of `ct`) by `FltArith` in `ct`'s format, and
  the result converted back to `l`'s type (`fc`, or `toBool` to `_Bool`:
  `fltBack`) and stored; the value is
  the stored value (6.5.16p3). Converting back to an integer type other
  than `_Bool` is undefined if the truncated result is out of range
  (6.3.1.4p1), or if it is a NaN or an infinity (6.3.1.4p1: it has no
  integral part that can be represented) (`Conv.fltToInt`): `int i = 0; i += 3e9;`; to
  `_Bool` it is a comparison with 0, always defined (6.3.1.2). A result
  `FltArith` permits that does not convert back can give an undefined
  branch (under `RedUB.fcompoundBack`'s premises, through
  `Step.exprUBSome`). The read
  of `l` takes part in the conflict check, and the store in the write
  check, as for `compound`. -/
  | fcompound {o k l r ct tc fc fe ty p y f₁ f₂ m c al b off m₁ x m₂ a f z m₃ z' m₄} :
      l.ty.quals.volatile = false → accessOf X.L.target (X.L.enums X.act.unit) l.ty = some (c, al) →
      CompoundNoConflict f₁ ⟨false, b, off, c.size, false, false, MemberRepr m b off l, touchKindAt m b off c l⟩ f₂ → m.LoadV c al p b off m₁ x →
      Conv X.L.target (X.L.prog X.act.unit) m₁ tc l.ty.ty ct.ty x m₂ a → arithFltOf X.L.target k = some f → FltArith f o a y z →
      Conv X.L.target (X.L.prog X.act.unit) m₂ (fltBack fc l.ty.ty) ct.ty l.ty.ty z m₃ z' → m₃.Store c al p z' b off m₄ →
      ¬ WriteClash (f₁ ++ f₂) ⟨true, b, off, c.size, false, false, MemberRepr m b off l, touchKindAt m b off c l⟩ →
      Red X (.op (.compoundAssign o k l r ct tc fc fe) ty [.loc p f₁, .val y f₂]) m
        (.val z' (f₁ ++ f₂ ++ [⟨false, b, off, c.size, false, false, MemberRepr m b off l, touchKindAt m b off c l⟩, ⟨true, b, off, c.size, false, false, MemberRepr m b off l, touchKindAt m b off c l⟩])) m₄
  /-- `++`/`--` on a floating lvalue (C11 6.5.2.4, 6.5.3.1): `l op= 1`
  (6.5.3.1p2, 6.5.2.4p2), computed in `l`'s own type, so in its format:
  the value plus or minus `1.0` (`fltOne`), by `FltArith`, and stored. A
  prefix operator's value is the new value, a postfix one's the old,
  bit for bit. The floating arithmetic is total (F.3: with
  `double d = DBL_MAX;`, `d++` stores `DBL_MAX`; with `d = INFINITY`,
  `d--` stores `INFINITY`), and there is no conversion back, so no result
  of `FltArith` is undefined (a signalling NaN may become any value,
  F.2.1); the update is undefined only through the access (an
  unsequenced write clash, or an indeterminate value of a `register`-like
  object; the read, `Mem.LoadV`, picks the indeterminate bytes of any
  other object, `Mem.LoadV.wide`, and its value is determinate when the
  pointer fragments kept beside them resolve). The
  update is unsequenced with the side effects of the operand, as for
  `incDec`. -/
  | fincDec {pre inc l k ct fe ty p fp m c al b off m₁ x f r m₂} : l.ty.quals.volatile = false →
      accessOf X.L.target (X.L.enums X.act.unit) l.ty = some (c, al) → arithFltOf X.L.target k = some f →
      m.LoadV c al p b off m₁ x → FltArith f (if inc then .add else .sub) x (fltOne f) r →
      m₁.Store c al p r b off m₂ → ¬ WriteClash fp ⟨true, b, off, c.size, false, false, MemberRepr m b off l, touchKindAt m b off c l⟩ →
      Red X (.op (.incDec pre inc l k ct fe) ty [.loc p fp]) m
        (.val (if pre then r else x) (fp ++ [⟨false, b, off, c.size, false, false, MemberRepr m b off l, touchKindAt m b off c l⟩, ⟨true, b, off, c.size, false, false, MemberRepr m b off l, touchKindAt m b off c l⟩])) m₂
  -- String literals (the strings slice).
  /-- A string literal designates its array object (C11 6.4.5p6: an
  array of static storage duration, in the startup memory,
  `Linked.strBlock`, `InitMem.strs`), as an lvalue (6.5.1p4), which then
  decays to a pointer to its first element (6.3.2.1p3, `arrayDecay`).
  The object is read-only, so a store into it, by any lvalue, is
  undefined (6.4.5p7; `Mem.Store`, `StrBlock.kind`). Each evaluation of
  the same literal designates the same object (it exists, and keeps its
  values, for the whole execution: 6.2.4p3). -/
  | stringLit {s ty cat loc b m} : X.L.strBlock X.act.unit s = some b →
      Red X (.src (.mk (.stringLit s) ty cat loc)) m (.loc (.blk b 0 .whole) []) m
  -- Small constructs (docs/C-SEMANTICS.md, *Small constructs*): GNU `i += p`
  -- and C23 `nullptr_t` objects and comparisons.
  /-- GNU `l += p` on an integer lvalue `l` and a pointer `p`
  (`intPtrAddAssign`; C11 6.5.16.2p1 does not allow it, GCC accepts it
  with `-fpermissive`): `p` plus the value of `l` as the index, scaled
  (pointer arithmetic, 6.5.6p8: undefined outside the object and one past
  its end), converted back to the type of `l` with `fc` (`pointerToInt`,
  6.3.2.3p6: undefined if not representable, and exposing the block,
  as for the cast `(T)(p + l)` it stands for, where GCC keeps the low
  bits, a choice, docs/C-SEMANTICS.md; or `toBool` for a `_Bool` `l`)
  and stored; `p` has a pointer to an object type (GNU's arithmetic on a
  function pointer has no rule, whatever the value's provenance, as
  `NodeInSlice` has it), and `l` has an integer type, not an enumerated
  one (GCC rejects `e += p` for an enumerated `e`, even with
  `-fpermissive`). The value is the stored value;
  `l` is read once, and that read takes part in the conflict check, as
  for `compound` (`CompoundNoConflict`: a write in `p` that a call
  settled comes before the read, `i += g(i = 1)`). -/
  | intPtrAdd {l r} {sz : Nat} {fc ty p q f₁ f₂ m c al b off m₁ x q' m₂ z m₃} : l.ty.quals.volatile = false →
      accessOf X.L.target (X.L.enums X.act.unit) l.ty = some (c, al) → CompoundNoConflict f₁ ⟨false, b, off, c.size, false, false, MemberRepr m b off l, touchKindAt m b off c l⟩ f₂ →
      m.LoadV c al p b off m₁ (.int x) → m₁.PtrAdd (m₁.norm q) (x * sz) q' →
      Conv X.L.target (X.L.prog X.act.unit) (m₁.commitAdd q (x * sz)) fc r.ty.ty l.ty.ty (.ptr q') m₂ z →
      m₂.Store c al p z b off m₃ → ¬ WriteClash (f₁ ++ f₂) ⟨true, b, off, c.size, false, false, MemberRepr m b off l, touchKindAt m b off c l⟩ →
      (∀ q₀ f, r.ty.ty = .pointer q₀ → q₀.ty ≠ .function f) → (∃ k, l.ty.ty = .int k) →
      Red X (.op (.intPtrAddAssign l r sz fc) ty [.loc p f₁, .val (.ptr q) f₂]) m
        (.val z (f₁ ++ f₂ ++ [⟨false, b, off, c.size, false, false, MemberRepr m b off l, touchKindAt m b off c l⟩, ⟨true, b, off, c.size, false, false, MemberRepr m b off l, touchKindAt m b off c l⟩])) m₃
  /-- The lvalue conversion of a non-volatile `nullptr_t` object (C23
  6.3.2.1p2): its value is `nullptr`, the type's only value (C23 6.2.5p23;
  `.int 0`, as the constant has it, `NullVal`). The object is read as an
  unsigned integer of a pointer's size and alignment (C23 7.21.2: it has
  the representation of a null pointer, all zero bits on this target;
  `Mem.Load`: undefined if it is dead, out of bounds or misaligned, as
  for any access; the access is in the footprint), and its bytes must be
  zero: by their value, so a stored null pointer's bytes and zero bytes
  of a non-null pointer read as integers do (exposing the pointer, as an
  integer read does), while another representation, as an uninitialised
  object's or a nonzero byte written through a character type, makes the
  conversion undefined (C23 7.21.2p3; `RedUB.nullptrAccess`). An unsettled
  side effect on the object in the designator's evaluation is undefined,
  as for `Red.load` (`WriteClash`, C17 6.5p2). -/
  | loadNullptr {e cst fe ty p fp m b off m' rp} : e.ty.quals.volatile = false → e.ty.ty = .nullptr →
      m.Load (.int X.L.target.pointer.size false) X.L.target.pointer.align p b off m' (.int 0) →
      ¬ WriteClash fp ⟨false, b, off, X.L.target.pointer.size, false, false, MemberRepr m b off e, touchKindAt m b off (.int X.L.target.pointer.size false) e⟩ →
      Red X (.op (.conv .lvalue e cst fe rp) ty [.loc p fp]) m
        (.val (.int 0) (fp ++ [⟨false, b, off, X.L.target.pointer.size, false, false, MemberRepr m b off e, touchKindAt m b off (.int X.L.target.pointer.size false) e⟩])) m'
  /-- Simple assignment to a non-volatile `nullptr_t` object (C23
  6.5.16.1p2): the stored representation is that of a null pointer (C23
  7.21.2), stored as `Red.assign` stores a pointer (`Mem.Store`: dead, out
  of bounds, misaligned and read-only objects are undefined, and so is a
  store unsequenced with a side effect on the object). The value is
  `nullptr`. -/
  | assignNullptr {l r ty p v f₁ f₂ m b off m'} : l.ty.quals.volatile = false → l.ty.ty = .nullptr →
      NullVal v → NoConflict [f₁, f₂] → m.Store .ptr X.L.target.pointer.align p (.ptr (.addr 0)) b off m' →
      ¬ WriteClash (f₁ ++ f₂) ⟨true, b, off, Chunk.ptr.size, false, false, MemberRepr m b off l, touchKindAt m b off .ptr l⟩ →
      Red X (.op (.assign l r) ty [.loc p f₁, .val v f₂]) m
        (.val (.int 0) (f₁ ++ f₂ ++ [⟨true, b, off, Chunk.ptr.size, false, false, MemberRepr m b off l, touchKindAt m b off .ptr l⟩])) m'
  /-- `==` and `!=` of two `nullptr_t` operands (C23 6.5.9p2, p7): both are
  `nullptr`, so `==` is 1 and `!=` is 0. (A `nullptr_t` operand compared
  with a pointer is converted to the pointer's type, `nullToPointer`, and
  compared by `ptrEq`. A `nullptr_t` operand converted from a null
  pointer constant, `nullToPointer`, holds a null pointer; two of them are
  compared by `ptrEq`, which also gives equal, so this rule asks that one
  operand be the constant's `.int 0`.) -/
  | cmpNullptr {o a b fe ty x y f₁ f₂ m} : (o = .eq ∨ o = .ne) → a.ty.ty = .nullptr → b.ty.ty = .nullptr →
      NullVal x → NullVal y → (x = .int 0 ∨ y = .int 0) → NoConflict [f₁, f₂] →
      Red X (.op (.cmp o .pointer a b fe) ty [.val x f₁, .val y f₂]) m
        (.val (.int (if o == .eq then 1 else 0)) (f₁ ++ f₂)) m
  -- Bit-fields (docs/C-SEMANTICS.md, *Bit-fields*). A bit-field
  -- designator is the node `.op (.bitField x c i) bty [.loc p fp]`, `p`
  -- designating the structure or union; it has no rule of its own, and the
  -- rules below consume it. With no step they are undefined
  -- (`RedUB.bitField`).
  /-- The lvalue conversion of a non-volatile bit-field (C17 6.3.2.1p2,
  6.7.2.1p10): the field's value (`Mem.BFRead`), of its declared type;
  indeterminate if one of its bytes is. Undefined if the composite is no
  live object (`BFAt`), or if the designator's evaluation left an
  unsettled write to the field (`BFClash`:
  `s[s[0].a++].a` reads `s[0].a` unsequenced with its increment, C17
  6.5p2, 6.5.2.4p2). -/
  | bfLoad {e cst fe ty x c i bty p fp m bf b o m₁ v rp} : bty.quals.volatile = false →
      BFAt (X.L.comps X.act.unit) m c i p bf b o → ¬ BFClash fp bf b o → (m.commit p true).BFRead bf b o m₁ v →
      Red X (.op (.conv .lvalue e cst fe rp) ty [.op (.bitField x c i) bty [.loc p fp]]) m
        (.val v (fp ++ bfFoot bf false b o)) m₁
  /-- Simple assignment to a non-volatile bit-field (C17 6.5.16.1p2): the
  right operand, already converted to the field's declared type, is
  stored in the field's width (`Mem.BFWrite`, `bfWrap`: modulo
  `2 ^ width`, GCC's choice for a signed field, 6.3.1.3p3); the value is
  the field's value after the store (6.5.16p3: the value of the left
  operand after the assignment). An indeterminate right operand that
  needed a conversion never gets here (the conversion has no rule for it,
  *Bytes and the uninitialised-read rule*); one copied without a
  conversion is `bfAssignIndet`. Undefined if the object is not writable
  (6.7.3p6), a floating value converted to the field does not fit its
  width (`bfFromFloat`, 6.3.1.4p1), or an operand has an unsettled write
  to the field (6.5p2, 6.5.16p3; `BFClash`: a
  pending write, not a read, so `s.a = s.a` is defined and `s.a = s.a++`
  is not). -/
  | bfAssign {l r ty x c i bty p v f₁ f₂ m bf b o blk m₁} : bty.quals.volatile = false →
      BFAt (X.L.comps X.act.unit) m c i p bf b o → m.blocks b = some blk → blk.BFWritable bf o →
      (bfFromFloat r = true → bfWrap bf v = v) →
      NoConflict [f₁, f₂] → (m.commit p true).BFWrite bf b o v m₁ →
      ¬ BFClash (f₁ ++ f₂) bf b o →
      Red X (.op (.assign l r) ty [.op (.bitField x c i) bty [.loc p f₁], .val (.int v) f₂]) m
        (.val (.int (bfWrap bf v)) (f₁ ++ f₂ ++ bfFoot bf true b o)) m₁
  /-- Simple assignment of an indeterminate value to a non-volatile
  bit-field (`bfIndetVal`). The frontend gives the right operand without a
  conversion when it already has the field's declared type (`s.b = s.a`,
  both `unsigned` fields, `s.a` indeterminate; `unsigned u; s.b = u;`), and
  a copy of an indeterminate value is not undefined (*Bytes and the
  uninitialised-read rule*). *Model choice:* the field's bits take an
  arbitrary value of its width (`x'`; as `fillIndet` does for the bits
  around a store), and the value of the assignment is the field's
  integer value after the store (the stored bits read at the field's
  width and signedness), `.int x'`: the value of the left operand after
  the assignment (6.5.16p3), as for `bfAssign`. C leaves the field's value
  indeterminate, so this is more defined than C, and holds of the
  compiler, which stores some bits and reads them back. Conflicts are as
  for `bfAssign`. -/
  | bfAssignIndet {l r ty x c i bty p v f₁ f₂ m bf b o blk x' m₁} : bty.quals.volatile = false →
      BFAt (X.L.comps X.act.unit) m c i p bf b o → m.blocks b = some blk → blk.BFWritable bf o →
      bfIndetVal v = true → NoConflict [f₁, f₂] → bfWrap bf x' = x' → (m.commit p true).BFWrite bf b o x' m₁ →
      ¬ BFClash (f₁ ++ f₂) bf b o →
      Red X (.op (.assign l r) ty [.op (.bitField x c i) bty [.loc p f₁], .val v f₂]) m
        (.val (.int x') (f₁ ++ f₂ ++ bfFoot bf true b o)) m₁
  /-- Compound assignment to a non-volatile bit-field (C17 6.5.16.2p3):
  as `compound`, with the field read once and the result stored in the
  field's width; the value is the field's value after the store. -/
  | bfCompound {op k l r ct tc fc fe ty x c i bty p y f₁ f₂ m bf b o blk m₁ v m₂ a s w z m₃ z' m₄} :
      bty.quals.volatile = false → BFAt (X.L.comps X.act.unit) m c i p bf b o → m.blocks b = some blk →
      blk.BFWritable bf o → BFCompoundNoConflict f₁ bf b o f₂ →
      (m.commit p true).BFRead bf b o m₁ v → Conv X.L.target (X.L.prog X.act.unit) m₁ tc l.ty.ty ct.ty v m₂ (.int a) →
      arithIntOf k = some (s, w) → intArith op s w a y = some z →
      Conv X.L.target (X.L.prog X.act.unit) m₂ fc ct.ty l.ty.ty (.int z) m₃ (.int z') → m₃.BFWrite bf b o z' m₄ →
      ¬ BFClash (f₁ ++ f₂) bf b o →
      Red X (.op (.compoundAssign op k l r ct tc fc fe) ty [.op (.bitField x c i) bty [.loc p f₁], .val (.int y) f₂]) m
        (.val (.int (bfWrap bf z')) (f₁ ++ f₂ ++ bfFoot bf false b o ++ bfFoot bf true b o)) m₄
  /-- Compound assignment to a non-volatile bit-field with a floating
  computation type (C17 6.5.16.2p3, 6.3.1.8), as `fcompound`: the field is
  read once (`Mem.BFRead`) and converted to `ct`, combined with `r` by
  `FltArith`, and the result is converted back to the field's declared
  type (`fltBack`) and stored. The field has a type of its `width` bits
  (6.7.2.1p10), so the conversion back is undefined if the truncated
  result does not fit those bits (6.3.1.4p1, as `bfFromFloat` is for `=`):
  `s.b += 1.5` with `unsigned b:5` holding 0 stores 1, and holding 31 it
  is undefined (32 does not fit). To `_Bool` it is a comparison with 0.
  The value is the stored value. Where `FltArith` permits several results
  and some of them do not fit, the step is undefined although others take
  it (`RedUB.bfFcompoundBack`). -/
  | bfFCompound {op k l r ct tc fc fe ty x c i bty p y f₁ f₂ m bf b o blk m₁ v m₂ a f z m₃ z' m₄} :
      bty.quals.volatile = false → BFAt (X.L.comps X.act.unit) m c i p bf b o → m.blocks b = some blk →
      blk.BFWritable bf o → BFCompoundNoConflict f₁ bf b o f₂ →
      (m.commit p true).BFRead bf b o m₁ v → Conv X.L.target (X.L.prog X.act.unit) m₁ tc l.ty.ty ct.ty v m₂ a →
      arithFltOf X.L.target k = some f → FltArith f op a y z →
      Conv X.L.target (X.L.prog X.act.unit) m₂ (fltBack fc l.ty.ty) ct.ty l.ty.ty z m₃ (.int z') → bfWrap bf z' = z' →
      m₃.BFWrite bf b o z' m₄ → ¬ BFClash (f₁ ++ f₂) bf b o →
      Red X (.op (.compoundAssign op k l r ct tc fc fe) ty [.op (.bitField x c i) bty [.loc p f₁], .val y f₂]) m
        (.val (.int z') (f₁ ++ f₂ ++ bfFoot bf false b o ++ bfFoot bf true b o)) m₄
  /-- `++`/`--` of a non-volatile bit-field (C17 6.5.2.4, 6.5.3.1): as
  `incDec`, the result stored in the field's width; a prefix operator's
  value is the field's value after the store, a postfix one's the old
  value. -/
  | bfIncDec {pre inc l k ct fe ty x c i bty p fp m bf b o blk m₁ v kl kc s w r m₂} :
      bty.quals.volatile = false → BFAt (X.L.comps X.act.unit) m c i p bf b o → m.blocks b = some blk →
      blk.BFWritable bf o → l.ty.ty = .int kl → ct.ty = .int kc → arithIntOf k = some (s, w) →
      (m.commit p true).BFRead bf b o m₁ (.int v) →
      intArith (if inc then .add else .sub) s w (convInt X.L.target kc v) 1 = some r →
      m₁.BFWrite bf b o (convInt X.L.target kl r) m₂ →
      ¬ BFClash fp bf b o →
      Red X (.op (.incDec pre inc l k ct fe) ty [.op (.bitField x c i) bty [.loc p fp]]) m
        (.val (.int (if pre then bfWrap bf (convInt X.L.target kl r) else v))
          (fp ++ bfFoot bf false b o ++ bfFoot bf true b o)) m₂
  -- Varargs (docs/C-SEMANTICS.md, *Variadic functions*).
  /-- `va_start(ap, parmN)` (C11 7.16.1.4), with `ap` pointing to the
  `va_list` structure: in an activation of a variadic definition, the
  structure is set as psABI §3.5.7 sets it (`vaListBytes`), to read the
  activation's variadic arguments from the first. The structure must be
  a live, writable object, in bounds and aligned (`Mem.Resolve`, as for a
  store); otherwise the behaviour is undefined. A `va_start` outside a
  variadic function has no step, so it is undefined (7.16.1.4p4: there is
  no rightmost parameter before the `, ...`); lean-c-frontend rejects it,
  so no program reaches it. The frontend drops `parmN`, so `va_start`
  does not depend on it, as GCC's does not: a `parmN` that is not the
  last named parameter, or one declared `register`, with an array or
  function type, or with a type not compatible with its promoted type
  (`short`; undefined, 7.16.1.4p4),
  is defined here, as with GCC: a refinement. A second `va_start` on the same `ap` without a `va_end`
  in between (undefined, 7.16.1.4p3) sets it again, as GCC does: a
  refinement. The macros' accesses to the structure are not in the
  footprint: C does not say how they are sequenced, and leaving them out
  makes no unsequenced use of them undefined. The layout written is System
  V's, so the target must use it (`Target.vaList`; `CallStep.internalVa`
  makes no frame on another target either). -/
  | vaStart {args nm fe ty p fp m vf b off blk} : X.act.va = some vf →
      m.Resolve (m.norm p) vaListSize 8 b off → m.blocks b = some blk → blk.WritableBytes off vaListSize →
      X.L.target.vaList = .sysvX86_64 →
      Red X (.op (.builtin .vaStart args nm fe) ty [.val (.ptr p) fp]) m (.val .void fp)
        (((m.commit p true).setAt b off (vaListBytes vf)).setLive b off true)
  /-- `va_end(ap)` (C11 7.16.1.3): the structure, a live writable object,
  must be one that `va_start` or `va_copy` initialised and no `va_end`
  ended since (`Mem.vaLive`), whatever its bytes now hold (after `ap` is
  passed to a function that applies `va_arg` to it, it is to be passed to
  `va_end`, 7.16p3), or hold bytes that read as a `va_list` (`VaListGet`
  and `VaStarted`: a copy of one's bytes, a refinement); otherwise, as for one never
  initialised, the behaviour is undefined (7.16.1.3p2). Its bytes stay
  as they were, as GCC's `va_end` leaves them: the step clears the mark
  and commits `p`'s resolution (`Mem.commit`, which may record an
  ambiguous pointer's choice), and changes no byte. 7.16.1.3p2 lets `va_end` modify `ap` so that it is no longer
  usable, and keeping the bytes is more defined than C17, which leaves
  what a later read of them gives unstated (docs/C-SEMANTICS.md, anchor
  `c17-1378-1`). A later `va_end`, `va_arg` or `va_copy` without a new
  `va_start` or `va_copy` then applies its own rule to the memory as it
  is then, as to any other: reading the bytes as a list (`VaListGet`, or
  `VaListGetFp` for the SSE class) is a premise of `va_arg`, not its
  only one, and one of `va_end`'s two alternatives, the other a set
  mark (with its object's resolution and writable bytes either way);
  `va_copy` copies the bytes as they are. A `va_arg` also needs a next argument in a unit's area
  (7.16.1.1p2; a slot of an environment's area may still be read,
  `VaEnvArea`, docs/C-SEMANTICS.md, c17-55). A refinement. A function that returns without its `va_end` (undefined,
  7.16.1.3p2) is defined here, as with GCC: a refinement; so is a
  `va_end` in another function than its `va_start`'s (7.16.1p1 asks the
  same one), as `Mem.vaLive` is by location, not by activation, for a
  list either premise covers: an environment's list with no mark whose
  `gp_offset` it left unwritten, or neither of whose pointers has
  provenance, has no step. -/
  | vaEnd {args nm fe ty p fp m b off blk} : m.Resolve (m.norm p) vaListSize 8 b off →
      m.blocks b = some blk → blk.WritableBytes off vaListSize →
      (m.vaLive b off = true ∨ ∃ m₁ gp ovf reg, VaListGet m p b off m₁ gp ovf reg ∧ VaStarted ovf reg) →
      X.L.target.vaList = .sysvX86_64 →
      Red X (.op (.builtin .vaEnd args nm fe) ty [.val (.ptr p) fp]) m (.val .void fp)
        ((m.commit p true).setLive b off false)
  /-- `va_copy(dest, src)` (C11 7.16.1.2): the 24 bytes of the structure
  `src` points to, a live object in bounds and aligned (`Mem.Resolve`, as
  for an access), are copied as they are into the structure `dest`
  points to, a live writable object, which is then recorded as
  initialised (`Mem.setLive`), so that `dest` reads the same arguments
  from the same one on (the psABI's `va_list` holds no pointer to
  itself, so a copy of its bytes is a copy of its state). No member is
  decoded, as GCC's `va_copy` loads none: an environment's list may leave
  `gp_offset` unwritten (an SSE `va_arg` does not need it) or both
  pointers unwritten, and is copied all the same, as C17 asks only an
  initialised `src`. So a `src` never initialised is copied too, though C
  makes that undefined (7.16.1.2p2): a refinement. Both pointers are
  resolved in the memory before the step, and their resolutions are then
  committed (`Mem.commit`), `src`'s first, as `Red.memcpy` does. Reinitialising
  a `dest` without a `va_end` in between (7.16.1.2p2) is defined, as with
  GCC. -/
  | vaCopy {args nm fe ty d s f₁ f₂ m bs os sblk bd od dblk} : NoConflict [f₁, f₂] →
      m.Resolve (m.norm s) vaListSize 8 bs os → m.blocks bs = some sblk →
      m.Resolve (m.norm d) vaListSize 8 bd od → m.blocks bd = some dblk → dblk.WritableBytes od vaListSize →
      X.L.target.vaList = .sysvX86_64 →
      Red X (.op (.builtin .vaCopy args nm fe) ty [.val (.ptr d) f₁, .val (.ptr s) f₂]) m (.val .void (f₁ ++ f₂))
        ((((m.commit s true).commit d true).setAt bd od (Mem.getBytes sblk os vaListSize)).setLive bd od true)
  /-- `va_arg(ap, T)` (C11 7.16.1.1) for `T` of the INTEGER class, from the
  register save area, as GCC's expansion reads it (psABI §3.5.7, *The
  va_arg Macro*): with `gp_offset` at most `48 - 8 w` for a `T` of `w`
  eightbytes (an enumerated `T`, as its compatible integer type, `vaTy`:
  C17 6.7.2.2p4), the value is read at `reg_save_area + gp_offset`, and
  `gp_offset` goes up by `8 w`. The slot read must hold the next
  argument of its class (`Mem.vaSlots`: an argument whose recorded
  cursor is the `va_list`'s `gp_offset` and `overflow_arg_area`,
  `VaCursor`; `fp_offset` is not compared, so an `int` stays readable
  after a later `double` was read from a vector register, though not
  after one read from the overflow area moved the shared cursor): reading past the
  last argument is undefined (7.16.1.1p2: "if there is no actual next
  argument"), and so is reading a later one, as a one-eightbyte `T` can
  in a register while the next argument, a 16-byte one, is on the stack
  (it would be read as if of type `T`). A slot in an area of the
  environment's (`VaEnvArea`: a `va_list` that an external variadic
  function started and passed to a function of the units, C11 7.16p3)
  has no record, and is read without these checks: a refinement. Its
  `overflow_arg_area` need then not name a block (`VaCursor` is the
  record's check; a list whose arguments are all in registers may hold
  any address there, or none, `VaPtrField`), though `VaListGet` decodes
  it, as any read of the structure does. Its type must
  agree with `T` (`VaArgOK`, 7.16.1.1p2), and so must the lengths of
  `T` known from its saved bounds with the constant lengths of the
  recorded type (`VaShape`); otherwise undefined. The
  structure must hold a `va_list` (`VaListGet`): one never set by
  `va_start` or `va_copy`, or ended by `va_end` while the bytes it
  needs remain indeterminate, is indeterminate (character picks of the
  bytes are one way to make the representation usable again; a
  `__builtin_memcpy` restoring bytes saved before `va_end` is another), and
  `va_arg` on it is undefined (7.16.1.1p2: `ap` initialised by
  `va_start` or `va_copy`, 7.16.1.3p2), and so is one whose
  `reg_save_area` has no provenance (null, as in a `static va_list` never
  started; the units' `va_start` leaves it pointing at a register save
  area, and `va_copy` preserves the source's bytes): `Mem.PtrAdd` has no step from an address. -/
  | vaArgReg {ap ty p fp m b off m₁ gp ovf reg w c bo oo q bq oq m₂ v u t sf blk} :
      vaWords X.L.target (vaTy (X.L.enums X.act.unit) ty.ty) = some w → chunkOf X.L.target (X.L.enums X.act.unit) ty.ty = some c →
      VaListGet m p b off m₁ gp ovf reg → gp + 8 * w ≤ vaGpEnd →
      m₁.PtrAdd (m₁.norm reg) gp q → (m₁.commitAdd reg gp).Load c 8 q bq oq m₂ v →
      ((VaCursor m₁ ovf bo oo ∧ m₂.vaSlots bq oq = some (u, t, gp, sf, bo, oo) ∧ VaArgOK X.L u t X.act.unit ty.ty v) ∨
        VaEnvArea m₁ bq) →
      m₂.blocks b = some blk → blk.WritableBytes off 4 → X.L.target.vaList = .sysvX86_64 →
      (∀ u' t' gp' fp' bo' oo', m₂.vaSlots bq oq = some (u', t', gp', fp', bo', oo') →
        VaShape X.act m ty.ty t') →
      Red X (.op (.vaArg ap) ty [.val (.ptr p) fp]) m (.val v fp)
        (m₂.setAt b off ((bytesOfInt 4 (gp + 8 * w)).map .int))
  /-- `va_arg(ap, T)` from the overflow area, once the registers are used
  up for `T` (`gp_offset` above `48 - 8 w`): the value is read at
  `overflow_arg_area`, rounded up to 16 for a 16-byte `T` (its
  alignment), and `overflow_arg_area` goes past it by `8 w` (psABI
  §3.5.7): in its block or one past its end, a pointer into it, and
  past that the address alone (`VaOvfNext`). The rounding is of the address (`vaOvfOff`): of the block's
  address when it has one, as one the environment allocated does, and
  otherwise of the offset, which is the address's in a block aligned to
  16, as the units' overflow areas are; a pointer into a block with
  neither has no step for a 16-byte `T`. An ambiguous `overflow_arg_area` is read at its second block
  (`VaCursor`), and the read commits it there, as an access does
  (`Mem.commit`). The slot and type checks are `vaArgReg`'s. -/
  | vaArgOvf {ap ty p fp m b off m₁ gp ovf reg w c bo oo blo o' bq oq m₂ v u t sf blk m₃ np} :
      vaWords X.L.target (vaTy (X.L.enums X.act.unit) ty.ty) = some w → chunkOf X.L.target (X.L.enums X.act.unit) ty.ty = some c →
      VaListGet m p b off m₁ gp ovf reg → vaGpEnd < gp + 8 * w →
      VaCursor m₁ ovf bo oo →
      m₁.blocks bo = some blo → (w = 2 → 16 ∣ blo.align ∨ blo.addr.isSome) →
      o' = vaOvfOff blo w oo →
      (m₁.commit ovf true).Load c 8 (.blk bo o' .whole) bq oq m₂ v →
      ((m₂.vaSlots bq oq = some (u, t, gp, sf, bo, oo) ∧ VaArgOK X.L u t X.act.unit ty.ty v) ∨ VaEnvArea m₁ bq) →
      m₂.blocks b = some blk → blk.WritableBytes (off + 8) 8 → X.L.target.vaList = .sysvX86_64 →
      (∀ u' t' gp' fp' bo' oo', m₂.vaSlots bq oq = some (u', t', gp', fp', bo', oo') →
        VaShape X.act m ty.ty t') →
      VaOvfNext m₂ bo (o' + 8 * w) m₃ np →
      Red X (.op (.vaArg ap) ty [.val (.ptr p) fp]) m (.val v fp) (m₃.setAt b (off + 8) (ptrFrags np))
  /-- `va_arg(ap, T)` for `T` of the SSE class (`double` or `float`;
  `vaClass`), from the register save area, as the psABI's algorithm
  reads it (§3.5.7): with `fp_offset`, read as an `unsigned int` at
  offset 4 of the structure, at most `176 - 16`, the value is read at
  `reg_save_area + fp_offset`, and `fp_offset` goes up by 16. (For `double`, GCC tests
  `fp_offset > 175` instead, which agrees on every offset the layout
  produces; GCC traps on `va_arg(ap, float)`, which can only step here
  from an environment's area, `VaEnvArea`: a model extension, as a
  variadic `float` arrives promoted, C17 6.5.2.2p7.) The list is read by `VaListGetFp`, which decodes
  `fp_offset` and the two pointers but not `gp_offset`, which the read
  does not use. The checks
  are `vaArgReg`'s, with the slot's cursor matched on `fp_offset` and
  `overflow_arg_area`: the other bank's register offset is ignored, so
  a `va_arg` of one class does not ask that the register arguments of
  the other class before it were read (C17 7.16.1.1p2 makes reading out
  of order undefined: a refinement, as GCC's expansion reads them so;
  docs/C-SEMANTICS.md, *Variadic functions*), but the shared
  `overflow_arg_area` must still be where the slot's record has it. An
  argument of the other class in a recorded slot fails the type check
  (`VaArgOK`); an environment-owned area is read as bytes (`VaEnvArea`,
  by the block's owner: writes into an area the units own leave its
  records in force), at any type of the class. -/
  | vaArgSse {ap ty p fp m b off m₁ fo ovf reg c q bq oq m₂ v u t sg bo oo blk} :
      vaClass X.L.target ty.ty = some .sse → chunkOf X.L.target (X.L.enums X.act.unit) ty.ty = some c →
      VaListGetFp m p b off m₁ fo ovf reg → fo + 16 ≤ vaFpEnd →
      m₁.PtrAdd (m₁.norm reg) fo q → (m₁.commitAdd reg fo).Load c 8 q bq oq m₂ v →
      ((VaCursor m₁ ovf bo oo ∧ m₂.vaSlots bq oq = some (u, t, sg, fo, bo, oo) ∧
          VaArgOK X.L u t X.act.unit ty.ty v) ∨ VaEnvArea m₁ bq) →
      m₂.blocks b = some blk → blk.WritableBytes (off + 4) 4 → X.L.target.vaList = .sysvX86_64 →
      Red X (.op (.vaArg ap) ty [.val (.ptr p) fp]) m (.val v fp)
        (m₂.setAt b (off + 4) ((bytesOfInt 4 (fo + 16)).map .int))
  /-- `va_arg(ap, T)` for `T` of the SSE class from the overflow area,
  once the vector registers are used up (`fp_offset` above `176 - 16`):
  the value is read at `overflow_arg_area`, and `overflow_arg_area` goes
  past it by 8 (psABI §3.5.7; `VaOvfNext`, as `vaArgOvf`). The checks are `vaArgSse`'s, but
  `overflow_arg_area` must name an area (`VaCursor`) even for an
  environment-owned one, as it is the address read. -/
  | vaArgSseOvf {ap ty p fp m b off m₁ fo ovf reg c bo oo bq oq m₂ v u t sg blk m₃ np} :
      vaClass X.L.target ty.ty = some .sse → chunkOf X.L.target (X.L.enums X.act.unit) ty.ty = some c →
      VaListGetFp m p b off m₁ fo ovf reg → vaFpEnd < fo + 16 →
      VaCursor m₁ ovf bo oo →
      (m₁.commit ovf true).Load c 8 (.blk bo oo .whole) bq oq m₂ v →
      ((m₂.vaSlots bq oq = some (u, t, sg, fo, bo, oo) ∧ VaArgOK X.L u t X.act.unit ty.ty v) ∨
        VaEnvArea m₁ bq) →
      m₂.blocks b = some blk → blk.WritableBytes (off + 8) 8 → X.L.target.vaList = .sysvX86_64 →
      VaOvfNext m₂ bo (oo + 8) m₃ np →
      Red X (.op (.vaArg ap) ty [.val (.ptr p) fp]) m (.val v fp) (m₃.setAt b (off + 8) (ptrFrags np))

  -- Structures and unions as values (milestone 4, the ABI step).
  /-- Lvalue conversion of a structure or union (C11 6.3.2.1p2): its
  value is the object's bytes (`Mem.LoadAgg`), indeterminate ones
  included (6.2.6.1p6). Undefined if the access is: a dead object, out of
  bounds, misaligned for the type, empty provenance. An object with a
  volatile part (`VolIn`) is left out. The footprint reads its bits
  (`aggBitsAt`, as `aggBits`), then its bytes (`aggTouchesAt`, as
  `aggTouches`), last, where `aggSrc` finds them; through an lvalue that
  is not rooted, those on bytes a union's members share are
  `TouchKind.opaque` (`aggKindAt`) and conflict with nothing. Undefined too if the designator's evaluation has a side effect on
  the object that is not settled (`WriteClash`, C17 6.5p2, as for
  `Red.load`: `s[s[0].x++]`). -/
  | loadAgg {e cst fe ty p fp m c n al b off m' bs rp} : e.ty.quals.volatile = false →
      ¬ VolIn (X.L.comps X.act.unit) e.ty → e.ty.ty = .composite c →
      objSize X.L.target (X.L.comps X.act.unit) (X.L.enums X.act.unit) e.ty.ty = some n →
      objAlign X.L.target (X.L.comps X.act.unit) (X.L.enums X.act.unit) e.ty.ty = some al → m.LoadAgg n al p b off m' bs →
      (∀ t ∈ aggBitsAt m e false b off n ++ aggTouchesAt m e false b off n, ¬ WriteClash fp t) →
      Red X (.op (.conv .lvalue e cst fe rp) ty [.loc p fp]) m
        (.val (.agg bs) (fp ++ aggBitsAt m e false b off n ++ aggTouchesAt m e false b off n)) m'
  /-- Simple assignment of a structure or union (C11 6.5.16.1p2): store
  the right operand's bytes, its padding bytes taking unspecified values
  (`PadStore`, 6.2.6.1p6; `Mem.StoreAgg`); the value is the stored
  value. Undefined as for a scalar assignment (the store, unsequenced
  side effects on any member, a bit-field's by its bits, `aggBitsAt`:
  `a[a[0].b++] = t`; opaque ones, `aggKindAt`, clash with nothing), and if the value is read from an object
  that overlaps the left one inexactly (`AggSrcOverlap`, 6.5.16.1p3).
  The footprint writes the object's bits (`aggBitsAt`, as
  `aggBitWrites`), then its bytes (`aggTouchesAt`, as `aggTouches`), last,
  opaque as for `Red.loadAgg`. -/
  | assignAgg {l r ty p bs bs' f₁ f₂ m c n al b off m'} : l.ty.quals.volatile = false →
      ¬ VolIn (X.L.comps X.act.unit) l.ty → l.ty.ty = .composite c →
      objSize X.L.target (X.L.comps X.act.unit) (X.L.enums X.act.unit) l.ty.ty = some n →
      objAlign X.L.target (X.L.comps X.act.unit) (X.L.enums X.act.unit) l.ty.ty = some al → NoConflict [f₁, f₂] →
      PadStore X.L.target (X.L.comps X.act.unit) (X.L.enums X.act.unit) l.ty.ty bs bs' →
      m.StoreAgg n al p bs' b off m' → (∀ t ∈ aggBitsAt m l false b off n ++ aggTouchesAt m l true b off n, ¬ WriteClash (f₁ ++ f₂) t) →
      ¬ AggSrcOverlap f₂ b off n →
      Red X (.op (.assign l r) ty [.loc p f₁, .val (.agg bs) f₂]) m
        (.val (.agg bs') (f₁ ++ f₂ ++ aggBitsAt m l true b off n ++ aggTouchesAt m l true b off n)) m'
  /-- A member of a structure or union value that is not an lvalue (C11
  6.5.2.3p3: `f().x`), of scalar type: its bytes in the value, read as
  the member's type (`Mem.Decode`, as `Mem.Load` reads them). A volatile
  member too: the result is volatile-qualified but no lvalue, and
  selecting it from a computed value reads no volatile object, so no
  event. -/
  | memberVal {e c i ty bs fp m mb ch al m' v} : memberOf (X.L.comps X.act.unit) c i = some mb →
      mb.bitField = none → accessOf X.L.target (X.L.enums X.act.unit) mb.type = some (ch, al) →
      mb.offset + ch.size ≤ bs.length → Mem.Decode m ch ((bs.drop mb.offset).take ch.size) m' v →
      Red X (.op (.member e c i) ty [.val (.agg bs) fp]) m (.val v fp) m'
  /-- A member of structure or union type of a structure or union value
  that is not an lvalue: its bytes in the value; the footprint records
  where they were read from (`memberFp`), unless the value is an object
  of temporary lifetime (its type has an array part, `TmpFp`, C11
  6.2.4p8), which the member is read from. A member with a volatile part
too: as for `memberVal`, selecting it from a computed value accesses no
volatile object (6.5.2.3p3), so `f().inner.x` steps when `inner` also
has a volatile member. -/
  | memberValAgg {e c i ty bs fp m mb c' n g} : memberOf (X.L.comps X.act.unit) c i = some mb →
      mb.bitField = none → mb.type.ty = .composite c' →
      objSize X.L.target (X.L.comps X.act.unit) (X.L.enums X.act.unit) mb.type.ty = some n → mb.offset + n ≤ bs.length →
      TmpFp (X.L.comps X.act.unit) (.composite c) g →
      Red X (.op (.member e c i) ty [.val (.agg bs) fp]) m
        (.val (.agg ((bs.drop mb.offset).take n)) (memberFp fp bs.length mb.offset n ++ g)) m
  /-- A cast of a structure or union to its own type (`(struct S)s`), which
  GCC accepts as an extension (GCC's manual, *Cast to a Union Type*; C11
  6.5.4p2 makes it a constraint violation in ISO C): the value, unchanged.
  The cast is no lvalue, so its value is that of an object of temporary
  lifetime when the type has an array part (`TmpFp`, 6.2.4p8), as for
  `?:` and `,` (`Red.valR`): `u.dst = (struct S)u.src` is defined when the
  two overlap inexactly. The missing value of a call that reached the `}`
  of a non-`void` function has no rule (undefined, 6.9.1p12). -/
  | castAgg {e cst fe ty bs fp m c g rp} : e.ty.ty = .composite c → ty.ty = .composite c →
      TmpFp (X.L.comps X.act.unit) (.composite c) g →
      Red X (.op (.conv .cast e cst fe rp) ty [.val (.agg bs) fp]) m (.val (.agg bs) (fp ++ g)) m
  /- Evaluation order (docs/C-SEMANTICS.md, *Deferred stores and early
  reads*). C17 orders the store of an assignment or of `++`/`--` only
  after the value computations of its operands (6.5.16p3, 6.5.2.4p2) and
  before the next sequence point (5.1.2.3p3), and the read of a compound
  assignment's left operand only after that operand's evaluation and
  any call in the right operand (6.5.16.2p3, 6.5.2.2p10). The rules
  above make the store at once, and the read once the right operand is
  a value; these rules give the other orders. They change no footprint,
  so every conflict check is as for the step they reorder. -/
  /-- A store not made yet: a step of a non-volatile store to a scalar
  object (`storeLhs`: a simple or compound assignment, GNU `i += p`,
  `++`, `--`; not a bit-field, whose designator is no `.loc`, nor a
  structure or union) may leave its store pending (`RExpr.pend`): the
  memory is the step's with the bytes it stored put back as they were,
  and the step's value and footprint are kept. The store is the last
  access in the footprint (its write: its object, offset and size). It
  is made by `pendFire`, at any point before the value is used past a
  sequence point, a call or a builtin (`pendLift`). The designator must
  commit no ambiguous pointer (`m.commit p true = m`): the commitment is
  part of the store, and one made now with the store made later would
  let an access in between see the old bytes with the choice already
  made, an order C17 does not have; such a store is made at once. -/
  | defer {n ty p f ks m v fp m₂ l t blk blk₂} : storeLhs n = some l → (∀ c, l.ty.ty ≠ .composite c) →
      Red X (.op n ty (.loc p f :: ks)) m (.val v fp) m₂ → fp.getLast? = some t → t.write = true →
      m.blocks t.blk = some blk → m₂.blocks t.blk = some blk₂ → m.commit p true = m →
      Red X (.op n ty (.loc p f :: ks)) m (.pend ⟨t.blk, t.off, Mem.getBytes blk₂ t.off t.size, rmwNode n⟩ (.val v fp))
        (m₂.update t.blk (Mem.setBytes blk₂ t.off (Mem.getBytes blk t.off t.size)))
  /-- A pending store is made: its bytes are written into its object,
  which must still be alive (a callee may have freed it meanwhile: the
  store after the callee's body, 6.5.2.2p10, is then to a dead object,
  undefined, 6.2.4p2; `RedInSlice` of `.pend`). The step is the
  caller's, so it never falls inside a callee's execution; that of a
  read-modify-write is made before any call starts (`Step.call`). -/
  | pendFire {st e m blk} : m.blocks st.blk = some blk → blk.alive →
      Red X (.pend st e) m e (m.update st.blk (Mem.setBytes blk st.off st.bytes))
  /-- A pending store of an operand of an unsequenced node (`liftThrough`)
  stays pending past the node: the node's value computation need not
  wait for its operands' side effects (C17 6.5p1). Not out of a call's
  or a builtin's operands, nor out of the first operand of a sequenced
  operator, so such a store is made before the call, or before the
  sequence point. -/
  | pendLift {n ty kids i st k m} : liftThrough n = true → kids[i]? = some (.pend st k) →
      Red X (.op n ty kids) m (.pend st (.op n ty (kids.set i k))) m
  /-- A pending store of the last operand of `&&`, `||`, `?:` or the
  comma (`liftSeqd`) stays pending past it: no sequence point follows
  that operand. -/
  | pendLiftSeqd {n ty fp st e m} : liftSeqd n = true →
      Red X (.seqd n ty fp (.pend st e)) m (.pend st (.seqd n ty fp e)) m
  /-- The read of a compound assignment `l op= r` (`compoundLhs`) made
  early, while `r` is still being evaluated: the bytes of the object `l`
  designates are read (`Mem.LoadV`, as the compound's read would, so a
  read with no step is left to the compound) and held, as a third
  operand. `r` must have no builtin left to evaluate, nor a call ready
  (`RExpr.earlyOk`, `CallReadyIn`): the read is part of the compound's
  operation, which is sequenced after any call in `r` that is made
  (6.5.16.2p3, 6.5.2.2p10). A read made before a call in `r` is given up
  when the call is ready (`compoundDrop`), so `x += f(x = 4)` reads 4;
  nor may a call start elsewhere while the read is held
  (`RExpr.rmwOpen`, `Step.call`). The bytes are decoded when the
  compound steps (`compoundHeld`). The read must leave the memory as it
  is (`m₁ = m`: it exposes no object, records no dead block's address,
  `Mem.RevealDead`, commits no ambiguous pointer and picks no byte,
  `Mem.LoadChar.pick`, `Mem.LoadV.wide`; the premise is on the current memory, so a read
  that changes it now may be held later, once it no longer does); a
  read that would change it is made when the compound steps, so no
  order joins an early read's value to a late read's effects (and a
  read of an indeterminate (`.undef`) byte is not held as indeterminate while
  the right operand picks it: `a[0] += a[0]`, of a character array, reads one byte). Bytes read as a pointer are held only
  when they are a pointer copied whole (`heldBytes`): the conversion of
  an integer's bytes to a pointer depends on when it is made. -/
  | compoundRead {n ty p f₁ r m l c al b off m₁ x blk bs} : compoundLhs n = some l →
      l.ty.quals.volatile = false → accessOf X.L.target (X.L.enums X.act.unit) l.ty = some (c, al) →
      r.done = none → r.earlyOk true = true → ¬ CallReadyIn r → m.LoadV c al p b off m₁ x → m₁ = m →
      m.blocks b = some blk →
      heldBytes c (Mem.getBytes blk off c.size) = some bs →
      Red X (.op n ty [.loc p f₁, r]) m (.op n ty [.loc p f₁, r, .val (.agg bs) []]) m
  /-- A compound assignment with its read held (`compoundRead`): its step,
  as if the object held the bytes read. The step stores to those same
  bytes, so the result is that of the compound with the earlier read.
  The step must make its store (a value: its store may still be
  deferred, by `defer` of this step, which puts back the bytes the
  object holds now). -/
  | compoundHeld {n ty p f₁ y f₂ bs m l c al b off blk v fp m'} : compoundLhs n = some l →
      accessOf X.L.target (X.L.enums X.act.unit) l.ty = some (c, al) → m.Resolve (m.norm p) c.size al b off → m.blocks b = some blk →
      Red X (.op n ty [.loc p f₁, .val y f₂]) (m.update b (Mem.setBytes blk off bs)) (.val v fp) m' →
      Red X (.op n ty [.loc p f₁, .val y f₂, .val (.agg bs) []]) m (.val v fp) m'
  /-- A held read is given up (it had no effect) when the right operand
  has a call ready (`CallReadyIn`): the read comes after the call, and
  is made again then, or when the compound steps. Only then:
  `compoundRead` needs no call ready, so the two do not alternate. -/
  | compoundDrop {n ty k₀ r bs m l} : compoundLhs n = some l → CallReadyIn r →
      Red X (.op n ty [k₀, r, .val (.agg bs) []]) m (.op n ty [k₀, r]) m

  -- Variable length arrays and `alloca` (docs/C-SEMANTICS.md, *Variable
  -- length arrays and `alloca`*).
  /-- Start evaluating a node of a variable length array (`vmKids`): its
  operands, all evaluated before it, become runtime expressions. -/
  | vmUnfold {n ty cat loc es m} : vmKids n = some es →
      Red X (.src (.mk n ty cat loc)) m (.op n ty (es.map .src)) m
  /-- The element size of pointer arithmetic on a pointer to a variable
  length array (`vmStride`), evaluated after both operands, which may
  save the bounds it reads. -/
  | vmStride {n ty sz v₁ f₁ v₂ f₂ m} : vmStride n = some sz →
      Red X (.op n ty [.val v₁ f₁, .val v₂ f₂]) m (.op n ty [.val v₁ f₁, .val v₂ f₂, .src sz]) m
  /-- The element size of `+=`, `-=`, `++` or `--` on a pointer to a
  variable length array (`vmStride`), evaluated after the operands, as
  for `vmPtrAdd`: the left operand may save a bound it reads
  (`*(int (**)[n])q += 1`). -/
  | vmCompoundStride {l i e sub ty k₁ k₂ m} : k₁.done.isSome → k₂.done.isSome →
      Red X (.op (.vmPtrCompoundAssign l i e sub) ty [k₁, k₂]) m (.op (.vmPtrCompoundAssign l i e sub) ty [k₁, k₂, .src e]) m
  /-- As `vmCompoundStride`, for `++` and `--`. -/
  | vmIncDecStride {pre inc l e ty k m} : k.done.isSome →
      Red X (.op (.vmPtrIncDec pre inc l e) ty [k]) m (.op (.vmPtrIncDec pre inc l e) ty [k, .src e]) m
  /-- As `vmCompoundStride`, with the read of `l` held (`compoundRead`):
  the element size comes after it, as the fourth operand. -/
  | vmCompoundStrideHeld {l i e sub ty p f₁ y f₂ bs m} :
      Red X (.op (.vmPtrCompoundAssign l i e sub) ty [.loc p f₁, .val y f₂, .val (.agg bs) []]) m
        (.op (.vmPtrCompoundAssign l i e sub) ty [.loc p f₁, .val y f₂, .val (.agg bs) [], .src e]) m
  /-- As `compoundDrop`, with the element size started: the held read is
  given up when the size has a call ready, and is made again when the
  update steps (`vmPtrCompound`). -/
  | vmCompoundDrop {l i e sub ty k₀ k₁ bs s m} : CallReadyIn s →
      Red X (.op (.vmPtrCompoundAssign l i e sub) ty [k₀, k₁, .val (.agg bs) [], s]) m
        (.op (.vmPtrCompoundAssign l i e sub) ty [k₀, k₁, s]) m
  /-- `+=` on a pointer to a variable length array with its read held
  (`compoundRead`) and its element size computed: its step
  (`vmPtrCompound`) as if the object held the bytes read, as
  `compoundHeld` has it for `ptrCompound`. -/
  | vmCompoundHeld {l i e sub ty p f₁ y f₂ bs sz f₃ m c al b off blk v fp m'} :
      accessOf X.L.target (X.L.enums X.act.unit) l.ty = some (c, al) → m.Resolve (m.norm p) c.size al b off → m.blocks b = some blk →
      Red X (.op (.vmPtrCompoundAssign l i e sub) ty [.loc p f₁, .val y f₂, .val (.int sz) f₃])
        (m.update b (Mem.setBytes blk off bs)) (.val v fp) m' →
      Red X (.op (.vmPtrCompoundAssign l i e sub) ty [.loc p f₁, .val y f₂, .val (.agg bs) [], .val (.int sz) f₃]) m
        (.val v fp) m'
  /-- The size of a variable length array in a type name inside an
  expression (`vlaBoundExpr x size rest`, C11 6.7.6.2p5; lean-c-frontend
  `docs/AST.md`, *Variably modified types*): a positive value of `size`
  is stored, converted to `size_t`, in the hidden bound object `x`, as at
  a declarator (`Step.vlaBoundV`), then `rest` is evaluated, sequenced
  after it as the second operand of a comma is (the node is an ordinary
  subexpression otherwise: `size` is unsequenced with its siblings, so
  `sizeof(int[i++]) + i` is undefined, 6.5p2). A size that is not
  positive (6.7.6.2p5), that `size_t` cannot hold (a restriction of the
  model: the bound object is a `size_t`) or that is indeterminate (the
  model asks an integer value) has no step: undefined (`NodeInSlice`). -/
  | vlaBoundL {x size rest ty n fp m b lv kb c al m'} : X.act.locals x = some b → X.act.localVar x = some lv →
      0 < n → lv.type.ty = .int kb → InRange X.L.target kb n → accessOf X.L.target (X.L.enums X.act.unit) lv.type = some (c, al) →
      m.Initialise c al (.blk b 0 .whole) (.int (convInt X.L.target kb n)) b 0 m' →
      Red X (.op (.vlaBoundExpr x size rest) ty [.val (.int n) fp]) m
        (.seqd (.vlaBoundExpr x size rest) ty fp.settle (.src rest)) m'
  /-- The value of a `vlaBoundExpr`: that of its `rest`, as for the second
  operand of a comma (`valR`). `rest` is an rvalue (lean-c-frontend
  `VlaBoundExprOK`): a compound literal of a pointer-to-VLA type is `*` of
  a `vlaBoundExpr` whose `rest` is the literal's address
  (`frontend_vla_lit_shape`). -/
  | vlaBoundR {x size rest ty fp v fp' m g} : TmpFp (X.L.comps X.act.unit) ty.ty g →
      Red X (.seqd (.vlaBoundExpr x size rest) ty fp (.val v fp')) m (.val v (fp ++ fp' ++ g)) m
  /-- Start evaluating a call of `__builtin_alloca` (`IsAlloca`,
  lean-c-frontend#365's node): its argument, the size, is evaluated; the
  allocation is `Step.alloca`. -/
  | allocaUnfold {b args nm fe ty cat loc m} : IsAlloca b →
      Red X (.src (.mk (.builtin b args nm fe) ty cat loc)) m
        (.op (.builtin b args nm fe) ty (args.toList.map .src)) m
  /-- `sizeof` of a variable length array type (C11 6.5.3.4p2: the operand
  is evaluated and the result is not an integer constant): the value of
  the frontend's canonical size expression, which reads the saved bounds
  (lean-c-frontend `docs/AST.md`, *Variably modified types*), computed in
  `size_t`. An operand expression that is evaluated is a comma before the
  node. -/
  | vlaSizeof {t e ty v fp m} : Red X (.op (.vlaSizeof t e) ty [.val v fp]) m (.val v fp) m
  /-- Pointer plus or minus an integer, on a pointer to a variable length
  array (C11 6.5.6p8), scaled by the element size computed at run time
  (the third operand, from the saved bounds): as `ptrAdd`, defined in the
  object and one past its end, undefined beyond. A pointer one past the
  end of the whole block is not dereferenced, nor decayed where the
  decay asks a positive extent (`Mem.Resolve`, `decayExtent`: the GNU
  `int[0][n]` with no saved bound asks none); one past the end of an inner array that the block
  extends beyond (`a[0] + 2` in `int a[2][2][n]`) may decay, as the
  bounds are the whole object's (docs/C-SEMANTICS.md, *Known
  imprecisions*). The stride is the computed `size_t` value, wrapped or
  not (a model choice, docs/C-SEMANTICS.md, *Variable length arrays and
  `alloca`*). The two operands are unsequenced; the stride is evaluated
  after them (`Red.vmStride`), so its reads of the bounds do not
  conflict with their accesses. -/
  | vmPtrAdd {a i e sub ty p n sz f₁ f₂ f₃ m p'} : NoConflict [f₁, f₂] →
      m.PtrAdd (m.norm p) ((if sub then -n else n) * sz) p' →
      Red X (.op (.vmPtrAdd a i e sub) ty [.val (.ptr p) f₁, .val (.int n) f₂, .val (.int sz) f₃]) m
        (.val (.ptr p') (f₁ ++ f₂ ++ f₃)) (m.commitAdd p ((if sub then -n else n) * sz))
  /-- Pointer difference of pointers to a variable length array (C11
  6.5.6p9), with the element size computed at run time: as `ptrDiff`;
  and undefined when the two pointee types' evaluated lengths differ in
  some dimension (`SameVmSize`, 6.5.6p3, 6.7.6.2p6). The stride is
  evaluated after the operands (`Red.vmStride`). -/
  | vmPtrDiff {a b e ty p q f₁ f₂ f₃ m m' bk k sz} {o₁ o₂ : Nat} : NoConflict [f₁, f₂] →
      m.SameObj (m.norm p) (m.norm q) m' bk o₁ o₂ → 0 < sz → ((o₁ : Int) - o₂) % sz = 0 →
      ty.ty = .int k → InRange X.L.target k (((o₁ : Int) - o₂) / sz) →
      SameVmSize X m a.ty.ty b.ty.ty →
      Red X (.op (.vmPtrDiff a b e) ty [.val (.ptr p) f₁, .val (.ptr q) f₂, .val (.int sz) f₃]) m
        (.val (.int (((o₁ : Int) - o₂) / sz)) (f₁ ++ f₂ ++ f₃)) m'
  /-- `l += n`, `l -= n` on a pointer to a variable length array (C11
  6.5.16.2p3, 6.5.6p8): as `ptrCompound`, one read-modify-write of `l`,
  scaled by the element size computed at run time (the third operand,
  `Red.vmCompoundStride`), as `vmPtrAdd` scales. -/
  | vmPtrCompound {l i e sub ty p n sz f₁ f₂ f₃ m al b off m₁ q q' m₂} : l.ty.quals.volatile = false →
      accessOf X.L.target (X.L.enums X.act.unit) l.ty = some (.ptr, al) → CompoundNoConflict f₁ ⟨false, b, off, 8, false, false, MemberRepr m b off l, touchKindAt m b off .ptr l⟩ f₂ →
      m.LoadV .ptr al p b off m₁ (.ptr q) → m₁.PtrAdd (m₁.norm q) ((if sub then -n else n) * sz) q' →
      (m₁.commitAdd q ((if sub then -n else n) * sz)).Store .ptr al p (.ptr q') b off m₂ →
      ¬ WriteClash (f₁ ++ f₂ ++ f₃) ⟨true, b, off, 8, false, false, MemberRepr m b off l, touchKindAt m b off .ptr l⟩ →
      Red X (.op (.vmPtrCompoundAssign l i e sub) ty [.loc p f₁, .val (.int n) f₂, .val (.int sz) f₃]) m
        (.val (.ptr q') (f₁ ++ f₂ ++ f₃ ++ [⟨false, b, off, 8, false, false, MemberRepr m b off l, touchKindAt m b off .ptr l⟩, ⟨true, b, off, 8, false, false, MemberRepr m b off l, touchKindAt m b off .ptr l⟩])) m₂
  /-- `++`/`--` on a pointer to a variable length array (C11 6.5.2.4,
  6.5.3.1, 6.5.6p8): as `ptrIncDec`, scaled by the element size computed
  at run time (the second operand, `Red.vmIncDecStride`). -/
  | vmPtrIncDec {pre inc l e ty p sz fp f₃ m al b off m₁ q q' m₂} : l.ty.quals.volatile = false →
      accessOf X.L.target (X.L.enums X.act.unit) l.ty = some (.ptr, al) →
      m.LoadV .ptr al p b off m₁ (.ptr q) → m₁.PtrAdd (m₁.norm q) ((if inc then 1 else -1) * sz) q' →
      (m₁.commitAdd q ((if inc then 1 else -1) * sz)).Store .ptr al p (.ptr q') b off m₂ →
      ¬ WriteClash (fp ++ f₃) ⟨true, b, off, 8, false, false, MemberRepr m b off l, touchKindAt m b off .ptr l⟩ →
      Red X (.op (.vmPtrIncDec pre inc l e) ty [.loc p fp, .val (.int sz) f₃]) m
        (.val (.ptr (if pre then q' else q)) (fp ++ f₃ ++ [⟨false, b, off, 8, false, false, MemberRepr m b off l, touchKindAt m b off .ptr l⟩, ⟨true, b, off, 8, false, false, MemberRepr m b off l, touchKindAt m b off .ptr l⟩])) m₂

/-- A bit-field access with its operands evaluated, of a non-volatile
bit-field of an integer type (`Red.bfLoad`, `bfAssign`, `bfCompound`,
`bfIncDec`, `bfFCompound`, with the types `NodeInSlice` asks of their
ordinary counterparts, so `FltCompoundInSlice` for a floating
computation type, on target `T`). One with no step is undefined (`RedUB.bitField`). -/
inductive BFRedex (T : Target) (es : Array EnumInfo) : RExpr → Prop
  | load {e cst fe ty x c i bty p fp k rp} : bty.quals.volatile = false → bty.ty = .int k →
      BFRedex T es (.op (.conv .lvalue e cst fe rp) ty [.op (.bitField x c i) bty [.loc p fp]])
  | assign {l r ty x c i bty p f₁ v f₂ k} : bty.quals.volatile = false → bty.ty = .int k →
      BFRedex T es (.op (.assign l r) ty [.op (.bitField x c i) bty [.loc p f₁], .val v f₂])
  | compound {op k l r ct tc fc fe ty x c i bty p f₁ v f₂ kb} : bty.quals.volatile = false → bty.ty = .int kb →
      (arithIntOf k).isSome → (∃ kl, l.ty.ty = .int kl) → (∃ kc, ct.ty = .int kc) →
      BFRedex T es (.op (.compoundAssign op k l r ct tc fc fe) ty [.op (.bitField x c i) bty [.loc p f₁], .val v f₂])
  | incDec {pre inc l k ct fe ty x c i bty p fp kb} : bty.quals.volatile = false → bty.ty = .int kb →
      (arithIntOf k).isSome → (∃ kl, l.ty.ty = .int kl) → (∃ kc, ct.ty = .int kc) →
      BFRedex T es (.op (.incDec pre inc l k ct fe) ty [.op (.bitField x c i) bty [.loc p fp]])
  | fcompound {op k l r ct tc fc fe ty x c i bty p f₁ v f₂ kb} : bty.quals.volatile = false → bty.ty = .int kb →
      FltCompoundInSlice T es op k l.ty.ty ct.ty tc fc →
      BFRedex T es (.op (.compoundAssign op k l r ct tc fc fe) ty [.op (.bitField x c i) bty [.loc p f₁], .val v f₂])
/-- The nodes of the slice, with the types the slice covers. -/
def NodeInSlice (T : Target) (es : Array EnumInfo) : ExprNode → QualType → Prop
  | .conv .lvalue e _ _ _, _ => e.ty.quals.volatile = false ∧ (accessOf T es e.ty).isSome
  | .conv .functionDecay .., _ | .conv .arrayDecay .., _ => True
  | .conv k e _ _ _, ty => ConvInSlice T es k e.ty.ty ty.ty
  | .unary o k _, _ => (arithIntOf k).isSome ∨ (o = .neg ∧ (arithFltOf T k).isSome) ∨
      (o = .neg ∧ (cplxArithOf T k).isSome)
  | .arith o k _ b _, _ => (arithIntOf k).isSome ∨ ((fltBinOp o).isSome ∧ (arithFltOf T k).isSome) ∨
      ((fltBinOp o).isSome ∧ (cplxArithOf T k).isSome ∧ CplxOpOk T o k b.ty.ty)
  | .cmp o k _ _ _, _ => cmpIsInt k ∨ k = .pointer ∨ (cmpFltOf T k).isSome ∨
      ((o = .eq ∨ o = .ne) ∧ (cmpCplxOf T k).isSome)
  -- The complex slice: the parts of a complex operand, and
  -- `__builtin_complex` (`Red.complexPartLoc`, `complexPartVal`,
  -- `builtinComplex`).
  | .complexPart _ e, _ => IsCplx T e.ty.ty
  | .builtin .complex .., _ => True
  | .logNot _, _ | .ptrAdd .., _ | .ptrDiff .., _ | .logAnd .., _ | .logOr .., _ | .cond .., _
  | .comma .., _ | .deref .., _ | .addrOf _, _ => True
  -- The byte swap and bit counts at this slice's widths (`Red.builtin`,
  -- `bitWidthOk`; at another width the node is stuck, as `kidsOf` does not
  -- unfold it), and `__builtin_unreachable()`, which has no rule: reaching
  -- it is undefined.
  | .builtin .unreachable .., _ => True
  -- `__builtin_memcpy` (`Red.memcpy`; with no step it is undefined).
  | .builtin .memcpy .., _ => True
  -- An overflow-checking builtin storing to a non-volatile integer object
  -- (`Red.overflow`).
  | .builtin (.overflow _) args _ _, _ =>
      ∃ k pq, ovfTarget args.toList = some (k, pq) ∧ pq.quals.volatile = false ∧ (accessOf T es pq).isSome
  -- builtins2: an overflow predicate (`Red.overflowP`).
  | .builtin (.overflowP ..) .., _ => True
  -- builtins2: `__builtin_fabs` on `double` (`Red.fltBuiltin`). Not
  -- `__builtin_sqrt`, which has no step on a domain error, outside the
  -- semantics (stuck); on an indeterminate operand it is undefined
  -- (`RedUB.sqrtOperand`). Not `fabsf` or `fabsl` either, the same node
  -- at `float` or `long double` (lean-c-frontend#230), which have no rule:
  -- with a value operand they are outside the slice (stuck, not
  -- undefined; the operand is evaluated first and can be), and the intake
  -- refuses them (`slice.expr`, as `fabs` at every type).
  | .builtin .fabs .., ty => ty.ty = .float .double
  -- Varargs: `va_start`, `va_end`, `va_copy`, and `va_arg` at a type of
  -- the INTEGER or SSE class (`vaClass`, an enumerated type at its
  -- compatible type's, `vaTy`; `Red.vaStart` ... `Red.vaArgSseOvf`), on a target
  -- with System V's `va_list` (the rules' layout; AAPCS64's is not modelled).
  | .builtin .vaStart .., _ | .builtin .vaEnd .., _ | .builtin .vaCopy .., _ => T.vaList = .sysvX86_64
  | .vaArg _, ty => T.vaList = .sysvX86_64 ∧ (vaClass T (vaTy es ty.ty)).isSome ∧ (chunkOf T es ty.ty).isSome
  | .builtin b .., _ => bitWidthOk b = true
  | .member e _ _, _ => e.cat = .lvalue
  | .assign l _, _ | .ptrCompoundAssign l .., _ | .ptrIncDec _ _ l _, _ =>
      l.ty.quals.volatile = false ∧ (accessOf T es l.ty).isSome
  | .compoundAssign o k l _ ct tc fc _, _ =>
      l.ty.quals.volatile = false ∧ (accessOf T es l.ty).isSome ∧ (((arithIntOf k).isSome ∧
        (∃ kl, intKindIn es l.ty.ty = some kl) ∧ ∃ kc, ct.ty = .int kc) ∨ FltCompoundInSlice T es o k l.ty.ty ct.ty tc fc)
  | .incDec _ _ l k ct _, _ =>
      l.ty.quals.volatile = false ∧ (accessOf T es l.ty).isSome ∧ (((arithIntOf k).isSome ∧
        (∃ kl, intKindIn es l.ty.ty = some kl) ∧ ∃ kc, ct.ty = .int kc) ∨ FltIncDecInSlice T k l.ty.ty ct.ty)
  -- GNU `i += p` on a non-volatile integer object and a pointer to an
  -- object (`Red.intPtrAdd`). GNU's arithmetic on a function pointer (as
  -- if of size 1, `i += &g`) has no rule: outside the slice, stuck.
  | .intPtrAddAssign l r _ fc, _ =>
      l.ty.quals.volatile = false ∧ (accessOf T es l.ty).isSome ∧ (∃ kl, l.ty.ty = .int kl) ∧
        (fc = .pointerToInt ∨ fc = .toBool) ∧ ∃ q, r.ty.ty = .pointer q ∧ ∀ f, q.ty ≠ .function f
  -- Variable length arrays (`Red.vlaSizeof`, `Red.vmPtrAdd`,
  -- `Red.vmPtrDiff`, `Red.vlaBoundL`; with no step they are undefined).
  | .vlaSizeof .., _ | .vmPtrAdd .., _ | .vmPtrDiff .., _ | .vlaBoundExpr .., _ => True
  -- `Red.vmPtrCompound` and `Red.vmPtrIncDec`, of a non-volatile pointer
  -- object (a volatile one is `VolRMW`'s).
  | .vmPtrCompoundAssign l .., _ | .vmPtrIncDec _ _ l _, _ =>
      l.ty.quals.volatile = false ∧ (accessOf T es l.ty).isSome
  | _, _ => False

/-- A redex of the slice with every operand evaluated. If it has no `Red`
step, it is undefined behaviour (`Step.exprUB`). Calls are not
included: their rules are the state's. -/
def RedInSlice (T : Target) (es : Array EnumInfo) : RExpr → Prop
  | .op n ty kids => (∀ k ∈ kids, k.done.isSome) ∧ NodeInSlice T es n ty
  | .seqd _ _ _ k => k.done.isSome
  -- Evaluation order: a pending store with no step (`Red.pendFire`: its
  -- object is dead) is undefined.
  | .pend _ _ => True
  | _ => False

/-- An access to a non-volatile `nullptr_t` object with its operands
evaluated (`Red.loadNullptr`, `Red.assignNullptr`): one with no step (a
dead, out-of-bounds, misaligned or read-only object, conflicting
operands) is undefined (`RedUB.nullptrAccess`). `NodeInSlice` does not
cover them: `nullptr_t` has no access chunk (`accessOf`). -/
def NullptrRedex : RExpr → Prop
  | .op (.conv .lvalue e _ _ _) _ [.loc _ _] => e.ty.quals.volatile = false ∧ e.ty.ty = .nullptr
  | .op (.assign l _) _ [.loc _ _, .val _ _] => l.ty.quals.volatile = false ∧ l.ty.ty = .nullptr
  | _ => False

/-! ### Milestone 4, volatile: a non-volatile access to a volatile object -/

/-- The chunk and alignment of the access a `Red` rule makes through an
lvalue of type `t`: `accessOf`'s, and for `nullptr_t`, which has no
access chunk, those `Red.loadNullptr` and `Red.assignNullptr` use (a
pointer's). -/
def volAccessOf (T : Target) (es : Array EnumInfo) (t : QualType) : Option (Chunk × Nat) :=
  match t.ty with
  | .nullptr => some (.int T.pointer.size false, T.pointer.align)
  | _ => accessOf T es t

/-- `q` is a pointer type. -/
def isPtrTy : QualType → Bool
  | .mk (.pointer _) _ _ => true
  | _ => false

/-- An array type with the qualifiers of its elements removed, at every
level of an array of arrays: the qualification of an array type is its
elements' (C17 6.7.3p9), so this is its unqualified version. The
qualifiers inside an element type (a pointer's pointee) are kept. -/
def arrUnqual : CType → CType
  | .array (.mk e _ w) n => .array (.mk (arrUnqual e) {} w) n
  | t => t

/-- `s` and `t` are the same type (`CType.same`), qualifiers of array
elements aside (`arrUnqual`: `int [2]` and `const int [2]`, as
qualifiers aside for the pointee in `samePointee`), or array types of the
same element type one of which has unknown length (`int [2]` and `int
[]`: compatible, C17 6.7.6.2p6), as an object of the one is of the
other. -/
def sameObjTy (s t : CType) : Bool :=
  match arrUnqual s, arrUnqual t with
  | .array e .incomplete, .array f _ | .array e _, .array f .incomplete =>
    CType.same (.array e .incomplete) (.array f .incomplete)
  | s, t => CType.same s t

/-- `a` and `b` are pointers to the same type, qualifiers aside
(`sameObjTy`, compatible arrays too): a conversion from one to the other
(a cast, or one that adds qualifiers, C17 6.3.2.3p2) points to the same
object as its operand, so it keeps the designation. -/
def samePointee : QualType → QualType → Bool
  | .mk (.pointer (.mk s _ _)) _ _, .mk (.pointer (.mk t _ _)) _ _ => sameObjTy s t
  | _, _ => false

/-- Two integer kinds are a signed type and its corresponding unsigned
type (C17 6.2.5p6), in either order. -/
def signPair : IntKind → IntKind → Bool
  | .short, .ushort | .ushort, .short | .int, .uint | .uint, .int | .long, .ulong | .ulong, .long
  | .llong, .ullong | .ullong, .llong | .int128, .uint128 | .uint128, .int128 => true
  | _, _ => false

/-- `a` and `b` are pointers to a signed integer type and its
corresponding unsigned type, qualifiers aside: an access through the one
to an object of the other is allowed (C17 6.5p7), and the converted
pointer points to the same object (6.3.2.3p7), so it keeps the
designation. -/
def signPointee : QualType → QualType → Bool
  | .mk (.pointer (.mk (.int a) _ _)) _ _, .mk (.pointer (.mk (.int b) _ _)) _ _ => signPair a b
  | _, _ => false

/-- `q` is a pointer to `void` (qualified or not). -/
def ptrToVoid : QualType → Bool
  | .mk (.pointer (.mk .void _ _)) _ _ => true
  | _ => false

/-- `q` is a pointer to a character type (qualified or not): a
conversion to one points to the lowest addressed byte of the object
(C17 6.3.2.3p7). -/
def ptrToChar : QualType → Bool
  | .mk (.pointer (.mk (.int .char) _ _)) _ _ | .mk (.pointer (.mk (.int .schar) _ _)) _ _
  | .mk (.pointer (.mk (.int .uchar) _ _)) _ _ => true
  | _ => false

/-- `q` is a pointer to a structure or union: converted, it points to
its initial member (C17 6.7.2.1p15), or, for a union, to each member
(6.7.2.1p16), so still into the object. -/
def ptrToComp : QualType → Bool
  | .mk (.pointer (.mk (.composite _) _ _)) _ _ => true
  | _ => false

/-- A pending conversion to `pd`, if any, of a pointer of type `src`
keeps the object it points to (`addrObjP`): one to a pointer to the
same type, qualifiers aside, or to the corresponding signed or unsigned
type (`signPointee`), to `void *`, or to a pointer to a character
type. -/
def pendKeeps (pd : Option QualType) (src : QualType) : Bool :=
  match pd with
  | none => true
  | some T => isPtrTy src && (samePointee src T || signPointee src T || ptrToVoid T || ptrToChar T)

/-- The object a pointer operand's expression points to, when it is
`&e` or an array `e` (which decays to a pointer to its first element and
is passed for the array), through a conversion to a pointer to the
same type, qualifiers aside (`samePointee`), to `void *` (as a pointer
argument of `memcpy` is passed) or to a pointer to a character type, and
through a round trip through `void *` back to the operand's type
(`(int *)(void *)&u.i`, also through conversions between qualified
versions of `void *` in between, `(const int *)(const void *)(void *)&u.i`),
which point to the same object (C17 6.3.2.3p1, p2, p7); not through one to a pointer to another type
(`(int *)(union U *)&u.i` may point to another member of `u`,
6.7.2.1p16), nor through an integer, but for `&s` of a structure or
union `s`, through a conversion to any pointer type: `s` itself, which
the pointer still points into (its initial member, 6.7.2.1p15, or a
member of the union, p16), and whose own volatile parts `VolTouch` then
judges; for `p + k`, `&p[k]` and `&*p` (6.5.6p8, 6.5.3.2p3), the object `p`
points to, as for `p`, so the array for `a + k`, `&a[k]` and
`&(&a[j])[k]`: a copy from a pointer to an element may cover the
elements after it (6.5.6p8), and the access is judged against the
array's bytes; for `&p[k]` and `&*p`, `p[k]` or `*p` itself when `p`
points to no such object; `none` for any other expression (a pointer object's value,
`p` for `int *p`, among them). `pd` is the type of the conversion applied
to the expression when there is one, judged (`pendKeeps`) once it is
known whether it closes a round trip through `void *` or a character
pointer (`(int *)(unsigned char *)&u.i`, 6.3.2.3p7); a pending
conversion passes through `&*` and `+ k` at a `void *` or character
pointer, `(int *)((unsigned char *)&u.i + 0)`, and an access out of the
object's bytes is then judged by the bytes (`VolTouch`). A comma
expression `(a, p)` points where `p` does (its value, C17 6.5.17p2), as
a `vlaBoundExpr` points where its `rest` does.
`&*p` is where `p` is (6.5.3.2p3), and a qualification conversion keeps
a pending one (6.3.2.3p2). `&m` of a member, converted to a pointer to
the structure or union it is in, names nothing, with no composite table
to tell its offset, and so does `&s` of a structure or union converted
to a pointer to another one, which may be an enclosing or an inner
object; such an operand is judged by the bytes (stricter than C17,
docs/C-SEMANTICS.md). -/
def addrObjP (pd : Option QualType) : Ast.Expr → Option Ast.Expr
  | .mk (.addrOf e@(.mk (.deref p _) _ _ _)) ty _ _ =>
    if pd.isSome && (ptrToVoid ty || ptrToChar ty) then addrObjP pd p
    else if pendKeeps pd ty then (addrObjP none p).orElse fun _ => some e
    else addrObjP pd p
  | .mk (.addrOf e) ty _ _ =>
    if pendKeeps pd ty || (ptrToComp ty && !pd.any ptrToComp) then some e else none
  | .mk (.conv .arrayDecay e _ _ _) ty _ _ =>
    if pendKeeps pd ty || (ptrToComp ty && !pd.any ptrToComp) then some e else none
  | .mk (.ptrAdd p _ _ _) ty _ _ =>
    if pd.isSome && (ptrToVoid ty || ptrToChar ty) then addrObjP pd p
    else if pendKeeps pd ty then addrObjP none p else none
  | .mk (.conv _ e _ _ _) ty _ _ =>
    if pd.any fun T => (ptrToVoid ty || ptrToChar ty) && (samePointee e.ty T || signPointee e.ty T) then addrObjP none e
    else if pd.isSome && (ptrToVoid ty || ptrToChar ty) && (ptrToVoid e.ty || ptrToChar e.ty) then addrObjP pd e
    else if pd.isSome && samePointee e.ty ty then addrObjP pd e
    else if pendKeeps pd ty then addrObjP (some ty) e else none
  | .mk (.comma _ b) _ _ _ => addrObjP pd b
  | .mk (.vlaBoundExpr _ _ b) _ _ _ => addrObjP pd b
  | _ => none

/-- `addrObjP` with no pending conversion. -/
def addrObj (e : Ast.Expr) : Option Ast.Expr := addrObjP none e

/-- The object a redex accesses, with every operand evaluated, as the
`Red` rule of its node does (an update of a pointer to a variable
length array with its element size evaluated too, and with its read
held, `Red.vmCompoundHeld`): the designator `p`, the type of the lvalue
and the lvalue, or for an overflow-checking builtin of the object its
store writes (`ovfTarget`, through a pointer: the object the pointer
operand's expression points to, `addrObj`, so `&u.i` stores to `u.i`). The
access is volatile when that type is (`VolRedex`), and ordinary
otherwise. -/
def accessed : RExpr → Option (Ptr × QualType × Option Ast.Expr)
  | .op (.conv .lvalue e _ _ _) _ [.loc p _] => some (p, e.ty, some e)
  | .op (.assign l _) _ [.loc p _, .val _ _]
  | .op (.compoundAssign _ _ l _ _ _ _ _) _ [.loc p _, .val _ _]
  | .op (.ptrCompoundAssign l _ _ _) _ [.loc p _, .val _ _]
  | .op (.intPtrAddAssign l _ _ _) _ [.loc p _, .val _ _]
  | .op (.incDec _ _ l _ _ _) _ [.loc p _]
  | .op (.ptrIncDec _ _ l _) _ [.loc p _]
  | .op (.vmPtrCompoundAssign l _ _ _) _ [.loc p _, .val _ _, .val _ _]
  | .op (.vmPtrCompoundAssign l _ _ _) _ [.loc p _, .val _ _, .val (.agg _) [], .val _ _]
  | .op (.vmPtrIncDec _ _ l _) _ [.loc p _, .val _ _] => some (p, l.ty, some l)
  | .op (.builtin (.overflow _) args _ _) _ [.val _ _, .val _ _, .val (.ptr p) _] =>
      (ovfTarget args.toList).map fun t => (p, t.2, (args.toList[2]?).bind addrObj)
  | _ => none

/-- The bit-field a bit-field access redex accesses, with every operand
evaluated, as its `Red` rule (`bfLoad`, `bfAssign`, `bfCompound`,
`bfIncDec`, `bfFCompound`) does: the structure or union lvalue `x`, the
member `i` of entry `c`, the bit-field lvalue's type and the designator
of `x`'s object. -/
def bfAccessed : RExpr → Option (Ast.Expr × CompositeId × Nat × QualType × Ptr)
  | .op (.conv .lvalue _ _ _ _) _ [.op (.bitField x c i) bty [.loc p _]]
  | .op (.assign _ _) _ [.op (.bitField x c i) bty [.loc p _], .val _ _]
  | .op (.compoundAssign _ _ _ _ _ _ _ _) _ [.op (.bitField x c i) bty [.loc p _], .val _ _]
  | .op (.incDec _ _ _ _ _ _) _ [.op (.bitField x c i) bty [.loc p _]] => some (x, c, i, bty, p)
  | _ => none

/-- The `va_list` structures a varargs redex accesses, with every operand
evaluated, as its `Red` rule does (`vaStart`, `vaEnd`, `vaCopy`,
`vaArgReg`, `vaArgOvf`, `vaArgSse`, `vaArgSseOvf`): each pointer operand, with the operand's
expression. -/
def vaAccessed : RExpr → List (Ptr × Option Ast.Expr)
  | .op (.builtin .vaStart args _ _) _ [.val (.ptr p) _] => [(p, args.toList[0]?)]
  | .op (.builtin .vaEnd args _ _) _ [.val (.ptr p) _] => [(p, args.toList[0]?)]
  | .op (.builtin .vaCopy args _ _) _ [.val (.ptr d) _, .val (.ptr s) _] => [(d, args.toList[0]?), (s, args.toList[1]?)]
  | .op (.vaArg ap) _ [.val (.ptr p) _] => [(p, some ap)]
  | _ => []

/-- The value of an integer constant expression (C17 6.6p6) of the forms
an index takes: a constant, `sizeof` and `_Alignof` of a type, the
arithmetic operators of such, a floating constant cast to an integer
type (6.6p6; `fltToInt`, truncation, as `Conv.fltToInt`; to `_Bool`, 0
or 1 by `fltTruth`, as `Conv.toBool`),
the integer comparisons (1 or 0,
`cmpNum`), `!`, `&&`, `||` and `?:` of such, and conversions of such to
an integer type, each as the semantics evaluates it (`intArith`,
`intUnary`, `convInt`: unsigned arithmetic wraps, 6.2.5p9; an operation
that would be undefined, a signed overflow or a division by 0, has no
value). An operand `&&`, `||` or `?:` does not evaluate (6.5.13p4,
6.5.14p4, 6.5.15p4) need have none, so `0 && k` is 0, the value the
semantics computes for it (`Red.logAndL`), though for a variable `k` it
is not an integer constant expression (6.6p6): the value is what the
designation needs; `none` for any other
expression. -/
def constVal (T : Target) : Ast.Expr → Option Int
  | .mk (.intConst v) _ _ _ => some v
  | .mk (.sizeofType _ n _) _ _ _ => some n
  | .mk (.alignofType _ n _) _ _ _ => some n
  | .mk (.conv ck (.mk (.floatConst n) (.mk (.float fk) _ _) _ _) _ _ _) (.mk (.int ik) _ _) _ _ =>
    match fltFmt T fk with
    | some f =>
      if ik = .bool then (fltConst f n).bind fltTruth |>.map fun t => if t then 1 else 0
      else if 64 < T.intWidth ik && !(ck == .assign || ck == .cast) then none
      else (fltConst f n).bind (fltToInt T ik f)
    | none => none
  | .mk (.conv _ e _ _ _) (.mk (.int ik) _ _) _ _ => (constVal T e).map (convInt T ik)
  | .mk (.arith o k a b _) _ _ _ =>
    match arithIntOf k, constVal T a, constVal T b with
    | some (sg, w), some x, some y => intArith o sg w x y
    | _, _, _ => none
  | .mk (.unary o k e) _ _ _ =>
    match arithIntOf k, constVal T e with
    | some (sg, w), some x => intUnary o sg w x
    | _, _ => none
  | .mk (.cmp o k a b _) _ _ _ =>
    match cmpIsInt k, constVal T a, constVal T b with
    | true, some x, some y => some (if cmpNum o x y then 1 else 0)
    | _, _, _ => none
  | .mk (.logNot e) _ _ _ => (constVal T e).map fun x => if x = 0 then 1 else 0
  | .mk (.logAnd a b) _ _ _ =>
    match constVal T a with
    | some 0 => some 0
    | some _ => (constVal T b).map fun y => if y = 0 then 0 else 1
    | none => none
  | .mk (.logOr a b) _ _ _ =>
    match constVal T a with
    | some 0 => (constVal T b).map fun y => if y = 0 then 0 else 1
    | some _ => some 1
    | none => none
  | .mk (.cond c t e) _ _ _ =>
    match constVal T c with
    | some 0 => constVal T e
    | some _ => constVal T t
    | none => none
  | _ => none

/-- The index, as an integer, of a subscript `a[k]` (the frontend's
`*(a + k)`, or `*(a - k)`, `sub`) when `k` is an integer constant
expression (`constVal`). -/
def constOff (T : Target) (sub : Bool) (k : Ast.Expr) : Option Int :=
  (constVal T k).map fun v => if sub then -v else v

/-- A constant index that is not negative, as a natural number; `none`
for any other. -/
def natIdx : Option Int → Option Nat
  | some k => if 0 ≤ k then some k.toNat else none
  | none => none

/-- The index of a subscript `a[k]` when `k` is a constant (`constOff`)
that is not negative; `none` for any other index. -/
def constIdx (T : Target) (sub : Bool) (k : Ast.Expr) : Option Nat := natIdx (constOff T sub k)

/-- The instance of an element of an array of `el` that an access at
offset `off` falls in, from where the array's instance is (`loc`):
element `k` if `idx = some k` (a constant index, or `*a`, element 0);
otherwise the element the access's offset is in (`a[k]` with `k` a
value the lvalue does not show). `none` if that element is not in the
array's bytes. With no size for `el` (an enumerated type, which has no
members), the array's bytes, for element 0 or an index from the
offset. -/
def elemLoc (X : Ctx) (el : QualType) (idx : Option Nat)
    (loc : Nat → Option (Nat × Option Nat)) (off : Nat) : Option (Nat × Option Nat) :=
  (loc off).bind fun (lo, hi) =>
    match typeSize X.L.target (X.L.comps X.act.unit) (X.L.enums X.act.unit) el with
    | some sz =>
      let s := match idx with
        | some k => lo + k * sz
        | none => if sz = 0 then lo else lo + (off - lo) / sz * sz
      if hi.all (s + sz ≤ ·) then some (s, some (s + sz)) else none
    | none => if idx.all (· = 0) then some (lo, hi) else none

/-- A subscript of the array `arr` (of type `ty`) that `namedObj`
designates, with index `idx` (`constIdx`): its element, of the element
type. An index from the offset (`idx = none`) under another one
(`picked`) is not taken: `s[i].a[j]` with `s[1].a[0]`'s bytes may be
`s[0].a[2]`, out of `s[0].a`, so it is judged by the bytes. -/
def subscriptObj (X : Ctx) (idx : Option Nat) :
    Option (QualType × Bool × Bool × (Nat → Option (Nat × Option Nat))) →
    Option (QualType × Bool × Bool × (Nat → Option (Nat × Option Nat)))
  | some (.mk (.array el _) _ _, v, picked, loc) =>
    if picked ∧ idx = none then none
    else some (el, v || el.quals.volatile, picked || idx.isNone, elemLoc X el idx loc)
  | _ => none

/-- The index a conversion of a pointer of type `src` to `dst` carries
over (`ptrObj`): the same, to a pointer to the same type, qualifiers
aside (`samePointee`), or to the corresponding signed or unsigned type
(`signPointee`: `*(unsigned int *)&u.i` is `u.i`); 0, to a pointer to a character type, whose
index counts bytes; `none` (no designation) to any other. -/
def convAcc (src dst : QualType) (acc : Option Int) : Option (Option Int) :=
  if samePointee src dst || signPointee src dst then some acc
  else if isPtrTy src && ptrToChar dst then some (some 0)
  else if isPtrTy src && ptrToVoid dst then some acc
  else none

/-- `convAcc` for a pending conversion to `pd`, if any, of a pointer of
type `src`. -/
def pendAcc (pd : Option QualType) (src : QualType) (acc : Option Int) : Option (Option Int) :=
  match pd with
  | none => some acc
  | some dst => convAcc src dst acc

/-- The members of `d` a pointer to it may point to, converted to a
pointer to another type (`firstMemberObjs`): for a structure its initial
member, a zero-width bit-field aside (C17 6.7.2.1p15; p12: such a
bit-field is no member to point to), for a union each member (p16); not
a bit-field. -/
def fmCands (d : Composite) :=
  (if d.isUnion then d.members.toList
    else (d.members.toList.filter fun mb => mb.bitField.all (0 < ·.width)).take 1).filter fun mb =>
      mb.offset = 0 ∧ mb.bitField.isNone

/-- The entries of the composite table `fmCands d` holds. -/
def fmDeps (d : Composite) : List Nat :=
  (fmCands d).filterMap fun mb => match mb.type.ty with
    | .composite c => some c
    | _ => none

/-- How many objects `firstMemberObjs` finds in an object of type `t`,
with `tab` the count of each entry: 1 for `t` itself when `dst` points
to it, else its entry's. -/
def fmCountTy (dst : QualType) (tab : Nat → Nat) (t : QualType) : Nat :=
  if samePointee (.mk (.pointer t) {} none) dst then 1
  else match t.ty with
    | .composite c => tab c
    | _ => 0

/-- How many objects `firstMemberObjs` finds in an object of type `t`:
0, 1, or 2 for two or more, computed once for each structure or union
reached (`compMemo`), so that a union of two members of another union,
neither holding a match, costs no more than one. -/
def fmCount (X : Ctx) (dst : QualType) (t : QualType) : Nat :=
  let cs := X.L.comps X.act.unit
  fmCountTy dst (fun c => (compMemo cs fmDeps
    (fun d tab => min 2 ((fmCands d).foldl (fun n mb => n + fmCountTy dst tab mb.type) 0))
    (fun _ => 0) 0 (cs.size + 1) c .nil).1) t

/-- The objects a pointer to the object `o` may designate, converted to
the pointer type `dst` (`ptrObj`): `o` itself when `dst` points to its
type, qualifiers aside; else, for a structure, those of its initial
member, a zero-width bit-field aside (C17 6.7.2.1p15: a pointer to a
structure, suitably converted, points to its initial member; p12: such
a bit-field is no member to point to), and for a union, those of each of its
members (6.7.2.1p16: to each of them), and so on down, each with the
qualifiers of the members it is in (`namedObj`, `.member`), down only
the members that hold one (`fmCount`, `fmCands`); none past
`fuel` levels. -/
def firstMemberObjs (X : Ctx) (dst : QualType) :
    Nat → QualType × Bool × Bool × (Nat → Option (Nat × Option Nat)) →
    List (QualType × Bool × Bool × (Nat → Option (Nat × Option Nat)))
  | fuel, (t, v, picked, loc) =>
    if samePointee (.mk (.pointer t) {} none) dst then [(t, v, picked, loc)]
    else match fuel, t.ty with
      | fuel + 1, .composite c =>
        match (X.L.comps X.act.unit)[c]? with
        | some d =>
          ((fmCands d).filter fun mb => 0 < fmCount X dst mb.type).flatMap fun mb =>
            firstMemberObjs X dst fuel (mb.type, v || mb.type.quals.volatile, picked, fun off =>
              (loc off).map fun (lo, hi) =>
                (lo, match typeSize X.L.target (X.L.comps X.act.unit) (X.L.enums X.act.unit) mb.type with
                  | some k => some (lo + k)
                  | none => hi))
        | none => []
      | _, _ => []

/-- The object a pointer to the object `o` designates, converted to the
pointer type `dst`: the one of `firstMemberObjs`, when there is exactly
one (`fmCount`; the search then follows the one path holding it); none when no initial member has `dst`'s pointee type, or when
several members of a union do (`(int *)&u` for `union { struct { int x;
} s; volatile int v; } u` may point to `u.s.x` or to `u.v`; the
designation is not recovered then, and, by choice, the access is
judged by the bytes). -/
def firstMemberObj (X : Ctx) (dst : QualType) (fuel : Nat) :
    Option (QualType × Bool × Bool × (Nat → Option (Nat × Option Nat))) →
    Option (QualType × Bool × Bool × (Nat → Option (Nat × Option Nat)))
  | some o => if fmCount X dst o.1 = 1 then (firstMemberObjs X dst fuel o).head? else none
  | none => none

mutual
/-- The object a named lvalue designates: a variable, or a member of one
(`s.a.b`, not through a pointer), with its declared type (the
activation's local or parameter; the unit's declaration of a global,
which every compatible declaration agrees with on qualifiers, C17
6.7.3p10; a member's from the composite table), whether it, or an object
it is a member of, is declared `volatile`, whether a subscript's index
was taken from the access's offset (`subscriptObj`), and where it is:
for an access at offset `off` of the block, the bytes `[lo, hi)` of the
instance of the object the access falls in (`hi` unknown for an array of
unknown length: the block's end), `none` if it falls in none.
`*(p + k)` (the frontend's `p[k]`) and `*p` designate what `ptrObj`
finds for the pointer `p` with index `k` or 0, so `*&e` designates what
`e` does and `(&u)->i` is `u.i` (C17 6.5.2.3p4, 6.5.3.2p3). `none` for any
other lvalue: one through a pointer object (`*p`, `p[k]`, `p->f` for
`int *p`), a compound literal, a member of an rvalue. -/
def namedObj (X : Ctx) : Ast.Expr → Option (QualType × Bool × Bool × (Nat → Option (Nat × Option Nat)))
  | .mk (.var (.local x)) _ _ _ => (X.act.localVar x).map fun lv =>
      (lv.type, lv.type.quals.volatile, false, fun _ => some (0, typeSize X.L.target (X.L.comps X.act.unit) (X.L.enums X.act.unit) lv.type))
  | .mk (.var (.global s)) _ _ _ =>
    match X.L.units[X.act.unit]? with
    | some P => (P.globals.toList.find? (·.symbol == s)).map fun g =>
        (g.type, g.type.quals.volatile, false, fun _ => some (0, typeSize X.L.target (X.L.comps X.act.unit) (X.L.enums X.act.unit) g.type))
    | none => none
  | .mk (.member e c i) _ _ _ =>
    match namedObj X e, (X.L.comps X.act.unit)[c]? with
    | some (_, v, picked, loc), some d => (d.members[i]?).map fun mb =>
        (mb.type, v || mb.type.quals.volatile, picked, fun off => (loc off).map fun (lo, hi) =>
          (lo + mb.offset,
            match typeSize X.L.target (X.L.comps X.act.unit) (X.L.enums X.act.unit) mb.type with
            | some k => some (lo + mb.offset + k)
            | none => hi))
    | _, _ => none
  | .mk (.deref (.mk (.ptrAdd p k _ sub) _ _ _) _) _ _ _ => ptrObj X (constOff X.L.target sub k) none p
  | .mk (.deref p _) _ _ _ => ptrObj X (some 0) none p
  | _ => none

/-- The object `*(p + k)` designates, for a pointer expression `p` and
the index `k` (`acc`, `none` when it is not a constant), when `p` points
into an object `namedObj` designates: element `k` of the array `a` for
`p` the decayed `a` (6.3.2.1p3, 6.5.2.1p2), of the element type, so
`a[k]` and `*a` (`k = 0`) are elements of `a`, and `a[1].i` element 1's
`i`; through `p + j` and `&*p` (6.5.6p8, 6.5.3.2p3), the indices
added, so `(&a[j])[k]` and `(&(&a[j])[0])[k]` are `a[j + k]`; for `&e`,
element `k` of a one-element array holding `e` (6.5.6p7), so `(&e)[0]`
is `e`, and so is `*&e`. An index is a constant (`constVal`: `1 - 1` too) that is not
negative once all are added; otherwise the element is the one the
access's offset is in (`subscriptObj`, `elemLoc`). Through a conversion
to a pointer to the same type, qualifiers aside (`samePointee`:
`(int *)&u.i`, `(const int *)&u.i`, 6.5.4, 6.3.2.3p2), or a round trip
through `void *` (`(int *)(void *)&u.i`, 6.3.2.3p1), which points to
the same object; and through one to a pointer to a character type,
the object the operand points to whatever the index (`*(unsigned char
*)&u.i` and `((unsigned char *)&u.i)[1]` are bytes of `u.i`,
6.3.2.3p7): such an index counts bytes, not the object's elements, and
`VolTouch` places the access by its offset, judging one past the
object's bytes by the bytes.
For `&s` of a structure or union `s`, also as `&*&s`, through a
qualification conversion (`(struct S *)(const union U *)&u`), or an
array of them decayed (its element 0, or `k` for `a + k` with `k` a
constant; `p + 0` passes the conversion on to `p`, 6.5.6p8), through a
conversion to a pointer to another type with index 0, the initial
member of `s`, or its initial member's, and so on, that has the
pointee type (`firstMemberObj`, 6.7.2.1p15; a zero-width bit-field is
skipped, 6.7.2.1p12), or for a union the one
member that has it (p16), with the qualifiers of the members it is in;
for `&m` of a member at the start of its structure or union, the
structure or union, or the one that is a member of, and so on, whose
type the conversion points to (`parentObj`; `((union U *)&u.i)->i` is
`u.i`):
`*(int *)&u.s` for `union { struct { int x; } s; volatile int v; } u`
is `u.s.x`, and `((struct S *)&o)->x` for `struct { volatile struct S
s; } o` is `o.s.x`, in the volatile `o.s`; `*(int *)&u`, which `u.s.x`
and `u.v` both fit, none. `none` for any other pointer: a pointer object's
value, a conversion to a pointer to another type of a pointer to a
scalar (`(int *)(union U *)&u.i`, which may point to another member,
6.7.2.1p16). `pd` is the type of the
conversion applied to `p` when there is one, judged (`pendAcc`) once it
is known whether it closes a round trip through `void *` or a character
pointer; it passes through `&*` and `+ 0` at a `void *` or character
pointer, `*(int *)((unsigned char *)&u.i + 0)`. A comma expression
`(a, p)` points where `p` does (its value, C17 6.5.17p2), so
`*(0, &u.i)` is `u.i`, and a `vlaBoundExpr` where its `rest` does. -/
def ptrObj (X : Ctx) (acc : Option Int) (pd : Option QualType) :
    Ast.Expr → Option (QualType × Bool × Bool × (Nat → Option (Nat × Option Nat)))
  | .mk (.conv .arrayDecay a _ _ _) ty _ _ =>
    match pendAcc pd ty acc with
    | some acc => subscriptObj X (natIdx acc) (namedObj X a)
    | none =>
      if ptrToComp ty && acc == some 0 then
        pd.bind fun dst => firstMemberObj X dst (X.L.comps X.act.unit).size (subscriptObj X (some 0) (namedObj X a))
      else none
  | .mk (.ptrAdd p j _ sub) ty _ _ =>
    if pd.isSome && (ptrToVoid ty || ptrToChar ty) && constOff X.L.target sub j == some 0 then ptrObj X acc pd p
    else match pendAcc pd ty acc with
      | some acc => ptrObj X (acc.bind fun x => (constOff X.L.target sub j).map (x + ·)) none p
      | none =>
        if constOff X.L.target sub j == some 0 then ptrObj X acc pd p
        else if ptrToComp ty && acc == some 0 && (constOff X.L.target sub j).isSome then
          pd.bind fun dst => firstMemberObj X dst (X.L.comps X.act.unit).size (ptrObj X (constOff X.L.target sub j) none p)
        else none
  | .mk (.addrOf (.mk (.deref p _) _ _ _)) ty _ _ =>
    if pd.isSome && (ptrToVoid ty || ptrToChar ty) then ptrObj X acc pd p
    else match pendAcc pd ty acc with
      | some acc => ptrObj X acc none p
      | none => ptrObj X acc pd p
  | .mk (.addrOf e) ty _ _ =>
    match pendAcc pd ty acc with
    | some acc =>
      subscriptObj X (natIdx acc)
        ((namedObj X e).map fun (t, v, picked, loc) => (.mk (.array t (.fixed 1)) {} none, v, picked, loc))
    | none =>
      if acc == some 0 then
        pd.bind fun dst =>
          (if ptrToComp ty then firstMemberObj X dst (X.L.comps X.act.unit).size (namedObj X e) else none).orElse
            fun _ => parentObj X dst e
      else none
  | .mk (.conv _ p _ _ _) ty _ _ =>
    if pd.any fun T => (ptrToVoid ty || ptrToChar ty) && (samePointee p.ty T || signPointee p.ty T) then ptrObj X acc none p
    else if pd.isSome && (ptrToVoid ty || ptrToChar ty) && (ptrToVoid p.ty || ptrToChar p.ty) then ptrObj X acc pd p
    else if pd.isSome && samePointee p.ty ty then ptrObj X acc pd p
    else (pendAcc pd ty acc).bind fun acc => ptrObj X acc (some ty) p
  | .mk (.comma _ b) _ _ _ => ptrObj X acc pd b
  | .mk (.vlaBoundExpr _ _ b) _ _ _ => ptrObj X acc pd b
  | _ => none

/-- The object a pointer to the member `e` designates, converted to the
pointer type `dst`: the structure or union `e` is a member of, when `e`
is at its start and `dst` points to its type, qualifiers aside, or the
one that is a member of, and so on up (C17 6.7.2.1p15, p16: a pointer to
an initial member, or to a union's member, suitably converted, points to
the structure or union), so `((union U *)&u.i)->i` is `u.i`. -/
def parentObj (X : Ctx) (dst : QualType) :
    Ast.Expr → Option (QualType × Bool × Bool × (Nat → Option (Nat × Option Nat)))
  | .mk (.member p c i) _ _ _ =>
    match ((X.L.comps X.act.unit)[c]?).bind (·.members[i]?) with
    | some mb =>
      if mb.offset = 0 ∧ mb.bitField.isNone then
        if samePointee (.mk (.pointer p.ty) {} none) dst then namedObj X p else parentObj X dst p
      else none
    | none => none
  | _ => none
end

/-- A named object's type gives its layout: an array (whose elements
`volRanges` judges, also one of unknown length), or a type with a size
(`typeSize`: an enumerated type complete in the unit too); not an
incomplete structure, union or enumerated type. -/
def hasLayout (X : Ctx) : QualType → Bool
  | .mk (.array _ _) _ _ => true
  | t => (typeSize X.L.target (X.L.comps X.act.unit) (X.L.enums X.act.unit) t).isSome

/-- An access of `n` bytes at offset `off` of `blk`, of the bits `mask j`
of each byte `j` (all eight for a byte access, the field's for a
bit-field), through the lvalue `e` when there is one, touches an object
defined `volatile`. When `e` names its object (`namedObj`) and the
access lies in the bytes of the instance of that object it falls in, by
designation: that object, or one it is a member of, is declared
`volatile` and the access has a bit (`mask`: an access of no bits
touches nothing), or the access meets the bytes of one of its own volatile
subobjects (`volRanges` of its type, over the object's bytes) at a bit
the block's declared type makes volatile too (`Block.VolBits`: the
block's type is the defining unit's, and a compatible declaration in
another unit may lay out a flexible array member's bytes differently;
so a copy of `s.a`'s bytes of `struct { int a; volatile int v; } s`
from `&s` meets none); so `u.i` for `union { volatile int v; int i; } u`
touches none. Otherwise, by the bits (`Block.VolBits`: a bit volatile
at every leaf covering it, `Block.VolatileAt`): the access is through a
pointer, whose designation the memory does not keep beyond its block
and offset, or out of the named object's bytes (`s.a[1]` for `struct {
int a[1]; volatile int v; } s` reaches `v`), or the named object's
type, as this unit declares it, has no layout to judge by (`hasLayout`:
a declaration `struct S s;` with `S` incomplete here, which another
unit defines with a volatile member). Through a pointer, a byte of `v`
in `union { volatile int v; int i; } u` is no volatile bit, since `i`
covers it too: `*(int *)&u.v` is defined here, more defined than C17
(docs/C-SEMANTICS.md, *Volatile accesses*). -/
def VolTouch (X : Ctx) (e : Option Ast.Expr) (blk : Block) (off n : Nat) (mask : Nat → BitVec 8) : Prop :=
  match e.bind (namedObj X) with
  | some (t, v, _, loc) =>
    match loc off with
    | some (lo, hi) =>
      if lo ≤ off ∧ off + n ≤ hi.getD blk.size ∧ hasLayout X t = true then
        (v = true ∧ ∃ j k, off ≤ j ∧ j < off + n ∧ (mask j).getLsbD k = true) ∨
        ∃ r ∈ volRanges X.L.target (X.L.comps X.act.unit) (X.L.enums X.act.unit) (hi.getD blk.size - lo) t,
          blk.VolBits (max (r.1 + lo) off) (min (r.2 + lo) (off + n) - max (r.1 + lo) off) mask
      else blk.VolBits off n mask
    | none => blk.VolBits off n mask
  | none => blk.VolBits off n mask

/-- An aggregate access of `n` bytes at offset `off` of `blk`, whose
designation is lost, refers to an object defined `volatile`. Its
candidate referents are the block's declared subobjects (`Sub`, with
their inherited qualifiers) at `off` that are structures or unions of
`n` bytes; only if there is none, the declared subobjects and object
containing the access. It is undefined only when some candidate exists
and every one is volatile. Where every structure or union of the
access's size at `off` is volatile, the access's bytes are exactly
those of a volatile object `V`, through a non-volatile lvalue of a
structure or union type `T` of `n` bytes, never a character type (the
one caller, `RedUB.volAgg`, asks `t.quals.volatile = false`, `t.ty =
.composite c` and `objSize … t.ty = some n`): if `T` is
compatible with `V`'s unqualified type, or is an aggregate or union
that includes it (C17 6.5p7 allows the access), a volatile object is
referred to through a non-volatile lvalue (6.7.3p6); otherwise the
access violates 6.5p7. Either way C17 leaves it undefined, whatever
`V`'s type, so `*(struct I *)&s.m` for `struct S { volatile struct I m;
} s` is undefined. In the fallback, the containing objects are the
referent's candidates, and asking every one to be volatile makes a
non-volatile reading win. An array whose elements are volatile (`arrayQuals`:
C17 6.7.3p10 (N1570's p9) qualifies the elements, not the array) counts as a volatile
candidate there, since each of its bytes is a volatile element's, so
`*(struct S *)v` for `volatile int v[2]` and `struct S { int x, y; }`,
read or assigned, refers to volatile objects, through a non-volatile
lvalue or against 6.5p7. So no access C17 defines is undefined here; a
non-volatile structure or union of the same size at `off`, of any type,
makes the access defined, and so does a pun into a non-volatile structure or union
with volatile members, more defined than C17 (docs/C-SEMANTICS.md,
*Volatile accesses*). Never for a block without a declared type. -/
def Block.VolAggAt (blk : Block) (off n : Nat) : Prop :=
  match blk.ty with
  | .declared O =>
    ((∃ p q t' c, Sub .empty O blk.size p off t' q ∧ t'.ty = .composite c ∧ O.size t'.ty = some n) ∧
      ∀ p q t' c, Sub .empty O blk.size p off t' q → t'.ty = .composite c → O.size t'.ty = some n →
        q.volatile = true) ∨
    ((¬ ∃ p q t' c, Sub .empty O blk.size p off t' q ∧ t'.ty = .composite c ∧ O.size t'.ty = some n) ∧
      (∃ p o q t' s, Sub .empty O blk.size p o t' q ∧ O.size t'.ty = some s ∧ o ≤ off ∧ off + n ≤ o + s) ∧
      ∀ p o q t' s, Sub .empty O blk.size p o t' q → O.size t'.ty = some s → o ≤ off → off + n ≤ o + s →
        q.volatile = true ∨ (arrayQuals t').volatile = true)
  | .untyped | .unknown => False

/-- A whole read or assignment of a structure or union, of `n` bytes at
offset `off` of `blk`, through the lvalue `e` of a type without a
volatile part (`VolIn`), touches an object defined `volatile`: by
designation when `e` names its object (`namedObj`) and the access lies
in its bytes, when the named object, or one it is a member of, is
declared `volatile`, or is an array whose elements are (`arrayQuals`, as
in `Block.VolAggAt`: each of its bytes is a volatile element's, C17
6.7.3p7), so `a = p` through an lvalue `a` of a structure type naming
`volatile int a[2]` touches it (a flexible array member's bytes, which the copy
ignores, C17 6.7.2.1p18, do not count, so `v = u` for `union { struct {
char a, b; volatile unsigned char t[]; } s; unsigned i; } u` touches
nothing); otherwise by its candidate referents (`Block.VolAggAt`). -/
def VolTouchAgg (X : Ctx) (e : Option Ast.Expr) (blk : Block) (off n : Nat) : Prop :=
  match e.bind (namedObj X) with
  | some (t, v, _, loc) =>
    match loc off with
    | some (lo, hi) =>
      if lo ≤ off ∧ off + n ≤ hi.getD blk.size ∧ hasLayout X t = true then
        v = true ∨ (arrayQuals t).volatile = true
      else blk.VolAggAt off n
    | none => blk.VolAggAt off n
  | none => blk.VolAggAt off n

/-- A bit-field access, of the field `bf` of member `i` of entry `c`, at
offset `o` of `blk` (its bits `bfMask` of the bytes that hold them),
through the lvalue `x.f`, touches an object defined `volatile`. When
`x` names a structure or union of entry `c` (`namedObj`) whose bytes
hold the access, by designation: the access is of the field, which is
defined `volatile` when `x`'s object, or one it is a member of, is, or
the member is declared `volatile`, and the field has a bit (`bfMask`);
so `s.f` touches nothing in `struct
{ unsigned f : 3; volatile unsigned v : 3; } s`, though `f` and `v`
share a byte. Otherwise, as `VolTouch` judges `x`, by the field's bits
(`bfMask`): `p->f` through a pointer to such a structure touches no
volatile bit, as C17 has it. -/
def BFTouch (X : Ctx) (x : Ast.Expr) (c : CompositeId) (i : Nat) (blk : Block) (bf : BitFieldLayout) (o : Nat) :
    Prop :=
  match namedObj X x, memberOf (X.L.comps X.act.unit) c i with
  | some (.mk (.composite c') _ _, v, _, loc), some mb =>
    match loc (o + bfCoverOff bf) with
    | some (lo, hi) =>
      if c' = c ∧ lo ≤ o + bfCoverOff bf ∧ o + bfCoverOff bf + bfCoverLen bf ≤ hi.getD blk.size then
        (v = true ∨ mb.type.quals.volatile = true) ∧
          ∃ j k, o + bfCoverOff bf ≤ j ∧ j < o + bfCoverOff bf + bfCoverLen bf ∧ (bfMask bf o j).getLsbD k = true
      else VolTouch X (some x) blk (o + bfCoverOff bf) (bfCoverLen bf) (bfMask bf o)
    | none => VolTouch X (some x) blk (o + bfCoverOff bf) (bfCoverLen bf) (bfMask bf o)
  | _, _ => VolTouch X (some x) blk (o + bfCoverOff bf) (bfCoverLen bf) (bfMask bf o)

/-- The read `volEntry` makes of a volatile parameter's bound value
(`paramRead`, `Step.lean`): parameter `p` of the activation, read by
name through its type with `volatile` removed, its lvalue conversion
carrying the entry-only marker (`fromCast`). It is the semantics' own
read, not the program's: the frontend never marks an lvalue conversion
(`CastFlagOK`: only a kind a cast performs), and `Typed.func` refuses a
body with the marker. -/
def EntryRead (X : Ctx) : RExpr → Prop
  | .op (.conv .lvalue (.mk (.var (.local x)) t _ _) true _ _) _ [.loc _ _] =>
      ∃ p ∈ X.act.body.params.toList, p.var.name = x ∧ p.var.type.quals.volatile = true ∧
        t = .mk p.var.type.ty { p.var.type.quals with volatile := false } p.var.type.written
  | _ => False

/-- The lvalue whose object a redex reads at its own step, by a scalar
read that `Mem.LoadV` makes: a lvalue conversion (`Red.load`,
`VolStep.load`), a compound assignment (`Red.compound`, `Red.fcompound`,
`VolRMW.compound`), an integer `++`/`--` (`Red.incDec`,
`VolRMW.incDec`), `l += p` on an integer `l` (`Red.intPtrAdd`), or,
since #839, a pointer's `q += n`, `q -= n`, `++`/`--` (`Red.ptrCompound`,
`Red.ptrIncDec`, `Red.vmPtrCompound`, `Red.vmPtrIncDec`, and their
`VolRMW` forms). A
compound with its read held (`Red.compoundHeld`) reads the bytes it
holds, not the object's, and is not one. -/
def readTarget : RExpr → Option (QualType × Ptr)
  | .op (.conv .lvalue e _ _ _) _ [.loc p _] => some (e.ty, p)
  | .op (.compoundAssign _ _ l _ _ _ _ _) _ [.loc p _, .val _ _] => some (l.ty, p)
  | .op (.incDec _ _ l _ _ _) _ [.loc p _] => some (l.ty, p)
  | .op (.intPtrAddAssign l _ _ _) _ [.loc p _, .val _ _] => some (l.ty, p)
  | .op (.ptrCompoundAssign l _ _ _) _ [.loc p _, .val _ _] => some (l.ty, p)
  | .op (.ptrIncDec _ _ l _) _ [.loc p _] => some (l.ty, p)
  | .op (.vmPtrCompoundAssign l _ _ _) _ [.loc p _, .val _ _, .val _ _] => some (l.ty, p)
  | .op (.vmPtrIncDec _ _ l _) _ [.loc p _, .val _ _] => some (l.ty, p)
  | _ => none

/-- The `n` bytes at offset `off` of block `b` are where the redex `r`'s
own read would take place in memory `m`, at a chunk whose read picks
(`readTarget`, `Chunk.picks`: a character's, or a wide one,
`Mem.LoadV`): the bytes whose pick (`Mem.PickAt`) the redex's undefined
behaviour is judged over (`RedUB.picked`). The read's location
resolving does not mean the redex steps (its other checks, such as
`WriteClash`, still apply). -/
def RedReadsPick (T : Target) (es : Array EnumInfo) (m : Mem) (r : RExpr) (b off n : Nat) : Prop :=
  ∃ t p c al, readTarget r = some (t, p) ∧ accessOf T es t = some (c, al) ∧ c.picks = true ∧ c.size = n ∧
    m.Resolve (m.norm p) n al b off

/-- `m₁` is `m` with the implementation's choices fixed that a redex's
undefined behaviour is judged over: more addresses revealed
(`Mem.RevealMore`), and then, perhaps, the bytes the redex `r` reads
there picked (`RedReadsPick`, `Mem.PickAt`). Used where a volatile access is
undefined (`Step.volUB`, `Step.volRMWUB`), as `RedUB.placed` and
`RedUB.picked` have it for the ordinary access. -/
inductive RevealPick (T : Target) (es : Array EnumInfo) (r : RExpr) (m : Mem) : Mem → Prop
  | reveal {m₁} : Mem.RevealMore m m₁ → RevealPick T es r m m₁
  | pick {m₀ b off xs m₁} : Mem.RevealMore m m₀ → RedReadsPick T es m₀ r b off xs.length → Mem.PickAt m₀ b off xs m₁ →
      RevealPick T es r m m₁

/-- The argument slot `va_arg(ap, T)` reads (`Red.vaArgReg`,
`vaArgOvf`, `vaArgSse`, `vaArgSseOvf`, up to and including their
`Mem.Load` of the argument, without their slot, type and shape checks or
their store of the moved cursor): the structure at `p` read, the
register save area or the overflow area selected by the offset, and the
argument loaded at chunk `c` from offset `oq` of block `bq`, in memory
`m₂`. -/
inductive VaArgLoad (X : Ctx) (m : Mem) (p : Ptr) (ty : QualType) : Chunk → BlockId → Nat → Mem → Prop
  | reg {w c b off m₁ gp ovf reg q bq oq m₂ v} :
      vaWords X.L.target (vaTy (X.L.enums X.act.unit) ty.ty) = some w → chunkOf X.L.target (X.L.enums X.act.unit) ty.ty = some c →
      VaListGet m p b off m₁ gp ovf reg → gp + 8 * w ≤ vaGpEnd →
      m₁.PtrAdd (m₁.norm reg) gp q → (m₁.commitAdd reg gp).Load c 8 q bq oq m₂ v →
      VaArgLoad X m p ty c bq oq m₂
  | ovf {w c b off m₁ gp ovf reg bo oo blo o' bq oq m₂ v} :
      vaWords X.L.target (vaTy (X.L.enums X.act.unit) ty.ty) = some w → chunkOf X.L.target (X.L.enums X.act.unit) ty.ty = some c →
      VaListGet m p b off m₁ gp ovf reg → vaGpEnd < gp + 8 * w →
      VaCursor m₁ ovf bo oo → m₁.blocks bo = some blo → (w = 2 → 16 ∣ blo.align ∨ blo.addr.isSome) →
      o' = vaOvfOff blo w oo → (m₁.commit ovf true).Load c 8 (.blk bo o' .whole) bq oq m₂ v →
      VaArgLoad X m p ty c bq oq m₂
  | sse {c b off m₁ fo ovf reg q bq oq m₂ v} :
      vaClass X.L.target ty.ty = some .sse → chunkOf X.L.target (X.L.enums X.act.unit) ty.ty = some c →
      VaListGetFp m p b off m₁ fo ovf reg → fo + 16 ≤ vaFpEnd →
      m₁.PtrAdd (m₁.norm reg) fo q → (m₁.commitAdd reg fo).Load c 8 q bq oq m₂ v →
      VaArgLoad X m p ty c bq oq m₂
  | sseOvf {c b off m₁ fo ovf reg bo oo bq oq m₂ v} :
      vaClass X.L.target ty.ty = some .sse → chunkOf X.L.target (X.L.enums X.act.unit) ty.ty = some c →
      VaListGetFp m p b off m₁ fo ovf reg → vaFpEnd < fo + 16 →
      VaCursor m₁ ovf bo oo → (m₁.commit ovf true).Load c 8 (.blk bo oo .whole) bq oq m₂ v →
      VaArgLoad X m p ty c bq oq m₂

/-- The reads of `va_arg(ap, T)` (`VaArgLoad`'s) and the checks `Ck` the
matching rule (`Red.vaArgReg`, `vaArgOvf`, `vaArgSse`, `vaArgSseOvf`)
then asks of the values read: the slot's record (`Mem.vaSlots` at the
cursor `VaCursor`) and the type check (`VaArgOK`), or an environment's
area (`VaEnvArea`), and for an INTEGER `T` the shape check (`VaShape`).
For the register rules the slot's record is matched by any decoding of
`overflow_arg_area` that the same reading of the structure admits
(`ovf'`): a list the environment wrote as integer bytes may decode
ambiguously (`Mem.IntToPtr`'s `.two`), and the step needs only one
decoding to match (`Red.vaArgReg` picks it), so the checks fail only when
every decoding of it fails, with the reading's decoding of
`reg_save_area` fixed. -/
inductive VaArgRead (X : Ctx) (m : Mem) (p : Ptr) (ty : QualType) : Prop → Prop
  | reg {w c b off m₁ gp ovf reg q bq oq m₂ v} :
      vaWords X.L.target (vaTy (X.L.enums X.act.unit) ty.ty) = some w → chunkOf X.L.target (X.L.enums X.act.unit) ty.ty = some c →
      VaListGet m p b off m₁ gp ovf reg → gp + 8 * w ≤ vaGpEnd →
      m₁.PtrAdd (m₁.norm reg) gp q → (m₁.commitAdd reg gp).Load c 8 q bq oq m₂ v →
      VaArgRead X m p ty
        ((∃ ovf' bo oo u t sf, (VaListGet m p b off m₁ gp ovf' reg ∧ VaCursor m₁ ovf' bo oo ∧
            m₂.vaSlots bq oq = some (u, t, gp, sf, bo, oo) ∧ VaArgOK X.L u t X.act.unit ty.ty v) ∨ VaEnvArea m₁ bq) ∧
          (∀ u' t' gp' fp' bo' oo', m₂.vaSlots bq oq = some (u', t', gp', fp', bo', oo') → VaShape X.act m ty.ty t'))
  | ovf {w c b off m₁ gp ovf reg bo oo blo o' bq oq m₂ v} :
      vaWords X.L.target (vaTy (X.L.enums X.act.unit) ty.ty) = some w → chunkOf X.L.target (X.L.enums X.act.unit) ty.ty = some c →
      VaListGet m p b off m₁ gp ovf reg → vaGpEnd < gp + 8 * w →
      VaCursor m₁ ovf bo oo → m₁.blocks bo = some blo → (w = 2 → 16 ∣ blo.align ∨ blo.addr.isSome) →
      o' = vaOvfOff blo w oo → (m₁.commit ovf true).Load c 8 (.blk bo o' .whole) bq oq m₂ v →
      VaArgRead X m p ty
        (((∃ u t sf, m₂.vaSlots bq oq = some (u, t, gp, sf, bo, oo) ∧ VaArgOK X.L u t X.act.unit ty.ty v) ∨
            VaEnvArea m₁ bq) ∧
          (∀ u' t' gp' fp' bo' oo', m₂.vaSlots bq oq = some (u', t', gp', fp', bo', oo') → VaShape X.act m ty.ty t'))
  | sse {c b off m₁ fo ovf reg q bq oq m₂ v} :
      vaClass X.L.target ty.ty = some .sse → chunkOf X.L.target (X.L.enums X.act.unit) ty.ty = some c →
      VaListGetFp m p b off m₁ fo ovf reg → fo + 16 ≤ vaFpEnd →
      m₁.PtrAdd (m₁.norm reg) fo q → (m₁.commitAdd reg fo).Load c 8 q bq oq m₂ v →
      VaArgRead X m p ty
        (∃ ovf' bo oo u t sg, (VaListGetFp m p b off m₁ fo ovf' reg ∧ VaCursor m₁ ovf' bo oo ∧
            m₂.vaSlots bq oq = some (u, t, sg, fo, bo, oo) ∧ VaArgOK X.L u t X.act.unit ty.ty v) ∨ VaEnvArea m₁ bq)
  | sseOvf {c b off m₁ fo ovf reg bo oo bq oq m₂ v} :
      vaClass X.L.target ty.ty = some .sse → chunkOf X.L.target (X.L.enums X.act.unit) ty.ty = some c →
      VaListGetFp m p b off m₁ fo ovf reg → vaFpEnd < fo + 16 →
      VaCursor m₁ ovf bo oo → (m₁.commit ovf true).Load c 8 (.blk bo oo .whole) bq oq m₂ v →
      VaArgRead X m p ty
        ((∃ u t sg, m₂.vaSlots bq oq = some (u, t, sg, fo, bo, oo) ∧ VaArgOK X.L u t X.act.unit ty.ty v) ∨
          VaEnvArea m₁ bq)

/-- A redex undefined in some execution (`Step.exprUBSome`); see the
constructors. -/
inductive RedUB (X : Ctx) : RExpr → Mem → Prop
  /-- The range check of a pointer-to-integer conversion (see
  `Mem.PtrToInt`; C11 6.3.2.3p6). -/
  | ptrToIntRange {e cst fe ty p fp m k m' a rp} : intKindIn (X.L.enums X.act.unit) ty.ty = some k → k ≠ .bool → m.LivePtr (m.norm p) → m.PtrToInt (m.norm p) m' a →
      ¬ InRange X.L.target k a.toNat → RedUB X (.op (.conv .pointerToInt e cst fe rp) ty [.val (.ptr p) fp]) m
  /-- A redex of the slice that has no step once some addresses not yet
  revealed are fixed (`Mem.RevealMore`) is undefined: the placement is
  the implementation's choice, not the program's, so a step that reveals
  or exposes a block and then computes with its address must be defined
  for every placement it may pick, not for some (the placement is not
  angelic). This covers every redex that picks a placement and computes
  with it in one step: `Red.compound`, `Red.incDec` (an `int` read of a
  pointer's bytes, then an overflowing `+=` or `++`), `Red.ptrCompound`,
  `Red.ptrIncDec` (a pointer read from bytes that are not one pointer's,
  whose provenance depends on the placement, then out-of-bounds
  arithmetic), `Red.fcompound` (an `int` read of a pointer's bytes, then
  a `+= 4.0` whose sum leaves `int`'s range for some placements), `Red.load` itself (a `_Bool` read of a pointer's byte, a
  non-value representation for some placements) and the conversions
  (`ptrToIntRange` is the instance for a pointer-to-integer conversion). -/
  | placed {r m m₁} : Mem.RevealMore m m₁ → RedInSlice X.L.target (X.L.enums X.act.unit) r → (¬ ∃ r' m', Red X r m₁ r' m') →
      RedUB X r m
  /-- A redex of the slice that has no step once the bytes it reads (in
  `m₀`, after the reveal, so a location only a placement resolves counts) are picked (`RedReadsPick`, `Mem.PickAt`: the indeterminate (`.undef`)
  bytes of an object that is not `register`-like, read as
  `Mem.LoadChar.pick` or `Mem.LoadV.wide` reads them), in some placement
  (as `placed`), is undefined: the bytes are the implementation's choice,
  not the program's, so a step that reads them and computes with them
  must be defined for every pick, not for some (C17 3.19.3: an
  unspecified value; the choice-oracle plan's §9,
  docs/design/CHOICE-ORACLE.md). `unsigned char c` with its address
  taken: `c += INT_MAX` overflows for every byte but 0; `int i` with its
  address taken: `i += 1` overflows for the pick `INT_MAX`. Only the
  bytes the redex itself reads: a pick of another byte is not this step's
  choice (`uc = buf[0]` does not make `INT_MAX + 0` undefined). -/
  | picked {r m m₀ b off xs m₁} : Mem.RevealMore m m₀ → RedReadsPick X.L.target (X.L.enums X.act.unit) m₀ r b off xs.length →
      Mem.PickAt m₀ b off xs m₁ → RedInSlice X.L.target (X.L.enums X.act.unit) r → (¬ ∃ r' m', Red X r m₁ r' m') → RedUB X r m
  -- The complex slice (docs/C-SEMANTICS.md, *Complex types*).
  /-- A volatile access of a complex object has no event yet, so it is
  outside the domain (`VolRedex`), except where the access itself is
  undefined: a read that no load can make (a null, dangling, misaligned
  or out-of-bounds designator, C11 6.5.3.2p4, 6.5.6p8), for some
  placement (as `placed`), or that reads an indeterminate value
  (6.3.2.1p2; as a volatile scalar's, docs/C-SEMANTICS.md, *Volatile
  accesses*: such a value has no ABI value, explicit restriction 2), or
  that clashes with an unsettled side effect on the object in its
  designator's evaluation (C17 6.5p2, as `Red.load`, `WriteClash`). -/
  | volCplxLoad {e cst fe ty p fp m m₁ c al rp} : e.ty.quals.volatile = true → IsCplx X.L.target e.ty.ty →
      accessOf X.L.target (X.L.enums X.act.unit) e.ty = some (c, al) → Mem.RevealMore m m₁ →
      (¬ ∃ b off m' v, m₁.Load c al p b off m' v ∧ ¬ v.Indet ∧
        ¬ WriteClash fp ⟨false, b, off, c.size, false, false, MemberRepr m₁ b off e, touchKindAt m₁ b off c e⟩) →
      RedUB X (.op (.conv .lvalue e cst fe rp) ty [.loc p fp]) m
  /-- ... and a store that no store can make (also to a read-only
  object, 6.7.3p6), or whose operands conflict (6.5p2), as for
  `Red.assign`, or of an indeterminate value (as a volatile scalar's). -/
  | volCplxStore {l r ty p v f₁ f₂ m m₁ c al} : l.ty.quals.volatile = true → IsCplx X.L.target l.ty.ty →
      accessOf X.L.target (X.L.enums X.act.unit) l.ty = some (c, al) → Mem.RevealMore m m₁ →
      (¬ ∃ b off m', ¬ v.Indet ∧ NoConflict [f₁, f₂] ∧ m₁.Store c al p v b off m' ∧
        ¬ WriteClash (f₁ ++ f₂) ⟨true, b, off, c.size, false, false, MemberRepr m₁ b off l, touchKindAt m₁ b off c l⟩) →
      RedUB X (.op (.assign l r) ty [.loc p f₁, .val v f₂]) m
  -- Floating compound assignment (docs/C-SEMANTICS.md, *Floating compound
  -- assignment and `++`/`--`*).
  /-- A floating compound assignment some permitted result of whose
  operation does not convert back to `l`'s type is undefined, even if
  another result does and `Red.fcompound` takes it: the result is the
  implementation's choice (`FltArith`), not the program's, as for
  placements (docs/design/FLOATS.md, *The compound step's undefined
  branches*). `int i = 0; i += x;` with `x` a signalling NaN: the sum may
  be `0.0`, which converts back, or a NaN, which does not (6.3.1.4p1: a
  NaN has no integral part that can be represented). Only for a node of the slice (`FltCompoundInSlice`): a
  conversion back outside the slice has no result for any value, and
  the node is stuck, not undefined. -/
  | fcompoundBack {o k l r ct tc fc fe ty p y f₁ f₂ m c al b off m₁ x m₂ a f z} :
      FltCompoundInSlice X.L.target (X.L.enums X.act.unit) o k l.ty.ty ct.ty tc fc →
      l.ty.quals.volatile = false → accessOf X.L.target (X.L.enums X.act.unit) l.ty = some (c, al) → m.LoadV c al p b off m₁ x →
      Conv X.L.target (X.L.prog X.act.unit) m₁ tc l.ty.ty ct.ty x m₂ a → arithFltOf X.L.target k = some f → FltArith f o a y z →
      (¬ ∃ m₃ z', Conv X.L.target (X.L.prog X.act.unit) m₂ (fltBack fc l.ty.ty) ct.ty l.ty.ty z m₃ z') →
      RedUB X (.op (.compoundAssign o k l r ct tc fc fe) ty [.loc p f₁, .val y f₂]) m
  /-- An access to a `nullptr_t` object with no step (`NullptrRedex`),
  also once more addresses are revealed (`Mem.RevealMore`, as for
  `placed`: a read of a pointer's byte copied into the object may be zero
  in one placement and not in another, and the placement is not
  angelic). -/
  | nullptrAccess {r m m₁} : NullptrRedex r → Mem.RevealMore m m₁ → (¬ ∃ r' m', Red X r m₁ r' m') → RedUB X r m
  /-- As `fcompoundBack`, for a bit-field (`Red.bfFCompound`): where
  `FltArith` permits several results and one of them does not convert
  back to the field's declared type or does not fit its width, the step
  is undefined although others take it. -/
  | bfFcompoundBack {op k l r ct tc fc fe ty x c i bty p y f₁ f₂ m bf b o m₁ v m₂ a f z} :
      FltCompoundInSlice X.L.target (X.L.enums X.act.unit) op k l.ty.ty ct.ty tc fc →
      bty.quals.volatile = false → BFAt (X.L.comps X.act.unit) m c i p bf b o →
      (m.commit p true).BFRead bf b o m₁ v → Conv X.L.target (X.L.prog X.act.unit) m₁ tc l.ty.ty ct.ty v m₂ a →
      arithFltOf X.L.target k = some f → FltArith f op a y z →
      (¬ ∃ m₃ z', Conv X.L.target (X.L.prog X.act.unit) m₂ (fltBack fc l.ty.ty) ct.ty l.ty.ty z m₃ (.int z') ∧ bfWrap bf z' = z') →
      RedUB X (.op (.compoundAssign op k l r ct tc fc fe) ty [.op (.bitField x c i) bty [.loc p f₁], .val y f₂]) m
  /-- A bit-field access (`BFRedex`) with no step, in this memory or once
  some addresses are revealed (as `placed`), is undefined: the cases of
  `Red.bfLoad`, `bfAssign`, `bfCompound`, `bfFCompound` and `bfIncDec`. -/
  | bitField {r m m₁} : Mem.RevealMore m m₁ → BFRedex X.L.target (X.L.enums X.act.unit) r → (¬ ∃ r' m', Red X r m₁ r' m') → RedUB X r m
  /-- A designator of a non-volatile bit-field of an integer type whose
  structure or union is no object large enough for it (a null, dangling
  or too short pointer: `BFAt`), in this memory or once some addresses
  are revealed, is undefined as soon as its operand is evaluated (C17
  6.3.2.1p1, 6.5.2.3p4), as `Red.member` is, whatever the state of the
  access's other operands (`p->a = f()` with `p` null may be undefined
  before `f` is called, in an execution evaluating `p` first). -/
  | bitFieldAt {x c i bty p fp m m₁ mb bf k} : Mem.RevealMore m m₁ → bty.quals.volatile = false →
      memberOf (X.L.comps X.act.unit) c i = some mb → mb.bitField = some bf → mb.type.ty = .int k →
      (¬ ∃ b o, BFAt (X.L.comps X.act.unit) m₁ c i p bf b o) →
      RedUB X (.op (.bitField x c i) bty [.loc p fp]) m
  -- Evaluation order (docs/C-SEMANTICS.md, *Deferred stores and early reads*).
  /-- A compound assignment with its read held (`Red.compoundHeld`) is
  undefined when it would be with the object holding the bytes read
  (`fcompoundBack`, `placed`). -/
  | held {n ty p f₁ y f₂ bs m l c al b off blk} : compoundLhs n = some l →
      accessOf X.L.target (X.L.enums X.act.unit) l.ty = some (c, al) → m.Resolve (m.norm p) c.size al b off → m.blocks b = some blk →
      RedUB X (.op n ty [.loc p f₁, .val y f₂]) (m.update b (Mem.setBytes blk off bs)) →
      RedUB X (.op n ty [.loc p f₁, .val y f₂, .val (.agg bs) []]) m
  /-- A compound assignment whose early read (`Red.compoundRead`) would
  fail: its right operand still being evaluated, with no call or builtin
  left in it (`RExpr.earlyOk false`: with one, the read comes after it,
  if it is made), and the load of the left operand with no result (an
  indeterminate or trap representation, C17 6.2.6.1p5), in some
  placement of the unplaced objects (`Mem.RevealMore`, as `placed`):
  undefined in the order with the early read, whatever the right
  operand then does. The read is judged by `Mem.Load`, which has a
  result exactly where `Mem.LoadV` (`Red.compoundRead`'s) has one: an
  indeterminate character byte reads as `.undef` by one and picks by the
  other (`Mem.LoadV.toLoad`). -/
  | earlyRead {n ty p f₁ r m m₁ l c al} : compoundLhs n = some l → l.ty.quals.volatile = false →
      accessOf X.L.target (X.L.enums X.act.unit) l.ty = some (c, al) → NodeInSlice X.L.target (X.L.enums X.act.unit) n ty → r.done = none →
      r.earlyOk false = true → Mem.RevealMore m m₁ → (¬ ∃ b off m₂ x, m₁.Load c al p b off m₂ x) →
      RedUB X (.op n ty [.loc p f₁, r]) m
  -- Compound literals (docs/C-SEMANTICS.md, *Compound literals*).
  /-- The held value of a compound literal's first pending step, a store,
  that cannot be stored into its subobject (`Red.litStore`: the missing
  value of a call, 6.9.1p12; the cases of `Mem.Initialise`) is
  undefined, as `Step.initUB`. -/
  | litStoreUB {x steps rest ty fp v hfp hs m b lv path e off sty c al} : X.act.locals x = some b →
      X.act.localVar x = some lv → steps.toList = .store path e :: rest →
      subobject X.L.target (X.L.comps X.act.unit) (X.L.enums X.act.unit) lv.type path.toList = some (off, sty) →
      accessOf X.L.target (X.L.enums X.act.unit) sty = some (c, al) → sty.quals.volatile = false →
      (¬ ∃ m', m.Initialise c al (.blk b off .whole) v b off m') →
      LitSlots x ty hs →
      RedUB X (.op (.compoundLit x steps) ty (.val .void fp :: .val v hfp :: hs)) m
  /-- The held value of a compound literal's first pending step, a store
  to a bit-field, that cannot be written (`Red.litStoreBF`,
  `Red.litBFIndet`: the missing value of a call, 6.9.1p12, a floating
  value that does not fit the field's width, 6.3.1.4p1, or a unit beyond
  the object, `BFInit`) is undefined, as `Step.initBFUB`. -/
  | litStoreBFUB {x steps rest ty fp v hfp hs m b lv path e off bf} : X.act.locals x = some b →
      X.act.localVar x = some lv → steps.toList = .store path e :: rest →
      bfSubobject X.L.target (X.L.comps X.act.unit) (X.L.enums X.act.unit) lv.type path.toList = some (off, bf) →
      (¬ ∃ z m', v = .int z ∧ BFInit m b off bf ∧ (bfFromFloat e = true → bfWrap bf z = z) ∧ m.BFWrite bf b off z m') →
      (bfIndetVal v = true → ¬ ∃ z m', BFInit m b off bf ∧ bfWrap bf z = z ∧ m.BFWrite bf b off z m') →
      LitSlots x ty hs →
      RedUB X (.op (.compoundLit x steps) ty (.val .void fp :: .val v hfp :: hs)) m
  /-- The resource fallback of a compound literal's zero step of a
  bit-field (`Red.litZeroBF`), as `Step.initZeroBFUB` (restriction 1 (b),
  issue #309). -/
  | litZeroBFUB {x steps rest ty fp h hs m b lv path off bf} : X.act.locals x = some b →
      X.act.localVar x = some lv → steps.toList = .zero path :: rest →
      bfSubobject X.L.target (X.L.comps X.act.unit) (X.L.enums X.act.unit) lv.type path.toList = some (off, bf) → BFInit m b off bf →
      (∀ blk, m.blocks b = some blk → m.FragsInBlock (bfKept bf 0 (Mem.bfBytes blk bf off))) →
      (¬ ∃ m', m.BFWrite bf b off 0 m') → LitSlots x ty hs →
      RedUB X (.op (.compoundLit x steps) ty (.val .void fp :: h :: hs)) m
  -- builtins2: `__builtin_sqrt`, which is not in `NodeInSlice`.
  /-- `__builtin_sqrt(x)` on an operand that is not a `double` value (an
  indeterminate one, `.undef` or `.mixed`) is undefined. This is the
  model's rule that every use of an indeterminate value other than a copy
  is undefined (docs/design/FLOATS.md, *Indeterminate values*; C17 6.2.4p6
  and 6.7.9p10 say when an object's value is indeterminate), applied as
  `fltBuiltin` applies it to `fabs` by having no step. `sqrt` is kept out of `NodeInSlice` only so that
  a domain error on a `double` value, which sets `errno`, is stuck rather
  than undefined. -/
  | sqrtOperand {args nm fe ty v fp m} : (∀ a, v ≠ .f64 a) →
      RedUB X (.op (.builtin .sqrt args nm fe) ty [.val v fp]) m

  -- Milestone 4, volatile.
  /-- An access through a non-volatile lvalue to an object defined
  `volatile` (`VolTouch`) is undefined (C17 6.7.3p7 (N1570's p6)): `*(int *)&v` for
  `volatile int v`, or `*(int *)&x.v` for a member `volatile int v` of
  `x`, read or written. The access is the
  one the node's `Red` rule makes (`accessed`), at the bytes it would
  touch (`Mem.Resolve`, as `Mem.Load` and `Mem.Store` resolve them), so
  this holds whether or not the rule has a step. Only a node the
  semantics covers (`RedInSlice`, or a `nullptr_t` access,
  `NullptrRedex`): one outside it, such as GNU `v += &g` with `g` a
  function, stays a refusal. The
  read of a volatile parameter's bound value at entry is not the
  program's (`EntryRead`). -/
  | volObj {r m p t e c al b off blk} : accessed r = some (p, t, e) → t.quals.volatile = false →
      ¬ EntryRead X r → volAccessOf X.L.target (X.L.enums X.act.unit) t = some (c, al) → m.Resolve (m.norm p) c.size al b off →
      m.blocks b = some blk → VolTouch X e blk off c.size (fun _ => 255) →
      (RedInSlice X.L.target (X.L.enums X.act.unit) r ∨ NullptrRedex r) → RedUB X r m
  /-- A compound assignment's early read (`Red.compoundRead`, as
  `earlyRead`: its right operand still being evaluated, with no call or
  builtin left in it) through a non-volatile lvalue of an object defined
  `volatile` (`VolTouch`) is undefined in the order with the early read
  (C17 6.7.3p7 (N1570's p6)), before the right operand's events: `*(int *)&v += w`
  for `volatile int v, w`. Only where the baseline read (`Mem.Load`,
  not `Red.compoundRead`'s `Mem.LoadV`, which cannot snapshot a byte it
  would pick) leaves the memory as it is (a read into an
  integer of a pointer's bytes, which exposes the pointer's object, is
  made only when the compound steps) and its bytes can be held
  (`heldBytes` rejects a non-whole pointer representation that decodes
  as `.mixed`, `Mem.Decode.ptrIndet`, so that read too is made only when the compound steps). The load is `Mem.Load`,
  which commits no pick: a character read of an indeterminate byte
  (`Mem.LoadChar.pick`), which `Red.compoundRead` makes only when the
  compound steps, is judged here too, as the access is undefined
  whatever byte it would read, and the order with the early read is
  one C17 allows (6.5.16.2p3), so `*(unsigned char *)&v += w` for a
  never-written `volatile unsigned char v` is undefined before `w`'s
  read. -/
  | earlyVolObj {n ty p f₁ r m l c al b off blk x} : compoundLhs n = some l → l.ty.quals.volatile = false →
      volAccessOf X.L.target (X.L.enums X.act.unit) l.ty = some (c, al) → NodeInSlice X.L.target (X.L.enums X.act.unit) n ty → r.done = none →
      r.earlyOk false = true → m.Load c al p b off m x → m.blocks b = some blk →
      (heldBytes c (Mem.getBytes blk off c.size)).isSome →
      VolTouch X (some l) blk off c.size (fun _ => 255) → RedUB X (.op n ty [.loc p f₁, r]) m
  /-- `__builtin_memcpy(d, s, n)` with `n > 0` is undefined when the
  bytes it would read at `s` or write at `d` (`Mem.Resolve`, as
  `Red.memcpy` resolves them) touch an object defined `volatile`
  (`VolTouch`, by the object the operand's expression points to when it
  is `&e` or an array `e`, `addrObj`, so `&u.i` copies `u.i`; otherwise by
  the bytes): it accesses them as `unsigned char` objects (as the model
  reads C17 7.24.1p3), non-volatile lvalues (6.7.3p6). A copy of 0 bytes
  accesses none (`Red.memcpyZero`). -/
  | volCopy {args nm fe ty d s n fd fs fn m q a b off blk} : 0 < n.toNat →
      (q = d ∧ a = args.toList[0]? ∨ q = s ∧ a = args.toList[1]?) →
      m.Resolve (m.norm q) n.toNat 1 b off → m.blocks b = some blk → VolTouch X (a.bind addrObj) blk off n.toNat (fun _ => 255) →
      RedUB X (.op (.builtin .memcpy args nm fe) ty [.val (.ptr d) fd, .val (.ptr s) fs, .val (.int n) fn]) m
  /-- A bit-field access (`bfAccessed`: `Red.bfLoad`, `bfAssign`,
  `bfCompound`, `bfIncDec`, `bfFCompound`) through a non-volatile
  bit-field lvalue is undefined when the bytes of the field's bits touch
  an object defined `volatile` (`VolTouch`, by the structure or union
  the lvalue `x.f` is a member of when `x` names it, so
  `(*(struct S *)&vs).f = 1` for `volatile struct S vs` is undefined and
  `s.f` beside a volatile member `s.v` is not; otherwise by the bytes),
  as `volObj` for an ordinary access (C17 6.7.3p7 (N1570's p6)). Only an access the
  semantics covers (`BFRedex`): `(*p).f += 1.0L`, with a `long double`
  computation outside the slice, stays a refusal. -/
  | volBitField {r m x c i bty p bf b o blk} : bfAccessed r = some (x, c, i, bty, p) → bty.quals.volatile = false →
      BFAt (X.L.comps X.act.unit) m c i p bf b o → m.blocks b = some blk →
      BFTouch X x c i blk bf o →
      BFRedex X.L.target (X.L.enums X.act.unit) r → RedUB X r m
  /-- A `va_start`, `va_end`, `va_copy` or `va_arg` (`vaAccessed`) whose
  `va_list` operand's structure (`vaListSize` bytes, `Mem.Resolve` as
  the rules resolve it) touches an object defined `volatile`
  (`VolTouch`, by the object the operand's expression points to,
  `addrObj`, so `ap` for `volatile va_list ap`; otherwise by the bytes):
  the macros read and write the structure as non-volatile objects of
  type `va_list` (C17 7.16p3, 7.16.1), so that is an access through a
  non-volatile lvalue (6.7.3p6): `va_start(*(va_list *)&ap, n)`. Only
  where the rules apply (`RedInSlice`: System V's `va_list`, and
  `va_arg` of a type of the INTEGER or the SSE class);
  `va_arg(ap, long double)` stays a refusal. -/
  | volVa {r m p a b off blk} : (p, a) ∈ vaAccessed r → m.Resolve (m.norm p) vaListSize 8 b off →
      m.blocks b = some blk → VolTouch X (a.bind addrObj) blk off vaListSize (fun _ => 255) →
      RedInSlice X.L.target (X.L.enums X.act.unit) r → RedUB X r m
  /-- A `va_arg(ap, T)` whose read of the argument (`VaArgLoad`: the
  slot the register save area or the overflow area gives, `c.size` bytes
  at the chunk of `T`) touches an object defined `volatile` (`VolTouch`,
  by the bytes: the slot is reached through the list's pointers, no
  designation). Only byte-level corruption of the list reaches this: the
  argument slots the list's own `va_start` and `va_arg` give are no
  volatile objects, so a slot that touches one comes from bytes written
  into the list, which C17 gives no meaning (7.16.1.1p2 reads the next
  argument): a `reg_save_area` written as the address of a `static
  volatile long g` and a `gp_offset` of 0, then `va_arg(ap, long)`,
  would read `g`. The read is
  judged at some placement of the addresses it reveals (`Mem.RevealMore`,
  as `placed`: the placement is the implementation's choice). Only where
  the rules apply (`RedInSlice`). -/
  | volVaArg {ap ty p fp m m₁ c bq oq m₂ blk} : Mem.RevealMore m m₁ → VaArgLoad X m₁ p ty c bq oq m₂ →
      m₂.blocks bq = some blk → VolTouch X none blk oq c.size (fun _ => 255) →
      RedInSlice X.L.target (X.L.enums X.act.unit) (.op (.vaArg ap) ty [.val (.ptr p) fp]) →
      RedUB X (.op (.vaArg ap) ty [.val (.ptr p) fp]) m
  /-- A `va_arg(ap, T)` whose reads (`VaArgRead`), at some placement of
  the addresses they reveal (`Mem.RevealMore`, as `placed`: the placement
  is the implementation's choice), give values that fail the matching
  rule's checks: no next argument of `T` there (C17 7.16.1.1p2). The
  reads are the same at every placement under the hypotheses of
  `VaArgBadHarmless.vaArgBad_harmless`: the list has integer bytes as
  its offsets, a whole pointer into a block as `overflow_arg_area` and a
  whole pointer as `reg_save_area` (`OrdList`; as a compiled unit's
  `va_start` writes it, its `va_arg` keeps it while the overflow cursor
  stays within its block or one past its end, and `va_copy` and a byte
  copy keep it), and a slot recorded at an integer type holds no piece
  of a pointer to an object without an address (`SlotOK`; as a call lays
  the slots out). Apart from the environment's lists below, they can
  differ only for pieces of a pointer to an object without an address in
  the list or in the argument's slot, which only a program's writes
  produce (7.16p3 gives that storage no meaning): such a `va_arg` is so
  judged at each placement. A list the environment wrote as integer
  bytes may decode its `overflow_arg_area` ambiguously (`Mem.IntToPtr`'s
  `.two`). The checks of the register rules accept any decoding of it
  (`VaArgRead`), and in the overflow rules every decoding with a load
  reads the same slot (in a memory with a consistent placement in which
  no live block records a death, no two live objects of nonzero size
  share an address), so this rule then judges only the placement, not
  the decoding (`vaArgBad_harmless_env`, under those hypotheses). In a
  memory without them, either pointer member can decode to two such
  objects at one address, and this rule may judge a reading `Red` does
  not take (docs/C-SEMANTICS.md, *Variadic functions*, the caveat). -/
  | vaArgBad {ap ty p fp m m₁ Ck} : Mem.RevealMore m m₁ → VaArgRead X m₁ p ty Ck → ¬ Ck →
      RedInSlice X.L.target (X.L.enums X.act.unit) (.op (.vaArg ap) ty [.val (.ptr p) fp]) →
      RedUB X (.op (.vaArg ap) ty [.val (.ptr p) fp]) m
  /-- A whole read or store of a structure or union (`accessed`:
  `Red.loadAgg`, `Red.assignAgg`) through a non-volatile lvalue of a type
  without a volatile part (`VolIn`), of the object's bytes (`objSize`;
  `Mem.Resolve` as `Mem.LoadAgg` and `Mem.StoreAgg` resolve them), that
  touches an object defined `volatile` (`VolTouchAgg`: by designation
  for a named lvalue, otherwise by its candidate referents,
  `Block.VolAggAt`): `*(struct S *)&vs` for `volatile struct S vs`, read
  or assigned, is an access through a non-volatile lvalue (C17 6.7.3p7
  (N1570's p6)). Only an assignment the semantics can store (`LaidOut`,
  as `AggNodeIn` asks); another stays a refusal. -/
  | volAgg {r m p t e c n al b off blk} : accessed r = some (p, t, e) → t.quals.volatile = false →
      ¬ VolIn (X.L.comps X.act.unit) t → t.ty = .composite c → objSize X.L.target (X.L.comps X.act.unit) (X.L.enums X.act.unit) t.ty = some n →
      objAlign X.L.target (X.L.comps X.act.unit) (X.L.enums X.act.unit) t.ty = some al → m.Resolve (m.norm p) n al b off →
      (∀ l q ty kids, r = .op (.assign l q) ty kids → LaidOut X.L.target (X.L.comps X.act.unit) (X.L.enums X.act.unit) t.ty) →
      m.blocks b = some blk → VolTouchAgg X e blk off n → RedUB X r m

/-- The redex `r` is undefined in memory `m`: one of the slice with no
step (`RedInSlice`), or one that may be (`RedUB`). -/
def RedWrong (X : Ctx) (r : RExpr) (m : Mem) : Prop :=
  (RedInSlice X.L.target (X.L.enums X.act.unit) r ∧ ¬ ∃ r' m', Red X r m r' m') ∨ RedUB X r m

/-- The nodes on structure and union values (milestone 4, the ABI step),
with the unit's table `cs`: the lvalue conversion and the assignment of a
complete structure or union without volatile parts, and a member of a
value that is not an lvalue (of scalar type with an access, or of
complete structure or union type, volatile parts or not; not a
bit-field). With every operand evaluated
and no `Red` step, each is undefined (`Step.exprAggUB`). An assignment
of a structure or union whose padding layout is unknown (`LaidOut`) is
among them only when its right operand (one of `kids`) is the missing
value of a call (6.9.1p12): any other value has no store rule, outside
the domain. So is one of a structure or union with a volatile part (or
volatile itself): the missing value is undefined before any store. A
member of the missing value is undefined whatever the member (a
volatile one, an enumerated one). The
lvalue
conversion of an incomplete structure or union, undefined by 6.3.2.1p2,
is not among them (the frontend does not elaborate one). -/
def AggNodeIn (T : Target) (cs : Array Composite) (es : Array EnumInfo) : ExprNode → QualType → List RExpr → Prop
  | .conv .lvalue e _ _ _, _, _ => e.ty.quals.volatile = false ∧ ¬ VolIn cs e.ty ∧
      (∃ c, e.ty.ty = .composite c) ∧ (objSize T cs es e.ty.ty).isSome
  | .assign l _, _, kids => (∃ c, l.ty.ty = .composite c) ∧ (objSize T cs es l.ty.ty).isSome ∧
      ((l.ty.quals.volatile = false ∧ ¬ VolIn cs l.ty ∧ LaidOut T cs es l.ty.ty) ∨ ∃ fp, RExpr.val .void fp ∈ kids)
  | .member e c i, _, kids => e.cat = .rvalue ∧ ∃ mb, memberOf cs c i = some mb ∧
      ((mb.bitField = none ∧ ((accessOf T es mb.type).isSome ∨
        ((∃ c', mb.type.ty = .composite c') ∧ (objSize T cs es mb.type.ty).isSome))) ∨
        ∃ fp, RExpr.val .void fp ∈ kids)
  | _, _, _ => False

/-! ### Static initialisers -/

/-- Evaluation of an expression by `Red` steps alone, at any evaluable
position (no calls). -/
inductive RedStar (X : Ctx) : RExpr → Mem → RExpr → Mem → Prop
  | refl {e m} : RedStar X e m e m
  | step {e r r' e₁ m m₁ e₂ m₂} : Plug e r r' e₁ → Red X r m r' m₁ → RedStar X e₁ m₁ e₂ m₂ → RedStar X e m e₂ m₂

mutual
/-- The scalar expressions of a typed static initialiser. -/
def staticScalars : StaticInit → List Ast.Expr
  | .scalar e => [e]
  | .array es | .struct es => staticArrScalars es
  | .union _ i => staticScalars i
  | .string _ | .zero => []

def staticArrScalars : Array StaticInit → List Ast.Expr
  | ⟨is⟩ => staticListScalars is

def staticListScalars : List StaticInit → List Ast.Expr
  | [] => []
  | i :: is => staticScalars i ++ staticListScalars is
end

/-- The context in which unit `u`'s static initialisers are evaluated:
no activation (no automatic objects). -/
def staticCtx (L : Linked) (u : Nat) : Ctx :=
  ⟨L, { unit := u, fn := default, body := default, locals := fun _ => none, va := none }⟩

/-- Some evaluation of the constant expression `e` of unit `u`, from the
startup memory `m`, reaches undefined behaviour. -/
def StaticExprUB (L : Linked) (u : Nat) (m : Mem) (e : Ast.Expr) : Prop :=
  ∃ e₁ m₁ r r' e₂, RedStar (staticCtx L u) (.src e) m e₁ m₁ ∧ Plug e₁ r r' e₂ ∧ RedWrong (staticCtx L u) r m₁

/-- The operations retained in the units' typed static initialisers are
defined (C11 6.6p9, p11: an address constant is evaluated with the
semantic rules of the nonconstant expression it is, so `(a + 3) - 2`
for `int a[2]` and `(int *)(a + 1)` for an `_Alignas(16) char a[16]` are
undefined, although their flattened relocation, `a + 4` or `a + 1`, is
within its object). The flattened items alone cannot tell
(`InitAddrsOK`). -/
def InitExprsOK (L : Linked) (m : Mem) : Prop :=
  ∀ s ∈ L.syms, ∀ d ∈ L.objDefs s, ∀ i, d.2.init = some i → ∀ e ∈ staticScalars i.typed, ¬ StaticExprUB L d.1 m e

/-- The static initialisers are defined, as flattened (`InitAddrsOK`) and
as typed (`InitExprsOK`); otherwise the program is undefined from startup
(`openInit`, `CStep.bootUB`). -/
def StartupOK (L : Linked) (m : Mem) : Prop := InitAddrsOK L m ∧ InitExprsOK L m

end VerifiedCC.C
