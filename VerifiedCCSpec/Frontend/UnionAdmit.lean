/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.C.Expr

/-!
# Designations of accesses, and the pair classifier for `slice.union-unseq`

The checked admission rule of ledger 188 H a (it replaces #1086's U1). Two
unsequenced accesses to the same scalar object, one of them a side effect,
are undefined (C17 6.5p2). The semantics decides "the same scalar object"
by `C.Touch.Same`: from the bytes and size an access touches, its
`repr` flag and its `kind`. C decides it by the object the lvalue
designates (6.5.2.1, 6.5.2.3, 6.2.5p20). The two can disagree, for
example for two members of a union with the same bytes and size, which
are distinct objects in C17 (docs/C-SEMANTICS.md, *Union members of the
same size at the same offset*).

This file has the trusted definitions. The proofs are in
VerifiedCC/Frontend/UnionAdmitFacts.lean.

* A designation (`Desig`) describes an access lvalue syntactically. It
  starts at a root (`DRoot`): a variable, an automatic pointer object
  that the full expression does not write, or anything else (`opaque`).
  From there it follows a path of member selections and subscripts
  (`DStep`). It also records the size, `repr` flag and kind of the
  touch the semantics makes.
* A valuation (`DVal`) supplies the base address of each root and the
  value of each subscript, for one execution of the full expression.
* `Desig.At` is the touch the semantics makes for the access under a
  valuation. `Desig.ref` is the access's C17 referent: the root, and the
  path with each subscript resolved. It is `none` when a subscript of a
  declared array lies outside the array, since then the access has no
  referent (6.5.6p8).
* `classify` places a pair of designations in one of three classes.
  `disjoint`: the semantics cannot take the two for one object, and
  their referents differ. `exact`: the semantics takes them for one
  object exactly when their referents are equal. `unresolved`: anything
  else. The admission rule admits a pair only in the first two classes.
  Pairs with different roots, other than a named variable against
  another variable or against an automatic object that no pointer
  reaches, are `unresolved`. This includes pointers that the
  environment hands over (#1097).
-/

namespace VerifiedCC.Frontend.Slice

open LeanCFrontend LeanCFrontend.Ast

/-- Where a designation starts.
* `named unreached loc x`: the variable `x`, automatic when `loc`.
  `unreached` says it is an automatic object whose address the function
  never takes, so that no pointer reaches it.
* `ptr x`: `*x`, `x->m` or `x[k]`, where `x` is an automatic pointer
  object that no pointer reaches and the full expression does not write.
  Every read of `x` in the full expression then gives one value.
* `opaque n`: any other start (a pointer loaded from memory, returned by
  a call, converted, or computed). The occurrence number `n` keeps two
  opaque roots apart. -/
inductive DRoot where
  | named (unreached : Bool) (loc : Bool) (x : String)
  | ptr (x : String)
  | opaque (n : Nat)
  deriving DecidableEq, Repr

/-- One step of a designation's path.
* `mem c i`: member `i` of composite `c` (`.`, `->`, 6.5.2.3).
* `elem stride len slot`: an element of an array whose elements are
  `stride` bytes apart (6.5.2.1). `len` is the array's length when it is
  declared (`some n`), and `none` through a pointer. `slot` numbers the
  subscript's occurrence; the valuation gives its value. -/
inductive DStep where
  | mem (c : CompositeId) (i : Nat)
  | elem (stride : Nat) (len : Option Nat) (slot : Nat)
  deriving DecidableEq, Repr

/-- An access's designation, together with the size, `repr` flag and
kind of the touch the semantics makes for it (`C.Touch`). -/
structure Desig where
  root : DRoot
  path : List DStep
  size : Nat
  repr : Bool
  kind : C.TouchKind
  deriving DecidableEq, Repr

/-- One execution's values: the base address (block and offset) of each
root, and the value of each subscript slot. -/
structure DVal where
  base : DRoot → Option (C.BlockId × Nat)
  idx : Nat → Int

/-- The premises that tie a valuation to the semantics' memory.
* Two distinct variables have distinct blocks.
* An automatic object that no pointer reaches has a block distinct from
  every other root's. -/
structure DVal.Wf (v : DVal) : Prop where
  named_ne : ∀ u₁ l₁ x₁ u₂ l₂ x₂ b₁ o₁ b₂ o₂,
    DRoot.named u₁ l₁ x₁ ≠ DRoot.named u₂ l₂ x₂ →
    v.base (.named u₁ l₁ x₁) = some (b₁, o₁) → v.base (.named u₂ l₂ x₂) = some (b₂, o₂) → b₁ ≠ b₂
  unreached_ne : ∀ l x r b₁ o₁ b₂ o₂, r ≠ DRoot.named true l x →
    v.base (.named true l x) = some (b₁, o₁) → v.base r = some (b₂, o₂) → b₁ ≠ b₂

/-- The byte offset of a path from its root, under the valuation `v`. -/
def pathOff (cs : Array Composite) (v : DVal) : List DStep → Option Int
  | [] => some 0
  | .mem c i :: r => do
    let m ← C.memberOf cs c i
    let o ← pathOff cs v r
    some (m.offset + o)
  | .elem s _ k :: r => do
    let o ← pathOff cs v r
    some (s * v.idx k + o)

/-- A step of a referent: a member, or an element with its index. -/
inductive RStep where
  | mem (c : CompositeId) (i : Nat)
  | elem (k : Int)
  deriving DecidableEq, Repr

/-- The resolved path: each subscript replaced by its value. It is `none`
when a subscript of a declared array lies outside the array (C17
6.5.6p8, 6.5.2.1p2: no element is designated). -/
def resolve (v : DVal) : List DStep → Option (List RStep)
  | [] => some []
  | .mem c i :: r => (resolve v r).map (RStep.mem c i :: ·)
  | .elem _ len k :: r =>
    if (match len with | some n => decide (0 ≤ v.idx k ∧ v.idx k < n) | none => true) then
      (resolve v r).map (RStep.elem (v.idx k) :: ·)
    else none

/-- The access's C17 referent: its root and its resolved path. Two
accesses designate the same object exactly when their referents are
equal. A member and an element are objects of their own, distinct from
the other members (6.2.5p20, 6.7.2.1p6) and elements (6.5.2.1p2) of the
same object. -/
def Desig.ref (v : DVal) (d : Desig) : Option (DRoot × List RStep) :=
  (resolve v d.path).map (d.root, ·)

/-- `t` is the touch the semantics makes for the access `d` under `v`:
the root's block, the root's offset plus the path's, and the size,
`repr` flag and kind of `d`. Whether `t` is a write, and its sequencing
flags, are not constrained; `Touch.Same` does not read them. -/
def Desig.At (cs : Array Composite) (v : DVal) (d : Desig) (t : C.Touch) : Prop :=
  ∃ o k, v.base d.root = some (t.blk, o) ∧ pathOff cs v d.path = some k ∧
    (t.off : Int) = o + k ∧ t.size = d.size ∧ t.repr = d.repr ∧ t.kind = d.kind

/-- The most bytes, counted from its start, that a path ending in an
access of `size` bytes can reach, when all its subscripts are of declared
arrays. -/
def pathExt (cs : Array Composite) (size : Nat) : List DStep → Option Nat
  | [] => some size
  | .mem c i :: r => do
    let m ← C.memberOf cs c i
    let e ← pathExt cs size r
    some (m.offset + e)
  | .elem s (some n) _ :: r => do
    let e ← pathExt cs size r
    if n = 0 then none else some ((n - 1) * s + e)
  | .elem _ none _ :: _ => none

/-- Whether `rest`, ending in an access of `size` bytes, stays inside one
element of `stride` bytes. -/
def withinStride (cs : Array Composite) (size stride : Nat) (rest : List DStep) : Bool :=
  match pathExt cs size rest with
  | some e => decide (e ≤ stride)
  | none => false

/-- The class of a pair of accesses (`classify`). -/
inductive PairClass where
  | disjoint
  | exact
  | unresolved
  deriving DecidableEq, Repr

/-- Two accesses whose paths, from one root, diverge at members `i₁ ≠ i₂`
of one composite, with the remaining paths `r₁` and `r₂`. The semantics
cannot take them for one object when their byte ranges are disjoint, or
when their sizes differ and neither is a byte access that may be to the
representation of another object (`Touch.Same`). -/
def divergeOk (cs : Array Composite) (d₁ d₂ : Desig) (c : CompositeId) (i₁ i₂ : Nat)
    (r₁ r₂ : List DStep) : Bool :=
  (d₁.size != d₂.size && !(d₁.size == 1 && d₁.repr) && !(d₂.size == 1 && d₂.repr)) ||
  (match C.memberOf cs c i₁, C.memberOf cs c i₂, pathExt cs d₁.size r₁, pathExt cs d₂.size r₂ with
    | some m₁, some m₂, some e₁, some e₂ => decide (m₁.offset + e₁ ≤ m₂.offset ∨ m₂.offset + e₂ ≤ m₁.offset)
    | _, _, _, _ => false)

/-- The class of two paths from one root (`classify`). -/
def cmpPaths (cs : Array Composite) (d₁ d₂ : Desig) : List DStep → List DStep → PairClass
  | [], [] => if d₁.size = d₂.size then .exact else .unresolved
  | .elem s₁ n₁ _ :: r₁, .elem s₂ n₂ _ :: r₂ =>
    if s₁ = s₂ ∧ n₁ = n₂ ∧ withinStride cs d₁.size s₁ r₁ ∧ withinStride cs d₂.size s₂ r₂ then
      cmpPaths cs d₁ d₂ r₁ r₂
    else .unresolved
  | .mem c₁ i₁ :: r₁, .mem c₂ i₂ :: r₂ =>
    if c₁ = c₂ then
      if i₁ = i₂ then cmpPaths cs d₁ d₂ r₁ r₂
      else if divergeOk cs d₁ d₂ c₁ i₁ i₂ r₁ r₂ then .disjoint else .unresolved
    else .unresolved
  | _, _ => .unresolved

/-- The class of a pair of accesses. Both must have size at least one
and be of kind `plain`; complex objects and their parts are left
`unresolved`. Accesses with distinct variables as roots, or with an
automatic object that no pointer reaches as one root, are `disjoint`.
Accesses from one root are compared by their paths (`cmpPaths`). Every
other pair is `unresolved`. -/
def classify (cs : Array Composite) (d₁ d₂ : Desig) : PairClass :=
  if d₁.kind ≠ .plain ∨ d₂.kind ≠ .plain ∨ d₁.size = 0 ∨ d₂.size = 0 then .unresolved
  else if d₁.root = d₂.root then
    match d₁.root with
    | .opaque _ => .unresolved
    | _ => cmpPaths cs d₁ d₂ d₁.path d₂.path
  else match d₁.root, d₂.root with
    | .named .., .named .. => .disjoint
    | .named true .., _ | _, .named true .. => .disjoint
    | _, _ => .unresolved

end VerifiedCC.Frontend.Slice
