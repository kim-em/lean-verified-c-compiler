/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.C.Step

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
VerifiedCC/Frontend/UnionAdmitFacts.lean (`classify_sound`) and
VerifiedCC/Frontend/UnionAdmitB2.lean (`covers_sib`, `covers_own`: for a
covered full expression, two touches of positive size, one a write, that
`C.KidsConflict` or `C.NoConflict` compares were made at positions the
enumeration pairs, `CoversSib`; and for an operand's write that
`C.WriteClash` or `C.CompoundNoConflict` compares against a node's own
access, the write was made at a position the enumeration pairs with that
node, `CoversOwn`, the own access being named by its node only, as it
need not be in a footprint yet). The intake does not use the classifier yet.

* A designation (`Desig`) describes an access lvalue syntactically. It
  starts at a root (`DRoot`): a variable, an automatic pointer object
  that the full expression does not write and whose address the function
  does not take, or anything else (`opaque`).
  From there it follows a path of member selections and subscripts
  (`DStep`). It also records the size and the base kind of the touch
  the semantics makes (its kind with `C.TouchKind.opaque` taken off,
  `C.TouchKind.base`), and a `repr` flag that bounds the touch's from
  above.
* A valuation (`DVal`) supplies the base address of each root and the
  value of each subscript, for one execution of the full expression.
* `Desig.At` says a touch matches the access under a valuation: the
  predicate `classify_sound` assumes of the touches it relates. That the
  semantics' touches match the designations admission uses is for A2 to
  prove. `Desig.ref` is a syntactic key: the root, and the path with each
  subscript resolved. For two designations from one root whose paths have
  the same form (as `classify` requires for `exact`) it is C17's identity
  of the designated object; `*p` and `p[0]` have different keys for one
  object, and so may designations from different roots (`a[0]` and
  `*p`), so the classifier decides those conservatively, and different
  roots only by distinct blocks. It
  is `none` when a subscript of an array of a known fixed length lies
  outside the array (6.5.6p8).
* `classify` places a pair of designations in one of three classes.
  `disjoint`: the semantics cannot take the two for one object, and
  they are not one object. `exact`: for touches that are not opaque
  (`C.TouchKind.isOpaque`), the semantics takes them for one object
  exactly when their referents are equal; it takes an opaque touch for
  no object. `unresolved`: anything
  else. The admission rule admits a pair only in the first two classes.
  Pairs with different roots are `unresolved`, unless both are named
  variables, or either is an automatic object that no pointer reaches. This includes pointers that the
  environment hands over (#1097).
* `occs` and `pairs` enumerate the accesses of a full expression that the
  four footprint checks see, by the position of the node that makes each
  (`ownTouch`), and the candidate pairs of them those checks may compare. `occDesig` is the designation of the
  access at a position. `ExprReachH`, with its history of which node
  made each touch (`ProducedAt`), and `CoversSib` and `CoversOwn` state
  what the enumeration covers, for a full expression all of whose nodes
  the rule handles (`Expr.covered`).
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
* `opaque pos`: any other start (a pointer loaded from memory, returned
  by a call, converted, or computed). The position `pos` of the access in
  the full expression keeps two opaque roots apart. -/
inductive DRoot where
  | named (unreached : Bool) (loc : Bool) (x : String)
  | ptr (x : String)
  | opaque (pos : List Nat)
  deriving DecidableEq, Repr

/-- One step of a designation's path.
* `mem c i`: member `i` of composite `c` (`.`, `->`, 6.5.2.3).
* `elem stride len slot`: an element of an array whose elements are
  `stride` bytes apart (6.5.2.1). `len` is the array's length when it is
  known and fixed (`some n`), and `none` through a pointer or for an array
  of unknown length (a declaration `int a[];` of an object defined
  elsewhere, 6.7.6.2p4). `slot` names the
  subscript's occurrence: the access's position in the full expression,
  and the subscript's place on its path. The valuation gives its value. -/
inductive DStep where
  | mem (c : CompositeId) (i : Nat)
  | elem (stride : Nat) (len : Option Nat) (slot : List Nat × Nat)
  deriving DecidableEq, Repr

/-- An access's designation, together with the size and base kind
(`C.TouchKind.base`) of the touch the semantics makes for it (`C.Touch`), and a `repr` flag set
wherever the touch's may be (`Desig.At`). -/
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
  idx : List Nat × Nat → Int

/-- The premises that tie a valuation to the semantics' memory, as
properties of the execution's valuation.
* Two distinct named roots that both have bases have distinct blocks.
  (Extraction, with one set of address-taken locals per function, gives
  each variable one root record.)
* The root of an automatic object that no pointer reaches has a block
  distinct from every other root's. -/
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
when a subscript of an array of a known fixed length lies outside the
array (C17 6.5.6p8, 6.5.2.1p2: no element is designated). -/
def resolve (v : DVal) : List DStep → Option (List RStep)
  | [] => some []
  | .mem c i :: r => (resolve v r).map (RStep.mem c i :: ·)
  | .elem _ len k :: r =>
    if (match len with | some n => decide (0 ≤ v.idx k ∧ v.idx k < n) | none => true) then
      (resolve v r).map (RStep.elem (v.idx k) :: ·)
    else none

/-- The access's syntactic referent, a key: its root and its resolved
path. Two accesses from one root whose paths have the same form designate
the same object exactly when their referents are equal (`*p` and `p[0]`
do not have the same form): a member and an element are objects of their own,
distinct from the other members (6.2.5p20, 6.7.2.1p6) and elements
(6.5.2.1p2) of the same object. Accesses from different roots may
designate one object with different referents (`a[0]` and `*p` after
`p = a`). -/
def Desig.ref (v : DVal) (d : Desig) : Option (DRoot × List RStep) :=
  (resolve v d.path).map (d.root, ·)

/-- The touch `t` matches the access `d` under `v` (the premise of
`classify_sound`; that the semantics' touches match is A2's to prove):
the root's block, the root's offset plus the path's, and the size,
kind of `d` (the touch's opacity taken off, `C.TouchKind.base`: an opaque
touch matches no other, `C.Touch.Same`), and a `repr` flag set only where `d`'s is (`d.repr` is
`C.lvRepr` of the lvalue, which `C.MemberRepr` only clears). Whether `t`
is a write, and its sequencing flags, are not constrained; `Touch.Same`
does not read them. -/
def Desig.At (cs : Array Composite) (v : DVal) (d : Desig) (t : C.Touch) : Prop :=
  ∃ o k, v.base d.root = some (t.blk, o) ∧ pathOff cs v d.path = some k ∧
    (t.off : Int) = o + k ∧ t.size = d.size ∧ (t.repr = true → d.repr = true) ∧ t.kind.base = d.kind

/-- An upper bound (exclusive end) on the bytes, counted from its start,
that a path ending in an access of `size` bytes can reach, when all its
subscripts are of arrays of known fixed lengths; `none` otherwise, even
where one execution's index would fit. -/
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

/-- A certificate that `rest`, ending in an access of `size` bytes, stays
inside one element of `stride` bytes whenever it resolves: `false` also
where it would stay but `pathExt` gives no bound. -/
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

/-! ## Designations of a full expression's lvalues -/

/-- The automatic object `x` read as an rvalue (`x` in `x->m`). -/
def Expr.loadOf? : Expr → Option String
  | .mk (.conv .lvalue (.mk (.var (.local x)) _ _ _) _ _ _) _ _ _ => some x
  | _ => none

/-- The declared length of an array type. -/
def arrLen : QualType → Option Nat
  | .mk (.array _ (.fixed n)) _ _ => some n
  | _ => none

/-- Whether `x` may serve as a `ptr` root: an automatic object whose
address the function never takes (not in `addr`) and that the full
expression does not write (not in `ws`). -/
def ptrRootOk (addr ws : List String) (x : String) : Bool :=
  !addr.contains x && !ws.contains x

mutual
/-- The root and path of the lvalue `e`, the access at position `pos`:
a variable, a member of an lvalue that has one, or `*q`
(`Expr.ptrDesig`). Any other lvalue (a bit-field, a part of a complex
object) has none. -/
def Expr.desigPath (addr ws : List String) (pos : List Nat) : Expr → Option (DRoot × List DStep)
  | .mk (.var (.local x)) _ _ _ => some (.named (!addr.contains x) true x, [])
  | .mk (.var (.global x _)) _ _ _ => some (.named false false x, [])
  | .mk (.member e c i) _ _ _ =>
    (Expr.desigPath addr ws pos e).map fun rp => (rp.1, rp.2 ++ [.mem c i])
  | .mk (.deref q _) _ _ _ => some (Expr.ptrDesig addr ws pos q)
  | _ => none
  termination_by structural x => x

/-- The root and path of `*q`:
* an element of an array lvalue that has a designation (`a[k]`);
* an element through a `ptr` root (`x[k]`);
* the object a `ptr` root points to (`*x`);
* and otherwise the object `q` points to, from an `opaque` root. -/
def Expr.ptrDesig (addr ws : List String) (pos : List Nat) : Expr → DRoot × List DStep
  | .mk (.ptrAdd (.mk (.conv .arrayDecay a _ _ _) _ _ _) _ sz false) _ _ _ =>
    match Expr.desigPath addr ws pos a with
    | some (r, p) => (r, p ++ [.elem sz (arrLen a.ty) (pos, p.length)])
    | none => (.opaque pos, [])
  | .mk (.ptrAdd b _ sz false) _ _ _ =>
    match Expr.loadOf? b with
    | some x => if ptrRootOk addr ws x then (.ptr x, [.elem sz none (pos, 0)]) else (.opaque pos, [])
    | none => (.opaque pos, [])
  | q => match Expr.loadOf? q with
    | some x => if ptrRootOk addr ws x then (.ptr x, []) else (.opaque pos, [])
    | none => (.opaque pos, [])
  termination_by structural x => x
end

/-- The designation of the access lvalue `e` at position `pos`, with the
access size `size` gives its type (`Slice.accessSize`). A `volatile`
access has none. -/
def Expr.desig? (size : QualType → Option Nat) (addr ws : List String) (pos : List Nat) (e : Expr) :
    Option Desig :=
  if e.ty.quals.volatile then none else
  match size e.ty, Expr.desigPath addr ws pos e with
  | some sz, some (r, p) =>
    some { root := r, path := p, size := sz, repr := C.lvRepr e,
           kind := match e.ty.ty with
             | .complex _ => .whole
             | _ => if C.isPartLv e then .part else .plain }
  | _, _ => none

/-! ## The pairs of accesses a full expression compares

The semantics compares the footprint entries of a full expression at
these points: two unsequenced operands as soon as both have entered
theirs (`C.KidsConflict`, `C.Step.exprConflictUB`), and finished
operands in a rule (`C.NoConflict`), and a node's own access against its
operands' (`C.WriteClash`, `C.CompoundNoConflict`). These four compare
footprints, and the enumeration is of the entries in them: every such
entry is made by the rule of one node (`ownTouch`), and lands in the
footprints of the nodes above it. An entry and the memory access need not
coincide: a deferred store's write enters the footprint when the store is
deferred (`C.Red.defer`) and reaches memory later (`C.Red.pendFire`); a
held compound read enters it when the compound completes; and `va_arg`
advances its cursor outside its operand's footprint. The enumeration names an access by the
position of that node (`List Nat`: the indices, in `kids`, of the
operands from the root down). -/

/-- The operands of a node, in the order positions index them: those
`C.kidsOf` gives (the unsequenced ones, or the first of a sequenced
operator), then the remaining operands of a sequenced operator (`&&`,
`||`, the two arms of `?:`, of which one is evaluated, `,`). -/
def kids (n : ExprNode) : List Expr :=
  (C.kidsOf n).getD [] ++ match n with
    | .logAnd _ b | .logOr _ b | .comma _ b => [b]
    | .cond _ t e => [t, e]
    | _ => []

/-- Whether the rule of a node may make an access of its own (other than
a size-zero mark, `C.tmpMark`): `some false` when only reads, `some true`
when it may write. A load (`conv .lvalue`), the assignments, increments
and decrements, and the atomic operations do. A member of a structure or
union value adds reads (`C.memberFp`, of a member within the value's
bytes, as `C.Red.memberValAgg` requires) that are already in its
operand's footprint. It matches the rules' footprints only for covered nodes
(`coveredNode`, B2): the atomic operations report their accesses apart
from the footprint, and are not covered. -/
def ownTouch : ExprNode → Option Bool
  | .conv .lvalue .. => some false
  | .assign .. | .compoundAssign .. | .ptrCompoundAssign .. | .intPtrAddAssign .. | .incDec ..
  | .ptrIncDec .. | .vmPtrCompoundAssign .. | .vmPtrIncDec .. | .atomicLoad .. | .atomicStore ..
  | .atomicExchange .. | .atomicRMW .. | .atomicCompareExchange .. | .compoundLit .. | .stmtExpr .. =>
    some true
  | _ => none

/-- The lvalue a node accesses, for its designation (`Expr.desig?`). -/
def accessLv? : ExprNode → Option Expr
  | .conv .lvalue e _ _ _ => some e
  | .assign l _ | .compoundAssign _ _ l _ _ _ _ _ | .ptrCompoundAssign l _ _ _
  | .intPtrAddAssign l _ _ _ | .incDec _ _ l _ _ _ | .ptrIncDec _ _ l _ => some l
  | _ => none

/-- Whether the accesses of operand `i` of `n` are settled before `n`'s
value is used: a call's designator and arguments (C17 6.5.2.2p10,
`Footprint.settleCall`), and the first operand of a sequenced operator
(`Footprint.settle`). -/
def settles : ExprNode → Nat → Bool
  | .call .., _ => true
  | .logAnd .., 0 | .logOr .., 0 | .comma .., 0 | .cond .., 0 => true
  | _, _ => false

/-- Whether they are settled by a call (`Touch.byCall`): a call's
designator and arguments. -/
def settlesByCall : ExprNode → Nat → Bool
  | .call .., _ => true
  | _, _ => false

/-- An access of a full expression: the position of the node that makes
it, whether it may be a write, and whether it is settled (and by a call)
before the value of the expression it is counted in is used. -/
structure Occ where
  pos : List Nat
  write : Bool
  settled : Bool
  byCall : Bool
  deriving DecidableEq, Repr

theorem sizeOf_builtinKids_lt {b : Builtin} {args : Array Expr} {es : List Expr} {k : Expr}
    (h : C.builtinKids b args = some es) (hk : k ∈ es) : sizeOf k < sizeOf args := by
  have hm : ∀ {k}, k ∈ args.toList → sizeOf k < sizeOf args := fun h =>
    Array.sizeOf_lt_of_mem (Array.mem_toList_iff.mp h)
  unfold C.builtinKids at h
  split at h
  all_goals first
    | (simp only [Option.some.injEq] at h; subst h; exact hm hk)
    | skip
  · rename_i args'
    split at h
    · rename_i a b c hl
      split at h
      · simp only [Option.some.injEq] at h
        subst h
        have : k ∈ args.toList := by
          rw [hl]; simp only [List.mem_cons] at hk ⊢; rcases hk with h | h | h <;> simp_all
        exact hm this
      · cases h
    · cases h
  · split at h
    · simp only [Option.some.injEq] at h; subst h; exact hm hk
    · cases h

theorem sizeOf_kids_lt {n : ExprNode} {ty : QualType} {cat : ValueCat} {loc : SrcPos} {k : Expr}
    (h : k ∈ kids n) : sizeOf k < sizeOf (Expr.mk n ty cat loc) := by
  simp only [Expr.mk.sizeOf_spec]
  unfold kids at h
  simp only [List.mem_append] at h
  rcases h with h | h
  · cases hn : C.kidsOf n with
    | none => simp [hn] at h
    | some es =>
      rw [hn, Option.getD_some] at h
      cases n
      case builtin b args _ _ =>
        have := sizeOf_builtinKids_lt (by simpa [C.kidsOf] using hn) h
        simp only [ExprNode.builtin.sizeOf_spec]; omega
      all_goals (try (cases ‹Bool›))
      all_goals (try (cases ‹Bool›))
      all_goals (try (cases ‹Bool›))
      all_goals
        simp only [C.kidsOf, Option.some.injEq, reduceCtorEq] at hn <;> subst hn <;>
        simp only [List.mem_cons, List.not_mem_nil, or_false,
          Array.mem_toList_iff] at h <;>
        simp only [ExprNode.conv.sizeOf_spec, ExprNode.unary.sizeOf_spec, ExprNode.logNot.sizeOf_spec,
          ExprNode.deref.sizeOf_spec, ExprNode.addrOf.sizeOf_spec, ExprNode.member.sizeOf_spec,
          ExprNode.incDec.sizeOf_spec, ExprNode.ptrIncDec.sizeOf_spec, ExprNode.arith.sizeOf_spec,
          ExprNode.cmp.sizeOf_spec, ExprNode.ptrAdd.sizeOf_spec, ExprNode.ptrDiff.sizeOf_spec,
          ExprNode.assign.sizeOf_spec, ExprNode.compoundAssign.sizeOf_spec,
          ExprNode.ptrCompoundAssign.sizeOf_spec, ExprNode.intPtrAddAssign.sizeOf_spec,
          ExprNode.logAnd.sizeOf_spec, ExprNode.logOr.sizeOf_spec, ExprNode.cond.sizeOf_spec,
          ExprNode.comma.sizeOf_spec, ExprNode.vlaBoundExpr.sizeOf_spec, ExprNode.complexPart.sizeOf_spec,
          ExprNode.vaArg.sizeOf_spec, ExprNode.bitField.sizeOf_spec, ExprNode.atomicLoad.sizeOf_spec,
          ExprNode.atomicStore.sizeOf_spec, ExprNode.atomicExchange.sizeOf_spec,
          ExprNode.atomicRMW.sizeOf_spec, ExprNode.atomicCompareExchange.sizeOf_spec,
          ExprNode.call.sizeOf_spec]
      all_goals first
        | (rcases h with h | h | h <;> subst h <;> omega)
        | (rcases h with h | h <;> subst h <;> omega)
        | (subst h; omega)
        | (rcases h with h | h
           · subst h; omega
           · have := Array.sizeOf_lt_of_mem h; omega)
  · cases n <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at h <;>
      simp only [ExprNode.logAnd.sizeOf_spec, ExprNode.logOr.sizeOf_spec, ExprNode.cond.sizeOf_spec,
        ExprNode.comma.sizeOf_spec]
    all_goals first
      | (rcases h with h | h <;> subst h <;> omega)
      | (subst h; omega)

/-- The accesses of `e`, from its root. -/
def occs : Expr → List Occ
  | .mk n ty cat loc =>
    (match ownTouch n with
      | some w => [⟨[], w, false, false⟩]
      | none => []) ++
    ((kids n).attach.zipIdx.flatMap fun ⟨⟨k, hk⟩, i⟩ =>
      have := sizeOf_kids_lt (ty := ty) (cat := cat) (loc := loc) hk
      (occs k).map fun o =>
        { o with pos := i :: o.pos, settled := o.settled || settles n i,
                 byCall := o.byCall || settlesByCall n i })
  termination_by e => sizeOf e
  decreasing_by exact this

/-- `o`, an access of operand `i` of `n`, counted from `n`. -/
def Occ.up (n : ExprNode) (i : Nat) (o : Occ) : Occ :=
  { o with pos := i :: o.pos, settled := o.settled || settles n i,
           byCall := o.byCall || settlesByCall n i }

/-- Whether the enumeration pairs `n`'s own access with `o`, an access of
one of its unsequenced operands counted from `n`: a write that is not
settled, for a load (`C.WriteClash`); for a node that may write, a write
not settled by a call, which covers both its store's check
(`C.WriteClash`, which skips writes settled by any sequence point) and
the read of a compound assignment (`C.CompoundNoConflict`, which skips
only those settled by a call), conservatively for the store. -/
def ownMeets (n : ExprNode) (o : Occ) : Bool :=
  o.write && match ownTouch n with
    | some false => !o.settled
    | some true => !o.byCall
    | none => false

/-- The candidate pairs of accesses of `e` that the semantics may compare,
by their positions from the root of `e`:
* an access of one unsequenced operand with an access of another, one of
  them possibly a write (`C.NoConflict`);
* the node's own access with an access of an unsequenced operand
  (`ownMeets`);
* and the pairs within each operand. -/
def pairs : Expr → List (List Nat × List Nat)
  | .mk n ty cat loc =>
    let nk := ((C.kidsOf n).getD []).length
    let ops := (kids n).attach.zipIdx.map fun ⟨⟨k, _⟩, i⟩ => (i, (occs k).map (Occ.up n i))
    let uns := ops.filter (·.1 < nk)
    (uns.flatMap fun (i, os) => uns.flatMap fun (j, os') =>
      if i < j then
        os.flatMap fun o => (os'.filter fun o' => o.write || o'.write).map fun o' => (o.pos, o'.pos)
      else []) ++
    (if (ownTouch n).isSome then
      uns.flatMap fun (_, os) => (os.filter (ownMeets n)).map fun o => ([], o.pos)
    else []) ++
    ((kids n).attach.zipIdx.flatMap fun ⟨⟨k, hk⟩, i⟩ =>
      have := sizeOf_kids_lt (ty := ty) (cat := cat) (loc := loc) hk
      (pairs k).map fun (a, b) => (i :: a, i :: b))
  termination_by e => sizeOf e
  decreasing_by exact this

/-- The node at position `pos` of `e`. -/
def nodeAt : Expr → List Nat → Option Expr
  | e, [] => some e
  | .mk n _ _ _, i :: pos => match (kids n)[i]? with
    | some k => nodeAt k pos
    | none => none

/-- The automatic objects the full expression `e` writes by name: the
left operands `x` of its assignments, increments and decrements (for
`Expr.ptrDesig`'s `ws`). -/
def Expr.writtenLocals : Expr → List String
  | .mk n ty cat loc =>
    (match ownTouch n, accessLv? n with
      | some true, some (.mk (.var (.local x)) _ _ _) => [x]
      | _, _ => []) ++
    ((kids n).attach.flatMap fun ⟨k, hk⟩ =>
      have := sizeOf_kids_lt (ty := ty) (cat := cat) (loc := loc) hk
      Expr.writtenLocals k)
  termination_by e => sizeOf e
  decreasing_by exact this

/-- The designation of the access made at position `p` of the full
expression `e` (`accessLv?`, `Expr.desig?`, with the access sizes `size`
gives, `Slice.accessSize`), where `addr` lists the automatic objects
whose address the function takes. -/
def occDesig (size : QualType → Option Nat) (addr : List String) (e : Expr) (p : List Nat) :
    Option Desig :=
  match nodeAt e p with
  | some (.mk n _ _ _) => (accessLv? n).bind (Expr.desig? size addr (Expr.writtenLocals e) p)
  | none => none

/-- Whether the rule check covers the node: not a compound literal, a
statement expression, a bit-field designator (whose access is made by
the node above it, `C.Red.bfLoad`), a node that only a variably modified
type has (`C.vmKids`, `vlaBoundExpr`), a builtin or an atomic operation
(whose operands or accesses the semantics treats otherwise), and not an
access through a `volatile` lvalue (`C.VolStep`). Nodes over variably
modified types that the semantics evaluates as others (a `sizeof` the
frontend computed, a fixed-stride difference) are covered. -/
def coveredNode : ExprNode → Bool
  | .compoundLit .. | .stmtExpr .. | .bitField .. | .vlaSizeof .. | .vlaBoundExpr .. | .vmPtrAdd .. | .vmPtrDiff ..
  | .vmPtrCompoundAssign .. | .vmPtrIncDec .. | .builtin .. | .atomicLoad .. | .atomicStore ..
  | .atomicExchange .. | .atomicRMW .. | .atomicCompareExchange .. | .atomicFence .. | .atomicSignalFence .. =>
    false
  | n => match accessLv? n with
    | some l => !l.ty.quals.volatile
    | none => true

/-- Every node of `e` is covered (`coveredNode`). -/
def Expr.covered : Expr → Bool
  | .mk n ty cat loc =>
    coveredNode n && (kids n).attach.all fun ⟨k, hk⟩ =>
      have := sizeOf_kids_lt (ty := ty) (cat := cat) (loc := loc) hk
      Expr.covered k
  termination_by e => sizeOf e
  decreasing_by exact this

/-! ## The states of a full expression's evaluation, and the pairs compared there -/

/-- `t` is the touch `t₀`, possibly settled since (`C.Footprint.settle`,
`C.Footprint.settleCall`): the same access, with its sequencing flags
only raised. -/
def Older (t₀ t : C.Touch) : Prop :=
  t₀.write = t.write ∧ t₀.blk = t.blk ∧ t₀.off = t.off ∧ t₀.size = t.size ∧ t₀.repr = t.repr ∧
    t₀.kind = t.kind ∧ (t₀.settled = true → t.settled = true) ∧ (t₀.byCall = true → t.byCall = true)

/-- The touch `t` is made by the step from the redex `x` to `y`: it is in
what `y` has touched, and no touch of `x` is `t` with its sequencing
flags kept or raised (`Older`). (A new unsettled touch equal to a
settled one of `x` is made.)
A touch equal to one the redex already had is not made again, so equal
touch values from different producers are attributed to the first. That
is enough: the checks (`C.Touch.Same`) and `Desig.At` read only a touch's
value, so any node that really made the value is a witness with the same
verdict, and no check counts how often a value occurs. -/
def Made (x y : C.RExpr) (t : C.Touch) : Prop :=
  t ∈ y.touched ∧ ¬ ∃ t₀ ∈ x.touched, Older t₀ t

/-- The runtime expression `r` is a state of the source node `k`'s
evaluation, as far as its root shows: `k` itself not yet evaluated, or
`k`'s operator. -/
def NodeOf (k : Expr) : C.RExpr → Prop
  | .src e => e = k
  | .op n _ _ | .seqd n _ _ _ => ∃ ty cat loc, k = .mk n ty cat loc
  | _ => True

/-- `C.Plug` (`ret = false`) or `C.PlugRet` (`ret = true`, settling the
first operands of the sequenced operators on the path) at the position
`P` of the source `e`: the path from the root of the state `r` to the
redex `x` follows the operands of the source nodes, each state of the
path being of its node (`NodeOf` at the redex). The chosen arm of a
`?:` is not recorded in its state; a path through the other arm fits only
where the two arms have the same nodes along it, and there the
occurrences, designations and classes of the two arms are the same, so
a touch attributed to either changes no verdict
(`UnionAdmitTests.ua_twin_arms`). -/
inductive PlugAt (ret : Bool) : Expr → C.RExpr → List Nat → C.RExpr → C.RExpr → C.RExpr → Prop
  | here {k x y} : NodeOf k x → PlugAt ret k x [] x y y
  | kid {n ty' cat loc ty ks i a k₀ P x y k'} : (kids n)[i]? = some a → ks[i]? = some k₀ →
      PlugAt ret a k₀ P x y k' →
      PlugAt ret (.mk n ty' cat loc) (.op n ty ks) (i :: P) x y (.op n ty (ks.set i k'))
  | seqd {n ty' cat loc ty fp j b e₀ P x y e'} : (kids n)[j]? = some b → 0 < j →
      PlugAt ret b e₀ P x y e' →
      PlugAt ret (.mk n ty' cat loc) (.seqd n ty fp e₀) (j :: P) x y
        (.seqd n ty (if ret then fp.settleCall else fp) e')
  | pend {k st e₀ P x y e'} : PlugAt ret k e₀ P x y e' → PlugAt ret k (.pend st e₀) P x y (.pend st e')

/-- The runtime expressions the evaluation of a covered full expression
`e` (`Expr.covered`) may pass through in its own activation, with context
`X`, and which
nodes made each touch so far (`H p t`: the node at position `p` made `t`,
`Made`). It over-approximates: it forgets the memory between steps, the
guards of the call rules, and `C.Step.exprStep`'s requirement that no
conflict (`C.ExprConflict`) hold before the step.
* a step of a redex at an evaluable position (`C.Step.exprStep`, by
  `C.PlugRed`), which makes the touches `Made` gives, at each position
  of the redex (`PlugAt`, with `ret` for a builtin; more than one only
  through the arm of a `?:` that is not evaluated, where it has the
  same nodes);
* the start of a call, whose node becomes a hole holding its operands'
  footprints (`C.Step.call`);
* a call's return into the hole (`C.Step.retInternal`, `C.Step.extRet`).

The callee runs in another activation; its accesses are in no footprint
of `e` (C17 6.5.2.2p10), and the relation abstracts the suspension of the
call and the return stack. Steps of nodes that are not covered
(`C.Step.vol`, the atomic and statement-expression steps) have no
constructor: the relation is meant for covered expressions. -/
inductive ExprReachH (X : C.Ctx) (e : Expr) : C.RExpr → (List Nat → C.Touch → Prop) → Prop
  | start : ExprReachH X e (.src e) fun _ _ => False
  | red {r x y r' m m' H} : ExprReachH X e r H → C.PlugRed r x y r' → C.Red X x m y m' →
      ExprReachH X e r' fun p t => H p t ∨ (PlugAt x.isBuiltin e r p x y r' ∧ Made x y t)
  | call {r f args fty gen ty kids vs fps r' H} : ExprReachH X e r H →
      C.Plug r (.op (.call f args fty gen) ty kids) (.hole fps.flatten) r' →
      C.valsOf kids = some (vs, fps) → ExprReachH X e r' H
  | ret {r fp v r' H} : ExprReachH X e r H → C.PlugRet r (.hole fp) (.val v fp.settleCall) r' →
      ExprReachH X e r' H

/-- By the history `H`, the node at position `p` made a touch with the
data of `t` (`Older`), whose sequencing flags may since have been raised:
`t` itself, or a settled form of it. -/
def ProducedAt (H : List Nat → C.Touch → Prop) (p : List Nat) (t : C.Touch) : Prop :=
  ∃ t₀, H p t₀ ∧ Older t₀ t

/-- The node at position `p` of `e` makes accesses (`occs`), and may
write if `t` is a write. -/
def MadeAt (e : Expr) (p : List Nat) (t : C.Touch) : Prop :=
  ∃ o ∈ occs e, o.pos = p ∧ (t.write = true → o.write = true)

/-- The touches `x` and `y` of the operands `i` and `j` of the node at
position `P` of `e` were made (`ProducedAt`) at two positions below
those operands that the enumeration pairs, in either order. -/
def CoversSib (e : Expr) (H : List Nat → C.Touch → Prop) (P : List Nat) (i j : Nat) (x y : C.Touch) :
    Prop :=
  ∃ p q, ((P ++ i :: p, P ++ j :: q) ∈ pairs e ∨ (P ++ j :: q, P ++ i :: p) ∈ pairs e) ∧
    ProducedAt H (P ++ i :: p) x ∧ ProducedAt H (P ++ j :: q) y ∧
    MadeAt e (P ++ i :: p) x ∧ MadeAt e (P ++ j :: q) y

/-- The touch `x` of the operand `i` of the node at position `P` of `e`
was made at a position below that operand which the enumeration pairs
with the node's own access `t`. -/
def CoversOwn (e : Expr) (H : List Nat → C.Touch → Prop) (P : List Nat) (i : Nat) (t x : C.Touch) :
    Prop :=
  ∃ q, (P, P ++ i :: q) ∈ pairs e ∧ ProducedAt H (P ++ i :: q) x ∧ MadeAt e P t ∧
    MadeAt e (P ++ i :: q) x

/-- B1's conclusion: under the one valuation `v` of an execution, every
touch of positive size that the history `H` has produced at a position
(`ProducedAt`) where the access has a designation (`occDesig`, with
sizes from `size`, gives one) matches that designation (`Desig.At`,
with the composites `cs`); it says nothing of touches at positions
without one. With `CoversSib`, `CoversOwn` and `classify_sound`, it
relates a compared pair of touches to the class of a pair the
enumeration lists, given, for each touch, that it has positive size,
that its position has an extracted designation (`occDesig` gives one),
and producer evidence for it at its own position of the pair
(`ProducedAt` there: the same touch value under another position, an
operand's, does not count); `classify_sound` also needs both touches
not opaque (`C.TouchKind.isOpaque`), `DVal.Wf` of
`v` and both referents to resolve (`resolve`). A node's own touch
that its step's conflict check refuses never enters `H`, so it needs
its agreement from elsewhere. -/
def Agrees (cs : Array Composite) (size : QualType → Option Nat) (addr : List String) (e : Expr)
    (H : List Nat → C.Touch → Prop) (v : DVal) : Prop :=
  ∀ p t d, ProducedAt H p t → 0 < t.size → occDesig size addr e p = some d → Desig.At cs v d t

end VerifiedCC.Frontend.Slice
