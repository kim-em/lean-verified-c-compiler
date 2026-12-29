/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Progress.Flags
import VerifiedCC.Proof.Progress.VlaStore
import VerifiedCCSpec.Frontend.Scoped
import VerifiedCC.Proof.CStep.Mem
import VerifiedCC.Proof.CStep.Plug
import VerifiedCC.Proof.StmtExprView
import VerifiedCC.Proof.CStep.RetMem

/-!
# The progress invariant

The invariant of the reachable states of `C.openLTS` for units of the
first slice (`SInv`), from which `C.progress` follows:

* **expressions** (`GE`, on source expressions; `GR`, on runtime ones):
  every local named is bound in the activation, every global resolves,
  every node is one of the slice (`NodeInSlice`), a call, or a
  structure or union node with no step undefined (`AggOK`), and every
  operand, evaluated or not, is too; the current full expression has no
  call hole and each suspended one exactly one (`RExpr.holes`); a full
  expression whose value is used, not discarded, is not a designator
  (`NotLv`); the operands of a volatile access (`VolOK`) evaluate to a
  designator and, for an assignment, a value (`VolKids`: `IsLv`,
  `NotLv`), the shape `VolStep` and `Step.volUB` ask; `NodeOK` admits
  volatile scalar loads and assignments (`VolOK`), whose steps are
  `Step.vol` and `Step.volUB`, but not volatile read-modify-writes
  (iii-3);
* **statements** (`GoodS`), **continuations** (`GoodK`) and **expression
  contexts** (`GoodC`): the typing facts of `Typed`, scoping (`scS`)
  with the names in scope `B`, block names fresh for `B`, and the globals
  used by the unit, and every `goto` names a label of the function body;
  each `endBlock` of a continuation binds its names to its blocks, and
  the outermost is the parameters' block, with the variadic areas of a
  variadic definition (`GoodK` of `.stop` is false:
  a statement state reaches `.stop` only as the end of a `null` body,
  which `SInv` allows on its own), the base `keptPart` builds on;
* **activations** (`ActOK`): every bound local's block exists, with the
  size of the local's type; the activation runs a definition of its unit
  (`defn`), and distinct locals have distinct blocks (`inj`);
* **memory** (`C.MInv`) and **scopes** (`ScopesOK`): the blocks the
  activations will free are distinct, alive, and the units'.

The parts with typing facts take the flags `F : Flags` of the units'
typing (`SInvAt F`, `GoodSAt F`, `GoodKAt F`, `GoodCAt F`, `GoodStepAt F`,
`UnitsAt F`, ...; `SInv` is `SInvAt {}`): at `F.fl = true` they are
`TypedAt true`'s, with floating expressions, controlling expressions,
returns and initialisation stores. The expression facts (`GE`, `GR`,
`NodeOK`) and the returning state's clause take none of these flags
(`GE` and `GR` are `GEAt` and `GRAt` at `bf := false`, which admit no
bit-field designator; at `bf := true` they admit one, as an operand only
as that of its access, *Bit-field designators* below, BF-4b-ii-b): `GE` has the
floating constants (`GEAt.floatConst`), `NodeOK` the calls whose
arguments and result are not excluded from the ABI boundary (`noAbiTy`
is `false`), and a returning state's result type is not excluded
either, at both flags. So `SInv` alone does not say a state has no
floating value: a `.ret` state of a `double` function with the memory's
facts has it; what rules floats out at `false` is its reachability from
units with `UnitsAt ⟨false, vo, false, am, mem⟩`. The steps keep it at either flag
`fl` and `am`, and at either flag `va`, at `vo = false` and `am = false` when `va` (`SInvAt.step`); for units with `UnitsAt ⟨fl, vo, va, am, mem⟩`, a state with it, the
jump invariant (`JInv`), the result invariant (`RInv`) and, at `va`, the
locals' shape (`StateShape`) is final, undefined behaviour, an
environment violation, a fault or a trap, or has a step
(`SInvAt.progress`).

Owner: lane A.
-/

namespace VerifiedCC.Proof.Progress

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.C VerifiedCC.Frontend VerifiedCC.Proof.CStep

variable {bf : Bool}

/-! ### Expressions -/

/-- A structure or union node that `AggNodeIn` covers whatever its
operands, with the unit's table `cs`: the lvalue conversion of a
structure or union without volatile parts, and its assignment, of a
known padding layout (`LaidOut`); with every operand evaluated and no
`Red` step, each is undefined (`Step.exprAggUB`, `aggOK_in`). -/
def AggOK (T : Target) (cs : Array Composite) (es : Array EnumInfo) : ExprNode → QualType → Prop
  | .conv .lvalue e _ _ _, _ => e.ty.quals.volatile = false ∧ ¬ VolIn cs e.ty ∧ (∃ c, e.ty.ty = .composite c) ∧
      (objSize T cs es e.ty.ty).isSome
  | .assign l _, _ => (∃ c, l.ty.ty = .composite c) ∧ (objSize T cs es l.ty.ty).isSome ∧
      l.ty.quals.volatile = false ∧ ¬ VolIn cs l.ty ∧ LaidOut T cs es l.ty.ty
  | _, _ => False

theorem aggOK_in {T : Target} {es : Array LeanCFrontend.Ast.EnumInfo} {cs : Array Composite} {n : ExprNode} {ty : QualType} (h : AggOK T cs es n ty)
    (kids : List RExpr) : AggNodeIn T cs es n ty kids := by
  unfold AggOK at h
  split at h
  · exact h
  · exact ⟨h.1, h.2.1, .inl h.2.2⟩
  · exact h.elim

/-- A volatile access of a scalar: the lvalue conversion of a
volatile-qualified lvalue, or a simple assignment to one, of the
lvalue's slice type, at a type with an access (`accessOf`) that is not
complex (`VolRedex`). The node's type and the lvalue's have one slice
type (`Slice.QualType.sliceV?`), and are not compared as `CType`s: at
`vol := true`, `Typed.node'`'s `.conv .lvalue` and `.assign` arms ask
the lvalue for a slice type (`isScalar`) and compare `sliceV? ty` with
`tyOf e` (`tyOf l`), and a pointer's pointee may keep a typedef
spelling in one and not the other. The rules read and write at the
lvalue's type only (`VolStep`). -/
def VolOK (T : Target) (es : Array EnumInfo) : ExprNode → QualType → Prop
  | .conv .lvalue e _ _ _, ty =>
      e.ty.quals.volatile = true ∧ (∃ τ, Slice.QualType.sliceV? es ty = some τ ∧ Slice.QualType.sliceV? es e.ty = some τ) ∧
        (accessOf T es e.ty).isSome ∧ ¬ IsCplx T e.ty.ty
  | .assign l _, ty =>
      l.ty.quals.volatile = true ∧ (∃ τ, Slice.QualType.sliceV? es ty = some τ ∧ Slice.QualType.sliceV? es l.ty = some τ) ∧
        (accessOf T es l.ty).isSome ∧ ¬ IsCplx T l.ty.ty
  | _, _ => False

theorem volOK_cases {T : Target} {es : Array EnumInfo} {n : ExprNode} {ty : QualType} (h : VolOK T es n ty) :
    (∃ e cf fe rp, n = .conv .lvalue e cf fe rp) ∨ ∃ l r, n = .assign l r := by
  unfold VolOK at h
  split at h
  · exact .inl ⟨_, _, _, _, rfl⟩
  · exact .inr ⟨_, _, rfl⟩
  · exact h.elim

/-- An atomic operation the progress invariant admits (docs/design/ATOMICS.md,
A5-3; a superset of the forms A5-1 lowers): a load, store or exchange of an object with a lock-free scalar
access (`atomicAccessOf`, volatile or not), a read-modify-write of
`AtomicRMWOpIn` on a non-volatile one (`atomicAccessNV`), or a fence.
Not a compare-exchange, nor GCC's buffer forms. With its operands of
the shape `AtomKids` keeps, evaluated, it is an `AtomicRedex`
(`AtomOK.atomicRedex`); at an evaluable position of a full expression
with no expression conflict and no open read-modify-write
(`rmwOpen = false`), `atomic_step` gives it a step by `Step.atomic`,
`Step.atomicVol`, `Step.atomicUB`, `Step.atomicVolUB` or
`Step.atomicHitUB` (others, such as `Step.atomicUBSome`, may also
apply). -/
def AtomOK (T : Target) (es : Array EnumInfo) : ExprNode → Prop
  | .atomicLoad obj _ false | .atomicStore obj _ _ false | .atomicExchange obj _ _ false =>
      (atomicAccessOf T es obj.ty).isSome
  | .atomicRMW op obj _ _ _ => (atomicAccessNV T es obj.ty).isSome ∧ AtomicRMWOpIn T es obj.ty.ty.nonAtomic op
  | .atomicFence _ | .atomicSignalFence _ => True
  | _ => False

theorem AtomOK.nodeIn {T : Target} {es : Array EnumInfo} {n : ExprNode} (h : AtomOK T es n) : AtomicNodeIn T es n := by
  unfold AtomOK at h
  split at h <;> first | exact h.elim | simp_all [AtomicNodeIn]

/-- A node the semantics has a rule for, or undefinedness for: one of the
slice (`NodeInSlice`, whose redexes are then `RedInSlice`), a call with
no argument or result of a type without an ABI value (`noAbiTy`: a
complex type, or a floating one of no ABI format; whose rules are
`CallStep` and `Step.callUB`, `FltCallOut` being out of the domain),
whose result is no structure or union, or one returned in memory
(`retInMem`: `CallStep.internalMem`, `CallStep.externalMem`; the typing
admits such a call at statement position only, Quake Q5 PR C2-low-1b),
and with a `va_list` class and chunk for each argument past the
call type's parameters (`vaClass`, `chunkOf`: so a call to a variadic definition is not
`VaCallOut` for its trailing arguments' types), `__builtin_trap()` (`Step.trap`), a structure or union node of the
unit's table `cs` (`AggOK`, `Step.exprAggUB`), or a volatile scalar load
or assignment (`VolOK`, `Step.vol` and `Step.volUB`, once its operands
have the shape `VolKids` keeps), or an atomic operation of `AtomOK`'s forms
(which include A5-1's; `Step.atomic` and the others, once its operands
have the shape `AtomKids` keeps). -/
def NodeOK (T : Target) (cs : Array Composite) (es : Array EnumInfo) (n : ExprNode) (ty : QualType) : Prop :=
  NodeInSlice T es n ty ∨
    (∃ f args fty gen, n = .call f args fty gen ∧ (∀ x ∈ args.toList, noAbiTy T x.ty.ty = false) ∧
      (∀ x ∈ args.toList, ∀ c, x.ty.ty ≠ .composite c) ∧ noAbiTy T fty.ret.ty = false ∧
      ((∀ c, fty.ret.ty ≠ .composite c) ∨ retInMem T cs es fty.ret.ty = true) ∧
      ∀ x ∈ args.toList.drop fty.params.length, (vaClass T x.ty.ty).isSome ∧ (chunkOf T #[] x.ty.ty).isSome) ∨
    (∃ nm fe, n = .builtin .trap ⟨[]⟩ nm fe) ∨ AggOK T cs es n ty ∨ VolOK T es n ty ∨ AtomOK T es n

/-- The operands a sequenced operator may evaluate after its first: for
pointer arithmetic on a pointer to a variable length array, the element
size, after the source operands; for a VLA type name, `rest`, after
the bound is set (`Red.vlaBoundL`). -/
def seqRest : ExprNode → List Ast.Expr
  | .logAnd _ b | .logOr _ b | .comma _ b => [b]
  | .cond _ t e => [t, e]
  | .vmPtrAdd _ _ sz _ | .vmPtrDiff _ _ sz | .vmPtrCompoundAssign _ _ sz _ | .vmPtrIncDec _ _ _ sz => [sz]
  | .vlaBoundExpr _ _ r => [r]
  | _ => []

/-- A runtime expression that does not evaluate to a designator: not a
designator, a variable, an indirection, a member access or a compound
literal. -/
def NotLv : RExpr → Prop
  | .loc _ _ => False
  | .src (.mk (.var _) _ _ _) => False
  | .src (.mk (.stringLit _) _ _ _) => False
  | .src (.mk (.deref _ _) _ _ _) => False
  | .op (.deref _ _) _ _ => False
  | .src (.mk (.member _ _ _) _ _ _) => False
  | .op (.member _ _ _) _ _ => False
  | .src (.mk (.complexPart _ _) _ _ _) => False
  | .op (.complexPart _ _) _ _ => False
  | .src (.mk (.compoundLit _ _) _ _ _) => False
  | .op (.compoundLit _ _) _ _ => False
  | .pend _ e => NotLv e
  | .seqd (.compoundLit _ _) _ _ _ => False
  -- A type name's bound before its `rest` (an rvalue; conservatively,
  -- as the node is outside the slice, `slice.vla`).
  | .src (.mk (.vlaBoundExpr ..) _ _ _) => False
  | .op (.vlaBoundExpr ..) _ _ => False
  | .seqd (.vlaBoundExpr ..) _ _ _ => False
  | _ => True

/-! ### The operands of a volatile access (iii-2b-0)

`VolStep` and `Step.volUB` apply to a volatile access only once its
lvalue operand is a designator (`.loc`) and, for an assignment, its
right operand a value (`VolRedex`): unlike an access of the slice
(`RedInSlice`, `Step.exprUB`), one whose evaluated operands have another
shape has no rule. `GE` and `GR` therefore ask of a volatile access
(`VolOK`) that its lvalue operand evaluates only to a designator
(`IsLv`) and an assignment's right operand never to one (`NotLv`):
`VolKids`. -/

/-- A source expression that evaluates only to a designator, or goes
wrong: a variable, a string literal, an indirection, or a member or
complex part of one. -/
inductive LvSrc : Ast.Expr → Prop
  | var {v ty cat loc} : LvSrc (.mk (.var v) ty cat loc)
  | stringLit {s ty cat loc} : LvSrc (.mk (.stringLit s) ty cat loc)
  | deref {e sb ty cat loc} : LvSrc (.mk (.deref e sb) ty cat loc)
  | member {e c i ty cat loc} : LvSrc e → LvSrc (.mk (.member e c i) ty cat loc)
  | complexPart {im e ty cat loc} : LvSrc e → LvSrc (.mk (.complexPart im e) ty cat loc)

/-- A runtime expression that evaluates only to a designator, or goes
wrong (`red_isLv`, `IsLv.done`). -/
inductive IsLv : RExpr → Prop
  | loc {p fp} : IsLv (.loc p fp)
  | src {e} : LvSrc e → IsLv (.src e)
  | deref {e sb ty kids} : IsLv (.op (.deref e sb) ty kids)
  | member {e c i ty k} : IsLv k → IsLv (.op (.member e c i) ty [k])
  | complexPart {im e ty k} : IsLv k → IsLv (.op (.complexPart im e) ty [k])
  | pend {st r} : IsLv r → IsLv (.pend st r)

/-- The operands of a volatile access (`VolOK`): its lvalue's evaluates
only to a designator (`IsLv`), an assignment's right operand never to
one (`NotLv`). -/
def VolKids : ExprNode → List RExpr → Prop
  | .conv .lvalue _ _ _ _, [k] => IsLv k
  | .assign _ _, [l, r] => IsLv l ∧ NotLv r
  | _, _ => False

theorem IsLv.done {k : RExpr} (h : IsLv k) (hd : k.done.isSome) : ∃ p fp, k = .loc p fp := by
  cases h <;> simp_all [RExpr.done]

theorem IsLv.of_pend {st} {r : RExpr} (h : IsLv (.pend st r)) : IsLv r := by
  cases h; assumption

/-- The operands of a volatile access keep their shape when one of them
steps. -/
theorem VolKids.set {n : ExprNode} {kids : List RExpr} {i : Nat} {k k' : RExpr} (h : VolKids n kids)
    (hi : kids[i]? = some k) (hl : IsLv k → IsLv k') (hn : NotLv k → NotLv k') : VolKids n (kids.set i k') := by
  unfold VolKids at h
  split at h
  · cases i with
    | zero => simp at hi; subst hi; simpa [VolKids] using hl h
    | succ i => simp at hi
  · cases i with
    | zero => simp at hi; subst hi; simpa [VolKids] using And.intro (hl h.1) h.2
    | succ i =>
      cases i with
      | zero => simp at hi; subst hi; simpa [VolKids] using And.intro h.1 (hn h.2)
      | succ i => simp at hi
  · exact h.elim

/-! ### The operands of an atomic operation (A5-3)

An atomic operation is an `AtomicRedex` once its operands are
evaluated; its successful rules (`AtomicStep`'s) also ask its object
operand to be a designator and its value operand a value. `GE` and `GR`
ask of an atomic operation (`AtomOK`) that its object operand evaluates
only to a designator (`IsLv`) and its value operand never to one
(`NotLv`): `AtomKids`. -/

/-- The operands of an atomic operation (`AtomOK`). -/
def AtomKids : ExprNode → List RExpr → Prop
  | .atomicLoad _ _ _, [k] => IsLv k
  | .atomicStore .., [l, r] | .atomicExchange .., [l, r] | .atomicRMW .., [l, r] => IsLv l ∧ NotLv r
  | .atomicFence _, [] | .atomicSignalFence _, [] => True
  | _, _ => False

/-- The operands of an atomic operation keep their shape when one of
them steps. -/
theorem AtomKids.set {n : ExprNode} {kids : List RExpr} {i : Nat} {k k' : RExpr} (h : AtomKids n kids)
    (hi : kids[i]? = some k) (hl : IsLv k → IsLv k') (hn : NotLv k → NotLv k') : AtomKids n (kids.set i k') := by
  unfold AtomKids at h
  split at h
  · cases i with
    | zero => simp at hi; subst hi; simpa [AtomKids] using hl h
    | succ i => simp at hi
  all_goals first
    | exact h.elim
    | (cases i with
        | zero => simp at hi
        | succ i => simp at hi)
    | (cases i with
        | zero => simp at hi; subst hi; simpa [AtomKids] using And.intro (hl h.1) h.2
        | succ i =>
          cases i with
          | zero => simp at hi; subst hi; simpa [AtomKids] using And.intro h.1 (hn h.2)
          | succ i => simp at hi)

/-! ### A compound assignment's held read (A5-3)

A compound assignment's early read (`Red.compoundRead`) is made only
when what remains of its right operand has no atomic operation
(`RExpr.earlyOk`), and no atomic operation steps while it is held
(`Step.atomic` asks `RExpr.rmwOpen = false`). `GR` keeps the first fact:
a compound assignment node with more than two operands has one of the
shapes the rules give it (`HeldShape`), its held right operand (or
element size) with `earlyOk`. The element size of `+=` on a pointer to a
variable length array, which `Red.vmCompoundStrideHeld` starts after the
read, has `earlyOk` from the node (`VmSzOK`). -/

/-- `+=` or `-=` on a pointer to a variable length array. -/
def VmCompound (n : ExprNode) : Prop := ∃ l i e sub, n = .vmPtrCompoundAssign l i e sub

/-- The element size of pointer arithmetic on a pointer to a variable
length array (`vmStride`) makes no call it cannot give a held read up
for, and evaluates no atomic operation nor builtin other than the
supported `__builtin_alloca`, which counts as a call (`exprEarlyOk`). -/
def VmSzOK (n : ExprNode) : Prop := ∀ sz, vmStride n = some sz → exprEarlyOk true sz = true

/-- The shapes of a compound assignment's operands past its first two:
its read held, with its right operand running or evaluated (`compoundRead`);
for a pointer to a variable length array, its element size started
(`vmCompoundStride`), or started with its read held
(`vmCompoundStrideHeld`). -/
def HeldShape (n : ExprNode) (kids : List RExpr) : Prop :=
  (∃ p f r bs, kids = [.loc p f, r, .val (.agg bs) []] ∧ r.earlyOk true = true) ∨
  (VmCompound n ∧ ∃ k₁ k₂ s, kids = [k₁, k₂, s] ∧ k₁.done.isSome ∧ k₂.done.isSome) ∨
  (VmCompound n ∧ ∃ p f y f₂ bs s, kids = [.loc p f, .val y f₂, .val (.agg bs) [], s] ∧ s.earlyOk true = true)

/-- A compound assignment node has at most two operands, or the shapes
of `HeldShape`. -/
def HeldOK (n : ExprNode) (kids : List RExpr) : Prop :=
  (compoundLhs n).isSome → kids.length ≤ 2 ∨ HeldShape n kids

/-! ### Bit-field designators (BF-4b-ii-b)

A bit-field designator (`.bitField x c i`, docs/design/BITFIELDS.md) has
no access rule of its own. Unevaluated, it unfolds (`Red.unfold`); once
its operand is a designator, `.op (.bitField x c i) bty [.loc p fp]` is
consumed only by the access that takes it (`Red.bfLoad`, `bfAssign`,
`bfAssignIndet`, `bfCompound`, `bfFCompound`, `bfIncDec`; with no step,
`RedUB.bitField`). An invalid settled designator is also undefined by
`RedUB.bitFieldAt` while its access's right operand runs, which progress
does not need. As an operand of a node, the expression invariant at
`bf := true` (`GEAt`, `GRAt`) admits a designator only there: as the
first operand of a load, an assignment, a compound assignment or a
`++`/`--` with the facts `BFRedex` asks of it (`BfAcc`), its other
operands never designators (`BfKids`); as no other operand, and not as a
sequenced operand (`BfSeq`, `GRAt.seqd`). The whole expression may itself
be one; `expr_step` excludes that by its own premise. A pending store
lifted out of the designator's operand (`Red.pendLift`: `liftThrough`
passes `.bitField`) leaves it under the `.pend` until the store fires or
lifts past the access, so `IsBfD` looks through `.pend`. At
`bf := false` (`GE`, `GR`) no designator is admitted at all. -/

/-- A bit-field designator, unevaluated or unfolded, possibly under
pending stores. -/
def IsBfD : RExpr → Prop
  | .src (.mk (.bitField ..) _ _ _) => True
  | .op (.bitField ..) _ _ => True
  | .pend _ r => IsBfD r
  | _ => False

/-- A bit-field designator whose operand is evaluated: no redex of its
own, it is consumed only by its access, of which it is the operand. -/
def BfSettled (r : RExpr) : Prop := ∃ x c i bty p fp, r = .op (.bitField x c i) bty [.loc p fp]

theorem BfSettled.isBfD {r : RExpr} (h : BfSettled r) : IsBfD r := by
  obtain ⟨x, c, i, bty, p, fp, rfl⟩ := h; trivial

/-- The type of a bit-field designator the rules read and write: a
non-volatile integer field (`BFRedex`). -/
def BfDOK (bty : QualType) : Prop := bty.quals.volatile = false ∧ ∃ k, bty.ty = .int k

/-- The facts `BFRedex` asks of an access of a bit-field beyond its
designator's: for a compound assignment, an integer computation of
integer types or the floating one `FltCompoundInSlice` covers; for `++`
and `--`, the integer one. -/
def BfAcc (T : Target) (es : Array EnumInfo) : ExprNode → Prop
  | .conv .lvalue .. | .assign .. => True
  | .compoundAssign op k l _ ct tc fc _ =>
      ((arithIntOf k).isSome ∧ (∃ kl, l.ty.ty = .int kl) ∧ ∃ kc, ct.ty = .int kc) ∨
        FltCompoundInSlice T es op k l.ty.ty ct.ty tc fc
  | .incDec _ _ l k ct _ => (arithIntOf k).isSome ∧ (∃ kl, l.ty.ty = .int kl) ∧ ∃ kc, ct.ty = .int kc
  | _ => False

/-- The operand list of a node is of the shape of an access of a
bit-field: one operand for a load or a `++`/`--`; two for an assignment
or a compound assignment, the second never evaluating to a designator
(`NotLv`); for any other node, never. -/
def BfShape : ExprNode → List RExpr → Prop
  | .conv .lvalue .., [_] | .incDec .., [_] => True
  | .assign .., [_, r] | .compoundAssign .., [_, r] => NotLv r
  | _, _ => False

/-- If the first of a node's operands is a bit-field designator, the node
is an access of `BfAcc`'s with operands of `BfShape`'s; no later operand
is a bit-field designator. -/
def BfKids (T : Target) (es : Array EnumInfo) (n : ExprNode) : List RExpr → Prop
  | [] => True
  | k :: ks => (IsBfD k → BfAcc T es n ∧ BfShape n (k :: ks)) ∧ ∀ k' ∈ ks, ¬ IsBfD k'

/-- No sequenced operand of a node is a bit-field designator. -/
def BfSeq (n : ExprNode) : Prop := ∀ e ∈ seqRest n, ¬ IsBfD (.src e)

/-- A list with no bit-field designator places none. -/
theorem BfKids.of_none {T : Target} {es : Array EnumInfo} {n : ExprNode} :
    ∀ {kids : List RExpr}, (∀ k ∈ kids, ¬ IsBfD k) → BfKids T es n kids
  | [], _ => trivial
  | k :: ks, h => ⟨fun hk => (h k (by simp) hk).elim, fun k' hk' => h k' (by simp [hk'])⟩

/-- The operands of `BfKids` past the first are no bit-field designators. -/
theorem BfKids.tail {T : Target} {es : Array EnumInfo} {n : ExprNode} {k : RExpr} {ks : List RExpr}
    (h : BfKids T es n (k :: ks)) : ∀ k' ∈ ks, ¬ IsBfD k' := h.2

/-- An operand of `BfKids` that is a bit-field designator is the first,
of an access. -/
theorem BfKids.mem {T : Target} {es : Array EnumInfo} {n : ExprNode} {kids : List RExpr} {i : Nat} {k : RExpr}
    (h : BfKids T es n kids) (hi : kids[i]? = some k) (hk : IsBfD k) :
    i = 0 ∧ BfAcc T es n ∧ BfShape n kids := by
  match kids, i, hi with
  | k₀ :: ks, 0, hi => simp at hi; subst hi; exact ⟨rfl, h.1 hk⟩
  | k₀ :: ks, i + 1, hi => simp at hi; exact (h.2 k (List.mem_of_getElem? hi) hk).elim

/-- `BfShape` keeps when an operand is replaced by one that is `NotLv`
if the old one was. -/
theorem BfShape.set {n : ExprNode} {kids : List RExpr} {i : Nat} {k k' : RExpr} (h : BfShape n kids)
    (hi : kids[i]? = some k) (hn : NotLv k → NotLv k') : BfShape n (kids.set i k') := by
  unfold BfShape at h
  split at h
  all_goals first
    | exact h.elim
    | (match i, hi with
       | 0, _ => simp [BfShape]
       | _ + 1, hi => simp at hi)
    | (match i, hi with
       | 0, _ => simpa [BfShape] using h
       | 1, hi => simp at hi; subst hi; simpa [BfShape] using hn h
       | _ + 2, hi => simp at hi)

/-- `BfKids` keeps when an operand is replaced by one that is a bit-field
designator only if the old one was, and is `NotLv` if the old one
was. -/
theorem BfKids.set {T : Target} {es : Array EnumInfo} {n : ExprNode} {kids : List RExpr} {i : Nat} {k k' : RExpr}
    (h : BfKids T es n kids) (hi : kids[i]? = some k) (hb : IsBfD k' → IsBfD k) (hn : NotLv k → NotLv k') :
    BfKids T es n (kids.set i k') := by
  match kids, i, hi with
  | k₀ :: ks, 0, hi =>
    simp at hi; subst hi
    exact ⟨fun hk => ⟨(h.1 (hb hk)).1, by simpa using BfShape.set (i := 0) (h.1 (hb hk)).2 rfl hn⟩, h.2⟩
  | k₀ :: ks, i + 1, hi =>
    simp at hi
    refine ⟨fun hk => ⟨(h.1 hk).1, by simpa using BfShape.set (i := i + 1) (h.1 hk).2 (by simpa using hi) hn⟩, ?_⟩
    intro k₁ hk₁ hbd
    rcases List.mem_or_eq_of_mem_set hk₁ with hk₁ | rfl
    · exact h.2 k₁ hk₁ hbd
    · exact h.2 k (List.mem_of_getElem? hi) (hb hbd)

theorem BfShape.length_le {n : ExprNode} {ks : List RExpr} (h : BfShape n ks) : ks.length ≤ 2 := by
  unfold BfShape at h; split at h <;> simp_all

/-- No operand of a list of more than two is a bit-field designator. -/
theorem BfKids.all_of_long {T : Target} {es : Array EnumInfo} {n : ExprNode} {ks : List RExpr}
    (h : BfKids T es n ks) (hl : 2 < ks.length) : ∀ k ∈ ks, ¬ IsBfD k := by
  match ks, h with
  | k :: ks, h =>
    intro k' hk' hb
    rcases List.mem_cons.1 hk' with rfl | hk'
    · have := (h.1 hb).2.length_le; omega
    · exact h.2 k' hk' hb
  | [], _ => simp

/-- Under `BfKids`, no operand of a node that is not of `BfAcc` is a
bit-field designator. -/
theorem BfKids.all_of_notAcc {T : Target} {es : Array EnumInfo} {n : ExprNode} {ks : List RExpr}
    (h : BfKids T es n ks) (hn : ¬ BfAcc T es n) : ∀ k ∈ ks, ¬ IsBfD k := by
  match ks, h with
  | k :: ks, h =>
    intro k' hk' hb
    rcases List.mem_cons.1 hk' with rfl | hk'
    · exact hn (h.1 hb).1
    · exact h.2 k' hk' hb
  | [], _ => simp

theorem not_bfd_val {v : Val} {fp : Footprint} : ¬ IsBfD (.val v fp) := fun h => h
theorem not_bfd_loc {p : Ptr} {fp : Footprint} : ¬ IsBfD (.loc p fp) := fun h => h
theorem not_bfd_hole {fp : Footprint} : ¬ IsBfD (.hole fp) := fun h => h
theorem not_bfd_seqd {n ty fp r} : ¬ IsBfD (.seqd n ty fp r) := fun h => h
theorem not_bfd_of_done {k : RExpr} (h : k.done.isSome) : ¬ IsBfD k := by
  cases k <;> simp_all [RExpr.done, IsBfD]
theorem nob_nil : ∀ k ∈ ([] : List RExpr), ¬ IsBfD k := by simp
theorem nob_cons {k : RExpr} {ks : List RExpr} (h : ¬ IsBfD k) (hs : ∀ k ∈ ks, ¬ IsBfD k) : ∀ k' ∈ k :: ks, ¬ IsBfD k' := by
  intro k' hk'; rcases List.mem_cons.1 hk' with rfl | hk'
  · exact h
  · exact hs k' hk'
theorem nob_map_src {xs : List Ast.Expr} (h : ∀ e ∈ xs, ¬ IsBfD (.src e)) : ∀ k ∈ xs.map RExpr.src, ¬ IsBfD k := by
  intro k hk; obtain ⟨e, he, rfl⟩ := List.mem_map.1 hk; exact h e he

/-- The default proofs of `GE.node'`'s and `GRAt.op`'s premises on atomic
operands, element sizes and held reads: by the node's shape, or from the
context (a premise of the same node, kept); and of the premises on
bit-field designators at `bf := false` (`bf_kids_tac`). -/
macro "atom_kids_tac" : tactic => `(tactic| first | (intro hv; simp [AtomOK] at hv; done) | assumption)
macro "vm_sz_tac" : tactic => `(tactic| first | (intro _ h; simp [vmStride] at h; done) | assumption)
macro "held_tac" : tactic =>
  `(tactic| first | (intro h; simp [compoundLhs] at h; done) | (intro _; simp; done) | assumption)
macro "bf_kids_tac" : tactic => `(tactic| first | (intro _; simp [BfKids, BfSeq, IsBfD, seqRest]; done) | (intro _ h; simp [IsBfD] at h; done) | exact fun h => nomatch h | assumption)

/-- A source expression every part of which has a rule: locals bound in
`a`, globals resolved in `a`'s unit, nodes `NodeOK`; at `bf := true`,
bit-field designators, as an operand only that of their accesses
(`bitField`, `BfKids`, `BfSeq`), or the whole expression. -/
inductive GEAt (L : Linked) (a : Act) (bf : Bool) : Ast.Expr → Prop
  | localVar {x ty cat loc} : (a.locals x).isSome → GEAt L a bf (.mk (.var (.local x)) ty cat loc)
  | globalVar {s ty cat loc} : (L.resolve a.unit s).isSome → GEAt L a bf (.mk (.var (.global s)) ty cat loc)
  /-- A string literal of `a`'s unit (`Red.stringLit`). -/
  | stringLit {s ty cat loc} : (L.strBlock a.unit s).isSome → GEAt L a bf (.mk (.stringLit s) ty cat loc)
  | intConst {v ty cat loc} : GEAt L a bf (.mk (.intConst v) ty cat loc)
  /-- A floating constant of a format of the target, whose bits are a
  value of it (`Red.floatConst`). -/
  | floatConst {n ty cat loc fk f v} : ty.ty = .float fk → fltFmt L.target fk = some f → fltConst f n = some v →
      GEAt L a bf (.mk (.floatConst n) ty cat loc)
  | sizeofType {t v e ty cat loc} : GEAt L a bf (.mk (.sizeofType t v e) ty cat loc)
  | alignofType {t v e ty cat loc} : GEAt L a bf (.mk (.alignofType t v e) ty cat loc)
  | node {n ty cat loc es} : kidsOf n = some es → NodeOK L.target (L.comps a.unit) (L.enums a.unit) n ty → (∀ e ∈ es, GEAt L a bf e) →
      (∀ e ∈ seqRest n, GEAt L a bf e) → (VolOK L.target (L.enums a.unit) n ty → VolKids n (es.map .src)) →
      (AtomOK L.target (L.enums a.unit) n → AtomKids n (es.map .src)) → VmSzOK n →
      (hbk : bf = true → BfKids L.target (L.enums a.unit) n (es.map .src) ∧ BfSeq n := by bf_kids_tac) →
      GEAt L a bf (.mk n ty cat loc)
  /-- A node of a variable length array (`vmKids`: `vlaSizeof`, `vmPtrAdd`,
  `vmPtrDiff`, `vmPtrCompoundAssign`, `vmPtrIncDec`; `Red.vmUnfold`): its
  `vmKids` operands (for `vlaSizeof`, its canonical size) and, for the
  four pointer operations, the stride in `seqRest`, started after them
  (`Red.vmStride`, `Red.vmCompoundStride`, `Red.vmCompoundStrideHeld`,
  `Red.vmIncDecStride`), that stride `C.exprEarlyOk true` (`VmSzOK`: no
  atomic operation, builtin or statement expression; ordinary calls
  allowed). No such node is a volatile access (`VolOK`). -/
  | vm {n ty cat loc es} : vmKids n = some es → NodeOK L.target (L.comps a.unit) (L.enums a.unit) n ty →
      (∀ e ∈ es, GEAt L a bf e) → (∀ e ∈ seqRest n, GEAt L a bf e) → VmSzOK n →
      (hbk : bf = true → (∀ e ∈ es, ¬ IsBfD (.src e)) ∧ BfSeq n := by bf_kids_tac) → GEAt L a bf (.mk n ty cat loc)
  /-- A bit-field designator `x.f` at `bf := true` (BF-4b-ii-b): a
  non-volatile integer field (`BfDOK`) of an `x` that evaluates only to
  a designator (`LvSrc`); that `x` is a structure or union with such a
  member is checked by `Typed.bfLvalue` and `BFAt`, not here. As an
  operand, its parent places it (`BfKids`). -/
  | bitField {x c i bty cat loc} : bf = true → BfDOK bty → LvSrc x → GEAt L a bf x →
      GEAt L a bf (.mk (.bitField x c i) bty cat loc)

/-- `GEAt` at `bf := false`: no bit-field designator. -/
abbrev GE (L : Linked) (a : Act) := GEAt L a false

/-- `GEAt.node` at a node that is not a volatile access (`VolOK` is
`False` there, by its definition), or with the operand shape `hv` of
one, which the static facts (`Static.lean`) take from the typing; the
same for an atomic operation's operand shape (`hat`, `AtomKids`) and a
vm node's element size (`hvm`, `VmSzOK`), by default from the node's
shape. -/
theorem GE.node' {L : Linked} {a : Act} {n ty cat loc es} (hk : kidsOf n = some es)
    (hn : NodeOK L.target (L.comps a.unit) (L.enums a.unit) n ty) (hes : ∀ e ∈ es, GE L a e) (hseq : ∀ e ∈ seqRest n, GE L a e)
    (hv : VolOK L.target (L.enums a.unit) n ty → VolKids n (es.map .src) := by intro hv; simp [VolOK] at hv)
    (hat : AtomOK L.target (L.enums a.unit) n → AtomKids n (es.map .src) := by atom_kids_tac)
    (hvm : VmSzOK n := by vm_sz_tac) :
    GE L a (.mk n ty cat loc) :=
  .node hk hn hes hseq hv hat hvm

/-- A runtime expression every part of which has a rule; at
`bf := true`, with bit-field designators, as an operand only that of
their accesses (`bfd`, `BfKids`, `BfSeq`), or the whole expression. -/
inductive GRAt (L : Linked) (a : Act) (bf : Bool) : RExpr → Prop
  | src {e} : GEAt L a bf e → GRAt L a bf (.src e)
  | val {v fp} : GRAt L a bf (.val v fp)
  | loc {p fp} : GRAt L a bf (.loc p fp)
  | hole {fp} : GRAt L a bf (.hole fp)
  | op {n ty kids} : NodeOK L.target (L.comps a.unit) (L.enums a.unit) n ty → (∀ e ∈ seqRest n, GEAt L a bf e) →
      (∀ k ∈ kids, GRAt L a bf k) →
      (∀ nm fe, n = .builtin .trap ⟨[]⟩ nm fe → kids = []) → (VolOK L.target (L.enums a.unit) n ty → VolKids n kids) →
      (hat : AtomOK L.target (L.enums a.unit) n → AtomKids n kids := by atom_kids_tac) →
      (hvm : VmSzOK n := by vm_sz_tac) → (hho : HeldOK n kids := by held_tac) →
      (hbk : bf = true → BfKids L.target (L.enums a.unit) n kids ∧ BfSeq n := by bf_kids_tac) →
      GRAt L a bf (.op n ty kids)
  /-- A sequenced operator's remaining operand; not a compound literal's
  store being evaluated (`Red.litPick`), whose literal has no rule here;
  not a bit-field designator. -/
  | seqd {n ty fp r} : (∀ x st, n ≠ .compoundLit x st) → GRAt L a bf r →
      (hbs : bf = true → ¬ IsBfD r := by bf_kids_tac) → GRAt L a bf (.seqd n ty fp r)
  | pend {st r} : GRAt L a bf r → GRAt L a bf (.pend st r)
  /-- A bit-field designator unfolded (`Red.unfold`), at `bf := true`:
  its operand evaluates only to a designator (`IsLv`). -/
  | bfd {x c i bty k} : bf = true → BfDOK bty → IsLv k → GRAt L a bf k → GRAt L a bf (.op (.bitField x c i) bty [k])

/-- `GRAt` at `bf := false`: no bit-field designator. -/
abbrev GR (L : Linked) (a : Act) := GRAt L a false


/-! ### Statements, continuations and expression contexts -/

/-- The runtime expressions of the expression `E` of a statement
expression at statement position (`Stmt.voidStmtExpr?`), from its start
until its statement expression starts (`Step.stmtExprS`): the node
itself; under the conversion to `void`, that node unfolded; for glibc's
comma, the comma unfolded, its left operand (`(void) sizeof(...)`)
evaluated to `.void` (`Red.sizeofType`, `Red.conv`), and the comma's
right operand started (`Red.commaL`). -/
inductive SEPre : Ast.Expr → RExpr → Prop
  | src {E} : SEPre E (.src E)
  | conv {S cst fe rp ty cat loc} :
      SEPre (.mk (.conv .toVoid S cst fe rp) ty cat loc) (.op (.conv .toVoid S cst fe rp) ty [.src S])
  | comma0 {Z cst fe rp lty lcat lloc S ty cat loc} :
      SEPre (.mk (.comma (.mk (.conv .toVoid Z cst fe rp) lty lcat lloc) S) ty cat loc)
        (.op (.comma (.mk (.conv .toVoid Z cst fe rp) lty lcat lloc) S) ty [.src (.mk (.conv .toVoid Z cst fe rp) lty lcat lloc)])
  | comma1 {Z cst fe rp lty lcat lloc S ty cat loc} :
      SEPre (.mk (.comma (.mk (.conv .toVoid Z cst fe rp) lty lcat lloc) S) ty cat loc)
        (.op (.comma (.mk (.conv .toVoid Z cst fe rp) lty lcat lloc) S) ty [.op (.conv .toVoid Z cst fe rp) lty [.src Z]])
  | comma2 {Z cst fe rp lty lcat lloc S ty cat loc v} :
      SEPre (.mk (.comma (.mk (.conv .toVoid Z cst fe rp) lty lcat lloc) S) ty cat loc)
        (.op (.comma (.mk (.conv .toVoid Z cst fe rp) lty lcat lloc) S) ty [.op (.conv .toVoid Z cst fe rp) lty [.val (.int v) []]])
  | comma3 {Lc S ty cat loc} : SEPre (.mk (.comma Lc S) ty cat loc) (.op (.comma Lc S) ty [.val .void []])
  | comma4 {Lc S ty cat loc} : SEPre (.mk (.comma Lc S) ty cat loc) (.seqd (.comma Lc S) ty [] (.src S))

/-- The runtime expressions before the statements are of the forms
(`SEOk`). -/
theorem SEPre.ok {E : Ast.Expr} {e : RExpr} (h : SEPre E e) : SEOk e := by
  cases h with
  | src => exact .src
  | conv => exact .conv .src
  | comma0 => exact .comma .src
  | comma1 => exact .comma (.conv .src)
  | comma2 => exact .comma (.conv .val)
  | comma3 => exact .comma .val
  | comma4 => exact .seqd .src

/-- The enclosing expression of the statement expression of a statement
expression at statement position, with the hole its `.void` value
fills (`Step.stmtExprVoid`): the hole itself, under the conversion to
`void`, or as glibc's comma's right operand. -/
inductive SEHole : RExpr → Prop
  | bare : SEHole (.hole [])
  | conv {S cst fe rp ty} : SEHole (.op (.conv .toVoid S cst fe rp) ty [.hole []])
  | comma {Lc S ty} : SEHole (.seqd (.comma Lc S) ty [] (.hole []))

/-- The typing context of `Typed` for the activation's function in
unit `P`. -/
def ctxOf (P : Program) (a : Act) : Typed.Ctx :=
  { P, vars := a.body.params.toList.map (·.var) ++ a.body.locals.toList }

/-- The globals an initialisation step uses. -/
def stepRefs : InitStep → List String
  | .store _ e => exprRefs e
  | _ => []

/-- A statement of the activation `a` (of a function of unit `P`) with
the names `B` in scope, typed at the flags `F` (`Typed.stmt` at
`F.fl`, `F.va`, `F.vo`, `F.am` and `F.mem`), and at `F.va` with no form excluded at `va`
(`Stmt.hasVlaStore`). -/
def GoodSAt (F : Flags) (P : Program) (a : Act) (B : List String) (s : Stmt) (bf : Bool := false) : Prop :=
  ((!F.va || !Stmt.hasVlaStore s) && Typed.stmt (ctxOf P a) a.fn.type.ret s F.fl F.va F.vo F.am bf F.mem) = true ∧ scS P.enums B s = true ∧ (∀ x ∈ Typed.blockVars s, x ∉ B) ∧
    (Typed.blockVars s).Nodup ∧ (∀ r ∈ stmtRefs s, r ∈ usedSyms P) ∧
    ∀ l ∈ Typed.gotoNames s, l ∈ Typed.labelNames a.body.body

/-- `GoodSAt` without the floats slice, at `vol := false`. -/
abbrev GoodS := GoodSAt {}

/-- A full expression of a statement expression at statement position
before the statement expression starts (`SEPre`), its value discarded:
the statement is good (`GoodSAt`, of its statements, `Typed.stmt`). -/
def SEAt (F : Flags) (P : Program) (a : Act) (B : List String) (e : RExpr) (c : ExprCont) (bf : Bool := false) : Prop :=
  c = .discard ∧ ∃ E body, SEPre E e ∧ Stmt.voidStmtExpr? (.expr E) = some body ∧ GoodSAt F P a B (.expr E) bf

/-- A statement expression's pending form is no bit-field designator. -/
theorem SEAt.nob {F : Flags} {P : Program} {a : Act} {B : List String} {e : RExpr} {c : ExprCont} {bf : Bool}
    (h : SEAt F P a B e c bf) : ¬ IsBfD e := by
  obtain ⟨-, E, body, hp, hv, -⟩ := h
  cases hp
  case src => obtain ⟨n, ty, ct, l⟩ := E; cases n <;> simp_all [IsBfD, Stmt.voidStmtExpr?]
  all_goals simp [IsBfD]

/-- An initialisation step of an object of type `ty`, typed at the flags
`F`, and at `F.va` with no form excluded at `va`
(`InitStep.hasVlaStore`). -/
def GoodStepAt (F : Flags) (P : Program) (a : Act) (B : List String) (ty : QualType) (st : InitStep) (bf : Bool := false) : Prop :=
  ((!F.va || !InitStep.hasVlaStore st) && Typed.initStep (ctxOf P a) ty st F.fl F.va F.vo F.am bf) = true ∧ scStep P.enums B st = true ∧ ∀ r ∈ stepRefs st, r ∈ usedSyms P

/-- `GoodStepAt` without the floats slice, at `vol := false`. -/
abbrev GoodStep := GoodStepAt {}

/-- The typing part of `GoodSAt` and `GoodStepAt`: the typing at the
flags (`vlaFree_store` gives the guard's half: at `va`, no excluded
form). -/
theorem vlaFree_typed {va : Bool} {x t : Bool} (h : ((!va || !x) && t) = true) : t = true := by
  cases va <;> cases x <;> cases t <;> simp_all

/-- The guard's half of `GoodSAt` and `GoodStepAt`: at `va`, no excluded
form (`Stmt.hasVlaStore`: a VLA storage statement or an `excludedNode`). -/
theorem vlaFree_store {va : Bool} {x t : Bool} (h : ((!va || !x) && t) = true) : va = true → x = false := by
  cases va <;> cases x <;> cases t <;> simp_all

theorem vlaFree_mk {va : Bool} {x t : Bool} (hx : va = true → x = false) (ht : t = true) : ((!va || !x) && t) = true := by
  cases va <;> cases x <;> cases t <;> simp_all

/-- A slot of an initialisation whose values may be evaluated out of
list order (`C.InitSlot`): a step not yet taken is good, and a held value
is that of a good store. -/
def GoodSlotAt (F : Flags) (P : Program) (a : Act) (B : List String) (ty : QualType) : InitSlot → (bf : Bool := false) → Prop
  | .step st, bf => GoodStepAt F P a B ty st bf
  | .held path e _ _, bf => GoodStepAt F P a B ty (.store path e) bf

/-- The blocks of a variadic activation's register save area and
overflow area (`Act.va`, `CallStep.internalVa`): none for another. -/
def vaBlocks (a : Act) : List BlockId :=
  match a.va with
  | some vf => [vf.reg, vf.ovf]
  | none => []

/-- A continuation of the activation `a`, with the names `B` in scope at
its top, typed at the flags `F`. -/
def GoodKAt (F : Flags) (P : Program) (a : Act) : List String → Cont → (bf : Bool := false) → Prop
  | _, .stop, _ => False
  | B, .seq rest k, bf => (∀ s ∈ rest, GoodSAt F P a B s bf) ∧ GoodKAt F P a B k bf
  | B, .endBlock bs k, bf => ∃ xs B', B = xs ++ B' ∧ (∀ x ∈ xs, ∃ b ∈ bs, a.locals x = some b) ∧
      ((k = .stop ∧ xs = a.body.params.toList.map (·.var.name) ∧ B' = [] ∧
          ∀ b ∈ bs, (∃ x ∈ xs, a.locals x = some b) ∨ b ∈ vaBlocks a) ∨ GoodKAt F P a B' k bf)
  | B, .loopWhile c body k, bf => GoodSAt F P a B (.while c body) bf ∧ GoodKAt F P a B k bf
  | B, .initRest b ty steps k, bf => (∀ st ∈ steps, GoodStepAt F P a B ty st bf) ∧
      (∃ x lv, x ∈ B ∧ a.locals x = some b ∧ a.localVar x = some lv ∧ lv.type = ty) ∧ GoodKAt F P a B k bf
  | B, .loopDo body c k, bf => GoodSAt F P a B (.doWhile body c) bf ∧ GoodKAt F P a B k bf
  | B, .loopFor cond step body i k, bf => GoodSAt F P a B (.for cond step body i) bf ∧ GoodKAt F P a B k bf
  | B, .endSwitch k, bf => GoodKAt F P a B k bf
  -- A statement expression at statement position (`SEHole`), whose
  -- statements have no label (`seStmtListOk`), no objects and no value.
  | B, .stmtExpr bs v body e c k, bf => bs = [] ∧ v = none ∧ c = .discard ∧ SEHole e ∧ seStmtListOk body = true ∧
      GoodKAt F P a B k bf
  | B, .initSlots b ty slots k, bf => (∀ sl ∈ slots, GoodSlotAt F P a B ty sl bf) ∧
      (∃ x lv, x ∈ B ∧ a.locals x = some b ∧ a.localVar x = some lv ∧ lv.type = ty) ∧ GoodKAt F P a B k bf

/-- `GoodKAt` without the floats slice, at `vol := false`. -/
abbrev GoodK := GoodKAt {}

/-- The temporaries' context (`ExprCont.tmps`). -/
def _root_.VerifiedCC.C.ExprCont.isTmps : ExprCont → Bool
  | .tmps .. => true
  | _ => false

/-- An expression context of the activation `a`, typed at the flags `F`. -/
def GoodCAt (F : Flags) (L : Linked) (P : Program) (a : Act) (B : List String) : ExprCont → (bf : Bool := false) → Prop
  | .discard, _ => True
  -- A return's value of a function whose result is returned in memory
  -- takes the forms of `RetMemAt` instead.
  | .ret, _ => a.resDest = none
  | .ite t e, bf => GoodSAt F P a B t bf ∧ GoodSAt F P a B e bf
  | .whileCond c body, bf => GoodSAt F P a B (.while c body) bf
  -- A volatile object's initialisation at `vol := true` (`Step.initVol`,
  -- `Step.initVolUB`), not of a complex type, whose initialisation by a
  -- value has no rule; none at `vol := false`. The intake refuses a
  -- volatile complex object: `Typed.initStep`'s `.store` case asks a
  -- slice type at the flag or a floating one, and `Slice.CType.sliceV?`
  -- has no complex type (`sliceAtFlt_notCplx`). At every flag, the initialised subobject is
  -- one of an automatic object of the activation in scope (`x ∈ B`), at
  -- a path (`subobject`) from its declared type.
  | .init b off ty, _ => (accessOf L.target (L.enums a.unit) ty).isSome ∧
      (match F.vo with | false => ty.quals.volatile = false | true => ty.quals.volatile = true → ¬ IsCplx L.target ty.ty) ∧
      ∃ x lv path, x ∈ B ∧ a.locals x = some b ∧ a.localVar x = some lv ∧
        subobject L.target P.composites P.enums lv.type path = some (off, ty)
  | .doCond body c, bf => GoodSAt F P a B (.doWhile body c) bf
  | .forCond cond step body i, bf | .forStep cond step body i, bf => GoodSAt F P a B (.for cond step body i) bf
  | .switchCond body, bf => GoodSAt F P a B body bf
  | .stmtVal, _ => False
  | .asmOp .., _ => False
  | .initBF .., _ => False
  -- A declarator's bound being stored at the flag `va` (`Step.vlaBoundV`,
  -- `Step.vlaBoundUB`): into the block of a local of the activation in
  -- scope, of an integer type, declared at the alignment of its access.
  -- These are what the store needs; the typing of a source `vlaBound`
  -- (`Typed.stmt`, `Typed.boundObjOk`) gives more (the type is
  -- `size_t`). None without the flag.
  | .vlaBound b ty, _ => F.va = true ∧ (∃ kb, ty.ty = .int kb) ∧
      ∃ x lv, x ∈ B ∧ a.locals x = some b ∧ a.localVar x = some lv ∧ lv.type = ty ∧
        (accessOf L.target (L.enums a.unit) ty).any (fun ca => lv.align == ca.2) = true
  -- A variable length array's allocation is VLA PR 3's (`Stmt.hasVlaStore`):
  -- no such context arises.
  | .vlaAlloc .., _ => False
  -- The temporaries of calls returned in memory (`CallStep.internalMem`,
  -- `CallStep.externalMem`), around a context that has none: their
  -- blocks are in the continuation's base (`GoodKTAt`).
  | .tmps _ c, bf => GoodCAt F L P a B c bf ∧ c.isTmps = false
  | .initHold b ty pre path e post, bf => (∀ sl ∈ pre ++ post, GoodSlotAt F P a B ty sl bf) ∧
      GoodStepAt F P a B ty (.store path e) bf ∧
      ∃ x lv, x ∈ B ∧ a.locals x = some b ∧ a.localVar x = some lv ∧ lv.type = ty

/-- `GoodCAt` without the floats slice, at `vol := false`. -/
abbrev GoodC := GoodCAt {}

/-- The continuation `k` with the blocks `bs` added to its outermost
frame (`Cont.addBase`), in order: the temporaries of a full expression
(`CallStep.internalMem`, `CallStep.externalMem`). -/
def _root_.VerifiedCC.C.Cont.addBases (k : Cont) (bs : List BlockId) : Cont := bs.foldl (fun k b => k.addBase b) k

/-- The continuation of a full expression whose value goes to `c`: a good
one (`GoodKAt`), with the temporaries of `c` (`ExprCont.tmps`) added to
its outermost frame, none of them already a scope's. -/
def GoodKTAt (F : Flags) (P : Program) (a : Act) (B : List String) (c : ExprCont) (k : Cont) (bf : Bool := false) : Prop :=
  match c with
  | .tmps bs _ => ∃ k₀, k = k₀.addBases bs ∧ (∀ b ∈ bs, b ∉ k₀.scopes) ∧ GoodKAt F P a B k₀ bf
  | _ => GoodKAt F P a B k bf

/-! ### Activations, frames and scopes -/

/-- The objects of the activation's function have sizes, and every local
the activation binds has a block of its type's size. -/
structure ActOK (L : Linked) (a : Act) (m : Mem) : Prop where
  sizes : ∀ v ∈ a.body.params.toList.map (·.var) ++ a.body.locals.toList,
    (objSize L.target (L.comps a.unit) (L.enums a.unit) v.type.ty).isSome
  bound : ∀ x b, a.locals x = some b → ∃ lv blk, a.localVar x = some lv ∧ m.blocks b = some blk ∧
    objSize L.target (L.comps a.unit) (L.enums a.unit) lv.type.ty = some blk.size
  /-- It runs a definition of the units. -/
  defn : ∃ sym, L.funDefIn a.unit sym = some (a.fn, a.body)
  /-- Distinct locals have distinct blocks. -/
  inj : ∀ x y b, a.locals x = some b → a.locals y = some b → x = y
  /-- It has a result object (`Act.resDest`) exactly when its function
  returns its result in memory (`C.retInMem`; `InArgs`, Quake Q5
  C1b-ii-b): a call in passes one then, and an internal call enters no
  such function (`NodeOK`'s call). -/
  resDest : a.resDest.isSome = retInMem L.target (L.comps a.unit) (L.enums a.unit) a.fn.type.ret.ty
  /-- No call out of it has a pending result temporary
  (`Act.outDest`): no function the units call returns a structure. -/
  outDest : a.outDest = none
  /-- Its variadic areas (`vaBlocks`) are blocks of the memory, and no
  local is bound to one: they are the function's own scope's, beside the
  parameters' (`GoodKAt`), and a block entered later is fresh. -/
  vaLive : ∀ b ∈ vaBlocks a, ∃ blk, m.blocks b = some blk
  vaLocal : ∀ x b, a.locals x = some b → b ∉ vaBlocks a

/-- An expression context under its temporaries (`ExprCont.tmps`): a
full expression whose value is discarded, once its temporaries end, is
not asked to be no designator. -/
def _root_.VerifiedCC.C.ExprCont.base : ExprCont → ExprCont
  | .tmps _ c => c.base
  | c => c

/-- A suspended full expression, with one call hole, typed at the flags
`F`; at `bf := true` not itself a bit-field designator (`GRAt` admits one
as the whole expression, `expr_step` asks it not to be one). -/
def SuspOKAt (F : Flags) (L : Linked) (m : Mem) (e : RExpr) (c : ExprCont) (k : Cont) (a : Act) (bf : Bool := false) : Prop :=
  ActOK L a m ∧ ∃ P B, L.units[a.unit]? = some P ∧ GRAt L a bf e ∧ e.holes = 1 ∧ (bf = true → ¬ IsBfD e) ∧ (c.base = .discard ∨ NotLv e) ∧
    GoodCAt F L P a B c bf ∧ GoodKTAt F P a B c k bf

/-- `SuspOKAt` without the floats slice, at `vol := false`. -/
abbrev SuspOK := SuspOKAt {}

/-- The temporaries of an expression context (`ExprCont.tmps`). -/
def _root_.VerifiedCC.C.ExprCont.tmpsOf : ExprCont → List BlockId
  | .tmps bs _ => bs
  | _ => []

/-- The result temporary of a pending call out (`Act.outDest`,
`CallStep.externalMem`): none for a result returned in registers (or
none at all), else a pointer to the whole of one of the temporaries of
the full expression the call is in (`ExprCont.tmpsOf`), at a result type
that has a size and an alignment. -/
def PendOutAt (L : Linked) (rt : QualType) (a : Act) (c : ExprCont) : Prop :=
  (a.outDest = none ∧ retInMem L.target (L.comps a.unit) (L.enums a.unit) rt.ty = false) ∨
    ∃ b, a.outDest = some (.blk b 0 .whole) ∧ retInMem L.target (L.comps a.unit) (L.enums a.unit) rt.ty = true ∧
      b ∈ c.tmpsOf ∧ (objSize L.target (L.comps a.unit) (L.enums a.unit) rt.ty).isSome ∧
      (objAlign L.target (L.comps a.unit) (L.enums a.unit) rt.ty).isSome

/-- A suspended frame: a pending call out's activation, which resumes
with its result temporary's metadata cleared (`Act.outDest := none`,
`Step.extRet`; the temporary stays live until `Step.tmpsEnd`), as
`SuspOKAt` has it. -/
def FrameOKAt (F : Flags) (L : Linked) (m : Mem) : Frame → (bf : Bool := false) → Prop
  | .internal e c k a, bf => SuspOKAt F L m e c k a bf
  | .pending _ _ _ rt e c k a, bf => SuspOKAt F L m e c k { a with outDest := none } bf ∧ PendOutAt L rt a c
  | .asm .., _ => False

/-- `FrameOKAt` without the floats slice, at `vol := false`. -/
abbrev FrameOK := FrameOKAt {}

/-- The blocks a suspended activation frees when it returns. -/
def Frame.scopes : Frame → List BlockId
  | .internal _ _ k _ | .pending _ _ _ _ _ _ k _ => k.scopes
  | .asm _ _ _ _ _ k _ => k.scopes

def stkScopes (stk : List Frame) : List BlockId := stk.flatMap Frame.scopes

/-- The blocks of scopes not yet left are distinct, alive, and the
units'. -/
def ScopesOK (m : Mem) (bs : List BlockId) : Prop :=
  bs.Nodup ∧ ∀ b ∈ bs, ∃ blk, m.blocks b = some blk ∧ blk.alive = true ∧ blk.owner = .unit

/-- The memory, scopes and suspended frames of a state, at the flags `F`. -/
def MemOKAt (F : Flags) (L : Linked) (m : Mem) (cur : List BlockId) (stk : List Frame) (bf : Bool := false) : Prop :=
  MInv m ∧ ScopesOK m (cur ++ stkScopes stk) ∧ ∀ f ∈ stk, FrameOKAt F L m f bf

/-- `MemOKAt` without the floats slice, at `vol := false`. -/
abbrev MemOK := MemOKAt {}

/-! ### The invariant -/

/-- The facts of the return of a value `v` to the result object of an
activation whose function returns its result in memory (`Step.retOutMem`
and its fallbacks): its result type is returned in memory (`retInMem`),
is laid out (`LaidOut`, for
`PadStore`), with a size `n` and an alignment, and `v` is the bytes of
such a structure, or the missing value of a function that reached its
closing `}` (`Step.retOutMemMissing`). -/
def RetMemOK (L : Linked) (a : Act) (v : Val) : Prop :=
  retInMem L.target (L.comps a.unit) (L.enums a.unit) a.fn.type.ret.ty = true ∧ LaidOut L.target (L.comps a.unit) (L.enums a.unit) a.fn.type.ret.ty ∧
    ∃ n al, objSize L.target (L.comps a.unit) (L.enums a.unit) a.fn.type.ret.ty = some n ∧
      objAlign L.target (L.comps a.unit) (L.enums a.unit) a.fn.type.ret.ty = some al ∧ (v = .void ∨ ∃ bs, v = .agg bs ∧ bs.length = n)

/-- The runtime expressions of `return x;` in an activation whose result
is returned in memory (`Typed.retMem`), from its start to its value, by
their shapes: the lvalue conversion of the local `x`, unfolded
(`Red.unfold`), with its operand a designator (the `.loc` form does not
record that it is `x`'s object; `Red.localVar` makes it so), and bytes
(`Red.loadAgg`), as many as the result type's size. The operand's
annotated type is the result type, not volatile; the facts of the object
itself are the load's (`Red.loadAgg`). -/
inductive RetMemE (L : Linked) (a : Act) : RExpr → Prop
  | src {x xt xc xl cf fe rp t tc tl} : xt.ty = a.fn.type.ret.ty → xt.quals.volatile = false →
      RetMemE L a (.src (.mk (.conv .lvalue (.mk (.var (.local x)) xt xc xl) cf fe rp) t tc tl))
  | var {x xt xc xl cf fe rp t} : xt.ty = a.fn.type.ret.ty → xt.quals.volatile = false →
      RetMemE L a (.op (.conv .lvalue (.mk (.var (.local x)) xt xc xl) cf fe rp) t [.src (.mk (.var (.local x)) xt xc xl)])
  | loc {X cf fe rp t p fp} : X.ty.ty = a.fn.type.ret.ty → X.ty.quals.volatile = false →
      RetMemE L a (.op (.conv .lvalue X cf fe rp) t [.loc p fp])
  | val {bs fp n} : objSize L.target (L.comps a.unit) (L.enums a.unit) a.fn.type.ret.ty = some n → bs.length = n →
      RetMemE L a (.val (.agg bs) fp)

/-- The return's expression context of an activation whose result is
returned in memory, at a form of `RetMemE`. -/
def RetMemAt (L : Linked) (a : Act) (e : RExpr) (c : ExprCont) : Prop :=
  c = .ret ∧ a.resDest.isSome ∧ RetMemE L a e

/-- **The progress invariant**, at the flags `F` of the units' typing
(`UnitsAt`): the statements and continuations typed at `F` (`GoodSAt`,
`GoodKAt`, `GoodCAt`); at `bf := true` a full expression is not itself a
bit-field designator (`expr_step`'s premise; `Typed.expr` types none,
and no step makes one, `red_isBfD`, `plug_isBfD`). -/
def SInvAt (F : Flags) (L : Linked) : State → (bf : Bool := false) → Prop
  | .stmt s k a stk m, bf => MemOKAt F L m k.scopes stk bf ∧ ActOK L a m ∧
      ∃ P B, L.units[a.unit]? = some P ∧ GoodSAt F P a B s bf ∧ (GoodKAt F P a B k bf ∨ (k = .stop ∧ s = .null))
  | .expr e c k a stk m, bf => MemOKAt F L m k.scopes stk bf ∧ ActOK L a m ∧
      ∃ P B, L.units[a.unit]? = some P ∧ (GRAt L a bf e ∨ SEAt F P a B e c bf) ∧ e.holes = 0 ∧ (bf = true → ¬ IsBfD e) ∧ (c.base = .discard ∨ NotLv e) ∧
        (GoodCAt F L P a B c bf ∨ RetMemAt L a e c) ∧ GoodKTAt F P a B c k bf
  | .ret v k a stk m, bf => MemOKAt F L m k.scopes stk bf ∧
      ((noAbiTy L.target a.fn.type.ret.ty = false ∧ (∀ c, a.fn.type.ret.ty ≠ .composite c) ∧ a.resDest = none) ∨
        (a.resDest.isSome ∧ RetMemOK L a v))
  | .wait stk m, bf => MemOKAt F L m [] stk bf
  | .wrong, _ | .envWrong, _ | .halted, _ | .trapped, _ | .refused, _ => True
  | .emit _ s, bf => SInvAt F L s bf

/-- `SInvAt` without the floats slice, at `vol := false`. -/
abbrev SInv := SInvAt {}

/-- The received types of a unit's definitions' parameters slice as the
declared ones (for a K&R definition of a function without a prototype,
the declared ones without their volatile qualifiers,
`Slice.QualType.unVol`: its `volatile int` parameter is received as an
`int`), as floating types too, and are the declared ones up to typedef
spellings and top-level qualifiers, nested qualifiers kept (`CType.erase`
of `.ty`; `Slice.checkFunction` at `true`). -/
def IncomingOK (P : Program) : Prop :=
  ∀ d ∈ P.functions.toList, ∀ b, d.body = some b → ∀ p ∈ b.params.toList,
    Slice.QualType.slice? P.enums p.incoming =
      Slice.QualType.slice? P.enums (if b.knr && !d.type.prototyped then Slice.QualType.unVol p.var.type else p.var.type) ∧
      Slice.QualType.flt? p.incoming = Slice.QualType.flt? p.var.type ∧
      p.incoming.ty.erase = p.var.type.ty.erase

/-- The result facts of a unit's definitions that return their result in
memory (`C.retInMem`) at the target `t`: a result type laid out
(`LaidOut`), of a size and an alignment, with no volatile part in any
non-volatile qualified version of it (`VolIn`), and satisfying the type
predicate `Slice.copyTyOk` (at `Slice.copyOk`'s fuel). `copyTyOk`
itself bounds each structure it checks by `maxCopySize` and asks its
members' storage sizes; `MemResOK` omits only `copyOk`'s separate
`compOk` and `compSize` conjuncts. C's return (`Step.retOutMem`) uses
the size, the alignment and, through `PadStore`, the layout; the lvalue
conversion of `return x;` (`Red.loadAgg`) checks the source's
volatility, which the `VolIn` fact settles. `copyTyOk` is not C's: the
Lower proof needs it to show that the padding mask of `Lc`'s `copy`
zeroes exactly the padding bytes, so the copy is a C `PadStore`
(`Frontend.padB_iff`). All are `UnitsAt.memRes`. -/
def MemResOK (t : Target) (P : Program) : Prop :=
  ∀ d ∈ P.functions.toList, ∀ b, d.body = some b → retInMem t P.composites P.enums d.type.ret.ty = true →
    LaidOut t P.composites P.enums d.type.ret.ty ∧ (objSize t P.composites P.enums d.type.ret.ty).isSome ∧
      (objAlign t P.composites P.enums d.type.ret.ty).isSome ∧
      (∀ q : QualType, q.ty = d.type.ret.ty → q.quals.volatile = false → ¬ VolIn P.composites q) ∧
      Slice.copyTyOk P.composites P.enums (P.composites.size + 1) d.type.ret.ty = true

/-- A definition's body at `va`: it holds no form excluded at `va`
(`Stmt.hasVlaStore`), and no local is a variable length array object
(`Slice.QualType.vlaObject?`: such a local has no static size, so
`ActOK.sizes` could not hold of an activation of it; a frontend VLA
object always comes with its `vlaAlloc`, which the first conjunct
excludes; VLA PR 3 lifts both). -/
def bodyVaOk (P : Program) (b : FunctionBody) : Bool :=
  !Stmt.hasVlaStore b.body && b.locals.toList.all fun v => (Slice.QualType.vlaObject? P.enums v.type).isNone

/-- The units: in the first slice, with the typing facts of `Typed` at
the flags `F` (`Typed.checkAt F.fl P F.va F.vo F.am`: the floats slice, the
variably modified types and volatile lvalues, which
`Slice.QualType.sliceV?` types at `true`; volatile part (c), c-2a-iii;
at `F.va`, `Typed.func` checks the bodies at `vol := false` and
`atom := false` whatever `F.vo` and `F.am`, `UnitsAt.vlaVo`), at `F.va` with no body of a definition of
`P.functions` holding a form excluded at `va` (`Stmt.hasVlaStore`: a VLA
storage statement or an `excludedNode`) or declaring a VLA object
(`bodyVaOk`), and the scoping of `Scoped`, for the target of
the slice. -/
structure UnitsAt (F : Flags) (L : Linked) (bf : Bool := false) : Prop where
  target : L.target = Target.x86_64_linux
  typed : ∀ P ∈ L.units, ((!F.va || P.functions.toList.all fun d => d.body.all fun b => bodyVaOk P b) &&
    Typed.checkAt F.fl P F.va F.vo F.am bf F.mem) = true
  scope : ∀ P ∈ L.units, Scoped P
  /-- The received types of the definitions' parameters slice as the
  declared ones (for a K&R definition of a function without a prototype,
  the declared ones without their volatile qualifiers, `Slice.QualType.unVol`; `Slice.checkFunction`; at
  `true`, as floating types too). With the typing's parameter types, a variadic definition's named
  parameters then have a `va_list` layout (`vaFixed`). -/
  incoming : ∀ P ∈ L.units, ∀ d ∈ P.functions.toList, ∀ b, d.body = some b → ∀ p ∈ b.params.toList,
    Slice.QualType.slice? P.enums p.incoming =
      Slice.QualType.slice? P.enums (if b.knr && !d.type.prototyped then Slice.QualType.unVol p.var.type else p.var.type) ∧
      (F.fl = true → Slice.QualType.flt? p.incoming = Slice.QualType.flt? p.var.type)
  /-- The result facts of the definitions returning their result in
  memory (`MemResOK`). From the intake, whose admission of them
  (`Slice.retMemDefOk`) checks them (`Lower.SliceCheck.memRes_of_check`). -/
  memRes : ∀ P ∈ L.units, MemResOK L.target P
  /-- The received type of a definition's parameter is its declared type
  up to typedef names and qualifiers (`CType.erase`; `Slice.checkFunction`'s
  passing check), so that at `F.vo := true`, where the declared type may be
  a slice type only of `sliceV?` (a pointer to a volatile object), the
  received one is of the same kind. -/
  incomingTy : ∀ P ∈ L.units, ∀ d ∈ P.functions.toList, ∀ b, d.body = some b → ∀ p ∈ b.params.toList,
    p.incoming.ty.erase = p.var.type.ty.erase

/-- `UnitsAt` without the floats slice, at `vol := false`. -/
abbrev Units := UnitsAt {}

/-- The typing of a unit of `UnitsAt`, at its flags. -/
theorem UnitsAt.checkAt {F : Flags} {L : Linked} (hU : UnitsAt F L bf) {P : Program} (hP : P ∈ L.units) :
    Typed.checkAt F.fl P F.va F.vo F.am bf F.mem = true := by
  have h := hU.typed P hP
  simp only [Bool.and_eq_true] at h
  exact h.2

/-- At `F.va`, the bodies of the definitions of `P.functions` of a unit
of `UnitsAt` hold no form excluded at `va` (`Stmt.hasVlaStore`: a VLA
storage statement or an `excludedNode`). -/
theorem UnitsAt.noStore {F : Flags} {L : Linked} (hU : UnitsAt F L bf) {P : Program} (hP : P ∈ L.units)
    (hva : F.va = true) {d : FunctionDecl} (hd : d ∈ P.functions.toList) {b : FunctionBody} (hb : d.body = some b) :
    Stmt.hasVlaStore b.body = false := by
  have h := hU.typed P hP
  simp only [hva, Bool.not_true, Bool.false_or, Bool.and_eq_true, List.all_eq_true] at h
  have := h.1 d hd
  rw [hb] at this
  simp only [Option.all_some, bodyVaOk, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at this
  exact this.1

/-- At `F.va`, no local of a definition of `P.functions` of a unit of
`UnitsAt` is a variable length array object (`bodyVaOk`). -/
theorem UnitsAt.noVlaObj {F : Flags} {L : Linked} (hU : UnitsAt F L bf) {P : Program} (hP : P ∈ L.units)
    (hva : F.va = true) {d : FunctionDecl} (hd : d ∈ P.functions.toList) {b : FunctionBody} (hb : d.body = some b) :
    ∀ v ∈ b.locals.toList, (Slice.QualType.vlaObject? P.enums v.type).isNone = true := by
  have h := hU.typed P hP
  simp only [hva, Bool.not_true, Bool.false_or, Bool.and_eq_true, List.all_eq_true] at h
  have := h.1 d hd
  rw [hb] at this
  simp only [Option.all_some, bodyVaOk, Bool.and_eq_true, List.all_eq_true] at this
  exact this.2

end VerifiedCC.Proof.Progress
