/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.C.Step
import VerifiedCCLogic.Cells
import VerifiedCCLogic.MonoTac

/-!
# Pure scalar expressions

The expressions the generic evaluation theorem (`exec_pure`,
`VerifiedCCLogic/ExprStep.lean`) covers, and the invariant it is proved
by.

* `pureVal X m e`: the value of a pure scalar expression `e`: an integer
  constant, the read of a local or global integer object (`readVal`, a
  cell, `cellVal`, of a variable declared without `volatile`), or an
  integer arithmetic operation, comparison or conversion between
  integer types other than `_Bool` (`intConvKind`, `intTy`) of such, whose operands have integer
  types, unary minus and complement (`intUnary`: `-INT_MIN` has no value)
  and logical negation of such, or the read of an integer through a pointer, `*p` (the
  frontend's `a[k]` is `*(a + k)`), at any offset of a live object,
  read-only ones included (`cellValAt`), the integer read of a member
  `e.i` or `p->i` (`cellValAt` at the member's location), or the
  difference `p - q` of two pure pointer expressions (`ptrDiffVal`), or
  a `sizeof` of a type, which the frontend folds to its constant value
  (`.sizeofType`; C17 6.5.3.4p2, the operand not evaluated when it is
  not a variable length array type);
  `none` if `e` is of no such form, if an operation in it is undefined
  (`intArith`), or if a premise of these proof helpers fails though the
  model's load is defined: a read of bytes that are not integer bytes
  already present (`cellValAt`), such as a character read of a byte
  stored as `.undef` in an object that is not `register`-like, whose
  value `Mem.LoadChar.pick` supplies and records (C17 6.3.2.1p2,
  6.2.6.1p4-5). (Sketch; the definition is normative.)
* `ptrVal X m e`: the pointer a pure pointer expression `e` evaluates
  to: the read of a pointer variable (a whole pointer's bytes,
  `ptrCellAt`, `readPtr`) or of a pointer member, an object, `void` or
  function pointer (`ptrCellAt` at the member's location, at the access
  chunk `.ptr` or `.fnPtr`; there is no pointer-valued read of `*p`), the
  decay of a named array, a member array at offset 0 of a named
  variable, or a string literal, of a type with no run-time bound
  (`decayPtr`), pointer
  arithmetic within its block, one past the end included (`addPtr`),
  `&e` when `locVal` computes `e`'s designator (not `&s.a[0]` for a
  member array at a nonzero offset), and a conversion between object pointer types, to and
  from `void *` included (C17 6.3.2.3p1), that the frontend elaborates
  as `.conv .pointerToPointer` (`castPtr`, in its supported subset); an
  identity cast, such as `(unsigned *)p` for `unsigned *p`, which the
  frontend elaborates as `.conv .cast`, keeps its pointer (`castSameB`,
  the pointer case of `C.CastSame`, which `Conv.castPtr` takes). (Sketch; the definition is normative.)
* `locVal X m e`: the runtime designator of an lvalue `e`: a variable,
  `*p` or a member (`memberPtr`). `pureVal`, `ptrVal` and `locVal` are
  mutually recursive (an index is an integer expression). (Sketch; the definition is normative.)
* `PE X m e r`: an invariant of the runtime expressions `r` that the
  evaluation of `e` reaches, in any order: each subexpression not yet
  started (`.src`), evaluated (`.val` of its value, an integer or a
  pointer, with some footprint of reads only; `PE` keeps only that
  property of the footprint, not which reads it has), a variable, a
  `*p`, a member or a string literal designated (`.loc` of its
  location; a literal's with the empty footprint), or a node with its
  operands so.
  It may also hold of trees no evaluation reaches.
* `W r`: the work left, which every step decreases.
-/

namespace VerifiedCC.Logic

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.C

/-! ### Variables -/

/-- The block a variable designates (`Red.localVar`, `Red.globalVar`). -/
def refBlock (X : Ctx) : VarRef → Option BlockId
  | .local x => X.act.locals x
  | .global s none => X.L.resolve X.act.unit s
  | .global _ (some _) => none

/-- The variable's declaration is `volatile`-qualified, as `namedObj`
reads it: the activation's local or parameter, or the unit's global. -/
def declVol (X : Ctx) : VarRef → Bool
  | .local x => (X.act.localVar x).any (·.type.quals.volatile)
  | .global s _ => match X.L.units[X.act.unit]? with
    | some P => (P.globals.toList.find? (·.symbol == s)).any (·.type.quals.volatile)
    | none => true

/-- A type is an integer type of the frontend's `.int k` other than
`_Bool` (so not an enumerated type), with no qualifier that changes its
accesses (`volatile`). -/
def intTy (t : QualType) : Bool :=
  match t.ty with
  | .int k => k != .bool && !t.quals.volatile
  | _ => false

/-- The value read from the variable `r`, through an lvalue of type `t`:
its cell's (`cellVal`), at the chunk and alignment of `t`. -/
def readVal (X : Ctx) (m : Mem) (r : VarRef) (t : QualType) : Option Int :=
  if intTy t && !declVol X r then
    match refBlock X r, accessOf X.L.target (X.L.enums X.act.unit) t with
    | some b, some (.int n s, al) => cellVal m b n s al
    | _, _ => none
  else none

/-- A type is a pointer type, with no qualifier that changes its
accesses (`volatile`). -/
def ptrTy (t : QualType) : Bool :=
  match t.ty with
  | .pointer _ => !t.quals.volatile
  | _ => false

/-- The pointer read from the variable `r`, through an lvalue of pointer
type `t`: its cell's whole pointer (`ptrCellAt`, at offset 0 and the
alignment of `t`), read with an object or `void` pointer's chunk `.ptr`
or a function pointer's `.fnPtr` (`Mem.Decode.ptrWhole`,
`Mem.Decode.fnWhole`: whole pointer bytes read back as that pointer). -/
def readPtr (X : Ctx) (m : Mem) (r : VarRef) (t : QualType) : Option Ptr :=
  if ptrTy t && !declVol X r then
    match refBlock X r, accessOf X.L.target (X.L.enums X.act.unit) t with
    | some b, some (.ptr, al) => ptrCellAt m b 0 al
    | some b, some (.fnPtr, al) => ptrCellAt m b 0 al
    | _, _ => none
  else none

theorem readVal_eq {X : Ctx} {m : Mem} {r : VarRef} {t : QualType} {b : BlockId} {n : Nat} {s : Bool} {al : Nat}
    (ht : intTy t = true) (hd : declVol X r = false) (hb : refBlock X r = some b)
    (ha : accessOf X.L.target (X.L.enums X.act.unit) t = some (.int n s, al)) : readVal X m r t = cellVal m b n s al := by
  simp [readVal, ht, hd, hb, ha]

/-! ### Integer arithmetic within bounds -/

theorem intArith_add_signed {w : Nat} {x y : Int} (h : FitsSigned w (x + y)) : intArith .add true w x y = some (x + y) := by
  simp [intArith, checkS, h]

theorem intArith_sub_signed {w : Nat} {x y : Int} (h : FitsSigned w (x - y)) : intArith .sub true w x y = some (x - y) := by
  simp [intArith, checkS, h]

theorem intArith_mul_signed {w : Nat} {x y : Int} (h : FitsSigned w (x * y)) : intArith .mul true w x y = some (x * y) := by
  simp [intArith, checkS, h]

theorem intArith_add_unsigned {w : Nat} {x y : Int} : intArith .add false w x y = some ((x + y) % 2 ^ w) := by
  simp [intArith, wrapU]

theorem intArith_sub_unsigned {w : Nat} {x y : Int} : intArith .sub false w x y = some ((x - y) % 2 ^ w) := by
  simp [intArith, wrapU]

theorem intArith_mul_unsigned {w : Nat} {x y : Int} : intArith .mul false w x y = some ((x * y) % 2 ^ w) := by
  simp [intArith, wrapU]

theorem intArith_div_unsigned {w : Nat} {x y : Int} (hy : y ≠ 0) : intArith .div false w x y = some (x / y) := by
  simp [intArith, hy]

theorem intArith_rem_unsigned {w : Nat} {x y : Int} (hy : y ≠ 0) : intArith .rem false w x y = some (x % y) := by
  simp [intArith, hy]

theorem intArith_div_signed {w : Nat} {x y : Int} (hy : y ≠ 0) (h : FitsSigned w (x.tdiv y)) :
    intArith .div true w x y = some (x.tdiv y) := by
  simp [intArith, checkS, hy, h]

theorem intArith_rem_signed {w : Nat} {x y : Int} (hy : y ≠ 0) (h : FitsSigned w (x.tdiv y)) :
    intArith .rem true w x y = some (x.tmod y) := by
  simp [intArith, hy, h]

/-! ### Integer conversions within range -/

theorem wrapU_of_lt {w : Nat} {x : Int} (h0 : 0 ≤ x) (h1 : x < 2 ^ w) : wrapU w x = x :=
  Int.emod_eq_of_lt h0 h1

theorem wrapS_of_fits {w : Nat} {x : Int} (hw : 0 < w) (h0 : -2 ^ (w - 1) ≤ x) (h1 : x < 2 ^ (w - 1)) :
    wrapS w x = x := by
  unfold wrapS
  rw [BitVec.toInt_ofInt]
  have e : (2:Int) ^ w = 2 * 2 ^ (w - 1) := by
    rw [← Int.pow_succ']; congr 1; omega
  apply Int.bmod_eq_of_le
  · push_cast; rw [e]; omega
  · push_cast; rw [e]; omega

/-- A conversion to an unsigned type keeps a value in its range. -/
theorem convInt_unsigned {T : Target} {k : IntKind} {x : Int} (hb : k ≠ .bool) (hs : T.isSigned k = false)
    (h0 : 0 ≤ x) (h1 : x < 2 ^ T.intWidth k) : convInt T k x = x := by
  simp [convInt, hb, hs, wrapU_of_lt h0 h1]

/-- A conversion to a signed type keeps a value in its range. -/
theorem convInt_signed {T : Target} {k : IntKind} {x : Int} (hb : k ≠ .bool) (hs : T.isSigned k = true)
    (hw : 0 < T.intWidth k) (h0 : -2 ^ (T.intWidth k - 1) ≤ x) (h1 : x < 2 ^ (T.intWidth k - 1)) :
    convInt T k x = x := by
  simp [convInt, hb, hs, wrapS_of_fits hw h0 h1]

/-! ### Pure expressions -/

/-- The conversions between integer types other than `_Bool` and the
enumerated types (`intTy`)
that `pureVal` evaluates: every kind `Conv.int` takes (the integer promotions, the usual arithmetic
conversions, the default argument promotions, conversion as if by
assignment, and casts). -/
def intConvKind : ConvKind → Bool
  | .intPromotion | .usualArith | .defaultArgPromotion | .assign | .cast => true
  | _ => false

/-- A block that the decay of an array designator of `n` bytes at
alignment `al` accepts at its start (`Red.arrayDecay`, `Mem.Resolve`):
a live object of at least `n` bytes aligned to `al` by its recorded
alignment or its fixed address (`BlkAligned`). -/
def DecayOK (blk : Block) (n al : Nat) : Prop :=
  blk.alive = true ∧ blk.isObject = true ∧ n ≤ blk.size ∧ BlkAligned blk al

instance (blk : Block) (n al : Nat) : Decidable (DecayOK blk n al) := by unfold DecayOK; infer_instance

/-- **A pointer as a literal, where its ambiguity is settled to the
upper block**: an ambiguous pointer `.amb b₁ b₂ i s` whose class is
committed to `b₂` (`choiceOf i = some true`) is `.blk b₂ 0 s`, which is
what `Mem.norm` makes of it, and a commit of it changes nothing
(`Mem.commit` records a choice only where there is none). Any other
pointer is itself: an uncommitted ambiguity, or one committed to its
lower block, stays ambiguous. `addPtr` refuses it, and so do the
relational comparisons (`condVal` applies `litC` before `ptrRelVal`);
a load may still return it, and `==` may still compare it by
`ptrEqVal` (`eqOutcome`). -/
def litC (m : Mem) : Ptr → Ptr
  | p@(.amb _ b₂ i s) => if m.choiceOf i = some true then .blk b₂ 0 s else p
  | p => p

/-- **Pointer arithmetic within an object** (`Mem.PtrAdd`): the pointer
`k` bytes on from offset `off` of block `b`, within the object or one
past its end. An ambiguous pointer committed to its upper block `b₂`
moves as `.blk b₂ 0` does (`litC`); any other ambiguity is refused. -/
def addPtr (m : Mem) : Ptr → Int → Option Ptr
  | .blk b off s, k => match m.blocks b with
    | some blk => if blk.alive = true ∧ blk.isObject = true ∧ off ≤ blk.size ∧ 0 ≤ (off : Int) + k ∧
        (off : Int) + k ≤ blk.size then some (.blk b ((off : Int) + k).toNat s) else none
    | none => none
  | .amb _ b i s, k => if m.choiceOf i = some true then
      match m.blocks b with
      | some blk => if blk.alive = true ∧ blk.isObject = true ∧ (0 : Nat) ≤ blk.size ∧ 0 ≤ ((0 : Nat) : Int) + k ∧
          ((0 : Nat) : Int) + k ≤ blk.size then some (.blk b (((0 : Nat) : Int) + k).toNat s) else none
      | none => none
    else none
  | _, _ => none

@[simp] theorem litC_blk (m : Mem) (b off : Nat) (s : PtrSub) : litC m (.blk b off s) = .blk b off s := rfl

@[simp] theorem litC_addr (m : Mem) (a : BitVec 64) : litC m (.addr a) = .addr a := rfl

/-- An ambiguous pointer moves as the pointer to its upper block's start
does, if its class is committed to that block. -/
theorem addPtr_amb (m : Mem) (b₁ b₂ i : Nat) (s : PtrSub) (k : Int) :
    addPtr m (.amb b₁ b₂ i s) k = if m.choiceOf i = some true then addPtr m (.blk b₂ 0 s) k else none := rfl

/-- `addPtr` of a pointer is `addPtr` of its literal (`litC`). -/
theorem addPtr_litC (m : Mem) (q : Ptr) (k : Int) : addPtr m q k = addPtr m (litC m q) k := by
  cases q with
  | amb b₁ b₂ i s =>
    simp only [litC]
    split
    · rename_i h; simp only [addPtr, h, ↓reduceIte]
    · rename_i h; simp [addPtr, h]
  | _ => rfl

/-- A pointer whose literal is a block pointer: that pointer, or an
ambiguity committed to its upper block, at offset 0. -/
theorem litC_eq_blk {m : Mem} {q : Ptr} {b off : Nat} {s : PtrSub} (h : litC m q = .blk b off s) :
    q = .blk b off s ∨ ∃ b₁ i, q = .amb b₁ b i s ∧ off = 0 ∧ m.choiceOf i = some true := by
  cases q with
  | amb b₁ b₂ i s' =>
    simp only [litC] at h
    split at h
    · rename_i hc; cases h; exact .inr ⟨b₁, i, rfl, rfl, hc⟩
    · cases h
  | _ => simp only [litC] at h; exact .inl h

/-- The memory reads a pointer whose literal is a block pointer as that
literal (`Mem.norm`). -/
theorem norm_of_litC {m : Mem} {q : Ptr} {b off : Nat} {s : PtrSub} (h : litC m q = .blk b off s) :
    m.norm q = .blk b off s := by
  rcases litC_eq_blk h with rfl | ⟨b₁, i, rfl, rfl, hc⟩
  · rfl
  · simp [Mem.norm, hc]

/-- A commit of a pointer whose literal is a block pointer changes
nothing. -/
theorem commit_of_litC {m : Mem} {q : Ptr} {b off : Nat} {s : PtrSub} (h : litC m q = .blk b off s)
    (second : Bool) : m.commit q second = m := by
  rcases litC_eq_blk h with rfl | ⟨b₁, i, rfl, rfl, hc⟩
  · rfl
  · simp [Mem.commit, hc]

theorem commitAdd_of_litC {m : Mem} {q : Ptr} {b off : Nat} {s : PtrSub} (h : litC m q = .blk b off s)
    (k : Int) : m.commitAdd q k = m := by
  unfold Mem.commitAdd; split
  · rfl
  · exact commit_of_litC h _

/-- The lvalue designates no object declared `volatile` (`namedObj`, as
`VolTouch` judges an access by designation): an element of an array
whose declaration is not `volatile`, say. -/
def volFree (X : Ctx) (e : Ast.Expr) : Bool :=
  match namedObj X e with
  | some (_, v, _, _) => !v
  | none => true

/-- Block `b` is a live object (`Mem.isLiveObject`), as a `Bool`. -/
def liveObjB (m : Mem) (b : BlockId) : Bool :=
  match m.blocks b with
  | some blk => blk.alive && blk.isObject
  | none => false

/-- The value of `p - q` (`Red.ptrDiff`) for two pointers into one live
object block, the byte distance `o₁ - o₂` of their raw offsets a
multiple of the element size `sz` and the quotient representable in the
result's type. The check is the block's (`Mem.SameObj.blk`), not C's
same array (C17 6.5.6p9): it neither bounds the offsets nor asks one
array subobject, so element pointers into two rows of one matrix
(`&a[1][0] - &a[0][0]` for `int a[2][3]`) have a difference here, the model's choice documented in docs/C-SEMANTICS.md
(`Mem.SameObj`). -/
def ptrDiffVal (T : Target) (m : Mem) (k : IntKind) (sz : Nat) : Ptr → Ptr → Option Int
  | .blk b₁ o₁ _, .blk b₂ o₂ _ =>
    if b₁ = b₂ ∧ liveObjB m b₁ = true ∧ 0 < sz ∧ ((o₁ : Int) - o₂) % (sz : Int) = 0 ∧
        InRange T k (((o₁ : Int) - o₂) / sz) then some (((o₁ : Int) - o₂) / sz) else none
  | _, _ => none

/-- **The member `i` of the structure or union of entry `c`** in the
object at `q` (`Red.member`, C17 6.5.2.3p3, p4): `off + offset` within
the same block, the member's offset its unit's table entry gives
(6.7.2.1p15, p16), when the whole structure or union fits from `q` in a
live object (`addPtr` by its size, as `Red.member`'s `Mem.PtrAdd` by the
size checks) and the offset is at most the size. Only block pointers
(`.blk`) are covered: `none` otherwise. An ambiguous pointer (`.amb`)
is one whose provenance `Red.member` may resolve and commit, which is
left to other rules. A raw integer address (`.addr a`) has no
`Red.member` step at all (`Mem.norm` keeps it and `Mem.PtrAdd` has no
case for it), even if a live structure is at `a`: `Red.member` never
re-resolves an existing `.addr`. When a pointer is reconstructed from a
numeric address, one with provenance comes instead from `Mem.IntToPtr`, which gives `.blk` or `.amb` when it finds
candidate blocks, at an integer-to-pointer conversion (`Conv.intToPtr`,
the model's choice for C17 6.3.2.3p5), at a foreign call's pointer
result (`OfAbi.ptr`), or at a pointer load of bytes other than a whole
stored pointer (`Mem.Decode.ptrInts`). (Sketch; the definition is normative.) -/
def memberPtr (X : Ctx) (m : Mem) (c : CompositeId) (i : Nat) : Ptr → Option Ptr
  | .blk b off s =>
    match memberOf (X.L.comps X.act.unit) c i, compSize (X.L.comps X.act.unit) c with
    | some mb, some sz =>
      if mb.offset ≤ sz ∧ (addPtr m (.blk b off s) sz).isSome then some (.blk b (off + mb.offset) s) else none
    | _, _ => none
  | _ => none

/-- **The pointer an array designator decays to** (`Red.arrayDecay`,
C17 6.3.2.1p3), for three designator forms: a named array variable
(`.var`) or a member array at offset 0 of a named variable, such as
`w.b` for a union `w`, decay to the start of the variable's block; a
string literal (`.stringLit`, C17 6.4.5p6) to the start of the block
the unit's startup gives it (`Red.stringLit`). The decay is checked by
`DecayOK`, of the extent and alignment `decayExtent` supplies: not a member array at
another offset or of another designator; and only an
array of a size known at compile time (`runtimeArray`): the extent of a
variable length array is read from memory. (Sketch; the definition is normative.) -/
def decayPtr (X : Ctx) (m : Mem) : Ast.Expr → Option Ptr
  | .mk (.var r) t .lvalue l =>
    if runtimeArray t.ty then none else
    match refBlock X r, decayExtent X.L X.act m (.mk (.var r) t .lvalue l) with
    | some b, (n, al) => match m.blocks b with
      | some blk => if DecayOK blk n al then some (.blk b 0 .whole) else none
      | none => none
    | none, _ => none
  | .mk (.member (.mk (.var r) tv .lvalue lv) c i) t .lvalue l =>
    if runtimeArray t.ty then none else
    match refBlock X r, decayExtent X.L X.act m (.mk (.member (.mk (.var r) tv .lvalue lv) c i) t .lvalue l) with
    | some b, (n, al) => match m.blocks b with
      | some blk =>
        if memberPtr X m c i (.blk b 0 .whole) = some (.blk b 0 .whole) ∧ DecayOK blk n al then some (.blk b 0 .whole) else none
      | none => none
    | none, _ => none
  | .mk (.stringLit s) t .lvalue l =>
    if runtimeArray t.ty then none else
    match X.L.strBlock X.act.unit s, decayExtent X.L X.act m (.mk (.stringLit s) t .lvalue l) with
    | some b, (n, al) => match m.blocks b with
      | some blk => if DecayOK blk n al then some (.blk b 0 .whole) else none
      | none => none
    | none, _ => none
  | _ => none

/-- **A conversion between pointer types** (`Conv.ptrToPtr`, C17
6.3.2.3p1, p2, p7), in a supported subset: it keeps the pointer from `src` to
a pointer to `q` when it only adds qualifiers (`addsQuals`) or converts
from a pointer to qualified or unqualified `void` (`fromVoidPtr`, which `Conv.ptrToPtr` accepts with no
alignment check, the model's exception to 6.3.2.3p7; docs/C-SEMANTICS.md,
*Alignment*), both tried first and keeping any pointer, or when the pointer is a block pointer of a live block aligned to the
alignment a pointer to `q` must have (`ptrAlign`) by its recorded
alignment or its fixed address (`BlkAligned`, as for a block `malloc`
gives), with the offset a multiple of it, so that it is aligned in every
placement (`BlkAligned.aligned`). An ordinary character pointee, with no stronger
alignment on it, asks alignment 1. Both types must be pointer types
(`ConvInSlice`). The qualifier and `void *` cases keep any pointer,
block or not (a null `.addr 0`, a foreign address or an ambiguous
pointer included). An ambiguous pointer
(`.amb`, such as a stored `malloc` result whose address is also one past
another block), when neither `addsQuals` nor `fromVoidPtr` applies, is
kept when `q` asks alignment 1 (`void *`, `char *`),
which every pointer meets in every placement, whatever `Mem.norm` makes
of it in the memory of the step; to a type aligned more than 1 it is
not covered (`none`), since its normalised block depends on the
memory's recorded choice (`Mem.choiceOf`), which the relations between
memories here (`LiveLE`, `CellsLE`) do not keep. Otherwise the alignment
case asks for a block pointer. `ptrVal` applies it to the frontend's
`.conv .pointerToPointer` nodes only; an identity cast (`.conv .cast`)
is not one (`ptrVal` keeps its pointer by `castSameB`). So other defined conversions, those that
do more than add qualifiers and are not from `void *`, give `none`, not
their result: of a null pointer (`.addr 0`, which 6.3.2.3p4 converts to
null) or another `.addr` pointer, of a pointer whose block is aligned for `q` neither
by its recorded alignment nor by its fixed address (`BlkAligned`; one
aligned only by a placement other constraints force), of an ambiguous
pointer to a type aligned more than 1 (above), and of the
implicit removal of a qualifier from an operand of a comparison
(`Red.convQualImplicit`, which keeps the pointer, aligned or not:
`p == q` for `int *p` and `const int *q`, C17 6.5.9p2, p6) where the
ordinary checks above fail; where they pass, `castPtr` keeps the pointer
for it too. (Sketch; the definition is normative.) -/
def castPtr (X : Ctx) (m : Mem) (src dst : CType) (p : Ptr) : Option Ptr :=
  match src, dst with
  | .pointer _, .pointer q =>
    if addsQuals src q = true ∨ fromVoidPtr src = true then some p else
    match p with
    | .blk b off _ => match m.blocks b with
      | some blk =>
        if blk.alive = true ∧ ptrAlign X.L.target (X.L.prog X.act.unit) q ∣ off ∧
          BlkAligned blk (ptrAlign X.L.target (X.L.prog X.act.unit) q)
        then some p else none
      | none => none
    | .amb .. => if ptrAlign X.L.target (X.L.prog X.act.unit) q = 1 then some p else none
    | _ => none
  | _, _ => none

/-- A pointer type: the destination `Conv.nullInt` and `Conv.nullPtr`
take in the slice (`ConvInSlice`'s `nullToPointer`, which also admits
`nullptr_t`, not taken here). -/
def ptrDst : CType → Bool
  | .pointer _ => true
  | _ => false

theorem ptrDst_iff {t : CType} : ptrDst t = true ↔ ∃ q, t = .pointer q := by
  cases t <;> simp [ptrDst]

/-- A cast of a pointer to a compatible type, the identity casts the
frontend elaborates as `.conv .cast` (`(char *)s` for `char *s`, C17
6.5.4p5 and 6.3p2): `C.CastSame`'s pointer case, which `Conv.castPtr`
takes, keeping the pointer. -/
def castSameB (src dst : CType) : Bool :=
  match src with
  | .pointer _ => tyCompat src dst
  | _ => false

theorem castSameB_iff {src dst : CType} (h : castSameB src dst = true) :
    ∃ q, src = .pointer q ∧ tyCompat src dst = true := by
  unfold castSameB at h
  split at h
  · exact ⟨_, rfl, h⟩
  · cases h

mutual
/-- **The value of a pure scalar expression** (module documentation). -/
def pureVal (X : Ctx) (m : Mem) : Ast.Expr → Option Int
  | .mk (.intConst v) _ _ _ => some v
  | .mk (.conv .lvalue (.mk (.var r) t .lvalue _) _ _ _) _ _ _ => readVal X m r t
  | .mk (.conv .lvalue (.mk (.deref p sb) t .lvalue l) _ _ _) _ _ _ =>
    if intTy t && volFree X (.mk (.deref p sb) t .lvalue l) then
      match ptrVal X m p, accessOf X.L.target (X.L.enums X.act.unit) t with
      | some (.blk b off _), some (.int n s, al) => cellValAt m b off n s al
      | _, _ => none
    else none
  | .mk (.conv .lvalue (.mk (.member e c i) t .lvalue l) _ _ _) _ _ _ =>
    if intTy t && volFree X (.mk (.member e c i) t .lvalue l) then
      match locVal X m (.mk (.member e c i) t .lvalue l), accessOf X.L.target (X.L.enums X.act.unit) t with
      | some (.blk b off _), some (.int n s, al) => cellValAt m b off n s al
      | _, _ => none
    else none
  | .mk (.conv k e _ _ _) ty _ _ =>
    if intConvKind k && intTy e.ty then
      match ty.ty with
      | .int k₂ => (pureVal X m e).map (convInt X.L.target k₂)
      | _ => none
    else none
  | .mk (.arith o k a b _) _ _ _ =>
    if intTy a.ty && intTy b.ty then
      match arithIntOf k, pureVal X m a, pureVal X m b with
      | some (s, w), some x, some y => intArith o s w x y
      | _, _, _ => none
    else none
  | .mk (.cmp o k a b _) _ _ _ =>
    if cmpIsInt k && intTy a.ty && intTy b.ty then
      match pureVal X m a, pureVal X m b with
      | some x, some y => some (if cmpNum o x y then 1 else 0)
      | _, _ => none
    else none
  | .mk (.unary op k a) _ _ _ =>
    if intTy a.ty then
      match arithIntOf k, pureVal X m a with
      | some (s, w), some x => intUnary op s w x
      | _, _ => none
    else none
  | .mk (.logNot a) _ _ _ =>
    if intTy a.ty then (pureVal X m a).map fun x => if x = 0 then 1 else 0 else none
  | .mk (.ptrDiff a b sz) ty _ _ =>
    match ty.ty, ptrVal X m a, ptrVal X m b with
    | .int k, some p, some q => ptrDiffVal X.L.target m k sz p q
    | _, _, _ => none
  | .mk (.sizeofType _ v _) _ _ _ => some v
  | _ => none

/-- **The value of a pure pointer expression** (module documentation). -/
def ptrVal (X : Ctx) (m : Mem) : Ast.Expr → Option Ptr
  | .mk (.conv .lvalue (.mk (.var r) t .lvalue _) _ _ _) _ _ _ => readPtr X m r t
  | .mk (.conv .lvalue (.mk (.member e c i) t .lvalue l) _ _ _) _ _ _ =>
    if ptrTy t && volFree X (.mk (.member e c i) t .lvalue l) then
      match locVal X m (.mk (.member e c i) t .lvalue l), accessOf X.L.target (X.L.enums X.act.unit) t with
      | some (.blk b off _), some (.ptr, al) => ptrCellAt m b off al
      | some (.blk b off _), some (.fnPtr, al) => ptrCellAt m b off al
      | _, _ => none
    else none
  | .mk (.conv .arrayDecay a _ _ _) _ _ _ => decayPtr X m a
  | .mk (.conv .pointerToPointer e _ _ _) ty _ _ =>
    match ptrVal X m e with
    | some p => castPtr X m e.ty.ty ty.ty p
    | none => none
  | .mk (.ptrAdd a i sz sub) _ _ _ =>
    match ptrVal X m a, pureVal X m i with
    | some p, some n => addPtr m p ((if sub then -n else n) * sz)
    | _, _ => none
  | .mk (.addrOf a) _ _ _ => locVal X m a
  | .mk (.conv .cast e _ _ _) ty _ _ =>
    match ptrVal X m e with
    | some p => if castSameB e.ty.ty ty.ty then some p else none
    | none => none
  | .mk (.conv .nullToPointer e _ _ _) ty _ _ =>
    match ptrVal X m e with
    | some p => if ptrDst ty.ty then some p else none
    | none => if ptrDst ty.ty ∧ pureVal X m e = some 0 then some (.addr 0) else none
  | _ => none

/-- **The runtime designator of an lvalue** (module documentation): a
variable's block, the value of `p` for `*p` (for a `p` whose evaluation
is defined, possibly null or otherwise not an object: C17 6.5.3.2p3
permits `&*p`, p4 forbids the access; the model reads a pointer stored
before its object's lifetime ended, indeterminate under 6.2.4p2, back as
the same `Ptr`), a
member of the structure or union such an lvalue designates
(`memberPtr`, which checks the composite fits). Loads and stores check
access separately: a load by `ReadOK`, a store by `SlotAt` (`ReadOK` and
a writable block). (Sketch; the definition is normative.) -/
def locVal (X : Ctx) (m : Mem) : Ast.Expr → Option Ptr
  | .mk (.var r) _ .lvalue _ => (refBlock X r).map fun b => .blk b 0 .whole
  | .mk (.deref p _) _ .lvalue _ => ptrVal X m p
  | .mk (.member e c i) _ .lvalue _ =>
    match locVal X m e with
    | some q => memberPtr X m c i q
    | none => none
  | _ => none
end

/-- The work left in a source expression. -/
def ew : Ast.Expr → Nat
  | .mk (.conv _ e _ _ _) _ _ _ => ew e + 2
  | .mk (.arith _ _ a b _) _ _ _ => ew a + ew b + 2
  | .mk (.cmp _ _ a b _) _ _ _ => ew a + ew b + 2
  | .mk (.ptrAdd a i _ _) _ _ _ => ew a + ew i + 2
  | .mk (.deref e _) _ _ _ => ew e + 2
  | .mk (.unary _ _ e) _ _ _ => ew e + 2
  | .mk (.logNot e) _ _ _ => ew e + 2
  | .mk (.ptrDiff a b _) _ _ _ => ew a + ew b + 2
  | .mk (.member e _ _) _ _ _ => ew e + 2
  | .mk (.addrOf e) _ _ _ => ew e + 2
  | _ => 1

mutual
/-- The work left in a runtime expression. -/
def W : RExpr → Nat
  | .src e => ew e
  | .op _ _ kids => Wl kids + 1
  | .seqd _ _ _ e => W e + 1
  | .pend _ e => W e + 1
  | _ => 0

def Wl : List RExpr → Nat
  | [] => 0
  | k :: ks => W k + Wl ks
end

/-- A footprint of reads only. -/
def Reads (fp : Footprint) : Prop := ∀ t ∈ fp, t.write = false

/-- A subexpression the evaluation reaches is well defined: an rvalue
with a value (an integer, `pureVal`, or a pointer, `ptrVal`), or a
designator that designates: a variable that resolves to a block (whose
cell need not hold a value: the left operand of an assignment is not
read; a read is `readVal`/`cellVal`), `*p` with `p` a pointer
(whose object is checked by the read, `pureVal`), a member that
`locVal` designates, or a string literal that the unit's `strBlock`
finds. -/
def Good (X : Ctx) (m : Mem) (e : Ast.Expr) : Prop :=
  (pureVal X m e).isSome ∨ (∃ r t l, e = .mk (.var r) t .lvalue l ∧ (refBlock X r).isSome) ∨
    (ptrVal X m e).isSome ∨ (∃ p sb t l, e = .mk (.deref p sb) t .lvalue l ∧ (ptrVal X m p).isSome) ∨
    (∃ a c i t l, e = .mk (.member a c i) t .lvalue l ∧ (locVal X m e).isSome) ∨
    ∃ s t l, e = .mk (.stringLit s) t .lvalue l ∧ (X.L.strBlock X.act.unit s).isSome

/-- **`r` is `e` partly evaluated** (module documentation). -/
inductive PE (X : Ctx) (m : Mem) : Ast.Expr → RExpr → Prop
  | src {e} : Good X m e → PE X m e (.src e)
  | val {e v fp} : pureVal X m e = some v → Reads fp → PE X m e (.val (.int v) fp)
  | loc {r t l b} : refBlock X r = some b → PE X m (.mk (.var r) t .lvalue l) (.loc (.blk b 0 .whole) [])
  | load {r t l cst fe rp ty cat loc k} : (pureVal X m (.mk (.conv .lvalue (.mk (.var r) t .lvalue l) cst fe rp) ty cat loc)).isSome →
      PE X m (.mk (.var r) t .lvalue l) k →
      PE X m (.mk (.conv .lvalue (.mk (.var r) t .lvalue l) cst fe rp) ty cat loc)
        (.op (.conv .lvalue (.mk (.var r) t .lvalue l) cst fe rp) ty [k])
  | arith {o k a b fe ty cat loc ka kb} : (pureVal X m (.mk (.arith o k a b fe) ty cat loc)).isSome →
      PE X m a ka → PE X m b kb → PE X m (.mk (.arith o k a b fe) ty cat loc) (.op (.arith o k a b fe) ty [ka, kb])
  | cmp {o k a b fe ty cat loc ka kb} : (pureVal X m (.mk (.cmp o k a b fe) ty cat loc)).isSome →
      PE X m a ka → PE X m b kb → PE X m (.mk (.cmp o k a b fe) ty cat loc) (.op (.cmp o k a b fe) ty [ka, kb])
  | conv {k e cst fe rp ty cat loc ke} : intConvKind k = true → (pureVal X m (.mk (.conv k e cst fe rp) ty cat loc)).isSome →
      PE X m e ke → PE X m (.mk (.conv k e cst fe rp) ty cat loc) (.op (.conv k e cst fe rp) ty [ke])
  /-- A pointer value. -/
  | ptr {e p fp} : ptrVal X m e = some p → Reads fp → PE X m e (.val (.ptr p) fp)
  /-- An array variable, member or string literal decaying. -/
  | decay {a cst fe rp ty cat loc k} : (ptrVal X m (.mk (.conv .arrayDecay a cst fe rp) ty cat loc)).isSome →
      PE X m a k → PE X m (.mk (.conv .arrayDecay a cst fe rp) ty cat loc) (.op (.conv .arrayDecay a cst fe rp) ty [k])
  /-- Pointer arithmetic. -/
  | ptrAdd {a i sz sub ty cat loc ka ki} : (ptrVal X m (.mk (.ptrAdd a i sz sub) ty cat loc)).isSome →
      PE X m a ka → PE X m i ki → PE X m (.mk (.ptrAdd a i sz sub) ty cat loc) (.op (.ptrAdd a i sz sub) ty [ka, ki])
  /-- `*p` designated. -/
  | dloc {p sb t l q fp} : ptrVal X m p = some q → Reads fp → PE X m (.mk (.deref p sb) t .lvalue l) (.loc q fp)
  /-- `*p`, its operand partly evaluated. -/
  | deref {p sb t l k} : (ptrVal X m p).isSome → PE X m p k →
      PE X m (.mk (.deref p sb) t .lvalue l) (.op (.deref p sb) t [k])
  /-- A read through a pointer. -/
  | dload {p sb t l cst fe rp ty cat loc k} :
      (pureVal X m (.mk (.conv .lvalue (.mk (.deref p sb) t .lvalue l) cst fe rp) ty cat loc)).isSome →
      PE X m (.mk (.deref p sb) t .lvalue l) k →
      PE X m (.mk (.conv .lvalue (.mk (.deref p sb) t .lvalue l) cst fe rp) ty cat loc)
        (.op (.conv .lvalue (.mk (.deref p sb) t .lvalue l) cst fe rp) ty [k])
  /-- A read of a pointer variable. -/
  | pload {r t l cst fe rp ty cat loc k} :
      (ptrVal X m (.mk (.conv .lvalue (.mk (.var r) t .lvalue l) cst fe rp) ty cat loc)).isSome →
      PE X m (.mk (.var r) t .lvalue l) k →
      PE X m (.mk (.conv .lvalue (.mk (.var r) t .lvalue l) cst fe rp) ty cat loc)
        (.op (.conv .lvalue (.mk (.var r) t .lvalue l) cst fe rp) ty [k])
  /-- Unary minus or complement. -/
  | unary {op k a ty cat loc ka} : (pureVal X m (.mk (.unary op k a) ty cat loc)).isSome → PE X m a ka →
      PE X m (.mk (.unary op k a) ty cat loc) (.op (.unary op k a) ty [ka])
  /-- Logical negation. -/
  | logNot {a ty cat loc ka} : (pureVal X m (.mk (.logNot a) ty cat loc)).isSome → PE X m a ka →
      PE X m (.mk (.logNot a) ty cat loc) (.op (.logNot a) ty [ka])
  /-- Pointer subtraction. -/
  | ptrDiff {a b sz ty cat loc ka kb} : (pureVal X m (.mk (.ptrDiff a b sz) ty cat loc)).isSome →
      PE X m a ka → PE X m b kb → PE X m (.mk (.ptrDiff a b sz) ty cat loc) (.op (.ptrDiff a b sz) ty [ka, kb])
  /-- A string literal designated (`Red.stringLit`: its startup block). -/
  | sloc {s t l b} : X.L.strBlock X.act.unit s = some b → PE X m (.mk (.stringLit s) t .lvalue l) (.loc (.blk b 0 .whole) [])
  /-- A member designated. -/
  | mloc {a c i t l q fp} : locVal X m (.mk (.member a c i) t .lvalue l) = some q → Reads fp →
      PE X m (.mk (.member a c i) t .lvalue l) (.loc q fp)
  /-- A member, its structure or union partly designated. -/
  | member {a c i t l k} : (locVal X m (.mk (.member a c i) t .lvalue l)).isSome → PE X m a k →
      PE X m (.mk (.member a c i) t .lvalue l) (.op (.member a c i) t [k])
  /-- An integer read of a member. -/
  | mload {a c i t l cst fe rp ty cat loc k} :
      (pureVal X m (.mk (.conv .lvalue (.mk (.member a c i) t .lvalue l) cst fe rp) ty cat loc)).isSome →
      PE X m (.mk (.member a c i) t .lvalue l) k →
      PE X m (.mk (.conv .lvalue (.mk (.member a c i) t .lvalue l) cst fe rp) ty cat loc)
        (.op (.conv .lvalue (.mk (.member a c i) t .lvalue l) cst fe rp) ty [k])
  /-- A pointer read of a member. -/
  | mpload {a c i t l cst fe rp ty cat loc k} :
      (ptrVal X m (.mk (.conv .lvalue (.mk (.member a c i) t .lvalue l) cst fe rp) ty cat loc)).isSome →
      PE X m (.mk (.member a c i) t .lvalue l) k →
      PE X m (.mk (.conv .lvalue (.mk (.member a c i) t .lvalue l) cst fe rp) ty cat loc)
        (.op (.conv .lvalue (.mk (.member a c i) t .lvalue l) cst fe rp) ty [k])
  /-- `&a`, its operand partly designated. -/
  | addrOf {a ty cat loc k} : (ptrVal X m (.mk (.addrOf a) ty cat loc)).isSome → PE X m a k →
      PE X m (.mk (.addrOf a) ty cat loc) (.op (.addrOf a) ty [k])
  /-- A conversion between pointer types. -/
  | pconv {e cst fe rp ty cat loc k} : (ptrVal X m (.mk (.conv .pointerToPointer e cst fe rp) ty cat loc)).isSome →
      PE X m e k → PE X m (.mk (.conv .pointerToPointer e cst fe rp) ty cat loc) (.op (.conv .pointerToPointer e cst fe rp) ty [k])
  /-- An identity cast of a pointer (`castSameB`). -/
  | pcast {e cst fe rp ty cat loc k} : (ptrVal X m (.mk (.conv .cast e cst fe rp) ty cat loc)).isSome →
      PE X m e k → PE X m (.mk (.conv .cast e cst fe rp) ty cat loc) (.op (.conv .cast e cst fe rp) ty [k])
  /-- A null pointer constant converted to a pointer type, or a pointer
  converted by `nullToPointer` (`Conv.nullInt`, `Conv.nullPtr`, C17
  6.3.2.3p3): `NULL` is `0` converted twice. -/
  | pnull {e cst fe rp ty cat loc k} : (ptrVal X m (.mk (.conv .nullToPointer e cst fe rp) ty cat loc)).isSome →
      PE X m e k → PE X m (.mk (.conv .nullToPointer e cst fe rp) ty cat loc) (.op (.conv .nullToPointer e cst fe rp) ty [k])

/-! ### The shapes of pure expressions -/

theorem readVal_some {X : Ctx} {m : Mem} {r : VarRef} {t : QualType} {v : Int} (h : readVal X m r t = some v) :
    intTy t = true ∧ declVol X r = false ∧ ∃ b n s al, refBlock X r = some b ∧
      accessOf X.L.target (X.L.enums X.act.unit) t = some (.int n s, al) ∧ cellVal m b n s al = some v := by
  unfold readVal at h
  split at h
  · rename_i hc
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
    split at h
    · rename_i b n s al hb ha
      exact ⟨hc.1, hc.2, b, n, s, al, hb, ha, h⟩
    · cases h
  · cases h

theorem isSome_iff {o : Option Int} : o.isSome ↔ ∃ v, o = some v := by
  cases o <;> simp

/-- The forms of a pure expression with a value. -/
theorem pureVal_cases {X : Ctx} {m : Mem} {e : Ast.Expr} {v : Int} (h : pureVal X m e = some v) :
    (∃ ty cat loc, e = .mk (.intConst v) ty cat loc) ∨
    (∃ r t l cst fe rp ty cat loc, e = .mk (.conv .lvalue (.mk (.var r) t .lvalue l) cst fe rp) ty cat loc ∧
      readVal X m r t = some v) ∨
    (∃ o k a b fe ty cat loc s w x y, e = .mk (.arith o k a b fe) ty cat loc ∧ intTy a.ty = true ∧
      intTy b.ty = true ∧ arithIntOf k = some (s, w) ∧ pureVal X m a = some x ∧ pureVal X m b = some y ∧
      intArith o s w x y = some v) ∨
    (∃ o k a b fe ty cat loc x y, e = .mk (.cmp o k a b fe) ty cat loc ∧ cmpIsInt k = true ∧ intTy a.ty = true ∧
      intTy b.ty = true ∧ pureVal X m a = some x ∧ pureVal X m b = some y ∧
      v = if cmpNum o x y then 1 else 0) ∨
    (∃ k e₁ cst fe rp ty cat loc k₂ x, e = .mk (.conv k e₁ cst fe rp) ty cat loc ∧ intConvKind k = true ∧
      intTy e₁.ty = true ∧ ty.ty = .int k₂ ∧ pureVal X m e₁ = some x ∧ v = convInt X.L.target k₂ x) ∨
    (∃ p sb t l cst fe rp ty cat loc b off ps n s al,
      e = .mk (.conv .lvalue (.mk (.deref p sb) t .lvalue l) cst fe rp) ty cat loc ∧ intTy t = true ∧
      volFree X (.mk (.deref p sb) t .lvalue l) = true ∧ ptrVal X m p = some (.blk b off ps) ∧
      accessOf X.L.target (X.L.enums X.act.unit) t = some (.int n s, al) ∧ cellValAt m b off n s al = some v) ∨
    (∃ op k a ty cat loc s w x, e = .mk (.unary op k a) ty cat loc ∧ intTy a.ty = true ∧
      arithIntOf k = some (s, w) ∧ pureVal X m a = some x ∧ intUnary op s w x = some v) ∨
    (∃ a ty cat loc x, e = .mk (.logNot a) ty cat loc ∧ intTy a.ty = true ∧ pureVal X m a = some x ∧
      v = if x = 0 then 1 else 0) ∨
    (∃ a b sz ty cat loc k p q, e = .mk (.ptrDiff a b sz) ty cat loc ∧ ty.ty = .int k ∧ ptrVal X m a = some p ∧
      ptrVal X m b = some q ∧ ptrDiffVal X.L.target m k sz p q = some v) ∨
    (∃ a c i t l cst fe rp ty cat loc b off ps n s al,
      e = .mk (.conv .lvalue (.mk (.member a c i) t .lvalue l) cst fe rp) ty cat loc ∧ intTy t = true ∧
      volFree X (.mk (.member a c i) t .lvalue l) = true ∧ locVal X m (.mk (.member a c i) t .lvalue l) = some (.blk b off ps) ∧
      accessOf X.L.target (X.L.enums X.act.unit) t = some (.int n s, al) ∧ cellValAt m b off n s al = some v) ∨
    (∃ t e₁ ty cat loc, ∃ k : Nat, e = .mk (.sizeofType t k e₁) ty cat loc ∧ v = k) := by
  unfold pureVal at h
  split at h
  · cases h; exact .inl ⟨_, _, _, rfl⟩
  · exact .inr (.inl ⟨_, _, _, _, _, _, _, _, _, rfl, h⟩)
  · rename_i p sb t l cst fe ty cat loc
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true] at hc
      split at h
      · rename_i b off sb' n s al hp ha
        exact .inr (.inr (.inr (.inr (.inr (.inl ⟨_, p, sb, t, l, cst, fe, ty, cat, loc, b, off, sb', n, s, al, rfl, hc.1, hc.2,
          hp, ha, h⟩)))))
      · cases h
    · cases h
  · rename_i a c i t l cst fe ty cat loc
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true] at hc
      split at h
      · rename_i b off sb' n s al hp ha
        exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨_, a, c, i, t, l, cst, fe, ty, cat, loc, b, off, sb', n,
          s, al, rfl, hc.1, hc.2, hp, ha, h⟩)))))))))
      · cases h
    · cases h
  · rename_i k e₁ cst fe ty cat loc _ _ _
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true] at hc
      split at h
      · rename_i k₂ hk₂
        obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp h
        exact .inr (.inr (.inr (.inr (.inl ⟨_, k, e₁, cst, fe, ty, cat, loc, k₂, x, rfl, hc.1, hc.2, hk₂, hx, rfl⟩))))
      · cases h
    · cases h
  · rename_i o k a b fe ty cat loc
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true] at hc
      split at h
      · rename_i s w x y hk hx hy
        exact .inr (.inr (.inl ⟨o, k, a, b, fe, ty, cat, loc, s, w, x, y, rfl, hc.1, hc.2, hk, hx, hy, h⟩))
      · cases h
    · cases h
  · rename_i o k a b fe ty cat loc
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true] at hc
      split at h
      · rename_i x y hx hy
        cases h
        exact .inr (.inr (.inr (.inl ⟨o, k, a, b, fe, ty, cat, loc, x, y, rfl, hc.1.1, hc.1.2, hc.2, hx, hy, rfl⟩)))
      · cases h
    · cases h
  · rename_i op k a ty cat loc
    split at h
    · rename_i hc
      split at h
      · rename_i s w x hk hx
        exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨op, k, a, ty, cat, loc, s, w, x, rfl, hc, hk, hx, h⟩))))))
      · cases h
    · cases h
  · rename_i a ty cat loc
    split at h
    · rename_i hc
      obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp h
      exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨a, ty, cat, loc, x, rfl, hc, hx, rfl⟩)))))))
    · cases h
  · rename_i a b sz ty cat loc
    split at h
    · rename_i k p q htk hp hq
      exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨a, b, sz, ty, cat, loc, k, p, q, rfl, htk, hp, hq,
        h⟩))))))))
    · cases h
  · cases h; exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨_, _, _, _, _, _, rfl, rfl⟩)))))))))
  · cases h

/-- **A `sizeof` of a type**, which the frontend folds to its value
`v` (C17 6.5.3.4p2), is that constant (`Red.sizeofType`). -/
@[simp] theorem pureVal_sizeofType {X : Ctx} {m : Mem} {t : QualType} {v : Nat} {e : Bool}
    {ty : QualType} {cat : ValueCat} {loc : SrcPos} :
    pureVal X m (.mk (.sizeofType t v e) ty cat loc) = some (v : Int) := by
  simp [pureVal]

/-! #### Inversions, one per form

Each states what a value of one form of `pureVal` gives, so that a proof
about a form need not take apart every case of `pureVal_cases`. -/

/-- An integer operation with a value. -/
theorem pureVal_arith_inv {X : Ctx} {m : Mem} {o : ArithOp} {k : ArithKind} {a b : Ast.Expr} {fe : Bool}
    {ty : QualType} {cat : ValueCat} {loc : SrcPos} {v : Int}
    (h : pureVal X m (.mk (.arith o k a b fe) ty cat loc) = some v) :
    intTy a.ty = true ∧ intTy b.ty = true ∧ ∃ s w x y, arithIntOf k = some (s, w) ∧ pureVal X m a = some x ∧
      pureVal X m b = some y ∧ intArith o s w x y = some v := by
  simp only [pureVal] at h
  split at h
  · rename_i hc
    simp only [Bool.and_eq_true] at hc
    split at h
    · rename_i s w x y hk hx hy
      exact ⟨hc.1, hc.2, s, w, x, y, hk, hx, hy, h⟩
    · cases h
  · cases h

/-- An integer comparison with a value. -/
theorem pureVal_cmp_inv {X : Ctx} {m : Mem} {o : CmpOp} {k : CmpKind} {a b : Ast.Expr} {fe : Bool}
    {ty : QualType} {cat : ValueCat} {loc : SrcPos} {v : Int}
    (h : pureVal X m (.mk (.cmp o k a b fe) ty cat loc) = some v) :
    cmpIsInt k = true ∧ intTy a.ty = true ∧ intTy b.ty = true ∧ ∃ x y, pureVal X m a = some x ∧
      pureVal X m b = some y ∧ v = if cmpNum o x y then 1 else 0 := by
  simp only [pureVal] at h
  split at h
  · rename_i hc
    simp only [Bool.and_eq_true] at hc
    split at h
    · rename_i x y hx hy
      cases h
      exact ⟨hc.1.1, hc.1.2, hc.2, x, y, hx, hy, rfl⟩
    · cases h
  · cases h

/-- A conversion between integer types with a value. -/
theorem pureVal_conv_inv {X : Ctx} {m : Mem} {k : ConvKind} {e₁ : Ast.Expr} {cst fe : Bool} {rp} {ty : QualType}
    {cat : ValueCat} {loc : SrcPos} {v : Int} (hk : intConvKind k = true)
    (h : pureVal X m (.mk (.conv k e₁ cst fe rp) ty cat loc) = some v) :
    intTy e₁.ty = true ∧ ∃ k₂ x, ty.ty = .int k₂ ∧ pureVal X m e₁ = some x ∧ v = convInt X.L.target k₂ x := by
  rcases pureVal_cases h with ⟨_, _, _, h'⟩ | ⟨_, _, _, _, _, _, _, _, _, h', -⟩ |
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, h', -⟩ | ⟨_, _, _, _, _, _, _, _, _, _, h', -⟩ |
    ⟨k', e', cst', fe', _, ty', cat', loc', k₂, x, h', -, hte, htk, hx, hvx⟩ |
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h', -⟩ | ⟨_, _, _, _, _, _, _, _, _, h', -⟩ |
    ⟨_, _, _, _, _, h', -⟩ | ⟨_, _, _, _, _, _, _, _, _, h', -⟩ |
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h', -⟩ | ⟨_, _, _, _, _, _, h', -⟩ <;> cases h' <;> try (simp [intConvKind] at hk; done)
  exact ⟨hte, k₂, x, htk, hx, hvx⟩

/-- A read through a pointer with a value. -/
theorem pureVal_dload_inv {X : Ctx} {m : Mem} {p : Ast.Expr} {sb : Bool} {t : QualType} {l : SrcPos}
    {cst fe : Bool} {rp} {ty : QualType} {cat : ValueCat} {loc : SrcPos} {v : Int}
    (h : pureVal X m (.mk (.conv .lvalue (.mk (.deref p sb) t .lvalue l) cst fe rp) ty cat loc) = some v) :
    intTy t = true ∧ volFree X (.mk (.deref p sb) t .lvalue l) = true ∧ ∃ b off ps n s al,
      ptrVal X m p = some (.blk b off ps) ∧ accessOf X.L.target (X.L.enums X.act.unit) t = some (.int n s, al) ∧
      cellValAt m b off n s al = some v := by
  simp only [pureVal] at h
  split at h
  · rename_i hc
    simp only [Bool.and_eq_true] at hc
    split at h
    · rename_i b off sb' n s al hp ha
      exact ⟨hc.1, hc.2, b, off, sb', n, s, al, hp, ha, h⟩
    · cases h
  · cases h

/-- Unary minus or complement with a value. -/
theorem pureVal_unary_inv {X : Ctx} {m : Mem} {op : UnaryArith} {k : ArithKind} {a : Ast.Expr} {ty : QualType}
    {cat : ValueCat} {loc : SrcPos} {v : Int} (h : pureVal X m (.mk (.unary op k a) ty cat loc) = some v) :
    intTy a.ty = true ∧ ∃ s w x, arithIntOf k = some (s, w) ∧ pureVal X m a = some x ∧ intUnary op s w x = some v := by
  simp only [pureVal] at h
  split at h
  · rename_i hc
    split at h
    · rename_i s w x hk hx
      exact ⟨hc, s, w, x, hk, hx, h⟩
    · cases h
  · cases h

/-- Logical negation with a value. -/
theorem pureVal_logNot_inv {X : Ctx} {m : Mem} {a : Ast.Expr} {ty : QualType} {cat : ValueCat} {loc : SrcPos}
    {v : Int} (h : pureVal X m (.mk (.logNot a) ty cat loc) = some v) :
    intTy a.ty = true ∧ ∃ x, pureVal X m a = some x ∧ v = if x = 0 then 1 else 0 := by
  simp only [pureVal] at h
  split at h
  · rename_i hc
    obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp h
    exact ⟨hc, x, hx, rfl⟩
  · cases h

theorem liveObjB_iff {m : Mem} {b : BlockId} : liveObjB m b = true ↔ m.isLiveObject b := by
  unfold liveObjB Mem.isLiveObject
  cases m.blocks b <;> simp

/-- A pointer difference with a value. -/
theorem ptrDiffVal_some {T : Target} {m : Mem} {k : IntKind} {sz : Nat} {p q : Ptr} {v : Int}
    (h : ptrDiffVal T m k sz p q = some v) :
    ∃ b o₁ o₂ s₁ s₂, p = .blk b o₁ s₁ ∧ q = .blk b o₂ s₂ ∧ m.isLiveObject b ∧ 0 < sz ∧ ((o₁ : Int) - o₂) % (sz : Int) = 0 ∧
      InRange T k v ∧ v = ((o₁ : Int) - o₂) / sz := by
  unfold ptrDiffVal at h
  split at h
  · rename_i b₁ o₁ s₁ b₂ o₂ s₂
    split at h
    · rename_i hc
      obtain ⟨rfl, hl, hsz, hd, hr⟩ := hc
      cases h
      exact ⟨b₁, o₁, o₂, s₁, s₂, rfl, rfl, liveObjB_iff.mp hl, hsz, hd, hr, rfl⟩
    · cases h
  · cases h

/-- `p - q` with a value. -/
theorem pureVal_ptrDiff_inv {X : Ctx} {m : Mem} {a b : Ast.Expr} {sz : Nat} {ty : QualType} {cat : ValueCat}
    {loc : SrcPos} {v : Int} (h : pureVal X m (.mk (.ptrDiff a b sz) ty cat loc) = some v) :
    ∃ k p q, ty.ty = .int k ∧ ptrVal X m a = some p ∧ ptrVal X m b = some q ∧
      ptrDiffVal X.L.target m k sz p q = some v := by
  simp only [pureVal] at h
  split at h
  · rename_i k p q htk hp hq
    exact ⟨k, p, q, htk, hp, hq, h⟩
  · cases h

/-- The facts of a read through a pointer with a value. -/
theorem dload_facts {X : Ctx} {m : Mem} {p : Ast.Expr} {sb : Bool} {t : QualType} {l : SrcPos} {cst fe : Bool} {rp}
    {ty : QualType} {cat : ValueCat} {loc : SrcPos}
    (hv : (pureVal X m (.mk (.conv .lvalue (.mk (.deref p sb) t .lvalue l) cst fe rp) ty cat loc)).isSome) :
    intTy t = true ∧ volFree X (.mk (.deref p sb) t .lvalue l) = true ∧ ∃ b off ps n s al v,
      ptrVal X m p = some (.blk b off ps) ∧ accessOf X.L.target (X.L.enums X.act.unit) t = some (.int n s, al) ∧
      cellValAt m b off n s al = some v := by
  obtain ⟨v, hv⟩ := isSome_iff.mp hv
  obtain ⟨hit, hvf, b, off, ps, n, s, al, hp, ha, hc⟩ := pureVal_dload_inv hv
  exact ⟨hit, hvf, b, off, ps, n, s, al, v, hp, ha, hc⟩

/-- The forms of a pure pointer expression with a value. -/
theorem ptrVal_cases {X : Ctx} {m : Mem} {e : Ast.Expr} {p : Ptr} (h : ptrVal X m e = some p) :
    (∃ a cst fe rp ty cat loc, e = .mk (.conv .arrayDecay a cst fe rp) ty cat loc ∧ decayPtr X m a = some p) ∨
    (∃ a i sz sub ty cat loc q n, e = .mk (.ptrAdd a i sz sub) ty cat loc ∧ ptrVal X m a = some q ∧
      pureVal X m i = some n ∧ addPtr m q ((if sub then -n else n) * sz) = some p) ∨
    (∃ r t l cst fe rp ty cat loc, e = .mk (.conv .lvalue (.mk (.var r) t .lvalue l) cst fe rp) ty cat loc ∧
      readPtr X m r t = some p) ∨
    (∃ a c i t l cst fe rp ty cat loc b off ps al ch,
      e = .mk (.conv .lvalue (.mk (.member a c i) t .lvalue l) cst fe rp) ty cat loc ∧ ptrTy t = true ∧
      volFree X (.mk (.member a c i) t .lvalue l) = true ∧ locVal X m (.mk (.member a c i) t .lvalue l) = some (.blk b off ps) ∧
      (ch = .ptr ∨ ch = .fnPtr) ∧ accessOf X.L.target (X.L.enums X.act.unit) t = some (ch, al) ∧ ptrCellAt m b off al = some p) ∨
    (∃ a cst fe rp ty cat loc q, e = .mk (.conv .pointerToPointer a cst fe rp) ty cat loc ∧ ptrVal X m a = some q ∧
      castPtr X m a.ty.ty ty.ty q = some p) ∨
    (∃ a ty cat loc, e = .mk (.addrOf a) ty cat loc ∧ locVal X m a = some p) ∨
    (∃ a cst fe rp ty cat loc, e = .mk (.conv .cast a cst fe rp) ty cat loc ∧ ptrVal X m a = some p ∧
      castSameB a.ty.ty ty.ty = true) ∨
    (∃ a cst fe rp ty cat loc, e = .mk (.conv .nullToPointer a cst fe rp) ty cat loc ∧ (∃ q, ty.ty = .pointer q) ∧
      (ptrVal X m a = some p ∨ (ptrVal X m a = none ∧ pureVal X m a = some 0 ∧ p = .addr 0))) := by
  unfold ptrVal at h
  split at h
  · exact .inr (.inr (.inl ⟨_, _, _, _, _, _, _, _, _, rfl, h⟩))
  · rename_i a c i t l cst fe ty cat loc
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true] at hc
      split at h
      · rename_i b off sb' al hq ha
        exact .inr (.inr (.inr (.inl ⟨_, a, c, i, t, l, cst, fe, ty, cat, loc, b, off, sb', al, _, rfl, hc.1, hc.2, hq, .inl rfl, ha, h⟩)))
      · rename_i b off sb' al hq ha
        exact .inr (.inr (.inr (.inl ⟨_, a, c, i, t, l, cst, fe, ty, cat, loc, b, off, sb', al, _, rfl, hc.1, hc.2, hq, .inr rfl, ha, h⟩)))
      · cases h
    · cases h
  · exact .inl ⟨_, _, _, _, _, _, _, rfl, h⟩
  · rename_i a cst fe ty cat loc
    split at h
    · rename_i q hq
      exact .inr (.inr (.inr (.inr (.inl ⟨_, a, cst, fe, ty, cat, loc, q, rfl, hq, h⟩))))
    · cases h
  · rename_i a i sz sub ty cat loc
    split at h
    · rename_i q n hq hn
      exact .inr (.inl ⟨a, i, sz, sub, ty, cat, loc, q, n, rfl, hq, hn, h⟩)
    · cases h
  · exact .inr (.inr (.inr (.inr (.inr (.inl ⟨_, _, _, _, rfl, h⟩)))))
  · split at h
    · rename_i q hq
      split at h
      · rename_i hc; cases h; exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨_, _, _, _, _, _, _, rfl, hq, hc⟩))))))
      · cases h
    · cases h
  · split at h
    · rename_i q hq
      split at h
      · rename_i hty; cases h
        exact .inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨_, _, _, _, _, _, _, rfl, ptrDst_iff.mp hty, .inl hq⟩))))))
      · cases h
    · rename_i hq
      split at h
      · rename_i h0; cases h
        exact .inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨_, _, _, _, _, _, _, rfl, ptrDst_iff.mp h0.1,
          .inr ⟨hq, h0.2, rfl⟩⟩))))))
      · cases h
  · cases h

theorem readPtr_some {X : Ctx} {m : Mem} {r : VarRef} {t : QualType} {p : Ptr} (h : readPtr X m r t = some p) :
    ptrTy t = true ∧ declVol X r = false ∧ ∃ b al c, refBlock X r = some b ∧ (c = .ptr ∨ c = .fnPtr) ∧
      accessOf X.L.target (X.L.enums X.act.unit) t = some (c, al) ∧ ptrCellAt m b 0 al = some p := by
  unfold readPtr at h
  split at h
  · rename_i hc
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
    split at h
    · rename_i b al hb ha
      exact ⟨hc.1, hc.2, b, al, _, hb, .inl rfl, ha, h⟩
    · rename_i b al hb ha
      exact ⟨hc.1, hc.2, b, al, _, hb, .inr rfl, ha, h⟩
    · cases h
  · cases h

theorem ptrTy_ty {t : QualType} (h : ptrTy t = true) : ∃ q, t.ty = .pointer q ∧ t.quals.volatile = false := by
  unfold ptrTy at h
  split at h
  · rename_i q hq; simp at h; exact ⟨q, hq, h⟩
  · cases h

theorem intTy_ptrTy {t : QualType} (h₁ : intTy t = true) (h₂ : ptrTy t = true) : False := by
  unfold intTy at h₁; unfold ptrTy at h₂
  split at h₁ <;> split at h₂ <;> simp_all

/-- A read of a pointer variable with a value. -/
theorem ptrVal_pload_inv {X : Ctx} {m : Mem} {r : VarRef} {t : QualType} {l : SrcPos} {cst fe : Bool} {rp}
    {ty : QualType} {cat : ValueCat} {loc : SrcPos} {p : Ptr}
    (h : ptrVal X m (.mk (.conv .lvalue (.mk (.var r) t .lvalue l) cst fe rp) ty cat loc) = some p) :
    readPtr X m r t = some p := by
  simpa [ptrVal] using h

theorem decayPtr_some {X : Ctx} {m : Mem} {a : Ast.Expr} {p : Ptr} (h : decayPtr X m a = some p) :
    (∃ r t l b blk, a = .mk (.var r) t .lvalue l ∧ runtimeArray t.ty = false ∧ refBlock X r = some b ∧
      m.blocks b = some blk ∧ DecayOK blk (decayExtent X.L X.act m a).1 (decayExtent X.L X.act m a).2 ∧
      p = .blk b 0 .whole) ∨
    (∃ r tv lv c i t l b blk, a = .mk (.member (.mk (.var r) tv .lvalue lv) c i) t .lvalue l ∧
      runtimeArray t.ty = false ∧ refBlock X r = some b ∧ memberPtr X m c i (.blk b 0 .whole) = some (.blk b 0 .whole) ∧
      m.blocks b = some blk ∧ DecayOK blk (decayExtent X.L X.act m a).1 (decayExtent X.L X.act m a).2 ∧
      p = .blk b 0 .whole) ∨
    (∃ s t l b blk, a = .mk (.stringLit s) t .lvalue l ∧ runtimeArray t.ty = false ∧
      X.L.strBlock X.act.unit s = some b ∧
      m.blocks b = some blk ∧ DecayOK blk (decayExtent X.L X.act m a).1 (decayExtent X.L X.act m a).2 ∧
      p = .blk b 0 .whole) := by
  unfold decayPtr at h
  split at h
  · rename_i r t l
    split at h
    · cases h
    · rename_i hrt
      split at h
      · rename_i b n al hb hx
        split at h
        · rename_i blk hblk
          split at h
          · rename_i hok
            cases h
            exact .inl ⟨r, t, l, b, blk, rfl, by simpa using hrt, hb, hblk, by rw [hx]; exact hok, rfl⟩
          · cases h
        · cases h
      · cases h
  · rename_i r tv lv c i t l
    split at h
    · cases h
    · rename_i hrt
      split at h
      · rename_i b n al hb hx
        split at h
        · rename_i blk hblk
          split at h
          · rename_i hok
            cases h
            exact .inr (.inl ⟨r, tv, lv, c, i, t, l, b, blk, rfl, by simpa using hrt, hb, hok.1, hblk,
              by rw [hx]; exact hok.2, rfl⟩)
          · cases h
        · cases h
      · cases h
  · rename_i s t l
    split at h
    · cases h
    · rename_i hrt
      split at h
      · rename_i b n al hb hx
        split at h
        · rename_i blk hblk
          split at h
          · rename_i hok
            cases h
            exact .inr (.inr ⟨s, t, l, b, blk, rfl, by simpa using hrt, hb, hblk, by rw [hx]; exact hok, rfl⟩)
          · cases h
        · cases h
      · cases h
  · cases h

/-- **A string literal decays to the start of its block**
(`Red.stringLit`, then `Red.arrayDecay`; C17 6.4.5p6, 6.3.2.1p3): the
block the unit's startup gives the literal, when the decay's check
(`DecayOK` for `decayExtent`) accepts it. -/
theorem decayPtr_stringLit {X : Ctx} {m : Mem} {s : String} {t : QualType} {l : SrcPos} {b : BlockId} {blk : Block}
    (hrt : runtimeArray t.ty = false) (hsb : X.L.strBlock X.act.unit s = some b) (hblk : m.blocks b = some blk)
    (hok : DecayOK blk (decayExtent X.L X.act m (.mk (.stringLit s) t .lvalue l)).1
      (decayExtent X.L X.act m (.mk (.stringLit s) t .lvalue l)).2) :
    decayPtr X m (.mk (.stringLit s) t .lvalue l) = some (.blk b 0 .whole) := by
  simp only [decayPtr, hrt, hsb, Bool.false_eq_true, ↓reduceIte]
  simp [hblk, hok]

theorem addPtr_some {m : Mem} {q p : Ptr} {k : Int} (h : addPtr m q k = some p) :
    ∃ b off s blk, litC m q = .blk b off s ∧ m.blocks b = some blk ∧ blk.alive = true ∧ blk.isObject = true ∧
      off ≤ blk.size ∧ 0 ≤ (off : Int) + k ∧ (off : Int) + k ≤ blk.size ∧ p = .blk b ((off : Int) + k).toNat s := by
  cases q with
  | blk b off s =>
    simp only [addPtr] at h
    split at h
    · rename_i blk hb
      split at h
      · rename_i hc
        cases h
        exact ⟨b, off, s, blk, rfl, hb, hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2, rfl⟩
      · cases h
    · cases h
  | amb b₁ b j sb =>
    simp only [addPtr] at h
    split at h
    · rename_i hi
      split at h
      · rename_i blk hb
        split at h
        · rename_i hc
          cases h
          exact ⟨b, 0, sb, blk, by simp [litC, hi], hb, hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2, rfl⟩
        · cases h
      · cases h
    · cases h
  | _ => simp [addPtr] at h

theorem ptrVal_add_inv {X : Ctx} {m : Mem} {a i : Ast.Expr} {sz : Nat} {sub : Bool} {ty : QualType} {cat : ValueCat}
    {loc : SrcPos} {p : Ptr} (h : ptrVal X m (.mk (.ptrAdd a i sz sub) ty cat loc) = some p) :
    ∃ q n, ptrVal X m a = some q ∧ pureVal X m i = some n ∧ addPtr m q ((if sub then -n else n) * sz) = some p := by
  simp only [ptrVal] at h
  split at h
  · rename_i q n hq hn; exact ⟨q, n, hq, hn, h⟩
  · cases h

/-! ### Positions in a partly evaluated expression -/

theorem Wl_set {kids : List RExpr} {i : Nat} {k k' : RExpr} (hk : kids[i]? = some k) (h : W k' < W k) :
    Wl (kids.set i k') < Wl kids := by
  induction kids generalizing i with
  | nil => simp at hk
  | cons x xs ih =>
    cases i with
    | zero => simp at hk; subst hk; simp [Wl]; omega
    | succ i => simp at hk; have := ih hk; simp [Wl]; omega

/-- A step at a position decreases the work of the whole. -/
theorem plug_W {r r₀ x r' : RExpr} (hp : Plug r r₀ x r') (h : W x < W r₀) : W r' < W r := by
  induction hp with
  | here => exact h
  | kid hk _ ih => simp only [W]; have := Wl_set hk (ih h); omega
  | seqd _ ih => simp only [W]; have := ih h; omega
  | pend _ ih => simp only [W]; have := ih h; omega

/-- **A position of a partly evaluated expression** is a partly
evaluated subexpression, and putting one back gives a partly evaluated
expression. -/
theorem plug_PE {X : Ctx} {m : Mem} {r r₀ x r' : RExpr} (hp : Plug r r₀ x r') :
    ∀ {e}, PE X m e r → ∃ e₀, PE X m e₀ r₀ ∧ (PE X m e₀ x → PE X m e r') := by
  induction hp with
  | here => intro e he; exact ⟨e, he, id⟩
  | @kid n ty kids i k r₀ x k' hk _ ih =>
    intro e he
    cases he with
    | load hv hk₀ =>
      match i, hk with
      | 0, hk =>
        simp at hk; subst hk
        obtain ⟨e₀, h1, h2⟩ := ih hk₀
        exact ⟨e₀, h1, fun hx => by simpa using PE.load hv (h2 hx)⟩
    | conv hk₁ hv hk₀ =>
      match i, hk with
      | 0, hk =>
        simp at hk; subst hk
        obtain ⟨e₀, h1, h2⟩ := ih hk₀
        exact ⟨e₀, h1, fun hx => by simpa using PE.conv hk₁ hv (h2 hx)⟩
    | arith hv ha hb =>
      match i, hk with
      | 0, hk =>
        simp at hk; subst hk
        obtain ⟨e₀, h1, h2⟩ := ih ha
        exact ⟨e₀, h1, fun hx => by simpa using PE.arith hv (h2 hx) hb⟩
      | 1, hk =>
        simp at hk; subst hk
        obtain ⟨e₀, h1, h2⟩ := ih hb
        exact ⟨e₀, h1, fun hx => by simpa using PE.arith hv ha (h2 hx)⟩
    | cmp hv ha hb =>
      match i, hk with
      | 0, hk =>
        simp at hk; subst hk
        obtain ⟨e₀, h1, h2⟩ := ih ha
        exact ⟨e₀, h1, fun hx => by simpa using PE.cmp hv (h2 hx) hb⟩
      | 1, hk =>
        simp at hk; subst hk
        obtain ⟨e₀, h1, h2⟩ := ih hb
        exact ⟨e₀, h1, fun hx => by simpa using PE.cmp hv ha (h2 hx)⟩
    | decay hv hk₀ =>
      match i, hk with
      | 0, hk =>
        simp at hk; subst hk
        obtain ⟨e₀, h1, h2⟩ := ih hk₀
        exact ⟨e₀, h1, fun hx => by simpa using PE.decay hv (h2 hx)⟩
    | deref hv hk₀ =>
      match i, hk with
      | 0, hk =>
        simp at hk; subst hk
        obtain ⟨e₀, h1, h2⟩ := ih hk₀
        exact ⟨e₀, h1, fun hx => by simpa using PE.deref hv (h2 hx)⟩
    | dload hv hk₀ =>
      match i, hk with
      | 0, hk =>
        simp at hk; subst hk
        obtain ⟨e₀, h1, h2⟩ := ih hk₀
        exact ⟨e₀, h1, fun hx => by simpa using PE.dload hv (h2 hx)⟩
    | pload hv hk₀ =>
      match i, hk with
      | 0, hk =>
        simp at hk; subst hk
        obtain ⟨e₀, h1, h2⟩ := ih hk₀
        exact ⟨e₀, h1, fun hx => by simpa using PE.pload hv (h2 hx)⟩
    | unary hv hk₀ =>
      match i, hk with
      | 0, hk =>
        simp at hk; subst hk
        obtain ⟨e₀, h1, h2⟩ := ih hk₀
        exact ⟨e₀, h1, fun hx => by simpa using PE.unary hv (h2 hx)⟩
    | logNot hv hk₀ =>
      match i, hk with
      | 0, hk =>
        simp at hk; subst hk
        obtain ⟨e₀, h1, h2⟩ := ih hk₀
        exact ⟨e₀, h1, fun hx => by simpa using PE.logNot hv (h2 hx)⟩
    | ptrAdd hv ha hb =>
      match i, hk with
      | 0, hk =>
        simp at hk; subst hk
        obtain ⟨e₀, h1, h2⟩ := ih ha
        exact ⟨e₀, h1, fun hx => by simpa using PE.ptrAdd hv (h2 hx) hb⟩
      | 1, hk =>
        simp at hk; subst hk
        obtain ⟨e₀, h1, h2⟩ := ih hb
        exact ⟨e₀, h1, fun hx => by simpa using PE.ptrAdd hv ha (h2 hx)⟩
    | ptrDiff hv ha hb =>
      match i, hk with
      | 0, hk =>
        simp at hk; subst hk
        obtain ⟨e₀, h1, h2⟩ := ih ha
        exact ⟨e₀, h1, fun hx => by simpa using PE.ptrDiff hv (h2 hx) hb⟩
      | 1, hk =>
        simp at hk; subst hk
        obtain ⟨e₀, h1, h2⟩ := ih hb
        exact ⟨e₀, h1, fun hx => by simpa using PE.ptrDiff hv ha (h2 hx)⟩
    | member hv hk₀ =>
      match i, hk with
      | 0, hk =>
        simp at hk; subst hk
        obtain ⟨e₀, h1, h2⟩ := ih hk₀
        exact ⟨e₀, h1, fun hx => by simpa using PE.member hv (h2 hx)⟩
    | mload hv hk₀ =>
      match i, hk with
      | 0, hk =>
        simp at hk; subst hk
        obtain ⟨e₀, h1, h2⟩ := ih hk₀
        exact ⟨e₀, h1, fun hx => by simpa using PE.mload hv (h2 hx)⟩
    | mpload hv hk₀ =>
      match i, hk with
      | 0, hk =>
        simp at hk; subst hk
        obtain ⟨e₀, h1, h2⟩ := ih hk₀
        exact ⟨e₀, h1, fun hx => by simpa using PE.mpload hv (h2 hx)⟩
    | addrOf hv hk₀ =>
      match i, hk with
      | 0, hk =>
        simp at hk; subst hk
        obtain ⟨e₀, h1, h2⟩ := ih hk₀
        exact ⟨e₀, h1, fun hx => by simpa using PE.addrOf hv (h2 hx)⟩
    | pconv hv hk₀ =>
      match i, hk with
      | 0, hk =>
        simp at hk; subst hk
        obtain ⟨e₀, h1, h2⟩ := ih hk₀
        exact ⟨e₀, h1, fun hx => by simpa using PE.pconv hv (h2 hx)⟩
    | pcast hv hk₀ =>
      match i, hk with
      | 0, hk =>
        simp at hk; subst hk
        obtain ⟨e₀, h1, h2⟩ := ih hk₀
        exact ⟨e₀, h1, fun hx => by simpa using PE.pcast hv (h2 hx)⟩
    | pnull hv hk₀ =>
      match i, hk with
      | 0, hk =>
        simp at hk; subst hk
        obtain ⟨e₀, h1, h2⟩ := ih hk₀
        exact ⟨e₀, h1, fun hx => by simpa using PE.pnull hv (h2 hx)⟩
  | seqd => intro e he; cases he
  | pend => intro e he; cases he

/-! ### Steps of the redexes -/

theorem reads_nil : Reads [] := fun _ h => by cases h

theorem reads_append {f g : Footprint} (hf : Reads f) (hg : Reads g) : Reads (f ++ g) := by
  intro t ht
  rcases List.mem_append.mp ht with h | h
  · exact hf t h
  · exact hg t h

theorem good_of_pureVal {X : Ctx} {m : Mem} {e : Ast.Expr} {v : Int} (h : pureVal X m e = some v) : Good X m e :=
  .inl (by simp [h])

theorem good_of_ptrVal {X : Ctx} {m : Mem} {e : Ast.Expr} {p : Ptr} (h : ptrVal X m e = some p) : Good X m e :=
  .inr (.inr (.inl (by simp [h])))

theorem isSome_iff' {α} {o : Option α} : o.isSome ↔ ∃ v, o = some v := by
  cases o <;> simp

/-- An expression with a pointer value has no integer value. -/
theorem pureVal_ptrVal {X : Ctx} {m : Mem} {e : Ast.Expr} {v : Int} {p : Ptr} (hv : pureVal X m e = some v)
    (hp : ptrVal X m e = some p) : False := by
  rcases ptrVal_cases hp with ⟨a, cst, fe, _, ty, cat, loc, rfl, -⟩ | ⟨a, i, sz, sub, ty, cat, loc, -, -, rfl, -⟩ |
    ⟨r, t, l, cst, fe, _, ty, cat, loc, rfl, hr⟩ | ⟨a, c, i, t, l, cst, fe, _, ty, cat, loc, b, off, _, al, _, rfl, hpt, -⟩ |
    ⟨a, cst, fe, _, ty, cat, loc, q, rfl, -⟩ | ⟨a, ty, cat, loc, rfl, -⟩ | ⟨a, cst, fe, _, ty, cat, loc, rfl, -, hc⟩ |
    ⟨a, cst, fe, _, ty, cat, loc, rfl, -⟩
  · simp [pureVal, intConvKind] at hv
  · simp [pureVal] at hv
  · simp only [pureVal] at hv
    exact intTy_ptrTy (readVal_some hv).1 (readPtr_some hr).1
  · simp only [pureVal] at hv
    split at hv
    · rename_i hc; simp only [Bool.and_eq_true] at hc; exact intTy_ptrTy hc.1 hpt
    · cases hv
  · simp [pureVal, intConvKind] at hv
  · simp [pureVal] at hv
  · obtain ⟨q, hq, -⟩ := castSameB_iff hc
    simp [pureVal, intTy, hq] at hv
  · simp [pureVal, intConvKind] at hv

theorem ptrVal_var {X : Ctx} {m : Mem} {r : VarRef} {t : QualType} {c : ValueCat} {l : SrcPos} :
    ptrVal X m (.mk (.var r) t c l) = none := by simp [ptrVal]

theorem pureVal_deref {X : Ctx} {m : Mem} {p : Ast.Expr} {sb : Bool} {t : QualType} {c : ValueCat} {l : SrcPos} :
    pureVal X m (.mk (.deref p sb) t c l) = none := by simp [pureVal]

theorem ptrVal_deref {X : Ctx} {m : Mem} {p : Ast.Expr} {sb : Bool} {t : QualType} {c : ValueCat} {l : SrcPos} :
    ptrVal X m (.mk (.deref p sb) t c l) = none := by simp [ptrVal]

theorem PE.int_inv {X : Ctx} {m : Mem} {e : Ast.Expr} {v : Int} {fp : Footprint} (h : PE X m e (.val (.int v) fp)) :
    pureVal X m e = some v ∧ Reads fp := by
  cases h with | val hv hf => exact ⟨hv, hf⟩

theorem PE.ptr_inv {X : Ctx} {m : Mem} {e : Ast.Expr} {p : Ptr} {fp : Footprint} (h : PE X m e (.val (.ptr p) fp)) :
    ptrVal X m e = some p ∧ Reads fp := by
  cases h with | ptr hp hf => exact ⟨hp, hf⟩

theorem locVal_member_inv {X : Ctx} {m : Mem} {a : Ast.Expr} {c : CompositeId} {i : Nat} {t : QualType}
    {l : SrcPos} {q : Ptr} (h : locVal X m (.mk (.member a c i) t .lvalue l) = some q) :
    ∃ q₀, locVal X m a = some q₀ ∧ memberPtr X m c i q₀ = some q := by
  simp only [locVal] at h
  split at h
  · rename_i q₀ hq₀; exact ⟨q₀, hq₀, h⟩
  · cases h

/-- The forms of an lvalue with a location. -/
theorem locVal_cases {X : Ctx} {m : Mem} {e : Ast.Expr} {q : Ptr} (h : locVal X m e = some q) :
    (∃ r t l b, e = .mk (.var r) t .lvalue l ∧ refBlock X r = some b ∧ q = .blk b 0 .whole) ∨
    (∃ p sb t l, e = .mk (.deref p sb) t .lvalue l ∧ ptrVal X m p = some q) ∨
    (∃ a c i t l, e = .mk (.member a c i) t .lvalue l) := by
  unfold locVal at h
  split at h
  · obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp h
    exact .inl ⟨_, _, _, b, rfl, hb, rfl⟩
  · exact .inr (.inl ⟨_, _, _, _, rfl, h⟩)
  · exact .inr (.inr ⟨_, _, _, _, _, rfl⟩)
  · cases h

/-- An lvalue whose runtime designator `locVal` computes is `Good` (its
designation steps are covered); this is not access validity, which the
member, load and store checks decide. -/
theorem good_of_locVal {X : Ctx} {m : Mem} {e : Ast.Expr} {q : Ptr} (h : locVal X m e = some q) : Good X m e := by
  rcases locVal_cases h with ⟨r, t, l, b, rfl, hb, -⟩ | ⟨p, sb, t, l, rfl, hp⟩ | ⟨a, c, i, t, l, rfl⟩
  · exact .inr (.inl ⟨r, t, l, rfl, by simp [hb]⟩)
  · exact .inr (.inr (.inr (.inl ⟨p, sb, t, l, rfl, by simp [hp]⟩)))
  · exact .inr (.inr (.inr (.inr (.inl ⟨a, c, i, t, l, rfl, by simp [h]⟩))))

/-- The steps of a source expression not yet started. -/
theorem red_src {X : Ctx} {m : Mem} {e : Ast.Expr} (hg : Good X m e) {r' : RExpr} {m' : Mem}
    (hr : Red X (.src e) m r' m') : m' = m ∧ PE X m e r' ∧ W r' < ew e := by
  rcases hg with hv | ⟨r, t, l, rfl, hb⟩ | hpv | ⟨p, sb, t, l, rfl, hpv⟩ | ⟨a, c, i, t, l, rfl, hlv⟩ |
    ⟨s, t, l, rfl, hsb⟩
  · obtain ⟨v, hv⟩ := isSome_iff.mp hv
    rcases pureVal_cases hv with ⟨ty, cat, loc, rfl⟩ | ⟨r, t, l, cst, fe, _, ty, cat, loc, rfl, hrv⟩ |
      ⟨o, k, a, b, fe, ty, cat, loc, s, w, x, y, rfl, hta, htb, hk, hx, hy, hxy⟩ |
      ⟨o, k, a, b, fe, ty, cat, loc, x, y, rfl, hk, hta, htb, hx, hy, rfl⟩ |
      ⟨k, e₁, cst, fe, _, ty, cat, loc, k₂, x, rfl, hk, hte, htk, hx, rfl⟩ |
      ⟨p, sb, t, l, cst, fe, _, ty, cat, loc, b, off, _, n, s, al, rfl, hit, hvf, hp, ha, hc⟩ |
      ⟨op, k, a, ty, cat, loc, s, w, x, rfl, hta, hk, hx, hxv⟩ | ⟨a, ty, cat, loc, x, rfl, hta, hx, rfl⟩ |
      ⟨a, b, sz, ty, cat, loc, k, p, q, rfl, htk, hp, hq, hd⟩ |
      ⟨a, c, i, t, l, cst, fe, _, ty, cat, loc, b, off, _, n, s, al, rfl, hit, hvf, hlv, ha, hc⟩ |
      ⟨t, e₁, ty, cat, loc, k, rfl, rfl⟩
    · cases hr <;> simp_all [kidsOf, vmKids]
      exact ⟨.val hv reads_nil, by simp [W, ew]⟩
    · cases hr <;> simp_all [kidsOf, vmKids]
      rename_i es h; subst h
      obtain ⟨-, -, b, -, -, -, hb, -⟩ := readVal_some hrv
      exact ⟨.load (by simp [hv]) (.src (.inr (.inl ⟨_, _, _, rfl, by simp [hb]⟩))), by simp [W, Wl, ew]⟩
    · cases hr <;> simp_all [kidsOf, vmKids]
      rename_i es h; subst h
      exact ⟨.arith (by simp [hv]) (.src (good_of_pureVal hx)) (.src (good_of_pureVal hy)), by simp [W, Wl, ew]⟩
    · cases hr <;> simp_all [kidsOf, vmKids]
      rename_i es h; subst h
      exact ⟨.cmp (by simp [hv]) (.src (good_of_pureVal hx)) (.src (good_of_pureVal hy)), by simp [W, Wl, ew]⟩
    · cases hr <;> simp_all [kidsOf, vmKids]
      rename_i es h; subst h
      exact ⟨.conv hk (by simp [hv]) (.src (good_of_pureVal hx)), by simp [W, Wl, ew]⟩
    · cases hr <;> simp_all [kidsOf, vmKids]
      rename_i es h; subst h
      exact ⟨.dload (by simp [hv]) (.src (.inr (.inr (.inr (.inl ⟨_, _, _, _, rfl, by simp [hp]⟩))))), by simp [W, Wl, ew]⟩
    · cases hr <;> simp_all [kidsOf, vmKids]
      rename_i es h; subst h
      exact ⟨.unary (by simp [hv]) (.src (good_of_pureVal hx)), by simp [W, Wl, ew]⟩
    · cases hr <;> simp_all [kidsOf, vmKids]
      rename_i es h; subst h
      exact ⟨.logNot (by simp [hv]) (.src (good_of_pureVal hx)), by simp [W, Wl, ew]⟩
    · cases hr <;> simp_all [kidsOf, vmKids]
      rename_i es h; subst h
      exact ⟨.ptrDiff (by simp [hv]) (.src (good_of_ptrVal hp)) (.src (good_of_ptrVal hq)), by simp [W, Wl, ew]⟩
    · cases hr <;> simp_all [kidsOf, vmKids]
      rename_i es h; subst h
      exact ⟨.mload (by simp [hv]) (.src (good_of_locVal hlv)), by simp [W, Wl, ew]⟩
    · cases hr <;> simp_all [kidsOf, vmKids]
      exact ⟨.val pureVal_sizeofType reads_nil, by simp [W, ew]⟩
  · cases r with
    | «local» x =>
      cases hr <;> simp_all [kidsOf, vmKids, refBlock]
      rename_i b hb
      exact ⟨.loc (by simp [refBlock, hb]), by simp [W, ew]⟩
    | global s n =>
      cases n with
      | none =>
        cases hr <;> simp_all [kidsOf, vmKids, refBlock]
        rename_i b hb
        exact ⟨.loc (by simp [refBlock, hb]), by simp [W, ew]⟩
      | some n => simp [refBlock] at hb
  · obtain ⟨q, hq⟩ := isSome_iff'.mp hpv
    rcases ptrVal_cases hq with ⟨a, cst, fe, _, ty, cat, loc, rfl, hd⟩ |
      ⟨a, i, sz, sub, ty, cat, loc, q', n, rfl, hq', hn, -⟩ | ⟨r, t, l, cst, fe, _, ty, cat, loc, rfl, hrp⟩ |
      ⟨a, c, i, t, l, cst, fe, _, ty, cat, loc, b, off, _, al, _, rfl, -, -, hlv, -⟩ |
      ⟨a, cst, fe, _, ty, cat, loc, q', rfl, hq', -⟩ | ⟨a, ty, cat, loc, rfl, hlv⟩ |
      ⟨a, cst, fe, _, ty, cat, loc, rfl, hq', -⟩ | ⟨a, cst, fe, _, ty, cat, loc, rfl, -, hq'⟩
    · rcases decayPtr_some hd with ⟨r, t, l, b, blk, rfl, -, hb, -⟩ | ⟨r, tv, lv, c, i, t, l, b, blk, rfl, -, hb, hmp, -⟩ |
        ⟨s, t, l, b, blk, rfl, -, hb, -⟩
      · cases hr <;> simp_all [kidsOf, vmKids]
        rename_i es h; subst h
        exact ⟨.decay (by simp [hq]) (.src (.inr (.inl ⟨_, _, _, rfl, by simp [hb]⟩))), by simp [W, Wl, ew]⟩
      · have hlv : locVal X m (.mk (.member (.mk (.var r) tv .lvalue lv) c i) t .lvalue l) = some (.blk b 0 .whole) := by
          simp [locVal, hb, hmp]
        cases hr <;> simp_all [kidsOf, vmKids]
        rename_i es h; subst h
        exact ⟨.decay (by simp [hq]) (.src (good_of_locVal hlv)), by simp [W, Wl, ew]⟩
      · cases hr <;> simp_all [kidsOf, vmKids]
        rename_i es h; subst h
        exact ⟨.decay (by simp [hq]) (.src (.inr (.inr (.inr (.inr (.inr ⟨_, _, _, rfl, by simp [hb]⟩)))))),
          by simp [W, Wl, ew]⟩
    · cases hr <;> simp_all [kidsOf, vmKids]
      rename_i es h; subst h
      exact ⟨.ptrAdd (by simp [hq]) (.src (good_of_ptrVal hq')) (.src (good_of_pureVal hn)), by simp [W, Wl, ew]⟩
    · obtain ⟨-, -, b, -, -, hb, -⟩ := readPtr_some hrp
      cases hr <;> simp_all [kidsOf, vmKids]
      rename_i es h; subst h
      exact ⟨.pload (by simp [hq]) (.src (.inr (.inl ⟨_, _, _, rfl, by simp [hb]⟩))), by simp [W, Wl, ew]⟩
    · cases hr <;> simp_all [kidsOf, vmKids]
      rename_i es h; subst h
      exact ⟨.mpload (by simp [hq]) (.src (good_of_locVal hlv)), by simp [W, Wl, ew]⟩
    · cases hr <;> simp_all [kidsOf, vmKids]
      rename_i es h; subst h
      exact ⟨.pconv (by simp [hq]) (.src (good_of_ptrVal hq')), by simp [W, Wl, ew]⟩
    · cases hr <;> simp_all [kidsOf, vmKids]
      rename_i es h; subst h
      exact ⟨.addrOf (by simp [hq]) (.src (good_of_locVal hlv)), by simp [W, Wl, ew]⟩
    · cases hr <;> simp_all [kidsOf, vmKids]
      rename_i es h; subst h
      exact ⟨.pcast (by simp [hq]) (.src (good_of_ptrVal hq')), by simp [W, Wl, ew]⟩
    · have hg : Good X m a := by
        rcases hq' with hq' | ⟨-, hn, -⟩
        · exact good_of_ptrVal hq'
        · exact good_of_pureVal hn
      cases hr <;> simp_all [kidsOf, vmKids]
      rename_i es h; subst h
      exact ⟨.pnull (by simp [hq]) (.src hg), by simp [W, Wl, ew]⟩
  · cases hr <;> simp_all [kidsOf, vmKids]
    rename_i es h; subst h
    exact ⟨.deref hpv (.src (.inr (.inr (.inl hpv)))), by simp [W, Wl, ew]⟩
  · obtain ⟨q, hq⟩ := isSome_iff'.mp hlv
    obtain ⟨q₀, hq₀, -⟩ := locVal_member_inv hq
    have hpe : PE X m (.mk (.member a c i) t .lvalue l) (.op (.member a c i) t [.src a]) :=
      .member hlv (.src (good_of_locVal hq₀))
    cases hr <;> simp_all [kidsOf, vmKids]
    rename_i es h; subst h
    exact ⟨hpe, by simp [W, Wl, ew]⟩
  · cases hr
    all_goals first
      | exact ⟨rfl, .sloc ‹_›, by simp [W, ew]⟩
      | simp_all [kidsOf, vmKids]

/-- The designator operand of a read. -/
theorem PE.var_cases {X : Ctx} {m : Mem} {r : VarRef} {t : QualType} {l : SrcPos} {k : RExpr}
    (h : PE X m (.mk (.var r) t .lvalue l) k) :
    k = .src (.mk (.var r) t .lvalue l) ∨ ∃ b, refBlock X r = some b ∧ k = .loc (.blk b 0 .whole) [] := by
  cases h with
  | src => exact .inl rfl
  | val hv => simp [pureVal] at hv
  | loc hb => exact .inr ⟨_, hb, rfl⟩
  | ptr hp => simp [ptrVal] at hp

/-- A string literal partly evaluated: not yet started, or designating
its block (`Red.stringLit`). -/
theorem PE.slit_cases {X : Ctx} {m : Mem} {s : String} {t : QualType} {l : SrcPos} {k : RExpr}
    (h : PE X m (.mk (.stringLit s) t .lvalue l) k) :
    k = .src (.mk (.stringLit s) t .lvalue l) ∨ ∃ b, X.L.strBlock X.act.unit s = some b ∧ k = .loc (.blk b 0 .whole) [] := by
  cases h with
  | src => exact .inl rfl
  | val hv => simp [pureVal] at hv
  | sloc hb => exact .inr ⟨_, hb, rfl⟩
  | ptr hp => simp [ptrVal] at hp

/-- The designator operand of a read through a pointer. -/
theorem PE.deref_cases {X : Ctx} {m : Mem} {p : Ast.Expr} {sb : Bool} {t : QualType} {l : SrcPos} {k : RExpr}
    (h : PE X m (.mk (.deref p sb) t .lvalue l) k) :
    k = .src (.mk (.deref p sb) t .lvalue l) ∨ (∃ kp, k = .op (.deref p sb) t [kp] ∧ PE X m p kp) ∨
      ∃ q fp, ptrVal X m p = some q ∧ Reads fp ∧ k = .loc q fp := by
  cases h with
  | src => exact .inl rfl
  | val hv => simp [pureVal] at hv
  | ptr hp => simp [ptrVal] at hp
  | dloc hq hf => exact .inr (.inr ⟨_, _, hq, hf, rfl⟩)
  | deref _ hk => exact .inr (.inl ⟨_, rfl, hk⟩)

theorem intTy_ty {t : QualType} (h : intTy t = true) : ∃ k, t.ty = .int k ∧ k ≠ .bool ∧ t.quals.volatile = false := by
  unfold intTy at h
  split at h
  · rename_i k hk; simp at h; exact ⟨k, hk, fun he => absurd h.1 (by subst he; decide), h.2⟩
  · cases h

theorem PE.not_pend {X : Ctx} {m : Mem} {e : Ast.Expr} {st : PendStore} {r : RExpr} (h : PE X m e (.pend st r)) :
    False := by cases h

theorem getElem_pair_pend {X : Ctx} {m : Mem} {a b : Ast.Expr} {ka kb r : RExpr} {i : Nat} {st : PendStore}
    (ha : PE X m a ka) (hb : PE X m b kb) (h : [ka, kb][i]? = some (.pend st r)) : False := by
  match i, h with
  | 0, h => simp at h; subst h; exact ha.not_pend
  | 1, h => simp at h; subst h; exact hb.not_pend

theorem getElem_singleton_pend {k r : RExpr} {i : Nat} {st : PendStore} (h : [k][i]? = some (.pend st r)) :
    k = .pend st r := by
  cases i <;> simp at h; exact h

theorem commitAdd_blk (m : Mem) (b off : Nat) {s : PtrSub} (k : Int) : m.commitAdd (.blk b off s) k = m := by
  unfold Mem.commitAdd; split <;> simp [Mem.commit]

theorem ptrAdd_blk_inv {m : Mem} {b off : Nat} {s : PtrSub} {k : Int} {p : Ptr} (h : m.PtrAdd (.blk b off s) k p) :
    p = .blk b ((off : Int) + k).toNat s := by
  cases h; rfl

/-- The designator operand of a member access. -/
theorem PE.member_cases {X : Ctx} {m : Mem} {a : Ast.Expr} {c : CompositeId} {i : Nat} {t : QualType} {l : SrcPos}
    {k : RExpr} (h : PE X m (.mk (.member a c i) t .lvalue l) k) :
    k = .src (.mk (.member a c i) t .lvalue l) ∨ (∃ ka, k = .op (.member a c i) t [ka] ∧ PE X m a ka) ∨
      ∃ q fp, locVal X m (.mk (.member a c i) t .lvalue l) = some q ∧ Reads fp ∧ k = .loc q fp := by
  cases h with
  | src => exact .inl rfl
  | val hv => simp [pureVal] at hv
  | ptr hp => simp [ptrVal] at hp
  | mloc hq hf => exact .inr (.inr ⟨_, _, hq, hf, rfl⟩)
  | member _ hk => exact .inr (.inl ⟨_, rfl, hk⟩)

/-- The steps of an array variable's decay. -/
theorem red_decay {X : Ctx} {m : Mem} {a : Ast.Expr} {cst fe : Bool} {rp} {ty : QualType} {cat : ValueCat} {loc : SrcPos}
    {k : RExpr} (hv : (ptrVal X m (.mk (.conv .arrayDecay a cst fe rp) ty cat loc)).isSome) (hk : PE X m a k)
    {r' : RExpr} {m' : Mem} (hr : Red X (.op (.conv .arrayDecay a cst fe rp) ty [k]) m r' m') :
    m' = m ∧ PE X m (.mk (.conv .arrayDecay a cst fe rp) ty cat loc) r' ∧ W r' < W (.op (.conv .arrayDecay a cst fe rp) ty [k]) := by
  obtain ⟨p, hp⟩ := isSome_iff'.mp hv
  have hd : decayPtr X m a = some p := by simpa [ptrVal] using hp
  rcases decayPtr_some hd with ⟨r, t, l, b, blk, rfl, -, hb, -, -, rfl⟩ |
    ⟨r, tv, lv, c, i, t, l, b, blk, rfl, -, hb, hmp, -, -, rfl⟩ | ⟨s, t, l, b, blk, rfl, -, hb, -, -, rfl⟩
  · rcases hk.var_cases with rfl | ⟨b', hb', rfl⟩
    · cases hr <;> simp_all [liftThrough]
      rename_i h; cases (getElem_singleton_pend h)
    · rw [hb] at hb'; cases hb'
      cases hr
      case arrayDecay => exact ⟨rfl, .ptr hp reads_nil, by simp [W]⟩
      all_goals simp_all [storeLhs, liftThrough]
      all_goals (rename_i h; cases (getElem_singleton_pend h))
  · rcases hk.member_cases with rfl | ⟨ka, rfl, -⟩ | ⟨q, fp, hq, hfp, rfl⟩
    · cases hr <;> simp_all [liftThrough]
      rename_i h; cases (getElem_singleton_pend h)
    · cases hr <;> simp_all [liftThrough]
      rename_i h; cases (getElem_singleton_pend h)
    · have hq' : q = .blk b 0 .whole := by simp [locVal, hb, hmp] at hq; exact hq.symm
      subst hq'
      cases hr
      case arrayDecay => exact ⟨rfl, .ptr hp hfp, by simp [W]⟩
      all_goals simp_all [storeLhs, liftThrough]
      all_goals (rename_i h; cases (getElem_singleton_pend h))
  · rcases hk.slit_cases with rfl | ⟨b', hb', rfl⟩
    · cases hr <;> simp_all [liftThrough]
      rename_i h; cases (getElem_singleton_pend h)
    · rw [hb] at hb'; cases hb'
      cases hr
      case arrayDecay => exact ⟨rfl, .ptr hp reads_nil, by simp [W]⟩
      all_goals simp_all [storeLhs, liftThrough]
      all_goals (rename_i h; cases (getElem_singleton_pend h))

/-- The steps of pointer arithmetic. -/
theorem red_ptrAdd {X : Ctx} {m : Mem} {a i : Ast.Expr} {sz : Nat} {sub : Bool} {ty : QualType} {cat : ValueCat}
    {loc : SrcPos} {ka ki : RExpr} (hv : (ptrVal X m (.mk (.ptrAdd a i sz sub) ty cat loc)).isSome) (ha : PE X m a ka)
    (hi : PE X m i ki) {r' : RExpr} {m' : Mem} (hr : Red X (.op (.ptrAdd a i sz sub) ty [ka, ki]) m r' m') :
    m' = m ∧ PE X m (.mk (.ptrAdd a i sz sub) ty cat loc) r' ∧ W r' < W (.op (.ptrAdd a i sz sub) ty [ka, ki]) := by
  obtain ⟨p, hp⟩ := isSome_iff'.mp hv
  obtain ⟨q, n, hq, hn, hadd⟩ := ptrVal_add_inv hp
  obtain ⟨b, off, _, blk, hlit, -, -, -, -, -, -, rfl⟩ := addPtr_some hadd
  cases hr
  case ptrAdd =>
    rename_i q' n' f₁ f₂ p' _ hpa
    obtain ⟨hq', hf₁⟩ := ha.ptr_inv
    obtain ⟨hn', hf₂⟩ := hi.int_inv
    rw [hq] at hq'; cases hq'
    rw [hn] at hn'; cases hn'
    rw [norm_of_litC hlit] at hpa
    have := ptrAdd_blk_inv hpa
    subst this
    exact ⟨commitAdd_of_litC hlit _, .ptr hp (reads_append hf₁ hf₂), by simp [W, Wl]⟩
  all_goals simp_all [storeLhs, compoundLhs, liftThrough, vmStride]
  all_goals exact (getElem_pair_pend ha hi ‹_›).elim

/-- The steps of `*p`. -/
theorem red_deref {X : Ctx} {m : Mem} {p : Ast.Expr} {sb : Bool} {t : QualType} {l : SrcPos} {k : RExpr}
    (hk : PE X m p k) {r' : RExpr} {m' : Mem}
    (hr : Red X (.op (.deref p sb) t [k]) m r' m') :
    m' = m ∧ PE X m (.mk (.deref p sb) t .lvalue l) r' ∧ W r' < W (.op (.deref p sb) t [k]) := by
  cases hr
  case deref =>
    obtain ⟨hq, hf⟩ := hk.ptr_inv
    exact ⟨rfl, .dloc hq hf, by simp [W, Wl]⟩
  all_goals simp_all [storeLhs, liftThrough]
  rename_i h; have := getElem_singleton_pend h; subst this; exact hk.not_pend.elim

/-- The steps of a read through a pointer. -/
theorem red_dload {X : Ctx} {m : Mem} {p : Ast.Expr} {sb : Bool} {t : QualType} {l : SrcPos} {cst fe : Bool} {rp}
    {ty : QualType} {cat : ValueCat} {loc : SrcPos} {k : RExpr}
    (hv : (pureVal X m (.mk (.conv .lvalue (.mk (.deref p sb) t .lvalue l) cst fe rp) ty cat loc)).isSome)
    (hk : PE X m (.mk (.deref p sb) t .lvalue l) k) {r' : RExpr} {m' : Mem}
    (hr : Red X (.op (.conv .lvalue (.mk (.deref p sb) t .lvalue l) cst fe rp) ty [k]) m r' m') :
    m' = m ∧ PE X m (.mk (.conv .lvalue (.mk (.deref p sb) t .lvalue l) cst fe rp) ty cat loc) r' ∧
      W r' < W (.op (.conv .lvalue (.mk (.deref p sb) t .lvalue l) cst fe rp) ty [k]) := by
  obtain ⟨v, hv⟩ := isSome_iff.mp hv
  obtain ⟨hit, hvf, b, off, _, n, s, al, hp, ha, hc⟩ := pureVal_dload_inv hv
  obtain ⟨ik, htk, -, htv⟩ := intTy_ty hit
  rcases hk.deref_cases with rfl | ⟨kp, rfl, hkp⟩ | ⟨q, fp, hq, hf, rfl⟩
  · cases hr <;> simp_all [liftThrough]
    all_goals (rename_i h; cases (getElem_singleton_pend h))
  · cases hr <;> simp_all [liftThrough]
    all_goals (rename_i h; cases (getElem_singleton_pend h))
  · rw [hp] at hq; cases hq
    cases hr
    case load =>
      have ha'' : accessOf X.L.target (X.L.enums X.act.unit) t = _ := ‹accessOf X.L.target (X.L.enums X.act.unit) _ = some _›
      rw [ha] at ha''; cases ha''
      obtain ⟨rfl, rfl, rfl, rfl⟩ := loadV_cellAt_inv hc ‹m.LoadV _ _ _ _ _ _ _›
      refine ⟨rfl, .val hv (reads_append hf ?_), by simp [W]⟩
      intro t ht; simp at ht; subst ht; rfl
    all_goals simp_all [storeLhs, liftThrough, Ast.Expr.ty]
    all_goals (rename_i h; cases (getElem_singleton_pend h))

/-- An lvalue has no value: neither an integer nor a pointer. -/
theorem locVal_vals {X : Ctx} {m : Mem} {e : Ast.Expr} {q : Ptr} (h : locVal X m e = some q) :
    pureVal X m e = none ∧ ptrVal X m e = none := by
  rcases locVal_cases h with ⟨r, t, l, b, rfl, -, -⟩ | ⟨p, sb, t, l, rfl, -⟩ | ⟨a, c, i, t, l, rfl⟩ <;>
    simp [pureVal, ptrVal]

/-- A designated lvalue's location, for an lvalue other than a string
literal (whose block `Red.stringLit` gives, `PE.slit_cases`; `locVal`
has no case for it). -/
theorem PE.loc_inv {X : Ctx} {m : Mem} {e : Ast.Expr} {p : Ptr} {fp : Footprint} (h : PE X m e (.loc p fp))
    (he : ∀ s t l, e ≠ .mk (.stringLit s) t .lvalue l) :
    locVal X m e = some p ∧ Reads fp := by
  cases h with
  | loc hb => exact ⟨by simp [locVal, hb], reads_nil⟩
  | dloc hq hf => exact ⟨by simpa [locVal] using hq, hf⟩
  | mloc hq hf => exact ⟨hq, hf⟩
  | sloc => exact (he _ _ _ rfl).elim

/-- An lvalue `locVal` designates is not a string literal. -/
theorem locVal_not_slit {X : Ctx} {m : Mem} {e : Ast.Expr} {q : Ptr} (h : locVal X m e = some q) :
    ∀ s t l, e ≠ .mk (.stringLit s) t .lvalue l := by
  rintro s t l rfl; simp [locVal] at h

theorem memberPtr_some {X : Ctx} {m : Mem} {c : CompositeId} {i : Nat} {q p : Ptr} (h : memberPtr X m c i q = some p) :
    ∃ b off s mb sz blk, q = .blk b off s ∧ memberOf (X.L.comps X.act.unit) c i = some mb ∧
      compSize (X.L.comps X.act.unit) c = some sz ∧ mb.offset ≤ sz ∧ m.blocks b = some blk ∧ blk.alive = true ∧
      blk.isObject = true ∧ off + sz ≤ blk.size ∧ p = .blk b (off + mb.offset) s := by
  unfold memberPtr at h
  split at h
  · rename_i b off sb'
    split at h
    · rename_i mb sz hmb hsz
      split at h
      · rename_i hc
        cases h
        obtain ⟨hle, ha⟩ := hc
        obtain ⟨p', hp'⟩ := isSome_iff'.mp ha
        obtain ⟨b', off', _, blk, he, hb, hal, hob, -, -, h2, -⟩ := addPtr_some hp'
        cases he
        exact ⟨b, off, sb', mb, sz, blk, rfl, hmb, hsz, hle, hb, hal, hob, by omega, rfl⟩
      · cases h
    · cases h
  · cases h

/-- The steps of a member's designation (`Red.member`). -/
theorem red_member {X : Ctx} {m : Mem} {a : Ast.Expr} {c : CompositeId} {i : Nat} {t : QualType} {l : SrcPos}
    {k : RExpr} (hv : (locVal X m (.mk (.member a c i) t .lvalue l)).isSome) (hk : PE X m a k) {r' : RExpr} {m' : Mem}
    (hr : Red X (.op (.member a c i) t [k]) m r' m') :
    m' = m ∧ PE X m (.mk (.member a c i) t .lvalue l) r' ∧ W r' < W (.op (.member a c i) t [k]) := by
  obtain ⟨q, hq⟩ := isSome_iff'.mp hv
  obtain ⟨q₀, hq₀, hm⟩ := locVal_member_inv hq
  obtain ⟨b, off, _, mb, sz, blk, rfl, hmb, hsz, -, -, -, -, -, rfl⟩ := memberPtr_some hm
  obtain ⟨hpa, hpp⟩ := locVal_vals hq₀
  cases hr
  case member =>
    obtain ⟨hl, hf⟩ := hk.loc_inv (locVal_not_slit hq₀)
    rw [hq₀] at hl; cases hl
    have hmb' := ‹memberOf (X.L.comps X.act.unit) c i = some _›
    rename_i hpa'
    rw [hmb] at hmb'; cases hmb'
    have := ptrAdd_blk_inv (by simpa [Mem.norm] using hpa')
    subst this
    refine ⟨commitAdd_blk _ _ _ _, .mloc ?_ hf, by simp [W]⟩
    rw [hq]; congr 2; try omega
  case memberVal => cases hk <;> simp_all
  case memberValAgg => cases hk <;> simp_all
  all_goals simp_all [storeLhs, liftThrough]
  all_goals (rename_i h; have := getElem_singleton_pend h; subst this; exact hk.not_pend.elim)

/-- The steps of an integer read of a member. -/
theorem red_mload {X : Ctx} {m : Mem} {a : Ast.Expr} {c : CompositeId} {i : Nat} {t : QualType} {l : SrcPos}
    {cst fe : Bool} {rp} {ty : QualType} {cat : ValueCat} {loc : SrcPos} {k : RExpr}
    (hv : (pureVal X m (.mk (.conv .lvalue (.mk (.member a c i) t .lvalue l) cst fe rp) ty cat loc)).isSome)
    (hk : PE X m (.mk (.member a c i) t .lvalue l) k) {r' : RExpr} {m' : Mem}
    (hr : Red X (.op (.conv .lvalue (.mk (.member a c i) t .lvalue l) cst fe rp) ty [k]) m r' m') :
    m' = m ∧ PE X m (.mk (.conv .lvalue (.mk (.member a c i) t .lvalue l) cst fe rp) ty cat loc) r' ∧
      W r' < W (.op (.conv .lvalue (.mk (.member a c i) t .lvalue l) cst fe rp) ty [k]) := by
  obtain ⟨v, hv⟩ := isSome_iff.mp hv
  rcases pureVal_cases hv with ⟨_, _, _, h'⟩ | ⟨_, _, _, _, _, _, _, _, _, h', -⟩ |
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, h', -⟩ | ⟨_, _, _, _, _, _, _, _, _, _, h', -⟩ |
    ⟨k', _, _, _, _, _, _, _, _, _, h', hk', -⟩ |
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h', -⟩ | ⟨_, _, _, _, _, _, _, _, _, h', -⟩ |
    ⟨_, _, _, _, _, h', -⟩ | ⟨_, _, _, _, _, _, _, _, _, h', -⟩ |
    ⟨_, _, _, _, _, _, _, _, _, _, _, b, off, _, n, s, al, h', hit, hvf, hp, ha, hc⟩ | ⟨_, _, _, _, _, _, h', -⟩ <;> cases h'
  · simp [intConvKind] at hk'
  obtain ⟨ik, htk, -, htv⟩ := intTy_ty hit
  rcases hk.member_cases with rfl | ⟨ka, rfl, hka⟩ | ⟨q, fp, hq, hf, rfl⟩
  · cases hr <;> simp_all [liftThrough]
    all_goals (rename_i h; cases (getElem_singleton_pend h))
  · cases hr <;> simp_all [liftThrough]
    all_goals (rename_i h; cases (getElem_singleton_pend h))
  · rw [hp] at hq; cases hq
    cases hr
    case load =>
      have ha'' : accessOf X.L.target (X.L.enums X.act.unit) t = _ := ‹accessOf X.L.target (X.L.enums X.act.unit) _ = some _›
      rw [ha] at ha''; cases ha''
      obtain ⟨rfl, rfl, rfl, rfl⟩ := loadV_cellAt_inv hc ‹m.LoadV _ _ _ _ _ _ _›
      refine ⟨rfl, .val hv (reads_append hf ?_), by simp [W]⟩
      intro t ht; simp at ht; subst ht; rfl
    all_goals simp_all [storeLhs, liftThrough, Ast.Expr.ty]
    all_goals (rename_i h; cases (getElem_singleton_pend h))

/-- The steps of a pointer read of a member. -/
theorem red_mpload {X : Ctx} {m : Mem} {a : Ast.Expr} {c : CompositeId} {i : Nat} {t : QualType} {l : SrcPos}
    {cst fe : Bool} {rp} {ty : QualType} {cat : ValueCat} {loc : SrcPos} {k : RExpr}
    (hv : (ptrVal X m (.mk (.conv .lvalue (.mk (.member a c i) t .lvalue l) cst fe rp) ty cat loc)).isSome)
    (hk : PE X m (.mk (.member a c i) t .lvalue l) k) {r' : RExpr} {m' : Mem}
    (hr : Red X (.op (.conv .lvalue (.mk (.member a c i) t .lvalue l) cst fe rp) ty [k]) m r' m') :
    m' = m ∧ PE X m (.mk (.conv .lvalue (.mk (.member a c i) t .lvalue l) cst fe rp) ty cat loc) r' ∧
      W r' < W (.op (.conv .lvalue (.mk (.member a c i) t .lvalue l) cst fe rp) ty [k]) := by
  obtain ⟨p, hv⟩ := isSome_iff'.mp hv
  rcases ptrVal_cases hv with ⟨_, _, _, _, _, _, _, h', -⟩ | ⟨_, _, _, _, _, _, _, _, _, h', -⟩ |
    ⟨_, _, _, _, _, _, _, _, _, h', -⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, b, off, _, al, _, h', hpt, hvf, hp, hch, ha, hc⟩ |
    ⟨_, _, _, _, _, _, _, _, h', -⟩ | ⟨_, _, _, _, h', -⟩ | ⟨_, _, _, _, _, _, _, h', -⟩ |
    ⟨_, _, _, _, _, _, _, h', -⟩ <;> cases h'
  obtain ⟨q', htq, htv⟩ := ptrTy_ty hpt
  rcases hk.member_cases with rfl | ⟨ka, rfl, hka⟩ | ⟨q, fp, hq, hf, rfl⟩
  · cases hr <;> simp_all [liftThrough]
    all_goals (rename_i h; cases (getElem_singleton_pend h))
  · cases hr <;> simp_all [liftThrough]
    all_goals (rename_i h; cases (getElem_singleton_pend h))
  · rw [hp] at hq; cases hq
    cases hr
    case load =>
      have ha'' : accessOf X.L.target (X.L.enums X.act.unit) t = _ := ‹accessOf X.L.target (X.L.enums X.act.unit) _ = some _›
      rw [ha] at ha''; cases ha''
      obtain ⟨rfl, rfl, rfl, rfl⟩ := loadV_ptrCellAt_inv hch hc ‹m.LoadV _ _ _ _ _ _ _›
      refine ⟨rfl, .ptr hv (reads_append hf ?_), by simp [W]⟩
      intro t ht; simp at ht; subst ht; rfl
    all_goals simp_all [storeLhs, liftThrough, Ast.Expr.ty]
    all_goals (rename_i h; cases (getElem_singleton_pend h))

/-- The steps of `&a`. -/
theorem red_addrOf {X : Ctx} {m : Mem} {a : Ast.Expr} {ty : QualType} {cat : ValueCat} {loc : SrcPos} {k : RExpr}
    (hv : (ptrVal X m (.mk (.addrOf a) ty cat loc)).isSome) (hk : PE X m a k) {r' : RExpr} {m' : Mem}
    (hr : Red X (.op (.addrOf a) ty [k]) m r' m') :
    m' = m ∧ PE X m (.mk (.addrOf a) ty cat loc) r' ∧ W r' < W (.op (.addrOf a) ty [k]) := by
  obtain ⟨p, hp⟩ := isSome_iff'.mp hv
  have hl : locVal X m a = some p := by simpa [ptrVal] using hp
  cases hr
  case addrOf =>
    obtain ⟨hl', hf⟩ := hk.loc_inv (locVal_not_slit hl)
    rw [hl] at hl'; cases hl'
    exact ⟨rfl, .ptr hp hf, by simp [W]⟩
  all_goals simp_all [storeLhs, liftThrough]
  all_goals (rename_i h; have := getElem_singleton_pend h; subst this; exact hk.not_pend.elim)

/-- The pointer of an identity cast (`castSameB`). -/
theorem ptrVal_cast_inv {X : Ctx} {m : Mem} {e : Ast.Expr} {cst fe : Bool} {rp : List LeanCFrontend.Ast.ConvKind} {ty : QualType} {cat : ValueCat}
    {loc : SrcPos} {p : Ptr} (h : ptrVal X m (.mk (.conv .cast e cst fe rp) ty cat loc) = some p) :
    ptrVal X m e = some p ∧ castSameB e.ty.ty ty.ty = true := by
  simp only [ptrVal] at h
  split at h
  · rename_i q hq
    split at h
    · rename_i hc; cases h; exact ⟨hq, hc⟩
    · cases h
  · cases h

/-- **An identity cast keeps the pointer** (`castSameB`; C17 6.5.4p5). -/
theorem ptrVal_cast {X : Ctx} {m : Mem} {e : Ast.Expr} {cst fe : Bool} {rp : List LeanCFrontend.Ast.ConvKind} {ty : QualType} {cat : ValueCat}
    {loc : SrcPos} {p : Ptr} (hp : ptrVal X m e = some p) (hc : castSameB e.ty.ty ty.ty = true) :
    ptrVal X m (.mk (.conv .cast e cst fe rp) ty cat loc) = some p := by
  simp [ptrVal, hp, hc]

/-- A conversion between pointer types that only adds qualifiers
(`addsQuals`: `char *` to `const char *`, C17 6.3.2.3p2) keeps the
pointer. -/
theorem castPtr_of_addsQuals {X : Ctx} {m : Mem} {q₀ q : QualType} (p : Ptr) (h : addsQuals (.pointer q₀) q = true) :
    castPtr X m (.pointer q₀) (.pointer q) p = some p := by
  simp [castPtr, h]

/-- A conversion from a pointer to qualified or unqualified `void`
(`fromVoidPtr`, which `Conv.ptrToPtr` accepts with no alignment check,
C17 6.3.2.3p1) keeps any pointer. -/
theorem castPtr_of_fromVoidPtr {X : Ctx} {m : Mem} {q₀ q : QualType} (p : Ptr) (h : fromVoidPtr (.pointer q₀) = true) :
    castPtr X m (.pointer q₀) (.pointer q) p = some p := by
  simp [castPtr, h]

theorem castPtr_some {X : Ctx} {m : Mem} {src dst : CType} {p p' : Ptr} (h : castPtr X m src dst p = some p') :
    p' = p ∧ (∃ q₀, src = .pointer q₀) ∧ ∃ q, dst = .pointer q ∧ ((addsQuals src q = true ∨ fromVoidPtr src = true) ∨ (∃ b off s blk, p = .blk b off s ∧ m.blocks b = some blk ∧
      blk.alive = true ∧ ptrAlign X.L.target (X.L.prog X.act.unit) q ∣ off ∧
      BlkAligned blk (ptrAlign X.L.target (X.L.prog X.act.unit) q)) ∨
      ∃ b₁ b₂ i s, p = .amb b₁ b₂ i s ∧ ptrAlign X.L.target (X.L.prog X.act.unit) q = 1) := by
  unfold castPtr at h
  split at h
  · rename_i q₀ q
    split at h
    · rename_i ha; cases h; exact ⟨rfl, ⟨q₀, rfl⟩, q, rfl, .inl ha⟩
    · split at h
      · rename_i b off sb'
        split at h
        · rename_i blk hb
          split at h
          · rename_i hc; cases h; exact ⟨rfl, ⟨q₀, rfl⟩, q, rfl, .inr (.inl ⟨b, off, sb', blk, rfl, hb, hc⟩)⟩
          · cases h
        · cases h
      · rename_i b₁ b₂ i sb'
        split at h
        · rename_i hc; cases h; exact ⟨rfl, ⟨q₀, rfl⟩, q, rfl, .inr (.inr ⟨b₁, b₂, i, sb', rfl, hc⟩)⟩
        · cases h
      · cases h
  · cases h

/-- The steps of a conversion between pointer types. -/
theorem red_pconv {X : Ctx} {m : Mem} {e : Ast.Expr} {cst fe : Bool} {rp} {ty : QualType} {cat : ValueCat} {loc : SrcPos}
    {k : RExpr} (hv : (ptrVal X m (.mk (.conv .pointerToPointer e cst fe rp) ty cat loc)).isSome) (hk : PE X m e k)
    {r' : RExpr} {m' : Mem} (hr : Red X (.op (.conv .pointerToPointer e cst fe rp) ty [k]) m r' m') :
    m' = m ∧ PE X m (.mk (.conv .pointerToPointer e cst fe rp) ty cat loc) r' ∧
      W r' < W (.op (.conv .pointerToPointer e cst fe rp) ty [k]) := by
  obtain ⟨p, hp⟩ := isSome_iff'.mp hv
  have hp' := hp
  simp only [ptrVal] at hp'
  split at hp'
  · rename_i q hq
    obtain ⟨rfl, -⟩ := castPtr_some hp'
    cases hr
    case conv =>
      rename_i v fp m'' v' hc
      cases hk with
      | val hx => exact (pureVal_ptrVal hx hq).elim
      | ptr hq' hf =>
        rw [hq] at hq'; cases hq'
        cases hc <;> first | exact ⟨rfl, .ptr hp hf, by simp [W]⟩ | (simp_all; done) | skip
    case convQualImplicit =>
      obtain ⟨hq', hf⟩ := hk.ptr_inv
      rw [hq] at hq'; cases hq'
      exact ⟨rfl, .ptr hp hf, by simp [W]⟩
    all_goals simp_all [storeLhs, liftThrough, Ast.Expr.ty]
    all_goals first
      | (rename_i h; have := getElem_singleton_pend h; subst this; exact hk.not_pend.elim)
      | skip
  · cases hp'

/-- The steps of an identity cast of a pointer. -/
theorem red_pcast {X : Ctx} {m : Mem} {e : Ast.Expr} {cst fe : Bool} {rp : List LeanCFrontend.Ast.ConvKind} {ty : QualType} {cat : ValueCat} {loc : SrcPos}
    {k : RExpr} (hv : (ptrVal X m (.mk (.conv .cast e cst fe rp) ty cat loc)).isSome) (hk : PE X m e k)
    {r' : RExpr} {m' : Mem} (hr : Red X (.op (.conv .cast e cst fe rp) ty [k]) m r' m') :
    m' = m ∧ PE X m (.mk (.conv .cast e cst fe rp) ty cat loc) r' ∧
      W r' < W (.op (.conv .cast e cst fe rp) ty [k]) := by
  obtain ⟨p, hp⟩ := isSome_iff'.mp hv
  obtain ⟨hq, hc⟩ := ptrVal_cast_inv hp
  obtain ⟨q₀, hq₀, -⟩ := castSameB_iff hc
  cases hr
  case conv hcv =>
    cases hk with
    | val hx => exact (pureVal_ptrVal hx hq).elim
    | ptr hq' hf =>
      rw [hq] at hq'; cases hq'
      cases hcv <;> first | exact ⟨rfl, .ptr hp hf, by simp [W]⟩ | (simp_all; done) | skip
  case castAgg => cases hk
  all_goals simp_all [storeLhs, liftThrough, Ast.Expr.ty]
  all_goals first
    | (rename_i h; have := getElem_singleton_pend h; subst this; exact hk.not_pend.elim)
    | skip

theorem ptrVal_null_inv {X : Ctx} {m : Mem} {e : Ast.Expr} {cst fe : Bool} {rp : List LeanCFrontend.Ast.ConvKind}
    {ty : QualType} {cat : ValueCat} {loc : SrcPos} {p : Ptr}
    (h : ptrVal X m (.mk (.conv .nullToPointer e cst fe rp) ty cat loc) = some p) :
    (∃ q, ty.ty = .pointer q) ∧ (ptrVal X m e = some p ∨ (ptrVal X m e = none ∧ pureVal X m e = some 0 ∧ p = .addr 0)) := by
  simp only [ptrVal] at h
  split at h
  · rename_i q hq
    split at h
    · rename_i hty; cases h; exact ⟨ptrDst_iff.mp hty, .inl hq⟩
    · cases h
  · rename_i hq
    split at h
    · rename_i h0; cases h; exact ⟨ptrDst_iff.mp h0.1, .inr ⟨hq, h0.2, rfl⟩⟩
    · cases h

/-- The steps of a `nullToPointer` conversion (`Conv.nullInt`,
`Conv.nullPtr`). -/
theorem red_pnull {X : Ctx} {m : Mem} {e : Ast.Expr} {cst fe : Bool} {rp : List LeanCFrontend.Ast.ConvKind} {ty : QualType}
    {cat : ValueCat} {loc : SrcPos}
    {k : RExpr} (hv : (ptrVal X m (.mk (.conv .nullToPointer e cst fe rp) ty cat loc)).isSome) (hk : PE X m e k)
    {r' : RExpr} {m' : Mem} (hr : Red X (.op (.conv .nullToPointer e cst fe rp) ty [k]) m r' m') :
    m' = m ∧ PE X m (.mk (.conv .nullToPointer e cst fe rp) ty cat loc) r' ∧
      W r' < W (.op (.conv .nullToPointer e cst fe rp) ty [k]) := by
  obtain ⟨p, hp⟩ := isSome_iff'.mp hv
  cases hr
  case conv hcv =>
    cases hk with
    | val hx hf =>
      rcases (ptrVal_null_inv hp).2 with hq | ⟨-, h0, rfl⟩
      · exact (pureVal_ptrVal hx hq).elim
      · rw [h0] at hx; cases hx
        cases hcv <;> first | exact ⟨rfl, .ptr hp hf, by simp [W]⟩ | (simp_all; done)
    | ptr hq' hf =>
      rcases (ptrVal_null_inv hp).2 with hq | ⟨hq, -, -⟩
      · rw [hq] at hq'; cases hq'
        cases hcv <;> first | exact ⟨rfl, .ptr hp hf, by simp [W]⟩ | (simp_all; done)
      · rw [hq] at hq'; cases hq'
  all_goals simp_all [storeLhs, liftThrough, Ast.Expr.ty]
  all_goals first
    | (rename_i h; have := getElem_singleton_pend h; subst this; exact hk.not_pend.elim)
    | skip

/-- The step of `p - q`. -/
theorem red_ptrDiff {X : Ctx} {m : Mem} {a b : Ast.Expr} {sz : Nat} {ty : QualType} {cat : ValueCat} {loc : SrcPos}
    {ka kb : RExpr} (hv : (pureVal X m (.mk (.ptrDiff a b sz) ty cat loc)).isSome) (ha : PE X m a ka)
    (hb : PE X m b kb) {r' : RExpr} {m' : Mem} (hr : Red X (.op (.ptrDiff a b sz) ty [ka, kb]) m r' m') :
    m' = m ∧ PE X m (.mk (.ptrDiff a b sz) ty cat loc) r' ∧ W r' < W (.op (.ptrDiff a b sz) ty [ka, kb]) := by
  obtain ⟨v, hv⟩ := isSome_iff.mp hv
  obtain ⟨k, p, q, htk, hp, hq, hd⟩ := pureVal_ptrDiff_inv hv
  obtain ⟨bk, o₁, o₂, s₁, s₂, rfl, rfl, -, -, -, -, rfl⟩ := ptrDiffVal_some hd
  cases hr
  case ptrDiff =>
    obtain ⟨hp', hfa⟩ := ha.ptr_inv
    obtain ⟨hq', hfb⟩ := hb.ptr_inv
    rw [hp] at hp'; cases hp'
    rw [hq] at hq'; cases hq'
    have hso : m.SameObj (.blk bk o₁ s₁) (.blk bk o₂ s₂) _ _ _ _ := ‹_›
    cases hso
    exact ⟨rfl, .val hv (reads_append hfa hfb), by simp [W, Wl]⟩
  case pendLift => exact (getElem_pair_pend ha hb ‹_›).elim
  all_goals simp_all [storeLhs, compoundLhs, vmStride, Ast.Expr.ty]

/-- The steps of a node. -/
theorem red_op {X : Ctx} {m : Mem} {e : Ast.Expr} {n : ExprNode} {ty : QualType} {kids : List RExpr}
    (h : PE X m e (.op n ty kids)) {r' : RExpr} {m' : Mem} (hr : Red X (.op n ty kids) m r' m') :
    m' = m ∧ PE X m e r' ∧ W r' < W (.op n ty kids) := by
  cases h with
  | @load r t l cst fe rp ty cat loc k hv hk =>
    obtain ⟨v, hv⟩ := isSome_iff.mp hv
    have hrv : readVal _ _ _ _ = some v := hv
    obtain ⟨hit, -, b', n, s, al, hb', ha, hc⟩ := readVal_some hrv
    obtain ⟨ik, htk, -, htv⟩ := intTy_ty hit
    rcases hk.var_cases with rfl | ⟨b, hb, rfl⟩
    · cases hr <;> simp_all [liftThrough]
      rename_i h; cases (getElem_singleton_pend h)
    · rw [hb] at hb'; cases hb'
      cases hr
      case load =>
        have ha'' : accessOf X.L.target (X.L.enums X.act.unit) t = _ := ‹accessOf X.L.target (X.L.enums X.act.unit) _ = some _›
        rw [ha] at ha''; cases ha''
        obtain ⟨rfl, rfl, rfl, rfl⟩ := loadV_cell_inv hc ‹m.LoadV _ _ _ _ _ _ _›
        refine ⟨rfl, .val hv ?_, by simp [W]⟩
        intro t ht; simp at ht; subst ht; rfl
      all_goals simp_all [storeLhs, liftThrough, Ast.Expr.ty]
      rename_i h; cases (getElem_singleton_pend h)
  | @pload r t l cst fe rp ty cat loc k hv hk =>
    obtain ⟨p, hp⟩ := isSome_iff'.mp hv
    obtain ⟨hpt, -, b', al, _, hb', hch, ha, hc⟩ := readPtr_some (ptrVal_pload_inv hp)
    obtain ⟨q, htq, htv⟩ := ptrTy_ty hpt
    rcases hk.var_cases with rfl | ⟨b, hb, rfl⟩
    · cases hr <;> simp_all [liftThrough]
      all_goals (rename_i h; cases (getElem_singleton_pend h))
    · rw [hb] at hb'; cases hb'
      cases hr
      case load =>
        have ha'' : accessOf X.L.target (X.L.enums X.act.unit) t = _ := ‹accessOf X.L.target (X.L.enums X.act.unit) _ = some _›
        rw [ha] at ha''; cases ha''
        obtain ⟨rfl, rfl, rfl, rfl⟩ := loadV_ptrCellAt_inv hch hc ‹m.LoadV _ _ _ _ _ _ _›
        refine ⟨rfl, .ptr hp ?_, by simp [W]⟩
        intro t ht; simp at ht; subst ht; rfl
      all_goals simp_all [storeLhs, liftThrough, Ast.Expr.ty]
      all_goals (rename_i h; cases (getElem_singleton_pend h))
  | @arith o k a b fe ty cat loc ka kb hv ha hb =>
    obtain ⟨v, hv⟩ := isSome_iff.mp hv
    obtain ⟨hta, htb, s, w, x, y, hk, hx, hy, hxy⟩ := pureVal_arith_inv hv
    cases hr
    case arith =>
      cases ha with | val hx' hfa => cases hb with | val hy' hfb =>
      rw [hx] at hx'; cases hx'; rw [hy] at hy'; cases hy'
      rename_i hk' _ hxy'
      have hk'' : arithIntOf k = _ := ‹arithIntOf k = some (_, _)›
      rw [hk] at hk''; cases hk''
      rw [hxy] at hxy'; cases hxy'
      exact ⟨rfl, .val hv (reads_append hfa hfb), by simp [W, Wl]⟩
    case farith => rename_i h _ _; cases k <;> simp_all [arithIntOf, arithFltOf]
    case carith => rename_i h _ _; cases k <;> simp_all [arithIntOf, cplxArithOf]
    all_goals simp_all [storeLhs, compoundLhs, liftThrough, vmStride, Ast.Expr.ty]
    exact (getElem_pair_pend ha hb ‹_›).elim
  | @cmp o k a b fe ty cat loc ka kb hv ha hb =>
    obtain ⟨v, hv⟩ := isSome_iff.mp hv
    obtain ⟨hk, hta, htb, x, y, hx, hy, hxy⟩ := pureVal_cmp_inv hv
    subst hxy
    obtain ⟨ia, hia, -, -⟩ := intTy_ty hta
    obtain ⟨ib, hib, -, -⟩ := intTy_ty htb
    cases hr
    case cmpInt =>
      cases ha with | val hx' hfa => cases hb with | val hy' hfb =>
      rw [hx] at hx'; cases hx'; rw [hy] at hy'; cases hy'
      exact ⟨rfl, .val hv (reads_append hfa hfb), by simp [W, Wl]⟩
    case cmpFlt => cases k <;> simp_all [cmpIsInt, cmpFltOf]
    case cmpCplx => cases k <;> simp_all [cmpIsInt, cmpCplxOf]
    all_goals simp_all [storeLhs, compoundLhs, liftThrough, vmStride, Ast.Expr.ty, cmpIsInt]
    exact (getElem_pair_pend ha hb ‹_›).elim
  | @conv k e₁ cst fe rp ty cat loc ke hk₁ hv hk =>
    obtain ⟨v, hv⟩ := isSome_iff.mp hv
    obtain ⟨hte, k₂, x, htk, hx, hvx⟩ := pureVal_conv_inv hk₁ hv
    subst hvx
    obtain ⟨ie, hie, -, -⟩ := intTy_ty hte
    cases hr
    case conv =>
      cases hk with
      | ptr hp => exact (pureVal_ptrVal hx hp).elim
      | val hx' hf =>
      rw [hx] at hx'; cases hx'
      rename_i hc
      cases hc <;> simp_all [Ast.Expr.ty, intConvKind, intKindIn]
      exact ⟨.val hv hf, by simp [W, Wl]⟩
    all_goals simp_all [Ast.Expr.ty, intConvKind]
    all_goals first
      | (rename_i h; have := getElem_singleton_pend h; subst this; exact hk.not_pend.elim)
      | (cases hk <;> simp_all [pureVal]; done)
  | decay hv hk => exact red_decay hv hk hr
  | ptrAdd hv ha hi => exact red_ptrAdd hv ha hi hr
  | deref _ hk => exact red_deref hk hr
  | dload hv hk => exact red_dload hv hk hr
  | @unary op k a ty cat loc ka hv hk =>
    obtain ⟨v, hv⟩ := isSome_iff.mp hv
    obtain ⟨hta, s, w, x, hk', hx, hxv⟩ := pureVal_unary_inv hv
    obtain ⟨ia, hia, -, -⟩ := intTy_ty hta
    cases hr
    case unary =>
      cases hk with | val hx' hf =>
      rw [hx] at hx'; cases hx'
      rename_i hk'' hxv'
      rw [hk'] at hk''; cases hk''
      rw [hxv] at hxv'; cases hxv'
      exact ⟨rfl, .val hv hf, by simp [W, Wl]⟩
    case fneg => cases k <;> simp_all [arithIntOf, arithFltOf]
    case cneg => cases k <;> simp_all [arithIntOf, cplxArithOf]
    all_goals simp_all [storeLhs, liftThrough, Ast.Expr.ty]
    all_goals (rename_i h; have := getElem_singleton_pend h; subst this; exact hk.not_pend.elim)
  | @logNot a ty cat loc ka hv hk =>
    obtain ⟨v, hv⟩ := isSome_iff.mp hv
    obtain ⟨hta, x, hx, hxv⟩ := pureVal_logNot_inv hv
    subst hxv
    cases hr
    case logNot =>
      cases hk with
      | ptr hp => exact (pureVal_ptrVal hx hp).elim
      | val hx' hf =>
      rw [hx] at hx'; cases hx'
      rename_i ht
      simp only [truth, Option.some.injEq] at ht; subst ht
      refine ⟨rfl, .val (by rw [hv]; by_cases h0 : x = 0 <;> simp [h0]) hf, by simp [W, Wl]⟩
    all_goals simp_all [storeLhs, liftThrough, Ast.Expr.ty]
    all_goals (rename_i h; have := getElem_singleton_pend h; subst this; exact hk.not_pend.elim)
  | ptrDiff hv ha hb => exact red_ptrDiff hv ha hb hr
  | member hv hk => exact red_member hv hk hr
  | mload hv hk => exact red_mload hv hk hr
  | mpload hv hk => exact red_mpload hv hk hr
  | addrOf hv hk => exact red_addrOf hv hk hr
  | pconv hv hk => exact red_pconv hv hk hr
  | pcast hv hk => exact red_pcast hv hk hr
  | pnull hv hk => exact red_pnull hv hk hr

/-- **The steps of a partly evaluated subexpression**: each leaves the
memory as it is, keeps the invariant and decreases the work. -/
theorem red_PE {X : Ctx} {m : Mem} {e : Ast.Expr} {r : RExpr} (h : PE X m e r) {r' : RExpr} {m' : Mem}
    (hr : Red X r m r' m') : m' = m ∧ PE X m e r' ∧ W r' < W r := by
  cases h with
  | src hg => exact red_src hg hr
  | val => cases hr
  | loc => cases hr
  | load hv hk => exact red_op (.load hv hk) hr
  | pload hv hk => exact red_op (.pload hv hk) hr
  | arith hv ha hb => exact red_op (.arith hv ha hb) hr
  | cmp hv ha hb => exact red_op (.cmp hv ha hb) hr
  | conv hk hv he => exact red_op (.conv hk hv he) hr
  | ptr => cases hr
  | dloc => cases hr
  | decay hv hk => exact red_op (.decay hv hk) hr
  | ptrAdd hv ha hi => exact red_op (.ptrAdd hv ha hi) hr
  | deref hv hk => exact red_op (.deref hv hk) hr
  | dload hv hk => exact red_op (.dload hv hk) hr
  | unary hv hk => exact red_op (.unary hv hk) hr
  | logNot hv hk => exact red_op (.logNot hv hk) hr
  | ptrDiff hv ha hb => exact red_ptrDiff hv ha hb hr
  | mloc => cases hr
  | sloc => cases hr
  | member hv hk => exact red_member hv hk hr
  | mload hv hk => exact red_mload hv hk hr
  | mpload hv hk => exact red_mpload hv hk hr
  | addrOf hv hk => exact red_addrOf hv hk hr
  | pconv hv hk => exact red_pconv hv hk hr
  | pcast hv hk => exact red_pcast hv hk hr
  | pnull hv hk => exact red_pnull hv hk hr

/-! ### Memories whose live blocks read alike -/

/-- Block `b` is no live block of `m`: absent, or dead. -/
def DeadIn (m : Mem) (b : BlockId) : Prop := ∀ blk, m.blocks b = some blk → blk.alive = false

/-- **Two memories with the same classes committed to their upper
blocks**: what `litC`, and so `addPtr`, reads of an ambiguous pointer. -/
def ChoiceT (m₁ m : Mem) : Prop := ∀ i, m₁.choiceOf i = some true ↔ m.choiceOf i = some true

theorem ChoiceT.refl (m : Mem) : ChoiceT m m := fun _ => .rfl

theorem ChoiceT.of_eq {m₁ m : Mem} (h₁ : m₁.ambChoice = m.ambChoice) (h₂ : m₁.ambRep = m.ambRep) : ChoiceT m₁ m := by
  intro i; simp [Mem.choiceOf, h₁, h₂]

theorem litC_choiceT {m₁ m : Mem} (h : ChoiceT m₁ m) (q : Ptr) : litC m₁ q = litC m q := by
  cases q with
  | amb b₁ b₂ i s =>
    simp only [litC]
    by_cases hc : m.choiceOf i = some true
    · simp [hc, (h i).mpr hc]
    · have hc₁ : ¬ m₁.choiceOf i = some true := fun e => hc ((h i).mp e)
      simp [hc, hc₁]
  | _ => rfl

/-- **`m₁` has every class `m` has committed to its upper block so
committed** (and maybe more): what `m₁` reads of an ambiguous pointer
through `litC` it reads as `m` does wherever `m` reads a literal. -/
def ChoiceLE (m₁ m : Mem) : Prop := ∀ i, m.choiceOf i = some true → m₁.choiceOf i = some true

theorem ChoiceLE.refl (m : Mem) : ChoiceLE m m := fun _ h => h

theorem ChoiceT.le {m₁ m : Mem} (h : ChoiceT m₁ m) : ChoiceLE m₁ m := fun i => (h i).mpr

theorem ChoiceLE.trans {m₂ m₁ m : Mem} (h₂ : ChoiceLE m₂ m₁) (h₁ : ChoiceLE m₁ m) : ChoiceLE m₂ m :=
  fun i h => h₂ i (h₁ i h)

theorem litC_choiceLE {m₁ m : Mem} (h : ChoiceLE m₁ m) {q : Ptr} {b off : Nat} {s : PtrSub}
    (hl : litC m q = .blk b off s) : litC m₁ q = .blk b off s := by
  rcases litC_eq_blk hl with rfl | ⟨b₁, i, rfl, rfl, hc⟩
  · rfl
  · simp [litC, h i hc]

/-- Two memories in which every block live in either reads in `m₁` at
least as in `m` (`ShapeLE`: alike, but for an address `m₁` may have
recorded). Every read `pureVal` and `ptrVal` make is of a live block
(`cellVal`, `cellValAt`, `ptrCellAt`, and the checks of array decay,
pointer arithmetic and pointer casts), so a value they give in `m` they
give in `m₁` (`vals_liveLE`): the cells of the variables, and the
objects a pointer read from them points to, wherever they are. A read
may succeed in `m₁` only, when an address recorded there makes a block
aligned (`BlkAligned`). Revealing addresses gives it
(`shapeLE_revealMore`), and so does a call that leaves the caller's
blocks as they were and its own dead. -/
def LiveLE (m₁ m : Mem) : Prop := (∀ b, ¬ (DeadIn m₁ b ∧ DeadIn m b) → ShapeLE m₁ m b) ∧ ChoiceLE m₁ m

theorem cellVal_dead {m : Mem} {b : BlockId} (h : DeadIn m b) (n : Nat) (s : Bool) (al : Nat) :
    cellVal m b n s al = none := by
  unfold cellVal; split
  · rename_i blk hb; simp [CellOK, BlkAligned, h blk hb]
  · rfl

theorem cellValAt_dead {m : Mem} {b : BlockId} (h : DeadIn m b) (off n : Nat) (s : Bool) (al : Nat) :
    cellValAt m b off n s al = none := by
  unfold cellValAt; split
  · rename_i blk hb; simp [ReadOK, BlkAligned, h blk hb]
  · rfl

theorem ptrCellAt_dead {m : Mem} {b : BlockId} (h : DeadIn m b) (off al : Nat) : ptrCellAt m b off al = none := by
  unfold ptrCellAt; split
  · rename_i blk hb; simp [ReadOK, BlkAligned, h blk hb]
  · rfl

theorem addPtr_dead {m : Mem} {ps : PtrSub} {b : BlockId} (h : DeadIn m b) (off : Nat) (k : Int) : addPtr m (.blk b off ps) k = none := by
  simp only [addPtr]; split
  · rename_i blk hb; simp [h blk hb]
  · rfl

theorem cellVal_liveLE {m₁ m : Mem} (h : LiveLE m₁ m) {b : BlockId} {n : Nat} {s : Bool} {al : Nat} {v : Int}
    (hv : cellVal m b n s al = some v) : cellVal m₁ b n s al = some v := by
  by_cases hd : DeadIn m₁ b ∧ DeadIn m b
  · rw [cellVal_dead hd.2] at hv; cases hv
  · exact cellVal_le (h.1 b hd) hv

theorem cellValAt_liveLE {m₁ m : Mem} (h : LiveLE m₁ m) {b : BlockId} {off n : Nat} {s : Bool} {al : Nat} {v : Int}
    (hv : cellValAt m b off n s al = some v) : cellValAt m₁ b off n s al = some v := by
  by_cases hd : DeadIn m₁ b ∧ DeadIn m b
  · rw [cellValAt_dead hd.2] at hv; cases hv
  · exact cellValAt_le (h.1 b hd) hv

theorem ptrCellAt_liveLE {m₁ m : Mem} (h : LiveLE m₁ m) {b : BlockId} {off al : Nat} {q : Ptr}
    (hq : ptrCellAt m b off al = some q) : ptrCellAt m₁ b off al = some q := by
  by_cases hd : DeadIn m₁ b ∧ DeadIn m b
  · rw [ptrCellAt_dead hd.2] at hq; cases hq
  · exact ptrCellAt_le (h.1 b hd) hq

theorem readVal_liveLE {X : Ctx} {m₁ m : Mem} (h : LiveLE m₁ m) {r : VarRef} {t : QualType} {v : Int}
    (hv : readVal X m r t = some v) : readVal X m₁ r t = some v := by
  unfold readVal at hv ⊢; split at hv
  · rename_i hc
    simp only [hc, ↓reduceIte]
    revert hv; split
    · intro hv; exact cellVal_liveLE h hv
    · intro hv; cases hv
  · cases hv

theorem readPtr_liveLE {X : Ctx} {m₁ m : Mem} (h : LiveLE m₁ m) {r : VarRef} {t : QualType} {q : Ptr}
    (hq : readPtr X m r t = some q) : readPtr X m₁ r t = some q := by
  unfold readPtr at hq ⊢; split at hq
  · rename_i hc
    simp only [hc, ↓reduceIte]
    revert hq; split
    all_goals first | (intro hq; exact ptrCellAt_liveLE h hq) | (intro hq; cases hq)
  · cases hq

/-- The extent and alignment `decayExtent` computes for a variable of an
array type of a size known at compile time do not depend on memory (the
decay itself still checks the block, `DecayOK`). -/
theorem decayExtent_var (L : Linked) (a : Act) (m₁ m : Mem) {r : VarRef} {t : QualType} {l : SrcPos}
    (ht : runtimeArray t.ty = false) :
    decayExtent L a m₁ (.mk (.var r) t .lvalue l) = decayExtent L a m (.mk (.var r) t .lvalue l) := by
  simp [decayExtent, Ast.Expr.ty, ht]

/-- The extent and alignment `decayExtent` computes for a string literal
(an array of a size known at compile time) do not depend on memory; the
decay itself still checks the literal's block (`DecayOK`), reading no
object bytes. -/
theorem decayExtent_slit (L : Linked) (a : Act) (m₁ m : Mem) {s : String} {t : QualType} {l : SrcPos}
    (ht : runtimeArray t.ty = false) :
    decayExtent L a m₁ (.mk (.stringLit s) t .lvalue l) = decayExtent L a m (.mk (.stringLit s) t .lvalue l) := by
  simp [decayExtent, Ast.Expr.ty, ht]

theorem addPtr_congr {m₁ m : Mem} {ps : PtrSub} {b : BlockId} (h : ShapeLE m₁ m b) (off : Nat) (k : Int) :
    addPtr m₁ (.blk b off ps) k = addPtr m (.blk b off ps) k := by
  rcases h.core with ⟨h₁, h₂⟩ | ⟨blk₁, blk, h₁, h₂, e1, e2, e3, e4, -, -⟩
  · simp [addPtr, h₁, h₂]
  · have hd : (blk₁.alive = true ∧ blk₁.isObject = true ∧ off ≤ blk₁.size ∧ 0 ≤ (off : Int) + k ∧
        (off : Int) + k ≤ blk₁.size) = (blk.alive = true ∧ blk.isObject = true ∧ off ≤ blk.size ∧
        0 ≤ (off : Int) + k ∧ (off : Int) + k ≤ blk.size) := by simp [Block.isObject, e1, e3, e4]
    simp only [addPtr, h₁, h₂, hd]

theorem addPtr_liveLE_blk {m₁ m : Mem} (h : LiveLE m₁ m) (b off : Nat) (ps : PtrSub) (k : Int) :
    addPtr m₁ (.blk b off ps) k = addPtr m (.blk b off ps) k := by
  by_cases hd : DeadIn m₁ b ∧ DeadIn m b
  · rw [addPtr_dead hd.1, addPtr_dead hd.2]
  · exact addPtr_congr (h.1 b hd) off k

/-- **A move `addPtr` makes in `m` it makes in `m₁`.** -/
theorem addPtr_liveLE {m₁ m : Mem} (h : LiveLE m₁ m) {q p : Ptr} {k : Int} (ha : addPtr m q k = some p) :
    addPtr m₁ q k = some p := by
  obtain ⟨b, off, ps, -, hl, -⟩ := addPtr_some ha
  rw [addPtr_litC] at ha ⊢
  rw [hl] at ha; rw [litC_choiceLE h.2 hl, addPtr_liveLE_blk h]; exact ha

/-- With the same classes committed, `addPtr` is the same. -/
theorem addPtr_liveLE_eq {m₁ m : Mem} (h : LiveLE m₁ m) (hc : ChoiceT m₁ m) (q : Ptr) (k : Int) :
    addPtr m₁ q k = addPtr m q k := by
  rw [addPtr_litC, addPtr_litC m, litC_choiceT hc]
  cases e : litC m q with
  | blk b off ps => exact addPtr_liveLE_blk h b off ps k
  | amb b₁ b₂ i s =>
    have hn : m.choiceOf i ≠ some true := by
      intro hc; cases q with
      | amb => simp only [litC] at e; split at e <;> simp_all
      | _ => simp [litC] at e
    have hn₁ : m₁.choiceOf i ≠ some true := fun hc' => hn ((hc i).mp hc')
    simp [addPtr, hn, hn₁]
  | _ => simp [addPtr]

theorem memberPtr_liveLE {X : Ctx} {m₁ m : Mem} (h : LiveLE m₁ m) (c : CompositeId) (i : Nat) (q : Ptr) :
    memberPtr X m₁ c i q = memberPtr X m c i q := by
  cases q <;> simp [memberPtr, addPtr_liveLE_blk h]

/-- The extent and alignment `decayExtent` computes for a member of an
array type of a size known at compile time do not depend on memory (the
decay itself still checks the block, `DecayOK`). -/
theorem decayExtent_member (L : Linked) (a : Act) (m₁ m : Mem) {e : Ast.Expr} {c : CompositeId} {i : Nat}
    {t : QualType} {l : SrcPos} (ht : runtimeArray t.ty = false) :
    decayExtent L a m₁ (.mk (.member e c i) t .lvalue l) = decayExtent L a m (.mk (.member e c i) t .lvalue l) := by
  simp [decayExtent, Ast.Expr.ty, ht]

theorem decayOK_le {blk blk₁ : Block} (h : BlockLE blk blk₁) {n al : Nat} (hd : DecayOK blk n al) :
    DecayOK blk₁ n al := by
  obtain ⟨d1, d2, d3, d4⟩ := hd
  have d4' := d4.le h
  obtain ⟨e1, -, e3, e4, -⟩ := h
  exact ⟨by rw [e3]; exact d1, by simpa [Block.isObject, e4] using d2, by rw [e1]; exact d3, d4'⟩

theorem decayPtr_liveLE {X : Ctx} {m₁ m : Mem} (h : LiveLE m₁ m) {a : Ast.Expr} {p : Ptr}
    (hp : decayPtr X m a = some p) : decayPtr X m₁ a = some p := by
  have hblk : ∀ {b : BlockId} {blk : Block} {n al : Nat}, m.blocks b = some blk → DecayOK blk n al →
      ∃ blk₁, m₁.blocks b = some blk₁ ∧ DecayOK blk₁ n al := by
    intro b blk n al hb hd
    have hnd : ¬ (DeadIn m₁ b ∧ DeadIn m b) := fun hd' => by have := hd'.2 blk hb; rw [hd.1] at this; cases this
    rcases h.1 b hnd with ⟨-, h₂⟩ | ⟨blk₁, blk', h₁, h₂, hle⟩
    · rw [hb] at h₂; cases h₂
    · rw [hb] at h₂; cases h₂; exact ⟨blk₁, h₁, decayOK_le hle hd⟩
  rcases decayPtr_some hp with ⟨r, t, l, b, blk, rfl, ht, hr, hb, hd, rfl⟩ |
      ⟨r, tv, lv, c, i, t, l, b, blk, rfl, ht, hr, hm, hb, hd, rfl⟩ | ⟨s, t, l, b, blk, rfl, ht, hs, hb, hd, rfl⟩
  · rw [decayExtent_var X.L X.act m m₁ ht] at hd
    obtain ⟨blk₁, h₁, hd₁⟩ := hblk hb hd
    simp [decayPtr, ht, hr, h₁, hd₁]
  · rw [decayExtent_member X.L X.act m m₁ ht] at hd
    obtain ⟨blk₁, h₁, hd₁⟩ := hblk hb hd
    simp [decayPtr, ht, hr, h₁, hd₁, memberPtr_liveLE h, hm]
  · rw [decayExtent_slit X.L X.act m m₁ ht] at hd
    obtain ⟨blk₁, h₁, hd₁⟩ := hblk hb hd
    simp [decayPtr, ht, hs, h₁, hd₁]

theorem liveObjB_liveLE {m₁ m : Mem} (h : LiveLE m₁ m) (b : BlockId) : liveObjB m₁ b = liveObjB m b := by
  by_cases hd : DeadIn m₁ b ∧ DeadIn m b
  · have h₁ : ∀ m', DeadIn m' b → liveObjB m' b = false := by
      intro m' hd'; unfold liveObjB; split
      · rename_i blk hb; simp [hd' blk hb]
      · rfl
    rw [h₁ _ hd.1, h₁ _ hd.2]
  · rcases (h.1 b hd).core with ⟨h₁, h₂⟩ | ⟨blk₁, blk, h₁, h₂, -, -, ha, hk, -⟩
    · simp [liveObjB, h₁, h₂]
    · simp [liveObjB, h₁, h₂, ha, Block.isObject, hk]

theorem ptrDiffVal_liveLE {m₁ m : Mem} (h : LiveLE m₁ m) (T : Target) (k : IntKind) (sz : Nat) (p q : Ptr) :
    ptrDiffVal T m₁ k sz p q = ptrDiffVal T m k sz p q := by
  cases p <;> cases q <;> simp [ptrDiffVal, liveObjB_liveLE h]

theorem castPtr_liveLE {X : Ctx} {m₁ m : Mem} (h : LiveLE m₁ m) {src dst : CType} {p p' : Ptr}
    (hp : castPtr X m src dst p = some p') : castPtr X m₁ src dst p = some p' := by
  obtain ⟨rfl, ⟨q₀, rfl⟩, q, rfl, ha⟩ := castPtr_some hp
  rcases ha with ha | ⟨b, off, sb, blk, rfl, hb, hal, h1, h2⟩ | ⟨b₁, b₂, i, sb, rfl, h1⟩
  · rcases ha with ha | ha
    · exact castPtr_of_addsQuals _ ha
    · exact castPtr_of_fromVoidPtr _ ha
  · have hd : ¬ (DeadIn m₁ b ∧ DeadIn m b) := fun hd => by simp [hd.2 blk hb] at hal
    rcases h.1 b hd with ⟨-, h₂⟩ | ⟨blk₁, blk', h₁, h₂, hle⟩
    · rw [hb] at h₂; cases h₂
    · rw [hb] at h₂; cases h₂
      by_cases hq : addsQuals (.pointer q₀) q = true ∨ fromVoidPtr (.pointer q₀) = true
      · rcases hq with hq | hq
        · exact castPtr_of_addsQuals _ hq
        · exact castPtr_of_fromVoidPtr _ hq
      · simp only [not_or] at hq
        simp [castPtr, hq.1, hq.2, h₁, hle.2.2.1, hal, h1, h2.le hle]
  · by_cases hq : addsQuals (.pointer q₀) q = true ∨ fromVoidPtr (.pointer q₀) = true
    · rcases hq with hq | hq
      · exact castPtr_of_addsQuals _ hq
      · exact castPtr_of_fromVoidPtr _ hq
    · simp only [not_or] at hq
      simp [castPtr, hq.1, hq.2, h1]

/-- **A value a pure expression has in `m` it has in a memory `m₁` that
reads at least as `m` does** (`LiveLE`). -/
theorem vals_liveLE_all {X : Ctx} {m₁ m : Mem} (h : LiveLE m₁ m) :
    (∀ e v, pureVal X m e = some v → pureVal X m₁ e = some v) ∧
      (∀ e q, locVal X m e = some q → locVal X m₁ e = some q) ∧
      ∀ e q, ptrVal X m e = some q → ptrVal X m₁ e = some q := by
  apply pureVal.mutual_induct X m (fun e => ∀ v, pureVal X m e = some v → pureVal X m₁ e = some v)
    (fun e => ∀ q, locVal X m e = some q → locVal X m₁ e = some q)
    (fun e => ∀ q, ptrVal X m e = some q → ptrVal X m₁ e = some q)
  all_goals intros
  all_goals rename_i hw
  all_goals (try simp only [pureVal, ptrVal, locVal,
    ptrDiffVal_liveLE h, memberPtr_liveLE h] at *)
  all_goals (try simp only [*, ↓reduceIte] at hw)
  all_goals (try contradiction)
  all_goals mono_facts [readVal_liveLE h, cellValAt_liveLE h, ptrCellAt_liveLE h, readPtr_liveLE h, castPtr_liveLE h,
    decayPtr_liveLE h, addPtr_liveLE h]
  all_goals (try simp only [*, ↓reduceIte])
  all_goals first
    | (obtain ⟨_, hx, rfl⟩ := Option.map_eq_some_iff.mp hw
       mono_facts []
       simp only [*, Option.map_some])
    | -- `nullToPointer` of an integer 0: still an integer in `m₁`, so not a pointer there either.
      (simp only [and_self, ↓reduceIte, Option.some.injEq] at hw; subst hw
       obtain ⟨-, h0⟩ := ‹ptrDst _ = true ∧ pureVal X m _ = some 0›
       have h1 := ‹∀ (v : Int), pureVal X m _ = some v → pureVal X m₁ _ = some v› _ h0
       split
       · exact (pureVal_ptrVal h1 ‹_›).elim
       · simp [h1])

theorem vals_liveLE {X : Ctx} {m₁ m : Mem} (h : LiveLE m₁ m) :
    (∀ e v, pureVal X m e = some v → pureVal X m₁ e = some v) ∧
      ∀ e q, ptrVal X m e = some q → ptrVal X m₁ e = some q :=
  ⟨(vals_liveLE_all h).1, (vals_liveLE_all h).2.2⟩

/-! ### Memories with the same cells -/

/-- **A partly evaluated expression stays one** in a memory whose live
blocks read at least as they do (`LiveLE`). -/
theorem PE.liveLE {X : Ctx} {m' m : Mem} {e : Ast.Expr} {r : RExpr} (hp : PE X m e r) (h : LiveLE m' m) :
    PE X m' e r := by
  have hv := (vals_liveLE (X := X) h).1
  have hq := (vals_liveLE (X := X) h).2
  have hl := (vals_liveLE_all (X := X) h).2.1
  have hvS : ∀ e, (pureVal X m e).isSome → (pureVal X m' e).isSome := fun e he => by
    obtain ⟨v, hv'⟩ := Option.isSome_iff_exists.mp he; simp [hv _ _ hv']
  have hqS : ∀ e, (ptrVal X m e).isSome → (ptrVal X m' e).isSome := fun e he => by
    obtain ⟨v, hv'⟩ := Option.isSome_iff_exists.mp he; simp [hq _ _ hv']
  have hlS : ∀ e, (locVal X m e).isSome → (locVal X m' e).isSome := fun e he => by
    obtain ⟨v, hv'⟩ := Option.isSome_iff_exists.mp he; simp [hl _ _ hv']
  induction hp with
  | src hg =>
    refine .src ?_
    rcases hg with hg | hg | hg | ⟨p, sb, t, l, rfl, hg⟩ | ⟨a, c, i, t, l, rfl, hg⟩ | hg
    · exact .inl (by first | exact hv _ _ hg | exact hvS _ hg)
    · exact .inr (.inl hg)
    · exact .inr (.inr (.inl (by first | exact hq _ _ hg | exact hqS _ hg)))
    · exact .inr (.inr (.inr (.inl ⟨p, sb, t, l, rfl, by first | exact hq _ _ hg | exact hqS _ hg⟩)))
    · exact .inr (.inr (.inr (.inr (.inl ⟨a, c, i, t, l, rfl, by first | exact hl _ _ hg | exact hlS _ hg⟩))))
    · exact .inr (.inr (.inr (.inr (.inr hg))))
  | val hp hr => exact .val (by first | exact hv _ _ hp | exact hvS _ hp) hr
  | loc hb => exact .loc hb
  | sloc hb => exact .sloc hb
  | load hp _ ih => exact .load (by first | exact hv _ _ hp | exact hvS _ hp) ih
  | pload hp _ ih => exact .pload (by first | exact hq _ _ hp | exact hqS _ hp) ih
  | arith hp _ _ iha ihb => exact .arith (by first | exact hv _ _ hp | exact hvS _ hp) iha ihb
  | cmp hp _ _ iha ihb => exact .cmp (by first | exact hv _ _ hp | exact hvS _ hp) iha ihb
  | conv hk hp _ ih => exact .conv hk (by first | exact hv _ _ hp | exact hvS _ hp) ih
  | ptr hp hr => exact .ptr (by first | exact hq _ _ hp | exact hqS _ hp) hr
  | decay hp _ ih => exact .decay (by first | exact hq _ _ hp | exact hqS _ hp) ih
  | ptrAdd hp _ _ iha ihb => exact .ptrAdd (by first | exact hq _ _ hp | exact hqS _ hp) iha ihb
  | dloc hp hr => exact .dloc (by first | exact hq _ _ hp | exact hqS _ hp) hr
  | deref hp _ ih => exact .deref (by first | exact hq _ _ hp | exact hqS _ hp) ih
  | dload hp _ ih => exact .dload (by first | exact hv _ _ hp | exact hvS _ hp) ih
  | unary hp _ ih => exact .unary (by first | exact hv _ _ hp | exact hvS _ hp) ih
  | logNot hp _ ih => exact .logNot (by first | exact hv _ _ hp | exact hvS _ hp) ih
  | ptrDiff hp _ _ iha ihb => exact .ptrDiff (by first | exact hv _ _ hp | exact hvS _ hp) iha ihb
  | mloc hp hr => exact .mloc (by first | exact hl _ _ hp | exact hlS _ hp) hr
  | member hp _ ih => exact .member (by first | exact hl _ _ hp | exact hlS _ hp) ih
  | mload hp _ ih => exact .mload (by first | exact hv _ _ hp | exact hvS _ hp) ih
  | mpload hp _ ih => exact .mpload (by first | exact hq _ _ hp | exact hqS _ hp) ih
  | addrOf hp _ ih => exact .addrOf (by first | exact hq _ _ hp | exact hqS _ hp) ih
  | pconv hp _ ih => exact .pconv (by first | exact hq _ _ hp | exact hqS _ hp) ih
  | pcast hp _ ih => exact .pcast (by first | exact hq _ _ hp | exact hqS _ hp) ih
  | pnull hp _ ih => exact .pnull (by first | exact hq _ _ hp | exact hqS _ hp) ih

/-- Two memories in which every block reads in `m₁` at least as in `m`
(`ShapeLE`): a memory and one with more addresses revealed
(`shapeLE_revealMore`). -/
def CellsLE (m₁ m : Mem) : Prop := (∀ b, ShapeLE m₁ m b) ∧ ChoiceLE m₁ m

theorem CellsLE.liveLE {m₁ m : Mem} (h : CellsLE m₁ m) : LiveLE m₁ m := ⟨fun b _ => h.1 b, h.2⟩

theorem readVal_cellsLE {X : Ctx} {m₁ m : Mem} (h : CellsLE m₁ m) {r : VarRef} {t : QualType} {v : Int}
    (hv : readVal X m r t = some v) : readVal X m₁ r t = some v := readVal_liveLE h.liveLE hv

theorem pureVal_cellsLE {X : Ctx} {m₁ m : Mem} (h : CellsLE m₁ m) {e : Ast.Expr} {v : Int}
    (hv : pureVal X m e = some v) : pureVal X m₁ e = some v :=
  (vals_liveLE h.liveLE).1 e v hv

theorem ptrVal_cellsLE {X : Ctx} {m₁ m : Mem} (h : CellsLE m₁ m) {e : Ast.Expr} {q : Ptr}
    (hq : ptrVal X m e = some q) : ptrVal X m₁ e = some q :=
  (vals_liveLE h.liveLE).2 e q hq

theorem locVal_cellsLE {X : Ctx} {m₁ m : Mem} (h : CellsLE m₁ m) {e : Ast.Expr} {q : Ptr}
    (hq : locVal X m e = some q) : locVal X m₁ e = some q :=
  (vals_liveLE_all h.liveLE).2.1 e q hq

/-- Two memories in which every block live in either reads alike
(`shapeOf`, its address included): a memory and one a call left with
the caller's blocks as they were and its own dead (`Keeps.liveEq`).
Pure expressions have the same values in both (`vals_liveEq`). -/
def LiveEq (m₁ m : Mem) : Prop :=
  (∀ b, ¬ (DeadIn m₁ b ∧ DeadIn m b) → shapeOf m₁ b = shapeOf m b) ∧ ChoiceT m₁ m

theorem LiveEq.le {m₁ m : Mem} (h : LiveEq m₁ m) : LiveLE m₁ m := ⟨fun b hd => .of_eq (h.1 b hd), h.2.le⟩

/-- Two memories in which every block reads alike (`shapeOf`, its
address included): a memory and one with more constraints observed
(`Observed.cellsEq`). -/
def CellsEq (m₁ m : Mem) : Prop := (∀ b, shapeOf m₁ b = shapeOf m b) ∧ ChoiceT m₁ m

theorem CellsEq.le {m₁ m : Mem} (h : CellsEq m₁ m) : CellsLE m₁ m := ⟨fun b => .of_eq (h.1 b), h.2.le⟩

theorem CellsEq.liveEq {m₁ m : Mem} (h : CellsEq m₁ m) : LiveEq m₁ m := ⟨fun b _ => h.1 b, h.2⟩

theorem cellValAt_liveEq {m₁ m : Mem} (h : LiveEq m₁ m) (b : BlockId) (off n : Nat) (s : Bool) (al : Nat) :
    cellValAt m₁ b off n s al = cellValAt m b off n s al := by
  by_cases hd : DeadIn m₁ b ∧ DeadIn m b
  · rw [cellValAt_dead hd.1, cellValAt_dead hd.2]
  · exact cellValAt_congr (h.1 b hd) off n s al

theorem ptrCellAt_liveEq {m₁ m : Mem} (h : LiveEq m₁ m) (b : BlockId) (off al : Nat) :
    ptrCellAt m₁ b off al = ptrCellAt m b off al := by
  by_cases hd : DeadIn m₁ b ∧ DeadIn m b
  · rw [ptrCellAt_dead hd.1, ptrCellAt_dead hd.2]
  · exact ptrCellAt_congr (h.1 b hd) off al

theorem cellVal_liveEq {m₁ m : Mem} (h : LiveEq m₁ m) (b : BlockId) (n : Nat) (s : Bool) (al : Nat) :
    cellVal m₁ b n s al = cellVal m b n s al := by
  by_cases hd : DeadIn m₁ b ∧ DeadIn m b
  · rw [cellVal_dead hd.1, cellVal_dead hd.2]
  · exact cellVal_congr (h.1 b hd) n s al

theorem readVal_liveEq {X : Ctx} {m₁ m : Mem} (h : LiveEq m₁ m) (r : VarRef) (t : QualType) :
    readVal X m₁ r t = readVal X m r t := by
  unfold readVal; split
  · split
    · rename_i b n s al hb _; exact cellVal_liveEq h b n s al
    · rfl
  · rfl

theorem castPtr_liveEq {X : Ctx} {m₁ m : Mem} (h : LiveEq m₁ m) (src dst : CType) (p : Ptr) :
    castPtr X m₁ src dst p = castPtr X m src dst p := by
  unfold castPtr
  split
  · split
    · rfl
    · split
      · rename_i b off sb'
        by_cases hd : DeadIn m₁ b ∧ DeadIn m b
        · cases h₁ : m₁.blocks b <;> cases h₂ : m.blocks b
          · rfl
          · simp [hd.2 _ h₂]
          · simp [hd.1 _ h₁]
          · simp [hd.1 _ h₁, hd.2 _ h₂]
        · rcases shapeOf_eq (h.1 b hd) with ⟨h₁, h₂⟩ | ⟨blk₁, blk, h₁, h₂, -, e2, e3, -, -, -⟩
          · simp [h₁, h₂]
          · have ha : ∀ al, BlkAligned blk₁ al = BlkAligned blk al := fun al => by
              simp [BlkAligned, e2, shapeOf_addr (h.1 b hd) h₁ h₂]
            simp [h₁, h₂, e3, ha]
      · rfl
      · rfl
  · rfl

theorem decayPtr_liveEq {X : Ctx} {m₁ m : Mem} (h : LiveEq m₁ m) (a : Ast.Expr) :
    decayPtr X m₁ a = decayPtr X m a := by
  unfold decayPtr
  split
  · rename_i r t l
    split
    · rfl
    · rename_i ht
      rw [decayExtent_var X.L X.act m₁ m (by simpa using ht)]
      split
      · rename_i b n al hb _
        by_cases hd : DeadIn m₁ b ∧ DeadIn m b
        · have e₁ : ∀ blk, m₁.blocks b = some blk → ¬ DecayOK blk n al := fun blk hb h' => by
            simp [DecayOK, hd.1 blk hb] at h'
          have e₂ : ∀ blk, m.blocks b = some blk → ¬ DecayOK blk n al := fun blk hb h' => by
            simp [DecayOK, hd.2 blk hb] at h'
          cases h₁ : m₁.blocks b <;> cases h₂ : m.blocks b <;> simp_all
        rcases shapeOf_eq (h.1 b hd) with ⟨h₁, h₂⟩ | ⟨blk₁, blk, h₁, h₂, e1, e2, e3, e4, -, -⟩
        · simp [h₁, h₂]
        · have hd : DecayOK blk₁ n al = DecayOK blk n al := by
            simp [DecayOK, BlkAligned, Block.isObject, e1, e2, e3, e4, shapeOf_addr (h.1 b hd) h₁ h₂]
          simp only [h₁, h₂, hd]
      · rfl
  · rename_i r tv lv c i t l
    split
    · rfl
    · rename_i ht
      rw [decayExtent_member X.L X.act m₁ m (by simpa using ht)]
      simp only [memberPtr_liveLE h.le]
      split
      · rename_i b n al hb _
        by_cases hd : DeadIn m₁ b ∧ DeadIn m b
        · have e₁ : ∀ blk, m₁.blocks b = some blk → ¬ DecayOK blk n al := fun blk hb h' => by
            simp [DecayOK, hd.1 blk hb] at h'
          have e₂ : ∀ blk, m.blocks b = some blk → ¬ DecayOK blk n al := fun blk hb h' => by
            simp [DecayOK, hd.2 blk hb] at h'
          cases h₁ : m₁.blocks b <;> cases h₂ : m.blocks b <;> simp_all
        rcases shapeOf_eq (h.1 b hd) with ⟨h₁, h₂⟩ | ⟨blk₁, blk, h₁, h₂, e1, e2, e3, e4, -, -⟩
        · simp [h₁, h₂]
        · have hd : DecayOK blk₁ n al = DecayOK blk n al := by
            simp [DecayOK, BlkAligned, Block.isObject, e1, e2, e3, e4, shapeOf_addr (h.1 b hd) h₁ h₂]
          simp only [h₁, h₂, hd]
      · rfl
  · rename_i s t l
    split
    · rfl
    · rename_i ht
      rw [decayExtent_slit X.L X.act m₁ m (by simpa using ht)]
      split
      · rename_i b n al hb _
        by_cases hd : DeadIn m₁ b ∧ DeadIn m b
        · have e₁ : ∀ blk, m₁.blocks b = some blk → ¬ DecayOK blk n al := fun blk hb h' => by
            simp [DecayOK, hd.1 blk hb] at h'
          have e₂ : ∀ blk, m.blocks b = some blk → ¬ DecayOK blk n al := fun blk hb h' => by
            simp [DecayOK, hd.2 blk hb] at h'
          cases h₁ : m₁.blocks b <;> cases h₂ : m.blocks b <;> simp_all
        rcases shapeOf_eq (h.1 b hd) with ⟨h₁, h₂⟩ | ⟨blk₁, blk, h₁, h₂, e1, e2, e3, e4, -, -⟩
        · simp [h₁, h₂]
        · have hd : DecayOK blk₁ n al = DecayOK blk n al := by
            simp [DecayOK, BlkAligned, Block.isObject, e1, e2, e3, e4, shapeOf_addr (h.1 b hd) h₁ h₂]
          simp only [h₁, h₂, hd]
      · rfl
  · rfl

theorem readPtr_liveEq {X : Ctx} {m₁ m : Mem} (h : LiveEq m₁ m) (r : VarRef) (t : QualType) :
    readPtr X m₁ r t = readPtr X m r t := by
  unfold readPtr; split
  · split
    · rename_i b al hb _; exact ptrCellAt_liveEq h b 0 al
    · rename_i b al hb _; exact ptrCellAt_liveEq h b 0 al
    · rfl
  · rfl

/-- **Memories whose live blocks read alike give pure expressions the
same values.** -/
theorem vals_liveEq_all {X : Ctx} {m₁ m : Mem} (h : LiveEq m₁ m) :
    (∀ e, pureVal X m₁ e = pureVal X m e) ∧ (∀ e, locVal X m₁ e = locVal X m e) ∧
      ∀ e, ptrVal X m₁ e = ptrVal X m e := by
  have hl := h.le
  apply pureVal.mutual_induct X m (fun e => pureVal X m₁ e = pureVal X m e) (fun e => locVal X m₁ e = locVal X m e)
    (fun e => ptrVal X m₁ e = ptrVal X m e)
  all_goals intros
  all_goals first
    | (simp only [pureVal, ptrVal, locVal, readVal_liveEq h, readPtr_liveEq h, decayPtr_liveEq h,
        cellValAt_liveEq h, ptrCellAt_liveEq h, addPtr_liveLE_eq hl h.2, ptrDiffVal_liveLE hl,
        memberPtr_liveLE hl, castPtr_liveEq h, *]; done)
    | (rw [pureVal.eq_def, pureVal.eq_def]; dsimp only; simp only [*, Bool.false_eq_true, ↓reduceIte]; done)
    | (rw [ptrVal.eq_def, ptrVal.eq_def]; dsimp only; simp only [*, Bool.false_eq_true, ↓reduceIte]; done)
    | (simp only [pureVal, ptrVal, cellValAt_liveEq h, ptrCellAt_liveEq h, *]; done)
    | (rw [pureVal.eq_5, pureVal.eq_5] <;> first | assumption | (simp only [*, Bool.false_eq_true, ↓reduceIte]; done))

theorem vals_liveEq {X : Ctx} {m₁ m : Mem} (h : LiveEq m₁ m) :
    (∀ e, pureVal X m₁ e = pureVal X m e) ∧ ∀ e, ptrVal X m₁ e = ptrVal X m e :=
  ⟨(vals_liveEq_all h).1, (vals_liveEq_all h).2.2⟩

theorem pureVal_cellsEq {X : Ctx} {m₁ m : Mem} (h : CellsEq m₁ m) (e : Ast.Expr) : pureVal X m₁ e = pureVal X m e :=
  (vals_liveEq_all h.liveEq).1 e

theorem ptrVal_cellsEq {X : Ctx} {m₁ m : Mem} (h : CellsEq m₁ m) (e : Ast.Expr) : ptrVal X m₁ e = ptrVal X m e :=
  (vals_liveEq_all h.liveEq).2.2 e

theorem locVal_cellsEq {X : Ctx} {m₁ m : Mem} (h : CellsEq m₁ m) (e : Ast.Expr) : locVal X m₁ e = locVal X m e :=
  (vals_liveEq_all h.liveEq).2.1 e

/-- A block that decays in `m` decays in a memory that reads it alike. -/
theorem resolve_decay {m₁ m : Mem} {b : BlockId} {blk : Block} {n al : Nat} (hs : ShapeLE m₁ m b)
    (hb : m.blocks b = some blk) (hok : DecayOK blk n al) : m₁.Resolve (.blk b 0 .whole) n al b 0 := by
  rcases hs with ⟨-, h₂⟩ | ⟨blk₁, blk', h₁, h₂, hle⟩
  · rw [hb] at h₂; cases h₂
  · rw [hb] at h₂; cases h₂
    obtain ⟨d1, d2, d3, d4⟩ := decayOK_le hle hok
    exact .blk h₁ d1 d2 (by simpa using d3) (BlkAligned.aligned h₁ d4 (Nat.dvd_zero _))

/-- Pointer arithmetic within an object, in a memory that reads it alike. -/
theorem ptrAdd_of_addPtr {m₁ m : Mem} {ps : PtrSub} {b : BlockId} {off : Nat} {k : Int} {p : Ptr} (hs : ShapeLE m₁ m b)
    (h : addPtr m (.blk b off ps) k = some p) : m₁.PtrAdd (.blk b off ps) k p := by
  obtain ⟨b', off', _, blk, he, hb, hal, hob, hoff, h0, h1, rfl⟩ := addPtr_some h
  cases he
  rcases hs.core with ⟨-, h₂⟩ | ⟨blk₁, blk', h₁, h₂, e1, e2, e3, e4, -, -⟩
  · rw [hb] at h₂; cases h₂
  · rw [hb] at h₂; cases h₂
    exact .blk h₁ (by rw [e3]; exact hal) (by simpa [Block.isObject, e4] using hob) (by rw [e1]; exact hoff) h0
      (by rw [e1]; exact h1)

/-- **`addPtr`'s move is the model's**, of the pointer as the memory
reads it (`Mem.norm`), and recording it changes nothing
(`Mem.commitAdd`). -/
theorem ptrAdd_norm_of_addPtr {m : Mem} {q p : Ptr} {k : Int} (h : addPtr m q k = some p) :
    m.PtrAdd (m.norm q) k p ∧ m.commitAdd q k = m := by
  obtain ⟨b, off, ps, blk, hlit, -⟩ := addPtr_some h
  refine ⟨?_, commitAdd_of_litC hlit k⟩
  rw [norm_of_litC hlit]
  exact ptrAdd_of_addPtr (.refl _ _) (by rw [← hlit, ← addPtr_litC]; exact h)

/-! ### Progress -/

theorem conflict_reads {f g : Footprint} (hf : Reads f) (hg : Reads g) : ¬ Conflict f g := by
  rintro ⟨x, hx, y, hy, -, hw⟩
  rcases hw with hw | hw
  · simp [hf x hx] at hw
  · simp [hg y hy] at hw

theorem noConflict_reads {fs : List Footprint} (h : ∀ f ∈ fs, Reads f) : NoConflict fs :=
  fun _ _ _ _ _ hi hj => conflict_reads (h _ (List.mem_of_getElem? hi)) (h _ (List.mem_of_getElem? hj))

theorem not_writeClash_reads {fp : Footprint} (hf : Reads fp) (t : Touch) : ¬ WriteClash fp t := by
  rintro ⟨x, hx, hw, -⟩; simp [hf x hx] at hw

theorem PE.var_done {X : Ctx} {m : Mem} {r : VarRef} {t : QualType} {l : SrcPos} {k : RExpr}
    (h : PE X m (.mk (.var r) t .lvalue l) k) (hd : k.done.isSome) : ∃ b, refBlock X r = some b ∧ k = .loc (.blk b 0 .whole) [] := by
  rcases h.var_cases with rfl | h
  · simp [RExpr.done] at hd
  · exact h

theorem PE.slit_done {X : Ctx} {m : Mem} {s : String} {t : QualType} {l : SrcPos} {k : RExpr}
    (h : PE X m (.mk (.stringLit s) t .lvalue l) k) (hd : k.done.isSome) :
    ∃ b, X.L.strBlock X.act.unit s = some b ∧ k = .loc (.blk b 0 .whole) [] := by
  rcases h.slit_cases with rfl | h
  · simp [RExpr.done] at hd
  · exact h

theorem PE.done_val {X : Ctx} {m : Mem} {e : Ast.Expr} {k : RExpr} (h : PE X m e k) (hd : k.done.isSome)
    (hv : (pureVal X m e).isSome) : ∃ v fp, pureVal X m e = some v ∧ Reads fp ∧ k = .val (.int v) fp := by
  cases h with
  | val hv' hf => exact ⟨_, _, hv', hf, rfl⟩
  | loc => simp [pureVal] at hv
  | ptr hp => obtain ⟨v, hv⟩ := isSome_iff.mp hv; exact (pureVal_ptrVal hv hp).elim
  | dloc => simp [pureVal] at hv
  | mloc => simp [pureVal] at hv
  | sloc => simp [pureVal] at hv
  | _ => simp [RExpr.done] at hd

theorem PE.done_ptr {X : Ctx} {m : Mem} {e : Ast.Expr} {k : RExpr} (h : PE X m e k) (hd : k.done.isSome)
    (hv : (ptrVal X m e).isSome) : ∃ q fp, ptrVal X m e = some q ∧ Reads fp ∧ k = .val (.ptr q) fp := by
  cases h with
  | ptr hp hf => exact ⟨_, _, hp, hf, rfl⟩
  | val hv' => obtain ⟨p, hp⟩ := isSome_iff'.mp hv; exact (pureVal_ptrVal hv' hp).elim
  | loc => simp [ptrVal] at hv
  | dloc => simp [ptrVal] at hv
  | mloc => simp [ptrVal] at hv
  | sloc => simp [ptrVal] at hv
  | _ => simp [RExpr.done] at hd

/-- A partly evaluated lvalue that `locVal` designates, done, is
designated (a done string literal, which `locVal` does not designate, is
`PE.slit_done`'s). -/
theorem PE.done_loc {X : Ctx} {m : Mem} {e : Ast.Expr} {k : RExpr} (h : PE X m e k) (hd : k.done.isSome)
    (hl : (locVal X m e).isSome) : ∃ q fp, locVal X m e = some q ∧ Reads fp ∧ k = .loc q fp := by
  obtain ⟨q, hq⟩ := isSome_iff'.mp hl
  obtain ⟨hpv, hpp⟩ := locVal_vals hq
  cases h with
  | val hv => rw [hpv] at hv; cases hv
  | ptr hp => rw [hpp] at hp; cases hp
  | loc hb => exact ⟨_, _, by simp [locVal, hb], reads_nil, rfl⟩
  | dloc hp hf => exact ⟨_, _, by simpa [locVal] using hp, hf, rfl⟩
  | mloc hp hf => exact ⟨_, _, hp, hf, rfl⟩
  | sloc => simp [locVal] at hq
  | _ => simp [RExpr.done] at hd

theorem addPtr_of_le {m : Mem} {ps : PtrSub} {b : BlockId} {blk : Block} {off k : Nat} (hb : m.blocks b = some blk)
    (ha : blk.alive = true) (ho : blk.isObject = true) (hk : off + k ≤ blk.size) :
    addPtr m (.blk b off ps) k = some (.blk b (off + k) ps) := by
  simp only [addPtr, hb]
  split
  · congr 2
  · rename_i hn; exact absurd ⟨ha, ho, by omega, by omega, by omega⟩ hn

/-- **A redex of the slice in a partly evaluated expression has a step**,
also in a memory with the same cells (one with more addresses revealed). -/
theorem progress_slice {X : Ctx} {m₁ m : Mem} (hce : CellsLE m₁ m) {e : Ast.Expr} {r : RExpr} (h : PE X m e r)
    (hs : RedInSlice X.L.target (X.L.enums X.act.unit) r) : ∃ r' m', Red X r m₁ r' m' := by
  cases h with
  | src => simp [RedInSlice] at hs
  | val => simp [RedInSlice] at hs
  | loc => simp [RedInSlice] at hs
  | sloc => simp [RedInSlice] at hs
  | @load r t l cst fe rp ty cat loc k hv hk =>
    obtain ⟨v, hv⟩ := isSome_iff.mp hv
    have hrv : readVal _ _ _ _ = some v := hv
    obtain ⟨hit, -, b', n, s, al, hb', ha, hc⟩ := readVal_some hrv
    obtain ⟨ik, htk, -, htv⟩ := intTy_ty hit
    obtain ⟨b, hb, rfl⟩ := hk.var_done (hs.1 _ (by simp))
    rw [hb] at hb'; cases hb'
    replace hc := cellVal_le (hce.1 _) hc
    exact ⟨_, _, .load htv ha (loadV_cell hc) (not_writeClash_reads reads_nil _)⟩
  | @pload r t l cst fe rp ty cat loc k hv hk =>
    obtain ⟨p, hp⟩ := isSome_iff'.mp hv
    obtain ⟨hpt, -, b', al, _, hb', hch, ha, hc⟩ := readPtr_some (ptrVal_pload_inv hp)
    obtain ⟨q, htq, htv⟩ := ptrTy_ty hpt
    obtain ⟨b, hb, rfl⟩ := hk.var_done (hs.1 _ (by simp))
    rw [hb] at hb'; cases hb'
    replace hc := ptrCellAt_le (hce.1 _) hc
    exact ⟨_, _, .load htv ha (loadV_ptrCellAt hch hc) (not_writeClash_reads reads_nil _)⟩
  | arith hv ha hb =>
    obtain ⟨v, hv'⟩ := isSome_iff.mp hv
    obtain ⟨hta, htb, s, w, x, y, hk, hx, hy, hxy⟩ := pureVal_arith_inv hv'
    obtain ⟨x', fa, hx', hfa, rfl⟩ := ha.done_val (hs.1 _ (by simp)) (by simp [hx])
    obtain ⟨y', fb, hy', hfb, rfl⟩ := hb.done_val (hs.1 _ (by simp)) (by simp [hy])
    rw [hx] at hx'; cases hx'; rw [hy] at hy'; cases hy'
    exact ⟨_, _, .arith hk (noConflict_reads (by simp [hfa, hfb])) hxy⟩
  | cmp hv ha hb =>
    obtain ⟨v, hv'⟩ := isSome_iff.mp hv
    obtain ⟨hk, hta, htb, x, y, hx, hy, hxy⟩ := pureVal_cmp_inv hv'
    obtain ⟨x', fa, hx', hfa, rfl⟩ := ha.done_val (hs.1 _ (by simp)) (by simp [hx])
    obtain ⟨y', fb, hy', hfb, rfl⟩ := hb.done_val (hs.1 _ (by simp)) (by simp [hy])
    exact ⟨_, _, .cmpInt hk (noConflict_reads (by simp [hfa, hfb]))⟩
  | @conv k e₁ cst fe rp ty cat loc ke hk₁ hv he =>
    obtain ⟨v, hv'⟩ := isSome_iff.mp hv
    obtain ⟨hte, k₂, x, htk, hx, hvx⟩ := pureVal_conv_inv hk₁ hv'
    obtain ⟨x', fx, hx', hfx, rfl⟩ := he.done_val (hs.1 _ (by simp)) (by simp [hx])
    obtain ⟨ie, hie, -, -⟩ := intTy_ty hte
    exact ⟨_, _, .conv (.int (by revert hk₁; cases k <;> simp [intConvKind]) (by rw [hie]; rfl) (by rw [htk]; rfl))⟩
  | ptr => simp [RedInSlice] at hs
  | dloc => simp [RedInSlice] at hs
  | @decay a cst fe rp ty cat loc k hv hk =>
    obtain ⟨p, hp⟩ := isSome_iff'.mp hv
    have hd : decayPtr X m a = some p := by simpa [ptrVal] using hp
    rcases decayPtr_some hd with ⟨r, t, l, b, blk, rfl, hrt, hb, hblk, hok, rfl⟩ |
      ⟨r, tv, lv, c, i, t, l, b, blk, rfl, hrt, hb, hmp, hblk, hok, rfl⟩ | ⟨s, t, l, b, blk, rfl, hrt, hb, hblk, hok, rfl⟩
    · obtain ⟨b', hb', rfl⟩ := hk.var_done (hs.1 _ (by simp))
      rw [hb] at hb'; cases hb'
      rw [decayExtent_var X.L X.act m m₁ hrt] at hok
      exact ⟨_, _, .arrayDecay (n := (decayExtent X.L X.act m₁ _).1) (al := (decayExtent X.L X.act m₁ _).2) rfl
        (resolve_decay (hce.1 b) hblk hok)⟩
    · have hd' := hs.1 k (by simp)
      rcases hk.member_cases with rfl | ⟨ka, rfl, -⟩ | ⟨q, fp, hq, -, rfl⟩
      · simp [RExpr.done] at hd'
      · simp [RExpr.done] at hd'
      · have hq' : q = .blk b 0 .whole := by simp [locVal, hb, hmp] at hq; exact hq.symm
        subst hq'
        rw [decayExtent_member X.L X.act m m₁ hrt] at hok
        exact ⟨_, _, .arrayDecay (n := (decayExtent X.L X.act m₁ _).1) (al := (decayExtent X.L X.act m₁ _).2) rfl
          (resolve_decay (hce.1 b) hblk hok)⟩
    · obtain ⟨b', hb', rfl⟩ := hk.slit_done (hs.1 _ (by simp))
      rw [hb] at hb'; cases hb'
      rw [decayExtent_slit X.L X.act m m₁ hrt] at hok
      exact ⟨_, _, .arrayDecay (n := (decayExtent X.L X.act m₁ _).1) (al := (decayExtent X.L X.act m₁ _).2) rfl
        (resolve_decay (hce.1 b) hblk hok)⟩
  | @ptrAdd a i sz sub ty cat loc ka ki hv ha hi =>
    obtain ⟨p, hp⟩ := isSome_iff'.mp hv
    obtain ⟨q, n, hq, hn, hadd⟩ := ptrVal_add_inv hp
    obtain ⟨q', fa, hq', hfa, rfl⟩ := ha.done_ptr (hs.1 _ (by simp)) (by simp [hq])
    obtain ⟨n', fi, hn', hfi, rfl⟩ := hi.done_val (hs.1 _ (by simp)) (by simp [hn])
    rw [hq] at hq'; cases hq'; rw [hn] at hn'; cases hn'
    obtain ⟨b, off, ps, blk, hlit, -⟩ := addPtr_some hadd
    have hlit₁ : litC m₁ q = .blk b off ps := litC_choiceLE hce.2 hlit
    have ha' : addPtr m (.blk b off ps) ((if sub then -n else n) * sz) = some p := by
      rw [← hlit, ← addPtr_litC]; exact hadd
    exact ⟨_, _, .ptrAdd (noConflict_reads (by simp [hfa, hfi]))
      (by rw [norm_of_litC hlit₁]; exact ptrAdd_of_addPtr (hce.1 b) ha')⟩
  | @deref p sb t l k hv hk =>
    obtain ⟨q', fp, -, -, rfl⟩ := hk.done_ptr (hs.1 _ (by simp)) hv
    exact ⟨_, _, .deref⟩
  | @dload p sb t l cst fe rp ty cat loc k hv hk =>
    obtain ⟨v, hv⟩ := isSome_iff.mp hv
    obtain ⟨hit, hvf, b, off, _, n, s, al, hp, ha, hc⟩ := pureVal_dload_inv hv
    obtain ⟨ik, htk, -, htv⟩ := intTy_ty hit
    have hdk := hs.1 k (by simp)
    rcases hk.deref_cases with rfl | ⟨kp, rfl, -⟩ | ⟨q, fp, hq, hf, rfl⟩
    · simp [RExpr.done] at hdk
    · simp [RExpr.done] at hdk
    · rw [hp] at hq; cases hq
      replace hc := cellValAt_le (hce.1 b) hc
      exact ⟨_, _, .load htv ha (loadV_cellAt hc) (not_writeClash_reads hf _)⟩
  | unary hv he =>
    obtain ⟨v, hv'⟩ := isSome_iff.mp hv
    obtain ⟨hta, s, w, x, hk, hx, hxv⟩ := pureVal_unary_inv hv'
    obtain ⟨x', fx, hx', hfx, rfl⟩ := he.done_val (hs.1 _ (by simp)) (by simp [hx])
    rw [hx] at hx'; cases hx'
    exact ⟨_, _, .unary hk hxv⟩
  | logNot hv he =>
    obtain ⟨v, hv'⟩ := isSome_iff.mp hv
    obtain ⟨hta, x, hx, -⟩ := pureVal_logNot_inv hv'
    obtain ⟨x', fx, hx', hfx, rfl⟩ := he.done_val (hs.1 _ (by simp)) (by simp [hx])
    exact ⟨_, _, .logNot rfl⟩
  | ptrDiff hv ha hb =>
    obtain ⟨v, hv'⟩ := isSome_iff.mp hv
    obtain ⟨k, p, q, htk, hp, hq, hd⟩ := pureVal_ptrDiff_inv hv'
    obtain ⟨bk, o₁, o₂, _, _, rfl, rfl, hlo, hsz, hdv, hir, rfl⟩ := ptrDiffVal_some hd
    obtain ⟨p', fa, hp', hfa, rfl⟩ := ha.done_ptr (hs.1 _ (by simp)) (by simp [hp])
    obtain ⟨q', fb, hq', hfb, rfl⟩ := hb.done_ptr (hs.1 _ (by simp)) (by simp [hq])
    rw [hp] at hp'; cases hp'
    rw [hq] at hq'; cases hq'
    have hlo₁ : m₁.isLiveObject bk :=
      liveObjB_iff.mp (by rw [liveObjB_liveLE hce.liveLE]; exact liveObjB_iff.mpr hlo)
    exact ⟨_, _, .ptrDiff (noConflict_reads (by simp [hfa, hfb])) (Mem.SameObj.blk hlo₁) hsz hdv htk hir⟩
  | mloc => simp [RedInSlice] at hs
  | @member a c i t l k hv hk =>
    obtain ⟨q, hq⟩ := isSome_iff'.mp hv
    obtain ⟨q₀, hq₀, hm⟩ := locVal_member_inv hq
    obtain ⟨b, off, _, mb, sz, blk, rfl, hmb, hsz, hle, hb, hal, hob, hfit, rfl⟩ := memberPtr_some hm
    obtain ⟨q', fp, hq', -, rfl⟩ := hk.done_loc (hs.1 _ (by simp)) (by simp [hq₀])
    rw [hq₀] at hq'; cases hq'
    exact ⟨_, _, .member hmb hsz (ptrAdd_of_addPtr (hce.1 b) (addPtr_of_le hb hal hob hfit)) hle
      (ptrAdd_of_addPtr (hce.1 b) (addPtr_of_le hb hal hob (by omega)))⟩
  | @mload a c i t l cst fe rp ty cat loc k hv hk =>
    obtain ⟨v, hv⟩ := isSome_iff.mp hv
    simp only [pureVal] at hv
    split at hv
    · rename_i hc
      simp only [Bool.and_eq_true] at hc
      split at hv
      · rename_i b off sb' n s al hp ha; cases sb'
        obtain ⟨ik, htk, -, htv⟩ := intTy_ty hc.1
        obtain ⟨q, fp, hq, hf, rfl⟩ := hk.done_loc (hs.1 _ (by simp)) (by simp [hp])
        rw [hp] at hq; cases hq
        replace hv := cellValAt_le (hce.1 b) hv
        exact ⟨_, _, .load htv ha (loadV_cellAt hv) (not_writeClash_reads hf _)⟩
      · cases hv
    · cases hv
  | @mpload a c i t l cst fe rp ty cat loc k hv hk =>
    obtain ⟨p, hp⟩ := isSome_iff'.mp hv
    simp only [ptrVal] at hp
    split at hp
    · rename_i hc
      simp only [Bool.and_eq_true] at hc
      split at hp
      all_goals first
        | cases hp
        | (rename_i b off sb' al hq ha; cases sb'
           obtain ⟨q', htq, htv⟩ := ptrTy_ty hc.1
           obtain ⟨q, fp, hq', hf, rfl⟩ := hk.done_loc (hs.1 _ (by simp)) (by simp [hq])
           rw [hq] at hq'; cases hq'
           replace hp := ptrCellAt_le (hce.1 b) hp
           exact ⟨_, _, .load htv ha (loadV_ptrCellAt (by simp) hp) (not_writeClash_reads hf _)⟩)
    · cases hp
  | @addrOf a ty cat loc k hv hk =>
    obtain ⟨p, hp⟩ := isSome_iff'.mp hv
    have hl : locVal X m a = some p := by simpa [ptrVal] using hp
    obtain ⟨q, fp, -, -, rfl⟩ := hk.done_loc (hs.1 _ (by simp)) (by simp [hl])
    exact ⟨_, _, .addrOf⟩
  | @pconv e cst fe rp ty cat loc k hv hk =>
    obtain ⟨p, hp⟩ := isSome_iff'.mp hv
    simp only [ptrVal] at hp
    split at hp
    · rename_i q hq
      obtain ⟨q', fp, hq', -, rfl⟩ := hk.done_ptr (hs.1 _ (by simp)) (by simp [hq])
      rw [hq] at hq'; cases hq'
      obtain ⟨rfl, -, pq, hpq, ha⟩ := castPtr_some hp
      refine ⟨_, _, .conv (.ptrToPtr hpq ?_)⟩
      rcases ha with ha | ⟨b, off, _, blk, rfl, hb, hal, h1, h2⟩ | ⟨b₁, b₂, i, sb, rfl, h1⟩
      · rcases ha with ha | ha
        · exact .inr (.inl ha)
        · exact .inl ha
      · refine .inr (.inr ?_)
        rcases hce.1 b with ⟨-, h₂⟩ | ⟨blk₁, blk', h₁, h₂, hle⟩
        · rw [hb] at h₂; cases h₂
        · rw [hb] at h₂; cases h₂
          exact BlkAligned.aligned (by simpa [Mem.norm] using h₁) (h2.le hle) h1
      · exact .inr (.inr fun pl _ => by rw [h1]; exact Nat.mod_one _)
    · cases hp
  | @pcast e cst fe _ ty cat loc k hv hk =>
    obtain ⟨p, hp⟩ := isSome_iff'.mp hv
    obtain ⟨hq, hc⟩ := ptrVal_cast_inv hp
    obtain ⟨q₀, hq₀, htc⟩ := castSameB_iff hc
    obtain ⟨q', fp, hq', -, rfl⟩ := hk.done_ptr (hs.1 _ (by simp)) (by simp [hq])
    rw [hq] at hq'; cases hq'
    exact ⟨_, _, .conv (.castPtr hq₀ htc)⟩
  | @pnull e cst fe _ ty cat loc k hv hk =>
    obtain ⟨p, hp⟩ := isSome_iff'.mp hv
    rcases (ptrVal_null_inv hp).2 with hq | ⟨-, h0, -⟩
    · obtain ⟨q', fp, hq', -, rfl⟩ := hk.done_ptr (hs.1 _ (by simp)) (by simp [hq])
      exact ⟨_, _, .conv .nullPtr⟩
    · obtain ⟨v, fp, hv', -, rfl⟩ := hk.done_val (hs.1 _ (by simp)) (by simp [h0])
      rw [h0] at hv'; cases hv'
      exact ⟨_, _, .conv .nullInt⟩

theorem cellsLE_refl (m : Mem) : CellsLE m m := ⟨fun _ => .refl _ _, ChoiceLE.refl m⟩

/-- A source expression satisfying `Good` (with a value, or a variable,
`*p`, member or string literal, resolving in its unit, to designate)
has a step. -/
theorem src_red {X : Ctx} {m : Mem} {e : Ast.Expr} (hg : Good X m e) : ∃ r', Red X (.src e) m r' m := by
  rcases hg with hv | ⟨r, t, l, rfl, hb⟩ | hpv | ⟨p, sb, t, l, rfl, -⟩ | ⟨a, c, i, t, l, rfl, -⟩ |
    ⟨s, t, l, rfl, hb⟩
  · obtain ⟨v, hv⟩ := isSome_iff.mp hv
    rcases pureVal_cases hv with ⟨ty, cat, loc, rfl⟩ | ⟨r, t, l, cst, fe, _, ty, cat, loc, rfl, -⟩ |
      ⟨o, k, a, b, fe, ty, cat, loc, -, -, -, -, rfl, -⟩ | ⟨o, k, a, b, fe, ty, cat, loc, -, -, rfl, -⟩ |
      ⟨k, e₁, cst, fe, _, ty, cat, loc, -, -, rfl, -⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl, -⟩ |
      ⟨_, _, _, _, _, _, _, _, _, rfl, -⟩ | ⟨_, _, _, _, _, rfl, -⟩ |
      ⟨_, _, _, _, _, _, _, _, _, rfl, -⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl, -⟩ |
      ⟨_, _, _, _, _, _, rfl, -⟩
    · exact ⟨_, .intConst⟩
    rotate_right
    · exact ⟨_, .sizeofType⟩
    all_goals exact ⟨_, .unfold rfl⟩
  · obtain ⟨b, hb⟩ := isSome_iff'.mp hb
    cases r with
    | «local» x => exact ⟨_, .localVar hb⟩
    | global s n =>
      cases n with
      | none => exact ⟨_, .globalVar hb⟩
      | some _ => simp [refBlock] at hb
  · obtain ⟨q, hq⟩ := isSome_iff'.mp hpv
    rcases ptrVal_cases hq with ⟨_, _, _, _, _, _, _, rfl, -⟩ | ⟨_, _, _, _, _, _, _, _, _, rfl, -⟩ |
      ⟨_, _, _, _, _, _, _, _, _, rfl, -⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl, -⟩ |
      ⟨_, _, _, _, _, _, _, _, rfl, -⟩ | ⟨_, _, _, _, rfl, -⟩ | ⟨_, _, _, _, _, _, _, rfl, -⟩ |
      ⟨_, _, _, _, _, _, _, rfl, -⟩ <;> exact ⟨_, .unfold rfl⟩
  · exact ⟨_, .unfold rfl⟩
  · exact ⟨_, .unfold rfl⟩
  · obtain ⟨b, hb⟩ := isSome_iff'.mp hb
    exact ⟨_, .stringLit hb⟩

/-- A partly evaluated node is one of the slice's. -/
theorem PE.slice {X : Ctx} {m : Mem} {e : Ast.Expr} {n : ExprNode} {ty : QualType} {kids : List RExpr}
    (h : PE X m e (.op n ty kids)) : NodeInSlice X.L.target (X.L.enums X.act.unit) n ty := by
  cases h with
  | load hv hk =>
    obtain ⟨v, hv⟩ := isSome_iff.mp hv
    obtain ⟨hit, -, -, n, s, al, -, ha, -⟩ := readVal_some (show readVal _ _ _ _ = some v from hv)
    obtain ⟨_, _, _, htv⟩ := intTy_ty hit
    exact ⟨by simpa [Ast.Expr.ty] using htv, by simp [Ast.Expr.ty, ha]⟩
  | pload hv hk =>
    obtain ⟨p, hp⟩ := isSome_iff'.mp hv
    obtain ⟨hpt, -, -, al, _, -, -, ha, -⟩ := readPtr_some (ptrVal_pload_inv hp)
    obtain ⟨_, _, htv⟩ := ptrTy_ty hpt
    exact ⟨by simpa [Ast.Expr.ty] using htv, by simp [Ast.Expr.ty, ha]⟩
  | arith hv ha hb =>
    obtain ⟨v, hv⟩ := isSome_iff.mp hv
    obtain ⟨-, -, s, w, -, -, hk, -⟩ := pureVal_arith_inv hv
    exact .inl (by simp [hk])
  | cmp hv ha hb =>
    obtain ⟨v, hv⟩ := isSome_iff.mp hv
    exact .inl (pureVal_cmp_inv hv).1
  | @conv k e₁ cst fe rp ty cat loc ke hk₁ hv he =>
    obtain ⟨v, hv⟩ := isSome_iff.mp hv
    obtain ⟨hte, k₂, x, htk, hx, hvx⟩ := pureVal_conv_inv hk₁ hv
    obtain ⟨ie, hie, -, -⟩ := intTy_ty hte
    revert hk₁; cases k <;> simp [intConvKind, NodeInSlice, ConvInSlice, hie, htk, intKindIn]
  | decay => simp [NodeInSlice]
  | ptrAdd => simp [NodeInSlice]
  | deref => simp [NodeInSlice]
  | dload hv hk =>
    obtain ⟨v, hv⟩ := isSome_iff.mp hv
    obtain ⟨hit, hvf, b, off, _, n, s, al, hp, ha, hc⟩ := pureVal_dload_inv hv
    obtain ⟨_, _, _, htv⟩ := intTy_ty hit
    exact ⟨by simpa [Ast.Expr.ty] using htv, by simp [Ast.Expr.ty, ha]⟩
  | unary hv =>
    obtain ⟨v, hv⟩ := isSome_iff.mp hv
    obtain ⟨-, s, w, -, hk, -⟩ := pureVal_unary_inv hv
    exact .inl (by simp [hk])
  | logNot => simp [NodeInSlice]
  | ptrDiff => simp [NodeInSlice]
  | member hv =>
    obtain ⟨q, hq⟩ := isSome_iff'.mp hv
    obtain ⟨q₀, hq₀, -⟩ := locVal_member_inv hq
    rcases locVal_cases hq₀ with ⟨_, _, _, _, rfl, -⟩ | ⟨_, _, _, _, rfl, -⟩ | ⟨_, _, _, _, _, rfl⟩ <;>
      simp [NodeInSlice, Ast.Expr.cat]
  | mload hv =>
    obtain ⟨v, hv⟩ := isSome_iff.mp hv
    simp only [pureVal] at hv
    split at hv
    · rename_i hc
      simp only [Bool.and_eq_true] at hc
      split at hv
      · rename_i b off sb' n s al hp ha; cases sb'
        obtain ⟨_, _, _, htv⟩ := intTy_ty hc.1
        exact ⟨by simpa [Ast.Expr.ty] using htv, by simp [Ast.Expr.ty, ha]⟩
      · cases hv
    · cases hv
  | mpload hv =>
    obtain ⟨p, hp⟩ := isSome_iff'.mp hv
    simp only [ptrVal] at hp
    split at hp
    · rename_i hc
      simp only [Bool.and_eq_true] at hc
      split at hp
      · rename_i b off sb' al hq ha; cases sb'
        obtain ⟨_, _, htv⟩ := ptrTy_ty hc.1
        exact ⟨by simpa [Ast.Expr.ty] using htv, by simp [Ast.Expr.ty, ha]⟩
      · rename_i b off sb' al hq ha; cases sb'
        obtain ⟨_, _, htv⟩ := ptrTy_ty hc.1
        exact ⟨by simpa [Ast.Expr.ty] using htv, by simp [Ast.Expr.ty, ha]⟩
      · cases hp
    · cases hp
  | addrOf => simp [NodeInSlice]
  | pconv hv =>
    obtain ⟨p, hp⟩ := isSome_iff'.mp hv
    simp only [ptrVal] at hp
    split at hp
    · obtain ⟨-, hs, q, hq, -⟩ := castPtr_some hp
      simp [NodeInSlice, ConvInSlice, hs, hq]
    · cases hp
  | @pcast e _ _ _ _ _ _ _ hv _ =>
    obtain ⟨p, hp⟩ := isSome_iff'.mp hv
    obtain ⟨-, hc⟩ := ptrVal_cast_inv hp
    obtain ⟨q₀, hq₀, htc⟩ := castSameB_iff hc
    show ConvInSlice X.L.target (X.L.enums X.act.unit) .cast e.ty.ty ty.ty
    exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨rfl, .inl ⟨q₀, hq₀, htc⟩⟩)))))))
  | @pnull e _ _ _ ty _ _ _ hv _ =>
    obtain ⟨p, hp⟩ := isSome_iff'.mp hv
    obtain ⟨⟨q, hq⟩, -⟩ := ptrVal_null_inv hp
    show ConvInSlice X.L.target (X.L.enums X.act.unit) .nullToPointer e.ty.ty ty.ty
    exact .inl ⟨q, hq⟩

theorem PE.not_builtin {X : Ctx} {m : Mem} {e : Ast.Expr} {r : RExpr} (h : PE X m e r) : r.isBuiltin = false := by
  cases h <;> rfl

/-- **A partly evaluated expression that is not done has a redex with a
step**, one that leaves the memory as it is. -/
theorem exists_red {X : Ctx} {m : Mem} {e : Ast.Expr} {r : RExpr} (h : PE X m e r) (hd : r.done = none) :
    ∃ r₀ x r', Plug r r₀ x r' ∧ (∃ e₀, PE X m e₀ r₀) ∧ Red X r₀ m x m := by
  induction h with
  | src hg => obtain ⟨r', hr⟩ := src_red hg; exact ⟨_, _, _, .here, ⟨_, .src hg⟩, hr⟩
  | val => simp [RExpr.done] at hd
  | loc => simp [RExpr.done] at hd
  | sloc => simp [RExpr.done] at hd
  | @load r t l cst fe rp ty cat loc k hv hk ih =>
    cases hdk : k.done with
    | none =>
      obtain ⟨r₀, x, r', hp, he₀, hr⟩ := ih hdk
      exact ⟨r₀, x, _, .kid (i := 0) rfl hp, he₀, hr⟩
    | some fp =>
      have hpe := PE.load hv hk
      obtain ⟨r', m', hr⟩ := progress_slice (cellsLE_refl m) hpe
        ⟨fun k' hk' => by simp at hk'; subst hk'; simp [hdk], hpe.slice⟩
      obtain ⟨rfl, -⟩ := red_PE hpe hr
      exact ⟨_, _, _, .here, ⟨_, hpe⟩, hr⟩
  | @pload r t l cst fe rp ty cat loc k hv hk ih =>
    cases hdk : k.done with
    | none =>
      obtain ⟨r₀, x, r', hp, he₀, hr⟩ := ih hdk
      exact ⟨r₀, x, _, .kid (i := 0) rfl hp, he₀, hr⟩
    | some fp =>
      have hpe := PE.pload hv hk
      obtain ⟨r', m', hr⟩ := progress_slice (cellsLE_refl m) hpe
        ⟨fun k' hk' => by simp at hk'; subst hk'; simp [hdk], hpe.slice⟩
      obtain ⟨rfl, -⟩ := red_PE hpe hr
      exact ⟨_, _, _, .here, ⟨_, hpe⟩, hr⟩
  | @conv k e₁ cst fe rp ty cat loc ke hk₁ hv hk ih =>
    cases hdk : ke.done with
    | none =>
      obtain ⟨r₀, x, r', hp, he₀, hr⟩ := ih hdk
      exact ⟨r₀, x, _, .kid (i := 0) rfl hp, he₀, hr⟩
    | some fp =>
      have hpe := PE.conv hk₁ hv hk
      obtain ⟨r', m', hr⟩ := progress_slice (cellsLE_refl m) hpe
        ⟨fun k' hk' => by simp at hk'; subst hk'; simp [hdk], hpe.slice⟩
      obtain ⟨rfl, -⟩ := red_PE hpe hr
      exact ⟨_, _, _, .here, ⟨_, hpe⟩, hr⟩
  | @arith o k a b fe ty cat loc ka kb hv ha hb iha ihb =>
    cases hda : ka.done with
    | none =>
      obtain ⟨r₀, x, r', hp, he₀, hr⟩ := iha hda
      exact ⟨r₀, x, _, .kid (i := 0) rfl hp, he₀, hr⟩
    | some fa =>
      cases hdb : kb.done with
      | none =>
        obtain ⟨r₀, x, r', hp, he₀, hr⟩ := ihb hdb
        exact ⟨r₀, x, _, .kid (i := 1) rfl hp, he₀, hr⟩
      | some fb =>
        have hpe := PE.arith hv ha hb
        obtain ⟨r', m', hr⟩ := progress_slice (cellsLE_refl m) hpe
          ⟨fun k' hk' => by simp at hk'; rcases hk' with rfl | rfl <;> simp [hda, hdb], hpe.slice⟩
        obtain ⟨rfl, -⟩ := red_PE hpe hr
        exact ⟨_, _, _, .here, ⟨_, hpe⟩, hr⟩
  | @cmp o k a b fe ty cat loc ka kb hv ha hb iha ihb =>
    cases hda : ka.done with
    | none =>
      obtain ⟨r₀, x, r', hp, he₀, hr⟩ := iha hda
      exact ⟨r₀, x, _, .kid (i := 0) rfl hp, he₀, hr⟩
    | some fa =>
      cases hdb : kb.done with
      | none =>
        obtain ⟨r₀, x, r', hp, he₀, hr⟩ := ihb hdb
        exact ⟨r₀, x, _, .kid (i := 1) rfl hp, he₀, hr⟩
      | some fb =>
        have hpe := PE.cmp hv ha hb
        obtain ⟨r', m', hr⟩ := progress_slice (cellsLE_refl m) hpe
          ⟨fun k' hk' => by simp at hk'; rcases hk' with rfl | rfl <;> simp [hda, hdb], hpe.slice⟩
        obtain ⟨rfl, -⟩ := red_PE hpe hr
        exact ⟨_, _, _, .here, ⟨_, hpe⟩, hr⟩
  | @decay a cst fe rp ty cat loc k hv hk ih =>
    cases hdk : k.done with
    | none =>
      obtain ⟨r₀, x, r', hp, he₀, hr⟩ := ih hdk
      exact ⟨r₀, x, _, .kid (i := 0) rfl hp, he₀, hr⟩
    | some fp =>
      have hpe := PE.decay hv hk
      obtain ⟨r', m', hr⟩ := progress_slice (cellsLE_refl m) hpe
        ⟨fun k' hk' => by simp at hk'; subst hk'; simp [hdk], hpe.slice⟩
      obtain ⟨rfl, -⟩ := red_PE hpe hr
      exact ⟨_, _, _, .here, ⟨_, hpe⟩, hr⟩
  | @deref p sb t l k hv hk ih =>
    cases hdk : k.done with
    | none =>
      obtain ⟨r₀, x, r', hp, he₀, hr⟩ := ih hdk
      exact ⟨r₀, x, _, .kid (i := 0) rfl hp, he₀, hr⟩
    | some fp =>
      have hpe := PE.deref (sb := sb) (t := t) (l := l) hv hk
      obtain ⟨r', m', hr⟩ := progress_slice (cellsLE_refl m) hpe
        ⟨fun k' hk' => by simp at hk'; subst hk'; simp [hdk], hpe.slice⟩
      obtain ⟨rfl, -⟩ := red_PE hpe hr
      exact ⟨_, _, _, .here, ⟨_, hpe⟩, hr⟩
  | @dload p sb t l cst fe rp ty cat loc k hv hk ih =>
    cases hdk : k.done with
    | none =>
      obtain ⟨r₀, x, r', hp, he₀, hr⟩ := ih hdk
      exact ⟨r₀, x, _, .kid (i := 0) rfl hp, he₀, hr⟩
    | some fp =>
      have hpe := PE.dload hv hk
      obtain ⟨r', m', hr⟩ := progress_slice (cellsLE_refl m) hpe
        ⟨fun k' hk' => by simp at hk'; subst hk'; simp [hdk], hpe.slice⟩
      obtain ⟨rfl, -⟩ := red_PE hpe hr
      exact ⟨_, _, _, .here, ⟨_, hpe⟩, hr⟩
  | @ptrAdd a i sz sub ty cat loc ka kb hv ha hb iha ihb =>
    cases hda : ka.done with
    | none =>
      obtain ⟨r₀, x, r', hp, he₀, hr⟩ := iha hda
      exact ⟨r₀, x, _, .kid (i := 0) rfl hp, he₀, hr⟩
    | some fa =>
      cases hdb : kb.done with
      | none =>
        obtain ⟨r₀, x, r', hp, he₀, hr⟩ := ihb hdb
        exact ⟨r₀, x, _, .kid (i := 1) rfl hp, he₀, hr⟩
      | some fb =>
        have hpe := PE.ptrAdd hv ha hb
        obtain ⟨r', m', hr⟩ := progress_slice (cellsLE_refl m) hpe
          ⟨fun k' hk' => by simp at hk'; rcases hk' with rfl | rfl <;> simp [hda, hdb], hpe.slice⟩
        obtain ⟨rfl, -⟩ := red_PE hpe hr
        exact ⟨_, _, _, .here, ⟨_, hpe⟩, hr⟩
  | ptr => simp [RExpr.done] at hd
  | dloc => simp [RExpr.done] at hd
  | @unary op k a ty cat loc ka hv hk ih =>
    cases hdk : ka.done with
    | none =>
      obtain ⟨r₀, x, r', hp, he₀, hr⟩ := ih hdk
      exact ⟨r₀, x, _, .kid (i := 0) rfl hp, he₀, hr⟩
    | some fp =>
      have hpe := PE.unary hv hk
      obtain ⟨r', m', hr⟩ := progress_slice (cellsLE_refl m) hpe
        ⟨fun k' hk' => by simp at hk'; subst hk'; simp [hdk], hpe.slice⟩
      obtain ⟨rfl, -⟩ := red_PE hpe hr
      exact ⟨_, _, _, .here, ⟨_, hpe⟩, hr⟩
  | @logNot a ty cat loc ka hv hk ih =>
    cases hdk : ka.done with
    | none =>
      obtain ⟨r₀, x, r', hp, he₀, hr⟩ := ih hdk
      exact ⟨r₀, x, _, .kid (i := 0) rfl hp, he₀, hr⟩
    | some fp =>
      have hpe := PE.logNot hv hk
      obtain ⟨r', m', hr⟩ := progress_slice (cellsLE_refl m) hpe
        ⟨fun k' hk' => by simp at hk'; subst hk'; simp [hdk], hpe.slice⟩
      obtain ⟨rfl, -⟩ := red_PE hpe hr
      exact ⟨_, _, _, .here, ⟨_, hpe⟩, hr⟩
  | @ptrDiff a b sz ty cat loc ka kb hv ha hb iha ihb =>
    cases hda : ka.done with
    | none =>
      obtain ⟨r₀, x, r', hp, he₀, hr⟩ := iha hda
      exact ⟨r₀, x, _, .kid (i := 0) rfl hp, he₀, hr⟩
    | some fa =>
      cases hdb : kb.done with
      | none =>
        obtain ⟨r₀, x, r', hp, he₀, hr⟩ := ihb hdb
        exact ⟨r₀, x, _, .kid (i := 1) rfl hp, he₀, hr⟩
      | some fb =>
        have hpe := PE.ptrDiff hv ha hb
        obtain ⟨r', m', hr⟩ := progress_slice (cellsLE_refl m) hpe
          ⟨fun k' hk' => by simp at hk'; rcases hk' with rfl | rfl <;> simp [hda, hdb], hpe.slice⟩
        obtain ⟨rfl, -⟩ := red_PE hpe hr
        exact ⟨_, _, _, .here, ⟨_, hpe⟩, hr⟩
  | mloc => simp [RExpr.done] at hd
  | member hv hk ih =>
    rename_i ka
    cases hdk : ka.done with
    | none =>
      obtain ⟨r₀, x, r', hp, he₀, hr⟩ := ih hdk
      exact ⟨r₀, x, _, .kid (i := 0) rfl hp, he₀, hr⟩
    | some fp =>
      have hpe := PE.member hv hk
      obtain ⟨r', m', hr⟩ := progress_slice (cellsLE_refl m) hpe
        ⟨fun k' hk' => by simp at hk'; subst hk'; simp [hdk], hpe.slice⟩
      obtain ⟨rfl, -⟩ := red_PE hpe hr
      exact ⟨_, _, _, .here, ⟨_, hpe⟩, hr⟩
  | mload hv hk ih =>
    rename_i ka
    cases hdk : ka.done with
    | none =>
      obtain ⟨r₀, x, r', hp, he₀, hr⟩ := ih hdk
      exact ⟨r₀, x, _, .kid (i := 0) rfl hp, he₀, hr⟩
    | some fp =>
      have hpe := PE.mload hv hk
      obtain ⟨r', m', hr⟩ := progress_slice (cellsLE_refl m) hpe
        ⟨fun k' hk' => by simp at hk'; subst hk'; simp [hdk], hpe.slice⟩
      obtain ⟨rfl, -⟩ := red_PE hpe hr
      exact ⟨_, _, _, .here, ⟨_, hpe⟩, hr⟩
  | mpload hv hk ih =>
    rename_i ka
    cases hdk : ka.done with
    | none =>
      obtain ⟨r₀, x, r', hp, he₀, hr⟩ := ih hdk
      exact ⟨r₀, x, _, .kid (i := 0) rfl hp, he₀, hr⟩
    | some fp =>
      have hpe := PE.mpload hv hk
      obtain ⟨r', m', hr⟩ := progress_slice (cellsLE_refl m) hpe
        ⟨fun k' hk' => by simp at hk'; subst hk'; simp [hdk], hpe.slice⟩
      obtain ⟨rfl, -⟩ := red_PE hpe hr
      exact ⟨_, _, _, .here, ⟨_, hpe⟩, hr⟩
  | addrOf hv hk ih =>
    rename_i ka
    cases hdk : ka.done with
    | none =>
      obtain ⟨r₀, x, r', hp, he₀, hr⟩ := ih hdk
      exact ⟨r₀, x, _, .kid (i := 0) rfl hp, he₀, hr⟩
    | some fp =>
      have hpe := PE.addrOf hv hk
      obtain ⟨r', m', hr⟩ := progress_slice (cellsLE_refl m) hpe
        ⟨fun k' hk' => by simp at hk'; subst hk'; simp [hdk], hpe.slice⟩
      obtain ⟨rfl, -⟩ := red_PE hpe hr
      exact ⟨_, _, _, .here, ⟨_, hpe⟩, hr⟩
  | pconv hv hk ih =>
    rename_i ka
    cases hdk : ka.done with
    | none =>
      obtain ⟨r₀, x, r', hp, he₀, hr⟩ := ih hdk
      exact ⟨r₀, x, _, .kid (i := 0) rfl hp, he₀, hr⟩
    | some fp =>
      have hpe := PE.pconv hv hk
      obtain ⟨r', m', hr⟩ := progress_slice (cellsLE_refl m) hpe
        ⟨fun k' hk' => by simp at hk'; subst hk'; simp [hdk], hpe.slice⟩
      obtain ⟨rfl, -⟩ := red_PE hpe hr
      exact ⟨_, _, _, .here, ⟨_, hpe⟩, hr⟩
  | pcast hv hk ih =>
    rename_i ka
    cases hdk : ka.done with
    | none =>
      obtain ⟨r₀, x, r', hp, he₀, hr⟩ := ih hdk
      exact ⟨r₀, x, _, .kid (i := 0) rfl hp, he₀, hr⟩
    | some fp =>
      have hpe := PE.pcast hv hk
      obtain ⟨r', m', hr⟩ := progress_slice (cellsLE_refl m) hpe
        ⟨fun k' hk' => by simp at hk'; subst hk'; simp [hdk], hpe.slice⟩
      obtain ⟨rfl, -⟩ := red_PE hpe hr
      exact ⟨_, _, _, .here, ⟨_, hpe⟩, hr⟩
  | pnull hv hk ih =>
    rename_i ka
    cases hdk : ka.done with
    | none =>
      obtain ⟨r₀, x, r', hp, he₀, hr⟩ := ih hdk
      exact ⟨r₀, x, _, .kid (i := 0) rfl hp, he₀, hr⟩
    | some fp =>
      have hpe := PE.pnull hv hk
      obtain ⟨r', m', hr⟩ := progress_slice (cellsLE_refl m) hpe
        ⟨fun k' hk' => by simp at hk'; subst hk'; simp [hdk], hpe.slice⟩
      obtain ⟨rfl, -⟩ := red_PE hpe hr
      exact ⟨_, _, _, .here, ⟨_, hpe⟩, hr⟩

/-! ### No conflicts: a partly evaluated expression has only read -/

theorem PE.reads {X : Ctx} {m : Mem} {e : Ast.Expr} {r : RExpr} (h : PE X m e r) : Reads r.touched := by
  induction h with
  | src => exact reads_nil
  | val _ hf => exact hf
  | loc => exact reads_nil
  | load _ _ ih => simpa [RExpr.touched, touchedList] using ih
  | pload _ _ ih => simpa [RExpr.touched, touchedList] using ih
  | conv _ _ _ ih => simpa [RExpr.touched, touchedList] using ih
  | arith _ _ _ iha ihb => simpa [RExpr.touched, touchedList] using reads_append iha ihb
  | cmp _ _ _ iha ihb => simpa [RExpr.touched, touchedList] using reads_append iha ihb
  | ptr _ hf => exact hf
  | dloc _ hf => exact hf
  | decay _ _ ih => simpa [RExpr.touched, touchedList] using ih
  | deref _ _ ih => simpa [RExpr.touched, touchedList] using ih
  | dload _ _ ih => simpa [RExpr.touched, touchedList] using ih
  | ptrAdd _ _ _ iha ihb => simpa [RExpr.touched, touchedList] using reads_append iha ihb
  | unary _ _ ih => simpa [RExpr.touched, touchedList] using ih
  | logNot _ _ ih => simpa [RExpr.touched, touchedList] using ih
  | ptrDiff _ _ _ iha ihb => simpa [RExpr.touched, touchedList] using reads_append iha ihb
  | mloc _ hf => exact hf
  | sloc => exact reads_nil
  | member _ _ ih => simpa [RExpr.touched, touchedList] using ih
  | mload _ _ ih => simpa [RExpr.touched, touchedList] using ih
  | mpload _ _ ih => simpa [RExpr.touched, touchedList] using ih
  | addrOf _ _ ih => simpa [RExpr.touched, touchedList] using ih
  | pconv _ _ ih => simpa [RExpr.touched, touchedList] using ih
  | pcast _ _ ih => simpa [RExpr.touched, touchedList] using ih
  | pnull _ _ ih => simpa [RExpr.touched, touchedList] using ih

theorem PE.kids_reads {X : Ctx} {m : Mem} {e : Ast.Expr} {n : ExprNode} {ty : QualType} {kids : List RExpr}
    (h : PE X m e (.op n ty kids)) : ∀ k ∈ kids, Reads k.touched := by
  cases h with
  | load _ hk => intro k h; simp at h; subst h; exact hk.reads
  | pload _ hk => intro k h; simp at h; subst h; exact hk.reads
  | conv _ _ hk => intro k h; simp at h; subst h; exact hk.reads
  | arith _ ha hb =>
    intro k h; simp at h; rcases h with rfl | rfl
    · exact ha.reads
    · exact hb.reads
  | cmp _ ha hb =>
    intro k h; simp at h; rcases h with rfl | rfl
    · exact ha.reads
    · exact hb.reads
  | decay _ hk => intro k h; simp at h; subst h; exact hk.reads
  | deref _ hk => intro k h; simp at h; subst h; exact hk.reads
  | dload _ hk => intro k h; simp at h; subst h; exact hk.reads
  | ptrAdd _ ha hb =>
    intro k h; simp at h; rcases h with rfl | rfl
    · exact ha.reads
    · exact hb.reads
  | unary _ hk => intro k h; simp at h; subst h; exact hk.reads
  | logNot _ hk => intro k h; simp at h; subst h; exact hk.reads
  | ptrDiff _ ha hb =>
    intro k h; simp at h; rcases h with rfl | rfl
    · exact ha.reads
    · exact hb.reads
  | member _ hk => intro k h; simp at h; subst h; exact hk.reads
  | mload _ hk => intro k h; simp at h; subst h; exact hk.reads
  | mpload _ hk => intro k h; simp at h; subst h; exact hk.reads
  | addrOf _ hk => intro k h; simp at h; subst h; exact hk.reads
  | pconv _ hk => intro k h; simp at h; subst h; exact hk.reads
  | pcast _ hk => intro k h; simp at h; subst h; exact hk.reads
  | pnull _ hk => intro k h; simp at h; subst h; exact hk.reads

theorem PE.not_exprConflict {X : Ctx} {m : Mem} {e : Ast.Expr} {r : RExpr} (h : PE X m e r) : ¬ ExprConflict r := by
  rintro ⟨n, ty, kids, r', e', hp, hc⟩
  obtain ⟨e₀, he₀, -⟩ := plug_PE hp h
  obtain ⟨i, j, ki, kj, -, hi, hj, hcf⟩ := hc.of_unseq
  exact conflict_reads (he₀.kids_reads _ (List.mem_of_getElem? hi)) (he₀.kids_reads _ (List.mem_of_getElem? hj)) hcf

/-! ### No undefined behaviour -/

theorem choice_revealMore {m m₁ : Mem} (h : Mem.RevealMore m m₁) :
    m₁.ambChoice = m.ambChoice ∧ m₁.ambRep = m.ambRep := by
  induction h with
  | refl => exact ⟨rfl, rfl⟩
  | step hr _ ih => cases hr <;> exact ih
  | dead hr _ ih => cases hr <;> exact ih

theorem cellsLE_revealMore {m m₁ : Mem} (h : Mem.RevealMore m m₁) : CellsLE m₁ m :=
  ⟨fun b => shapeLE_revealMore h b, (ChoiceT.of_eq (choice_revealMore h).1 (choice_revealMore h).2).le⟩

/-- An access touches no volatile object when its lvalue names none
declared `volatile` and its block has no volatile bit. -/
theorem not_volTouch {X : Ctx} {e : Option Ast.Expr} {blk : Block} {off n : Nat} {mask : Nat → BitVec 8}
    (he : ∀ t v p loc, e.bind (namedObj X) = some (t, v, p, loc) → v = false) (hb : blockVolFree blk = true) :
    ¬ VolTouch X e blk off n mask := by
  have hn := fun off n => blockVolFree_not_volBits hb off n mask
  unfold VolTouch
  split
  · rename_i t v p loc hnm
    have hv := he t v p loc hnm
    split
    · split
      · simp only [hv, Bool.false_eq_true, false_and, false_or, not_exists, not_and]
        exact fun _ _ => hn _ _
      · exact hn _ _
    · exact hn _ _
  · exact hn _ _

theorem namedObj_var {X : Ctx} {r : VarRef} {t : QualType} {c : ValueCat} {l : SrcPos} (hd : declVol X r = false) :
    ∀ t' v p loc, namedObj X (.mk (.var r) t c l) = some (t', v, p, loc) → v = false := by
  intro t' v p loc h
  cases r with
  | «local» x =>
    simp only [declVol, Option.any_eq_false_iff_get] at hd
    simp only [namedObj, Option.map_eq_some_iff] at h
    obtain ⟨lv, hlv, he⟩ := h
    cases he
    simpa [hlv] using hd
  | global s n =>
    cases n with
    | some _ => simp [namedObj] at h
    | none =>
    simp only [declVol] at hd
    unfold namedObj at h
    split at h
    · rename_i P hP
      simp only [hP] at hd
      obtain ⟨g, hg, he⟩ := Option.map_eq_some_iff.mp h
      cases he
      simpa [hg] using hd
    · cases h

/-- The facts of a partly evaluated conversion: integer types on both
sides, an operand with a value. -/
theorem conv_facts {X : Ctx} {m : Mem} {k : ConvKind} {e₁ : Ast.Expr} {cst fe : Bool} {rp} {ty : QualType} {cat : ValueCat}
    {loc : SrcPos} (hk : intConvKind k = true) (hv : (pureVal X m (.mk (.conv k e₁ cst fe rp) ty cat loc)).isSome) :
    (∃ ie, e₁.ty.ty = .int ie) ∧ (∃ k₂, ty.ty = .int k₂) ∧ (pureVal X m e₁).isSome := by
  obtain ⟨v, hv⟩ := isSome_iff.mp hv
  obtain ⟨hte, k₂, x, htk, hx, -⟩ := pureVal_conv_inv hk hv
  obtain ⟨ie, hie, -, -⟩ := intTy_ty hte
  exact ⟨⟨ie, hie⟩, ⟨k₂, htk⟩, by simp [hx]⟩

/-- A partly evaluated operand with a value is no designator. -/
theorem PE.not_loc {X : Ctx} {m : Mem} {e : Ast.Expr} {p : Ptr} {fp : Footprint} (h : PE X m e (.loc p fp))
    (hv : (pureVal X m e).isSome) : False := by
  cases h <;> simp [pureVal] at hv

/-- The facts of an integer read of a member with a value. -/
theorem mload_facts {X : Ctx} {m : Mem} {a : Ast.Expr} {c : CompositeId} {i : Nat} {t : QualType} {l : SrcPos}
    {cst fe : Bool} {rp} {ty : QualType} {cat : ValueCat} {loc : SrcPos}
    (hv : (pureVal X m (.mk (.conv .lvalue (.mk (.member a c i) t .lvalue l) cst fe rp) ty cat loc)).isSome) :
    intTy t = true ∧ volFree X (.mk (.member a c i) t .lvalue l) = true ∧ ∃ b off ps n s al v,
      locVal X m (.mk (.member a c i) t .lvalue l) = some (.blk b off ps) ∧ accessOf X.L.target (X.L.enums X.act.unit) t = some (.int n s, al) ∧
      cellValAt m b off n s al = some v := by
  obtain ⟨v, hv⟩ := isSome_iff.mp hv
  simp only [pureVal] at hv
  split at hv
  · rename_i hc
    simp only [Bool.and_eq_true] at hc
    split at hv
    · rename_i b off sb' n s al hp ha
      exact ⟨hc.1, hc.2, b, off, sb', n, s, al, v, hp, ha, hv⟩
    · cases hv
  · cases hv

/-- The facts of a pointer read of a member with a value. -/
theorem mpload_facts {X : Ctx} {m : Mem} {a : Ast.Expr} {c : CompositeId} {i : Nat} {t : QualType} {l : SrcPos}
    {cst fe : Bool} {rp} {ty : QualType} {cat : ValueCat} {loc : SrcPos}
    (hv : (ptrVal X m (.mk (.conv .lvalue (.mk (.member a c i) t .lvalue l) cst fe rp) ty cat loc)).isSome) :
    ptrTy t = true ∧ volFree X (.mk (.member a c i) t .lvalue l) = true ∧ ∃ b off ps al ch q,
      locVal X m (.mk (.member a c i) t .lvalue l) = some (.blk b off ps) ∧ (ch = .ptr ∨ ch = .fnPtr) ∧
      accessOf X.L.target (X.L.enums X.act.unit) t = some (ch, al) ∧ ptrCellAt m b off al = some q := by
  obtain ⟨p, hp⟩ := isSome_iff'.mp hv
  simp only [ptrVal] at hp
  split at hp
  · rename_i hc
    simp only [Bool.and_eq_true] at hc
    split at hp
    · rename_i b off sb' al hq ha
      exact ⟨hc.1, hc.2, b, off, sb', al, _, p, hq, .inl rfl, ha, hp⟩
    · rename_i b off sb' al hq ha
      exact ⟨hc.1, hc.2, b, off, sb', al, _, p, hq, .inr rfl, ha, hp⟩
    · cases hp
  · cases hp

/-- The access a partly evaluated redex makes: an integer or pointer
variable's cell, an integer read through `*p`, or an integer or pointer
read of a member. -/
theorem PE.accessed_eq {X : Ctx} {m : Mem} {e : Ast.Expr} {r : RExpr} (h : PE X m e r) {p : Ptr} {t : QualType}
    {e' : Option Ast.Expr} (ha : accessed r = some (p, t, e')) :
    (∃ rr ll b v, e' = some (.mk (.var rr) t .lvalue ll) ∧ p = .blk b 0 .whole ∧ refBlock X rr = some b ∧
      readVal X m rr t = some v) ∨
    (∃ q sb ll b off ps n s al v, e' = some (.mk (.deref q sb) t .lvalue ll) ∧ p = .blk b off ps ∧
      volFree X (.mk (.deref q sb) t .lvalue ll) = true ∧ intTy t = true ∧
      accessOf X.L.target (X.L.enums X.act.unit) t = some (.int n s, al) ∧ cellValAt m b off n s al = some v) ∨
    (∃ rr ll b al ch q, e' = some (.mk (.var rr) t .lvalue ll) ∧ p = .blk b 0 .whole ∧ refBlock X rr = some b ∧
      declVol X rr = false ∧ ptrTy t = true ∧ (ch = .ptr ∨ ch = .fnPtr) ∧
      accessOf X.L.target (X.L.enums X.act.unit) t = some (ch, al) ∧ ptrCellAt m b 0 al = some q) ∨
    (∃ a c i ll b off ps n s al v, e' = some (.mk (.member a c i) t .lvalue ll) ∧ p = .blk b off ps ∧
      volFree X (.mk (.member a c i) t .lvalue ll) = true ∧ intTy t = true ∧
      accessOf X.L.target (X.L.enums X.act.unit) t = some (.int n s, al) ∧ cellValAt m b off n s al = some v) ∨
    (∃ a c i ll b off ps al ch q, e' = some (.mk (.member a c i) t .lvalue ll) ∧ p = .blk b off ps ∧
      volFree X (.mk (.member a c i) t .lvalue ll) = true ∧ ptrTy t = true ∧ (ch = .ptr ∨ ch = .fnPtr) ∧
      accessOf X.L.target (X.L.enums X.act.unit) t = some (ch, al) ∧ ptrCellAt m b off al = some q) := by
  cases h with
  | mload hv hk =>
    obtain ⟨hit, hvf, b, off, _, n, s, al, v, hp, hac, hc⟩ := mload_facts hv
    rcases hk.member_cases with rfl | ⟨ka, rfl, -⟩ | ⟨q, fp, hq, hf, rfl⟩
    · simp [accessed] at ha
    · simp [accessed] at ha
    · rw [hp] at hq; cases hq
      simp only [accessed, Option.some.injEq, Prod.mk.injEq] at ha
      obtain ⟨rfl, rfl, rfl⟩ := ha
      exact .inr (.inr (.inr (.inl ⟨_, _, _, _, b, off, _, n, s, al, v, rfl, rfl, hvf, hit, hac, hc⟩)))
  | mpload hv hk =>
    obtain ⟨hpt, hvf, b, off, _, al, _, q', hp, hch, hac, hc⟩ := mpload_facts hv
    rcases hk.member_cases with rfl | ⟨ka, rfl, -⟩ | ⟨q, fp, hq, hf, rfl⟩
    · simp [accessed] at ha
    · simp [accessed] at ha
    · rw [hp] at hq; cases hq
      simp only [accessed, Option.some.injEq, Prod.mk.injEq] at ha
      obtain ⟨rfl, rfl, rfl⟩ := ha
      exact .inr (.inr (.inr (.inr ⟨_, _, _, _, b, off, _, al, _, q', rfl, rfl, hvf, hpt, hch, hac, hc⟩)))
  | pload hpv hk =>
    obtain ⟨q, hq⟩ := isSome_iff'.mp hpv
    obtain ⟨hpt, hdv, b', al, _, hb', hch, hac, hc⟩ := readPtr_some (ptrVal_pload_inv hq)
    rcases hk.var_cases with rfl | ⟨b, hb, rfl⟩
    · simp [accessed] at ha
    · simp only [accessed, Option.some.injEq, Prod.mk.injEq] at ha
      obtain ⟨rfl, rfl, rfl⟩ := ha
      rw [hb] at hb'; cases hb'
      exact .inr (.inr (.inl ⟨_, _, _, al, _, q, rfl, rfl, hb, hdv, hpt, hch, hac, hc⟩))
  | load hpv hk =>
    obtain ⟨v, hpv⟩ := isSome_iff.mp hpv
    rcases hk.var_cases with rfl | ⟨b, hb, rfl⟩
    · simp [accessed] at ha
    · simp only [accessed, Option.some.injEq, Prod.mk.injEq] at ha
      obtain ⟨rfl, rfl, rfl⟩ := ha
      exact .inl ⟨_, _, b, v, rfl, rfl, hb, hpv⟩
  | dload hv hk =>
    obtain ⟨v, hv⟩ := isSome_iff.mp hv
    obtain ⟨hit, hvf, b, off, _, n, s, al, hp, hac, hc⟩ := pureVal_dload_inv hv
    rcases hk.deref_cases with rfl | ⟨kp, rfl, -⟩ | ⟨q, fp, hq, hf, rfl⟩
    · simp [accessed] at ha
    · simp [accessed] at ha
    · rw [hp] at hq; cases hq
      simp only [accessed, Option.some.injEq, Prod.mk.injEq] at ha
      obtain ⟨rfl, rfl, rfl⟩ := ha
      exact .inr (.inl ⟨_, _, _, b, off, _, n, s, al, v, rfl, rfl, hvf, hit, hac, hc⟩)
  | @conv k _ _ _ _ _ _ _ _ hk₁ => revert ha hk₁; cases k <;> simp [accessed, intConvKind]
  | _ => simp [accessed] at ha

/-- A designation with no object declared `volatile`. -/
theorem namedObj_volFree {X : Ctx} {e : Ast.Expr} (h : volFree X e = true) :
    ∀ t v p loc, namedObj X e = some (t, v, p, loc) → v = false := by
  intro t v p loc hn
  simp [volFree, hn] at h
  exact h

/-- **A partly evaluated redex is not undefined** (`RedUB`). -/
theorem PE.not_redUB {X : Ctx} {m : Mem} {e : Ast.Expr} {r : RExpr} (h : PE X m e r) : ¬ RedUB X r m := by
  intro hu
  cases hu with
  | placed hrm hs hn => exact hn (progress_slice (cellsLE_revealMore hrm) h hs)
  | picked hrm hrc hpk hs hn =>
    obtain ⟨t, p, c, al, hrt, ha, hpc, hsz, hres⟩ := hrc
    cases h with
    | pload hv hk =>
      obtain ⟨q, hq⟩ := isSome_iff'.mp hv
      obtain ⟨-, -, b', al', _, hb', hch, hac, hc⟩ := readPtr_some (ptrVal_pload_inv hq)
      rcases hk.var_cases with rfl | ⟨b'', hb'', rfl⟩
      · simp [readTarget] at hrt
      rw [hb'] at hb''; cases hb''
      simp only [readTarget, Option.some.injEq, Prod.mk.injEq] at hrt
      obtain ⟨rfl, rfl⟩ := hrt
      simp only [Ast.Expr.ty, hac, Option.some.injEq, Prod.mk.injEq] at ha
      obtain ⟨rfl, -⟩ := ha
      rw [(show ∀ c : Chunk, (c = .ptr ∨ c = .fnPtr) → c.size = 8 from by rintro _ (rfl | rfl) <;> rfl) _ hch] at hsz
      obtain ⟨hbe, rfl⟩ := resolve_blk_inv (by simpa [Mem.norm] using hres)
      subst hbe
      replace hc := ptrCellAt_le (shapeLE_revealMore hrm _) hc
      obtain ⟨blk, hblk, -, hw⟩ := ptrCellAt_some hc
      cases hpk with
      | mk hb₀ _ _ hex =>
        obtain ⟨i, hi, hu⟩ := hex
        rw [hblk] at hb₀; cases hb₀
        exact wholePtr_getBytes_ne_undef hw (i := i) (by omega) hu
    | load hv hk =>
      obtain ⟨v, hv⟩ := isSome_iff.mp hv
      obtain ⟨-, -, b', n, s', al', hb', hac, hc⟩ := readVal_some (show readVal _ _ _ _ = some v from hv)
      rcases hk.var_cases with rfl | ⟨b'', hb'', rfl⟩
      · simp [readTarget] at hrt
      rw [hb'] at hb''; cases hb''
      simp only [readTarget, Option.some.injEq, Prod.mk.injEq] at hrt
      obtain ⟨rfl, rfl⟩ := hrt
      simp only [Ast.Expr.ty, hac, Option.some.injEq, Prod.mk.injEq] at ha
      obtain ⟨rfl, -⟩ := ha
      simp only [Chunk.size] at hsz
      obtain ⟨hbe, rfl⟩ := resolve_blk_inv (by simpa [Mem.norm] using hres)
      subst hbe
      replace hc := cellVal_le (shapeLE_revealMore hrm _) hc
      obtain ⟨blk, ints, hblk, hok, -, -⟩ := cellVal_some hc
      cases hpk with
      | mk hb₀ _ _ hex =>
        obtain ⟨i, hi, hu⟩ := hex
        rw [hblk] at hb₀; cases hb₀
        obtain ⟨x', hx'⟩ := cellVal_byte hc hblk (i := i) (by omega)
        rw [Nat.zero_add, hx'] at hu; cases hu
    | dload hv hk =>
      obtain ⟨v, hv⟩ := isSome_iff.mp hv
      obtain ⟨hit, hvf, b', off', _, n, s', al', hp, hac, hc⟩ := pureVal_dload_inv hv
      rcases hk.deref_cases with rfl | ⟨kp, rfl, -⟩ | ⟨q, fp, hq, hf, rfl⟩
      · simp [readTarget] at hrt
      · simp [readTarget] at hrt
      rw [hp] at hq; cases hq
      simp only [readTarget, Option.some.injEq, Prod.mk.injEq] at hrt
      obtain ⟨rfl, rfl⟩ := hrt
      simp only [Ast.Expr.ty, hac, Option.some.injEq, Prod.mk.injEq] at ha
      obtain ⟨rfl, -⟩ := ha
      simp only [Chunk.size] at hsz
      obtain ⟨rfl, rfl⟩ := resolve_at_inv (by simpa [Mem.norm] using hres)
      replace hc := cellValAt_le (shapeLE_revealMore hrm _) hc
      obtain ⟨blk, ints, hblk, hok, -, -⟩ := cellValAt_some hc
      cases hpk with
      | mk hb₀ _ _ hex =>
        obtain ⟨i, hi, hu⟩ := hex
        rw [hblk] at hb₀; cases hb₀
        obtain ⟨x', hx'⟩ := cellValAt_byte hc hblk (i := i) (by omega)
        rw [hx'] at hu; cases hu
    | mload hv hk =>
      obtain ⟨hit, hvf, b', off', _, n, s', al', v, hp, hac, hc⟩ := mload_facts hv
      rcases hk.member_cases with rfl | ⟨kp, rfl, -⟩ | ⟨q, fp, hq, hf, rfl⟩
      · simp [readTarget] at hrt
      · simp [readTarget] at hrt
      rw [hp] at hq; cases hq
      simp only [readTarget, Option.some.injEq, Prod.mk.injEq] at hrt
      obtain ⟨rfl, rfl⟩ := hrt
      simp only [Ast.Expr.ty, hac, Option.some.injEq, Prod.mk.injEq] at ha
      obtain ⟨rfl, -⟩ := ha
      simp only [Chunk.size] at hsz
      obtain ⟨rfl, rfl⟩ := resolve_at_inv (by simpa [Mem.norm] using hres)
      replace hc := cellValAt_le (shapeLE_revealMore hrm _) hc
      obtain ⟨blk, ints, hblk, hok, -, -⟩ := cellValAt_some hc
      cases hpk with
      | mk hb₀ _ _ hex =>
        obtain ⟨i, hi, hu⟩ := hex
        rw [hblk] at hb₀; cases hb₀
        obtain ⟨x', hx'⟩ := cellValAt_byte hc hblk (i := i) (by omega)
        rw [hx'] at hu; cases hu
    | mpload hv hk =>
      obtain ⟨-, -, b', off', ps', al', _, q', hp, hch, hac, hc⟩ := mpload_facts hv
      rcases hk.member_cases with rfl | ⟨kp, rfl, -⟩ | ⟨q, fp, hq, hf, rfl⟩
      · simp [readTarget] at hrt
      · simp [readTarget] at hrt
      rw [hp] at hq; cases hq
      simp only [readTarget, Option.some.injEq, Prod.mk.injEq] at hrt
      obtain ⟨rfl, rfl⟩ := hrt
      simp only [Ast.Expr.ty, hac, Option.some.injEq, Prod.mk.injEq] at ha
      obtain ⟨rfl, -⟩ := ha
      rw [(show ∀ c : Chunk, (c = .ptr ∨ c = .fnPtr) → c.size = 8 from by rintro _ (rfl | rfl) <;> rfl) _ hch] at hsz
      obtain ⟨rfl, rfl⟩ := resolve_at_inv (by simpa [Mem.norm] using hres)
      replace hc := ptrCellAt_le (shapeLE_revealMore hrm _) hc
      obtain ⟨blk, hblk, -, hw⟩ := ptrCellAt_some hc
      cases hpk with
      | mk hb₀ _ _ hex =>
        obtain ⟨i, hi, hu⟩ := hex
        rw [hblk] at hb₀; cases hb₀
        exact wholePtr_getBytes_ne_undef hw (i := i) (by omega) hu
    | @conv k _ _ _ _ _ _ _ _ hk₁ => revert hrt hk₁; cases k <;> simp [readTarget, intConvKind]
    | _ => simp [readTarget] at hrt
  | volObj hacc htv hen hva hres hb hvt hs =>
    rcases h.accessed_eq hacc with ⟨rr, ll, b', v, rfl, rfl, hb', hrv⟩ |
      ⟨q, sb, ll, b', off', _, n, s, al, v, rfl, rfl, hvf, -, -, hc⟩ | ⟨rr, ll, b', al, _, q, rfl, rfl, hb', hdv, -, -, -, hc⟩ |
      ⟨_, _, _, ll, b', off', _, n, s, al, v, rfl, rfl, hvf, -, -, hc⟩ | ⟨_, _, _, ll, b', off', _, al, _, q, rfl, rfl, hvf, -, -, -, hc⟩
    · obtain ⟨-, hdv, b'', n, s, al, hb'', -, hc⟩ := readVal_some hrv
      rw [hb'] at hb''; cases hb''
      obtain ⟨hbe, rfl⟩ := resolve_blk_inv (by simpa [Mem.norm] using hres)
      subst hbe
      exact not_volTouch (by simpa using namedObj_var hdv) (cellVal_nonvol hc hb) hvt
    · obtain ⟨rfl, rfl⟩ := resolve_at_inv (by simpa [Mem.norm] using hres)
      exact not_volTouch (by simpa using namedObj_volFree hvf) (cellValAt_nonvol hc hb) hvt
    · obtain ⟨hbe, rfl⟩ := resolve_blk_inv (by simpa [Mem.norm] using hres)
      subst hbe
      exact not_volTouch (by simpa using namedObj_var hdv) (ptrCellAt_nonvol hc hb) hvt
    · obtain ⟨rfl, rfl⟩ := resolve_at_inv (by simpa [Mem.norm] using hres)
      exact not_volTouch (by simpa using namedObj_volFree hvf) (cellValAt_nonvol hc hb) hvt
    · obtain ⟨rfl, rfl⟩ := resolve_at_inv (by simpa [Mem.norm] using hres)
      exact not_volTouch (by simpa using namedObj_volFree hvf) (ptrCellAt_nonvol hc hb) hvt
  | volCplxLoad hv =>
    cases h with
    | pload hpv =>
      obtain ⟨q, hq⟩ := isSome_iff'.mp hpv
      obtain ⟨hpt, -⟩ := readPtr_some (ptrVal_pload_inv hq)
      obtain ⟨_, _, htv⟩ := ptrTy_ty hpt
      simp [Ast.Expr.ty, htv] at hv
    | load hpv =>
      obtain ⟨v, hpv⟩ := isSome_iff.mp hpv
      obtain ⟨hit, -⟩ := readVal_some (show readVal _ _ _ _ = some v from hpv)
      obtain ⟨_, _, _, htv⟩ := intTy_ty hit
      simp [Ast.Expr.ty, htv] at hv
    | conv hk₁ => simp [intConvKind] at hk₁
    | dload hpv =>
      obtain ⟨hit, -⟩ := dload_facts hpv
      obtain ⟨_, _, _, htv⟩ := intTy_ty hit
      simp [Ast.Expr.ty, htv] at hv
    | mload hpv =>
      obtain ⟨hit, -⟩ := mload_facts hpv
      obtain ⟨_, _, _, htv⟩ := intTy_ty hit
      simp [Ast.Expr.ty, htv] at hv
    | mpload hpv =>
      obtain ⟨hpt, -⟩ := mpload_facts hpv
      obtain ⟨_, _, htv⟩ := ptrTy_ty hpt
      simp [Ast.Expr.ty, htv] at hv
  | nullptrAccess hn =>
    cases h with
    | pload hpv hk =>
      obtain ⟨q, hq⟩ := isSome_iff'.mp hpv
      obtain ⟨hpt, -⟩ := readPtr_some (ptrVal_pload_inv hq)
      obtain ⟨_, htq, _⟩ := ptrTy_ty hpt
      rcases hk.var_cases with rfl | ⟨_, _, rfl⟩ <;> simp [NullptrRedex, Ast.Expr.ty, htq] at hn
    | load hpv hk =>
      obtain ⟨v, hpv⟩ := isSome_iff.mp hpv
      obtain ⟨hit, -⟩ := readVal_some (show readVal _ _ _ _ = some v from hpv)
      obtain ⟨_, htk, _⟩ := intTy_ty hit
      rcases hk.var_cases with rfl | ⟨_, _, rfl⟩ <;> simp [NullptrRedex, Ast.Expr.ty, htk] at hn
    | @conv k e₁ cst fe rp ty cat loc ke hk₁ hv =>
      obtain ⟨⟨ie, hie⟩, -, -⟩ := conv_facts hk₁ hv
      revert hn hk₁; cases k <;> simp [NullptrRedex, intConvKind]
    | dload hpv hk =>
      obtain ⟨hit, -⟩ := dload_facts hpv
      obtain ⟨_, htk, _⟩ := intTy_ty hit
      rcases hk.deref_cases with rfl | ⟨_, rfl, -⟩ | ⟨_, _, _, _, rfl⟩ <;> simp [NullptrRedex, Ast.Expr.ty, htk] at hn
    | mload hpv hk =>
      obtain ⟨hit, -⟩ := mload_facts hpv
      obtain ⟨_, htk, _⟩ := intTy_ty hit
      rcases hk.member_cases with rfl | ⟨_, rfl, -⟩ | ⟨_, _, _, _, rfl⟩ <;> simp [NullptrRedex, Ast.Expr.ty, htk] at hn
    | mpload hpv hk =>
      obtain ⟨hpt, -⟩ := mpload_facts hpv
      obtain ⟨_, htq, _⟩ := ptrTy_ty hpt
      rcases hk.member_cases with rfl | ⟨_, rfl, -⟩ | ⟨_, _, _, _, rfl⟩ <;> simp [NullptrRedex, Ast.Expr.ty, htq] at hn
    | _ => simp [NullptrRedex] at hn
  | bitField _ hb _ =>
    cases h with
    | load _ hk => cases hb; cases hk
    | pload _ hk => cases hb; cases hk
    | conv _ _ hk => cases hb; cases hk
    | dload _ hk => cases hb; cases hk
    | mload _ hk => cases hb; cases hk
    | mpload _ hk => cases hb; cases hk
    | _ => cases hb
  | earlyRead hl => cases h <;> simp [compoundLhs] at hl
  | earlyVolObj hl => cases h <;> simp [compoundLhs] at hl
  | volBitField hba =>
    cases h with
    | load _ hk => rcases hk.var_cases with rfl | ⟨_, _, rfl⟩ <;> simp [bfAccessed] at hba
    | pload _ hk => rcases hk.var_cases with rfl | ⟨_, _, rfl⟩ <;> simp [bfAccessed] at hba
    | dload _ hk => rcases hk.deref_cases with rfl | ⟨_, rfl, -⟩ | ⟨_, _, _, _, rfl⟩ <;> simp [bfAccessed] at hba
    | mload _ hk => rcases hk.member_cases with rfl | ⟨_, rfl, -⟩ | ⟨_, _, _, _, rfl⟩ <;> simp [bfAccessed] at hba
    | mpload _ hk => rcases hk.member_cases with rfl | ⟨_, rfl, -⟩ | ⟨_, _, _, _, rfl⟩ <;> simp [bfAccessed] at hba
    | @conv k _ _ _ _ _ _ _ _ hk₁ => revert hba hk₁; cases k <;> simp [bfAccessed, intConvKind]
    | _ => simp [bfAccessed] at hba
  | volVa hva =>
    cases h with
    | load _ hk => rcases hk.var_cases with rfl | ⟨_, _, rfl⟩ <;> simp [vaAccessed] at hva
    | pload _ hk => rcases hk.var_cases with rfl | ⟨_, _, rfl⟩ <;> simp [vaAccessed] at hva
    | @conv k _ _ _ _ _ _ _ _ hk₁ => revert hva hk₁; cases k <;> simp [vaAccessed, intConvKind]
    | _ => simp [vaAccessed] at hva
  | volAgg hacc _ _ htc =>
    rcases h.accessed_eq hacc with ⟨rr, ll, b', v, rfl, rfl, hb', hrv⟩ | ⟨_, _, _, _, _, _, _, _, _, _, rfl, rfl, -, hit, -⟩ |
      ⟨_, _, _, _, _, _, rfl, rfl, -, -, hpt, -⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, rfl, rfl, -, hit, -⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, rfl, rfl, -, hpt, -⟩
    · obtain ⟨hit, -⟩ := readVal_some hrv
      obtain ⟨_, htk, _⟩ := intTy_ty hit
      rw [htk] at htc; cases htc
    · obtain ⟨_, htk, _⟩ := intTy_ty hit; rw [htk] at htc; cases htc
    · obtain ⟨_, htq, _⟩ := ptrTy_ty hpt; rw [htq] at htc; cases htc
    · obtain ⟨_, htk, _⟩ := intTy_ty hit; rw [htk] at htc; cases htc
    · obtain ⟨_, htq, _⟩ := ptrTy_ty hpt; rw [htq] at htc; cases htc
  | ptrToIntRange =>
    cases h with
    | conv hk₁ => simp [intConvKind] at hk₁
  | _ => cases h <;> done

end VerifiedCC.Logic
