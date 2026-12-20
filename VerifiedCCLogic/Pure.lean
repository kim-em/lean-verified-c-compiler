/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.C.Step
import VerifiedCCLogic.Cells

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
  read-only ones included (`cellValAt`), or the difference `p - q` of
  two pure pointer expressions (`ptrDiffVal`); `none` if `e` is of no
  such form or an operation in it is undefined (`intArith`).
* `ptrVal X m e`: the pointer a pure pointer expression `e` evaluates
  to: the read of a pointer variable (a whole pointer's bytes,
  `ptrCellAt`, `readPtr`), the decay of a named array of fixed length (`decayPtr`), and
  pointer arithmetic within its block, one past the end included
  (`addPtr`). `pureVal` and `ptrVal` are mutually recursive (an index is
  an integer expression).
* `PE X m e r`: an invariant of the runtime expressions `r` that the
  evaluation of `e` reaches, in any order: each subexpression not yet
  started (`.src`), evaluated (`.val` of its value, an integer or a
  pointer, with some footprint of reads only; `PE` keeps only that
  property of the footprint, not which reads it has), a variable or a
  `*p` designated (`.loc` of its cell), or a node with its operands so.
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
    match refBlock X r, accessOf X.L.target t with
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
alignment of `t`). -/
def readPtr (X : Ctx) (m : Mem) (r : VarRef) (t : QualType) : Option Ptr :=
  if ptrTy t && !declVol X r then
    match refBlock X r, accessOf X.L.target t with
    | some b, some (.ptr, al) => ptrCellAt m b 0 al
    | _, _ => none
  else none

theorem readVal_eq {X : Ctx} {m : Mem} {r : VarRef} {t : QualType} {b : BlockId} {n : Nat} {s : Bool} {al : Nat}
    (ht : intTy t = true) (hd : declVol X r = false) (hb : refBlock X r = some b)
    (ha : accessOf X.L.target t = some (.int n s, al)) : readVal X m r t = cellVal m b n s al := by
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
a live object of at least `n` bytes whose alignment `al` divides. -/
def DecayOK (blk : Block) (n al : Nat) : Prop :=
  blk.alive = true ∧ blk.isObject = true ∧ n ≤ blk.size ∧ al ∣ blk.align

instance (blk : Block) (n al : Nat) : Decidable (DecayOK blk n al) := by unfold DecayOK; infer_instance

/-- **The pointer an array variable decays to** (`Red.arrayDecay`): the
start of the variable's block, if the decay's check (`decayExtent`)
accepts it. Only an array of a size known at compile time
(`runtimeArray`): the extent of a variable length array is read from
memory. -/
def decayPtr (X : Ctx) (m : Mem) : Ast.Expr → Option Ptr
  | .mk (.var r) t .lvalue l =>
    if runtimeArray t.ty then none else
    match refBlock X r, decayExtent X.L X.act m (.mk (.var r) t .lvalue l) with
    | some b, (n, al) => match m.blocks b with
      | some blk => if DecayOK blk n al then some (.blk b 0) else none
      | none => none
    | none, _ => none
  | _ => none

/-- **Pointer arithmetic within an object** (`Mem.PtrAdd`): the pointer
`k` bytes on from offset `off` of block `b`, within the object or one
past its end. -/
def addPtr (m : Mem) : Ptr → Int → Option Ptr
  | .blk b off, k => match m.blocks b with
    | some blk => if blk.alive = true ∧ blk.isObject = true ∧ off ≤ blk.size ∧ 0 ≤ (off : Int) + k ∧
        (off : Int) + k ≤ blk.size then some (.blk b ((off : Int) + k).toNat) else none
    | none => none
  | _, _ => none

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
  | .blk b₁ o₁, .blk b₂ o₂ =>
    if b₁ = b₂ ∧ liveObjB m b₁ = true ∧ 0 < sz ∧ ((o₁ : Int) - o₂) % (sz : Int) = 0 ∧
        InRange T k (((o₁ : Int) - o₂) / sz) then some (((o₁ : Int) - o₂) / sz) else none
  | _, _ => none

mutual
/-- **The value of a pure scalar expression** (module documentation). -/
def pureVal (X : Ctx) (m : Mem) : Ast.Expr → Option Int
  | .mk (.intConst v) _ _ _ => some v
  | .mk (.conv .lvalue (.mk (.var r) t .lvalue _) _ _) _ _ _ => readVal X m r t
  | .mk (.conv .lvalue (.mk (.deref p sb) t .lvalue l) _ _) _ _ _ =>
    if intTy t && volFree X (.mk (.deref p sb) t .lvalue l) then
      match ptrVal X m p, accessOf X.L.target t with
      | some (.blk b off), some (.int n s, al) => cellValAt m b off n s al
      | _, _ => none
    else none
  | .mk (.conv k e _ _) ty _ _ =>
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
  | _ => none

/-- **The value of a pure pointer expression** (module documentation).
Extension point: `&x` and pointer conversions would be further cases
here. -/
def ptrVal (X : Ctx) (m : Mem) : Ast.Expr → Option Ptr
  | .mk (.conv .lvalue (.mk (.var r) t .lvalue _) _ _) _ _ _ => readPtr X m r t
  | .mk (.conv .arrayDecay a _ _) _ _ _ => decayPtr X m a
  | .mk (.ptrAdd a i sz sub) _ _ _ =>
    match ptrVal X m a, pureVal X m i with
    | some p, some n => addPtr m p ((if sub then -n else n) * sz)
    | _, _ => none
  | _ => none
end

/-- The work left in a source expression. -/
def ew : Ast.Expr → Nat
  | .mk (.conv _ e _ _) _ _ _ => ew e + 2
  | .mk (.arith _ _ a b _) _ _ _ => ew a + ew b + 2
  | .mk (.cmp _ _ a b _) _ _ _ => ew a + ew b + 2
  | .mk (.ptrAdd a i _ _) _ _ _ => ew a + ew i + 2
  | .mk (.deref e _) _ _ _ => ew e + 2
  | .mk (.unary _ _ e) _ _ _ => ew e + 2
  | .mk (.logNot e) _ _ _ => ew e + 2
  | .mk (.ptrDiff a b _) _ _ _ => ew a + ew b + 2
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
read; a read is `readVal`/`cellVal`), or `*p` with `p` a pointer
(whose object is checked by the read, `pureVal`). -/
def Good (X : Ctx) (m : Mem) (e : Ast.Expr) : Prop :=
  (pureVal X m e).isSome ∨ (∃ r t l, e = .mk (.var r) t .lvalue l ∧ (refBlock X r).isSome) ∨
    (ptrVal X m e).isSome ∨ ∃ p sb t l, e = .mk (.deref p sb) t .lvalue l ∧ (ptrVal X m p).isSome

/-- **`r` is `e` partly evaluated** (module documentation). -/
inductive PE (X : Ctx) (m : Mem) : Ast.Expr → RExpr → Prop
  | src {e} : Good X m e → PE X m e (.src e)
  | val {e v fp} : pureVal X m e = some v → Reads fp → PE X m e (.val (.int v) fp)
  | loc {r t l b} : refBlock X r = some b → PE X m (.mk (.var r) t .lvalue l) (.loc (.blk b 0) [])
  | load {r t l cst fe ty cat loc k} : (pureVal X m (.mk (.conv .lvalue (.mk (.var r) t .lvalue l) cst fe) ty cat loc)).isSome →
      PE X m (.mk (.var r) t .lvalue l) k →
      PE X m (.mk (.conv .lvalue (.mk (.var r) t .lvalue l) cst fe) ty cat loc)
        (.op (.conv .lvalue (.mk (.var r) t .lvalue l) cst fe) ty [k])
  | arith {o k a b fe ty cat loc ka kb} : (pureVal X m (.mk (.arith o k a b fe) ty cat loc)).isSome →
      PE X m a ka → PE X m b kb → PE X m (.mk (.arith o k a b fe) ty cat loc) (.op (.arith o k a b fe) ty [ka, kb])
  | cmp {o k a b fe ty cat loc ka kb} : (pureVal X m (.mk (.cmp o k a b fe) ty cat loc)).isSome →
      PE X m a ka → PE X m b kb → PE X m (.mk (.cmp o k a b fe) ty cat loc) (.op (.cmp o k a b fe) ty [ka, kb])
  | conv {k e cst fe ty cat loc ke} : intConvKind k = true → (pureVal X m (.mk (.conv k e cst fe) ty cat loc)).isSome →
      PE X m e ke → PE X m (.mk (.conv k e cst fe) ty cat loc) (.op (.conv k e cst fe) ty [ke])
  /-- A pointer value. -/
  | ptr {e p fp} : ptrVal X m e = some p → Reads fp → PE X m e (.val (.ptr p) fp)
  /-- An array variable decaying. -/
  | decay {a cst fe ty cat loc k} : (ptrVal X m (.mk (.conv .arrayDecay a cst fe) ty cat loc)).isSome →
      PE X m a k → PE X m (.mk (.conv .arrayDecay a cst fe) ty cat loc) (.op (.conv .arrayDecay a cst fe) ty [k])
  /-- Pointer arithmetic. -/
  | ptrAdd {a i sz sub ty cat loc ka ki} : (ptrVal X m (.mk (.ptrAdd a i sz sub) ty cat loc)).isSome →
      PE X m a ka → PE X m i ki → PE X m (.mk (.ptrAdd a i sz sub) ty cat loc) (.op (.ptrAdd a i sz sub) ty [ka, ki])
  /-- `*p` designated. -/
  | dloc {p sb t l q fp} : ptrVal X m p = some q → Reads fp → PE X m (.mk (.deref p sb) t .lvalue l) (.loc q fp)
  /-- `*p`, its operand partly evaluated. -/
  | deref {p sb t l k} : (ptrVal X m p).isSome → PE X m p k →
      PE X m (.mk (.deref p sb) t .lvalue l) (.op (.deref p sb) t [k])
  /-- A read through a pointer. -/
  | dload {p sb t l cst fe ty cat loc k} :
      (pureVal X m (.mk (.conv .lvalue (.mk (.deref p sb) t .lvalue l) cst fe) ty cat loc)).isSome →
      PE X m (.mk (.deref p sb) t .lvalue l) k →
      PE X m (.mk (.conv .lvalue (.mk (.deref p sb) t .lvalue l) cst fe) ty cat loc)
        (.op (.conv .lvalue (.mk (.deref p sb) t .lvalue l) cst fe) ty [k])
  /-- A read of a pointer variable. -/
  | pload {r t l cst fe ty cat loc k} :
      (ptrVal X m (.mk (.conv .lvalue (.mk (.var r) t .lvalue l) cst fe) ty cat loc)).isSome →
      PE X m (.mk (.var r) t .lvalue l) k →
      PE X m (.mk (.conv .lvalue (.mk (.var r) t .lvalue l) cst fe) ty cat loc)
        (.op (.conv .lvalue (.mk (.var r) t .lvalue l) cst fe) ty [k])
  /-- Unary minus or complement. -/
  | unary {op k a ty cat loc ka} : (pureVal X m (.mk (.unary op k a) ty cat loc)).isSome → PE X m a ka →
      PE X m (.mk (.unary op k a) ty cat loc) (.op (.unary op k a) ty [ka])
  /-- Logical negation. -/
  | logNot {a ty cat loc ka} : (pureVal X m (.mk (.logNot a) ty cat loc)).isSome → PE X m a ka →
      PE X m (.mk (.logNot a) ty cat loc) (.op (.logNot a) ty [ka])
  /-- Pointer subtraction. -/
  | ptrDiff {a b sz ty cat loc ka kb} : (pureVal X m (.mk (.ptrDiff a b sz) ty cat loc)).isSome →
      PE X m a ka → PE X m b kb → PE X m (.mk (.ptrDiff a b sz) ty cat loc) (.op (.ptrDiff a b sz) ty [ka, kb])

/-! ### The shapes of pure expressions -/

theorem readVal_some {X : Ctx} {m : Mem} {r : VarRef} {t : QualType} {v : Int} (h : readVal X m r t = some v) :
    intTy t = true ∧ declVol X r = false ∧ ∃ b n s al, refBlock X r = some b ∧
      accessOf X.L.target t = some (.int n s, al) ∧ cellVal m b n s al = some v := by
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
    (∃ r t l cst fe ty cat loc, e = .mk (.conv .lvalue (.mk (.var r) t .lvalue l) cst fe) ty cat loc ∧
      readVal X m r t = some v) ∨
    (∃ o k a b fe ty cat loc s w x y, e = .mk (.arith o k a b fe) ty cat loc ∧ intTy a.ty = true ∧
      intTy b.ty = true ∧ arithIntOf k = some (s, w) ∧ pureVal X m a = some x ∧ pureVal X m b = some y ∧
      intArith o s w x y = some v) ∨
    (∃ o k a b fe ty cat loc x y, e = .mk (.cmp o k a b fe) ty cat loc ∧ cmpIsInt k = true ∧ intTy a.ty = true ∧
      intTy b.ty = true ∧ pureVal X m a = some x ∧ pureVal X m b = some y ∧
      v = if cmpNum o x y then 1 else 0) ∨
    (∃ k e₁ cst fe ty cat loc k₂ x, e = .mk (.conv k e₁ cst fe) ty cat loc ∧ intConvKind k = true ∧
      intTy e₁.ty = true ∧ ty.ty = .int k₂ ∧ pureVal X m e₁ = some x ∧ v = convInt X.L.target k₂ x) ∨
    (∃ p sb t l cst fe ty cat loc b off n s al,
      e = .mk (.conv .lvalue (.mk (.deref p sb) t .lvalue l) cst fe) ty cat loc ∧ intTy t = true ∧
      volFree X (.mk (.deref p sb) t .lvalue l) = true ∧ ptrVal X m p = some (.blk b off) ∧
      accessOf X.L.target t = some (.int n s, al) ∧ cellValAt m b off n s al = some v) ∨
    (∃ op k a ty cat loc s w x, e = .mk (.unary op k a) ty cat loc ∧ intTy a.ty = true ∧
      arithIntOf k = some (s, w) ∧ pureVal X m a = some x ∧ intUnary op s w x = some v) ∨
    (∃ a ty cat loc x, e = .mk (.logNot a) ty cat loc ∧ intTy a.ty = true ∧ pureVal X m a = some x ∧
      v = if x = 0 then 1 else 0) ∨
    (∃ a b sz ty cat loc k p q, e = .mk (.ptrDiff a b sz) ty cat loc ∧ ty.ty = .int k ∧ ptrVal X m a = some p ∧
      ptrVal X m b = some q ∧ ptrDiffVal X.L.target m k sz p q = some v) := by
  unfold pureVal at h
  split at h
  · cases h; exact .inl ⟨_, _, _, rfl⟩
  · exact .inr (.inl ⟨_, _, _, _, _, _, _, _, rfl, h⟩)
  · rename_i p sb t l cst fe ty cat loc
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true] at hc
      split at h
      · rename_i b off n s al hp ha
        exact .inr (.inr (.inr (.inr (.inr (.inl ⟨p, sb, t, l, cst, fe, ty, cat, loc, b, off, n, s, al, rfl, hc.1, hc.2,
          hp, ha, h⟩)))))
      · cases h
    · cases h
  · rename_i k e₁ cst fe ty cat loc _ _
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true] at hc
      split at h
      · rename_i k₂ hk₂
        obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp h
        exact .inr (.inr (.inr (.inr (.inl ⟨k, e₁, cst, fe, ty, cat, loc, k₂, x, rfl, hc.1, hc.2, hk₂, hx, rfl⟩))))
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
      exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨a, b, sz, ty, cat, loc, k, p, q, rfl, htk, hp, hq, h⟩)))))))
    · cases h
  · cases h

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
theorem pureVal_conv_inv {X : Ctx} {m : Mem} {k : ConvKind} {e₁ : Ast.Expr} {cst fe : Bool} {ty : QualType}
    {cat : ValueCat} {loc : SrcPos} {v : Int} (hk : intConvKind k = true)
    (h : pureVal X m (.mk (.conv k e₁ cst fe) ty cat loc) = some v) :
    intTy e₁.ty = true ∧ ∃ k₂ x, ty.ty = .int k₂ ∧ pureVal X m e₁ = some x ∧ v = convInt X.L.target k₂ x := by
  rcases pureVal_cases h with ⟨_, _, _, h'⟩ | ⟨_, _, _, _, _, _, _, _, h', -⟩ |
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, h', -⟩ | ⟨_, _, _, _, _, _, _, _, _, _, h', -⟩ |
    ⟨k', e', cst', fe', ty', cat', loc', k₂, x, h', -, hte, htk, hx, hvx⟩ |
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, h', -⟩ | ⟨_, _, _, _, _, _, _, _, _, h', -⟩ |
    ⟨_, _, _, _, _, h', -⟩ | ⟨_, _, _, _, _, _, _, _, _, h', -⟩ <;> cases h' <;> try (simp [intConvKind] at hk; done)
  exact ⟨hte, k₂, x, htk, hx, hvx⟩

/-- A read through a pointer with a value. -/
theorem pureVal_dload_inv {X : Ctx} {m : Mem} {p : Ast.Expr} {sb : Bool} {t : QualType} {l : SrcPos}
    {cst fe : Bool} {ty : QualType} {cat : ValueCat} {loc : SrcPos} {v : Int}
    (h : pureVal X m (.mk (.conv .lvalue (.mk (.deref p sb) t .lvalue l) cst fe) ty cat loc) = some v) :
    intTy t = true ∧ volFree X (.mk (.deref p sb) t .lvalue l) = true ∧ ∃ b off n s al,
      ptrVal X m p = some (.blk b off) ∧ accessOf X.L.target t = some (.int n s, al) ∧
      cellValAt m b off n s al = some v := by
  simp only [pureVal] at h
  split at h
  · rename_i hc
    simp only [Bool.and_eq_true] at hc
    split at h
    · rename_i b off n s al hp ha
      exact ⟨hc.1, hc.2, b, off, n, s, al, hp, ha, h⟩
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
    ∃ b o₁ o₂, p = .blk b o₁ ∧ q = .blk b o₂ ∧ m.isLiveObject b ∧ 0 < sz ∧ ((o₁ : Int) - o₂) % (sz : Int) = 0 ∧
      InRange T k v ∧ v = ((o₁ : Int) - o₂) / sz := by
  unfold ptrDiffVal at h
  split at h
  · rename_i b₁ o₁ b₂ o₂
    split at h
    · rename_i hc
      obtain ⟨rfl, hl, hsz, hd, hr⟩ := hc
      cases h
      exact ⟨b₁, o₁, o₂, rfl, rfl, liveObjB_iff.mp hl, hsz, hd, hr, rfl⟩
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
theorem dload_facts {X : Ctx} {m : Mem} {p : Ast.Expr} {sb : Bool} {t : QualType} {l : SrcPos} {cst fe : Bool}
    {ty : QualType} {cat : ValueCat} {loc : SrcPos}
    (hv : (pureVal X m (.mk (.conv .lvalue (.mk (.deref p sb) t .lvalue l) cst fe) ty cat loc)).isSome) :
    intTy t = true ∧ volFree X (.mk (.deref p sb) t .lvalue l) = true ∧ ∃ b off n s al v,
      ptrVal X m p = some (.blk b off) ∧ accessOf X.L.target t = some (.int n s, al) ∧
      cellValAt m b off n s al = some v := by
  obtain ⟨v, hv⟩ := isSome_iff.mp hv
  obtain ⟨hit, hvf, b, off, n, s, al, hp, ha, hc⟩ := pureVal_dload_inv hv
  exact ⟨hit, hvf, b, off, n, s, al, v, hp, ha, hc⟩

/-- The forms of a pure pointer expression with a value. -/
theorem ptrVal_cases {X : Ctx} {m : Mem} {e : Ast.Expr} {p : Ptr} (h : ptrVal X m e = some p) :
    (∃ a cst fe ty cat loc, e = .mk (.conv .arrayDecay a cst fe) ty cat loc ∧ decayPtr X m a = some p) ∨
    (∃ a i sz sub ty cat loc q n, e = .mk (.ptrAdd a i sz sub) ty cat loc ∧ ptrVal X m a = some q ∧
      pureVal X m i = some n ∧ addPtr m q ((if sub then -n else n) * sz) = some p) ∨
    (∃ r t l cst fe ty cat loc, e = .mk (.conv .lvalue (.mk (.var r) t .lvalue l) cst fe) ty cat loc ∧
      readPtr X m r t = some p) := by
  unfold ptrVal at h
  split at h
  · exact .inr (.inr ⟨_, _, _, _, _, _, _, _, rfl, h⟩)
  · exact .inl ⟨_, _, _, _, _, _, rfl, h⟩
  · rename_i a i sz sub ty cat loc
    split at h
    · rename_i q n hq hn
      exact .inr (.inl ⟨a, i, sz, sub, ty, cat, loc, q, n, rfl, hq, hn, h⟩)
    · cases h
  · cases h

theorem readPtr_some {X : Ctx} {m : Mem} {r : VarRef} {t : QualType} {p : Ptr} (h : readPtr X m r t = some p) :
    ptrTy t = true ∧ declVol X r = false ∧ ∃ b al, refBlock X r = some b ∧ accessOf X.L.target t = some (.ptr, al) ∧
      ptrCellAt m b 0 al = some p := by
  unfold readPtr at h
  split at h
  · rename_i hc
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
    split at h
    · rename_i b al hb ha
      exact ⟨hc.1, hc.2, b, al, hb, ha, h⟩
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
theorem ptrVal_pload_inv {X : Ctx} {m : Mem} {r : VarRef} {t : QualType} {l : SrcPos} {cst fe : Bool}
    {ty : QualType} {cat : ValueCat} {loc : SrcPos} {p : Ptr}
    (h : ptrVal X m (.mk (.conv .lvalue (.mk (.var r) t .lvalue l) cst fe) ty cat loc) = some p) :
    readPtr X m r t = some p := by
  simpa [ptrVal] using h

theorem decayPtr_some {X : Ctx} {m : Mem} {a : Ast.Expr} {p : Ptr} (h : decayPtr X m a = some p) :
    ∃ r t l b blk, a = .mk (.var r) t .lvalue l ∧ runtimeArray t.ty = false ∧ refBlock X r = some b ∧
      m.blocks b = some blk ∧ DecayOK blk (decayExtent X.L X.act m a).1 (decayExtent X.L X.act m a).2 ∧
      p = .blk b 0 := by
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
            exact ⟨r, t, l, b, blk, rfl, by simpa using hrt, hb, hblk, by rw [hx]; exact hok, rfl⟩
          · cases h
        · cases h
      · cases h
  · cases h

theorem addPtr_some {m : Mem} {q p : Ptr} {k : Int} (h : addPtr m q k = some p) :
    ∃ b off blk, q = .blk b off ∧ m.blocks b = some blk ∧ blk.alive = true ∧ blk.isObject = true ∧
      off ≤ blk.size ∧ 0 ≤ (off : Int) + k ∧ (off : Int) + k ≤ blk.size ∧ p = .blk b ((off : Int) + k).toNat := by
  cases q with
  | blk b off =>
    simp only [addPtr] at h
    split at h
    · rename_i blk hb
      split at h
      · rename_i hc
        cases h
        exact ⟨b, off, blk, rfl, hb, hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2, rfl⟩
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
  rcases ptrVal_cases hp with ⟨a, cst, fe, ty, cat, loc, rfl, -⟩ | ⟨a, i, sz, sub, ty, cat, loc, -, -, rfl, -⟩ |
    ⟨r, t, l, cst, fe, ty, cat, loc, rfl, hr⟩
  · simp [pureVal, intConvKind] at hv
  · simp [pureVal] at hv
  · simp only [pureVal] at hv
    exact intTy_ptrTy (readVal_some hv).1 (readPtr_some hr).1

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

/-- The steps of a source expression not yet started. -/
theorem red_src {X : Ctx} {m : Mem} {e : Ast.Expr} (hg : Good X m e) {r' : RExpr} {m' : Mem}
    (hr : Red X (.src e) m r' m') : m' = m ∧ PE X m e r' ∧ W r' < ew e := by
  rcases hg with hv | ⟨r, t, l, rfl, hb⟩ | hpv | ⟨p, sb, t, l, rfl, hpv⟩
  · obtain ⟨v, hv⟩ := isSome_iff.mp hv
    rcases pureVal_cases hv with ⟨ty, cat, loc, rfl⟩ | ⟨r, t, l, cst, fe, ty, cat, loc, rfl, hrv⟩ |
      ⟨o, k, a, b, fe, ty, cat, loc, s, w, x, y, rfl, hta, htb, hk, hx, hy, hxy⟩ |
      ⟨o, k, a, b, fe, ty, cat, loc, x, y, rfl, hk, hta, htb, hx, hy, rfl⟩ |
      ⟨k, e₁, cst, fe, ty, cat, loc, k₂, x, rfl, hk, hte, htk, hx, rfl⟩ |
      ⟨p, sb, t, l, cst, fe, ty, cat, loc, b, off, n, s, al, rfl, hit, hvf, hp, ha, hc⟩ |
      ⟨op, k, a, ty, cat, loc, s, w, x, rfl, hta, hk, hx, hxv⟩ | ⟨a, ty, cat, loc, x, rfl, hta, hx, rfl⟩ |
      ⟨a, b, sz, ty, cat, loc, k, p, q, rfl, htk, hp, hq, hd⟩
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
      exact ⟨.dload (by simp [hv]) (.src (.inr (.inr (.inr ⟨_, _, _, _, rfl, by simp [hp]⟩)))), by simp [W, Wl, ew]⟩
    · cases hr <;> simp_all [kidsOf, vmKids]
      rename_i es h; subst h
      exact ⟨.unary (by simp [hv]) (.src (good_of_pureVal hx)), by simp [W, Wl, ew]⟩
    · cases hr <;> simp_all [kidsOf, vmKids]
      rename_i es h; subst h
      exact ⟨.logNot (by simp [hv]) (.src (good_of_pureVal hx)), by simp [W, Wl, ew]⟩
    · cases hr <;> simp_all [kidsOf, vmKids]
      rename_i es h; subst h
      exact ⟨.ptrDiff (by simp [hv]) (.src (good_of_ptrVal hp)) (.src (good_of_ptrVal hq)), by simp [W, Wl, ew]⟩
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
    rcases ptrVal_cases hq with ⟨a, cst, fe, ty, cat, loc, rfl, hd⟩ |
      ⟨a, i, sz, sub, ty, cat, loc, q', n, rfl, hq', hn, -⟩ | ⟨r, t, l, cst, fe, ty, cat, loc, rfl, hrp⟩
    · obtain ⟨r, t, l, b, blk, rfl, -, hb, -⟩ := decayPtr_some hd
      cases hr <;> simp_all [kidsOf, vmKids]
      rename_i es h; subst h
      exact ⟨.decay (by simp [hq]) (.src (.inr (.inl ⟨_, _, _, rfl, by simp [hb]⟩))), by simp [W, Wl, ew]⟩
    · cases hr <;> simp_all [kidsOf, vmKids]
      rename_i es h; subst h
      exact ⟨.ptrAdd (by simp [hq]) (.src (good_of_ptrVal hq')) (.src (good_of_pureVal hn)), by simp [W, Wl, ew]⟩
    · obtain ⟨-, -, b, -, hb, -⟩ := readPtr_some hrp
      cases hr <;> simp_all [kidsOf, vmKids]
      rename_i es h; subst h
      exact ⟨.pload (by simp [hq]) (.src (.inr (.inl ⟨_, _, _, rfl, by simp [hb]⟩))), by simp [W, Wl, ew]⟩
  · cases hr <;> simp_all [kidsOf, vmKids]
    rename_i es h; subst h
    exact ⟨.deref hpv (.src (.inr (.inr (.inl hpv)))), by simp [W, Wl, ew]⟩

/-- The designator operand of a read. -/
theorem PE.var_cases {X : Ctx} {m : Mem} {r : VarRef} {t : QualType} {l : SrcPos} {k : RExpr}
    (h : PE X m (.mk (.var r) t .lvalue l) k) :
    k = .src (.mk (.var r) t .lvalue l) ∨ ∃ b, refBlock X r = some b ∧ k = .loc (.blk b 0) [] := by
  cases h with
  | src => exact .inl rfl
  | val hv => simp [pureVal] at hv
  | loc hb => exact .inr ⟨_, hb, rfl⟩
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

theorem commitAdd_blk (m : Mem) (b off : Nat) (k : Int) : m.commitAdd (.blk b off) k = m := by
  unfold Mem.commitAdd; split <;> simp [Mem.commit]

theorem ptrAdd_blk_inv {m : Mem} {b off : Nat} {k : Int} {p : Ptr} (h : m.PtrAdd (.blk b off) k p) :
    p = .blk b ((off : Int) + k).toNat := by
  cases h; rfl

/-- The steps of an array variable's decay. -/
theorem red_decay {X : Ctx} {m : Mem} {a : Ast.Expr} {cst fe : Bool} {ty : QualType} {cat : ValueCat} {loc : SrcPos}
    {k : RExpr} (hv : (ptrVal X m (.mk (.conv .arrayDecay a cst fe) ty cat loc)).isSome) (hk : PE X m a k)
    {r' : RExpr} {m' : Mem} (hr : Red X (.op (.conv .arrayDecay a cst fe) ty [k]) m r' m') :
    m' = m ∧ PE X m (.mk (.conv .arrayDecay a cst fe) ty cat loc) r' ∧ W r' < W (.op (.conv .arrayDecay a cst fe) ty [k]) := by
  obtain ⟨p, hp⟩ := isSome_iff'.mp hv
  have hd : decayPtr X m a = some p := by simpa [ptrVal] using hp
  obtain ⟨r, t, l, b, blk, rfl, -, hb, -, -, rfl⟩ := decayPtr_some hd
  rcases hk.var_cases with rfl | ⟨b', hb', rfl⟩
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
  obtain ⟨b, off, blk, rfl, -, -, -, -, -, -, rfl⟩ := addPtr_some hadd
  cases hr
  case ptrAdd =>
    rename_i q' n' f₁ f₂ p' _ hpa
    obtain ⟨hq', hf₁⟩ := ha.ptr_inv
    obtain ⟨hn', hf₂⟩ := hi.int_inv
    rw [hq] at hq'; cases hq'
    rw [hn] at hn'; cases hn'
    have := ptrAdd_blk_inv (by simpa [Mem.norm] using hpa)
    subst this
    exact ⟨commitAdd_blk _ _ _ _, .ptr hp (reads_append hf₁ hf₂), by simp [W, Wl]⟩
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
theorem red_dload {X : Ctx} {m : Mem} {p : Ast.Expr} {sb : Bool} {t : QualType} {l : SrcPos} {cst fe : Bool}
    {ty : QualType} {cat : ValueCat} {loc : SrcPos} {k : RExpr}
    (hv : (pureVal X m (.mk (.conv .lvalue (.mk (.deref p sb) t .lvalue l) cst fe) ty cat loc)).isSome)
    (hk : PE X m (.mk (.deref p sb) t .lvalue l) k) {r' : RExpr} {m' : Mem}
    (hr : Red X (.op (.conv .lvalue (.mk (.deref p sb) t .lvalue l) cst fe) ty [k]) m r' m') :
    m' = m ∧ PE X m (.mk (.conv .lvalue (.mk (.deref p sb) t .lvalue l) cst fe) ty cat loc) r' ∧
      W r' < W (.op (.conv .lvalue (.mk (.deref p sb) t .lvalue l) cst fe) ty [k]) := by
  obtain ⟨v, hv⟩ := isSome_iff.mp hv
  obtain ⟨hit, hvf, b, off, n, s, al, hp, ha, hc⟩ := pureVal_dload_inv hv
  obtain ⟨ik, htk, -, htv⟩ := intTy_ty hit
  rcases hk.deref_cases with rfl | ⟨kp, rfl, hkp⟩ | ⟨q, fp, hq, hf, rfl⟩
  · cases hr <;> simp_all [liftThrough]
    all_goals (rename_i h; cases (getElem_singleton_pend h))
  · cases hr <;> simp_all [liftThrough]
    all_goals (rename_i h; cases (getElem_singleton_pend h))
  · rw [hp] at hq; cases hq
    cases hr
    case load =>
      have ha'' : accessOf X.L.target t = _ := ‹accessOf X.L.target _ = some _›
      rw [ha] at ha''; cases ha''
      obtain ⟨rfl, rfl, rfl, rfl⟩ := loadV_cellAt_inv hc ‹m.LoadV _ _ _ _ _ _ _›
      refine ⟨rfl, .val hv (reads_append hf ?_), by simp [W]⟩
      intro t ht; simp at ht; subst ht; rfl
    all_goals simp_all [storeLhs, liftThrough, Ast.Expr.ty]
    all_goals (rename_i h; cases (getElem_singleton_pend h))

/-- The step of `p - q`. -/
theorem red_ptrDiff {X : Ctx} {m : Mem} {a b : Ast.Expr} {sz : Nat} {ty : QualType} {cat : ValueCat} {loc : SrcPos}
    {ka kb : RExpr} (hv : (pureVal X m (.mk (.ptrDiff a b sz) ty cat loc)).isSome) (ha : PE X m a ka)
    (hb : PE X m b kb) {r' : RExpr} {m' : Mem} (hr : Red X (.op (.ptrDiff a b sz) ty [ka, kb]) m r' m') :
    m' = m ∧ PE X m (.mk (.ptrDiff a b sz) ty cat loc) r' ∧ W r' < W (.op (.ptrDiff a b sz) ty [ka, kb]) := by
  obtain ⟨v, hv⟩ := isSome_iff.mp hv
  obtain ⟨k, p, q, htk, hp, hq, hd⟩ := pureVal_ptrDiff_inv hv
  obtain ⟨bk, o₁, o₂, rfl, rfl, -, -, -, -, rfl⟩ := ptrDiffVal_some hd
  cases hr
  case ptrDiff =>
    obtain ⟨hp', hfa⟩ := ha.ptr_inv
    obtain ⟨hq', hfb⟩ := hb.ptr_inv
    rw [hp] at hp'; cases hp'
    rw [hq] at hq'; cases hq'
    have hso : m.SameObj (.blk bk o₁) (.blk bk o₂) _ _ _ _ := ‹_›
    cases hso
    exact ⟨rfl, .val hv (reads_append hfa hfb), by simp [W, Wl]⟩
  case pendLift => exact (getElem_pair_pend ha hb ‹_›).elim
  all_goals simp_all [storeLhs, compoundLhs, vmStride, Ast.Expr.ty]

/-- The steps of a node. -/
theorem red_op {X : Ctx} {m : Mem} {e : Ast.Expr} {n : ExprNode} {ty : QualType} {kids : List RExpr}
    (h : PE X m e (.op n ty kids)) {r' : RExpr} {m' : Mem} (hr : Red X (.op n ty kids) m r' m') :
    m' = m ∧ PE X m e r' ∧ W r' < W (.op n ty kids) := by
  cases h with
  | @load r t l cst fe ty cat loc k hv hk =>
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
        have ha'' : accessOf X.L.target t = _ := ‹accessOf X.L.target _ = some _›
        rw [ha] at ha''; cases ha''
        obtain ⟨rfl, rfl, rfl, rfl⟩ := loadV_cell_inv hc ‹m.LoadV _ _ _ _ _ _ _›
        refine ⟨rfl, .val hv ?_, by simp [W]⟩
        intro t ht; simp at ht; subst ht; rfl
      all_goals simp_all [storeLhs, liftThrough, Ast.Expr.ty]
      rename_i h; cases (getElem_singleton_pend h)
  | @pload r t l cst fe ty cat loc k hv hk =>
    obtain ⟨p, hp⟩ := isSome_iff'.mp hv
    obtain ⟨hpt, -, b', al, hb', ha, hc⟩ := readPtr_some (ptrVal_pload_inv hp)
    obtain ⟨q, htq, htv⟩ := ptrTy_ty hpt
    rcases hk.var_cases with rfl | ⟨b, hb, rfl⟩
    · cases hr <;> simp_all [liftThrough]
      all_goals (rename_i h; cases (getElem_singleton_pend h))
    · rw [hb] at hb'; cases hb'
      cases hr
      case load =>
        have ha'' : accessOf X.L.target t = _ := ‹accessOf X.L.target _ = some _›
        rw [ha] at ha''; cases ha''
        obtain ⟨rfl, rfl, rfl, rfl⟩ := loadV_ptrCellAt_inv hc ‹m.LoadV _ _ _ _ _ _ _›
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
  | @conv k e₁ cst fe ty cat loc ke hk₁ hv hk =>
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
      cases hc <;> simp_all [Ast.Expr.ty, intConvKind]
      exact ⟨.val hv hf, by simp [W, Wl]⟩
    case convEnumFlt => simp_all [enumFltConvTys]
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

/-! ### Memories whose live blocks read alike -/

/-- Block `b` is no live block of `m`: absent, or dead. -/
def DeadIn (m : Mem) (b : BlockId) : Prop := ∀ blk, m.blocks b = some blk → blk.alive = false

/-- Two memories in which every block live in either is alike
(`shapeOf`). Every read `pureVal` and `ptrVal` make is of a live block
(`cellVal`, `cellValAt`, `ptrCellAt`, and the checks of array decay and
pointer arithmetic), so they give the same values in both
(`vals_liveAlike`): the cells of the variables, and the objects a
pointer read from them points to, wherever they are. Revealing addresses
keeps it (`shapeOf_revealMore`), and so does a call that leaves the
caller's blocks as they were and its own dead. -/
def LiveAlike (m₁ m : Mem) : Prop := ∀ b, ¬ (DeadIn m₁ b ∧ DeadIn m b) → shapeOf m₁ b = shapeOf m b

theorem cellVal_dead {m : Mem} {b : BlockId} (h : DeadIn m b) (n : Nat) (s : Bool) (al : Nat) :
    cellVal m b n s al = none := by
  unfold cellVal; split
  · rename_i blk hb; simp [CellOK, h blk hb]
  · rfl

theorem cellValAt_dead {m : Mem} {b : BlockId} (h : DeadIn m b) (off n : Nat) (s : Bool) (al : Nat) :
    cellValAt m b off n s al = none := by
  unfold cellValAt; split
  · rename_i blk hb; simp [ReadOK, h blk hb]
  · rfl

theorem ptrCellAt_dead {m : Mem} {b : BlockId} (h : DeadIn m b) (off al : Nat) : ptrCellAt m b off al = none := by
  unfold ptrCellAt; split
  · rename_i blk hb; simp [ReadOK, h blk hb]
  · rfl

theorem addPtr_dead {m : Mem} {b : BlockId} (h : DeadIn m b) (off : Nat) (k : Int) : addPtr m (.blk b off) k = none := by
  simp only [addPtr]; split
  · rename_i blk hb; simp [h blk hb]
  · rfl

theorem cellVal_liveAlike {m₁ m : Mem} (h : LiveAlike m₁ m) (b : BlockId) (n : Nat) (s : Bool) (al : Nat) :
    cellVal m₁ b n s al = cellVal m b n s al := by
  by_cases hd : DeadIn m₁ b ∧ DeadIn m b
  · rw [cellVal_dead hd.1, cellVal_dead hd.2]
  · exact cellVal_congr (h b hd) n s al

theorem cellValAt_liveAlike {m₁ m : Mem} (h : LiveAlike m₁ m) (b : BlockId) (off n : Nat) (s : Bool) (al : Nat) :
    cellValAt m₁ b off n s al = cellValAt m b off n s al := by
  by_cases hd : DeadIn m₁ b ∧ DeadIn m b
  · rw [cellValAt_dead hd.1, cellValAt_dead hd.2]
  · exact cellValAt_congr (h b hd) off n s al

theorem ptrCellAt_liveAlike {m₁ m : Mem} (h : LiveAlike m₁ m) (b : BlockId) (off al : Nat) :
    ptrCellAt m₁ b off al = ptrCellAt m b off al := by
  by_cases hd : DeadIn m₁ b ∧ DeadIn m b
  · rw [ptrCellAt_dead hd.1, ptrCellAt_dead hd.2]
  · exact ptrCellAt_congr (h b hd) off al

theorem readVal_liveAlike {X : Ctx} {m₁ m : Mem} (h : LiveAlike m₁ m) (r : VarRef) (t : QualType) :
    readVal X m₁ r t = readVal X m r t := by
  unfold readVal; split
  · split
    · rename_i b n s al hb _; exact cellVal_liveAlike h b n s al
    · rfl
  · rfl

theorem readPtr_liveAlike {X : Ctx} {m₁ m : Mem} (h : LiveAlike m₁ m) (r : VarRef) (t : QualType) :
    readPtr X m₁ r t = readPtr X m r t := by
  unfold readPtr; split
  · split
    · rename_i b al hb _; exact ptrCellAt_liveAlike h b 0 al
    · rfl
  · rfl

/-- The decay of a variable of an array type of a size known at compile
time does not read memory. -/
theorem decayExtent_var (L : Linked) (a : Act) (m₁ m : Mem) {r : VarRef} {t : QualType} {l : SrcPos}
    (ht : runtimeArray t.ty = false) :
    decayExtent L a m₁ (.mk (.var r) t .lvalue l) = decayExtent L a m (.mk (.var r) t .lvalue l) := by
  simp [decayExtent, derefAddr, Ast.Expr.ty, ht]

theorem decayPtr_liveAlike {X : Ctx} {m₁ m : Mem} (h : LiveAlike m₁ m) (a : Ast.Expr) :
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
        rcases shapeOf_eq (h b hd) with ⟨h₁, h₂⟩ | ⟨blk₁, blk, h₁, h₂, e1, e2, e3, e4, -, -⟩
        · simp [h₁, h₂]
        · have hd : DecayOK blk₁ n al = DecayOK blk n al := by simp [DecayOK, Block.isObject, e1, e2, e3, e4]
          simp only [h₁, h₂, hd]
      · rfl
  · rfl

theorem addPtr_congr {m₁ m : Mem} {b : BlockId} (h : shapeOf m₁ b = shapeOf m b) (off : Nat) (k : Int) :
    addPtr m₁ (.blk b off) k = addPtr m (.blk b off) k := by
  rcases shapeOf_eq h with ⟨h₁, h₂⟩ | ⟨blk₁, blk, h₁, h₂, e1, e2, e3, e4, -, -⟩
  · simp [addPtr, h₁, h₂]
  · have hd : (blk₁.alive = true ∧ blk₁.isObject = true ∧ off ≤ blk₁.size ∧ 0 ≤ (off : Int) + k ∧
        (off : Int) + k ≤ blk₁.size) = (blk.alive = true ∧ blk.isObject = true ∧ off ≤ blk.size ∧
        0 ≤ (off : Int) + k ∧ (off : Int) + k ≤ blk.size) := by simp [Block.isObject, e1, e3, e4]
    simp only [addPtr, h₁, h₂, hd]

theorem addPtr_liveAlike {m₁ m : Mem} (h : LiveAlike m₁ m) (q : Ptr) (k : Int) : addPtr m₁ q k = addPtr m q k := by
  cases q with
  | blk b off =>
    by_cases hd : DeadIn m₁ b ∧ DeadIn m b
    · rw [addPtr_dead hd.1, addPtr_dead hd.2]
    · exact addPtr_congr (h b hd) off k
  | _ => simp [addPtr]

theorem liveObjB_liveAlike {m₁ m : Mem} (h : LiveAlike m₁ m) (b : BlockId) : liveObjB m₁ b = liveObjB m b := by
  by_cases hd : DeadIn m₁ b ∧ DeadIn m b
  · have h₁ : ∀ m', DeadIn m' b → liveObjB m' b = false := by
      intro m' hd'; unfold liveObjB; split
      · rename_i blk hb; simp [hd' blk hb]
      · rfl
    rw [h₁ _ hd.1, h₁ _ hd.2]
  · rcases shapeOf_eq (h b hd) with ⟨h₁, h₂⟩ | ⟨blk₁, blk, h₁, h₂, -, -, ha, hk, -⟩
    · simp [liveObjB, h₁, h₂]
    · simp [liveObjB, h₁, h₂, ha, Block.isObject, hk]

theorem ptrDiffVal_liveAlike {m₁ m : Mem} (h : LiveAlike m₁ m) (T : Target) (k : IntKind) (sz : Nat) (p q : Ptr) :
    ptrDiffVal T m₁ k sz p q = ptrDiffVal T m k sz p q := by
  cases p <;> cases q <;> simp [ptrDiffVal, liveObjB_liveAlike h]

/-- **Memories whose live blocks read alike give pure expressions the
same values.** -/
theorem vals_liveAlike {X : Ctx} {m₁ m : Mem} (h : LiveAlike m₁ m) :
    (∀ e, pureVal X m₁ e = pureVal X m e) ∧ ∀ e, ptrVal X m₁ e = ptrVal X m e := by
  refine pureVal.mutual_induct X m (fun e => pureVal X m₁ e = pureVal X m e) (fun e => ptrVal X m₁ e = ptrVal X m e)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals intros
  all_goals first
    | (simp only [pureVal, ptrVal, readVal_liveAlike h, readPtr_liveAlike h, decayPtr_liveAlike h,
        cellValAt_liveAlike h, addPtr_liveAlike h, ptrDiffVal_liveAlike h, *]; done)
    | skip
  all_goals first
    | (rw [pureVal.eq_4 _ _ _ _ _ _ _ _ _ ‹_› ‹_›, pureVal.eq_4 _ _ _ _ _ _ _ _ _ ‹_› ‹_›, ite_eq_right ‹_›, ite_eq_right ‹_›]; done)
    | (rw [pureVal.eq_5, pureVal.eq_5, ite_eq_right ‹_›, ite_eq_right ‹_›]; done)
    | (rw [pureVal.eq_6, pureVal.eq_6, ite_eq_right ‹_›, ite_eq_right ‹_›]; done)
    | (rw [pureVal.eq_3, pureVal.eq_3, ite_eq_right ‹_›, ite_eq_right ‹_›]; done)
    | (simp only [pureVal, ‹¬ intTy _ = true›, Bool.false_eq_true, ↓reduceIte]; done)
    | skip

/-! ### Memories with the same cells -/

/-- **A partly evaluated expression stays one** in a memory whose live
blocks read alike. -/
theorem PE.liveAlike {X : Ctx} {m' m : Mem} {e : Ast.Expr} {r : RExpr} (hp : PE X m e r) (h : LiveAlike m' m) :
    PE X m' e r := by
  have hv := (vals_liveAlike (X := X) h).1
  have hq := (vals_liveAlike (X := X) h).2
  induction hp with
  | src hg =>
    refine .src ?_
    rcases hg with hg | hg | hg | ⟨p, sb, t, l, rfl, hg⟩
    · exact .inl (by rw [hv]; exact hg)
    · exact .inr (.inl hg)
    · exact .inr (.inr (.inl (by rw [hq]; exact hg)))
    · exact .inr (.inr (.inr ⟨p, sb, t, l, rfl, by rw [hq]; exact hg⟩))
  | val hp hr => exact .val (by rw [hv]; exact hp) hr
  | loc hb => exact .loc hb
  | load hp _ ih => exact .load (by rw [hv]; exact hp) ih
  | pload hp _ ih => exact .pload (by rw [hq]; exact hp) ih
  | arith hp _ _ iha ihb => exact .arith (by rw [hv]; exact hp) iha ihb
  | cmp hp _ _ iha ihb => exact .cmp (by rw [hv]; exact hp) iha ihb
  | conv hk hp _ ih => exact .conv hk (by rw [hv]; exact hp) ih
  | ptr hp hr => exact .ptr (by rw [hq]; exact hp) hr
  | decay hp _ ih => exact .decay (by rw [hq]; exact hp) ih
  | ptrAdd hp _ _ iha ihb => exact .ptrAdd (by rw [hq]; exact hp) iha ihb
  | dloc hp hr => exact .dloc (by rw [hq]; exact hp) hr
  | deref hp _ ih => exact .deref (by rw [hq]; exact hp) ih
  | dload hp _ ih => exact .dload (by rw [hv]; exact hp) ih
  | unary hp _ ih => exact .unary (by rw [hv]; exact hp) ih
  | logNot hp _ ih => exact .logNot (by rw [hv]; exact hp) ih
  | ptrDiff hp _ _ iha ihb => exact .ptrDiff (by rw [hv]; exact hp) iha ihb

/-- Two memories in which every read sees every block alike
(`shapeOf`): a memory and one with more addresses revealed
(`shapeOf_revealMore`). -/
def CellsEq (m₁ m : Mem) : Prop := ∀ b, shapeOf m₁ b = shapeOf m b

theorem CellsEq.liveAlike {m₁ m : Mem} (h : CellsEq m₁ m) : LiveAlike m₁ m := fun b _ => h b

theorem readVal_cellsEq {X : Ctx} {m₁ m : Mem} (h : CellsEq m₁ m) (r : VarRef) (t : QualType) :
    readVal X m₁ r t = readVal X m r t := readVal_liveAlike h.liveAlike r t

theorem pureVal_cellsEq {X : Ctx} {m₁ m : Mem} (h : CellsEq m₁ m) (e : Ast.Expr) : pureVal X m₁ e = pureVal X m e :=
  (vals_liveAlike h.liveAlike).1 e

theorem ptrVal_cellsEq {X : Ctx} {m₁ m : Mem} (h : CellsEq m₁ m) (e : Ast.Expr) : ptrVal X m₁ e = ptrVal X m e :=
  (vals_liveAlike h.liveAlike).2 e

/-- A block that decays in `m` decays in a memory that reads it alike. -/
theorem resolve_decay {m₁ m : Mem} {b : BlockId} {blk : Block} {n al : Nat} (hs : shapeOf m₁ b = shapeOf m b)
    (hb : m.blocks b = some blk) (hok : DecayOK blk n al) : m₁.Resolve (.blk b 0) n al b 0 := by
  rcases shapeOf_eq hs with ⟨-, h₂⟩ | ⟨blk₁, blk', h₁, h₂, e1, e2, e3, e4, -, -⟩
  · rw [hb] at h₂; cases h₂
  · rw [hb] at h₂; cases h₂
    refine .blk h₁ (by rw [e3]; exact hok.1) (by simpa [Block.isObject, e4] using hok.2.1)
      (by rw [e1]; simpa using hok.2.2.1) (aligned_at h₁ (by rw [e2]; exact hok.2.2.2) (Nat.dvd_zero _))

/-- Pointer arithmetic within an object, in a memory that reads it alike. -/
theorem ptrAdd_of_addPtr {m₁ m : Mem} {b : BlockId} {off : Nat} {k : Int} {p : Ptr} (hs : shapeOf m₁ b = shapeOf m b)
    (h : addPtr m (.blk b off) k = some p) : m₁.PtrAdd (.blk b off) k p := by
  obtain ⟨b', off', blk, he, hb, hal, hob, hoff, h0, h1, rfl⟩ := addPtr_some h
  cases he
  rcases shapeOf_eq hs with ⟨-, h₂⟩ | ⟨blk₁, blk', h₁, h₂, e1, e2, e3, e4, -, -⟩
  · rw [hb] at h₂; cases h₂
  · rw [hb] at h₂; cases h₂
    exact .blk h₁ (by rw [e3]; exact hal) (by simpa [Block.isObject, e4] using hob) (by rw [e1]; exact hoff) h0
      (by rw [e1]; exact h1)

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
    (h : PE X m (.mk (.var r) t .lvalue l) k) (hd : k.done.isSome) : ∃ b, refBlock X r = some b ∧ k = .loc (.blk b 0) [] := by
  rcases h.var_cases with rfl | h
  · simp [RExpr.done] at hd
  · exact h

theorem PE.done_val {X : Ctx} {m : Mem} {e : Ast.Expr} {k : RExpr} (h : PE X m e k) (hd : k.done.isSome)
    (hv : (pureVal X m e).isSome) : ∃ v fp, pureVal X m e = some v ∧ Reads fp ∧ k = .val (.int v) fp := by
  cases h with
  | val hv' hf => exact ⟨_, _, hv', hf, rfl⟩
  | loc => simp [pureVal] at hv
  | ptr hp => obtain ⟨v, hv⟩ := isSome_iff.mp hv; exact (pureVal_ptrVal hv hp).elim
  | dloc => simp [pureVal] at hv
  | _ => simp [RExpr.done] at hd

theorem PE.done_ptr {X : Ctx} {m : Mem} {e : Ast.Expr} {k : RExpr} (h : PE X m e k) (hd : k.done.isSome)
    (hv : (ptrVal X m e).isSome) : ∃ q fp, ptrVal X m e = some q ∧ Reads fp ∧ k = .val (.ptr q) fp := by
  cases h with
  | ptr hp hf => exact ⟨_, _, hp, hf, rfl⟩
  | val hv' => obtain ⟨p, hp⟩ := isSome_iff'.mp hv; exact (pureVal_ptrVal hv' hp).elim
  | loc => simp [ptrVal] at hv
  | dloc => simp [ptrVal] at hv
  | _ => simp [RExpr.done] at hd

/-- **A redex of the slice in a partly evaluated expression has a step**,
also in a memory with the same cells (one with more addresses revealed). -/
theorem progress_slice {X : Ctx} {m₁ m : Mem} (hce : CellsEq m₁ m) {e : Ast.Expr} {r : RExpr} (h : PE X m e r)
    (hs : RedInSlice X.L.target r) : ∃ r' m', Red X r m₁ r' m' := by
  cases h with
  | src => simp [RedInSlice] at hs
  | val => simp [RedInSlice] at hs
  | loc => simp [RedInSlice] at hs
  | @load r t l cst fe ty cat loc k hv hk =>
    obtain ⟨v, hv⟩ := isSome_iff.mp hv
    have hrv : readVal _ _ _ _ = some v := hv
    obtain ⟨hit, -, b', n, s, al, hb', ha, hc⟩ := readVal_some hrv
    obtain ⟨ik, htk, -, htv⟩ := intTy_ty hit
    obtain ⟨b, hb, rfl⟩ := hk.var_done (hs.1 _ (by simp))
    rw [hb] at hb'; cases hb'
    rw [← cellVal_congr (hce _)] at hc
    exact ⟨_, _, .load htv ha (loadV_cell hc) (not_writeClash_reads reads_nil _)⟩
  | @pload r t l cst fe ty cat loc k hv hk =>
    obtain ⟨p, hp⟩ := isSome_iff'.mp hv
    obtain ⟨hpt, -, b', al, hb', ha, hc⟩ := readPtr_some (ptrVal_pload_inv hp)
    obtain ⟨q, htq, htv⟩ := ptrTy_ty hpt
    obtain ⟨b, hb, rfl⟩ := hk.var_done (hs.1 _ (by simp))
    rw [hb] at hb'; cases hb'
    rw [← ptrCellAt_congr (hce _)] at hc
    exact ⟨_, _, .load htv ha (loadV_ptrCellAt hc) (not_writeClash_reads reads_nil _)⟩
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
  | @conv k e₁ cst fe ty cat loc ke hk₁ hv he =>
    obtain ⟨v, hv'⟩ := isSome_iff.mp hv
    obtain ⟨hte, k₂, x, htk, hx, hvx⟩ := pureVal_conv_inv hk₁ hv'
    obtain ⟨x', fx, hx', hfx, rfl⟩ := he.done_val (hs.1 _ (by simp)) (by simp [hx])
    obtain ⟨ie, hie, -, -⟩ := intTy_ty hte
    exact ⟨_, _, .conv (.int (by revert hk₁; cases k <;> simp [intConvKind]) hie htk)⟩
  | ptr => simp [RedInSlice] at hs
  | dloc => simp [RedInSlice] at hs
  | @decay a cst fe ty cat loc k hv hk =>
    obtain ⟨p, hp⟩ := isSome_iff'.mp hv
    have hd : decayPtr X m a = some p := by simpa [ptrVal] using hp
    obtain ⟨r, t, l, b, blk, rfl, hrt, hb, hblk, hok, rfl⟩ := decayPtr_some hd
    obtain ⟨b', hb', rfl⟩ := hk.var_done (hs.1 _ (by simp))
    rw [hb] at hb'; cases hb'
    rw [decayExtent_var X.L X.act m m₁ hrt] at hok
    exact ⟨_, _, .arrayDecay (n := (decayExtent X.L X.act m₁ _).1) (al := (decayExtent X.L X.act m₁ _).2) rfl
      (resolve_decay (hce b) hblk hok)⟩
  | @ptrAdd a i sz sub ty cat loc ka ki hv ha hi =>
    obtain ⟨p, hp⟩ := isSome_iff'.mp hv
    obtain ⟨q, n, hq, hn, hadd⟩ := ptrVal_add_inv hp
    obtain ⟨q', fa, hq', hfa, rfl⟩ := ha.done_ptr (hs.1 _ (by simp)) (by simp [hq])
    obtain ⟨n', fi, hn', hfi, rfl⟩ := hi.done_val (hs.1 _ (by simp)) (by simp [hn])
    rw [hq] at hq'; cases hq'; rw [hn] at hn'; cases hn'
    obtain ⟨b, off, blk, rfl, -⟩ := addPtr_some hadd
    exact ⟨_, _, .ptrAdd (noConflict_reads (by simp [hfa, hfi])) (ptrAdd_of_addPtr (hce b) hadd)⟩
  | @deref p sb t l k hv hk =>
    obtain ⟨q', fp, -, -, rfl⟩ := hk.done_ptr (hs.1 _ (by simp)) hv
    exact ⟨_, _, .deref⟩
  | @dload p sb t l cst fe ty cat loc k hv hk =>
    obtain ⟨v, hv⟩ := isSome_iff.mp hv
    obtain ⟨hit, hvf, b, off, n, s, al, hp, ha, hc⟩ := pureVal_dload_inv hv
    obtain ⟨ik, htk, -, htv⟩ := intTy_ty hit
    have hdk := hs.1 k (by simp)
    rcases hk.deref_cases with rfl | ⟨kp, rfl, -⟩ | ⟨q, fp, hq, hf, rfl⟩
    · simp [RExpr.done] at hdk
    · simp [RExpr.done] at hdk
    · rw [hp] at hq; cases hq
      rw [← cellValAt_congr (hce b)] at hc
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
    obtain ⟨bk, o₁, o₂, rfl, rfl, hlo, hsz, hdv, hir, rfl⟩ := ptrDiffVal_some hd
    obtain ⟨p', fa, hp', hfa, rfl⟩ := ha.done_ptr (hs.1 _ (by simp)) (by simp [hp])
    obtain ⟨q', fb, hq', hfb, rfl⟩ := hb.done_ptr (hs.1 _ (by simp)) (by simp [hq])
    rw [hp] at hp'; cases hp'
    rw [hq] at hq'; cases hq'
    have hlo₁ : m₁.isLiveObject bk :=
      liveObjB_iff.mp (by rw [liveObjB_liveAlike hce.liveAlike]; exact liveObjB_iff.mpr hlo)
    exact ⟨_, _, .ptrDiff (noConflict_reads (by simp [hfa, hfb])) (Mem.SameObj.blk hlo₁) hsz hdv htk hir⟩

theorem cellsEq_refl (m : Mem) : CellsEq m m := fun _ => rfl

/-- A source expression with a value, or a variable to designate, has a
step. -/
theorem src_red {X : Ctx} {m : Mem} {e : Ast.Expr} (hg : Good X m e) : ∃ r', Red X (.src e) m r' m := by
  rcases hg with hv | ⟨r, t, l, rfl, hb⟩ | hpv | ⟨p, sb, t, l, rfl, -⟩
  · obtain ⟨v, hv⟩ := isSome_iff.mp hv
    rcases pureVal_cases hv with ⟨ty, cat, loc, rfl⟩ | ⟨r, t, l, cst, fe, ty, cat, loc, rfl, -⟩ |
      ⟨o, k, a, b, fe, ty, cat, loc, -, -, -, -, rfl, -⟩ | ⟨o, k, a, b, fe, ty, cat, loc, -, -, rfl, -⟩ |
      ⟨k, e₁, cst, fe, ty, cat, loc, -, -, rfl, -⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl, -⟩ |
      ⟨_, _, _, _, _, _, _, _, _, rfl, -⟩ | ⟨_, _, _, _, _, rfl, -⟩ |
      ⟨_, _, _, _, _, _, _, _, _, rfl, -⟩
    · exact ⟨_, .intConst⟩
    all_goals exact ⟨_, .unfold rfl⟩
  · obtain ⟨b, hb⟩ := isSome_iff'.mp hb
    cases r with
    | «local» x => exact ⟨_, .localVar hb⟩
    | global s n =>
      cases n with
      | none => exact ⟨_, .globalVar hb⟩
      | some _ => simp [refBlock] at hb
  · obtain ⟨q, hq⟩ := isSome_iff'.mp hpv
    rcases ptrVal_cases hq with ⟨_, _, _, _, _, _, rfl, -⟩ | ⟨_, _, _, _, _, _, _, _, _, rfl, -⟩ |
      ⟨_, _, _, _, _, _, _, _, rfl, -⟩ <;> exact ⟨_, .unfold rfl⟩
  · exact ⟨_, .unfold rfl⟩

/-- A partly evaluated node is one of the slice's. -/
theorem PE.slice {X : Ctx} {m : Mem} {e : Ast.Expr} {n : ExprNode} {ty : QualType} {kids : List RExpr}
    (h : PE X m e (.op n ty kids)) : NodeInSlice X.L.target n ty := by
  cases h with
  | load hv hk =>
    obtain ⟨v, hv⟩ := isSome_iff.mp hv
    obtain ⟨hit, -, -, n, s, al, -, ha, -⟩ := readVal_some (show readVal _ _ _ _ = some v from hv)
    obtain ⟨_, _, _, htv⟩ := intTy_ty hit
    exact ⟨by simpa [Ast.Expr.ty] using htv, by simp [Ast.Expr.ty, ha]⟩
  | pload hv hk =>
    obtain ⟨p, hp⟩ := isSome_iff'.mp hv
    obtain ⟨hpt, -, -, al, -, ha, -⟩ := readPtr_some (ptrVal_pload_inv hp)
    obtain ⟨_, _, htv⟩ := ptrTy_ty hpt
    exact ⟨by simpa [Ast.Expr.ty] using htv, by simp [Ast.Expr.ty, ha]⟩
  | arith hv ha hb =>
    obtain ⟨v, hv⟩ := isSome_iff.mp hv
    obtain ⟨-, -, s, w, -, -, hk, -⟩ := pureVal_arith_inv hv
    exact .inl (by simp [hk])
  | cmp hv ha hb =>
    obtain ⟨v, hv⟩ := isSome_iff.mp hv
    exact .inl (pureVal_cmp_inv hv).1
  | @conv k e₁ cst fe ty cat loc ke hk₁ hv he =>
    obtain ⟨v, hv⟩ := isSome_iff.mp hv
    obtain ⟨hte, k₂, x, htk, hx, hvx⟩ := pureVal_conv_inv hk₁ hv
    obtain ⟨ie, hie, -, -⟩ := intTy_ty hte
    revert hk₁; cases k <;> simp [intConvKind, NodeInSlice, ConvInSlice, hie, htk]
  | decay => simp [NodeInSlice]
  | ptrAdd => simp [NodeInSlice]
  | deref => simp [NodeInSlice]
  | dload hv hk =>
    obtain ⟨v, hv⟩ := isSome_iff.mp hv
    obtain ⟨hit, hvf, b, off, n, s, al, hp, ha, hc⟩ := pureVal_dload_inv hv
    obtain ⟨_, _, _, htv⟩ := intTy_ty hit
    exact ⟨by simpa [Ast.Expr.ty] using htv, by simp [Ast.Expr.ty, ha]⟩
  | unary hv =>
    obtain ⟨v, hv⟩ := isSome_iff.mp hv
    obtain ⟨-, s, w, -, hk, -⟩ := pureVal_unary_inv hv
    exact .inl (by simp [hk])
  | logNot => simp [NodeInSlice]
  | ptrDiff => simp [NodeInSlice]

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
  | @load r t l cst fe ty cat loc k hv hk ih =>
    cases hdk : k.done with
    | none =>
      obtain ⟨r₀, x, r', hp, he₀, hr⟩ := ih hdk
      exact ⟨r₀, x, _, .kid (i := 0) rfl hp, he₀, hr⟩
    | some fp =>
      have hpe := PE.load hv hk
      obtain ⟨r', m', hr⟩ := progress_slice (cellsEq_refl m) hpe
        ⟨fun k' hk' => by simp at hk'; subst hk'; simp [hdk], hpe.slice⟩
      obtain ⟨rfl, -⟩ := red_PE hpe hr
      exact ⟨_, _, _, .here, ⟨_, hpe⟩, hr⟩
  | @pload r t l cst fe ty cat loc k hv hk ih =>
    cases hdk : k.done with
    | none =>
      obtain ⟨r₀, x, r', hp, he₀, hr⟩ := ih hdk
      exact ⟨r₀, x, _, .kid (i := 0) rfl hp, he₀, hr⟩
    | some fp =>
      have hpe := PE.pload hv hk
      obtain ⟨r', m', hr⟩ := progress_slice (cellsEq_refl m) hpe
        ⟨fun k' hk' => by simp at hk'; subst hk'; simp [hdk], hpe.slice⟩
      obtain ⟨rfl, -⟩ := red_PE hpe hr
      exact ⟨_, _, _, .here, ⟨_, hpe⟩, hr⟩
  | @conv k e₁ cst fe ty cat loc ke hk₁ hv hk ih =>
    cases hdk : ke.done with
    | none =>
      obtain ⟨r₀, x, r', hp, he₀, hr⟩ := ih hdk
      exact ⟨r₀, x, _, .kid (i := 0) rfl hp, he₀, hr⟩
    | some fp =>
      have hpe := PE.conv hk₁ hv hk
      obtain ⟨r', m', hr⟩ := progress_slice (cellsEq_refl m) hpe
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
        obtain ⟨r', m', hr⟩ := progress_slice (cellsEq_refl m) hpe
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
        obtain ⟨r', m', hr⟩ := progress_slice (cellsEq_refl m) hpe
          ⟨fun k' hk' => by simp at hk'; rcases hk' with rfl | rfl <;> simp [hda, hdb], hpe.slice⟩
        obtain ⟨rfl, -⟩ := red_PE hpe hr
        exact ⟨_, _, _, .here, ⟨_, hpe⟩, hr⟩
  | @decay a cst fe ty cat loc k hv hk ih =>
    cases hdk : k.done with
    | none =>
      obtain ⟨r₀, x, r', hp, he₀, hr⟩ := ih hdk
      exact ⟨r₀, x, _, .kid (i := 0) rfl hp, he₀, hr⟩
    | some fp =>
      have hpe := PE.decay hv hk
      obtain ⟨r', m', hr⟩ := progress_slice (cellsEq_refl m) hpe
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
      obtain ⟨r', m', hr⟩ := progress_slice (cellsEq_refl m) hpe
        ⟨fun k' hk' => by simp at hk'; subst hk'; simp [hdk], hpe.slice⟩
      obtain ⟨rfl, -⟩ := red_PE hpe hr
      exact ⟨_, _, _, .here, ⟨_, hpe⟩, hr⟩
  | @dload p sb t l cst fe ty cat loc k hv hk ih =>
    cases hdk : k.done with
    | none =>
      obtain ⟨r₀, x, r', hp, he₀, hr⟩ := ih hdk
      exact ⟨r₀, x, _, .kid (i := 0) rfl hp, he₀, hr⟩
    | some fp =>
      have hpe := PE.dload hv hk
      obtain ⟨r', m', hr⟩ := progress_slice (cellsEq_refl m) hpe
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
        obtain ⟨r', m', hr⟩ := progress_slice (cellsEq_refl m) hpe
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
      obtain ⟨r', m', hr⟩ := progress_slice (cellsEq_refl m) hpe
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
      obtain ⟨r', m', hr⟩ := progress_slice (cellsEq_refl m) hpe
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
        obtain ⟨r', m', hr⟩ := progress_slice (cellsEq_refl m) hpe
          ⟨fun k' hk' => by simp at hk'; rcases hk' with rfl | rfl <;> simp [hda, hdb], hpe.slice⟩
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

theorem PE.not_exprConflict {X : Ctx} {m : Mem} {e : Ast.Expr} {r : RExpr} (h : PE X m e r) : ¬ ExprConflict r := by
  rintro ⟨n, ty, kids, r', e', hp, hc⟩
  obtain ⟨e₀, he₀, -⟩ := plug_PE hp h
  obtain ⟨i, j, ki, kj, -, hi, hj, hcf⟩ := hc.of_unseq
  exact conflict_reads (he₀.kids_reads _ (List.mem_of_getElem? hi)) (he₀.kids_reads _ (List.mem_of_getElem? hj)) hcf

/-! ### No undefined behaviour -/

theorem cellsEq_revealMore {m m₁ : Mem} (h : Mem.RevealMore m m₁) : CellsEq m₁ m :=
  fun b => shapeOf_revealMore h b

/-- An access touches no volatile object when its lvalue names none
declared `volatile` and its block has no volatile bytes. -/
theorem not_volTouch {X : Ctx} {e : Option Ast.Expr} {blk : Block} {off n : Nat}
    (he : ∀ t v p loc, e.bind (namedObj X) = some (t, v, p, loc) → v = false) (hb : blk.volatile = []) :
    ¬ VolTouch X e blk off n := by
  unfold VolTouch
  split
  · rename_i t v p loc hn
    have hv := he t v p loc hn
    split
    · split
      · simp [hv, VolHitIn, hb]
      · simp [VolHit, hb]
    · simp [VolHit, hb]
  · simp [VolHit, hb]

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
theorem conv_facts {X : Ctx} {m : Mem} {k : ConvKind} {e₁ : Ast.Expr} {cst fe : Bool} {ty : QualType} {cat : ValueCat}
    {loc : SrcPos} (hk : intConvKind k = true) (hv : (pureVal X m (.mk (.conv k e₁ cst fe) ty cat loc)).isSome) :
    (∃ ie, e₁.ty.ty = .int ie) ∧ (∃ k₂, ty.ty = .int k₂) ∧ (pureVal X m e₁).isSome := by
  obtain ⟨v, hv⟩ := isSome_iff.mp hv
  obtain ⟨hte, k₂, x, htk, hx, -⟩ := pureVal_conv_inv hk hv
  obtain ⟨ie, hie, -, -⟩ := intTy_ty hte
  exact ⟨⟨ie, hie⟩, ⟨k₂, htk⟩, by simp [hx]⟩

/-- A partly evaluated operand with a value is no designator. -/
theorem PE.not_loc {X : Ctx} {m : Mem} {e : Ast.Expr} {p : Ptr} {fp : Footprint} (h : PE X m e (.loc p fp))
    (hv : (pureVal X m e).isSome) : False := by
  cases h <;> simp [pureVal] at hv

/-- The access a partly evaluated redex makes: a variable's cell, or an
integer read through a pointer. -/
theorem PE.accessed_eq {X : Ctx} {m : Mem} {e : Ast.Expr} {r : RExpr} (h : PE X m e r) {p : Ptr} {t : QualType}
    {e' : Option Ast.Expr} (ha : accessed r = some (p, t, e')) :
    (∃ rr ll b v, e' = some (.mk (.var rr) t .lvalue ll) ∧ p = .blk b 0 ∧ refBlock X rr = some b ∧
      readVal X m rr t = some v) ∨
    (∃ q sb ll b off n s al v, e' = some (.mk (.deref q sb) t .lvalue ll) ∧ p = .blk b off ∧
      volFree X (.mk (.deref q sb) t .lvalue ll) = true ∧ intTy t = true ∧
      accessOf X.L.target t = some (.int n s, al) ∧ cellValAt m b off n s al = some v) ∨
    (∃ rr ll b al q, e' = some (.mk (.var rr) t .lvalue ll) ∧ p = .blk b 0 ∧ refBlock X rr = some b ∧
      declVol X rr = false ∧ ptrTy t = true ∧ accessOf X.L.target t = some (.ptr, al) ∧
      ptrCellAt m b 0 al = some q) := by
  cases h with
  | pload hpv hk =>
    obtain ⟨q, hq⟩ := isSome_iff'.mp hpv
    obtain ⟨hpt, hdv, b', al, hb', hac, hc⟩ := readPtr_some (ptrVal_pload_inv hq)
    rcases hk.var_cases with rfl | ⟨b, hb, rfl⟩
    · simp [accessed] at ha
    · simp only [accessed, Option.some.injEq, Prod.mk.injEq] at ha
      obtain ⟨rfl, rfl, rfl⟩ := ha
      rw [hb] at hb'; cases hb'
      exact .inr (.inr ⟨_, _, _, al, q, rfl, rfl, hb, hdv, hpt, hac, hc⟩)
  | load hpv hk =>
    obtain ⟨v, hpv⟩ := isSome_iff.mp hpv
    rcases hk.var_cases with rfl | ⟨b, hb, rfl⟩
    · simp [accessed] at ha
    · simp only [accessed, Option.some.injEq, Prod.mk.injEq] at ha
      obtain ⟨rfl, rfl, rfl⟩ := ha
      exact .inl ⟨_, _, b, v, rfl, rfl, hb, hpv⟩
  | dload hv hk =>
    obtain ⟨v, hv⟩ := isSome_iff.mp hv
    obtain ⟨hit, hvf, b, off, n, s, al, hp, hac, hc⟩ := pureVal_dload_inv hv
    rcases hk.deref_cases with rfl | ⟨kp, rfl, -⟩ | ⟨q, fp, hq, hf, rfl⟩
    · simp [accessed] at ha
    · simp [accessed] at ha
    · rw [hp] at hq; cases hq
      simp only [accessed, Option.some.injEq, Prod.mk.injEq] at ha
      obtain ⟨rfl, rfl, rfl⟩ := ha
      exact .inr (.inl ⟨_, _, _, b, off, n, s, al, v, rfl, rfl, hvf, hit, hac, hc⟩)
  | @conv k _ _ _ _ _ _ _ hk₁ => revert ha hk₁; cases k <;> simp [accessed, intConvKind]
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
  | placed hrm hs hn => exact hn (progress_slice (cellsEq_revealMore hrm) h hs)
  | picked hrm hrc hpk hs hn =>
    obtain ⟨t, p, s, al, hrt, ha, hres⟩ := hrc
    cases h with
    | pload hv hk =>
      obtain ⟨q, hq⟩ := isSome_iff'.mp hv
      obtain ⟨-, -, -, al', -, hac, -⟩ := readPtr_some (ptrVal_pload_inv hq)
      rcases hk.var_cases with rfl | ⟨b'', hb'', rfl⟩
      · simp [readTarget] at hrt
      simp only [readTarget, Option.some.injEq, Prod.mk.injEq] at hrt
      obtain ⟨rfl, -⟩ := hrt
      simp [Ast.Expr.ty, hac] at ha
    | load hv hk =>
      obtain ⟨v, hv⟩ := isSome_iff.mp hv
      obtain ⟨-, -, b', n, s', al', hb', -, hc⟩ := readVal_some (show readVal _ _ _ _ = some v from hv)
      rcases hk.var_cases with rfl | ⟨b'', hb'', rfl⟩
      · simp [readTarget] at hrt
      rw [hb'] at hb''; cases hb''
      simp only [readTarget, Option.some.injEq, Prod.mk.injEq] at hrt
      obtain ⟨-, rfl⟩ := hrt
      obtain ⟨hbe, rfl⟩ := resolve_blk_inv (by simpa [Mem.norm] using hres)
      subst hbe
      rw [← cellVal_congr (shapeOf_revealMore hrm _)] at hc
      obtain ⟨blk, ints, hblk, hok, -, -⟩ := cellVal_some hc
      obtain ⟨x', hx'⟩ := cellVal_byte hc hblk hok.1
      cases hpk with
      | mk hb₀ _ _ hu => rw [hblk] at hb₀; cases hb₀; rw [hx'] at hu; cases hu
    | dload hv hk =>
      obtain ⟨v, hv⟩ := isSome_iff.mp hv
      obtain ⟨hit, hvf, b', off', n, s', al', hp, hac, hc⟩ := pureVal_dload_inv hv
      rcases hk.deref_cases with rfl | ⟨kp, rfl, -⟩ | ⟨q, fp, hq, hf, rfl⟩
      · simp [readTarget] at hrt
      · simp [readTarget] at hrt
      rw [hp] at hq; cases hq
      simp only [readTarget, Option.some.injEq, Prod.mk.injEq] at hrt
      obtain ⟨-, rfl⟩ := hrt
      obtain ⟨rfl, rfl⟩ := resolve_at_inv (by simpa [Mem.norm] using hres)
      rw [← cellValAt_congr (shapeOf_revealMore hrm _)] at hc
      obtain ⟨blk, ints, hblk, hok, -, -⟩ := cellValAt_some hc
      obtain ⟨x', hx'⟩ := cellValAt_byte hc hblk (i := 0) hok.1
      simp only [Nat.add_zero] at hx'
      cases hpk with
      | mk hb₀ _ _ hu => rw [hblk] at hb₀; cases hb₀; rw [hx'] at hu; cases hu
    | @conv k _ _ _ _ _ _ _ hk₁ => revert hrt hk₁; cases k <;> simp [readTarget, intConvKind]
    | _ => simp [readTarget] at hrt
  | volObj hacc htv hen hva hres hb hvt hs =>
    rcases h.accessed_eq hacc with ⟨rr, ll, b', v, rfl, rfl, hb', hrv⟩ |
      ⟨q, sb, ll, b', off', n, s, al, v, rfl, rfl, hvf, -, -, hc⟩ | ⟨rr, ll, b', al, q, rfl, rfl, hb', hdv, -, -, hc⟩
    rotate_left 2
    · obtain ⟨hbe, rfl⟩ := resolve_blk_inv (by simpa [Mem.norm] using hres)
      subst hbe
      exact not_volTouch (by simpa using namedObj_var hdv) (ptrCellAt_nonvol hc hb) hvt
    · obtain ⟨-, hdv, b'', n, s, al, hb'', -, hc⟩ := readVal_some hrv
      rw [hb'] at hb''; cases hb''
      obtain ⟨hbe, rfl⟩ := resolve_blk_inv (by simpa [Mem.norm] using hres)
      subst hbe
      exact not_volTouch (by simpa using namedObj_var hdv) (cellVal_nonvol hc hb) hvt
    · obtain ⟨rfl, rfl⟩ := resolve_at_inv (by simpa [Mem.norm] using hres)
      exact not_volTouch (by simpa using namedObj_volFree hvf) (cellValAt_nonvol hc hb) hvt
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
    | @conv k e₁ cst fe ty cat loc ke hk₁ hv =>
      obtain ⟨⟨ie, hie⟩, -, -⟩ := conv_facts hk₁ hv
      revert hn hk₁; cases k <;> simp [NullptrRedex, intConvKind]
    | dload hpv hk =>
      obtain ⟨hit, -⟩ := dload_facts hpv
      obtain ⟨_, htk, _⟩ := intTy_ty hit
      rcases hk.deref_cases with rfl | ⟨_, rfl, -⟩ | ⟨_, _, _, _, rfl⟩ <;> simp [NullptrRedex, Ast.Expr.ty, htk] at hn
    | _ => simp [NullptrRedex] at hn
  | bitField _ hb _ =>
    cases h with
    | load _ hk => cases hb; cases hk
    | pload _ hk => cases hb; cases hk
    | conv _ _ hk => cases hb; cases hk
    | dload _ hk => cases hb; cases hk
    | _ => cases hb
  | earlyRead hl => cases h <;> simp [compoundLhs] at hl
  | earlyVolObj hl => cases h <;> simp [compoundLhs] at hl
  | enumFlt hk hen =>
    cases h with
    | load => simp at hk
    | pload => simp at hk
    | decay => simp at hk
    | dload => simp at hk
    | conv hk₁ hv =>
      obtain ⟨⟨ie, hie⟩, ⟨k₂, htk⟩, -⟩ := conv_facts hk₁ hv
      simp [enumFltConvTys, hie, htk] at hen
  | volBitField hba =>
    cases h with
    | load _ hk => rcases hk.var_cases with rfl | ⟨_, _, rfl⟩ <;> simp [bfAccessed] at hba
    | pload _ hk => rcases hk.var_cases with rfl | ⟨_, _, rfl⟩ <;> simp [bfAccessed] at hba
    | dload _ hk => rcases hk.deref_cases with rfl | ⟨_, rfl, -⟩ | ⟨_, _, _, _, rfl⟩ <;> simp [bfAccessed] at hba
    | @conv k _ _ _ _ _ _ _ hk₁ => revert hba hk₁; cases k <;> simp [bfAccessed, intConvKind]
    | _ => simp [bfAccessed] at hba
  | volVa hva =>
    cases h with
    | load _ hk => rcases hk.var_cases with rfl | ⟨_, _, rfl⟩ <;> simp [vaAccessed] at hva
    | pload _ hk => rcases hk.var_cases with rfl | ⟨_, _, rfl⟩ <;> simp [vaAccessed] at hva
    | @conv k _ _ _ _ _ _ _ hk₁ => revert hva hk₁; cases k <;> simp [vaAccessed, intConvKind]
    | _ => simp [vaAccessed] at hva
  | volAgg hacc _ _ htc =>
    rcases h.accessed_eq hacc with ⟨rr, ll, b', v, rfl, rfl, hb', hrv⟩ | ⟨_, _, _, _, _, _, _, _, _, rfl, rfl, -, hit, -⟩ |
      ⟨_, _, _, _, _, rfl, rfl, -, -, hpt, -⟩
    rotate_left 2
    · obtain ⟨_, htq, _⟩ := ptrTy_ty hpt
      rw [htq] at htc; cases htc
    · obtain ⟨hit, -⟩ := readVal_some hrv
      obtain ⟨_, htk, _⟩ := intTy_ty hit
      rw [htk] at htc; cases htc
    · obtain ⟨_, htk, _⟩ := intTy_ty hit
      rw [htk] at htc; cases htc
  | ptrToIntRange =>
    cases h with
    | conv hk₁ => simp [intConvKind] at hk₁
  | _ => cases h <;> done

end VerifiedCC.Logic
