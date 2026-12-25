/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.CStep.LoadV

/-!
# The C-side fact the combined load-and-compute steps need

`Red.compound`, `Red.ptrCompound`, `Red.incDec` and `Red.ptrIncDec`, and
the floating `Red.fcompound` and `Red.fincDec`, load and compute in one
step, choosing the load's reveal existentially; the
lowered code loads first, choosing the placement then, and computes
afterwards. `Lower.correct` needs: if *some* result of the load leaves
the rest of the step impossible, the redex is undefined
(`docs/design/COMPILER-ARCH.md`, *Open points*). The PR 10 round-3 C
semantics has `RedUB.placed` with that effect: `CombinedLoadUB` states
the fact, for redexes of the slice in a memory satisfying the invariant
(`MInv`) whose live objects have positive sizes (`ObjPos`, so that the
load's provenance is unique once its addresses are fixed), and
`combinedLoadUB` (`Proof/CStep/Placed.lean`) proves it from
`RedUB.placed`, and, where the load is a character read's pick, from
`RedUB.picked` (`fixed_redUB`).

`…Tail` is the part of each rule after its `Load` (`LoadV`, for the
rules whose read may be a character's pick, `RedUB.picked`), as in
`C/Expr.lean`.

Owner: lane A (`Lower.correct`).
-/

namespace VerifiedCC.Proof.CStep

open VerifiedCC.C LeanCFrontend LeanCFrontend.Ast

/-- The rest of `Red.compound` after the load of `x` into `m₁`. -/
def CompoundTail (X : Ctx) (o : ArithOp) (k : ArithKind) (l : Ast.Expr) (ct : QualType) (tc fc : ConvKind) (p : Ptr) (y : Int)
    (f₁ f₂ : Footprint) (c : Chunk) (al b off : Nat) (m m₁ : Mem) (x : Val) : Prop :=
  ∃ m₂ a s w z m₃ z' m₄, Conv X.L.target (X.L.prog X.act.unit) m₁ tc l.ty.ty ct.ty x m₂ (.int a) ∧ arithIntOf k = some (s, w) ∧
    intArith o s w a y = some z ∧ Conv X.L.target (X.L.prog X.act.unit) m₂ fc ct.ty l.ty.ty (.int z) m₃ z' ∧
    m₃.Store c al p z' b off m₄ ∧ ¬ WriteClash (f₁ ++ f₂) ⟨true, b, off, c.size, false, false, MemberRepr m b off l, C.touchKindAt m b off c l⟩

/-- The rest of `Red.ptrCompound` after the load of `x` into `m₁`. -/
def PtrCompoundTail (r : Bool) (kd : TouchKind) (sz : Nat) (sub : Bool) (p : Ptr) (n : Int) (f₁ f₂ : Footprint) (al b off : Nat) (m₁ : Mem)
    (x : Val) : Prop :=
  ∃ q q' m₂, x = .ptr q ∧ m₁.PtrAdd (m₁.norm q) ((if sub then -n else n) * sz) q' ∧
    (m₁.commitAdd q ((if sub then -n else n) * sz)).Store .ptr al p (.ptr q') b off m₂ ∧
    ¬ WriteClash (f₁ ++ f₂) ⟨true, b, off, 8, false, false, r, kd⟩

/-- The rest of `Red.incDec` after the load of `x` into `m₁`. -/
def IncDecTail (X : Ctx) (inc : Bool) (l : Ast.Expr) (k : ArithKind) (ct : QualType) (p : Ptr) (fp : Footprint)
    (c : Chunk) (al b off : Nat) (m m₁ : Mem) (x : Val) : Prop :=
  ∃ kl kc s w xi r m₂, intKindIn (X.L.enums X.act.unit) l.ty.ty = some kl ∧ ct.ty = .int kc ∧ arithIntOf k = some (s, w) ∧ x = .int xi ∧
    intArith (if inc then .add else .sub) s w (convInt X.L.target kc xi) 1 = some r ∧
    m₁.Store c al p (.int (convInt X.L.target kl r)) b off m₂ ∧ ¬ WriteClash fp ⟨true, b, off, c.size, false, false, MemberRepr m b off l, C.touchKindAt m b off c l⟩

/-- The rest of `Red.ptrIncDec` after the load of `x` into `m₁`. -/
def PtrIncDecTail (r : Bool) (kd : TouchKind) (inc : Bool) (sz : Nat) (p : Ptr) (fp : Footprint) (al b off : Nat) (m₁ : Mem) (x : Val) : Prop :=
  ∃ q q' m₂, x = .ptr q ∧ m₁.PtrAdd (m₁.norm q) ((if inc then 1 else -1) * sz) q' ∧
    (m₁.commitAdd q ((if inc then 1 else -1) * sz)).Store .ptr al p (.ptr q') b off m₂ ∧
    ¬ WriteClash fp ⟨true, b, off, 8, false, false, r, kd⟩

/-- The rest of `Red.vmPtrCompound` and `Red.vmPtrIncDec` after the load
of `x` (`m₁` is the memory after that load; VLA PR 2c-ii-b): the
pointer arithmetic by the displacement `k`, the element size computed at
run time already in it, and the store. -/
def VmPtrTail (r : Bool) (kd : TouchKind) (k : Int) (p : Ptr) (fp : Footprint) (al b off : Nat) (m₁ : Mem)
    (x : Val) : Prop :=
  ∃ q q' m₂, x = .ptr q ∧ m₁.PtrAdd (m₁.norm q) k q' ∧ (m₁.commitAdd q k).Store .ptr al p (.ptr q') b off m₂ ∧
    ¬ WriteClash fp ⟨true, b, off, 8, false, false, r, kd⟩

/-- The rest of `Red.fcompound` after the load of `x` into `m₁`. -/
def FCompoundTail (X : Ctx) (o : ArithOp) (k : ArithKind) (l : Ast.Expr) (ct : QualType) (tc fc : ConvKind) (p : Ptr)
    (y : Val) (f₁ f₂ : Footprint) (c : Chunk) (al b off : Nat) (m m₁ : Mem) (x : Val) : Prop :=
  ∃ m₂ a f z m₃ z' m₄, Conv X.L.target (X.L.prog X.act.unit) m₁ tc l.ty.ty ct.ty x m₂ a ∧ arithFltOf X.L.target k = some f ∧
    FltArith f o a y z ∧ Conv X.L.target (X.L.prog X.act.unit) m₂ (fltBack fc l.ty.ty) ct.ty l.ty.ty z m₃ z' ∧
    m₃.Store c al p z' b off m₄ ∧ ¬ WriteClash (f₁ ++ f₂) ⟨true, b, off, c.size, false, false, MemberRepr m b off l, touchKindAt m b off c l⟩

/-- The rest of `Red.fincDec` after the load of `x` into `m₁`. -/
def FIncDecTail (X : Ctx) (inc : Bool) (l : Ast.Expr) (k : ArithKind) (p : Ptr) (fp : Footprint) (c : Chunk)
    (al b off : Nat) (m m₁ : Mem) (x : Val) : Prop :=
  ∃ f r m₂, arithFltOf X.L.target k = some f ∧ FltArith f (if inc then .add else .sub) x (fltOne f) r ∧
    m₁.Store c al p r b off m₂ ∧ ¬ WriteClash fp ⟨true, b, off, c.size, false, false, MemberRepr m b off l, touchKindAt m b off c l⟩

/-- Every live object has a positive size. Then an integer read as a
pointer has one provenance (`Mem.IntToPtr`): with a zero-size object,
three exposed objects may meet at one address, and `IntToPtr.two` may
pick any two of them. -/
def ObjPos (m : Mem) : Prop := ∀ b blk, m.blocks b = some blk → blk.alive = true → blk.isObject = true → 0 < blk.size

/-- **The fact for combined steps**: each combined load-and-compute
redex of the slice whose other premises hold is undefined if some result
of its load has no completion, in a memory satisfying the invariant
whose live objects have positive sizes. Proved from `RedUB.placed`
(`combinedLoadUB`). -/
structure CombinedLoadUB (X : Ctx) : Prop where
  compound {o k l r ct tc fc fe ty p y f₁ f₂ m c al b off m₁ x} : MInv m → ObjPos m → l.ty.quals.volatile = false →
    accessOf X.L.target (X.L.enums X.act.unit) l.ty = some (c, al) → (arithIntOf k).isSome → (∃ kl, intKindIn (X.L.enums X.act.unit) l.ty.ty = some kl) →
    (∃ kc, ct.ty = .int kc) → CompoundNoConflict f₁ ⟨false, b, off, c.size, false, false, MemberRepr m b off l, C.touchKindAt m b off c l⟩ f₂ →
    m.LoadV c al p b off m₁ x → ¬ CompoundTail X o k l ct tc fc p y f₁ f₂ c al b off m m₁ x →
    RedWrong X (.op (.compoundAssign o k l r ct tc fc fe) ty [.loc p f₁, .val (.int y) f₂]) m
  ptrCompound {l i sz sub ty p n f₁ f₂ m al b off m₁ x} : MInv m → ObjPos m → l.ty.quals.volatile = false →
    accessOf X.L.target (X.L.enums X.act.unit) l.ty = some (.ptr, al) → CompoundNoConflict f₁ ⟨false, b, off, 8, false, false, MemberRepr m b off l, touchKindAt m b off .ptr l⟩ f₂ →
    m.LoadV .ptr al p b off m₁ x → ¬ PtrCompoundTail (MemberRepr m b off l) (touchKindAt m b off .ptr l) sz sub p n f₁ f₂ al b off m₁ x →
    RedWrong X (.op (.ptrCompoundAssign l i sz sub) ty [.loc p f₁, .val (.int n) f₂]) m
  incDec {pre inc l k ct fe ty p fp m c al b off m₁ x} : MInv m → ObjPos m → l.ty.quals.volatile = false →
    accessOf X.L.target (X.L.enums X.act.unit) l.ty = some (c, al) → (arithIntOf k).isSome → (∃ kl, intKindIn (X.L.enums X.act.unit) l.ty.ty = some kl) →
    (∃ kc, ct.ty = .int kc) → m.LoadV c al p b off m₁ x →
    ¬ IncDecTail X inc l k ct p fp c al b off m m₁ x →
    RedWrong X (.op (.incDec pre inc l k ct fe) ty [.loc p fp]) m
  /-- `+=`/`-=` on a pointer to a variable length array, its element size
  computed (`Red.vmPtrCompound`; VLA PR 2c-ii-b). -/
  vmPtrCompound {l i e sub ty p n sz f₁ f₂ f₃ m al b off m₁ x} : MInv m → ObjPos m → l.ty.quals.volatile = false →
    accessOf X.L.target (X.L.enums X.act.unit) l.ty = some (.ptr, al) → CompoundNoConflict f₁ ⟨false, b, off, 8, false, false, MemberRepr m b off l, touchKindAt m b off .ptr l⟩ f₂ →
    m.LoadV .ptr al p b off m₁ x →
    ¬ VmPtrTail (MemberRepr m b off l) (touchKindAt m b off .ptr l) ((if sub then -n else n) * sz) p (f₁ ++ f₂ ++ f₃) al b off m₁ x →
    RedWrong X (.op (.vmPtrCompoundAssign l i e sub) ty [.loc p f₁, .val (.int n) f₂, .val (.int sz) f₃]) m
  /-- `++`/`--` on a pointer to a variable length array, its element size
  computed (`Red.vmPtrIncDec`; VLA PR 2c-ii-b). -/
  vmPtrIncDec {pre inc l e ty p sz fp f₃ m al b off m₁ x} : MInv m → ObjPos m → l.ty.quals.volatile = false →
    accessOf X.L.target (X.L.enums X.act.unit) l.ty = some (.ptr, al) → m.LoadV .ptr al p b off m₁ x →
    ¬ VmPtrTail (MemberRepr m b off l) (touchKindAt m b off .ptr l) ((if inc then 1 else -1) * sz) p (fp ++ f₃) al b off m₁ x →
    RedWrong X (.op (.vmPtrIncDec pre inc l e) ty [.loc p fp, .val (.int sz) f₃]) m
  ptrIncDec {pre inc l sz ty p fp m al b off m₁ x} : MInv m → ObjPos m → l.ty.quals.volatile = false →
    accessOf X.L.target (X.L.enums X.act.unit) l.ty = some (.ptr, al) → m.LoadV .ptr al p b off m₁ x →
    ¬ PtrIncDecTail (MemberRepr m b off l) (touchKindAt m b off .ptr l) inc sz p fp al b off m₁ x →
    RedWrong X (.op (.ptrIncDec pre inc l sz) ty [.loc p fp]) m
  /-- The floating compound assignment (`Red.fcompound`). -/
  fcompound {o k l r ct tc fc fe ty p y f₁ f₂ m c al b off m₁ x} : MInv m → ObjPos m → l.ty.quals.volatile = false →
    accessOf X.L.target (X.L.enums X.act.unit) l.ty = some (c, al) → FltCompoundInSlice X.L.target (X.L.enums X.act.unit) o k l.ty.ty ct.ty tc fc →
    CompoundNoConflict f₁ ⟨false, b, off, c.size, false, false, MemberRepr m b off l, touchKindAt m b off c l⟩ f₂ →
    m.LoadV c al p b off m₁ x → ¬ FCompoundTail X o k l ct tc fc p y f₁ f₂ c al b off m m₁ x →
    RedWrong X (.op (.compoundAssign o k l r ct tc fc fe) ty [.loc p f₁, .val y f₂]) m
  /-- Floating `++`/`--` (`Red.fincDec`). -/
  fincDec {pre inc l k ct fe ty p fp m c al b off m₁ x} : MInv m → ObjPos m → l.ty.quals.volatile = false →
    accessOf X.L.target (X.L.enums X.act.unit) l.ty = some (c, al) → FltIncDecInSlice X.L.target k l.ty.ty ct.ty →
    m.LoadV c al p b off m₁ x → ¬ FIncDecTail X inc l k p fp c al b off m m₁ x →
    RedWrong X (.op (.incDec pre inc l k ct fe) ty [.loc p fp]) m

end VerifiedCC.Proof.CStep
