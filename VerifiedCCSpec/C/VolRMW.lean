/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.C.Expr

/-!
# Volatile read-modify-write: compound assignment and `++`/`--`

A compound assignment `l op= r` or an increment or decrement of a
volatile-qualified lvalue `l` reads the object once and writes it once
(C11 6.5.16.2p3: `l` is evaluated only once; 6.5.2.4p2, 6.5.3.1p2: `++l`
is `l += 1`). Both accesses are observable (5.1.2.3p6), so the step makes
two events, the read's and then the write's (docs/C-SEMANTICS.md,
*Multi-event steps*, *Volatile accesses*). Its `Step` rules are
`Step.volRMW` and `Step.volRMWUB`, which emit them through `State.emit`.
-/

namespace VerifiedCC.C

open LeanCFrontend LeanCFrontend.Ast

/-- A volatile read-modify-write with its operands evaluated: the
compound assignment, or the `++`/`--`, of a volatile-qualified lvalue
with an access (`accessOf`), the integer forms at the types
`Red.compound` and `Red.incDec` cover (an integer lvalue and computation
type), and the pointer forms, whatever the value of the right operand.
One with no step is undefined (`Step.volRMWUB`): so is one whose right
operand is indeterminate, as for the ordinary forms (`Step.exprUB`). A
compound assignment with a floating computation type, or a floating
`++`/`--`, of a volatile lvalue is none: it is outside the semantics (no
rule; `Red.fcompound` and `Red.fincDec` take only a non-volatile
lvalue). -/
def VolRMWRedex (T : Target) (es : Array EnumInfo) : RExpr → Prop
  | .op (.compoundAssign _ k l _ ct _ _ _) _ [.loc _ _, .val _ _]
  | .op (.incDec _ _ l k ct _) _ [.loc _ _] =>
      l.ty.quals.volatile = true ∧ (accessOf T es l.ty).isSome ∧ (arithIntOf k).isSome ∧
        (∃ kl, intKindIn es l.ty.ty = some kl) ∧ ∃ kc, ct.ty = .int kc
  | .op (.ptrCompoundAssign l ..) _ [.loc _ _, .val _ _] | .op (.ptrIncDec _ _ l _) _ [.loc _ _]
  | .op (.vmPtrCompoundAssign l ..) _ [.loc _ _, .val _ _, .val _ _]
  | .op (.vmPtrIncDec _ _ l _) _ [.loc _ _, .val _ _] =>
      l.ty.quals.volatile = true ∧ (accessOf T es l.ty).isSome
  | _ => False

/-- The lvalue a read-modify-write redex accesses: its type, and where
it designates. -/
def rmwTarget : RExpr → Option (QualType × Ptr)
  | .op (.compoundAssign _ _ l _ _ _ _ _) _ (.loc p _ :: _) | .op (.incDec _ _ l _ _ _) _ (.loc p _ :: _)
  | .op (.ptrCompoundAssign l ..) _ (.loc p _ :: _) | .op (.ptrIncDec _ _ l _) _ (.loc p _ :: _)
  | .op (.vmPtrCompoundAssign l ..) _ (.loc p _ :: _) | .op (.vmPtrIncDec _ _ l _) _ (.loc p _ :: _) => some (l.ty, p)
  | _ => none

/-- The read of a volatile read-modify-write, as `VolStep.load` makes
it: the load (`Mem.LoadV`), the block's address revealed, and the value
read as an ABI value (`VolAbi`); `ev` is its event. -/
inductive VolRMWRead (T : Target) (es : Array EnumInfo) : RExpr → Mem → Event → Prop
  | mk {r lt p m c al b off m₁ x m₂ base m₃ av} : rmwTarget r = some (lt, p) → accessOf T es lt = some (c, al) →
      m.LoadV c al p b off m₁ x → m₁.Reveal b m₂ base → VolAbi T es m₂ lt.ty x m₃ av →
      VolRMWRead T es r m (.vol false (base + off) av)

/-- The events a volatile read-modify-write that is undefined makes
before its undefined behaviour (`Step.volRMWUB`): the read's, if the
read can be made (the undefined part is then the arithmetic, the
conversion back, the store or the write's ABI value), and none if it
cannot. -/
def VolRMWReadEvs (T : Target) (es : Array EnumInfo) (r : RExpr) (m : Mem) (evs : List Event) : Prop :=
  (∃ ev, VolRMWRead T es r m ev ∧ evs = [ev]) ∨ ((¬ ∃ ev, VolRMWRead T es r m ev) ∧ evs = [])

/-- `e` with the redex `r` at one evaluable position replaced by `a`,
giving `ea`, and at the same position by `b`, giving `eb` (`Plug`, twice
at one position: `Step.volRMW` checks the expression after the read alone
at the position it steps). -/
inductive Plug2 : RExpr → RExpr → RExpr → RExpr → RExpr → RExpr → Prop
  | here {r a b} : Plug2 r r a a b b
  | kid {n ty kids i k r a ka b kb} : kids[i]? = some k → Plug2 k r a ka b kb →
      Plug2 (.op n ty kids) r a (.op n ty (kids.set i ka)) b (.op n ty (kids.set i kb))
  | seqd {n ty fp e r a ea b eb} : Plug2 e r a ea b eb → Plug2 (.seqd n ty fp e) r a (.seqd n ty fp ea) b (.seqd n ty fp eb)
  /-- Under a pending store, as `Plug.pend`: the expression evaluates on
  while the store is pending (`Red.defer`). -/
  | pend {st e r a ea b eb} : Plug2 e r a ea b eb → Plug2 (.pend st e) r a (.pend st ea) b (.pend st eb)

/-- The first replacement of a `Plug2` is a `Plug`. -/
theorem Plug2.plug {e r a ea b eb : RExpr} (h : Plug2 e r a ea b eb) : Plug e r a ea := by
  induction h with
  | here => exact .here
  | kid hk _ ih => exact .kid hk ih
  | seqd _ ih => exact .seqd ih
  | pend => exact .pend ‹Plug _ _ _ _›

/-- A read-modify-write's result after its read only: the footprint
without the write, its last access (`Step.volRMW`,
`Step.volRMWReadConflictUB`). -/
def rmwAfterRead : RExpr → RExpr
  | .val v fp => .val v fp.dropLast
  | r => r

/-- The step of a volatile read-modify-write: the read, as
`VolStep.load` makes it, the computation and the store, as `Red.compound`,
`Red.ptrCompound`, `Red.incDec` and `Red.ptrIncDec` make them, then the
write's ABI value, as `VolStep.store` has it. The events are the read's
and the write's, in that order, at the object's address (revealed by
the read). The value is the stored value (6.5.16p3), not read again
(GCC does not read it again either); for a postfix operator it is the
value read (6.5.2.4p2). The read and the write join the footprint, as
for the ordinary forms.

The right operand of a compound assignment is evaluated before the read
of `l` (the rule asks its value): C17 leaves the order of the two
unsequenced (6.5p2, 6.5.16.2p3: `l op= r` is `l = l op (r)` with `l`
evaluated once, whose read of `l` and evaluation of `r` are unsequenced),
and this is the order GCC makes, so a volatile `w` in `v += w` is read
before `v` (a model choice, docs/C-SEMANTICS.md, *Volatile
read-modify-write*). -/
inductive VolRMW (T : Target) (es : Array EnumInfo) (P : Program) : RExpr → Mem → List Event → RExpr → Mem → Prop
  | compound {o k l r ct tc fc fe ty p y f₁ f₂ m c al b off m₁ x base m₂ m₃ av₁ a m₄ s w z z' m₅ m₆ m₇ av₂} :
      l.ty.quals.volatile = true → accessOf T es l.ty = some (c, al) →
      CompoundNoConflict f₁ ⟨false, b, off, c.size, false, false, MemberRepr m b off l, touchKindAt m b off c l⟩ f₂ →
      m.LoadV c al p b off m₁ x → m₁.Reveal b m₂ base → VolAbi T es m₂ l.ty.ty x m₃ av₁ →
      Conv T P m₃ tc l.ty.ty ct.ty x m₄ (.int a) → arithIntOf k = some (s, w) → intArith o s w a y = some z →
      Conv T P m₄ fc ct.ty l.ty.ty (.int z) m₅ z' → m₅.Store c al p z' b off m₆ →
      ¬ WriteClash (f₁ ++ f₂) ⟨true, b, off, c.size, false, false, MemberRepr m b off l, touchKindAt m b off c l⟩ → VolAbi T es m₆ l.ty.ty z' m₇ av₂ →
      VolRMW T es P (.op (.compoundAssign o k l r ct tc fc fe) ty [.loc p f₁, .val (.int y) f₂]) m
        [.vol false (base + off) av₁, .vol true (base + off) av₂]
        (.val z' (f₁ ++ f₂ ++ [⟨false, b, off, c.size, false, false, MemberRepr m b off l, touchKindAt m b off c l⟩, ⟨true, b, off, c.size, false, false, MemberRepr m b off l, touchKindAt m b off c l⟩])) m₇
  | ptrCompound {l i sub ty p n f₁ f₂ m al b off m₁ q base m₂ m₃ av₁ q' m₄ m₅ av₂} {sz : Nat} :
      l.ty.quals.volatile = true → accessOf T es l.ty = some (.ptr, al) →
      CompoundNoConflict f₁ ⟨false, b, off, 8, false, false, MemberRepr m b off l, touchKindAt m b off .ptr l⟩ f₂ →
      m.LoadV .ptr al p b off m₁ (.ptr q) → m₁.Reveal b m₂ base → VolAbi T es m₂ l.ty.ty (.ptr q) m₃ av₁ →
      m₃.PtrAdd (m₃.norm q) ((if sub then -n else n) * sz) q' →
      (m₃.commitAdd q ((if sub then -n else n) * sz)).Store .ptr al p (.ptr q') b off m₄ →
      ¬ WriteClash (f₁ ++ f₂) ⟨true, b, off, 8, false, false, MemberRepr m b off l, touchKindAt m b off .ptr l⟩ → VolAbi T es m₄ l.ty.ty (.ptr q') m₅ av₂ →
      VolRMW T es P (.op (.ptrCompoundAssign l i sz sub) ty [.loc p f₁, .val (.int n) f₂]) m
        [.vol false (base + off) av₁, .vol true (base + off) av₂]
        (.val (.ptr q') (f₁ ++ f₂ ++ [⟨false, b, off, 8, false, false, MemberRepr m b off l, touchKindAt m b off .ptr l⟩, ⟨true, b, off, 8, false, false, MemberRepr m b off l, touchKindAt m b off .ptr l⟩])) m₅
  | incDec {pre inc l k ct fe ty p fp m c al b off m₁ x base m₂ m₃ av₁ kl kc s w r m₄ m₅ av₂} :
      l.ty.quals.volatile = true → accessOf T es l.ty = some (c, al) → intKindIn es l.ty.ty = some kl → ct.ty = .int kc →
      arithIntOf k = some (s, w) →
      m.LoadV c al p b off m₁ (.int x) → m₁.Reveal b m₂ base → VolAbi T es m₂ l.ty.ty (.int x) m₃ av₁ →
      intArith (if inc then .add else .sub) s w (convInt T kc x) 1 = some r →
      m₃.Store c al p (.int (convInt T kl r)) b off m₄ → ¬ WriteClash fp ⟨true, b, off, c.size, false, false, MemberRepr m b off l, touchKindAt m b off c l⟩ →
      VolAbi T es m₄ l.ty.ty (.int (convInt T kl r)) m₅ av₂ →
      VolRMW T es P (.op (.incDec pre inc l k ct fe) ty [.loc p fp]) m
        [.vol false (base + off) av₁, .vol true (base + off) av₂]
        (.val (.int (if pre then convInt T kl r else x))
          (fp ++ [⟨false, b, off, c.size, false, false, MemberRepr m b off l, touchKindAt m b off c l⟩, ⟨true, b, off, c.size, false, false, MemberRepr m b off l, touchKindAt m b off c l⟩])) m₅
  | ptrIncDec {pre inc l ty p fp m al b off m₁ q base m₂ m₃ av₁ q' m₄ m₅ av₂} {sz : Nat} :
      l.ty.quals.volatile = true → accessOf T es l.ty = some (.ptr, al) →
      m.LoadV .ptr al p b off m₁ (.ptr q) → m₁.Reveal b m₂ base → VolAbi T es m₂ l.ty.ty (.ptr q) m₃ av₁ →
      m₃.PtrAdd (m₃.norm q) ((if inc then 1 else -1) * sz) q' →
      (m₃.commitAdd q ((if inc then 1 else -1) * sz)).Store .ptr al p (.ptr q') b off m₄ →
      ¬ WriteClash fp ⟨true, b, off, 8, false, false, MemberRepr m b off l, touchKindAt m b off .ptr l⟩ → VolAbi T es m₄ l.ty.ty (.ptr q') m₅ av₂ →
      VolRMW T es P (.op (.ptrIncDec pre inc l sz) ty [.loc p fp]) m
        [.vol false (base + off) av₁, .vol true (base + off) av₂]
        (.val (.ptr (if pre then q' else q)) (fp ++ [⟨false, b, off, 8, false, false, MemberRepr m b off l, touchKindAt m b off .ptr l⟩, ⟨true, b, off, 8, false, false, MemberRepr m b off l, touchKindAt m b off .ptr l⟩])) m₅
  /-- As `ptrCompound`, on a pointer to a variable length array, scaled by
  the element size computed at run time (`Red.vmPtrCompound`). -/
  | vmPtrCompound {l i e sub ty p n sz f₁ f₂ f₃ m al b off m₁ q base m₂ m₃ av₁ q' m₄ m₅ av₂} :
      l.ty.quals.volatile = true → accessOf T es l.ty = some (.ptr, al) →
      CompoundNoConflict f₁ ⟨false, b, off, 8, false, false, MemberRepr m b off l, touchKindAt m b off .ptr l⟩ f₂ →
      m.LoadV .ptr al p b off m₁ (.ptr q) → m₁.Reveal b m₂ base → VolAbi T es m₂ l.ty.ty (.ptr q) m₃ av₁ →
      m₃.PtrAdd (m₃.norm q) ((if sub then -n else n) * sz) q' →
      (m₃.commitAdd q ((if sub then -n else n) * sz)).Store .ptr al p (.ptr q') b off m₄ →
      ¬ WriteClash (f₁ ++ f₂ ++ f₃) ⟨true, b, off, 8, false, false, MemberRepr m b off l, touchKindAt m b off .ptr l⟩ → VolAbi T es m₄ l.ty.ty (.ptr q') m₅ av₂ →
      VolRMW T es P (.op (.vmPtrCompoundAssign l i e sub) ty [.loc p f₁, .val (.int n) f₂, .val (.int sz) f₃]) m
        [.vol false (base + off) av₁, .vol true (base + off) av₂]
        (.val (.ptr q') (f₁ ++ f₂ ++ f₃ ++ [⟨false, b, off, 8, false, false, MemberRepr m b off l, touchKindAt m b off .ptr l⟩, ⟨true, b, off, 8, false, false, MemberRepr m b off l, touchKindAt m b off .ptr l⟩])) m₅
  /-- As `ptrIncDec`, on a pointer to a variable length array
  (`Red.vmPtrIncDec`). -/
  | vmPtrIncDec {pre inc l e ty p sz fp f₃ m al b off m₁ q base m₂ m₃ av₁ q' m₄ m₅ av₂} :
      l.ty.quals.volatile = true → accessOf T es l.ty = some (.ptr, al) →
      m.LoadV .ptr al p b off m₁ (.ptr q) → m₁.Reveal b m₂ base → VolAbi T es m₂ l.ty.ty (.ptr q) m₃ av₁ →
      m₃.PtrAdd (m₃.norm q) ((if inc then 1 else -1) * sz) q' →
      (m₃.commitAdd q ((if inc then 1 else -1) * sz)).Store .ptr al p (.ptr q') b off m₄ →
      ¬ WriteClash (fp ++ f₃) ⟨true, b, off, 8, false, false, MemberRepr m b off l, touchKindAt m b off .ptr l⟩ → VolAbi T es m₄ l.ty.ty (.ptr q') m₅ av₂ →
      VolRMW T es P (.op (.vmPtrIncDec pre inc l e) ty [.loc p fp, .val (.int sz) f₃]) m
        [.vol false (base + off) av₁, .vol true (base + off) av₂]
        (.val (.ptr (if pre then q' else q)) (fp ++ f₃ ++ [⟨false, b, off, 8, false, false, MemberRepr m b off l, touchKindAt m b off .ptr l⟩, ⟨true, b, off, 8, false, false, MemberRepr m b off l, touchKindAt m b off .ptr l⟩])) m₅

end VerifiedCC.C
