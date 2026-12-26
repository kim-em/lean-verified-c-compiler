/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.CombinedPtr
import VerifiedCC.Proof.Lower.CatchUp

/-!
# The combined VLA pointer updates, between the lowered load and store

Milestone 9, PR 2c-ii-b (docs/design/VLA.md, section 10): `Red.vmPtrCompound`
(`p += n`, `p -= n` on a pointer to a variable length array) and
`Red.vmPtrIncDec` (`p++`, `--p`, ...) load a pointer, add a displacement
scaled by the element size computed at run time, and store, in one C
step. Their lowering is a `load` into temporary `n`, a `ptrAddDyn` into
`n + 1` and a `store` (`MRAt.vmPtrCompoundSz`, `MRAt.vmPtrIncDecSz`). As
for the fixed-stride forms (`CombinedPtr.lean`), C has not stepped
between the lowered load and the lowered store. The lemmas, after the
lowered load of `x` (C's `Mem.LoadV` of the same read):

* the lowered `ptrAddDyn` is C's pointer arithmetic by the same
  displacement, with the same commitment of an ambiguous pointer
  (`vmPtrAddDyn_inv`), and the lowered `store` is C's store of the result
  (`vmStore_inv`);
* the lowered `store` ends the C step (`vmPtrCompound_red`,
  `vmPtrIncDec_red`), or the redex is undefined (`CombinedLoadUB`'s vm
  cases: the store would clash with the operands' accesses, C17 6.5p2);
* where the lowered `ptrAddDyn` or `store` has no step, the load's
  result has no completion (`vmPtrAddDyn_noTail`, `vmStore_noTail`), so
  the redex is undefined (`vmPtrCompound_wrong`, `vmPtrIncDec_wrong`;
  C17 6.5.6p8 for a displacement outside the object, 6.7.3p6 for a
  store that fails, 6.5p2 for a store clashing with an operand's write);
* `+=`/`-=` with conflicting accesses is undefined
  (`vmPtrCompound_conflict`, C17 6.5p2): either check of
  `CompoundNoConflict` failing, the operands' accesses among themselves
  or the compound read of `l` against a write settled by a call.

The displacement is that of C exactly: `ptrAddDyn` multiplies the index
at its own type by the stride's `size_t` value, as `Red.vmPtrCompound`
does (no `ptrdiff_t` conversion stage, unlike `PtrStage`).

Owner: the VLA lane (2c-ii-b).
-/

namespace VerifiedCC.Proof.Lower

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.IR VerifiedCC.Compile VerifiedCC.Compile.Lower
open VerifiedCC.Proof.CStep

section Steps
variable {G : Cfg.Ctx}

/-- **The lowered `ptrAddDyn` after the load** of `x` into temporary `n`:
`x` is a pointer `q`, and the step is C's pointer arithmetic from `q` by
the displacement, its result in temporary `n'`, the memory with `q`
committed (`Mem.commitAdd`). -/
theorem vmPtrAddDyn_inv {ρ₁ ρ₂ : Cfg.Temps} {m₁ m₂ : C.Mem} {n n' : Nat} {w : Bits} {s : Bool}
    {ei : Expr (.int w s)} {es : Expr .size} {sub : Bool} {x : C.Val} {y sz : Int}
    (hx : (Expr.temp (⟨n⟩ : Temp .ptr)).eval G ρ₁ = some x) (hy : ei.eval G ρ₁ = some (.int y))
    (hz : es.eval G ρ₁ = some (.int sz))
    (h : InstrStep G ρ₁ (.ptrAddDyn ⟨n'⟩ (.temp ⟨n⟩) ei sub es) m₁ ρ₂ m₂) :
    ∃ q q', x = .ptr q ∧ m₁.PtrAdd (m₁.norm q) ((if sub then -y else y) * sz) q' ∧
      ρ₂ = ρ₁.set ⟨.ptr, ⟨n'⟩⟩ (.ptr q') ∧ m₂ = m₁.commitAdd q ((if sub then -y else y) * sz) := by
  cases h with
  | ptrAddDyn hp hk hst hadd =>
    rw [hx] at hp; cases hp
    rw [hy] at hk; cases hk
    rw [hz] at hst; cases hst
    exact ⟨_, _, rfl, hadd, rfl, rfl⟩

/-- **A lowered `ptrAddDyn` with no step**, given that its operands
evaluate (`hx`, `hy`, `hz`): C's pointer arithmetic from the loaded
pointer by the displacement has no result. -/
theorem vmPtrAddDyn_noTail {ρ₁ : Cfg.Temps} {m₁ : C.Mem} {n n' : Nat} {w : Bits} {s : Bool}
    {ei : Expr (.int w s)} {es : Expr .size} {sub : Bool} {q : C.Ptr} {y sz : Int}
    (hx : (Expr.temp (⟨n⟩ : Temp .ptr)).eval G ρ₁ = some (.ptr q)) (hy : ei.eval G ρ₁ = some (.int y))
    (hz : es.eval G ρ₁ = some (.int sz))
    (hn : ¬ ∃ ρ₂ m₂, InstrStep G ρ₁ (.ptrAddDyn ⟨n'⟩ (.temp ⟨n⟩) ei sub es) m₁ ρ₂ m₂) (q' : C.Ptr) :
    ¬ m₁.PtrAdd (m₁.norm q) ((if sub then -y else y) * sz) q' :=
  fun hadd => hn ⟨_, _, .ptrAddDyn hx hy hz hadd⟩

/-- **The lowered `store` of the result**: C's store of the pointer at the
designator's address. -/
theorem vmStore_inv {ρ₂ ρ₃ : Cfg.Temps} {m₂ m₃ : C.Mem} {a : Expr .ptr} {n' al : Nat} {p q' : C.Ptr}
    (ha : a.eval G ρ₂ = some (.ptr p)) (hx : (Expr.temp (⟨n'⟩ : Temp .ptr)).eval G ρ₂ = some (.ptr q'))
    (h : InstrStep G ρ₂ (.store a (.temp (⟨n'⟩ : Temp .ptr)) al) m₂ ρ₃ m₃) :
    ρ₃ = ρ₂ ∧ ∃ b off, m₂.Store .ptr al p (.ptr q') b off m₃ := by
  cases h with
  | store hp he hst _ =>
    rw [ha] at hp; cases hp
    rw [hx] at he; cases he
    exact ⟨rfl, _, _, hst⟩

/-- **A lowered `store` with no step**, given that the operands evaluate
(`ha`, `hx`) and the target's bytes have no volatile hit (`hnv`): C's
store of the result has none. -/
theorem vmStore_noTail {ρ₂ : Cfg.Temps} {m₂ : C.Mem} {a : Expr .ptr} {n' al : Nat} {p q' : C.Ptr}
    {b off : Nat} {m₃ : C.Mem}
    (ha : a.eval G ρ₂ = some (.ptr p)) (hx : (Expr.temp (⟨n'⟩ : Temp .ptr)).eval G ρ₂ = some (.ptr q'))
    (hn : ¬ ∃ ρ₃ m₃, InstrStep G ρ₂ (.store a (.temp (⟨n'⟩ : Temp .ptr)) al) m₂ ρ₃ m₃)
    (hnv : IR.NoVolHit m₂ b off C.Chunk.ptr.size) : ¬ m₂.Store .ptr al p (.ptr q') b off m₃ :=
  fun hst => hn ⟨_, _, .store ha hx hst hnv⟩

/-- The lowered `++`/`--`'s displacement is C's. -/
theorem incDec_disp (inc : Bool) (sz : Int) :
    (if (!inc) = true then -1 else 1) * sz = (if inc then 1 else -1) * sz := by
  cases inc <;> rfl

end Steps

section Redexes
variable {L : C.Linked} {A : C.Act} {T : Target} {m m₁ m₂ : C.Mem} {l i e : Ast.Expr} {sub pre inc : Bool}
  {ty : QualType} {p q q' : C.Ptr} {y sz : Int} {f₁ f₂ f₃ fp : C.Footprint} {al b off b' off' : Nat}

/-- The redex of `l += i`, `l -= i` on a pointer to a variable length
array, its element size computed. -/
abbrev vmCompRedex (l i e : Ast.Expr) (sub : Bool) (ty : QualType) (p : C.Ptr) (f₁ : C.Footprint) (y : Int)
    (f₂ : C.Footprint) (sz : Int) (f₃ : C.Footprint) : C.RExpr :=
  .op (.vmPtrCompoundAssign l i e sub) ty [.loc p f₁, .val (.int y) f₂, .val (.int sz) f₃]

/-- The redex of `++`/`--` on a pointer to a variable length array, its
element size computed. -/
abbrev vmIncRedex (pre inc : Bool) (l e : Ast.Expr) (ty : QualType) (p : C.Ptr) (fp : C.Footprint) (sz : Int)
    (f₃ : C.Footprint) : C.RExpr :=
  .op (.vmPtrIncDec pre inc l e) ty [.loc p fp, .val (.int sz) f₃]

/-- **`l += i` on a pointer to a VLA with conflicting accesses**:
undefined (C17 6.5p2). `CompoundNoConflict` failing covers both of its
checks, the operands' accesses among themselves and the compound read of
`l` against a write settled by a call. -/
theorem vmPtrCompound_conflict {es : Array LeanCFrontend.Ast.EnumInfo} {x : C.Val} (hT : L.target = T)
    (hE : L.enums A.unit = es) (hv : l.ty.quals.volatile = false)
    (hacc : C.accessOf T es l.ty = some (.ptr, al)) (hl : m.LoadV .ptr al p b off m₁ x)
    (hnc : ¬ C.CompoundNoConflict f₁ ⟨false, b, off, 8, false, false, C.MemberRepr m b off l, C.touchKindAt m b off .ptr l⟩ f₂) :
    C.RedWrong ⟨L, A⟩ (vmCompRedex l i e sub ty p f₁ y f₂ sz f₃) m := by
  subst hT hE
  refine .inl ⟨⟨fun k hk => ?_, hv, by rw [hacc]; rfl⟩, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl <;> rfl
  · refine Red.noStep_of_imm' (by simp [C.RExpr.done]) fun r' m' hr hnp => ?_
    cases hr with
    | defer => exact hnp _ _ rfl
    | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
    | vmPtrCompound _ hacc' hnc' hl' =>
      obtain ⟨rfl, rfl⟩ := loadV_resolve hl hl'
      exact hnc hnc'

/-- **`l += i` on a pointer to a VLA is undefined** if the load's result
has no completion (C17 6.5.6p8, 6.7.3p6, or 6.5p2 for a store clashing
with an operand's write). -/
theorem vmPtrCompound_wrong {es : Array LeanCFrontend.Ast.EnumInfo} {x : C.Val} (hT : L.target = T)
    (hE : L.enums A.unit = es) (hw : C.MInv m) (hpos : ObjPos m) (hv : l.ty.quals.volatile = false)
    (hacc : C.accessOf T es l.ty = some (.ptr, al))
    (hnc : C.CompoundNoConflict f₁ ⟨false, b, off, 8, false, false, C.MemberRepr m b off l, C.touchKindAt m b off .ptr l⟩ f₂)
    (hl : m.LoadV .ptr al p b off m₁ x)
    (ht : ¬ VmPtrTail (C.MemberRepr m b off l) (C.touchKindAt m b off .ptr l) ((if sub then -y else y) * sz) p
      (f₁ ++ f₂ ++ f₃) al b off m₁ x) :
    C.RedWrong ⟨L, A⟩ (vmCompRedex l i e sub ty p f₁ y f₂ sz f₃) m := by
  subst hT hE
  exact (combinedLoadUB ⟨L, A⟩).vmPtrCompound hw hpos hv hacc hnc hl ht

/-- **`++`/`--` on a pointer to a VLA is undefined** if the load's result
has no completion (C17 6.5.6p8, 6.7.3p6, or 6.5p2 for a store clashing
with the operand's write). -/
theorem vmPtrIncDec_wrong {es : Array LeanCFrontend.Ast.EnumInfo} {x : C.Val} (hT : L.target = T)
    (hE : L.enums A.unit = es) (hw : C.MInv m) (hpos : ObjPos m) (hv : l.ty.quals.volatile = false)
    (hacc : C.accessOf T es l.ty = some (.ptr, al)) (hl : m.LoadV .ptr al p b off m₁ x)
    (ht : ¬ VmPtrTail (C.MemberRepr m b off l) (C.touchKindAt m b off .ptr l) ((if inc then 1 else -1) * sz) p
      (fp ++ f₃) al b off m₁ x) :
    C.RedWrong ⟨L, A⟩ (vmIncRedex pre inc l e ty p fp sz f₃) m := by
  subst hT hE
  exact (combinedLoadUB ⟨L, A⟩).vmPtrIncDec hw hpos hv hacc hl ht

/-- **The lowered store of `l += i` on a pointer to a VLA is the C step**,
from the memory before the lowered load to the memory after the
lowered store, or the redex is undefined (the store clashes with the
operands' accesses). Its value is the stored pointer. -/
theorem vmPtrCompound_red {es : Array LeanCFrontend.Ast.EnumInfo} (hT : L.target = T) (hE : L.enums A.unit = es)
    (hw : C.MInv m) (hpos : ObjPos m) (hv : l.ty.quals.volatile = false)
    (hacc : C.accessOf T es l.ty = some (.ptr, al))
    (hnc : C.CompoundNoConflict f₁ ⟨false, b, off, 8, false, false, C.MemberRepr m b off l, C.touchKindAt m b off .ptr l⟩ f₂)
    (hl : m.LoadV .ptr al p b off m₁ (.ptr q)) (hadd : m₁.PtrAdd (m₁.norm q) ((if sub then -y else y) * sz) q')
    (hst : (m₁.commitAdd q ((if sub then -y else y) * sz)).Store .ptr al p (.ptr q') b' off' m₂) :
    C.Red ⟨L, A⟩ (vmCompRedex l i e sub ty p f₁ y f₂ sz f₃) m
        (.val (.ptr q') (f₁ ++ f₂ ++ f₃ ++ [⟨false, b, off, 8, false, false, C.MemberRepr m b off l, C.touchKindAt m b off .ptr l⟩,
          ⟨true, b, off, 8, false, false, C.MemberRepr m b off l, C.touchKindAt m b off .ptr l⟩])) m₂ ∨
      C.RedWrong ⟨L, A⟩ (vmCompRedex l i e sub ty p f₁ y f₂ sz f₃) m := by
  by_cases ht : VmPtrTail (C.MemberRepr m b off l) (C.touchKindAt m b off .ptr l) ((if sub then -y else y) * sz) p
      (f₁ ++ f₂ ++ f₃) al b off m₁ (.ptr q)
  · obtain ⟨q₀, q₀', m₂', hq, hpa', hst', hwc⟩ := ht
    cases hq
    cases ptrAdd_det hadd hpa'
    obtain ⟨rfl, rfl⟩ := store_resolve hst' hst
    subst hT hE
    exact .inl (.vmPtrCompound hv hacc hnc hl hadd hst hwc)
  · exact .inr (vmPtrCompound_wrong hT hE hw hpos hv hacc hnc hl ht)

/-- **The lowered store of `++`/`--` on a pointer to a VLA is the C
step**, or the redex is undefined. The value is the new pointer for a
prefix operator, the loaded one for a postfix one. -/
theorem vmPtrIncDec_red {es : Array LeanCFrontend.Ast.EnumInfo} (hT : L.target = T) (hE : L.enums A.unit = es)
    (hw : C.MInv m) (hpos : ObjPos m) (hv : l.ty.quals.volatile = false)
    (hacc : C.accessOf T es l.ty = some (.ptr, al))
    (hl : m.LoadV .ptr al p b off m₁ (.ptr q)) (hadd : m₁.PtrAdd (m₁.norm q) ((if inc then 1 else -1) * sz) q')
    (hst : (m₁.commitAdd q ((if inc then 1 else -1) * sz)).Store .ptr al p (.ptr q') b' off' m₂) :
    C.Red ⟨L, A⟩ (vmIncRedex pre inc l e ty p fp sz f₃) m
        (.val (.ptr (if pre then q' else q)) (fp ++ f₃ ++ [⟨false, b, off, 8, false, false, C.MemberRepr m b off l, C.touchKindAt m b off .ptr l⟩,
          ⟨true, b, off, 8, false, false, C.MemberRepr m b off l, C.touchKindAt m b off .ptr l⟩])) m₂ ∨
      C.RedWrong ⟨L, A⟩ (vmIncRedex pre inc l e ty p fp sz f₃) m := by
  by_cases ht : VmPtrTail (C.MemberRepr m b off l) (C.touchKindAt m b off .ptr l) ((if inc then 1 else -1) * sz) p
      (fp ++ f₃) al b off m₁ (.ptr q)
  · obtain ⟨q₀, q₀', m₂', hq, hpa', hst', hwc⟩ := ht
    cases hq
    cases ptrAdd_det hadd hpa'
    obtain ⟨rfl, rfl⟩ := store_resolve hst' hst
    subst hT hE
    exact .inl (.vmPtrIncDec hv hacc hl hadd hst hwc)
  · exact .inr (vmPtrIncDec_wrong hT hE hw hpos hv hacc hl ht)

/-- **A stuck lowered `ptrAddDyn` or `store`** leaves the load's result
with no completion: no `VmPtrTail` exists where, for every pointer
arithmetic result, C's store has none (the premise `vmPtrAddDyn_noTail`
and `vmStore_noTail` give, from the operand evaluations and no volatile
hit). -/
theorem vmTail_none {r : Bool} {kd : C.TouchKind} {k : Int} {x : C.Val}
    (h : ∀ q q' m₂, x = .ptr q → m₁.PtrAdd (m₁.norm q) k q' → ¬ (m₁.commitAdd q k).Store .ptr al p (.ptr q') b off m₂) :
    ¬ VmPtrTail r kd k p fp al b off m₁ x := by
  rintro ⟨q, q', m₂, hq, hpa, hst, -⟩
  exact h q q' m₂ hq hpa hst

end Redexes

/-! ### The bound of a VLA type name in an expression

The lowered `init` of the hidden bound object `x`'s slot with the size,
converted to `size_t`, against `Red.vlaBoundL`. The bound object is
`size_t`'s (`Typed`'s `boundObjOk`; its premises here, `hkb` and `hacc`,
are discharged from it where the simulation is assembled, VLA PR 2c-iv). -/

section Bound
variable {X : ECtx} {G : Cfg.Ctx} {L : C.Linked} {a : C.Act} {ρ ρ' : Cfg.Temps} {m m' : C.Mem}

/-- A resolved whole-object pointer is its block at its offset, whatever
its `PtrSub`. -/
theorem resolve_blk {m : C.Mem} {b b' : C.BlockId} {o off n al : Nat} {s : C.PtrSub}
    (h : m.Resolve (.blk b o s) n al b' off) : b' = b ∧ off = o := by
  cases h; exact ⟨rfl, rfl⟩

/-- The lowered value of the bound is C's: on the modeled target, x86-64
Linux (LP64), `size_t` is `unsigned long`, and both wrap to 64 bits. -/
theorem convTo_sizeT (n : Int) : convTo .b64 false n = C.convInt Target.x86_64_linux .ulong n := rfl

/-- **The lowered `init` of a VLA type name's bound** is C's store of the
bound (`Red.vlaBoundL`) when the bound is positive and fits `size_t`;
the temporaries are unchanged. -/
theorem vlaBound_init (hA : AtomR X G L a) {x : String} {sl : SlotId} {b : C.BlockId} {lv : LocalVar}
    {al : Nat} {w : Bits} {s : Bool} {e : Expr (.int w s)} {n : Int} {sz rest : Ast.Expr} {ty : QualType}
    {fp : C.Footprint} (hsl : X.slotOf x = some sl) (hb : a.locals x = some b) (hlv : a.localVar x = some lv)
    (hkb : lv.type.ty = .int .ulong) (hacc : C.accessOf L.target (L.enums a.unit) lv.type = some (Cfg.chunkOf .size, al))
    (he : e.eval G ρ = some (.int n)) (h : InstrStep G ρ (.init (.slot sl) (.conv e : Expr .size) al) m ρ' m')
    (hpos : 0 < n) (hin : C.InRange L.target .ulong n) :
    ρ' = ρ ∧ C.Red ⟨L, a⟩ (.op (.vlaBoundExpr x sz rest) ty [.val (.int n) fp]) m
      (.seqd (.vlaBoundExpr x sz rest) ty fp.settle (.src rest)) m' := by
  cases h with
  | init hp hv hi _ _ =>
    have hs : (Expr.slot sl).eval G ρ = some (.ptr (.blk b 0 .whole)) := by
      simp [Expr.eval, hA.slot x sl hsl, hb]
    rw [hs] at hp; cases hp
    simp only [Expr.eval, he, IR.asInt] at hv; cases hv
    refine ⟨rfl, ?_⟩
    obtain ⟨rfl, rfl⟩ : _ ∧ _ := by cases hi with | mk hr _ _ => exact resolve_blk hr
    rw [convTo_sizeT, ← hA.LT] at hi
    exact .vlaBoundL hb hlv hpos hkb hin hacc hi

/-- **A VLA type name's bound that is not positive, or that `size_t`
cannot hold**, has no C step: the redex is undefined (C17 6.7.6.2p5 for
a bound that is not positive; one `size_t` cannot hold is a restriction
of the model, the bound object being a `size_t`). -/
theorem vlaBound_wrong {x : String} {lv : LocalVar} {n : Int} {sz rest : Ast.Expr} {ty : QualType}
    {fp : C.Footprint} (hlv : a.localVar x = some lv) (hkb : lv.type.ty = .int .ulong)
    (hn : ¬ (0 < n ∧ C.InRange L.target .ulong n)) :
    C.RedWrong ⟨L, a⟩ (.op (.vlaBoundExpr x sz rest) ty [.val (.int n) fp]) m := by
  refine .inl ⟨⟨fun k hk => ?_, trivial⟩, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    subst hk; rfl
  · refine Red.noStep_of_imm (by simp [C.RExpr.done]) (by simp) fun r' m' hr _ => ?_
    cases hr with
    | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
    | vlaBoundL _ hlv' hpos hkb' hin =>
      rw [hlv] at hlv'; cases hlv'
      rw [hkb] at hkb'; cases hkb'
      exact hn ⟨hpos, hin⟩

end Bound

end VerifiedCC.Proof.Lower
