/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.VCG.HeapAssign

/-!
# A cast that removes `const` from a pointer, then pointer arithmetic

nauty's bestcell (nauty.c:576) computes `gp = (set*)g + (size_t)m*v` with
`g` a `const graph *`: an explicit pointer-to-pointer conversion between
pointers to the same type that removes the `const` qualifier. It keeps
the value (C17 6.3.2.3p7 with 6.3p2 on a pointer to the same type) when the
pointer is aligned for the destination; otherwise the conversion is
undefined (6.3.2.3p7). The model takes it by `Conv.ptrToPtr`'s alignment
disjunct; the heap view's fragment takes it by `HConv`'s `qualsOnly` case
(same pointee type, same GNU alignment), and the view's value is what
`castPtr` keeps.

* `dropAdd`: an AST node `(T *)(a) + (i)`, a `.conv .pointerToPointer` to
  `tD`, then a pointer addition scaled by the caller's `sz`.
* `hfrag_dropAdd`: it is in the fragment when `a` and `i` are and the
  conversion is `qualsOnly`; `qualsOnly_dropConst` instantiates it for
  `const unsigned long *` to `unsigned long *` (the tracked build's
  `setword`).
* `ptrVal_dropAdd`: the pure value is `castPtr` of `a`'s pointer, moved
  by `n * sz` bytes.
* `fixDropConst`: `gp = (set*)(g) + (j);` for local pointer slots `gp`
  and `g` through the heap pointer cells (`reach_vcg_assignHPtr`): when the
  view reads `g` as `pv`, `castPtr` keeps it (`castPtr_dropConst_blk`: a
  block pointer of a live block aligned for `unsigned long`, at a
  multiple of its alignment, as a `malloc` result is), and moving it
  succeeds, the slot holds a pointer related to the result.
* `castPtr_dropConst_amb`, `castPtr_dropConst_off`: where `castPtr` fails,
  the view has no value and the rule does not apply: an ambiguous
  pointer when the destination asks an alignment above 1, and a block
  pointer at an offset that is not a multiple of it.

These are illustrative trees: the variable names (`g`, `gp`) are fixed,
one position is shared, and the types and remaining positions are
parameters. The frozen tree's instance is the consumer's work.
-/

namespace VerifiedCC.Logic.VCG.Examples.HeapDropConstEx

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast
  TrackerTheorems.Run

/-- `x` read as an rvalue. -/
abbrev rd (x : String) (t : QualType) (l : SrcPos) : Ast.Expr :=
  .mk (.conv .lvalue (.mk (.var (.local x)) t .lvalue l) false false []) t .rvalue l

/-- `(T *)(a) + (i)`: an explicit `.conv .pointerToPointer` of `a` to
`tD`, then `+ i` scaled by the caller's `sz` bytes. -/
abbrev dropAdd (a : Ast.Expr) (tD : QualType) (i : Ast.Expr) (sz : Nat) (ty : QualType) (l : SrcPos) : Ast.Expr :=
  .mk (.ptrAdd (.mk (.conv .pointerToPointer a true false []) tD .rvalue l) i sz false) ty .rvalue l

theorem hfrag_dropAdd {a i : Ast.Expr} {tD ty : QualType} {sz : Nat} {l : SrcPos} {q : QualType}
    (hq : tD.ty = .pointer q) (hc : qualsOnly a.ty.ty tD.ty = true) (ha : HFrag a) (hi : HFrag i) :
    HFrag (dropAdd a tD i sz ty l) :=
  .ptrAdd (.conv (.inr (.inr (.inr (.inr (.inr ⟨rfl, q, hq, .inr (.inr hc)⟩))))) ha) hi

/-- **The value of `(T *)(a) + (i)`**: `castPtr` of `a`'s pointer, moved
by `n * sz` bytes; `none` where `castPtr` refuses the pointer. -/
theorem ptrVal_dropAdd {X : Ctx} {m : Mem} {a i : Ast.Expr} {tD ty : QualType} {sz : Nat} {l : SrcPos}
    {p p' : Ptr} (hp : VerifiedCC.Logic.ptrVal X m a = some p) (hc : castPtr X m a.ty.ty tD.ty p = some p')
    {n : Int} (hn : pureVal X m i = some n) :
    VerifiedCC.Logic.ptrVal X m (dropAdd a tD i sz ty l) = addPtr m p' (n * sz) := by
  simp [VerifiedCC.Logic.ptrVal, hp, hc, hn]

/-- `const unsigned long`, the tracked build's `const setword`. -/
abbrev tCW : QualType := .mk (.int .ulong) { const := true } none
/-- A pointer to `const unsigned long` (`const graph *`). -/
abbrev tCWP : QualType := .mk (.pointer tCW) {} none
/-- `unsigned long`. -/
abbrev tW : QualType := .mk (.int .ulong) {} none
/-- A pointer to `unsigned long` (`set *`). -/
abbrev tWP : QualType := .mk (.pointer tW) {} none

/-- Removing `const` from `const unsigned long *` is `qualsOnly`, and
does not only add qualifiers or start from `void *`. -/
theorem qualsOnly_dropConst : qualsOnly tCWP.ty tWP.ty = true := by decide
theorem not_addsQuals_dropConst : addsQuals tCWP.ty tW = false := by decide
theorem not_fromVoid_dropConst : fromVoidPtr tCWP.ty = false := by decide

/-- **`castPtr` keeps a block pointer** of a live block aligned for the
destination, at a multiple of its alignment (`castPtr_aligned`). -/
theorem castPtr_dropConst_blk {X : Ctx} {m : Mem} {b : BlockId} {off : Nat} {blk : Block}
    (hb : m.blocks b = some blk) (hal : blk.alive = true)
    (hoff : ptrAlign X.L.target (X.L.prog X.act.unit) tW ∣ off)
    (hba : BlkAligned blk (ptrAlign X.L.target (X.L.prog X.act.unit) tW)) :
    castPtr X m tCWP.ty tWP.ty (.blk b off .whole) = some (.blk b off .whole) :=
  castPtr_aligned hb hal hoff hba

/-- **No value for an ambiguous pointer** when the destination asks an
alignment above 1: `castPtr` refuses it, so `ptrVal` of the cast is
`none` and no rule of the view applies to it. -/
theorem castPtr_dropConst_amb {X : Ctx} {m : Mem} (h1 : ptrAlign X.L.target (X.L.prog X.act.unit) tW ≠ 1)
    (b₁ b₂ : BlockId) (i : Nat) (s : PtrSub) :
    castPtr X m tCWP.ty tWP.ty (.amb b₁ b₂ i s) = none := by
  show castPtr X m (.pointer tCW) (.pointer tW) _ = none
  have ha : addsQuals (.pointer tCW) tW = false := not_addsQuals_dropConst
  have hv : fromVoidPtr (.pointer tCW) = false := not_fromVoid_dropConst
  simp [castPtr, ha, hv, h1]

/-- **No value for a misaligned offset**: `castPtr` refuses a block
pointer at an offset that is not a multiple of the destination's
alignment. -/
theorem castPtr_dropConst_off {X : Ctx} {m : Mem} {b : BlockId} {off : Nat}
    (hoff : ¬ ptrAlign X.L.target (X.L.prog X.act.unit) tW ∣ off) (s : PtrSub) :
    castPtr X m tCWP.ty tWP.ty (.blk b off s) = none := by
  show castPtr X m (.pointer tCW) (.pointer tW) _ = none
  have ha : addsQuals (.pointer tCW) tW = false := not_addsQuals_dropConst
  have hv : fromVoidPtr (.pointer tCW) = false := not_fromVoid_dropConst
  simp only [castPtr, ha, hv]
  split <;> simp_all <;> split <;> rfl

section
variable {L : Linked} {E' : EnvSpec} {I : State × List Event → Prop} {K : BlockId → Prop} {W Q : State × List Event → Prop}
  {log : List Event} {m₀ : Mem} {A : Act} {S : List Scope} {M : Mem} {k : Cont} {stk : List Frame} {heap : Bool}

/-- **`gp = (set*)(g) + (j);`** with `g` a `const`-qualified pointer
(nauty.c:576's shape) through the heap pointer cells `E`: when the view
reads `g` as `pv`, `castPtr` keeps it, and moving it by `n` words gives
`pv'`, the continuation is given the slot holding a pointer related to
`pv'` (`LeafRel`), at a real memory of the run. -/
theorem fixDropConst (hIK : IKeep I K) (hF : FrB heap L m₀ A S M) {x : String} {sl : Slot}
    (hl : look S x = some sl) (hlay : sl.lay = .ptr) {t : QualType} {lx : SrcPos} (hlo : LayOK L A t .ptr)
    {ty : QualType} {l : SrcPos} {j : Ast.Expr} (hj : HFrag j)
    {E : List HCell} (hE : HCells M E) {pv pv' : Ptr} {n : Int}
    (hg : VerifiedCC.Logic.ptrVal ⟨L, A⟩ (hview M E) (rd "g" tCWP l) = some pv)
    (hc : castPtr ⟨L, A⟩ (hview M E) tCWP.ty tWP.ty pv = some pv)
    (hn : pureVal ⟨L, A⟩ (hview M E) j = some n)
    (hadd : addPtr (hview M E) pv (n * 8) = some pv')
    {ty' : QualType} {cat : ValueCat} {loc : SrcPos} (hK : ∀ b, K b → b < m₀.next)
    (hI : I (.stmt (.expr (.mk (.assign (.mk (.var (.local x)) t .lvalue lx)
      (dropAdd (rd "g" tCWP l) tWP j 8 ty l)) ty' cat loc)) k A stk M, log))
    (h : ∀ m₀' M₁ q, FrB heap L m₀' A S M₁ → HeapFrame m₀ m₀' [] → m₀'.next = m₀.next → HInv M E M₁ →
      LeafRel E q pv' → FrB heap L m₀' A (upd S x (.ptr q)) (storePtrMem M₁ sl.b 0 q) →
      I (.stmt .null k A stk (storePtrMem M₁ sl.b 0 q), log) →
      Reach (openLTS L E') I W Q (.stmt .null k A stk (storePtrMem M₁ sl.b 0 q), log)) :
    Reach (openLTS L E') I W Q (.stmt (.expr (.mk (.assign (.mk (.var (.local x)) t .lvalue lx)
      (dropAdd (rd "g" tCWP l) tWP j 8 ty l)) ty' cat loc)) k A stk M, log) :=
  reach_vcg_assignHPtr hIK hF hl hlay hlo hE
    (hfrag_dropAdd (a := rd "g" tCWP l) rfl qualsOnly_dropConst (.conv (.inl rfl) .var) hj)
    ((ptrVal_dropAdd (a := rd "g" tCWP l) hg hc hn).trans hadd) hK hI h

end

end VerifiedCC.Logic.VCG.Examples.HeapDropConstEx
