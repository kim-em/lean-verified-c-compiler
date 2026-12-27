/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.VCG.CallArgHeapStmt
import TrackerTheorems.VCG.Examples.CallArgHeap

/-!
# naugraph.c:156's call to `permset`, its first argument a graph row

`permset(GRAPHROW(g,lab[i],m), …)`: the first argument, as the frozen
tree has it, is, in equivalent C notation,

`(const set *)((set *)g + (size_t)m * (size_t)lab[i])`

of which the source spells two casts, of `g` (`graph *` to `set *`,
both pointers to `setword`, `castSameB`) and of `lab[i]` to `size_t`;
the frontend inserts the other two conversions, `m`'s to `size_t` (the
usual arithmetic conversions, C17 6.3.1.8p1) and the argument's to the
parameter's `const set *` (C17 6.5.2.2p7, `addsQuals`). Between them is
a pointer addition scaled by 8. Every node is of the heap fragment
(`HFrag`): the pointer cast and conversion by `HConv`'s `cast` and
`pointerToPointer` disjuncts, the index's integer conversions by its
integer disjunct, and `lab[i]` a read through a pointer. `ptrVal_rowE`
checks the view's value for `(size_t)m = 2` and `(size_t)lab[i] = 3`: byte 48 of `g`'s
block.

The call goes through `reach_vcg_callGHStmt`, the fixture parameterized
by the cells `E`, the other arguments and the view's values of the
arguments, subject to the rule's premises (the cells, the arguments'
evaluation in the view, the callee's contract). The continuation is
given the exports a loop around the call needs to rebuild the frame:
the moved entry memory framed by `m₀` and `M₁` by `M` (`HeapFrame`),
both moved by the same choices, and no raw choice of `M` undone
(`ChoiceMono`).
-/

namespace VerifiedCC.Logic.VCG.Examples.CallArgHeapGraphRowEx

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast TrackerTheorems.Run
open VerifiedCC.Logic.VCG.Examples.CallArgHeapEx

/-- `int`. -/
abbrev tI : QualType := .mk (.int .int) {} none
/-- `int *`. -/
abbrev tIP : QualType := .mk (.pointer tI) {} none
/-- `setword` (`unsigned long`), also `graph`. -/
abbrev tW : QualType := .mk (.int .ulong) {} none
/-- `const setword`. -/
abbrev tCW : QualType := .mk (.int .ulong) { const := true } none
/-- `set *` and `graph *`. -/
abbrev tS : QualType := .mk (.pointer tW) {} none
/-- `const set *`. -/
abbrev tCS : QualType := .mk (.pointer tCW) {} none
/-- `size_t`. -/
abbrev tZ : QualType := .mk (.int .ulong) {} none

/-- A local read. -/
abbrev rd (x : String) (t : QualType) (l : SrcPos) : Ast.Expr :=
  .mk (.conv .lvalue (.mk (.var (.local x)) t .lvalue l) false false []) t .rvalue l

/-- `lab[i]`, read. -/
abbrev labE (l : SrcPos) : Ast.Expr :=
  .mk (.conv .lvalue (.mk (.deref (.mk (.ptrAdd (rd "lab" tIP l) (rd "i" tI l) 4 false) tIP .rvalue l) true)
    tI .lvalue l) false false []) tI .rvalue l

/-- `(size_t)m * (size_t)lab[i]`. -/
abbrev idxE (l : SrcPos) : Ast.Expr :=
  .mk (.arith .mul (.unsigned 64) (.mk (.conv .usualArith (rd "m" tI l) false false []) tZ .rvalue l)
    (.mk (.conv .cast (labE l) true false []) tZ .rvalue l) false) tZ .rvalue l

/-- The first argument, in equivalent C notation
`(const set *)((set *)g + (size_t)m * (size_t)lab[i])`. -/
abbrev rowE (l : SrcPos) : Ast.Expr :=
  .mk (.conv .pointerToPointer
    (.mk (.ptrAdd (.mk (.conv .cast (rd "g" tS l) true false []) tS .rvalue l) (idxE l) 8 false) tS .rvalue l)
    false false []) tCS .rvalue l

theorem castSameB_tS : castSameB tS.ty tS.ty = true := by decide

theorem addsQuals_tCS : addsQuals tS.ty tCW = true := by decide

/-- **The argument is of the heap fragment.** -/
theorem hfrag_rowE (l : SrcPos) : HFrag (rowE l) :=
  .conv (.inr (.inr (.inr (.inr (.inr ⟨rfl, tCW, rfl, .inl addsQuals_tCS⟩)))))
    (.ptrAdd (.conv (.inr (.inr (.inr (.inr (.inl ⟨rfl, castSameB_tS⟩))))) (.conv (.inl rfl) .var))
      (.arith (.conv (.inr (.inr (.inl ⟨rfl, _, rfl⟩))) (.conv (.inl rfl) .var))
        (.conv (.inr (.inr (.inl ⟨rfl, _, rfl⟩)))
          (.conv (.inl rfl) (.deref (.ptrAdd (.conv (.inl rfl) .var) (.conv (.inl rfl) .var)))))))

/-- **The view evaluates the row** (`(size_t)m = 2`, `(size_t)lab[i] =
3`, the operands converted to `size_t`): the index is `6`, scaled by 8
to byte 48 of `g`'s block, and both pointer conversions keep the
pointer. -/
theorem ptrVal_rowE {X : Ctx} {V : Mem} {l : SrcPos} {bgr : BlockId} {blk : Block}
    (hg : VerifiedCC.Logic.ptrVal X V (rd "g" tS l) = some (.blk bgr 0 .whole))
    (hm : pureVal X V (.mk (.conv .usualArith (rd "m" tI l) false false []) tZ .rvalue l) = some 2)
    (hlab : pureVal X V (.mk (.conv .cast (labE l) true false []) tZ .rvalue l) = some 3)
    (hb : V.blocks bgr = some blk) (ha : blk.alive = true) (ho : blk.isObject = true) (hs : 48 ≤ blk.size) :
    VerifiedCC.Logic.ptrVal X V (rowE l) = some (.blk bgr 48 .whole) := by
  have h₁ := ptrVal_cast (cst := true) (fe := false) (rp := []) (ty := tS) (cat := .rvalue) (loc := l) hg castSameB_tS
  have hi : pureVal X V (idxE l) = some 6 := by
    rw [pureVal]; simp [hm, hlab, intTy, arithIntOf, intArith, Ast.Expr.ty, wrapU, tZ]; rfl
  have h₂ := ptrVal_ptrAdd (sz := 8) (pt := tS) (cat := .rvalue) (l := l) (k := 6) h₁ hi hb ha ho (by omega) (by omega)
    (by simp; omega)
  have h₃ : VerifiedCC.Logic.ptrVal X V
      (.mk (.ptrAdd (.mk (.conv .cast (rd "g" tS l) true false []) tS .rvalue l) (idxE l) 8 false) tS .rvalue l) =
      some (.blk bgr 48 .whole) := by rw [h₂]; rfl
  have hc : castPtr X V tS.ty tCS.ty (.blk bgr 48 .whole) = some (.blk bgr 48 .whole) := by
    show castPtr _ _ (CType.pointer tW) (CType.pointer tCW) _ = _
    have hq : addsQuals (CType.pointer tW) tCW = true := by decide
    simp only [castPtr, hq, true_or, ite_true]
  rw [VerifiedCC.Logic.ptrVal, h₃]; exact hc

/-- `permset(row, …)`. -/
abbrev permsetCall (r : VarRef) (tF tFP : QualType) (rest : Array Ast.Expr) (fty : FunType) (tR : QualType)
    (l : SrcPos) : Ast.Expr :=
  callGE (gD r tF tFP l) (#[rowE l] ++ rest) fty false tR .rvalue l

section
variable {L : Linked} {E' : EnvSpec} {I : State × List Event → Prop} {K : BlockId → Prop} {W Q : State × List Event → Prop}
  {log : List Event} {m₀ : Mem} {A : Act} {S : List Scope} {M : Mem} {k : Cont} {stk : List Frame}
  {u : Nat} {sym : String} {d : FunctionDecl} {b : FunctionBody} {bg : BlockId}
  {r : VarRef} {tF tFP tR : QualType} {fty : FunType} {l : SrcPos} {E : List HCell} {vsv : List Val}
  {Pre : List Event → List Val → Mem → Prop} {Post : List Event → List Val → Mem → Val → List Event → Mem → Prop}

/-- **`permset(GRAPHROW(g,lab[i],m), …);`** through the cells `E`, the
other arguments of the fragment: the continuation is given the moved
entry memory `m₁` with its frame, `HeapFrame m₀ m₁ []` and
`HeapFrame M M₁ []`, the one choice table `f` both moved to, and
`ChoiceMono M M₁`. -/
example (hIK : IKeep I K) (hF : FrB true L m₀ A S M) (hK : ∀ b, K b → b < m₀.next) (hE : HCells M E)
    {rest : Array Ast.Expr} (hrest : ∀ e ∈ rest.toList, HFrag e) (hrb : refBlock ⟨L, A⟩ r = some bg)
    (hv : argVals ⟨L, A⟩ (hview M E) (#[rowE l] ++ rest).toList = some vsv)
    (hS : OpenSpec L E' I W u d b Pre Post) (hstk : Internal stk)
    (hk : ∀ M₁ ws, HInv M E M₁ → VRels E ws vsv → CallOK L A u sym d b fty bg (#[rowE l] ++ rest) ws M₁)
    (hpre : ∀ M₁ ws, HInv M E M₁ → VRels E ws vsv → Pre log ws M₁)
    (hsc : ∀ M₁ ws w log' M', HInv M E M₁ → VRels E ws vsv → Post log ws M₁ w log' M' → ScalarVal w)
    (bs : List BlockId)
    (hPK : ∀ M₁ ws w log' M', HInv M E M₁ → VRels E ws vsv → Post log ws M₁ w log' M' → ∃ cs, KeepsOn M₁ M' bs cs)
    (hI : I (.stmt (.expr (permsetCall r tF tFP rest fty tR l)) k A stk M, log))
    (h : ∀ M₁ m₁ ws w log' M' cs, HInv M E M₁ → VRels E ws vsv → FrB true L m₁ A S M₁ → m₁.next = m₀.next →
      HeapFrame m₀ m₁ [] → HeapFrame M M₁ [] →
      (∃ f, M₁ = { M with ambChoice := f } ∧ m₁ = { m₀ with ambChoice := f }) → ChoiceMono M M₁ →
      Post log ws M₁ w log' M' → KeepsOn M₁ M' bs cs → FrB true L (overlay m₁ M' bs cs) A (forget S bs) M' →
      I (.stmt .null k A stk M', log') → Reach (openLTS L E') I W Q (.stmt .null k A stk M', log')) :
    Reach (openLTS L E') I W Q (.stmt (.expr (permsetCall r tF tFP rest fty tR l)) k A stk M, log) :=
  reach_vcg_callGHStmt hF hstk hS hE ⟨_, _, _, _, _, _, _, _, _, rfl⟩ (FnG.src_var hrb)
    (fun e he => by
      simp only [Array.toList_append, List.mem_append] at he
      rcases he with he | he
      · simp at he; subst he; exact hfrag_rowE l
      · exact hrest e he)
    hv hk hIK hK hI hpre hsc bs hPK h
end

end VerifiedCC.Logic.VCG.Examples.CallArgHeapGraphRowEx
