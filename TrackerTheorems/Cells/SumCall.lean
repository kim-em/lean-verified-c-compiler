/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Cells.SumSpec
import TrackerTheorems.Logic.CallArg
import TrackerTheorems.Logic.Internal

/-!
# A call of `sum_chain`

What `main`'s proof uses of its call `sum_chain(&pool[i])`, the argument
of its call of `print_long`.

* `sum_chain`'s parameter, bound to the pointer `16 * i` bytes into the
  pool's block, is `sEntry`'s cell (`bindParams_sum`), and only that
  (`bindParams_sum_inv`).
* A ready call of `sum_chain`'s block with that pointer, under
  `SumLink`, from an activation of unit `u` and a memory with a stack
  slot (`CallSlot`) and `SumInv` (whose `Chain` part the step does not
  use), has a silent
  step into the body (`callStep_sum`): the designator and argument,
  already evaluated with read-only footprints (no conflicting write,
  C17 6.5p2, 6.5.2.2p10), the argument a pointer backed by the pool's
  live block, so it is passable (C17
  6.5.2.2p4, 6.2.4p2); the step does not check its offset, and the
  argument's range comes from `ptrVal_addrE` and `sumCallee`.
* With `SumSpec`, the call meets the generic callee interface
  (`sumCallee`), returning `chainSum i`, from every sound memory
  (`MemOK`, which `CalleeSpec` asks beside the invariant) with
  `sum_chain`'s block live and the pool's block holding the chain
  (`SumInv`); `Keeps` keeps all three, below the caller's `m.next`.
-/

namespace TrackerTheorems.Cells

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast

/-- **What a call of `sum_chain` needs of the memory**: `sum_chain`'s
block `bs` live, the pool's block `bp` live (`PoolBlock`), holding the
chain (`Chain`). -/
def SumInv (u bs bp : Nat) (m : Mem) : Prop := SumBlock u bs m ∧ PoolBlock bp m ∧ Chain bp m

/-- `SumInv` holds of every memory that keeps one it holds of, given
`sum_chain`'s block and the pool's block below that memory's `m.next`
(`Keeps` fixes only those). -/
theorem SumInv.keeps {u bs bp : Nat} {m M : Mem} (h : SumInv u bs bp m) (hbs : bs < m.next) (hbp : bp < m.next)
    (hk : Keeps m M) : SumInv u bs bp M := by
  obtain ⟨⟨blk, hb, hal, hkd⟩, hp, hc⟩ := h
  exact ⟨⟨blk, (hk.old bs hbs).trans hb, hal, hkd⟩, hp.of_blocks (hk.old bp hbp), hc.of_blocks (hk.old bp hbp)⟩

section
variable {L : Linked} {E : EnvSpec} {u bs bp : Nat} {log : List Event} {a : Act} {m : Mem} {i : Nat}

theorem sumArgs_fit (hT : L.target = Target.x86_64_linux) (p : Ptr) :
    ArgsFit L.target sumBody.params.toList [.ptr p] := by
  obtain ⟨p₁, hps, hpp⟩ := sumBody_params
  rw [hps, hT]; exact .ptr hpp .nil

/-- **`sum_chain`'s parameter bound**: one pointer cell, at the next
block. -/
theorem bindParams_sum (hT : L.target = Target.x86_64_linux) (p : Ptr) {pl : BlockId → Nat} {X : Nat}
    (hs : CallSlot m pl X) :
    BindParams L (Act.start u sumDecl sumBody) m sumBody.params.toList [.ptr p] (sAct u m.next) (sEntry L u m p)
      (List.range' m.next 1) := by
  have := bindParams_args (sumArgs_fit hT p) (a := Act.start u sumDecl sumBody) hs
  rwa [sumBody_names] at this

/-- The only binding of `sum_chain`'s parameter is `bindParams_sum`'s. -/
theorem bindParams_sum_inv (hT : L.target = Target.x86_64_linux) {p : Ptr} {a' : Act} {m' : Mem}
    {bs' : List BlockId}
    (h : BindParams L (Act.start u sumDecl sumBody) m sumBody.params.toList [.ptr p] a' m' bs') :
    bs' = List.range' m.next 1 ∧ a' = sAct u m.next ∧ m' = sEntry L u m p := by
  have := bindParams_args_inv (sumArgs_fit hT p) h
  rwa [sumBody_names] at this

/-- **A ready call of `sum_chain` has a step**: into the body, from an
activation of unit `u` (`a.unit = u`) and a memory with a stack slot
(`CallSlot`) and `SumInv` (`sum_chain`'s block live, the pool's block,
and the chain, which this step does not use), its
designator and argument already evaluated with read-only footprints
(`Reads`, so with no conflicting write, C17 6.5p2), the argument a
pointer `16 * i` bytes on in the pool's live block (its offset not
checked here), of type `struct cell *`. -/
theorem callStep_sum (hL : SumLink L u bs) (ha : a.unit = u) {pl : BlockId → Nat} {X : Nat}
    (hs : CallSlot m pl X) (hI : SumInv u bs bp m) {r : RExpr} {c : ExprCont} {k : Cont}
    {stk : List Frame} {fn : Ast.Expr} {args : Array Ast.Expr} {gen : Bool} {ty : QualType} {kids : List RExpr}
    {x e' : RExpr} {fps : List Footprint} (hplug : Plug r (.op (.call fn args sumFty gen) ty kids) x e')
    (hv : valsOf kids = some (.ptr (.blk bs 0 .whole) :: [.ptr (.blk bp (16 * i) .whole)], fps))
    (hfps : ∀ f ∈ fps, Reads f) (hty : args.toList.map (·.ty.ty) = [.pointer tCell]) :
    ∃ s, CallStep L E log r c k a stk m none s := by
  obtain ⟨e'', hp'⟩ := VerifiedCC.Logic.Plug.any hplug (.hole fps.flatten)
  obtain ⟨⟨blk, hblk, hal, hkd⟩, hpool, -⟩ := hI
  have hc : L.CompatTy a.unit u (.pointer tCell) (.pointer tCell) := by rw [ha]; exact hL.argCompat
  refine ⟨_, .internal hp' hv (noConflict_reads hfps) rfl hblk hal hkd hL.defn sumDecl_variadic
    (by rw [ha, sumDecl_type]; exact hL.compat) ?_ ?_ sumBody_hasVolParam rfl (bindParams_sum hL.target _ hs)⟩
  · rw [hty, sumBody_incoming]
    exact .cons (.inl hc) .nil
  · intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    subst hw
    simpa [Passable, Val.Indet, Mem.norm, LivePtr] using hpool.isAlive

/-- **A call of `sum_chain(&pool[i])` returns `chainSum i`**, as the
generic callee interface says (`CalleeSpec`), given `sum_chain`'s
specification (`SumSpec`): the call is made from an activation of unit
`u`, with one argument expression of type `struct cell *` whose value is
the pointer `16 * i` bytes into the pool's block, `i ≤ 63`, from a
sound memory (`MemOK`) with `SumInv`. -/
theorem sumCallee (hL : SumLink L u bs) (hS : SumSpec L E u bp) (log : List Event) (ha : a.unit = u)
    (hi : i ≤ 63) {es : Array Ast.Expr} (hty : es.toList.map (·.ty.ty) = [.pointer tCell]) :
    CalleeSpec L E log a (SumInv u bs bp) bs es sumFty [.ptr (.blk bp (16 * i) .whole)] (.int (chainSum i)) where
  internal hok hI hb := by
    obtain ⟨⟨blk', hb', -, hkd⟩, -⟩ := hI
    rw [hb] at hb'; cases hb'
    exact ⟨u, "sum_chain", sumDecl, sumBody, hkd, hL.defn, sumDecl_variadic, sumBody_hasVolParam, rfl⟩
  step hok hI hp hargs := by
    obtain ⟨fps, hv, hfps⟩ := hargs.valsOf
    obtain ⟨pl, X, hs, -⟩ := CallSlot.of_memOK hok
    refine callStep_sum (i := i) hL ha hs hI hp (fps := [] :: fps) (by simp [valsOf, hv]) ?_ hty
    intro f hf
    simp only [List.mem_cons] at hf
    rcases hf with rfl | hf
    · exact reads_nil
    · exact hfps f hf
  ret hok hI hb hkd hdef hbind hex hk := by
    obtain ⟨⟨blk', hb', -, hkd'⟩, hpool, hch⟩ := hI
    rw [hb] at hb'; cases hb'
    rw [hkd'] at hkd; cases hkd
    rw [hL.defn] at hdef; cases hdef
    obtain ⟨rfl, rfl, rfl⟩ := bindParams_sum_inv hL.target hbind
    refine hS i hi _ _ _ hok hpool hch fun k m₂ a' hfn hk₂ hok₂ => ?_
    have hnr : ¬ L.NoreturnFn a'.fn := by rw [hfn]; exact sumDecl_noreturn L
    exact exec_retInternal (by rw [hfn]; rfl) (by simp [Passable, Val.Indet]) hnr hex fun fp e' hpr => hk _ fp e' hk₂ hok₂ hpr
end

end TrackerTheorems.Cells
