/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.VCG.AllocNull
import TrackerTheorems.VCG.FrameStore
import TrackerTheorems.VCG.FrameObs
import TrackerTheorems.VCG.ReachVCG

/-!
# The allocator test on a static pointer, over the heap frame

* `KeepsH.mallocRet`: the memory after a call of `malloc` (`MallocRet`)
  keeps the memory of the call in the heap mode (`KeepsH`): the new
  block, at the call's `next`, is the environment's (`EnvHeap`), every
  other block is as it was, and only the record of the external calls,
  the clock and `ambNext` move.
* `FrB.keepsH`, `FrB.mallocRet`: the heap mode's frame (`FrB true`) holds
  after such a call, its entry memory as it was.
* `reach_vcg_iteAllocNullStatic`: `if ((x = (T *)malloc(n)) == NULL) t
  else e` for a static pointer variable `x` of the unit
  (`.global sym none`), its block `b` below the frame's entry memory's
  `next` (`reach_iteAllocNull` over the frame): every execution takes the
  `else` branch, the frame holding with its entry memory given the store
  of the returned pointer into `b` (`FrB.setMem_lt`) and the comparison's
  observation (`FrB.observed`). The heap block needs no place in the
  entry memory: it is past its `next`, which `KeepsH` admits.
-/

namespace VerifiedCC.Logic.VCG

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast
  TrackerTheorems.Run

/-! ### `malloc` keeps the memory in the heap mode -/

/-- **The memory after `malloc`** keeps the memory of the call in the
heap mode (module documentation). -/
theorem KeepsH.mallocRet {m M : Mem} {hh : Nat} {c : ExtCall} {n p : BitVec 64} {v : Val} (hf : Mem.Fresh m)
    (h : MallocRet m hh c n p v M) : KeepsH m M := by
  rcases h with ⟨-, -, -, hbl, rfl⟩ | ⟨-, -, -, -, ⟨⟨blk, hb, -, -, -, ho, -, he, hsh, -⟩, -⟩, hold, rfl⟩
  · refine ⟨Nat.le_refl _, fun b _ => by rw [hbl], fun b blk hb h' => ?_, fun b blk hb h' => ?_,
      fun b hb => by rw [hbl]; exact hf b hb, Nat.le_refl _, Nat.le_succ _, rfl⟩
    · rw [hbl, hf b hb] at h'; cases h'
    · rw [hbl, hf b hb] at h'; cases h'
  · refine ⟨Nat.le_succ _, fun b hb => hold b (Nat.ne_of_lt hb), fun b blk' hb' h' => ?_, fun b blk' hb' h' => ?_,
      fun b hb' => ?_, Nat.le_succ _, Nat.le_succ _, rfl⟩
    · by_cases e : b = m.next
      · subst e; rw [hb] at h'; cases h'; exact .inl ⟨ho, hsh, he⟩
      · rw [hold b e, hf b hb'] at h'; cases h'
    · by_cases e : b = m.next
      · subst e; rw [hb] at h'; cases h'; exact .inl ⟨ho, hsh, he⟩
      · rw [hold b e, hf b hb'] at h'; cases h'
    · have hb'' : m.next + 1 ≤ b := by simpa [mallocMem, Mem.recordExt, Mem.pushView, Mem.popView, Mem.bumpAmb] using hb'
      rw [hold b (by bomega)]; exact hf b (by bomega)

/-! ### The frame -/

section
variable {heap : Bool} {L : Linked} {m₀ : Mem} {A : Act} {S : List Scope} {M : Mem}

/-- **The frame moved to another memory and entry memory**: a chain of
the same scopes, the memory sound, every slot's block as it was. -/
theorem FrB.ofChain (hF : FrB heap L m₀ A S M) {m₀' M' : Mem} (hc : ChainB heap m₀' (bounds S) M') (hok : MemOK M')
    (hb : ∀ s ∈ flat S, M'.blocks s.b = M.blocks s.b) : FrB heap L m₀' A S M' :=
  ⟨⟨hok, hc, fun s hs => by
      have h := hF.base.slots s hs
      exact ⟨h.loc, h.vol, h.val.of_blocks (hb s hs)⟩, hF.base.live, hF.base.nodup⟩, hF.within⟩

end

section
variable {L : Linked} {m₀ : Mem} {A : Act} {S : List Scope} {M : Mem}

/-- **A run that kept the memory in the heap mode** (`KeepsH M M'`, the
memory after it sound): the heap mode's frame holds in its memory, its
entry memory as it was. -/
theorem FrB.keepsH (hF : FrB true L m₀ A S M) {M' : Mem} (hk : KeepsH M M') (hok : MemOK M') :
    FrB true L m₀ A S M' :=
  hF.ofChain (hF.base.chain.keepsEndB (KeepsB.true_iff.mpr hk)) hok fun _ hs => hk.old _ (hF.base.slot_lt hs)

/-- **A call of `malloc`** (`MallocRet`), the memory after it sound: the
heap mode's frame holds, its entry memory as it was. -/
theorem FrB.mallocRet (hF : FrB true L m₀ A S M) {hh : Nat} {c : ExtCall} {n p : BitVec 64} {v : Val} {M' : Mem}
    (h : MallocRet M hh c n p v M') (hok : MemOK M') : FrB true L m₀ A S M' :=
  hF.keepsH (KeepsH.mallocRet hF.base.ok.fresh h) hok

end

/-! ### The rule -/

section
variable {L : Linked} {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop} {log : List Event}
  {m₀ : Mem} {A : Act} {S : List Scope} {M : Mem} {k : Cont} {stk : List Frame} {bg : BlockId} {vs : List Val}
  {f : Ast.Expr} {es : Array Ast.Expr} {fty : FunType} {gen : Bool} {tyg : QualType} {catg : ValueCat}
  {lg : SrcPos} {cst fe' : Bool} {rp : List ConvKind} {tC : QualType} {catC : ValueCat} {lC : SrcPos}
  {tA : QualType} {catA : ValueCat} {lA : SrcPos} {N : Ast.Expr} {fe : Bool} {ty : QualType} {cat : ValueCat}
  {loc : SrcPos} {n : BitVec 64} {tv : QualType}

/-- **`if ((x = (T *)malloc(n)) == NULL) t else e` for a static pointer
variable `x`** (module documentation): `x` the unit's `sym`, of block `b`
below the frame's entry memory's `next`, not volatile, of pointer type
`tx` with chunk `.ptr` aligned to 8, its cell a writable slot, the block
unshared and not protected. The call's premises are `reach_iteAllocNull`'s
at the frame's memory `M`, the protected blocks below the entry memory's
`next`. The continuation runs the `else` branch in a memory `M'` whose
frame's entry memory is `m₀` with the store of the returned `q` into `b`
and the comparison's constraints `cs`, and whose `x` holds `q`. -/
theorem reach_vcg_iteAllocNullStatic {t e : Stmt} (hF : FrB true L m₀ A S M) {sym : String} {b : BlockId}
    (hres : L.resolve A.unit sym = some b) (hdv : declVol ⟨L, A⟩ (.global sym none) = false) {tx : QualType}
    {lx : SrcPos} (hpt : ptrTy tx = true) (hacc : accessOf L.target (L.enums A.unit) tx = some (.ptr, 8))
    (hs : SlotAt M b 0 8 8) (hb : b < m₀.next) (hsh : ∀ blk, M.blocks b = some blk → blk.shared = false)
    (hKb : ¬ K b) (hK : ∀ b, K b → b < m₀.next)
    (hKl : ∀ b blk, K b → M.blocks b = some blk → blk.alive = true ∧ 0 < blk.size)
    (hE : E.contract "malloc" = Libc.malloc) (hk : ExtOK L E A "malloc" fty bg es vs M)
    (hrt : fty.ret.ty.nonAtomic = .pointer tv) (hvd : fromVoidPtr (.pointer tv) = true)
    (hvg : fromVoidPtr tyg.ty = true) (htC : ∃ t, tC.ty = .pointer t)
    (hab : ∀ abis, ToAbiList L.target (L.comps A.unit) (L.enums A.unit) M ((argTys es).zip vs) M abis →
      abis = [.mk 64 n]) (hn : n ≠ 0)
    (hfa : M.choiceOf M.ambNext = none) (hz : NoEmptyExposed M)
    (hIK : IKeep I K)
    (hI : I (.stmt (.ite (allocNullE (.mk (.var (.global sym none)) tx .lvalue lx) f es fty gen tyg catg lg cst fe' rp
      tC catC lC tA catA lA N fe ty cat loc) t e) k A stk M, log))
    (hIc : ∀ s sp, I (s, log) → I (s, log ++ [.extCall "malloc" [.mk 64 n] sp]))
    (hIr : ∀ s sp hh p, MallocAddr n p →
      (n ≠ 0 → MallocPlaced (E.area (log ++ [.extCall "malloc" [.mk 64 n] sp]))
        (callMem L A M "malloc" hh fty es vs) n.toNat p.toNat) →
      I (s, log) → I (s, log ++ mallocEvs n p sp))
    (hW : ∀ c', MallocW c' → W c')
    (hfs : FnG ⟨L, A⟩ M bg f (.src f)) (hv : argVals ⟨L, A⟩ M es.toList = some vs)
    (hnl : NullE N)
    (hamb : ∀ hh p b₁ Mr, MallocRet M hh ⟨A.unit, fty, argTys es, vs⟩ n p (.ptr (.amb b₁ M.next M.ambNext .whole)) Mr →
      NullFacts Mr (.amb b₁ M.next M.ambNext .whole) ∧
        NullFacts (storePtrMem Mr b 0 (.amb b₁ M.next M.ambNext .whole)) (.amb b₁ M.next M.ambNext .whole))
    (h : ∀ sp hh p q Mr M' cs, MallocRet M hh ⟨A.unit, fty, argTys es, vs⟩ n p (.ptr q) Mr →
      MallocPlaced (E.area (log ++ [.extCall "malloc" [.mk 64 n] sp])) (callMem L A M "malloc" hh fty es vs)
        n.toNat p.toNat →
      HeapPtr Mr q M.next → HeapBlk Mr M.next n.toNat p.toNat →
      M' = addCons (storePtrMem Mr b 0 q) cs →
      FrB true L (addCons (storePtrMem m₀ b 0 q) cs) A S M' → ptrCellAt M' b 0 8 = some q →
      (∀ b', K b' → b' < (addCons (storePtrMem m₀ b 0 q) cs).next) →
      I (.stmt e k A stk M', log ++ mallocEvs n p sp) →
      Reach (openLTS L E) I W Q (.stmt e k A stk M', log ++ mallocEvs n p sp)) :
    Reach (openLTS L E) I W Q
      (.stmt (.ite (allocNullE (.mk (.var (.global sym none)) tx .lvalue lx) f es fty gen tyg catg lg cst fe' rp
        tC catC lC tA catA lA N fe ty cat loc) t e) k A stk M, log) := by
  have hle := hF.base.chain.next_le
  have hbM : b < M.next := Nat.lt_of_lt_of_le hb hle
  refine reach_iteAllocNull hE hk hrt hvd hvg htC hab hn hF.base.ok hfa hz
    (fun b' hb' => Nat.lt_of_lt_of_le (hK b' hb') hle) hKl hIK hI hIc hIr hW hfs hv
    ⟨⟨.global sym none, tx, lx, rfl, hres, hpt, hdv, hacc⟩, hs⟩ hKb hsh hnl hamb ?_
  intro sp hh p q Mr M' hret hpl hhp hhb ho hokM _ hI'
  obtain ⟨cs, rfl, -⟩ := Observed.eq_addCons ho
  have hk₁ : KeepsH M Mr := KeepsH.mallocRet hF.base.ok.fresh hret
  have hc := ((hF.base.chain.keepsEndB (KeepsB.true_iff.mpr hk₁)).setMem_lt hb 0 (ptrFrags q)).addCons cs
  have hbr : Mr.blocks b = M.blocks b := hk₁.old b hbM
  refine h sp hh p q Mr _ cs hret hpl hhp hhb rfl (hF.ofChain hc hokM fun s hs' => ?_) ?_ (by simpa using hK) hI'
  · have hne : s.b ≠ b := by have := hF.slot_ge hs'; bomega
    show (VerifiedCC.Logic.setMem Mr b 0 (ptrFrags q)).blocks s.b = M.blocks s.b
    rw [setMem_blocks_ne hne]; exact hk₁.old _ (hF.base.slot_lt hs')
  · rw [ptrCellAt_eqB (m := storePtrMem Mr b 0 q) (M := addCons (storePtrMem Mr b 0 q) cs) rfl]
    exact ptrCellAt_storePtrMem (slotAt_eqB hbr hs).readAt q

end

end VerifiedCC.Logic.VCG
