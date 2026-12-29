/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.VCG.AllocStatic
import TrackerTheorems.VCG.ReachAsg

/-!
# `free` and the statics, over the heap frame

The prefix of nauty's `DYNALLOC1` (`if (name_sz) free(name); name_sz = sz;`)
on the heap mode's frame (`FrB true`), its variables statics of the unit.

* A block below the frame's entry memory's `next` replaced on both sides
  (`KeepsH.update_lt`, `Pushed.update_lt`, `ChainB.update_lt`), as a write
  is (`ChainB.setMem_lt`).
* `FrB.freeRet`: after `free(p)` of a live block `b` below the entry
  memory's `next` (`FreeRet`, `p` not null), the heap mode's frame holds,
  its entry memory with `b` dead too (`freeEntry`): what the caller later
  sees includes the free.
* `FrB.freeRet_ge`: the same for a block of the environment's heap at
  or above the entry memory's `next`, its entry memory as it was (`ChainB.free_ge`, `ChainB.update_heap_ge`).
* `reach_vcg_freeStmt`: the statement `free(e);` for `e`'s value `q` a
  pointer to the start of a live block of the environment's heap
  (`HeapPtr`, `HeapLive`, live in the trace) below the entry memory's
  `next` (`reach_freeG` over the frame).
* `pv_static`, `ptrv_static`: the value of a static variable of the
  unit, an integer or a pointer, is its cell's; `reach_vcg_assignStatic`:
  `x = e;` for an integer static `x` below the entry memory's `next`, the
  continuation at the written memory (not an opaque one, so that the
  caller keeps the facts on the other statics it has).
-/

namespace VerifiedCC.Logic.VCG

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast
  TrackerTheorems.Run

/-! ### A block of the caller replaced on both sides -/

/-- **A block below `m₁.next` replaced on both sides.** -/
theorem KeepsH.update_lt {m₁ m₂ : Mem} (h : KeepsH m₁ m₂) {b : BlockId} (hb : b < m₁.next) (blk : Block) :
    KeepsH (m₁.update b blk) (m₂.update b blk) where
  next_le := h.next_le
  old b' hb' := by
    show (if b' = b then some blk else m₂.blocks b') = (if b' = b then some blk else m₁.blocks b')
    rw [h.old b' hb']
  dead b' blk' hb' h' := by
    have hne : b' ≠ b := by have : m₁.next ≤ b' := hb'; bomega
    simp only [Mem.update, hne, ite_false] at h'
    exact h.dead b' blk' hb' h'
  priv b' blk' hb' h' := by
    have hne : b' ≠ b := by have : m₁.next ≤ b' := hb'; bomega
    simp only [Mem.update, hne, ite_false] at h'
    exact h.priv b' blk' hb' h'
  fresh b' hb' := by
    have hne : b' ≠ b := by have := h.next_le; have : m₂.next ≤ b' := hb'; bomega
    simp only [Mem.update, hne, ite_false]
    exact h.fresh b' hb'
  clock_le := h.clock_le
  ambNext_le := h.ambNext_le
  rest := by
    have e := h.rest
    calc keepRest (m₁.update b blk) (m₂.update b blk) = { keepRest m₁ m₂ with blocks := (m₁.update b blk).blocks } :=
          rfl
      _ = m₁.update b blk := by rw [e]; rfl

/-- **A block below `m.next` replaced on both sides of a push.** -/
theorem _root_.VerifiedCC.Logic.Pushed.update_lt {m E : Mem} {k : Nat} (h : Pushed m E k) {b : BlockId} (hb : b < m.next) (blk : Block) :
    Pushed (m.update b blk) (E.update b blk) k where
  next := h.next
  clock := h.clock
  old b' hb' := by
    show (if b' = b then some blk else E.blocks b') = (if b' = b then some blk else m.blocks b')
    rw [h.old b' hb']
  new b' h1 h2 := by
    have hne : b' ≠ b := by have : m.next ≤ b' := h1; bomega
    simp only [Mem.update, hne, ite_false]
    exact h.new b' h1 h2
  rest := by
    have e := h.rest
    cases m; cases E
    simp only [Mem.update, Mem.mk.injEq] at e ⊢
    simp_all
  ext := h.ext

theorem isAlive_update_ne {M : Mem} {b c : BlockId} {blk : Block} (h : M.isAlive c) (hne : c ≠ b) :
    (M.update b blk).isAlive c := by
  obtain ⟨blk', hb, hal⟩ := h
  exact ⟨blk', by simp [Mem.update, hne, hb], hal⟩

/-- **A block of the caller replaced at every memory of the chain**, in
the heap mode. -/
theorem ChainB.update_lt {m M : Mem} {sc : List (BlockId × Nat)} (h : ChainB true m sc M) {b : BlockId}
    (hb : b < m.next) (blk : Block) : ChainB true (m.update b blk) sc (M.update b blk) := by
  induction h with
  | top hk => exact .top (KeepsH.update_lt hk hb blk)
  | @push m P E M k sc hk hp ha hc ih =>
    have hP : b < P.next := Nat.lt_of_lt_of_le hb hk.next_le
    have e : (P.update b blk).next = P.next := rfl
    have := ChainB.push (heap := true) (KeepsH.update_lt hk hb blk) (hp.update_lt hP blk)
      (fun b' h1 h2 => isAlive_update_ne (ha b' (e ▸ h1) (e ▸ h2)) (by have : P.next ≤ b' := h1; bomega))
      (ih (by rw [hp.next]; exact Nat.lt_of_lt_of_le hP (Nat.le_add_right _ _)))
    rwa [e] at this

/-! ### A block of the environment's heap at or above the entry memory's `next` replaced -/

/-- **The block `b` of the end memory, `m.next ≤ b < M.next`, set to a
block of the environment's heap** (`EnvHeap`), whatever was there before:
`KeepsH` asks of a block in that range only that it is the environment
heap's, or dead with a death before the clock (`dead`) and private
(`priv`), and the new one is the heap's. -/
theorem KeepsH.update_heap_ge {m M : Mem} (h : KeepsH m M) {b : BlockId} (hb : m.next ≤ b) (hbM : b < M.next)
    {blk : Block} (he : EnvHeap blk) : KeepsH m (M.update b blk) where
  next_le := h.next_le
  old b' hb' := by
    have hne : b' ≠ b := by bomega
    simp only [Mem.update, hne, ite_false]
    exact h.old b' hb'
  dead b' blk' hb' h' := by
    by_cases e : b' = b
    · subst e; simp only [Mem.update, ite_true, Option.some.injEq] at h'; subst h'; exact .inl he
    · simp only [Mem.update, e, ite_false] at h'; exact h.dead b' blk' hb' h'
  priv b' blk' hb' h' := by
    by_cases e : b' = b
    · subst e; simp only [Mem.update, ite_true, Option.some.injEq] at h'; subst h'; exact .inl he
    · simp only [Mem.update, e, ite_false] at h'; exact h.priv b' blk' hb' h'
  fresh b' hb' := by
    have hne : b' ≠ b := by have : M.next ≤ b' := hb'; bomega
    simp only [Mem.update, hne, ite_false]
    exact h.fresh b' hb'
  clock_le := h.clock_le
  ambNext_le := h.ambNext_le
  rest := h.rest

/-- **A shared block of the chain's end memory at or above the chain's
entry memory's `next`, replaced by a block of the environment's heap**:
it is no open scope's block (those are private, `Pushed.new`), so it lies
in a link before the first scope, between two, or after the last. The
chain holds with the memories from that link's output on replaced too
(`KeepsH.update_heap_ge` at that output, `Pushed.update_lt` and
`ChainB.update_lt` after it). -/
theorem ChainB.update_heap_ge {m M : Mem} {sc : List (BlockId × Nat)} (h : ChainB true m sc M) {b : BlockId}
    (hb : m.next ≤ b) (hbM : b < M.next) (hsh : ∃ blk₀, M.blocks b = some blk₀ ∧ blk₀.shared = true)
    {blk : Block} (he : EnvHeap blk) : ChainB true m sc (M.update b blk) := by
  induction h with
  | top hk => exact .top (KeepsH.update_heap_ge hk hb hbM he)
  | @push m P E M k sc hk hp ha hc ih =>
    by_cases hP : b < P.next
    · have e : (P.update b blk).next = P.next := rfl
      have hE : b < E.next := by rw [hp.next]; exact Nat.lt_of_lt_of_le hP (Nat.le_add_right _ _)
      have := ChainB.push (heap := true) (KeepsH.update_heap_ge hk hb hP he) (hp.update_lt hP blk)
        (fun b' h1 h2 => isAlive_update_ne (ha b' (e ▸ h1) (e ▸ h2)) (by have : P.next ≤ b' := h1; bomega))
        (hc.update_lt hE blk)
      rwa [e] at this
    · by_cases hk' : b < P.next + k
      · exfalso
        obtain ⟨blk₀, h0, hs0⟩ := hsh
        obtain ⟨blk', hE', hs', -⟩ := hp.new b (by bomega) hk'
        have : M.blocks b = E.blocks b := hc.blocks_lt (by rw [hp.next]; exact hk')
        rw [this, hE'] at h0; cases h0
        rw [hs'] at hs0; cases hs0
      · exact .push hk hp ha (ih (by rw [hp.next]; bomega) hbM hsh)

/-! ### `free` keeps the frame -/

/-- The block `b` of `M` dead, as `free` leaves it (`Mem.free`, `died` the
clock of the call). -/
def freedBlk (M : Mem) (blk : Block) : Block := { blk with alive := false, died := some M.clock }

/-- **The entry memory after `free` of the block `b`** of the memory `M`
of the call: `b` as `free` leaves it. -/
def freeEntry (m₀ M : Mem) (b : BlockId) : Mem :=
  match M.blocks b with
  | some blk => m₀.update b (freedBlk M blk)
  | none => m₀

@[simp] theorem freeEntry_next (m₀ M : Mem) (b : BlockId) : (freeEntry m₀ M b).next = m₀.next := by
  unfold freeEntry; split <;> rfl

theorem freeEntry_blocks_ne {m₀ M : Mem} {b b' : BlockId} (h : b' ≠ b) : (freeEntry m₀ M b).blocks b' = m₀.blocks b' := by
  unfold freeEntry; split <;> simp [Mem.update, h]

/-- **The memory after `free` of a block below `M.next`** keeps `M` with
the block dead. -/
theorem KeepsH.freeMem {M : Mem} (hf : Mem.Fresh M) {b : BlockId} (hb : b < M.next) {blk : Block} (hh : Nat)
    (c : ExtCall) : KeepsH (M.update b (freedBlk M blk)) (freeMem M hh c b blk) where
  next_le := Nat.le_refl _
  old _ _ := rfl
  dead b' blk' hb' h' := by
    have hne : b' ≠ b := by have : M.next ≤ b' := hb'; bomega
    change (if b' = b then _ else M.blocks b') = _ at h'
    simp only [hne, ite_false, hf b' hb'] at h'; cases h'
  priv b' blk' hb' h' := by
    have hne : b' ≠ b := by have : M.next ≤ b' := hb'; bomega
    change (if b' = b then _ else M.blocks b') = _ at h'
    simp only [hne, ite_false, hf b' hb'] at h'; cases h'
  fresh b' hb' := by
    have hne : b' ≠ b := by have : M.next ≤ b' := hb'; bomega
    change (if b' = b then _ else M.blocks b') = _
    simp only [hne, ite_false]; exact hf b' hb'
  clock_le := Nat.le_succ _
  ambNext_le := Nat.le_refl _
  rest := rfl

section
variable {L : Linked} {m₀ : Mem} {A : Act} {S : List Scope} {M : Mem}

/-- **`free(p)` of a live block `b` below the entry memory's `next`**, `p`
not null (`FreeRet`), the memory after it sound: the heap mode's frame
holds, its entry memory with `b` dead too (`freeEntry`). -/
theorem FrB.freeRet (hF : FrB true L m₀ A S M) {hh : Nat} {c : ExtCall} {x : BitVec 64} {b : BlockId} {M' : Mem}
    (hret : FreeRet M hh c x b M') (hx : x ≠ 0) (hb : b < m₀.next) (hok : MemOK M') :
    FrB true L (freeEntry m₀ M b) A S M' := by
  rcases hret with ⟨hx0, -⟩ | ⟨-, blk, hbM, -, hold, rfl⟩
  · exact absurd hx0 hx
  have hbM' : b < M.next := Nat.lt_of_lt_of_le hb hF.base.chain.next_le
  have hc := (hF.base.chain.update_lt hb (freedBlk M blk)).keepsEndB
    (KeepsB.true_iff.mpr (KeepsH.freeMem hF.base.ok.fresh hbM' hh c))
  have he : freeEntry m₀ M b = m₀.update b (freedBlk M blk) := by simp [freeEntry, hbM]
  rw [he]
  refine hF.ofChain hc hok fun s hs => hold _ ?_
  have := hF.slot_ge hs; bomega

/-- **`free` of a block of the environment's heap at or above the chain's
entry memory's `next`** (the block dead, as `free` leaves it): the chain
holds, its entry memory as it was.

The block is at or above the entry memory's `next`, so it was created
after this frame's entry. A caller's `KeepsOn` over this frame's call,
from that entry memory, asks nothing of it through `old` or `shape`: those
apply below their input's `next`. At or above it, `KeepsOn` asks only
`dead` and `priv`, which the freed block meets through `EnvHeap`. -/
theorem ChainB.free_ge {m M : Mem} {sc : List (BlockId × Nat)} (h : ChainB true m sc M) {b : BlockId}
    (hb : m.next ≤ b) {blk : Block} (hbM : M.blocks b = some blk) (he : EnvHeap blk) :
    ChainB true m sc (M.update b (freedBlk M blk)) := by
  have hlt : b < M.next := by
    refine Nat.lt_of_not_le fun hle => ?_
    rw [h.fresh b hle] at hbM; cases hbM
  exact h.update_heap_ge hb hlt ⟨blk, hbM, he.2.1⟩ he

/-- **`free(p)` of a block of the environment's heap at or above the
entry memory's `next`**, `p` not null (`FreeRet`, `x ≠ 0`), the memory
after it sound: the heap mode's frame holds, its entry memory as it was
(`ChainB.free_ge`). The block is no slot's: slots are private. -/
theorem FrB.freeRet_ge (hF : FrB true L m₀ A S M) {hh : Nat} {c : ExtCall} {x : BitVec 64} {b : BlockId}
    {M' : Mem} (hret : FreeRet M hh c x b M') (hx : x ≠ 0) (hge : m₀.next ≤ b) (hhb : HeapBlock M b)
    (hok : MemOK M') : FrB true L m₀ A S M' := by
  rcases hret with ⟨hx0, -⟩ | ⟨-, blk, hbM, -, hold, rfl⟩
  · exact absurd hx0 hx
  obtain ⟨blk₀, hb0, he⟩ := hhb
  rw [hbM] at hb0; cases hb0
  have hbM' : b < M.next := by
    refine Nat.lt_of_not_le fun hle => ?_
    rw [hF.base.ok.fresh b hle] at hbM; cases hbM
  have hc := (hF.base.chain.free_ge hge hbM he).keepsEndB
    (KeepsB.true_iff.mpr (KeepsH.freeMem hF.base.ok.fresh hbM' hh c))
  refine hF.ofChain hc hok fun s hs => ?_
  have hne : s.b ≠ b := by
    intro e
    obtain ⟨c', k, hck, h1, h2⟩ := hF.base.live s hs
    obtain ⟨-, hsh⟩ := hF.base.chain.live hck h1 h2
    rw [e] at hsh
    have h2 := he.2.1
    rw [hsh blk hbM] at h2; cases h2
  exact hold _ hne

end

/-! ### The statement `free(e);` -/

section
variable {L : Linked} {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop} {log : List Event}
  {m₀ : Mem} {A : Act} {S : List Scope} {M : Mem} {k : Cont} {stk : List Frame} {bg : BlockId} {vs : List Val}
  {f : Ast.Expr} {es : Array Ast.Expr} {fty : FunType} {gen : Bool} {ty : QualType} {cat : ValueCat} {l : SrcPos}

/-- **`free(e);`** (module documentation), `e`'s value `q` a pointer to
the start of a live block `b` of the environment's heap of address `x`,
`b` below the frame's entry memory's `next`, under the heap invariant
(`HeapOK`: `x` is then not null and live in the trace);
the call's premises are `reach_freeG`'s at the frame's memory `M`. Every
execution goes on after the statement in a memory `M'` that `FreeRet`
gives (the block dead, every other block as it was), the frame holding
with its entry memory with `b` dead (`FrB.freeRet`), the trace extended
by the call's events. -/
theorem reach_vcg_freeStmt (hF : FrB true L m₀ A S M) (hE : E.contract "free" = Libc.free)
    (hk : ExtOK L E A "free" fty bg es vs M) (hrt : fty.ret.ty.nonAtomic = .void) {q : Ptr} (hvs : vs = [.ptr q])
    {x : BitVec 64}
    (hab : ∀ abis, ToAbiList L.target (L.comps A.unit) (L.enums A.unit) M ((argTys es).zip vs) M abis →
      abis = [.mk 64 x])
    {b : BlockId} {nb : Nat} (hq : HeapPtr M q b) (hl : HeapLive M b nb x.toNat) (hb : b < m₀.next)
    (hH : HeapOK M log)
    (hIK : IKeep I K) (hI : I (.stmt (.expr (callGE f es fty gen ty cat l)) k A stk M, log))
    (hIc : ∀ s sp, I (s, log) → I (s, log ++ [.extCall "free" [.mk 64 x] sp]))
    (hIr : ∀ s sp M', memOf s = some M' → NoHeapAt M' x.toNat → I (s, log) → I (s, log ++ freeEvs x sp))
    (hW : ∀ c', FreeW c' → W c')
    (hfs : FnG ⟨L, A⟩ M bg f (.src f)) (hv : argVals ⟨L, A⟩ M es.toList = some vs)
    (h : ∀ sp hh M', FreeRet M hh ⟨A.unit, fty, argTys es, vs⟩ x b M' → MemOK M' →
      FrB true L (freeEntry m₀ M b) A S M' →
      I (.stmt .null k A stk M', log ++ freeEvs x sp) →
      Reach (openLTS L E) I W Q (.stmt .null k A stk M', log ++ freeEvs x sp)) :
    Reach (openLTS L E) I W Q (.stmt (.expr (callGE f es fty gen ty cat l)) k A stk M, log) :=
  have hx : x ≠ 0 := fun e => hl.ne_zero hH (by simp [e])
  Only.reachSame hIK only_exprS rfl rfl hI fun hI₀ =>
    reach_freeG notAsm_discard hE hk hrt hvs hab (.inr ⟨nb, hq, hl⟩) hF.base.ok hH hIK hI₀ hIc hIr hW hfs hv
      fun sp hh M' _ _ _ hret hokM _ hI₁ =>
        Only.reachSame hIK only_discardV rfl rfl hI₁ (h sp hh M' hret hokM (hF.freeRet hret hx hb hokM))

end

/-! ### Statics -/

section
variable {L : Linked} {A : Act} {M : Mem} {sym : String} {b : BlockId} {t t' : QualType} {l l' : SrcPos} {f₁ f₂ : Bool}
  {rp : List ConvKind} {c : ValueCat}

/-- A static not declared `volatile` designates no volatile object. -/
theorem volFree_global {X : Ctx} {s : String} {t : QualType} {l : SrcPos} (h : declVol X (.global s none) = false) :
    volFree X (.mk (.var (.global s none)) t .lvalue l) = true := by
  simp only [declVol] at h
  cases e : X.L.units[X.act.unit]? with
  | none => simp [e] at h
  | some P =>
    simp only [e] at h
    simp only [volFree, namedObj, e]
    cases e' : P.globals.toList.find? (·.symbol == s) <;> simp_all

/-- **The value of an integer static**: its cell's. -/
theorem pv_static (hres : L.resolve A.unit sym = some b) (ht : intTy t = true)
    (hd : declVol ⟨L, A⟩ (.global sym none) = false) {n : Nat} {sg : Bool} {al : Nat}
    (hacc : accessOf L.target (L.enums A.unit) t = some (.int n sg, al)) {z : Int} (hc : cellVal M b n sg al = some z) :
    pureVal ⟨L, A⟩ M (.mk (.conv .lvalue (.mk (.var (.global sym none)) t .lvalue l) f₁ f₂ rp) t' c l') = some z := by
  simp only [pureVal]
  rw [readVal_eq ht hd hres hacc]; exact hc

/-- **The value of a pointer static**: its cell's whole pointer. -/
theorem ptrv_static (hres : L.resolve A.unit sym = some b) (ht : ptrTy t = true)
    (hd : declVol ⟨L, A⟩ (.global sym none) = false) (hacc : accessOf L.target (L.enums A.unit) t = some (.ptr, 8))
    {q : Ptr} (hc : ptrCellAt M b 0 8 = some q) :
    ptrVal ⟨L, A⟩ M (.mk (.conv .lvalue (.mk (.var (.global sym none)) t .lvalue l) f₁ f₂ rp) t' c l') = some q := by
  simp [ptrVal, readPtr, ht, hd, refBlock, hres, hacc, hc]

end

section
variable {L : Linked} {heap : Bool} {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop}
  {log : List Event} {m₀ : Mem} {A : Act} {S : List Scope} {M : Mem} {k : Cont} {stk : List Frame}

/-- **`x = e;` for an integer static `x`** of the unit, its block `b`
below the frame's entry memory's `next`, its cell a writable slot of `n`
bytes aligned to `al`, unshared and not protected, `e` pure of value `v`:
the frame holds after the store with its entry memory written too
(`FrB.setMem_lt`), at the written memory. -/
theorem reach_vcg_assignStatic (hIK : IKeep I K) (hF : FrB heap L m₀ A S M) {sym : String} {b : BlockId}
    (hres : L.resolve A.unit sym = some b) (hd : declVol ⟨L, A⟩ (.global sym none) = false) {t : QualType}
    {lx : SrcPos} (ht : intTy t = true) {n : Nat} {sg : Bool} {al : Nat}
    (hacc : accessOf L.target (L.enums A.unit) t = some (.int n sg, al)) (hs : SlotAt M b 0 n al)
    (hb : b < m₀.next) (hsh : ∀ blk, M.blocks b = some blk → blk.shared = false) (hKb : ¬ K b)
    {rhs : Ast.Expr} {v : Int} (hv : pureVal ⟨L, A⟩ M rhs = some v) {ty : QualType} {cat : ValueCat} {loc : SrcPos}
    (hI : I (.stmt (.expr (.mk (.assign (.mk (.var (.global sym none)) t .lvalue lx) rhs) ty cat loc)) k A stk M, log))
    (h : FrB heap L (VerifiedCC.Logic.setMem m₀ b 0 ((bytesOfInt n v).map AByte.int)) A S
        (VerifiedCC.Logic.setMem M b 0 ((bytesOfInt n v).map AByte.int)) →
      I (.stmt .null k A stk (VerifiedCC.Logic.setMem M b 0 ((bytesOfInt n v).map AByte.int)), log) →
      Reach (openLTS L E) I W Q
        (.stmt .null k A stk (VerifiedCC.Logic.setMem M b 0 ((bytesOfInt n v).map AByte.int)), log)) :
    Reach (openLTS L E) I W Q
      (.stmt (.expr (.mk (.assign (.mk (.var (.global sym none)) t .lvalue lx) rhs) ty cat loc)) k A stk M, log) :=
  reach_assignLStmt hIK (asgL_int (locVal_var hres) (volFree_global hd) ht hacc hs hv) hKb hI
    (h (hF.setMem_lt hb hsh 0 _))

end

end VerifiedCC.Logic.VCG
