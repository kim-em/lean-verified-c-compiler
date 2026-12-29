/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.VCG.FrameTrack
import TrackerTheorems.VCG.FreeFrame

/-!
# `free` over the tracked frame

`reach_vcg_freeStmt` (`FreeFrame.lean`) frees a block `b` of the
environment's heap below the frame's entry memory's `next`. Every tracked
block of an `FrT` is at or above that `next` (`FrT.ge`), so it is not `b`,
and `free` leaves it as it was (`FreeRet`).

* `FrT.freeRet`: after `free(p)` of such a block, the tracked frame holds
  over the entry memory with `b` dead (`freeEntry`), with the ghost and
  the tracked blocks unchanged.
* `reach_vcgT_freeStmt`: the statement `free(e);` over the tracked frame,
  `reach_vcg_freeStmt` with the continuation's frame tracked.

A tracked block itself lies at or above the entry memory's `next`. Its
life over the tracked frame is the second part of this file:

* `FrT.mallocRet`: after a `malloc` return (`MallocRet`, `n ≠ 0`) the
  tracked frame tracks the new block, the ghost the memory after the call.
* `FrT.freeRet_ge`: after `free(p)` of a tracked block of the
  environment's heap (`FrB.freeRet_ge`), the frame tracks the others, its
  entry memory as it was.
* `reach_vcgT_freeTrackedStmt`: the statement `free(e);` of a tracked
  block.
-/

namespace VerifiedCC.Logic.VCG

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast
  TrackerTheorems.Run

section
variable {L : Linked} {m₀ : Mem} {A : Act} {S : List Scope} {M : Mem} {G : Mem} {T : List BlockId}

/-- **A `free` return (`FreeRet`, `x ≠ 0`) of a block `b` below the entry
memory's `next`**, the return memory `MemOK`, over the tracked frame
(`FrB.freeRet`): no tracked block is `b`, so each is as it was, and the
ghost and the tracked blocks are unchanged. -/
theorem FrT.freeRet (h : FrT true L m₀ A S M G T) {hh : Nat} {c : ExtCall} {x : BitVec 64} {b : BlockId}
    {M' : Mem} (hret : FreeRet M hh c x b M') (hx : x ≠ 0) (hb : b < m₀.next) (hok : MemOK M') :
    FrT true L (freeEntry m₀ M b) A S M' G T := by
  refine ⟨h.fr.freeRet hret hx hb hok, fun t ht => ?_, fun t ht => by simpa using h.ge t ht, h.noSlot, h.some⟩
  have hne : t ≠ b := by have := h.ge t ht; bomega
  rcases hret with ⟨hx0, -⟩ | ⟨-, -, -, -, hold, -⟩
  · exact absurd hx0 hx
  · rw [hold t hne]; exact h.trk t ht

end

section
variable {L : Linked} {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop} {log : List Event}
  {m₀ : Mem} {A : Act} {S : List Scope} {M : Mem} {G : Mem} {T : List BlockId} {k : Cont} {stk : List Frame}
  {bg : BlockId} {vs : List Val} {f : Ast.Expr} {es : Array Ast.Expr} {fty : FunType} {gen : Bool} {ty : QualType}
  {cat : ValueCat} {l : SrcPos}

/-- **`free(e);` over the tracked frame** (`reach_vcg_freeStmt`): the
premises are the untracked rule's, and the continuation gets the tracked
frame over the entry memory with `b` dead (`FrT.freeRet`). -/
theorem reach_vcgT_freeStmt (hF : FrT true L m₀ A S M G T) (hE : E.contract "free" = Libc.free)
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
      FrT true L (freeEntry m₀ M b) A S M' G T →
      I (.stmt .null k A stk M', log ++ freeEvs x sp) →
      Reach (openLTS L E) I W Q (.stmt .null k A stk M', log ++ freeEvs x sp)) :
    Reach (openLTS L E) I W Q (.stmt (.expr (callGE f es fty gen ty cat l)) k A stk M, log) :=
  have hx : x ≠ 0 := fun e => hl.ne_zero hH (by simp [e])
  reach_vcg_freeStmt hF.fr hE hk hrt hvs hab hq hl hb hH hIK hI hIc hIr hW hfs hv
    fun sp hh M' hret hok _ hI' => h sp hh M' hret hok (hF.freeRet hret hx hb hok) hI'

end

/-! ### A tracked block's life: `malloc`, then `free` -/

section
variable {L : Linked} {m₀ : Mem} {A : Act} {S : List Scope} {M : Mem} {G : Mem} {T : List BlockId}

/-- **A `malloc` return** (`MallocRet`, `n ≠ 0`, `FrB.mallocRet`), the
memory after it sound: the tracked frame tracks the new block `M.next`
too, the ghost the memory after the call; each block tracked before is the
old ghost's, and the new block is the environment heap's. -/
theorem FrT.mallocRet (h : FrT true L m₀ A S M G T) {hh : Nat} {c : ExtCall} {n p : BitVec 64} {v : Val}
    {M' : Mem} (hret : MallocRet M hh c n p v M') (hn : n ≠ 0) (hok : MemOK M') :
    FrT true L m₀ A S M' M' (M.next :: T) ∧ (∀ t ∈ T, M'.blocks t = G.blocks t) ∧ HeapBlock M' M.next := by
  have hF' := h.fr.mallocRet hret hok
  rcases hret with ⟨hn0, -⟩ | ⟨-, -, -, -, ⟨⟨blk, hb, -, -, -, ho, -, he, hsh, -⟩, -⟩, hold, -⟩
  · exact absurd hn0 hn
  have hold' : ∀ t ∈ T, M'.blocks t = G.blocks t := fun t ht => by
    rw [hold t (Nat.ne_of_lt (h.lt ht)), h.trk t ht]
  refine ⟨⟨hF', fun _ _ => rfl, fun t ht => ?_, fun t ht => ?_, fun t ht => ?_⟩, hold', blk, hb, ho, hsh, he⟩
  · rcases List.mem_cons.mp ht with rfl | ht
    · exact h.fr.base.chain.next_le
    · exact h.ge t ht
  · rcases List.mem_cons.mp ht with rfl | ht
    · intro s hs e
      have := h.fr.base.slot_lt hs; rw [e] at this; exact Nat.lt_irrefl _ this
    · exact h.noSlot t ht
  · rcases List.mem_cons.mp ht with rfl | ht
    · simp [hb]
    · rw [hold' t ht]; exact h.some t ht

/-- **`free(p)` of a tracked block of the environment's heap** `t`
(`FreeRet`, `x ≠ 0`, `HeapBlock M t`), the memory after it sound: the frame tracks the
others, its entry memory as it was (`FrB.freeRet_ge`). -/
theorem FrT.freeRet_ge (h : FrT true L m₀ A S M G T) {t : BlockId} (ht : t ∈ T) (hhb : HeapBlock M t)
    {hh : Nat} {c : ExtCall} {x : BitVec 64} {M' : Mem} (hret : FreeRet M hh c x t M') (hx : x ≠ 0)
    (hok : MemOK M') : FrT true L m₀ A S M' G (T.filter (· ≠ t)) := by
  have hF' := h.fr.freeRet_ge hret hx (h.ge t ht) hhb hok
  have hT := h.sub (T' := T.filter (· ≠ t)) fun u hu => (List.mem_filter.mp hu).1
  refine ⟨hF', fun u hu => ?_, hT.ge, hT.noSlot, hT.some⟩
  have hne : u ≠ t := by simpa using (List.mem_filter.mp hu).2
  rcases hret with ⟨hx0, -⟩ | ⟨-, -, -, -, hold, -⟩
  · exact absurd hx0 hx
  · rw [hold u hne]; exact hT.trk u hu

end

section
variable {L : Linked} {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop} {log : List Event}
  {m₀ : Mem} {A : Act} {S : List Scope} {M : Mem} {G : Mem} {T : List BlockId} {k : Cont} {stk : List Frame}
  {bg : BlockId} {vs : List Val} {f : Ast.Expr} {es : Array Ast.Expr} {fty : FunType} {gen : Bool} {ty : QualType}
  {cat : ValueCat} {l : SrcPos}

/-- **`free(e);` of a tracked block** (`reach_freeG` over the tracked
frame): `reach_vcg_freeStmt`'s premises, the block `b` tracked
(`b ∈ T`) in place of below the entry memory's `next`. The continuation
gets the tracked frame over the same entry memory, `b` no longer tracked
(`FrT.freeRet_ge`; `b` is the environment heap's by `HeapLive`). -/
theorem reach_vcgT_freeTrackedStmt (hF : FrT true L m₀ A S M G T) (hE : E.contract "free" = Libc.free)
    (hk : ExtOK L E A "free" fty bg es vs M) (hrt : fty.ret.ty.nonAtomic = .void) {q : Ptr} (hvs : vs = [.ptr q])
    {x : BitVec 64}
    (hab : ∀ abis, ToAbiList L.target (L.comps A.unit) (L.enums A.unit) M ((argTys es).zip vs) M abis →
      abis = [.mk 64 x])
    {b : BlockId} {nb : Nat} (hq : HeapPtr M q b) (hl : HeapLive M b nb x.toNat) (ht : b ∈ T)
    (hH : HeapOK M log)
    (hIK : IKeep I K) (hI : I (.stmt (.expr (callGE f es fty gen ty cat l)) k A stk M, log))
    (hIc : ∀ s sp, I (s, log) → I (s, log ++ [.extCall "free" [.mk 64 x] sp]))
    (hIr : ∀ s sp M', memOf s = some M' → NoHeapAt M' x.toNat → I (s, log) → I (s, log ++ freeEvs x sp))
    (hW : ∀ c', FreeW c' → W c')
    (hfs : FnG ⟨L, A⟩ M bg f (.src f)) (hv : argVals ⟨L, A⟩ M es.toList = some vs)
    (h : ∀ sp hh M', FreeRet M hh ⟨A.unit, fty, argTys es, vs⟩ x b M' → MemOK M' →
      FrT true L m₀ A S M' G (T.filter (· ≠ b)) →
      I (.stmt .null k A stk M', log ++ freeEvs x sp) →
      Reach (openLTS L E) I W Q (.stmt .null k A stk M', log ++ freeEvs x sp)) :
    Reach (openLTS L E) I W Q (.stmt (.expr (callGE f es fty gen ty cat l)) k A stk M, log) := by
  have hhb : HeapBlock M b := by
    obtain ⟨blk, hb, -, -, -, ho, -, he, hsh, -⟩ := hl
    exact ⟨blk, hb, ho, hsh, he⟩
  have hx : x ≠ 0 := fun e => hl.ne_zero hH (by simp [e])
  exact Only.reachSame hIK only_exprS rfl rfl hI fun hI₀ =>
    reach_freeG notAsm_discard hE hk hrt hvs hab (.inr ⟨nb, hq, hl⟩) hF.fr.base.ok hH hIK hI₀ hIc hIr hW hfs hv
      fun sp hh M' _ _ _ hret hokM _ hI₁ =>
        Only.reachSame hIK only_discardV rfl rfl hI₁ (h sp hh M' hret hokM (hF.freeRet_ge ht hhb hret hx hokM))

end

end VerifiedCC.Logic.VCG
