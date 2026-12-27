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

Freeing a tracked block itself, which lies at or above the entry memory's
`next`, is outside this rule.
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
    {b : BlockId} {nb : Nat} (hq : HeapPtr M q b) (hl : HeapLive M b nb x.toNat)
    (hml : Libc.mallocLive log x.toNat = true) (hx : x ≠ 0) (hb : b < m₀.next) (hne : HeapNonEmpty M)
    (hIK : IKeep I K) (hI : I (.stmt (.expr (callGE f es fty gen ty cat l)) k A stk M, log))
    (hIc : ∀ s sp, I (s, log) → I (s, log ++ [.extCall "free" [.mk 64 x] sp]))
    (hIr : ∀ s sp, I (s, log) → I (s, log ++ freeEvs x sp))
    (hW : ∀ c', FreeW c' → W c')
    (hfs : FnG ⟨L, A⟩ M bg f (.src f)) (hv : argVals ⟨L, A⟩ M es.toList = some vs)
    (h : ∀ sp hh M', FreeRet M hh ⟨A.unit, fty, argTys es, vs⟩ x b M' → MemOK M' →
      FrT true L (freeEntry m₀ M b) A S M' G T →
      I (.stmt .null k A stk M', log ++ freeEvs x sp) →
      Reach (openLTS L E) I W Q (.stmt .null k A stk M', log ++ freeEvs x sp)) :
    Reach (openLTS L E) I W Q (.stmt (.expr (callGE f es fty gen ty cat l)) k A stk M, log) :=
  reach_vcg_freeStmt hF.fr hE hk hrt hvs hab hq hl hml hx hb hne hIK hI hIc hIr hW hfs hv
    fun sp hh M' hret hok _ hI' => h sp hh M' hret hok (hF.freeRet hret hx hb hok) hI'

end

end VerifiedCC.Logic.VCG
