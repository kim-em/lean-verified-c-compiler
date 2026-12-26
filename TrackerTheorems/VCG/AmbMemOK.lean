/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.VCG.AmbExpr
import VerifiedCC.Proof.Progress.Goto

/-!
# The memory invariant of the fragment

The progress proof's memory invariant (`MemOK`) at the scopes of a
statement or expression state, with no frames: kept by every step of the
fragment.
-/

namespace VerifiedCC.Logic.VCG

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast
open TrackerTheorems.Run VerifiedCC.Proof.Progress VerifiedCC.Proof.CStep

theorem breakOut_scopes : ∀ {k : Cont} {bs : List BlockId} {k' : Cont}, k.breakOut = some (bs, k') →
    k.scopes = bs ++ k'.scopes
  | .stop, _, _, h => by simp [Cont.breakOut] at h
  | .seq _ k, _, _, h | .initRest _ _ _ k, _, _, h | .initSlots _ _ _ k, _, _, h => breakOut_scopes (k := k) h
  | .endBlock bs₀ k, _, _, h | .stmtExpr bs₀ _ _ _ _ k, _, _, h => by
    simp only [Cont.breakOut, Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨⟨bs', k''⟩, h', rfl, rfl⟩ := h
    simp [Cont.scopes, breakOut_scopes h']
  | .loopWhile .., _, _, h | .loopDo .., _, _, h | .loopFor .., _, _, h | .endSwitch _, _, _, h => by
    simp only [Cont.breakOut, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h; simp [Cont.scopes]

theorem continueAt_scopes : ∀ {k : Cont} {bs : List BlockId} {k' : Cont}, k.continueAt = some (bs, k') →
    k.scopes = bs ++ k'.scopes
  | .stop, _, _, h => by simp [Cont.continueAt] at h
  | .seq _ k, _, _, h | .initRest _ _ _ k, _, _, h | .initSlots _ _ _ k, _, _, h | .endSwitch k, _, _, h =>
    continueAt_scopes (k := k) h
  | .endBlock bs₀ k, _, _, h | .stmtExpr bs₀ _ _ _ _ k, _, _, h => by
    simp only [Cont.continueAt, Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨⟨bs', k''⟩, h', rfl, rfl⟩ := h
    simp [Cont.scopes, continueAt_scopes h']
  | .loopWhile .., _, _, h | .loopDo .., _, _, h | .loopFor .., _, _, h => by
    simp only [Cont.continueAt, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h; simp

theorem memOK_setBytes {L : Linked} {m : Mem} {cur : List BlockId} {stk : List Frame} {b : BlockId} {blk : Block}
    {off : Nat} {bs : List AByte} (hi : VerifiedCC.Proof.Progress.MemOK L m cur stk) (hb : m.blocks b = some blk) :
    VerifiedCC.Proof.Progress.MemOK L (m.update b (Mem.setBytes blk off bs)) cur stk :=
  (hi.pres (pres_update (blk' := Mem.setBytes blk off bs) hb ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl)).1

/-- The memory invariant at a statement or expression state. -/
def MemAt (L : Linked) : State → Prop
  | .stmt _ k _ _ m | .expr _ _ k _ _ m => VerifiedCC.Proof.Progress.MemOK L m k.scopes []
  | _ => True

set_option maxHeartbeats 1000000 in
/-- **A statement step of the fragment keeps the memory invariant.** -/
theorem stmt_memAt {L : Linked} {E : EnvSpec} {log : List Event} {st : Stmt} {k : Cont} {a : Act}
    {stk : List Frame} {m : Mem} (hf : sfragOK st = true ∧ ContOK k = true) (hi : MemAt L (.stmt st k a stk m))
    {l : Option Event} {s' : State} (hs : Step L E log (.stmt st k a stk m) l s') : MemAt L s' := by
  simp only [MemAt] at hi
  cases hs
  all_goals (try (exfalso; simp_all [sfragOK, ContOK, sfragList, InitOK]; done))
  all_goals (try (exact trivial))
  all_goals (try (simpa [MemAt, Cont.scopes] using hi; done))
  case block hal =>
    have af := allocLocals_facts hal hi.1
    simpa [MemAt, Cont.scopes] using hi.enter af.minv af.keep af.nodup af.fresh af.live
  case nullEnd => simpa [MemAt] using (MemOKAt.freeAll (by simpa [Cont.scopes] using hi)).1
  case breakS hb =>
    rw [breakOut_scopes hb] at hi; exact (MemOKAt.freeAll hi).1
  case continueS hb =>
    rw [continueAt_scopes hb] at hi; exact (MemOKAt.freeAll hi).1
  case initAgg => exact memOK_setBytes hi (by assumption)
  case initIndet => exact memOK_setBytes hi (by assumption)
  case initZero => exact memOK_setBytes hi (by assumption)
  case initZeroBF hw => exact (hi.pres (bfWrite_pres hw)).1
  case initZeroVol =>
    exact ((memOK_setBytes hi (by assumption)).pres (reveal_pres (by assumption))).1

end VerifiedCC.Logic.VCG
