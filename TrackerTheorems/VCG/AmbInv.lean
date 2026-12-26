/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.VCG.AmbExpr
import TrackerTheorems.VCG.OwnKeep
import TrackerTheorems.VCG.AmbExprInv
import TrackerTheorems.VCG.AmbMemOK

/-!
# The state facts of the fragment, kept by its steps

`StInv`: the scopes not yet left are the units' blocks (`ScopeOK`), and
the types initialised are of the fragment (`ContTy`, `ActTy`, `ECTy`).
A statement step of the fragment keeps them (`stmt_inv`).
-/

namespace VerifiedCC.Logic.VCG

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast
open TrackerTheorems.Run VerifiedCC.Logic.VCG.Own

/-- The state facts of the fragment. -/
def StInv (L : Linked) : State → Prop
  | .stmt _ k a _ m => ScopeOK m k ∧ ContTy (TyOK L a.unit) k ∧ ActTy L a
  | .expr _ c k a _ m => ScopeOK m k ∧ ContTy (TyOK L a.unit) k ∧ ActTy L a ∧ ECTy c
  | _ => True

theorem ScopeOK.keep {m m' : Mem} {k k' : Cont} (h : ScopeOK m k) (ho : OwnKeep m m')
    (hs : ∀ b ∈ k'.scopes, b ∈ k.scopes) : ScopeOK m' k' := by
  intro b hb
  obtain ⟨hlt, blk, hblk, hown⟩ := h b (hs b hb)
  obtain ⟨blk', hb', -, ho'⟩ := ho.2 b blk hlt hblk
  exact ⟨Nat.lt_of_lt_of_le hlt ho.1, blk', hb', ho' ▸ hown⟩

/-- The blocks of an allocation of locals: new, the units'; the
activation's unit and body kept. -/
theorem allocLocals_spec {L : Linked} {a : Act} {m : Mem} {xs : List String} {a' : Act} {m' : Mem} {bs : List BlockId}
    (h : AllocLocals L a m xs a' m' bs) :
    OwnKeep m m' ∧ a'.unit = a.unit ∧ a'.body = a.body ∧
      ∀ b ∈ bs, b < m'.next ∧ ∃ blk, m'.blocks b = some blk ∧ blk.owner = .unit := by
  induction h with
  | nil => exact ⟨OwnKeep.refl _, rfl, rfl, by simp⟩
  | @cons a m x xs lv n a' m' bs _ _ _ _ ih =>
    obtain ⟨ho, hu, hb, hbs⟩ := ih
    refine ⟨(owk_alloc _ _ _ _ _ _ _).trans ho, hu, hb, fun b hb' => ?_⟩
    rcases List.mem_cons.mp hb' with rfl | hb'
    · have hlt : (m.alloc n (localAlign L.target (L.comps a.unit) (L.enums a.unit) lv) (L.declTy a.unit lv.type)
          (.object true) .unit (regLikeIn a.body lv)).2 < (m.alloc n (localAlign L.target (L.comps a.unit) (L.enums a.unit) lv) (L.declTy a.unit lv.type)
          (.object true) .unit (regLikeIn a.body lv)).1.next := Nat.lt_succ_self _
      obtain ⟨blk', h₁, -, h₂⟩ := ho.2 _ _ hlt (by simp only [Mem.alloc, Mem.update, ↓reduceIte]; rfl)
      exact ⟨Nat.lt_of_lt_of_le hlt ho.1, blk', h₁, h₂.trans rfl⟩
    · exact hbs b hb'

theorem ActTy.bind {L : Linked} {a a' : Act} (h : ActTy L a) (hu : a'.unit = a.unit) (hb : a'.body = a.body) :
    ActTy L a' := by
  intro x lv hx
  have : a'.localVar x = a.localVar x := by simp [Act.localVar, hb]
  rw [hu]; exact h x lv (this ▸ hx)

set_option maxHeartbeats 1000000 in
/-- **A statement step of the fragment keeps the state facts.** -/
theorem stmt_inv {L : Linked} {E : EnvSpec} {log : List Event} {st : Stmt} {k : Cont} {a : Act}
    {stk : List Frame} {m : Mem} (hf : sfragOK st = true ∧ ContOK k = true) (hi : StInv L (.stmt st k a stk m))
    {l : Option Event} {s' : State} (hs : Step L E log (.stmt st k a stk m) l s') : StInv L s' := by
  have hown := ownKeep_step hs m
  obtain ⟨hsc, hty, hact⟩ := hi
  cases hs
  all_goals (try (exfalso; simp_all [sfragOK, ContOK, sfragList, InitOK]; done))
  all_goals (try (exact trivial))
  all_goals (try (exact ⟨hsc.keep (hown _ rfl rfl) (fun b hb => by simp_all [Cont.scopes]), by simpa [ContTy] using hty, hact⟩; done))
  all_goals (try (exact ⟨hsc.keep (hown _ rfl rfl) (fun b hb => by simp_all [Cont.scopes]), by simpa [ContTy] using hty, hact, trivial⟩; done))
  case initEarly =>
    exfalso; simp only [ContOK, Bool.and_eq_true, decide_eq_true_eq, List.length_cons] at hf; omega
  case breakS =>
    obtain ⟨-, -, hs', hk'⟩ := breakOut_spec ‹_› hf.2
    exact ⟨hsc.keep (hown _ rfl rfl) hs', hk' _ hty, hact⟩
  case continueS =>
    obtain ⟨-, -, hs', hk'⟩ := continueAt_spec ‹_› hf.2
    exact ⟨hsc.keep (hown _ rfl rfl) hs', hk' _ hty, hact⟩
  case initNil => exact ⟨fun b hb => hsc b (by simpa [Cont.scopes] using hb), hty.2, hact⟩
  case initAgg => exact ⟨hsc.keep (hown _ rfl rfl) (fun b hb => by simpa [Cont.scopes] using hb),
    ⟨(hact _ _ ‹_›).1, hty⟩, hact⟩
  case initS => exact ⟨fun b hb => hsc b (by simpa [Cont.scopes] using hb), ⟨(hact _ _ ‹_›).1, hty⟩, hact⟩
  case initStore =>
    refine ⟨fun b hb => hsc b (by simpa [Cont.scopes] using hb), ⟨hty.1, hty.2⟩, hact, ?_⟩
    obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := hty.1.2 _ _ _ ‹_›
    simp only [ECTy, inheritVol, inheritsVol, h₃, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    exact ⟨h₂, h₄, h₅⟩
  case block =>
    obtain ⟨ho, hu, hb, hbs⟩ := allocLocals_spec ‹_›
    refine ⟨fun b hb' => ?_, by simpa [ContTy, hu] using hty, hact.bind hu hb⟩
    simp only [Cont.scopes, List.mem_append] at hb'
    rcases hb' with hb' | hb'
    · obtain ⟨h₁, blk, h₂, h₃⟩ := hbs b hb'
      exact ⟨h₁, blk, h₂, by rw [h₃]; decide⟩
    · exact (hsc.keep ho (fun _ h => h)) b hb'


end VerifiedCC.Logic.VCG

namespace VerifiedCC.Logic.VCG
open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast
open TrackerTheorems.Run VerifiedCC.Logic.VCG.Own

/-- Close a goal whose step needs a redex outside the fragment. -/
macro "frag_vac " h:term : tactic =>
  `(tactic| (exfalso; first
    | exact plug_builtin ‹_› $h
    | exact plugRet_builtin ‹_› $h
    | exact plug_call ‹_› $h
    | exact callStep_frag ‹_› $h
    | exact plug_stmtExpr ‹_› $h
    | exact plug_volStep ‹_› ‹_› $h
    | exact plug_volRedex ‹_› ‹_› $h
    | exact plugRet_atomicStep ‹_› ‹_› $h
    | exact plugRet_atomicVolStep ‹_› ‹_› $h
    | exact plug_atomicRedex ‹_› ‹_› $h
    | exact plug_atomicUBSome ‹_› ‹_› $h
    | exact plug2_volRMW ‹_› ‹_› $h
    | exact plug_volRMWRedex ‹_› ‹_› $h))

set_option maxHeartbeats 1000000 in
theorem expr_inv {L : Linked} {E : EnvSpec} {log : List Event} {e : RExpr} {c : ExprCont} {k : Cont} {a : Act}
    {stk : List Frame} {m : Mem} (hf : rfragOK e = true ∧ ECOK c = true ∧ ContOK k = true)
    (hi : StInv L (.expr e c k a stk m))
    {l : Option Event} {s' : State} (hs : Step L E log (.expr e c k a stk m) l s') : StInv L s' := by
  have hown := ownKeep_step hs m
  obtain ⟨hsc, hty, hact, hc⟩ := hi
  cases hs
  all_goals (try (exfalso; simp_all [ECOK]; done))
  all_goals (try (frag_vac hf.1; done))
  all_goals (try (exact trivial))
  all_goals (try (exact ⟨hsc.keep (hown _ rfl rfl) (fun _ h => h), hty, hact, hc⟩; done))
  all_goals (try (exact ⟨hsc.keep (hown _ rfl rfl) (fun _ h => h), hty, hact⟩; done))
  all_goals (try (exact ⟨hsc, hty, hact⟩; done))
  all_goals (try (split <;> exact ⟨hsc, by simpa [ContTy] using hty, hact⟩; done))

open VerifiedCC.Proof.Progress VerifiedCC.Proof.CStep in
set_option maxHeartbeats 1000000 in
/-- **An expression step of the fragment keeps the memory invariant.** -/
theorem expr_memAt {L : Linked} {E : EnvSpec} {log : List Event} {e : RExpr} {c : ExprCont} {k : Cont} {a : Act}
    {stk : List Frame} {m : Mem} (hf : rfragOK e = true ∧ ECOK c = true ∧ ContOK k = true)
    (hi : MemAt L (.expr e c k a stk m))
    {l : Option Event} {s' : State} (hs : Step L E log (.expr e c k a stk m) l s') : MemAt L s' := by
  simp only [MemAt] at hi
  cases hs
  all_goals (try (exfalso; simp_all [ECOK]; done))
  all_goals (try (frag_vac hf.1; done))
  all_goals (try (exact trivial))
  all_goals (try (simpa [MemAt, Cont.scopes] using hi; done))
  all_goals (try (split <;> simpa [MemAt, Cont.scopes] using hi; done))
  case exprStep hred => exact (hi.pres (red_pres hred)).1
  case initV => exact (hi.pres (initialise_pres (by assumption))).1
  case initNullptr => exact (hi.pres (initialise_pres (by assumption))).1
  case initAggV => exact (hi.pres (initAgg_pres (by assumption))).1
  case initVol =>
    exact (hi.pres ((initialise_pres (by assumption)).trans
      ((reveal_pres (by assumption)).trans (volAbi_pres (by assumption))))).1


end VerifiedCC.Logic.VCG
