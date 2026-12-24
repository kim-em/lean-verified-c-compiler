/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.MidStage
import VerifiedCC.Proof.Lower.ExprExt

/-!
# One lowered step of a combined redex between its load and its store

`MidHAt.step`: a step of the next instruction of a `MidHAt` stage
continues the stage (a `set`, a `ptrAdd`, and with the floats slice a
conversion or `farith`), or, at the last instruction (the
`store`), is C's combined step from the memory before it (`C.Red`), the
redex's value then matching the redex's lowered result, or C's redex is
undefined (`RedWrong`). An instruction with no step gives an undefined
execution of the redex, the one with the values the target's steps
chose.

Owner: lane A (`Lower.correct`).
-/

namespace VerifiedCC.Proof.Lower

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.IR VerifiedCC.Compile VerifiedCC.Compile.Lower
open VerifiedCC.Proof.CStep VerifiedCC.C.Mem

theorem compStage_last {G ρ n₂ a al wl sl wc sc} {er : Expr (.int wc sc)} {x i ρ'}
    (h : CompStage G ρ n₂ a al er x (wl := wl) (sl := sl) [.instr i] ρ') :
    ∃ z, (Expr.temp (⟨n₂ + 3⟩ : Temp (.int wl sl))).eval G ρ' = some (.int (convTo wl sl z)) := by
  cases h with
  | @s₄ xi z _ _ => exact ⟨z, by simp only [Expr.eval, Cfg.Temps.set, ite_true]⟩

theorem snoc_tail {α : Type} {i : α} {rest pre : List α} {z : α} (h : i :: rest = pre ++ [z]) (hr : rest ≠ []) :
    ∃ pre', rest = pre' ++ [z] := by
  cases pre with
  | nil => simp at h; exact absurd h.2 hr
  | cons p pre' => simp only [List.cons_append, List.cons.injEq] at h; exact ⟨pre', h.2⟩

theorem snoc_single {α : Type} {i z : α} {pre : List α} (h : [i] = pre ++ [z]) : i = z := by
  cases pre with
  | nil => simpa using h
  | cons p pre' => cases pre' <;> simp at h

theorem rb_tempM {t : Sty} {x n' : Nat} (h : x < n') : RB n' (some ⟨t, .temp ⟨x⟩⟩) :=
  fun _ hv => by cases hv; exact ReadsBelow.temp h

/-- What a lowered step of a `MidH` stage gives. -/
def MidOut (L : C.Linked) (A : C.Act) (G : Cfg.Ctx) (ρ₀ : Cfg.Temps) (m : C.Mem) (fl : Bool) (hd : C.RExpr)
    (n₀ : Nat) (ρ' : Cfg.Temps) (mL' : C.Mem) (rest : List St) (r₀ : Option AExpr) (n₀' : Nat) : Prop :=
  (rest ≠ [] ∧ MidHAt G ρ₀ m (L.enums A.unit) fl hd n₀ ρ' mL' rest r₀ n₀') ∨
    (rest = [] ∧ ∃ v fp mC', C.Red ⟨L, A⟩ hd m (.val v fp) mC' ∧ MemEq mC' mL' ∧ ValR G ρ' v r₀ ∧ RB n₀' r₀ ∧
      n₀ ≤ n₀' ∧ AgreeBelow n₀ ρ₀ ρ') ∨
    C.RedWrong ⟨L, A⟩ hd m

/-- **A lowered step of a combined redex between its load and store.** -/
theorem MidHAt.step {fl : Bool} {L : C.Linked} {A : C.Act} {G : Cfg.Ctx} {ρ₀ : Cfg.Temps} {m : C.Mem}
    {hd : C.RExpr} {n₀ : Nat} {ρ : Cfg.Temps} {mL : C.Mem} {i : Instr} {rest : List St} {r₀ : Option AExpr}
    {n₀' : Nat} (hT : L.target = Target.x86_64_linux) (hw : C.MInv m) (hpos : ObjPos m)
    (hva : VolAccAt L A hd m) (h : MidHAt G ρ₀ m (L.enums A.unit) fl hd n₀ ρ mL (.instr i :: rest) r₀ n₀') :
    (∀ ρ' mL', InstrStep G ρ i mL ρ' mL' → MidOut L A G ρ₀ m fl hd n₀ ρ' mL' rest r₀ n₀') ∧
      ((¬ ∃ ρ' mL', InstrStep G ρ i mL ρ' mL') → C.RedWrong ⟨L, A⟩ hd m) := by
  -- An undefined redex: C goes wrong. Otherwise the store, at the load's
  -- bytes, hits no volatile byte (`VolAccAt`), so a stuck stage is the
  -- load's result having no completion.
  by_cases hu : C.RedUB ⟨L, A⟩ hd m
  · exact ⟨fun _ _ _ => .inr (.inr (.inr hu)), fun _ => .inr hu⟩
  cases h with
  | compound hty hv hacc hnc hl har hvr hy ha hra hn₀ hst hm =>
    refine ⟨fun ρ' mL' hs => ?_, fun hn => ?_⟩
    · obtain ⟨hsC, hmC⟩ := hs.memEq hm
      by_cases hr : rest = []
      · subst hr
        rcases compStage_store hT rfl hty hw hpos hv hacc hnc hl har hvr hy ha hra hst rfl hsC with
          ⟨rfl, v, hv', hred⟩ | hwr
        · obtain ⟨z, hz⟩ := compStage_last hst
          rw [hz] at hv'; cases hv'
          refine .inr (.inl ⟨rfl, _, _, _, hred, hmC, ⟨hz, TyOK.int (intFits_convTo _ _ _)⟩, rb_tempM (by omega),
            by omega, (compStage_agree hst).mono hn₀⟩)
        · exact .inr (.inr hwr)
      · obtain ⟨he, hst'⟩ := compStage_step har hvr hy hst rfl hr hsC
        rw [he] at hmC
        exact .inl ⟨hr, .compound hty hv hacc hnc hl har hvr hy ha hra hn₀ hst' hmC⟩
    · have hacc' := hacc
      rw [← hT] at hacc'
      exact compound_wrong hT rfl hty hw hpos hv hacc hnc hl
        (compStage_stuck har hvr hy ha hra hst rfl (instrStuck_memEq hm hn)
          ((hva.here (.scalar rfl hv (by simp [C.EntryRead]) hacc' (resolve_of_loadV hl)
            ⟨fun k hk => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hk; rcases hk with rfl | rfl <;> rfl,
              hv, by rw [hacc']; rfl, .inl ⟨by rw [kindR_arith hty.kind]; rfl, ⟨_, by rw [hty.hl]; rfl⟩, ⟨_, hty.hct⟩⟩⟩) hu).keep
            (VolKeep.loadV hl)))
  | @incDec _ _ inc _ _ _ _ _ _ _ _ _ _ n₁ _ _ wc sc _ _ _ _ _ _ _ _ _ hty hv hacc hl ha hra hn₀ hst hm =>
    have har := incEr_arithR inc n₁ wc sc
    refine ⟨fun ρ' mL' hs => ?_, fun hn => ?_⟩
    · obtain ⟨hsC, hmC⟩ := hs.memEq hm
      by_cases hr : rest = []
      · subst hr
        rcases incStage_store hT rfl hty hw hpos hv hacc hl ha hra hst rfl hsC with ⟨rfl, v, hv', hred⟩ | hwr
        · exact .inr (.inl ⟨rfl, _, _, _, hred, hmC, hv',
            by split <;> exact rb_tempM (by omega), by omega, (compStage_agree hst).mono hn₀⟩)
        · exact .inr (.inr hwr)
      · obtain ⟨he, hst'⟩ := compStage_step har (readsBelow_const _ _) (constOf_one _ _) hst rfl hr hsC
        rw [he] at hmC
        exact .inl ⟨hr, .incDec hty hv hacc hl ha hra hn₀ hst' hmC⟩
    · have hacc' := hacc
      rw [← hT] at hacc'
      refine incDec_wrong hT rfl hty hw hpos hv hacc hl ?_
      exact compStage_stuck (f₁ := _) (f₂ := []) har (readsBelow_const _ _) (constOf_one _ _) ha hra hst rfl
        (instrStuck_memEq hm hn) ((hva.here (.scalar rfl hv (by simp [C.EntryRead]) hacc' (resolve_of_loadV hl)
            ⟨fun k hk => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hk; subst hk; rfl,
              hv, by rw [hacc']; rfl, .inl ⟨by rw [kindR_arith hty.kind]; rfl, ⟨_, by rw [hty.hl]; rfl⟩, ⟨_, hty.hct⟩⟩⟩) hu).keep
            (VolKeep.loadV hl))
  | ptrCompound hv hacc hnc hl ha hra hn₀ hst hm hend hxr hn₃ =>
    refine ⟨fun ρ' mL' hs => ?_, fun hn => ?_⟩
    · obtain ⟨hsC, hmC⟩ := hs.memEq hm
      by_cases hr : rest = []
      · subst hr
        rcases ptrCompound_store hT rfl hw hpos hv hacc hnc hl ha hra hst rfl hsC with
          ⟨rfl, xt, q', hcs, hq', hred⟩ | hwr
        · obtain ⟨pre, hpre⟩ := hend
          have h1 := snoc_single hpre
          simp only [List.cons.injEq, and_true] at hcs
          rw [h1] at hcs
          cases hcs
          refine .inr (.inl ⟨rfl, _, _, _, hred, hmC, ⟨hq', fun _ h => by cases h⟩,
            fun _ hv => by cases hv; exact hxr, hn₃, (ptrStage_agree hst).mono hn₀⟩)
        · exact .inr (.inr hwr)
      · have hst' := ptrStage_step hst rfl hr hsC
        obtain ⟨pre, hpre⟩ := hend
        exact .inl ⟨hr, .ptrCompound hv hacc hnc hl ha hra hn₀ hst' hmC (snoc_tail hpre hr) hxr hn₃⟩
    · have hacc' := hacc
      rw [← hT] at hacc'
      exact ptrCompound_wrong hT rfl hw hpos hv hacc hnc hl
        (ptrStage_stuck ha hra hst rfl (instrStuck_memEq hm hn)
          ((hva.here (.scalar rfl hv (by simp [C.EntryRead]) hacc' (resolve_of_loadV hl)
            ⟨fun k hk => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hk; rcases hk with rfl | rfl <;> rfl,
              hv, by rw [hacc']; rfl⟩) hu).keep (VolKeep.loadV hl)))
  | @ptrIncDec _ pre _ _ _ _ _ _ _ _ _ n₁ _ _ _ _ _ _ _ _ hv hacc hl ha hra hn₀ hst hm hend =>
    refine ⟨fun ρ' mL' hs => ?_, fun hn => ?_⟩
    · obtain ⟨hsC, hmC⟩ := hs.memEq hm
      by_cases hr : rest = []
      · subst hr
        rcases ptrIncDec_store hT rfl hw hpos hv hacc hl ha hra hst rfl hsC with
          ⟨rfl, xt, q, q', hcs, hq', hx, hred⟩ | hwr
        · obtain ⟨pl, hpre⟩ := hend
          have h1 := snoc_single hpre
          have h2 : xt = n₁ + 1 := by
            simp only [List.cons.injEq, and_true] at hcs; rw [h1] at hcs; cases hcs; rfl
          have hld := ptrStage_loaded hst
          refine .inr (.inl ⟨rfl, _, _, _, hred, hmC, ?_, ?_, by omega, (ptrStage_agree hst).mono hn₀⟩)
          · cases pre with
            | true => subst h2; exact ⟨hq', fun _ h => by cases h⟩
            | false => subst hx; exact ⟨hld, fun _ h => by cases h⟩
          · cases pre <;> exact rb_tempM (by omega)
        · exact .inr (.inr hwr)
      · have hst' := ptrStage_step hst rfl hr hsC
        obtain ⟨pl, hpre⟩ := hend
        exact .inl ⟨hr, .ptrIncDec hv hacc hl ha hra hn₀ hst' hmC (snoc_tail hpre hr)⟩
    · have hacc' := hacc
      rw [← hT] at hacc'
      exact ptrIncDec_wrong hT rfl hw hpos hv hacc hl
        (ptrStage_stuck ha hra hst rfl (instrStuck_memEq hm hn)
          ((hva.here (.scalar rfl hv (by simp [C.EntryRead]) hacc' (resolve_of_loadV hl)
            ⟨fun k hk => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hk; subst hk; rfl,
              hv, by rw [hacc']; rfl⟩) hu).keep (VolKeep.loadV hl)))
  | fcompound hty hv hacc hnc hl hcy hcz hrd hy ha hra hn₀ hst hm =>
    have hty₁ := hty
    rw [← hT] at hty₁
    have hacc₁ := hacc
    rw [← hT] at hacc₁
    refine ⟨fun ρ' mL' hs => ?_, fun hn => ?_⟩
    · obtain ⟨hsC, hmC⟩ := hs.memEq hm
      by_cases hr : rest = []
      · subst hr
        rcases fcompStage_store (A := A) hty₁ hw hpos hv hacc₁ hnc hl hcy hcz ha hra hst rfl hsC with
          ⟨rfl, v, hv', hred⟩ | hwr
        · exact .inr (.inl ⟨rfl, _, _, _, hred, hmC, hv', rb_tempM (by omega), by omega,
            (fcompStage_agree hst).mono hn₀⟩)
        · exact .inr (.inr hwr)
      · obtain ⟨he, hst'⟩ := fcompStage_step hcy hcz hrd hy hst rfl hr hsC
        rw [he] at hmC
        exact .inl ⟨hr, .fcompound hty hv hacc hnc hl hcy hcz hrd hy ha hra hn₀ hst' hmC⟩
    · exact fcompStage_stuck hty₁ hw hpos hv hacc₁ hnc hl hcy hcz hrd hy ha hra hst rfl (instrStuck_memEq hm hn)
        ((hva.here (.scalar rfl hv (by simp [C.EntryRead]) hacc₁ (resolve_of_loadV hl)
          ⟨fun k hk => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hk; rcases hk with rfl | rfl <;> rfl,
            hv, by rw [hacc₁]; rfl, .inr hty₁.slice⟩) hu).keep (VolKeep.loadV hl))
  | fincDec hv hacc hk hs hl ha hra hn₀ hst hm =>
    have hacc₁ := hacc
    rw [← hT] at hacc₁
    have hk₁ := hk
    rw [← hT] at hk₁
    have hs₁ := hs
    rw [← hT] at hs₁
    refine ⟨fun ρ' mL' hs' => ?_, fun hn => ?_⟩
    · obtain ⟨hsC, hmC⟩ := hs'.memEq hm
      by_cases hr : rest = []
      · subst hr
        rcases fincStage_store (A := A) hw hpos hv hacc₁ hk₁ hs₁ hl ha hra hst rfl hsC with
          ⟨rfl, v, hv', hred⟩ | hwr
        · exact .inr (.inl ⟨rfl, _, _, _, hred, hmC, hv', by split <;> exact rb_tempM (by omega), by omega,
            (fincStage_agree hst).mono hn₀⟩)
        · exact .inr (.inr hwr)
      · obtain ⟨he, hst'⟩ := fincStage_step hst rfl hr hsC
        rw [he] at hmC
        exact .inl ⟨hr, .fincDec hv hacc hk hs hl ha hra hn₀ hst' hmC⟩
    · exact fincStage_stuck hw hpos hv hacc₁ hk₁ hs₁ hl ha hra hst rfl (instrStuck_memEq hm hn)
        ((hva.here (.scalar rfl hv (by simp [C.EntryRead]) hacc₁ (resolve_of_loadV hl)
          ⟨fun k hk => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hk; subst hk; rfl,
            hv, by rw [hacc₁]; rfl, .inr hs₁⟩) hu).keep (VolKeep.loadV hl))

end VerifiedCC.Proof.Lower
