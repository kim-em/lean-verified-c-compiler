/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.MidStage
import VerifiedCC.Proof.Lower.ExprExt
import VerifiedCC.Proof.Lower.CombinedBf

/-!
# One lowered step of a combined redex between its load and its store

`MidHAt.step`: a step of the next instruction of a `MidHAt` stage
continues the stage (a `set`, a `ptrAdd`, and with the floats slice a
conversion or `farith`), or, at the last instruction (the
`store`), is C's combined step from the memory before it (`C.Red`), the
redex's value then matching the redex's lowered result, or C's redex is
undefined (`RedWrong`). An instruction with no step gives an undefined
execution of the redex, the one with the values the target's steps
chose. A bit-field compound assignment in an integer computation type or
`++`/`--` (`MidHAt.bf`, `BfMidH.step`) is decided at its `bfstore`: where C
takes the redex, its read-back `bfload` is still to run (`MidOut`'s done
case with `BfReadBack`, the premises of `MRAt.valBfRead`); otherwise C's
redex is undefined (`RedWrong`), as for `s.b += (s.b = 3, 4)` (C17 6.5p2),
though the lowered `bfstore` steps.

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

/-- **A read-back still to run**: the code `rest` a bit-field compound
assignment or `++`/`--` leaves after its `bfstore`, C having taken the
redex to the value `v`: one `bfload` into temporary `x`, each step of
which, in C's memory `m` after the redex, keeps the memory and leaves `v`
in the result temporary `y` (`x` but for a postfix `++`/`--`), and which
has a step. These are `MRAt.valBfRead`'s premises (`BfReadBack.mrat`);
`MidOut` stays free of `MRAt`. -/
def BfReadBack (G : Cfg.Ctx) (ρ : Cfg.Temps) (m : C.Mem) (v : C.Val) (rest : List St) (r₀ : Option AExpr)
    (n₀ n₀' : Nat) : Prop :=
  ∃ x y a bf sz w s, rest = [.instr (.bfload (⟨x⟩ : Temp (.int w s)) a bf sz)] ∧ r₀ = some ⟨.int w s, .temp ⟨y⟩⟩ ∧
    (∀ ρ' m', InstrStep G ρ (.bfload (⟨x⟩ : Temp (.int w s)) a bf sz) m ρ' m' →
      m' = m ∧ (Expr.temp (⟨y⟩ : Temp (.int w s))).eval G ρ' = some v) ∧
    (∃ ρ' m', InstrStep G ρ (.bfload (⟨x⟩ : Temp (.int w s)) a bf sz) m ρ' m') ∧
    TyOK (.int w s) v ∧ n₀ ≤ x ∧ x < n₀' ∧ y < n₀'

/-- A read-back still to run is an operand match (`MRAt.valBfRead`). -/
theorem BfReadBack.mrat {X : ECtx} {G : Cfg.Ctx} {ρ : Cfg.Temps} {m : C.Mem} {v : C.Val} {rest : List St}
    {r₀ : Option AExpr} {n₀ n₀' : Nat} {fl : Bool} {fp : C.Footprint} (h : BfReadBack G ρ m v rest r₀ n₀ n₀') :
    MRAt X G ρ m fl (.val v fp) n₀ rest r₀ n₀' := by
  obtain ⟨x, y, a, bf, sz, w, s, rfl, rfl, h₁, h₂, h₃, h₄, h₅, h₆⟩ := h
  exact .valBfRead h₁ h₂ h₃ h₄ h₅ h₆

/-- What a lowered step of a `MidH` stage gives: the stage continuing,
C's combined step (with no code left and the value the lowered result's,
or a bit-field's read-back still to run, `BfReadBack`), or C going
wrong. -/
def MidOut (L : C.Linked) (A : C.Act) (G : Cfg.Ctx) (ρ₀ : Cfg.Temps) (m : C.Mem) (fl : Bool) (hd : C.RExpr)
    (n₀ : Nat) (ρ' : Cfg.Temps) (mL' : C.Mem) (rest : List St) (r₀ : Option AExpr) (n₀' : Nat) : Prop :=
  (rest ≠ [] ∧ MidHAt G ρ₀ m (L.enums A.unit) (L.comps A.unit) fl hd n₀ ρ' mL' rest r₀ n₀') ∨
    (∃ v fp mC', C.Red ⟨L, A⟩ hd m (.val v fp) mC' ∧ MemEq mC' mL' ∧
      ((rest = [] ∧ ValR G ρ' v r₀) ∨ BfReadBack G ρ' mC' v rest r₀ n₀ n₀') ∧ RB n₀' r₀ ∧
      n₀ ≤ n₀' ∧ AgreeBelow n₀ ρ₀ ρ') ∨
    C.RedWrong ⟨L, A⟩ hd m

/-- `MidOut`'s combined step with no code left. -/
theorem MidOut.done {L : C.Linked} {A : C.Act} {G : Cfg.Ctx} {ρ₀ : Cfg.Temps} {m : C.Mem} {fl : Bool}
    {hd : C.RExpr} {n₀ : Nat} {ρ' : Cfg.Temps} {mL' : C.Mem} {r₀ : Option AExpr} {n₀' : Nat}
    (h : ∃ v fp mC', C.Red ⟨L, A⟩ hd m (.val v fp) mC' ∧ MemEq mC' mL' ∧ ValR G ρ' v r₀ ∧ RB n₀' r₀ ∧
      n₀ ≤ n₀' ∧ AgreeBelow n₀ ρ₀ ρ') : MidOut L A G ρ₀ m fl hd n₀ ρ' mL' [] r₀ n₀' := by
  obtain ⟨v, fp, mC', h₁, h₂, h₃, h₄⟩ := h
  exact .inr (.inl ⟨v, fp, mC', h₁, h₂, .inl ⟨rfl, h₃⟩, h₄⟩)

/-- **A lowered step of a bit-field compound assignment or `++`/`--`
between its `bfload` and `bfstore`** (`MidHAt.step`'s `bf` case): a `set`
continues the stage (`bfStage_step`); the `bfstore` is C's combined step
(`bfStage_store`, `bfIncStage_store`), the read-back `bfload` still to
run (`BfReadBack`: `bfreadback_det`, `bfreadback_sim`), or C's redex is
undefined; an instruction with no step makes the redex undefined
(`bfStage_stuck`, then `bfcompound_wrong` or `bfincDec_wrong`). The
compound assignment is the one in an integer computation type
(`Red.bfCompound`). The stage's facts carry the field's bytes' having no
volatile bit (`NoVolHit`), which is what the lowered accesses need; C's
volatile undefinedness (`RedUB.volBitField`, as for a named access to a
union's volatile alternative whose bytes `NoVolHit` allows) is
`MidHAt.step`'s `RedUB` check, made before it dispatches here, so no
volatile-access premise is needed. An indeterminate read (`.undef`) never
gets past the first `set`'s conversion, and makes the redex undefined
(`Red.bfCompound` and `Red.bfIncDec` ask an integer), whatever ledger 236
decides for an indeterminate store. -/
theorem BfMidH.step {fl : Bool} {L : C.Linked} {A : C.Act} {G : Cfg.Ctx} {ρ₀ : Cfg.Temps} {m : C.Mem}
    {hd : C.RExpr} {n₀ : Nat} {ρ : Cfg.Temps} {mL : C.Mem} {i₀ : Instr} {rest : List St} {r₀ : Option AExpr}
    {n₀' : Nat} (hT : L.target = Target.x86_64_linux)
    (h : BfMidH G ρ₀ m Target.x86_64_linux (L.enums A.unit) (L.comps A.unit) hd n₀ ρ mL (.instr i₀ :: rest) r₀ n₀') :
    (∀ ρ' mL', InstrStep G ρ i₀ mL ρ' mL' → MidOut L A G ρ₀ m fl hd n₀ ρ' mL' rest r₀ n₀') ∧
      ((¬ ∃ ρ' mL', InstrStep G ρ i₀ mL ρ' mL') → C.RedWrong ⟨L, A⟩ hd m) := by
  cases h with
  | @compound _ k _ _ _ _ _ _ _ _ _ _ _ q _ _ _ w _ s _ kl kc _ _ bf sz _ a _ _ n₂ _ _ _ _ _ _ _
      hty hkl hacc hbk har hvr hy ha hra hn₀ hat hnv hrd hst hm =>
    obtain ⟨hbv, -⟩ := bfAcc_spec hacc
    refine ⟨fun ρ' mL' hs => ?_, fun hn => ?_⟩
    · obtain ⟨hsC, hmC⟩ := hs.memEq hm
      by_cases hr : rest = [.instr (.bfload (⟨n₂ + 4⟩ : Temp (.int w s)) a bf sz)]
      · subst hr
        have hag := compStage_agree hst
        rcases bfStage_store rfl hty hT hkl hacc hbk har hvr hy ha hra hat hnv hrd hst rfl hsC with
          ⟨hρ, z', -, hat₁, hnv₁, hw, hred⟩ | hwr
        · rw [hρ]
          have ha' := (eval_agree hag _ hra).symm.trans ha
          exact .inr (.inl ⟨_, _, _, hred, hmC, .inr ⟨_, _, _, _, _, _, _, rfl, rfl,
            fun ρ₂ m₂ h₂ => by
              obtain ⟨rfl, rfl⟩ := bfreadback_det hacc hat₁ hnv₁ hw ha' _ h₂; exact ⟨rfl, eval_temp_set⟩,
            ⟨_, _, bfreadback_sim hacc hat₁ hnv₁ hw ha' _⟩, tyOK_bfWrap hacc _, by omega, by omega, by omega⟩,
            rb_tempM (by omega), by omega, hag.mono hn₀⟩)
        · exact .inr (.inr hwr)
      · have hne : rest ≠ [] := by rintro rfl; cases hst
        obtain ⟨he, hst'⟩ := bfStage_step har hvr hy hst rfl hr hsC
        rw [he] at hmC
        exact .inl ⟨hne, .bf (.compound hty hkl hacc hbk har hvr hy ha hra hn₀ hat hnv hrd hst' hmC)⟩
    · refine bfcompound_wrong hbv hbk (by rw [kindR_arith hty.kind]; rfl) ⟨kl, hkl⟩ ⟨kc, hty.hct⟩ hat hrd ?_
      rintro ⟨-, ht⟩
      obtain ⟨blk, xi, z, m₄, hb, hwr, hx, hi, hw, -⟩ := (bfCompTail_iff rfl hty hT).1 ht
      exact bfStage_stuck hacc har hvr hy ha hra hat hnv hrd hst rfl (instrStuck_memEq hm hn)
        ⟨blk, xi, z, m₄, hb, hwr, hx, hi, hw⟩
  | @incDec pre inc _ k _ _ _ _ _ _ _ q _ w wc s sc kl kc _ _ bf sz _ a n₁ _ _ _ xr _ _ _
      hty hkl hacc hbk ha hra hn₀ hat hnv hrd hst hm =>
    obtain ⟨hbv, -⟩ := bfAcc_spec hacc
    have har := incEr_arithR inc n₁ wc sc
    refine ⟨fun ρ' mL' hs => ?_, fun hn => ?_⟩
    · obtain ⟨hsC, hmC⟩ := hs.memEq hm
      by_cases hr : rest = [.instr (.bfload (⟨n₁ + 4⟩ : Temp (.int w s)) a bf sz)]
      · subst hr
        have hag := compStage_agree hst
        obtain ⟨xi, hxi⟩ : ∃ xi, xr = .int xi := by
          cases hst with
          | s₄ hx _ => exact ⟨_, hx⟩
        subst hxi
        rcases bfIncStage_store hty hT hkl hacc hbk ha hra hat hnv hrd hst rfl hsC with
          ⟨hρ, z', -, hat₁, hnv₁, hw, hv₁, hred⟩ | hwr
        · rw [hρ]
          have ha' := (eval_agree hag _ hra).symm.trans ha
          refine .inr (.inl ⟨_, _, _, hred, hmC, .inr ⟨_, if pre then n₁ + 4 else n₁, _, _, _, _, _, rfl,
            by cases pre <;> rfl,
            fun ρ₂ m₂ h₂ => by
              obtain ⟨rfl, rfl⟩ := bfreadback_det hacc hat₁ hnv₁ hw ha' _ h₂
              refine ⟨rfl, ?_⟩
              cases pre
              · simp only [Bool.false_eq_true, ↓reduceIte]; rw [eval_temp_set_ne (by omega)]; exact hv₁
              · exact eval_temp_set,
            ⟨_, _, bfreadback_sim hacc hat₁ hnv₁ hw ha' _⟩, ?_, by omega, by omega, by split <;> omega⟩,
            by split <;> exact rb_tempM (by omega), by omega, hag.mono hn₀⟩)
          cases pre
          · exact tyOK_bfRead hacc hrd
          · exact tyOK_bfWrap hacc _
        · exact .inr (.inr hwr)
      · have hne : rest ≠ [] := by rintro rfl; cases hst
        obtain ⟨he, hst'⟩ := bfStage_step har (readsBelow_const _ _) (constOf_one _ _) hst rfl hr hsC
        rw [he] at hmC
        exact .inl ⟨hne, .bf (.incDec hty hkl hacc hbk ha hra hn₀ hat hnv hrd hst' hmC)⟩
    · refine bfincDec_wrong hbv hbk (by rw [kindR_arith hty.kind]; rfl) ⟨kl, hkl⟩ ⟨kc, hty.hct⟩ hat hrd ?_
      intro ht
      obtain ⟨blk, xi, z, m₄, hb, hwr, hx, hi, hw, -⟩ := (bfIncTail_iff hty hT hkl).1 ht
      exact bfStage_stuck hacc har (readsBelow_const _ _) (constOf_one _ _) ha hra hat hnv hrd hst rfl
        (instrStuck_memEq hm hn) ⟨blk, xi, z, m₄, hb, hwr, hx, hi, hw⟩

/-- **A lowered step of a combined redex between its load and store.** -/
theorem MidHAt.step {fl : Bool} {L : C.Linked} {A : C.Act} {G : Cfg.Ctx} {ρ₀ : Cfg.Temps} {m : C.Mem}
    {hd : C.RExpr} {n₀ : Nat} {ρ : Cfg.Temps} {mL : C.Mem} {i : Instr} {rest : List St} {r₀ : Option AExpr}
    {n₀' : Nat} (hT : L.target = Target.x86_64_linux) (hw : C.MInv m) (hpos : ObjPos m)
    (hva : VolAccAt L A hd m) (h : MidHAt G ρ₀ m (L.enums A.unit) (L.comps A.unit) fl hd n₀ ρ mL (.instr i :: rest) r₀ n₀') :
    (∀ ρ' mL', InstrStep G ρ i mL ρ' mL' → MidOut L A G ρ₀ m fl hd n₀ ρ' mL' rest r₀ n₀') ∧
      ((¬ ∃ ρ' mL', InstrStep G ρ i mL ρ' mL') → C.RedWrong ⟨L, A⟩ hd m) := by
  -- An undefined redex: C goes wrong. Otherwise the store, at the load's
  -- bytes, hits no volatile byte (`VolAccAt`), so a stuck stage is the
  -- load's result having no completion.
  by_cases hu : C.RedUB ⟨L, A⟩ hd m
  · exact ⟨fun _ _ _ => .inr (.inr (.inr hu)), fun _ => .inr hu⟩
  cases h with
  | bf hb => exact hb.step hT
  | compound hty hv hacc hnc hl har hvr hy ha hra hn₀ hst hm =>
    refine ⟨fun ρ' mL' hs => ?_, fun hn => ?_⟩
    · obtain ⟨hsC, hmC⟩ := hs.memEq hm
      by_cases hr : rest = []
      · subst hr
        rcases compStage_store hT rfl hty hw hpos hv hacc hnc hl har hvr hy ha hra hst rfl hsC with
          ⟨rfl, v, hv', hred⟩ | hwr
        · obtain ⟨z, hz⟩ := compStage_last hst
          rw [hz] at hv'; cases hv'
          refine (MidOut.done ⟨_, _, _, hred, hmC, ⟨hz, TyOK.int (intFits_convTo _ _ _)⟩, rb_tempM (by omega),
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
              hv, by rw [hacc']; rfl, .inl ⟨by rw [kindR_arith hty.kind]; rfl, ⟨_, hty.hlk⟩, ⟨_, hty.hct⟩⟩⟩) hu).keep
            (VolKeep.loadV hl)))
  | @incDec _ _ inc _ _ _ _ _ _ _ _ _ _ n₁ _ _ wc sc _ _ _ _ _ _ _ _ _ hty hv hacc hl ha hra hn₀ hst hm =>
    have har := incEr_arithR inc n₁ wc sc
    refine ⟨fun ρ' mL' hs => ?_, fun hn => ?_⟩
    · obtain ⟨hsC, hmC⟩ := hs.memEq hm
      by_cases hr : rest = []
      · subst hr
        rcases incStage_store hT rfl hty hw hpos hv hacc hl ha hra hst rfl hsC with ⟨rfl, v, hv', hred⟩ | hwr
        · exact (MidOut.done ⟨_, _, _, hred, hmC, hv',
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
              hv, by rw [hacc']; rfl, .inl ⟨by rw [kindR_arith hty.kind]; rfl, ⟨_, hty.hlk⟩, ⟨_, hty.hct⟩⟩⟩) hu).keep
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
          refine (MidOut.done ⟨_, _, _, hred, hmC, ⟨hq', fun _ h => by cases h⟩,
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
          refine (MidOut.done ⟨_, _, _, hred, hmC, ?_, ?_, by omega, (ptrStage_agree hst).mono hn₀⟩)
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
        · exact (MidOut.done ⟨_, _, _, hred, hmC, hv', rb_tempM (by omega), by omega,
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
        · exact (MidOut.done ⟨_, _, _, hred, hmC, hv', by split <;> exact rb_tempM (by omega), by omega,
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
