/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Bridge.LiveOwner

/-!
# Slot instances of linearised code are distinct

`SV`: in every reachable state of a `Cfg` program, each activation's
slot instances are below the memory's next block identifier and are
distinct for distinct slots (a property of the block semantics alone,
`sv_step`). The simulation of a jump uses it to tell the scopes it
keeps from those it leaves (`Lc.keptPart`), and `Linearise.freshAllocs`
to show that `alloc` allocates no slot with a live instance.

Owner: lane B.
-/

namespace VerifiedCC.Compile.Linearise

open VerifiedCC.IR VerifiedCC.C VerifiedCC.Sem
open VerifiedCC.Bridge (frameAct memOf)

/-- Distinct slots have distinct instances. -/
def SlotsInj (σ : Slots) : Prop := ∀ x y b, σ x = some b → σ y = some b → x = y

/-! ### Slot instances are new blocks -/

/-- Each slot instance of `a` is below `n`, and distinct slots have
distinct instances. -/
def ActOK (n : Nat) (a : Cfg.Act) : Prop := (∀ x b, a.slots x = some b → b < n) ∧ SlotsInj a.slots

theorem ActOK.mono {n n' : Nat} {a : Cfg.Act} (h : ActOK n a) (hn : n ≤ n') : ActOK n' a :=
  ⟨fun x b hx => Nat.lt_of_lt_of_le (h.1 x b hx) hn, h.2⟩

theorem actOK_slots {n : Nat} {a a' : Cfg.Act} (h : ActOK n a) (he : a'.slots = a.slots) : ActOK n a' := by
  unfold ActOK; rw [he]; exact h

theorem slotsOK_set {σ : Slots} {n : Nat} (h1 : ∀ x b, σ x = some b → b < n) (h2 : SlotsInj σ) (s : SlotId) :
    (∀ x b, Cfg.setSlot σ s n x = some b → b < n + 1) ∧ SlotsInj (Cfg.setSlot σ s n) := by
  refine ⟨fun x b hx => ?_, fun x y b hx hy => ?_⟩
  · unfold Cfg.setSlot at hx
    split at hx
    · cases hx; exact Nat.lt_succ_self _
    · exact Nat.lt_succ_of_lt (h1 x b hx)
  · unfold Cfg.setSlot at hx hy
    split at hx <;> split at hy
    · subst_vars; rfl
    · cases hx; exact absurd (h1 y _ hy) (Nat.lt_irrefl _)
    · cases hy; exact absurd (h1 x _ hx) (Nat.lt_irrefl _)
    · exact h2 x y b hx hy

theorem allocSlots_ok {f : Cfg.Func} {u : Nat} {σ : Slots} {m : Mem} {ss : List SlotId} {σ' : Slots} {m' : Mem}
    {bs : List BlockId} (h : Cfg.AllocSlots f u σ m ss σ' m' bs) :
    (∀ x b, σ x = some b → b < m.next) → SlotsInj σ → (∀ x b, σ' x = some b → b < m'.next) ∧ SlotsInj σ' := by
  induction h with
  | nil => exact fun h1 h2 => ⟨h1, h2⟩
  | @cons σ m s ss d σ₁ m₁ bs _ _ _ ih =>
    intro h1 h2
    have := slotsOK_set h1 h2 s
    exact ih this.1 this.2

theorem bindParams_ok {f : Cfg.Func} {u : Nat} {σ : Slots} {m : Mem} {ps : List (SlotId × Sty)} {vs : List Val}
    {σ' : Slots} {m' : Mem} {bs : List BlockId} (h : Cfg.BindParams f u σ m ps vs σ' m' bs) :
    (∀ x b, σ x = some b → b < m.next) → SlotsInj σ → (∀ x b, σ' x = some b → b < m'.next) ∧ SlotsInj σ' := by
  induction h with
  | nil => exact fun h1 h2 => ⟨h1, h2⟩
  | @cons σ m s t ps v vs d m₂ σ₁ m₁ bs _ _ hS _ ih =>
    intro h1 h2
    have := slotsOK_set h1 h2 s
    have hn := (Bridge.LiveOwner.OwnK.initialise hS).next
    exact ih (fun x b hx => Nat.lt_of_lt_of_le (this.1 x b hx) hn) this.2

theorem start_ok {f : Cfg.Func} {u₀ : Nat} {m : Mem} {ps : List (SlotId × Sty)} {vs : List Val}
    {σ' : Slots} {m' : Mem} {bs : List BlockId} (h : Cfg.BindParams f u₀ (fun _ => none) m ps vs σ' m' bs)
    (u : Nat) (fn : Cfg.Func) (vs' : List Val) : ActOK m'.next (Cfg.Act.start u fn σ' bs vs') :=
  bindParams_ok h (fun _ _ h => by cases h) (fun _ _ _ h => by cases h)

/-- The invariant: every activation's slot instances are below the
memory's next block identifier, distinct for distinct slots. -/
def SV : Cfg.State → Prop
  | .run _ _ a stk m => ActOK m.next a ∧ ∀ fr ∈ stk, ActOK m.next (frameAct fr)
  | .wait stk m => ∀ fr ∈ stk, ActOK m.next (frameAct fr)
  | _ => True

theorem stk_mono {stk : List Cfg.Frame} {n n' : Nat} (h : ∀ fr ∈ stk, ActOK n (frameAct fr)) (hn : n ≤ n') :
    ∀ fr ∈ stk, ActOK n' (frameAct fr) := fun fr hf => (h fr hf).mono hn

theorem stk_recordEv {stk : List Cfg.Frame} {n : Nat} (h : ∀ fr ∈ stk, ActOK n (frameAct fr)) (ev : Event) :
    ∀ fr ∈ Cfg.recordEv stk ev, ActOK n (frameAct fr) := by
  match stk, h with
  | [], h => exact h
  | .internal .. :: _, h =>
    intro fr hf
    simp only [Cfg.recordEv, List.mem_cons] at hf
    rcases hf with rfl | hf
    · have := h _ (List.mem_cons_self ..); exact this
    · exact stk_recordEv (fun f hf => h f (List.mem_cons_of_mem _ hf)) ev fr hf
  | .pending .. :: _, h =>
    intro fr hf
    simp only [Cfg.recordEv, List.mem_cons] at hf
    rcases hf with rfl | hf
    · have := h _ (List.mem_cons_self ..); exact this
    · exact h fr (List.mem_cons_of_mem _ hf)

theorem setDst_slots (a : Cfg.Act) (dst : Option ATemp) (v : Val) : (a.setDst dst v).slots = a.slots := by
  cases dst <;> rfl

open Bridge.LiveOwner in
theorem sv_step {gs : List Cfg.Unit} {E : EnvSpec} {s s' : Cfg.State × List Event} {l : Option Event}
    (hs : (Cfg.lts gs E).step s l s') (h : SV s.1) : SV s'.1 := by
  obtain ⟨s, lg⟩ := s
  obtain ⟨s', lg'⟩ := s'
  obtain ⟨hs, -⟩ := hs
  dsimp only at hs h ⊢
  cases hs with
  | op _ _ hx =>
    have hn := (OwnK.instr hx).next
    exact ⟨h.1.mono hn, stk_mono h.2 hn⟩
  | opUB => trivial
  | vaArgPlacedUB => trivial
  | vol _ _ hx =>
    have hn := (OwnK.vinstr hx).next
    exact ⟨h.1.mono hn, stk_recordEv (stk_mono h.2 hn) _⟩
  | atomVol _ _ hx =>
    have hn := (OwnK.avinstr hx).next
    exact ⟨h.1.mono hn, stk_recordEv (stk_mono h.2 hn) _⟩
  | volUB => trivial
  | call hc =>
    cases hc with
    | @internal _ _ _ _ u _ fn _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hbp hva _ =>
      have hv := (vaEntry hva (bindParams hbp).2).1.next
      have hn := Nat.le_trans (bindParams hbp).1.next hv
      refine ⟨actOK_slots ((start_ok hbp u fn []).mono hv) rfl, ?_⟩
      intro fr hf
      rcases List.mem_cons.1 hf with rfl | hf
      · exact h.1.mono hn
      · exact (h.2 fr hf).mono hn
    | placeRefused => trivial
    | _ =>
      rename_i hta _ hec hrs
      have hn := ((OwnK.toAbiList hta).trans (OwnK.ofGrow ((Bridge.exposeClosure_grow hec).trans
        (Bridge.revealShared_grow hrs)))).next
      intro fr hf
      rcases List.mem_cons.1 hf with rfl | hf
      · exact h.1.mono hn
      · exact (h.2 fr hf).mono hn
  | callUB => trivial
  | callMem hc =>
    cases hc with
    | @internal _ _ _ _ u _ fn _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hal _ hbp _ =>
      have hn := Nat.le_trans (OwnK.alloc_eq hal).next (bindParams hbp).1.next
      refine ⟨actOK_slots (start_ok hbp u fn _) rfl, ?_⟩
      intro fr hf
      rcases List.mem_cons.1 hf with rfl | hf
      · exact actOK_slots (h.1.mono hn) rfl
      · exact (h.2 fr hf).mono hn
    | placeRefused | placeMemRefused => trivial
    | @external _ _ _ _ _ _ _ _ _ _ _ _ _ blkT _ _ _ _ _ _ _ _ hta _ hec hrs hal hrv hbt =>
      have hn := ((((((OwnK.toAbiList hta).trans (OwnK.ofGrow ((Bridge.exposeClosure_grow hec).trans
        (Bridge.revealShared_grow hrs)))).trans (OwnK.alloc_eq hal)).trans (OwnK.ofGrow (Bridge.reveal_grow hrv))).trans
        (OwnK.update (blk' := { blkT with shared := true }) hbt rfl)).trans (OwnK.ofGrow (Bridge.Grow.pushView _))).next
      intro fr hf
      rcases List.mem_cons.1 hf with rfl | hf
      · exact actOK_slots (h.1.mono hn) rfl
      · exact (h.2 fr hf).mono hn
  | callMemUB => trivial
  | @endFull body term a stk m =>
    have hn := (OwnK.freeAll m a.tmps).next
    exact ⟨actOK_slots (h.1.mono hn) rfl, stk_mono h.2 hn⟩
  | alloc hal =>
    have hn := (allocSlots hal).1.next
    exact ⟨allocSlots_ok hal h.1.1 h.1.2, stk_mono h.2 hn⟩
  | allocUB => trivial
  | @free ss body term a stk m =>
    have hn := (OwnK.freeAll m (a.instances ss)).next
    exact ⟨h.1.mono hn, stk_mono h.2 hn⟩
  | @dynAlloc s n dims body term a stk m sz d ds t _ _ _ _ _ =>
    have hn := (OwnK.alloc m (C.vlaBytes sz) DynDecl.align (a.fn.tables.declTy a.unit t) (.object true) .unit (rl := false)).next
    exact ⟨slotsOK_set h.1.1 h.1.2 s, stk_mono h.2 hn⟩
  | dynAllocUB => trivial
  | @alloca x n body term a stk m sz _ _ =>
    have hn := (OwnK.alloc m (C.vlaBytes sz) DynDecl.align .untyped (.object true) .unit (rl := false)).next
    exact ⟨actOK_slots (h.1.mono hn) rfl, stk_mono h.2 hn⟩
  | allocaUB => trivial
  | jump ht =>
    obtain ⟨_, _, _, _, rfl⟩ := ht
    exact ⟨actOK_slots h.1 rfl, h.2⟩
  | branch _ _ ht =>
    obtain ⟨_, _, _, _, rfl⟩ := ht
    exact ⟨actOK_slots h.1 rfl, h.2⟩
  | branchUB => trivial
  | edgeUB => trivial
  | branchEdgeUB => trivial
  | @retInternal r first a dst body term a' stk m v =>
    have hn := (OwnK.freeAll m (a.retAll first)).next
    refine ⟨actOK_slots ((h.2 _ (List.mem_cons_self ..)).mono hn) (setDst_slots ..), ?_⟩
    exact stk_mono (fun fr hf => h.2 fr (List.mem_cons_of_mem _ hf)) hn
  | retIndetUB => trivial
  | retOut _ _ hta hec hrs =>
    have hn := (((OwnK.retPrep hta).trans (OwnK.freeAll _ _)).trans (OwnK.ofGrow ((Bridge.exposeClosure_grow hec).trans
      (Bridge.revealShared_grow hrs)))).next
    exact stk_recordEv (stk_mono h.2 hn) _
  | retOutRefused => trivial
  | retOutUB => trivial
  | retUB => trivial
  | trap => trivial
  | extRet hops hor =>
    have hn := ((OwnK.envOps hops).trans (OwnK.ofAbiRet hor)).next
    refine ⟨actOK_slots ((h _ (List.mem_cons_self ..)).mono hn) (setDst_slots ..), ?_⟩
    exact stk_mono (fun fr hf => h fr (List.mem_cons_of_mem _ hf)) hn
  | callIn _ _ hops hoa hbp _ =>
    have hn := (((OwnK.envOps hops).trans (OwnK.ofAbiList hoa)).trans (bindParams hbp).1).next
    exact ⟨start_ok hbp _ _ _, stk_recordEv (stk_mono h hn) _⟩
  | callInUB => trivial
  | exit => trivial
  | abort => trivial
  | envIdle => exact h
  | envStep hops =>
    have hn := (OwnK.envOps hops).next
    intro fr hf
    rcases List.mem_cons.1 hf with rfl | hf
    · exact (h _ (List.mem_cons_self ..)).mono hn
    · exact (h fr (List.mem_cons_of_mem _ hf)).mono hn
  | envBad _ => trivial

theorem sv_star {gs : List Cfg.Unit} {E : EnvSpec} {s s' : Cfg.State × List Event} {tr : List Event}
    (hs : Star (Cfg.lts gs E) s tr s') (h : SV s.1) : SV s'.1 := by
  induction hs with
  | refl => exact h
  | step h₁ _ ih => exact ih (sv_step h₁ h)

end VerifiedCC.Compile.Linearise
