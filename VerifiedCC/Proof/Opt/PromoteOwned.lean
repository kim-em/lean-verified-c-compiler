/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Opt.PromoteInvStep

/-!
# Slot promotion's invariant: exclusive ownership kept by a step (M3-c-2b)

docs/design/OPT.md, section 3.3 (M3). `Promote.Inv`'s `slot_owned`
(`Proof/Opt/PromoteInv.lean`, `Excl`) is kept by every step
(`slot_owned_step`), given the state's privacy (`Priv.Inv`) and
`live_below`.

The argument, by the shape of the activations after a step
(`acts_step`): they are new activations whose slots and live lists are
all at or above the old `next` (`FreshAct`: a call's callee, a callback),
then a suffix of the old ones (all of them; without the first, a
return; none, a terminal step), each changed only so that a slot image
or live entry below the old `next` was there before (`SlotStep`). A
candidate's instance `b` that was below the old `next` and still has a
candidate owner after the step stays exclusively its owner's
(`exclL_actsStep`); a block the step's
`alloc` takes is the running activation's only, since no activation had
it as a slot (`Priv.Inv.fresh`) or in its live list (`live_below`).
`ExclL` is `Excl` by recursion on the list (`excl_iff`).
-/

namespace VerifiedCC.Proof.Opt.Promote

open VerifiedCC.C VerifiedCC.IR VerifiedCC.IR.Cfg
open VerifiedCC.Bridge (frameAct memOf)
open VerifiedCC.Proof.Opt.Priv (actsOf candSlots Owned)

/-- Two lists related elementwise. -/
inductive F2 {α β : Type} (R : α → β → Prop) : List α → List β → Prop
  | nil : F2 R [] []
  | cons {a b L L'} : R a b → F2 R L L' → F2 R (a :: L) (b :: L')

/-- `a` has a candidate whose instance is `b`. -/
def HasCand (b : BlockId) (a : Cfg.Act) : Prop := ∃ s, s ∈ candSlots a.fn ∧ a.slots s = some b

/-- `Excl` by recursion on the list. -/
def ExclL (b : BlockId) : List Cfg.Act → Prop
  | [] => False
  | a :: L => (OwnedBy b a ∧ ∀ x ∈ L, FreeOf b x) ∨ (FreeOf b a ∧ ExclL b L)

theorem excl_iff {b : BlockId} : ∀ {L : List Cfg.Act}, Excl b L ↔ ExclL b L
  | [] => by
    constructor
    · rintro ⟨L₁, A, L₂, h, -⟩
      cases L₁ <;> cases h
    · intro h; exact h.elim
  | a :: L => by
    constructor
    · rintro ⟨L₁, A, L₂, h, hO, hF⟩
      cases L₁ with
      | nil =>
        simp only [List.nil_append, List.cons.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact .inl ⟨hO, fun x hx => hF x (by simpa using hx)⟩
      | cons a₁ L₁ =>
        simp only [List.cons_append, List.cons.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact .inr ⟨hF a List.mem_cons_self, excl_iff.mp ⟨L₁, A, L₂, rfl, hO,
          fun x hx => hF x (List.mem_cons_of_mem _ hx)⟩⟩
    · rintro (⟨hO, hF⟩ | ⟨hF, h⟩)
      · exact ⟨[], a, L, rfl, hO, by simpa using hF⟩
      · obtain ⟨L₁, A, L₂, rfl, hO, hF'⟩ := excl_iff.mpr h
        refine ⟨a :: L₁, A, L₂, rfl, hO, fun x hx => ?_⟩
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hF
        · exact hF' x hx

/-- A change of an activation that keeps its function, and every slot
image and live entry below `N` is one it had. -/
def SlotStep (N : Nat) (a a' : Cfg.Act) : Prop :=
  a'.fn = a.fn ∧ (∀ s bb, a'.slots s = some bb → bb < N → a.slots s = some bb) ∧
    ∀ x ∈ a'.live, x ∈ a.live ∨ N ≤ x

theorem SlotStep.refl (N : Nat) (a : Cfg.Act) : SlotStep N a a :=
  ⟨rfl, fun _ _ h _ => h, fun _ h => .inl h⟩

theorem SlotStep.ofEq {N : Nat} {a a' : Cfg.Act} (hf : a'.fn = a.fn) (hs : a'.slots = a.slots) (hl : a'.live = a.live) :
    SlotStep N a a' :=
  ⟨hf, fun _ _ h _ => hs ▸ h, fun _ h => .inl (hl ▸ h)⟩

/-- An activation all of whose slot images and live entries are at or
above `N`. -/
def FreshAct (N : Nat) (a : Cfg.Act) : Prop :=
  (∀ s bb, a.slots s = some bb → N ≤ bb) ∧ ∀ x ∈ a.live, N ≤ x

theorem FreeOf.step {N : Nat} {b : BlockId} {a a' : Cfg.Act} (hb : b < N) (h : SlotStep N a a') (hF : FreeOf b a) :
    FreeOf b a' :=
  ⟨fun s hs => hF.1 s (h.2.1 s b hs hb), fun hx => (h.2.2 b hx).elim hF.2 fun h' => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hb h')⟩

theorem FreshAct.freeOf {N : Nat} {b : BlockId} {a : Cfg.Act} (hb : b < N) (h : FreshAct N a) : FreeOf b a :=
  ⟨fun s hs => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hb (h.1 s b hs)),
    fun hx => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hb (h.2 b hx))⟩

theorem FreeOf.not_hasCand {b : BlockId} {a : Cfg.Act} (h : FreeOf b a) : ¬ HasCand b a :=
  fun ⟨s, _, hs⟩ => h.1 s hs

theorem exclL_forall₂ {N : Nat} {b : BlockId} (hb : b < N) :
    ∀ {L L' : List Cfg.Act}, F2 (SlotStep N) L L' → ExclL b L → (∃ a ∈ L', HasCand b a) → ExclL b L'
  | _, _, .nil, h, _ => h.elim
  | a :: L, a' :: L', .cons hs hr, h, ⟨x, hx, hc⟩ => by
    have hfree : ∀ {L L' : List Cfg.Act}, F2 (SlotStep N) L L' → (∀ y ∈ L, FreeOf b y) →
        ∀ y ∈ L', FreeOf b y := by
      intro L L' h hF
      induction h with
      | nil => intro _ h; cases h
      | cons hs' _ ih =>
        intro y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · exact (hF _ List.mem_cons_self).step hb hs'
        · exact ih (fun z hz => hF z (List.mem_cons_of_mem _ hz)) y hy
    rcases h with ⟨⟨s₀, hc₀, hs₀, hu⟩, hF⟩ | ⟨hF, h⟩
    · have hF' := hfree hr hF
      rcases List.mem_cons.mp hx with rfl | hx
      · obtain ⟨s, hcs, hss⟩ := hc
        refine .inl ⟨⟨s, hcs, hss, fun s' h' => ?_⟩, hF'⟩
        have e1 := hu s (hs.2.1 s b hss hb)
        rw [hu s' (hs.2.1 s' b h' hb), e1]
      · exact ((hF' x hx).not_hasCand hc).elim
    · have hF₁ := hF.step hb hs
      rcases List.mem_cons.mp hx with rfl | hx
      · exact (hF₁.not_hasCand hc).elim
      · exact .inr ⟨hF₁, exclL_forall₂ hb hr h ⟨x, hx, hc⟩⟩

theorem exclL_fresh {N : Nat} {b : BlockId} (hb : b < N) :
    ∀ {pre L : List Cfg.Act}, (∀ x ∈ pre, FreshAct N x) → ExclL b L → ExclL b (pre ++ L)
  | [], _, _, h => h
  | x :: _, _, hp, h =>
    .inr ⟨(hp x List.mem_cons_self).freeOf hb, exclL_fresh hb (fun y hy => hp y (List.mem_cons_of_mem _ hy)) h⟩

theorem exclL_drop {b : BlockId} :
    ∀ {L : List Cfg.Act} (k : Nat), ExclL b L → (∃ a ∈ L.drop k, HasCand b a) → ExclL b (L.drop k)
  | L, 0, h, _ => h
  | [], _ + 1, h, _ => h.elim
  | a :: L, k + 1, h, hc => by
    simp only [List.drop_succ_cons] at hc ⊢
    rcases h with ⟨-, hF⟩ | ⟨-, h⟩
    · obtain ⟨x, hx, hcx⟩ := hc
      exact ((hF x (List.mem_of_mem_drop hx)).not_hasCand hcx).elim
    · exact exclL_drop k h hc

/-- **The activations after a step**: new ones, fresh at or above the
old `next`, then a suffix of the old ones (`L.drop k`), each changed as
`SlotStep` allows. -/
def ActsStep (N : Nat) (L L' : List Cfg.Act) : Prop :=
  ∃ pre k L'', L' = pre ++ L'' ∧ (∀ x ∈ pre, FreshAct N x) ∧ F2 (SlotStep N) (L.drop k) L''

theorem exclL_actsStep {N : Nat} {b : BlockId} (hb : b < N) {L L' : List Cfg.Act} (h : ActsStep N L L')
    (hE : ExclL b L) (hc : ∃ a ∈ L', HasCand b a) : ExclL b L' := by
  obtain ⟨pre, k, L'', rfl, hp, hf⟩ := h
  obtain ⟨x, hx, hcx⟩ := hc
  rcases List.mem_append.mp hx with hx | hx
  · obtain ⟨s, -, hs⟩ := hcx
    exact absurd (Nat.lt_of_lt_of_le hb ((hp x hx).1 s b hs)) (Nat.lt_irrefl _)
  · refine exclL_fresh hb hp (exclL_forall₂ hb hf ?_ ⟨x, hx, hcx⟩)
    refine exclL_drop k hE ?_
    -- the witness came from some activation of `L.drop k`
    obtain ⟨s, hcs, hs⟩ := hcx
    have key : ∀ {L₀ L₁ : List Cfg.Act}, F2 (SlotStep N) L₀ L₁ → ∀ y ∈ L₁, HasCand b y →
        ∃ a ∈ L₀, HasCand b a := by
      intro L₀ L₁ h
      induction h with
      | nil => intro _ h; cases h
      | @cons a₀ a₁ L₀ L₁ hs' _ ih =>
        intro y hy hcy
        rcases List.mem_cons.mp hy with rfl | hy
        · obtain ⟨s', hcs', hss'⟩ := hcy
          exact ⟨a₀, List.mem_cons_self, s', hs'.1 ▸ hcs', hs'.2.1 s' b hss' hb⟩
        · obtain ⟨a, ha, hca⟩ := ih y hy hcy
          exact ⟨a, List.mem_cons_of_mem _ ha, hca⟩
    exact key hf x hx ⟨s, hcs, hs⟩

theorem forall₂_refl (N : Nat) : ∀ L : List Cfg.Act, F2 (SlotStep N) L L
  | [] => .nil
  | a :: L => .cons (SlotStep.refl N a) (forall₂_refl N L)

theorem actsStep_refl (N : Nat) (L : List Cfg.Act) : ActsStep N L L :=
  ⟨[], 0, L, rfl, (fun _ h => by cases h), forall₂_refl N L⟩

theorem actsStep_eq {N : Nat} {L L' : List Cfg.Act} (h : L' = L) : ActsStep N L L' := h ▸ actsStep_refl N L

theorem actsStep_head {N : Nat} {a a' : Cfg.Act} {L : List Cfg.Act} (h : SlotStep N a a') :
    ActsStep N (a :: L) (a' :: L) :=
  ⟨[], 0, a' :: L, rfl, (fun _ h => by cases h), .cons h (forall₂_refl N L)⟩

theorem actsStep_push {N : Nat} {c : Cfg.Act} {L : List Cfg.Act} (h : FreshAct N c) : ActsStep N L (c :: L) :=
  ⟨[c], 0, L, rfl, (fun x hx => by simp only [List.mem_singleton] at hx; exact hx ▸ h), forall₂_refl N L⟩

theorem actsStep_pop {N : Nat} {x a a' : Cfg.Act} {L : List Cfg.Act} (h : SlotStep N a a') :
    ActsStep N (x :: a :: L) (a' :: L) :=
  ⟨[], 1, a' :: L, rfl, (fun _ h => by cases h), .cons h (forall₂_refl N L)⟩

theorem actsStep_pushHead {N : Nat} {c a a' : Cfg.Act} {L : List Cfg.Act} (hc : FreshAct N c)
    (h : SlotStep N a a') : ActsStep N (a :: L) (c :: a' :: L) :=
  ⟨[c], 0, a' :: L, rfl, (fun x hx => by simp only [List.mem_singleton] at hx; exact hx ▸ hc),
    .cons h (forall₂_refl N L)⟩

theorem actsStep_nil (N : Nat) (L : List Cfg.Act) : ActsStep N L [] :=
  ⟨[], L.length, [], rfl, (fun _ h => by cases h), by rw [List.drop_length]; exact .nil⟩

theorem actsStep_pop' {N : Nat} {a : Cfg.Act} {L L' : List Cfg.Act} (h : L' = L) : ActsStep N (a :: L) L' :=
  ⟨[], 1, L', rfl, (fun _ h => by cases h), h ▸ forall₂_refl N L⟩

/-! ### Fresh blocks of the allocations -/

theorem allocSlots_bs {f : Cfg.Func} {u : Nat} {σ : SlotId → Option BlockId} {m : Mem} {ss : List SlotId}
    {σ' : SlotId → Option BlockId} {m' : Mem} {bs : List BlockId} (h : Cfg.AllocSlots f u σ m ss σ' m' bs) :
    ∀ x ∈ bs, m.next ≤ x := by
  induction h with
  | nil => intro _ h; cases h
  | @cons σ m s ss d σ' m' bs _ _ _ ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact Nat.le_refl _
    · exact Nat.le_of_succ_le (ih x hx)

theorem bindParams_bs {f : Cfg.Func} {u : Nat} {σ : SlotId → Option BlockId} {m : Mem} {ps : List (SlotId × Sty)}
    {vs : List Val} {σ' : SlotId → Option BlockId} {m' : Mem} {bs : List BlockId}
    (h : Cfg.BindParams f u σ m ps vs σ' m' bs) : ∀ x ∈ bs, m.next ≤ x := by
  induction h with
  | nil => intro _ h; cases h
  | @cons σ m s t ps v vs d m₂ σ' m' bs _ _ hI _ ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact Nat.le_refl _
    · exact Nat.le_trans (Nat.le_trans (Nat.le_succ _) (Bridge.LiveOwner.OwnK.initialise hI).next) (ih x hx)

theorem vaEntry_bs {T : LeanCFrontend.Target} {u : Nat} {va : Option (Nat × Nat × Nat)}
    {tys : List LeanCFrontend.Ast.CType} {vs : List Val} {m : Mem} {bs : List BlockId} {vf : Option VaFrame}
    {bs' : List BlockId} {m' : Mem} (h : VaEntry T u va tys vs m bs vf bs' m') : ∀ x ∈ bs', x ∈ bs ∨ m.next ≤ x := by
  cases h with
  | plain => exact fun x hx => .inl hx
  | va =>
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact .inl hx
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact .inr (Nat.le_refl _)
      · exact .inr (Nat.le_succ _)

theorem eraseEach_sub : ∀ {l bs : List BlockId} {x : BlockId}, x ∈ eraseEach l bs → x ∈ l
  | _, [], _, h => h
  | _, _ :: _, _, h => List.mem_of_mem_erase (eraseEach_sub h)

theorem setDst_live (a : Cfg.Act) (dst : Option ATemp) (v : Val) : (a.setDst dst v).live = a.live := by
  cases dst <;> rfl

/-- A new activation of a call: its slots are its parameters', fresh. -/
theorem bindParams_fresh {f : Cfg.Func} {u : Nat} {m : Mem} {ps : List (SlotId × Sty)} {vs : List Val}
    {σ : SlotId → Option BlockId} {m' : Mem} {bs : List BlockId}
    (h : Cfg.BindParams f u (fun _ => none) m ps vs σ m' bs) : ∀ s bb, σ s = some bb → m.next ≤ bb := by
  intro s bb hs
  rcases (Priv.bindParams_slots h).2 s bb hs with h | ⟨-, h, -⟩
  · cases h
  · exact h

section
variable {gs : List Cfg.Unit} {E : EnvSpec}

/-- **The activations after a step**, as `ActsStep` describes them,
for the old `next`. -/
theorem acts_step {log : List Event} {s s' : Cfg.State} {l : Option Event} (hs : Cfg.Step instrSem gs E log s l s') :
    ActsStep (memOf s).next (actsOf s) (actsOf s') := by
  cases hs with
  | op => exact actsStep_head (SlotStep.ofEq rfl rfl rfl)
  | vol =>
    show ActsStep _ (_ :: _) (_ :: (Cfg.recordEv _ _).map frameAct)
    rw [Priv.frameAct_recordEv]
    exact actsStep_head (SlotStep.ofEq rfl rfl rfl)
  | atomVol =>
    show ActsStep _ (_ :: _) (_ :: (Cfg.recordEv _ _).map frameAct)
    rw [Priv.frameAct_recordEv]
    exact actsStep_head (SlotStep.ofEq rfl rfl rfl)
  | call hc =>
    cases hc with
    | internal _ _ _ _ _ _ _ _ _ hbp hva _ =>
      refine actsStep_push ⟨fun s bb h => bindParams_fresh hbp s bb h, fun x hx => ?_⟩
      rcases vaEntry_bs hva x hx with hx | hx
      · exact bindParams_bs hbp x hx
      · exact Nat.le_trans (Priv.bindParams_slots hbp).1 hx
    | external => exact actsStep_refl _ _
    | placeRefused => exact actsStep_nil _ _
  | alloc hal =>
    refine actsStep_head ⟨rfl, fun s bb h hb => ?_, fun x hx => ?_⟩
    · rcases (Priv.allocSlots_slots hal).2.1 s bb h with h | ⟨h, -⟩
      · exact h
      · exact absurd hb (Nat.not_lt.mpr h)
    · rcases List.mem_append.mp hx with hx | hx
      · exact .inr (allocSlots_bs hal x hx)
      · exact .inl hx
  | free => exact actsStep_head ⟨rfl, fun _ _ h _ => h, fun _ hx => .inl (eraseEach_sub hx)⟩
  | dynAlloc =>
    refine actsStep_head ⟨rfl, fun s bb h hb => ?_, fun x hx => ?_⟩
    · rcases Priv.setSlot_some h with ⟨-, rfl⟩ | ⟨-, h⟩
      · exact absurd hb (Nat.lt_irrefl _)
      · exact h
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact .inr (Nat.le_refl _)
      · exact .inl hx
  | alloca =>
    refine actsStep_head ⟨rfl, fun _ _ h _ => h, fun x hx => ?_⟩
    rcases List.mem_append.mp hx with hx | hx
    · exact .inl hx
    · rw [List.mem_singleton.mp hx]; exact .inr (Nat.le_refl _)
  | jump ht =>
    obtain ⟨-, -, -, -, rfl⟩ := ht
    exact actsStep_head (SlotStep.ofEq rfl rfl rfl)
  | branch _ _ ht =>
    obtain ⟨-, -, -, -, rfl⟩ := ht
    exact actsStep_head (SlotStep.ofEq rfl rfl rfl)
  | retInternal =>
    exact actsStep_pop (SlotStep.ofEq (Priv.setDst_fn' _ _ _) (Priv.setDst_slots _ _ _) (setDst_live _ _ _))
  | retOut => exact actsStep_pop' (Priv.frameAct_recordEv _ _)
  | extRet =>
    exact actsStep_head (SlotStep.ofEq (Priv.setDst_fn' _ _ _) (Priv.setDst_slots _ _ _) (setDst_live _ _ _))
  | callIn _ _ hops hoa hbp _ =>
    have hn := ((Bridge.LiveOwner.OwnK.envOps hops).trans (Bridge.LiveOwner.OwnK.ofAbiList hoa)).next
    show ActsStep _ _ (_ :: (Cfg.recordEv _ _).map frameAct)
    rw [Priv.frameAct_recordEv]
    exact actsStep_push ⟨fun s bb h => Nat.le_trans hn (bindParams_fresh hbp s bb h),
      fun x hx => Nat.le_trans hn (bindParams_bs hbp x hx)⟩
  | envIdle => exact actsStep_refl _ _
  | envStep => exact actsStep_refl _ _
  | callMem hc =>
    cases hc with
    | internal _ _ _ _ _ _ _ _ _ _ hal _ hbp _ =>
      have hn := (Bridge.LiveOwner.OwnK.alloc_eq hal).next
      exact actsStep_pushHead ⟨fun s bb h => Nat.le_trans hn (bindParams_fresh hbp s bb h),
        fun x hx => Nat.le_trans hn (bindParams_bs hbp x hx)⟩ (SlotStep.ofEq rfl rfl rfl)
    | external => exact actsStep_head (SlotStep.ofEq rfl rfl rfl)
    | placeRefused => exact actsStep_nil _ _
    | placeMemRefused => exact actsStep_nil _ _
  | endFull => exact actsStep_head (SlotStep.ofEq rfl rfl rfl)
  | _ => exact actsStep_nil _ _

variable {n₀ : Nat}

/-- **A parameter's new instance is exclusively its slot's**: the step
entering its function binds it to a fresh block, which no other slot of
the callee (`Priv.bindParams_inj`), no slot of an older activation and
no older live list has. -/
theorem bind_owned {log : List Event} {s s' : Cfg.State} {l : Option Event}
    (hs : Cfg.Step instrSem gs E log s l s') (hP : Priv.Inv n₀ s)
    (hL : ∀ a ∈ actsOf s, ∀ b ∈ a.live, b < (memOf s).next) (hE : Priv.Enters s s') {a' : Cfg.Act}
    (ha' : a' ∈ actsOf s') {sl : SlotId} {b : BlockId} (hsl : a'.slots sl = some b) (hc : sl ∈ candSlots a'.fn)
    (hle : (memOf s).next ≤ b) : ExclL b (actsOf s') := by
  have old : ∀ x ∈ actsOf s, FreeOf b x :=
    fun x hx => ⟨fun s h => absurd hle (Nat.not_le.mpr (slot_below hP hx h)),
      fun hx' => absurd hle (Nat.not_le.mpr (hL x hx b hx'))⟩
  obtain ⟨body, term, a₁, stk, m', rfl, hE⟩ := hE
  rcases hE with ⟨dst, g, sig, args, body₀, term₀, a₀, stk₀, m₀, rfl, hstk⟩ |
    ⟨dst, g, sig, n, al, args, bt, body₀, term₀, a₀, stk₀, m₀, rfl, hstk⟩ | ⟨stk₀, m₀, ev, rfl, hstk⟩
  rotate_left
  · have hrest : ∀ x ∈ stk.map frameAct, FreeOf b x := by
      subst hstk
      intro x hx
      simp only [List.map_cons, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact old a₀ List.mem_cons_self
      · exact old x (List.mem_cons_of_mem _ hx)
    simp only [actsOf, List.mem_cons] at ha'
    rcases ha' with rfl | ha'
    · cases hs with
      | callMem hcs =>
        cases hcs with
        | internal _ _ _ _ _ _ _ _ _ _ _ _ hbp _ =>
          have hle' := (Priv.bindParams_slots hbp).2 sl b hsl |>.elim (fun h => by cases h) (·.2.1)
          exact .inl ⟨⟨sl, hc, hsl, fun s' h' =>
            Priv.bindParams_inj hbp b (fun _ h => by cases h) hle' s' sl h' hsl⟩, hrest⟩
    · exact absurd hsl ((hrest a' ha').1 sl)
  rotate_right
  · have hrest : ∀ x ∈ stk.map frameAct, FreeOf b x :=
      fun x hx => old x (by subst hstk; simpa [actsOf, frameAct] using hx)
    simp only [actsOf, List.mem_cons] at ha'
    rcases ha' with rfl | ha'
    · cases hs with
      | call hcs =>
        cases hcs with
        | internal _ _ _ _ _ _ _ _ _ hbp _ _ =>
          exact .inl ⟨⟨sl, hc, hsl, fun s' h' =>
            Priv.bindParams_inj hbp b (fun _ h => by cases h) hle s' sl h' hsl⟩, hrest⟩
      | op hcl => exact absurd hcl (by simp [VerifiedCC.IR.Cfg.isCall])
      | vol hv => simp [VerifiedCC.IR.Cfg.isVol] at hv
      | atomVol hv => simp [Instr.isAtomic] at hv
    · exact absurd hsl ((hrest a' ha').1 sl)
  · have hrest : ∀ x ∈ (recordEv stk₀ ev).map frameAct, FreeOf b x :=
      fun x hx => old x (by rw [Priv.frameAct_recordEv] at hx; exact hx)
    simp only [actsOf, List.mem_cons] at ha'
    rw [← hstk] at hrest
    rcases ha' with rfl | ha'
    · cases hs with
      | callIn _ _ hops hoa hbp _ _ =>
        have hle' := (Priv.bindParams_slots hbp).2 sl b hsl |>.elim (fun h => by cases h) (·.2.1)
        exact .inl ⟨⟨sl, hc, hsl, fun s' h' =>
          Priv.bindParams_inj hbp b (fun _ h => by cases h) hle' s' sl h' hsl⟩, hrest⟩
      | extRet =>
        have := congrArg List.length hstk
        simp [Priv.length_recordEv'] at this
    · exact absurd hsl ((hrest a' ha').1 sl)

/-- **A step keeps `slot_owned`.** -/
theorem slot_owned_step {log : List Event} {s s' : Cfg.State} {l : Option Event}
    (hs : Cfg.Step instrSem gs E log s l s') (hP : Priv.Inv n₀ s)
    (hO : ∀ b, n₀ ≤ b → Owned b s → Excl b (actsOf s))
    (hL : ∀ a ∈ actsOf s, ∀ b ∈ a.live, b < (memOf s).next) :
    ∀ b, n₀ ≤ b → Owned b s' → Excl b (actsOf s') := by
  rintro b hb ⟨a', ha', sl, hsl, hc⟩
  refine excl_iff.mpr ?_
  rcases Priv.slots_step hs ha' hsl with ⟨a, ha, hfn, hsl₀, -⟩ | ⟨hle, hal⟩
  · exact exclL_actsStep (slot_below hP ha hsl₀) (acts_step hs)
      (excl_iff.mp (hO b hb ⟨a, ha, sl, hsl₀, hfn ▸ hc⟩)) ⟨a', ha', sl, hc, hsl⟩
  · rcases hal hc with ⟨ss, body, term, a, stk, m, rfl⟩ | hE
    rotate_left
    · exact bind_owned hs hP hL hE ha' hsl hc hle
    have old : ∀ x ∈ actsOf (.run (.alloc ss :: body) term a stk m), ∀ s, x.slots s ≠ some b :=
      fun x hx s h => absurd hle (Nat.not_le.mpr (slot_below hP hx h))
    cases hs with
    | alloc hal' =>
      simp only [actsOf, List.mem_cons] at ha'
      rcases ha' with rfl | ha'
      · refine .inl ⟨⟨sl, hc, hsl, fun s' h' => ?_⟩, fun x hx => ⟨?_, fun hx' => ?_⟩⟩
        · exact (Priv.allocSlots_slots hal').2.2 b (old a List.mem_cons_self) hle s' sl h' hsl
        · exact old x (List.mem_cons_of_mem _ hx)
        · exact absurd hle (Nat.not_le.mpr (hL x (List.mem_cons_of_mem _ hx) b hx'))
      · exact absurd hsl (old a' (List.mem_cons_of_mem _ ha') sl)
    | allocUB => cases ha'

/-- **A step keeps the result objects' ids below `next` and apart from
every slot binding**: a result object is an old one, or the one a
`callMem` allocates, at the old `next`, above every old slot instance and
below every new one (`Priv.tmps_origin`). -/
theorem tmps_step {log : List Event} {s s' : Cfg.State} {l : Option Event}
    (hs : Cfg.Step instrSem gs E log s l s') (hP : Priv.Inv n₀ s)
    (hB : ∀ a ∈ actsOf s, ∀ b ∈ a.tmps, b < (memOf s).next)
    (hF : ∀ a ∈ actsOf s, ∀ b ∈ a.tmps, ∀ x ∈ actsOf s, ∀ sl, x.slots sl ≠ some b) :
    (∀ a ∈ actsOf s', ∀ b ∈ a.tmps, b < (memOf s').next) ∧
      ∀ a ∈ actsOf s', ∀ b ∈ a.tmps, ∀ x ∈ actsOf s', ∀ sl, x.slots sl ≠ some b := by
  have hle : ∀ a ∈ actsOf s', (memOf s).next ≤ (memOf s').next := fun a ha =>
    (Priv.step_next hs).resolve_left fun hr => by rw [(Priv.term_of_not_running hr).1] at ha; cases ha
  refine ⟨fun a ha b hb => ?_, fun a ha b hb x hx sl hsl => ?_⟩
  · rcases Priv.tmps_origin hs ha hb with ⟨y, hy, hb'⟩ | ⟨-, h, -⟩
    · exact Nat.lt_of_lt_of_le (hB y hy b hb') (hle a ha)
    · exact h
  · rcases Priv.tmps_origin hs ha hb with ⟨y, hy, hb'⟩ | ⟨h1, -, h3⟩
    · rcases Priv.slots_step hs hx hsl with ⟨z, hz, -, hzs, -⟩ | ⟨h, -⟩
      · exact hF y hy b hb' z hz sl hzs
      · exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (hB y hy b hb') h)
    · rcases h3 x hx sl b hsl with ⟨z, hz, hzs⟩ | h
      · exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (slot_below hP hz hzs) h1)
      · exact Nat.lt_irrefl _ h

end

end VerifiedCC.Proof.Opt.Promote
