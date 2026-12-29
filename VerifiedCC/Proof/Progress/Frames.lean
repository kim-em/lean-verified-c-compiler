/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Progress.Stmt
import VerifiedCC.Proof.CStep.Alloc

/-!
# The invariant of memory, scopes and frames under the steps

How `MemOK` (the memory invariant, the scopes, the suspended frames) and
`ActOK` follow a step: a memory operation that keeps the invariant and
the blocks (`MemOKAt.pres`), leaving scopes (`MemOKAt.freeAll`), entering a
block (`MemOKAt.enter`), suspending a full expression at a call
(`suspend`), and resuming one (`resume`).

Owner: lane A.
-/

namespace VerifiedCC.Proof.Progress

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.C VerifiedCC.Frontend VerifiedCC.Proof.CStep

variable {L : Linked} {fl : Bool} {vo : Bool} {va : Bool} {am mem : Bool}
variable {mem : Bool} {bf : Bool}

/-- Every block of `m` is a block of `m'` of the same size. -/
def SizeKeep (m m' : Mem) : Prop :=
  ∀ b blk, m.blocks b = some blk → ∃ blk', m'.blocks b = some blk' ∧ blk'.size = blk.size

theorem Keep.sizeKeep {m m' : Mem} (h : Keep m m') : SizeKeep m m' := fun b blk hb => by
  obtain ⟨blk', h1, h2, -⟩ := h b blk hb; exact ⟨blk', h1, h2⟩

theorem ActOK.sk {a : Act} {m m' : Mem} (h : ActOK L a m) (hk : SizeKeep m m') : ActOK L a m' := by
  refine ⟨h.sizes, fun x b hx => ?_, h.defn, h.inj, h.resDest, h.outDest, fun b hb => ?_, h.vaLocal⟩
  · obtain ⟨lv, blk, hlv, hb, hs⟩ := h.bound x b hx
    obtain ⟨blk', hb', hs'⟩ := hk b blk hb
    exact ⟨lv, blk', hlv, hb', by rw [hs']; exact hs⟩
  · obtain ⟨blk, hblk⟩ := h.vaLive b hb
    obtain ⟨blk', hb', -⟩ := hk b blk hblk
    exact ⟨blk', hb'⟩

/-- Binding locals (`AllocFacts`) keeps the variadic areas blocks of the
memory, and bound to no local: the new locals' blocks are fresh. -/
theorem ActOK.va_af {a a₁ : Act} {m m₁ : Mem} {xs : List String} {bs : List BlockId} (h : ActOK L a m)
    (hw : MInv m) (af : AllocFacts L a m xs a₁ m₁ bs) :
    (∀ b ∈ vaBlocks a₁, ∃ blk, m₁.blocks b = some blk) ∧ (∀ x b, a₁.locals x = some b → b ∉ vaBlocks a₁) := by
  have hv : vaBlocks a₁ = vaBlocks a := by unfold vaBlocks; rw [af.va]
  refine ⟨fun b hb => ?_, fun x b hx hb => ?_⟩
  · rw [hv] at hb
    obtain ⟨blk, hblk⟩ := h.vaLive b hb
    obtain ⟨blk', hb', -⟩ := af.keep b blk hblk
    exact ⟨blk', hb'⟩
  · rw [hv] at hb
    by_cases hxs : x ∈ xs
    · obtain ⟨b', hb', he⟩ := af.bound x hxs
      rw [hx] at he; cases he
      obtain ⟨blk, hblk⟩ := h.vaLive b hb
      have h₁ := hw.lt_next hblk
      exact absurd (af.fresh _ hb') (Nat.not_le.2 h₁)
    · rw [af.other x hxs] at hx; exact h.vaLocal x b hx hb

/-- The blocks an activation binds are below the next block. -/
theorem ActOK.lt_next {a : Act} {m : Mem} (h : ActOK L a m) (hw : MInv m) :
    ∀ x b, a.locals x = some b → b < m.next := fun x b hx => by
  obtain ⟨_, blk, -, hb, -⟩ := h.bound x b hx
  exact hw.lt_next hb

theorem SuspOKAt.sk {m m' : Mem} {e : RExpr} {c : ExprCont} {k : Cont} {a : Act} (h : SuspOKAt ⟨fl, vo, va, am, mem⟩ L m e c k a bf)
    (hk : SizeKeep m m') : SuspOKAt ⟨fl, vo, va, am, mem⟩ L m' e c k a bf := ⟨h.1.sk hk, h.2⟩

theorem FrameOKAt.sk {m m' : Mem} {f : Frame} (h : FrameOKAt ⟨fl, vo, va, am, mem⟩ L m f bf) (hk : SizeKeep m m') : FrameOKAt ⟨fl, vo, va, am, mem⟩ L m' f bf := by
  cases f with
  | internal => exact SuspOKAt.sk h hk
  | pending => exact ⟨SuspOKAt.sk h.1 hk, h.2⟩
  | asm => exact h

theorem ScopesOK.keep {m m' : Mem} {bs : List BlockId} (h : ScopesOK m bs) (hk : Keep m m') : ScopesOK m' bs :=
  ⟨h.1, fun b hb => keep_alive_unit hk (h.2 b hb)⟩

/-- A memory change that keeps the invariant and the blocks. -/
theorem MemOKAt.pres {m m' : Mem} {cur : List BlockId} {stk : List Frame} (h : MemOKAt ⟨fl, vo, va, am, mem⟩ L m cur stk bf) (hp : Pres m m') :
    MemOKAt ⟨fl, vo, va, am, mem⟩ L m' cur stk bf ∧ Keep m m' := by
  obtain ⟨hw', hk⟩ := hp h.1
  exact ⟨⟨hw', h.2.1.keep hk, fun f hf => (h.2.2 f hf).sk (Keep.sizeKeep hk)⟩, hk⟩

/-- Leaving scopes. -/
theorem MemOKAt.freeAll {m : Mem} {bs cur : List BlockId} {stk : List Frame} (h : MemOKAt ⟨fl, vo, va, am, mem⟩ L m (bs ++ cur) stk bf) :
    MemOKAt ⟨fl, vo, va, am, mem⟩ L (m.freeAll bs) cur stk bf ∧ SizeKeep m (m.freeAll bs) := by
  obtain ⟨hw, ⟨hnd, hal⟩, hfr⟩ := h
  rw [List.append_assoc] at hnd hal
  obtain ⟨hnd₁, hnd₂, hdis⟩ := List.nodup_append.1 hnd
  have hld : LiveDistinct m bs := ⟨hnd₁, fun b hb => by
    obtain ⟨blk, h1, h2, -⟩ := hal b (List.mem_append_left _ hb); exact ⟨blk, h1, h2⟩⟩
  obtain ⟨hw', hrest, hsz⟩ := freeAll_pres bs hw hld
  have hsk : SizeKeep m (m.freeAll bs) := fun b blk hb => by
    obtain ⟨x', h1, h2, -⟩ := hsz b blk hb; exact ⟨x', h1, h2⟩
  refine ⟨⟨hw', ⟨hnd₂, fun b hb => ?_⟩, fun f hf => (hfr f hf).sk hsk⟩, hsk⟩
  obtain ⟨blk, h1, h2, h3⟩ := hal b (List.mem_append_right _ hb)
  exact ⟨blk, hrest b blk (fun h' => hdis b h' b hb rfl) h1, h2, h3⟩

/-- Entering a block, or a function: new scopes of fresh blocks. -/
theorem MemOKAt.enter {m m' : Mem} {bs cur : List BlockId} {stk : List Frame} (h : MemOKAt ⟨fl, vo, va, am, mem⟩ L m cur stk bf)
    (hw' : MInv m') (hk : Keep m m') (hnd : bs.Nodup) (hfresh : ∀ b ∈ bs, m.next ≤ b)
    (hlive : ∀ b ∈ bs, ∃ blk, m'.blocks b = some blk ∧ blk.alive = true ∧ blk.owner = .unit) :
    MemOKAt ⟨fl, vo, va, am, mem⟩ L m' (bs ++ cur) stk bf := by
  obtain ⟨hw, ⟨hnd₀, hal⟩, hfr⟩ := h
  refine ⟨hw', ⟨?_, fun b hb => ?_⟩, fun f hf => (hfr f hf).sk (Keep.sizeKeep hk)⟩
  · rw [List.append_assoc]
    refine List.nodup_append.2 ⟨hnd, hnd₀, fun x hx y hy hxy => ?_⟩
    subst hxy
    obtain ⟨blk, h1, -⟩ := hal x hy
    exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (hw.lt_next h1) (hfresh x hx))
  · rw [List.append_assoc] at hb
    rcases List.mem_append.1 hb with hb | hb
    · exact hlive b hb
    · exact keep_alive_unit hk (hal b hb)

/-! ### Frames -/

theorem stkScopes_cons (f : Frame) (stk : List Frame) : stkScopes (f :: stk) = Frame.scopes f ++ stkScopes stk := rfl

theorem recordEv_scopes : ∀ (stk : List Frame) (ev : Event), stkScopes (recordEv stk ev) = stkScopes stk
  | [], _ => rfl
  | .internal .. :: stk, ev => by simp only [recordEv, stkScopes_cons, recordEv_scopes stk ev]
  | .pending .. :: _, _ => rfl
  | .asm .. :: _, _ => rfl

theorem recordEv_frames {m : Mem} : ∀ {stk : List Frame} (ev : Event), (∀ f ∈ stk, FrameOKAt ⟨fl, vo, va, am, mem⟩ L m f bf) →
    ∀ f ∈ recordEv stk ev, FrameOKAt ⟨fl, vo, va, am, mem⟩ L m f bf
  | [], _, h => h
  | .internal e c k a :: stk, ev, h => fun f hf => by
    rcases List.mem_cons.1 hf with rfl | hf
    · exact h (.internal e c k a) (List.mem_cons_self ..)
    · exact recordEv_frames ev (fun f hf => h f (List.mem_cons_of_mem _ hf)) f hf
  | .pending f₀ args hist rt e c k a :: stk, _, h => fun f hf => by
    rcases List.mem_cons.1 hf with rfl | hf
    · exact h (.pending f₀ args hist rt e c k a) (List.mem_cons_self ..)
    · exact h f (List.mem_cons_of_mem _ hf)
  | .asm info ins hist rs ds k a :: stk, _, h => fun f hf => by
    rcases List.mem_cons.1 hf with rfl | hf
    · exact h (.asm info ins hist rs ds k a) (List.mem_cons_self ..)
    · exact h f (List.mem_cons_of_mem _ hf)

theorem MemOKAt.recordEv {m : Mem} {cur : List BlockId} {stk : List Frame} (ev : Event) (h : MemOKAt ⟨fl, vo, va, am, mem⟩ L m cur stk bf) :
    MemOKAt ⟨fl, vo, va, am, mem⟩ L m cur (recordEv stk ev) bf :=
  ⟨h.1, by rw [recordEv_scopes]; exact h.2.1, recordEv_frames ev h.2.2⟩

theorem MemOKAt.recordEvs {m : Mem} {cur : List BlockId} : ∀ {stk : List Frame} (evs : List Event),
    MemOKAt ⟨fl, vo, va, am, mem⟩ L m cur stk bf → MemOKAt ⟨fl, vo, va, am, mem⟩ L m cur (evs.foldl C.recordEv stk) bf
  | _, [], h => h
  | _, ev :: evs, h => by simpa using MemOKAt.recordEvs evs (h.recordEv ev)

theorem ActOK.recordRet {a : Act} {m : Mem} (h : ActOK L a m) : ActOK L a m.recordRet := by
  cases h; constructor <;> assumption

theorem FrameOKAt.recordRet {m : Mem} {f : Frame} (h : FrameOKAt ⟨fl, vo, va, am, mem⟩ L m f bf) : FrameOKAt ⟨fl, vo, va, am, mem⟩ L m.recordRet f bf := by
  cases f with
  | internal => exact ⟨h.1.recordRet, h.2⟩
  | pending => exact ⟨⟨h.1.1.recordRet, h.1.2⟩, h.2⟩
  | asm => exact h.elim

/-- Recording a return's mask (`Mem.recordRet`) keeps `MemOKAt`. -/
theorem MemOKAt.recordRet {m : Mem} {cur : List BlockId} {stk : List Frame} (h : MemOKAt ⟨fl, vo, va, am, mem⟩ L m cur stk bf) :
    MemOKAt ⟨fl, vo, va, am, mem⟩ L m.recordRet cur stk bf :=
  ⟨h.1.recordRet, h.2.1, fun f hf => (h.2.2 f hf).recordRet⟩

/-- Suspending the current full expression at a call. -/
theorem suspend {e fe e' : RExpr} {fps : Footprint} {c : ExprCont} {a : Act} {m : Mem} {P : Program}
    {B : List String} {k : Cont} (hp : Plug e fe (.hole fps) e') (hP : L.units[a.unit]? = some P)
    (hact : ActOK L a m) (he : GRAt L a bf e) (hh : e.holes = 0) (hb : bf = true → ¬ IsBfD e) (hl : c.base = .discard ∨ NotLv e) (hc : GoodCAt ⟨fl, vo, va, am, mem⟩ L P a B c bf)
    (hk : GoodKTAt ⟨fl, vo, va, am, mem⟩ P a B c k bf) (hf : ¬ IsLv fe) (hd : fe.done = none) (hro : e.rmwOpen = false) :
    SuspOKAt ⟨fl, vo, va, am, mem⟩ L m e' c k a bf := by
  refine ⟨hact, P, B, hP, (plug_GR hp he).2 .hole (fun h => (hf h).elim) (fun _ => trivial) hd (.inl hro) (fun _ h => by simp [IsBfD] at h), ?_,
    fun hbt h => hb hbt (plug_isBfD hp (fun h => by simp [IsBfD] at h) h), ?_, hc, hk⟩
  · have h₁ := hp.holes; have h₂ := hp.holes_le
    simp only [RExpr.holes] at h₁; omega
  · rcases hl with hl | hl
    · exact .inl hl
    · exact .inr (plug_notLv hp hl fun _ => trivial)

/-- Resuming a suspended full expression with a value. -/
theorem resume {e e' : RExpr} {fp : Footprint} {v : Val} {fp' : Footprint} {c : ExprCont} {a : Act} {m : Mem}
    {k : Cont} (hp : PlugRet e (.hole fp) (.val v fp') e') (h : SuspOKAt ⟨fl, vo, va, am, mem⟩ L m e c k a bf) :
    ActOK L a m ∧ ∃ P B, L.units[a.unit]? = some P ∧ GRAt L a bf e' ∧ e'.holes = 0 ∧ (bf = true → ¬ IsBfD e') ∧ (c.base = .discard ∨ NotLv e') ∧
      GoodCAt ⟨fl, vo, va, am, mem⟩ L P a B c bf ∧ GoodKTAt ⟨fl, vo, va, am, mem⟩ P a B c k bf := by
  obtain ⟨hact, P, B, hP, he, hh, hb, hl, hc, hk⟩ := h
  refine ⟨hact, P, B, hP, (plugRet_GR hp he).2 .val (fun h => nomatch h) (fun _ => trivial) rfl
    (.inr fun h => by simp [RExpr.earlyOk] at h) (fun _ h => by simp [IsBfD] at h), ?_,
    fun hbt h => hb hbt (plugRet_isBfD hp (fun h => by simp [IsBfD] at h) h), ?_, hc, hk⟩
  · have h₁ := hp.holes; simp only [RExpr.holes] at h₁; omega
  · rcases hl with hl | hl
    · exact .inl hl
    · exact .inr (plugRet_notLv hp hl fun _ => trivial)

end VerifiedCC.Proof.Progress
