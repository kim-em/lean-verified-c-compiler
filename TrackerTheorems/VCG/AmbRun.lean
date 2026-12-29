/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.VCG.AmbTop
import TrackerTheorems.VCG.AmbExprS
import TrackerTheorems.VCG.AmbStmt

/-!
# The simulation of a statement of the `.amb` fragment

`reach_of_view`: a derivation of `Reach` (`openLTS`) from the view of a
real state (`SimR`, AmbTop.lean; at entry `entry_simR`, AmbEntry.lean)
is one from the real state, its predicates read through `SimR` (`Lift`).
The derivation must have no waiting state (`W` empty) and end (`Q`) only
at statement, expression or return states (`LiveSt`).

What fits that:
* a body of the fragment, which makes no call (`callStep_frag`), so its
  run never waits, ended at its returns: the view's return has no
  caller frame, so its steps leave the derivation (`view_ret_dead`), and
  the real return is related to it with the real frames whatever they
  are;
* a run of the fragment stopped at a statement boundary (`Q` of
  statement states): `SimR` asks the fragment of the continuation too
  (`SFragS`, `ContOK`), so a prefix such as `*p = 1;` of `*p = 1; g();`
  is simulated as an isolated fragment, in a continuation of the
  fragment, not in the body's own continuation holding the call; using
  it in the calling body is a separate composition (the mode switch, a
  follow-up), and the waiting states after the call are of the real run,
  not of a derivation this module reads.

The steps: each real step is made alike by the view (`simR_step`, from
`stmt_sim` and `expr_sim`, whose `hamb` is `hamb_of`); the view's frames
stay none (`frames_stmt`, `frames_expr`); and a real statement or
expression state steps by the progress theorem (`SInvAt.progress`, with
`PInv`).
-/

namespace VerifiedCC.Logic.VCG

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Proof.Progress TrackerTheorems.Run

/-- The frames of a statement, expression or return state. -/
def Frames : State → Option (List Frame)
  | .stmt _ _ _ stk _ | .expr _ _ _ _ stk _ | .ret _ _ _ stk _ => some stk
  | _ => none

section
variable {L : Linked} {E : EnvSpec} {log : List Event}

/-- A statement step keeps no frames none. -/
theorem frames_stmt {st k a m l s'} (hs : Step L E log (.stmt st k a [] m) l s') :
    Frames s' = some [] ∨ Frames s' = none := by
  cases hs <;> simp [Frames, recordEv]

/-- An expression step of the fragment keeps no frames none. -/
theorem frames_expr {e c k a m l s'} (hf : rfragOK e = true) (hs : Step L E log (.expr e c k a [] m) l s') :
    Frames s' = some [] ∨ Frames s' = none := by
  cases hs
  all_goals (try (simp [Frames, recordEv]; done))
  all_goals (try (frag_vac hf; done))
  all_goals (split <;> simp [Frames])


/-- A step from a return to no caller frame goes to a final, faulting,
undefined or environment-violating state. -/
theorem ret_succ_dead {v k a m l s'} (hs : Step L E log (.ret v k a [] m) l s') :
    (∃ m', s' = .wait [] m') ∨ s' = .refused ∨ s' = .wrong ∨ s' = .envWrong := by
  cases hs <;> simp [recordEv]

end

/-- A statement, expression or return state: one a derivation of the
view may end at (`Q`). -/
def LiveSt : State → Prop
  | .stmt .. | .expr .. | .ret .. => True
  | _ => False

section
variable {L : Linked} {E : EnvSpec}

/-- No derivation with no waiting state, of returns to no caller frame,
ending at statement, expression or return states, goes on from a final,
faulting, undefined or environment-violating state. -/
theorem reach_dead {I W Q : State × List Event → Prop} (hW : ∀ c, ¬ W c)
    (hQ : ∀ c, Q c → LiveSt c.1) {c : State × List Event}
    (hc : (∃ m', c.1 = .wait [] m') ∨ c.1 = .refused ∨ c.1 = .wrong ∨ c.1 = .envWrong)
    (h : Reach (openLTS L E) I W Q c) : False := by
  cases h with
  | done hq =>
    have e := hQ _ hq
    rcases hc with ⟨m', e'⟩ | e' | e' | e' <;> rw [e'] at e <;> exact e
  | wait hw _ _ _ => exact hW _ hw
  | step _ hu hf he _ hfl =>
    obtain ⟨c₁, t⟩ := c
    simp only [openLTS] at hu hf he hfl hc
    rcases hc with ⟨m', e'⟩ | e' | e' | e' <;> subst e' <;> simp_all

/-- **A view returning to no caller frame has no derivation that goes on.** -/
theorem view_ret_dead {I W Q : State × List Event → Prop} (hW : ∀ c, ¬ W c)
    (hQ : ∀ c, Q c → LiveSt c.1) {v k a m t}
    (hall : ∀ l sv', (openLTS L E).step (.ret v k a [] m, t) l sv' → Reach (openLTS L E) I W Q sv')
    (hex : ∃ l sv', (openLTS L E).step (.ret v k a [] m, t) l sv') : False := by
  obtain ⟨l, sv', hs⟩ := hex
  exact reach_dead hW hQ (ret_succ_dead hs.1) (hall l sv' hs)

end

/-! ### The view memories a redex's undefined behaviour is judged over -/

/-- `V₁`'s blocks are `V`'s, alive, sized and dead alike. -/
def BShape (V V₁ : Mem) : Prop :=
  ∀ b blk₁, V₁.blocks b = some blk₁ →
    ∃ blk, V.blocks b = some blk ∧ blk₁.alive = blk.alive ∧ blk₁.size = blk.size ∧ blk₁.died = blk.died

theorem BShape.refl (V : Mem) : BShape V V := fun _ blk h => ⟨blk, h, rfl, rfl, rfl⟩

theorem BShape.trans {V₀ V₁ V₂ : Mem} (h₁ : BShape V₀ V₁) (h₂ : BShape V₁ V₂) : BShape V₀ V₂ := by
  intro b blk₂ hb
  obtain ⟨blk₁, hb₁, e₁, e₂, e₃⟩ := h₂ b blk₂ hb
  obtain ⟨blk, hb', f₁, f₂, f₃⟩ := h₁ b blk₁ hb₁
  exact ⟨blk, hb', e₁.trans f₁, e₂.trans f₂, e₃.trans f₃⟩

theorem bShape_update {V : Mem} {b : BlockId} {blk blk' : Block} (hb : V.blocks b = some blk)
    (h₁ : blk'.alive = blk.alive) (h₂ : blk'.size = blk.size) (h₃ : blk'.died = blk.died) :
    BShape V (V.update b blk') := by
  intro x blk₁ hx
  simp only [Mem.update] at hx
  split at hx
  · rename_i e; subst e
    simp only [Option.some.injEq] at hx; subst hx
    exact ⟨blk, hb, h₁, h₂, h₃⟩
  · exact ⟨blk₁, hx, rfl, rfl, rfl⟩

theorem bShape_reveal {m m₁ : Mem} {b : BlockId} {a : Nat} (h : m.Reveal b m₁ a) : BShape m m₁ := by
  cases h with
  | known => exact .refl _
  | fresh hb => exact bShape_update hb rfl rfl rfl

theorem bShape_revealDead {m m₁ : Mem} {p : Ptr} (h : m.RevealDead p m₁) : BShape m m₁ := by
  cases h with
  | fresh hb => exact bShape_update hb rfl rfl rfl
  | _ => exact .refl _

theorem bShape_revealMore {m m₁ : Mem} (h : m.RevealMore m₁) : BShape m m₁ := by
  induction h with
  | refl => exact .refl _
  | step hr _ ih => exact (bShape_reveal hr).trans ih
  | dead hr _ ih => exact (bShape_revealDead hr).trans ih

theorem bShape_pickAt {m m₁ : Mem} {b off : Nat} {xs : List (BitVec 8)} (h : PickAt m b off xs m₁) :
    BShape m m₁ := by
  cases h with
  | mk hb => exact bShape_update hb rfl rfl rfl

theorem bShape_viewPick {V V₁ : Mem} (h : ViewPick V V₁) : BShape V V₁ := by
  rcases h with h | ⟨V₀, b, off, xs, h₁, h₂⟩
  · exact bShape_revealMore h
  · exact (bShape_revealMore h₁).trans (bShape_pickAt h₂)

/-- Live blocks have not died. -/
def AliveNone (V : Mem) : Prop := ∀ b blk, V.blocks b = some blk → blk.alive = true → blk.died = none

theorem NoEmptyLive.shape {V V₁ : Mem} (hs : BShape V V₁) (h : NoEmptyLive V) : NoEmptyLive V₁ := by
  intro b blk₁ hb ha
  obtain ⟨blk, hb', e₁, e₂, -⟩ := hs b blk₁ hb
  rw [e₂]; exact h b blk hb' (e₁ ▸ ha)

theorem AliveNone.shape {V V₁ : Mem} (hs : BShape V V₁) (h : AliveNone V) : AliveNone V₁ := by
  intro b blk₁ hb ha
  obtain ⟨blk, hb', e₁, -, e₃⟩ := hs b blk₁ hb
  rw [e₃]; exact h b blk hb' (e₁ ▸ ha)

theorem liveDisjoint_of {V : Mem} (hc : ∃ pl, Consistent V pl) (hd : AliveNone V) : LiveDisjoint V := by
  obtain ⟨pl, h₁, h₂, -⟩ := hc
  intro b b' blk blk' x x' hne hb hb' ha ha' hx hx'
  have e := (h₁ b blk hb).2.2.2 x hx
  have e' := (h₁ b' blk' hb').2.2.2 x' hx'
  have := h₂ b b' blk blk' hne hb hb' (by simp [lifetimesOverlap, hd b' blk' hb' ha'])
    (by simp [lifetimesOverlap, hd b blk hb ha])
  rwa [e, e'] at this

theorem AliveNone.to_view {K : KG} {M V : Mem} (hM : MRel K M V) (hw : MInv M) : AliveNone V := by
  intro b blkv hb ha
  obtain ⟨blk, cs, hb', rfl, -⟩ := hM.blocks_some' hb
  exact hw.died b blk hb' ha

/-- **`expr_sim`'s `hamb`**, from the real memory's invariants. -/
theorem hamb_of {K : KG} {m mv : Mem} {ev : RExpr} (hM : MRel K m mv) (hmi : MInv m) (hne : NoEmptyLive m) :
    ∀ V₁, (V₁ = mv ∨ ViewPick mv V₁) → ∀ rv rv' ev', Plug ev rv rv' ev' → ∀ p q, PtrRelRedex rv p q →
      AmbPair K V₁ p q := by
  intro V₁ hV _ _ _ _ p q _
  rcases hV with rfl | hV
  · exact ambPair_of_real hM hmi hne p q
  · have hsh := bShape_viewPick hV
    have hcv : ∃ pl, Consistent V₁ pl := by
      refine consistent_viewPick hV ?_
      obtain ⟨pl, hpl⟩ := placement_of_consistent hmi.consistent
      exact ⟨pl, ((hM.placement_iff pl).mp hpl).1⟩
    exact ambPair_of ((hne.to_view hM).shape hsh) (liveDisjoint_of hcv ((AliveNone.to_view hM hmi).shape hsh)) p q

/-! ### The simulation's steps -/

section
variable {fl vo va am mem : Bool} {L : Linked} {E : EnvSpec}

theorem viewOK_of {K : KG} {s' sv' : State} (hr : StRel K s' sv') (h : Frames sv' = some [] ∨ Frames sv' = none) :
    ViewOK sv' := by
  cases hr <;> simp_all [Frames, ViewOK]

theorem pInv_step (hU : UnitsAt ⟨fl, vo, va, am, mem⟩ L) (hvv : va = true → vo = false ∧ am = false) {log : List Event}
    {s s' : State} {l : Option Event} (hs : Step L E log s l s') (hS : SInvAt ⟨fl, vo, va, am, mem⟩ L s)
    (hp : PInv ⟨fl, vo, va, am, mem⟩ L s) : PInv ⟨fl, vo, va, am, mem⟩ L s' :=
  ⟨JInv.step hU hs hS hp.1 hvv, RInv.step hU hs hS hp.2.1,
    fun h => VerifiedCC.Proof.CStep.stateShape_step hs (hp.2.2 h) hS.vlaAllocOk⟩

/-- **Each real step is made alike by the view** (`Reach.sim`'s `hstep`). -/
theorem simR_step (hU : UnitsAt ⟨fl, vo, va, am, mem⟩ L) (hvv : va = true → vo = false ∧ am = false)
    {I W Q : State × List Event → Prop} (hW : ∀ c, ¬ W c) (hQ : ∀ c, Q c → LiveSt c.1)
    {s sv s' : State × List Event} {l : Option Event} (hr : SimR ⟨fl, vo, va, am, mem⟩ L s sv)
    (hall : ∀ l sv', (openLTS L E).step sv l sv' → Reach (openLTS L E) I W Q sv')
    (hsafe : ∀ l sv', (openLTS L E).step sv l sv' → ¬ (openLTS L E).ub sv')
    (hex : ∃ l sv', (openLTS L E).step sv l sv') (hs : (openLTS L E).step s l s') :
    ∃ sv', (openLTS L E).step sv l sv' ∧ SimR ⟨fl, vo, va, am, mem⟩ L s' sv' := by
  obtain ⟨K, ⟨ht, hst⟩, hfr, hi, hp, hv⟩ := hr
  obtain ⟨s₁, t⟩ := s; obtain ⟨sv₁, tv⟩ := sv; obtain ⟨s₁', t'⟩ := s'
  obtain ⟨hs, rfl⟩ := hs
  simp only at ht hst hfr hi hp hv hs
  subst ht
  have hnub : ∀ l sv'', Step L E t sv₁ l sv'' → sv'' ≠ .wrong := fun l sv'' h e =>
    hsafe l (sv'', t ++ l.toList) ⟨h, rfl⟩ (by subst e; trivial)
  cases hst with
  | stmt hM =>
    simp only [ViewOK] at hv; subst hv
    obtain ⟨sv₁', hsv, hrel, hfr'⟩ := stmt_sim hM hfr hi.1.1 hi.1.2.1 hs hnub
    exact ⟨(sv₁', t ++ l.toList), ⟨hsv, rfl⟩, K, ⟨rfl, hrel⟩, hfr', simInv_step hU hvv (by simp [SimSrc]) hfr hi hs,
      pInv_step hU hvv hs hi.2.2.2.2 hp, viewOK_of hrel (frames_stmt hsv)⟩
  | expr hM he =>
    simp only [ViewOK] at hv; subst hv
    have hfv : rfragOK _ = true := he.frag ▸ hfr.1
    obtain ⟨K', -, sv₁', hsv, hrel, hfr'⟩ := expr_sim hM he hfr hi.1.1 hi.1.2.1 hi.1.2.2.2 hi.2.2.2.1
      hi.2.1.1 hi.2.2.1 (hamb_of hM hi.2.1.1 hi.2.2.1) hs hnub
    exact ⟨(sv₁', t ++ l.toList), ⟨hsv, rfl⟩, K', ⟨rfl, hrel⟩, hfr', simInv_step hU hvv (by simp [SimSrc]) hfr hi hs,
      pInv_step hU hvv hs hi.2.2.2.2 hp, viewOK_of hrel (frames_expr hfv hsv)⟩
  | ret =>
    simp only [ViewOK] at hv; subst hv
    exact (view_ret_dead hW hQ hall hex).elim
  | _ => cases hs

/-- **A real state steps when its view does** (`Reach.sim`'s `hprog`). -/
theorem simR_prog (hU : UnitsAt ⟨fl, vo, va, am, mem⟩ L)
    {I W Q : State × List Event → Prop} (hW : ∀ c, ¬ W c) (hQ : ∀ c, Q c → LiveSt c.1)
    {s sv : State × List Event} (hr : SimR ⟨fl, vo, va, am, mem⟩ L s sv)
    (hall : ∀ l sv', (openLTS L E).step sv l sv' → Reach (openLTS L E) I W Q sv')
    (hex : ∃ l sv', (openLTS L E).step sv l sv') : ∃ l s', (openLTS L E).step s l s' := by
  obtain ⟨K, ⟨ht, hst⟩, hfr, hi, hp, hv⟩ := hr
  obtain ⟨s₁, t⟩ := s; obtain ⟨sv₁, tv⟩ := sv
  simp only at ht hst hfr hi hp hv
  subst ht
  cases hst with
  | stmt | expr =>
    rcases hi.2.2.2.2.progress (E := E) (log := t) hU hp.1 hp.2.1 hp.2.2 with h | h | h | h | h | ⟨l, s'', h⟩
    all_goals (try (simp [openLTS] at h; done))
    exact ⟨l, (s'', t ++ l.toList), h, rfl⟩
  | ret =>
    simp only [ViewOK] at hv; subst hv
    exact (view_ret_dead hW hQ hall hex).elim
  | _ => exact hex

/-- **A view's derivation is the real state's**, through `SimR`: from a
derivation of the view with no waiting state, ending at statement,
expression or return states, one of every real state it simulates. -/
theorem reach_of_view (hU : UnitsAt ⟨fl, vo, va, am, mem⟩ L) (hvv : va = true → vo = false ∧ am = false)
    {I W Q : State × List Event → Prop} (hW : ∀ c, ¬ W c) (hQ : ∀ c, Q c → LiveSt c.1)
    {sv : State × List Event} (h : Reach (openLTS L E) I W Q sv) :
    ∀ s, SimR ⟨fl, vo, va, am, mem⟩ L s sv →
      Reach (openLTS L E) (Lift (SimR ⟨fl, vo, va, am, mem⟩ L) I) (Lift (SimR ⟨fl, vo, va, am, mem⟩ L) W)
        (Lift (SimR ⟨fl, vo, va, am, mem⟩ L) Q) s :=
  Reach.sim (SimR ⟨fl, vo, va, am, mem⟩ L) (fun _ _ _ hw => hW _ hw) (fun _ _ h hu => simR_ub h hu)
    (fun _ _ h hf => simR_final h hf) (fun _ _ h hb => simR_envBad h hb) (fun _ _ h ht => simR_trap h ht)
    (fun _ _ h hf => simR_fault h hf) (fun c hq hu => by
      have e := hQ c hq; obtain ⟨c₁, t⟩ := c; simp only [openLTS] at hu e; split at hu <;> simp_all [LiveSt])
    (fun _ _ hr _ hall _ hex => simR_prog hU hW hQ hr hall hex)
    (fun _ _ _ _ hr _ hall hsafe hex hs => simR_step hU hvv hW hQ hr hall hsafe hex hs) h

end

end VerifiedCC.Logic.VCG
