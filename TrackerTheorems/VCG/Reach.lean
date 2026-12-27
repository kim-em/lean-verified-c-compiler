/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Logic.Call
import TrackerTheorems.Logic.Open
import TrackerTheorems.Logic.Frame

/-!
# Silent segments under an invariant of the state

An `OpenSpec` (`TrackerTheorems/VCG/Spec.lean`) has an invariant `I` of
the state and the trace, which every state of a derivation that steps or
waits must meet (`Reach.step`, `Reach.wait`). A cut (`Reach.done`) checks
its postcondition alone. A rule that cuts at a state where `I` is needed
next establishes `I` there itself: `reach_callG` does so at the callee's
entry, with `Kept.pushArgs`.
The call rules' own steps (the evaluation of the designator and the
arguments, the call step, the return, an initialiser's store) change the
memory only by reading it, pushing fresh blocks, freeing blocks and
storing into the caller's objects. So the rules ask one thing of `I`
(`IKeep I K`): it is kept by a change of memory that keeps the
*protected* blocks `K` (`Kept`). Each block of the new memory is either
one of the old memory's at the same address, with the same size and the
same bytes in range (below its size) if protected, or an unprotected block that had no address before, now with
none or with one apart from every protected block's. The second case is
a new block or an old one whose address is revealed. `Kept.alloc` is
the case of a new block with no address. Every block of the old memory
is still a block of the new one, and the new memory's next block id is
at least the old one's (`Kept.next_le`). A store into a block the rule
is told is not protected (`¬ K b`) is a change that keeps `K`.

The invariant of the nauty theorem, `P c.2 ∧ Sk c.1` with `Sk` saying that
`stdout`'s block `bso` holds its startup bytes and is the only block at its
address, is kept with `K := (· = bso)`.

The lemmas lift the silent steps the rules take: a step whose every
successor is silent (`reach_silent`), the only successor (`reach_det`,
`Only.reachK`), and `exec_calls`'s cut rule for expressions with calls
(`reach_calls`), whose invariant gives `I` at each of its states.
-/

namespace VerifiedCC.Logic.VCG

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast
  TrackerTheorems.Run

/-- The memory of a state that has one. -/
def memOf : State → Option Mem
  | .stmt _ _ _ _ m => some m
  | .expr _ _ _ _ _ m => some m
  | .ret _ _ _ _ m => some m
  | .wait _ m => some m
  | .emit _ s => memOf s
  | _ => none

/-- **The address `x` is apart from the protected blocks' in `m'`**: no
protected block of `m'` is at it. -/
def AddrApart (K : BlockId → Prop) (m' : Mem) (x : Option Nat) : Prop :=
  ∀ a, x = some a → ∀ b₀ blk₀, K b₀ → m'.blocks b₀ = some blk₀ → blk₀.addr ≠ some a

/-- **`m'` keeps the protected blocks `K` of `m`**: each block of `m'` is
either not protected, with no address before (new, or one of `m`'s with
none) and an address apart from the protected blocks' (`AddrApart`; a
block revealed, or none), or one of `m`'s at the same address, with the
same size and the same bytes in range (below its size) if protected; and
every block of `m` is still a block of `m'` (blocks are never removed,
only freed); and `m'`'s next block id is at least `m`'s. A protected
block's bytes beyond its size are no part of its object (C17 6.2.6.1p2,
p4) and are not kept. -/
structure Kept (K : BlockId → Prop) (m m' : Mem) : Prop where
  new_or_old : ∀ b blk', m'.blocks b = some blk' →
    (¬ K b ∧ AddrApart K m' blk'.addr ∧ (m.blocks b = none ∨ ∃ blk, m.blocks b = some blk ∧ blk.addr = none)) ∨
    ∃ blk, m.blocks b = some blk ∧ blk'.addr = blk.addr ∧
      (K b → blk'.size = blk.size ∧ ∀ j, j < blk.size → blk'.contents j = blk.contents j)
  old : ∀ b blk, m.blocks b = some blk → ∃ blk', m'.blocks b = some blk'
  next_le : m.next ≤ m'.next

/-- **`I` is kept by every change of memory that keeps `K`** (`Kept`), the
trace and the rest of the state aside. -/
def IKeep (I : State × List Event → Prop) (K : BlockId → Prop) : Prop :=
  ∀ (s s' : State) (log : List Event) (m m' : Mem), memOf s = some m → memOf s' = some m' → Kept K m m' →
    I (s, log) → I (s', log)

namespace Kept
variable {K : BlockId → Prop}

theorem refl (m : Mem) : Kept K m m :=
  ⟨fun _ blk h => .inr ⟨blk, h, rfl, fun _ => ⟨rfl, fun _ _ => rfl⟩⟩, fun _ blk h => ⟨blk, h⟩, Nat.le_refl _⟩

/-- A protected block of `m'` is one of `m`'s, at the same address, of the
same size, with the same bytes in range. -/
theorem protected_old {m m' : Mem} (h : Kept K m m') {b : BlockId} {blk' : Block} (hk : K b)
    (hb : m'.blocks b = some blk') : ∃ blk, m.blocks b = some blk ∧ blk'.addr = blk.addr ∧
      blk'.size = blk.size ∧ ∀ j, j < blk.size → blk'.contents j = blk.contents j := by
  rcases h.1 b blk' hb with ⟨hn, -⟩ | ⟨blk, hb', ha, hc⟩
  · exact absurd hk hn
  · exact ⟨blk, hb', ha, hc hk⟩

theorem trans {m₁ m₂ m₃ : Mem} (h₁ : Kept K m₁ m₂) (h₂ : Kept K m₂ m₃) : Kept K m₁ m₃ := by
  refine ⟨fun b blk₃ hb₃ => ?_, fun b blk hb => ?_, Nat.le_trans h₁.next_le h₂.next_le⟩
  · rcases h₂.1 b blk₃ hb₃ with ⟨hk, hap, hn⟩ | ⟨blk₂, hb₂, ha₂, hc₂⟩
    · refine .inl ⟨hk, hap, ?_⟩
      rcases hn with hn | ⟨blk₂, hb₂, ha₂⟩
      · refine .inl ?_
        cases h : m₁.blocks b with
        | none => rfl
        | some blk₁ => obtain ⟨blk₂, hb₂'⟩ := h₁.2 b blk₁ h; rw [hn] at hb₂'; cases hb₂'
      · rcases h₁.1 b blk₂ hb₂ with ⟨-, -, hn'⟩ | ⟨blk₁, hb₁, ha₁, -⟩
        · exact hn'
        · exact .inr ⟨blk₁, hb₁, ha₁ ▸ ha₂⟩
    · rcases h₁.1 b blk₂ hb₂ with ⟨hk, hap, hn⟩ | ⟨blk₁, hb₁, ha₁, hc₁⟩
      · refine .inl ⟨hk, fun a ha b₀ blk₀ hk₀ hb₀ => ?_, hn⟩
        obtain ⟨blk₀', hb₀', ha₀, -⟩ := h₂.protected_old hk₀ hb₀
        rw [ha₀]; exact hap a (ha₂ ▸ ha) b₀ blk₀' hk₀ hb₀'
      · refine .inr ⟨blk₁, hb₁, ha₂.trans ha₁, fun hk => ⟨(hc₂ hk).1.trans (hc₁ hk).1, fun j hj => ?_⟩⟩
        exact ((hc₂ hk).2 j (by rw [(hc₁ hk).1]; exact hj)).trans ((hc₁ hk).2 j hj)
  · obtain ⟨blk₂, hb₂⟩ := h₁.2 b blk hb
    exact h₂.2 b blk₂ hb₂

/-- Replacing a block by one at the same address, with the same size and
bytes in range if it is protected. -/
theorem update {m : Mem} {b : BlockId} {blk blk' : Block} (hb : m.blocks b = some blk) (ha : blk'.addr = blk.addr)
    (hc : K b → blk'.size = blk.size ∧ ∀ j, j < blk.size → blk'.contents j = blk.contents j) :
    Kept K m (m.update b blk') := by
  refine ⟨fun b' blk'' h => ?_, fun b' blk₀ h => ?_, Nat.le_refl _⟩
  · simp only [Mem.update] at h
    split at h
    · next e => subst e; cases h; exact .inr ⟨blk, hb, ha, hc⟩
    · exact .inr ⟨blk'', h, rfl, fun _ => ⟨rfl, fun _ _ => rfl⟩⟩
  · simp only [Mem.update]
    split
    · exact ⟨_, rfl⟩
    · exact ⟨blk₀, h⟩

/-- Bytes written into a block not protected. -/
theorem setMem {m : Mem} {b : BlockId} (hk : ¬ K b) (off : Nat) (bs : List AByte) :
    Kept K m (VerifiedCC.Logic.setMem m b off bs) := by
  unfold VerifiedCC.Logic.setMem
  split
  · next blk hb => exact update hb rfl fun h => absurd h hk
  · exact refl m

/-- An integer store into a block not protected. -/
theorem storeMem {m : Mem} {b : BlockId} (hk : ¬ K b) (n : Nat) (v : Int) :
    Kept K m (VerifiedCC.Logic.storeMem m b n v) := by
  rw [storeMem_eq_setMem]; exact setMem hk _ _

/-- A block allocated, not protected, at the next block, which is none
of `m`'s. -/
theorem alloc {m : Mem} (hk : ¬ K m.next) (hf : m.blocks m.next = none) (size align : Nat) (ty : DeclTy)
    (kd : BlockKind) (o : Owner) (rl : Bool) : Kept K m (m.alloc size align ty kd o rl).1 := by
  refine ⟨fun b blk' h => ?_, fun b blk₀ h => ?_, by simp only [Mem.alloc, Mem.update]; exact Nat.le_succ _⟩
  · simp only [Mem.alloc, Mem.update] at h
    split at h
    · next e => subst e; cases h; exact .inl ⟨hk, (fun a ha => by cases ha), .inl hf⟩
    · exact .inr ⟨blk', h, rfl, fun _ => ⟨rfl, fun _ _ => rfl⟩⟩
  · simp only [Mem.alloc, Mem.update]
    split
    · exact ⟨_, rfl⟩
    · exact ⟨blk₀, h⟩

/-- A block freed. -/
theorem free {m : Mem} {b : BlockId} {blk : Block} (hb : m.blocks b = some blk) : Kept K m (m.free b blk) := by
  refine ⟨fun b' blk' h => ?_, fun b' blk₀ h => ?_, Nat.le_refl _⟩
  · simp only [Mem.free, Mem.update] at h
    split at h
    · next e => subst e; cases h; exact .inr ⟨blk, hb, rfl, fun _ => ⟨rfl, fun _ _ => rfl⟩⟩
    · exact .inr ⟨blk', h, rfl, fun _ => ⟨rfl, fun _ _ => rfl⟩⟩
  · simp only [Mem.free, Mem.update]
    split
    · exact ⟨_, rfl⟩
    · exact ⟨blk₀, h⟩

/-- Blocks freed. -/
theorem freeAll : ∀ (m : Mem) (bs : List BlockId), Kept K m (m.freeAll bs)
  | m, [] => refl m
  | m, b :: bs => by
    simp only [Mem.freeAll]
    split
    · next blk hb => exact (free hb).trans (freeAll _ bs)
    · exact freeAll m bs

/-- **The arguments pushed** (`pushArgs`) on a memory with no block from
`next` on, above every protected block. -/
theorem pushArgs {T : Target} {ps : List Param} {vs : List Val} {dt : QualType → DeclTy} (hargs : ArgsFit T ps vs) :
    ∀ {m : Mem}, Mem.Fresh m → (∀ b, K b → b < m.next) → Kept K m (VerifiedCC.Logic.pushArgs dt m ps vs) := by
  induction hargs with
  | nil => intro m _ _; exact refl m
  | @int p ps x vs n sg hp _ _ ih =>
    intro m hok hK
    have hk : ¬ K m.next := fun h => Nat.lt_irrefl _ (hK _ h)
    simp only [VerifiedCC.Logic.pushArgs, pushVal, hp.var.align]
    refine ((alloc hk (hok _ (Nat.le_refl _)) _ _ _ _ _ _).trans (storeMem (by simpa using hk) _ _)).trans
      (ih (fresh_storeMem (fresh_alloc hok) _ _ _) fun b hb => ?_)
    rw [pushCell_next]; exact Nat.lt_succ_of_lt (hK b hb)
  | @ptr p ps q vs hp _ ih =>
    intro m hok hK
    have hk : ¬ K m.next := fun h => Nat.lt_irrefl _ (hK _ h)
    simp only [VerifiedCC.Logic.pushArgs, pushVal]
    refine ((alloc hk (hok _ (Nat.le_refl _)) _ _ _ _ _ _).trans (setMem (by simpa using hk) _ _)).trans
      (ih (fresh_setMem (fresh_alloc hok) _ _ _) fun b hb => ?_)
    rw [pushPtr_next]; exact Nat.lt_succ_of_lt (hK b hb)

end Kept

namespace IKeep
variable {I : State × List Event → Prop} {K : BlockId → Prop}

/-- `I` moves between states of the same memory. -/
theorem same (h : IKeep I K) {s s' : State} {log : List Event} {m : Mem} (hs : memOf s = some m)
    (hs' : memOf s' = some m) (hI : I (s, log)) : I (s', log) :=
  h s s' log m m hs hs' (Kept.refl m) hI

/-- A trace invariant is kept by every change of memory. -/
theorem trace (P : List Event → Prop) (K : BlockId → Prop) : IKeep (fun c => P c.2) K :=
  fun _ _ _ _ _ _ _ _ h => h

end IKeep

/-! ### Silent steps -/

section
variable {L : Linked} {E : EnvSpec} {I W Q : State × List Event → Prop} {log : List Event}

/-- **A state whose steps are all silent** is a derivation when every
silent successor is. -/
theorem reach_silent {s : State} (hI : I (s, log)) (hex : ∃ s', Step L E log s none s')
    (hl : ∀ l s', Step L E log s l s' → l = none)
    (hk : ∀ s', Step L E log s none s' → Reach (openLTS L E) I W Q (s', log)) :
    Reach (openLTS L E) I W Q (s, log) := by
  obtain ⟨s', hs'⟩ := hex
  obtain ⟨h1, h2, h3, h4, h5⟩ := silent_node hs' log
  refine .step hI h1 h2 h3 h4 h5 ⟨none, (s', log), hs', by simp⟩ fun l c hs => ?_
  obtain ⟨hs, hc⟩ := hs
  have := hl _ _ hs; subst this
  rcases c with ⟨t, lg⟩
  simp only [Option.toList_none, List.append_nil] at hc; subst hc
  exact hk t hs

/-- **A step to the only successor.** -/
theorem reach_det {s s' : State} (hI : I (s, log)) (hs : Step L E log s none s')
    (hu : ∀ l s'', Step L E log s l s'' → l = none ∧ s'' = s') (hk : Reach (openLTS L E) I W Q (s', log)) :
    Reach (openLTS L E) I W Q (s, log) :=
  reach_silent hI ⟨s', hs⟩ (fun l s'' h => (hu l s'' h).1) fun s'' h => by rw [(hu none s'' h).2]; exact hk

/-- **A step to the only successor** (`Only`). -/
theorem Only.reachK {s s' : State} (h : Only L E log s s') (hI : I (s, log))
    (hk : Reach (openLTS L E) I W Q (s', log)) : Reach (openLTS L E) I W Q (s, log) :=
  reach_det hI h.1 h.2 hk

/-- **An expression with calls runs to its value**: `exec_calls` with the
preconditions of the ready calls proved (`PreOK`, `step_callsP`) in place
of `EnvSpec.PreTrue`, so that it holds in every environment. -/
theorem exec_callsP {Q : State → Prop} {c : ExprCont} {k : Cont} {a : Act} {stk : List Frame}
    (P : Mem → RExpr → Prop) (μ : RExpr → Nat) (hc : NotAsm c)
    (hdone : ∀ m r, P m r → r.done.isSome → Exec L E log Q (.expr r c k a stk m))
    (hshape : ∀ m r, P m r → r.done = none → PreOK L E log r a m ∧
      (∀ r₀ x r', Plug r r₀ x r' → InertOrCall L a m r₀) ∧ (∀ r₀ x r', PlugRet r r₀ x r' → InertOrCall L a m r₀) ∧
      ¬ ExprConflict r ∧
      (∀ fn args fty gen ty kids x e', Plug r (.op (.call fn args fty gen) ty kids) x e' →
        (∀ k ∈ kids, k.done.isSome) → r.rmwOpen = false → ∃ l s, CallStep L E log r c k a stk m l s))
    (hprog : ∀ m r, P m r → r.done = none → ∃ s, Step L E log (.expr r c k a stk m) none s)
    (hred : ∀ m r, P m r → r.done = none → ∀ r₀ x r' m', Plug r r₀ x r' → Inert L a m r₀ → Red ⟨L, a⟩ r₀ m x m' →
      P m' r' ∧ μ r' < μ r)
    (hcall : ∀ m r, P m r → r.done = none → ∀ l s, CallStep L E log r c k a stk m l s →
      l = none ∧ Exec L E log (fun s' => Q s' ∨ ∃ m' r', s' = .expr r' c k a stk m' ∧ P m' r' ∧ μ r' < μ r) s) :
    ∀ m r, P m r → Exec L E log Q (.expr r c k a stk m) := by
  intro m r
  induction hμ : μ r using Nat.strongRecOn generalizing m r with
  | _ n ih =>
    intro hP
    cases hd : r.done with
    | some fp => exact hdone m r hP (by simp [hd])
    | none =>
      obtain ⟨hpre, hp, hpr, hnc, hcs⟩ := hshape m r hP hd
      have hcls := fun {l s} (hs : Step L E log (.expr r c k a stk m) l s) =>
        step_callsP hpre hp hpr hnc hd hc hcs hs
      refine .step (hprog m r hP hd) (fun l s hs => ?_) fun s hs => ?_
      · rcases hcls hs with ⟨hl, -⟩ | hcs'
        · exact hl
        · exact (hcall m r hP hd l s hcs').1
      · rcases hcls hs with ⟨-, r₀, x, r', m', hpl, hi, hr, rfl⟩ | hcs'
        · obtain ⟨hP', hlt⟩ := hred m r hP hd r₀ x r' m' hpl hi hr
          exact ih _ (hμ ▸ hlt) m' r' rfl hP'
        · refine (hcall m r hP hd none s hcs').2.bind fun s' hs' => ?_
          rcases hs' with hq | ⟨m', r', rfl, hP', hlt⟩
          · exact .done hq
          · exact ih _ (hμ ▸ hlt) m' r' rfl hP'

/-- **An expression with calls runs to its value** (`exec_calls`), under
the invariant `I`, which holds at every expression state meeting `P`
(`hI`): every call returns into an expression state meeting `P` with a
smaller `μ`, or reaches `Q`. -/
theorem reach_calls {c : ExprCont} {k : Cont} {a : Act} {stk : List Frame}
    (P : Mem → RExpr → Prop) (μ : RExpr → Nat) (hc : NotAsm c)
    (hI : ∀ m r, P m r → I (.expr r c k a stk m, log))
    (hdone : ∀ m r, P m r → r.done.isSome → Reach (openLTS L E) I W Q (.expr r c k a stk m, log))
    (hshape : ∀ m r, P m r → r.done = none → PreOK L E log r a m ∧
      (∀ r₀ x r', Plug r r₀ x r' → InertOrCall L a m r₀) ∧ (∀ r₀ x r', PlugRet r r₀ x r' → InertOrCall L a m r₀) ∧
      ¬ ExprConflict r ∧
      (∀ fn args fty gen ty kids x e', Plug r (.op (.call fn args fty gen) ty kids) x e' →
        (∀ k ∈ kids, k.done.isSome) → r.rmwOpen = false → ∃ l s, CallStep L E log r c k a stk m l s))
    (hprog : ∀ m r, P m r → r.done = none → ∃ s, Step L E log (.expr r c k a stk m) none s)
    (hred : ∀ m r, P m r → r.done = none → ∀ r₀ x r' m', Plug r r₀ x r' → Inert L a m r₀ → Red ⟨L, a⟩ r₀ m x m' →
      P m' r' ∧ μ r' < μ r)
    (hcall : ∀ m r, P m r → r.done = none → ∀ l s, CallStep L E log r c k a stk m l s →
      l = none ∧ Reach (openLTS L E) I W
        (fun c' => Q c' ∨ ∃ m' r', c' = (.expr r' c k a stk m', log) ∧ P m' r' ∧ μ r' < μ r) (s, log)) :
    ∀ m r, P m r → Reach (openLTS L E) I W Q (.expr r c k a stk m, log) := by
  intro m r
  induction hμ : μ r using Nat.strongRecOn generalizing m r with
  | _ n ih =>
    intro hP
    cases hd : r.done with
    | some fp => exact hdone m r hP (by simp [hd])
    | none =>
      obtain ⟨hpre, hp, hpr, hnc, hcs⟩ := hshape m r hP hd
      have hcls := fun {l s} (hs : Step L E log (.expr r c k a stk m) l s) =>
        step_callsP hpre hp hpr hnc hd hc hcs hs
      refine reach_silent (hI m r hP) (hprog m r hP hd) (fun l s hs => ?_) fun s hs => ?_
      · rcases hcls hs with ⟨hl, -⟩ | hcs'
        · exact hl
        · exact (hcall m r hP hd l s hcs').1
      · rcases hcls hs with ⟨-, r₀, x, r', m', hpl, hi, hr, rfl⟩ | hcs'
        · obtain ⟨hP', hlt⟩ := hred m r hP hd r₀ x r' m' hpl hi hr
          exact ih _ (hμ ▸ hlt) m' r' rfl hP'
        · refine (hcall m r hP hd none s hcs').2.bind fun c' hs' => ?_
          rcases hs' with hq | ⟨m', r', rfl, hP', hlt⟩
          · exact .done hq
          · exact ih _ (hμ ▸ hlt) m' r' rfl hP'

/-- **The return into the caller** (`exec_retInternal`), under `I`. -/
theorem reach_retInternal {v : Val} {k : Cont} {a : Act} {e : RExpr} {c : ExprCont} {k' : Cont} {a' : Act}
    {stk : List Frame} {m : Mem}
    (hrm : retInMem L.target (L.comps a.unit) (L.enums a.unit) a.fn.type.ret.ty = false) (hpass : Passable m v)
    (hnr : ¬ L.NoreturnFn a.fn) (hex : ∃ fp e', PlugRet e (.hole fp) (.val v fp.settleCall) e')
    (hI : I (.ret v k a (.internal e c k' a' :: stk) m, log))
    (h : ∀ fp e', PlugRet e (.hole fp) (.val v fp.settleCall) e' →
      Reach (openLTS L E) I W Q (.expr e' c k' a' stk (m.freeAll k.scopes), log)) :
    Reach (openLTS L E) I W Q (.ret v k a (.internal e c k' a' :: stk) m, log) := by
  obtain ⟨fp, e', hp⟩ := hex
  refine reach_silent hI ⟨_, .retInternal hrm hpass hp⟩ (fun l s hs => (step_retInternal hrm hpass hnr hs).1)
    fun s hs => ?_
  obtain ⟨-, fp', e'', hp', rfl⟩ := step_retInternal hrm hpass hnr hs
  exact h _ _ hp'
end

end VerifiedCC.Logic.VCG
