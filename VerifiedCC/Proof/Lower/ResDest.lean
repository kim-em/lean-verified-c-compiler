/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.Acts
import VerifiedCC.Proof.Lower.DesigMem

/-!
# The result objects of the activations have no volatile bit

An activation the environment started by a call in to a definition
whose result is returned in memory keeps the object the caller provided
(`C.Act.resDest`, set only by a call in, `Step.callIn` or `Step.callInVol`,
from `InArgs.mem`, by `Act.startIn`). Its
return stores the value there (`Step.retOutMem`, with no volatile
check); the lowered return copies it there (Lc's `copy`, which asks
`NoVolHit` of the destination).

`InArgs.mem` asks that the object have no volatile bit where the
pointer resolves, in the memory of the call in. `ResDestOK` states it
of every potential position of the pointer (`ResPos`), which does not
depend on the memory: a dead `.blk` pointer has one too, and the block
record there still falls under the condition. A resolution of a
positive number of bytes, when it succeeds, selects such a position
(`resPos_of_resolve`). A block's volatile bits depend only on its
declared type and size (`tySize`), so the fact carries over every
memory growth by blocks with no volatile bit, and the block of the
result object of positive size is one the memory has, so it is not one
of the new blocks of automatic volatile objects (`NVBack`,
`ResDestOK.back`). `ResDests` states it of every activation of a state;
it is part of `InvAt` (`Rel.lean`), kept by every step under the Lower
hypotheses (`resDests_step`, `DesigStep.lean`, from `ObjsVolOK` and
`InvAt`: a raw C step can allocate a volatile local of any shape, which
`memGrow_step` bounds).
-/

namespace VerifiedCC.Proof.Lower

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Proof.CStep

/-- The positions a pointer resolves to for an access of some bytes, in
any memory (`resPos_of_resolve`): `(b, off)` for `.blk b off _`, and the
start of the second block for an ambiguous pointer. -/
def ResPos : C.Ptr → C.BlockId → Nat → Prop
  | .blk b off _, b', off' => b' = b ∧ off' = off
  | .amb _ b₂ _ _, b', off' => b' = b₂ ∧ off' = 0
  | .addr _, _, _ => False

theorem ResPos.unique {p : C.Ptr} {b₁ b₂ : C.BlockId} {o₁ o₂ : Nat} (h₁ : ResPos p b₁ o₁) (h₂ : ResPos p b₂ o₂) :
    b₁ = b₂ ∧ o₁ = o₂ := by
  cases p with
  | blk => exact ⟨h₁.1.trans h₂.1.symm, h₁.2.trans h₂.2.symm⟩
  | amb => exact ⟨h₁.1.trans h₂.1.symm, h₁.2.trans h₂.2.symm⟩
  | addr => exact h₁.elim

/-- **Where a pointer resolves, for an access of some bytes**, in any
memory: `Mem.norm` keeps a `.blk` pointer, and takes an ambiguous one to
itself, to the start of its second block or past the end of its first
(where no byte resolves). -/
theorem resPos_of_resolve {m : C.Mem} {p : C.Ptr} {n al : Nat} {b : C.BlockId} {off : Nat}
    (h : Mem.Resolve m (m.norm p) n al b off) (hn : 0 < n) : ResPos p b off := by
  cases p with
  | blk b₀ o₀ s => cases h; exact ⟨rfl, rfl⟩
  | addr => cases h
  | amb b₁ b₂ i s =>
    unfold Mem.norm at h
    have past : ∀ {al}, ¬ Mem.Resolve m (.blk b₁ (m.blockSize b₁) .whole) n al b off := by
      intro al hr
      cases hr with
      | blk hb _ _ hs => simp only [Mem.blockSize, hb] at hs; omega
    rcases hc : m.choiceOf i with _ | _ | _
    · simp only [hc] at h
      by_cases h₂ : m.aliveB b₂ = true
      · by_cases h₁ : m.aliveB b₁ = true
        · simp only [h₁, h₂, ite_true] at h; cases h; exact ⟨rfl, rfl⟩
        · simp only [h₁, h₂, ite_true, ite_false, Bool.false_eq_true] at h; cases h; exact ⟨rfl, rfl⟩
      · simp only [h₂, ite_false, Bool.false_eq_true] at h; exact (past h).elim
    · simp only [hc] at h; exact (past h).elim
    · simp only [hc] at h; cases h; exact ⟨rfl, rfl⟩

theorem volBits_congr {blk blk' : C.Block} (h : tySize blk' = tySize blk) (off n : Nat) (mask : Nat → BitVec 8) :
    blk'.VolBits off n mask ↔ blk.VolBits off n mask := by
  unfold C.Block.VolBits
  simp only [volatileAt_congr h]

/-- The activation's result object, if it has one, has no volatile bit,
over the bytes of the function's result type (`objSize`), in memory `m`,
at any potential position of its pointer (`ResPos`, whether or not the
pointer resolves there now; a successful resolution of a positive
number of bytes selects one, `resPos_of_resolve`); and for a result of
positive size the block there is one of `m` (so a block a later step
allocates, `NVBack`'s automatic volatile objects, is never it;
c-2a-iii-2d-2b). -/
def ResDestOK (L : Linked) (m : C.Mem) (a : C.Act) : Prop :=
  ∀ p, a.resDest = some p → ∀ n, objSize L.target (L.comps a.unit) (L.enums a.unit) a.fn.type.ret.ty = some n →
    ∀ b off, ResPos p b off → (0 < n → (m.blocks b).isSome) ∧
      ∀ blk, m.blocks b = some blk → ¬ blk.VolBits off n (fun _ => 255)

/-- Every activation of the state (the current one and the suspended
callers') has `ResDestOK` in memory `m`. -/
def ResDests (L : Linked) (m : C.Mem) : C.State → Prop
  | .stmt _ _ a stk _ | .expr _ _ _ a stk _ | .ret _ _ a stk _ => ResDestOK L m a ∧ ∀ f ∈ stk, ResDestOK L m f.act
  | .wait stk _ => ∀ f ∈ stk, ResDestOK L m f.act
  | .wrong | .envWrong | .halted | .trapped | .refused => True
  | .emit _ s => ResDests L m s

variable {L : Linked}

/-- `ResDestOK` carries over a memory growth by blocks with no volatile
bit or new blocks of automatic volatile objects. -/
theorem ResDestOK.back {m m' : C.Mem} {a : C.Act} (h : ResDestOK L m a) (hg : TyGrow m m') (hk : NVBack m m') :
    ResDestOK L m' a := by
  intro p hp n hn b off hpos
  obtain ⟨hex, hnv⟩ := h p hp n hn b off hpos
  refine ⟨fun hn0 => ?_, fun blk' hb' hv => ?_⟩
  · obtain ⟨blk, hb⟩ := Option.isSome_iff_exists.1 (hex hn0)
    obtain ⟨blk', hb', -⟩ := hg b blk hb
    simp [hb']
  · rcases hk b blk' hb' with h₀ | ⟨blk, hb, he⟩ | ⟨hb₀, -⟩
    · obtain ⟨j, k, -, -, -, hv⟩ := hv
      exact h₀ j k hv
    · exact hnv blk hb ((volBits_congr he off n _).1 hv)
    · obtain ⟨j, -, h₁, h₂, -⟩ := hv
      have := hex (by omega)
      rw [hb₀] at this; cases this

theorem ResDests.back {m m' : C.Mem} : ∀ {s : C.State}, ResDests L m s → TyGrow m m' → NVBack m m' → ResDests L m' s
  | .stmt .., h, hg, hk | .expr .., h, hg, hk | .ret .., h, hg, hk =>
    ⟨h.1.back hg hk, fun f hf => (h.2 f hf).back hg hk⟩
  | .wait .., h, hg, hk => fun f hf => (h f hf).back hg hk
  | .wrong, _, _, _ | .envWrong, _, _, _ | .halted, _, _, _ | .trapped, _, _, _ | .refused, _, _, _ => trivial
  | .emit _ s, h, hg, hk => ResDests.back (s := s) h hg hk

theorem ResDestOK.allocLocals {m : C.Mem} {a a' : C.Act} {m₁ m₁' : C.Mem} {xs bs}
    (h : AllocLocals L a m₁ xs a' m₁' bs) (ha : ResDestOK L m a) : ResDestOK L m a' := by
  induction h with
  | nil => exact ha
  | cons _ _ _ _ ih => exact ih ha

theorem ResDestOK.bindParams {m : C.Mem} {a a' : C.Act} {m₁ m₁' : C.Mem} {ps vs bs}
    (h : BindParams L a m₁ ps vs a' m₁' bs) (ha : ResDestOK L m a) : ResDestOK L m a' := by
  induction h with
  | nil => exact ha
  | cons _ _ _ _ _ ih => exact ih ha
  | consFlt _ _ _ _ _ _ _ _ _ _ _ ih => exact ih ha
  | consAgg _ _ _ _ _ _ _ _ ih => exact ih ha

theorem ResDestOK.enter {m : C.Mem} {a a' : C.Act} {m₁ m₁' : C.Mem} {fs : List C.PathFrame} {k k' : C.Cont}
    (h : Enter L a m₁ fs k a' m₁' k') (ha : ResDestOK L m a) : ResDestOK L m a' :=
  Proof.CStep.Enter.allocs (P := fun a _ => ResDestOK L m a) (fun h ha => ha.allocLocals h) h ha

theorem resDests_recordEv {m : C.Mem} {stk : List C.Frame} (h : ∀ f ∈ stk, ResDestOK L m f.act) (ev : C.Event) :
    ∀ f ∈ recordEv stk ev, ResDestOK L m f.act := by
  match stk, h with
  | [], h => exact h
  | .internal e c k a :: stk, h =>
    intro g hg
    simp only [recordEv, List.mem_cons] at hg
    rcases hg with rfl | hg
    · exact h (.internal e c k a) List.mem_cons_self
    · exact resDests_recordEv (fun f hf => h f (List.mem_cons_of_mem _ hf)) ev g hg
  | .pending f args hist rt e c k a :: stk, h =>
    intro g hg
    simp only [recordEv, List.mem_cons] at hg
    rcases hg with rfl | hg
    · exact h (.pending f args hist rt e c k a) List.mem_cons_self
    · exact h g (List.mem_cons_of_mem _ hg)
  | .asm info ins hist rs ds k a :: stk, h =>
    intro g hg
    simp only [recordEv, List.mem_cons] at hg
    rcases hg with rfl | hg
    · exact h (.asm info ins hist rs ds k a) List.mem_cons_self
    · exact h g (List.mem_cons_of_mem _ hg)

theorem resDests_recordEvs {m : C.Mem} {stk : List C.Frame} (h : ∀ f ∈ stk, ResDestOK L m f.act) :
    ∀ evs : List C.Event, ∀ f ∈ evs.foldl recordEv stk, ResDestOK L m f.act
  | [] => h
  | ev :: evs => resDests_recordEvs (resDests_recordEv h ev) evs

/-- An activation an internal call starts has no result object. -/
theorem resDestOK_start {m : C.Mem} {u d body} : ResDestOK L m (Act.start u d body) :=
  fun _ hp => nomatch hp

/-- **The activation a call in starts** has `ResDestOK` in any memory
that grows the call in's argument memory (`TyGrow`) by blocks with no
volatile bit or fresh automatic volatile objects (`NVBack`'s third
case): `InArgs.mem` supplies a destination block the argument memory
has, for a result of positive size, with no volatile bit where the
result pointer resolves, and `ResDestOK.back` carries both over. -/
theorem resDestOK_startIn {m₁ m₂ m' : C.Mem} {u d body args vs dest}
    (hv : InArgs L m₁ u d body args m₂ vs dest) (hg : TyGrow m₂ m') (hk : NVBack m₂ m') :
    ResDestOK L m' (Act.startIn u d body dest) := by
  intro p hp n hn b off hpos
  cases hv with
  | scalar => cases hp
  | mem _ _ hn₀ _ hr hb₀ _ hnv hl =>
    cases hp
    have hkl := TyKeep.ofAbiList hl
    have hg' := hkl.grow.trans hg
    have hk' := hkl.nvBack.trans hkl.grow hk
    simp only [Act.startIn, Act.start] at hn
    rw [hn₀] at hn; cases hn
    rcases Nat.eq_zero_or_pos n with rfl | hpos₀
    · exact ⟨fun h => absurd h (Nat.lt_irrefl _), fun blk' _ hvb => by obtain ⟨j, -, h₁, h₂, -⟩ := hvb; omega⟩
    obtain ⟨rfl, rfl⟩ := (resPos_of_resolve hr hpos₀).unique hpos
    refine ⟨fun _ => ?_, fun blk' hb' hvb => ?_⟩
    · obtain ⟨blk', hb', -⟩ := hg' _ _ hb₀
      simp [hb']
    rcases hk' _ blk' hb' with h₀ | ⟨blk, hb, he⟩ | ⟨hn, -⟩
    · obtain ⟨j, k, -, -, -, hv⟩ := hvb
      exact h₀ j k hv
    · rw [hb₀] at hb; cases hb
      exact hnv ((volBits_congr he _ _ _).1 hvb)
    · rw [hb₀] at hn; cases hn

/-- **The activation a call returned in memory starts**
(`CallStep.internalMem`) has `ResDestOK` in any memory that grows the
one with its fresh temporary, of no volatile bit, by blocks with no
volatile bit or fresh automatic volatile objects. -/
theorem resDestOK_fresh {m₀ m' : C.Mem} {u d body} {bt : C.BlockId} {blk₀ : C.Block} (hb₀ : m₀.blocks bt = some blk₀)
    (hnv : ∀ j k, ¬ blk₀.VolatileAt j k) (hg : TyGrow m₀ m') (hk : NVBack m₀ m') :
    ResDestOK L m' (Act.startIn u d body (some (.blk bt 0 .whole))) := by
  intro p hp n _ b off hpos
  cases hp
  obtain ⟨rfl, rfl⟩ := hpos
  refine ⟨fun _ => ?_, fun blk' hb' hvb => ?_⟩
  · obtain ⟨blk', hb', -⟩ := hg _ _ hb₀
    simp [hb']
  rcases hk _ blk' hb' with h₀ | ⟨blk, hb, he⟩ | ⟨hn, -⟩
  · obtain ⟨j, k, -, -, -, hv⟩ := hvb
    exact h₀ j k hv
  · rw [hb₀] at hb; cases hb
    obtain ⟨j, k, -, -, -, hv⟩ := (volBits_congr he _ _ _).1 hvb
    exact hnv j k hv
  · rw [hb₀] at hn; cases hn

end VerifiedCC.Proof.Lower
