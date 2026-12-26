/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.C.Step

/-!
# The environment's operations with the marks erased

`C.Mem.eraseEnvMarks` (Quake Q5 PR C2, F2) clears every block's
`Block.envNoWrite`, the mark `Step.extRet` sets on a returned call out's
result buffer; `Step.envPlaceUB` judges that no execution of a response's
operations completes in that memory. Of the premises of `Mem.EnvOps`,
only its write rule's `Block.EnvWritable` reads the mark (`InitMem`
reads it too, but is no premise here), so the operations that complete
in a memory complete with its marks erased
(`envOps_eraseEnvMarks`), and in a memory with no marked block the erasure
is the identity (`eraseEnvMarks_eq`).
-/

namespace VerifiedCC.C.Mem

/-- A block with its mark erased. -/
def unmark (blk : Block) : Block := { blk with envNoWrite := false }

section unmark
variable (blk : Block)
@[simp] theorem unmark_size : (unmark blk).size = blk.size := rfl
@[simp] theorem unmark_align : (unmark blk).align = blk.align := rfl
@[simp] theorem unmark_contents : (unmark blk).contents = blk.contents := rfl
@[simp] theorem unmark_alive : (unmark blk).alive = blk.alive := rfl
@[simp] theorem unmark_addr : (unmark blk).addr = blk.addr := rfl
@[simp] theorem unmark_exposed : (unmark blk).exposed = blk.exposed := rfl
@[simp] theorem unmark_born : (unmark blk).born = blk.born := rfl
@[simp] theorem unmark_died : (unmark blk).died = blk.died := rfl
@[simp] theorem unmark_shared : (unmark blk).shared = blk.shared := rfl
@[simp] theorem unmark_kind : (unmark blk).kind = blk.kind := rfl
@[simp] theorem unmark_owner : (unmark blk).owner = blk.owner := rfl
@[simp] theorem unmark_ty : (unmark blk).ty = blk.ty := rfl
@[simp] theorem unmark_eff : (unmark blk).eff = blk.eff := rfl
@[simp] theorem unmark_regLike : (unmark blk).regLike = blk.regLike := rfl
@[simp] theorem unmark_loaderData : (unmark blk).loaderData = blk.loaderData := rfl
@[simp] theorem unmark_envNoWrite : (unmark blk).envNoWrite = false := rfl
@[simp] theorem unmark_isObject : (unmark blk).isObject = blk.isObject := rfl
@[simp] theorem unmark_fits : (unmark blk).Fits ↔ blk.Fits := Iff.rfl
@[simp] theorem lifetimesOverlap_unmark_left (b : Block) : lifetimesOverlap (unmark blk) b ↔ lifetimesOverlap blk b :=
  Iff.rfl
@[simp] theorem lifetimesOverlap_unmark_right (b : Block) : lifetimesOverlap b (unmark blk) ↔ lifetimesOverlap b blk :=
  Iff.rfl
end unmark

@[simp] theorem eraseEnvMarks_blocks (m : Mem) (b : BlockId) :
    m.eraseEnvMarks.blocks b = (m.blocks b).map unmark := rfl

theorem blocks_erase_some {m : Mem} {b : BlockId} {blk : Block} :
    m.eraseEnvMarks.blocks b = some blk ↔ ∃ blk₀, m.blocks b = some blk₀ ∧ blk = unmark blk₀ := by
  simp only [eraseEnvMarks_blocks, Option.map_eq_some_iff]
  exact ⟨fun ⟨a, h, e⟩ => ⟨a, h, e.symm⟩, fun ⟨a, h, e⟩ => ⟨a, h, e.symm⟩⟩


section fields
variable (m : Mem)
@[simp] theorem eraseEnvMarks_next : m.eraseEnvMarks.next = m.next := rfl
@[simp] theorem eraseEnvMarks_clock : m.eraseEnvMarks.clock = m.clock := rfl
@[simp] theorem eraseEnvMarks_ambChoice : m.eraseEnvMarks.ambChoice = m.ambChoice := rfl
@[simp] theorem eraseEnvMarks_ambRep : m.eraseEnvMarks.ambRep = m.ambRep := rfl
@[simp] theorem eraseEnvMarks_constraints : m.eraseEnvMarks.constraints = m.constraints := rfl
@[simp] theorem eraseEnvMarks_handedOff : m.eraseEnvMarks.handedOff = m.handedOff := rfl
@[simp] theorem eraseEnvMarks_loaderOn : m.eraseEnvMarks.loaderOn = m.loaderOn := rfl
end fields

/-- **With no marked block the erasure is the identity.** -/
theorem eraseEnvMarks_eq {m : Mem} (h : ∀ b blk, m.blocks b = some blk → blk.envNoWrite = false) :
    m.eraseEnvMarks = m := by
  rcases m with ⟨bl⟩
  simp only [eraseEnvMarks]
  congr 1
  funext b
  cases hb : bl b with
  | none => rfl
  | some blk =>
    have := h b blk hb
    rcases blk
    simp_all

theorem forall_blocks_erase {m : Mem} {P : BlockId → Block → Prop} :
    (∀ b blk, m.eraseEnvMarks.blocks b = some blk → P b blk) ↔
      ∀ b blk, m.blocks b = some blk → P b (unmark blk) := by
  constructor
  · intro h b blk hb; exact h b _ (by simp [hb])
  · intro h b blk hb
    obtain ⟨blk₀, hb₀, rfl⟩ := blocks_erase_some.1 hb
    exact h b blk₀ hb₀

theorem erase_update (m : Mem) (b : BlockId) (blk : Block) :
    (m.update b blk).eraseEnvMarks = m.eraseEnvMarks.update b (unmark blk) := by
  simp only [eraseEnvMarks, update]
  congr 1
  funext b'
  by_cases h : b' = b <;> simp only [h, ↓reduceIte] <;> rfl

theorem erase_alloc (m : Mem) (n al : Nat) (ty : DeclTy) (k : BlockKind) (o : Owner) (r : Bool) :
    (m.alloc n al ty k o r).1.eraseEnvMarks = (m.eraseEnvMarks.alloc n al ty k o r).1 := by
  simp only [eraseEnvMarks, alloc, update]
  congr 1
  funext b'
  by_cases h : b' = m.next <;> simp only [h, ↓reduceIte] <;> rfl

theorem erase_free (m : Mem) (b : BlockId) (blk : Block) :
    (m.free b blk).eraseEnvMarks = m.eraseEnvMarks.free b (unmark blk) := by
  simp only [eraseEnvMarks, free, update]
  congr 1
  funext b'
  by_cases h : b' = b <;> simp only [h, ↓reduceIte] <;> rfl

@[simp] theorem erase_blockSize (m : Mem) (b : BlockId) : m.eraseEnvMarks.blockSize b = m.blockSize b := by
  simp only [blockSize, eraseEnvMarks_blocks]; cases m.blocks b <;> rfl

@[simp] theorem erase_aliveB (m : Mem) (b : BlockId) : m.eraseEnvMarks.aliveB b = m.aliveB b := by
  simp only [aliveB, eraseEnvMarks_blocks]; cases m.blocks b <;> rfl

@[simp] theorem erase_norm (m : Mem) (p : Ptr) : m.eraseEnvMarks.norm p = m.norm p := by
  cases p <;> simp [norm, choiceOf]

theorem exists_blocks_erase {m : Mem} {b : BlockId} {P : Block → Prop} :
    (∃ blk, m.eraseEnvMarks.blocks b = some blk ∧ P blk) ↔ ∃ blk, m.blocks b = some blk ∧ P (unmark blk) := by
  constructor
  · rintro ⟨blk, hb, hp⟩
    obtain ⟨blk₀, hb₀, rfl⟩ := blocks_erase_some.1 hb
    exact ⟨blk₀, hb₀, hp⟩
  · rintro ⟨blk, hb, hp⟩
    exact ⟨_, by simp [hb], hp⟩

@[simp] theorem erase_isAlive (m : Mem) (b : BlockId) : m.eraseEnvMarks.isAlive b ↔ m.isAlive b := by
  simp only [isAlive]
  rw [exists_blocks_erase]
  rfl

@[simp] theorem erase_livePtr (m : Mem) (p : Ptr) : LivePtr m.eraseEnvMarks p ↔ LivePtr m p := by
  cases p <;> simp [LivePtr]

@[simp] theorem erase_ptrAddr (m : Mem) (p : Ptr) : m.eraseEnvMarks.ptrAddr p = m.ptrAddr p := by
  cases p <;> simp only [ptrAddr, eraseEnvMarks_blocks] <;> cases m.blocks _ <;> rfl

@[simp] theorem erase_fragAddr (m : Mem) (p : Ptr) : m.eraseEnvMarks.fragAddr p = m.fragAddr p := by
  cases p <;> simp only [fragAddr, eraseEnvMarks_blocks, erase_ptrAddr] <;> cases m.blocks _ <;> rfl

@[simp] theorem erase_intByte (m : Mem) (x : AByte) : m.eraseEnvMarks.intByte x = m.intByte x := by
  cases x <;> simp [intByte]

theorem erase_sharedAt {m : Mem} {a b blk base} (h : SharedAt m a b blk base) :
    SharedAt m.eraseEnvMarks a b (unmark blk) base := by
  obtain ⟨hb, h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨by simp [hb], h1, h2, h3, h4, h5, h6⟩

@[simp] theorem erase_reachable (m : Mem) (roots : List Val) (b : BlockId) :
    Reachable m.eraseEnvMarks roots b ↔ Reachable m roots b := by
  simp only [Reachable, erase_isAlive, ValReach, WordReach, erase_norm]
  rw [exists_blocks_erase]
  constructor
  · rintro ⟨h1, h2 | h2 | ⟨b', blk', i, hb', h3⟩⟩
    · exact ⟨h1, .inl h2⟩
    · exact ⟨h1, .inr (.inl h2)⟩
    · obtain ⟨blk₀, hb₀, rfl⟩ := blocks_erase_some.1 hb'
      exact ⟨h1, .inr (.inr ⟨b', blk₀, i, hb₀, h3⟩)⟩
  · rintro ⟨h1, h2 | h2 | ⟨b', blk', i, hb', h3⟩⟩
    · exact ⟨h1, .inl h2⟩
    · exact ⟨h1, .inr (.inl h2)⟩
    · exact ⟨h1, .inr (.inr ⟨b', unmark blk', i, by simp [hb'], h3⟩)⟩

theorem erase_consistent (m : Mem) (pl : BlockId → Nat) : Consistent m.eraseEnvMarks pl ↔ Consistent m pl := by
  simp only [Consistent, eraseEnvMarks_constraints]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨fun b blk hb => by simpa using h1 b _ (blocks_erase_some.2 ⟨_, hb, rfl⟩),
      fun b b' blk blk' hne hb hb' => by
        simpa using h2 b b' _ _ hne (blocks_erase_some.2 ⟨_, hb, rfl⟩) (blocks_erase_some.2 ⟨_, hb', rfl⟩), h3⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun b blk hb => ?_, fun b b' blk blk' hne hb hb' => ?_, h3⟩
    · obtain ⟨blk₀, hb₀, rfl⟩ := blocks_erase_some.1 hb
      simpa using h1 b blk₀ hb₀
    · obtain ⟨blk₀, hb₀, rfl⟩ := blocks_erase_some.1 hb
      obtain ⟨blk₁, hb₁, rfl⟩ := blocks_erase_some.1 hb'
      simpa using h2 b b' blk₀ blk₁ hne hb₀ hb₁

theorem erase_bounded (m : Mem) (pl : BlockId → Nat) : Bounded m.eraseEnvMarks pl ↔ Bounded m pl := by
  simp only [Bounded]
  rw [forall_blocks_erase]
  simp

theorem erase_placement (m : Mem) (pl : BlockId → Nat) : Placement m.eraseEnvMarks pl ↔ Placement m pl := by
  simp only [Placement, erase_consistent, erase_bounded]

theorem erase_keepsBound (m m' : Mem) :
    KeepsBound m.eraseEnvMarks m'.eraseEnvMarks ↔ KeepsBound m m' := by
  simp only [KeepsBound, erase_consistent, erase_bounded]

theorem erase_validAddr {m : Mem} {b blk a} (h : ValidAddr m b blk a) :
    ValidAddr m.eraseEnvMarks b (unmark blk) a := by
  obtain ⟨h1, h2, h3, h4, pl, hp, hpl⟩ := h
  refine ⟨h1, h2, h3, fun b' blk' a' hne hb' => ?_, pl, (erase_placement m pl).2 hp, hpl⟩
  obtain ⟨blk₀, hb₀, rfl⟩ := blocks_erase_some.1 hb'
  simpa using h4 b' blk₀ a' hne hb₀

theorem erase_deadAddr {m : Mem} {b blk a} (h : DeadAddr m b blk a) :
    DeadAddr m.eraseEnvMarks b (unmark blk) a := by
  obtain ⟨h1, h2, h3, pl, hp, hpl⟩ := h
  exact ⟨h1, h2, h3, pl, (erase_placement m pl).2 hp, hpl⟩

theorem erase_reveal {m m' : Mem} {b a} (h : Reveal m b m' a) :
    Reveal m.eraseEnvMarks b m'.eraseEnvMarks a := by
  cases h with
  | known hb ha hd => exact .known (blk := unmark _) (by simp [hb]) ha hd
  | fresh hb ha hd hv => rw [erase_update]; exact .fresh (blk := unmark _) (by simp [hb]) ha hd (erase_validAddr hv)

theorem erase_revealDead {m m' : Mem} {p} (h : RevealDead m p m') :
    RevealDead m.eraseEnvMarks p m'.eraseEnvMarks := by
  cases h with
  | known hb ha hd => exact .known (blk := unmark _) (by simp [hb]) ha hd
  | fresh hb ha hd hv => rw [erase_update]; exact .fresh (blk := unmark _) (by simp [hb]) ha hd (erase_deadAddr hv)
  | none hb => exact .none (by simp [hb])
  | other h => exact .other h

theorem erase_expose {m m' : Mem} {b a} (h : Expose m b m' a) :
    Expose m.eraseEnvMarks b m'.eraseEnvMarks a := by
  cases h with
  | mk hr hb => rw [erase_update]; exact .mk (blk := unmark _) (erase_reveal hr) (by simp [hb])

theorem erase_share {m m' : Mem} {b a} (h : Share m b m' a) :
    Share m.eraseEnvMarks b m'.eraseEnvMarks a := by
  cases h with
  | mk hr hb => rw [erase_update]; exact .mk (blk := unmark _) (erase_reveal hr) (by simp [hb])

theorem erase_ptrToInt {m m' : Mem} {p v} (h : PtrToInt m p m' v) :
    PtrToInt m.eraseEnvMarks p m'.eraseEnvMarks v := by
  cases h with
  | blk hb ho he => exact .blk (blk := unmark _) (by simp [hb]) ho (erase_expose he)
  | addr => exact .addr
  | amb he => exact .amb (erase_expose he)

theorem erase_exposeFrags {m m' : Mem} {bs} (h : ExposeFrags m bs m') :
    ExposeFrags m.eraseEnvMarks bs m'.eraseEnvMarks := by
  induction h with
  | nil => exact .nil
  | fragLive hl hp _ ih => exact .fragLive (by simpa using hl) (by simpa using erase_ptrToInt hp) ih
  | fragDead hl hp _ ih => exact .fragDead (by simpa using hl) (by simpa using erase_revealDead hp) ih
  | other hne _ ih => exact .other hne ih

theorem erase_exposeClosure {m m' : Mem} {roots} (h : ExposeClosure roots m m') :
    ExposeClosure roots m.eraseEnvMarks m'.eraseEnvMarks := by
  induction h with
  | done hd =>
    refine .done fun b blk hr hb => ?_
    obtain ⟨blk₀, hb₀, rfl⟩ := blocks_erase_some.1 hb
    simpa using hd b blk₀ ((erase_reachable _ _ _).1 hr) hb₀
  | step hs _ ih =>
    cases hs with
    | mk hr hb hsh hs => exact .step (.mk (blk := unmark _) ((erase_reachable _ _ _).2 hr) (by simp [hb]) hsh (erase_share hs)) ih

theorem erase_readOK {m m' : Mem} {a v} (h : ReadOK m a v m') : ReadOK m.eraseEnvMarks a v m'.eraseEnvMarks := by
  obtain ⟨b, blk, base, m₁, hs, he, hv, hc⟩ := h
  exact ⟨b, unmark blk, base, m₁.eraseEnvMarks, erase_sharedAt hs, erase_exposeFrags he, by simpa using hv,
    erase_exposeClosure hc⟩

/-- **The operations that complete in a memory complete with its marks
erased.** -/
theorem envOps_eraseEnvMarks {A : Nat → Prop} {m m' : Mem} {ops : List EnvOp} (h : m.EnvOps A ops m') :
    m.eraseEnvMarks.EnvOps A ops m'.eraseEnvMarks := by
  induction h with
  | nil => exact .nil
  | read hr _ ih => exact .read (erase_readOK hr) ih
  | write hs hw _ ih =>
    rw [erase_update] at ih
    exact .write (blk := unmark _) (erase_sharedAt hs) ⟨hw.1, rfl⟩ ih
  | @alloc m₀ _ a n _ blk hn ha hb hv hk _ ih =>
    rw [erase_update, erase_alloc] at ih
    have hb' : (m₀.eraseEnvMarks.alloc n 1 .unknown (.object true) .envHeap false).1.blocks m₀.eraseEnvMarks.next =
        some (unmark blk) := by rw [← erase_alloc]; simp [hb]
    have hv' := erase_validAddr hv
    rw [erase_alloc] at hv'
    have hk' := (erase_keepsBound _ _).2 hk
    rw [erase_update, erase_alloc] at hk'
    exact .alloc (blk := unmark blk) hn ha hb' hv' hk' ih
  | free hb ha ho hadr _ ih =>
    rw [erase_free] at ih
    exact .free (blk := unmark _) (by simp [hb]) ha ho hadr ih
  | output _ ih => exact .output ih
  | input _ ih => exact .input ih
  | loaderWrite hh hb hl ha ho hw _ ih =>
    rw [erase_update] at ih
    exact .loaderWrite (blk := unmark _) hh (by simp [hb]) hl ha ho hw ih
  | handoff hl hh _ ih => exact .handoff hl hh ih

/-- The form `Step.envPlaceUB`'s premise needs. -/
theorem envOps_eraseEnvMarks' {A : Nat → Prop} {m : Mem} {ops : List EnvOp} (h : ∃ m', m.EnvOps A ops m') :
    ∃ m', m.eraseEnvMarks.EnvOps A ops m' :=
  let ⟨_, h⟩ := h; ⟨_, envOps_eraseEnvMarks h⟩

/-- In a memory with no marked block, operations with no outcome have
none with the marks erased either (erasing changes no block there,
`eraseEnvMarks_eq`). -/
theorem not_envOps_erase {A : Nat → Prop} {m : Mem} {ops : List EnvOp}
    (hu : ∀ b blk, m.blocks b = some blk → blk.envNoWrite = false) (hn : ¬ ∃ m', m.EnvOps A ops m') :
    ¬ ∃ m', m.eraseEnvMarks.EnvOps A ops m' := by
  rw [eraseEnvMarks_eq hu]; exact hn

end VerifiedCC.C.Mem

/-- Close `∀ b blk, m.blocks b = some blk → blk.envNoWrite = false` for a
fixture memory `m` whose blocks are a chain of `if`s, unfolding the named
definitions. -/
syntax "unmarked " "[" ident,* "]" : tactic
macro_rules
  | `(tactic| unmarked [$ids,*]) =>
    `(tactic| (intro b blk hb; simp only [$[$ids:ident],*] at hb; repeat' split at hb
               all_goals first | (cases hb; rfl) | cases hb))
