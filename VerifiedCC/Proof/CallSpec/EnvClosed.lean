/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.C.CallSpec

/-!
# The baseline invariant `Mem.EnvClosed` is the semantics' own

`CImplements` (`VerifiedCCSpec/C/CallSpec.lean`) is `CImplementsFrom`
with the invariant `Mem.EnvClosed`: every block the environment can
reach is shared with it. This file proves that the semantics keeps it,
so that it costs a user nothing:

* `startupEstablishes_envClosed`: every startup memory whose static
  initialisers are defined satisfies it (`StartupEstablishes`).
* `good_star`: it holds at every reachable waiting state where a
  callback is admissible (`Admissible`: an empty stack, an external
  call pending, or an `asm` block that may access memory beyond its
  operands, `asmMemory = true`: a `"memory"` clobber, or a non-empty
  basic `asm`), from a state
  satisfying `Good`. A step that makes a new waiting memory where a
  callback is admissible makes it by an
  `ExposeClosure` (an external call, followed on every call by
  `recordExt`'s record of the call, `envClosed_recordExt`; a return to
  the environment; an `asm` block with `asmMemory`), or by the
  environment's operations at
  a waiting state, which keep it (`envClosed_envOps`, `envClosed_asmOps`);
  the idle steps keep the memory, and startup supplies the first one
  (`envClosed_of_init`). A block without `asmMemory` waits in a memory
  that need not satisfy it (`AsmShare.none` shares nothing), and no
  callback is admissible there.
* `admissible_of_contractOK`: a `CallerStack` stack at which
  `ContractOK` admits a `callIn` is `Admissible` (with an internal frame
  on top, `ContractOK` is `True` and the stack is not `Admissible`) (under a block without `asmMemory`,
  `asmRespOK` refuses one). `Admissible` is the stack's eligibility: the
  contract may still refuse a particular callback.
* `yields_admissible`: a step whose event is `Yields` and that reaches a
  waiting state reaches an `Admissible` one. With `good_star`, this
  discharges `KeepsInv`'s `yield` clause for every function:
  `keepsInv_envClosed`, and so `cImplements_of_total`, which leaves
  only `CallInTotal` to prove.
-/

namespace VerifiedCC.Proof.CallSpec

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.C VerifiedCC.Sem

/-! ### Memory -/

theorem reachable_nil {m : Mem} {roots : List Val} {b : BlockId} (h : Mem.Reachable m [] b) :
    Mem.Reachable m roots b := by
  obtain ⟨ha, h | h | h⟩ := h
  · exact ⟨ha, .inl h⟩
  · simp at h
  · exact ⟨ha, .inr (.inr h)⟩

theorem envClosed_of_exposeClosure {roots : List Val} {m m' : Mem} (h : Mem.ExposeClosure roots m m') :
    m'.EnvClosed := by
  induction h with
  | done hd => exact fun b blk hr hb => hd b blk (reachable_nil hr) hb
  | step _ _ ih => exact ih

theorem envClosed_recordExt {m : Mem} {sym : String} {h : Nat} {c : ExtCall} (hc : m.EnvClosed) :
    (m.recordExt sym h c).EnvClosed := hc

theorem envClosed_asmShare {mem : Bool} {roots : List Val} {m m' : Mem} (hm : mem = true)
    (h : AsmShare mem roots m m') : m'.EnvClosed := by
  subst hm; cases h with | memory h => exact envClosed_of_exposeClosure h

theorem wholePtr_eq {bs : List AByte} {p : Ptr} (h : Mem.wholePtr bs = some p) :
    bs = (List.range 8).map (fun i => (.frag p i : AByte)) := by
  unfold Mem.wholePtr at h
  split at h
  · split at h
    · cases h; assumption
    · cases h
  · cases h

theorem norm_congr {m m' : Mem} (hc : m'.choiceOf = m.choiceOf) (ha : ∀ b, m'.aliveB b = m.aliveB b)
    (hs : ∀ b, m'.blockSize b = m.blockSize b) : m'.norm = m.norm := by
  funext p; cases p <;> simp [Mem.norm, hc, ha, hs]

/-- A window of eight bytes holding a whole pointer after one byte was
written with an integer held it before: the written byte is in no such
window. -/
theorem getBytes_setInt {blk : Block} {off i : Nat} {v : BitVec 8} {p : Ptr}
    (h : Mem.wholePtr (Mem.getBytes (Mem.setBytes blk off [.int v]) i 8) = some p) :
    Mem.getBytes (Mem.setBytes blk off [.int v]) i 8 = Mem.getBytes blk i 8 := by
  have he := wholePtr_eq h
  unfold Mem.getBytes at he ⊢
  apply List.map_congr_left
  intro j hj
  have hj' : j < 8 := List.mem_range.1 hj
  have hb := congrArg (·[j]?) he
  simp only [List.getElem?_map, List.getElem?_range hj', Option.map_some] at hb
  have hb' := Option.some.inj hb
  simp only [Mem.setBytes] at hb' ⊢
  split at hb'
  · exfalso
    revert hb'
    generalize i + j - off = n
    cases n <;> simp
  · next hc => rw [ite_eq_right_iff.2 (fun h => absurd h hc)]

/-- Writing an integer byte keeps `EnvClosed`: the block's liveness,
size and sharing are unchanged, and a window of eight bytes holding a
whole pointer after the write held it before (`getBytes_setInt`). -/
theorem envClosed_setInt {m : Mem} {b : BlockId} {blk : Block} {off : Nat} {v : BitVec 8}
    (hb : m.blocks b = some blk) (h : m.EnvClosed) : (m.update b (Mem.setBytes blk off [.int v])).EnvClosed := by
  have hn : (m.update b (Mem.setBytes blk off [.int v])).norm = m.norm := norm_congr rfl
    (fun b' => by by_cases e : b' = b <;> simp [Mem.aliveB, Mem.update, e, hb, Mem.setBytes])
    (fun b' => by by_cases e : b' = b <;> simp [Mem.blockSize, Mem.update, e, hb, Mem.setBytes])
  intro b₀ blk₀ hr hb₀
  obtain ⟨⟨x, hx, hxa⟩, hr⟩ := hr
  have key : Mem.Reachable m [] b₀ := by
    refine ⟨?_, ?_⟩
    · by_cases e : b₀ = b
      · subst e; simp [Mem.update] at hx; subst hx; exact ⟨blk, hb, hxa⟩
      · simp [Mem.update, e] at hx; exact ⟨x, hx, hxa⟩
    · rcases hr with ⟨y, hy, hye⟩ | ⟨w, hw, _⟩ | ⟨b', blk', i, hb', ha', hs', hi, hwr⟩
      · left
        by_cases e : b₀ = b
        · subst e; simp [Mem.update] at hy; subst hy; exact ⟨blk, hb, hye⟩
        · simp [Mem.update, e] at hy; exact ⟨y, hy, hye⟩
      · simp at hw
      · right; right
        unfold Mem.WordReach at hwr; rw [hn] at hwr
        by_cases e : b' = b
        · subst e; simp [Mem.update] at hb'; subst hb'
          obtain ⟨p, hp, hpb⟩ := hwr
          exact ⟨b', blk, i, hb, ha', hs', hi, p, by rw [← getBytes_setInt hp]; exact hp, hpb⟩
        · simp [Mem.update, e] at hb'; exact ⟨b', blk', i, hb', ha', hs', hi, hwr⟩
  by_cases e : b₀ = b
  · subst e; simp [Mem.update] at hb₀; subst hb₀; exact h _ blk key hb
  · simp [Mem.update, e] at hb₀; exact h _ _ key hb₀

/-- The block IDs the normalized form of an unresolved ambiguous pointer
names (`Mem.PtrBlock`; with both candidates dead it names the lower
one, `Mem.norm`'s structural fallback, though it designates no live
object: `Mem.Reachable` asks for liveness separately). -/
theorem ptrBlock_amb {m : Mem} {b₁ b₂ b₀ : BlockId} {i : Nat} {s : PtrSub} (hci : m.choiceOf i = none) :
    Mem.PtrBlock (m.norm (.amb b₁ b₂ i s)) b₀ ↔
      (b₀ = b₂ ∧ m.aliveB b₂ = true) ∨ (b₀ = b₁ ∧ (m.aliveB b₁ = true ∨ m.aliveB b₂ = false)) := by
  simp only [Mem.norm, hci]
  cases h1 : m.aliveB b₁ <;> cases h2 : m.aliveB b₂ <;> simp [Mem.PtrBlock] <;> grind

/-- When the pointer choices (`choiceOf`) are the same and no block
but `x` changes its liveness (`x` may change in any way, its size and
placement included), the blocks other than `x` that a pointer
designates, live after, it designated before. -/
theorem ptrBlock_norm {m m' : Mem} {x b₀ : BlockId} {p : Ptr} (hc : m'.choiceOf = m.choiceOf)
    (ha : ∀ b, b ≠ x → m'.aliveB b = m.aliveB b) (hx : b₀ ≠ x) (hal : m'.aliveB b₀ = true)
    (h : Mem.PtrBlock (m'.norm p) b₀) : Mem.PtrBlock (m.norm p) b₀ := by
  cases p with
  | amb b₁ b₂ i =>
    cases hci : m.choiceOf i with
    | some c =>
      have hci' : m'.choiceOf i = some c := by rw [hc]; exact hci
      simp only [Mem.norm, hci, hci'] at h ⊢
      cases c <;> simpa [Mem.PtrBlock] using h
    | none =>
      have hci' : m'.choiceOf i = none := by rw [hc]; exact hci
      rw [ptrBlock_amb hci'] at h
      rw [ptrBlock_amb hci]
      rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact .inl ⟨rfl, by rw [← ha _ hx]; assumption⟩
      · exact .inr ⟨rfl, .inl (by rw [← ha _ hx]; exact hal)⟩
  | _ => simpa [Mem.norm] using h

/-- Reachability with no explicit roots (the environment's own) in `m'`
of a block other than `x`, when the pointer
choices (`choiceOf`) are the same, no block but `x` changed, and a live
block at `x` holds no whole pointer in any eight-byte window, is
reachability in `m`. -/
theorem reach_transfer {m m' : Mem} {x b₀ : BlockId} (hc : m'.choiceOf = m.choiceOf)
    (hB : ∀ b, b ≠ x → m'.blocks b = m.blocks b)
    (hX : ∀ blk i, m'.blocks x = some blk → blk.alive = true → Mem.wholePtr (Mem.getBytes blk i 8) = none)
    (hx : b₀ ≠ x) (h : Mem.Reachable m' [] b₀) : Mem.Reachable m [] b₀ := by
  have ha : ∀ b, b ≠ x → m'.aliveB b = m.aliveB b := fun b e => by simp [Mem.aliveB, hB b e]
  obtain ⟨⟨y, hy, hya⟩, hr⟩ := h
  have hal : m'.aliveB b₀ = true := by simp [Mem.aliveB, hy, hya]
  refine ⟨⟨y, by rw [← hB b₀ hx]; exact hy, hya⟩, ?_⟩
  rcases hr with ⟨z, hz, hze⟩ | ⟨w, hw, _⟩ | ⟨b', blk', i, hb', ha', hs', hi, p, hp, hpb⟩
  · exact .inl ⟨z, by rw [← hB b₀ hx]; exact hz, hze⟩
  · simp at hw
  · refine .inr (.inr ⟨b', blk', i, ?_, ha', hs', hi, p, hp, ptrBlock_norm hc ha hx hal hpb⟩)
    by_cases e : b' = x
    · subst e; rw [hX blk' i hb' ha'] at hp; cases hp
    · rw [← hB b' e]; exact hb'

theorem envClosed_alloc {m : Mem} {n a : Nat} {blk : Block}
    (hblk : (m.alloc n 1 .unknown (.object true) .envHeap false).1.blocks m.next = some blk) (h : m.EnvClosed) :
    ((m.alloc n 1 .unknown (.object true) .envHeap false).1.update m.next
      { blk with addr := some a, exposed := true, shared := true }).EnvClosed := by
  have hcont : blk.contents = fun _ => .undef := by
    simp [Mem.alloc, Mem.update] at hblk; rw [← hblk]
  intro b₀ blk₀ hr hb₀
  by_cases e : b₀ = m.next
  · subst e; simp [Mem.update] at hb₀; subst hb₀; rfl
  · have hB : ∀ b, b ≠ m.next → ((m.alloc n 1 .unknown (.object true) .envHeap false).1.update m.next
        { blk with addr := some a, exposed := true, shared := true }).blocks b = m.blocks b :=
      fun b e => by simp [Mem.alloc, Mem.update, e]
    rw [hB b₀ e] at hb₀
    refine h b₀ blk₀ (reach_transfer (m' := (m.alloc n 1 .unknown (.object true) .envHeap false).1.update m.next
        { blk with addr := some a, exposed := true, shared := true }) rfl hB (fun blk' i hb _ => ?_) e hr) hb₀
    simp [Mem.update] at hb; subst hb
    simp only [Mem.getBytes, hcont]
    rfl

theorem envClosed_free {m : Mem} {b : BlockId} {blk : Block} (h : m.EnvClosed) : (m.free b blk).EnvClosed := by
  intro b₀ blk₀ hr hb₀
  have hB : ∀ b', b' ≠ b → (m.free b blk).blocks b' = m.blocks b' :=
    fun b' e => by simp [Mem.free, Mem.update, e]
  by_cases e : b₀ = b
  · subst e; obtain ⟨⟨y, hy, hya⟩, _⟩ := hr; simp [Mem.free, Mem.update] at hy; subst hy; simp at hya
  · rw [hB b₀ e] at hb₀
    refine h b₀ blk₀ (reach_transfer (m' := m.free b blk) rfl hB (fun blk' i hb ha => ?_) e hr) hb₀
    simp [Mem.free, Mem.update] at hb; subst hb; simp at ha

/-- Sharing a block that holds no pointer keeps `EnvClosed`: the blocks
`m'` has but for `x` are `m`'s, and `x`, now shared, makes nothing
reachable. -/
theorem envClosed_shareFresh {m m' : Mem} {x : BlockId} {blk : Block} (h : m.EnvClosed)
    (hc : (m'.update x { blk with shared := true }).choiceOf = m.choiceOf)
    (hB : ∀ b, b ≠ x → m'.blocks b = m.blocks b) (hcont : blk.contents = fun _ => .undef) :
    (m'.update x { blk with shared := true }).EnvClosed := by
  intro b₀ blk₀ hr hb₀
  by_cases e : b₀ = x
  · subst e; simp [Mem.update] at hb₀; subst hb₀; rfl
  · have hB' : ∀ b, b ≠ x → (m'.update x { blk with shared := true }).blocks b = m.blocks b :=
      fun b e => by simp [Mem.update, e, hB b e]
    rw [hB' b₀ e] at hb₀
    refine h b₀ blk₀ (reach_transfer hc hB' (fun blk' i hb _ => ?_) e hr) hb₀
    simp [Mem.update] at hb; subst hb
    simp only [Mem.getBytes, hcont]
    rfl

/-- The memory `CallStep.externalMem` waits in, before its record, keeps
`EnvClosed`: the fresh result buffer, placed, holds no pointer. -/
theorem envClosed_extTmp {m₃ m₃' m₄ : Mem} {n al : Nat} {bt : BlockId} {a₀ : Nat} {blkT : Block}
    (h : m₃.EnvClosed) (hal : m₃.alloc n al .untyped (.object true) .unit false = (m₃', bt))
    (hr : m₃'.Reveal bt m₄ a₀) (hb : m₄.blocks bt = some blkT) :
    (m₄.update bt { blkT with shared := true }).EnvClosed := by
  have h1 : m₃' = (m₃.alloc n al .untyped (.object true) .unit false).1 := by rw [hal]
  have h2 : bt = (m₃.alloc n al .untyped (.object true) .unit false).2 := by rw [hal]
  subst h1 h2
  cases hr with
  | known hb' =>
    rw [hb] at hb'; cases hb'
    refine envClosed_shareFresh h rfl (fun b e => by simp [Mem.alloc, Mem.update] at e ⊢; simp [e]) ?_
    simp [Mem.alloc, Mem.update] at hb; rw [← hb]
  | fresh hb' =>
    simp [Mem.update] at hb; subst hb
    refine envClosed_shareFresh h rfl (fun b e => by simp [Mem.alloc, Mem.update] at e ⊢; simp [e]) ?_
    simp [Mem.alloc, Mem.update] at hb'; rw [← hb']

/-- Recording a dead block's address keeps `EnvClosed`: a dead block is
never reachable. -/
theorem envClosed_revealDead {m m' : Mem} {p : Ptr} (hr : Mem.RevealDead m p m') (h : m.EnvClosed) :
    m'.EnvClosed := by
  cases hr with
  | @fresh b off _ blk a hb hal hadd _ =>
    intro b₀ blk₀ hR hb₀
    have hB : ∀ b', b' ≠ b → (m.update b { blk with addr := some a }).blocks b' = m.blocks b' :=
      fun b' e => by simp [Mem.update, e]
    by_cases e : b₀ = b
    · subst e; obtain ⟨⟨y, hy, hya⟩, _⟩ := hR; simp [Mem.update] at hy; subst hy; simp [hal] at hya
    · rw [hB b₀ e] at hb₀
      refine h b₀ blk₀ (reach_transfer (m' := m.update b { blk with addr := some a }) rfl hB
        (fun blk' i hb ha => ?_) e hR) hb₀
      simp [Mem.update] at hb; subst hb; simp [hal] at ha
  | _ => exact h

/-- Giving a block an address keeps `EnvClosed`: reachability reads no
address. -/
theorem envClosed_update_addr {m : Mem} {b : BlockId} {blk : Block} {a : Nat} (hb : m.blocks b = some blk)
    (h : m.EnvClosed) : (m.update b { blk with addr := some a }).EnvClosed := by
  let m' := m.update b { blk with addr := some a }
  -- Each block of `m'` is `m`'s but for its address.
  have hB : ∀ b' x, m'.blocks b' = some x → ∃ y, m.blocks b' = some y ∧ x = { y with addr := x.addr } := by
    intro b' x hx
    by_cases e : b' = b
    · subst e; simp [m', Mem.update] at hx; subst hx; exact ⟨blk, hb, rfl⟩
    · simp only [m', Mem.update, if_neg e] at hx; exact ⟨x, hx, rfl⟩
  have hA : ∀ b', m'.aliveB b' = m.aliveB b' := by
    intro b'; by_cases e : b' = b
    · subst e; simp [m', Mem.update, Mem.aliveB, hb]
    · simp [m', Mem.update, Mem.aliveB, e]
  have hS : ∀ b', m'.blockSize b' = m.blockSize b' := by
    intro b'; by_cases e : b' = b
    · subst e; simp [m', Mem.update, Mem.blockSize, hb]
    · simp [m', Mem.update, Mem.blockSize, e]
  have hN : ∀ p, m'.norm p = m.norm p := by
    intro p; cases p with
    | amb b₁ b₂ i => simp only [Mem.norm, hA, hS]; rfl
    | _ => rfl
  intro b₀ blk₀ hR hb₀
  obtain ⟨y, hy, hye⟩ := hB b₀ blk₀ hb₀
  obtain ⟨⟨x, hx, hxa⟩, hr⟩ := hR
  rw [hb₀] at hx; cases hx
  have hsh : blk₀.shared = y.shared := by rw [hye]
  rw [hsh]
  refine h b₀ y ⟨⟨y, hy, by rw [← hxa, hye]⟩, ?_⟩ hy
  rcases hr with ⟨z, hz, hze⟩ | ⟨v, hv, _⟩ | ⟨b', blk', i, hb', ha', hs', hi, p, hp, hpb⟩
  · rw [hb₀] at hz; cases hz; exact .inl ⟨y, hy, by rw [← hze, hye]⟩
  · simp at hv
  · obtain ⟨y', hy', hye'⟩ := hB b' blk' hb'
    refine .inr (.inr ⟨b', y', i, hy', by rw [← ha', hye'], by rw [← hs', hye'], by rw [hye'] at hi; exact hi,
      p, ?_, by rwa [hN] at hpb⟩)
    rw [hye'] at hp; exact hp

theorem envClosed_revealShared {m m' : Mem} (hr : Mem.RevealShared m m') (h : m.EnvClosed) : m'.EnvClosed := by
  induction hr with
  | done => exact h
  | step _ hd _ ih => exact ih (envClosed_revealDead hd h)
  | live _ _ hv _ ih =>
    cases hv with
    | known => exact ih h
    | fresh hb _ _ _ => exact ih (envClosed_update_addr hb h)

/-- The environment's operations keep `EnvClosed`. -/
theorem envClosed_envOps {A : Nat → Prop} {m m' : Mem} {ops : List EnvOp} (h : Mem.EnvOps A m ops m') :
    m.EnvClosed → m'.EnvClosed := by
  induction h with
  | nil => exact id
  | read hr _ ih =>
    obtain ⟨_, _, _, _, _, _, _, hx⟩ := hr
    exact fun _ => ih (envClosed_of_exposeClosure hx)
  | write hs _ _ ih => exact fun hc => ih (envClosed_setInt hs.1 hc)
  | alloc _ _ hblk _ _ _ ih => exact fun hc => ih (envClosed_alloc hblk hc)
  | free _ _ _ _ _ ih => exact fun hc => ih (envClosed_free hc)
  | output _ ih => exact ih
  | input _ ih => exact ih
  | loaderWrite _ hb _ _ _ _ _ ih => exact fun hc => ih (envClosed_setInt hb hc)
  | handoff _ _ _ ih => exact ih

/-- The operations of an `asm` block that may access memory beyond its
operands (`mem = true`: `asmMemory` at the steps) keep `EnvClosed`. (A
block without it may still read through a memory operand, and expose a
private pointee without sharing it.) -/
theorem envClosed_asmOps {A : Nat → Prop} {mem : Bool} {rs : List AsmRegion} {m m' : Mem} {ops : List EnvOp}
    (hm : mem = true) (h : Mem.AsmOps A mem rs m ops m') : m.EnvClosed → m'.EnvClosed := by
  induction h with
  | nil => exact id
  | read _ _ _ hsh _ ih => exact fun _ => ih (envClosed_asmShare hm hsh)
  | @write m₀ _ _ _ _ b blk _ hacc _ ih =>
    have hb : m₀.blocks b = some blk := by
      rcases hacc with ⟨_, _, _, _, hb, _⟩ | ⟨_, hs, _⟩
      · exact hb
      · exact hs.1
    exact fun hc => ih (envClosed_setInt hb hc)
  | alloc _ he _ ih => exact fun hc => ih (envClosed_envOps he hc)
  | free _ he _ ih => exact fun hc => ih (envClosed_envOps he hc)
  | output _ ih => exact ih
  | input _ ih => exact ih

/-- **Startup establishes `EnvClosed`**: the blocks the environment can
reach at startup are the shared ones (`InitMem.sharedIff`, with
`ExportReach.word` for the pointers stored whole in them). -/
theorem startupEstablishes_envClosed (L : Linked) : StartupEstablishes L Mem.EnvClosed := by
  intro m hI _ b blk hr hb
  rw [hI.sharedIff b blk hb]
  obtain ⟨_, ⟨y, hy, hye⟩ | ⟨_, hv, _⟩ | ⟨b', blk', i, hb', _, hs', hi, hw⟩⟩ := hr
  · rw [hb] at hy; cases hy; rw [← hI.sharedIff b blk hb, ← hI.exposedShared b blk hb]; exact hye
  · simp at hv
  · exact .word ((hI.sharedIff b' blk' hb').1 hs') hb' hi hw

/-! ### States -/

/-- The waiting stacks at which a callback is admissible: an empty
stack (the environment is the top-level caller; a stack with only an
internal frame is not one), an external call
pending, or an `asm` block with `asmMemory` (a `"memory"` clobber, or a
non-empty basic `asm`; `asmRespOK`). -/
def Admissible : List Frame → Prop
  | [] => True
  | .pending .. :: _ => True
  | .asm info .. :: _ => asmMemory info = true
  | .internal .. :: _ => False

/-- A state that is no waiting state, also once its pending events are
emitted. -/
def NoWait : State → Prop
  | .wait .. => False
  | .emit _ s => NoWait s
  | _ => True

/-- The invariant of the states: a waiting state where a callback is
admissible has an `EnvClosed` memory, and the state after the pending
events of a multi-event step is no waiting state (`emitNil` enters it
silently). -/
def Good : State → Prop
  | .wait stk m => Admissible stk → m.EnvClosed
  | .emit _ s => NoWait s
  | _ => True

/-- A `CallerStack` stack (no internal frame on top; with one,
`ContractOK` is `True` and the stack is not `Admissible`) at which
`ContractOK` (as the `callIn` steps check it) admits a `callIn` is
`Admissible`: under an `asm` block without `asmMemory`,
`asmRespOK` refuses one. The converse is not claimed: the contract may
refuse a particular callback at an `Admissible` stack. -/
theorem admissible_of_contractOK {L : Linked} {E : EnvSpec} {log : List Event} {V : Mem} {stk : List Frame}
    {f : Nat} {args : List AbiVal} {ops : List EnvOp} {lo top : Nat} (hs : CallerStack stk)
    (h : ContractOK L E log V stk (.callIn f args ops lo top)) :
    Admissible stk := by
  match stk, hs, h with
  | [], _, _ => trivial
  | .pending .. :: _, _, _ => trivial
  | .asm .. :: _, _, h => simp only [ContractOK, asmRespOK] at h; exact h.2.1
  | .internal .. :: _, hs, _ => exact hs.elim

theorem good_of_noWait : ∀ {s : State}, NoWait s → Good s
  | .wait .., h => h.elim
  | .emit _ _, h => h
  | .stmt .., _ | .expr .., _ | .ret .., _ | .wrong, _ | .envWrong, _ | .halted, _ | .trapped, _
  | .refused, _ => trivial

theorem noWait_of_good : ∀ {s : State}, Good s → (∀ stk m, s ≠ .wait stk m) → NoWait s
  | .wait stk m, _, h => (h stk m rfl).elim
  | .emit _ _, h, _ => h
  | .stmt .., _, _ | .expr .., _, _ | .ret .., _, _ | .wrong, _, _ | .envWrong, _, _ | .halted, _, _
  | .trapped, _, _ | .refused, _, _ => trivial

variable {L : Linked} {E : EnvSpec}

theorem good_callStep {log : List Event} {e : RExpr} {c : ExprCont} {k : Cont} {a : Act} {stk : List Frame}
    {m : Mem} {l : Option Event} {s : State} (h : CallStep L E log e c k a stk m l s) : Good s := by
  cases h <;> simp only [Good]
  all_goals first
    | exact fun _ => (envClosed_recordExt (envClosed_of_exposeClosure (by assumption))).pushView
    | exact fun _ => (envClosed_recordExt (envClosed_revealShared (by assumption) (envClosed_of_exposeClosure (by assumption)))).pushView
    | exact fun _ => (envClosed_recordExt (envClosed_extTmp (envClosed_revealShared (by assumption)
        (envClosed_of_exposeClosure (by assumption))) (by assumption) (by assumption) (by assumption))).pushView

/-- **Every step keeps `Good`.** -/
theorem good_step {log : List Event} {s s' : State} {l : Option Event} (h : Step L E log s l s') (hg : Good s) :
    Good s' := by
  cases h <;> simp only [Good, NoWait] at hg ⊢
  case call => exact good_callStep (by assumption)
  case retOut => exact fun _ => (envClosed_revealShared (by assumption) (envClosed_of_exposeClosure (by assumption))).recordRet
  case retOutMem => exact fun _ => (envClosed_revealShared (by assumption) (envClosed_of_exposeClosure (by assumption))).recordRet
  case retOutMemMissing => exact fun _ => (envClosed_revealShared (by assumption) (envClosed_of_exposeClosure (by assumption))).recordRet
  case envIdle => exact hg
  case envStep => exact fun _ => envClosed_envOps (by assumption) (hg trivial)
  case asmEnter => exact fun hm => (envClosed_asmShare hm (by assumption)).pushView
  case asmS0 => exact fun hm => (envClosed_asmShare hm (by assumption)).pushView
  case asmStep => exact fun hm => envClosed_asmOps hm (by assumption) (hg hm)
  case asmIdle => exact hg
  case emitCons => exact hg
  case emitNil => exact good_of_noWait hg
  all_goals (by_cases hb : ‹Bool› = true <;> simp [hb])

/-- **`EnvClosed` at every reachable waiting state where a callback is
admissible**, from a state satisfying `Good` (a running state at once,
an `.emit` state if what follows its events is no waiting state, a
waiting one if its memory is `EnvClosed` when its stack is
`Admissible`). -/
theorem good_star {c c' : State × List Event} {t : List Event} (h : Star (openLTS L E) c t c') (hg : Good c.1) :
    Good c'.1 := by
  induction h with
  | refl => exact hg
  | step hs _ ih => exact ih (good_step hs.1 hg)

/-- From an initial state, every reachable waiting state where a
callback is admissible has an `EnvClosed` memory. -/
theorem envClosed_of_init {c c' : State × List Event} {t : List Event} {stk : List Frame} {m : Mem}
    (hi : (openInit L) c) (h : Star (openLTS L E) c t c') (hc : c'.1 = .wait stk m) (ha : Admissible stk) :
    m.EnvClosed := by
  have hg : Good c.1 := by
    obtain ⟨_, _, m₀, hI, ⟨hok, he⟩ | ⟨_, he⟩⟩ := hi
    · rw [he]; exact fun _ => startupEstablishes_envClosed L m₀ hI hok
    · rw [he]; trivial
  have := good_star h hg
  rw [hc] at this
  exact this ha

/-- **The correspondence with `Yields`**: a step whose event `Yields`
and that reaches a waiting state reaches an `Admissible` one. -/
theorem yields_admissible {log : List Event} {s : State} {ev : Event} {stk : List Frame} {m : Mem}
    (h : Step L E log s (some ev) (.wait stk m)) (hy : Yields ev) : Admissible stk := by
  cases h <;> simp only [Yields] at hy
  case call h' => cases h' <;> trivial
  all_goals first | trivial | exact hy

/-- A return to the environment reaches an `EnvClosed` memory. -/
theorem retOut_envClosed {log : List Event} {s : State} {r : Option AbiVal} {sn : Snapshot} {stk : List Frame}
    {m : Mem} (h : Step L E log s (some (.retOut r sn)) (.wait stk m)) : m.EnvClosed := by
  cases h
  case call h' => cases h'
  case retOut => exact (envClosed_revealShared (by assumption) (envClosed_of_exposeClosure (by assumption))).recordRet
  case retOutMem => exact (envClosed_revealShared (by assumption) (envClosed_of_exposeClosure (by assumption))).recordRet
  case retOutMemMissing => exact (envClosed_revealShared (by assumption) (envClosed_of_exposeClosure (by assumption))).recordRet

/-! ### Executions -/

theorem step_wait_silent {log : List Event} {stk : List Frame} {m : Mem} {s' : State}
    (h : Step L E log (.wait stk m) none s') : s' = .wait stk m ∨ s' = .trapped := by
  cases h <;> simp

theorem no_step_trapped {log : List Event} {l : Option Event} {s' : State} (h : Step L E log .trapped l s') : False := by
  cases h

theorem noWait_step_silent {log : List Event} {s s' : State} (h : Step L E log s none s') (hn : NoWait s) :
    NoWait s' := by
  cases h <;> simp only [NoWait] at hn ⊢
  case call h' => cases h' <;> trivial
  all_goals first | trivial | exact hn | (by_cases hb : ‹Bool› = true <;> simp [hb, NoWait])

/-- Silent steps from a waiting state stay at it, or trap. -/
theorem star_wait_silent {c c' : State × List Event} {t : List Event} (h : Star (openLTS L E) c t c') :
    t = [] → ∀ stk m, (c.1 = .wait stk m ∨ c.1 = .trapped) → c'.1 = .wait stk m ∨ c'.1 = .trapped := by
  induction h with
  | refl => exact fun _ _ _ h => h
  | @step c₀ c₁ _ l tr hs _ ih =>
    intro ht stk m hc
    cases l with
    | some _ => simp at ht
    | none =>
      refine ih (by simpa using ht) stk m ?_
      rcases hc with hc | hc
      · have h1 := hs.1; rw [hc] at h1; exact step_wait_silent h1
      · have h1 := hs.1; rw [hc] at h1; exact (no_step_trapped h1).elim

theorem star_noWait_silent {c c' : State × List Event} {t : List Event} (h : Star (openLTS L E) c t c') :
    t = [] → NoWait c.1 → NoWait c'.1 := by
  induction h with
  | refl => exact fun _ h => h
  | @step c₀ c₁ _ l tr hs _ ih =>
    intro ht hn
    cases l with
    | some _ => simp at ht
    | none => exact ih (by simpa using ht) (noWait_step_silent hs.1 hn)

theorem star_trapped {c c' : State × List Event} {t : List Event} (h : Star (openLTS L E) c t c')
    (hc : c.1 = .trapped) : t = [] := by
  cases h with
  | refl => rfl
  | step hs _ => have h1 := hs.1; rw [hc] at h1; exact (no_step_trapped h1).elim

/-- An execution whose trace ends in `ev`: up to the step of `ev`, that
step, and silent steps after it. -/
theorem star_split_last {c c' : State × List Event} {t : List Event} {ev : Event}
    (h : Star (openLTS L E) c (t ++ [ev]) c') :
    ∃ c₁ c₂, Star (openLTS L E) c t c₁ ∧ (openLTS L E).step c₁ (some ev) c₂ ∧ Star (openLTS L E) c₂ [] c' := by
  generalize ht : t ++ [ev] = tr at h
  induction h generalizing t with
  | refl => simp at ht
  | @step c₀ c₁ _ l tr hs hr ih =>
    cases l with
    | none => obtain ⟨d₁, d₂, h₁, h₂, h₃⟩ := ih ht; exact ⟨d₁, d₂, .step hs h₁, h₂, h₃⟩
    | some e =>
      cases t with
      | nil => simp at ht; obtain ⟨rfl, rfl⟩ := ht; exact ⟨c₀, c₁, .refl _, hs, hr⟩
      | cons e' t' =>
        simp only [List.cons_append, Option.toList, List.cons.injEq] at ht
        obtain ⟨rfl, ht⟩ := ht
        obtain ⟨d₁, d₂, h₁, h₂, h₃⟩ := ih ht
        exact ⟨d₁, d₂, by simpa using Star.step hs h₁, h₂, h₃⟩

/-- An execution from a waiting state whose trace starts with `ev`:
silent steps stay at the state, so it is a state transition of `ev`
from it (a `Step` under the log `log`), then a continuation witness
from some `c₁` (whose log the result does not relate to `log`). -/
theorem star_wait_first {stk : List Frame} {m : Mem} {log : List Event} {c : State × List Event} {ev : Event}
    {t : List Event} (h : Star (openLTS L E) (.wait stk m, log) (ev :: t) c) :
    ∃ c₁, Step L E log (.wait stk m) (some ev) c₁.1 ∧ Star (openLTS L E) c₁ t c := by
  generalize hc₀ : ((.wait stk m, log) : State × List Event) = c₀ at h
  generalize ht : ev :: t = tr at h
  induction h with
  | refl => cases ht
  | @step d₀ d₁ _ l tr' hs hr ih =>
    subst hc₀
    cases l with
    | some e =>
      simp only [Option.toList, List.singleton_append, List.cons.injEq] at ht
      obtain ⟨rfl, rfl⟩ := ht
      exact ⟨d₁, hs.1, hr⟩
    | none =>
      simp only [Option.toList, List.nil_append] at ht
      rcases step_wait_silent hs.1 with he | he
      · obtain ⟨s₁, l₁⟩ := d₁
        have h2 : l₁ = log := by simpa using hs.2
        simp only at he
        subst he h2
        exact ih rfl ht
      · subst ht
        simpa using star_trapped hr he

theorem good_callIn {log : List Event} {stk : List Frame} {m : Mem} {fa : Nat} {args : List AbiVal}
    {ops : List EnvOp} {lo top : Nat} {s' : State} (h : Step L E log (.wait stk m) (some (.callIn fa args ops lo top)) s') :
    Good s' := by
  cases h <;> simp [Good]

/-- For a trace `callIn :: t ++ [ev]` ending at a waiting state: the
step of `ev` starts from a `Good` state and reaches that waiting state
directly; the silent steps after it, if any, are idle steps at that
wait. -/
theorem after_event {stk : List Frame} {m : Mem} {log : List Event} {fa : Nat} {args : List AbiVal}
    {ops : List EnvOp} {lo top : Nat} {t : List Event} {ev : Event} {c : State × List Event} {stk' : List Frame}
    {m' : Mem} (h : Star (openLTS L E) (.wait stk m, log) (.callIn fa args ops lo top :: t ++ [ev]) c) (hc : c.1 = .wait stk' m') :
    ∃ s₁ : State × List Event, Good s₁.1 ∧ Step L E s₁.2 s₁.1 (some ev) (.wait stk' m') := by
  obtain ⟨c₁, h₁, h₂⟩ := star_wait_first (by simpa using h)
  obtain ⟨d₁, d₂, h₃, h₄, h₅⟩ := star_split_last h₂
  have hg₁ : Good d₁.1 := good_star h₃ (good_callIn h₁)
  have hg₂ : Good d₂.1 := good_step h₄.1 hg₁
  refine ⟨d₁, hg₁, ?_⟩
  by_cases hw : ∃ stk₂ m₂, d₂.1 = .wait stk₂ m₂
  · obtain ⟨stk₂, m₂, hw⟩ := hw
    rcases star_wait_silent h₅ rfl stk₂ m₂ (.inl hw) with he | he
    · rw [hc] at he; rw [he, ← hw]; exact h₄.1
    · rw [hc] at he; cases he
  · have := star_noWait_silent h₅ rfl (noWait_of_good hg₂ fun stk₂ m₂ e => hw ⟨stk₂, m₂, e⟩)
    rw [hc] at this; exact this.elim

/-- **Every call re-establishes `EnvClosed`** where `KeepsInv` observes
it (its yields and its own return), whatever the function. A running
function may break it in between: a pointer-to-integer conversion of a
private block's address (`Conv.ptrToInt`, `(uintptr_t)&x`; not a
conversion to `_Bool`, which compares and exposes nothing) exposes the
block, and a later boundary's closure shares
it if it is still live (a return frees the blocks of the activation's scopes,
`k.scopes`, before its closure, not a block-scope `static`, and the closure skips a block once its lifetime has
ended). -/
theorem keepsInv_envClosed (stk : List Frame) (m : Mem) (log : List Event) (fa : Nat) (args : List AbiVal)
    (ops : List EnvOp) (lo top : Nat) : KeepsInv L E Mem.EnvClosed stk m log fa args ops lo top :=
  ⟨fun t ev c stk' m' h _ hy hc => by
    obtain ⟨s₁, hg, hs⟩ := after_event h hc
    exact good_step hs hg (yields_admissible hs hy),
   fun t r sn c stk' m' h _ hc => by
    obtain ⟨_, _, hs⟩ := after_event h hc
    exact retOut_envClosed hs⟩

/-- A proof of `CImplements` owes only `CallInTotal`, under the same
entry premises: this supplies `KeepsInv`, since the baseline invariant
is the semantics' own (`keepsInv_envClosed`). -/
theorem cImplements_of_total {sym : Sym} {spec : CallSpec}
    (h : ∀ stk m log fa args ops lo top, CallerStack stk → MInv m → (∀ m₁, m.EnvOps (E.area log) ops m₁ → m₁.EnvClosed) →
      SymAddr L E m ops sym fa →
      (∃ m₁, m.EnvOps (E.area log) ops m₁ ∧ ContractOK L E log m₁ stk (.callIn fa args ops lo top)) →
      spec.pre ⟨Event.eraseLog (m.histView log), args, ops, m.sharedView, m.lastView⟩ →
      CallAdmits L E m fa args ops → CallInTotal L E spec stk m log fa args ops lo top) :
    CImplements L E sym spec :=
  fun stk m log fa args ops lo top hs hw hi ha hc hp hd =>
    ⟨h stk m log fa args ops lo top hs hw hi ha hc hp hd, keepsInv_envClosed stk m log fa args ops lo top⟩

end VerifiedCC.Proof.CallSpec
