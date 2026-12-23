/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCLogic
import VerifiedCC.Proof.CallSpec.EnvClosed
import VerifiedCC.Proof.CStep.Snap
import VerifiedCC.Proof.CStep.Alloc
import VerifiedCC.Proof.CStep.RetMem
import VerifiedCC.C.RevealSharedFacts

/-!
# The call-in bridge (#729)

`C.CImplements` for a function the environment calls in, from a
`VerifiedCCLogic` `Exec` proof of its body.

* `cImplements_of_exec`: for a symbol with one definition `(u, d, body)`,
  in the ABI relation's domain (`DefCovered`), no volatile parameter, not `_Noreturn`, and an integer result of `n`
  bytes (`RetFacts`), `BodyOK` proves `CImplements L E sym spec`, for
  any environment `E`. `BodyOK` takes every admitted entry
  (`CallAdmits`) that enters the body, with any number of parameters of
  any type: a caller stack, a well-formed waiting memory (`MInv`),
  every outcome of the environment's operations `Mem.EnvClosed` and with
  the body its only target (`TargetIn`), and an outcome that is `MInv`
  and at which the contract permits the call
  (`ContractOK`) and the body is the call's target (`CallInTarget`),
  `spec.pre`, the decoding `OfAbiList` and the binding `BindParams`. It
  asks for an `Exec` of the body from the bound frame to `RetOK`: a
  return of `.int x` to the environment, in an activation of the same
  function, whose freed memory is `MInv` and has a sharing closure
  (`ExposeClosure`), every result of which meets `PostOf spec` at
  `abiInt n x` (`retOK_of_envClosed`: for a closed freed memory, the
  freed memory itself).
* `cImplements_of_exec_ret`: the same from `BodyRetOK`, for a body that
  returns in the memory just after binding, from a continuation whose
  scopes are the parameters' blocks. The bridge discharges the memory
  obligations itself (`bindParams_freeAll`). A `c_exec` run ending in
  `exec_ret`, for a body with no locals and no stores, gives this form.

The bridge proves the six `CallInTotal` fields; `KeepsInv` for the
baseline invariant is `Proof.CallSpec.cImplements_of_total`'s. It covers
the entry's fallbacks (`callInUB`, `callInVol`, `envPlaceUB`, `envBad`,
`asmBad`), the return step (`retOut`, `ToAbiRet`, `ExposeClosure`,
`SnapOK`) and its undefined alternatives, silent divergence and stuck
states. `PostOf` is `post` as `CallInTotal.ret` gives it: for every
snapshot the return can take (`Mem.SnapOK`), with the invocation's
trace, the `retOut` alone, projected (`invView`). For a specification
that does not read the snapshot, `PostOf.of_forall` reduces it to
`post` of `[.retOut r sn]` for every `sn` (`invView_ret`).

Not covered: results that are not integers; bodies that make calls or
let the environment call back (`Exec` is silent); volatile parameters;
symbols with several definitions. `CImplementsFrom` with an invariant
`EnvClosed ∧ Pre` is covered by `cImplementsFrom_of_exec`, from a
`BodyOKWith Pre Post` proof and `Post m → Pre m.recordRet`: the
body's final memories satisfy `Post`, and the memory its return
records then satisfies `Pre`.

It is here, not in `VerifiedCCLogic`, because it uses the semantics'
memory facts (`MInv` preservation, `snapOK_snapOf`,
`cImplements_of_total`), which are in `VerifiedCC/Proof`, and
`VerifiedCCLogic` imports only the specification
(`scripts/logic-imports.sh`).
-/

namespace VerifiedCC.Logic.CallIn

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.C VerifiedCC.Sem

/-! ### The ABI value of an integer result -/

/-- The ABI value of the integer `x` returned at the width of `n` bytes. -/
abbrev abiInt (n : Nat) (x : Int) : AbiVal := .mk (8 * n) (BitVec.ofInt (8 * n) x)

/-- **The return the bridge asks a body to reach**: a `return` of the
integer `x` to the stack `stk` (no internal frame on top: to the
environment), in an activation of the function of `a₀` (its locals may
differ: entering a block binds its objects, `AllocLocals`), in a memory
that, once the activation's scopes are freed, is well formed (`MInv`,
for the return's snapshot) and has a sharing closure (`ExposeClosure`,
which `Step.retOut` takes; without one the return is
`Step.retOutShareUB`), and such that `P` holds of the result and every
memory a successful return can leave: a sharing closure, then the
resolution of the shared bytes' dead fragments (`Mem.RevealShared`).
Where no resolution exists the return is the placement refusal
(`Step.retOutRefused`), a fault, which `CallInTotal` admits, so `P` is
not asked of it. `retOK_of_envClosed` gives it of a closed freed
memory, whose only closure shares nothing. -/
def RetOK (a₀ : Act) (stk : List Frame) (n : Nat) (P : AbiVal → Mem → Prop) (st : State) : Prop :=
  ∃ (x : Int) (k : Cont) (a : Act) (m : Mem), st = .ret (.int x) k a stk m ∧ (a.fn = a₀.fn ∧ a.resDest = a₀.resDest) ∧
    MInv (m.freeAll k.scopes) ∧
    (∃ m₃, (m.freeAll k.scopes).ExposeClosure [.int x] m₃) ∧
    ∀ m₃ m₄, (m.freeAll k.scopes).ExposeClosure [.int x] m₃ → m₃.RevealShared m₄ → P (abiInt n x) m₄

theorem not_retOK_wrong {a stk n P} : ¬ RetOK a stk n P .wrong := fun ⟨_, _, _, _, h, _⟩ => by cases h
theorem not_retOK_halted {a stk n P} : ¬ RetOK a stk n P .halted := fun ⟨_, _, _, _, h, _⟩ => by cases h
theorem not_retOK_trapped {a stk n P} : ¬ RetOK a stk n P .trapped := fun ⟨_, _, _, _, h, _⟩ => by cases h

variable {L : Linked} {E : EnvSpec}

/-! ### Memory facts -/

theorem ptrBlock_norm_congr {m m' : Mem} (hc : ∀ i, m'.choiceOf i = m.choiceOf i) (ha : ∀ b, m'.aliveB b = m.aliveB b)
    {p : Ptr} {b : BlockId} : Mem.PtrBlock (m'.norm p) b ↔ Mem.PtrBlock (m.norm p) b := by
  cases p with
  | amb b₁ b₂ i =>
    simp only [Mem.norm, hc, ha]
    split <;> (try split) <;> (try split) <;> simp [Mem.PtrBlock]
  | _ => simp [Mem.norm]

/-- `EnvClosed` transfers to a memory with the same pointer choices and
liveness, whose live blocks are the old ones. -/
theorem envClosed_agree {m m' : Mem} (hc : ∀ i, m'.choiceOf i = m.choiceOf i) (ha : ∀ b, m'.aliveB b = m.aliveB b)
    (hb : ∀ b blk, m'.blocks b = some blk → blk.alive = true → m.blocks b = some blk) (h : m.EnvClosed) :
    m'.EnvClosed := by
  intro b₀ blk₀ hr hb₀
  obtain ⟨⟨y, hy, hya⟩, hr⟩ := hr
  rw [hb₀] at hy; cases hy
  have hb₀' := hb _ _ hb₀ hya
  refine h b₀ blk₀ ⟨⟨blk₀, hb₀', hya⟩, ?_⟩ hb₀'
  rcases hr with ⟨z, hz, hze⟩ | ⟨w, hw, _⟩ | ⟨b', blk', i, hb', ha', hs', hi, p, hp, hpb⟩
  · rw [hb₀] at hz; cases hz; exact .inl ⟨_, hb₀', hze⟩
  · simp at hw
  · exact .inr (.inr ⟨b', blk', i, hb _ _ hb' ha', ha', hs', hi, p, hp, (ptrBlock_norm_congr hc ha).1 hpb⟩)

theorem envClosed_of_eq {m m' : Mem} (hb : m'.blocks = m.blocks) (hc : m'.ambChoice = m.ambChoice)
    (hr : m'.ambRep = m.ambRep) (h : m.EnvClosed) : m'.EnvClosed :=
  envClosed_agree (fun i => by simp [Mem.choiceOf, hc, hr]) (fun b => by simp [Mem.aliveB, hb])
    (fun b blk h' _ => by rw [← hb]; exact h') h

/-- Decoding arguments changes no block and no pointer choice (a pointer
argument bumps only the ambiguity counter). -/
theorem ofAbi_fields {T cs es m t a m' v} (h : OfAbi T cs es m t a m' v) :
    m'.blocks = m.blocks ∧ m'.ambChoice = m.ambChoice ∧ m'.ambRep = m.ambRep := by
  induction h with
  | enum _ _ _ ih => exact ih
  | _ => exact ⟨rfl, rfl, rfl⟩

theorem ofAbiList_fields {T cs es m ts as m' vs} (h : OfAbiList T cs es m ts as m' vs) :
    m'.blocks = m.blocks ∧ m'.ambChoice = m.ambChoice ∧ m'.ambRep = m.ambRep := by
  induction h with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons h₁ _ ih =>
    obtain ⟨a1, a2, a3⟩ := ofAbi_fields h₁
    exact ⟨ih.1.trans a1, ih.2.1.trans a2, ih.2.2.trans a3⟩

theorem freeAll_fields (m : Mem) (bs : List BlockId) :
    (m.freeAll bs).ambChoice = m.ambChoice ∧ (m.freeAll bs).ambRep = m.ambRep := by
  induction bs generalizing m with
  | nil => exact ⟨rfl, rfl⟩
  | cons b bs ih =>
    simp only [Mem.freeAll]
    split
    · exact ih _
    · exact ih _

theorem freeAll_blocks_not_mem (m : Mem) (bs : List BlockId) {b : BlockId} (hb : b ∉ bs) :
    (m.freeAll bs).blocks b = m.blocks b := by
  induction bs generalizing m with
  | nil => rfl
  | cons c bs ih =>
    have hc : b ≠ c := fun h => hb (h ▸ List.mem_cons_self ..)
    have hb' : b ∉ bs := fun h => hb (List.mem_cons_of_mem _ h)
    simp only [Mem.freeAll]
    split
    · rw [ih _ hb']; simp [Mem.free, Mem.update, hc]
    · exact ih _ hb'

theorem freeAll_aliveB_mem (m : Mem) (bs : List BlockId) {b : BlockId} (hb : b ∈ bs) :
    (m.freeAll bs).aliveB b = false := by
  induction bs generalizing m with
  | nil => cases hb
  | cons c bs ih =>
    simp only [Mem.freeAll]
    by_cases hin : b ∈ bs
    · split <;> exact ih _ hin
    · have hbc : b = c := by simpa [hin] using hb
      subst hbc
      split
      · simp [Mem.aliveB, freeAll_blocks_not_mem _ _ hin, Mem.free, Mem.update]
      · rename_i hn; simp [Mem.aliveB, freeAll_blocks_not_mem _ _ hin, hn]

/-- What binding the parameters does to memory: new, distinct, live
blocks `bs` above `m.next`, the other blocks and the pointer choices
unchanged, and the invariant kept. -/
structure BindFacts (m : Mem) (bs : List BlockId) (m' : Mem) : Prop where
  minv : MInv m'
  choice : m'.ambChoice = m.ambChoice
  rep : m'.ambRep = m.ambRep
  other : ∀ b, b ∉ bs → m'.blocks b = m.blocks b
  fresh : ∀ b ∈ bs, m.next ≤ b
  nodup : bs.Nodup
  live : ∀ b ∈ bs, m'.isAlive b
  next : m.next ≤ m'.next

theorem BindFacts.cons {m m₁ m' : Mem} {bs : List BlockId} (_hw₁ : MInv m₁)
    (hc : m₁.ambChoice = m.ambChoice) (hr : m₁.ambRep = m.ambRep) (ho : ∀ b, b ≠ m.next → m₁.blocks b = m.blocks b)
    (hn : ∃ blk, m₁.blocks m.next = some blk ∧ blk.alive = true) (hnx : m₁.next = m.next + 1)
    (ih : BindFacts m₁ bs m') : BindFacts m (m.next :: bs) m' where
  minv := ih.minv
  choice := ih.choice.trans hc
  rep := ih.rep.trans hr
  other b hb := by
    rw [ih.other b (fun h => hb (List.mem_cons_of_mem _ h))]
    exact ho b (fun h => hb (h ▸ List.mem_cons_self ..))
  fresh b hb := by
    rcases List.mem_cons.1 hb with rfl | hb
    · exact Nat.le_refl _
    · have := ih.fresh b hb; rw [hnx] at this; exact Nat.le_of_succ_le this
  nodup := List.nodup_cons.2 ⟨fun h => by
    have := ih.fresh _ h; rw [hnx] at this; exact Nat.not_succ_le_self _ this, ih.nodup⟩
  live b hb := by
    rcases List.mem_cons.1 hb with rfl | hb
    · have hnb : m.next ∉ bs := fun h => by
        have := ih.fresh _ h; rw [hnx] at this; exact Nat.not_succ_le_self _ this
      obtain ⟨blk, hn, ha⟩ := hn
      exact ⟨blk, by rw [ih.other _ hnb]; exact hn, ha⟩
    · exact ih.live b hb
  next := by have := ih.next; rw [hnx] at this; exact Nat.le_of_succ_le this

theorem bindParams_facts {a m ps vs a' m' bs} (h : BindParams L a m ps vs a' m' bs) (hw : MInv m) :
    BindFacts m bs m' := by
  induction h with
  | nil => exact ⟨hw, rfl, rfl, fun _ _ => rfl, fun _ h => (by cases h), List.nodup_nil, fun _ h => (by cases h),
      Nat.le_refl _⟩
  | cons _ _ hc hs _ ih =>
    have hw₁ := (VerifiedCC.Proof.CStep.initialise_pres hs ((VerifiedCC.Proof.CStep.alloc_pres hc) hw).1).1
    cases hs with
    | mk _ hb _ =>
      simp only [VerifiedCC.Logic.alloc_id] at *
      have hb' := hb
      rw [VerifiedCC.Proof.CStep.alloc_new] at hb'; cases hb'
      exact BindFacts.cons hw₁ rfl rfl (fun b hb => by simp [Mem.update, Mem.alloc, Mem.commit, hb])
        ⟨_, ite_eq_left rfl, by simp [Mem.setBytes, VerifiedCC.Proof.CStep.newBlock]⟩ rfl (ih hw₁)
  | consFlt _ _ hc _ _ _ _ _ _ hs _ ih =>
    have hw₁ := (VerifiedCC.Proof.CStep.initialise_pres hs ((VerifiedCC.Proof.CStep.alloc_pres hc) hw).1).1
    cases hs with
    | mk _ hb _ =>
      simp only [VerifiedCC.Logic.alloc_id] at *
      have hb' := hb
      rw [VerifiedCC.Proof.CStep.alloc_new] at hb'; cases hb'
      exact BindFacts.cons hw₁ rfl rfl (fun b hb => by simp [Mem.update, Mem.alloc, Mem.commit, hb])
        ⟨_, ite_eq_left rfl, by simp [Mem.setBytes, VerifiedCC.Proof.CStep.newBlock]⟩ rfl (ih hw₁)
  | consAgg _ _ _ _ hc _ hs _ ih =>
    have hw₁ := (VerifiedCC.Proof.CStep.initAgg_pres hs ((VerifiedCC.Proof.CStep.alloc_pres hc) hw).1).1
    cases hs with
    | mk _ hb _ =>
      simp only [VerifiedCC.Logic.alloc_id] at *
      have hb' := hb
      rw [VerifiedCC.Proof.CStep.alloc_new] at hb'; cases hb'
      exact BindFacts.cons hw₁ rfl rfl (fun b hb => by simp [Mem.update, Mem.alloc, Mem.commit, hb])
        ⟨_, ite_eq_left rfl, by simp [Mem.setBytes, VerifiedCC.Proof.CStep.newBlock]⟩ rfl (ih hw₁)

/-- **Returning without touching memory**: a body that returns in the
memory its parameters were bound in leaves, once their blocks are
freed, a well-formed, closed memory, from a well-formed, closed one
before the binding. -/
theorem bindParams_freeAll {a m ps vs a' m' bs} (h : BindParams L a m ps vs a' m' bs) (hw : MInv m)
    (hc : m.EnvClosed) : MInv (m'.freeAll bs) ∧ (m'.freeAll bs).EnvClosed := by
  have hf := bindParams_facts h hw
  refine ⟨(VerifiedCC.Proof.CStep.freeAll_pres bs hf.minv ⟨hf.nodup, hf.live⟩).1, envClosed_agree ?_ ?_ ?_ hc⟩
  · intro i; simp [Mem.choiceOf, (freeAll_fields m' bs).1, (freeAll_fields m' bs).2, hf.choice, hf.rep]
  · intro b
    by_cases hb : b ∈ bs
    · rw [freeAll_aliveB_mem _ _ hb]
      simp [Mem.aliveB, hw.bounded b (hf.fresh b hb)]
    · simp [Mem.aliveB, freeAll_blocks_not_mem _ _ hb, hf.other b hb]
  · intro b blk hb ha
    by_cases hbs : b ∈ bs
    · have := freeAll_aliveB_mem m' bs hbs
      simp [Mem.aliveB, hb, ha] at this
    · rw [freeAll_blocks_not_mem _ _ hbs, hf.other b hbs] at hb; exact hb

theorem bindParams_act {a m ps vs a' m' bs} (h : BindParams L a m ps vs a' m' bs) :
    a'.fn = a.fn ∧ a'.unit = a.unit ∧ a'.resDest = a.resDest := by
  induction h with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons _ _ _ _ _ ih | consFlt _ _ _ _ _ _ _ _ _ _ _ ih | consAgg _ _ _ _ _ _ _ _ ih => exact ih

/-! ### Steps -/

theorem callerStack_recordEv {stk : List Frame} (hs : CallerStack stk) (ev : Event) : CallerStack (recordEv stk ev) := by
  match stk, hs with
  | [], _ => trivial
  | .pending .. :: _, _ => trivial
  | .asm .. :: _, _ => trivial

theorem toAbiRet_int {cs es m m₁ r} {rk : IntKind} {n : Nat} {x : Int} (hsz : scalarSize L.target es (.int rk) = some n)
    (h : ToAbiRet L cs es m (.int rk) (.int x) m₁ r) : m₁ = m ∧ r = some (abiInt n x) := by
  cases h with
  | val h =>
    cases h with
    | int hn => rw [hsz] at hn; cases hn; exact ⟨rfl, rfl⟩

theorem reach_int {m : Mem} {x : Int} {b : BlockId} (h : Mem.Reachable m [.int x] b) : Mem.Reachable m [] b := by
  obtain ⟨ha, h | ⟨v, hv, hr⟩ | h⟩ := h
  · exact ⟨ha, .inl h⟩
  · simp at hv; subst hv; exact absurd hr (by simp [Mem.ValReach])
  · exact ⟨ha, .inr (.inr h)⟩

theorem expose_int_eq {m m₃ : Mem} {x : Int} (hi : m.EnvClosed) (h : Mem.ExposeClosure [.int x] m m₃) : m₃ = m := by
  cases h with
  | done _ => rfl
  | step hs _ =>
    obtain ⟨hr, hb, hsh⟩ := hs
    rw [hi _ _ (reach_int hr) hb] at hsh; cases hsh

theorem expose_int_done {m : Mem} {x : Int} (hi : m.EnvClosed) : Mem.ExposeClosure [.int x] m m :=
  .done fun b blk hr hb => hi b blk (reach_int hr) hb

/-- `RetOK` of a return whose freed memory is closed: its only sharing
closure shares nothing, so `P` is asked of the freed memory's
resolutions (`Mem.RevealShared`) alone. -/
theorem retOK_of_envClosed {a₀ a : Act} {stk : List Frame} {n : Nat} {P : AbiVal → Mem → Prop} {st : State} {x : Int}
    {k : Cont} {m : Mem} (he : st = .ret (.int x) k a stk m) (hfn : a.fn = a₀.fn ∧ a.resDest = a₀.resDest)
    (hw : MInv (m.freeAll k.scopes))
    (hc : (m.freeAll k.scopes).EnvClosed) (hp : ∀ m₄, (m.freeAll k.scopes).RevealShared m₄ → P (abiInt n x) m₄) :
    RetOK a₀ stk n P st :=
  ⟨x, k, a, m, he, hfn, hw, ⟨_, expose_int_done hc⟩, fun _ _ h hr => by rw [expose_int_eq hc h] at hr; exact hp _ hr⟩

/-- The facts about the function that make its return to the
environment a `retOut` and nothing else (with no result object:
`Act.resDest`). -/
def RetFacts (L : Linked) (a : Act) (n : Nat) : Prop :=
  a.resDest = none ∧ ¬ L.NoreturnFn a.fn ∧ ∃ rk, a.fn.type.ret.ty.nonAtomic = .int rk ∧ scalarSize L.target (L.enums a.unit) (.int rk) = some n

theorem RetFacts.of_fn {a₀ a : Act} {n : Nat} (hfn : a.fn = a₀.fn ∧ a.resDest = a₀.resDest) (h : RetFacts L a₀ n) :
    RetFacts L a n := by
  unfold RetFacts; rw [hfn.1, hfn.2]; exact h

/-- An integer result is not returned in memory. -/
theorem RetFacts.retInMem {u : Nat} {d : FunctionDecl} {body : FunctionBody} {n : Nat}
    (h : RetFacts L (Act.start u d body) n) : retInMem L.target (L.comps u) (L.enums u) d.type.ret.ty = false := by
  obtain ⟨-, -, rk, hret, -⟩ := h
  refine retInMem_of_notComp fun c hc => ?_
  simp only [Act.start] at hret
  rw [hc] at hret; cases hret

/-- The waiting state a return of `r` with the snapshot `sn`, to the
stack `stk`, leaves, where its sharing closure and resolution left `m₃`: the event
recorded with its snapshot restricted to the shared addresses
(`Snapshot.restrict`), and the return's mask recorded (`Mem.recordRet`). -/
noncomputable abbrev retWait (stk : List Frame) (r : AbiVal) (sn : Snapshot) (m₃ : Mem) : State :=
  .wait (recordEv stk (.retOut (some r) (Snapshot.restrict sn m₃.sharedMask))) m₃.recordRet

/-- **The return step**: from a return of an integer to a stack with no
internal frame on top, whose freed memory has a sharing closure, the only
steps are the placement refusal (`retOutRefused`) and the `retOut` of its
ABI value, through a sharing closure and a resolution
(`Mem.RevealShared`), with a snapshot of the memory it leaves. -/
theorem ret_step {log : List Event} {a : Act} {n : Nat} {stk : List Frame} {k : Cont} {m : Mem} {x : Int}
    {l : Option Event} {s' : State} (hs : CallerStack stk) (hf : RetFacts L a n)
    (hx : ∃ m₃, (m.freeAll k.scopes).ExposeClosure [.int x] m₃) (h : Step L E log (.ret (.int x) k a stk m) l s') :
    (l = none ∧ s' = .refused) ∨
      ∃ sn m₃ m₄, l = some (.retOut (some (abiInt n x)) sn) ∧ (m.freeAll k.scopes).ExposeClosure [.int x] m₃ ∧
        m₃.RevealShared m₄ ∧ m₄.SnapOK sn ∧ s' = retWait stk (abiInt n x) sn m₄ := by
  obtain ⟨hd, hnr, rk, hret, hsz⟩ := hf
  have hto : ToAbiRet L (L.comps a.unit) (L.enums a.unit) m a.fn.type.ret.ty.nonAtomic (.int x) m (some (abiInt n x)) := by
    rw [hret]; exact .val (.int hsz)
  cases h
  all_goals try (simp [CallerStack] at hs; done)
  case retOut =>
    have h₁ := ‹ToAbiRet _ _ _ _ _ _ _ _›
    rw [hret] at h₁
    obtain ⟨rfl, rfl⟩ := toAbiRet_int hsz h₁
    exact .inr ⟨_, _, _, rfl, ‹_›, ‹_›, ‹_›, rfl⟩
  case retOutRefused => exact .inl ⟨rfl, rfl⟩
  case retOutUB h => exact absurd ⟨_, _, _, hto.withAddrs_none⟩ h
  case retOutShareUB h => obtain ⟨m₃, hx⟩ := hx; exact absurd ⟨_, _, _, m₃, hto.withAddrs_none, hx⟩ h
  case retNoreturnUB h => exact absurd h hnr
  all_goals exact nomatch hd.symm.trans ‹a.resDest = some _›

theorem ret_has_step {log : List Event} {a : Act} {n : Nat} {stk : List Frame} {k : Cont} {m : Mem} {x : Int}
    (hs : CallerStack stk) (hf : RetFacts L a n) (hw : MInv (m.freeAll k.scopes))
    (hx : ∃ m₃, (m.freeAll k.scopes).ExposeClosure [.int x] m₃) :
    ∃ l s', Step L E log (.ret (.int x) k a stk m) l s' := by
  obtain ⟨hd, -, rk, hret, hsz⟩ := hf
  obtain ⟨m₃, hx⟩ := hx
  have hto : ToAbiRet L (L.comps a.unit) (L.enums a.unit) m a.fn.type.ret.ty.nonAtomic (.int x) m (some (abiInt n x)) := by
    rw [hret]; exact .val (.int hsz)
  have hw₃ := (VerifiedCC.Proof.CStep.exposeClosure_pres hx hw).1
  have hs' : ∀ e c k' a' stk', stk ≠ .internal e c k' a' :: stk' := by
    intro e c k' a' stk' he; subst he; exact hs
  by_cases hr : ∃ m₁ r m₃ m₄, ToAbiRet L (L.comps a.unit) (L.enums a.unit) m a.fn.type.ret.ty.nonAtomic (.int x) m₁ r ∧
      (m₁.freeAll k.scopes).ExposeClosure [.int x] m₃ ∧ m₃.RevealShared m₄
  · obtain ⟨m₁, r, m₃', m₄, h₁, hx', hr⟩ := hr
    rw [hret] at h₁
    obtain ⟨rfl, rfl⟩ := toAbiRet_int hsz h₁
    have hw₄ := (VerifiedCC.Proof.CStep.revealShared_pres hr (VerifiedCC.Proof.CStep.exposeClosure_pres hx' hw).1).1
    exact ⟨_, _, Step.retOut hs' hd hto hx' hr (VerifiedCC.Proof.CStep.snapOK_snapOf hw₄)⟩
  · exact ⟨_, _, Step.retOutRefused (f := fun _ => none) hs' hd hto.withAddrs_none hx hr⟩

/-- **The entry step** of a call in at `sym`'s address: the environment's
violation, its placement fallback, or the start of `sym`'s body after
the environment's operations, decoding the arguments and binding the
parameters. -/
theorem entry_step {log : List Event} {stk : List Frame} {m : Mem} {fa : Nat} {args : List AbiVal} {ops : List EnvOp}
    {lo top : Nat} {s' : State} {sym : Sym} {u : Nat} {d : FunctionDecl} {body : FunctionBody}
    (hdefs : L.funDefs sym = [(u, d, body)]) (hsa : SymAddr L E m ops sym fa) (hvol : hasVolParam body = false)
    (hr : retInMem L.target (L.comps u) (L.enums u) d.type.ret.ty = false)
    (had : CallAdmits L E m fa args ops) (h : Step L E log (.wait stk m) (some (.callIn fa args ops lo top)) s') :
    s' = .envWrong ∨ (s' = .wrong ∧ m.EnvPlaceFail (E.area log) ops ∧ ¬ ∃ m₁, m.EnvOps (E.area log) ops m₁) ∨
      ∃ m₁ m₂ vs a' m₃ bs, m.EnvOps (E.area log) ops m₁ ∧ ContractOK L E log m₁ stk (.callIn fa args ops lo top) ∧
        CallInTarget L m₁ fa u d body ∧
        OfAbiList L.target (L.comps u) (L.enums u) m₁ (body.params.toList.map (·.incoming.ty.nonAtomic)) args m₂ vs ∧
        BindParams L (Act.start u d body) m₂ body.params.toList vs a' m₃ bs ∧
        s' = .stmt body.body (.endBlock bs .stop) a' (recordEv stk (.callIn fa args ops lo top)) m₃ := by
  obtain ⟨u₀, d₀, body₀, hdefs₀, htgt⟩ := hsa
  rw [hdefs] at hdefs₀
  simp only [List.cons.injEq, Prod.mk.injEq, and_true] at hdefs₀
  obtain ⟨rfl, rfl, rfl⟩ := hdefs₀
  have narrow {m₁} (h : m.EnvOps (E.area log) ops m₁) : m.EnvOps E.imageArea ops m₁ :=
    VerifiedCC.Proof.CStep.envOps_mono (fun _ h => .inl h) h
  cases h
  case envBad => exact .inl rfl
  case envPlaceUB hf hn hr _ _ =>
    cases hr
    exact .inr (.inl ⟨rfl, hf, hn⟩)
  case callIn =>
    have ht := ‹CallInTarget L _ fa _ _ _›
    have hops := ‹Mem.EnvOps (E.area log) m ops _›
    obtain ⟨rfl, rfl, rfl⟩ := (htgt _ (narrow hops)).2 _ _ _ ht
    obtain ⟨hd, rfl⟩ := (‹InArgs _ _ _ _ _ _ _ _ _›).scalar_of_retInMem hr
    obtain ⟨rfl, rfl⟩ := (‹BindRes _ _ _ _ _ _›).of_none
    exact .inr (.inr ⟨_, _, _, _, _, _, hops, ‹ContractOK _ _ _ _ _ _›, ht, hd,
      ‹BindParams _ _ _ _ _ _ _ _›, rfl⟩)
  case callInVol =>
    have ht := ‹CallInTarget L _ fa _ _ _›
    have hops := ‹Mem.EnvOps (E.area log) m ops _›
    obtain ⟨rfl, rfl, rfl⟩ := (htgt _ (narrow hops)).2 _ _ _ ht
    have hv := ‹hasVolParam _ = true›
    rw [hvol] at hv; cases hv
  case callInUB =>
    exact absurd (had _ _ _ _ _ _ _ ‹CallInTarget L _ fa _ _ _› ‹DefCovered _ _ _ _ _ = true›
      (narrow ‹Mem.EnvOps (E.area log) m ops _›) ‹InArgs _ _ _ _ _ _ _ _ _›) ‹¬ _›
  all_goals exact .inl rfl

theorem no_step_trapped {log l s'} (h : Step L E log .trapped l s') : False := by cases h
theorem no_step_envWrong {log l s'} (h : Step L E log .envWrong l s') : False := by cases h
theorem no_step_halted {log l s'} (h : Step L E log .halted l s') : False := by cases h
theorem no_step_wrong {log l s'} (h : Step L E log .wrong l s') : False := by cases h
theorem no_step_refused {log l s'} (h : Step L E log .refused l s') : False := by cases h

theorem step_wait_silent {log stk m s'} (h : Step L E log (.wait stk m) none s') : s' = .wait stk m ∨ s' = .trapped := by
  cases h <;> simp

/-! ### Executions -/

theorem dead_star {c t c'} (h : Star (openLTS L E) c t c')
    (hc : c.1 = .trapped ∨ c.1 = .envWrong ∨ c.1 = .halted ∨ c.1 = .wrong ∨ c.1 = .refused) : t = [] ∧ c' = c := by
  cases h with
  | refl => exact ⟨rfl, rfl⟩
  | step h' _ =>
    have h1 := h'.1
    rcases hc with hc | hc | hc | hc | hc <;> rw [hc] at h1
    · exact (no_step_trapped h1).elim
    · exact (no_step_envWrong h1).elim
    · exact (no_step_halted h1).elim
    · exact (no_step_wrong h1).elim
    · exact (no_step_refused h1).elim

theorem wait_silent {stk m} {c t c'} (h : Star (openLTS L E) c t c') : t = [] → c.1 = .wait stk m →
    c'.1 = .wait stk m ∨ c'.1 = .trapped := by
  induction h with
  | refl => intro _ hc; exact .inl hc
  | @step c₁ c₂ c₃ l tr hst hrest ih =>
    intro ht hc
    cases l with
    | some _ => simp at ht
    | none =>
      have h1 := hst.1
      rw [hc] at h1
      rcases step_wait_silent h1 with he | he
      · exact ih (by simpa using ht) he
      · rw [(dead_star hrest (.inl he)).2]; exact .inr he

/-- An execution from a waiting state whose trace starts with `ev`: its
first event is a step from that state, after the trace `log`. -/
theorem wait_first {stk m log ev t c} (h : Star (openLTS L E) (.wait stk m, log) (ev :: t) c) :
    ∃ s₁, Step L E log (.wait stk m) (some ev) s₁ ∧ Star (openLTS L E) (s₁, log ++ [ev]) t c := by
  generalize hc₀ : ((.wait stk m, log) : State × List Event) = c₀ at h
  generalize he : ev :: t = tr at h
  induction h generalizing t with
  | refl => cases he
  | @step c₁ c₂ c₃ l tr' hst hrest ih =>
    subst hc₀
    cases l with
    | none =>
      rcases step_wait_silent hst.1 with h2 | h2
      · have h3 := hst.2
        simp only [Option.toList_none, List.append_nil] at h3
        exact ih (Prod.ext h2.symm h3.symm) he
      · have := (dead_star hrest (.inl h2)).1; simp_all
    | some e =>
      simp only [Option.toList_some, List.singleton_append, List.cons.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      have hc₂ : c₂ = (c₂.1, log ++ [ev]) := Prod.ext rfl (by simpa using hst.2)
      exact ⟨c₂.1, hst.1, hc₂ ▸ hrest⟩

theorem exec_has_step {log Q s} (h : Exec L E log Q s) (hq : ¬ Q s) : ∃ s', Step L E log s none s' := by
  cases h with
  | done h => exact absurd h hq
  | step hp _ _ => exact hp

/-- **Every infinite execution from an `Exec` state reaches its
postcondition silently.** -/
theorem exec_inf_silent {log Q c₀} (x : InfExec (openLTS L E) c₀) :
    ∀ s, Exec L E log Q s → ∀ k, x.st k = (s, log) → x.traceUpTo k = [] →
      ∃ n, Q (x.st n).1 ∧ x.traceUpTo n = [] := by
  intro s h
  induction h with
  | @done s hq => intro k hk ht; exact ⟨k, by rw [hk]; exact hq, ht⟩
  | @step s _ hl _ ih =>
    intro k hk ht
    have hst := x.steps k
    rw [hk] at hst
    have hn := hl _ _ hst.1
    have hlbl : x.lbl k = none := hn
    rw [hn] at hst
    exact ih _ hst.1 (k + 1) (by rw [Exec.silent_trace hst]) (by rw [x.traceUpTo_succ, ht, hlbl]; rfl)

theorem not_inCall_ret {r sn t} : ¬ InCall (.retOut r sn :: t) := by simp [InCall, invDepth]

/-- **The executions of a body from an `Exec` to a `RetOK`**: silent and
still in `Exec` (at the return itself, possibly), silent and at the
return's placement refusal (`State.refused`), or past the return, which
is a `retOut` through a sharing closure and a resolution to a memory of
which `P` holds. -/
theorem body_cases {log : List Event} {a : Act} {n : Nat} {stk : List Frame} {P : AbiVal → Mem → Prop} {s₀ : State}
    (hs : CallerStack stk) (hf : RetFacts L a n) (hE : Exec L E log (RetOK a stk n P) s₀) {t c}
    (h : Star (openLTS L E) (s₀, log) t c) :
    (t = [] ∧ c.2 = log ∧ Exec L E log (RetOK a stk n P) c.1) ∨ (t = [] ∧ c.1 = .refused) ∨
      ∃ (x : Int) (m₃ : Mem) (sn : Snapshot) (t' : List Event), t = .retOut (some (abiInt n x)) sn :: t' ∧
        m₃.SnapOK sn ∧ P (abiInt n x) m₃ ∧
        Star (openLTS L E) (retWait stk (abiInt n x) sn m₃, log ++ [.retOut (some (abiInt n x)) sn]) t' c := by
  rcases hE.star h with h' | ⟨c₁, -, hc₁, hq, hst⟩
  · exact .inl h'
  · obtain ⟨x, k, a₁, m, he, hfn, hw, hx, hp⟩ := hq
    cases hst with
    | refl => exact .inl ⟨rfl, hc₁, .done ⟨x, k, a₁, m, he, hfn, hw, hx, hp⟩⟩
    | @step _ c₂ _ l tr hstep hrest =>
      have h1 := hstep.1
      rw [he] at h1
      rcases ret_step hs (hf.of_fn hfn) hx h1 with ⟨rfl, hs'⟩ | ⟨sn, m₃, m₄, rfl, hx₃, hr₄, hsn, hs'⟩
      · obtain ⟨rfl, rfl⟩ := dead_star hrest (.inr (.inr (.inr (.inr hs'))))
        exact .inr (.inl ⟨rfl, hs'⟩)
      · have hc₂ : c₂ = (retWait stk (abiInt n x) sn m₄, log ++ [.retOut (some (abiInt n x)) sn]) :=
          Prod.ext hs' (by rw [hstep.2, hc₁]; rfl)
        exact .inr (.inr ⟨x, m₄, sn, tr, rfl, hsn, hp _ _ hx₃ hr₄, hc₂ ▸ hrest⟩)

/-! ### The invocation's trace, as a specification sees it -/

theorem histViewOf_length (ms : List (Nat → Prop)) (l : List Event) : (histViewOf ms l).length = l.length := by
  induction l generalizing ms with
  | nil => cases ms <;> rfl
  | cons e t ih => cases e <;> cases ms <;> simp [histViewOf, ih]

/-- The projection of a trace ending in a return ends in that return,
with another snapshot. -/
theorem histViewOf_snoc_ret (ms : List (Nat → Prop)) (l : List Event) (r : Option AbiVal) (sn : Snapshot) :
    ∃ sn', histViewOf ms (l ++ [.retOut r sn]) = histViewOf ms l ++ [.retOut r sn'] := by
  induction l generalizing ms with
  | nil => cases ms <;> exact ⟨_, rfl⟩
  | cons e t ih =>
    cases ms with
    | nil => obtain ⟨sn', h⟩ := ih []; exact ⟨sn', by cases e <;> simp [histViewOf, h]⟩
    | cons M ms =>
      cases e
      case retOut v s => obtain ⟨sn', h⟩ := ih ms; exact ⟨sn', by simp [histViewOf, h]⟩
      all_goals obtain ⟨sn', h⟩ := ih (M :: ms); exact ⟨sn', by simp [histViewOf, h]⟩

/-- **An invocation whose trace is its return alone**, as the
specification sees it (`invView`): that return, with another snapshot. -/
theorem invView_ret (ms : List (Nat → Prop)) (log : List Event) (ev : Event) (r : Option AbiVal) (sn : Snapshot) :
    ∃ sn', invView ms log ev [.retOut r sn] = [.retOut r sn'] := by
  obtain ⟨sn', h⟩ := histViewOf_snoc_ret ms (log ++ [ev]) r sn
  refine ⟨sn', ?_⟩
  have hl := histViewOf_length ms (log ++ [ev])
  simp only [List.length_append, List.length_singleton] at hl
  simp only [invView, show log ++ ev :: [Event.retOut r sn] = log ++ [ev] ++ [.retOut r sn] by simp, h]
  rw [List.drop_append_of_le_length (by omega), List.drop_of_length_le (by omega)]
  rfl

/-! ### The bridge -/

/-- The entry of a call in, as the specification sees it (`CallEntry`):
the projected history before it, the arguments and operations, and the
shared view of the waiting memory and the view at the last handoff
(`Mem.lastView`). -/
noncomputable abbrev entryOf (m : Mem) (log : List Event) (args : List AbiVal) (ops : List EnvOp) : CallEntry :=
  ⟨Event.eraseLog (m.histView log), args, ops, m.sharedView, m.lastView⟩

/-- The postcondition of a return, as the bridge asks it of the body, of
the result `r` and the memory `mf` the return leaves (before its mask is
recorded): the specification's `post` for the entry `ent`, the result
and the shared view of `mf`, with the invocation's trace the `retOut`
alone, after the entry event `ev` that followed `log`, as the
specification sees it (`invView`, with the masks of `mf` once the
return's is recorded), for every snapshot the return can take
(`Mem.SnapOK`). -/
def PostOf (spec : CallSpec) (ent : CallEntry) (log : List Event) (ev : Event) (r : AbiVal) (mf : Mem) : Prop :=
  ∀ sn, mf.SnapOK sn → spec.post ent (some r) mf.sharedView (invView mf.recordRet.retMasks log ev [.retOut (some r) sn])

/-- `PostOf` from `post` for a trace of the return alone, with any
snapshot: the form a specification that does not read the snapshot
meets. -/
theorem PostOf.of_forall {spec : CallSpec} {ent : CallEntry} {log : List Event} {ev : Event} {r : AbiVal} {mf : Mem}
    (h : ∀ sn, spec.post ent (some r) mf.sharedView [.retOut (some r) sn]) : PostOf spec ent log ev r mf := by
  intro sn _
  obtain ⟨sn', he⟩ := invView_ret mf.recordRet.retMasks log ev (some r) sn
  rw [he]; exact h sn'

/-- The body is the only target of a call in at `fa` in every outcome
of the operations: `SymAddr` for the symbol whose one definition it is. -/
def TargetIn (L : Linked) (E : EnvSpec) (m : Mem) (ops : List EnvOp) (fa : Nat) (u : Nat) (d : FunctionDecl)
    (body : FunctionBody) : Prop :=
  ∀ m₁, m.EnvOps E.imageArea ops m₁ →
    CallInTarget L m₁ fa u d body ∧ ∀ u' d' body', CallInTarget L m₁ fa u' d' body' → u' = u ∧ d' = d ∧ body' = body

theorem targetIn_of_symAddr {m : Mem} {ops : List EnvOp} {sym : Sym} {fa u : Nat} {d : FunctionDecl}
    {body : FunctionBody} (hdefs : L.funDefs sym = [(u, d, body)]) (h : SymAddr L E m ops sym fa) :
    TargetIn L E m ops fa u d body := by
  obtain ⟨u₀, d₀, body₀, hdefs₀, htgt⟩ := h
  rw [hdefs] at hdefs₀
  simp only [List.cons.injEq, Prod.mk.injEq, and_true] at hdefs₀
  obtain ⟨rfl, rfl, rfl⟩ := hdefs₀
  exact htgt

/-- What the bridge asks of the body (`cImplements_of_exec`): from every
admitted entry, every execution of the body after binding the
parameters reaches a `RetOK` return. -/
def BodyOK (L : Linked) (E : EnvSpec) (spec : CallSpec) (u : Nat) (d : FunctionDecl) (body : FunctionBody) (n : Nat) :
    Prop :=
  ∀ (stk : List Frame) (m : Mem) (log : List Event) (fa : Nat) (args : List AbiVal) (ops : List EnvOp) (lo top : Nat)
    (m₁ m₂ : Mem) (vs : List Val) (a' : Act) (m₃ : Mem) (bs : List BlockId), CallerStack stk → MInv m → MInv m₁ →
    m₁.EnvClosed →
    (∀ m₁', m.EnvOps (E.area log) ops m₁' → m₁'.EnvClosed) → TargetIn L E m ops fa u d body →
    m.EnvOps (E.area log) ops m₁ → ContractOK L E log m₁ stk (.callIn fa args ops lo top) → CallInTarget L m₁ fa u d body →
    spec.pre (entryOf m log args ops) → CallAdmits L E m fa args ops →
    OfAbiList L.target (L.comps u) (L.enums u) m₁ (body.params.toList.map (·.incoming.ty.nonAtomic)) args m₂ vs →
    BindParams L (Act.start u d body) m₂ body.params.toList vs a' m₃ bs →
    Exec L E (log ++ [.callIn fa args ops lo top])
      (RetOK a' (recordEv stk (.callIn fa args ops lo top)) n (PostOf spec (entryOf m log args ops) log (.callIn fa args ops lo top)))
      (.stmt body.body (.endBlock bs .stop) a' (recordEv stk (.callIn fa args ops lo top)) m₃)

/-- `BodyOK` relative to an entry condition `Pre` and an exit condition
`Post`, both of memories: from every admitted entry whose outcomes meet
`Pre` (besides `EnvClosed`), every execution of the body reaches a
`RetOK` return whose memories after the sharing closure meet `Post`
(besides the specification). `BodyOK` is the case of no conditions
(`BodyOK.withTrue`). -/
def BodyOKWith (Pre Post : Mem → Prop) (L : Linked) (E : EnvSpec) (spec : CallSpec) (u : Nat) (d : FunctionDecl)
    (body : FunctionBody) (n : Nat) : Prop :=
  ∀ (stk : List Frame) (m : Mem) (log : List Event) (fa : Nat) (args : List AbiVal) (ops : List EnvOp) (lo top : Nat)
    (m₁ m₂ : Mem) (vs : List Val) (a' : Act) (m₃ : Mem) (bs : List BlockId), CallerStack stk → MInv m → MInv m₁ →
    m₁.EnvClosed → Pre m₁ →
    (∀ m₁', m.EnvOps (E.area log) ops m₁' → m₁'.EnvClosed ∧ Pre m₁') → TargetIn L E m ops fa u d body →
    m.EnvOps (E.area log) ops m₁ → ContractOK L E log m₁ stk (.callIn fa args ops lo top) → CallInTarget L m₁ fa u d body →
    spec.pre (entryOf m log args ops) → CallAdmits L E m fa args ops →
    OfAbiList L.target (L.comps u) (L.enums u) m₁ (body.params.toList.map (·.incoming.ty.nonAtomic)) args m₂ vs →
    BindParams L (Act.start u d body) m₂ body.params.toList vs a' m₃ bs →
    Exec L E (log ++ [.callIn fa args ops lo top])
      (RetOK a' (recordEv stk (.callIn fa args ops lo top)) n
        (fun r mf => PostOf spec (entryOf m log args ops) log (.callIn fa args ops lo top) r mf ∧ Post mf))
      (.stmt body.body (.endBlock bs .stop) a' (recordEv stk (.callIn fa args ops lo top)) m₃)

theorem RetOK.mono {a₀ : Act} {stk : List Frame} {n : Nat} {P P' : AbiVal → Mem → Prop} {st : State}
    (h : RetOK a₀ stk n P st) (hp : ∀ r m, P r m → P' r m) : RetOK a₀ stk n P' st := by
  obtain ⟨x, k, a, m, he, hfn, hw, hx, hP⟩ := h
  exact ⟨x, k, a, m, he, hfn, hw, hx, fun m₃ m₄ h hr => hp _ _ (hP m₃ m₄ h hr)⟩

theorem BodyOK.withTrue {spec : CallSpec} {u : Nat} {d : FunctionDecl} {body : FunctionBody} {n : Nat}
    (hB : BodyOK L E spec u d body n) : BodyOKWith (fun _ => True) (fun _ => True) L E spec u d body n :=
  fun stk m log fa args ops lo top m₁ m₂ vs a' m₃ bs hs hw hw₁ hc _ hinv hta hops hcon ht hp had hd hb =>
    (hB stk m log fa args ops lo top m₁ m₂ vs a' m₃ bs hs hw hw₁ hc (fun m₁' h => (hinv m₁' h).1) hta hops hcon ht hp
      had hd hb).mono fun _ h => h.mono fun _ _ h => ⟨h, trivial⟩

/-- The executions of a call in, from a waiting state: the entry's
violation or placement fallback, or the body's executions after the
entry (`body_cases`), its return's placement refusal included. -/
theorem call_cases {Pre Post : Mem → Prop} {spec : CallSpec} {sym : Sym} {u : Nat} {d : FunctionDecl}
    {body : FunctionBody} {n : Nat}
    (hdefs : L.funDefs sym = [(u, d, body)]) (hvol : hasVolParam body = false) (hf : RetFacts L (Act.start u d body) n)
    (hB : BodyOKWith Pre Post L E spec u d body n)
    {stk m log fa args ops lo top} (hs : CallerStack stk) (hw : MInv m)
    (hinv : ∀ m₁, m.EnvOps (E.area log) ops m₁ → m₁.EnvClosed ∧ Pre m₁) (hsa : SymAddr L E m ops sym fa)
    (hp : spec.pre (entryOf m log args ops)) (had : CallAdmits L E m fa args ops)
    {t c} (h : Star (openLTS L E) (.wait stk m, log) (.callIn fa args ops lo top :: t) c) :
    (t = [] ∧ (c.1 = .envWrong ∨ c.1 = .wrong)) ∨
      ∃ a', RetFacts L a' n ∧
        ((t = [] ∧ c.2 = log ++ [.callIn fa args ops lo top] ∧ Exec L E (log ++ [.callIn fa args ops lo top])
          (RetOK a' (recordEv stk (.callIn fa args ops lo top)) n
            (fun r mf => PostOf spec (entryOf m log args ops) log (.callIn fa args ops lo top) r mf ∧ Post mf)) c.1) ∨
        (t = [] ∧ c.1 = .refused) ∨
        ∃ (x : Int) (m₃ : Mem) (sn : Snapshot) (t' : List Event), t = .retOut (some (abiInt n x)) sn :: t' ∧
          m₃.SnapOK sn ∧ (PostOf spec (entryOf m log args ops) log (.callIn fa args ops lo top) (abiInt n x) m₃ ∧ Post m₃) ∧
          Star (openLTS L E) (retWait (recordEv stk (.callIn fa args ops lo top)) (abiInt n x) sn m₃,
            log ++ [.callIn fa args ops lo top] ++ [.retOut (some (abiInt n x)) sn]) t' c) := by
  obtain ⟨s₁, h1, hrest⟩ := wait_first h
  rcases entry_step hdefs hsa hvol hf.retInMem had h1 with he | ⟨he, -⟩ | ⟨m₁, m₂, vs, a', m₃, bs, hops, hcon, ht, hd, hb, he⟩
  · subst he; obtain ⟨rfl, rfl⟩ := dead_star hrest (.inr (.inl rfl)); exact .inl ⟨rfl, .inl rfl⟩
  · subst he; obtain ⟨rfl, rfl⟩ := dead_star hrest (.inr (.inr (.inr (.inl rfl)))); exact .inl ⟨rfl, .inr rfl⟩
  · subst he
    have hw₁ := (VerifiedCC.Proof.CStep.envOps_pres hops hw).1
    have hE := hB stk m log fa args ops lo top m₁ m₂ vs a' m₃ bs hs hw hw₁ (hinv _ hops).1 (hinv _ hops).2 hinv
      (targetIn_of_symAddr hdefs hsa) hops hcon ht hp had hd hb
    obtain ⟨hfn, -, hrd⟩ := bindParams_act hb
    have hf' : RetFacts L a' n := hf.of_fn ⟨hfn, hrd⟩
    exact .inr ⟨a', hf', body_cases (callerStack_recordEv hs _) hf' hE hrest⟩

/-- The totality half of the call-in bridge, for `BodyOKWith`. -/
theorem callInTotal_of_exec {Pre Post : Mem → Prop} {spec : CallSpec} {sym : Sym} {u : Nat} {d : FunctionDecl}
    {body : FunctionBody} {n : Nat}
    (hdefs : L.funDefs sym = [(u, d, body)]) (hvol : hasVolParam body = false) (hf : RetFacts L (Act.start u d body) n)
    (hB : BodyOKWith Pre Post L E spec u d body n)
    {stk m log fa args ops lo top} (hs : CallerStack stk) (hw : MInv m)
    (hinv : ∀ m₁, m.EnvOps (E.area log) ops m₁ → m₁.EnvClosed ∧ Pre m₁) (hsa : SymAddr L E m ops sym fa)
    (hp : spec.pre (entryOf m log args ops)) (had : CallAdmits L E m fa args ops) :
    CallInTotal L E spec stk m log fa args ops lo top := by
  have cases := fun {t c} (h : Star (openLTS L E) (.wait stk m, log) (.callIn fa args ops lo top :: t) c) =>
    call_cases hdefs hvol hf hB hs hw hinv hsa hp had h
  have hs' := callerStack_recordEv hs (.callIn fa args ops lo top)
  refine ⟨?safe, ?noStuck, ?ret, ?halt, ?trap, ?total⟩
  case safe =>
    intro t c₀ l c h hst ⟨t', ht, hin⟩ hub
    have hw' : c.1 = .wrong := by rcases c with ⟨s, _⟩; cases s <;> simp [openLTS] at hub; rfl
    cases t with
    | nil =>
      cases l with
      | none => simp at ht
      | some e =>
        simp only [List.nil_append, Option.toList_some, List.cons.injEq] at ht
        obtain ⟨rfl, rfl⟩ := ht
        have h1 := hst.1
        rcases wait_silent h rfl rfl with h0 | h0 <;> rw [h0] at h1
        · rcases entry_step hdefs hsa hvol hf.retInMem had h1 with he | ⟨-, hfl, hn⟩ | ⟨_, _, _, _, _, _, -, -, -, -, -, he⟩
          · rw [hw'] at he; cases he
          · exact ⟨stk, m, _, ops, h0, rfl, rfl, hfl, hn⟩
          · rw [hw'] at he; cases he
        · exact (no_step_trapped h1).elim
    | cons x t₁ =>
      simp only [List.cons_append, List.cons.injEq] at ht
      obtain ⟨rfl, rfl⟩ := ht
      have h1 := hst.1
      rcases cases h with ⟨-, he | he⟩ | ⟨a', hf', ⟨-, hlog, hE⟩ | ⟨-, he⟩ | ⟨_, _, sn, t'', rfl, -⟩⟩
      · rw [he] at h1; exact (no_step_envWrong h1).elim
      · rw [he] at h1; exact (no_step_wrong h1).elim
      · rw [hlog] at h1
        by_cases hq : RetOK a' (recordEv stk (.callIn fa args ops lo top)) n
            (fun r mf => PostOf spec (entryOf m log args ops) log (.callIn fa args ops lo top) r mf ∧ Post mf) c₀.1
        · obtain ⟨x, k, a'', m', he, hfn, -, hx, -⟩ := hq
          rw [he] at h1
          rcases ret_step hs' (hf'.of_fn hfn) hx h1 with ⟨-, hs''⟩ | ⟨_, _, _, -, -, -, -, hs''⟩ <;>
            (rw [hw'] at hs''; cases hs'')
        · cases hE with
          | done h => exact absurd h hq
          | step _ hl hn =>
            have := hl _ _ h1; subst this
            exact ((hn _ h1).not_wrong (by rw [hw']; exact not_retOK_wrong) hw').elim
      · rw [he] at h1; exact (no_step_refused h1).elim
      · exact absurd hin (by simpa using not_inCall_ret (t := t'' ++ l.toList))
  case noStuck =>
    intro t c h hin hst
    rcases cases h with ⟨-, he | he⟩ | ⟨a', hf', ⟨-, hlog, hE⟩ | ⟨-, he⟩ | ⟨_, _, _, _, rfl, -⟩⟩
    · exact hst.2.2.2.1 (by simp [openLTS, he])
    · exact hst.2.1 (by simp [openLTS, he])
    · by_cases hq : RetOK a' (recordEv stk (.callIn fa args ops lo top)) n
          (fun r mf => PostOf spec (entryOf m log args ops) log (.callIn fa args ops lo top) r mf ∧ Post mf) c.1
      · obtain ⟨x, k, a'', m', he, hfn, hw', hx, -⟩ := hq
        obtain ⟨l, s', hst'⟩ := ret_has_step (E := E) (log := c.2) (x := x) hs' (hf'.of_fn hfn) hw' hx
        exact hst.2.2.2.2.2 l (s', c.2 ++ l.toList) ⟨by rw [he]; exact hst', rfl⟩
      · obtain ⟨s', hst'⟩ := exec_has_step hE hq
        exact hst.2.2.2.2.2 none (s', c.2) ⟨by rw [hlog]; exact hst', by simp⟩
    · exact hst.2.2.1 (by simp [openLTS, he])
    · exact absurd hin not_inCall_ret
  case ret =>
    intro t r sn c stk' m' h hd hc
    rcases cases h with ⟨ht, -⟩ | ⟨a', -, ⟨ht, -⟩ | ⟨ht, -⟩ | ⟨x, m₃, sn', t', ht, hsn, hpost, hrest⟩⟩
    · simp at ht
    · simp at ht
    · simp at ht
    · cases t with
      | nil =>
        have ht' : [Event.retOut r sn] = _ := ht
        simp only [List.cons.injEq, Event.retOut.injEq] at ht'
        obtain ⟨⟨hr, hsn⟩, ht''⟩ := ht'
        subst hr hsn ht''
        rcases wait_silent hrest rfl rfl with h' | h' <;> rw [hc] at h'
        · cases h'
          rw [List.nil_append]
          exact hpost.1 sn hsn
        · cases h'
      | cons y t =>
        obtain ⟨rfl, -⟩ := List.cons.inj ht; simp [invDepth] at hd
  case halt =>
    intro t c₀ l c h hst hin hc
    have h' : Star (openLTS L E) (.wait stk m, log) (.callIn fa args ops lo top :: (t ++ l.toList)) c := by
      simpa using Star.trans h (Star.step hst (.refl _))
    rcases cases h' with ⟨-, he | he⟩ | ⟨a', -, ⟨-, -, hE⟩ | ⟨-, he⟩ | ⟨_, _, _, _, ht, -⟩⟩
    · rw [hc] at he; cases he
    · rw [hc] at he; cases he
    · rw [hc] at hE
      obtain ⟨_, h''⟩ := exec_has_step hE not_retOK_halted
      exact (no_step_halted h'').elim
    · rw [hc] at he; cases he
    · rw [ht] at hin; exact absurd hin not_inCall_ret
  case trap =>
    intro t c₀ l c h hst hin hc
    have h' : Star (openLTS L E) (.wait stk m, log) (.callIn fa args ops lo top :: (t ++ l.toList)) c := by
      simpa using Star.trans h (Star.step hst (.refl _))
    rcases cases h' with ⟨-, he | he⟩ | ⟨a', -, ⟨-, -, hE⟩ | ⟨-, he⟩ | ⟨_, _, _, _, ht, -⟩⟩
    · rw [hc] at he; cases he
    · rw [hc] at he; cases he
    · rw [hc] at hE
      obtain ⟨_, h''⟩ := exec_has_step hE not_retOK_trapped
      exact (no_step_trapped h'').elim
    · rw [hc] at he; cases he
    · rw [ht] at hin; exact absurd hin not_inCall_ret
  case total =>
    intro c₁ h x hin _
    rcases cases h with ⟨-, he | he⟩ | ⟨a', hf', ⟨-, hlog, hE⟩ | ⟨-, he⟩ | ⟨_, _, _, _, ht, -⟩⟩
    · have h0 := (x.steps 0).1; rw [x.start, he] at h0; exact no_step_envWrong h0
    · have h0 := (x.steps 0).1; rw [x.start, he] at h0; exact no_step_wrong h0
    · obtain ⟨j, hq, htr⟩ := exec_inf_silent x _ hE 0 (by rw [x.start, ← hlog]) x.traceUpTo_zero
      obtain ⟨y, k, a'', m', he, hfn, -, hx, -⟩ := hq
      have hj := (x.steps j).1
      rw [he] at hj
      rcases ret_step hs' (hf'.of_fn hfn) hx hj with ⟨-, hr⟩ | ⟨sn, _, _, hl, -⟩
      · have hj' := (x.steps (j + 1)).1; rw [hr] at hj'; exact no_step_refused hj'
      · exact absurd (hin (j + 1)) (by rw [x.traceUpTo_succ, htr, hl]; exact not_inCall_ret)
    · have h0 := (x.steps 0).1; rw [x.start, he] at h0; exact no_step_refused h0
    · simp at ht

/-- **The call-in bridge.** For a function `sym` with one definition
`(u, d, body)` in `L`, in the ABI relation's domain (`DefCovered`, which
the proof does not use: without it no call in enters the body, and the
conclusion would cover no call), no volatile parameter, not `_Noreturn`,
and an integer result of `n` bytes, an `Exec` proof of its body (`BodyOK`: from
the frame after `BindParams`, every execution returns an integer to the
environment, in a well-formed, closed memory once the activation's
scopes are freed, meeting `spec.post`) proves `CImplements`. -/
theorem cImplements_of_exec {spec : CallSpec} {sym : Sym} {u : Nat} {d : FunctionDecl} {body : FunctionBody} {n : Nat}
    (hdefs : L.funDefs sym = [(u, d, body)]) (_hcov : DefCovered L.target (L.comps u) (L.enums u) d.type body = true)
    (hvol : hasVolParam body = false) (hf : RetFacts L (Act.start u d body) n) (hB : BodyOK L E spec u d body n) :
    CImplements L E sym spec :=
  VerifiedCC.Proof.CallSpec.cImplements_of_total fun _ _ _ _ _ _ _ _ hs hw hinv hsa _ hp had =>
    callInTotal_of_exec hdefs hvol hf hB.withTrue hs hw (fun m₁ h => ⟨hinv m₁ h, trivial⟩) hsa hp had

/-- **`KeepsInv` of the exit condition**: a body whose every return
leaves `Post` (`BodyOKWith`) re-establishes `Inv` where `Post` gives it
once the return's mask is recorded (its only boundary: the body yields
nowhere before it returns). -/
theorem keepsInv_of_exec {Pre Post Inv : Mem → Prop} {spec : CallSpec} {sym : Sym} {u : Nat} {d : FunctionDecl}
    {body : FunctionBody} {n : Nat}
    (hdefs : L.funDefs sym = [(u, d, body)]) (hvol : hasVolParam body = false) (hf : RetFacts L (Act.start u d body) n)
    (hB : BodyOKWith Pre Post L E spec u d body n) (hI : ∀ m, Post m → Inv m.recordRet)
    {stk m log fa args ops lo top} (hs : CallerStack stk) (hw : MInv m)
    (hinv : ∀ m₁, m.EnvOps (E.area log) ops m₁ → m₁.EnvClosed ∧ Pre m₁) (hsa : SymAddr L E m ops sym fa)
    (hp : spec.pre (entryOf m log args ops)) (had : CallAdmits L E m fa args ops) :
    KeepsInv L E Inv stk m log fa args ops lo top := by
  have cases := fun {t c} (h : Star (openLTS L E) (.wait stk m, log) (.callIn fa args ops lo top :: t) c) =>
    call_cases hdefs hvol hf hB hs hw hinv hsa hp had h
  refine ⟨fun t ev c stk' m' h hin hy hc => ?_, fun t r sn c stk' m' h hd hc => ?_⟩
  · rcases cases h with ⟨ht, -⟩ | ⟨a', -, ⟨ht, -⟩ | ⟨ht, -⟩ | ⟨x, m₃, sn', t', ht, -⟩⟩
    · simp at ht
    · simp at ht
    · simp at ht
    · cases t with
      | nil =>
        obtain ⟨rfl, -⟩ := List.cons.inj ht
        simp [Yields] at hy
      | cons y t =>
        obtain ⟨rfl, -⟩ := List.cons.inj ht
        exact absurd hin not_inCall_ret
  · rcases cases h with ⟨ht, -⟩ | ⟨a', -, ⟨ht, -⟩ | ⟨ht, -⟩ | ⟨x, m₃, sn', t', ht, hsn, hpost, hrest⟩⟩
    · simp at ht
    · simp at ht
    · simp at ht
    · cases t with
      | nil =>
        obtain ⟨-, rfl⟩ := List.cons.inj ht
        rcases wait_silent hrest rfl rfl with h' | h' <;> rw [hc] at h'
        · cases h'
          exact hI _ hpost.2
        · cases h'
      | cons y t =>
        obtain ⟨rfl, -⟩ := List.cons.inj ht; simp [invDepth] at hd

/-- **The call-in bridge, relative to an entry condition**: a body that
meets `BodyOKWith Pre Post`, where `Post` gives `Pre` once the return's
mask is recorded, proves `CImplementsFrom` with the invariant
`EnvClosed ∧ Pre`. -/
theorem cImplementsFrom_of_exec {Pre Post : Mem → Prop} {spec : CallSpec} {sym : Sym} {u : Nat} {d : FunctionDecl}
    {body : FunctionBody} {n : Nat}
    (hdefs : L.funDefs sym = [(u, d, body)]) (hvol : hasVolParam body = false) (hf : RetFacts L (Act.start u d body) n)
    (hB : BodyOKWith Pre Post L E spec u d body n) (hI : ∀ m, Post m → Pre m.recordRet) :
    CImplementsFrom L E (fun m => m.EnvClosed ∧ Pre m) sym spec := by
  intro stk m log fa args ops lo top hs hw hinv hsa _ hp had
  have hk := VerifiedCC.Proof.CallSpec.keepsInv_envClosed (L := L) (E := E) stk m log fa args ops lo top
  have hk' := keepsInv_of_exec hdefs hvol hf hB hI hs hw hinv hsa hp had (lo := lo) (top := top)
  exact ⟨callInTotal_of_exec hdefs hvol hf hB hs hw hinv hsa hp had,
    ⟨fun t ev c stk' m' h hin hy hc => ⟨hk.yield t ev c stk' m' h hin hy hc, hk'.yield t ev c stk' m' h hin hy hc⟩,
     fun t r sn c stk' m' h hd hc => ⟨hk.ret t r sn c stk' m' h hd hc, hk'.ret t r sn c stk' m' h hd hc⟩⟩⟩

/-! ### Bodies that return in the memory they start in -/

/-- What `cImplements_of_exec_ret` asks of the body: from every admitted
entry, every execution reaches a return of an integer, in the memory
just after binding (`m₃`), from a continuation whose scopes are the
parameters' blocks, that meets `spec.post` in every memory the return
can leave once the parameters' blocks are freed: the resolutions of
that memory's shared dead fragments (`Mem.RevealShared`). A body whose `c_exec` run ends with
`exec_ret` and changes no memory (it declares no local and assigns to
nothing) meets it. -/
def BodyRetOK (L : Linked) (E : EnvSpec) (spec : CallSpec) (u : Nat) (d : FunctionDecl) (body : FunctionBody)
    (n : Nat) : Prop :=
  ∀ (stk : List Frame) (m : Mem) (log : List Event) (fa : Nat) (args : List AbiVal) (ops : List EnvOp) (lo top : Nat)
    (m₁ m₂ : Mem) (vs : List Val) (a' : Act) (m₃ : Mem) (bs : List BlockId), CallerStack stk → MInv m → MInv m₁ →
    m₁.EnvClosed →
    (∀ m₁', m.EnvOps (E.area log) ops m₁' → m₁'.EnvClosed) → TargetIn L E m ops fa u d body →
    m.EnvOps (E.area log) ops m₁ → ContractOK L E log m₁ stk (.callIn fa args ops lo top) → CallInTarget L m₁ fa u d body →
    spec.pre (entryOf m log args ops) → CallAdmits L E m fa args ops →
    OfAbiList L.target (L.comps u) (L.enums u) m₁ (body.params.toList.map (·.incoming.ty.nonAtomic)) args m₂ vs →
    BindParams L (Act.start u d body) m₂ body.params.toList vs a' m₃ bs →
    Exec L E (log ++ [.callIn fa args ops lo top])
      (fun st => ∃ (x : Int) (k : Cont), st = .ret (.int x) k a' (recordEv stk (.callIn fa args ops lo top)) m₃ ∧
        k.scopes = bs ∧ ∀ m₄, (m₃.freeAll bs).RevealShared m₄ →
          PostOf spec (entryOf m log args ops) log (.callIn fa args ops lo top) (abiInt n x) m₄)
      (.stmt body.body (.endBlock bs .stop) a' (recordEv stk (.callIn fa args ops lo top)) m₃)

/-- A body that meets `BodyRetOK` meets `BodyOK`: the memory obligations
of `RetOK` are discharged by the bridge (`bindParams_freeAll`). -/
theorem BodyRetOK.bodyOK {spec : CallSpec} {u : Nat} {d : FunctionDecl} {body : FunctionBody} {n : Nat}
    (hB : BodyRetOK L E spec u d body n) : BodyOK L E spec u d body n := by
  intro stk m log fa args ops lo top m₁ m₂ vs a' m₃ bs hs hw₀ hw hc hinv hta hops hcon ht hp had hd hb
  have hw₂ := (VerifiedCC.Proof.CStep.ofAbiList_pres hd hw).1
  obtain ⟨e1, e2, e3⟩ := ofAbiList_fields hd
  have hc₂ := envClosed_of_eq e1 e2 e3 hc
  obtain ⟨hw₃, hc₃⟩ := bindParams_freeAll hb hw₂ hc₂
  refine (hB stk m log fa args ops lo top m₁ m₂ vs a' m₃ bs hs hw₀ hw hc hinv hta hops hcon ht hp had hd hb).mono ?_
  rintro _ ⟨x, k, rfl, hsc, hpost⟩
  exact retOK_of_envClosed rfl ⟨rfl, rfl⟩ (by rw [hsc]; exact hw₃) (by rw [hsc]; exact hc₃) (by rw [hsc]; exact hpost)

/-- **The call-in bridge, for bodies that return in the memory they
start in** (`BodyRetOK.bodyOK`). -/
theorem cImplements_of_exec_ret {spec : CallSpec} {sym : Sym} {u : Nat} {d : FunctionDecl} {body : FunctionBody}
    {n : Nat} (hdefs : L.funDefs sym = [(u, d, body)])
    (hcov : DefCovered L.target (L.comps u) (L.enums u) d.type body = true) (hvol : hasVolParam body = false)
    (hf : RetFacts L (Act.start u d body) n) (hB : BodyRetOK L E spec u d body n) :
    CImplements L E sym spec :=
  cImplements_of_exec hdefs hcov hvol hf hB.bodyOK

end VerifiedCC.Logic.CallIn
