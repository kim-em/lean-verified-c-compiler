/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.C.WritableTactics
import VerifiedCC.C.SemTestsCallSpecBase
import VerifiedCC.C.SemTestsCallSpecCbTactics
import VerifiedCC.C.RevealSharedFacts

/-!
# Tests of the function specifications with callbacks (#239)

More tests of `C.CallInTotal` (`VerifiedCCSpec/C/CallSpec.lean`) and of
the environment-progress premise (`VerifiedCCSpec/Sem/Progress.lean`),
with callbacks and environment turns:

* undefined behaviour at entry: `k_entry_unsafe` (the parameter of
  `int k(int x)` cannot be placed: `Step.callInUB`, `CallInTotal.safe`
  at the empty invocation trace);
* a totally correct call with a callback: `pq_nested` (`p` returns 7
  after its `asm` block calls `q` back, which returns 8). Its
  specification holds only of `p`'s own return (`CallInTotal.ret`'s
  `invDepth` premise, on the executions `pq_runs` shows exist), of the
  block's `exit` (`pq_exits`) and traps (at either turn; `pq_traps`
  witnesses the first) with the call's
  entry (the trace before it, its operations and the memory before them)
  and the invocation's
  trace (`CallInTotal.halt`, `CallInTotal.trap`); and the block may idle
  for ever (`pqIdle`, the suffix, from the block's first turn, of an
  execution started at the entry; `idle_excused` shows it has no
  progress, and `pq_no_div` proves `CallInTotal.total` from the entry);
* an invariant kept by the invocation: `pq_keeps` (`dBlk`'s byte stays
  0 at `p`'s yields and return; a later top-level call, whose entry
  operations (the environment's) write it before `p` yields,
  `pq_later_breaks`, is outside the invocation:
  `KeepsInv.yield`'s `InCall` premise);
* undefined behaviour inside a callback: `pqN_unsafe` (`q` is
  `_Noreturn`);
* the entry that `ends` and `trap` receive has the memory before the
  call's operations: `pqW_ends_before_ops`, `pqW_trap_before_ops` (a
  later call of `p` writes `dBlk`'s byte in its entry operations, and
  its block's `exit` and trap see the byte as before the write);
* the environment's placement failure during an external call:
  `ep_nested` (a call in while `g` is pending, whose read cannot place
  the object a shared pointer fragment points to, `ep_step`, is excused
  by `CallInTotal.safe`'s `EnvPlaceStep`);
* executions with environment turns: `w_loops_rejected` (fresh
  operations at a reused depth are not excused), `idle_excused` and
  `cb_forever_excused` (one operation idling, or calling back, for ever
  is), `g_cb_progress` (a callback looping in the units is not) and
  `p_cb_excused` (a callback waiting for ever in a deeper operation is).

It imports only the shared fixtures (`SemTestsCallSpecBase`), not
`SemTestsCallSpec`, whose proof of `h` (`h_total`) a mutation of these
statements may break first, nor the proofs that the semantics keeps the
baseline invariant (docs/design/MUTATIONS.md, *Milestone 14: function
specifications*). The step lemmas (`stepRetN`, `stepSrcN`, `stepValN`,
`stepOutN`), the invariant-preserving memory lemmas (`expose_ints`,
`revealMore_placed`) and the callback fixtures (`LPQ`, `pqMem`, `cbE`,
`PQ`) are meant for reuse.
-/

namespace VerifiedCC.C.SemTestsCallSpecCb

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.Sem
open VerifiedCC.C.SemTests VerifiedCC.C.SemTestsR1 VerifiedCC.C.SemTestsR2 VerifiedCC.C.SemTestsCallSpec

/-- A memory whose blocks all have addresses has its shared bytes' dead
fragments resolved. -/
private theorem sharedResolved_of_placed {m : Mem} (h : m.AllPlaced) : m.SharedResolved :=
  fun _ _ b _ _ blk _ hb => h b blk hb

/-! ### Undefined behaviour at entry

`int k(int x) { return 7; }`, called in a memory in which no placement
exists (a private block as large as the address space), so its parameter
cannot be allocated: the call in is undefined (`Step.callInUB`). -/

/-- A private block as large as the address space, unplaced. -/
def bigBlk : Block := blk0 (fxBytes Mem.addrBound) Mem.addrBound 1 (.object true) .unit none false

/-- No placement exists of a memory holding `bigBlk`. -/
theorem no_consistent_big {m : Mem} {b : BlockId} (hb : m.blocks b = some bigBlk) (pl : BlockId → Nat) :
    ¬ m.Consistent pl := by
  intro hc
  obtain ⟨-, -, ⟨-, hf, -⟩, -⟩ := hc.1 b bigBlk hb
  simp only [bigBlk, blk0] at hf
  omega

def kParam : Param := ⟨{ name := "x", type := intTy, align := 4, loc := default }, intTy, false, none⟩

def kBody : FunctionBody := { params := #[kParam], locals := #[], knr := false, body := .ret (some (ex (.intConst 7))) }

def kF : FunctionDecl := { fd "k" .external .external (some kBody) with type := .mk intTy [intTy] false true }

def LK : Linked := { LH with units := [{ unitH with functions := #[kF] }] }

/-- `k`'s block at 64 and `bigBlk`. -/
def kMem : Mem :=
  { blocks := fun b => if b = 0 then some (blk0 .untyped 1 1 (.function (some 0) "k") .unit (some 64) true)
      else if b = 1 then some bigBlk else none,
    next := 2, clock := 1, retMasks := [], handoffViews := [], vaSlots := fun _ _ => none, vaLive := fun _ _ => false, ambRep := id }

/-- `k`'s parameter has no binding in `kMem`. -/
theorem k_no_bind {a vs a' m₃ bs} : ¬ BindParams LK a kMem kBody.params.toList vs a' m₃ bs := by
  intro h
  cases h with
  | cons _ _ hpl _ _ =>
    obtain ⟨pl, hc⟩ := hpl
    exact no_consistent_big (b := 1) (by simp [Mem.alloc, Mem.update, kMem]) pl hc
  | consFlt _ _ hpl _ _ _ =>
    obtain ⟨pl, hc⟩ := hpl
    exact no_consistent_big (b := 1) (by simp [Mem.alloc, Mem.update, kMem]) pl hc
  | consAgg _ _ _ _ hpl _ _ _ =>
    obtain ⟨pl, hc⟩ := hpl
    exact no_consistent_big (b := 1) (by simp [Mem.alloc, Mem.update, kMem]) pl hc

/-- The call in of `k` at 64 with 7: undefined at once. -/
theorem k_entry_step : (openLTS LK EnvSpec.any).step (.wait [] kMem, []) (some (.callIn 64 [.mk 32 7] [] 0 0))
    (.wrong, [.callIn 64 [.mk 32 7] [] 0 0]) :=
  ⟨Step.callInUB trivial ⟨0, _, "k", rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ (by decide +kernel) .nil
    (.scalar rfl (.cons (OfAbi.int (k := .int) (n := 4) (v := 7) (by decide) rfl rfl) .nil)) (fun ⟨_, _, _, _, _, hr, h⟩ => by cases hr; exact k_no_bind h)
    (Mem.not_envMeets_zero _ _), rfl⟩

theorem k_entry_ub : Star (openLTS LK EnvSpec.any) (.wait [] kMem, []) [.callIn 64 [.mk 32 7] [] 0 0]
    (.wrong, [.callIn 64 [.mk 32 7] [] 0 0]) := by
  simpa using Star.step k_entry_step (.refl _)

/-- **Undefined behaviour at entry is rejected** (`CallInTotal.safe`, at
the empty invocation trace): `anySpec` accepts every return, process end
and trap, and this run (`k_entry_ub`) violates `safe`. -/
theorem k_entry_unsafe : ¬ CallInTotal LK EnvSpec.any anySpec [] kMem [] 64 [.mk 32 7] [] 0 0 := fun hT => by
  obtain ⟨_, _, _, _, -, hl, ho, hf, -⟩ :=
    hT.safe [] _ _ _ (.refl _) k_entry_step ⟨[], rfl, by simp [InCall, invDepth]⟩ trivial
  cases hl; cases ho; cases hf

/-- `kMem` with a live announced buffer at `0x7f00` (block 2), inside
the call's stack `[0x7000, 0x8000)`: #645 PR C2a. -/
def kBuf : Block :=
  { size := 16, align := 1, contents := fun _ => .undef, alive := true, addr := some 0x7f00, exposed := true,
    born := 0, died := none, shared := true, owner := .envHeap, kind := .object true, ty := .unknown }

def kBufMem : Mem :=
  { kMem with blocks := fun b => if b = 2 then some kBuf else kMem.blocks b, next := 3 }

theorem kBufMem_meets : kBufMem.EnvMeets 0x7000 0x8000 :=
  ⟨2, _, _, rfl, rfl, rfl, rfl, by decide, by decide, by decide, by decide⟩

/-- **With the buffer in its stack, the same well-shaped call of `k`,
whose parameter has no binding, is only the environment's violation**:
the overlap is judged before the entry's undefined behaviour
(`Step.callInUB` takes the overlap's negation). -/
theorem k_overlap_only_envWrong :
    Step LK EnvSpec.any [] (.wait [] kBufMem) (some (.callIn 64 [.mk 32 7] [] 0x7000 0x8000)) .envWrong ∧
      ∀ s, Step LK EnvSpec.any [] (.wait [] kBufMem) (some (.callIn 64 [.mk 32 7] [] 0x7000 0x8000)) s →
        s = .envWrong := by
  refine ⟨.envBad (.inr ⟨_, .nil, .inr ⟨0, kF, kBody, ⟨0, _, "k", rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
      by decide +kernel, rfl⟩, .inr (.inr (.inr kBufMem_meets))⟩), fun s h => ?_⟩
  cases h
  all_goals try rfl
  case envPlaceUB => rename_i hf _ he _ _; simp only [envRespOps, Option.some.injEq] at he; subst he; cases hf
  case callIn => rename_i hops hbr _; cases hops; exact absurd kBufMem_meets hbr
  case callInVol => rename_i hops hbr _; cases hops; exact absurd kBufMem_meets hbr
  case callInUB => rename_i hops hbr _; cases hops; exact absurd kBufMem_meets hbr

/-! ### Generic step lemmas

The steps of `return n;` for an `int` constant `n`, in any link,
continuation and stack, up to the return's value (`stepRetN`,
`stepSrcN`, `stepValN`: each has one step, to the next state), and the
return of that value to the environment (`stepOutN`: from a stack with
no internal frame on top, in a link for the x86-64 target, from a
function that returns `int` and is not `_Noreturn`, given that the
sharing closure has an outcome). -/

/-- Undefined behaviour, a contract violation, the end of the process or
a trap: states with no step (not every state with no step is one). -/
def Dead : State → Prop
  | .wrong | .envWrong | .trapped | .halted | .refused => True
  | _ => False

theorem dead_no_step {L E log s l s'} (hd : Dead s) (h : Step L E log s l s') : False := by
  cases s <;> simp only [Dead] at hd <;> cases h

theorem dead_star {L E} {c t c'} (h : Star (openLTS L E) c t c') (hd : Dead c.1) : t = [] ∧ c' = c := by
  cases h with
  | refl => exact ⟨rfl, rfl⟩
  | step h' _ => exact (dead_no_step hd h'.1).elim

/-- A contract violation, the end of the process or a trap: `Dead`
without undefined behaviour. -/
def Ended : State → Prop
  | .envWrong | .trapped | .halted => True
  | _ => False

theorem ended_dead {s} (h : Ended s) : Dead s := by
  cases s <;> simp_all [Ended, Dead]

theorem ended_not_stuck {L E} {c : State × List Event} (h : Ended c.1) : ¬ (openLTS L E).Stuck c := by
  obtain ⟨s, l⟩ := c
  cases s <;> simp_all [Ended, LTS.Stuck, openLTS]

theorem openLTS_ub {L E} {c : State × List Event} (h : (openLTS L E).ub c) : c.1 = .wrong := by
  obtain ⟨s, l⟩ := c
  cases s <;> simp_all [openLTS]

theorem stepRetN {L E log} {n : Int} {k a stk m l s'}
    (h : Step L E log (.stmt (.ret (some (ex (.intConst n)))) k a stk m) l s') :
    l = none ∧ s' = .expr (.src (ex (.intConst n))) .ret k a stk m := by
  cases h
  all_goals first | exact ⟨rfl, rfl⟩ | skip

theorem noRedN {X m} {n : Int} (h : ¬∃ r' m', Red X (.src (ex (.intConst n))) m r' m') : False := h ⟨_, _, .intConst⟩

theorem accessed_srcN {n : Int} : accessed (.src (ex (.intConst n))) = none := rfl
theorem bfAccessed_srcN {n : Int} : bfAccessed (.src (ex (.intConst n))) = none := rfl
theorem vaAccessed_srcN {n : Int} : vaAccessed (.src (ex (.intConst n))) = [] := rfl

theorem stepSrcN {L E log} {n : Int} {k a stk m l s'}
    (h : Step L E log (.expr (.src (ex (.intConst n))) .ret k a stk m) l s') :
    l = none ∧ s' = .expr (.val (.int n) []) .ret k a stk m := by
  cases h
  step_inv
  all_goals first
    | exact ⟨rfl, rfl⟩
    | exact ⟨trivial, rfl⟩
    | exact (noRedN (by assumption)).elim
    | (exfalso; simp_all [accessed_srcN, bfAccessed_srcN, vaAccessed_srcN]; done)
    | (exfalso; simp_all [kidsOf, vmKids]; done)

theorem stepValN {L E log} {n : Int} {k a stk m l s'}
    (h : Step L E log (.expr (.val (.int n) []) .ret k a stk m) l s') :
    l = none ∧ s' = .ret (.int n) k a stk m := by
  cases h
  all_goals try unfold ExprConflict at *
  all_goals try simp only [plugRed_val, plugRet_val, plug_val] at *
  all_goals cases_heads [Plug2, Exists, And, Eq]
  all_goals cases_heads [Plug, Red, RedUB, VolStep, AtomicStep, AtomicVolStep, VolRMW, VolRMWRedex, AtomicRedex, VolRedex, AtomicUBSome, CallStep, BFRedex]
  all_goals first
    | exact ⟨rfl, rfl⟩
    | exact ⟨trivial, rfl⟩
    | exact ⟨trivial, trivial⟩
    | (exfalso; simp_all [RedInSlice, NullptrRedex, accessed, vaAccessed])

/-- An `int` function's return value, as an ABI value. -/
theorem toAbiRet_int {L : Linked} {cs es m m₁ r} {n : Int} (hT : L.target = T)
    (h : ToAbiRet L cs es m (.int .int) (.int n) m₁ r) : m₁ = m ∧ r = some (.mk 32 (BitVec.ofInt 32 n)) := by
  cases h with
  | val h =>
    cases h with
    | int hn =>
      rw [hT] at hn
      have : ∀ es, scalarSize T es (.int .int) = some 4 := fun _ => rfl
      rw [this] at hn; cases hn
      exact ⟨rfl, rfl⟩

/-- A return of an `int` to the environment (no internal frame on top:
`Step.retInternal` resumes a C caller instead), from a function declared
to return `int` and not `_Noreturn`, for the x86-64 target: an inversion
of a given step (its event, waiting state and snapshot), given that
the sharing closure has an outcome once the callee's scopes are freed
(`hx`; without one the return is `Step.retOutShareUB`), and that each
such outcome has its shared dead fragments resolved (`hres`; then
`Mem.RevealShared` leaves it unchanged, and `Step.retOutRefused` cannot
apply). -/
theorem stepOutN {L E log} {n : Int} {k a stk m l s'} (hs : CallerStack stk) (hT : L.target = T)
    (hty : a.fn.type.ret.ty.nonAtomic = .int .int) (hnr : ¬ L.NoreturnFn a.fn) (hd : a.resDest = none)
    (hx : ∃ m₃, (m.freeAll k.scopes).ExposeClosure [.int n] m₃)
    (hres : ∀ m₃, (m.freeAll k.scopes).ExposeClosure [.int n] m₃ → m₃.SharedResolved)
    (h : Step L E log (.ret (.int n) k a stk m) l s') :
    ∃ sn, l = some (.retOut (some (.mk 32 (BitVec.ofInt 32 n))) sn) ∧
      ∃ m₃, s' = .wait (recordEv stk (.retOut (some (.mk 32 (BitVec.ofInt 32 n))) (Snapshot.restrict sn m₃.sharedMask)))
          m₃.recordRet ∧
        (m.freeAll k.scopes).ExposeClosure [.int n] m₃ ∧ m₃.SnapOK sn := by
  have hv : ToAbiRet L (L.comps a.unit) (L.enums a.unit) m a.fn.type.ret.ty.nonAtomic (.int n) m
      (some (.mk 32 (BitVec.ofInt 32 n))) := by
    rw [hty]; exact .val (.int (by rw [hT]; rfl : scalarSize L.target (L.enums a.unit) (.int .int) = some 4))
  cases h
  all_goals try (simp [CallerStack] at hs; done)
  case retOut =>
    have h₂ := ‹ToAbiRet _ _ _ _ _ _ _ _›
    rw [hty] at h₂
    obtain ⟨rfl, rfl⟩ := toAbiRet_int hT h₂
    have h₁ : Mem.ExposeClosure [.int n] _ _ := ‹_›
    obtain rfl := (‹Mem.RevealShared _ _›).eq_of_resolved (hres _ h₁)
    exact ⟨_, rfl, _, rfl, h₁, ‹_›⟩
  case retOutRefused =>
    obtain ⟨m₃, hx'⟩ := hx
    rename_i hn
    exact absurd ⟨_, _, _, _, hv, hx', Mem.revealShared_self (hres _ hx')⟩ hn
  case retOutMem | retOutMemShareUB | retOutMemRefused => exact nomatch ‹Val.int _ = Val.agg _›
  case retOutMemGone => exact nomatch hd.symm.trans ‹a.resDest = some _›
  case retOutUB h => exact absurd ⟨_, _, _, ToAbiRet.withAddrs_none hv⟩ h
  case retNoreturnUB h => exact absurd h hnr
  case retOutShareUB h =>
    obtain ⟨m₃, hx⟩ := hx
    exact absurd ⟨_, _, _, _, ToAbiRet.withAddrs_none hv, hx⟩ h

/-- The environment reaches through no root that is an integer. -/
theorem reach_ints {m b} {roots : List Val} (hr : ∀ v ∈ roots, ∃ n, v = .int n) (h : Mem.Reachable m roots b) :
    Mem.Reachable m [] b := by
  obtain ⟨ha, h | ⟨v, hv, hr'⟩ | h⟩ := h
  · exact ⟨ha, .inl h⟩
  · obtain ⟨n, rfl⟩ := hr v hv; exact absurd hr' (by simp [Mem.ValReach])
  · exact ⟨ha, .inr (.inr h)⟩

/-- A return of an integer, or a block without operands, shares nothing
new in a memory that keeps the baseline invariant. -/
theorem expose_ints {m m₃} {roots : List Val} (hr : ∀ v ∈ roots, ∃ n, v = .int n) (hi : Mem.EnvClosed m)
    (h : Mem.ExposeClosure roots m m₃) : m₃ = m := by
  cases h with
  | done _ => rfl
  | step hs _ =>
    obtain ⟨hr', hb, hsh⟩ := hs
    rw [hi _ _ (reach_ints hr hr') hb] at hsh; cases hsh

theorem expose_ints_done {m} {roots : List Val} (hr : ∀ v ∈ roots, ∃ n, v = .int n) (hi : Mem.EnvClosed m) :
    Mem.ExposeClosure roots m m :=
  .done fun b blk h hb => hi b blk (reach_ints hr h) hb

/-- Once every block, live or dead, has a recorded address
(`AllPlaced`), revealing more changes nothing. -/
theorem revealMore_placed {m m₀} (hp : m.AllPlaced) (h : Mem.RevealMore m m₀) : m₀ = m := by
  induction h with
  | refl => rfl
  | step hr _ ih =>
    cases hr with
    | known => exact ih hp
    | fresh hb _ hn => have := hp _ _ hb; simp [hn] at this
  | dead hr _ ih =>
    cases hr with
    | fresh hb _ hn _ => have := hp _ _ hb; simp [hn] at this
    | _ => exact ih hp

/-! ### A nested callback

`int p() { asm ("nop"); return 7; }` and `int q() { return 8; }`, both
shared. During `p`'s block the environment (the block's contract, not
the `nop` template, which the model leaves to the environment) calls `q`
back, which returns 8, and then ends the block, and `p` returns 7. Of the block's labelled
responses, the environment `cbE` allows only those, and an `exit` before
the callback (its response check sees what has happened during the
block); the block may also idle or trap. `p` is called after `pqLog`,
with the operations `pqOps`. -/

def eight : AbiVal := .mk 32 8

def pStmts : List Stmt := [.asm nopInfo #[] #[], .ret (some (ex (.intConst 7)))]

def pBody : FunctionBody := { params := #[], locals := #[], knr := false, body := .block #[] pStmts.toArray }

def pF : FunctionDecl := { fd "p" .external .external (some pBody) with type := .mk intTy [] false false }

def qBody : FunctionBody := { params := #[], locals := #[], knr := false, body := .ret (some (ex (.intConst 8))) }

def qF : FunctionDecl := { fd "q" .external .external (some qBody) with type := .mk intTy [] false false }

def LPQ : Linked := { LH with units := [{ unitH with functions := #[pF, qF] }] }

def pAct : Act := Act.start 0 pF pBody
def qAct : Act := Act.start 0 qF qBody

/-- A shared, writable byte at 96, holding 0. -/
def dBlk : Block := blk0 fxChar 1 1 (.object true) .unit (some 96) true

/-- `p`'s block at 64 and `q`'s at 80, both shared, and `dBlk`; with the
mask of `pqLog`'s return (`Mem.retMasks`): `dBlk`'s byte, the one shared
object byte (`pqMem_mask`). -/
def pqMem : Mem :=
  { blocks := fun b => if b = 0 then some (blk0 .untyped 1 1 (.function (some 0) "p") .unit (some 64) true)
      else if b = 1 then some (blk0 .untyped 1 1 (.function (some 0) "q") .unit (some 80) true)
      else if b = 2 then some dBlk else none,
    next := 3, clock := 1, retMasks := [fun a => a = 96], vaSlots := fun _ _ => none, vaLive := fun _ _ => false,
    ambRep := id, handoffViews := [] }

theorem pqMem_block {b : BlockId} {blk : Block} (h : pqMem.blocks b = some blk) :
    (b = 0 ∧ blk = blk0 .untyped 1 1 (.function (some 0) "p") .unit (some 64) true) ∨
      (b = 1 ∧ blk = blk0 .untyped 1 1 (.function (some 0) "q") .unit (some 80) true) ∨ (b = 2 ∧ blk = dBlk) := by
  by_cases h0 : b = 0
  · subst h0; simp [pqMem] at h; exact .inl ⟨rfl, h.symm⟩
  · by_cases h1 : b = 1
    · subst h1; simp [pqMem] at h; exact .inr (.inl ⟨rfl, h.symm⟩)
    · by_cases h2 : b = 2
      · subst h2; simp [pqMem] at h; exact .inr (.inr ⟨rfl, h.symm⟩)
      · simp [pqMem, h0, h1, h2] at h

theorem pqMem_closed : Mem.EnvClosed pqMem := fun _ _ _ hb => by
  rcases pqMem_block hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl

theorem pqMem_placed : pqMem.AllPlaced := fun _ _ hb => by
  rcases pqMem_block hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl

/-- Every block of `pqMem` has an address, so its shared bytes' dead
fragments are resolved. -/
theorem pqMem_resolved : pqMem.SharedResolved := sharedResolved_of_placed pqMem_placed

/-- A snapshot of `pqMem`: its only shared object is `dBlk`, at 96. -/
def snP : Snapshot := fun a => if a = 96 then some 0 else none

theorem snP_ok : pqMem.SnapOK snP := by
  rintro a b blk base ⟨hb, -, ho, -, hp, h1, h2⟩
  rcases pqMem_block hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · cases ho
  · cases ho
  · cases hp
    have : a = 96 := by simp [dBlk, blk0] at h2; omega
    subst this
    exact ⟨0, rfl, fun w hw => by cases hw; rfl⟩

/-- `pqMem` shares one object byte, at 96: its return mask. -/
theorem pqMem_mask : pqMem.sharedMask = fun a => a = 96 := by
  funext a
  apply propext
  constructor
  · rintro ⟨b, blk, base, hb, -, ho, -, hp, h1, h2⟩
    rcases pqMem_block hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · cases ho
    · cases ho
    · cases hp; simp [dBlk, blk0] at h2; omega
  · rintro rfl; exact ⟨2, dBlk, 96, rfl, rfl, rfl, rfl, rfl, Nat.le_refl _, by simp [dBlk, blk0]⟩

/-- `snP` holds only the shared byte, so the mask keeps it. -/
theorem snP_restrict : Snapshot.restrict snP (fun a => a = 96) = snP := by
  funext a
  by_cases h : a = 96 <;> simp [Snapshot.restrict, snP, h]

theorem pq_target {fa u d body} (h : CallInTarget LPQ pqMem fa u d body) :
    (fa = 64 ∧ u = 0 ∧ d = pF ∧ body = pBody) ∨ (fa = 80 ∧ u = 0 ∧ d = qF ∧ body = qBody) := by
  obtain ⟨b, blk, f, hb, -, -, ha, hk, hdef, -⟩ := h
  rcases pqMem_block hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · cases hk; cases ha
    have h' : LPQ.funDefIn 0 "p" = some (pF, pBody) := rfl
    rw [h'] at hdef; cases hdef; exact .inl ⟨rfl, rfl, rfl, rfl⟩
  · cases hk; cases ha
    have h' : LPQ.funDefIn 0 "q" = some (qF, qBody) := rfl
    rw [h'] at hdef; cases hdef; exact .inr ⟨rfl, rfl, rfl, rfl⟩
  · cases hk

/-- The contract of the block. The labelled responses it admits: a
callback of `q` or an `exit` with status 0 first, and the block's end
once `q` has returned 8. Another response is not admitted; whether it
is a violation (`AsmViolation`, `EnvViolation`) or has no step is decided
by those rules' own checks. Its silent ones, which `allowed` does not check, stay
possible: idling (`Step.asmIdle`) and a trap (`Step.asmTrap`, which the
default `trap` allows). -/
def cbAsm : AsmContract where
  allowed _ _ hist ev := (hist = [] ∧ ev = .callIn 80 [] [] 0 0) ∨
    ((∃ sn, hist = [.callIn 80 [] [] 0 0, .retOut (some eight) sn]) ∧ ev = .asmRet [] [] none) ∨
    (hist = [] ∧ ev = .exit 0 [])

def cbE : EnvSpec := { asm := fun _ => cbAsm }

/-- The continuations of `p`'s activation: `K0` closes the function
body's block and ends the activation; `KA`, after the `asm` statement,
still has `return 7;` in that block; `KR`, after `return 7;` has
started, has no statement left in it. -/
def K0 : Cont := .endBlock [] .stop
def KA : Cont := .seq [.ret (some (ex (.intConst 7)))] (.endBlock [] K0)
def KR : Cont := .seq [] (.endBlock [] K0)

/-- `p`'s block, with what has happened during it. -/
def pFr (hist : List Event) : Frame := .asm nopInfo [] hist [] [] KA pAct

def aEv : Event := .asm nopInfo []
def cEv : Event := .callIn 80 [] [] 0 0

/-- The invocation's trace before `p`'s own return, `q`'s return having
carried the snapshot `sn`. -/
def T4 (w : Nat × Nat) (sn : Snapshot) : List Event := [aEv, .callIn 80 [] [] w.1 w.2, .retOut (some eight) sn, .asmRet [] [] none]

/-- The trace before the call: a call of `q` at the top level, which
returned 8. -/
def pqLog : List Event := [cEv, .retOut (some eight) snP]

/-- The operations of the call in: a byte of output. -/
def pqOps : List EnvOp := [.output 1 5]

theorem pqOps_mem {A m₁} (h : pqMem.EnvOps A pqOps m₁) : m₁ = pqMem := by
  cases h with
  | output h => cases h; rfl

/-- The terminal outcomes the call admits before `p` returns, with the
invocation's trace: a contract violation anywhere, a trap at either of
the block's turns, an `exit` at its first. -/
def EndOK : State → List Event → Prop
  | .envWrong, _ => True
  | .trapped, t => t = [aEv] ∨ ∃ (w : Nat × Nat) (sn : Snapshot), t = [aEv, .callIn 80 [] [] w.1 w.2, .retOut (some eight) sn]
  | .halted, t => t = [aEv, .exit 0 []]
  | _, _ => False

theorem endOK_ended {s t} (h : EndOK s t) : Ended s := by
  cases s <;> simp_all [EndOK, Ended]

/-- The states of the call of `p` at 64 from `(.wait [] pqMem, _)`, in
order (the index), with the invocation's trace so far, up to `p`'s
return. -/
inductive PQ : Nat → State → List Event → Prop
  | p0 : PQ 0 (.stmt pBody.body K0 pAct [] pqMem) []
  | p1 : PQ 1 (.stmt .null (.seq pStmts (.endBlock [] K0)) pAct [] pqMem) []
  | p2 : PQ 2 (.stmt (.asm nopInfo #[] #[]) KA pAct [] pqMem) []
  | w1 : PQ 3 (.wait [pFr []] pqMem.pushView) [aEv]
  | q0 {w : Nat × Nat} : PQ 4 (.stmt qBody.body K0 qAct [pFr [.callIn 80 [] [] w.1 w.2]] pqMem.pushView) [aEv, .callIn 80 [] [] w.1 w.2]
  | q1 {w : Nat × Nat} : PQ 5 (.expr (.src (ex (.intConst 8))) .ret K0 qAct [pFr [.callIn 80 [] [] w.1 w.2]] pqMem.pushView) [aEv, .callIn 80 [] [] w.1 w.2]
  | q2 {w : Nat × Nat} : PQ 6 (.expr (.val (.int 8) []) .ret K0 qAct [pFr [.callIn 80 [] [] w.1 w.2]] pqMem.pushView) [aEv, .callIn 80 [] [] w.1 w.2]
  | q3 {w : Nat × Nat} : PQ 7 (.ret (.int 8) K0 qAct [pFr [.callIn 80 [] [] w.1 w.2]] pqMem.pushView) [aEv, .callIn 80 [] [] w.1 w.2]
  | w2 {w : Nat × Nat} {sn} : PQ 8 (.wait [pFr [.callIn 80 [] [] w.1 w.2, .retOut (some eight) (Snapshot.restrict sn pqMem.sharedMask)]]
      pqMem.pushView.recordRet) [aEv, .callIn 80 [] [] w.1 w.2, .retOut (some eight) sn]
  | p3 {w : Nat × Nat} {sn} : PQ 9 (.stmt .null KA pAct [] pqMem.pushView.recordRet.popView) (T4 w sn)
  | p4 {w : Nat × Nat} {sn} : PQ 10 (.stmt (.ret (some (ex (.intConst 7)))) KR pAct [] pqMem.pushView.recordRet.popView) (T4 w sn)
  | p5 {w : Nat × Nat} {sn} : PQ 11 (.expr (.src (ex (.intConst 7))) .ret KR pAct [] pqMem.pushView.recordRet.popView) (T4 w sn)
  | p6 {w : Nat × Nat} {sn} : PQ 12 (.expr (.val (.int 7) []) .ret KR pAct [] pqMem.pushView.recordRet.popView) (T4 w sn)
  | p7 {w : Nat × Nat} {sn} : PQ 13 (.ret (.int 7) KR pAct [] pqMem.pushView.recordRet.popView) (T4 w sn)

abbrev SPQ := openLTS LPQ cbE

theorem asmMemory_nop : asmMemory nopInfo = true := by decide

theorem pF_returns : ¬ LPQ.NoreturnFn pF := by
  rintro (h | ⟨-, d, hd, h⟩)
  · cases h
  · rw [(rfl : LPQ.funDecls ⟨none, pF.symbol⟩ = [(0, pF)])] at hd
    obtain rfl := List.mem_singleton.mp hd; cases h

theorem qF_returns : ¬ LPQ.NoreturnFn qF := by
  rintro (h | ⟨-, d, hd, h⟩)
  · cases h
  · rw [(rfl : LPQ.funDecls ⟨none, qF.symbol⟩ = [(0, qF)])] at hd
    obtain rfl := List.mem_singleton.mp hd; cases h

/-- Each step of the call takes the next state, with its event, or is
the block's idling (`Step.asmIdle`), or ends the execution without
undefined behaviour (`EndOK`), or is `p`'s own return of 7. -/
theorem pq_step {log r s t l s'} (hr : PQ r s t) (h : Step LPQ cbE log s l s') :
    PQ (r + 1) s' (t ++ l.toList) ∨ (s' = s ∧ l = none ∧ s.IsWait ∧ s.depth = 1) ∨ EndOK s' (t ++ l.toList) ∨
      (∃ w sn sn', t = T4 w sn ∧ l = some (.retOut (some seven) sn') ∧ s' = .wait [] pqMem.pushView.recordRet.popView.recordRet) := by
  cases hr
  case p0 =>
    cases h
    all_goals first | (refine .inr (.inr (.inl ?_)); simp [EndOK]; done) | skip
    case block ha => cases ha; exact .inl .p1
    case blockUB => neg_hyp ⟨_, _, _, .nil⟩
  case p1 =>
    cases h
    all_goals first | (refine .inr (.inr (.inl ?_)); simp [EndOK]; done) | skip
    case nullSeq => exact .inl .p2
  case p2 =>
    cases h
    all_goals first | (refine .inr (.inr (.inl ?_)); simp [EndOK]; done) | skip
    case asmS0 =>
      obtain rfl := revealMore_placed pqMem_placed ‹Mem.RevealMore _ _›
      have hsh := ‹AsmShare _ _ _ _›
      rw [asmMemory_nop] at hsh
      cases hsh with
      | memory hx => obtain rfl := expose_ints (by simp) pqMem_closed hx; exact .inl .w1
    case asmS => simp at *
    case asmS0PlaceUB => neg_hyp ⟨pqMem, .refl, pqMem_placed⟩
    case asmS0UB =>
      obtain rfl := revealMore_placed pqMem_placed ‹Mem.RevealMore _ _›
      neg_hyp ⟨pqMem, asmMemory_nop ▸ .memory (expose_ints_done (by simp) pqMem_closed), trivial⟩
  case w1 =>
    cases h
    all_goals first | (refine .inr (.inr (.inl ?_)); simp [EndOK]; done) | skip
    case callIn =>
      obtain ⟨⟨h1, h2⟩ | ⟨⟨_, h1⟩, -⟩ | ⟨-, h2⟩, -⟩ := ‹ContractOK LPQ cbE _ _ _ _›
      · cases h2; cases ‹Mem.EnvOps _ _ _ _›
        rcases pq_target ‹CallInTarget _ _ _ _ _ _› with ⟨h, -⟩ | ⟨-, rfl, rfl, rfl⟩
        · cases h
        · rcases ‹InArgs _ _ _ _ _ _ _ _ _› with ⟨-, hl⟩
          cases hl; cases ‹BindRes _ _ _ _ _ _›; cases ‹BindParams _ _ _ _ _ _ _ _›
          exact .inl (.q0 (w := (_, _)))
      · cases h1
      · cases h2
    case callInUB =>
      obtain ⟨⟨h1, h2⟩ | ⟨⟨_, h1⟩, -⟩ | ⟨-, h2⟩, -⟩ := ‹ContractOK LPQ cbE _ _ _ _›
      · cases h2; cases ‹Mem.EnvOps _ _ _ _›
        rcases pq_target ‹CallInTarget _ _ _ _ _ _› with ⟨h, -⟩ | ⟨-, rfl, rfl, rfl⟩
        · cases h
        · rcases ‹InArgs _ _ _ _ _ _ _ _ _› with ⟨-, hl⟩
          cases hl
          neg_hyp ⟨_, _, _, _, _, .none, .nil⟩
      · cases h1
      · cases h2
    case exit =>
      obtain ⟨⟨-, h2⟩ | ⟨⟨_, h1⟩, -⟩ | ⟨-, h2⟩, -⟩ := ‹ContractOK LPQ cbE _ _ _ _›
      · cases h2
      · cases h1
      · cases h2; exact .inr (.inr (.inl rfl))
    case callInVol =>
      obtain ⟨⟨h1, h2⟩ | ⟨⟨_, h1⟩, -⟩ | ⟨-, h2⟩, -⟩ := ‹ContractOK LPQ cbE _ _ _ _›
      · cases h2; cases ‹Mem.EnvOps _ _ _ _›
        rcases pq_target ‹CallInTarget _ _ _ _ _ _› with ⟨-, -, rfl, rfl⟩ | ⟨-, -, rfl, rfl⟩
        all_goals exact absurd ‹hasVolParam _ = true› (by decide)
      · cases h1
      · cases h2
    case asmIdle => exact .inr (.inl ⟨rfl, rfl, trivial, rfl⟩)
    case envPlaceUB => place_ok
    all_goals not_allowed
  case q0 =>
    obtain ⟨rfl, rfl⟩ := stepRetN (n := 8) h; exact .inl .q1
  case q1 =>
    obtain ⟨rfl, rfl⟩ := stepSrcN h; exact .inl .q2
  case q2 =>
    obtain ⟨rfl, rfl⟩ := stepValN h; exact .inl .q3
  case q3 =>
    obtain ⟨_, rfl, m₃, rfl, hx, -⟩ := stepOutN (h := h) (by exact trivial) rfl rfl qF_returns rfl (by exact ⟨_, expose_ints_done (by simp) pqMem_closed.pushView⟩)
      (fun _ hx => by
        obtain rfl := expose_ints (by simp) pqMem_closed.pushView hx; exact sharedResolved_of_placed fun b blk hb => pqMem_placed b blk hb)
    obtain rfl := expose_ints (by simp) pqMem_closed.pushView hx
    exact .inl .w2
  case w2 =>
    cases h
    all_goals first | (refine .inr (.inr (.inl ?_)); simp [EndOK]; done) | skip
    case asmRet =>
      obtain ⟨h1, -⟩ | ⟨-, h2⟩ | ⟨h1, -⟩ := ‹(cbE.asm _).allowed _ _ _ _›
      · cases h1
      · cases h2; cases ‹Mem.AsmOps _ _ _ _ _ _›; cases ‹OfAbiList _ _ _ _ _ _ _ _›; cases ‹AsmStores _ _ _ _ _ _›
        exact .inl .p3
      · cases h1
    case asmIdle => exact .inr (.inl ⟨rfl, rfl, trivial, rfl⟩)
    case envPlaceUB => place_ok
    all_goals first
      | not_allowed
      | (cases ‹_ ∈ ([] : List _)›; done)
      | (obtain ⟨h1, -⟩ | ⟨-, h2⟩ | ⟨h1, -⟩ := ‹(cbE.asm _).allowed _ _ _ _›
         · cases h1
         · cases h2; cases ‹Mem.AsmOps _ _ _ _ _ _›; cases ‹OfAbiList _ _ _ _ _ _ _ _›
           neg_hyp ⟨_, .nil⟩
         · cases h1)
  case p3 =>
    cases h
    all_goals first | (refine .inr (.inr (.inl ?_)); simp [EndOK]; done) | skip
    case nullSeq => exact .inl .p4
  case p4 =>
    obtain ⟨rfl, rfl⟩ := stepRetN (n := 7) h; exact .inl .p5
  case p5 =>
    obtain ⟨rfl, rfl⟩ := stepSrcN h; exact .inl .p6
  case p6 =>
    obtain ⟨rfl, rfl⟩ := stepValN h; exact .inl .p7
  case p7 =>
    obtain ⟨_, rfl, m₃, rfl, hx, -⟩ := stepOutN (h := h) (by exact trivial) rfl rfl pF_returns rfl
      (by exact ⟨_, expose_ints_done (by simp) pqMem_closed.pushView.recordRet.popView⟩)
      (fun _ hx => by
        obtain rfl := expose_ints (by simp) pqMem_closed.pushView.recordRet.popView hx
        exact sharedResolved_of_placed fun b blk hb => pqMem_placed b blk hb)
    obtain rfl := expose_ints (by simp) pqMem_closed.pushView.recordRet.popView hx
    exact .inr (.inr (.inr ⟨_, _, _, rfl, rfl, rfl⟩))

theorem pq_star {c tr c'} (h : Star SPQ c tr c') : ∀ {r t}, PQ r c.1 t →
    (∃ r', PQ r' c'.1 (t ++ tr)) ∨ EndOK c'.1 (t ++ tr) ∨
      ∃ w sn sn' rest c₂, t ++ tr = T4 w sn ++ .retOut (some seven) sn' :: rest ∧ c₂.1 = .wait [] pqMem.pushView.recordRet.popView.recordRet ∧
        Star SPQ c₂ rest c' := by
  induction h with
  | refl => intro r t hr; exact .inl ⟨r, by simpa using hr⟩
  | @step c₁ c₂ c₃ l tr' hst hrest ih =>
    intro r t hr
    rcases pq_step hr hst.1 with h' | ⟨he, rfl, -, -⟩ | h' | ⟨w, sn, sn', rfl, rfl, hs'⟩
    · simpa using ih h'
    · rw [← he] at hr; simpa using ih hr
    · obtain ⟨rfl, rfl⟩ := dead_star hrest (ended_dead (endOK_ended h'))
      exact .inr (.inl (by simpa using h'))
    · exact .inr (.inr ⟨w, sn, sn', tr', c₂, by simp, hs', hrest⟩)

/-- The call in: `p` starts, or the execution ends without undefined
behaviour. -/
theorem pq_entry {log tr c} (h : Star SPQ (.wait [] pqMem, log) (.callIn 64 [] pqOps 0 0 :: tr) c) :
    ∃ c₁, Star SPQ c₁ tr c ∧ (PQ 0 c₁.1 [] ∨ EndOK c₁.1 []) := by
  generalize hc : ((.wait [] pqMem, log) : State × List Event) = c₀ at h
  generalize he : Event.callIn 64 [] pqOps 0 0 :: tr = tr₀ at h
  induction h generalizing log with
  | refl => cases he
  | @step c₁ c₂ c₃ l tr' hst hrest ih =>
    subst hc
    obtain ⟨s₂, l₂⟩ := c₂
    have h1 := hst.1
    cases l with
    | none => cases h1
    | some e =>
      simp only [Option.toList_some, List.singleton_append, List.cons.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      refine ⟨(s₂, l₂), hrest, ?_⟩
      cases h1
      all_goals first | exact .inr trivial | skip
      case callIn =>
        obtain rfl := pqOps_mem ‹Mem.EnvOps _ _ _ _›
        rcases pq_target ‹CallInTarget _ _ _ _ _ _› with ⟨-, rfl, rfl, rfl⟩ | ⟨h, -⟩
        · rcases ‹InArgs _ _ _ _ _ _ _ _ _› with ⟨-, hl⟩
          cases hl; cases ‹BindRes _ _ _ _ _ _›; cases ‹BindParams _ _ _ _ _ _ _ _›
          exact .inl .p0
        · cases h
      case callInUB =>
        obtain rfl := pqOps_mem ‹Mem.EnvOps _ _ _ _›
        rcases pq_target ‹CallInTarget _ _ _ _ _ _› with ⟨-, rfl, rfl, rfl⟩ | ⟨h, -⟩
        · rcases ‹InArgs _ _ _ _ _ _ _ _ _› with ⟨-, hl⟩
          cases hl
          neg_hyp ⟨_, _, _, _, _, .none, .nil⟩
        · cases h
      case callInVol =>
        obtain rfl := pqOps_mem ‹Mem.EnvOps _ _ _ _›
        rcases pq_target ‹CallInTarget _ _ _ _ _ _› with ⟨-, -, rfl, rfl⟩ | ⟨-, -, rfl, rfl⟩
        all_goals exact absurd ‹hasVolParam _ = true› (by decide)
      case envPlaceUB => cases ‹envRespOps _ = some _›; neg_hyp ⟨pqMem, .output .nil⟩

/-- `p`'s specification, called after `pqLog` with `pqOps`: it returns
7, after the callback's events; it ends the process only by the block's
`exit`, and traps only at the block's turns, each with that entry. It
sees the callback's call in with its layout witness erased to 0
(`invView`'s `Event.eraseLog`, #789), whatever the stack top was. -/
def pqSpec : CallSpec where
  pre _ := True
  post _ r _ tr := r = some seven ∧ ∃ sn sn', tr = T4 (0, 0) sn ++ [.retOut (some seven) sn']
  ends e tr := e.log = pqLog ∧ e.ops = pqOps ∧ e.mem = pqMem.sharedView ∧ tr = [aEv, .exit 0 []]
  trap e tr := e.log = pqLog ∧ e.ops = pqOps ∧ e.mem = pqMem.sharedView ∧
    (tr = [aEv] ∨ ∃ sn, tr = [aEv, cEv, .retOut (some eight) sn])

theorem getLast_concat {α} {t l : List α} {x : α} (h : t ++ [x] = l) : t = l.dropLast ∧ l.getLast? = some x := by
  subst h; simp

/-- `pqLog` as the contracts see it (`Mem.histView`): its return's mask
keeps `snP`. -/
theorem pq_histView : pqMem.histView pqLog = pqLog := by
  simp [Mem.histView, pqMem, pqLog, histViewOf, cEv, snP_restrict]

/-- The invocation's trace as `pqSpec` sees it after `pqLog`
(`invView`): `pqLog`'s return takes the first mask, the invocation's
returns the rest. -/
theorem invView_pqLog (ms : List (Nat → Prop)) (t : List Event) :
    invView ms pqLog (.callIn 64 [] pqOps 0 0) t = Event.eraseLog (histViewOf ms.tail t) := by
  cases ms <;> simp [invView, pqLog, histViewOf, cEv]

/-- **A specification sees the invocation's trace erased** (`invView`,
#789): a callback's call in with the low end 8 and the stack top 9,
and a call out with the argument window's end 0x7000, are seen with 0. -/
theorem invView_erased :
    invView [] [] (.callIn 64 [] [] 4 5) [.callIn 80 [] [] 8 9, .extCall "f" [] 0x7000] =
      [.callIn 80 [] [] 0 0, .extCall "f" [] 0] := by
  simp [invView, histViewOf, Event.eraseLog]

/-- The projection keeps the events of `p`'s run, each return's
snapshot restricted (or dropped, `histViewOf`). -/
theorem ret_view (ms : List (Nat → Prop)) (w : Nat × Nat) (sn sn' : Snapshot) :
    ∃ x y, histViewOf ms (T4 w sn ++ [.retOut (some seven) sn']) = T4 w x ++ [.retOut (some seven) y] := by
  rcases ms with _ | ⟨M, _ | ⟨M', ms⟩⟩ <;> simp [histViewOf, T4, aEv, cEv]

theorem trap_view (ms : List (Nat → Prop)) (w : Nat × Nat) (sn : Snapshot) :
    ∃ sn', histViewOf ms [aEv, .callIn 80 [] [] w.1 w.2, .retOut (some eight) sn] =
      [aEv, .callIn 80 [] [] w.1 w.2, .retOut (some eight) sn'] := by
  rcases ms with _ | ⟨M, ms⟩ <;> simp [histViewOf, aEv, cEv]

/-- A return that closes the invocation (the trace before it at depth
0, `invDepth 0 t = some 0`) is `p`'s own: the callback's return of 8 is
inside it, and every later return comes after
`p`'s, which closes the invocation. -/
theorem pq_ret : ∀ t r sn c stk' m', Star SPQ (.wait [] pqMem, pqLog) (.callIn 64 [] pqOps 0 0 :: t ++ [.retOut r sn]) c →
    invDepth 0 t = some 0 → c.1 = .wait stk' m' →
      pqSpec.post ⟨Event.eraseLog (pqMem.histView pqLog), [], pqOps, pqMem.sharedView, pqMem.lastView⟩ r m'.sharedView
        (invView m'.retMasks pqLog (.callIn 64 [] pqOps 0 0) (t ++ [.retOut r sn])) := by
  intro t r sn c stk' m' h hd hc
  obtain ⟨c₁, h1, hp | hdead⟩ := pq_entry h
  · rcases pq_star h1 hp with ⟨r', hq⟩ | hdead | ⟨w₁, sn₁, sn₂, rest, -, hrest, -, -⟩
    · rw [hc] at hq
      generalize hx : [] ++ (t ++ [.retOut r sn]) = x at hq
      simp only [List.nil_append] at hx
      cases hq
      · obtain ⟨-, h2⟩ := getLast_concat hx; simp [aEv] at h2
      · obtain ⟨rfl, -⟩ := getLast_concat hx; simp [invDepth, aEv] at hd
    · rw [hc] at hdead; exact hdead.elim
    · simp only [List.nil_append] at hrest
      rcases List.eq_nil_or_concat rest with rfl | ⟨rest', x, rfl⟩
      · obtain ⟨rfl, h2⟩ := getLast_concat hrest
        simp at h2; obtain ⟨rfl, rfl⟩ := h2
        have ht : (T4 w₁ sn₁ ++ [Event.retOut (some seven) sn₂]).dropLast ++ [Event.retOut (some seven) sn₂] =
            T4 w₁ sn₁ ++ [Event.retOut (some seven) sn₂] := by simp [T4]
        obtain ⟨x, y, hv⟩ := ret_view m'.retMasks.tail w₁ sn₁ sn₂
        exact ⟨rfl, x, y, by rw [ht, invView_pqLog, hv]; simp [T4, Event.eraseLog, aEv]⟩
      · have hrest' : t ++ [.retOut r sn] = (T4 w₁ sn₁ ++ .retOut (some seven) sn₂ :: rest') ++ [x] := by
          simpa using hrest
        obtain ⟨rfl, -⟩ := List.append_inj' hrest' rfl
        simp [T4, invDepth, aEv] at hd
  · obtain ⟨-, rfl⟩ := dead_star h1 (ended_dead (endOK_ended hdead))
    rw [hc] at hdead; exact hdead.elim

/-- The trace `T4 sn ++ [retOut 7 sn'] ++ _` has left the invocation. -/
theorem not_inCall_T4 {w sn sn' rest} : ¬ InCall (T4 w sn ++ .retOut (some seven) sn' :: rest) := by
  simp [InCall, T4, invDepth, aEv]

/-- A process end, or a trap, of the call is one `EndOK` allows. -/
theorem pq_ends {t c} (h : Star SPQ (.wait [] pqMem, pqLog) (.callIn 64 [] pqOps 0 0 :: t) c) (hin : InCall t)
    (hc : c.1 = .halted ∨ c.1 = .trapped) : EndOK c.1 t := by
  obtain ⟨c₁, h1, hp | he⟩ := pq_entry h
  · rcases pq_star h1 hp with ⟨r', hq⟩ | he | ⟨_, _, _, rest, -, hr, -, -⟩
    · rcases hc with hc | hc <;> rw [hc] at hq <;> cases hq
    · simpa using he
    · simp only [List.nil_append] at hr; rw [hr] at hin; exact absurd hin not_inCall_T4
  · obtain ⟨rfl, rfl⟩ := dead_star h1 (ended_dead (endOK_ended he))
    exact he

/-! The run the specification describes, with a call of `q` at the top
level after it: so `pq_ret` is about executions that exist. -/

theorem step_retSome {L E log} {n : Int} {k a stk m} :
    (openLTS L E).step (.stmt (.ret (some (ex (.intConst n)))) k a stk m, log) none
      (.expr (.src (ex (.intConst n))) .ret k a stk m, log) := ⟨Step.retSome, by simp⟩

theorem step_intConst {L E log} {n : Int} {k a stk m} :
    (openLTS L E).step (.expr (.src (ex (.intConst n))) .ret k a stk m, log) none
      (.expr (.val (.int n) []) .ret k a stk m, log) := by
  refine ⟨Step.exprStep ?_ (by simp [PlugRed, RExpr.isBuiltin]; exact .here) .intConst, by simp⟩
  rintro ⟨n, ty, kids, r', e', hp, -⟩
  cases hp

theorem step_retV {L E log} {n : Int} {k a stk m} :
    (openLTS L E).step (.expr (.val (.int n) []) .ret k a stk m, log) none (.ret (.int n) k a stk m, log) :=
  ⟨Step.retV (by simp), by simp⟩

theorem retN_star {L E log} {n : Int} {k a stk m} :
    Star (openLTS L E) (.stmt (.ret (some (ex (.intConst n)))) k a stk m, log) []
      (.ret (.int n) k a stk m, log) := by
  simpa using Star.step step_retSome (Star.step step_intConst (Star.step step_retV (.refl _)))

theorem spq_step {lg s l s'} (h : Step LPQ cbE lg s l s') : SPQ.step (s, lg) l (s', lg ++ l.toList) := ⟨h, rfl⟩

def pqRun : List Event := .callIn 64 [] pqOps 0 0 :: T4 (0, 0) snP ++ [.retOut (some seven) snP]

/-- `p`'s steps to its block. -/
theorem pq_to_block {lg} :
    Star SPQ (.wait [] pqMem, lg) [.callIn 64 [] pqOps 0 0, aEv] (.wait [pFr []] pqMem.pushView, lg ++ [.callIn 64 [] pqOps 0 0, aEv]) := by
  have h1 : ∀ lg, Step LPQ cbE lg (.wait [] pqMem) (some (.callIn 64 [] pqOps 0 0)) (.stmt pBody.body K0 pAct [] pqMem) :=
    fun _ => Step.callIn (rs := []) (bs := []) trivial ⟨0, _, "p", rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ (by decide) (.output .nil) (.scalar rfl .nil)
      .none rfl .nil (Mem.not_envMeets_zero _ _)
  have h2 : ∀ lg, Step LPQ cbE lg (.stmt pBody.body K0 pAct [] pqMem) none
      (.stmt .null (.seq pStmts (.endBlock [] K0)) pAct [] pqMem) := fun _ => Step.block .nil
  have h3 : ∀ lg, Step LPQ cbE lg (.stmt .null (.seq pStmts (.endBlock [] K0)) pAct [] pqMem) none
      (.stmt (.asm nopInfo #[] #[]) KA pAct [] pqMem) := fun _ => Step.nullSeq
  have h4 : ∀ lg, Step LPQ cbE lg (.stmt (.asm nopInfo #[] #[]) KA pAct [] pqMem) (some aEv) (.wait [pFr []] pqMem.pushView) :=
    fun _ => Step.asmS0 rfl .refl pqMem_placed (asmMemory_nop ▸ .memory (expose_ints_done (by simp) pqMem_closed)) trivial
  simpa using Star.step (spq_step (h1 lg)) (Star.step (spq_step (h2 _)) (Star.step (spq_step (h3 _))
    (Star.step (spq_step (h4 _)) (.refl _))))

theorem pq_to_ret :
    Star SPQ (.wait [] pqMem, pqLog) pqRun (.wait [] pqMem.pushView.recordRet.popView.recordRet, pqLog ++ pqRun) := by
  have h5 : ∀ lg, Step LPQ cbE lg (.wait [pFr []] pqMem.pushView) (some cEv) (.stmt qBody.body K0 qAct [pFr [cEv]] pqMem.pushView) :=
    fun _ => Step.callIn (rs := []) (bs := []) ⟨.inl ⟨rfl, rfl⟩, rfl, by simp⟩ ⟨1, _, "q", rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      (by decide) .nil (.scalar rfl .nil) .none rfl .nil (Mem.not_envMeets_zero _ _)
  have h6 : ∀ lg, Step LPQ cbE lg (.ret (.int 8) K0 qAct [pFr [cEv]] pqMem.pushView) (some (.retOut (some eight) snP))
      (.wait [pFr [cEv, .retOut (some eight) (Snapshot.restrict snP pqMem.sharedMask)]] pqMem.pushView.recordRet) :=
    fun _ => Step.retOut (m₃ := pqMem.pushView) (m₄ := pqMem.pushView) (by simp [pFr]) rfl (.val (.int rfl)) (expose_ints_done (by simp) pqMem_closed.pushView) (by exact .done (sharedResolved_of_placed fun b blk hb => pqMem_placed b blk hb)) (by exact snP_ok)
  have h7 : ∀ lg, Step LPQ cbE lg (.wait [pFr [cEv, .retOut (some eight) (Snapshot.restrict snP pqMem.sharedMask)]]
      pqMem.pushView.recordRet) (some (.asmRet [] [] none)) (.stmt .null KA pAct [] pqMem.pushView.recordRet.popView) :=
    fun _ => Step.asmRet (.inr (.inl ⟨⟨_, rfl⟩, rfl⟩)) .nil .nil .nil
  have h8 : ∀ lg, Step LPQ cbE lg (.stmt .null KA pAct [] pqMem.pushView.recordRet.popView) none
      (.stmt (.ret (some (ex (.intConst 7)))) KR pAct [] pqMem.pushView.recordRet.popView) := fun _ => Step.nullSeq
  have h9 : ∀ lg, Step LPQ cbE lg (.ret (.int 7) KR pAct [] pqMem.pushView.recordRet.popView) (some (.retOut (some seven) snP))
      (.wait [] pqMem.pushView.recordRet.popView.recordRet) :=
    fun _ => Step.retOut (by simp) rfl (.val (.int rfl)) (expose_ints_done (by simp) pqMem_closed.pushView.recordRet.popView) (by exact .done (sharedResolved_of_placed fun b blk hb => pqMem_placed b blk hb)) (by exact snP_ok)
  have := Star.trans (pq_to_block (lg := pqLog)) (Star.step (spq_step (h5 _)) (Star.trans retN_star
    (Star.step (spq_step (h6 _)) (Star.step (spq_step (h7 _)) (Star.step (spq_step (h8 _)) (Star.trans retN_star
      (Star.step (spq_step (h9 _)) (.refl _))))))))
  simpa [pqRun, T4, cEv] using this

/-- The run, and then a call of `q` at the top level, which returns 8
after the invocation of `p` has ended. -/
theorem pq_runs :
    Star SPQ (.wait [] pqMem, pqLog) (pqRun ++ [cEv, .retOut (some eight) snP])
      (.wait [] pqMem.pushView.recordRet.popView.recordRet.recordRet, pqLog ++ pqRun ++ [cEv, .retOut (some eight) snP]) := by
  have h1 : ∀ lg, Step LPQ cbE lg (.wait [] pqMem.pushView.recordRet.popView.recordRet) (some cEv)
      (.stmt qBody.body K0 qAct [] pqMem.pushView.recordRet.popView.recordRet) :=
    fun _ => Step.callIn (rs := []) (bs := []) trivial ⟨1, _, "q", rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ (by decide) .nil (.scalar rfl .nil) .none rfl .nil
      (Mem.not_envMeets_zero _ _)
  have h2 : ∀ lg, Step LPQ cbE lg (.ret (.int 8) K0 qAct [] pqMem.pushView.recordRet.popView.recordRet) (some (.retOut (some eight) snP))
      (.wait [] pqMem.pushView.recordRet.popView.recordRet.recordRet) :=
    fun _ => Step.retOut (by simp) rfl (.val (.int rfl)) (expose_ints_done (by simp) pqMem_closed.pushView.recordRet.popView.recordRet)
      (by exact .done (sharedResolved_of_placed fun b blk hb => pqMem_placed b blk hb)) (by exact snP_ok)
  simpa using Star.trans pq_to_ret (Star.step (spq_step (h1 _)) (Star.trans retN_star (Star.step (spq_step (h2 _)) (.refl _))))

/-- The block's `exit`, which `cbAsm` allows. -/
theorem pq_exits :
    Star SPQ (.wait [] pqMem, pqLog) [.callIn 64 [] pqOps 0 0, aEv, .exit 0 []]
      (.halted, pqLog ++ [.callIn 64 [] pqOps 0 0, aEv, .exit 0 []]) := by
  have h : ∀ lg, Step LPQ cbE lg (.wait [pFr []] pqMem.pushView) (some (.exit 0 [])) .halted :=
    fun _ => Step.exit ⟨.inr (.inr ⟨rfl, rfl⟩), by simp [asmRespOK]⟩ .nil
  simpa using Star.trans (pq_to_block (lg := pqLog)) (Star.step (spq_step (h _)) (.refl _))

/-- The block's trap at its first turn. -/
theorem pq_traps :
    Star SPQ (.wait [] pqMem, pqLog) [.callIn 64 [] pqOps 0 0, aEv] (.trapped, pqLog ++ [.callIn 64 [] pqOps 0 0, aEv]) := by
  have h : ∀ lg, Step LPQ cbE lg (.wait [pFr []] pqMem.pushView) none .trapped := fun _ => Step.asmTrap trivial
  simpa using Star.trans (pq_to_block (lg := pqLog)) (Star.step (spq_step (h _)) (.refl _))

/-! ### `p` is totally correct

Every state of the call before it ends has a step (`pq_has_step`; the
ends `EndOK` allows are terminal outcomes, not stuck states), none is
undefined behaviour, and an
infinite execution inside the call reaches one of the block's turns,
`w1` or `w2`, and idles there for ever (`Step.asmIdle`): the environment
makes no progress, so `CallInTotal.total` excuses it. -/

theorem pq_has_step {r s t} (h : PQ r s t) (lg : List Event) : ∃ l s', Step LPQ cbE lg s l s' := by
  cases h
  case p0 => exact ⟨_, _, Step.block .nil⟩
  case p1 | p3 => exact ⟨_, _, Step.nullSeq⟩
  case p2 =>
    exact ⟨some aEv, .wait [pFr []] pqMem.pushView,
      Step.asmS0 rfl .refl pqMem_placed (asmMemory_nop ▸ .memory (expose_ints_done (by simp) pqMem_closed)) trivial⟩
  case w1 | w2 => exact ⟨_, _, Step.asmIdle⟩
  case q0 | p4 => exact ⟨_, _, Step.retSome⟩
  case q1 | p5 => exact ⟨_, _, (step_intConst (log := lg)).1⟩
  case q2 | p6 => exact ⟨_, _, Step.retV (by simp)⟩
  case q3 => exact ⟨_, _, Step.retOut (by simp [pFr]) rfl (.val (.int rfl)) (expose_ints_done (by simp) pqMem_closed) (by exact .done (sharedResolved_of_placed fun b blk hb => pqMem_placed b blk hb)) (by exact snP_ok)⟩
  case p7 => exact ⟨_, _, Step.retOut (by simp) rfl (.val (.int rfl)) (expose_ints_done (by simp) pqMem_closed) (by exact .done (sharedResolved_of_placed fun b blk hb => pqMem_placed b blk hb)) (by exact snP_ok)⟩

theorem pq_le {r s t} (h : PQ r s t) : r ≤ 13 := by
  cases h <;> decide

theorem pq_not_wrong {r s t} (h : PQ r s t) : s ≠ .wrong := by
  cases h <;> nofun

/-- A step along an infinite execution inside the call: to the next
state, or the block's idling. -/
theorem pq_along {c₁} (x : InfExec SPQ c₁) (hin : ∀ k, InCall (x.traceUpTo k)) {k r}
    (h : PQ r (x.st k).1 (x.traceUpTo k)) :
    PQ (r + 1) (x.st (k + 1)).1 (x.traceUpTo (k + 1)) ∨
      ((x.st (k + 1)).1 = (x.st k).1 ∧ PQ r (x.st (k + 1)).1 (x.traceUpTo (k + 1)) ∧
        (x.st k).1.IsWait ∧ (x.st k).1.depth = 1) := by
  have hs := x.steps k
  rw [InfExec.traceUpTo_succ]
  rcases pq_step h hs.1 with h' | ⟨he, hl, hw, hd⟩ | he | ⟨_, _, _, ht, hl, -⟩
  · exact .inl h'
  · refine .inr ⟨he, ?_, hw, hd⟩
    rw [he, hl]; simpa using h
  · exact (dead_no_step (ended_dead (endOK_ended he)) (x.steps (k + 1)).1).elim
  · have := hin (k + 1)
    rw [InfExec.traceUpTo_succ, ht, hl] at this
    exact absurd this not_inCall_T4

/-- From some point on, the execution stays at one of the block's turns. -/
theorem pq_settles {c₁} (x : InfExec SPQ c₁) (hin : ∀ k, InCall (x.traceUpTo k)) (r k : Nat)
    (h : PQ r (x.st k).1 (x.traceUpTo k)) :
    ∃ n, (x.st n).1.IsWait ∧ (x.st n).1.depth = 1 ∧ ∀ j, n ≤ j → (x.st j).1 = (x.st n).1 := by
  by_cases hadv : ∃ j, k ≤ j ∧ PQ (r + 1) (x.st j).1 (x.traceUpTo j)
  · obtain ⟨j, -, hj⟩ := hadv
    have := pq_le hj
    exact pq_settles x hin (r + 1) j hj
  · have stay : ∀ j, k ≤ j → (x.st j).1 = (x.st k).1 ∧ PQ r (x.st j).1 (x.traceUpTo j) := by
      intro j hj
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj
      induction d with
      | zero => exact ⟨rfl, h⟩
      | succ d ih =>
        have ih := ih (by omega)
        rcases pq_along x hin ih.2 with h' | ⟨he, h', -, -⟩
        · exact absurd ⟨k + d + 1, by omega, h'⟩ hadv
        · exact ⟨he.trans ih.1, h'⟩
    rcases pq_along x hin h with h' | ⟨-, -, hw, hd⟩
    · exact absurd ⟨k + 1, by omega, h'⟩ hadv
    · exact ⟨k, hw, hd, fun j hj => (stay j hj).1⟩
termination_by 13 - r
decreasing_by omega

/-- `CallInTotal.total` for `p`: an infinite execution inside the call
ends idling at one of the block's turns, so the environment makes no
progress. -/
theorem pq_no_div : ∀ c₁, Star SPQ (.wait [] pqMem, pqLog) [.callIn 64 [] pqOps 0 0] c₁ → ∀ x : InfExec SPQ c₁,
    (∀ k, InCall (x.traceUpTo k)) → ¬ x.Progress (·.1.depth) (·.1.IsWait) := by
  intro c₁ h x hin hp
  obtain ⟨c₀, h0, hp0 | he⟩ := pq_entry h
  · rcases pq_star h0 hp0 with ⟨r, hq⟩ | he | ⟨_, _, _, rest, -, hr, -, -⟩
    · have h0' : PQ r (x.st 0).1 (x.traceUpTo 0) := by
        rw [x.start, InfExec.traceUpTo_zero]; simpa using hq
      obtain ⟨n, hw, hd, hs⟩ := pq_settles x hin r 0 h0'
      obtain ⟨n', hn'⟩ := hp n 1 (fun k hk => by show 1 ≤ (x.st k).1.depth; rw [hs k hk, hd]; exact Nat.le_refl _)
      have hk := hs (max n n') (Nat.le_max_left _ _)
      exact hn' (max n n') (Nat.le_max_right _ _) ⟨by show (x.st _).1.IsWait; rw [hk]; exact hw,
        by show (x.st _).1.depth = 1; rw [hk, hd]⟩
    · have := x.steps 0
      rw [x.start] at this
      exact dead_no_step (ended_dead (endOK_ended he)) this.1
    · simp [T4] at hr
  · obtain ⟨-, rfl⟩ := dead_star h0 (ended_dead (endOK_ended he))
    have := x.steps 0
    rw [x.start] at this
    exact dead_no_step (ended_dead (endOK_ended he)) this.1

/-- No silent step from the top-level waiting state. -/
theorem wait0_silent {lg m s'} (h : Step LPQ cbE lg (.wait [] m) none s') : False := by
  cases h

theorem star_wait0 {c t c' m} (h : Star SPQ c t c') : t = [] → c.1 = .wait [] m → c' = c := by
  induction h with
  | refl => intro _ _; rfl
  | @step c₁ c₂ c₃ l tr hst _ _ =>
    intro ht hc
    cases l with
    | none => have h1 := hst.1; rw [hc] at h1; exact (wait0_silent h1).elim
    | some e => simp at ht

theorem pq_safe : ∀ t c₀ l c, Star SPQ (.wait [] pqMem, pqLog) t c₀ → SPQ.step c₀ l c →
    (∃ t', t ++ l.toList = .callIn 64 [] pqOps 0 0 :: t' ∧ InCall t') → SPQ.ub c → EnvPlaceStep cbE c₀ l := by
  intro t c₀ l c h hst ⟨t', ht, hin⟩ hub
  exfalso
  have hw := openLTS_ub hub
  cases t with
  | nil =>
    obtain rfl := star_wait0 h rfl rfl
    cases l with
    | none => exact wait0_silent hst.1
    | some e =>
      simp only [List.nil_append, Option.toList_some, List.cons.injEq] at ht
      obtain ⟨rfl, rfl⟩ := ht
      have h1 : Star SPQ (.wait [] pqMem, pqLog) [.callIn 64 [] pqOps 0 0] c := by
        simpa using Star.step hst (.refl _)
      obtain ⟨c₁, h2, hp | he⟩ := pq_entry h1
      · rcases pq_star h2 hp with ⟨r', hq⟩ | he | ⟨_, _, _, rest, -, hr, -, -⟩
        · exact pq_not_wrong hq hw
        · rw [hw] at he; exact he
        · simp [T4] at hr
      · obtain ⟨-, rfl⟩ := dead_star h2 (ended_dead (endOK_ended he))
        rw [hw] at he; exact he
  | cons e t₁ =>
    simp only [List.cons_append, List.cons.injEq] at ht
    obtain ⟨rfl, rfl⟩ := ht
    obtain ⟨c₁, h1, hp | he⟩ := pq_entry h
    · rcases pq_star h1 hp with ⟨r', hq⟩ | he | ⟨_, _, _, rest, -, hr, -, -⟩
      · rcases pq_step hq hst.1 with h' | ⟨he, -, -, -⟩ | h' | ⟨-, -, -, -, -, h'⟩
        · rw [hw] at h'; exact pq_not_wrong h' rfl
        · rw [hw] at he; exact pq_not_wrong hq he.symm
        · rw [hw] at h'; exact h'
        · rw [hw] at h'; cases h'
      · exact dead_no_step (ended_dead (endOK_ended he)) hst.1
      · simp only [List.nil_append] at hr; rw [hr] at hin
        exact not_inCall_T4 (rest := rest ++ l.toList) (by simpa using hin)
    · obtain ⟨-, rfl⟩ := dead_star h1 (ended_dead (endOK_ended he))
      exact dead_no_step (ended_dead (endOK_ended he)) hst.1

theorem pq_noStuck : ∀ t c, Star SPQ (.wait [] pqMem, pqLog) (.callIn 64 [] pqOps 0 0 :: t) c → InCall t →
    ¬ SPQ.Stuck c := by
  intro t c h hin hst
  obtain ⟨c₁, h1, hp | he⟩ := pq_entry h
  · rcases pq_star h1 hp with ⟨r', hq⟩ | he | ⟨_, _, _, rest, -, hr, -, -⟩
    · obtain ⟨l, s', hs⟩ := pq_has_step hq c.2
      exact hst.2.2.2.2.2 l (s', c.2 ++ l.toList) ⟨hs, rfl⟩
    · exact ended_not_stuck (endOK_ended he) hst
    · simp only [List.nil_append] at hr; rw [hr] at hin; exact not_inCall_T4 hin
  · obtain ⟨-, rfl⟩ := dead_star h1 (ended_dead (endOK_ended he))
    exact ended_not_stuck (endOK_ended he) hst

theorem pq_halt : ∀ t c₀ l c, Star SPQ (.wait [] pqMem, pqLog) (.callIn 64 [] pqOps 0 0 :: t) c₀ → SPQ.step c₀ l c →
    InCall (t ++ l.toList) → c.1 = .halted →
    pqSpec.ends ⟨Event.eraseLog (pqMem.histView pqLog), [], pqOps, pqMem.sharedView, pqMem.lastView⟩
      (invView c₀.1.retMasks pqLog (.callIn 64 [] pqOps 0 0) (t ++ l.toList)) := by
  intro t c₀ l c h hst hin hc
  have h' : Star SPQ (.wait [] pqMem, pqLog) (.callIn 64 [] pqOps 0 0 :: (t ++ l.toList)) c := by
    simpa using Star.trans h (Star.step hst (.refl _))
  have := pq_ends h' hin (.inl hc)
  rw [hc] at this
  rw [show t ++ l.toList = [aEv, .exit 0 []] from this, invView_pqLog]
  exact ⟨pq_histView, rfl, rfl, by simp [histViewOf, aEv]⟩

theorem pq_trap : ∀ t c₀ l c, Star SPQ (.wait [] pqMem, pqLog) (.callIn 64 [] pqOps 0 0 :: t) c₀ → SPQ.step c₀ l c →
    InCall (t ++ l.toList) → c.1 = .trapped →
    pqSpec.trap ⟨Event.eraseLog (pqMem.histView pqLog), [], pqOps, pqMem.sharedView, pqMem.lastView⟩
      (invView c₀.1.retMasks pqLog (.callIn 64 [] pqOps 0 0) (t ++ l.toList)) := by
  intro t c₀ l c h hst hin hc
  have h' : Star SPQ (.wait [] pqMem, pqLog) (.callIn 64 [] pqOps 0 0 :: (t ++ l.toList)) c := by
    simpa using Star.trans h (Star.step hst (.refl _))
  have := pq_ends h' hin (.inr hc)
  rw [hc] at this
  rcases this with h1 | ⟨w, sn, h1⟩ <;> rw [h1, invView_pqLog]
  · exact ⟨pq_histView, rfl, rfl, .inl (by simp [histViewOf, aEv])⟩
  · obtain ⟨sn', h2⟩ := trap_view c₀.1.retMasks.tail w sn
    exact ⟨pq_histView, rfl, rfl, .inr ⟨sn', by rw [h2]; simp [Event.eraseLog, aEv, cEv]⟩⟩

/-- **`p` is totally correct for `pqSpec`.** Four fields are tested:

* the return field (the `invDepth` premise): `pqSpec`'s postcondition
  holds only of `p`'s own return of 7 after the callback's events; the
  callback's return of 8, and a return after `p`'s (the environment may
  call `q` again at the top level, `pq_runs`), are excluded by the
  premise;
* the process-end and trap fields: `pqSpec.ends` and `pqSpec.trap` hold
  only with the call's entry (the trace before it, its operations, its
  memory) and the invocation's trace, and the block's `exit`
  (`pq_exits`) and trap (`pq_traps`) happen;
* the divergence field (the progress premise): the block may idle for
  ever (`pqIdle`, from its first turn, the suffix of an execution from
  the entry; `idle_excused` shows the suffix has no progress), an
  infinite execution inside the call that `CallInTotal.total`
  (`pq_no_div`) must excuse. -/
theorem pq_nested : CallInTotal LPQ cbE pqSpec [] pqMem pqLog 64 [] pqOps 0 0 :=
  ⟨pq_safe, pq_noStuck, pq_ret, pq_halt, pq_trap, pq_no_div⟩

/-! ### An invariant kept by the invocation, broken by a later one

`dBlk`'s byte is 0 (`DZero`) in every memory `p`'s call yields or
returns with: `p`'s block yields in `pqMem`'s blocks, and its return
leaves them (in `pqMem.pushView.recordRet.popView.recordRet`, the same blocks with the
callback's and `p`'s masks recorded). After that call has returned, the environment calls `p` again,
writing 1 to the byte, and the new call's block yields with the byte at
1 (`pq_later_breaks`). That yield is outside the first invocation
(`KeepsInv.yield`'s `InCall` premise), so `pq_keeps` still holds. -/

/-- An invariant of the user's: `dBlk`'s byte is 0. -/
def DZero (m : Mem) : Prop := ∃ blk, m.blocks 2 = some blk ∧ blk.contents 0 = .int 0

theorem dZero_pqMem : DZero pqMem := ⟨dBlk, rfl, rfl⟩

theorem pq_wait_mem {r stk m t} (h : PQ r (.wait stk m) t) : m.blocks = pqMem.blocks := by
  cases h <;> rfl

theorem dZero_of_blocks {m : Mem} (h : m.blocks = pqMem.blocks) : DZero m := ⟨dBlk, by rw [h]; rfl, rfl⟩

/-- The waiting states the call reaches inside the invocation, and the
one at its matching return, have `pqMem`'s blocks. -/
theorem pq_wait_cases {t c stk' m'} (h : Star SPQ (.wait [] pqMem, pqLog) (.callIn 64 [] pqOps 0 0 :: t) c)
    (hc : c.1 = .wait stk' m') :
    m'.blocks = pqMem.blocks ∨
      ∃ w sn sn' rest, t = T4 w sn ++ .retOut (some seven) sn' :: rest ∧ (rest = [] → m'.blocks = pqMem.blocks) := by
  obtain ⟨c₁, h1, hp | he⟩ := pq_entry h
  · rcases pq_star h1 hp with ⟨r', hq⟩ | he | ⟨w, sn, sn', rest, c₂, hr, hc₂, h2⟩
    · rw [hc] at hq; exact .inl (pq_wait_mem hq)
    · rw [hc] at he; exact he.elim
    · refine .inr ⟨w, sn, sn', rest, by simpa using hr, fun hn => ?_⟩
      subst hn
      obtain rfl := star_wait0 h2 rfl hc₂
      rw [hc₂] at hc; cases hc; rfl
  · obtain ⟨-, rfl⟩ := dead_star h1 (ended_dead (endOK_ended he))
    rw [hc] at he; exact he.elim

theorem pq_keeps_yield : ∀ t ev c stk' m', Star SPQ (.wait [] pqMem, pqLog) (.callIn 64 [] pqOps 0 0 :: t ++ [ev]) c →
    InCall t → Yields ev → c.1 = .wait stk' m' → DZero m' := by
  intro t ev c stk' m' h hin hy hc
  rcases pq_wait_cases (by simpa using h) hc with hb | ⟨w₁, sn₁, sn₂, rest, hr, hn⟩
  · exact dZero_of_blocks hb
  · rcases List.eq_nil_or_concat rest with rfl | ⟨rest', x, rfl⟩
    · obtain ⟨-, h2⟩ := getLast_concat hr
      simp at h2; subst h2; exact hy.elim
    · have hr' : t ++ [ev] = (T4 w₁ sn₁ ++ .retOut (some seven) sn₂ :: rest') ++ [x] := by simpa using hr
      obtain ⟨rfl, -⟩ := List.append_inj' hr' rfl
      exact absurd hin not_inCall_T4

theorem pq_keeps_ret : ∀ t r sn c stk' m',
    Star SPQ (.wait [] pqMem, pqLog) (.callIn 64 [] pqOps 0 0 :: t ++ [.retOut r sn]) c →
    invDepth 0 t = some 0 → c.1 = .wait stk' m' → DZero m' := by
  intro t r sn c stk' m' h hd hc
  rcases pq_wait_cases (by simpa using h) hc with hb | ⟨w₁, sn₁, sn₂, rest, hr, hn⟩
  · exact dZero_of_blocks hb
  · rcases List.eq_nil_or_concat rest with rfl | ⟨rest', x, rfl⟩
    · exact dZero_of_blocks (hn rfl)
    · have hr' : t ++ [.retOut r sn] = (T4 w₁ sn₁ ++ .retOut (some seven) sn₂ :: rest') ++ [x] := by simpa using hr
      obtain ⟨rfl, -⟩ := List.append_inj' hr' rfl
      simp [T4, invDepth, aEv] at hd

/-- **The invocation keeps `DZero`** (`KeepsInv`): the yields while it
is open and its return are asked about, not a later invocation's yield
(`pq_later_breaks`). -/
theorem pq_keeps : KeepsInv LPQ cbE DZero [] pqMem pqLog 64 [] pqOps 0 0 := ⟨pq_keeps_yield, pq_keeps_ret⟩

/-- The memory after the environment writes 1 at 96. -/
def dSet : Mem := pqMem.pushView.recordRet.popView.recordRet.update 2 (Mem.setBytes dBlk 0 [.int 1])

theorem d_write {A : Nat → Prop} : pqMem.pushView.recordRet.popView.recordRet.EnvOps A [.write 96 1] dSet :=
  .write (b := 2) (blk := dBlk) (base := 96) ⟨rfl, rfl, rfl, rfl, rfl, by decide, by decide⟩ (by writable_bytes) .nil

theorem dSet_block {b : BlockId} {blk : Block} (h : dSet.blocks b = some blk) :
    (b = 2 ∧ blk = Mem.setBytes dBlk 0 [.int 1]) ∨ (b ≠ 2 ∧ pqMem.blocks b = some blk) := by
  by_cases h2 : b = 2
  · subst h2; simp [dSet, Mem.update] at h; exact .inl ⟨rfl, h.symm⟩
  · simp only [dSet, Mem.update, h2, ↓reduceIte] at h; exact .inr ⟨h2, h⟩

theorem dSet_closed : Mem.EnvClosed dSet := fun b blk _ hb => by
  rcases dSet_block hb with ⟨rfl, rfl⟩ | ⟨-, hb⟩
  · rfl
  · rcases pqMem_block hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl

theorem dSet_placed : dSet.AllPlaced := fun b blk hb => by
  rcases dSet_block hb with ⟨rfl, rfl⟩ | ⟨-, hb⟩
  · rfl
  · exact pqMem_placed b blk hb

/-- After `p`'s call has returned (`pq_to_ret`), a second call of `p`,
whose entry operations (the environment's) write 1 at 96, reaches its
block, which yields with the byte at 1. -/
theorem pq_later_breaks :
    Star SPQ (.wait [] pqMem, pqLog) (pqRun ++ [.callIn 64 [] [.write 96 1] 0 0, aEv])
      (.wait [pFr []] dSet.pushView, pqLog ++ pqRun ++ [.callIn 64 [] [.write 96 1] 0 0, aEv]) ∧
      Yields aEv ∧ ¬ DZero dSet := by
  have h1 : ∀ lg, Step LPQ cbE lg (.wait [] pqMem.pushView.recordRet.popView.recordRet) (some (.callIn 64 [] [.write 96 1] 0 0))
      (.stmt pBody.body K0 pAct [] dSet) :=
    fun _ => Step.callIn (rs := []) (bs := []) trivial ⟨0, _, "p", rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ (by decide) d_write (.scalar rfl .nil)
      .none rfl .nil (Mem.not_envMeets_zero _ _)
  have h2 : ∀ lg, Step LPQ cbE lg (.stmt pBody.body K0 pAct [] dSet) none
      (.stmt .null (.seq pStmts (.endBlock [] K0)) pAct [] dSet) := fun _ => Step.block .nil
  have h3 : ∀ lg, Step LPQ cbE lg (.stmt .null (.seq pStmts (.endBlock [] K0)) pAct [] dSet) none
      (.stmt (.asm nopInfo #[] #[]) KA pAct [] dSet) := fun _ => Step.nullSeq
  have h4 : ∀ lg, Step LPQ cbE lg (.stmt (.asm nopInfo #[] #[]) KA pAct [] dSet) (some aEv) (.wait [pFr []] dSet.pushView) :=
    fun _ => Step.asmS0 rfl .refl dSet_placed (asmMemory_nop ▸ .memory (expose_ints_done (by simp) dSet_closed)) trivial
  refine ⟨?_, asmMemory_nop, fun ⟨blk, hb, h0⟩ => ?_⟩
  · simpa using Star.trans pq_to_ret (Star.step (spq_step (h1 _)) (Star.step (spq_step (h2 _))
      (Star.step (spq_step (h3 _)) (Star.step (spq_step (h4 _)) (.refl _)))))
  · simp [dSet, Mem.update] at hb; subst hb; simp [Mem.setBytes] at h0

/-! ### Undefined behaviour inside a callback

`p` again, with `q` declared `_Noreturn`: the callback's return is
undefined (`Step.retNoreturnUB`), with the invocation's trace
`[asm, callIn]`. -/

def qFN : FunctionDecl := { qF with noreturn := true }

def LPQN : Linked := { LH with units := [{ unitH with functions := #[pF, qFN] }] }

theorem pqN_runs :
    Star (openLTS LPQN cbE) (.wait [] pqMem, []) [.callIn 64 [] [] 0 0, aEv, cEv]
      (.ret (.int 8) K0 (Act.start 0 qFN qBody) [pFr [cEv]] pqMem.pushView, [.callIn 64 [] [] 0 0, aEv, cEv]) := by
  have h1 : (openLTS LPQN cbE).step (.wait [] pqMem, []) (some (.callIn 64 [] [] 0 0))
      (.stmt pBody.body K0 pAct [] pqMem, [.callIn 64 [] [] 0 0]) :=
    ⟨Step.callIn (rs := []) (bs := []) trivial ⟨0, _, "p", rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ (by decide) .nil (.scalar rfl .nil) .none rfl .nil (Mem.not_envMeets_zero _ _), rfl⟩
  have h2 : (openLTS LPQN cbE).step (.stmt pBody.body K0 pAct [] pqMem, [.callIn 64 [] [] 0 0]) none
      (.stmt .null (.seq pStmts (.endBlock [] K0)) pAct [] pqMem, [.callIn 64 [] [] 0 0]) :=
    ⟨Step.block .nil, rfl⟩
  have h3 : (openLTS LPQN cbE).step (.stmt .null (.seq pStmts (.endBlock [] K0)) pAct [] pqMem, [.callIn 64 [] [] 0 0])
      none (.stmt (.asm nopInfo #[] #[]) KA pAct [] pqMem, [.callIn 64 [] [] 0 0]) := ⟨Step.nullSeq, rfl⟩
  have h4 : (openLTS LPQN cbE).step (.stmt (.asm nopInfo #[] #[]) KA pAct [] pqMem, [.callIn 64 [] [] 0 0]) (some aEv)
      (.wait [pFr []] pqMem.pushView, [.callIn 64 [] [] 0 0, aEv]) :=
    ⟨Step.asmS0 rfl .refl pqMem_placed (asmMemory_nop ▸ .memory (expose_ints_done (by simp) pqMem_closed)) trivial, rfl⟩
  have h5 : (openLTS LPQN cbE).step (.wait [pFr []] pqMem.pushView, [.callIn 64 [] [] 0 0, aEv]) (some cEv)
      (.stmt qBody.body K0 (Act.start 0 qFN qBody) [pFr [cEv]] pqMem.pushView, [.callIn 64 [] [] 0 0, aEv, cEv]) :=
    ⟨Step.callIn (rs := []) (bs := []) ⟨.inl ⟨rfl, rfl⟩, rfl, by simp⟩ ⟨1, _, "q", rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      (by decide) .nil (.scalar rfl .nil) .none rfl .nil (Mem.not_envMeets_zero _ _), rfl⟩
  have := Star.step h1 (Star.step h2 (Star.step h3 (Star.step h4 (Star.step h5 retN_star))))
  simpa using this

/-- `q`'s return: undefined. -/
theorem pqN_ub : (openLTS LPQN cbE).step (.ret (.int 8) K0 (Act.start 0 qFN qBody) [pFr [cEv]] pqMem.pushView,
    [.callIn 64 [] [] 0 0, aEv, cEv]) none (.wrong, [.callIn 64 [] [] 0 0, aEv, cEv]) :=
  ⟨Step.retNoreturnUB (.inl rfl), by simp⟩

/-- **Undefined behaviour inside a callback is rejected**
(`CallInTotal.safe`, at a trace one callback deep): `anySpec` accepts
every return, process end and trap, and this run (`pqN_runs`, then
`q`'s return, `pqN_ub`) violates `safe`. -/
theorem pqN_unsafe : ¬ CallInTotal LPQN cbE anySpec [] pqMem [] 64 [] [] 0 0 := fun hT => by
  obtain ⟨_, _, _, _, -, hl, -⟩ :=
    hT.safe _ _ _ _ pqN_runs pqN_ub ⟨[aEv, cEv], rfl, by simp [InCall, invDepth, aEv, cEv]⟩ trivial
  cases hl

/-! ### The placement fallback during an external call

`p` called back at 64 during an external call of `g` (the pending frame
`gPend`, below the invocation), with a read, bundled with the call in,
of the shared byte at `epA`, which holds a fragment of a pointer to a
live object (block 2) with no address. The four placed blocks fill every
eligible address, `[1, 2 ^ 47)`, so the object can get none (`ep_no_reveal`), though it
has a placement of its own (`epMem_minv`): the read can neither take
place (`ep_no_ops`) nor be refused as a violation. It is the
environment's placement failure (`Step.envPlaceUB`, `ep_step`), which
`CallInTotal.safe` excuses (`EnvPlaceStep`) at a waiting state whose
stack is not the top level's. -/

/-- The pending external call of `g` that the call in interrupts. -/
def gPend : Frame := .pending "g" [] [] intTy (.hole []) .ret K0 pAct

/-- A shared `void *` object at `2 ^ 47 - 8` whose first byte is a
fragment of a pointer to block 2. -/
def epFrag : Block :=
  { size := 8, align := 8, contents := fun i => if i = 0 then .frag (.blk 2 0 .whole) 0 else .int 0, alive := true,
    addr := some (Mem.addrBound - 8), exposed := true, born := 0, died := none, shared := true, kind := .object true, owner := .unit,
    ty := fixTy (fxPtr (.mk .void {} none)) }

/-- A live `char` object with no address, not shared. -/
def epObj : Block :=
  { size := 1, align := 1, contents := fun _ => .undef, alive := true, addr := none,
    exposed := false, born := 0, died := none, kind := .object true, owner := .unit, ty := fxChar }

/-- Shared objects filling `[1, 64)` and `[65, 2 ^ 47 - 8)`. -/
def epLo : Block := { epObj with size := 63, ty := fxBytes 63, addr := some 1, exposed := true, shared := true }
def epHi : Block := { epObj with size := Mem.addrBound - 73, ty := fxBytes (Mem.addrBound - 73), addr := some 65, exposed := true, shared := true }

/-- `p`'s block at 64, `epFrag`, `epObj`, `epLo` and `epHi`. -/
def epMem : Mem :=
  { blocks := fun b => if b = 0 then some (blk0 .untyped 1 1 (.function (some 0) "p") .unit (some 64) true)
      else if b = 1 then some epFrag else if b = 2 then some epObj else if b = 3 then some epLo
      else if b = 4 then some epHi else none,
    next := 5, clock := 1, retMasks := [], handoffViews := [], vaSlots := fun _ _ => none, vaLive := fun _ _ => false, ambRep := id }

def epA : Nat := Mem.addrBound - 8

/-- The operations of the call in: a read of 0 at `epA`. -/
def epOps : List EnvOp := [.read epA 0]

/-- `epMem` is well formed: block 2 is placed at `2 ^ 47`, where it is
disjoint from the others: a witness placement of a block with no recorded
address is not bounded (`Mem.Consistent`; a recorded address is, by
`Block.Fits`). -/
theorem epMem_minv : MInv epMem := by
  refine ⟨fun b hb => ?_, fun b blk hb _ => ?_,
    ⟨fun b => if b = 0 then 64 else if b = 1 then Mem.addrBound - 8 else if b = 2 then Mem.addrBound
      else if b = 3 then 1 else 65, fun b blk hb => ?_, fun b b' blk blk' hne hb hb' _ _ => ?_, by simp [epMem]⟩⟩
  · rcases b with _ | _ | _ | _ | _ | b <;> simp [epMem] at hb ⊢
  · rcases b with _ | _ | _ | _ | _ | b <;> simp [epMem] at hb <;> subst hb <;> rfl
  · rcases b with _ | _ | _ | _ | _ | b <;> simp [epMem] at hb <;> subst hb <;>
      simp [blk0, epFrag, epObj, epLo, epHi, Block.Fits, Mem.addrBound]
  · rcases b with _ | _ | _ | _ | _ | b <;> rcases b' with _ | _ | _ | _ | _ | b' <;>
      simp [epMem] at hb hb' hne <;> subst hb hb' <;> simp [blk0, epFrag, epObj, epLo, epHi, Mem.addrBound]

theorem ep_no_reveal : ¬ ∃ m' a, epMem.Reveal 2 m' a := by
  rintro ⟨m', a, h⟩
  cases h with
  | known hb _ ha => simp [epMem] at hb; subst hb; cases ha
  | fresh hb _ _ hv =>
    simp [epMem] at hb; subst hb
    obtain ⟨-, h0, h1, hd, -⟩ := hv
    have e0 := hd 0 _ 64 (by decide) rfl rfl trivial
    have e1 := hd 1 epFrag (Mem.addrBound - 8) (by decide) rfl rfl trivial
    have e3 := hd 3 epLo 1 (by decide) rfl rfl trivial
    have e4 := hd 4 epHi 65 (by decide) rfl rfl trivial
    simp [blk0, epFrag, epObj, epLo, epHi, Mem.addrBound] at h1 e0 e1 e3 e4
    omega

theorem ep_no_expose : ¬ ∃ m₁, Mem.ExposeFrags epMem [.frag (.blk 2 0 .whole) 0] m₁ := by
  rintro ⟨m₁, h⟩
  cases h with
  | fragLive _ hp _ =>
    cases hp with
    | blk _ _ he => cases he with | mk hr _ => exact ep_no_reveal ⟨_, _, hr⟩
  | fragDead hnl => exact hnl ⟨epObj, rfl, rfl⟩
  | other h => exact h _ _ rfl

theorem ep_shared_at : Mem.SharedAt epMem epA 1 epFrag epA :=
  ⟨rfl, rfl, rfl, rfl, rfl, Nat.le_refl _, by simp [epFrag, epA, Mem.addrBound]⟩

/-- The byte may read as 0: block 2 at 256, in a placement that need not
be disjoint (`Mem.ByteMayRead`). -/
theorem ep_may_read : Mem.ByteMayRead epMem (.frag (.blk 2 0 .whole) 0) 0 := by
  refine ⟨fun b => if b = 0 then 64 else if b = 1 then Mem.addrBound - 8 else if b = 2 then 256
      else if b = 3 then 1 else 65, fun b blk hb => ?_, fun c hc => by simp [epMem] at hc, fun b blk hb hp => ?_, ?_⟩
  · rcases b with _ | _ | _ | _ | _ | b <;> simp [epMem] at hb <;> subst hb <;>
      simp [blk0, epFrag, epObj, epLo, epHi, Block.Fits, Mem.addrBound]
  · rcases hp with ⟨_, hp⟩ | ⟨_, _, hp⟩ <;> simp [Mem.norm] at hp
    obtain ⟨rfl, -⟩ := hp; simp [epMem] at hb; subst hb; simp [epObj, Mem.addrBound]
  · decide

/-- The read fails for want of a placement. -/
theorem ep_place_fail {A} : epMem.EnvPlaceFail A epOps :=
  .readExpose ep_shared_at
    (fun p i hm _ => by
      simp only [epFrag, epA, Nat.sub_self, List.mem_singleton, ↓reduceIte] at hm; cases hm; exact ⟨epObj, rfl, by decide⟩)
    (by simpa [epFrag, epA] using ep_may_read) fun ⟨m₁, he⟩ => ep_no_expose ⟨m₁, by simpa [epFrag, epA] using he⟩

/-- The read has no outcome. -/
theorem ep_no_ops {A} : ¬ ∃ m', epMem.EnvOps A epOps m' := by
  rintro ⟨m', h⟩
  cases h with
  | read hr _ =>
    obtain ⟨b, blk, base, m₁, hsa, he, -⟩ := hr
    obtain ⟨hb, -, -, hsh, ha, hle, hlt⟩ := hsa
    rcases b with _ | _ | _ | _ | _ | b <;> simp [epMem] at hb <;> subst hb
    · simp [blk0] at ha; subst ha; simp [blk0, epA, Mem.addrBound] at hlt
    · simp [epFrag] at ha; subst ha
      exact ep_no_expose ⟨m₁, by simpa [epFrag, epA] using he⟩
    · simp [epObj] at hsh
    · simp [epLo] at ha; subst ha; simp [epLo, epObj, epA, Mem.addrBound] at hle hlt
    · simp [epHi] at ha; subst ha; simp [epHi, epObj, epA, Mem.addrBound] at hle hlt

/-- **The step the fixture is about**: the call in, which `g`'s contract
allows (`EnvSpec.any`), is the environment's placement failure. -/
theorem ep_step (log : List Event) :
    Step LPQ EnvSpec.any log (.wait [gPend] epMem) (some (.callIn 64 [] epOps 0 0)) .wrong :=
  .envPlaceUB rfl trivial ⟨0, pF, pBody, ⟨0, _, "p", rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, by decide, rfl,
    by rw [InArgsDecode, if_neg (by decide)]; exact ⟨_, _, .nil⟩⟩
    ep_place_fail ep_no_ops

abbrev SEP := openLTS LPQ EnvSpec.any

/-- A silent prefix from the fixture's starting state only idles
(`Step.envIdle`). -/
theorem ep_silent {log t c} (h : Star SEP (.wait [gPend] epMem, log) t c) (ht : t = []) :
    c.1 = .wait [gPend] epMem := by
  generalize hc : ((.wait [gPend] epMem, log) : State × List Event) = c₀ at h
  induction h generalizing log with
  | refl => subst hc; rfl
  | @step c₁ c₂ c₃ l tr hst _ ih =>
    subst hc
    obtain ⟨s₂, l₂⟩ := c₂
    cases l with
    | none =>
      have h1 := hst.1
      cases h1
      exact ih (by simpa using ht) rfl
    | some e => simp at ht

/-- The call in is undefined, or the environment's violation. -/
theorem ep_entry {log tr c} (h : Star SEP (.wait [gPend] epMem, log) (.callIn 64 [] epOps 0 0 :: tr) c) :
    tr = [] ∧ (c.1 = .wrong ∨ c.1 = .envWrong) := by
  generalize hc : ((.wait [gPend] epMem, log) : State × List Event) = c₀ at h
  generalize he : Event.callIn 64 [] epOps 0 0 :: tr = tr₀ at h
  induction h generalizing log with
  | refl => cases he
  | @step c₁ c₂ c₃ l tr' hst hrest ih =>
    subst hc
    obtain ⟨s₂, l₂⟩ := c₂
    have h1 := hst.1
    cases l with
    | none =>
      cases h1
      exact ih rfl (by simpa using he)
    | some e =>
      simp only [Option.toList_some, List.singleton_append, List.cons.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      have hd : s₂ = .wrong ∨ s₂ = .envWrong := by
        cases h1
        all_goals first | exact .inl rfl | exact .inr rfl | exact (ep_no_ops ⟨_, ‹Mem.EnvOps _ _ _ _›⟩).elim
      obtain ⟨rfl, rfl⟩ := dead_star hrest (by rcases hd with hd | hd <;> rw [hd] <;> trivial)
      exact ⟨rfl, hd⟩

theorem ep_dead {c : State × List Event} (h : c.1 = .wrong ∨ c.1 = .envWrong) : Dead c.1 := by
  rcases h with h | h <;> rw [h] <;> trivial

/-- `CallInTotal.safe`, with `EnvPlaceStep` unfolded: the only step to
undefined behaviour is the call in, from the waiting state with `g`
pending. -/
theorem ep_safe : ∀ t c₀ l c, Star SEP (.wait [gPend] epMem, []) t c₀ → SEP.step c₀ l c →
    (∃ t', t ++ l.toList = .callIn 64 [] epOps 0 0 :: t' ∧ InCall t') → SEP.ub c →
    ∃ stk m ev ops, c₀.1 = .wait stk m ∧ l = some ev ∧ envRespOps ev = some ops ∧
      m.EnvPlaceFail (EnvSpec.any.area c₀.2) ops ∧ ¬ ∃ m₁, m.EnvOps (EnvSpec.any.area c₀.2) ops m₁ := by
  rintro t c₀ l c h hst ⟨t', ht, -⟩ -
  cases t with
  | nil =>
    cases l with
    | none => simp at ht
    | some e =>
      simp only [List.nil_append, Option.toList_some, List.cons.injEq] at ht
      obtain ⟨rfl, -⟩ := ht
      exact ⟨[gPend], epMem, _, epOps, ep_silent h rfl, rfl, rfl, ep_place_fail, ep_no_ops⟩
  | cons e t₁ =>
    simp only [List.cons_append, List.cons.injEq] at ht
    obtain ⟨rfl, -⟩ := ht
    exact (dead_no_step (ep_dead (ep_entry h).2) hst.1).elim

theorem ep_noStuck : ∀ t c, Star SEP (.wait [gPend] epMem, []) (.callIn 64 [] epOps 0 0 :: t) c → InCall t →
    ¬ SEP.Stuck c := by
  intro t c h _ hst
  obtain ⟨-, hd | hd⟩ := ep_entry h
  · exact hst.2.1 (by simp [openLTS, hd])
  · exact ended_not_stuck (by rw [hd]; trivial) hst

theorem ep_no_div : ∀ c₁, Star SEP (.wait [gPend] epMem, []) [.callIn 64 [] epOps 0 0] c₁ → ∀ x : InfExec SEP c₁,
    (∀ k, InCall (x.traceUpTo k)) → ¬ x.Progress (·.1.depth) (·.1.IsWait) := by
  intro c₁ h x _ _
  have := x.steps 0
  rw [x.start] at this
  exact dead_no_step (ep_dead (ep_entry h).2) this.1

/-- **The environment's placement failure during an external call is
excused** (`CallInTotal.safe`'s `EnvPlaceStep`): the invocation is a
callback during `g` (the stack `[gPend]`), whose call in takes
`ep_step`, undefined behaviour of the environment's. A later excused
step, inside the invoked call, is not exercised (a known limit): at an
`asm` turn every live block is already placed (`Step.asmS0`), and no
response eligible for `Step.envPlaceUB` there can carry a read (`asmRespOK` limits a callback's
and a process end's operations to I/O, `envRespOps` covers no `asmRet`
or `asmStep`, and `EnvRespOK` asks an external call for `extRet` and
`envStep`), so it would need the callee's own external call. -/
theorem ep_nested : CallInTotal LPQ EnvSpec.any anySpec [gPend] epMem [] 64 [] epOps 0 0 :=
  ⟨ep_safe, ep_noStuck, fun _ _ _ _ _ _ _ _ _ => trivial, fun _ _ _ _ _ _ _ _ => trivial,
    fun _ _ _ _ _ _ _ _ => trivial, ep_no_div⟩

/-! ### Executions with environment turns

The environment-progress premise (`Sem.InfExec.Progress`, as
`CallInTotal.total` applies it) along executions with turns: a loop
that starts a fresh foreign operation at the same depth again and again
is not excused, while one operation idling for ever, or calling back
for ever with each callback returning to it, is. -/

/-- In a trace without `retOut`, no `retOut` closes the invocation (`InCall`). -/
theorem invDepth_noRet : ∀ (l : List Event) (d : Nat), (∀ e ∈ l, ∀ r sn, e ≠ .retOut r sn) → invDepth d l ≠ none
  | [], d, _ => by simp [invDepth]
  | e :: l, d, h => by
    have ih := fun d => invDepth_noRet l d (fun e' he' => h e' (List.mem_cons_of_mem _ he'))
    cases e
    case retOut r sn => exact absurd rfl (h _ List.mem_cons_self r sn)
    all_goals (cases d <;> simp only [invDepth] <;> exact ih _)

theorem inCall_of_lbl {L : LTS (State × List Event) Event} {s} (x : InfExec L s)
    (h : ∀ k r sn, x.lbl k ≠ some (.retOut r sn)) (k : Nat) : InCall (x.traceUpTo k) := by
  refine invDepth_noRet _ 0 fun e he r sn hr => ?_
  obtain ⟨j, -, hj⟩ := List.mem_filterMap.mp he
  exact h j r sn (hr ▸ hj)

/-! `int w() { while (1) asm ("nop"); }`: each iteration's block is a fresh
operation at depth 1, which the environment ends at once; the depth
drops to 0 between them. -/

def wA : Stmt := .asm nopInfo #[] #[]

def wBody : FunctionBody := { params := #[], locals := #[], knr := false, body := .while gCond wA }

def wF : FunctionDecl := { fd "w" .external .external (some wBody) with type := .mk intTy [] false false }

def LW : Linked := { LH with units := [{ unitH with functions := #[wF] }] }

def wAct : Act := Act.start 0 wF wBody

def wK : Cont := .loopWhile gCond wA (.endBlock [] .stop)

/-- The six states of `w`'s loop. -/
def wS : Nat → State
  | 0 => .stmt (.while gCond wA) (.endBlock [] .stop) wAct [] (fnMem "w")
  | 1 => .expr (.src gCond) (.whileCond gCond wA) (.endBlock [] .stop) wAct [] (fnMem "w")
  | 2 => .expr (.val (.int 1) []) (.whileCond gCond wA) (.endBlock [] .stop) wAct [] (fnMem "w")
  | 3 => .stmt wA wK wAct [] (fnMem "w")
  | 4 => .wait [.asm nopInfo [] [] [] [] wK wAct] (fnMem "w").pushView
  | _ => .stmt .null wK wAct [] (fnMem "w")

def wL : Nat → Option Event
  | 3 => some (.asm nopInfo [])
  | 4 => some (.asmRet [] [] none)
  | _ => none

def wLog : Nat → List Event
  | 0 => [hCall]
  | k + 1 => wLog k ++ (wL (k % 6)).toList

/-- An environment whose `asm` blocks admit one labelled response, their
end with no outputs or operations (another response is not admitted;
`AsmViolation` and `EnvViolation` decide whether it is a violation), so
no callback can add a divergence of its own; the silent ones stay possible (idling, `Step.asmIdle`, which
the progress premise excuses, and a trap, `Step.asmTrap`). -/
def wE : EnvSpec := { asm := fun _ => { allowed := fun _ _ _ ev => ev = .asmRet [] [] none } }

/-- `w`'s loop, run for ever. -/
def wLoop : InfExec (openLTS LW wE) (wS 0, [hCall]) where
  st k := (wS (k % 6), wLog k)
  lbl k := wL (k % 6)
  start := rfl
  steps n := by
    refine ⟨?_, rfl⟩
    have h6 : (n + 1) % 6 = (n % 6 + 1) % 6 := by omega
    rcases (by omega : n % 6 = 0 ∨ n % 6 = 1 ∨ n % 6 = 2 ∨ n % 6 = 3 ∨ n % 6 = 4 ∨ n % 6 = 5) with
      h | h | h | h | h | h <;> simp only [wS, wL, h6, h]
    · exact Step.whileS
    · refine Step.exprStep ?_ (by simp [PlugRed, RExpr.isBuiltin]; exact .here) .intConst
      rintro ⟨n, ty, kids, r', e', hp, -⟩
      cases hp
    · exact Step.whileV (b := true) rfl
    · refine Step.asmS0 rfl .refl (fun b blk hb => ?_) ?_ trivial
      · obtain ⟨rfl, rfl⟩ := fnMem_block hb; rfl
      · exact asmMemory_nop ▸ .memory (expose_ints_done (by simp) (fnMem_closed _))
    · exact Step.asmRet (m₃ := (fnMem "w").pushView) rfl .nil .nil .nil
    · exact Step.nullWhile

/-- **Fresh operations at a reused depth are not excused**
(`CallInTotal.total`): `w`'s loop makes infinitely many turns at depth 1,
but each operation ends and the depth drops to 0 before the next one
starts, so the environment makes progress, and `w` diverges in the
execution where each block returns (C17 6.8.5p6 supplies no termination
assumption: the loop's controlling expression is a constant). In `wE` the blocks cannot call back, so the
divergence is this loop's alone. -/
theorem w_loops_rejected : ¬ CallInTotal LW wE anySpec [] (fnMem "w") [] 64 [] [] 0 0 := by
  intro hT
  have hs : (openLTS LW wE).step (.wait [] (fnMem "w"), []) (some hCall)
      (.stmt wBody.body (.endBlock [] .stop) wAct [] (fnMem "w"), [hCall]) :=
    ⟨Step.callIn (rs := []) (bs := []) trivial ⟨0, _, "w", rfl, rfl, rfl, by first | rfl | trivial, rfl, rfl, rfl⟩
      (by decide) .nil (.scalar rfl .nil) .none rfl .nil (Mem.not_envMeets_zero _ _), rfl⟩
  refine hT.total _ (Star.single hs) wLoop (inCall_of_lbl _ fun k r sn => ?_) (fun i D hD => ?_)
  · simp only [wLoop, wL]; split <;> simp
  · cases D with
    | zero =>
      refine ⟨0, fun k _ ⟨hw, hd⟩ => ?_⟩
      simp only [wLoop, wS] at hw hd
      split at hw <;> simp_all [State.IsWait, State.depth]
    | succ D =>
      have := hD (6 * i) (by omega)
      simp [wLoop, wS, State.depth] at this

/-- `p`'s block idling for ever at its first turn (`Step.asmIdle`),
after `pq_to_block`'s two events from `pqLog`. -/
def pqIdle : InfExec SPQ (.wait [pFr []] pqMem.pushView, pqLog ++ [.callIn 64 [] pqOps 0 0, aEv]) where
  st _ := (.wait [pFr []] pqMem.pushView, pqLog ++ [.callIn 64 [] pqOps 0 0, aEv])
  lbl _ := none
  start := rfl
  steps _ := ⟨Step.asmIdle, by simp⟩

/-- **One operation taking turns for ever is excused**: the environment
does not make progress in this execution, which starts at the block's
first turn (after the entry and `aEv`), so `CallInTotal.total` does not
rule out the execution from the entry that ends with it. -/
theorem idle_excused : ¬ pqIdle.Progress (·.1.depth) (·.1.IsWait) := fun hp => by
  obtain ⟨n, hn⟩ := hp 0 1 (fun _ _ => Nat.le_refl _)
  exact hn n (Nat.le_refl _) ⟨trivial, rfl⟩

/-! `p`'s block calling `q` back for ever, each callback returning 8 to
it: the depth stays 1 (a callback runs on the waiting stack). -/

/-- What has happened during the block after `n` callbacks, each
return's snapshot restricted to the shared byte (`Mem.sharedMask`). -/
noncomputable def histN : Nat → List Event
  | 0 => []
  | n + 1 => histN n ++ [cEv, .retOut (some eight) (Snapshot.restrict snP pqMem.sharedMask)]

/-- The memory after `n` callbacks: `pqMem` with the block's view pushed, with their returns' masks
(`Mem.recordRet`). -/
def pqMemN : Nat → Mem
  | 0 => pqMem.pushView
  | n + 1 => (pqMemN n).recordRet

theorem pqMemN_blocks : ∀ n, (pqMemN n).blocks = pqMem.blocks
  | 0 => rfl
  | n + 1 => pqMemN_blocks n

theorem pqMemN_closed : ∀ n, (pqMemN n).EnvClosed
  | 0 => pqMem_closed.pushView
  | n + 1 => (pqMemN_closed n).recordRet

theorem pqMemN_placed (n : Nat) : (pqMemN n).AllPlaced := fun b blk hb =>
  pqMem_placed b blk (pqMemN_blocks n ▸ hb)

theorem pqMemN_snap : ∀ n, (pqMemN n).SnapOK snP
  | 0 => snP_ok
  | n + 1 => pqMemN_snap n

theorem pqMemN_mask : ∀ n, (pqMemN n).sharedMask = pqMem.sharedMask
  | 0 => rfl
  | n + 1 => pqMemN_mask n

/-- The five states of the `n`th callback. -/
noncomputable def cbS : Nat → Nat → State
  | 0, n => .wait [pFr (histN n)] (pqMemN n)
  | 1, n => .stmt qBody.body K0 qAct [pFr (histN n ++ [cEv])] (pqMemN n)
  | 2, n => .expr (.src (ex (.intConst 8))) .ret K0 qAct [pFr (histN n ++ [cEv])] (pqMemN n)
  | 3, n => .expr (.val (.int 8) []) .ret K0 qAct [pFr (histN n ++ [cEv])] (pqMemN n)
  | _, n => .ret (.int 8) K0 qAct [pFr (histN n ++ [cEv])] (pqMemN n)

def cbL : Nat → Option Event
  | 0 => some cEv
  | 4 => some (.retOut (some eight) snP)
  | _ => none

def cbLog : Nat → List Event
  | 0 => [.callIn 64 [] [] 0 0, aEv]
  | k + 1 => cbLog k ++ (cbL (k % 5)).toList

/-- The callbacks, for ever, from `p`'s pending block, in `EnvSpec.any`,
after a call of `p` with no operations from the empty trace. Its memory
(`pqMemN`) starts from `pqMem`, which holds the mask of `pqLog`'s
return, a return this trace does not have: one mask ahead of the trace
throughout, a configuration no run from startup reaches
(`RetAligned`). The divergence claim reads only the turns and the depth,
not the masks. -/
noncomputable def cbLoop : InfExec (openLTS LPQ EnvSpec.any) (cbS 0 0, [.callIn 64 [] [] 0 0, aEv]) where
  st k := (cbS (k % 5) (k / 5), cbLog k)
  lbl k := cbL (k % 5)
  start := rfl
  steps n := by
    refine ⟨?_, rfl⟩
    rcases (by omega : n % 5 = 0 ∨ n % 5 = 1 ∨ n % 5 = 2 ∨ n % 5 = 3 ∨ n % 5 = 4) with h | h | h | h | h
    · have h1 : (n + 1) % 5 = 1 := by omega
      have h2 : (n + 1) / 5 = n / 5 := by omega
      simp only [cbS, cbL, h, h1, h2]
      exact Step.callIn (rs := []) (bs := []) ⟨trivial, asmMemory_nop, by simp⟩
        ⟨1, _, "q", by rw [pqMemN_blocks]; rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ (by decide) .nil (.scalar rfl .nil) .none rfl .nil
        (Mem.not_envMeets_zero _ _)
    · have h1 : (n + 1) % 5 = 2 := by omega
      have h2 : (n + 1) / 5 = n / 5 := by omega
      simp only [cbS, cbL, h, h1, h2]
      exact step_retSome.1
    · have h1 : (n + 1) % 5 = 3 := by omega
      have h2 : (n + 1) / 5 = n / 5 := by omega
      simp only [cbS, cbL, h, h1, h2]
      exact step_intConst.1
    · have h1 : (n + 1) % 5 = 4 := by omega
      have h2 : (n + 1) / 5 = n / 5 := by omega
      simp only [cbS, cbL, h, h1, h2]
      exact step_retV.1
    · have h1 : (n + 1) % 5 = 0 := by omega
      have h2 : (n + 1) / 5 = n / 5 + 1 := by omega
      simp only [cbS, cbL, h, h1, h2]
      have he : recordEv [pFr (histN (n / 5) ++ [cEv])]
          (.retOut (some eight) (Snapshot.restrict snP (pqMemN (n / 5)).sharedMask)) = [pFr (histN (n / 5 + 1))] := by
        simp [recordEv, pFr, histN, pqMemN_mask]
      rw [← he, show pqMemN (n / 5 + 1) = (pqMemN (n / 5)).recordRet from rfl]
      exact Step.retOut (by simp [pFr]) rfl (.val (.int rfl)) (expose_ints_done (by simp) (pqMemN_closed _))
        (.done (sharedResolved_of_placed (pqMemN_placed _))) (pqMemN_snap _)

/-- **One operation calling back for ever is excused**: each callback
returns to it, so it stays pending, at depth 1, with infinitely many
turns there. -/
theorem cb_forever_excused : ¬ cbLoop.Progress (·.1.depth) (·.1.IsWait) := fun hp => by
  obtain ⟨n, hn⟩ := hp 0 1 fun k _ => by
    simp only [cbLoop]
    rcases (by omega : k % 5 = 0 ∨ k % 5 = 1 ∨ k % 5 = 2 ∨ k % 5 = 3 ∨ k % 5 = 4) with h | h | h | h | h <;>
      simp [h, cbS, State.depth]
  have h0 : (5 * n) % 5 = 0 := by omega
  have h1 : (5 * n) / 5 = n := by omega
  exact hn (5 * n) (by omega) (by simp only [cbLoop, h0, h1, cbS]; exact ⟨trivial, rfl⟩)

/-! `p`'s block calling back `g` (`while (1);`), which loops for ever in
the units, or `p` itself, whose own block then idles for ever one level
deeper. -/

def LPG : Linked := { LH with units := [{ unitH with functions := #[pF, gF] }] }

/-- `p` at 64 and `g` at 80, both shared. -/
def pgMem : Mem :=
  { blocks := fun b => if b = 0 then some (blk0 .untyped 1 1 (.function (some 0) "p") .unit (some 64) true)
      else if b = 1 then some (blk0 .untyped 1 1 (.function (some 0) "g") .unit (some 80) true) else none,
    next := 2, clock := 1, retMasks := [], handoffViews := [], vaSlots := fun _ _ => none, vaLive := fun _ _ => false, ambRep := id }

theorem pgMem_block {b : BlockId} {blk : Block} (h : pgMem.blocks b = some blk) :
    (b = 0 ∧ blk = blk0 .untyped 1 1 (.function (some 0) "p") .unit (some 64) true) ∨
      (b = 1 ∧ blk = blk0 .untyped 1 1 (.function (some 0) "g") .unit (some 80) true) := by
  by_cases h0 : b = 0
  · subst h0; simp [pgMem] at h; exact .inl ⟨rfl, h.symm⟩
  · by_cases h1 : b = 1
    · subst h1; simp [pgMem] at h; exact .inr ⟨rfl, h.symm⟩
    · simp [pgMem, h0, h1] at h

theorem pgMem_closed : Mem.EnvClosed pgMem := fun _ _ _ hb => by
  rcases pgMem_block hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl

theorem pgMem_placed : pgMem.AllPlaced := fun _ _ hb => by
  rcases pgMem_block hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl

def gAct : Act := Act.start 0 gF gBody

/-- The four states of `g`'s loop, as a callback of `p`'s block. -/
def gS : Nat → State
  | 0 => .stmt (.while gCond .null) K0 gAct [pFr [cEv]] pgMem
  | 1 => .expr (.src gCond) (.whileCond gCond .null) K0 gAct [pFr [cEv]] pgMem
  | 2 => .expr (.val (.int 1) []) (.whileCond gCond .null) K0 gAct [pFr [cEv]] pgMem
  | _ => .stmt .null (.loopWhile gCond .null K0) gAct [pFr [cEv]] pgMem

def gCbSt : Nat → State
  | 0 => .wait [pFr []] pgMem
  | k + 1 => gS (k % 4)

/-- `g` called back from `p`'s block, looping for ever. -/
def gCb : InfExec (openLTS LPG EnvSpec.any) (.wait [pFr []] pgMem, [.callIn 64 [] [] 0 0, aEv]) where
  st k := (gCbSt k, if k = 0 then [.callIn 64 [] [] 0 0, aEv] else [.callIn 64 [] [] 0 0, aEv, cEv])
  lbl k := if k = 0 then some cEv else none
  start := rfl
  steps n := by
    match n with
    | 0 =>
      refine ⟨?_, rfl⟩
      show Step LPG EnvSpec.any [.callIn 64 [] [] 0 0, aEv] (.wait [pFr []] pgMem) (some cEv)
        (.stmt gBody.body (.endBlock [] .stop) gAct (recordEv [pFr []] cEv) pgMem)
      exact Step.callIn (rs := []) (bs := []) ⟨trivial, asmMemory_nop, by simp⟩ ⟨1, _, "g", rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        (by decide) .nil (.scalar rfl .nil) .none rfl .nil (Mem.not_envMeets_zero _ _)
    | n + 1 =>
      refine ⟨?_, by simp⟩
      have h4 : (n + 1) % 4 = (n % 4 + 1) % 4 := by omega
      rcases (by omega : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3) with h | h | h | h <;>
        simp only [gCbSt, gS, h4, h, Nat.add_one_ne_zero, ↓reduceIte]
      · exact Step.whileS
      · refine Step.exprStep ?_ (by simp [PlugRed, RExpr.isBuiltin]; exact .here) .intConst
        rintro ⟨n, ty, kids, r', e', hp, -⟩
        cases hp
      · exact Step.whileV (b := true) rfl
      · exact Step.nullWhile

/-- **A callback looping in the units is not excused**: after the
callback starts, the environment takes no turn, so this execution, which
starts at the block's turn (after the entry and `aEv`), makes progress.
`CallInTotal.total` would rule out the execution from the entry that
ends with it (the units' divergence). -/
theorem g_cb_progress : gCb.Progress (·.1.depth) (·.1.IsWait) := fun i D _ =>
  ⟨1, fun k hk ⟨hw, _⟩ => by
    match k, hk with
    | k + 1, _ =>
      simp only [gCb, gCbSt, gS] at hw
      split at hw <;> exact hw⟩

def pCbSt : Nat → State
  | 0 => .wait [pFr []] pgMem
  | 1 => .stmt pBody.body K0 pAct [pFr [hCall]] pgMem
  | 2 => .stmt .null (.seq pStmts (.endBlock [] K0)) pAct [pFr [hCall]] pgMem
  | 3 => .stmt (.asm nopInfo #[] #[]) KA pAct [pFr [hCall]] pgMem
  | _ => .wait [pFr [], pFr [hCall, aEv]] pgMem.pushView

def pCbLog : Nat → List Event
  | 0 => [.callIn 64 [] [] 0 0, aEv]
  | 1 | 2 | 3 => [.callIn 64 [] [] 0 0, aEv, hCall]
  | _ => [.callIn 64 [] [] 0 0, aEv, hCall, aEv]

/-- `p` called back from its own block, its inner block then idling for
ever, at depth 2. -/
def pCb : InfExec (openLTS LPG EnvSpec.any) (.wait [pFr []] pgMem, [.callIn 64 [] [] 0 0, aEv]) where
  st k := (pCbSt k, pCbLog k)
  lbl k := if k = 0 then some hCall else if k = 3 then some aEv else none
  start := rfl
  steps n := by
    match n with
    | 0 =>
      exact ⟨Step.callIn (rs := []) (bs := []) ⟨trivial, asmMemory_nop, by simp⟩ ⟨0, _, "p", rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        (by decide) .nil (.scalar rfl .nil) .none rfl .nil (Mem.not_envMeets_zero _ _), rfl⟩
    | 1 => exact ⟨Step.block .nil, rfl⟩
    | 2 => exact ⟨Step.nullSeq, rfl⟩
    | 3 =>
      exact ⟨Step.asmS0 rfl .refl pgMem_placed (asmMemory_nop ▸ .memory (expose_ints_done (by simp) pgMem_closed))
        trivial, rfl⟩
    | n + 4 => exact ⟨Step.asmIdle, by simp [pCbLog]⟩

/-- **A callback waiting for ever in a deeper operation is excused**:
the inner block stays pending at depth 2, with infinitely many turns
there. -/
theorem p_cb_excused : ¬ pCb.Progress (·.1.depth) (·.1.IsWait) := fun hp => by
  obtain ⟨n, hn⟩ := hp 4 2 fun k hk => by
    match k, hk with
    | k + 4, _ => simp [pCb, pCbSt, State.depth]
  exact hn (n + 4) (by omega) ⟨by simp [pCb, pCbSt, State.IsWait], by simp [pCb, pCbSt, State.depth]⟩

/-! ### The entry's memory is the memory before its operations

`p` called again after its first call has returned (as in
`pq_later_breaks`), with entry operations that write 1 to `dBlk`'s
byte at 96. The block's `exit` and its trap at the first turn happen
in that call, and `ends` and `trap` receive the entry: its memory is
the one before the write, whose byte at 96 is 0. A specification
whose `ends` (`wEndsSpec`) or `trap` (`wTrapSpec`) asks for the byte
the write leaves, 1, is refused (`pqW_ends_before_ops`,
`pqW_trap_before_ops`). -/

/-- The memory the second call starts from: `pqMem` after the first
call's callback and return. -/
abbrev mR : Mem := pqMem.pushView.recordRet.popView.recordRet

/-- The trace before the second call. -/
def logR : List Event := pqLog ++ pqRun

/-- The byte at 96 in `mR`'s view is 0. -/
theorem mR_byte96 {v : BitVec 8} (h : mR.sharedView.byte 96 v) : v = 0 := by
  obtain ⟨b, blk, base, ⟨hb, -, -, -, ha, h1, h2⟩, hv⟩ := h
  rcases pqMem_block hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · cases ha; simp [blk0] at h2
  · cases ha; simp [blk0] at h2
  · cases ha
    simp [Mem.intByte, dBlk, blk0] at hv
    exact hv.symm

/-- The second call's steps to its block, from any trace. -/
theorem pqW_to_block {lg} :
    Star SPQ (.wait [] mR, lg) [.callIn 64 [] [.write 96 1] 0 0, aEv]
      (.wait [pFr []] dSet.pushView, lg ++ [.callIn 64 [] [.write 96 1] 0 0, aEv]) := by
  have h1 : ∀ lg, Step LPQ cbE lg (.wait [] mR) (some (.callIn 64 [] [.write 96 1] 0 0))
      (.stmt pBody.body K0 pAct [] dSet) :=
    fun _ => Step.callIn (rs := []) (bs := []) trivial ⟨0, _, "p", rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ (by decide) d_write
      (.scalar rfl .nil) .none rfl .nil (Mem.not_envMeets_zero _ _)
  have h2 : ∀ lg, Step LPQ cbE lg (.stmt pBody.body K0 pAct [] dSet) none
      (.stmt .null (.seq pStmts (.endBlock [] K0)) pAct [] dSet) := fun _ => Step.block .nil
  have h3 : ∀ lg, Step LPQ cbE lg (.stmt .null (.seq pStmts (.endBlock [] K0)) pAct [] dSet) none
      (.stmt (.asm nopInfo #[] #[]) KA pAct [] dSet) := fun _ => Step.nullSeq
  have h4 : ∀ lg, Step LPQ cbE lg (.stmt (.asm nopInfo #[] #[]) KA pAct [] dSet) (some aEv) (.wait [pFr []] dSet.pushView) :=
    fun _ => Step.asmS0 rfl .refl dSet_placed (asmMemory_nop ▸ .memory (expose_ints_done (by simp) dSet_closed)) trivial
  simpa using Star.step (spq_step (h1 lg)) (Star.step (spq_step (h2 _)) (Star.step (spq_step (h3 _))
    (Star.step (spq_step (h4 _)) (.refl _))))

/-- `ends` asks for the byte the write leaves. -/
def wEndsSpec : CallSpec where
  pre _ := True
  post _ _ _ _ := True
  ends e _ := e.mem.byte 96 1
  trap _ _ := True

/-- `trap` asks for the byte the write leaves. -/
def wTrapSpec : CallSpec where
  pre _ := True
  post _ _ _ _ := True
  ends _ _ := True
  trap e _ := e.mem.byte 96 1

/-- **`ends` receives the memory before the write**: the block's `exit`
happens, and the entry's byte at 96 is 0. -/
theorem pqW_ends_before_ops : ¬ CallInTotal LPQ cbE wEndsSpec [] mR logR 64 [] [.write 96 1] 0 0 := fun hT => by
  have hx : ∀ lg, Step LPQ cbE lg (.wait [pFr []] dSet.pushView) (some (.exit 0 [])) .halted :=
    fun _ => Step.exit ⟨.inr (.inr ⟨rfl, rfl⟩), by simp [asmRespOK]⟩ .nil
  have := hT.halt [aEv] _ _ _ (pqW_to_block (lg := logR)) (spq_step (hx _)) (by simp [InCall, invDepth, aEv]) rfl
  exact absurd (mR_byte96 this) (by decide)

/-- **`trap` receives the memory before the write**: the block traps at
its first turn, and the entry's byte at 96 is 0. -/
theorem pqW_trap_before_ops : ¬ CallInTotal LPQ cbE wTrapSpec [] mR logR 64 [] [.write 96 1] 0 0 := fun hT => by
  have ht : ∀ lg, Step LPQ cbE lg (.wait [pFr []] dSet.pushView) none .trapped := fun _ => Step.asmTrap trivial
  have := hT.trap [aEv] _ _ _ (pqW_to_block (lg := logR)) (spq_step (ht _)) (by simp [InCall, invDepth, aEv]) rfl
  exact absurd (mR_byte96 this) (by decide)

end VerifiedCC.C.SemTestsCallSpecCb
