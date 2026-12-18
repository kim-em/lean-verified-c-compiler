/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.C.SemTestsCallSpecBase

/-!
# Tests of the function specifications with callbacks (#239)

More tests of `C.CallInTotal` (`VerifiedCCSpec/C/CallSpec.lean`) and of
the environment-progress premise (`VerifiedCCSpec/Sem/Progress.lean`),
with callbacks and environment turns:

* undefined behaviour at entry: `k_entry_unsafe` (the parameter of
  `int k(int x)` cannot be placed: `Step.callInUB`, `CallInTotal.safe`
  at the empty invocation trace);
* a nested callback's return is not the invocation's: `pq_nested` (`p`
  returns 7 after its `asm` block calls `q` back, which returns 8;
  `CallInTotal.ret`'s `invDepth` premise), on the executions `pq_runs`
  shows exist;
* undefined behaviour inside a callback: `pqN_unsafe` (`q` is
  `_Noreturn`);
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

/-! ### Undefined behaviour at entry

`int k(int x) { return 7; }`, called in a memory in which no placement
exists (a private block as large as the address space), so its parameter
cannot be allocated: the call in is undefined (`Step.callInUB`). -/

/-- A private block as large as the address space, unplaced. -/
def bigBlk : Block := blk0 Mem.addrBound 1 (.object true) .unit none false

/-- No placement exists of a memory holding `bigBlk`. -/
theorem no_consistent_big {m : Mem} {b : BlockId} (hb : m.blocks b = some bigBlk) (pl : BlockId → Nat) :
    ¬ m.Consistent pl := by
  intro hc
  have := hc.1 b bigBlk hb
  simp only [bigBlk, blk0] at this
  omega

def kParam : Param := ⟨{ name := "x", type := intTy, align := 4, loc := default }, intTy, false, none⟩

def kBody : FunctionBody := { params := #[kParam], locals := #[], knr := false, body := .ret (some (ex (.intConst 7))) }

def kF : FunctionDecl := { fd "k" .external .external (some kBody) with type := .mk intTy [intTy] false true }

def LK : Linked := { LH with units := [{ unitH with functions := #[kF] }] }

/-- `k`'s block at 64 and `bigBlk`. -/
def kMem : Mem :=
  { blocks := fun b => if b = 0 then some (blk0 1 1 (.function (some 0) "k") .unit (some 64) true)
      else if b = 1 then some bigBlk else none,
    next := 2, clock := 1, vaSlots := fun _ _ => none, vaLive := fun _ _ => false }

/-- `k`'s parameter has no binding in `kMem`, nor in any memory that
keeps `bigBlk` at 1 and allocates elsewhere. -/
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
theorem k_entry_ub : Star (openLTS LK EnvSpec.any) (.wait [] kMem, []) [.callIn 64 [.mk 32 7] []]
    (.wrong, [.callIn 64 [.mk 32 7] []]) := by
  have h1 : (openLTS LK EnvSpec.any).step (.wait [] kMem, []) (some (.callIn 64 [.mk 32 7] []))
      (.wrong, [.callIn 64 [.mk 32 7] []]) :=
    ⟨Step.callInUB trivial ⟨0, _, "k", rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ (by decide +kernel) .nil
      (.cons (OfAbi.int (k := .int) (n := 4) (v := 7) (by decide) rfl rfl) .nil) (fun ⟨_, _, _, h⟩ => k_no_bind h), rfl⟩
  simpa using Star.step h1 (.refl _)

/-- **Undefined behaviour at entry is rejected** (`CallInTotal.safe`, at
the empty invocation trace): every other outcome is allowed. -/
theorem k_entry_unsafe : ¬ CallInTotal LK EnvSpec.any anySpec [] kMem [] 64 [.mk 32 7] [] := fun hT =>
  hT.safe [] _ k_entry_ub (by simp [InCall, invDepth]) trivial

/-! ### Generic step lemmas

The steps of `return n;` for an `int` constant `n`, in any link,
continuation and stack: each either takes the next state or ends the
execution (`Dead`), which is all a statement about returns needs. -/

/-- A state with no step: undefined behaviour, a contract violation, the
end of the process or a trap. -/
def Dead : State → Prop
  | .wrong | .envWrong | .trapped | .halted => True
  | _ => False

theorem dead_no_step {L E log s l s'} (hd : Dead s) (h : Step L E log s l s') : False := by
  cases s <;> simp only [Dead] at hd <;> cases h

theorem dead_star {L E} {c t c'} (h : Star (openLTS L E) c t c') (hd : Dead c.1) : t = [] ∧ c' = c := by
  cases h with
  | refl => exact ⟨rfl, rfl⟩
  | step h' _ => exact (dead_no_step hd h'.1).elim

theorem stepRetN {L E log} {n : Int} {k a stk m l s'}
    (h : Step L E log (.stmt (.ret (some (ex (.intConst n)))) k a stk m) l s') :
    l = none ∧ s' = .expr (.src (ex (.intConst n))) .ret k a stk m := by
  cases h
  all_goals first | exact ⟨rfl, rfl⟩ | skip

theorem noRedN {X m} {n : Int} (h : ¬∃ r' m', Red X (.src (ex (.intConst n))) m r' m') : False := h ⟨_, _, .intConst⟩

theorem stepSrcN {L E log} {n : Int} {k a stk m l s'}
    (h : Step L E log (.expr (.src (ex (.intConst n))) .ret k a stk m) l s') :
    (l = none ∧ s' = .expr (.val (.int n) []) .ret k a stk m) ∨ Dead s' := by
  cases h
  step_inv
  all_goals first
    | exact .inl ⟨rfl, rfl⟩
    | exact .inr trivial
    | exact .inl ⟨trivial, rfl⟩
    | exact (noRedN (by assumption)).elim
    | (exfalso; simp_all [kidsOf, vmKids])

theorem stepValN {L E log} {n : Int} {k a stk m l s'}
    (h : Step L E log (.expr (.val (.int n) []) .ret k a stk m) l s') :
    (l = none ∧ s' = .ret (.int n) k a stk m) ∨ Dead s' := by
  cases h
  all_goals try unfold ExprConflict at *
  all_goals try simp only [plugRed_val, plugRet_val, plug_val] at *
  all_goals cases_heads [Plug2, Exists, And, Eq]
  all_goals cases_heads [Plug, Red, RedUB, VolStep, AtomicStep, AtomicVolStep, VolRMW, VolRMWRedex, AtomicRedex, VolRedex, AtomicUBSome, CallStep, BFRedex]
  all_goals first
    | exact .inl ⟨rfl, rfl⟩
    | exact .inr trivial
    | exact .inl ⟨trivial, rfl⟩
    | exact .inl ⟨trivial, trivial⟩

/-- A return of an `int` to the environment. -/
theorem stepOutN {L E log} {n : Int} {k a stk m l s'} (hs : CallerStack stk)
    (h : Step L E log (.ret (.int n) k a stk m) l s') :
    (∃ r m₁ m₃, l = some (.retOut r) ∧ s' = .wait (recordEv stk (.retOut r)) m₃ ∧
      ToAbiRet L (L.comps a.unit) (L.enums a.unit) m a.fn.type.ret.ty.nonAtomic (.int n) m₁ r ∧
      (m₁.freeAll k.scopes).ExposeClosure [.int n] m₃) ∨ Dead s' := by
  cases h
  all_goals try (simp [CallerStack] at hs; done)
  all_goals first | exact .inr trivial | skip
  case retOut h₁ _ h₂ => exact .inl ⟨_, _, _, rfl, rfl, h₂, h₁⟩

/-- An `int` function's return value, as an ABI value. -/
theorem toAbiRet_int {L : Linked} {cs es m m₁ r} {n : Int} (hT : L.target = T)
    (h : ToAbiRet L cs es m (.int .int) (.int n) m₁ r) : m₁ = m ∧ r = some (.mk 32 (BitVec.ofInt 32 n)) := by
  cases h with
  | val h =>
    cases h with
    | int hn =>
      rw [hT] at hn
      have : scalarSize T (.int .int) = some 4 := rfl
      rw [this] at hn; cases hn
      exact ⟨rfl, rfl⟩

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

/-- In a complete placement, revealing more changes nothing. -/
theorem revealMore_placed {m m₀} (hp : m.AllPlaced) (h : Mem.RevealMore m m₀) : m₀ = m := by
  induction h with
  | refl => rfl
  | step hr _ ih =>
    cases hr with
    | known => exact ih hp
    | fresh hb ha hn => have := hp _ _ hb ha; simp [hn] at this

/-! ### A nested callback

`int p() { asm ("nop"); return 7; }` and `int q() { return 8; }`, both
shared. During `p`'s block the environment calls `q` back, which returns
8, and then ends the block, and `p` returns 7. The environment `cbE`
allows exactly that during the block (its response check sees what has
happened during it). -/

def eight : AbiVal := .mk 32 8

def pStmts : List Stmt := [.asm nopInfo #[] #[], .ret (some (ex (.intConst 7)))]

def pBody : FunctionBody := { params := #[], locals := #[], knr := false, body := .block #[] pStmts.toArray }

def pF : FunctionDecl := { fd "p" .external .external (some pBody) with type := .mk intTy [] false false }

def qBody : FunctionBody := { params := #[], locals := #[], knr := false, body := .ret (some (ex (.intConst 8))) }

def qF : FunctionDecl := { fd "q" .external .external (some qBody) with type := .mk intTy [] false false }

def LPQ : Linked := { LH with units := [{ unitH with functions := #[pF, qF] }] }

def pAct : Act := Act.start 0 pF pBody
def qAct : Act := Act.start 0 qF qBody

/-- `p`'s block at 64 and `q`'s at 80, both shared. -/
def pqMem : Mem :=
  { blocks := fun b => if b = 0 then some (blk0 1 1 (.function (some 0) "p") .unit (some 64) true)
      else if b = 1 then some (blk0 1 1 (.function (some 0) "q") .unit (some 80) true) else none,
    next := 2, clock := 1, vaSlots := fun _ _ => none, vaLive := fun _ _ => false }

theorem pqMem_block {b : BlockId} {blk : Block} (h : pqMem.blocks b = some blk) :
    (b = 0 ∧ blk = blk0 1 1 (.function (some 0) "p") .unit (some 64) true) ∨
      (b = 1 ∧ blk = blk0 1 1 (.function (some 0) "q") .unit (some 80) true) := by
  by_cases h0 : b = 0
  · subst h0; simp [pqMem] at h; exact .inl ⟨rfl, h.symm⟩
  · by_cases h1 : b = 1
    · subst h1; simp [pqMem] at h; exact .inr ⟨rfl, h.symm⟩
    · simp [pqMem, h0, h1] at h

theorem pqMem_closed : Mem.EnvClosed pqMem := fun _ _ _ hb => by
  rcases pqMem_block hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl

theorem pqMem_placed : pqMem.AllPlaced := fun _ _ hb _ => by
  rcases pqMem_block hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl

theorem pq_target {fa u d body} (h : CallInTarget LPQ pqMem fa u d body) :
    (fa = 64 ∧ u = 0 ∧ d = pF ∧ body = pBody) ∨ (fa = 80 ∧ u = 0 ∧ d = qF ∧ body = qBody) := by
  obtain ⟨b, blk, f, hb, -, -, ha, hk, hdef, -⟩ := h
  rcases pqMem_block hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · cases hk; cases ha
    have h' : LPQ.funDefIn 0 "p" = some (pF, pBody) := rfl
    rw [h'] at hdef; cases hdef; exact .inl ⟨rfl, rfl, rfl, rfl⟩
  · cases hk; cases ha
    have h' : LPQ.funDefIn 0 "q" = some (qF, qBody) := rfl
    rw [h'] at hdef; cases hdef; exact .inr ⟨rfl, rfl, rfl, rfl⟩

/-- The contract of the block: a callback of `q` first, then its end
once `q` has returned 8; nothing else. -/
def cbAsm : AsmContract where
  allowed _ _ hist ev := (hist = [] ∧ ev = .callIn 80 [] []) ∨
    (hist = [.callIn 80 [] [], .retOut (some eight)] ∧ ev = .asmRet [] [] none)

def cbE : EnvSpec := { asm := fun _ => cbAsm }

/-- The continuations of `p`'s activation: its top level, after the
block, and the rest of the block after its `asm` and after its return. -/
def K0 : Cont := .endBlock [] .stop
def KA : Cont := .seq [.ret (some (ex (.intConst 7)))] (.endBlock [] K0)
def KR : Cont := .seq [] (.endBlock [] K0)

/-- `p`'s block, with what has happened during it. -/
def pFr (hist : List Event) : Frame := .asm nopInfo [] hist [] [] KA pAct

def aEv : Event := .asm nopInfo []
def cEv : Event := .callIn 80 [] []

/-- The invocation's trace before `p`'s own return. -/
def T4 : List Event := [aEv, cEv, .retOut (some eight), .asmRet [] [] none]

/-- The states of the call of `p` at 64 from `(.wait [] pqMem, _)`, with
the invocation's trace so far, up to `p`'s return. -/
inductive PQ : State → List Event → Prop
  | p0 : PQ (.stmt pBody.body K0 pAct [] pqMem) []
  | p1 : PQ (.stmt .null (.seq pStmts (.endBlock [] K0)) pAct [] pqMem) []
  | p2 : PQ (.stmt (.asm nopInfo #[] #[]) KA pAct [] pqMem) []
  | w1 : PQ (.wait [pFr []] pqMem) [aEv]
  | q0 : PQ (.stmt qBody.body K0 qAct [pFr [cEv]] pqMem) [aEv, cEv]
  | q1 : PQ (.expr (.src (ex (.intConst 8))) .ret K0 qAct [pFr [cEv]] pqMem) [aEv, cEv]
  | q2 : PQ (.expr (.val (.int 8) []) .ret K0 qAct [pFr [cEv]] pqMem) [aEv, cEv]
  | q3 : PQ (.ret (.int 8) K0 qAct [pFr [cEv]] pqMem) [aEv, cEv]
  | w2 : PQ (.wait [pFr [cEv, .retOut (some eight)]] pqMem) [aEv, cEv, .retOut (some eight)]
  | p3 : PQ (.stmt .null KA pAct [] pqMem) T4
  | p4 : PQ (.stmt (.ret (some (ex (.intConst 7)))) KR pAct [] pqMem) T4
  | p5 : PQ (.expr (.src (ex (.intConst 7))) .ret KR pAct [] pqMem) T4
  | p6 : PQ (.expr (.val (.int 7) []) .ret KR pAct [] pqMem) T4
  | p7 : PQ (.ret (.int 7) KR pAct [] pqMem) T4

abbrev SPQ := openLTS LPQ cbE

theorem asmMemory_nop : asmMemory nopInfo = true := by decide

/-- A response `cbAsm` does not allow, at the hypothesis that says it does. -/
macro "not_allowed" : tactic => `(tactic| (
  first
    | (obtain ⟨h1, h2⟩ | ⟨h1, h2⟩ := ‹(cbE.asm _).allowed _ _ _ _› <;>
        first | (cases h1; done) | (cases h2; done))
    | (obtain ⟨⟨h1, h2⟩ | ⟨h1, h2⟩, -⟩ := ‹ContractOK cbE _ _ _› <;>
        first | (cases h1; done) | (cases h2; done))))

/-- Each step of the call either takes the next state, with its event,
or ends the execution, or is `p`'s own return of 7. -/
theorem pq_step {log s t l s'} (hr : PQ s t) (h : Step LPQ cbE log s l s') :
    PQ s' (t ++ l.toList) ∨ Dead s' ∨ (t = T4 ∧ l = some (.retOut (some seven)) ∧ s' = .wait [] pqMem) := by
  cases hr
  case p0 =>
    cases h
    all_goals first | exact .inr (.inl trivial) | skip
    case block ha => cases ha; exact .inl .p1
  case p1 =>
    cases h
    all_goals first | exact .inr (.inl trivial) | skip
    case nullSeq => exact .inl .p2
  case p2 =>
    cases h
    all_goals first | exact .inr (.inl trivial) | skip
    case asmS0 =>
      obtain rfl := revealMore_placed pqMem_placed ‹Mem.RevealMore _ _›
      have hsh := ‹AsmShare _ _ _ _›
      rw [asmMemory_nop] at hsh
      cases hsh with
      | memory hx => obtain rfl := expose_ints (by simp) pqMem_closed hx; exact .inl .w1
    case asmS => simp at *
  case w1 =>
    cases h
    all_goals first | exact .inr (.inl trivial) | skip
    case callIn =>
      obtain ⟨⟨h1, h2⟩ | ⟨h1, -⟩, -⟩ := ‹ContractOK cbE _ _ _›
      · cases h2
        rcases pq_target ‹CallInTarget _ _ _ _ _ _› with ⟨h, -⟩ | ⟨-, rfl, rfl, rfl⟩
        · cases h
        · cases ‹Mem.EnvOps _ _ _ _›; cases ‹OfAbiList _ _ _ _ _ _ _ _›; cases ‹BindParams _ _ _ _ _ _ _ _›
          exact .inl .q0
      · cases h1
    case callInVol =>
      rcases pq_target ‹CallInTarget _ _ _ _ _ _› with ⟨-, -, rfl, rfl⟩ | ⟨-, -, rfl, rfl⟩
      all_goals exact absurd ‹hasVolParam _ = true› (by decide)
    case asmIdle => exact .inl .w1
    all_goals not_allowed
  case q0 =>
    obtain ⟨rfl, rfl⟩ := stepRetN (n := 8) h; exact .inl .q1
  case q1 =>
    rcases stepSrcN h with ⟨rfl, rfl⟩ | hd
    · exact .inl .q2
    · exact .inr (.inl hd)
  case q2 =>
    rcases stepValN h with ⟨rfl, rfl⟩ | hd
    · exact .inl .q3
    · exact .inr (.inl hd)
  case q3 =>
    rcases stepOutN (h := h) (by exact trivial) with ⟨r, m₁, m₃, rfl, rfl, hr, hx⟩ | hd
    · obtain ⟨rfl, rfl⟩ := toAbiRet_int rfl hr
      obtain rfl := expose_ints (by simp) pqMem_closed hx
      exact .inl .w2
    · exact .inr (.inl hd)
  case w2 =>
    cases h
    all_goals first | exact .inr (.inl trivial) | skip
    case asmRet =>
      obtain ⟨h1, -⟩ | ⟨-, h2⟩ := ‹(cbE.asm _).allowed _ _ _ _›
      · cases h1
      · cases h2; cases ‹Mem.AsmOps _ _ _ _ _ _›; cases ‹OfAbiList _ _ _ _ _ _ _ _›; cases ‹AsmStores _ _ _ _ _›
        exact .inl .p3
    case asmIdle => exact .inl .w2
    all_goals not_allowed
  case p3 =>
    cases h
    all_goals first | exact .inr (.inl trivial) | skip
    case nullSeq => exact .inl .p4
  case p4 =>
    obtain ⟨rfl, rfl⟩ := stepRetN (n := 7) h; exact .inl .p5
  case p5 =>
    rcases stepSrcN h with ⟨rfl, rfl⟩ | hd
    · exact .inl .p6
    · exact .inr (.inl hd)
  case p6 =>
    rcases stepValN h with ⟨rfl, rfl⟩ | hd
    · exact .inl .p7
    · exact .inr (.inl hd)
  case p7 =>
    rcases stepOutN (h := h) (by exact trivial) with ⟨r, m₁, m₃, rfl, rfl, hr, hx⟩ | hd
    · obtain ⟨rfl, rfl⟩ := toAbiRet_int rfl hr
      obtain rfl := expose_ints (by simp) pqMem_closed hx
      exact .inr (.inr ⟨rfl, rfl, rfl⟩)
    · exact .inr (.inl hd)

theorem pq_star {c tr c'} (h : Star SPQ c tr c') : ∀ {t}, PQ c.1 t →
    PQ c'.1 (t ++ tr) ∨ Dead c'.1 ∨ ∃ rest, t ++ tr = T4 ++ .retOut (some seven) :: rest := by
  induction h with
  | refl => intro t hr; exact .inl (by simpa using hr)
  | @step c₁ c₂ c₃ l tr' hst hrest ih =>
    intro t hr
    rcases pq_step hr hst.1 with h' | h' | ⟨rfl, rfl, -⟩
    · simpa using ih h'
    · rw [(dead_star hrest h').2]; exact .inr (.inl h')
    · exact .inr (.inr ⟨tr', by simp⟩)

/-- The call in: `p` starts, or the execution ends. -/
theorem pq_entry {log tr c} (h : Star SPQ (.wait [] pqMem, log) (.callIn 64 [] [] :: tr) c) :
    ∃ c₁, Star SPQ c₁ tr c ∧ (PQ c₁.1 [] ∨ Dead c₁.1) := by
  generalize hc : ((.wait [] pqMem, log) : State × List Event) = c₀ at h
  generalize he : Event.callIn 64 [] [] :: tr = tr₀ at h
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
        rcases pq_target ‹CallInTarget _ _ _ _ _ _› with ⟨-, rfl, rfl, rfl⟩ | ⟨h, -⟩
        · cases ‹Mem.EnvOps _ _ _ _›; cases ‹OfAbiList _ _ _ _ _ _ _ _›; cases ‹BindParams _ _ _ _ _ _ _ _›
          exact .inl .p0
        · cases h
      case callInVol =>
        rcases pq_target ‹CallInTarget _ _ _ _ _ _› with ⟨-, -, rfl, rfl⟩ | ⟨-, -, rfl, rfl⟩
        all_goals exact absurd ‹hasVolParam _ = true› (by decide)

/-- `p`'s specification: it returns 7, after the callback's events. -/
def pqSpec : CallSpec where
  pre _ := True
  post _ r _ tr := r = some seven ∧ tr = T4 ++ [.retOut (some seven)]
  ends _ _ := True
  trap _ _ := True

theorem getLast_concat {α} {t l : List α} {x : α} (h : t ++ [x] = l) : t = l.dropLast ∧ l.getLast? = some x := by
  subst h; simp

/-- A return the invocation's trace ends with is `p`'s own: the
callback's return of 8 is inside it, and every later return comes after
`p`'s, which closes the invocation. -/
theorem pq_ret : ∀ t r c stk' m', Star SPQ (.wait [] pqMem, []) (.callIn 64 [] [] :: t ++ [.retOut r]) c →
    invDepth 0 t = some 0 → c.1 = .wait stk' m' →
      pqSpec.post ⟨[], [], [], pqMem.envView⟩ r m'.envView (t ++ [.retOut r]) := by
  intro t r c stk' m' h hd hc
  obtain ⟨c₁, h1, hp | hdead⟩ := pq_entry h
  · rcases pq_star h1 hp with hq | hdead | ⟨rest, hrest⟩
    · rw [hc] at hq
      generalize hx : [] ++ (t ++ [.retOut r]) = x at hq
      simp only [List.nil_append] at hx
      cases hq
      · obtain ⟨-, h2⟩ := getLast_concat hx; simp [aEv] at h2
      · obtain ⟨rfl, -⟩ := getLast_concat hx; simp [invDepth, aEv, cEv] at hd
    · rw [hc] at hdead; exact hdead.elim
    · simp only [List.nil_append] at hrest
      rcases List.eq_nil_or_concat rest with rfl | ⟨rest', x, rfl⟩
      · obtain ⟨rfl, h2⟩ := getLast_concat hrest
        simp at h2; subst h2
        exact ⟨rfl, by simp⟩
      · have hrest' : t ++ [.retOut r] = (T4 ++ .retOut (some seven) :: rest') ++ [x] := by simpa using hrest
        obtain ⟨rfl, -⟩ := List.append_inj' hrest' rfl
        simp [T4, invDepth, aEv, cEv] at hd
  · obtain ⟨-, rfl⟩ := dead_star h1 hdead
    rw [hc] at hdead; exact hdead.elim

/-- **A nested callback's return is not the invocation's**
(`CallInTotal.ret`, the `invDepth` premise): `p` meets `pqSpec`, whose
postcondition holds only of `p`'s own return of 7 after the callback's
events, when it meets the specification that allows everything. The
callback's return of 8, and a return after `p`'s (the environment may
call `q` again at the top level, `pq_runs`), are excluded by the
premise. Stated from the other fields' proof, which this file does not
give: the return field is the one tested. -/
theorem pq_nested (hT : CallInTotal LPQ cbE anySpec [] pqMem [] 64 [] []) :
    CallInTotal LPQ cbE pqSpec [] pqMem [] 64 [] [] :=
  { hT with ret := pq_ret }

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

def pqRun : List Event := .callIn 64 [] [] :: T4 ++ [.retOut (some seven)]

theorem pq_to_ret :
    Star SPQ (.wait [] pqMem, []) pqRun (.wait [] pqMem, pqRun) := by
  have h1 : SPQ.step (.wait [] pqMem, []) (some (.callIn 64 [] []))
      (.stmt pBody.body K0 pAct [] pqMem, [.callIn 64 [] []]) :=
    ⟨Step.callIn (bs := []) trivial ⟨0, _, "p", rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ (by decide) .nil .nil rfl .nil, rfl⟩
  have h2 : SPQ.step (.stmt pBody.body K0 pAct [] pqMem, [.callIn 64 [] []]) none
      (.stmt .null (.seq pStmts (.endBlock [] K0)) pAct [] pqMem, [.callIn 64 [] []]) :=
    ⟨Step.block .nil, rfl⟩
  have h3 : SPQ.step (.stmt .null (.seq pStmts (.endBlock [] K0)) pAct [] pqMem, [.callIn 64 [] []]) none
      (.stmt (.asm nopInfo #[] #[]) KA pAct [] pqMem, [.callIn 64 [] []]) := ⟨Step.nullSeq, rfl⟩
  have h4 : SPQ.step (.stmt (.asm nopInfo #[] #[]) KA pAct [] pqMem, [.callIn 64 [] []]) (some aEv)
      (.wait [pFr []] pqMem, [.callIn 64 [] [], aEv]) :=
    ⟨Step.asmS0 rfl .refl pqMem_placed (asmMemory_nop ▸ .memory (expose_ints_done (by simp) pqMem_closed)) trivial, rfl⟩
  have h5 : SPQ.step (.wait [pFr []] pqMem, [.callIn 64 [] [], aEv]) (some cEv)
      (.stmt qBody.body K0 qAct [pFr [cEv]] pqMem, [.callIn 64 [] [], aEv, cEv]) :=
    ⟨Step.callIn (bs := []) ⟨.inl ⟨rfl, rfl⟩, rfl, by simp⟩ ⟨1, _, "q", rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      (by decide) .nil .nil rfl .nil, rfl⟩
  have h6 : SPQ.step (.ret (.int 8) K0 qAct [pFr [cEv]] pqMem, [.callIn 64 [] [], aEv, cEv])
      (some (.retOut (some eight))) (.wait [pFr [cEv, .retOut (some eight)]] pqMem,
        [.callIn 64 [] [], aEv, cEv, .retOut (some eight)]) :=
    ⟨Step.retOut (by simp [pFr]) (.val (.int rfl)) (expose_ints_done (by simp) pqMem_closed), rfl⟩
  have h7 : SPQ.step (.wait [pFr [cEv, .retOut (some eight)]] pqMem, [.callIn 64 [] [], aEv, cEv, .retOut (some eight)])
      (some (.asmRet [] [] none)) (.stmt .null KA pAct [] pqMem, .callIn 64 [] [] :: T4) :=
    ⟨Step.asmRet (.inr ⟨rfl, rfl⟩) .nil .nil .nil, rfl⟩
  have h8 : SPQ.step (.stmt .null KA pAct [] pqMem, .callIn 64 [] [] :: T4) none
      (.stmt (.ret (some (ex (.intConst 7)))) KR pAct [] pqMem, .callIn 64 [] [] :: T4) := ⟨Step.nullSeq, rfl⟩
  have h9 : SPQ.step (.ret (.int 7) KR pAct [] pqMem, .callIn 64 [] [] :: T4) (some (.retOut (some seven)))
      (.wait [] pqMem, pqRun) :=
    ⟨Step.retOut (by simp) (.val (.int rfl)) (expose_ints_done (by simp) pqMem_closed), rfl⟩
  have := Star.step h1 (Star.step h2 (Star.step h3 (Star.step h4 (Star.step h5 (Star.trans retN_star
    (Star.step h6 (Star.step h7 (Star.step h8 (Star.trans retN_star (Star.step h9 (.refl _)))))))))))
  simpa [pqRun, T4] using this

/-- The run, and then a call of `q` at the top level, which returns 8
after the invocation of `p` has ended. -/
theorem pq_runs :
    Star SPQ (.wait [] pqMem, []) (pqRun ++ [cEv, .retOut (some eight)])
      (.wait [] pqMem, pqRun ++ [cEv, .retOut (some eight)]) := by
  have h1 : SPQ.step (.wait [] pqMem, pqRun) (some cEv) (.stmt qBody.body K0 qAct [] pqMem, pqRun ++ [cEv]) :=
    ⟨Step.callIn (bs := []) trivial ⟨1, _, "q", rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ (by decide) .nil .nil rfl .nil, rfl⟩
  have h2 : SPQ.step (.ret (.int 8) K0 qAct [] pqMem, pqRun ++ [cEv]) (some (.retOut (some eight)))
      (.wait [] pqMem, pqRun ++ [cEv, .retOut (some eight)]) :=
    ⟨Step.retOut (by simp) (.val (.int rfl)) (expose_ints_done (by simp) pqMem_closed), by simp⟩
  simpa using Star.trans pq_to_ret (Star.step h1 (Star.trans retN_star (Star.step h2 (.refl _))))

/-! ### Undefined behaviour inside a callback

`p` again, with `q` declared `_Noreturn`: the callback's return is
undefined (`Step.retNoreturnUB`), with the invocation's trace
`[asm, callIn]`. -/

def qFN : FunctionDecl := { qF with noreturn := true }

def LPQN : Linked := { LH with units := [{ unitH with functions := #[pF, qFN] }] }

theorem pqN_runs :
    Star (openLTS LPQN cbE) (.wait [] pqMem, []) [.callIn 64 [] [], aEv, cEv] (.wrong, [.callIn 64 [] [], aEv, cEv]) := by
  have h1 : (openLTS LPQN cbE).step (.wait [] pqMem, []) (some (.callIn 64 [] []))
      (.stmt pBody.body K0 pAct [] pqMem, [.callIn 64 [] []]) :=
    ⟨Step.callIn (bs := []) trivial ⟨0, _, "p", rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ (by decide) .nil .nil rfl .nil, rfl⟩
  have h2 : (openLTS LPQN cbE).step (.stmt pBody.body K0 pAct [] pqMem, [.callIn 64 [] []]) none
      (.stmt .null (.seq pStmts (.endBlock [] K0)) pAct [] pqMem, [.callIn 64 [] []]) :=
    ⟨Step.block .nil, rfl⟩
  have h3 : (openLTS LPQN cbE).step (.stmt .null (.seq pStmts (.endBlock [] K0)) pAct [] pqMem, [.callIn 64 [] []])
      none (.stmt (.asm nopInfo #[] #[]) KA pAct [] pqMem, [.callIn 64 [] []]) := ⟨Step.nullSeq, rfl⟩
  have h4 : (openLTS LPQN cbE).step (.stmt (.asm nopInfo #[] #[]) KA pAct [] pqMem, [.callIn 64 [] []]) (some aEv)
      (.wait [pFr []] pqMem, [.callIn 64 [] [], aEv]) :=
    ⟨Step.asmS0 rfl .refl pqMem_placed (asmMemory_nop ▸ .memory (expose_ints_done (by simp) pqMem_closed)) trivial, rfl⟩
  have h5 : (openLTS LPQN cbE).step (.wait [pFr []] pqMem, [.callIn 64 [] [], aEv]) (some cEv)
      (.stmt qBody.body K0 (Act.start 0 qFN qBody) [pFr [cEv]] pqMem, [.callIn 64 [] [], aEv, cEv]) :=
    ⟨Step.callIn (bs := []) ⟨.inl ⟨rfl, rfl⟩, rfl, by simp⟩ ⟨1, _, "q", rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      (by decide) .nil .nil rfl .nil, rfl⟩
  have h6 : (openLTS LPQN cbE).step (.ret (.int 8) K0 (Act.start 0 qFN qBody) [pFr [cEv]] pqMem,
      [.callIn 64 [] [], aEv, cEv]) none (.wrong, [.callIn 64 [] [], aEv, cEv]) :=
    ⟨Step.retNoreturnUB (.inl rfl), by simp⟩
  have := Star.step h1 (Star.step h2 (Star.step h3 (Star.step h4 (Star.step h5 (Star.trans retN_star
    (Star.step h6 (.refl _)))))))
  simpa using this

/-- **Undefined behaviour inside a callback is rejected**
(`CallInTotal.safe`, at a trace one callback deep): every outcome is
allowed, and nothing else goes wrong. -/
theorem pqN_unsafe : ¬ CallInTotal LPQN cbE anySpec [] pqMem [] 64 [] [] := fun hT =>
  hT.safe [aEv, cEv] _ pqN_runs (by simp [InCall, invDepth, aEv, cEv]) trivial

/-! ### Executions with environment turns

The environment-progress premise (`Sem.InfExec.Progress`, as
`CallInTotal.total` applies it) along executions with turns: a loop
that starts a fresh foreign operation at the same depth again and again
is not excused, while one operation idling for ever, or calling back
for ever with each callback returning to it, is. -/

/-- A trace without `retOut` stays inside the invocation. -/
theorem invDepth_noRet : ∀ (l : List Event) (d : Nat), (∀ e ∈ l, ∀ r, e ≠ .retOut r) → invDepth d l ≠ none
  | [], d, _ => by simp [invDepth]
  | e :: l, d, h => by
    have ih := fun d => invDepth_noRet l d (fun e' he' => h e' (List.mem_cons_of_mem _ he'))
    cases e
    case retOut r => exact absurd rfl (h _ List.mem_cons_self r)
    all_goals (cases d <;> simp only [invDepth] <;> exact ih _)

theorem inCall_of_lbl {L : LTS (State × List Event) Event} {s} (x : InfExec L s)
    (h : ∀ k r, x.lbl k ≠ some (.retOut r)) (k : Nat) : InCall (x.traceUpTo k) := by
  refine invDepth_noRet _ 0 fun e he r hr => ?_
  obtain ⟨j, -, hj⟩ := List.mem_filterMap.mp he
  exact h j r (hr ▸ hj)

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
  | 4 => .wait [.asm nopInfo [] [] [] [] wK wAct] (fnMem "w")
  | _ => .stmt .null wK wAct [] (fnMem "w")

def wL : Nat → Option Event
  | 3 => some (.asm nopInfo [])
  | 4 => some (.asmRet [] [] none)
  | _ => none

def wLog : Nat → List Event
  | 0 => [hCall]
  | k + 1 => wLog k ++ (wL (k % 6)).toList

/-- `w`'s loop, run for ever. -/
def wLoop : InfExec (openLTS LW EnvSpec.any) (wS 0, [hCall]) where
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
    · refine Step.asmS0 rfl .refl (fun b blk hb _ => ?_) ?_ trivial
      · obtain ⟨rfl, rfl⟩ := fnMem_block hb; rfl
      · exact asmMemory_nop ▸ .memory (expose_ints_done (by simp) (fnMem_closed _))
    · exact Step.asmRet trivial .nil .nil .nil
    · exact Step.nullWhile

/-- **Fresh operations at a reused depth are not excused**
(`CallInTotal.total`): `w`'s loop makes infinitely many turns at depth 1,
but each operation ends and the depth drops to 0 before the next one
starts, so the environment makes progress, and `w` diverges (C17
6.8.5p6: the loop's controlling expression is a constant, so it may not
be assumed to terminate). -/
theorem w_loops_rejected : ¬ CallInTotal LW EnvSpec.any anySpec [] (fnMem "w") [] 64 [] [] := by
  intro hT
  have hs : (openLTS LW EnvSpec.any).step (.wait [] (fnMem "w"), []) (some hCall)
      (.stmt wBody.body (.endBlock [] .stop) wAct [] (fnMem "w"), [hCall]) :=
    ⟨Step.callIn (bs := []) trivial ⟨0, _, "w", rfl, rfl, rfl, by first | rfl | trivial, rfl, rfl, rfl⟩
      (by decide) .nil .nil rfl .nil, rfl⟩
  refine hT.total _ (Star.single hs) wLoop (inCall_of_lbl _ fun k r => ?_) (fun i D hD => ?_)
  · simp only [wLoop, wL]; split <;> simp
  · cases D with
    | zero =>
      refine ⟨0, fun k _ ⟨hw, hd⟩ => ?_⟩
      simp only [wLoop, wS] at hw hd
      split at hw <;> simp_all [State.IsWait, State.depth]
    | succ D =>
      have := hD (6 * i) (by omega)
      simp [wLoop, wS, State.depth] at this

/-- `p`'s block idling for ever (`Step.asmIdle`), after `pq_to_ret`'s
first two events. -/
def pqIdle : InfExec (openLTS LPQ EnvSpec.any) (.wait [pFr []] pqMem, [.callIn 64 [] [], aEv]) where
  st _ := (.wait [pFr []] pqMem, [.callIn 64 [] [], aEv])
  lbl _ := none
  start := rfl
  steps _ := ⟨Step.asmIdle, by simp⟩

/-- **One operation taking turns for ever is excused**: the environment
does not make progress, so `CallInTotal.total` does not rule this
execution out. -/
theorem idle_excused : ¬ pqIdle.Progress (·.1.depth) (·.1.IsWait) := fun hp => by
  obtain ⟨n, hn⟩ := hp 0 1 (fun _ _ => Nat.le_refl _)
  exact hn n (Nat.le_refl _) ⟨trivial, rfl⟩

/-! `p`'s block calling `q` back for ever, each callback returning 8 to
it: the depth stays 1 (a callback runs on the waiting stack). -/

/-- What has happened during the block after `n` callbacks. -/
def histN : Nat → List Event
  | 0 => []
  | n + 1 => histN n ++ [cEv, .retOut (some eight)]

/-- The five states of the `n`th callback. -/
def cbS : Nat → Nat → State
  | 0, n => .wait [pFr (histN n)] pqMem
  | 1, n => .stmt qBody.body K0 qAct [pFr (histN n ++ [cEv])] pqMem
  | 2, n => .expr (.src (ex (.intConst 8))) .ret K0 qAct [pFr (histN n ++ [cEv])] pqMem
  | 3, n => .expr (.val (.int 8) []) .ret K0 qAct [pFr (histN n ++ [cEv])] pqMem
  | _, n => .ret (.int 8) K0 qAct [pFr (histN n ++ [cEv])] pqMem

def cbL : Nat → Option Event
  | 0 => some cEv
  | 4 => some (.retOut (some eight))
  | _ => none

def cbLog : Nat → List Event
  | 0 => [.callIn 64 [] [], aEv]
  | k + 1 => cbLog k ++ (cbL (k % 5)).toList

/-- The callbacks, for ever, from `p`'s pending block (reached by
`pq_to_ret`'s first steps, in any environment that allows them). -/
def cbLoop : InfExec (openLTS LPQ EnvSpec.any) (cbS 0 0, [.callIn 64 [] [], aEv]) where
  st k := (cbS (k % 5) (k / 5), cbLog k)
  lbl k := cbL (k % 5)
  start := rfl
  steps n := by
    refine ⟨?_, rfl⟩
    rcases (by omega : n % 5 = 0 ∨ n % 5 = 1 ∨ n % 5 = 2 ∨ n % 5 = 3 ∨ n % 5 = 4) with h | h | h | h | h
    · have h1 : (n + 1) % 5 = 1 := by omega
      have h2 : (n + 1) / 5 = n / 5 := by omega
      simp only [cbS, cbL, h, h1, h2]
      exact Step.callIn (bs := []) ⟨trivial, asmMemory_nop, by simp⟩ ⟨1, _, "q", rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        (by decide) .nil .nil rfl .nil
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
      have he : recordEv [pFr (histN (n / 5) ++ [cEv])] (.retOut (some eight)) = [pFr (histN (n / 5 + 1))] := by
        simp [recordEv, pFr, histN]
      rw [← he]
      exact Step.retOut (by simp [pFr]) (.val (.int rfl)) (expose_ints_done (by simp) pqMem_closed)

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
  { blocks := fun b => if b = 0 then some (blk0 1 1 (.function (some 0) "p") .unit (some 64) true)
      else if b = 1 then some (blk0 1 1 (.function (some 0) "g") .unit (some 80) true) else none,
    next := 2, clock := 1, vaSlots := fun _ _ => none, vaLive := fun _ _ => false }

theorem pgMem_block {b : BlockId} {blk : Block} (h : pgMem.blocks b = some blk) :
    (b = 0 ∧ blk = blk0 1 1 (.function (some 0) "p") .unit (some 64) true) ∨
      (b = 1 ∧ blk = blk0 1 1 (.function (some 0) "g") .unit (some 80) true) := by
  by_cases h0 : b = 0
  · subst h0; simp [pgMem] at h; exact .inl ⟨rfl, h.symm⟩
  · by_cases h1 : b = 1
    · subst h1; simp [pgMem] at h; exact .inr ⟨rfl, h.symm⟩
    · simp [pgMem, h0, h1] at h

theorem pgMem_closed : Mem.EnvClosed pgMem := fun _ _ _ hb => by
  rcases pgMem_block hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl

theorem pgMem_placed : pgMem.AllPlaced := fun _ _ hb _ => by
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
def gCb : InfExec (openLTS LPG EnvSpec.any) (.wait [pFr []] pgMem, [.callIn 64 [] [], aEv]) where
  st k := (gCbSt k, if k = 0 then [.callIn 64 [] [], aEv] else [.callIn 64 [] [], aEv, cEv])
  lbl k := if k = 0 then some cEv else none
  start := rfl
  steps n := by
    match n with
    | 0 =>
      refine ⟨?_, rfl⟩
      show Step LPG EnvSpec.any [.callIn 64 [] [], aEv] (.wait [pFr []] pgMem) (some cEv)
        (.stmt gBody.body (.endBlock [] .stop) gAct (recordEv [pFr []] cEv) pgMem)
      exact Step.callIn (bs := []) ⟨trivial, asmMemory_nop, by simp⟩ ⟨1, _, "g", rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        (by decide) .nil .nil rfl .nil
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
callback starts, the environment takes no turn, so it makes progress, and
`CallInTotal.total` rules this execution out (the units' divergence). -/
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
  | _ => .wait [pFr [], pFr [hCall, aEv]] pgMem

def pCbLog : Nat → List Event
  | 0 => [.callIn 64 [] [], aEv]
  | 1 | 2 | 3 => [.callIn 64 [] [], aEv, hCall]
  | _ => [.callIn 64 [] [], aEv, hCall, aEv]

/-- `p` called back from its own block, its inner block then idling for
ever, at depth 2. -/
def pCb : InfExec (openLTS LPG EnvSpec.any) (.wait [pFr []] pgMem, [.callIn 64 [] [], aEv]) where
  st k := (pCbSt k, pCbLog k)
  lbl k := if k = 0 then some hCall else if k = 3 then some aEv else none
  start := rfl
  steps n := by
    match n with
    | 0 =>
      exact ⟨Step.callIn (bs := []) ⟨trivial, asmMemory_nop, by simp⟩ ⟨0, _, "p", rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        (by decide) .nil .nil rfl .nil, rfl⟩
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

end VerifiedCC.C.SemTestsCallSpecCb
