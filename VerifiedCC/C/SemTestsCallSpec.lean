/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.C.WritableTactics
import VerifiedCC.C.SemTestsCallSpecBase
import VerifiedCC.C.SemTestsEnumAbi
import VerifiedCC.C.SemTestsVarargs
import VerifiedCCSpec.C.CallSpec
import VerifiedCC.Proof.CStep.Snap
import VerifiedCC.C.SemTestsCallInVis
import VerifiedCC.C.SemTestsDeep

/-!
# Tests of the function specifications (milestone 14, #239)

Tests of `C.CallInTotal`, `C.CImplements` and their parts
(`VerifiedCCSpec/C/CallSpec.lean`), on the function `int h() { return 7; }`
of `SemTestsR2` (`LH`, shared at 64 in `hMem`), and on small variants of
it. docs/design/MUTATIONS.md (*Milestone 14: function specifications*)
names the test that kills each mutation (`scripts/mutation-check.sh`);
some tests here kill none (`admits_no_target` shows where `CallAdmits`
holds either way).

* the invocation's extent: `invDepth_cases`; the depth and turns of a
  state: `depth_cases`;
* a wrong implementation is rejected: `h_not_eight` (`h` returns 7, not 8:
  `CallInTotal.ret`);
* a correct one is proved: `h_seven`, `CImplements` for `h` returning 7,
  by inverting every step of its executions;
* undefined behaviour is rejected: `hN_unsafe` (a `_Noreturn` `h`
  returns: `CallInTotal.safe`);
* a return that could share only with a placement the memory lacks is
  refused, not undefined: `h_share_refused`, `h_share_not_wrong` (in a
  memory where the environment reaches a private block with no
  placement, `Step.retOutRefused`, which `CallInTotal.safe` admits);
* the environment's placement exception: `CallInTotal` excuses an entry
  whose operations cannot be placed (`Step.envPlaceUB`), though
  `CImplementsFrom`'s permission premise, which needs an outcome of the
  operations (#237), admits no such entry; within an admitted invocation
  it arises at a callback (`ep_nested`);
* a stuck call is rejected: `q_stuck_rejected` (a body reaching a pragma
  of the floating-point environment: `CallInTotal.noStuck`);
* a broken invariant is rejected: `h_breaks_priv` (`h`'s return shares
  an exposed private block: `KeepsInv.ret`), `y_breaks_priv` (so does
  the entry to `int y() { asm ("nop"); }`'s block, which yields:
  `KeepsInv.yield`); only the invocation's own return is asked about:
  `h_keeps_of`, `h_keeps_flag`;
* which events yield, checked directly: `yields_cases`;
* the invariant is assumed after the call's operations:
  `h_flag_not_eight` (the operations make it true), and the
  precondition is assumed: `h_pre_false`;
* the symbol's address: `fn_symAddr`, `hg_not_h_at_64` (another
  function's callable block at the address), `h_not_at_80` (no target
  there), `hh_not_symAddr` (two definitions), and `no_h_vacuous` (it is
  a premise of `CImplementsFrom`);
* the admission condition is conditional: `h_admits_any`,
  `admits_no_target`, skips an uncovered definition:
  `admits_uncovered`, holds of a call that binds a parameter:
  `p_admits`, and is a premise of `CImplementsFrom`: `p_admits_used`
  (a call undefined at entry, `pU_callInUB`, from a well-formed memory,
  which only the failed admission condition excuses), and decodes and
  binds after the call's operations: `p_admits_alloc` (an environment
  allocation makes the binding exist), and judges the target after them:
  `rk_not_admits` (the call's own read makes `p` callable);
* `SymAddr` judges the target after the operations:
  `after_reads_symAddr`;
* `SymAddr`, `CallAdmits` and the invariant premise ask about every
  outcome of the operations (a read that reveals a block at either of
  two addresses): `fu_not_symAddr`, `o5_not_admits`, `o_inv_used` with
  `o_inv_not_every`;
* divergence is rejected: `g_diverges` (`int g() { while (1); }` loops
  with no waiting state, so the environment makes progress:
  `CallInTotal.total`);
* a trap and a process end the specification rules out are rejected:
  `t_trap_rejected` (`__builtin_trap();`: `CallInTotal.trap`),
  `x_halt_rejected` (the environment exits during an `asm` block; the
  specification rejects every process end: `CallInTotal.halt`),
  `x_abort_rejected` (the abort trace rejected by `noAbortSpec`),
  `x_trap_rejected` (the `asm` block's trap after its `.asm` event:
  `CallInTotal.trap`), each stated of `CallInTotal` at the configuration
  its run starts from.

Callbacks, executions with environment turns, and undefined behaviour at
entry or in a nested callback are tested in `SemTestsCallSpecCb`, which
imports only the shared fixtures (`SemTestsCallSpecBase`), so that a
mutation that breaks a proof here but leaves the fixtures buildable
still reaches its tests; a
postcondition that observes the prior trace, the operations, the memory
before and after and the invocation's trace is tested in
`SemTestsCallSpecObs`, and process ends and traps with the entry and
trace in `SemTestsCallSpecCb`. This
module does not import the proofs that the semantics keeps the baseline
invariant; their uses are in `SemTestsCallSpecInv`.
-/

namespace VerifiedCC.C.SemTestsCallSpec

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.Sem
open VerifiedCC.C.SemTests VerifiedCC.C.SemTestsR1 VerifiedCC.C.SemTestsR2

/-- A memory whose blocks all have addresses has its shared bytes' dead
fragments resolved. -/
private theorem sharedResolved_of_placed {m : Mem} (h : m.AllPlaced) : m.SharedResolved :=
  fun _ _ b _ _ blk _ hb => h b blk hb

/-- Revealing a dead block's address changes only that block's address. -/
private theorem revealDead_cases {m m' : Mem} {q : Ptr} (h : Mem.RevealDead m q m') :
    m' = m ∨ ∃ b blk a, m.blocks b = some blk ∧ blk.alive = false ∧ m' = m.update b { blk with addr := some a } := by
  cases h with
  | fresh hb hal _ _ => exact .inr ⟨_, _, _, hb, hal, rfl⟩
  | _ => exact .inl rfl

/-- Giving a block an address keeps `norm`. -/
private theorem update_addr_norm {m : Mem} {b : BlockId} {blk : Block} {a : Nat} (hb : m.blocks b = some blk)
    (p : Ptr) : (m.update b { blk with addr := some a }).norm p = m.norm p := by
  have hA : ∀ b', (m.update b { blk with addr := some a }).aliveB b' = m.aliveB b' := by
    intro b'; by_cases e : b' = b
    · subst e; simp [Mem.update, Mem.aliveB, hb]
    · simp [Mem.update, Mem.aliveB, e]
  have hS : ∀ b', (m.update b { blk with addr := some a }).blockSize b' = m.blockSize b' := by
    intro b'; by_cases e : b' = b
    · subst e; simp [Mem.update, Mem.blockSize, hb]
    · simp [Mem.update, Mem.blockSize, e]
  cases p with
  | amb b₁ b₂ i => simp only [Mem.norm, hA, hS]; rfl
  | _ => rfl

/-- Giving a block an address keeps the baseline invariant: reachability
reads no address. -/
private theorem envClosed_update_addr {m : Mem} {b : BlockId} {blk : Block} {a : Nat} (hb : m.blocks b = some blk)
    (hi : m.EnvClosed) : (m.update b { blk with addr := some a }).EnvClosed := by
  have hB : ∀ b' x, (m.update b { blk with addr := some a }).blocks b' = some x →
      ∃ y, m.blocks b' = some y ∧ x = { y with addr := x.addr } := by
    intro b' x hx
    by_cases e : b' = b
    · subst e; simp [Mem.update] at hx; subst hx; exact ⟨blk, hb, rfl⟩
    · simp only [Mem.update, if_neg e] at hx; exact ⟨x, hx, rfl⟩
  intro b₀ blk₀ hR hb₀
  obtain ⟨y, hy, hye⟩ := hB b₀ blk₀ hb₀
  obtain ⟨⟨x, hx, hxa⟩, hr⟩ := hR
  rw [hb₀] at hx; cases hx
  have hsh : blk₀.shared = y.shared := by rw [hye]
  rw [hsh]
  refine hi b₀ y ⟨⟨y, hy, by rw [← hxa, hye]⟩, ?_⟩ hy
  rcases hr with ⟨z, hz, hze⟩ | ⟨v, hv, _⟩ | ⟨b', blk', i, hb', ha', hs', hw, p, hp, hpb⟩
  · rw [hb₀] at hz; cases hz; exact .inl ⟨y, hy, by rw [← hze, hye]⟩
  · simp at hv
  · obtain ⟨y', hy', hye'⟩ := hB b' blk' hb'
    refine .inr (.inr ⟨b', y', i, hy', by rw [← ha', hye'], by rw [← hs', hye'], by rw [hye'] at hw; exact hw,
      p, ?_, by rwa [update_addr_norm hb] at hpb⟩)
    rw [hye'] at hp; exact hp

/-- Resolving the shared fragments keeps the baseline invariant. -/
private theorem envClosed_revealShared {m m' : Mem} (h : m.RevealShared m') (hi : m.EnvClosed) : m'.EnvClosed := by
  induction h with
  | done => exact hi
  | step _ hd _ ih =>
    rcases revealDead_cases hd with rfl | ⟨b, blk, a, hb, -, rfl⟩
    · exact ih hi
    · exact ih (envClosed_update_addr hb hi)
  | live _ _ hv _ ih =>
    cases hv with
    | known => exact ih hi
    | fresh hb _ _ _ => exact ih (envClosed_update_addr hb hi)

/-! ### The invocation's extent -/

/-- A callback's `retOut` closes the callback, not the invocation; the
invocation's own closes it. -/
theorem invDepth_cases (sn : Snapshot) :
    invDepth 0 [] = some 0 ∧ invDepth 0 [.retOut none sn] = none ∧
    invDepth 0 [.extCall "g" [] 0, .callIn 8 [] [] 0 0, .retOut none sn] = some 0 ∧
    invDepth 0 [.extCall "g" [] 0, .callIn 8 [] [] 0 0, .retOut none sn, .extRet none [], .retOut none sn] = none ∧
    invDepth 0 [.callIn 8 [] [] 0 0, .callIn 8 [] [] 0 0, .retOut none sn] = some 1 ∧ invDepth 0 [.exit 0 []] = some 0 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ### The function `int h() { return 7; }` -/

/-- The symbol `h`. -/
def hSym : Sym := ⟨none, "h"⟩

/-- A specification of a function returning `n`: no precondition, the
result `n`, and no process end or trap. -/
def retSpec (n : AbiVal) : CallSpec where
  pre _ := True
  post _ r _ _ := r = some n
  ends _ _ := False
  trap _ _ := False

/-- The entry of `h`'s activation. -/
def hAct : Act := Act.start 0 hF hBody

/-! ### The depth and turns of a state -/

/-- A state's depth is its stack's length, whether it computes or waits,
and a state with pending events has the depth of the state after them;
a waiting state is a turn of the environment's and a computing one is
not. -/
theorem depth_cases (stk : List Frame) (m : Mem) :
    (State.stmt hBody.body (.endBlock [] .stop) hAct stk m).depth = stk.length ∧
      (State.expr (.src (ex (.intConst 7))) .ret (.endBlock [] .stop) hAct stk m).depth = stk.length ∧
      (State.ret (.int 7) (.endBlock [] .stop) hAct stk m).depth = stk.length ∧
      (State.wait stk m).depth = stk.length ∧ (State.emit [hCall] (.wait stk m)).depth = stk.length ∧
      (State.wait stk m).IsWait ∧ ¬ (State.stmt hBody.body (.endBlock [] .stop) hAct stk m).IsWait ∧
      ¬ (State.emit [hCall] (.wait stk m)).IsWait ∧
      State.wrong.depth = 0 ∧ State.envWrong.depth = 0 ∧ State.halted.depth = 0 ∧ State.trapped.depth = 0 :=
  ⟨rfl, rfl, rfl, rfl, rfl, trivial, id, id, rfl, rfl, rfl, rfl⟩

/-- The waiting stacks `CallerStack` accepts: empty, or with a pending
external call or an `asm` block on top, whatever is below (an internal
frame included); not one with an internal frame on top. -/
theorem callerStack_cases (f : String) (args : List AbiVal) (hist : List Event) (ret : QualType) (e : RExpr)
    (c : ExprCont) (k : Cont) (a : Act) (rest : List Frame) :
    CallerStack [] ∧ CallerStack (.pending f args hist ret e c k a :: rest) ∧
      CallerStack (.pending f args hist ret e c k a :: .internal e c k a :: rest) ∧
      (∀ fr : Frame, (∀ e' c' k' a', fr ≠ .internal e' c' k' a') → CallerStack (fr :: .internal e c k a :: rest)) ∧
      ¬ CallerStack (.internal e c k a :: rest) :=
  ⟨trivial, trivial, trivial, fun fr h => by cases fr <;> first | trivial | exact absurd rfl (h _ _ _ _), id⟩

/-! ### One-function fixtures -/

/-- Every function a call in at 64 of a one-function memory may start is
the definition of `n` in unit 0. -/
theorem fn_target {L : Linked} {n : String} {d : FunctionDecl} {body : FunctionBody}
    (hdef : L.funDefIn 0 n = some (d, body)) {u d' body'} (ht : CallInTarget L (fnMem n) 64 u d' body') :
    u = 0 ∧ d' = d ∧ body' = body := by
  obtain ⟨b, blk, f, hb, -, -, -, hk, hdef', -⟩ := ht
  obtain ⟨rfl, rfl⟩ := fnMem_block hb
  cases hk
  rw [hdef] at hdef'
  cases hdef'
  exact ⟨rfl, rfl, rfl⟩

/-- A call in at 64 of a one-function memory calls `n`. -/
theorem fn_symAddr {L : Linked} {n : String} {d : FunctionDecl} {body : FunctionBody}
    (hdefs : L.funDefs ⟨none, n⟩ = [(0, d, body)]) (hdef : L.funDefIn 0 n = some (d, body))
    (hv : d.type.variadic = false) : SymAddr L EnvSpec.any (fnMem n) [] ⟨none, n⟩ 64 :=
  ⟨0, d, body, hdefs, fun _ h => by
    cases h; exact ⟨⟨0, _, n, rfl, rfl, rfl, rfl, rfl, hdef, hv⟩, fun _ _ _ ht => fn_target hdef ht⟩⟩

/-- The scalar admission condition of a call in at 64 of a one-function
memory with no parameters: whatever the call in reaches binds (a
conditional guarantee; `admits_no_target`). -/
theorem fn_admits {L : Linked} {n : String} {d : FunctionDecl} {body : FunctionBody}
    (hdef : L.funDefIn 0 n = some (d, body)) (hp : body.params = #[]) : CallAdmits L EnvSpec.any (fnMem n) 64 [] [] := by
  intro u d' body' m₁ m₂ vs dest ht _ hops hd
  cases hops
  obtain ⟨rfl, rfl, rfl⟩ := fn_target hdef ht
  cases hd with
  | scalar _ hd =>
    rw [hp] at hd ⊢
    cases hd
    exact ⟨_, _, _, .nil⟩

theorem hMem_block {b : BlockId} {blk : Block} (h : hMem.blocks b = some blk) :
    b = 0 ∧ blk = blk0 .untyped 1 1 (.function (some 0) "h") .unit (some 64) true := by
  by_cases hb : b = 0 <;> simp_all [hMem, mem1]

/-- `hMem`'s one block is shared. -/
theorem hMem_closed : Mem.EnvClosed hMem := fun _ _ _ hb => by obtain ⟨rfl, rfl⟩ := hMem_block hb; rfl

theorem h_def : LH.funDefIn 0 "h" = some (hF, hBody) := rfl

theorem h_sym_addr : SymAddr LH EnvSpec.any hMem [] hSym 64 := fn_symAddr rfl h_def rfl

theorem h_admits : CallAdmits LH EnvSpec.any hMem 64 [] [] := fn_admits h_def rfl

/-- The steps of `h`'s call, from the waiting state `(.wait [] hMem, log)`,
to its return of 7. -/
theorem h_runs (log : List Event) :
    ∃ sn m', Star (openLTS LH EnvSpec.any) (.wait [] hMem, log) [hCall, .retOut (some seven) sn]
      (.wait [] m', log ++ [hCall, .retOut (some seven) sn]) := by
  have h1 : (openLTS LH EnvSpec.any).step (.wait [] hMem, log) (some hCall)
      (.stmt hBody.body (.endBlock [] .stop) hAct [] hMem, log ++ [hCall]) :=
    ⟨Step.callIn (bs := []) trivial callIn_knr_ok (by decide) .nil (.scalar rfl .nil) rfl .nil (Mem.not_envMeets_zero _ _), rfl⟩
  have h2 : (openLTS LH EnvSpec.any).step (.stmt hBody.body (.endBlock [] .stop) hAct [] hMem, log ++ [hCall]) none
      (.expr (.src (ex (.intConst 7))) .ret (.endBlock [] .stop) hAct [] hMem, log ++ [hCall]) :=
    ⟨Step.retSome, by simp⟩
  have h3 : (openLTS LH EnvSpec.any).step (.expr (.src (ex (.intConst 7))) .ret (.endBlock [] .stop) hAct [] hMem, log ++ [hCall])
      none (.expr (.val (.int 7) []) .ret (.endBlock [] .stop) hAct [] hMem, log ++ [hCall]) := by
    refine ⟨Step.exprStep ?_ (by simp [PlugRed, RExpr.isBuiltin]; exact .here) .intConst, by simp⟩
    rintro ⟨n, ty, kids, r', e', hp, -⟩
    cases hp
  have h4 : (openLTS LH EnvSpec.any).step (.expr (.val (.int 7) []) .ret (.endBlock [] .stop) hAct [] hMem, log ++ [hCall])
      none (.ret (.int 7) (.endBlock [] .stop) hAct [] hMem, log ++ [hCall]) :=
    ⟨Step.retV (by simp), by simp⟩
  have h5 : (openLTS LH EnvSpec.any).step (.ret (.int 7) (.endBlock [] .stop) hAct [] hMem, log ++ [hCall])
      (some (.retOut (some seven) (Proof.CStep.snapOf hMem)))
      (.wait [] hMem.recordRet, log ++ [hCall, .retOut (some seven) (Proof.CStep.snapOf hMem)]) := by
    refine ⟨Step.retOut (by simp) rfl (.val (.int rfl)) ?_ (.done (sharedResolved_of_placed fun b blk hb => ?_))
      (Proof.CStep.snapOK_snapOf (fnMem_minv _)), by simp⟩
    · refine .done fun b blk hr hb => ?_
      obtain ⟨rfl, rfl⟩ := hMem_block hb
      rfl
    · obtain ⟨rfl, rfl⟩ := hMem_block hb
      rfl
  exact ⟨_, hMem.recordRet, by
    simpa using Star.step h1 (Star.step h2 (Star.step h3 (Star.step h4 (Star.step h5 (.refl _)))))⟩

/-- **A wrong implementation is rejected**: `h` returns 7, so it does not
implement a specification that asks for 8. -/
theorem h_not_eight : ¬ CImplements LH EnvSpec.any hSym (retSpec (.mk 32 8)) := by
  intro hI
  obtain ⟨hT, -⟩ := hI [] hMem [] 64 [] [] 0 0 trivial (fnMem_minv _) (fun _ h => by cases h; exact hMem_closed)
    (h_sym_addr) ⟨_, .nil, trivial⟩ trivial h_admits
  obtain ⟨sn, m', hs⟩ := h_runs []
  have := hT.ret [] (some seven) sn _ [] m' hs rfl rfl
  simp [retSpec, seven] at this

/-! ### Inverting the steps of `h`

`h`'s positive test needs every step of each of its states, which is
a case analysis over `Step`; `cases_heads` (`SemTestsCallSpecBase`) runs
the nested case analyses of the evaluation contexts and redexes. -/

theorem noRed {X m} (h : ¬∃ r' m', Red X (.src (ex (.intConst 7))) m r' m') : False := h ⟨_, _, .intConst⟩

theorem stepRet {E log stk m l s'} (h : Step LH E log (.stmt (.ret (some (ex (.intConst 7)))) (.endBlock [] .stop) hAct stk m) l s') :
    l = none ∧ s' = .expr (.src (ex (.intConst 7))) .ret (.endBlock [] .stop) hAct stk m := by
  cases h
  all_goals first | exact ⟨rfl, rfl⟩ | skip

theorem stepSrc {E log stk m l s'} (h : Step LH E log (.expr (.src (ex (.intConst 7))) .ret (.endBlock [] .stop) hAct stk m) l s') :
    l = none ∧ s' = .expr (.val (.int 7) []) .ret (.endBlock [] .stop) hAct stk m := by
  cases h
  step_inv
  all_goals first
    | exact ⟨trivial, rfl⟩
    | exact ⟨rfl, rfl⟩
    | exact (noRed (by assumption)).elim
    | (exfalso; simp_all [kidsOf, vmKids, accessed, bfAccessed, vaAccessed])

theorem stepVal {E log stk m l s'} (h : Step LH E log (.expr (.val (.int 7) []) .ret (.endBlock [] .stop) hAct stk m) l s') :
    l = none ∧ s' = .ret (.int 7) (.endBlock [] .stop) hAct stk m := by
  cases h
  all_goals try unfold ExprConflict at *
  all_goals try simp only [plugRed_val, plugRet_val, plug_val] at *
  all_goals cases_heads [Plug2, Exists, And, Eq]
  all_goals cases_heads [Plug, Red, RedUB, VolStep, AtomicStep, AtomicVolStep, VolRMW, VolRMWRedex, AtomicRedex, VolRedex, AtomicUBSome, CallStep, BFRedex]
  all_goals first
    | exact ⟨trivial, rfl⟩
    | exact ⟨trivial, trivial⟩
    | exact ⟨rfl, rfl⟩
    | (exfalso; simp_all [RedInSlice, NullptrRedex, accessed, vaAccessed])
    | skip

theorem toAbiRet7 {m m₁ r} :
    ToAbiRet LH (LH.comps hAct.unit) (LH.enums hAct.unit) m hAct.fn.type.ret.ty.nonAtomic (.int 7) m₁ r ↔
      m₁ = m ∧ r = some seven := by
  constructor
  · intro h
    cases h with
    | val h =>
      cases h with
      | int hn =>
        have : ∀ es, scalarSize LH.target es (.int .int) = some 4 := fun _ => rfl
        rw [this] at hn; cases hn
        exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩; exact .val (.int rfl)

theorem h_not_noreturn : ¬ LH.NoreturnFn hAct.fn := by
  have : LH.funDecls ⟨none, "h"⟩ = [(0, hF)] := rfl
  simp [Linked.NoreturnFn, hAct, Act.start, this, hF, fd]

theorem stepOut {E log stk m l s'} (hs : CallerStack stk)
    (h : Step LH E log (.ret (.int 7) (.endBlock [] .stop) hAct stk m) l s') :
    (∃ sn, l = some (.retOut (some seven) sn) ∧
      ∃ m₃ m₄ : Mem, s' = .wait (recordEv stk (.retOut (some seven) (Snapshot.restrict sn m₄.sharedMask))) m₄.recordRet ∧
      Mem.ExposeClosure [.int 7] m m₃ ∧ m₃.RevealShared m₄) ∨
      (l = none ∧ s' = .wrong ∧ ¬ ∃ m₃, Mem.ExposeClosure [.int 7] m m₃) ∨
      (l = none ∧ s' = .refused) := by
  cases h
  all_goals try (simp [CallerStack] at hs; done)
  case retOutMem | retOutMemShareUB | retOutMemRefused => exact nomatch ‹Val.int 7 = Val.agg _›
  case retOutMemGone => exact nomatch ‹hAct.resDest = some _›
  case retOut =>
    obtain ⟨rfl, rfl⟩ := toAbiRet7.mp ‹ToAbiRet _ _ _ _ _ _ _ _›
    exact .inl ⟨_, rfl, _, _, rfl, ‹Mem.ExposeClosure _ _ _›, ‹Mem.RevealShared _ _›⟩
  case retOutUB h =>
    exact absurd ⟨_, _, _, (toAbiRet7.mpr ⟨rfl, rfl⟩).withAddrs_none⟩ h
  case retOutShareUB h =>
    exact .inr (.inl ⟨rfl, rfl, fun ⟨m₃, hx⟩ => h ⟨_, _, _, m₃, (toAbiRet7.mpr ⟨rfl, rfl⟩).withAddrs_none, hx⟩⟩)
  case retOutRefused => exact .inr (.inr ⟨rfl, rfl⟩)
  case retNoreturnUB h => exact absurd h h_not_noreturn

theorem funDefIn_LH {u f d b} (h : LH.funDefIn u f = some (d, b)) : u = 0 ∧ d = hF ∧ b = hBody := by
  unfold Linked.funDefIn at h
  match u, h with
  | 0, h =>
    simp only [LH, List.getElem?_cons_zero, unitH] at h
    split at h
    · rename_i g hg
      simp only [List.find?] at hg
      split at hg
      · cases hg; simp [hF, fd] at h; exact ⟨rfl, h.1.symm, h.2.symm⟩
      · simp at hg
    · simp at h
  | n + 1, h => simp [LH] at h

/-- **The environment cannot call a variadic definition** (`CallInTarget`
asks `d.type.variadic = false`): no compiled unit's `va_arg` reads a list
the environment wrote by a call in (docs/C-SEMANTICS.md, *Variadic
functions*, `slice.va-arg-list` and its companions). -/
theorem callInTarget_not_variadic {L : Linked} {m fa u d body} (h : CallInTarget L m fa u d body) :
    d.type.variadic = false :=
  let ⟨_, _, _, _, _, _, _, _, _, hv⟩ := h
  hv

theorem target_LH {m fa u d body} (h : CallInTarget LH m fa u d body) : u = 0 ∧ d = hF ∧ body = hBody :=
  let ⟨_, _, _, _, _, _, _, _, hdef, _⟩ := h
  funDefIn_LH hdef

theorem no_step_trapped {E log l s'} (h : Step LH E log .trapped l s') : False := by cases h
theorem no_step_envWrong {E log l s'} (h : Step LH E log .envWrong l s') : False := by cases h
theorem no_step_halted {E log l s'} (h : Step LH E log .halted l s') : False := by cases h
theorem no_step_wrong {E log l s'} (h : Step LH E log .wrong l s') : False := by cases h
theorem no_step_refused {E log l s'} (h : Step LH E log .refused l s') : False := by cases h

theorem stepWaitSilent {E log stk m s'} (h : Step LH E log (.wait stk m) none s') :
    s' = .wait stk m ∨ s' = .trapped := by
  cases h
  all_goals first | exact .inl rfl | exact .inr rfl | skip

theorem stepWaitCallIn {E log stk m fa args ops lo top s'} (h : Step LH E log (.wait stk m) (some (.callIn fa args ops lo top)) s') :
    s' = .envWrong ∨ (s' = .wrong ∧ m.EnvPlaceFail (E.area log) ops ∧ ¬ ∃ m₁, m.eraseEnvMarks.EnvOps (E.area log) ops m₁) ∨
      (args = [] ∧ ∃ m₁, m.EnvOps (E.area log) ops m₁ ∧
        s' = .stmt hBody.body (.endBlock [] .stop) hAct (recordEv stk (.callIn fa args ops lo top)) m₁) := by
  cases h
  all_goals try exact .inl rfl
  case envPlaceUB hf hn hr _ _ =>
    cases hr
    exact .inr (.inl ⟨rfl, hf, hn⟩)
  case callIn =>
    obtain ⟨rfl, rfl, rfl⟩ := target_LH ‹CallInTarget _ _ _ _ _ _›
    rcases ‹InArgs _ _ _ _ _ _ _ _ _› with ⟨-, hd⟩ | ⟨hm⟩
    all_goals try exact nomatch hm
    cases hd; cases ‹BindParams _ _ _ _ _ _ _ _›
    exact .inr (.inr ⟨rfl, _, ‹Mem.EnvOps _ _ _ _›, rfl⟩)
  case callInVol =>
    obtain ⟨rfl, rfl, rfl⟩ := target_LH ‹CallInTarget _ _ _ _ _ _›
    cases ‹hasVolParam _ = true›
  case callInUB =>
    obtain ⟨rfl, rfl, rfl⟩ := target_LH ‹CallInTarget _ _ _ _ _ _›
    rcases ‹InArgs _ _ _ _ _ _ _ _ _› with ⟨-, hd⟩ | ⟨hm⟩
    all_goals try exact nomatch hm
    cases hd
    exact absurd ⟨_, _, _, .nil⟩ ‹¬ ∃ a' m₃ bs, BindParams _ _ _ _ _ a' m₃ bs›

/-! ### Totality and invariant preservation for `h` -/

abbrev S := openLTS LH EnvSpec.any

/-- The states of `h`'s activation, with the number of silent steps left
before its `retOut`. -/
inductive Run (stk : List Frame) (m : Mem) : State → Nat → Prop
  | s3 : Run stk m (.stmt hBody.body (.endBlock [] .stop) hAct stk m) 3
  | s2 : Run stk m (.expr (.src (ex (.intConst 7))) .ret (.endBlock [] .stop) hAct stk m) 2
  | s1 : Run stk m (.expr (.val (.int 7) []) .ret (.endBlock [] .stop) hAct stk m) 1
  | s0 : Run stk m (.ret (.int 7) (.endBlock [] .stop) hAct stk m) 0

theorem run_step {E log stk m s n l s'} (hs : CallerStack stk) (hx : ∃ m₃, Mem.ExposeClosure [.int 7] m m₃)
    (hr : Run stk m s n) (h : Step LH E log s l s') :
    (l = none ∧ ∃ n', n' < n ∧ Run stk m s' n') ∨ (l = none ∧ s' = .refused) ∨
      (∃ sn, l = some (.retOut (some seven) sn) ∧
        ∃ m₃ m₄ : Mem, s' = .wait (recordEv stk (.retOut (some seven) (Snapshot.restrict sn m₄.sharedMask))) m₄.recordRet ∧
        Mem.ExposeClosure [.int 7] m m₃ ∧ m₃.RevealShared m₄) := by
  cases hr
  · obtain ⟨rfl, rfl⟩ := stepRet h; exact .inl ⟨rfl, 2, by omega, .s2⟩
  · obtain ⟨rfl, rfl⟩ := stepSrc h; exact .inl ⟨rfl, 1, by omega, .s1⟩
  · obtain ⟨rfl, rfl⟩ := stepVal h; exact .inl ⟨rfl, 0, by omega, .s0⟩
  · rcases stepOut hs h with h' | ⟨-, -, hn⟩ | h'
    · exact .inr (.inr h')
    · exact absurd hx hn
    · exact .inr (.inl h')

theorem refused_star {c t c'} (h : Star S c t c') (hc : c.1 = .refused) : t = [] ∧ c' = c := by
  cases h with
  | refl => exact ⟨rfl, rfl⟩
  | step h' _ => have h1 := h'.1; rw [hc] at h1; exact (no_step_refused h1).elim

theorem run_star {stk m} (hs : CallerStack stk) (hx : ∃ m₃, Mem.ExposeClosure [.int 7] m m₃) {c t c'}
    (h : Star S c t c') :
    ∀ {n}, Run stk m c.1 n → (t = [] ∧ ((∃ n', Run stk m c'.1 n') ∨ c'.1 = .refused)) ∨
      ∃ sn t' m₃ m₄ c₂, t = .retOut (some seven) sn :: t' ∧ Mem.ExposeClosure [.int 7] m m₃ ∧ m₃.RevealShared m₄ ∧
        c₂.1 = .wait (recordEv stk (.retOut (some seven) (Snapshot.restrict sn (Mem.sharedMask m₄)))) (Mem.recordRet m₄) ∧
        Star S c₂ t' c' := by
  induction h with
  | refl => intro n hr; exact .inl ⟨rfl, .inl ⟨n, hr⟩⟩
  | @step c₁ c₂ c₃ l tr hst hrest ih =>
    intro n hr
    rcases run_step hs hx hr hst.1 with ⟨rfl, n', -, hr'⟩ | ⟨rfl, he⟩ | ⟨sn, rfl, m₃, m₄, he, hx', hrs⟩
    · simpa using ih hr'
    · obtain ⟨rfl, rfl⟩ := refused_star hrest he
      exact .inl ⟨rfl, .inr he⟩
    · exact .inr ⟨sn, tr, m₃, m₄, c₂, rfl, hx', hrs, he, hrest⟩

theorem silent_list {l : Option Event} {tr : List Event} (h : l.toList ++ tr = []) : l = none ∧ tr = [] := by
  cases l <;> simp_all

theorem dead_star {c t c'} (h : Star S c t c') (hc : c.1 = .trapped ∨ c.1 = .envWrong ∨ c.1 = .halted ∨ c.1 = .wrong) :
    t = [] ∧ c' = c := by
  cases h with
  | refl => exact ⟨rfl, rfl⟩
  | step h' _ =>
    have h1 := h'.1
    rcases hc with hc | hc | hc | hc <;> rw [hc] at h1
    · exact (no_step_trapped h1).elim
    · exact (no_step_envWrong h1).elim
    · exact (no_step_halted h1).elim
    · exact (no_step_wrong h1).elim

theorem wait_silent {stk m} {c t c'} (h : Star S c t c') : t = [] → c.1 = .wait stk m →
    c'.1 = .wait stk m ∨ c'.1 = .trapped := by
  induction h with
  | refl => intro _ hc; exact .inl hc
  | step hst hrest ih =>
    intro ht hc
    obtain ⟨rfl, rfl⟩ := silent_list ht
    have h1 := hst.1
    rw [hc] at h1
    rcases stepWaitSilent h1 with he | he
    · exact ih rfl he
    · rw [(dead_star hrest (.inl he)).2]; exact .inr he

theorem entry {stk m log fa args ops lo top} {c₀ t c} (h : Star S c₀ (.callIn fa args ops lo top :: t) c) :
    c₀ = (.wait stk m, log) → ∃ c₁, Star S c₁ t c ∧
      (c₁.1 = .envWrong ∨ c₁.1 = .wrong ∨ (args = [] ∧ ∃ m₁, m.EnvOps (EnvSpec.any.area log) ops m₁ ∧
        c₁.1 = .stmt hBody.body (.endBlock [] .stop) hAct (recordEv stk (.callIn fa args ops lo top)) m₁)) := by
  generalize he : Event.callIn fa args ops lo top :: t = tr at h
  induction h generalizing t with
  | refl => cases he
  | @step c₁ c₂ c₃ l tr' hst hrest ih =>
    intro hc; subst hc
    cases l with
    | none =>
      rcases stepWaitSilent hst.1 with h2 | h2
      · exact ih he (Prod.ext h2 (by simpa using hst.2))
      · have := (dead_star hrest (.inl h2)).1; simp_all
    | some e =>
      simp only [Option.toList_some, List.singleton_append, List.cons.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      rcases stepWaitCallIn hst.1 with h' | ⟨h', -⟩ | h'
      · exact ⟨c₂, hrest, .inl h'⟩
      · exact ⟨c₂, hrest, .inr (.inl h')⟩
      · exact ⟨c₂, hrest, .inr (.inr h')⟩

theorem reach_seven {m b} (h : Mem.Reachable m [.int 7] b) : Mem.Reachable m [] b := by
  obtain ⟨ha, h | ⟨v, hv, hr⟩ | h⟩ := h
  · exact ⟨ha, .inl h⟩
  · simp at hv; subst hv; exact absurd hr (by simp [Mem.ValReach])
  · exact ⟨ha, .inr (.inr h)⟩

theorem expose_eq {m m₃} (hi : Mem.EnvClosed m) (h : Mem.ExposeClosure [.int 7] m m₃) : m₃ = m := by
  cases h with
  | done _ => rfl
  | step hs _ =>
    obtain ⟨hr, hb, hsh⟩ := hs
    rw [hi _ _ (reach_seven hr) hb] at hsh; cases hsh

theorem expose_done {m} (hi : Mem.EnvClosed m) : Mem.ExposeClosure [.int 7] m m :=
  .done fun b blk hr hb => hi b blk (reach_seven hr) hb

theorem callerStack_recordEv {stk} (hs : CallerStack stk) (ev : Event) : CallerStack (recordEv stk ev) := by
  match stk, hs with
  | [], _ => trivial
  | .pending .. :: _, _ => trivial
  | .asm .. :: _, _ => trivial

theorem run_has_step {stk m s n log} (hs : CallerStack stk) (hw : MInv m) (hi : Mem.EnvClosed m) (hr : Run stk m s n) :
    ∃ l s', Step LH EnvSpec.any log s l s' := by
  cases hr
  · exact ⟨_, _, .retSome⟩
  · refine ⟨_, _, Step.exprStep ?_ (by simp [PlugRed, RExpr.isBuiltin]; exact .here) .intConst⟩
    rintro ⟨n, ty, kids, r', e', hp, -⟩; cases hp
  · exact ⟨_, _, Step.retV (by simp)⟩
  · have hns : ∀ e c k' a' stk', stk ≠ Frame.internal e c k' a' :: stk' := by
      intro e c k' a' stk' he; subst he; exact hs
    by_cases hr : ∃ m₄, m.RevealShared m₄
    · obtain ⟨m₄, hr⟩ := hr
      exact ⟨_, _, Step.retOut hns rfl (toAbiRet7.mpr ⟨rfl, rfl⟩) (expose_done hi) hr
        (Proof.CStep.snapOK_snapOf (Proof.CStep.revealShared_pres hr hw).1)⟩
    · refine ⟨_, _, Step.retOutRefused (f := fun _ => none) hns rfl (toAbiRet7.mpr ⟨rfl, rfl⟩).withAddrs_none
        (expose_done hi) ?_⟩
      rintro ⟨m₁, r, m₃, m₄, h₁, hx, h₄⟩
      obtain ⟨rfl, rfl⟩ := toAbiRet7.mp h₁
      rw [expose_eq hi hx] at h₄
      exact hr ⟨m₄, h₄⟩

theorem run_not_final {stk m s n} {l : List Event} (hr : Run stk m s n) :
    ¬ S.ub (s, l) ∧ ¬ S.envBad (s, l) ∧ s ≠ .halted ∧ s ≠ .trapped ∧ ¬ S.final (s, l) ∧ ¬ S.trap (s, l) := by
  cases hr <;> simp [S, openLTS]

theorem not_inCall_ret {r sn t} : ¬ InCall (.retOut r sn :: t) := by simp [InCall, invDepth]

/-- The executions of a call of `h` from `(.wait stk m, log)`, one of
three: the entry event then `.envWrong`, if the call in breaks the
contract, or `.wrong`, if its operations need a placement and have no
outcome (`Step.envPlaceUB`); a prefix of `h`'s activation, in the memory after the
operations (which may stop anywhere); or that
activation's return of 7, to a memory `ExposeClosure` obtains from that
one, followed by any suffix. -/
theorem h_cases {stk m log fa args ops lo top t c} (hs : CallerStack stk)
    (hinv : ∀ m₁, m.EnvOps (EnvSpec.any.area log) ops m₁ → Mem.EnvClosed m₁)
    (h : Star S (.wait stk m, log) (.callIn fa args ops lo top :: t) c) :
    (t = [] ∧ (c.1 = .envWrong ∨ c.1 = .wrong)) ∨
      ∃ m₁, m.EnvOps (EnvSpec.any.area log) ops m₁ ∧
        ((t = [] ∧ ((∃ n, Run (recordEv stk (.callIn fa args ops lo top)) m₁ c.1 n) ∨ c.1 = .refused)) ∨
          ∃ sn t' m₃ m₄ c₂, t = .retOut (some seven) sn :: t' ∧ Mem.ExposeClosure [.int 7] m₁ m₃ ∧
            m₃.RevealShared m₄ ∧
            c₂.1 = .wait (recordEv (recordEv stk (.callIn fa args ops lo top))
              (.retOut (some seven) (Snapshot.restrict sn (Mem.sharedMask m₄)))) (Mem.recordRet m₄) ∧ Star S c₂ t' c) := by
  obtain ⟨c₁, h1, he | he | ⟨-, m₁, hops, he⟩⟩ := entry h rfl
  · obtain ⟨rfl, rfl⟩ := dead_star h1 (.inr (.inl he)); exact .inl ⟨rfl, .inl he⟩
  · obtain ⟨rfl, rfl⟩ := dead_star h1 (.inr (.inr (.inr he))); exact .inl ⟨rfl, .inr he⟩
  · refine .inr ⟨m₁, hops, ?_⟩
    exact run_star (callerStack_recordEv hs _) ⟨_, expose_done (hinv _ hops)⟩ h1 (by rw [he]; exact .s3)

/-- **`h` is totally correct** for `retSpec seven` from every waiting
configuration `CImplements` admits. -/
theorem h_total {stk m log fa args ops lo top} (hs : CallerStack stk) (hw : MInv m)
    (hinv : ∀ m₁, m.EnvOps (EnvSpec.any.area log) ops m₁ → Mem.EnvClosed m₁) :
    CallInTotal LH EnvSpec.any (retSpec seven) stk m log fa args ops lo top := by
  have hs' := callerStack_recordEv hs (.callIn fa args ops lo top)
  refine ⟨?safe, ?noStuck, ?ret, ?halt, ?trap, ?total⟩
  case safe =>
    intro t c₀ l c h hst ⟨t', ht, hin⟩ hub
    cases t with
    | nil =>
      cases l with
      | none => simp at ht
      | some e =>
        simp only [List.nil_append, Option.toList_some, List.cons.injEq] at ht
        obtain ⟨rfl, rfl⟩ := ht
        have h1 := hst.1
        rcases wait_silent h rfl rfl with h0 | h0 <;> rw [h0] at h1
        · rcases stepWaitCallIn h1 with he | ⟨-, hf, hn⟩ | ⟨-, m₁, -, he⟩
          · simp [openLTS, he] at hub
          · exact ⟨stk, m, _, ops, h0, rfl, rfl, hf, hn⟩
          · simp [openLTS, he] at hub
        · exact (no_step_trapped h1).elim
    | cons x t₁ =>
      simp only [List.cons_append, List.cons.injEq] at ht
      obtain ⟨rfl, rfl⟩ := ht
      have h1 := hst.1
      rcases h_cases hs hinv h with ⟨-, he | he⟩ | ⟨m₁, hops, ⟨-, ⟨n, hr⟩ | he⟩ | ⟨sn, t'', -, -, -, rfl, -⟩⟩
      · rw [he] at h1; exact (no_step_envWrong h1).elim
      · rw [he] at h1; exact (no_step_wrong h1).elim
      · rcases run_step hs' ⟨_, expose_done (hinv _ hops)⟩ hr h1 with ⟨-, n', -, hr'⟩ | ⟨-, he⟩ | ⟨_, -, m₃, m₄, he, -⟩
        · exact absurd hub (run_not_final (l := c.2) hr').1
        · simp [openLTS, he] at hub
        · simp [openLTS, he] at hub
      · rw [he] at h1; exact (no_step_refused h1).elim
      · exact absurd hin (by simpa using not_inCall_ret (r := some seven) (sn := sn) (t := t'' ++ l.toList))
  case noStuck =>
    intro t c h hin hst
    rcases h_cases hs hinv h with ⟨-, he | he⟩ | ⟨m₁, hops, ⟨-, ⟨n, hr⟩ | he⟩ | ⟨_, t', -, -, -, rfl, -⟩⟩
    · exact hst.2.2.2.1 (by simp [openLTS, he])
    · exact hst.2.1 (by simp [openLTS, he])
    · obtain ⟨l, s', hst'⟩ := run_has_step (log := c.2) hs' (Proof.CStep.envOps_pres hops hw).1 (hinv _ hops) hr
      exact hst.2.2.2.2.2 l (s', c.2 ++ l.toList) ⟨hst', rfl⟩
    · exact hst.2.2.1 (by simp [openLTS, he])
    · exact absurd hin not_inCall_ret
  case ret =>
    intro t r sn c stk' m' h hd hc
    rcases h_cases hs hinv h with ⟨ht, -⟩ | ⟨m₁, -, ⟨ht, -⟩ | ⟨_, t', -, -, -, ht, -⟩⟩
    · simp at ht
    · simp at ht
    · cases t with
      | nil => simp at ht; simp [retSpec, ht.1]
      | cons x t =>
        obtain ⟨rfl, -⟩ := List.cons.inj ht; simp [invDepth] at hd
  case halt =>
    intro t c₀ l c h hst hin hc
    have h' : Star S (.wait stk m, log) (.callIn fa args ops lo top :: (t ++ l.toList)) c := by
      simpa using Star.trans h (Star.step hst (.refl _))
    rcases h_cases hs hinv h' with ⟨-, he | he⟩ | ⟨m₁, -, ⟨-, ⟨n, hr⟩ | he⟩ | ⟨_, t', -, -, -, ht, -⟩⟩
    · rw [hc] at he; cases he
    · rw [hc] at he; cases he
    · exact absurd hc (run_not_final (l := c.2) hr).2.2.1
    · rw [hc] at he; cases he
    · rw [ht] at hin; exact absurd hin not_inCall_ret
  case trap =>
    intro t c₀ l c h hst hin hc
    have h' : Star S (.wait stk m, log) (.callIn fa args ops lo top :: (t ++ l.toList)) c := by
      simpa using Star.trans h (Star.step hst (.refl _))
    rcases h_cases hs hinv h' with ⟨-, he | he⟩ | ⟨m₁, -, ⟨-, ⟨n, hr⟩ | he⟩ | ⟨_, t', -, -, -, ht, -⟩⟩
    · rw [hc] at he; cases he
    · rw [hc] at he; cases he
    · exact absurd hc (run_not_final (l := c.2) hr).2.2.2.1
    · rw [hc] at he; cases he
    · rw [ht] at hin; exact absurd hin not_inCall_ret
  case total =>
    intro c₁ h x hin _
    rcases h_cases hs hinv h with ⟨-, he | he⟩ | ⟨m₁, hops, ⟨-, ⟨n, hr⟩ | he⟩ | ⟨_, t', -, -, -, ht, -⟩⟩
    · have h0 := (x.steps 0).1; rw [x.start, he] at h0; exact no_step_envWrong h0
    · have h0 := (x.steps 0).1; rw [x.start, he] at h0; exact no_step_wrong h0
    · -- every step of `x` moves down the activation until the return, which leaves the call
      have key : ∀ j, x.traceUpTo j = [] ∧ ∃ n', n' + j ≤ n ∧ Run (recordEv stk (.callIn fa args ops lo top)) m₁ (x.st j).1 n' := by
        intro j
        induction j with
        | zero => exact ⟨x.traceUpTo_zero, n, by omega, by rw [x.start]; exact hr⟩
        | succ j ih =>
          obtain ⟨htr, n', hn, hr'⟩ := ih
          rcases run_step hs' ⟨_, expose_done (hinv _ hops)⟩ hr' (x.steps j).1 with
            ⟨hl, n'', hlt, hr''⟩ | ⟨-, he⟩ | ⟨_, hl, -⟩
          · exact ⟨by rw [x.traceUpTo_succ, htr, hl]; rfl, n'', by omega, hr''⟩
          · have h0 := (x.steps (j + 1)).1; rw [he] at h0; exact (no_step_refused h0).elim
          · exact absurd (hin (j + 1)) (by rw [x.traceUpTo_succ, htr, hl]; exact not_inCall_ret)
      obtain ⟨-, n', hn, -⟩ := key (n + 1)
      omega
    · have h0 := (x.steps 0).1; rw [x.start, he] at h0; exact no_step_refused h0
    · simp at ht

/-- `h` keeps every invariant `Inv` that holds after the call's
operations, where those leave the baseline invariant, and that resolving
the shared bytes' dead fragments (`Mem.RevealShared`) and recording a
return's mask and view (`Mem.recordRet`) keep: it never yields, and its return
shares nothing new, so it returns in the memory it started in, with the
shared dead fragments resolved and the return's mask and view recorded. The return `KeepsInv.ret` asks about is the invocation's
own (`invDepth 0 t = some 0`): a later call's return need not keep
`Inv` (`h_keeps_flag`). -/
theorem h_keeps_of {Inv : Mem → Prop} {stk m log fa args ops lo top} (hs : CallerStack stk)
    (hinv : ∀ m₁, m.EnvOps (EnvSpec.any.area log) ops m₁ → Mem.EnvClosed m₁)
    (hI : ∀ m₁, m.EnvOps (EnvSpec.any.area log) ops m₁ → Inv m₁)
    (hrev : ∀ m m', Inv m → m.RevealShared m' → Inv m') (hrec : ∀ m, Inv m → Inv m.recordRet) :
    KeepsInv LH EnvSpec.any Inv stk m log fa args ops lo top := by
  refine ⟨?yield, ?kret⟩
  case yield =>
    intro t ev c stk' m' h hin hy hc
    rcases h_cases hs hinv h with ⟨ht, -⟩ | ⟨m₁, -, ⟨ht, -⟩ | ⟨_, t', -, -, -, ht, -⟩⟩
    · simp at ht
    · simp at ht
    · cases t with
      | nil => simp at ht; rw [ht.1] at hy; exact hy.elim
      | cons x t => obtain ⟨rfl, -⟩ := List.cons.inj ht; exact absurd hin not_inCall_ret
  case kret =>
    intro t r sn c stk' m' h hd hc
    rcases h_cases hs hinv h with ⟨ht, -⟩ | ⟨m₁, hops, ⟨ht, -⟩ | ⟨sn', t', m₃, m₄, c₂, ht, hx, hrs, hc₂, hrest⟩⟩
    · simp at ht
    · simp at ht
    · cases t with
      | nil =>
        simp at ht
        obtain ⟨-, rfl⟩ := ht
        rw [expose_eq (hinv _ hops) hx] at hrs
        rcases wait_silent hrest rfl hc₂ with h' | h'
        · rw [hc] at h'; cases h'; exact hrec _ (hrev _ _ (hI _ hops) hrs)
        · rw [hc] at h'; cases h'
      | cons x t =>
        obtain ⟨rfl, -⟩ := List.cons.inj ht; simp [invDepth] at hd

/-- `h` keeps the baseline invariant. -/
theorem h_keeps {stk m log fa args ops lo top} (hs : CallerStack stk)
    (hinv : ∀ m₁, m.EnvOps (EnvSpec.any.area log) ops m₁ → Mem.EnvClosed m₁) :
    KeepsInv LH EnvSpec.any Mem.EnvClosed stk m log fa args ops lo top :=
  h_keeps_of hs hinv hinv (fun _ _ h hr => envClosed_revealShared hr h) fun _ h => h.recordRet

/-- **`h` implements its specification** (`return 7`). -/
theorem h_seven : CImplements LH EnvSpec.any hSym (retSpec seven) :=
  fun _ _ _ _ _ _ _ _ hs hw hinv _ _ _ _ => ⟨h_total hs hw hinv, h_keeps hs hinv⟩

/-! ### Arbitrary memories

`h` again, in memories with a second block: the specification's
quantification over arbitrary waiting configurations, and invariants
other than the baseline. -/

/-- `h`'s block, shared at 64. -/
def hBlk : Block := blk0 .untyped 1 1 (.function (some 0) "h") .unit (some 64) true

/-- `h`'s block and a second block `b₁`. -/
def hMem2 (b₁ : Block) : Mem :=
  { blocks := fun b => if b = 0 then some hBlk else if b = 1 then some b₁ else none, next := 2, clock := 1, retMasks := [], handoffViews := [],
    ambRep := id, vaSlots := fun _ _ => none, vaLive := fun _ _ => false }

theorem hMem2_block {b₁ : Block} {b : BlockId} {blk : Block} (h : (hMem2 b₁).blocks b = some blk) :
    (b = 0 ∧ blk = hBlk) ∨ (b = 1 ∧ blk = b₁) := by
  by_cases h0 : b = 0
  · subst h0; simp [hMem2] at h; exact .inl ⟨rfl, h.symm⟩
  · by_cases h1 : b = 1
    · subst h1; simp [hMem2] at h; exact .inr ⟨rfl, h.symm⟩
    · simp [hMem2, h0, h1] at h

/-- A two-block memory whose second block is one byte, of alignment 1,
with recorded address 128 and no recorded death, is well formed. -/
theorem hMem2_minv {b₁ : Block} (hs : b₁.size = 1) (ha : b₁.align = 1) (hp : b₁.addr = some 128)
    (hd : b₁.died = none) : MInv (hMem2 b₁) := by
  refine ⟨fun b hb => ?_, fun b blk hb _ => ?_,
    ⟨fun b => if b = 0 then 64 else 128, fun b blk hb => ?_, fun b b' blk blk' hne hb hb' _ _ => ?_, by simp [hMem2]⟩⟩
  · have h0 : b ≠ 0 := by rintro rfl; simp [hMem2] at hb
    have h1 : b ≠ 1 := by rintro rfl; simp [hMem2] at hb
    simp [hMem2, h0, h1]
  · rcases hMem2_block hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact hd
  · rcases hMem2_block hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp [hBlk, blk0, Block.Fits, Mem.addrBound]
    · simp [hs, ha, hp, Block.Fits, Mem.addrBound]
  · rcases hMem2_block hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hMem2_block hb' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    all_goals first | exact absurd rfl hne | simp [hBlk, blk0, hs]

/-- `hMem2` with block 1 replaced by a block with an address has every
block placed. -/
theorem hMem2_update_placed {b₁ blk' : Block} (h : blk'.addr.isSome = true) :
    ((hMem2 b₁).update 1 blk').AllPlaced := by
  intro b blk hb
  by_cases h1 : b = 1
  · subst h1; simp [Mem.update] at hb; rw [← hb]; exact h
  · simp only [Mem.update, h1, ↓reduceIte] at hb
    rcases hMem2_block hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact absurd rfl h1

theorem hMem2_target (b₁ : Block) : CallInTarget LH (hMem2 b₁) 64 0 hF hBody :=
  ⟨0, _, "h", rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ### A call in over a live announcement (#645 PR C2a) -/

/-- A 16-byte buffer the environment announced at `0x7f00`. -/
def stkBuf : Block :=
  { size := 16, align := 1, contents := fun _ => .undef, alive := true, addr := some 0x7f00, exposed := true,
    born := 0, died := none, shared := true, owner := .envHeap, kind := .object true, ty := .unknown }

theorem stkBuf_meets : (hMem2 stkBuf).EnvMeets 0x7000 0x8000 :=
  ⟨1, _, _, rfl, rfl, rfl, rfl, by decide, by decide, by decide, by decide⟩

theorem stkBuf_below : ¬ (hMem2 stkBuf).EnvMeets 0x7000 0x7f00 := by
  rintro ⟨b, blk, a, hb, -, ho, ha, -, -, h, -⟩
  rcases hMem2_block hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · simp [hBlk, blk0] at ho
  · simp [stkBuf] at ha; omega

/-- **A call in of `h`, callable and permitted, whose stack `[lo, top)`
meets a live announcement is the environment's violation**, and it does
not enter `h`; the same call with its top at the buffer's start does. -/
theorem h_callIn_overlap :
    Step LH EnvSpec.any [] (.wait [] (hMem2 stkBuf)) (some (.callIn 64 [] [] 0x7000 0x8000)) .envWrong ∧
      (∀ s, Step LH EnvSpec.any [] (.wait [] (hMem2 stkBuf)) (some (.callIn 64 [] [] 0x7000 0x8000)) s →
        s = .envWrong) ∧
      Step LH EnvSpec.any [] (.wait [] (hMem2 stkBuf)) (some (.callIn 64 [] [] 0x7000 0x7f00))
        (.stmt hBody.body (.endBlock [] .stop) hAct [] (hMem2 stkBuf)) := by
  refine ⟨.envBad (.inr ⟨_, .nil, .inr ⟨0, hF, hBody, hMem2_target _, by decide, rfl⟩,
      .inr (.inr (.inr stkBuf_meets))⟩), fun s h => ?_,
    Step.callIn (bs := []) trivial (hMem2_target _) (by decide) .nil (.scalar rfl .nil) rfl .nil stkBuf_below⟩
  cases h
  all_goals try rfl
  case envPlaceUB => rename_i hf _ he _ _; simp only [envRespOps, Option.some.injEq] at he; subst he; cases hf
  case callIn => rename_i hops hbr _; cases hops; exact absurd stkBuf_meets hbr
  case callInVol => rename_i hops hbr _; cases hops; exact absurd stkBuf_meets hbr
  case callInUB => rename_i hops hbr _; cases hops; exact absurd stkBuf_meets hbr

/-- Wherever a call in at 64 may start `h`, it calls `h`: `LH` defines
no other function. -/
theorem h_symAddr_of {m ops} (ht : ∀ m₁, m.EnvOps EnvSpec.any.imageArea ops m₁ → CallInTarget LH m₁ 64 0 hF hBody) :
    SymAddr LH EnvSpec.any m ops hSym 64 :=
  ⟨0, hF, hBody, rfl, fun m₁ h => ⟨ht m₁ h, fun _ _ _ ht' => target_LH ht'⟩⟩

/-- `h` has no parameters, so its scalar admission condition holds at
every address, with every argument list and operations. -/
theorem h_admits_any (m : Mem) (fa : Nat) (args : List AbiVal) (ops : List EnvOp) :
    CallAdmits LH EnvSpec.any m fa args ops := by
  intro u d body m₁ m₂ vs dest ht _ _ hd
  obtain ⟨rfl, rfl, rfl⟩ := target_LH ht
  rcases hd with ⟨-, hl⟩ | ⟨hm⟩
  all_goals try exact nomatch hm
  cases hl
  exact ⟨_, _, _, .nil⟩

/-- `CallAdmits` is conditional: it holds where no call in reaches a
definition (nothing is at 80 in `hMem`), with no binding to check. -/
theorem admits_no_target : CallAdmits LH EnvSpec.any hMem 80 [] [] := by
  intro u d body m₁ m₂ vs dest ht _ hops
  cases hops
  obtain ⟨b, blk, f, hb, -, -, ha, -⟩ := ht
  obtain ⟨rfl, rfl⟩ := hMem_block hb
  cases ha

/-- The steps of a call of `h` at 64 with operations `ops`, from the
waiting state `(.wait [] m, log)` to the pending return of 7 (`.ret`),
in the memory after the operations. -/
theorem h_to_ret {m m₁ ops} (log : List Event) (ht : CallInTarget LH m₁ 64 0 hF hBody)
    (hops : m.EnvOps (EnvSpec.any.area log) ops m₁) :
    Star S (.wait [] m, log) [.callIn 64 [] ops 0 0]
      (.ret (.int 7) (.endBlock [] .stop) hAct [] m₁, log ++ [.callIn 64 [] ops 0 0]) := by
  have h1 : S.step (.wait [] m, log) (some (.callIn 64 [] ops 0 0))
      (.stmt hBody.body (.endBlock [] .stop) hAct [] m₁, log ++ [.callIn 64 [] ops 0 0]) :=
    ⟨Step.callIn (bs := []) trivial ht (by decide) hops (.scalar rfl .nil) rfl .nil (Mem.not_envMeets_zero _ _), rfl⟩
  have h2 : S.step (.stmt hBody.body (.endBlock [] .stop) hAct [] m₁, log ++ [.callIn 64 [] ops 0 0]) none
      (.expr (.src (ex (.intConst 7))) .ret (.endBlock [] .stop) hAct [] m₁, log ++ [.callIn 64 [] ops 0 0]) :=
    ⟨Step.retSome, by simp⟩
  have h3 : S.step (.expr (.src (ex (.intConst 7))) .ret (.endBlock [] .stop) hAct [] m₁, log ++ [.callIn 64 [] ops 0 0])
      none (.expr (.val (.int 7) []) .ret (.endBlock [] .stop) hAct [] m₁, log ++ [.callIn 64 [] ops 0 0]) := by
    refine ⟨Step.exprStep ?_ (by simp [PlugRed, RExpr.isBuiltin]; exact .here) .intConst, by simp⟩
    rintro ⟨n, ty, kids, r', e', hp, -⟩
    cases hp
  have h4 : S.step (.expr (.val (.int 7) []) .ret (.endBlock [] .stop) hAct [] m₁, log ++ [.callIn 64 [] ops 0 0])
      none (.ret (.int 7) (.endBlock [] .stop) hAct [] m₁, log ++ [.callIn 64 [] ops 0 0]) :=
    ⟨Step.retV (by simp), by simp⟩
  simpa using Star.step h1 (Star.step h2 (Star.step h3 (Star.step h4 (.refl _))))

/-- ... and on to its return of 7, sharing what `ExposeClosure` shares. -/
theorem h_runs_from {m m₁ m₃ ops} (log : List Event) (ht : CallInTarget LH m₁ 64 0 hF hBody)
    (hops : m.EnvOps (EnvSpec.any.area log) ops m₁) (hw : MInv m₁) (hx : Mem.ExposeClosure [.int 7] m₁ m₃)
    (hp : m₃.AllPlaced) :
    Star S (.wait [] m, log) [.callIn 64 [] ops 0 0, .retOut (some seven) (Proof.CStep.snapOf m₃)]
      (.wait [] m₃.recordRet, log ++ [.callIn 64 [] ops 0 0, .retOut (some seven) (Proof.CStep.snapOf m₃)]) := by
  have h5 : S.step (.ret (.int 7) (.endBlock [] .stop) hAct [] m₁, log ++ [.callIn 64 [] ops 0 0])
      (some (.retOut (some seven) (Proof.CStep.snapOf m₃)))
      (.wait [] m₃.recordRet, log ++ [.callIn 64 [] ops 0 0, .retOut (some seven) (Proof.CStep.snapOf m₃)]) :=
    ⟨Step.retOut (by simp) rfl (.val (.int rfl)) hx (.done (sharedResolved_of_placed hp))
      (Proof.CStep.snapOK_snapOf ((Proof.CStep.exposeClosure_pres hx) hw).1), by simp⟩
  simpa using Star.trans (h_to_ret log ht hops) (Star.step h5 (.refl _))

/-- A private block the environment can reach (exposed) but that has no
placement: it is as large as the address space. -/
def hugeBlk : Block := { blk0 (fxBytes Mem.addrBound) Mem.addrBound 1 (.object true) .unit none false with exposed := true }

/-- No return of `h` from `hMem2 hugeBlk` can share the huge block. -/
theorem no_expose_huge {m₃} (h : Mem.ExposeClosure [.int 7] (hMem2 hugeBlk) m₃) : False := by
  cases h with
  | done hd =>
    have := hd 1 hugeBlk ⟨⟨_, rfl, rfl⟩, .inl ⟨_, rfl, rfl⟩⟩ rfl
    cases this
  | step hs _ =>
    obtain ⟨hr, hb, hsh, hS⟩ := hs
    rcases hMem2_block hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · cases hsh
    · cases hS with
      | mk hR _ =>
        cases hR with
        | known hb' _ ha => cases hb'; cases ha
        | fresh hb' _ _ hv =>
          cases hb'
          obtain ⟨-, hpos, hle, -⟩ := hv
          simp only [hugeBlk, blk0, Mem.addrBound] at hle
          omega

/-- `hMem2 hugeBlk` with the huge block given the address 128, which
asks nothing of it (`Mem.withAddrs`): there its sharing needs no
placement. -/
theorem huge_fill_closure : ∃ m₃, ((hMem2 hugeBlk).withAddrs fun _ => some 128).ExposeClosure [.int 7] m₃ := by
  refine ⟨_, .step (.mk (b := 1) ⟨⟨{ hugeBlk with addr := some 128 }, rfl, rfl⟩, .inl ⟨_, rfl, rfl⟩⟩ rfl rfl
    (.mk (.known rfl rfl rfl) rfl)) (.done ?_)⟩
  intro b blk hr hb
  rcases b with _ | _ | b <;> simp [hMem2, Mem.withAddrs, Mem.update, hugeBlk, hBlk, blk0] at hb <;> subst hb <;> rfl

/-- **A return that can share only with a placement the memory lacks is
refused** (#1132, formerly `h_share_ub_rejected`): from `hMem2 hugeBlk`,
a memory in which the environment can reach a private block with no
placement, `h`'s return converts 7, and with an address chosen for the
huge block it could share it (`huge_fill_closure`), but it has none
(`no_expose_huge`): the units' placement refusal (`Step.retOutRefused`),
which `CallInTotal.safe` admits, not undefined behaviour. -/
theorem h_share_refused :
    S.step (.ret (.int 7) (.endBlock [] .stop) hAct [] (hMem2 hugeBlk), [hCall]) none (.refused, [hCall]) := by
  obtain ⟨m₃, hcl⟩ := huge_fill_closure
  exact ⟨.retOutRefused (f := fun _ => some 128) (fun _ _ _ _ _ h => nomatch h) rfl (toAbiRet7.mpr ⟨rfl, rfl⟩)
    (by simpa [Cont.scopes, Mem.freeAll] using hcl) fun ⟨_, _, m₃, _, h₁, hx, _⟩ => by
      obtain ⟨rfl, rfl⟩ := toAbiRet7.mp h₁
      exact no_expose_huge (by simpa [Cont.scopes, Mem.freeAll] using hx), by simp⟩

/-- **... and not undefined** (#1132): with an address chosen for the huge
block the return converts and shares, so neither `Step.retOutUB` nor
`Step.retOutShareUB` applies. -/
theorem h_share_not_wrong :
    ¬ S.step (.ret (.int 7) (.endBlock [] .stop) hAct [] (hMem2 hugeBlk), [hCall]) none (.wrong, [hCall]) := by
  rintro ⟨h, -⟩
  cases h
  case retOutMemShareUB => exact nomatch ‹Val.int 7 = Val.agg _›
  case retOutUB h => exact absurd ⟨_, _, _, (toAbiRet7.mpr ⟨rfl, rfl⟩).withAddrs_none⟩ h
  case retOutShareUB h =>
    obtain ⟨m₃, hcl⟩ := huge_fill_closure
    exact h ⟨fun _ => some 128, _, _, m₃, toAbiRet7.mpr ⟨rfl, rfl⟩, by simpa [Cont.scopes, Mem.freeAll] using hcl⟩
  case retNoreturnUB h => exact absurd h h_not_noreturn

/-! ### The clauses of the placement exception

`EnvPlaceStep` as a classifier, clause by clause: each negative
theorem below becomes false once its clause is dropped (the
`EnvPlaceStep` judgment it denies then holds), and the companion fact
shows why. -/

/-- In `hMem`, no shared object holds 128. -/
theorem hMem_not_shared {b blk base} : ¬ Mem.SharedAt hMem 128 b blk base := fun ⟨hb, _, ho, _⟩ => by
  obtain ⟨rfl, rfl⟩ := hMem_block hb; exact absurd ho (by decide)

/-- A read at 128 from `hMem` has no outcome... -/
theorem hMem_read_no_outcome {A : Nat → Prop} : ¬ ∃ m₁, hMem.EnvOps A [.read 128 0] m₁ := by
  rintro ⟨m₁, h⟩
  cases h with
  | read hr _ => obtain ⟨_, _, _, _, hsa, -⟩ := hr; exact hMem_not_shared hsa

/-- ... **but it is no placement failure** (`EnvPlaceStep`'s
`Mem.EnvPlaceFail` clause): the environment read memory no shared object
holds, its contract violation, not the fallback. -/
theorem envPlace_needs_fail :
    ¬ EnvPlaceStep EnvSpec.any (.wait [] hMem, []) (some (.callIn 64 [] [.read 128 0] 0 0)) := by
  rintro ⟨stk, m, ev, ops, h0, hl, hr, hf, -⟩
  cases h0; cases hl
  simp only [envRespOps, Option.some.injEq] at hr; subst hr
  cases hf with
  | readExpose hsa _ _ _ => exact hMem_not_shared hsa
  | readClosure hsa _ _ _ => exact hMem_not_shared hsa
  | read hr _ => obtain ⟨_, _, _, _, hsa, -⟩ := hr; exact hMem_not_shared hsa

/-- In `SemTestsDeep.mFr` a read of the fragment fails for want of a
placement and has no outcome... -/
theorem mFr_read_fails :
    SemTestsDeep.mFr.EnvPlaceFail (({} : EnvSpec).area []) [.read (Mem.addrBound - 8) 0] ∧
      ¬ ∃ m₁, SemTestsDeep.mFr.eraseEnvMarks.EnvOps (({} : EnvSpec).area []) [.read (Mem.addrBound - 8) 0] m₁ := by
  have h := SemTestsDeep.env_read_place_ub [] .ret .stop hAct 0
  cases h with
  | envPlaceUB he _ _ hf hn =>
    simp only [envRespOps, Option.some.injEq] at he; subst he; exact ⟨hf, hn⟩

/-- ... **but a call in carrying no operations is no placement failure**
(`EnvPlaceStep`'s `envRespOps ev = some ops` clause): the failure must
be of the response's own operations. -/
theorem envPlace_own_ops : ¬ EnvPlaceStep {} (.wait [] SemTestsDeep.mFr, []) (some (.callIn 64 [] [] 0 0)) := by
  rintro ⟨stk, m, ev, ops, h0, hl, hr, -, hn⟩
  cases h0; cases hl
  simp only [envRespOps, Option.some.injEq] at hr; subst hr
  exact hn ⟨_, .nil⟩

/-- **A step from a computing state is no environment placement failure**
(`EnvPlaceStep`'s waiting-state clause), even with an environment label
whose operations fail for want of a placement (`mFr_read_fails`): the
units' own fallbacks are not excused. -/
theorem envPlace_needs_wait :
    ¬ EnvPlaceStep {} (.stmt .null .stop hAct [] SemTestsDeep.mFr, [])
      (some (.callIn 64 [] [.read (Mem.addrBound - 8) 0] 0 0)) := by
  rintro ⟨stk, m, ev, ops, h0, -⟩
  cases h0

/-- **A silent step is no environment placement failure**
(`EnvPlaceStep`'s label clause), even from a waiting memory in which a
read fails for want of a placement (`mFr_read_fails`): the failing
operations must be the step's own label's. -/
theorem envPlace_needs_label : ¬ EnvPlaceStep {} (.wait [] SemTestsDeep.mFr, []) none := by
  rintro ⟨stk, m, ev, ops, -, hl, -⟩
  cases hl

/-- A shared `char` 0, at the fragment's address in `mFr`. -/
def intSh : Block :=
  { size := 1, align := 1, contents := fun _ => .int 0, alive := true, addr := some (Mem.addrBound - 8),
    exposed := true, born := 0, died := none, shared := true, kind := .object true, owner := .unit, ty := fxChar }

/-- `mFr` with `intSh` as block 3, overlapping the fragment (a memory no
placement makes consistent, which `EnvPlaceStep` is stated for). -/
def mFrI : Mem :=
  { blocks := fun b => if b = 0 then some SemTestsDeep.bigSh else if b = 1 then some SemTestsDeep.fragSh
      else if b = 2 then some SemTestsDeep.oneBlk else if b = 3 then some intSh else none,
    next := 4, clock := 1, retMasks := [], handoffViews := [], ambRep := id, vaSlots := fun _ _ => none, vaLive := fun _ _ => false }

theorem mFrI_no_reveal : ¬ ∃ m' a, mFrI.Reveal 2 m' a := by
  rintro ⟨m', a, h⟩
  cases h with
  | known hb _ ha => simp [mFrI] at hb; subst hb; cases ha
  | fresh hb _ _ hv =>
    simp [mFrI] at hb; subst hb
    obtain ⟨-, h0, h1, hd, -⟩ := hv
    have e0 := hd 0 SemTestsDeep.bigSh 1 (by decide) rfl rfl trivial
    have e1 := hd 1 SemTestsDeep.fragSh (Mem.addrBound - 8) (by decide) rfl rfl trivial
    simp [SemTestsDeep.bigSh, SemTestsDeep.fragSh, SemTestsDeep.ptrSh, SemTestsDeep.oneBlk, Mem.addrBound]
      at h1 e0 e1
    omega

/-- In `mFrI` the read of 0 at the fragment's address fails for want of a
placement, through block 1... -/
theorem mFrI_read_fails {A : Nat → Prop} : mFrI.EnvPlaceFail A [.read (Mem.addrBound - 8) 0] := by
  refine .readExpose (b := 1) (blk := SemTestsDeep.fragSh) (base := Mem.addrBound - 8)
    ⟨rfl, rfl, rfl, rfl, rfl, Nat.le_refl _, by simp [SemTestsDeep.fragSh, SemTestsDeep.ptrSh, Mem.addrBound]⟩
    (fun p i hm _ => by
      simp only [SemTestsDeep.fragSh, List.mem_singleton] at hm
      cases hm; exact ⟨SemTestsDeep.oneBlk, rfl, by decide⟩) ?_ fun ⟨m₁, he⟩ => ?_
  · have := (0 : BitVec 8).isLt
    refine ⟨fun b => if b = 0 then 1 else if b = 1 then Mem.addrBound - 8 else if b = 2 then 256
        else Mem.addrBound - 8, fun b blk hb => ?_, fun c hc => by simp [mFrI] at hc, fun b blk hb hp => ?_, ?_⟩
    · rcases b with _ | _ | _ | _ | b <;> simp [mFrI] at hb <;> subst hb <;>
        simp [SemTestsDeep.bigSh, SemTestsDeep.fragSh, SemTestsDeep.ptrSh, SemTestsDeep.oneBlk, intSh,
          Block.Fits, Mem.addrBound]
    · rcases hp with ⟨_, hp⟩ | ⟨_, _, hp⟩ <;> simp [Mem.norm] at hp
      obtain ⟨rfl, -⟩ := hp; simp [mFrI] at hb; subst hb; simp [SemTestsDeep.oneBlk, Mem.addrBound]
    · simp [Mem.norm, Mem.locOf, bytesOfInt]
  · simp only [SemTestsDeep.fragSh, SemTestsDeep.ptrSh, Nat.sub_self, ite_true] at he
    cases he with
    | fragLive _ hp _ =>
      cases hp with
      | blk _ _ he => cases he with | mk hr _ => exact mFrI_no_reveal ⟨_, _, hr⟩
    | fragDead hnl => exact hnl ⟨SemTestsDeep.oneBlk, rfl, rfl⟩
    | other h => exact h _ _ rfl

/-- ... and has an outcome, through block 3: nothing the environment
reaches is private (only one isolated fragment refers to block 2, so it
is not reachable). -/
theorem mFrI_readOK : mFrI.ReadOK (Mem.addrBound - 8) 0 mFrI := by
  refine ⟨3, intSh, Mem.addrBound - 8, mFrI, ⟨rfl, rfl, rfl, rfl, rfl, Nat.le_refl _,
    by simp [intSh, Mem.addrBound]⟩, .other (by simp [intSh]) .nil, .inl (by simp [intSh, Mem.intByte]),
    .done fun b blk hr hb => ?_⟩
  rcases b with _ | _ | _ | _ | b <;> simp [mFrI] at hb <;> subst hb
  · rfl
  · rfl
  · exfalso
    obtain ⟨-, ⟨blk, hb, hex⟩ | ⟨v, hv, -⟩ | ⟨b', blk', i, hb', -, hsh, hi, p, hw, -⟩⟩ := hr
    · simp [mFrI] at hb; subst hb; simp [SemTestsDeep.oneBlk] at hex
    · simp at hv
    · rcases b' with _ | _ | _ | _ | b' <;> simp [mFrI] at hb' <;> subst hb'
      · simp [Mem.getBytes, Mem.wholePtr, SemTestsDeep.bigSh, List.range_succ] at hw
      · simp [SemTestsDeep.fragSh, SemTestsDeep.ptrSh] at hi
        subst hi
        simp [Mem.getBytes, Mem.wholePtr, SemTestsDeep.fragSh, SemTestsDeep.ptrSh, List.range_succ] at hw
      · simp [SemTestsDeep.oneBlk] at hsh
      · simp [intSh] at hi
  · rfl

theorem mFrI_read_outcome {A : Nat → Prop} : ∃ m₁, mFrI.EnvOps A [.read (Mem.addrBound - 8) 0] m₁ :=
  ⟨_, .read mFrI_readOK .nil⟩

/-- **An available outcome keeps a response from being classified as the
fallback** (`EnvPlaceStep`'s `¬ ∃ m₁, EnvOps` clause): the read has a
placement failure through block 1 (`mFrI_read_fails`) and an outcome
through block 3 (`mFrI_read_outcome`). -/
theorem envPlace_needs_no_outcome :
    ¬ EnvPlaceStep {} (.wait [] mFrI, []) (some (.callIn 64 [] [.read (Mem.addrBound - 8) 0] 0 0)) := by
  rintro ⟨stk, m, ev, ops, h0, hl, hr, -, hn⟩
  cases h0; cases hl
  simp only [envRespOps, Option.some.injEq] at hr; subst hr
  exact hn (Mem.envOps_eraseEnvMarks' mFrI_read_outcome)

/-- `mFrI` with blocks 1 and 3, the two shared blocks at the fragment's
address, marked as returned call outs' result buffers
(`Block.envNoWrite`, as `Step.extRet` marks one). -/
def mFrIM : Mem :=
  { mFrI with blocks := fun b => if b = 1 then some { SemTestsDeep.fragSh with envNoWrite := true }
      else if b = 3 then some { intSh with envNoWrite := true } else mFrI.blocks b }

theorem mFrIM_erase : mFrIM.eraseEnvMarks = mFrI := by
  simp only [Mem.eraseEnvMarks, mFrIM, mFrI]
  congr 1
  funext b
  rcases b with _ | _ | _ | _ | b <;> rfl

/-- **A write of a marked buffer does not make the placement fallback
eligible** (Quake Q5 PR C2, F2; `Mem.eraseEnvMarks`): in `mFrIM` the
read of 0 at the fragment's address fails for want of a placement
through block 1, as in `mFrI` (`mFrI_read_fails`), and completes through
block 3 (`mFrI_read_outcome`), after which the write of that address is
of a marked block, the environment's violation (Codex's shape for the
round-2 finding). Since the marks are erased for the "no execution
completes" clause, the response is not the fallback: the mark makes the
write the environment's violation, not the program's undefined
behaviour. -/
theorem envPlace_marked_write_not_fallback :
    ¬ EnvPlaceStep {} (.wait [] mFrIM, [])
      (some (.callIn 64 [] [.read (Mem.addrBound - 8) 0, .write (Mem.addrBound - 8) 1] 0 0)) := by
  rintro ⟨stk, m, ev, ops, h0, hl, hr, -, hn⟩
  cases h0; cases hl
  simp only [envRespOps, Option.some.injEq] at hr; subst hr
  rw [mFrIM_erase] at hn
  exact hn ⟨_, .read mFrI_readOK (.write (b := 3) (blk := intSh) (base := Mem.addrBound - 8)
    ⟨rfl, rfl, rfl, rfl, rfl, Nat.le_refl _, by simp [intSh, Mem.addrBound]⟩ (by env_writable) .nil)⟩

/-- A private block at 128, exposed: the environment can reach it. -/
def privBlk : Block := { blk0 fxChar 1 1 (.object true) .unit (some 128) false with exposed := true }

/-- An invariant of the user's: block 1 is private. -/
def PrivOne (m : Mem) : Prop := ∃ blk, m.blocks 1 = some blk ∧ blk.shared = false

theorem privMem_minv : MInv (hMem2 privBlk) := hMem2_minv rfl rfl rfl rfl

/-- `h`'s return from `hMem2 privBlk` shares the exposed block 1. -/
theorem expose_priv : Mem.ExposeClosure [.int 7] (hMem2 privBlk)
    ((hMem2 privBlk).update 1 { privBlk with exposed := true, shared := true }) := by
  refine .step ⟨⟨⟨_, rfl, rfl⟩, .inl ⟨_, rfl, rfl⟩⟩, rfl, rfl, .mk (.known rfl rfl rfl) rfl⟩ (.done ?_)
  intro b blk _ hb
  by_cases h1 : b = 1
  · subst h1; simp [Mem.update] at hb; rw [← hb]
  · simp only [Mem.update, h1, ↓reduceIte] at hb
    rcases hMem2_block hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact absurd rfl h1

/-- **A broken invariant is rejected** (`KeepsInv.ret`): `h`, called
from `hMem2 privBlk`, where block 1 is private (`PrivOne`), returns, and
its return shares block 1, so the call does not keep `PrivOne`. (`h`
never yields, so `KeepsInv.ret` is what fails.) -/
theorem h_breaks_priv : ¬ KeepsInv LH EnvSpec.any PrivOne [] (hMem2 privBlk) [] 64 [] [] 0 0 := by
  intro hK
  obtain ⟨blk, hb, hs⟩ := hK.ret [] (some seven) _ _ [] _
    (h_runs_from [] (hMem2_target _) .nil privMem_minv expose_priv (hMem2_update_placed rfl)) rfl rfl
  simp [Mem.update] at hb
  rw [← hb] at hs
  cases hs

/-- **Dropping `KeepsInv` from `CImplementsFrom` is rejected**: with the
invariant that memory is `hMem2 privBlk`, the call of `h` at 64 with no
operations starts there and returns 7, but its return shares block 1,
which the invariant does not allow afterwards (`h_breaks_priv`). -/
theorem h_cimpl_breaks_priv : ¬ CImplementsFrom LH EnvSpec.any (· = hMem2 privBlk) hSym (retSpec seven) := by
  intro hI
  obtain ⟨-, hK⟩ := hI [] (hMem2 privBlk) [] 64 [] [] 0 0 trivial privMem_minv (fun _ h => by cases h; rfl)
    (h_symAddr_of fun _ h => by cases h; exact hMem2_target _) ⟨_, .nil, trivial⟩ trivial (h_admits_any _ _ _ _)
  have hp : PrivOne (hMem2 privBlk) := ⟨privBlk, by simp [hMem2], rfl⟩
  exact h_breaks_priv ⟨fun t ev c stk' m' h hi hy hc => hK.yield t ev c stk' m' h hi hy hc ▸ hp,
    fun t r sn c stk' m' h hi hc => hK.ret t r sn c stk' m' h hi hc ▸ hp⟩

/-- A shared byte at 128, holding 0. -/
def flagBlk : Block := blk0 fxChar 1 1 (.object true) .unit (some 128) true

/-- An invariant of the user's: the shared byte at 128 is 1 (the byte
`flagSpec.pre` asks to be 0 before the operations). -/
def FlagOne (m : Mem) : Prop := m.sharedView.byte 128 1

theorem flagMem_minv : MInv (hMem2 flagBlk) := hMem2_minv rfl rfl rfl rfl

/-- The memory after the environment writes 1 at 128. -/
def flagSet : Mem := (hMem2 flagBlk).update 1 (Mem.setBytes flagBlk 0 [.int 1])

theorem flag_write {A : Nat → Prop} : (hMem2 flagBlk).EnvOps A [.write 128 1] flagSet :=
  .write (b := 1) (blk := flagBlk) (base := 128) ⟨rfl, rfl, rfl, rfl, rfl, by decide, by decide⟩ (by env_writable) .nil

/-- `h` is still the target at 64 after the write. -/
theorem flagSet_target : CallInTarget LH flagSet 64 0 hF hBody :=
  ⟨0, _, "h", rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Writing 1 at 128 makes `FlagOne` hold. -/
theorem flag_write_inv {A : Nat → Prop} {m₁} (h : (hMem2 flagBlk).EnvOps A [.write 128 1] m₁) : FlagOne m₁ := by
  cases h with
  | write hsa _ hrest =>
    cases hrest
    obtain ⟨hb, -, -, -, ha, hle, hlt⟩ := hsa
    rcases hMem2_block hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · cases ha; simp [hBlk, blk0] at hlt
    · cases ha
      exact ⟨1, Mem.setBytes flagBlk 0 [.int 1], 128,
        ⟨by simp [Mem.update], rfl, rfl, rfl, rfl, by decide, by decide⟩, by simp [Mem.setBytes, Mem.intByte]⟩

theorem flagSet_closed : Mem.EnvClosed flagSet := fun b blk _ hb => by
  by_cases h1 : b = 1
  · subst h1; simp [flagSet, Mem.update] at hb; rw [← hb]; rfl
  · simp only [flagSet, Mem.update, h1, ↓reduceIte] at hb
    rcases hMem2_block hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact absurd rfl h1

/-- An invariant of the user's: block 1's byte is 0. -/
def FlagZero (m : Mem) : Prop := ∃ blk, m.blocks 1 = some blk ∧ blk.contents 0 = .int 0

theorem flagMem_closed : Mem.EnvClosed (hMem2 flagBlk) := fun b blk _ hb => by
  rcases hMem2_block hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl

/-- Resolving the shared fragments keeps `FlagZero`: it changes only
blocks' addresses. -/
private theorem flagZero_revealShared {m m' : Mem} (h : m.RevealShared m') (hf : FlagZero m) : FlagZero m' := by
  induction h with
  | done => exact hf
  | step _ hd _ ih =>
    rcases revealDead_cases hd with rfl | ⟨b, blk, a, hb, -, rfl⟩
    · exact ih hf
    · apply ih
      obtain ⟨blk₁, hb₁, hc⟩ := hf
      by_cases e : (1 : BlockId) = b
      · subst e; rw [hb] at hb₁; cases hb₁; exact ⟨{ blk with addr := some a }, by simp [Mem.update], hc⟩
      · exact ⟨blk₁, by simp [Mem.update, e, hb₁], hc⟩
  | @live _ _ _ _ b _ _ a _ _ hv _ ih =>
    cases hv with
    | known => exact ih hf
    | @fresh blk _ hb _ _ _ =>
      apply ih
      obtain ⟨blk₁, hb₁, hc⟩ := hf
      by_cases e : (1 : BlockId) = b
      · subst e; rw [hb] at hb₁; cases hb₁; exact ⟨{ blk with addr := some a }, by simp [Mem.update], hc⟩
      · exact ⟨blk₁, by simp [Mem.update, e, hb₁], hc⟩

/-- **`KeepsInv.ret` is about the invocation's own return**: the call of
`h` from `hMem2 flagBlk` keeps `FlagZero`, though after it returns the
environment may call `h` again with a write of 1 to the byte, whose
return then breaks it (a return the call's `KeepsInv` does not ask
about). -/
theorem h_keeps_flag : KeepsInv LH EnvSpec.any FlagZero [] (hMem2 flagBlk) [] 64 [] [] 0 0 :=
  h_keeps_of trivial (fun _ h => by cases h; exact flagMem_closed)
    (fun _ h => by cases h; exact ⟨flagBlk, by simp [hMem2], rfl⟩) (fun _ _ h hr => flagZero_revealShared hr h) fun _ h => h

/-- A specification for the calls whose operations write 1 at 128 and
whose shared byte at 128 is 0 before them, asking for 8. (In
`hMem2 flagBlk` that byte is block 1's; the specification sees it by
address, `Mem.sharedView`.) -/
def flagSpec : CallSpec where
  pre e := e.ops = [.write 128 1] ∧ e.mem.byte 128 0
  post _ r _ _ := r = some (.mk 32 8)
  ends _ _ := False
  trap _ _ := False

/-- **The invariant is assumed after the call's operations**
(`CImplementsFrom`): every call `flagSpec` is about starts with the
shared byte at 128 being 0, so `FlagOne` fails before its operations in
a well-formed memory (`MInv`: no two live shared objects overlap there);
from `hMem2 flagBlk`, the operations write 1 to it, so `FlagOne` holds after
them, the call is admitted, and `h`, which returns 7, does not meet
`flagSpec` there. -/
theorem h_flag_not_eight : ¬ CImplementsFrom LH EnvSpec.any FlagOne hSym flagSpec := by
  intro hI
  obtain ⟨hT, -⟩ := hI [] (hMem2 flagBlk) [] 64 [] [.write 128 1] 0 0 trivial flagMem_minv (fun _ h => flag_write_inv h)
    (h_symAddr_of fun _ h => Proof.CStep.callInTarget_envOps h flagMem_minv
      (fun b blk hb _ => by rcases hMem2_block hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [hBlk, flagBlk, blk0])
      (hMem2_target _)) ⟨_, flag_write, trivial⟩ ⟨rfl, 1, flagBlk, 128, ⟨rfl, rfl, rfl, rfl, rfl, by decide, by decide⟩, rfl⟩
      (h_admits_any _ _ _ _)
  have := hT.ret [] (some seven) _ _ [] _
    (h_runs_from [] flagSet_target flag_write ((Proof.CStep.envOps_pres (flag_write (A := EnvSpec.any.imageArea))) flagMem_minv).1
      (expose_done flagSet_closed) (hMem2_update_placed rfl))
    rfl rfl
  simp [flagSpec, seven] at this

/-- A specification no call satisfies the precondition of, asking for 8. -/
def noCallSpec : CallSpec where
  pre _ := False
  post _ r _ _ := r = some (.mk 32 8)
  ends _ _ := False
  trap _ _ := False

/-- **The precondition is assumed** (`CImplementsFrom`): `h` returns 7,
not 8, but implements `noCallSpec`, which is about no call. -/
theorem h_pre_false : CImplements LH EnvSpec.any hSym noCallSpec :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ hpre _ => hpre.elim

/-! ### An uncovered definition

`void cbc(enum c x)` (`SemTestsEnumAbi.cbcDecl`, `enum c` packed, one byte wide): a definition with a
parameter of enumerated type that no rule binds is outside the ABI relation's domain
(`DefCovered`), so a call in to it is `callInUncovered`. Here `cbc` is
callable before any operations, and with none the list has an outcome
(`EnvOps.nil`), so the call is the environment's violation.
`EnvViolation` judges the target in the outcome when the list has one,
and in the memory before the operations when the list is a violation
(`EnvBadOps`): a target that the list's read makes callable before a
forbidden operation does not make the call `callInUncovered`. `CallAdmits` checks no
binding for it. -/

open SemTestsEnumAbi in
/-- `cbc`, alone in a unit with `enum c`. -/
def LUc : Linked := { SemTestsEnumAbi.LE with units := [{ SemTestsEnumAbi.unitE with functions := #[cbcDecl] }] }

/-- A private block as large as the address space, unplaced: no
placement of a memory holding it exists (`Mem.Consistent`). -/
def unplacedBlk : Block := blk0 (fxBytes Mem.addrBound) Mem.addrBound 1 (.object true) .unit none false

/-- `cbc`'s block at 64 and the unplaced block 1. -/
def ucMem : Mem :=
  { blocks := fun b => if b = 0 then some (blk0 .untyped 1 1 (.function (some 0) "cbc") .unit (some 64) true)
      else if b = 1 then some unplacedBlk else none,
    next := 2, clock := 1, retMasks := [], handoffViews := [], ambRep := id, vaSlots := fun _ _ => none, vaLive := fun _ _ => false }

open SemTestsEnumAbi in
theorem ucMem_target {u d body} (ht : CallInTarget LUc ucMem 64 u d body) : u = 0 ∧ d = cbcDecl ∧ body = cbcBody := by
  obtain ⟨b, blk, f, hb, -, -, ha, hk, hdef, -⟩ := ht
  by_cases h0 : b = 0
  · subst h0; simp [ucMem] at hb; rw [← hb] at hk; cases hk
    have h' : LUc.funDefIn 0 "cbc" = some (cbcDecl, cbcBody) := rfl
    rw [h'] at hdef; cases hdef; exact ⟨rfl, rfl, rfl⟩
  · by_cases h1 : b = 1
    · subst h1; simp [ucMem] at hb; rw [← hb] at ha; cases ha
    · simp [ucMem, h0, h1] at hb

open SemTestsEnumAbi in
/-- In `ucMem`, the argument 7 decodes as `cbc`'s parameter, but no
binding of it exists, for two independent reasons: `cbc`'s parameter, of
the packed `enum c`, has no chunk, so no rule binds it in any memory
(`SemTestsEnumParams.unbound_packed`); and allocating any parameter's
object in `ucMem` needs a placement, and none exists. -/
theorem uc_decodes_no_bind :
    OfAbiList LUc.target (LUc.comps 0) (LUc.enums 0) ucMem
        (cbcBody.params.toList.map (·.incoming.ty.nonAtomic)) [.mk 8 7] ucMem [.int 7] ∧
      ∀ a vs a' m₃ bs, ¬ BindParams LUc a ucMem cbcBody.params.toList vs a' m₃ bs := by
  refine ⟨.cons (.enum rfl rfl (OfAbi.int (k := .uchar) (n := 1) (v := 7) (by decide) rfl rfl)) .nil, ?_⟩
  intro a vs a' m₃ bs h
  cases h with
  | cons _ _ hpl _ _ =>
    obtain ⟨pl, hc, -⟩ := hpl
    have := hc 1 unplacedBlk (by simp [Mem.alloc, Mem.update, ucMem])
    obtain ⟨-, -, ⟨-, hf, -⟩, -⟩ := this
    simp only [unplacedBlk, blk0, Mem.addrBound] at hf
    omega
  | consFlt _ _ hpl _ _ _ =>
    obtain ⟨pl, hc, -⟩ := hpl
    have := hc 1 unplacedBlk (by simp [Mem.alloc, Mem.update, ucMem])
    obtain ⟨-, -, ⟨-, hf, -⟩, -⟩ := this
    simp only [unplacedBlk, blk0, Mem.addrBound] at hf
    omega
  | consAgg _ _ _ _ hpl _ _ _ =>
    obtain ⟨pl, hc, -⟩ := hpl
    have := hc 1 unplacedBlk (by simp [Mem.alloc, Mem.update, ucMem])
    obtain ⟨-, -, ⟨-, hf, -⟩, -⟩ := this
    simp only [unplacedBlk, blk0, Mem.addrBound] at hf
    omega

open SemTestsEnumAbi in
/-- **`CallAdmits` skips an uncovered definition** (its `DefCovered`
premise): it holds of a call in to `cbc` in `ucMem`, although the
argument decodes and no binding exists (`uc_decodes_no_bind`). -/
theorem admits_uncovered : CallAdmits LUc EnvSpec.any ucMem 64 [.mk 8 7] [] := by
  intro u d body m₁ m₂ vs dest ht hcov hops _
  cases hops
  obtain ⟨rfl, rfl, rfl⟩ := ucMem_target ht
  exact absurd hcov (by decide +kernel)

/-! ### A parameter

`void p(int n) { return; }`: a covered definition with a parameter. A
call in with the argument 7 binds `n` where its object can be placed
(`p_admits`), and is undefined at entry where it cannot
(`Step.callInUB`), which `CallAdmits` rules out (`p_admits_used`). -/

def pN : Param := ⟨{ name := "n", type := intTy, align := 4, loc := default }, intTy, false, none⟩

def pBody : FunctionBody := { params := #[pN], locals := #[], knr := false, body := .ret none }

def pF : FunctionDecl :=
  { fd "p" .external .external (some pBody) with type := .mk (.mk .void {} none) [intTy] false true }

def LP : Linked := { LH with units := [{ unitH with functions := #[pF] }] }

def pSym : Sym := ⟨none, "p"⟩

theorem p_def : LP.funDefIn 0 "p" = some (pF, pBody) := rfl

/-- The only decoding of the argument 7 as `p`'s parameter. -/
theorem p_decode {m m₂ vs} (h : OfAbiList LP.target (LP.comps 0) (LP.enums 0) m
    (pBody.params.toList.map (·.incoming.ty.nonAtomic)) [.mk 32 7] m₂ vs) : m₂ = m ∧ vs = [.int 7] := by
  cases h with
  | cons h hs =>
    cases hs
    generalize hx : AbiVal.mk 32 7 = x at h
    cases h with
    | int _ _ hn =>
      cases hn
      cases hx
      exact ⟨rfl, rfl⟩

/-- **`CallAdmits` holds of a call that binds a parameter**: in `fnMem
"p"`, `n`'s object can be placed at 128, so the call in at 64 with the
argument 7 binds it. -/
theorem p_admits : CallAdmits LP EnvSpec.any (fnMem "p") 64 [.mk 32 7] [] := by
  intro u d body m₁ m₂ vs dest ht _ hops ha
  cases hops
  obtain ⟨rfl, rfl, rfl⟩ := fn_target p_def ht
  rcases ha with ⟨-, hl⟩ | ⟨hm⟩
  all_goals try exact nomatch hm
  obtain ⟨rfl, rfl⟩ := p_decode hl
  have hc : Mem.Consistent ((fnMem "p").alloc 4 4 (LP.declTy 0 pN.var.type) (.object true) .unit false).1 (fun b => if b = 0 then 64 else 128) := by
    refine ⟨fun b blk hb => ?_, fun b b' blk blk' hne hb hb' _ _ => ?_, by simp [Mem.alloc, Mem.update, fnMem, mem1]⟩
    · by_cases h0 : b = 0
      · subst h0; simp [Mem.alloc, Mem.update, fnMem, mem1] at hb; subst hb; simp [blk0, Block.Fits, Mem.addrBound]
      · by_cases h1 : b = 1
        · subst h1; simp [Mem.alloc, Mem.update, fnMem, mem1] at hb; subst hb; simp [Block.Fits, Mem.addrBound]
        · simp [Mem.alloc, Mem.update, fnMem, mem1, h0, h1] at hb
    · by_cases h0 : b = 0
      · subst h0
        have h1 : b' = 1 := by
          by_cases h1 : b' = 1
          · exact h1
          · simp [Mem.alloc, Mem.update, fnMem, mem1, Ne.symm hne, h1] at hb'
        subst h1
        simp [Mem.alloc, Mem.update, fnMem, mem1] at hb hb'; subst hb hb'; simp [blk0]
      · have h1 : b = 1 := by
          by_cases h1 : b = 1
          · exact h1
          · simp [Mem.alloc, Mem.update, fnMem, mem1, h0, h1] at hb
        subst h1
        have h0' : b' = 0 := by
          by_cases h0' : b' = 0
          · exact h0'
          · simp [Mem.alloc, Mem.update, fnMem, mem1, Ne.symm hne, h0'] at hb'
        subst h0'
        simp [Mem.alloc, Mem.update, fnMem, mem1] at hb hb'; subst hb hb'; simp [blk0]
  exact ⟨_, _, _, .cons (v := .int 7) rfl rfl ⟨_, hc⟩
      (.mk (.blk rfl rfl rfl (by decide) (SemTestsVarargs.aligned_of rfl (by decide) (by decide))) rfl rfl) .nil⟩

/-- `p`'s block at 64, and a recorded comparison that puts the next block
(1, not yet allocated) at 65. The memory is well formed (`pUMem_minv`),
but a block allocated as 1 with alignment 4 cannot be placed. -/
def pUMem : Mem :=
  { fnMem "p" with constraints := [⟨.blk 1 0, .addr (BitVec.ofNat 64 65), true⟩] }

theorem pUMem_block {b : BlockId} {blk : Block} (h : pUMem.blocks b = some blk) :
    b = 0 ∧ blk = blk0 .untyped 1 1 (.function (some 0) "p") .unit (some 64) true := fnMem_block h

/-- `pUMem` is well formed: the comparison holds of the placement that
puts block 1 at 65. -/
theorem pUMem_minv : MInv pUMem := by
  refine ⟨fun b hb => ?_, fun b blk hb _ => ?_, ⟨fun b => if b = 0 then 64 else 65, fun b blk hb => ?_,
    fun b b' blk blk' hne hb hb' _ _ => ?_, fun c hc => ?_⟩⟩
  · have : b ≠ 0 := by rintro rfl; simp [pUMem, fnMem, mem1] at hb
    simp [pUMem, fnMem, mem1, this]
  · obtain ⟨rfl, rfl⟩ := pUMem_block hb; rfl
  · obtain ⟨rfl, rfl⟩ := pUMem_block hb; simp [blk0, Block.Fits, Mem.addrBound]
  · obtain ⟨rfl, -⟩ := pUMem_block hb; obtain ⟨rfl, -⟩ := pUMem_block hb'; exact absurd rfl hne
  · simp [pUMem] at hc; subst hc; simp [Mem.locOf]

theorem pUMem_target {fa u d body} (ht : CallInTarget LP pUMem fa u d body) : fa = 64 := by
  obtain ⟨b, blk, f, hb, -, hs, ha, -⟩ := ht
  obtain ⟨rfl, rfl⟩ := pUMem_block hb
  cases ha; rfl

/-- In `pUMem`, `n`'s object (block 1, alignment 4) cannot be placed at
65, so no binding of `p`'s parameter exists. -/
theorem pU_no_bind {vs} : ¬ ∃ a' m₃ bs, BindParams LP (Act.start 0 pF pBody) pUMem pBody.params.toList vs a' m₃ bs := by
  rintro ⟨a', m₃, bs, hb⟩
  have key : ∀ n ty k pl, ¬ Mem.Consistent (pUMem.alloc n pN.var.align ty k .unit false).1 pl := by
    intro n ty k pl ⟨hc, _, hk⟩
    have h1 := (hc 1 _ (by simp [Mem.alloc, Mem.update, pUMem, fnMem, mem1]; rfl)).1
    have h2 := hk ⟨.blk 1 0, .addr (BitVec.ofNat 64 65), true⟩ (by simp [Mem.alloc, Mem.update, pUMem])
    simp [Mem.locOf, pN] at h1 h2
    omega
  cases hb with
  | cons _ _ hpl _ _ => obtain ⟨pl, hc⟩ := hpl; exact key _ _ _ pl hc
  | consFlt _ _ hpl _ _ _ => obtain ⟨pl, hc⟩ := hpl; exact key _ _ _ pl hc
  | consAgg _ _ _ _ hpl _ _ _ => obtain ⟨pl, hc⟩ := hpl; exact key _ _ _ pl hc

theorem pU_decode : OfAbiList LP.target (LP.comps 0) (LP.enums 0) pUMem
    (pBody.params.toList.map (·.incoming.ty.nonAtomic)) [.mk 32 7] pUMem [.int 7] :=
  .cons (OfAbi.int (k := .int) (n := 4) (v := 7) (by decide) rfl rfl) .nil

/-- **The call in at 64 with the argument 7 is undefined at entry** in
`pUMem` (`Step.callInUB`). -/
theorem pU_callInUB (log : List Event) :
    Step LP EnvSpec.any log (.wait [] pUMem) (some (.callIn 64 [.mk 32 7] [] 0 0)) .wrong :=
  .callInUB trivial ⟨0, _, "p", rfl, rfl, rfl, rfl, rfl, p_def, rfl⟩ (by decide +kernel) .nil (.scalar rfl pU_decode) pU_no_bind
    (Mem.not_envMeets_zero _ _)

/-- `void pv(void *n)`. -/
def vpTy : QualType := .mk (.pointer (.mk .void {} none)) {} none
def pvP : Param := ⟨{ name := "n", type := vpTy, align := 8, loc := default }, vpTy, false, none⟩
def pvBody : FunctionBody := { params := #[pvP], locals := #[], knr := false, body := .ret none }
def pvF : FunctionDecl := { fd "pv" .external .external (some pvBody) with type := .mk (.mk .void {} none) [vpTy] false true }
def LPV : Linked := { LH with units := [{ unitH with functions := #[pvF] }] }

/-- `pv`'s block at 64, and a recorded comparison that puts the next
block (1) at 65. -/
def pvMem : Mem := { fnMem "pv" with constraints := [⟨.blk 1 0, .addr (BitVec.ofNat 64 65), true⟩] }

/-- A null argument decodes as the null pointer (no object is at 0),
and the decoding bumps the ambiguity counter (`OfAbi.ptr`): it changes
the memory. -/
theorem pv_decode : OfAbiList LPV.target (LPV.comps 0) (LPV.enums 0) pvMem
    (pvBody.params.toList.map (·.incoming.ty.nonAtomic)) [.mk 64 0] pvMem.bumpAmb [.ptr (.addr 0)] :=
  .cons (OfAbi.ptr (fun _ h => nomatch h) (.none fun b blk _ ⟨hb, _, ho, _⟩ => by
    obtain ⟨rfl, rfl⟩ := fnMem_block hb; exact absurd ho (by decide))) .nil

/-- After the decoding, `n`'s object (block 1, alignment 8) cannot be
placed at 65. -/
theorem pv_no_bind {vs} :
    ¬ ∃ a' m₃ bs, BindParams LPV (Act.start 0 pvF pvBody) pvMem.bumpAmb pvBody.params.toList vs a' m₃ bs := by
  rintro ⟨a', m₃, bs, hb⟩
  have key : ∀ n ty k pl, ¬ Mem.Consistent (pvMem.bumpAmb.alloc n pvP.var.align ty k .unit false).1 pl := by
    intro n ty k pl ⟨hc, _, hk⟩
    have h1 := (hc 1 _ (by simp [Mem.alloc, Mem.update, Mem.bumpAmb, pvMem, fnMem, mem1]; rfl)).1
    have h2 := hk ⟨.blk 1 0, .addr (BitVec.ofNat 64 65), true⟩ (by simp [Mem.alloc, Mem.update, Mem.bumpAmb, pvMem])
    simp [Mem.locOf, pvP] at h1 h2
    omega
  cases hb with
  | cons _ _ hpl _ _ => obtain ⟨pl, hc⟩ := hpl; exact key _ _ _ pl hc
  | consFlt _ _ hpl _ _ _ => obtain ⟨pl, hc⟩ := hpl; exact key _ _ _ pl hc
  | consAgg _ _ _ _ hpl _ _ _ => obtain ⟨pl, hc⟩ := hpl; exact key _ _ _ pl hc

/-- **`CallAdmits` binds after a decoding that changes the memory**: a
null argument to `pv` decodes (`pv_decode`, bumping the ambiguity
counter), and its parameter cannot be placed (`pv_no_bind`), so the call
is not admitted. Asked only of decodings that leave the memory alone, it
would hold. -/
theorem pv_not_admits : ¬ CallAdmits LPV EnvSpec.any pvMem 64 [.mk 64 0] [] := fun h => pv_no_bind
  (h 0 pvF pvBody pvMem _ _ _ ⟨0, _, "pv", rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ (by decide +kernel) .nil (.scalar rfl pv_decode))

/-- **Binding is from the memory after the operations** (`CallAdmits`
decodes in `m₁`): in `pUMem`, the environment's allocation of one byte
at 65 takes block 1 there, so `n`'s object is block 2, which can be
placed at 68 (one witness; its address stays unrevealed), and the call
binds; from `pUMem` itself it would not (`pU_no_bind`). -/
theorem p_admits_alloc : CallAdmits LP EnvSpec.any pUMem 64 [.mk 32 7] [.alloc 65 1] := by
  intro u d body m₁ m₂ vs dest ht _ hops ha
  cases hops with
  | alloc _ _ hb _ _ hrest =>
    cases hrest
    simp [Mem.alloc, Mem.update, pUMem, fnMem, mem1] at hb
    subst hb
    obtain ⟨b, blk, f, hb', -, -, -, hk, hdef', -⟩ := ht
    rcases b with _ | _ | b <;> simp [Mem.alloc, Mem.update, pUMem, fnMem, mem1] at hb' <;> subst hb' <;>
      simp [blk0] at hk
    obtain ⟨rfl, rfl⟩ := hk
    rw [p_def] at hdef'
    cases hdef'
    rcases ha with ⟨-, hl⟩ | ⟨hm⟩
    all_goals try exact nomatch hm
    obtain ⟨rfl, rfl⟩ := p_decode hl
    refine ⟨_, _, _, .cons (v := .int 7) rfl rfl ⟨fun b => if b = 0 then 64 else if b = 1 then 65 else 68,
      fun b blk hb => ?_, fun b b' blk blk' hne hb hb' _ _ => ?_, fun c hc => ?_⟩
      (.mk (.blk rfl rfl rfl (by decide) (SemTestsVarargs.aligned_of rfl (by decide) (by decide))) rfl rfl) .nil⟩
    · rcases b with _ | _ | _ | b <;> simp [Mem.alloc, Mem.update, pUMem, fnMem, mem1] at hb <;> subst hb <;>
        simp [blk0, Block.Fits, Mem.addrBound, pN] <;> decide
    · rcases b with _ | _ | _ | b <;> simp [Mem.alloc, Mem.update, pUMem, fnMem, mem1] at hb <;> subst hb <;>
        rcases b' with _ | _ | _ | b' <;> simp [Mem.alloc, Mem.update, pUMem, fnMem, mem1] at hb' <;> subst hb' <;>
        simp_all [blk0]
    · simp [Mem.alloc, Mem.update, pUMem] at hc; subst hc; simp [Mem.locOf]

/-! ### A target the call's own read makes callable

`rkMem` is `SemTestsCallInVis.m₀` with `p`'s block in place of `f`'s and
a recorded comparison that puts block 2, the next block, at 65. -/

/-- `p`'s block at 64, neither exposed nor shared. -/
def rkBlk : Block := { SemTestsCallInVis.fBlk with kind := .function (some 0) "p" }

def rkMemOf (b₀ : Block) : Mem :=
  { SemTestsCallInVis.mem b₀ with constraints := [⟨.blk 2 0, .addr (BitVec.ofNat 64 65), true⟩] }

def rkMem : Mem := rkMemOf rkBlk

/-- After the read of the buffer's first byte: `p` exposed and shared. -/
def rkMem₂ : Mem := rkMemOf { rkBlk with exposed := true, shared := true }

/-- **Reading the buffer's first byte exposes and shares `p`**, as in
`SemTestsCallInVis.read_shares`. -/
theorem rk_read : Mem.ReadOK rkMem 128 64 rkMem₂ := by
  refine ⟨1, SemTestsCallInVis.bufBlk, 128, rkMem.update 0 { rkBlk with exposed := true },
    ⟨rfl, rfl, rfl, rfl, rfl, Nat.le_refl _, by decide⟩, ?_, .inl rfl, ?_⟩
  · exact .fragLive ⟨rkBlk, rfl, rfl⟩ (.blk rfl (Nat.zero_le _) (.mk (.known rfl rfl rfl) rfl)) .nil
  · refine .step (.mk (b := 0) ⟨⟨_, rfl, rfl⟩, .inl ⟨_, rfl, rfl⟩⟩ rfl rfl (.mk (.known rfl rfl rfl) rfl)) ?_
    have hm : (rkMem.update 0 { rkBlk with exposed := true }).update 0
        { rkBlk with exposed := true, shared := true } = rkMem₂ := by
      simp only [rkMem₂, rkMem, rkMemOf, SemTestsCallInVis.mem, Mem.update, Mem.mk.injEq, and_true]
      funext b; by_cases h0 : b = 0 <;> simp [h0]
    rw [hm]
    refine .done fun b blk _ hb => ?_
    by_cases h0 : b = 0
    · subst h0; simp only [rkMem₂, rkMemOf, SemTestsCallInVis.mem, ↓reduceIte, Option.some.injEq] at hb; subst hb; rfl
    · by_cases h1 : b = 1
      · subst h1; simp only [rkMem₂, rkMemOf, SemTestsCallInVis.mem, h0, ↓reduceIte, Option.some.injEq] at hb
        subst hb; rfl
      · simp [rkMem₂, rkMemOf, SemTestsCallInVis.mem, h0, h1] at hb

/-- After the read, `p` is the target at 64. -/
theorem rk_target : CallInTarget LP rkMem₂ 64 0 pF pBody := ⟨0, _, "p", rfl, rfl, rfl, rfl, rfl, p_def, rfl⟩

theorem rk_decode : OfAbiList LP.target (LP.comps 0) (LP.enums 0) rkMem₂
    (pBody.params.toList.map (·.incoming.ty.nonAtomic)) [.mk 32 7] rkMem₂ [.int 7] :=
  .cons (OfAbi.int (k := .int) (n := 4) (v := 7) (by decide) rfl rfl) .nil

/-- After the read, `n`'s object (block 2, alignment 4) cannot be placed
at 65, so no binding of `p`'s parameter exists. -/
theorem rk_no_bind {vs} :
    ¬ ∃ a' m₃ bs, BindParams LP (Act.start 0 pF pBody) rkMem₂ pBody.params.toList vs a' m₃ bs := by
  rintro ⟨a', m₃, bs, hb⟩
  have key : ∀ n ty k pl, ¬ Mem.Consistent (rkMem₂.alloc n pN.var.align ty k .unit false).1 pl := by
    intro n ty k pl ⟨hc, _, hk⟩
    have h1 := (hc 2 _ (by simp [Mem.alloc, Mem.update, rkMem₂, rkMemOf, SemTestsCallInVis.mem]; rfl)).1
    have h2 := hk ⟨.blk 2 0, .addr (BitVec.ofNat 64 65), true⟩ (by simp [Mem.alloc, Mem.update, rkMem₂, rkMemOf])
    simp [Mem.locOf, pN] at h1 h2
    omega
  cases hb with
  | cons _ _ hpl _ _ => obtain ⟨pl, hc⟩ := hpl; exact key _ _ _ pl hc
  | consFlt _ _ hpl _ _ _ => obtain ⟨pl, hc⟩ := hpl; exact key _ _ _ pl hc
  | consAgg _ _ _ _ hpl _ _ _ => obtain ⟨pl, hc⟩ := hpl; exact key _ _ _ pl hc

/-- **`CallAdmits` judges the target after the operations**: from
`rkMem`, where no call in at 64 can start `p` (its block is not shared),
the call's own read shares it, and then the argument 7 has no binding
(`rk_no_bind`), so the admission condition fails. Judged before the
read, it would hold vacuously. -/
theorem rk_not_admits : ¬ CallAdmits LP EnvSpec.any rkMem 64 [.mk 32 7] [.read 128 64] := fun h => by
  obtain ⟨a', m₃, bs, hb⟩ := h 0 pF pBody rkMem₂ rkMem₂ [.int 7] _ rk_target (by decide +kernel) (.read rk_read .nil) (.scalar rfl rk_decode)
  exact rk_no_bind ⟨a', m₃, bs, hb⟩

/-- A specification whose precondition admits only calls with the
argument 7 and no operations (in any memory), and that no outcome of
them meets. `p_admits_used` restricts the memory to `pUMem` by its
invariant, not by this. -/
def pUSpec : CallSpec where
  pre e := e.ops = [] ∧ e.args = [.mk 32 7]
  post _ _ _ _ := False
  ends _ _ := False
  trap _ _ := False

/-- **The admission condition is a premise of `CImplementsFrom`**: at
`pUMem`, the only memory the invariant allows, which is well formed
(`pUMem_minv`), `n`'s object cannot be placed, so the call in at 64 with
the argument 7 is undefined at entry (`pU_callInUB`), and no outcome
meets `pUSpec`; `CallAdmits` fails there, which makes the statement
hold. -/
theorem p_admits_used : CImplementsFrom LP EnvSpec.any (· = pUMem) pSym pUSpec := by
  intro stk m log fa args ops _ _ _ _ hinv hsym _ hpre hadm
  obtain ⟨rfl, rfl⟩ := hpre
  have hm : m = pUMem := hinv m .nil
  subst hm
  obtain ⟨u, d, body, -, hT⟩ := hsym
  have hfa := pUMem_target (hT _ .nil).1
  subst hfa
  have ht' : CallInTarget LP pUMem 64 0 pF pBody := ⟨0, _, "p", rfl, rfl, rfl, rfl, rfl, p_def, rfl⟩
  exact absurd (hadm 0 pF pBody pUMem pUMem [.int 7] _ ht' (by decide +kernel) .nil (.scalar rfl pU_decode)) pU_no_bind

/-! ### `_Noreturn int h() { return 7; }` -/

/-- `h`, declared `_Noreturn`. -/
def hFN : FunctionDecl := { hF with noreturn := true }

def LN : Linked := { LH with units := [{ unitH with functions := #[hFN] }] }

/-- The steps of the `_Noreturn` `h`'s call to its return, which is
undefined (`Step.retNoreturnUB`). -/
theorem hN_runs :
    Star (openLTS LN EnvSpec.any) (.wait [] hMem, []) [hCall]
        (.ret (.int 7) (.endBlock [] .stop) (Act.start 0 hFN hBody) [] hMem, [hCall]) ∧
      (openLTS LN EnvSpec.any).step (.ret (.int 7) (.endBlock [] .stop) (Act.start 0 hFN hBody) [] hMem, [hCall])
        none (.wrong, [hCall]) := by
  have h1 : (openLTS LN EnvSpec.any).step (.wait [] hMem, []) (some hCall)
      (.stmt hBody.body (.endBlock [] .stop) (Act.start 0 hFN hBody) [] hMem, [hCall]) :=
    ⟨Step.callIn (bs := []) trivial ⟨0, _, "h", rfl, rfl, rfl, by first | rfl | trivial, rfl, rfl, rfl⟩
      (by decide) .nil (.scalar rfl .nil) rfl .nil (Mem.not_envMeets_zero _ _), rfl⟩
  have h2 : (openLTS LN EnvSpec.any).step (.stmt hBody.body (.endBlock [] .stop) (Act.start 0 hFN hBody) [] hMem, [hCall])
      none (.expr (.src (ex (.intConst 7))) .ret (.endBlock [] .stop) (Act.start 0 hFN hBody) [] hMem, [hCall]) :=
    ⟨Step.retSome, by simp⟩
  have h3 : (openLTS LN EnvSpec.any).step
      (.expr (.src (ex (.intConst 7))) .ret (.endBlock [] .stop) (Act.start 0 hFN hBody) [] hMem, [hCall])
      none (.expr (.val (.int 7) []) .ret (.endBlock [] .stop) (Act.start 0 hFN hBody) [] hMem, [hCall]) := by
    refine ⟨Step.exprStep ?_ (by simp [PlugRed, RExpr.isBuiltin]; exact .here) .intConst, by simp⟩
    rintro ⟨n, ty, kids, r', e', hp, -⟩
    cases hp
  have h4 : (openLTS LN EnvSpec.any).step
      (.expr (.val (.int 7) []) .ret (.endBlock [] .stop) (Act.start 0 hFN hBody) [] hMem, [hCall])
      none (.ret (.int 7) (.endBlock [] .stop) (Act.start 0 hFN hBody) [] hMem, [hCall]) :=
    ⟨Step.retV (by simp), by simp⟩
  have h5 : (openLTS LN EnvSpec.any).step (.ret (.int 7) (.endBlock [] .stop) (Act.start 0 hFN hBody) [] hMem, [hCall])
      none (.wrong, [hCall]) :=
    ⟨Step.retNoreturnUB (.inl rfl), by simp⟩
  exact ⟨by simpa using Star.step h1 (Star.step h2 (Star.step h3 (Star.step h4 (.refl _)))), h5⟩

/-- **A call that reaches undefined behaviour is rejected**: the
`_Noreturn` `h` returns, which is undefined, so it implements not even
the specification that `h` does (`CallInTotal.safe`). -/
theorem hN_unsafe : ¬ CImplements LN EnvSpec.any hSym (retSpec seven) := by
  intro hI
  obtain ⟨hT, -⟩ := hI [] hMem [] 64 [] [] 0 0 trivial (fnMem_minv _) (fun _ h => by cases h; exact hMem_closed)
    (fn_symAddr (n := "h") (d := hFN) (body := hBody) rfl rfl rfl) ⟨_, .nil, trivial⟩ trivial
    (fn_admits (n := "h") (d := hFN) (body := hBody) rfl rfl)
  obtain ⟨_, _, _, _, hw, -⟩ := hT.safe [hCall] _ none _ hN_runs.1 hN_runs.2 ⟨[], rfl, by simp [InCall, invDepth]⟩ trivial
  cases hw

/-! ### `int g() { while (1); }` -/

def LGd : Linked := { LH with units := [{ unitH with functions := #[gF] }] }

def gSym : Sym := ⟨none, "g"⟩

/-- The four states of `g`'s loop. -/
def gSt (n : Nat) : State :=
  match n % 4 with
  | 0 => .stmt (.while gCond .null) (.endBlock [] .stop) (Act.start 0 gF gBody) [] (fnMem "g")
  | 1 => .expr (.src gCond) (.whileCond gCond .null) (.endBlock [] .stop) (Act.start 0 gF gBody) [] (fnMem "g")
  | 2 => .expr (.val (.int 1) []) (.whileCond gCond .null) (.endBlock [] .stop) (Act.start 0 gF gBody) [] (fnMem "g")
  | _ => .stmt .null (.loopWhile gCond .null (.endBlock [] .stop)) (Act.start 0 gF gBody) [] (fnMem "g")

/-- `g`'s loop, run for ever without an event. -/
def gLoop : InfExec (openLTS LGd EnvSpec.any) (gSt 0, [.callIn 64 [] [] 0 0]) where
  st n := (gSt n, [.callIn 64 [] [] 0 0])
  lbl _ := none
  start := rfl
  steps n := by
    have h4 : (n + 1) % 4 = (n % 4 + 1) % 4 := by omega
    rcases (by omega : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3) with h | h | h | h <;>
      simp only [gSt, h4, h] <;> refine ⟨?_, by simp⟩
    · exact Step.whileS
    · refine Step.exprStep ?_ (by simp [PlugRed, RExpr.isBuiltin]; exact .here) .intConst
      rintro ⟨n, ty, kids, r', e', hp, -⟩
      cases hp
    · exact Step.whileV (b := true) rfl
    · exact Step.nullWhile

/-- **A diverging call is rejected**: `g` loops for ever, with no
waiting state, so the environment makes progress, and `g` fails `total`
although every outcome predicate of `anySpec` is `True`
(`CallInTotal.total`). -/
theorem g_diverges : ¬ CImplements LGd EnvSpec.any gSym anySpec := by
  intro hI
  obtain ⟨hT, -⟩ := hI [] (fnMem "g") [] 64 [] [] 0 0 trivial (fnMem_minv _) (fun _ h => by cases h; exact fnMem_closed _)
    (fn_symAddr (d := gF) (body := gBody) rfl rfl rfl) ⟨_, .nil, trivial⟩ trivial
    (fn_admits (d := gF) (body := gBody) rfl rfl)
  have hs : (openLTS LGd EnvSpec.any).step (.wait [] (fnMem "g"), []) (some (.callIn 64 [] [] 0 0))
      (.stmt gBody.body (.endBlock [] .stop) (Act.start 0 gF gBody) [] (fnMem "g"), [.callIn 64 [] [] 0 0]) :=
    ⟨Step.callIn (bs := []) trivial ⟨0, _, "g", rfl, rfl, rfl, by first | rfl | trivial, rfl, rfl, rfl⟩
      (by decide) .nil (.scalar rfl .nil) rfl .nil (Mem.not_envMeets_zero _ _), rfl⟩
  have h1 : Star (openLTS LGd EnvSpec.any) (.wait [] (fnMem "g"), []) [.callIn 64 [] [] 0 0] (gSt 0, [.callIn 64 [] [] 0 0]) :=
    Star.single hs
  refine hT.total _ h1 gLoop (fun k => ?_) (fun i D _ => ⟨0, fun k _ ⟨hw, _⟩ => ?_⟩)
  · rw [gLoop.traceUpTo_silent (fun _ => rfl) k]; simp [InCall, invDepth]
  · simp only [gLoop, gSt] at hw
    split at hw <;> exact hw

/-! ### Two functions -/

/-- `h` and `g` in one unit. -/
def LHG : Linked := { LH with units := [{ unitH with functions := #[hF, gF] }] }

/-- `g`'s block at 64, and `h`'s at 80. -/
def hgMem : Mem :=
  { blocks := fun b =>
      if b = 0 then some (blk0 .untyped 1 1 (.function (some 0) "g") .unit (some 64) true)
      else if b = 1 then some (blk0 .untyped 1 1 (.function (some 0) "h") .unit (some 80) true) else none,
    next := 2, clock := 1, retMasks := [], handoffViews := [], ambRep := id, vaSlots := fun _ _ => none, vaLive := fun _ _ => false }

/-- `g`'s block and `h`'s both at 64: an arbitrary memory in which a
call in at 64 may start either. -/
def hgMem64 : Mem :=
  { blocks := fun b =>
      if b = 0 then some (blk0 .untyped 1 1 (.function (some 0) "g") .unit (some 64) true)
      else if b = 1 then some (blk0 .untyped 1 1 (.function (some 0) "h") .unit (some 64) true) else none,
    next := 2, clock := 1, retMasks := [], handoffViews := [], ambRep := id, vaSlots := fun _ _ => none, vaLive := fun _ _ => false }

/-- A call in at 64 in `hgMem64` may start `h`. -/
theorem hg64_h : CallInTarget LHG hgMem64 64 0 hF hBody := ⟨1, _, "h", rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **A call in that may start another function is not a call of `h`**
(`SymAddr`'s uniqueness): a call in at 64 in `hgMem64` may start `h`
(`hg64_h`), but also `g`. -/
theorem hg_not_h_at_64 : ¬ SymAddr LHG EnvSpec.any hgMem64 [] hSym 64 := by
  rintro ⟨u, d, body, hdefs, hT⟩
  obtain ⟨-, huniq⟩ := hT _ .nil
  have hd : LHG.funDefs hSym = [(0, hF, hBody)] := rfl
  rw [hd] at hdefs
  obtain ⟨-, hgd, -⟩ := huniq 0 gF gBody ⟨0, _, "g", rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  simp only [List.cons.injEq, Prod.mk.injEq] at hdefs
  rw [← hdefs.1.2.1] at hgd
  simp [gF, hF, fd] at hgd

/-- With `g`'s block at 64 and `h`'s at 80 (`hgMem`), a call in at 80
calls `h`. -/
theorem hg_h_at_80 : SymAddr LHG EnvSpec.any hgMem [] hSym 80 := by
  refine ⟨0, hF, hBody, rfl, fun _ h => ?_⟩
  cases h
  refine ⟨⟨1, _, "h", rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, fun u d body ht => ?_⟩
  obtain ⟨b, blk, f, hb, -, -, ha, hk, hdef, -⟩ := ht
  by_cases h0 : b = 0
  · subst h0; simp [hgMem, blk0] at hb; rw [← hb] at ha; cases ha
  · by_cases h1 : b = 1
    · subst h1; simp [hgMem] at hb; rw [← hb] at hk; cases hk
      have h' : LHG.funDefIn 0 "h" = some (hF, hBody) := rfl
      rw [h'] at hdef; cases hdef; exact ⟨rfl, rfl, rfl⟩
    · simp [hgMem, h0, h1] at hb

/-- **A symbol with no call-in target at the address has no address
there** (`SymAddr`'s target clause): nothing is at 80 in `hMem`. -/
theorem h_not_at_80 : ¬ SymAddr LH EnvSpec.any hMem [] hSym 80 := by
  rintro ⟨u, d, body, -, hT⟩
  obtain ⟨b, blk, f, hb, -, -, ha, -⟩ := (hT _ .nil).1
  obtain ⟨rfl, rfl⟩ := hMem_block hb
  cases ha

open SemTestsCallInVis in
/-- **`SymAddr` judges the target after the operations**: in
`SemTestsCallInVis.m₀`, the static `f`'s block at 64 is not shared, so
no call in at 64 can start it before the operations
(`no_target_m₀`); the call's own read of a fragment of a pointer to it
shares it, and in every outcome of that read `f` is the only target at
64 (`read_target`), so a call in at 64 with that read calls `f`. -/
theorem after_reads_symAddr : SymAddr SemTestsCallInVis.LF EnvSpec.any m₀ [.read 128 64] ⟨some 0, "f"⟩ 64 := by
  refine ⟨0, fDecl, fBody, rfl, fun m₁ h => ?_⟩
  cases h with
  | read hr hrest =>
    cases hrest
    refine ⟨(read_target hr).1, fun u d body ht => ?_⟩
    obtain ⟨hd, hbody⟩ := (read_target hr).2 u d body ht
    obtain ⟨_, _, _, _, _, _, _, _, hdef, _⟩ := ht
    rcases u with _ | u
    · exact ⟨rfl, hd, hbody⟩
    · simp [Linked.funDefIn, SemTestsCallInVis.LF] at hdef

/-! ### Uniqueness after the operations, unit and declaration identity -/

open SemTestsCallInVis in
/-- `static void f(void) {}` and `int h()` in one unit. -/
def LFH : Linked := { SemTestsCallInVis.LF with units := [{ SemTestsCallInVis.unitF with functions := #[fDecl, hF] }] }

open SemTestsCallInVis in
/-- `SemTestsCallInVis`'s private `f` at 64 and buffer at 128 (a pointer
to `f` in fragments), with `h` shared at 64 too (block 2). -/
def fhMem (f : Block) : Mem :=
  { blocks := fun b => if b = 0 then some f else if b = 1 then some bufBlk
      else if b = 2 then some (blk0 .untyped 1 1 (.function (some 0) "h") .unit (some 64) true) else none,
    next := 3, clock := 1, retMasks := [], handoffViews := [], vaSlots := fun _ _ => none, ambRep := id, vaLive := fun _ _ => false }

open SemTestsCallInVis in
/-- Reading the buffer's first byte shares `f`, as in `read_shares`. -/
theorem fh_read : Mem.ReadOK (fhMem fBlk) 128 64 (fhMem { fBlk with exposed := true, shared := true }) := by
  refine ⟨1, bufBlk, 128, (fhMem fBlk).update 0 { fBlk with exposed := true },
    ⟨rfl, rfl, rfl, rfl, rfl, Nat.le_refl _, by decide⟩, ?_, .inl rfl, ?_⟩
  · refine .fragLive ⟨fBlk, rfl, rfl⟩ (.blk rfl (Nat.zero_le _) (.mk (.known rfl rfl rfl) rfl)) .nil
  · refine .step (.mk (b := 0) ⟨⟨_, rfl, rfl⟩, .inl ⟨_, rfl, rfl⟩⟩ rfl rfl (.mk (.known rfl rfl rfl) rfl)) ?_
    have hm : ((fhMem fBlk).update 0 { fBlk with exposed := true }).update 0
        { fBlk with exposed := true, shared := true } = fhMem { fBlk with exposed := true, shared := true } := by
      simp only [fhMem, Mem.update, Mem.mk.injEq, and_true]
      funext b; by_cases h0 : b = 0 <;> simp [h0]
    rw [hm]
    refine .done fun b blk _ hb => ?_
    by_cases h0 : b = 0
    · subst h0; simp only [fhMem, ↓reduceIte, Option.some.injEq] at hb; subst hb; rfl
    · by_cases h1 : b = 1
      · subst h1; simp only [fhMem, h0, ↓reduceIte, Option.some.injEq] at hb; subst hb; rfl
      · by_cases h2 : b = 2
        · subst h2; simp only [fhMem, h0, h1, ↓reduceIte, Option.some.injEq] at hb; subst hb; rfl
        · simp [fhMem, h0, h1, h2] at hb

open SemTestsCallInVis in
/-- **`SymAddr`'s uniqueness is judged after the operations**: before
the read only `h` is a target at 64 (`f` is private), but the read
shares `f`, at 64 too, so a call in at 64 with that read may start `f`,
and is no call of `h`. -/
theorem fh_not_symAddr : ¬ SymAddr LFH EnvSpec.any (fhMem fBlk) [.read 128 64] hSym 64 := by
  rintro ⟨u, d, body, hdefs, hT⟩
  have hd : LFH.funDefs hSym = [(0, hF, hBody)] := rfl
  rw [hd] at hdefs
  simp only [List.cons.injEq, Prod.mk.injEq, and_true] at hdefs
  obtain ⟨rfl, rfl, rfl⟩ := hdefs
  obtain ⟨-, hfd, -⟩ := (hT _ (.read fh_read .nil)).2 0 fDecl fBody ⟨0, _, "f", rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  simp [fDecl, hF, fd] at hfd

/-- A static `h`, with `h`'s body. -/
def hS : FunctionDecl := { hF with linkage := .internal }

/-- Two units, each with the static `h`: the same declaration and body. -/
def LS2 : Linked := { LH with units := [{ unitH with functions := #[hS] }, { unitH with functions := #[hS] }] }

/-- The declared type of a one-byte block of kind `k`: a `char` object, or
none for a function. -/
def byteTy : BlockKind → DeclTy
  | .object _ => fxChar
  | _ => .untyped

/-- Blocks of kinds `k₀` and `k₁`, both shared at 64 (an arbitrary memory). -/
def at64 (k₀ k₁ : BlockKind) : Mem :=
  { blocks := fun b =>
      if b = 0 then some (blk0 (byteTy k₀) 1 1 k₀ .unit (some 64) true)
      else if b = 1 then some (blk0 (byteTy k₁) 1 1 k₁ .unit (some 64) true) else none,
    next := 2, clock := 1, retMasks := [], handoffViews := [], ambRep := id, vaSlots := fun _ _ => none, vaLive := fun _ _ => false }

/-- **`SymAddr` tells units apart**: unit 0's static `h` has one
definition, but at 64 in `at64` a call in may start unit 1's static `h`
(C17 6.2.2p3: another function), with the same declaration and body. -/
theorem s2_not_symAddr :
    ¬ SymAddr LS2 EnvSpec.any (at64 (.function (some 0) "h") (.function (some 1) "h")) [] ⟨some 0, "h"⟩ 64 := by
  rintro ⟨u, d, body, hdefs, hT⟩
  have hd : LS2.funDefs ⟨some 0, "h"⟩ = [(0, hS, hBody)] := rfl
  rw [hd] at hdefs
  simp only [List.cons.injEq, Prod.mk.injEq, and_true] at hdefs
  obtain ⟨rfl, rfl, rfl⟩ := hdefs
  obtain ⟨hu, -⟩ := (hT _ .nil).2 1 hS hBody ⟨1, _, "h", rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  cases hu

/-- `h2`, a second function with `h`'s body. -/
def hF2 : FunctionDecl := { hF with name := "h2", symbol := "h2" }

/-- `h` and `h2` in one unit. -/
def LH2 : Linked := { LH with units := [{ unitH with functions := #[hF, hF2] }] }

/-- **`SymAddr` tells declarations apart**: at 64 in `at64` a call in may
start `h2`, in `h`'s unit and with `h`'s body. -/
theorem h2_not_symAddr :
    ¬ SymAddr LH2 EnvSpec.any (at64 (.function (some 0) "h") (.function (some 0) "h2")) [] hSym 64 := by
  rintro ⟨u, d, body, hdefs, hT⟩
  have hd : LH2.funDefs hSym = [(0, hF, hBody)] := rfl
  rw [hd] at hdefs
  simp only [List.cons.injEq, Prod.mk.injEq, and_true] at hdefs
  obtain ⟨rfl, rfl, rfl⟩ := hdefs
  obtain ⟨-, hd2, -⟩ := (hT _ .nil).2 0 hF2 hBody ⟨1, _, "h2", rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  simp [hF2, hF, fd] at hd2

/-! ### Two outcomes of one read

`fuMem` is `SemTestsCallInVis.m₀` with `p`'s block unrevealed: a read of
the buffer's first byte, a fragment of a pointer to it, reveals it at
64 or at 320 (the low byte of both is 64), then exposes and shares it. -/

section TwoOutcomes
open SemTestsCallInVis

/-- `p`'s block, live, with no address yet, neither exposed nor shared. -/
def fuBlk : Block := { SemTestsCallInVis.fBlk with addr := none, kind := .function (some 0) "p" }

def fuMem : Mem := SemTestsCallInVis.mem fuBlk

/-- After a read revealed `p`'s block at `a`, exposed and shared it. -/
def fuAt (a : Nat) : Mem := SemTestsCallInVis.mem { fuBlk with addr := some a, exposed := true, shared := true }

/-- The blocks of `SemTestsCallInVis.mem f`. -/
theorem cv_mem_block {f : Block} {b : BlockId} {blk : Block} (h : (SemTestsCallInVis.mem f).blocks b = some blk) :
    (b = 0 ∧ blk = f) ∨ (b = 1 ∧ blk = SemTestsCallInVis.bufBlk) := by
  by_cases h0 : b = 0
  · subst h0; simp [SemTestsCallInVis.mem] at h; exact .inl ⟨rfl, h.symm⟩
  · by_cases h1 : b = 1
    · subst h1; simp [SemTestsCallInVis.mem] at h; exact .inr ⟨rfl, h.symm⟩
    · simp [SemTestsCallInVis.mem, h0, h1] at h

/-- Any address at least 1, below `addrBound` and clear of the buffer is
valid for `p`'s block in `fuMem`. -/
theorem fu_valid {a : Nat} (h0 : 0 < a) (hlt : a + 1 ≤ Mem.addrBound) (hd : a + 1 ≤ 128 ∨ 144 ≤ a) :
    Mem.ValidAddr fuMem 0 fuBlk a := by
  refine ⟨by simp [fuBlk, SemTestsCallInVis.fBlk, Nat.mod_one], h0, by simpa [fuBlk, SemTestsCallInVis.fBlk] using hlt,
    fun b' blk' a' hne hb' ha' _ => ?_, fun b => if b = 0 then a else 128, ⟨⟨fun b blk hb => ?_, fun b b' blk blk' hne hb hb' _ _ => ?_,
      fun c hc => by simp [fuMem, SemTestsCallInVis.mem] at hc⟩, fun _ b blk hb => ?_⟩, by simp⟩
  · have h1 : b' = 1 := Classical.byContradiction fun h1 => by simp [fuMem, SemTestsCallInVis.mem, hne, h1] at hb'
    subst h1; simp [fuMem, SemTestsCallInVis.mem] at hb'; subst hb'
    simp [SemTestsCallInVis.bufBlk] at ha'; subst ha'
    simp [fuBlk, SemTestsCallInVis.fBlk, SemTestsCallInVis.bufBlk]; omega
  · by_cases h0' : b = 0
    · subst h0'; simp [fuMem, SemTestsCallInVis.mem] at hb; subst hb
      simp [fuBlk, SemTestsCallInVis.fBlk, Block.Fits, Mem.addrBound] at hlt ⊢; omega
    · have h1 : b = 1 := Classical.byContradiction fun h1 => by simp [fuMem, SemTestsCallInVis.mem, h0', h1] at hb
      subst h1; simp [fuMem, SemTestsCallInVis.mem] at hb; subst hb
      simp [SemTestsCallInVis.bufBlk, Block.Fits, Mem.addrBound]
  · rcases cv_mem_block hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases cv_mem_block hb' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact absurd rfl hne
    · simp [fuBlk, SemTestsCallInVis.fBlk, SemTestsCallInVis.bufBlk]; omega
    · simp [fuBlk, SemTestsCallInVis.fBlk, SemTestsCallInVis.bufBlk]; omega
    · exact absurd rfl hne
  · rcases cv_mem_block hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simpa [fuBlk, SemTestsCallInVis.fBlk] using hlt
    · simp [SemTestsCallInVis.bufBlk, Mem.addrBound]

/-- **The read reveals `p`'s block at any valid `a` whose low byte is
64**, exposes it and the closure shares it. -/
theorem fu_read {a : Nat} (hv : Mem.ValidAddr fuMem 0 fuBlk a)
    (hlow : Mem.intByte ((fuMem.update 0 { fuBlk with addr := some a }).update 0 { fuBlk with addr := some a, exposed := true })
      (SemTestsCallInVis.bufBlk.contents 0) = some 64) :
    Mem.ReadOK fuMem 128 64 (fuAt a) := by
  refine ⟨1, SemTestsCallInVis.bufBlk, 128,
    (fuMem.update 0 { fuBlk with addr := some a }).update 0 { fuBlk with addr := some a, exposed := true },
    ⟨rfl, rfl, rfl, rfl, rfl, Nat.le_refl _, by decide⟩, ?_, .inl hlow, ?_⟩
  · exact .fragLive ⟨fuBlk, rfl, rfl⟩ (.blk rfl (Nat.zero_le _) (.mk (.fresh rfl rfl rfl hv) rfl)) .nil
  · refine .step (.mk (b := 0) ⟨⟨_, rfl, rfl⟩, .inl ⟨_, rfl, rfl⟩⟩ rfl rfl (.mk (.known rfl rfl rfl) rfl)) ?_
    have hm : ((fuMem.update 0 { fuBlk with addr := some a }).update 0 { fuBlk with addr := some a, exposed := true }).update 0
        { fuBlk with addr := some a, exposed := true, shared := true } = fuAt a := by
      simp only [fuAt, fuMem, SemTestsCallInVis.mem, Mem.update, Mem.mk.injEq, and_true]
      funext b; by_cases h0 : b = 0 <;> simp [h0]
    rw [hm]
    refine .done fun b blk _ hb => ?_
    rcases cv_mem_block hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl

/-- One outcome of the read: `p` at 64. -/
theorem fu_read64 : Mem.ReadOK fuMem 128 64 (fuAt 64) :=
  fu_read (fu_valid (by decide) (by decide) (.inl (by decide))) (by decide)

/-- Another outcome of the same read: `p` at 320, whose low byte is
also 64. -/
theorem fu_read320 : Mem.ReadOK fuMem 128 64 (fuAt 320) :=
  fu_read (fu_valid (by decide) (by decide) (.inr (by decide))) (by decide)

/-- **`SymAddr` asks about every outcome of the operations**: the read of
the buffer's first byte reveals `p`'s block at 64 in one outcome
(`fu_read64`, where `p` is the only target at 64, `fu_target64`) and at
320 in another (`fu_read320`, where nothing is at 64), so 64 is not
`p`'s address for that call. With one favourable outcome sufficing it
would be. -/
theorem fu_not_symAddr : ¬ SymAddr LP EnvSpec.any fuMem [.read 128 64] pSym 64 := by
  rintro ⟨u, d, body, -, hT⟩
  obtain ⟨⟨b, blk, f, hb, -, -, ha, -⟩, -⟩ := hT _ (.read fu_read320 .nil)
  rcases cv_mem_block hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [SemTestsCallInVis.bufBlk] at ha

/-- In the outcome at 64, `p` is the target there. -/
theorem fu_target64 : CallInTarget LP (fuAt 64) 64 0 pF pBody := ⟨0, _, "p", rfl, rfl, rfl, rfl, rfl, p_def, rfl⟩

/-! #### An object revealed at one of two addresses

`oMemOf o cs e`: `p`'s block at 64, shared; a shared buffer at 128
holding a pointer to block 2 at stride 2; block 2, `o`, a byte; the
recorded comparisons `cs` and external definitions `e`. With `o`
unrevealed (`oBlk`), a read of the buffer's first byte (68) reveals it
at 68 or at 324, whose low byte is 68 too. -/

/-- A live byte with no address yet, neither exposed nor shared. -/
def oBlk : Block := blk0 fxChar 1 1 (.object true) .unit none false
def oBuf : Block :=
  { SemTestsCallInVis.bufBlk with contents := fun j => if j % 2 = 0 ∧ j < 16 then .frag (.blk 2 0 .whole) (j / 2) else .int 0 }
def oMemOf (o : Block) (cs : List PlaceCon) (e : String → Option (Nat × List ExtCall)) : Mem :=
  { blocks := fun b => if b = 0 then some (blk0 .untyped 1 1 (.function (some 0) "p") .unit (some 64) true)
      else if b = 1 then some oBuf else if b = 2 then some o else none,
    next := 3, clock := 1, retMasks := [], handoffViews := [], constraints := cs, extCalls := e, ambRep := id, vaSlots := fun _ _ => none, vaLive := fun _ _ => false }
/-- After the read revealed `o` at `a`, exposed and shared it. -/
def oAt (cs : List PlaceCon) (e : String → Option (Nat × List ExtCall)) (a : Nat) : Mem :=
  oMemOf { oBlk with addr := some a, exposed := true, shared := true } cs e
/-- A placement of `oMemOf` with `o` at `a` and block 3 at 68. -/
def oPl (a : Nat) : BlockId → Nat := fun b => if b = 0 then 64 else if b = 1 then 128 else if b = 2 then a else 68

/-- The blocks of `oMemOf`. -/
theorem oMem_block {o : Block} {cs e} {b : BlockId} {blk : Block} (h : (oMemOf o cs e).blocks b = some blk) :
    (b = 0 ∧ blk = blk0 .untyped 1 1 (.function (some 0) "p") .unit (some 64) true) ∨ (b = 1 ∧ blk = oBuf) ∨ (b = 2 ∧ blk = o) := by
  by_cases h0 : b = 0
  · subst h0; simp [oMemOf] at h; exact .inl ⟨rfl, h.symm⟩
  · by_cases h1 : b = 1
    · subst h1; simp [oMemOf] at h; exact .inr (.inl ⟨rfl, h.symm⟩)
    · by_cases h2 : b = 2
      · subst h2; simp [oMemOf] at h; exact .inr (.inr ⟨rfl, h.symm⟩)
      · simp [oMemOf, h0, h1, h2] at h

/-- An address of `o` clear of the other blocks, under recorded
comparisons `oPl` meets, is valid. -/
theorem o_valid {cs e} {a : Nat} (h0 : 65 ≤ a) (hlt : a + 1 ≤ Mem.addrBound) (hd : a + 1 ≤ 128 ∨ 144 ≤ a)
    (hcs : ∀ c ∈ cs, decide (Mem.locOf (oPl a) c.p = Mem.locOf (oPl a) c.q) = c.eq) :
    Mem.ValidAddr (oMemOf oBlk cs e) 2 oBlk a := by
  refine ⟨by simp [oBlk, blk0, Nat.mod_one], by omega, by simpa [oBlk, blk0] using hlt,
    fun b' blk' a' hne hb' ha' _ => ?_, oPl a, ⟨⟨fun b blk hb => ?_, fun b b' blk blk' hne hb hb' _ _ => ?_, hcs⟩,
      fun _ b blk hb => ?_⟩, by simp [oPl]⟩
  · rcases oMem_block hb' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp [blk0] at ha'; subst ha'; simp [oBlk, blk0]; omega
    · simp [oBuf, SemTestsCallInVis.bufBlk] at ha'; subst ha'; simp [oBlk, blk0, oBuf, SemTestsCallInVis.bufBlk]; omega
    · exact absurd rfl hne
  · rcases oMem_block hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp [oPl, blk0, Block.Fits, Mem.addrBound]
    · simp [oPl, oBuf, SemTestsCallInVis.bufBlk, Block.Fits, Mem.addrBound]
    · simp [oPl, oBlk, blk0, Block.Fits, Mem.addrBound] at hlt ⊢; omega
  · rcases oMem_block hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases oMem_block hb' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      first | exact absurd rfl hne | (simp [oPl, oBlk, blk0, oBuf, SemTestsCallInVis.bufBlk] <;> omega)
  · rcases oMem_block hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp [oPl, blk0, Mem.addrBound]
    · simp [oPl, oBuf, SemTestsCallInVis.bufBlk, Mem.addrBound]
    · simpa [oPl, oBlk, blk0] using hlt

/-- **The read reveals `o` at any valid `a` whose low byte is 68**,
exposes it, and the closure shares it. -/
theorem o_read {cs e} {a : Nat} (hv : Mem.ValidAddr (oMemOf oBlk cs e) 2 oBlk a)
    (hlow : Mem.intByte (((oMemOf oBlk cs e).update 2 { oBlk with addr := some a }).update 2
      { oBlk with addr := some a, exposed := true }) (oBuf.contents 0) = some 68) :
    Mem.ReadOK (oMemOf oBlk cs e) 128 68 (oAt cs e a) := by
  refine ⟨1, oBuf, 128, ((oMemOf oBlk cs e).update 2 { oBlk with addr := some a }).update 2
      { oBlk with addr := some a, exposed := true },
    ⟨rfl, rfl, rfl, rfl, rfl, Nat.le_refl _, by decide⟩, ?_, .inl hlow, ?_⟩
  · exact .fragLive ⟨oBlk, rfl, rfl⟩ (.blk rfl (Nat.zero_le _) (.mk (.fresh rfl rfl rfl hv) rfl)) .nil
  · refine .step (.mk (b := 2) ⟨⟨_, rfl, rfl⟩, .inl ⟨_, rfl, rfl⟩⟩ rfl rfl (.mk (.known rfl rfl rfl) rfl)) ?_
    have hm : (((oMemOf oBlk cs e).update 2 { oBlk with addr := some a }).update 2
        { oBlk with addr := some a, exposed := true }).update 2 { oBlk with addr := some a, exposed := true, shared := true }
        = oAt cs e a := by
      simp only [oAt, oMemOf, Mem.update, Mem.mk.injEq, and_true]
      funext b; by_cases h2 : b = 2 <;> simp [h2]
    rw [hm]
    refine .done fun b blk _ hb => ?_
    rcases oMem_block hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl

/-- A recorded comparison putting block 3, the next block, at 68. -/
def cs5 : List PlaceCon := [⟨.blk 3 0, .addr (BitVec.ofNat 64 68), true⟩]

/-- With `cs5`, the read can still reveal `o` at 68 ... -/
theorem o5_read68 : Mem.ReadOK (oMemOf oBlk cs5 (fun _ => none)) 128 68 (oAt cs5 (fun _ => none) 68) :=
  o_read (o_valid (by decide) (by decide) (.inl (by decide)) (by simp [cs5, oPl, Mem.locOf])) (by decide)

/-- ... or at 324. -/
theorem o5_read324 : Mem.ReadOK (oMemOf oBlk cs5 (fun _ => none)) 128 68 (oAt cs5 (fun _ => none) 324) :=
  o_read (o_valid (by decide) (by decide) (.inr (by decide)) (by simp [cs5, oPl, Mem.locOf])) (by decide)

/-- In the outcome at 68, `n`'s object, block 3, must be at 68 (`cs5`),
where `o` is: no binding of `p`'s parameter exists. -/
theorem o5_no_bind {vs} :
    ¬ ∃ a' m₃ bs, BindParams LP (Act.start 0 pF pBody) (oAt cs5 (fun _ => none) 68) pBody.params.toList vs a' m₃ bs := by
  rintro ⟨a', m₃, bs, hb⟩
  have key : ∀ n ty k pl, 0 < n → ¬ Mem.Consistent ((oAt cs5 (fun _ => none) 68).alloc n pN.var.align ty k .unit false).1 pl := by
    intro n ty k pl hn ⟨hc, hdis, hk⟩
    have h2 := (hc 2 _ (by simp [Mem.alloc, Mem.update, oAt, oMemOf]; rfl)).2.2.2 68 rfl
    have h3 := hk ⟨.blk 3 0, .addr (BitVec.ofNat 64 68), true⟩ (by simp [Mem.alloc, Mem.update, oAt, oMemOf, cs5])
    have hd := hdis 2 3 _ _ (by decide) (by simp [Mem.alloc, Mem.update, oAt, oMemOf]; rfl)
      (by simp [Mem.alloc, Mem.update, oAt, oMemOf]; rfl) (by simp [Mem.lifetimesOverlap]) (by simp [Mem.lifetimesOverlap, oBlk, blk0])
    simp [Mem.locOf] at h3
    simp [oBlk, blk0] at hd
    omega
  cases hb with
  | cons hsz _ hpl _ _ =>
    obtain ⟨pl, hc⟩ := hpl
    have hn : _ = some 4 := hsz.symm.trans (by decide)
    exact key _ _ _ pl (by cases hn; decide) hc
  | consFlt hsz _ hpl _ _ _ =>
    obtain ⟨pl, hc⟩ := hpl
    have hn : _ = some 4 := hsz.symm.trans (by decide)
    exact key _ _ _ pl (by cases hn; decide) hc
  | consAgg _ _ _ hn hpl _ _ _ => obtain ⟨pl, hc⟩ := hpl; exact key _ _ _ pl hn hc

/-- **`CallAdmits` asks about every outcome of the operations**: the read
reveals `o` at 68 (`o5_read68`), where `n` has no placement
(`o5_no_bind`), or at 324 (`o5_read324`), where `n` can be placed at 68;
the condition fails for the call. With one outcome with a binding
sufficing it would hold. -/
theorem o5_not_admits : ¬ CallAdmits LP EnvSpec.any (oMemOf oBlk cs5 (fun _ => none)) 64 [.mk 32 7] [.read 128 68] :=
  fun h => o5_no_bind (h 0 pF pBody _ _ [.int 7] _ ⟨0, _, "p", rfl, rfl, rfl, rfl, rfl, p_def, rfl⟩ (by decide +kernel)
    (.read o5_read68 .nil) (.scalar rfl (.cons (OfAbi.int (k := .int) (n := 4) (v := 7) (by decide) rfl rfl) .nil)))

/-- A recorded comparison putting block 2, the next block, at 65. -/
def cs6 : List PlaceCon := [⟨.blk 2 0, .addr (BitVec.ofNat 64 65), true⟩]

/-- `fuMem` with `cs6`: the read reveals `p` at 64 or at 320 as before. -/
def fucMem : Mem := { fuMem with constraints := cs6 }

/-- After the read revealed `p` at `a`, exposed and shared it, with `cs6`. -/
def fucAt (a : Nat) : Mem := { fuAt a with constraints := cs6 }

/-- 64 is valid for `p`'s block in `fucMem`, with block 2 at 65. -/
theorem fuc_valid64 : Mem.ValidAddr fucMem 0 fuBlk 64 := by
  refine ⟨by simp [fuBlk, SemTestsCallInVis.fBlk, Nat.mod_one], by decide,
    by simp [fuBlk, SemTestsCallInVis.fBlk, Mem.addrBound],
    fun b' blk' a' hne hb' ha' _ => ?_, fun b => if b = 0 then 64 else if b = 1 then 128 else 65,
    ⟨⟨fun b blk hb => ?_, fun b b' blk blk' hne hb hb' _ _ => ?_, fun c hc => ?_⟩, fun _ b blk hb => ?_⟩, by simp⟩
  · rcases cv_mem_block hb' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact absurd rfl hne
    · simp [SemTestsCallInVis.bufBlk] at ha'; subst ha'
      simp [fuBlk, SemTestsCallInVis.fBlk, SemTestsCallInVis.bufBlk]
  · rcases cv_mem_block hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp [fuBlk, SemTestsCallInVis.fBlk, Block.Fits, Mem.addrBound]
    · simp [SemTestsCallInVis.bufBlk, Block.Fits, Mem.addrBound]
  · rcases cv_mem_block hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases cv_mem_block hb' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact absurd rfl hne
    · simp [fuBlk, SemTestsCallInVis.fBlk, SemTestsCallInVis.bufBlk]
    · simp [fuBlk, SemTestsCallInVis.fBlk, SemTestsCallInVis.bufBlk]
    · exact absurd rfl hne
  · simp [fucMem, cs6] at hc; subst hc; simp [Mem.locOf]
  · rcases cv_mem_block hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp [fuBlk, SemTestsCallInVis.fBlk, Mem.addrBound]
    · simp [SemTestsCallInVis.bufBlk, Mem.addrBound]

/-- The read can reveal `p` at 64 in `fucMem`. -/
theorem fuc_read64 : Mem.ReadOK fucMem 128 64 (fucAt 64) := by
  refine ⟨1, SemTestsCallInVis.bufBlk, 128,
    (fucMem.update 0 { fuBlk with addr := some 64 }).update 0 { fuBlk with addr := some 64, exposed := true },
    ⟨rfl, rfl, rfl, rfl, rfl, Nat.le_refl _, by decide⟩, ?_, .inl (by decide), ?_⟩
  · exact .fragLive ⟨fuBlk, rfl, rfl⟩ (.blk rfl (Nat.zero_le _) (.mk (.fresh rfl rfl rfl fuc_valid64) rfl)) .nil
  · refine .step (.mk (b := 0) ⟨⟨_, rfl, rfl⟩, .inl ⟨_, rfl, rfl⟩⟩ rfl rfl (.mk (.known rfl rfl rfl) rfl)) ?_
    have hm : ((fucMem.update 0 { fuBlk with addr := some 64 }).update 0 { fuBlk with addr := some 64, exposed := true }).update 0
        { fuBlk with addr := some 64, exposed := true, shared := true } = fucAt 64 := by
      simp only [fucAt, fuAt, fucMem, fuMem, SemTestsCallInVis.mem, Mem.update, Mem.mk.injEq, and_true]
      funext b; by_cases h0 : b = 0 <;> simp [h0]
    rw [hm]
    refine .done fun b blk _ hb => ?_
    rcases cv_mem_block hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl

/-- In the outcome at 64, `n`'s object, block 2, must be at 65 (`cs6`),
which its alignment 4 rules out: no binding of `p`'s parameter. -/
theorem fuc_no_bind {vs} :
    ¬ ∃ a' m₃ bs, BindParams LP (Act.start 0 pF pBody) (fucAt 64) pBody.params.toList vs a' m₃ bs := by
  rintro ⟨a', m₃, bs, hb⟩
  have key : ∀ n ty k pl, ¬ Mem.Consistent ((fucAt 64).alloc n pN.var.align ty k .unit false).1 pl := by
    intro n ty k pl ⟨hc, _, hk⟩
    have h1 := (hc 2 _ (by simp [Mem.alloc, Mem.update, fucAt, fuAt, SemTestsCallInVis.mem]; rfl)).1
    have h2 := hk ⟨.blk 2 0, .addr (BitVec.ofNat 64 65), true⟩ (by simp [Mem.alloc, Mem.update, fucAt, cs6])
    simp [Mem.locOf, pN] at h1 h2
    omega
  cases hb with
  | cons _ _ hpl _ _ => obtain ⟨pl, hc⟩ := hpl; exact key _ _ _ pl hc
  | consFlt _ _ hpl _ _ _ => obtain ⟨pl, hc⟩ := hpl; exact key _ _ _ pl hc
  | consAgg _ _ _ _ hpl _ _ _ => obtain ⟨pl, hc⟩ := hpl; exact key _ _ _ pl hc

/-- **`CallAdmits` constrains a target callable in only some outcomes**:
the read reveals `p` at 64 (`fuc_read64`), where it cannot bind
(`fuc_no_bind`), or at 320, where nothing is at 64; the condition fails
for the call. Asked only of targets callable in every outcome it would
hold. -/
theorem fuc_not_admits : ¬ CallAdmits LP EnvSpec.any fucMem 64 [.mk 32 7] [.read 128 64] :=
  fun h => fuc_no_bind (h 0 pF pBody _ _ [.int 7] _ ⟨0, _, "p", rfl, rfl, rfl, rfl, rfl, p_def, rfl⟩ (by decide +kernel)
    (.read fuc_read64 .nil) (.scalar rfl (.cons (OfAbi.int (k := .int) (n := 4) (v := 7) (by decide) rfl rfl) .nil)))

/-- An invariant of the user's: block 2, whenever it exists, is at 68
(it holds of a memory with no block 2). -/
def AtSixtyEight (m : Mem) : Prop := ∀ blk, m.blocks 2 = some blk → blk.addr = some 68

/-- **The invariant must hold in every outcome of the operations**
(`CImplementsFrom`), not in one. This is an application check, paired
with the two outcomes of the same operations: from `oMemOf oBlk [] _`,
the read of the buffer may reveal `o` at 68 (`o_read68`), where
`AtSixtyEight` holds, or at 324 (`o_read324`), where it fails
(`o_inv_not_every`). `CImplementsFrom` for `AtSixtyEight` applies to
this attempt only through the every-outcome premise, which the attempt
fails; were one outcome enough, this would not elaborate (the premise
would be an existential, with the outcome at 68 as witness). The
specification's precondition cannot separate the two outcomes instead
(its `post` can, by the view after the return): both belong to
the same attempt and receive the same entry, whose view
(`Mem.sharedView`, before the operations) does not show `o`. -/
theorem o_inv_used {spec : CallSpec} {log : List Event}
    (hI : CImplementsFrom LP EnvSpec.any AtSixtyEight pSym spec) (hmi : MInv (oMemOf oBlk [] fun _ => none))
    (hs : SymAddr LP EnvSpec.any (oMemOf oBlk [] fun _ => none) [.read 128 68] pSym 64)
    (hc : ∃ m₁, (oMemOf oBlk [] fun _ => none).EnvOps (EnvSpec.any.area log) [.read 128 68] m₁ ∧
      ContractOK LP EnvSpec.any log m₁ [] (.callIn 64 [.mk 32 7] [.read 128 68] 0 0))
    (hpre : spec.pre ⟨Event.eraseLog ((oMemOf oBlk [] fun _ => none).histView log), [.mk 32 7], [.read 128 68],
      (oMemOf oBlk [] fun _ => none).sharedView, (oMemOf oBlk [] fun _ => none).lastView⟩)
    (hadm : CallAdmits LP EnvSpec.any (oMemOf oBlk [] fun _ => none) 64 [.mk 32 7] [.read 128 68])
    (hinv : ∀ m₁, (oMemOf oBlk [] fun _ => none).EnvOps (EnvSpec.any.area log) [.read 128 68] m₁ → AtSixtyEight m₁) :
    CallInTotal LP EnvSpec.any spec [] (oMemOf oBlk [] fun _ => none) log 64 [.mk 32 7] [.read 128 68] 0 0 ∧
      KeepsInv LP EnvSpec.any AtSixtyEight [] (oMemOf oBlk [] fun _ => none) log 64 [.mk 32 7] [.read 128 68] 0 0 :=
  hI [] _ log 64 _ _ 0 0 trivial hmi hinv hs hc hpre hadm

/-- ... and the entry of `o_inv_used` fails the every-outcome premise:
the outcome at 324 breaks `AtSixtyEight`. -/
theorem o_inv_not_every :
    ¬ ∀ m₁, (oMemOf oBlk [] fun _ => none).EnvOps EnvSpec.any.imageArea [.read 128 68] m₁ → AtSixtyEight m₁ := by
  intro hinv
  have h := hinv _ (.read (o_read (o_valid (by decide) (by decide) (.inr (by decide)) (by simp))
      (by simp [Mem.intByte, Mem.norm, Mem.fragAddr, Mem.update, oBuf, oMemOf, oBlk, blk0]; decide)) .nil)
    { oBlk with addr := some 324, exposed := true, shared := true } rfl
  simp at h

/-- A top-level caller that calls in only when `o` is a shared object at
68: it permits the outcome of `.read 128 68` that reveals `o` at 68,
not the one at 324. -/
def e68 : EnvSpec := { topLevel := fun _ _ V _ => V.blocks ⟨68, 1, .object true .unit⟩ }

theorem o_read68 : Mem.ReadOK (oMemOf oBlk [] fun _ => none) 128 68 (oAt [] (fun _ => none) 68) :=
  o_read (o_valid (by decide) (by decide) (.inl (by decide)) (by simp))
    (by simp [Mem.intByte, Mem.norm, Mem.fragAddr, Mem.update, oBuf, oMemOf, oBlk, blk0]; decide)

theorem o_read324 : Mem.ReadOK (oMemOf oBlk [] fun _ => none) 128 68 (oAt [] (fun _ => none) 324) :=
  o_read (o_valid (by decide) (by decide) (.inr (by decide)) (by simp))
    (by simp [Mem.intByte, Mem.norm, Mem.fragAddr, Mem.update, oBuf, oMemOf, oBlk, blk0]; decide)

/-- **`CImplementsFrom`'s permission premise is per outcome** (#237):
`e68` permits the call in after the outcome at 68 (on the shared view of
that outcome's memory), so the premise holds and the call has its
guarantee, though `e68` refuses the outcome at 324, so an all-outcomes
premise would fail and leave the call with none. -/
theorem o_permit_one_outcome (log : List Event) :
    (∃ m₁, (oMemOf oBlk [] fun _ => none).EnvOps (e68.area log) [.read 128 68] m₁ ∧
      ContractOK LP e68 log m₁ [] (.callIn 64 [.mk 32 7] [.read 128 68] 0 0)) ∧
    ¬ ∀ m₁, (oMemOf oBlk [] fun _ => none).EnvOps (e68.area log) [.read 128 68] m₁ →
      ContractOK LP e68 log m₁ [] (.callIn 64 [.mk 32 7] [.read 128 68] 0 0) := by
  refine ⟨⟨_, .read o_read68 .nil, 2, rfl⟩, fun h => ?_⟩
  obtain ⟨b, hb⟩ := h _ (.read o_read324 .nil)
  obtain _ | _ | _ | b := b <;>
    simp [Mem.shBlock?, oAt, oMemOf, oBlk, blk0, oBuf, SemTestsCallInVis.bufBlk, Block.shKind] at hb

/-- **... and `CImplementsFrom` gives that call its guarantee** (round 2
of the review): for any invariant, symbol and specification, a
`CImplementsFrom` for `e68` applies to the call in after `.read 128 68`,
with the outcome at 68 as the permission's witness, though `e68` refuses
the one at 324. Requiring permission at every outcome would fail to
elaborate here. -/
theorem o_permit_applies {Inv : Mem → Prop} {sym : Sym} {spec : CallSpec} {log : List Event}
    (hI : CImplementsFrom LP e68 Inv sym spec) (hmi : MInv (oMemOf oBlk [] fun _ => none))
    (hinv : ∀ m₁, (oMemOf oBlk [] fun _ => none).EnvOps (e68.area log) [.read 128 68] m₁ → Inv m₁)
    (hs : SymAddr LP e68 (oMemOf oBlk [] fun _ => none) [.read 128 68] sym 64)
    (hpre : spec.pre ⟨Event.eraseLog ((oMemOf oBlk [] fun _ => none).histView log), [.mk 32 7], [.read 128 68],
      (oMemOf oBlk [] fun _ => none).sharedView, (oMemOf oBlk [] fun _ => none).lastView⟩)
    (hadm : CallAdmits LP e68 (oMemOf oBlk [] fun _ => none) 64 [.mk 32 7] [.read 128 68]) :
    CallInTotal LP e68 spec [] (oMemOf oBlk [] fun _ => none) log 64 [.mk 32 7] [.read 128 68] 0 0 ∧
      KeepsInv LP e68 Inv [] (oMemOf oBlk [] fun _ => none) log 64 [.mk 32 7] [.read 128 68] 0 0 :=
  hI [] _ log 64 _ _ 0 0 trivial hmi hinv hs (o_permit_one_outcome log).1 hpre hadm

end TwoOutcomes

/-! ### Two targets, and two parameters -/

/-- The old-style `void k(c) char c; { }`: its parameter is passed as
`int` (C17 6.5.2.2p6) and converted to `char` (6.9.1p10). -/
def kP : Param := ⟨{ name := "c", type := .mk (.int .char) {} none, align := 1, loc := default }, intTy, false, none⟩

def kBody : FunctionBody := { params := #[kP], locals := #[], knr := true, body := .ret none }

def kF : FunctionDecl := { fd "k" .external .external (some kBody) with type := .mk (.mk .void {} none) [] false false }

/-- `p` and `k` in one unit. -/
def LPK : Linked := { LH with units := [{ unitH with functions := #[pF, kF] }] }

/-- `k`'s block (one byte) and `p`'s (zero bytes, so that the two can be
placed together) both shared at 64, and a recorded comparison putting
block 2, the next block, at 65 (an arbitrary memory). -/
def pkMem : Mem :=
  { blocks := fun b => if b = 0 then some (blk0 .untyped 1 1 (.function (some 0) "k") .unit (some 64) true)
      else if b = 1 then some (blk0 .untyped 0 1 (.function (some 0) "p") .unit (some 64) true) else none,
    next := 2, clock := 1, retMasks := [], handoffViews := [], constraints := [⟨.blk 2 0, .addr (BitVec.ofNat 64 65), true⟩], ambRep := id,
    vaSlots := fun _ _ => none, vaLive := fun _ _ => false }

theorem pk_block {b : BlockId} {blk : Block} (h : pkMem.blocks b = some blk) :
    (b = 0 ∧ blk = blk0 .untyped 1 1 (.function (some 0) "k") .unit (some 64) true) ∨
      (b = 1 ∧ blk = blk0 .untyped 0 1 (.function (some 0) "p") .unit (some 64) true) := by
  by_cases h0 : b = 0
  · subst h0; simp [pkMem] at h; exact .inl ⟨rfl, h.symm⟩
  · by_cases h1 : b = 1
    · subst h1; simp [pkMem] at h; exact .inr ⟨rfl, h.symm⟩
    · simp [pkMem, h0, h1] at h

/-- In `pkMem`, `n`'s object (block 2, alignment 4) cannot be placed at
65, so no binding of `p`'s parameter exists. -/
theorem pk_p_no_bind {vs} : ¬ ∃ a' m₃ bs, BindParams LPK (Act.start 0 pF pBody) pkMem pBody.params.toList vs a' m₃ bs := by
  rintro ⟨a', m₃, bs, hb⟩
  have key : ∀ n ty k pl, ¬ Mem.Consistent (pkMem.alloc n pN.var.align ty k .unit false).1 pl := by
    intro n ty k pl ⟨hc, _, hk⟩
    have h1 := (hc 2 _ (by simp [Mem.alloc, Mem.update, pkMem]; rfl)).1
    have h2 := hk ⟨.blk 2 0, .addr (BitVec.ofNat 64 65), true⟩ (by simp [Mem.alloc, Mem.update, pkMem])
    simp [Mem.locOf, pN] at h1 h2
    omega
  cases hb with
  | cons _ _ hpl _ _ => obtain ⟨pl, hc⟩ := hpl; exact key _ _ _ pl hc
  | consFlt _ _ hpl _ _ _ => obtain ⟨pl, hc⟩ := hpl; exact key _ _ _ pl hc
  | consAgg _ _ _ _ hpl _ _ _ => obtain ⟨pl, hc⟩ := hpl; exact key _ _ _ pl hc

/-- `k`'s `c`, one byte with alignment 1, can be placed at 65: the
argument 7 binds it. -/
theorem pk_k_binds : ∃ a' m₃ bs, BindParams LPK (Act.start 0 kF kBody) pkMem kBody.params.toList [.int 7] a' m₃ bs := by
  have hc : Mem.Consistent (pkMem.alloc 1 1 (LPK.declTy 0 kP.var.type) (.object true) .unit false).1
      (fun b => if b = 2 then 65 else 64) := by
    refine ⟨fun b blk hb => ?_, fun b b' blk blk' hne hb hb' _ _ => ?_, fun c hc => ?_⟩
    · rcases b with _ | _ | _ | b <;> simp [Mem.alloc, Mem.update, pkMem] at hb <;> subst hb <;>
        simp [blk0, Block.Fits, Mem.addrBound]
    · rcases b with _ | _ | _ | b <;> simp [Mem.alloc, Mem.update, pkMem] at hb <;> subst hb <;>
        rcases b' with _ | _ | _ | b' <;> simp [Mem.alloc, Mem.update, pkMem] at hb' <;> subst hb' <;>
        simp_all [blk0]
    · simp [Mem.alloc, Mem.update, pkMem] at hc; subst hc; simp [Mem.locOf]
  exact ⟨_, _, _, .cons (v := .int 7) rfl rfl ⟨_, hc⟩
      (.mk (.blk rfl rfl rfl (by decide) (SemTestsVarargs.aligned_of rfl (by decide) (by decide))) rfl rfl) .nil⟩

/-- **`CallAdmits` constrains every target**: at 64 in `pkMem` a call in
with the argument 7 has two candidates: `k`, whose parameter binds
(`pk_k_binds`), so it can start, and `p`, whose parameter does not
(`pk_p_no_bind`), so it fails at entry (`Step.callInUB`); the condition
fails.
With one target that binds sufficing it would hold. -/
theorem pk_not_admits : ¬ CallAdmits LPK EnvSpec.any pkMem 64 [.mk 32 7] [] := fun h => pk_p_no_bind
  (h 0 pF pBody pkMem pkMem [.int 7] _ ⟨1, _, "p", rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ (by decide +kernel) .nil
    (.scalar rfl (.cons (OfAbi.int (k := .int) (n := 4) (v := 7) (by decide) rfl rfl) .nil)))

/-- `void q2(int a, int b)`. -/
def qA : Param := ⟨{ name := "a", type := intTy, align := 4, loc := default }, intTy, false, none⟩
def qB : Param := ⟨{ name := "b", type := intTy, align := 4, loc := default }, intTy, false, none⟩

def q2Body : FunctionBody := { params := #[qA, qB], locals := #[], knr := false, body := .ret none }

def q2F : FunctionDecl :=
  { fd "q2" .external .external (some q2Body) with type := .mk (.mk .void {} none) [intTy, intTy] false true }

def LQ2 : Linked := { LH with units := [{ unitH with functions := #[q2F] }] }

/-- `q2`'s block at 64, and a recorded comparison putting block 2 at 65:
`a`'s object, block 1, can be placed, but `b`'s, block 2, cannot. -/
def q2Mem : Mem := { fnMem "q2" with constraints := [⟨.blk 2 0, .addr (BitVec.ofNat 64 65), true⟩] }

/-- No binding of both of `q2`'s parameters exists in `q2Mem`. -/
theorem q2_no_bind {vs} :
    ¬ ∃ a' m₃ bs, BindParams LQ2 (Act.start 0 q2F q2Body) q2Mem q2Body.params.toList vs a' m₃ bs := by
  rintro ⟨a', m₃, bs, hb⟩
  have key : ∀ m' : Mem, m'.next = 2 → m'.constraints = q2Mem.constraints →
      ∀ n ty k pl, ¬ Mem.Consistent (m'.alloc n qB.var.align ty k .unit false).1 pl := by
    intro m' hn hcs n ty k pl ⟨hc, _, hk⟩
    have h1 := (hc 2 _ (by simp [Mem.alloc, Mem.update, hn]; rfl)).1
    have h2 := hk ⟨.blk 2 0, .addr (BitVec.ofNat 64 65), true⟩ (by simp [Mem.alloc, Mem.update, hcs, q2Mem])
    simp [Mem.locOf, qB, hn] at h1 h2
    omega
  have rest : ∀ a m₂ vs a' m₃ bs, m₂.next = 2 → m₂.constraints = q2Mem.constraints →
      ¬ BindParams LQ2 a m₂ [qB] vs a' m₃ bs := by
    intro a m₂ vs a' m₃ bs hn hcs hb
    cases hb with
    | cons _ _ hpl _ _ => obtain ⟨pl, hc⟩ := hpl; exact key _ hn hcs _ _ _ pl hc
    | consFlt _ _ hpl _ _ _ => obtain ⟨pl, hc⟩ := hpl; exact key _ hn hcs _ _ _ pl hc
    | consAgg _ _ _ _ hpl _ _ _ => obtain ⟨pl, hc⟩ := hpl; exact key _ hn hcs _ _ _ pl hc
  have hl : q2Body.params.toList = [qA, qB] := rfl
  rw [hl] at hb
  cases hb with
  | cons _ _ _ hi hr => cases hi; refine rest _ _ _ _ _ _ ?_ ?_ hr <;> rfl
  | consFlt _ _ _ _ _ _ _ _ _ hi hr => cases hi; refine rest _ _ _ _ _ _ ?_ ?_ hr <;> rfl
  | consAgg _ _ _ _ _ _ hi hr => cases hi; refine rest _ _ _ _ _ _ ?_ ?_ hr <;> rfl

/-- **`CallAdmits` binds the whole parameter list**: `q2`'s first
parameter can be placed, its second cannot (`q2_no_bind`), so a call in
at 64 with the arguments 7 and 8 is not admitted. With the first
parameter alone it would be. -/
theorem q2_not_admits : ¬ CallAdmits LQ2 EnvSpec.any q2Mem 64 [.mk 32 7, .mk 32 8] [] := fun h => q2_no_bind
  (h 0 q2F q2Body q2Mem q2Mem [.int 7, .int 8] _ ⟨0, _, "q2", rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ (by decide +kernel) .nil
    (.scalar rfl (.cons (OfAbi.int (k := .int) (n := 4) (v := 7) (by decide) rfl rfl)
      (.cons (OfAbi.int (k := .int) (n := 4) (v := 8) (by decide) rfl rfl) .nil))))

/-- Two units that both define an external `h`: no `Linked.WF`, which
`CImplementsFrom` does not assume. -/
def LHH : Linked := { LH with units := [unitH, unitH] }

/-- **A symbol with two definitions has no address** (`SymAddr`'s
one-definition clause), even where only one of them is a call-in target
(only unit 0's block is at 64 in `hMem`). -/
theorem hh_not_symAddr : ¬ SymAddr LHH EnvSpec.any hMem [] hSym 64 := by
  rintro ⟨u, d, body, hdefs, -⟩
  have hd : LHH.funDefs hSym = [(0, hF, hBody), (1, hF, hBody)] := rfl
  rw [hd] at hdefs
  simp at hdefs

/-- **The one-definition clause holds whatever the operations**: with
operations that have no outcome (`.threadStart` is never permitted,
`Mem.EnvOps`), `SymAddr`'s target clauses hold vacuously, but `h`'s two
definitions in `LHH` still rule it out. -/
theorem hh_not_symAddr_noOutcome : ¬ SymAddr LHH EnvSpec.any hMem [.threadStart] hSym 64 := by
  rintro ⟨u, d, body, hdefs, -⟩
  have hd : LHH.funDefs hSym = [(0, hF, hBody), (1, hF, hBody)] := rfl
  rw [hd] at hdefs
  simp at hdefs

/-- **The symbol's address is a premise** (`CImplementsFrom`): `LGd`
defines no `h`, so no call is a call of `h`, and the units implement
`retSpec seven` for `h` vacuously; the call in at 64 to `g`, which
diverges, is not one of them. -/
theorem no_h_vacuous : CImplements LGd EnvSpec.any hSym (retSpec seven) := by
  intro _ _ _ _ _ _ _ _ _ _ _ hsym
  obtain ⟨u, d, body, hdefs, -⟩ := hsym
  have hd : LGd.funDefs hSym = [] := rfl
  rw [hd] at hdefs
  cases hdefs

/-! ### A stuck call

`int q() { _Pragma("STDC FENV_ACCESS ON") }`: a body reaching a pragma of
the floating-point environment is stuck, outside the semantics' domain
(`Step.pragmaS` does not apply). -/

def qPragma : Pragma := ⟨"STDC FENV_ACCESS ON", default⟩

def qBody : FunctionBody := { params := #[], locals := #[], knr := false, body := .pragma qPragma }

def qF : FunctionDecl := { fd "q" .external .external (some qBody) with type := .mk intTy [] false false }

def LQ : Linked := { LH with units := [{ unitH with functions := #[qF] }] }

theorem q_no_step {E log k a stk m l s'} : ¬ Step LQ E log (.stmt (.pragma qPragma) k a stk m) l s' := by
  intro h
  cases h with
  | pragmaS hp => exact absurd hp (by decide +kernel)

/-- **A stuck call is rejected** (`CallInTotal.noStuck`): `q`'s body
stops at the pragma, with no step, no undefined behaviour and no end. -/
theorem q_stuck_rejected : ¬ CallInTotal LQ EnvSpec.any anySpec [] (fnMem "q") [] 64 [] [] 0 0 := by
  intro hT
  have h1 : (openLTS LQ EnvSpec.any).step (.wait [] (fnMem "q"), []) (some hCall)
      (.stmt qBody.body (.endBlock [] .stop) (Act.start 0 qF qBody) [] (fnMem "q"), [hCall]) :=
    ⟨Step.callIn (bs := []) trivial ⟨0, _, "q", rfl, rfl, rfl, by first | rfl | trivial, rfl, rfl, rfl⟩
      (by decide) .nil (.scalar rfl .nil) rfl .nil (Mem.not_envMeets_zero _ _), rfl⟩
  refine hT.noStuck [] _ (Star.step h1 (.refl _)) (by simp [InCall, invDepth])
    ⟨by simp [openLTS], by simp [openLTS], id, by simp [openLTS], by simp [openLTS], fun l s' hs => ?_⟩
  exact q_no_step hs.1

/-! ### A trap, and a process end, during the call -/

/-- `int t() { __builtin_trap(); }`, whose expression statement traps,
and `int x() { asm (""); }`: an empty basic `asm`, which shares no memory
(`asmMemory` is false), during whose block the environment ends the
process; `EnvSpec.any` admits that `exit` response. -/
def tTrap : Ast.Expr := .mk (.builtin .trap ⟨[]⟩ "" false) (.mk .void {} none) .rvalue default

def tBody : FunctionBody := { params := #[], locals := #[], knr := false, body := .expr tTrap }

def tF : FunctionDecl := { fd "t" .external .external (some tBody) with type := .mk intTy [] false false }

def LT : Linked := { LH with units := [{ unitH with functions := #[tF] }] }

def xInfo : AsmInfo := { template := "", basic := true, volatile := true, outputs := #[], inputs := #[], clobbers := #[] }

def xBody : FunctionBody := { params := #[], locals := #[], knr := false, body := .asm xInfo #[] #[] }

def xF : FunctionDecl := { fd "x" .external .external (some xBody) with type := .mk intTy [] false false }

def LX : Linked := { LH with units := [{ unitH with functions := #[xF] }] }

/-- `t`'s run to its trap, the trap step apart (`CallInTotal.trap` takes
the last step separately). -/
theorem t_runs :
    Star (openLTS LT EnvSpec.any) (.wait [] (fnMem "t"), []) [hCall]
      (.expr (.op (.builtin .trap ⟨[]⟩ "" false) tTrap.ty []) .discard (.endBlock [] .stop) (Act.start 0 tF tBody) []
        (fnMem "t"), [hCall]) ∧
      (openLTS LT EnvSpec.any).step
        (.expr (.op (.builtin .trap ⟨[]⟩ "" false) tTrap.ty []) .discard (.endBlock [] .stop) (Act.start 0 tF tBody) []
          (fnMem "t"), [hCall]) none (.trapped, [hCall]) := by
  have h1 : (openLTS LT EnvSpec.any).step (.wait [] (fnMem "t"), []) (some hCall)
      (.stmt tBody.body (.endBlock [] .stop) (Act.start 0 tF tBody) [] (fnMem "t"), [hCall]) :=
    ⟨Step.callIn (bs := []) trivial ⟨0, _, "t", rfl, rfl, rfl, by first | rfl | trivial, rfl, rfl, rfl⟩
      (by decide) .nil (.scalar rfl .nil) rfl .nil (Mem.not_envMeets_zero _ _), rfl⟩
  have h2 : (openLTS LT EnvSpec.any).step
      (.stmt tBody.body (.endBlock [] .stop) (Act.start 0 tF tBody) [] (fnMem "t"), [hCall])
      none (.expr (.src tTrap) .discard (.endBlock [] .stop) (Act.start 0 tF tBody) [] (fnMem "t"), [hCall]) :=
    ⟨Step.exprS, by simp⟩
  have h3 : (openLTS LT EnvSpec.any).step
      (.expr (.src tTrap) .discard (.endBlock [] .stop) (Act.start 0 tF tBody) [] (fnMem "t"), [hCall]) none
      (.expr (.op (.builtin .trap ⟨[]⟩ "" false) tTrap.ty []) .discard (.endBlock [] .stop) (Act.start 0 tF tBody) []
        (fnMem "t"), [hCall]) := by
    refine ⟨Step.exprStep ?_ (by simp [PlugRed, RExpr.isBuiltin]; exact .here) (.unfold (es := []) rfl), by simp⟩
    rintro ⟨n, ty, kids, r', e', hp, -⟩
    cases hp
  have h4 : (openLTS LT EnvSpec.any).step
      (.expr (.op (.builtin .trap ⟨[]⟩ "" false) tTrap.ty []) .discard (.endBlock [] .stop) (Act.start 0 tF tBody) []
        (fnMem "t"), [hCall]) none (.trapped, [hCall]) :=
    ⟨SemTestsR1.trap_steps _ LT .any _ _ _ _ _ _, by simp⟩
  exact ⟨by simpa using Star.step h1 (Star.step h2 (Star.step h3 (.refl _))), h4⟩

/-- **A trap the specification rules out is rejected** (`CallInTotal.trap`),
at the configuration `t_runs` starts from (the call's only outcome is
the trap). -/
theorem t_trap_rejected : ¬ CallInTotal LT EnvSpec.any (retSpec seven) [] (fnMem "t") [] 64 [] [] 0 0 := fun hT =>
  hT.trap [] _ none _ t_runs.1 t_runs.2 (by simp [InCall, invDepth]) rfl

/-- `x`'s block pending, the environment in control. -/
def xWait : State := .wait [.asm xInfo [] [] [] [] (.endBlock [] .stop) (Act.start 0 xF xBody)] (fnMem "x").pushView

/-- `x`'s run to its block. Its outcomes there are single steps, apart
(`CallInTotal.halt` and `trap` take the last step separately). -/
theorem x_to_block :
    Star (openLTS LX EnvSpec.any) (.wait [] (fnMem "x"), []) [hCall, .asm xInfo []] (xWait, [hCall, .asm xInfo []]) := by
  have h1 : (openLTS LX EnvSpec.any).step (.wait [] (fnMem "x"), []) (some hCall)
      (.stmt xBody.body (.endBlock [] .stop) (Act.start 0 xF xBody) [] (fnMem "x"), [hCall]) :=
    ⟨Step.callIn (bs := []) trivial ⟨0, _, "x", rfl, rfl, rfl, by first | rfl | trivial, rfl, rfl, rfl⟩
      (by decide) .nil (.scalar rfl .nil) rfl .nil (Mem.not_envMeets_zero _ _), rfl⟩
  have h2 : (openLTS LX EnvSpec.any).step
      (.stmt xBody.body (.endBlock [] .stop) (Act.start 0 xF xBody) [] (fnMem "x"), [hCall]) (some (.asm xInfo []))
      (xWait, [hCall, .asm xInfo []]) := by
    refine ⟨Step.asmS0 rfl .refl (fun b blk hb => ?_) ?_ trivial, rfl⟩
    · obtain ⟨rfl, rfl⟩ := fnMem_block hb; rfl
    · have : asmMemory xInfo = false := by decide
      exact this ▸ .none
  simpa using Star.step h1 (Star.step h2 (.refl _))

/-- The environment exits during the block. -/
theorem x_exits : (openLTS LX EnvSpec.any).step (xWait, [hCall, .asm xInfo []]) (some (.exit 0 []))
    (.halted, [hCall, .asm xInfo [], .exit 0 []]) :=
  ⟨Step.exit ⟨trivial, by simp [asmRespOK]⟩ .nil, rfl⟩

/-- A specification that allows every outcome of `x` but a process end. -/
def noHaltSpec : CallSpec where
  pre _ := True
  post _ _ _ _ := True
  ends _ _ := False
  trap _ _ := True

/-- **A process end the specification rules out is rejected**
(`CallInTotal.halt`): during `x`'s block, the environment exits. Stated
at the configuration `x_to_block` starts from, where `noHaltSpec` allows
every return and trap and rejects every process end, the exit here and
the abort of `x_aborts` alike (in another memory, one with a live block that has
no placement, the block would be the units' fallback
`Step.asmS0PlaceUB` instead). -/
theorem x_halt_rejected : ¬ CallInTotal LX EnvSpec.any noHaltSpec [] (fnMem "x") [] 64 [] [] 0 0 := fun hT =>
  hT.halt [.asm xInfo []] _ _ _ x_to_block x_exits (by simp [InCall, invDepth]) rfl

/-- The block traps. -/
theorem x_traps : (openLTS LX EnvSpec.any).step (xWait, [hCall, .asm xInfo []]) none (.trapped, [hCall, .asm xInfo []]) :=
  ⟨Step.asmTrap trivial, by simp⟩

/-- A specification that allows every outcome of `x` but a trap. -/
def noTrapSpec : CallSpec where
  pre _ := True
  post _ _ _ _ := True
  ends _ _ := True
  trap _ _ := False

/-- **A trap after a visible event is rejected** too (`CallInTotal.trap`
asks of every trace of the invocation, not only an empty one): the
block's contract (`EnvSpec.any`) permits it to trap, after its `.asm`
event. -/
theorem x_trap_rejected : ¬ CallInTotal LX EnvSpec.any noTrapSpec [] (fnMem "x") [] 64 [] [] 0 0 := fun hT =>
  hT.trap [.asm xInfo []] _ _ _ x_to_block x_traps (by simp [InCall, invDepth]) rfl

/-- The environment aborts during the block. -/
theorem x_aborts : (openLTS LX EnvSpec.any).step (xWait, [hCall, .asm xInfo []]) (some (.abort []))
    (.halted, [hCall, .asm xInfo [], .abort []]) :=
  ⟨Step.abort ⟨trivial, by simp [asmRespOK]⟩ .nil, rfl⟩

/-- A specification that rejects exactly the trace `[.asm xInfo [], .abort []]`
in `ends` (an abort right after the block's event; an `exit`, or a
longer trace, meets it). -/
def noAbortSpec : CallSpec where
  pre _ := True
  post _ _ _ _ := True
  ends _ t := t ≠ [.asm xInfo [], .abort []]
  trap _ _ := True

/-- **An abort the specification rules out is rejected** too
(`CallInTotal.halt` covers every process end, C17 7.22.4.1 as well as
7.22.4.4): during `x`'s block, the environment aborts. With only `exit`
checked, `noAbortSpec` would be met. -/
theorem x_abort_rejected : ¬ CallInTotal LX EnvSpec.any noAbortSpec [] (fnMem "x") [] 64 [] [] 0 0 := fun hT =>
  hT.halt [.asm xInfo []] _ _ _ x_to_block x_aborts (by simp [InCall, invDepth]) rfl
    (by simp [invView, histViewOf, hCall])

/-! ### A yield

`int y() { asm ("nop"); }`: a non-empty basic `asm`, which may touch
memory (`asmMemory`), so the handoff meets `asmRespOK`'s memory
condition for a callback; `Eno`'s contract still refuses every
`callIn` there (`ContractOK`). -/

def memInfo : AsmInfo := { template := "", volatile := true, outputs := #[], inputs := #[], clobbers := #["memory"] }

/-- Which events yield (`Yields`), checked directly: an external call,
an `asm` block with a `"memory"` clobber or a non-empty basic one; not
an empty basic `asm`, a return, or a turn of a pending operation
(`envStep`, `asmStep`). (`cs-yields-asm`'s test is the proof
`yields_admissible`.) -/
theorem yields_cases :
    Yields (.extCall "g" [] 0) ∧ Yields (.asm memInfo []) ∧ Yields (.asm nopInfo []) ∧ ¬ Yields (.asm xInfo []) ∧
      (∀ r sn, ¬ Yields (.retOut r sn)) ∧ (∀ ops, ¬ Yields (.envStep ops)) ∧ ∀ ops, ¬ Yields (.asmStep ops) :=
  ⟨trivial, (by decide +kernel : asmMemory memInfo = true), (by decide : asmMemory nopInfo = true),
    by simp only [Yields]; decide, fun _ _ => id, fun _ => id, fun _ => id⟩

def yBody : FunctionBody := { params := #[], locals := #[], knr := false, body := .asm nopInfo #[] #[] }

def yF : FunctionDecl := { fd "y" .external .external (some yBody) with type := .mk intTy [] false false }

def LY : Linked := { LH with units := [{ unitH with functions := #[yF] }] }

/-- `y`'s block at 64 and the exposed private block 1. -/
def yMem : Mem :=
  { blocks := fun b => if b = 0 then some (blk0 .untyped 1 1 (.function (some 0) "y") .unit (some 64) true)
      else if b = 1 then some privBlk else none,
    next := 2, clock := 1, retMasks := [], handoffViews := [], ambRep := id, vaSlots := fun _ _ => none, vaLive := fun _ _ => false }

/-- The memory `y`'s block shares: block 1, now shared. -/
def yShared : Mem := yMem.update 1 { privBlk with exposed := true, shared := true }

theorem yMem_block {b : BlockId} {blk : Block} (h : yMem.blocks b = some blk) :
    (b = 0 ∧ blk = blk0 .untyped 1 1 (.function (some 0) "y") .unit (some 64) true) ∨ (b = 1 ∧ blk = privBlk) := by
  by_cases h0 : b = 0
  · subst h0; simp [yMem] at h; exact .inl ⟨rfl, h.symm⟩
  · by_cases h1 : b = 1
    · subst h1; simp [yMem] at h; exact .inr ⟨rfl, h.symm⟩
    · simp [yMem, h0, h1] at h

theorem expose_y : Mem.ExposeClosure [] yMem yShared := by
  refine .step ⟨⟨⟨_, rfl, rfl⟩, .inl ⟨_, rfl, rfl⟩⟩, rfl, rfl, .mk (.known rfl rfl rfl) rfl⟩ (.done ?_)
  intro b blk _ hb
  by_cases h1 : b = 1
  · subst h1; simp [Mem.update] at hb; rw [← hb]
  · simp only [Mem.update, h1, ↓reduceIte] at hb
    rcases yMem_block hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact absurd rfl h1

/-- An environment whose contract for `y`'s block refuses every event
`AsmContract.allowed` checks: the block's end (`asmRet`), so `y` never
returns, its operations (`asmStep`), every callback (`callIn`) and the
end of the process (`exit`, `abort`). A trap (`AsmContract.trap`, a
field of its own) stays permitted. -/
def Eno : EnvSpec := { asm := fun _ => { allowed := fun _ _ _ _ => False } }

/-- The steps of a call of `y` at 64 to its `asm` block, which shares
block 1 and passes control to the environment. -/

theorem y_runs :
    Star (openLTS LY Eno) (.wait [] yMem, []) [hCall, .asm nopInfo []]
      (.wait [.asm nopInfo [] [] [] [] (.endBlock [] .stop) (Act.start 0 yF yBody)] yShared.pushView, [hCall, .asm nopInfo []]) := by
  have h1 : (openLTS LY Eno).step (.wait [] yMem, []) (some hCall)
      (.stmt yBody.body (.endBlock [] .stop) (Act.start 0 yF yBody) [] yMem, [hCall]) :=
    ⟨Step.callIn (bs := []) trivial ⟨0, _, "y", rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      (by decide) .nil (.scalar rfl .nil) rfl .nil (Mem.not_envMeets_zero _ _), rfl⟩
  have h2 : (openLTS LY Eno).step
      (.stmt yBody.body (.endBlock [] .stop) (Act.start 0 yF yBody) [] yMem, [hCall]) (some (.asm nopInfo []))
      (.wait [.asm nopInfo [] [] [] [] (.endBlock [] .stop) (Act.start 0 yF yBody)] yShared.pushView,
        [hCall, .asm nopInfo []]) := by
    refine ⟨Step.asmS0 rfl .refl (fun b blk hb => ?_) ?_ trivial, rfl⟩
    · rcases yMem_block hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
    · have : asmMemory nopInfo = true := by decide
      exact this ▸ .memory expose_y
  simpa using Star.step h1 (Star.step h2 (.refl _))

/-- **A broken invariant at a yield is rejected** (`KeepsInv.yield`): `y`
is called from `yMem`, where block 1 is private (`PrivOne`), and its
`asm` block shares it before passing control to the environment, so the
call does not keep `PrivOne` there. `Eno` refuses the block's end, so
the call never returns, and `KeepsInv.yield` is what fails. -/
theorem y_breaks_priv : ¬ KeepsInv LY Eno PrivOne [] yMem [] 64 [] [] 0 0 := by
  intro hK
  obtain ⟨blk, hb, hs⟩ := hK.yield [] (.asm nopInfo []) _ _ _ y_runs (by simp [InCall, invDepth])
    (by decide : asmMemory nopInfo = true) rfl
  simp [yShared, Mem.update] at hb
  rw [← hb] at hs
  cases hs

/-! ### Startup -/

/-- **`StartupEstablishes` assumes the startup checks** (`StartupOK`):
`int x; int *p = &x + 2;` (`SemTestsR1.LP`) fails the address check in
every startup memory (`static_addr_out_of_bounds_ub`), so its startup
establishes any invariant, `False` included; were the checks not
assumed, this would say that it has no startup memory. -/
theorem startup_needs_ok : StartupEstablishes SemTestsR1.LP (fun _ => False) :=
  fun m hm hok => SemTestsR1.static_addr_out_of_bounds_ub m hm hok.1

end VerifiedCC.C.SemTestsCallSpec
