/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.C.SemTestsEnvMem
import VerifiedCC.Proof.CStep.HandoffFrame

/-!
# Regression tests of the C semantics: the view at the last handoff (#699)

A contract sees the shared view twice (`Contract.allowed`'s `V₀` and `V`,
`EnvSpec.topLevel`'s): when control last passed to the environment
in the current context (`Mem.lastView`, the
head of the ghost `Mem.handoffViews`), and now (`Mem.sharedView`);
docs/C-SEMANTICS.md, *The view at the last handoff*. Tests of the
definitions; this file also imports the proof module
`VerifiedCC.Proof.CStep.HandoffFrame` for its frame lemmas (`hv_*`).

* the rules: a call out pushes the memory's view
  (`external_pushes`), as does an `asm` block's start (`asmEnter_pushes`,
  `asmS0_pushes`); the external call's return pops it
  (`extRet_pops`), as does the block's end (`asmRet_pops`); a return to
  the environment replaces the top context's view with the memory's
  (`retOut_records`); the startup memory's one view is its own
  (`initMem_last`); an `asm` block's precondition, given `Mem.envView`,
  sees no view (`asm_pre_no_views`) and no per-return mask
  (`asm_pre_no_masks`);
* a call that must decrement a count by exactly one: the count at the
  call (`V₀`) and at the return (`V`) are both seen. After the call
  (`memH_call`) and a write of the count less one (`delta_step`), the
  return is allowed (`delta_allowed`) and steps (`delta_returns`); without the write it is refused
  (`delta_unchanged_refused`), and is the environment's violation
  (`delta_unchanged_envBad`); from a count of 0, the byte's wrap to 255 is
  not one less (`delta_from_zero_refused`). The view compared is the one pushed at the
  call, not the current one: on the same memory with the current view as
  the call's, the return is refused (`delta_needs_call_view`);
* a top-level contract that calls in only if the shared bytes are those
  the units' last return left (the same defined byte observations at the
  same addresses): after a return (`memR`, as
  `Mem.recordRet` leaves `memC 1`) a call in is allowed
  (`top_unchanged_ok`); after the environment writes the count
  (`top_write`), it is refused (`top_changed_refused`).

`IR/Lc/SemTestsHandoff.lean` and `IR/Cfg/SemTestsHandoff.lean` run the
rules and the top-level contract in `Lc` and `Cfg`.
-/

namespace VerifiedCC.C.SemTestsHandoff

open LeanCFrontend LeanCFrontend.Ast
open VerifiedCC.C.SemTests VerifiedCC.C.SemTestsEnvMem
open VerifiedCC.Proof.CStep

variable (log : List Event)

/-! ### The rules -/

/-- **A call out pushes the memory's view**: after the call, the view at
the last handoff is the memory's, and the enclosing contexts' views are
as before the call. -/
theorem external_pushes {L : Linked} {E : EnvSpec} {e : RExpr} {c : ExprCont} {k : Cont} {a : Act}
    {stk stk' : List Frame} {m m' : Mem} {sym : String} {abis : List AbiVal} {sp : Nat} {fr : Frame}
    (h : CallStep L E log e c k a stk m (some (.extCall sym abis sp)) (.wait (fr :: stk') m')) :
    m'.handoffViews = m'.sharedView :: m.handoffViews := by
  cases h with
  | external _ _ _ _ _ _ _ _ _ _ _ hta _ hcl hrs =>
    simp [hv_revealShared hrs, hv_exposeClosure hcl, hv_toAbiList hta]
  | externalMem _ _ _ _ _ _ _ _ _ _ _ hta _ hcl hrs _ _ _ hal hto hcl' =>
    simp [hv_exposeClosure hcl', hv_toAbi hto, hv_allocEq hal, hv_revealShared hrs, hv_exposeClosure hcl,
      hv_toAbiList hta]

/-- **The external call's return pops the view its call pushed.** -/
theorem extRet_pops {L : Linked} {E : EnvSpec} {f : String} {args : List AbiVal} {hist : List Event}
    {rt : QualType} {e e' : RExpr} {c c' : ExprCont} {k k' : Cont} {a a' : Act} {stk stk' : List Frame}
    {m m' : Mem} {r : Option AbiVal} {ops : List EnvOp}
    (h : Step L E log (.wait (.pending f args hist rt e c k a :: stk) m) (some (.extRet r ops))
      (.expr e' c' k' a' stk' m')) :
    m'.handoffViews = m.handoffViews.tail := by
  cases h with
  | extRet _ hops hr _ => simp [hv_extRetVal hr, hv_envOps hops]

/-- No call step is an `asm` block's start. -/
theorem callStep_not_asm {L : Linked} {E : EnvSpec} {e : RExpr} {c : ExprCont} {k : Cont} {a : Act}
    {stk : List Frame} {m : Mem} {l : Option Event} {s : State} (h : CallStep L E log e c k a stk m l s) :
    ∀ info args, l ≠ some (.asm info args) := by
  cases h <;> simp

/-- **An `asm` block's start pushes the memory's view.** -/
theorem asmEnter_pushes {L : Linked} {E : EnvSpec} {r : RExpr} {info : AsmInfo} {outs ins : Array Ast.Expr}
    {res : List (Option RExpr)} {i : Nat} {k : Cont} {a : Act} {stk stk' : List Frame} {m m' : Mem}
    {args : List (Option AbiVal)} {fr : Frame}
    (h : Step L E log (.expr r (.asmOp info outs ins res i) k a stk m) (some (.asm info args)) (.wait (fr :: stk') m')) :
    m'.handoffViews = m'.sharedView :: m.handoffViews := by
  cases h with
  | asmEnter _ _ _ hrm _ hargs _ _ hsh =>
    simp [hv_asmShare hsh, hv_asmArgs hargs, hv_revealMore hrm]
  | call _ hc _ => exact absurd rfl (callStep_not_asm log hc _ _)

/-- ... as does the start of one without operands. -/
theorem asmS0_pushes {L : Linked} {E : EnvSpec} {info : AsmInfo} {outs ins : Array Ast.Expr} {k : Cont}
    {a : Act} {stk stk' : List Frame} {m m' : Mem} {fr : Frame}
    (h : Step L E log (.stmt (.asm info outs ins) k a stk m) (some (.asm info [])) (.wait (fr :: stk') m')) :
    m'.handoffViews = m'.sharedView :: m.handoffViews := by
  cases h with
  | asmS0 _ hrm _ hsh => simp [hv_asmShare hsh, hv_revealMore hrm]

/-- **The block's end pops the view its start pushed.** -/
theorem asmRet_pops {L : Linked} {E : EnvSpec} {info : AsmInfo} {ins : List (Option AbiVal)} {hist : List Event}
    {rs : List AsmRegion} {ds : List (Ptr × QualType)} {k k' : Cont} {a a' : Act} {stk stk' : List Frame} {m m' : Mem}
    {outs : List AbiVal} {ops : List EnvOp} {s : Stmt}
    (h : Step L E log (.wait (.asm info ins hist rs ds k a :: stk) m) (some (.asmRet outs ops none))
      (.stmt s k' a' stk' m')) :
    m'.handoffViews = m.handoffViews.tail := by
  cases h with
  | asmRet _ hops hvs hst => simp [hv_asmStores hst, hv_ofAbiList hvs, hv_asmOps hops]

/-- **A return to the environment replaces the top context's view with
the memory's**; the enclosing contexts' views are as before. -/
theorem retOut_records {L : Linked} {E : EnvSpec} {v : Val} {k : Cont} {a : Act} {stk stk' : List Frame}
    {m m' : Mem} {r : Option AbiVal} {s : Snapshot}
    (h : Step L E log (.ret v k a stk m) (some (.retOut r s)) (.wait stk' m')) :
    m'.handoffViews = m'.sharedView :: m.handoffViews.tail := by
  cases h with
  | retOut _ _ hta hcl hrs _ => (simp [Mem.recordRet, hv_revealShared hrs, hv_exposeClosure hcl, hv_toAbiRet hta]) <;> rfl
  | retOutMem _ _ _ _ _ _ hst hef hta hcl hrs _ =>
    (simp [Mem.recordRet, hv_revealShared hrs, hv_exposeClosure hcl, hv_toAbi hta, hv_exposeFrags hef, hv_storeAgg hst]) <;> rfl
  | retOutMemMissing _ _ hcl hrs _ => (simp [Mem.recordRet, hv_revealShared hrs, hv_exposeClosure hcl]) <;> rfl

/-- **The startup memory holds the one top-level view**, the memory's
own (`InitMem.handoffViews`). -/
theorem initMem_last {L : Linked} {m : Mem} (h : InitMem L m) :
    m.handoffViews = [m.sharedView] ∧ m.lastView = m.sharedView := by
  simp [Mem.lastView, h.handoffViews]

/-- **An `asm` block's precondition sees no view at a handoff**: the
environment's memory (`Mem.envView`) has none, whatever the views. -/
theorem asm_pre_no_views (m : Mem) (vs : List SharedView) :
    ({ m with handoffViews := vs }).envView = m.envView ∧ m.envView.handoffViews = [] := ⟨rfl, rfl⟩

/-- **... and no per-return mask**: the past returns reach it only
through the projected history (`Mem.histView`) it is given. -/
theorem asm_pre_no_masks (m : Mem) (ms : List (Nat → Prop)) :
    ({ m with retMasks := ms }).envView = m.envView ∧ m.envView.retMasks = [] := ⟨rfl, rfl⟩

/-! ### A call that must decrement by exactly one -/

/-- `void dec1(obj *p)`: the environment may write the count, which it
reads at the call; a void return with no operations is allowed if, and only if, the count it
sees is one less than the count at the call, as numbers (a count of 0
cannot be lowered). -/
def delta1C : Contract where
  allowed _ _ args _ V₀ V ev := match ev with
    | .envStep ops => ∃ a c x, args = [.mk 64 a] ∧ V₀.byte a.toNat c ∧ ops = [.write a.toNat x]
    | .extRet r ops => r = none ∧ ops = [] ∧ ∃ a c c', args = [.mk 64 a] ∧ V₀.byte a.toNat c ∧ V.byte a.toNat c' ∧
        c'.toNat + 1 = c.toNat
    | _ => False

def deltaE : EnvSpec := { contract := fun _ => delta1C }

/-- `memC c` with the view of `memC 2` as the view at the last handoff. -/
def memH (c : BitVec 8) : Mem := { memC c with handoffViews := [(memC 2).sharedView] }

/-- The call's push, in isolation from the fixture memory `memC 2` (whose
stack is empty; `external_pushes` checks an arbitrary enclosing stack). -/
theorem memH_call : (memC 2).pushView = memH 2 := rfl

/-- The memory after the write of 1 over the count of 2. -/
def memH₁ : Mem := (memH 2).update 0 (Mem.setBytes (cntBlk 2) (0x3000 - 0x3000) [.int 1])

theorem memH₁_eq : memH₁ = memH 1 := by
  unfold memH₁ memH memC mem1 Mem.update
  congr 1
  funext b
  by_cases h : b = 0
  · subst h; simp [Mem.setBytes, cntBlk, bytesBlk, blk0]; funext i; cases i <;> rfl
  · simp [h]

/-- **The environment writes the count less one**, and the call stays
pending. -/
theorem delta_step :
    Step L2 deltaE log (.wait [decFrame []] (memH 2)) (some (.envStep [.write 0x3000 1]))
      (.wait [decFrame [.envStep [.write 0x3000 1]]] memH₁) :=
  .envStep ⟨0x3000#64, 2, 1, rfl, memC_byte_at 2, rfl⟩ (.write ⟨rfl, rfl, rfl, rfl, rfl, by omega, by simp [cntBlk, bytesBlk, blk0]⟩ (by writable_bytes) .nil)

/-- **Then the return is allowed**: the count at the call was 2, and is
now 1. -/
theorem delta_allowed :
    ContractOK L2 deltaE log memH₁ [decFrame [.envStep [.write 0x3000 1]]] (.extRet none []) := by
  rw [memH₁_eq]
  exact ⟨rfl, rfl, 0x3000#64, 2, 1, rfl, memC_byte_at 2, memC_byte_at 1, rfl⟩

/-- ... and the return steps, judged on both views (`Step.extRet`), when it leaves no announcement in
the stack below the call (`RetBreach`). -/
theorem delta_returns (hbr : ¬ RetBreach log memH₁) :
    ∃ e', Step L2 deltaE log (.wait [decFrame [.envStep [.write 0x3000 1]]] memH₁) (some (.extRet none []))
      (.expr e' .discard .stop actA [] memH₁.popView) :=
  ⟨_, .extRet (delta_allowed log) .nil .void .here hbr⟩

/-- **Without the write, the return is refused**: the count is still 2. -/
theorem delta_unchanged_refused :
    ¬ ContractOK L2 deltaE log (memH 2) [decFrame []] (.extRet none []) := by
  rintro ⟨-, -, a, c, c', ha, h₀, h, hc⟩
  simp only [a64, List.cons.injEq, AbiVal.mk.injEq, heq_eq_eq, true_and, and_true] at ha
  subst ha
  obtain ⟨-, rfl⟩ := memC_byte (c := 2) h₀
  obtain ⟨-, rfl⟩ := memC_byte (c := 2) h
  exact absurd hc (by decide)

/-- ... so it is the environment's violation, and nothing else. -/
theorem delta_unchanged_envBad :
    Step L2 deltaE log (.wait [decFrame []] (memH 2)) (some (.extRet none [])) .envWrong ∧
      ∀ s', Step L2 deltaE log (.wait [decFrame []] (memH 2)) (some (.extRet none [])) s' → s' = .envWrong := by
  have hc := delta_unchanged_refused log
  refine ⟨.envBad ⟨trivial, .inr ⟨memH 2, .nil, .inr (.inl hc)⟩⟩, fun s' h => ?_⟩
  cases h with
  | extRet hal => exact absurd hal hc
  | extRetNoreturnUB hal => exact absurd hal hc
  | envBad => rfl
  | asmBad => rfl
  | envPlaceUB _ h => exact absurd h hc

/-- **The view compared is the one pushed at the call**: on the memory
after the write, but with its own view as the call's, the return is
refused. -/
theorem delta_needs_call_view :
    ¬ ContractOK L2 deltaE log { memC 1 with handoffViews := [(memC 1).sharedView] }
      [decFrame [.envStep [.write 0x3000 1]]] (.extRet none []) := by
  rintro ⟨-, -, a, c, c', ha, h₀, h, hc⟩
  simp only [a64, List.cons.injEq, AbiVal.mk.injEq, heq_eq_eq, true_and, and_true] at ha
  subst ha
  obtain ⟨-, rfl⟩ := memC_byte (c := 1) h₀
  obtain ⟨-, rfl⟩ := memC_byte (c := 1) h
  exact absurd hc (by decide)

/-- **A count of 0 cannot be lowered**: from 0 at the call, the byte's
wrap to 255 is not one less, and the return is refused. -/
theorem delta_from_zero_refused :
    ¬ ContractOK L2 deltaE log { memC 255 with handoffViews := [(memC 0).sharedView] }
      [decFrame [.envStep [.write 0x3000 255]]] (.extRet none []) := by
  rintro ⟨-, -, a, c, c', ha, h₀, h, hc⟩
  simp only [a64, List.cons.injEq, AbiVal.mk.injEq, heq_eq_eq, true_and, and_true] at ha
  subst ha
  obtain ⟨-, rfl⟩ := memC_byte (c := 0) h₀
  obtain ⟨-, rfl⟩ := memC_byte (c := 255) h
  exact absurd hc (by decide)

/-! ### A top-level contract that sees the units' last return -/

/-- The top-level caller calls in only if the shared bytes are those of
the units' last return (or, before the first, of the startup memory):
the same defined byte observations at the same addresses. -/
def keepE : EnvSpec :=
  { topLevel := fun _ V₀ V ev => ∀ fa args ops lo top, ev = .callIn fa args ops lo top → ∀ a c, V₀.byte a c ↔ V.byte a c }

/-- `memC 1` as the units' return leaves it (`Mem.recordRet`). -/
abbrev memR : Mem := (memC 1).recordRet

/-- **With the bytes unchanged, a call in is allowed.** -/
theorem top_unchanged_ok : ContractOK L2 keepE log memR [] (.callIn 64 [] [] 0 0) :=
  fun _ _ _ _ _ _ _ _ => Iff.rfl

/-- The memory after the environment writes 0 over the count. -/
def memR₀ : Mem := memR.update 0 (Mem.setBytes (cntBlk 1) (0x3000 - 0x3000) [.int 0])

theorem memR₀_eq : memR₀ = { memC 0 with retMasks := memR.retMasks, handoffViews := [(memC 1).sharedView] } := by
  unfold memR₀ memR Mem.recordRet memC mem1 Mem.update
  congr 1
  funext b
  by_cases h : b = 0
  · subst h; simp [Mem.setBytes, cntBlk, bytesBlk, blk0]; funext i; cases i <;> rfl
  · simp [h]

/-- The write, as the call in's operations. -/
theorem top_write {A : Nat → Prop} : memR.EnvOps A [.write 0x3000 0] memR₀ :=
  .write ⟨rfl, rfl, rfl, rfl, rfl, by omega, by simp [cntBlk, bytesBlk, blk0]⟩ (by writable_bytes) .nil

/-- **After the write, a call in is refused**: the count was 1 at the
return. -/
theorem top_changed_refused : ¬ ContractOK L2 keepE log memR₀ [] (.callIn 64 [] [.write 0x3000 0] 0 0) := by
  rw [memR₀_eq]
  intro h
  have := (h _ _ _ _ _ rfl 0x3000 1).mp (memC_byte_at 1)
  exact absurd (memC_byte (c := 0) this).2 (by decide)

end VerifiedCC.C.SemTestsHandoff
