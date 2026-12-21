/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Linearise.Catchup

/-!
# Linearisation: the simulation relation and its steps

`Rel us i c s`: the `Cfg` state `c` of the linearised units and the `Lc`
state `s` have the same memory, and
* running: the `Cfg` activation is the `Lc` one (`cact`: same unit,
  linearised function, slot instances and temporaries; its live slot
  instances are those of the open scopes of the `Lc` continuation), its
  code implements the `Lc` statement and continuation (`SI`), and is the
  rest of a block of the function (`Suffix`);
* the frames of the two call stacks correspond (`FrameR`) in the same
  way;
* or both wait for the environment with corresponding stacks, or both
  have halted or seen the environment break its contract;
* or a jump (`goto`, `switch`) is in progress: `Lc` is at the jump,
  and the code has allocated some of the scopes it enters (`Rel.enter`),
  or failed some tests of a compare chain (`Rel.chain`).

The index bounds the `Cfg` steps that `Lc` does not match: 1 at a bare
jump that the code adds in front of an `if`'s arm or after an `exit`
(`KI.jump`), which leads to code that is not a bare jump; and at a jump
statement, the tests of its compare chain and the allocations of the
scopes it enters, which `Lc` does in one step.

Owner: lane B.
-/

namespace VerifiedCC.Compile.Linearise

open VerifiedCC.IR VerifiedCC.C VerifiedCC.Sem

/-- The code `t` is the rest of a block of `F`. -/
def Suffix (F : Cfg.Func) (t : Tail) : Prop :=
  ∃ l blk pre, F.block l = some blk ∧ blk.body = pre ++ t.1 ∧ blk.term = t.2

theorem Suffix.tail {F : Cfg.Func} {i : Cfg.Inst} {body : List Cfg.Inst} {term : Cfg.Term}
    (h : Suffix F (i :: body, term)) : Suffix F (body, term) := by
  obtain ⟨l, blk, pre, h1, h2, h3⟩ := h
  exact ⟨l, blk, pre ++ [i], h1, by simp [h2], h3⟩

theorem Suffix.blk {F : Cfg.Func} {l : Label} {blk : Cfg.Block} (h : F.block l = some blk) :
    Suffix F (blk.body, blk.term) := ⟨l, blk, [], h, rfl, rfl⟩

/-- Corresponding frames of the call stacks. -/
inductive FrameR : Cfg.Frame → Lc.Frame → Prop
  | internal {dst body term a k env} : a.fn.check = true → KI a.fn.body (lineariseFunc a.fn) a.slots env k (body, term) →
      Suffix (lineariseFunc a.fn) (body, term) → FrameR (.internal dst body term (cact a k.scopes)) (.internal dst k a)
  | pending {f args hist rt dst body term a k env} : a.fn.check = true →
      KI a.fn.body (lineariseFunc a.fn) a.slots env k (body, term) → Suffix (lineariseFunc a.fn) (body, term) →
      FrameR (.pending f args hist rt dst body term (cact a k.scopes)) (.pending f args hist rt dst k a)

/-- Corresponding call stacks. -/
inductive StackR : List Cfg.Frame → List Lc.Frame → Prop
  | nil : StackR [] []
  | cons {f f' stk stk'} : FrameR f f' → StackR stk stk' → StackR (f :: stk) (f' :: stk')

/-- The number of tests of a `switch`'s compare chain. -/
def testCount (body : Lc.Stmt) : Nat :=
  match body.caseCands with
  | [] => 1
  | cs => cs.length

/-- The simulation's index of a jump statement (`goto`, `switch`): its
code may take that many steps (the tests of the compare chain, then the
allocations of the scopes it enters) with no `Lc` step. -/
def sidx : Lc.Stmt → Nat
  | .goto _ path => path.length + 1
  | .switch _ body => testCount body + body.scopeCount + 2
  | _ => 0

/-- A jump (`goto`, `switch`) of `Lc` at `s`, in `k`, enters the frames
`fs` on top of `K` and continues at `t` (`Lc.Step.gotoS`, `switchV`). -/
def JumpStep (us : List Lc.Unit) (a : Lc.Act) (s : Lc.Stmt) (k : Lc.Cont) (fs : List Lc.PathFrame) (K : Lc.Cont)
    (t : Lc.Stmt) : Prop :=
  (∃ l path fs₀, s = .goto l path ∧ Lc.seek (.label l) a.fn.body = some (fs₀, t) ∧
    Lc.keptPart a k.scopes fs₀ k.base = (K, fs) ∧ ∀ b ∈ k.scopes, b ∈ K.scopes) ∨
  (∃ (w : Bits) (sg : Bool) (e : Expr (.int w sg)) (body : Lc.Stmt) (n : Int), s = .switch e body ∧
    e.eval (a.ctx us) a.temps = some (.int n) ∧ Lc.selectCase n body = some (fs, t) ∧ K = .block k)

/-- **The simulation relation.** -/
inductive Rel (us : List Lc.Unit) : Nat → Cfg.State → Lc.State → Prop
  | run {t s k a stk stk' m env} : a.fn.check = true → SI a.fn.body (lineariseFunc a.fn) a.slots env s k t →
      Suffix (lineariseFunc a.fn) t → StackR stk stk' →
      Rel us (jidx t + sidx s) (.run t.1 t.2 (cact a k.scopes) stk m) (.stmt s k a stk' m)
  | wait {stk stk' m} : StackR stk stk' → Rel us 0 (.wait stk m) (.wait stk' m)
  | halted : Rel us 0 .halted .halted
  | trapped : Rel us 0 .trapped .trapped
  | refused : Rel us 0 .refused .refused
  | envWrong : Rel us 0 .envWrong .envWrong
  /-- Undefined behaviour reached by a labelled step (a call in whose
  parameters cannot be placed). -/
  | wrong : Rel us 0 .wrong .wrong
  /-- A jump in progress: `Lc` is at the jump, which enters `fs` on top
  of `K`; the code has allocated the scopes `done` of `fs` (the new
  instances `σ₁`, the memory `m₁`, the live instances `L` in front of
  `K`'s) and still allocates `rs`, then jumps to the target's label. -/
  | enter {s k a stk stk' m fs K t l} {done rs : List (List SlotId)} {σ₁ : Slots} {m₁ : Mem} {L : List BlockId}
      {Ys : List SlotId} : a.fn.check = true → JumpStep us a s k fs K t →
      t.labelId = some l → Lc.PathFrame.scopes fs = done ++ rs → Allocs a.fn.slots (a.fn.tables.declTy a.unit) a.slots m done σ₁ m₁ L →
      (∀ a' m' k', Lc.Enter a m fs K a' m' k' →
        ∃ env', SI a.fn.body (lineariseFunc a.fn) a'.slots env' t k' ([], goto l)) →
      Suffix (lineariseFunc a.fn) (allocs rs, goto l) → StackR stk stk' → k.scopes = K.scopes →
      (L ++ K.scopes).map some = Ys.map σ₁ → rs.flatten.Nodup → (∀ x ∈ rs.flatten, x ∉ Ys) →
      Rel us (rs.length + 1) (.run (allocs rs) (goto l) (cact { a with slots := σ₁ } (L ++ K.scopes)) stk m₁)
        (.stmt s k a stk' m)
  /-- A `switch`'s compare chain in progress: the tests `pre` of the
  `case` labels before `cs` have failed. -/
  | chain {w sg} {e : Expr (.int w sg)} {body k a stk stk' m env kt st pre cs} : a.fn.check = true →
      KI a.fn.body (lineariseFunc a.fn) a.slots env k kt → StmtOK a.fn.body (lineariseFunc a.fn) env (.switch e body) →
      Built (lineariseFunc a.fn) (go body (.target (mat kt st).1 :: env) ([], goto (mat kt st).1) (mat kt st).2).2 →
      Built (lineariseFunc a.fn) (chain (cs.map (caseEntry e)) (switchFallback body (mat kt st).1)
        (go body (.target (mat kt st).1 :: env) ([], goto (mat kt st).1) (mat kt st).2).2).2 →
      Suffix (lineariseFunc a.fn) (chain (cs.map (caseEntry e)) (switchFallback body (mat kt st).1)
        (go body (.target (mat kt st).1 :: env) ([], goto (mat kt st).1) (mat kt st).2).2).1 →
      StackR stk stk' → body.caseCands = pre ++ cs → cs ≠ [] →
      (∀ n, e.eval (a.ctx us) a.temps = some (.int n) → ∀ p ∈ pre, (Lc.JumpTo.case n).hits p.2 = false) →
      Rel us (cs.length + body.scopeCount + 2)
        (.run (chain (cs.map (caseEntry e)) (switchFallback body (mat kt st).1)
          (go body (.target (mat kt st).1 :: env) ([], goto (mat kt st).1) (mat kt st).2).2).1.1
          (chain (cs.map (caseEntry e)) (switchFallback body (mat kt st).1)
          (go body (.target (mat kt st).1 :: env) ([], goto (mat kt st).1) (mat kt st).2).2).1.2
          (cact a k.scopes) stk m) (.stmt (.switch e body) k a stk' m)

variable {us : List Lc.Unit} {E : EnvSpec} {B : Lc.Stmt}

/-- What a `Cfg` step from a related state needs (`BSim.step`). -/
def Goal (us : List Lc.Unit) (E : EnvSpec) (i : Nat) (s : Lc.State) (lg : List Event) (l : Option Event)
    (c : Cfg.State) : Prop :=
  (SilentBad (Lc.lts us E) (s, lg) ∧ (c = .wrong ∨ c = .envWrong)) ∨
    ∃ i' s', Rel us i' c s' ∧ (Plus (Lc.lts us E) (s, lg) l.toList (s', lg ++ l.toList) ∨
      (Star (Lc.lts us E) (s, lg) l.toList (s', lg ++ l.toList) ∧ i' < i))

theorem Goal.pre {i i' : Nat} {s s₁ : Lc.State} {lg l c} (h : Lc.Step us E lg s none s₁)
    (g : Goal us E i' s₁ lg l c) : Goal us E i s lg l c := by
  rcases g with ⟨⟨s', h1, h2⟩, hc⟩ | ⟨j, s', hr, h' | ⟨h', -⟩⟩
  · exact .inl ⟨⟨s', Star.step (l := none) (lcSilent h) h1, h2⟩, hc⟩
  · exact .inr ⟨j, s', hr, .inl (plus_cons (lcSilent h) h'.star)⟩
  · exact .inr ⟨j, s', hr, .inl (plus_cons (lcSilent h) h')⟩

theorem Goal.pre_star {i : Nat} {s s₁ : Lc.State} {lg l c} (h : Star (Lc.lts us E) (s, lg) [] (s₁, lg))
    (g : Goal us E i s₁ lg l c) : Goal us E i s lg l c := by
  rcases g with ⟨⟨s', h1, h2⟩, hc⟩ | ⟨j, s', hr, h' | ⟨h', hj⟩⟩
  · exact .inl ⟨⟨s', by simpa using h.trans h1, h2⟩, hc⟩
  · exact .inr ⟨j, s', hr, .inl (by simpa using h.trans_plus h')⟩
  · exact .inr ⟨j, s', hr, .inr ⟨by simpa using h.trans h', hj⟩⟩

theorem Goal.bad {i : Nat} {s : Lc.State} {lg l} (h : Lc.Step us E lg s none .wrong) : Goal us E i s lg l .wrong :=
  .inl ⟨⟨_, Star.single (l := none) (lcSilent h), .inl trivial⟩, .inl rfl⟩

theorem Goal.mono {i i' : Nat} {s : Lc.State} {lg l c} (hi : i ≤ i') (g : Goal us E i s lg l c) :
    Goal us E i' s lg l c := by
  rcases g with h | ⟨j, s', hr, h' | ⟨h', hj⟩⟩
  · exact .inl h
  · exact .inr ⟨j, s', hr, .inl h'⟩
  · exact .inr ⟨j, s', hr, .inr ⟨h', Nat.lt_of_lt_of_le hj hi⟩⟩

theorem Goal.step {i i' : Nat} {s s' : Lc.State} {lg l c} (hr : Rel us i' c s') (h : Lc.Step us E lg s l s') :
    Goal us E i s lg l c := .inr ⟨i', s', hr, .inl (plus_one (lcStep h))⟩

/-! ### Stacks -/

theorem recordEv_rel {ev : Event} {stk stk'} (h : StackR stk stk') :
    StackR (Cfg.recordEv stk ev) (Lc.recordEv stk' ev) := by
  induction h with
  | nil => exact .nil
  | cons hf hs ih => cases hf with
    | internal h1 h2 h3 => exact .cons (.internal h1 h2 h3) ih
    | pending h1 h2 h3 => exact .cons (.pending h1 h2 h3) hs

theorem contractOK_iff {lg : List Event} {V : C.Mem} {ev : Event} {stk stk'} (h : StackR stk stk') :
    (Cfg.ContractOK E lg V stk ev ↔ Lc.ContractOK E lg V stk' ev) := by
  cases h with
  | nil => exact Iff.rfl
  | cons hf hs => cases hf <;> exact Iff.rfl

theorem notInternal {stk stk'} (h : StackR stk stk')
    (hn : ∀ dst body term a stk₀, stk ≠ .internal dst body term a :: stk₀) :
    ∀ dst k a stk₀, stk' ≠ .internal dst k a :: stk₀ := by
  rintro dst k a stk₀ rfl
  cases h with
  | cons hf _ => cases hf; exact hn _ _ _ _ _ rfl

theorem notPending {stk stk'} (h : StackR stk stk')
    (hn : ∀ f args hist rt dst body term a stk₀, stk ≠ .pending f args hist rt dst body term a :: stk₀) :
    ∀ f args hist rt dst k a stk₀, stk' ≠ .pending f args hist rt dst k a :: stk₀ := by
  rintro f args hist rt dst k a stk₀ rfl
  cases h with
  | cons hf _ => cases hf; exact hn _ _ _ _ _ _ _ _ _ rfl

theorem Lc.Act.setDst_fn (a : Lc.Act) (d : Option ATemp) (v : Val) : (a.setDst d v).fn = a.fn := by
  cases d <;> rfl

theorem Lc.Act.setDst_slots (a : Lc.Act) (d : Option ATemp) (v : Val) : (a.setDst d v).slots = a.slots := by
  cases d <;> rfl

theorem cact_setDst (a : Lc.Act) (live : List BlockId) (d : Option ATemp) (v : Val) :
    (cact a live).setDst d v = cact (a.setDst d v) live := by
  cases d <;> rfl

/-- Resuming a frame. -/
theorem rel_resume {dst body term a k env} {stk : List Cfg.Frame} {stk₀ : List Lc.Frame} {m : Mem} {v : Val}
    (h1 : a.fn.check = true) (h2 : KI a.fn.body (lineariseFunc a.fn) a.slots env k (body, term))
    (h3 : Suffix (lineariseFunc a.fn) (body, term)) (hs : StackR stk stk₀) :
    Rel us (jidx (body, term)) (.run body term ((cact a k.scopes).setDst dst v) stk m)
      (.stmt .skip k (a.setDst dst v) stk₀ m) := by
  rw [cact_setDst]
  have h := Rel.run (us := us) (t := (body, term)) (s := .skip) (k := k) (a := a.setDst dst v) (m := m) (env := env)
    (by rw [Lc.Act.setDst_fn]; exact h1) (by rw [Lc.Act.setDst_fn, Lc.Act.setDst_slots]; exact SI.skip h2)
    (by rw [Lc.Act.setDst_fn]; exact h3) hs
  exact h

theorem notPending' {stk stk'} (h : StackR stk stk')
    (hn : ∀ f args hist rt dst k a stk₀, stk' ≠ .pending f args hist rt dst k a :: stk₀) :
    ∀ f args hist rt dst body term a stk₀, stk ≠ .pending f args hist rt dst body term a :: stk₀ := by
  rintro f args hist rt dst body term a stk₀ rfl
  cases h with
  | cons hf _ => cases hf; exact hn _ _ _ _ _ _ _ _ rfl

theorem retShape {stk stk'} (hs : StackR stk stk') {r : Option AbiVal} :
    Cfg.RetShape stk r ↔ Lc.RetShape stk' r := by
  match r with
  | some (.unread ..) => cases hs <;> exact Iff.rfl
  | none | some (.mk ..) | some (.sse ..) | some (.agg ..) =>
    cases hs with
    | nil => exact Iff.rfl
    | cons hf _ => cases hf <;> exact Iff.rfl

theorem callInShape {m : Mem} {fa : Nat} {args : List AbiVal} :
    Cfg.CallInShape (us.map linearise) m fa args ↔ Lc.CallInShape us m fa args := by
  unfold Cfg.CallInShape Lc.CallInShape
  constructor
  · rintro (hn | ⟨u, fn, h1, h2⟩)
    · exact .inl fun ⟨u, lf, h'⟩ => hn ⟨u, _, callInTarget_iff.2 ⟨lf, rfl, h'⟩⟩
    · obtain ⟨lf, rfl, h1'⟩ := callInTarget_iff.1 h1
      exact .inr ⟨u, lf, h1', h2⟩
  · rintro (hn | ⟨u, lf, h1, h2⟩)
    · exact .inl fun ⟨u, fn, h'⟩ => by obtain ⟨lf, -, h''⟩ := callInTarget_iff.1 h'; exact hn ⟨u, lf, h''⟩
    · exact .inr ⟨u, _, callInTarget_iff.2 ⟨lf, rfl, h1⟩, h2⟩

theorem envViolation {lg stk stk' m ev} (hs : StackR stk stk')
    (h : Cfg.EnvViolation (us.map linearise) E lg stk m ev) : Lc.EnvViolation us E lg stk' m ev := by
  cases ev with
  | extRet r ops =>
    obtain ⟨hsh, h⟩ := h
    refine ⟨(retShape hs).1 hsh, ?_⟩
    rcases h with h | ⟨m₁, hm, h | h | ⟨f, args, hist, rt, dst, body, term, a, stk₀, rfl, h2⟩ | h⟩
    · exact .inl h
    · exact .inr ⟨m₁, hm, .inl (notPending hs h)⟩
    · exact .inr ⟨m₁, hm, .inr (.inl fun h' => h ((contractOK_iff hs).2 h'))⟩
    · cases hs with
      | cons hf hs' =>
        cases hf with
        | pending => exact .inr ⟨m₁, hm, .inr (.inr (.inl ⟨_, _, _, _, _, _, _, _, rfl, h2⟩))⟩
    · exact .inr ⟨m₁, hm, .inr (.inr (.inr h))⟩
  | callIn f args ops =>
    rcases h with ⟨hsh, h⟩ | ⟨m₁, hm, hsh, h | h | ⟨u, fn, h1, h3⟩ | h⟩
    · exact .inl ⟨callInShape.1 hsh, h⟩
    · exact .inr ⟨m₁, hm, callInShape.1 hsh, .inl fun h' => h ((contractOK_iff hs).2 h')⟩
    · exact .inr ⟨m₁, hm, callInShape.1 hsh, .inr (.inl fun ⟨u, lf, h'⟩ => h ⟨u, _, callInTarget_iff.2 ⟨lf, rfl, h'⟩⟩)⟩
    · obtain ⟨lf, rfl, h1'⟩ := callInTarget_iff.1 h1
      exact .inr ⟨m₁, hm, callInShape.1 hsh, .inr (.inr (.inl ⟨u, lf, h1', h3⟩))⟩
    · exact .inr ⟨m₁, hm, callInShape.1 hsh, .inr (.inr (.inr h))⟩
  | exit s ops =>
    rcases h with h | ⟨m₁, hm, h⟩
    · exact .inl h
    · exact .inr ⟨m₁, hm, fun h' => h ((contractOK_iff hs).2 h')⟩
  | abort ops =>
    rcases h with h | ⟨m₁, hm, h⟩
    · exact .inl h
    · exact .inr ⟨m₁, hm, fun h' => h ((contractOK_iff hs).2 h')⟩
  | envStep ops =>
    rcases h with h | ⟨m₁, hm, h | h⟩
    · exact .inl h
    · exact .inr ⟨m₁, hm, .inl (notPending hs h)⟩
    · exact .inr ⟨m₁, hm, .inr fun h' => h ((contractOK_iff hs).2 h')⟩
  | extCall => exact h.elim
  | retOut => exact h.elim
  | vol => exact h.elim
  | volRMW => exact h.elim
  | asm => exact h.elim
  | asmRet => exact h.elim
  | asmStep => exact h.elim
  | callInUncovered => exact h.elim
  | forbidden => exact h.elim

theorem envViolation' {lg stk stk' m ev} (hs : StackR stk stk')
    (h : Lc.EnvViolation us E lg stk' m ev) : Cfg.EnvViolation (us.map linearise) E lg stk m ev := by
  cases ev with
  | extRet r ops =>
    obtain ⟨hsh, h⟩ := h
    refine ⟨(retShape hs).2 hsh, ?_⟩
    rcases h with h | ⟨m₁, hm, h | h | ⟨f, args, hist, rt, dst, k, a, stk₀, rfl, h2⟩ | h⟩
    · exact .inl h
    · exact .inr ⟨m₁, hm, .inl (notPending' hs h)⟩
    · exact .inr ⟨m₁, hm, .inr (.inl fun h' => h ((contractOK_iff hs).1 h'))⟩
    · cases hs with
      | cons hf hs' =>
        cases hf with
        | pending => exact .inr ⟨m₁, hm, .inr (.inr (.inl ⟨_, _, _, _, _, _, _, _, _, rfl, h2⟩))⟩
    · exact .inr ⟨m₁, hm, .inr (.inr (.inr h))⟩
  | callIn f args ops =>
    rcases h with ⟨hsh, h⟩ | ⟨m₁, hm, hsh, h | h | ⟨u, lf, h1, h3⟩ | h⟩
    · exact .inl ⟨callInShape.2 hsh, h⟩
    · exact .inr ⟨m₁, hm, callInShape.2 hsh, .inl fun h' => h ((contractOK_iff hs).1 h')⟩
    · exact .inr ⟨m₁, hm, callInShape.2 hsh, .inr (.inl fun ⟨u, fn, h'⟩ => by
        obtain ⟨lf, -, h''⟩ := callInTarget_iff.1 h'; exact h ⟨u, lf, h''⟩)⟩
    · exact .inr ⟨m₁, hm, callInShape.2 hsh, .inr (.inr (.inl ⟨u, _, callInTarget_iff.2 ⟨lf, rfl, h1⟩, h3⟩))⟩
    · exact .inr ⟨m₁, hm, callInShape.2 hsh, .inr (.inr (.inr h))⟩
  | exit s ops =>
    rcases h with h | ⟨m₁, hm, h⟩
    · exact .inl h
    · exact .inr ⟨m₁, hm, fun h' => h ((contractOK_iff hs).1 h')⟩
  | abort ops =>
    rcases h with h | ⟨m₁, hm, h⟩
    · exact .inl h
    · exact .inr ⟨m₁, hm, fun h' => h ((contractOK_iff hs).1 h')⟩
  | envStep ops =>
    rcases h with h | ⟨m₁, hm, h | h⟩
    · exact .inl h
    · exact .inr ⟨m₁, hm, .inl (notPending' hs h)⟩
    · exact .inr ⟨m₁, hm, .inr fun h' => h ((contractOK_iff hs).1 h')⟩
  | extCall => exact h.elim
  | retOut => exact h.elim
  | vol => exact h.elim
  | volRMW => exact h.elim
  | asm => exact h.elim
  | asmRet => exact h.elim
  | asmStep => exact h.elim
  | callInUncovered => exact h.elim
  | forbidden => exact h.elim

/-! ### Calls -/

/-- The `Cfg` call of a linearised activation is the `Lc` call. -/
theorem callStep_cfg (hok : ∀ U ∈ us, Lc.Ok U) {a : Lc.Act} {k : Lc.Cont} {dst f sig args body term env}
    {stk : List Cfg.Frame} {stk' : List Lc.Frame} {m lg l c}
    (hck : a.fn.check = true) (hk : KI a.fn.body (lineariseFunc a.fn) a.slots env k (body, term))
    (hsuf : Suffix (lineariseFunc a.fn) (body, term)) (hs : StackR stk stk')
    (h : Cfg.CallStep instrSem (us.map linearise) lg (cact a k.scopes) dst f sig args body term stk m l c) :
    ∃ i s', Rel us i c s' ∧ Lc.CallStep us lg a k stk' m (.call dst f sig args) l s' := by
  cases h with
  | @internal p vs b blk u sym fn σ m' bs eb h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 =>
    rw [ctx_cact] at h1 h2
    rw [funcIn_linearise, Option.map_eq_some_iff] at h7
    obtain ⟨lf, h7, rfl⟩ := h7
    have hlf := check_of_funcIn hok h7
    obtain ⟨hl, -, hentry, hbuilt⟩ := lineariseFunc_spec hlf
    rw [hentry] at h11; cases h11
    have hr := Rel.run (us := us) (t := (go lf.body [] ([], .ret none []) ⟨firstLabel lf.body, []⟩).1) (s := lf.body) (k := .scope bs .stop)
      (a := { Lc.Act.start u lf with slots := σ }) (stk := .internal dst body term (cact a k.scopes) :: stk)
      (stk' := .internal dst k a :: stk') (m := m') (env := []) hlf
      ⟨_, _, .top (bindParams_slots (bindParams_iff.1 h10) (params_nodup hlf)), stmtOK_body hlf, hbuilt, rfl⟩
      (Suffix.blk hentry) (.cons (.internal hck hk hsuf) hs)
    have hc : cact { Lc.Act.start u lf with slots := σ } (Lc.Cont.scope bs .stop).scopes =
        Cfg.Act.start u (lineariseFunc lf) σ bs := by simp [cact, Cfg.Act.start, Lc.Act.start, Lc.Cont.scopes]
    rw [hc] at hr
    exact ⟨_, _, hr, .internal h1 h2 ⟨_, blk, rfl, h3, h4, h5, h6⟩ h7 h8 h9 (bindParams_iff.1 h10)⟩
  | @external p vs b blk sym m₁ abis m₂ _ _ h1 h2 h3 h4 h5 h6 hx h8 h9 h10 h11 =>
    rw [ctx_cact] at h1 h2
    rw [decls_linearise] at hx
    exact ⟨_, _, .wait (.cons (.pending hck hk hsuf) hs), .external h1 h2 ⟨p, blk, rfl, h3, h4, h5, h6⟩ hx h8 h9 h10 h11⟩
  | @placeRefused p vs b blk sym m₁ abis m₂ h1 h2 h3 h4 h5 h6 hx h8 h9 h10 h11 =>
    rw [ctx_cact] at h1 h2
    rw [decls_linearise] at hx
    exact ⟨_, _, .refused, .placeRefused h1 h2 ⟨p, blk, rfl, h3, h4, h5, h6⟩ hx h8 h9 h10 h11⟩

end VerifiedCC.Compile.Linearise

namespace VerifiedCC.Compile.Linearise

open VerifiedCC.IR VerifiedCC.C VerifiedCC.Sem

variable {us : List Lc.Unit} {E : EnvSpec} {B : Lc.Stmt}

/-- The `Lc` call of an activation is a `Cfg` call of its linearisation. -/
theorem callStep_lc (hok : ∀ U ∈ us, Lc.Ok U) {a : Lc.Act} {k : Lc.Cont} {dst f sig args body term}
    {stk : List Cfg.Frame} {stk' : List Lc.Frame} {m lg l s'}
    (h : Lc.CallStep us lg a k stk' m (.call dst f sig args) l s') :
    ∃ c, Cfg.CallStep instrSem (us.map linearise) lg (cact a k.scopes) dst f sig args body term stk m l c := by
  cases h with
  | internal h1 h2 h3 h4 h5 h6 h7 =>
    obtain ⟨p, blk, rfl, h3a, h3b, h3c, h3d⟩ := h3
    obtain ⟨-, -, hentry, -⟩ := lineariseFunc_spec (check_of_funcIn hok h4)
    rw [← ctx_cact us a k.scopes] at h1 h2
    exact ⟨_, .internal h1 h2 h3a h3b h3c h3d (by rw [funcIn_linearise, h4]; rfl) h5 h6 (bindParams_iff.2 h7) hentry⟩
  | external h1 h2 h3 hx h5 h6 h7 h8 =>
    obtain ⟨p, blk, rfl, h3a, h3b, h3c, h3d⟩ := h3
    rw [← ctx_cact us a k.scopes] at h1 h2
    exact ⟨_, .external h1 h2 h3a h3b h3c h3d (by rw [decls_linearise]; exact hx) h5 h6 h7 h8⟩
  | placeRefused h1 h2 h3 hx h5 h6 h7 h8 =>
    obtain ⟨p, blk, rfl, h3a, h3b, h3c, h3d⟩ := h3
    rw [← ctx_cact us a k.scopes] at h1 h2
    exact ⟨_, .placeRefused h1 h2 h3a h3b h3c h3d (by rw [decls_linearise]; exact hx) h5 h6 h7 h8⟩

theorem not_toAbi_undef {m t m' x} : ¬ Cfg.ToAbi m t .undef m' x := by
  intro h; cases h

/-- What a return needs of the `Lc` state `X`: for the value the `Cfg`
code returns, `X` reaches silently the return of that value, with
memories that agree once the activation's instances are freed. -/
def RetOK (us : List Lc.Unit) (E : EnvSpec) (X : Lc.State) (lg : List Event) (a : Lc.Act) (stk' : List Lc.Frame)
    (m : Mem) (live : List BlockId) (v : Val) : Prop :=
  ∃ kk mm, Star (Lc.lts us E) (X, lg) [] (.ret v kk a stk' mm, lg) ∧ mm.freeAll kk.scopes = m.freeAll live ∧
    (∀ m₁ x, Cfg.ToAbiRet m a.fn.sig.ret v m₁ x → ∃ m₁', Cfg.ToAbiRet mm a.fn.sig.ret v m₁' x ∧
      m₁'.freeAll kk.scopes = m₁.freeAll live) ∧
    (∀ m₁' x, Cfg.ToAbiRet mm a.fn.sig.ret v m₁' x → ∃ m₁, Cfg.ToAbiRet m a.fn.sig.ret v m₁ x ∧
      m₁'.freeAll kk.scopes = m₁.freeAll live)

theorem step_ret {X : Lc.State} {lg : List Event} {a : Lc.Act} {stk : List Cfg.Frame} {stk' : List Lc.Frame}
    {m : Mem} {live : List BlockId} {r : Option AExpr} {i : Nat}
    (hX : ∀ v, Cfg.retVal instrSem (us.map linearise) (cact a live) r = some v → RetOK us E X lg a stk' m live v)
    (hXn : Cfg.retVal instrSem (us.map linearise) (cact a live) r = none → SilentBad (Lc.lts us E) (X, lg))
    (hs : StackR stk stk') {l c}
    (h : Cfg.Step instrSem (us.map linearise) E lg (.run [] (.ret r []) (cact a live) stk m) l c) :
    Goal us E i X lg l c := by
  cases h with
  | retInternal hv hni =>
    obtain ⟨kk, mm, hst, hf, -, -⟩ := hX _ hv
    cases hs with
    | cons hf' hs' =>
      cases hf' with
      | internal h1 h2 h3 =>
        refine Goal.pre_star hst (Goal.step (rel_resume h1 h2 h3 hs') ?_)
        show Lc.Step us E _ _ none (.stmt .skip _ _ _ (m.freeAll live))
        rw [← hf]; exact .retInternal hni
  | retIndetUB hv hi =>
    obtain ⟨kk, mm, hst, -, -, -⟩ := hX _ hv
    cases hs with
    | cons hf' hs' =>
      cases hf' with
      | internal => exact Goal.pre_star hst (Goal.bad (.retIndetUB hi))
  | retOut hn hv hT hE hrs hsn =>
    obtain ⟨kk, mm, hst, -, hA, -⟩ := hX _ hv
    obtain ⟨m₁', hT', hf⟩ := hA _ _ hT
    refine Goal.pre_star hst (Goal.step (.wait (recordEv_rel hs)) ?_)
    exact .retOut (notInternal hs hn) hT' (by rw [hf]; exact hE) hrs hsn
  | retOutRefused hn hv hT hE hno =>
    obtain ⟨kk, mm, hst, -, hA, -⟩ := hX _ hv
    obtain ⟨m₁', hT', hf⟩ := hA _ _ hT
    refine Goal.pre_star hst (Goal.step .refused ?_)
    exact .retOutRefused (notInternal hs hn) hT' (by rw [hf]; exact hE) hno
  | retOutUB hn hv hno =>
    obtain ⟨kk, mm, hst, -, -, hB⟩ := hX _ hv
    refine Goal.pre_star hst (Goal.bad (.retOutUB (notInternal hs hn) ?_))
    rintro ⟨m₁', x, hT'⟩
    obtain ⟨m₁, hT, -⟩ := hB _ _ hT'
    exact hno ⟨m₁, x, hT⟩
  | retUB hv => exact .inl ⟨hXn hv, .inl rfl⟩

end VerifiedCC.Compile.Linearise

namespace VerifiedCC.Compile.Linearise

open VerifiedCC.IR VerifiedCC.C VerifiedCC.Sem

variable {us : List Lc.Unit} {E : EnvSpec} {B : Lc.Stmt}

theorem ite_isNone {α β : Type} (o : Option α) (x y : β) : (if o = none then x else y) = (if o.isNone then x else y) := by
  cases o <;> rfl

theorem retVal_none (a : Lc.Act) (live : List BlockId) :
    Cfg.retVal instrSem (us.map linearise) (cact a live) none = some .void := rfl

theorem retVal_some (a : Lc.Act) (live : List BlockId) (e : AExpr) :
    Cfg.retVal instrSem (us.map linearise) (cact a live) (some e) = e.2.eval (a.ctx us) a.temps := by
  simp only [Cfg.retVal]; rw [ctx_cact]; rfl

theorem retOK_explicit (a : Lc.Act) (k : Lc.Cont) (stk' : List Lc.Frame) (m : Mem) (r : Option AExpr)
    (lg : List Event) :
    (∀ v, Cfg.retVal instrSem (us.map linearise) (cact a k.scopes) r = some v →
      RetOK us E (.stmt (.ret r) k a stk' m) lg a stk' m k.scopes v) ∧
    (Cfg.retVal instrSem (us.map linearise) (cact a k.scopes) r = none →
      SilentBad (Lc.lts us E) (.stmt (.ret r) k a stk' m, lg)) := by
  have hT : ∀ v, Lc.Step us E lg (.stmt (.ret r) k a stk' m) none (.ret v k a stk' m) →
      RetOK us E (.stmt (.ret r) k a stk' m) lg a stk' m k.scopes v := fun v h =>
    ⟨k, m, Star.single (l := none) (lcSilent h), rfl, fun m₁ x h => ⟨m₁, h, rfl⟩, fun m₁ x h => ⟨m₁, h, rfl⟩⟩
  cases r with
  | none =>
    refine ⟨fun v hv => hT v ?_, fun hv => by rw [retVal_none] at hv; cases hv⟩
    rw [retVal_none] at hv; cases hv; exact .retNone
  | some e =>
    refine ⟨fun v hv => hT v (.retSome (by rw [← retVal_some a k.scopes]; exact hv)), fun hv => ?_⟩
    exact ⟨_, Star.single (l := none) (lcSilent (.retSomeUB (by rw [← retVal_some a k.scopes]; exact hv))), .inl trivial⟩

theorem not_toAbi_void {m t m' x} : ¬ Cfg.ToAbi m t .void m' x := by
  intro h; cases h

/-- Returning no value converts to the same ABI value from any memory,
and leaves the memory alone. -/
theorem toAbiRet_void {m m' : Mem} {rt m₁ x} (h : Cfg.ToAbiRet m rt .void m₁ x) :
    m₁ = m ∧ Cfg.ToAbiRet m' rt .void m' x := by
  cases h with
  | void => exact ⟨rfl, .void⟩
  | val h => exact absurd h not_toAbi_void
  | missing h => exact ⟨rfl, .missing h⟩
  | missingFlt => exact ⟨rfl, .missingFlt⟩

theorem retOK_top (a : Lc.Act) (bs : List BlockId) (stk' : List Lc.Frame) (m : Mem) (lg : List Event) (v : Val)
    (hv : Cfg.retVal instrSem (us.map linearise) (cact a (Lc.Cont.scope bs .stop).scopes) none = some v) :
    RetOK us E (.stmt .skip (.scope bs .stop) a stk' m) lg a stk' m (Lc.Cont.scope bs .stop).scopes v := by
  rw [retVal_none] at hv; cases hv
  have hs : Star (Lc.lts us E) (.stmt .skip (.scope bs .stop) a stk' m, lg) []
      (.ret .void .stop a stk' (m.freeAll bs), lg) :=
    Star.step (l := none) (lcSilent Lc.Step.skipScope) (Star.single (l := none) (lcSilent Lc.Step.skipStop))
  have hsc : (Lc.Cont.scope bs .stop).scopes = bs := by simp [Lc.Cont.scopes]
  refine ⟨.stop, m.freeAll bs, hs, by rw [hsc]; rfl, fun m₁ x h => ?_, fun m₁ x h => ?_⟩
  · obtain ⟨rfl, h'⟩ := toAbiRet_void (m' := m.freeAll bs) h
    exact ⟨_, h', by rw [hsc]; rfl⟩
  · obtain ⟨rfl, h'⟩ := toAbiRet_void (m' := m) h
    exact ⟨_, h', by rw [hsc]; rfl⟩

/-- A `goto` whose code is a bare jump leaves and enters no scope: `Lc`
jumps to its label's statement, then steps into it. -/
theorem goto_bare {a : Lc.Act} (hck : a.fn.check = true) (hinj : SlotsInj a.slots) (stk : List Lc.Frame) (m : Mem)
    (lg : List Event) {env k kt st l' path l blk}
    (hk : KI a.fn.body (lineariseFunc a.fn) a.slots env k kt)
    (hs : StmtOK a.fn.body (lineariseFunc a.fn) env (.goto l' path))
    (ht : (go (.goto l' path) env kt st).1 = ([], goto l)) (hblk : (lineariseFunc a.fn).block l = some blk) :
    ∃ s₂ k₂ env₂, SI a.fn.body (lineariseFunc a.fn) a.slots env₂ s₂ k₂ (blk.body, blk.term) ∧ k₂.scopes = k.scopes ∧
      Plus (Lc.lts us E) (.stmt (.goto l' path) k a stk m, lg) [] (.stmt s₂ k₂ a stk m, lg) := by
  obtain ⟨hl, -, -, -⟩ := lineariseFunc_spec hck
  obtain ⟨fs₀, t, K, rest, hseek, hkp, -, hlab, hrest, -, -, -, hent, -, herase, hiff⟩ := goto_spec hck hinj hk hs
  simp only [go, Prod.mk.injEq, List.append_eq_nil_iff] at ht
  obtain ⟨⟨hf, ha⟩, hg⟩ := ht
  have hll : l' = l := by simpa [goto] using hg
  subst hll
  have hall := hiff.1 (freeOf_nil.1 hf)
  have hrs : Lc.PathFrame.scopes rest = [] := by rw [hrest]; simpa [allocs] using ha
  have hA : Allocs a.fn.slots (a.fn.tables.declTy a.unit) a.slots m (Lc.PathFrame.scopes rest) a.slots m [] := by rw [hrs]; exact .nil
  obtain ⟨k', hE, hk'⟩ := allocs_enter (k := K) hA
  obtain ⟨env', hsi⟩ := hent _ m _ _ hE
  obtain ⟨b, env₂, h1, h2⟩ := label_step (us := us) (E := E) hl hsi hlab hblk
  have hkK : k.scopes = K.scopes := by
    have := herase
    rw [List.filter_eq_nil_iff.2 fun b hb => by simpa using hall b hb] at this
    simpa [Cfg.eraseEach] using this
  refine ⟨b, k', env₂, h1, by rw [hk', List.nil_append, hkK], ?_⟩
  exact plus_cons (lcSilent (.gotoS hseek hkp hall hE)) (Star.single (l := none) (lcSilent (h2 _ stk m lg)))

/-- A `Cfg` jump: `Lc` catches up. -/
theorem step_jump {a : Lc.Act} (hck : a.fn.check = true) (hinj : SlotsInj a.slots) {s k stk stk' m env l lg}
    (hsi : SI a.fn.body (lineariseFunc a.fn) a.slots env s k ([], goto l)) (hstk : StackR stk stk') {lb c}
    (h : Cfg.Step instrSem (us.map linearise) E lg (.run [] (goto l) (cact a k.scopes) stk m) lb c) :
    Goal us E 1 (.stmt s k a stk' m) lg lb c := by
  obtain ⟨hl, -, -, -⟩ := lineariseFunc_spec hck
  cases h with
  | @jump _ _ _ _ blk _ htake =>
    obtain ⟨hblk, vs, hev, -, rfl⟩ := htake
    simp only [Cfg.evalList, List.mapM_nil, Option.pure_def, Option.some.injEq] at hev
    subst hev
    obtain ⟨s₂, k₂, env₂, h1, h2, h3⟩ := catchup (us := us) (E := E) hl a stk' m lg
      (goto_bare hck hinj stk' m lg) (msize s k + 1) (Nat.lt_succ_self _) hsi hblk
    have hc : (cact a k.scopes).enter blk [] = cact a k₂.scopes := by
      simp [Cfg.Act.enter, Cfg.Temps.setAll, cact, h2]
    rw [hc]
    have hr := Rel.run (us := us) (t := (blk.body, blk.term)) (stk := stk) (m := m) hck h1 (Suffix.blk hblk) hstk
    rcases h3 with h3 | ⟨hj, rfl, rfl, rfl⟩
    · exact .inr ⟨_, _, hr, .inl (by simpa using h3)⟩
    · exact .inr ⟨_, _, hr, .inr ⟨by simp only [Option.toList, List.append_nil]; exact .refl _,
        by rw [hj]; exact Nat.zero_lt_one⟩⟩
  | edgeUB hev => simp [Cfg.evalList] at hev

/-- Arriving at a block that a label runs. -/
theorem arrive {F : Cfg.Func} (hl : Labels F) {a : Lc.Act} {stk' m s k env t₀ l blk} (lg : List Event)
    (hgo : ∀ {env k kt st l' path l blk}, KI B F a.slots env k kt → StmtOK B F env (.goto l' path) →
      (go (.goto l' path) env kt st).1 = ([], goto l) → F.block l = some blk →
      ∃ s₂ k₂ env₂, SI B F a.slots env₂ s₂ k₂ (blk.body, blk.term) ∧ k₂.scopes = k.scopes ∧
        Plus (Lc.lts us E) (.stmt (.goto l' path) k a stk' m, lg) [] (.stmt s₂ k₂ a stk' m, lg))
    (hsi : SI B F a.slots env s k t₀) (hr : Runs F l t₀) (hblk : F.block l = some blk) :
    ∃ s₂ k₂ env₂, SI B F a.slots env₂ s₂ k₂ (blk.body, blk.term) ∧ k₂.scopes = k.scopes ∧
      Star (Lc.lts us E) (.stmt s k a stk' m, lg) [] (.stmt s₂ k₂ a stk' m, lg) := by
  rcases hr with rfl | ⟨hb, -⟩
  · obtain ⟨s₂, k₂, env₂, h1, h2, h3⟩ := catchup (us := us) (E := E) hl a stk' m lg hgo (msize s k + 1)
      (Nat.lt_succ_self _) hsi hblk
    rcases h3 with h3 | ⟨-, rfl, rfl, -⟩
    · exact ⟨s₂, k₂, env₂, h1, h2, h3.star⟩
    · exact ⟨_, _, env₂, h1, h2, .refl _⟩
  · rw [hb] at hblk; cases hblk
    exact ⟨s, k, env, hsi, rfl, .refl _⟩

end VerifiedCC.Compile.Linearise

namespace VerifiedCC.Compile.Linearise

open VerifiedCC.IR VerifiedCC.C VerifiedCC.Sem

variable {us : List Lc.Unit} {E : EnvSpec} {B : Lc.Stmt}

/-! ### Jumps -/

theorem lookup_mem {β : Type} : ∀ {xs : List (Label × β)} {l : Label} {b : β}, xs.lookup l = some b → (l, b) ∈ xs
  | [], _, _, h => by simp [List.lookup] at h
  | (k, v) :: xs, l, b, h => by
    by_cases hk : l = k
    · subst hk; simp [List.lookup] at h; subst h; exact List.mem_cons_self ..
    · have hb' : (l == k) = false := by simpa using hk
      simp only [List.lookup, hb'] at h
      exact List.mem_cons_of_mem _ (lookup_mem h)

theorem mem_scopes_of {fs : List Lc.PathFrame} {ss : List SlotId} (h : Lc.PathFrame.scope ss ∈ fs) :
    ss ∈ Lc.PathFrame.scopes fs := by
  induction fs with
  | nil => cases h
  | cons f fs ih =>
    rcases List.mem_cons.1 h with rfl | h'
    · simp [Lc.PathFrame.scopes]
    · cases f <;> simp [Lc.PathFrame.scopes, ih h']

/-- The end of a jump: `Lc` enters the frames and steps into the
target's statement, which its label's block implements. -/
theorem enter_arrive {a : Lc.Act} (hck : a.fn.check = true) {s k fs K t l σ₁ m m₁ L stk stk' lg blk}
    (hj : JumpStep us a s k fs K t) (hl : t.labelId = some l)
    (hA : Allocs a.fn.slots (a.fn.tables.declTy a.unit) a.slots m (Lc.PathFrame.scopes fs) σ₁ m₁ L)
    (hent : ∀ a' m' k', Lc.Enter a m fs K a' m' k' →
      ∃ env', SI a.fn.body (lineariseFunc a.fn) a'.slots env' t k' ([], goto l))
    (hblk : (lineariseFunc a.fn).block l = some blk) (hstk : StackR stk stk') {i : Nat} :
    Goal us E i (.stmt s k a stk' m) lg none
      (.run blk.body blk.term (cact { a with slots := σ₁ } (L ++ K.scopes)) stk m₁) := by
  obtain ⟨hlb, -, -, -⟩ := lineariseFunc_spec hck
  obtain ⟨k', hE, hk'⟩ := allocs_enter (k := K) hA
  obtain ⟨env', hsi⟩ := hent _ _ _ hE
  obtain ⟨b, env₂, h1, h2⟩ := label_step (us := us) (E := E) hlb hsi hl hblk
  have hstep : Lc.Step us E lg (.stmt s k a stk' m) none (.stmt t k' { a with slots := σ₁ } stk' m₁) := by
    rcases hj with ⟨l', path, fs₀, rfl, hseek, hkp, hall⟩ | ⟨w, sg, e, body, n, rfl, hev, hsel, rfl⟩
    · exact .gotoS hseek hkp hall hE
    · exact .switchV hev hsel hE
  have hr := Rel.run (us := us) (a := { a with slots := σ₁ }) (k := k') (t := (blk.body, blk.term)) (stk := stk)
    (m := m₁) hck h1 (Suffix.blk hblk) hstk
  rw [hk'] at hr
  exact .inr ⟨_, _, hr, .inl (by
    simpa using plus_cons (lcSilent hstep) (Star.single (l := none) (lcSilent (h2 _ stk' m₁ lg))))⟩

/-- **A step of a jump in progress** (`Rel.enter`): an allocation of a
scope it enters, or the jump to the target's label. -/
theorem step_enter {s k a stk stk' m fs K t l} {done rs : List (List SlotId)} {σ₁ : Slots} {m₁ : Mem}
    {L : List BlockId} {Ys : List SlotId} (hck : a.fn.check = true)
    (hj : JumpStep us a s k fs K t) (hl : t.labelId = some l) (hfs : Lc.PathFrame.scopes fs = done ++ rs)
    (hA : Allocs a.fn.slots (a.fn.tables.declTy a.unit) a.slots m done σ₁ m₁ L)
    (hent : ∀ a' m' k', Lc.Enter a m fs K a' m' k' →
      ∃ env', SI a.fn.body (lineariseFunc a.fn) a'.slots env' t k' ([], goto l))
    (hsuf : Suffix (lineariseFunc a.fn) (allocs rs, goto l)) (hstk : StackR stk stk') (hkK : k.scopes = K.scopes)
    (hY : (L ++ K.scopes).map some = Ys.map σ₁) (hnd : rs.flatten.Nodup) (hout : ∀ x ∈ rs.flatten, x ∉ Ys)
    {lg lb c}
    (h : Cfg.Step instrSem (us.map linearise) E lg
      (.run (allocs rs) (goto l) (cact { a with slots := σ₁ } (L ++ K.scopes)) stk m₁) lb c) :
    Goal us E (rs.length + 1) (.stmt s k a stk' m) lg lb c := by
  cases rs with
  | nil =>
    cases h with
    | @jump _ _ _ _ blk _ htake =>
      obtain ⟨hblk, vs, hev, -, rfl⟩ := htake
      simp only [Cfg.evalList, List.mapM_nil, Option.pure_def, Option.some.injEq] at hev
      subst hev
      have hc : (cact { a with slots := σ₁ } (L ++ K.scopes)).enter blk [] =
          cact { a with slots := σ₁ } (L ++ K.scopes) := by
        simp [Cfg.Act.enter, Cfg.Temps.setAll, cact]
      rw [hc]
      rw [List.append_nil] at hfs
      exact enter_arrive hck hj hl (hfs ▸ hA) hent hblk hstk
    | edgeUB hev => simp [Cfg.evalList] at hev
  | cons r rs =>
    have hnd' := hnd; simp only [List.flatten_cons] at hnd'
    obtain ⟨hrn, hrsn, hrd⟩ := List.nodup_append.1 hnd'
    cases h with
    | @alloc _ _ _ _ _ _ σ₂ m₂ bs hA' =>
      have hA'' := allocSlots_iff.1 hA'
      obtain ⟨hm, ho⟩ := allocSlots_slots hA'' hrn
      have hY' : ((bs ++ L) ++ K.scopes).map some = (r ++ Ys).map σ₂ := by
        rw [List.append_assoc, List.map_append, hY, List.map_append, hm]
        congr 1
        exact (List.map_congr_left fun x hx => ho x fun hr => hout x (by simp [hr]) hx).symm
      have hout' : ∀ x ∈ rs.flatten, x ∉ r ++ Ys := by
        intro x hx hx'
        rcases List.mem_append.1 hx' with h | h
        · exact hrd x h x hx rfl
        · exact hout x (by simp only [List.flatten_cons]; exact List.mem_append_right _ hx) h
      have hr := Rel.enter (us := us) (done := done ++ [r]) (rs := rs) (Ys := r ++ Ys) hck hj hl
        (by rw [hfs]; simp) (hA.snoc hA'') hent hsuf.tail hstk hkK hY' hrsn hout'
      show Goal us E _ _ lg none (.run (allocs rs) (goto l) (cact { a with slots := σ₂ } (bs ++ (L ++ K.scopes))) stk m₂)
      rw [← List.append_assoc]
      exact .inr ⟨_, _, hr, .inr ⟨by simpa using Star.refl _, by simp⟩⟩
    | allocUB hd hno =>
      refine Goal.bad ?_
      have hps : Lc.PathSized a fs := by
        intro ss hss x hx
        have hm := mem_scopes_of hss
        rw [hfs] at hm
        rcases List.mem_append.1 hm with hm | hm
        · exact Allocs.declared hA ss hm x hx
        · rcases List.mem_cons.1 hm with rfl | hm
          · exact hd x hx
          · obtain ⟨lb, blk, pre, hb, hbody, -⟩ := hsuf
            obtain ⟨-, hF, -, -⟩ := lineariseFunc_spec hck
            have := hF.slots lb blk (lookup_mem hb) (.alloc ss) (by rw [hbody]; simp [allocs, hm]) x hx
            exact slotDecl_of_mem this
      have hnoE : ¬ ∃ a' m' k', Lc.Enter a m fs K a' m' k' := by
        rintro ⟨a', m', k', hE⟩
        obtain ⟨L', hA2, -, -⟩ := enter_allocs hE
        rw [hfs] at hA2
        obtain ⟨σa, ma, La, Lb, h1, h2, -⟩ := Allocs.split hA2
        obtain ⟨rfl, rfl, rfl⟩ := allocs_det hA h1
        cases h2 with
        | cons ha _ => exact hno ⟨_, _, _, allocSlots_iff.2 ha⟩
      rcases hj with ⟨l', path, fs₀, rfl, hseek, hkp, hall⟩ | ⟨w, sg, e, body, n, rfl, hev, hsel, rfl⟩
      · exact .gotoUB hseek hkp hall hps hnoE
      · exact .switchEnterUB hev hsel hps hnoE

/-- A `switch` that goes to the labelled statement `t` of its body,
whose entry code is `enterTail` of its path: the block the code reaches
is the jump in progress, or `t`'s block, which `Lc` reaches. -/
theorem case_target_goal {a : Lc.Act} (hck : a.fn.check = true) {w sg} {e : Expr (.int w sg)} {body : Lc.Stmt}
    {k env kt st stk stk' m n fs t lb blk lg i}
    (hk : KI a.fn.body (lineariseFunc a.fn) a.slots env k kt)
    (hs : StmtOK a.fn.body (lineariseFunc a.fn) env (.switch e body))
    (hbb : Built (lineariseFunc a.fn) (go body (.target (mat kt st).1 :: env) ([], goto (mat kt st).1) (mat kt st).2).2)
    (hev : e.eval (a.ctx us) a.temps = some (.int n)) (hsel : Lc.selectCase n body = some (fs, t))
    (hm : (fs, t) ∈ body.cands false)
    (hr : Runs (lineariseFunc a.fn) lb (enterTail (Lc.PathFrame.scopes fs) (t.labelId.getD 0)))
    (hblk : (lineariseFunc a.fn).block lb = some blk) (hstk : StackR stk stk') (hi : body.scopeCount + 1 < i) :
    Goal us E i (.stmt (.switch e body) k a stk' m) lg none (.run blk.body blk.term (cact a k.scopes) stk m) := by
  obtain ⟨l, hlab, hfnd, hout, hent⟩ := switch_enter hck hk hs hbb hm
  have hj : JumpStep us a (.switch e body) k fs (.block k) t := .inr ⟨w, sg, e, body, n, rfl, hev, hsel, rfl⟩
  rw [hlab] at hr
  simp only [Option.getD] at hr
  rcases hr with h | ⟨hb, -⟩
  · simp only [enterTail, Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    have hl : l = lb := by simpa [goto] using h2
    subst hl
    have hsc : Lc.PathFrame.scopes fs = [] := by simpa [allocs] using h1
    have hA : Allocs a.fn.slots (a.fn.tables.declTy a.unit) a.slots m (Lc.PathFrame.scopes fs) a.slots m [] := by rw [hsc]; exact .nil
    exact enter_arrive (us := us) (E := E) hck hj hlab hA (fun a' m' k' hE => hent a' m m' k' hE) hblk hstk
  · rw [hb] at hblk; cases hblk
    have hr := Rel.enter (us := us) (done := []) (rs := Lc.PathFrame.scopes fs) (L := []) (σ₁ := a.slots) hck hj
      hlab rfl .nil (fun a' m' k' hE => hent a' m m' k' hE) (Suffix.blk hb) hstk rfl hk.scopes_eq hfnd hout
    refine .inr ⟨_, _, hr, .inr ⟨by simpa using Star.refl _, ?_⟩⟩
    have := Lc.mem_cands_scopeCount hm
    dsimp only at this
    omega

/-- A `switch` whose `case` labels do not match `n`: its `default`
label, or after the `switch`. -/
theorem fallback_goal {a : Lc.Act} (hck : a.fn.check = true) (hinj : SlotsInj a.slots) {w sg}
    {e : Expr (.int w sg)} {body : Lc.Stmt} {k env kt st stk stk' m n lb blk lg i}
    (hk : KI a.fn.body (lineariseFunc a.fn) a.slots env k kt)
    (hs : StmtOK a.fn.body (lineariseFunc a.fn) env (.switch e body))
    (hbb : Built (lineariseFunc a.fn) (go body (.target (mat kt st).1 :: env) ([], goto (mat kt st).1) (mat kt st).2).2)
    (hev : e.eval (a.ctx us) a.temps = some (.int n)) (hnone : Lc.seek (.case n) body = none)
    (hr : Runs (lineariseFunc a.fn) lb (switchFallback body (mat kt st).1))
    (hblk : (lineariseFunc a.fn).block lb = some blk) (hstk : StackR stk stk') (hi : body.scopeCount + 1 < i) :
    Goal us E i (.stmt (.switch e body) k a stk' m) lg none (.run blk.body blk.term (cact a k.scopes) stk m) := by
  obtain ⟨hl, -, -, -⟩ := lineariseFunc_spec hck
  unfold switchFallback at hr
  split at hr
  · rename_i fs t hd
    have hsel : Lc.selectCase n body = some (fs, t) := by simp [Lc.selectCase, hnone, hd]
    exact case_target_goal hck hk hs hbb hev hsel (Lc.mem_of_seek hd).1 hr hblk hstk hi
  · rename_i hd
    have hsel : Lc.selectCase n body = none := by simp [Lc.selectCase, hnone, hd]
    rcases hr with h | ⟨-, hj⟩
    · have hl' := goto_inj h
      subst hl'
      obtain ⟨s₂, k₂, env₂, h1, h2, h3⟩ := arrive (us := us) (E := E) hl lg (goto_bare hck hinj stk' m lg)
        (SI.skip hk) (mat_runs hl hbb.go) hblk
      rw [← h2]
      exact .inr ⟨_, _, Rel.run hck h1 (Suffix.blk hblk) hstk,
        .inl (by simpa using plus_cons (lcSilent (.switchSkip hev hsel)) h3)⟩
    · simp [jidx, goto] at hj

/-- **A step of a compare chain** (`Rel.chain`). -/
theorem step_chain {a : Lc.Act} (hck : a.fn.check = true) (hinj : SlotsInj a.slots) {w sg} {e : Expr (.int w sg)}
    {body : Lc.Stmt} {k env kt st stk stk' m pre} {cs : List (List Lc.PathFrame × Lc.Stmt)}
    (hk : KI a.fn.body (lineariseFunc a.fn) a.slots env k kt)
    (hs : StmtOK a.fn.body (lineariseFunc a.fn) env (.switch e body))
    (hbb : Built (lineariseFunc a.fn) (go body (.target (mat kt st).1 :: env) ([], goto (mat kt st).1) (mat kt st).2).2)
    (hbc : Built (lineariseFunc a.fn) (chain (cs.map (caseEntry e)) (switchFallback body (mat kt st).1)
      (go body (.target (mat kt st).1 :: env) ([], goto (mat kt st).1) (mat kt st).2).2).2)
    (hstk : StackR stk stk') (hcc : body.caseCands = pre ++ cs) (hne : cs ≠ [])
    (hpre : ∀ n, e.eval (a.ctx us) a.temps = some (.int n) → ∀ p ∈ pre, (Lc.JumpTo.case n).hits p.2 = false)
    {lg lb c}
    (h : Cfg.Step instrSem (us.map linearise) E lg
      (.run (chain (cs.map (caseEntry e)) (switchFallback body (mat kt st).1)
          (go body (.target (mat kt st).1 :: env) ([], goto (mat kt st).1) (mat kt st).2).2).1.1
        (chain (cs.map (caseEntry e)) (switchFallback body (mat kt st).1)
          (go body (.target (mat kt st).1 :: env) ([], goto (mat kt st).1) (mat kt st).2).2).1.2
        (cact a k.scopes) stk m) lb c) :
    Goal us E (cs.length + body.scopeCount + 2) (.stmt (.switch e body) k a stk' m) lg lb c := by
  obtain ⟨hl, -, -, -⟩ := lineariseFunc_spec hck
  cases cs with
  | nil => exact absurd rfl hne
  | cons p cs' =>
    obtain ⟨fs, t⟩ := p
    have hpc := Lc.mem_caseCands (show (fs, t) ∈ body.caseCands by rw [hcc]; simp)
    have hfits : Lc.caseFits w sg t.caseRange.1 = true ∧ Lc.caseFits w sg t.caseRange.2 = true := by
      have hc := hs.check
      simp only [Lc.Stmt.check, Bool.and_eq_true, List.all_eq_true] at hc
      exact hc.2 (fs, t) (by rw [hcc]; simp)
    generalize hfb : switchFallback body (mat kt st).1 = fb at hbc h
    generalize hst₀ : (go body (.target (mat kt st).1 :: env) ([], goto (mat kt st).1) (mat kt st).2).2 = st₀ at hbc h
    generalize hr : chain (cs'.map (caseEntry e)) fb st₀ = r
    have hcode : chain ((fs, t) :: cs' |>.map (caseEntry e)) fb st₀ =
        (([], .branch (caseTest e t.caseRange.1 t.caseRange.2)
          ⟨(mat (enterTail (Lc.PathFrame.scopes fs) (t.labelId.getD 0)) (mat r.1 r.2).2).1, []⟩
          ⟨(mat r.1 r.2).1, []⟩),
          (mat (enterTail (Lc.PathFrame.scopes fs) (t.labelId.getD 0)) (mat r.1 r.2).2).2) := by
      rw [← hr]; rfl
    rw [hcode] at h hbc
    cases h with
    | @branch _ _ _ _ _ _ _ _ v bb blk a'' hv htr htake =>
      rw [ctx_cact] at hv
      obtain ⟨n, hn⟩ := caseTest_some hv
      replace hn : e.eval (a.ctx us) a.temps = some (.int n) := hn
      have hv' : (caseTest e t.caseRange.1 t.caseRange.2).eval (a.ctx us) a.temps = some v := hv
      rw [caseTest_eval hn hfits.1 hfits.2] at hv'
      cases hv'
      have hhit := Lc.hits_case_iff (n := n) hpc.2
      obtain ⟨hblk, vs, hev, -, rfl⟩ := htake
      have hvs : vs = [] := by cases bb <;> simp [Cfg.evalList] at hev <;> exact hev
      subst hvs
      have hc : (cact a k.scopes).enter blk [] = cact a k.scopes := by simp [Cfg.Act.enter, Cfg.Temps.setAll, cact]
      rw [hc]
      cases hb : (decide (t.caseRange.1 ≤ n) && decide (n ≤ t.caseRange.2))
      · rw [hb] at htr
        simp [C.truth] at htr
        subst htr
        simp only [Bool.false_eq_true, ite_false] at hblk
        have hphit : (Lc.JumpTo.case n).hits t = false := by rw [hhit, hb]
        have hrun : Runs (lineariseFunc a.fn) (mat r.1 r.2).1 r.1 := mat_runs hl hbc.mat
        cases cs' with
        | nil =>
          simp only [List.map_nil, chain] at hr
          subst hr
          have hnone : Lc.seek (.case n) body = none := by
            rw [Lc.seek_case, hcc]
            refine Lc.find?_eq_none_of _ fun y hy => ?_
            rcases List.mem_append.1 hy with hy | hy
            · exact hpre n hn y hy
            · simp at hy; subst hy; exact hphit
          subst hfb hst₀
          exact fallback_goal hck hinj hk hs hbb hn hnone hrun hblk hstk (by simp; omega)
        | cons p' cs'' =>
          obtain ⟨c', tl, fl, hsh⟩ := chain_shape (p' :: cs'' |>.map (caseEntry e)) fb st₀ (by simp)
          rw [hr] at hsh
          rcases hrun with h' | ⟨hbk, -⟩
          · rw [hsh] at h'; cases h'
          · have hblk' : (lineariseFunc a.fn).block (mat r.1 r.2).1 = some blk := hblk
            rw [hbk] at hblk'; cases hblk'
            subst hfb hst₀ hr
            have hrel := Rel.chain (us := us) (m := m) (pre := pre ++ [(fs, t)]) (cs := p' :: cs'') hck hk hs hbb
              hbc.mat.mat (Suffix.blk hbk) hstk (by rw [hcc]; simp) (by simp) (fun n' hn' q hq => by
                rcases List.mem_append.1 hq with hq | hq
                · exact hpre n' hn' q hq
                · simp at hq; subst hq
                  rw [hn] at hn'; cases hn'; exact hphit)
            exact .inr ⟨_, _, hrel, .inr ⟨by simpa using Star.refl _, by simp⟩⟩
      · rw [hb] at htr
        simp [C.truth] at htr
        subst htr
        simp only [ite_true] at hblk
        have hsome : Lc.seek (.case n) body = some (fs, t) := by
          rw [Lc.seek_case, hcc]
          exact Lc.find?_eq_some_of pre cs' (hpre n hn) (by rw [hhit, hb])
        have hsel : Lc.selectCase n body = some (fs, t) := by simp [Lc.selectCase, hsome]
        subst hfb hst₀
        exact case_target_goal hck hk hs hbb hn hsel hpc.1 (mat_runs hl hbc) hblk hstk (by simp; omega)
    | branchUB hno =>
      exact Goal.bad (.switchUB fun n hn => by
        have := hno _ (by rw [ctx_cact]; exact caseTest_eval hn hfits.1 hfits.2)
        simp [C.truth] at this)
    | branchEdgeUB hv htr hev => cases ‹Bool› <;> simp [Cfg.evalList] at hev

end VerifiedCC.Compile.Linearise

namespace VerifiedCC.Compile.Linearise

open VerifiedCC.IR VerifiedCC.C VerifiedCC.Sem

variable {us : List Lc.Unit} {E : EnvSpec} {B : Lc.Stmt}

/-- **A `Cfg` step of running code is matched.** -/
theorem step_run (hok : ∀ U ∈ us, Lc.Ok U) : ∀ (n : Nat) {s : Lc.Stmt} {k : Lc.Cont} {a : Lc.Act}
    {stk : List Cfg.Frame} {stk' : List Lc.Frame} {m : Mem} {env : List Ctl} {t : Tail},
    msize s k < n → a.fn.check = true → SlotsInj a.slots → SI a.fn.body (lineariseFunc a.fn) a.slots env s k t →
    Suffix (lineariseFunc a.fn) t → StackR stk stk' → ∀ {lg l c},
    Cfg.Step instrSem (us.map linearise) E lg (.run t.1 t.2 (cact a k.scopes) stk m) l c →
    Goal us E (jidx t + sidx s) (.stmt s k a stk' m) lg l c
  | 0, _, _, _, _, _, _, _, _, hn, _, _, _, _, _, _, _, _, _ => absurd hn (Nat.not_lt_zero _)
  | n + 1, s, k, a, stk, stk', m, env, t, hn, hck, hinj, ⟨kt, st, hk, hs, hb, ht⟩, hsuf, hstk, lg, l, c, hstep => by
    obtain ⟨hl, -, -, -⟩ := lineariseFunc_spec hck
    subst ht
    cases s with
    | skip =>
      cases hk with
      | top =>
        exact step_ret (fun v hv => retOK_top a _ stk' m lg v hv) (fun hv => by rw [retVal_none] at hv; cases hv)
          hstk hstep
      | seq hk' hs' hb' =>
        exact Goal.pre .skipSeq (step_run hok n (by simp only [msize, csize, csize.ssize] at hn ⊢; omega) hck hinj
          ⟨_, _, hk', hs', hb', rfl⟩ hsuf hstk hstep)
      | block hk' hr => exact step_jump hck hinj (SI.skip (.block hk' hr)) hstk hstep
      | loop hk' hr hs' hb' hh => exact step_jump hck hinj (SI.skip (.loop hk' hr hs' hb' hh)) hstk hstep
      | jump hk' hb' hj => exact step_jump hck hinj (SI.skip (.jump hk' hb' hj)) hstk hstep
      | @scope env₀ k₀ kt₀ ss bs hk' hm =>
        cases hstep with
        | free =>
          have hi := instances_eq (a := cact a (Lc.Cont.scope bs k₀).scopes) (r := k₀.scopes) hm rfl
          simp only [hi]
          have hc : { cact a (Lc.Cont.scope bs k₀).scopes with
              live := Cfg.eraseEach (cact a (Lc.Cont.scope bs k₀).scopes).live bs } = cact a k₀.scopes := by
            simp [cact, Lc.Cont.scopes, eraseEach_append]
          rw [hc]
          exact Goal.step (Rel.run (t := kt₀) hck (SI.skip hk') hsuf.tail hstk) .skipScope
    | seq s₁ s₂ =>
      have ⟨hs₁, hs₂⟩ := hs.seq
      have hb₁ : Built (lineariseFunc a.fn) (go s₁ env (go s₂ env kt st).1 (go s₂ env kt st).2).2 := hb
      exact Goal.pre .seq (step_run hok n (by simp only [msize, csize, csize.ssize] at hn ⊢; omega) hck hinj
        ⟨_, _, .seq hk hs₂ hb₁.go, hs₁, hb, rfl⟩ hsuf hstk hstep)
    | block body =>
      have hb₁ : Built (lineariseFunc a.fn)
          (go body (.target (mat kt st).1 :: env) ([], goto (mat kt st).1) (mat kt st).2).2 := hb
      exact Goal.pre .block (step_run hok n (by simp only [msize, csize, csize.ssize] at hn ⊢; omega) hck hinj
        ⟨_, _, .block hk (mat_runs hl hb₁.go), hs.block _, hb, rfl⟩ hsuf hstk hstep)
    | loop body => exact step_jump hck hinj ⟨kt, st, hk, hs, hb, rfl⟩ hstk hstep
    | instr i =>
      cases hstep with
      | @op _ _ _ _ _ _ ρ' m' hc _ hx =>
        rw [ctx_cact] at hx
        exact Goal.step (Rel.run (a := { a with temps := ρ' }) (t := kt) hck (SI.skip hk) hsuf.tail hstk) (.instr hx)
      | opUB hc hv hno =>
        refine Goal.bad (.instrUB hc hv fun ⟨ρ', m', h⟩ => hno ⟨ρ', m', ?_⟩)
        show InstrStep _ _ _ _ _ _; rw [ctx_cact]; exact h
      | @vol _ _ _ _ _ _ ev ρ' m' _ _ hx =>
        rw [ctx_cact] at hx
        exact Goal.step (Rel.run (a := { a with temps := ρ' }) (t := kt) hck (SI.skip hk) hsuf.tail (recordEv_rel hstk)) (.vol hx)
      | volUB hv hno =>
        refine Goal.bad (.volUB hv fun ⟨ev, ρ', m', h⟩ => hno ⟨ev, ρ', m', h.volEv, ?_⟩)
        show VolInstrStep _ _ _ _ _ _ _; rw [ctx_cact]; exact h
      | call hcs =>
        obtain ⟨i', s', hr, hlc⟩ := callStep_cfg hok hck hk hsuf.tail hstk hcs
        exact Goal.step hr (.call hlc)
      | callUB hno =>
        exact Goal.bad (.callUB rfl fun ⟨l', s', h⟩ => hno (by
          obtain ⟨c', hc'⟩ := callStep_lc (stk := stk) (body := kt.1) (term := kt.2) hok h
          exact ⟨l', c', hc'⟩))
    | ite c sa sb =>
      have hsab := hs.ite
      have hbtb : Built (lineariseFunc a.fn) (go sb env ([], goto (mat kt st).1)
          (mat (go sa env ([], goto (mat kt st).1) (mat kt st).2).1 (go sa env ([], goto (mat kt st).1) (mat kt st).2).2).2).2 :=
        Built.mat hb
      have hbla := hbtb.go
      have hbta := hbla.mat
      have hbl0 := hbta.go
      have hk0 := hk.of_runs (mat_runs hl hbl0)
      have hra := mat_runs hl hbla
      have hrb := mat_runs hl hb
      cases hstep with
      | @branch _ _ _ _ _ _ _ _ v bb blk a'' hv htr htake =>
        rw [ctx_cact] at hv
        obtain ⟨hblk, vs, hev, -, rfl⟩ := htake
        have hvs : vs = [] := by cases bb <;> simp [Cfg.evalList] at hev <;> exact hev
        subst hvs
        have hc : (cact a k.scopes).enter blk [] = cact a k.scopes := by simp [Cfg.Act.enter, Cfg.Temps.setAll, cact]
        rw [hc]
        have hlc : Lc.Step us E lg (.stmt (.ite c sa sb) k a stk' m) none (.stmt (if bb then sa else sb) k a stk' m) :=
          .ite hv htr
        cases bb with
        | true =>
          obtain ⟨s₂, k₂, env₂, h1, h2, h3⟩ := arrive (us := us) (E := E) (stk' := stk') (m := m) hl lg (goto_bare hck hinj stk' m lg)
            ⟨_, _, hk0, hsab.1, hbta, rfl⟩ hra hblk
          rw [← h2]
          exact .inr ⟨_, _, Rel.run hck h1 (Suffix.blk hblk) hstk, .inl (by simpa using plus_cons (lcSilent hlc) h3)⟩
        | false =>
          obtain ⟨s₂, k₂, env₂, h1, h2, h3⟩ := arrive (us := us) (E := E) (stk' := stk') (m := m) hl lg (goto_bare hck hinj stk' m lg)
            ⟨_, _, hk0, hsab.2, hbtb, rfl⟩ hrb hblk
          rw [← h2]
          exact .inr ⟨_, _, Rel.run hck h1 (Suffix.blk hblk) hstk, .inl (by simpa using plus_cons (lcSilent hlc) h3)⟩
      | branchUB hno =>
        exact Goal.bad (.iteUB fun v h => hno v (by rw [ctx_cact]; exact h))
      | branchEdgeUB hv htr hev => cases ‹Bool› <;> simp [Cfg.evalList] at hev
    | exit n' =>
      obtain ⟨SS, X, k', env', kt', l', h1, h2, h3, h4, h5⟩ := exit_spec hk hs.exit []
      have ht : (go (.exit n') env kt st).1 = (freeOf SS, goto l') := by show exitTail env n' [] = _; simpa using h2
      by_cases hSS : SS = []
      · subst hSS
        have ht' : (go (.exit n') env kt st).1 = ([], goto l') := ht
        have hsi : SI a.fn.body (lineariseFunc a.fn) a.slots env (.exit n') k ([], goto l') := ⟨kt, st, hk, hs, hb, ht'.symm⟩
        rw [ht'] at hstep ⊢
        exact step_jump hck hinj hsi hstk hstep
      · rw [freeOf_cons hSS] at ht
        rw [ht] at hstep hsuf ⊢
        cases hstep with
        | free =>
          have hsc := Lc.Cont.scopes_exitOut h1
          have hi := instances_eq (a := cact a k.scopes) (r := k'.scopes) h3 hsc
          simp only [hi]
          have hc : { cact a k.scopes with live := Cfg.eraseEach (cact a k.scopes).live X } = cact a k'.scopes := by
            simp [cact, hsc, eraseEach_append]
          rw [hc]
          exact Goal.step (Rel.run (t := ([], goto l')) hck (SI.skip (h4.of_runs h5)) hsuf.tail hstk) (.exit h1)
    | scope ss body =>
      obtain ⟨hnd, hdisj, hsb⟩ := hs.scope
      cases hstep with
      | @alloc _ _ _ _ _ _ σ' m' bs hA =>
        have hA' := allocSlots_iff.1 hA
        obtain ⟨hm, hout⟩ := allocSlots_slots hA' hnd
        have hk' := KI.scope (hk.slots (fun x hx => hout x fun h => hdisj x h hx)
          (fun x hx => hout x fun h => hs.par x (by simp [Lc.Stmt.binders, h]) hx)) hm hnd (fun x hx hx' => by
            rcases List.mem_append.1 hx' with h | h
            · exact hdisj x hx h
            · exact hs.par x (by simp [Lc.Stmt.binders, hx]) h)
        exact Goal.step (Rel.run (a := { a with slots := σ' }) (k := .scope bs k) hck ⟨_, st, hk', hsb, hb, rfl⟩
          hsuf.tail hstk) (.scope hA')
      | allocUB hd hno =>
        exact Goal.bad (.scopeUB hd fun ⟨σ', m', bs, h⟩ => hno ⟨σ', m', bs, allocSlots_iff.2 h⟩)
    | ret r =>
      have hX := retOK_explicit (us := us) (E := E) a k stk' m r lg
      exact step_ret hX.1 hX.2 hstk hstep
    | trap =>
      have ht : (go .trap env kt st).1 = ([], .trap) := rfl
      rw [ht] at hstep
      cases hstep
      exact Goal.step .trapped .trap
    -- Milestone 9's dynamic statements: `Lc.Ok` has none (`Stmt.check`).
    | dynAlloc | dynFree | dynExit | alloca => exact absurd hs.check (by simp [Lc.Stmt.check])
    | label l' b =>
      have ht : (go (.label l' b) env kt st).1 = ([], goto l') := rfl
      rw [ht] at hstep
      exact Goal.mono (Nat.le_refl _) (step_jump hck hinj ⟨kt, st, hk, hs, hb, ht.symm⟩ hstk hstep)
    | case l' lo hi b =>
      have ht : (go (.case l' lo hi b) env kt st).1 = ([], goto l') := rfl
      rw [ht] at hstep
      exact Goal.mono (Nat.le_refl _) (step_jump hck hinj ⟨kt, st, hk, hs, hb, ht.symm⟩ hstk hstep)
    | dflt l' b =>
      have ht : (go (.dflt l' b) env kt st).1 = ([], goto l') := rfl
      rw [ht] at hstep
      exact Goal.mono (Nat.le_refl _) (step_jump hck hinj ⟨kt, st, hk, hs, hb, ht.symm⟩ hstk hstep)
    | goto l' path =>
      obtain ⟨fs₀, t, K, rest, hseek, hkp, hkp', hlab, hrest, hrnd, hK, hrout, hent, hinst, herase, hiff⟩ :=
        goto_spec hck hinj hk hs
      have hcode : (go (.goto l' path) env kt st).1 =
          (freeOf ((scopeSlots env).filter (· ∉ Lc.keptSlots (scopeSlots env) path)) ++
            allocs (Lc.PathFrame.scopes rest), goto l') := by rw [hrest]; rfl
      have hbound : (Lc.PathFrame.scopes rest).length + 1 ≤
          jidx (go (.goto l' path) env kt st).1 + sidx (.goto l' path) := by
        rw [hrest, List.length_drop]; simp only [sidx]; omega
      rw [hcode] at hstep hsuf
      by_cases hF : (scopeSlots env).filter (· ∉ Lc.keptSlots (scopeSlots env) path) = []
      · have hall := hiff.1 hF
        have hkK : k.scopes = K.scopes := by
          have := herase
          rw [List.filter_eq_nil_iff.2 fun b hb => by simpa using hall b hb] at this
          simpa [Cfg.eraseEach] using this
        rw [hF] at hstep hsuf
        rw [hkK] at hstep
        exact Goal.mono hbound (step_enter (us := us) (E := E) (done := []) (L := []) (σ₁ := a.slots) hck
          (.inl ⟨l', path, fs₀, rfl, hseek, hkp, hall⟩) hlab rfl .nil (fun a' m' k' hE => hent a' m m' k' hE)
          hsuf hstk hkK hK hrnd hrout hstep)
      · rw [freeOf_cons hF] at hstep hsuf
        cases hstep with
        | free =>
          simp only [hinst]
          have hc : { cact a k.scopes with live := Cfg.eraseEach (cact a k.scopes).live (k.scopes.filter (· ∉ K.scopes)) } =
              cact { a with slots := a.slots } ([] ++ K.scopes) := by
            simp only [cact] at herase ⊢; rw [herase]; rfl
          rw [hc]
          have hleave : ∃ b ∈ k.scopes, b ∉ K.scopes := Classical.byContradiction fun hn =>
            hF (hiff.2 fun b hb => Classical.byContradiction fun hb' => hn ⟨b, hb, hb'⟩)
          have hr := Rel.enter (us := us) (done := []) (L := []) (σ₁ := a.slots) (rs := Lc.PathFrame.scopes rest)
            (m := m.freeAll (k.scopes.filter (· ∉ K.scopes))) hck
            (.inl ⟨l', path, fs₀, rfl, hseek, hkp', fun b hb => hb⟩) hlab rfl .nil
            (fun a' m' k' hE => hent a' _ m' k' hE) hsuf.tail hstk rfl hK hrnd hrout
          exact Goal.step hr (.gotoLeave hseek hkp hleave)
    | switch e body =>
      have hbb : Built (lineariseFunc a.fn)
          (go body (.target (mat kt st).1 :: env) ([], goto (mat kt st).1) (mat kt st).2).2 := Built.chain hb
      cases hcc : body.caseCands with
      | nil =>
        have hcode : go (.switch e body) env kt st = chain [(.cmp .eq e e, switchFallback body (mat kt st).1)]
            (switchFallback body (mat kt st).1)
            (go body (.target (mat kt st).1 :: env) ([], goto (mat kt st).1) (mat kt st).2).2 := by
          simp only [go, switchTests, hcc]
        have hbound : body.scopeCount + 1 < jidx (go (.switch e body) env kt st).1 + sidx (.switch e body) := by
          simp only [sidx]; omega
        rw [hcode] at hstep hb
        generalize hfb : switchFallback body (mat kt st).1 = fb at hstep hb
        generalize hst₀ : (go body (.target (mat kt st).1 :: env) ([], goto (mat kt st).1) (mat kt st).2).2 = st₀
          at hstep hb
        have hc2 : chain [(Expr.cmp .eq e e, fb)] fb st₀ = (([], .branch (.cmp .eq e e)
            ⟨(mat fb (mat fb st₀).2).1, []⟩ ⟨(mat fb st₀).1, []⟩), (mat fb (mat fb st₀).2).2) := rfl
        rw [hc2] at hstep hb
        cases hstep with
        | @branch _ _ _ _ _ _ _ _ v bb blk a'' hv htr htake =>
          rw [ctx_cact] at hv
          obtain ⟨n', hn'⟩ := cmpSelf_some hv
          obtain ⟨hblk, vs, hev, -, rfl⟩ := htake
          have hvs : vs = [] := by cases bb <;> simp [Cfg.evalList] at hev <;> exact hev
          subst hvs
          have hc : (cact a k.scopes).enter blk [] = cact a k.scopes := by
            simp [Cfg.Act.enter, Cfg.Temps.setAll, cact]
          rw [hc]
          have hnone : Lc.seek (.case n') body = none := by rw [Lc.seek_case, hcc]; rfl
          replace hn' : e.eval (a.ctx us) a.temps = some (.int n') := hn'
          cases bb
          · simp only [Bool.false_eq_true, ite_false] at hblk
            have hrun := mat_runs hl hb.mat
            subst hfb hst₀
            exact fallback_goal hck hinj hk hs hbb hn' hnone hrun hblk hstk hbound
          · simp only [ite_true] at hblk
            have hrun := mat_runs hl hb
            subst hfb hst₀
            exact fallback_goal hck hinj hk hs hbb hn' hnone hrun hblk hstk hbound
        | branchUB hno =>
          exact Goal.bad (.switchUB fun n hn => by
            have := hno _ (by rw [ctx_cact]; exact cmpSelf_eval hn)
            simp [C.truth] at this)
        | branchEdgeUB hv htr hev => cases ‹Bool› <;> simp [Cfg.evalList] at hev
      | cons c cs =>
        have hcode : go (.switch e body) env kt st = chain ((c :: cs).map (caseEntry e))
            (switchFallback body (mat kt st).1)
            (go body (.target (mat kt st).1 :: env) ([], goto (mat kt st).1) (mat kt st).2).2 := by
          simp only [go, switchTests, hcc]
        have hbound : (c :: cs).length + body.scopeCount + 2 ≤
            jidx (go (.switch e body) env kt st).1 + sidx (.switch e body) := by
          simp only [sidx, testCount, hcc]; omega
        rw [hcode] at hstep hb
        exact Goal.mono hbound (step_chain (pre := []) hck hinj hk hs hbb hb hstk (by rw [hcc]; rfl) (by simp)
          (by simp) hstep)

end VerifiedCC.Compile.Linearise
