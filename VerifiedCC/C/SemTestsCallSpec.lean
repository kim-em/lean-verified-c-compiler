/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import Lean
import VerifiedCC.C.SemTestsR2
import VerifiedCCSpec.C.CallSpec

/-!
# Tests of the function specifications (milestone 14, #239)

Tests of `C.CallInTotal`, `C.CImplements` and their parts
(`VerifiedCCSpec/C/CallSpec.lean`), on the function `int h() { return 7; }`
of `SemTestsR2` (`LH`, shared at 64 in `hMem`), and on small variants of
it. `scripts/mutation-check.sh` checks that each rejects its mutation
(docs/design/MUTATIONS.md, *Milestone 14: function specifications*).

* the invocation's extent: `invDepth_cases`;
* a wrong implementation is rejected: `h_not_eight` (`h` returns 7, not 8:
  `CallInTotal.ret`);
* a correct one is proved: `h_seven`, `CImplements` for `h` returning 7,
  by inverting every step of its executions;
* undefined behaviour is rejected: `hN_unsafe` (a `_Noreturn` `h`
  returns: `CallInTotal.safe`);
* divergence is rejected: `g_diverges` (`int g() { while (1); }` loops
  with no waiting state, so the environment makes progress:
  `CallInTotal.total`);
* a trap and a process end the specification rules out are rejected:
  `t_trap_rejected` (`__builtin_trap()`: `CallInTotal.trap`),
  `x_halt_rejected` (the environment exits during an `asm` block:
  `CallInTotal.halt`).
-/

namespace VerifiedCC.C.SemTestsCallSpec

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.Sem
open VerifiedCC.C.SemTests VerifiedCC.C.SemTestsR1 VerifiedCC.C.SemTestsR2

/-! ### The invocation's extent -/

/-- A callback's `retOut` closes the callback, not the invocation; the
invocation's own closes it. -/
theorem invDepth_cases :
    invDepth 0 [] = some 0 ∧ invDepth 0 [.retOut none] = none ∧
    invDepth 0 [.extCall "g" [], .callIn 8 [] [], .retOut none] = some 0 ∧
    invDepth 0 [.extCall "g" [], .callIn 8 [] [], .retOut none, .extRet none [], .retOut none] = none ∧
    invDepth 0 [.callIn 8 [] [], .callIn 8 [] [], .retOut none] = some 1 ∧ invDepth 0 [.exit 0 []] = some 0 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ### The function `int h() { return 7; }` -/

/-- The symbol `h`. -/
def hSym : Sym := ⟨none, "h"⟩

/-- `h`'s result as the environment sees it: 7, as a 32-bit `int`. -/
def seven : AbiVal := .mk 32 7

/-- A specification of a function returning `n`: no precondition, the
result `n`, and no process end or trap. -/
def retSpec (n : AbiVal) : CallSpec where
  pre _ := True
  post _ r _ _ := r = some n
  ends _ _ := False
  trap _ _ := False

/-- The call of `h` at 64, with no arguments and no operations. -/
def hCall : Event := .callIn 64 [] []

/-- The entry of `h`'s activation. -/
def hAct : Act := Act.start 0 hF hBody

theorem hMem_block {b : BlockId} {blk : Block} (h : hMem.blocks b = some blk) :
    b = 0 ∧ blk = blk0 1 1 (.function (some 0) "h") .unit (some 64) true := by
  by_cases hb : b = 0 <;> simp_all [hMem, mem1]

/-- `hMem`'s one block is shared. -/
theorem hMem_closed : Mem.EnvClosed hMem := fun _ _ _ hb => by obtain ⟨rfl, rfl⟩ := hMem_block hb; rfl

theorem h_sym_addr : SymAddr LH hMem hSym 64 := ⟨0, _, rfl, rfl, rfl⟩

theorem h_def : LH.funDefIn 0 "h" = some (hF, hBody) := rfl

/-- A call in at 64 in `hMem` calls `h`. -/
theorem h_target {u d body} (ht : CallInTarget LH hMem 64 u d body) : u = 0 ∧ d = hF ∧ body = hBody := by
  obtain ⟨b, blk, f, hb, -, -, -, hk, hdef, -⟩ := ht
  obtain ⟨rfl, rfl⟩ := hMem_block hb
  cases hk
  rw [h_def] at hdef
  cases hdef
  exact ⟨rfl, rfl, rfl⟩

theorem h_admits : CallAdmits LH EnvSpec.any hMem 64 [] [] := by
  intro u d body m₁ m₂ vs ht _ hd
  obtain ⟨rfl, rfl, rfl⟩ := h_target ht
  cases hd
  exact ⟨_, _, _, .nil⟩

/-- The steps of `h`'s call, from the waiting state `(.wait [] hMem, log)`,
to its return of 7. -/
theorem h_runs (log : List Event) :
    ∃ m', Star (openLTS LH EnvSpec.any) (.wait [] hMem, log) [hCall, .retOut (some seven)] (.wait [] m', log ++ [hCall, .retOut (some seven)]) := by
  have h1 : (openLTS LH EnvSpec.any).step (.wait [] hMem, log) (some hCall)
      (.stmt hBody.body (.endBlock [] .stop) hAct [] hMem, log ++ [hCall]) :=
    ⟨Step.callIn (bs := []) trivial callIn_knr_ok (by decide) .nil .nil rfl .nil, rfl⟩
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
      (some (.retOut (some seven))) (.wait [] hMem, log ++ [hCall, .retOut (some seven)]) := by
    refine ⟨Step.retOut (by simp) (.val (.int rfl)) ?_, by simp⟩
    refine .done fun b blk hr hb => ?_
    obtain ⟨rfl, rfl⟩ := hMem_block hb
    rfl
  exact ⟨hMem, by
    simpa using Star.step h1 (Star.step h2 (Star.step h3 (Star.step h4 (Star.step h5 (.refl _)))))⟩

/-- **A wrong implementation is rejected**: `h` returns 7, so it does not
implement a specification that asks for 8. -/
theorem h_not_eight : ¬ CImplements LH EnvSpec.any hSym (retSpec (.mk 32 8)) := by
  intro hI
  obtain ⟨hT, -⟩ := hI [] hMem [] 64 [] [] trivial (fun _ h => by cases h; exact hMem_closed)
    (h_sym_addr) trivial trivial h_admits
  obtain ⟨m', hs⟩ := h_runs []
  have := hT.ret [] (some seven) _ [] m' hs rfl rfl
  simp [retSpec, seven] at this

/-! ### Inverting the steps of `h`

`h`'s positive test needs every step of each of its states, which is
a case analysis over `Step`; `cases_heads` runs the nested case analyses
of the evaluation contexts and redexes. -/

open Lean Meta Elab Tactic in
/-- Case on every hypothesis whose type is an application of one of `names`, recursively (up to `fuel` rounds per goal). -/
partial def casesHeadsCore (names : Array Name) (fuel : Nat) (g : MVarId) : MetaM (List MVarId) := do
  if fuel = 0 then return [g]
  let some (fv, _) ← g.withContext do
      let lctx ← getLCtx
      let mut found : Option (FVarId × Unit) := none
      for d in lctx do
        if d.isImplementationDetail then continue
        let ty ← whnfR (← instantiateMVars d.type)
        if let .const n _ := ty.getAppFn then
          if names.contains n then
            found := some (d.fvarId, ())
            break
      return found
    | return [g]
  try
    let subs ← g.cases fv
    let mut out := []
    for s in subs do
      out := out ++ (← casesHeadsCore names (fuel - 1) s.mvarId)
    return out
  catch _ =>
    -- give up on this hypothesis: clear nothing, stop
    return [g]

open Lean Meta Elab Tactic in
elab "cases_heads" "[" ns:ident,* "]" : tactic => do
  let names ← ns.getElems.mapM fun n => realizeGlobalConstNoOverloadWithInfo n
  let gs ← getGoals
  let mut out := []
  for g in gs do
    out := out ++ (← casesHeadsCore names 8 g)
  setGoals out

theorem plug_src {x r r' e'} : Plug (.src x) r r' e' ↔ r = .src x ∧ e' = r' := by
  constructor
  · intro h; cases h; exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩; exact .here

theorem plugRet_src {x r r' e'} : PlugRet (.src x) r r' e' ↔ r = .src x ∧ e' = r' := by
  constructor
  · intro h; cases h; exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩; exact .here

theorem plugRed_src {x r r' e'} : PlugRed (.src x) r r' e' ↔ r = .src x ∧ e' = r' := by
  unfold PlugRed; split
  · exact plugRet_src
  · exact plug_src

theorem noRed {X m} (h : ¬∃ r' m', Red X (.src (ex (.intConst 7))) m r' m') : False := h ⟨_, _, .intConst⟩

macro "step_inv" : tactic => `(tactic| (
  all_goals try unfold ExprConflict at *
  all_goals try simp only [plugRed_src, plugRet_src, plug_src] at *
  all_goals cases_heads [Plug2, Exists, And, Eq]
  all_goals cases_heads [Plug, Red, RedUB, VolStep, AtomicStep, AtomicVolStep, VolRMW, VolRMWRedex, AtomicRedex, VolRedex, AtomicUBSome, CallStep]))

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

theorem plug_val {v fp r r' e'} : Plug (.val v fp) r r' e' ↔ r = .val v fp ∧ e' = r' := by
  constructor
  · intro h; cases h; exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩; exact .here

theorem plugRet_val {v fp r r' e'} : PlugRet (.val v fp) r r' e' ↔ r = .val v fp ∧ e' = r' := by
  constructor
  · intro h; cases h; exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩; exact .here

theorem plugRed_val {v fp r r' e'} : PlugRed (.val v fp) r r' e' ↔ r = .val v fp ∧ e' = r' := by
  unfold PlugRed; split
  · exact plugRet_val
  · exact plug_val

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
        have : scalarSize LH.target (.int .int) = some 4 := rfl
        rw [this] at hn; cases hn
        exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩; exact .val (.int rfl)

theorem h_not_noreturn : ¬ LH.NoreturnFn hAct.fn := by
  have : LH.funDecls ⟨none, "h"⟩ = [(0, hF)] := rfl
  simp [Linked.NoreturnFn, hAct, Act.start, this, hF, fd]

theorem stepOut {E log stk m l s'} (hs : CallerStack stk)
    (h : Step LH E log (.ret (.int 7) (.endBlock [] .stop) hAct stk m) l s') :
    l = some (.retOut (some seven)) ∧ ∃ m₃, s' = .wait (recordEv stk (.retOut (some seven))) m₃ ∧
      Mem.ExposeClosure [.int 7] m m₃ := by
  cases h
  all_goals try (simp [CallerStack] at hs; done)
  case retOut h₁ _ h₂ =>
    obtain ⟨rfl, rfl⟩ := toAbiRet7.mp h₂
    exact ⟨rfl, _, rfl, h₁⟩
  case retOutUB h =>
    exact absurd ⟨_, _, toAbiRet7.mpr ⟨rfl, rfl⟩⟩ h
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

theorem target_LH {m fa u d body} (h : CallInTarget LH m fa u d body) : u = 0 ∧ d = hF ∧ body = hBody :=
  let ⟨_, _, _, _, _, _, _, _, hdef, _⟩ := h
  funDefIn_LH hdef

theorem no_step_trapped {E log l s'} (h : Step LH E log .trapped l s') : False := by cases h
theorem no_step_envWrong {E log l s'} (h : Step LH E log .envWrong l s') : False := by cases h
theorem no_step_halted {E log l s'} (h : Step LH E log .halted l s') : False := by cases h
theorem no_step_wrong {E log l s'} (h : Step LH E log .wrong l s') : False := by cases h

theorem stepWaitSilent {E log stk m s'} (h : Step LH E log (.wait stk m) none s') :
    s' = .wait stk m ∨ s' = .trapped := by
  cases h
  all_goals first | exact .inl rfl | exact .inr rfl | skip

theorem stepWaitCallIn {E log stk m fa args ops s'} (h : Step LH E log (.wait stk m) (some (.callIn fa args ops)) s') :
    s' = .envWrong ∨ (args = [] ∧ ∃ m₁, m.EnvOps E.imageArea ops m₁ ∧
      s' = .stmt hBody.body (.endBlock [] .stop) hAct (recordEv stk (.callIn fa args ops)) m₁) := by
  cases h
  all_goals try exact .inl rfl
  case callIn _ _ hb ht hd hops _ =>
    obtain ⟨rfl, rfl, rfl⟩ := target_LH ht
    cases hd; cases hb
    exact .inr ⟨rfl, _, hops, rfl⟩
  case callInVol hv _ ht _ _ _ =>
    obtain ⟨rfl, rfl, rfl⟩ := target_LH ht
    cases hv
  case callInUB hb ht hd _ _ =>
    obtain ⟨rfl, rfl, rfl⟩ := target_LH ht
    cases hd
    exact absurd ⟨_, _, _, .nil⟩ hb

/-! ### Assembly -/

abbrev S := openLTS LH EnvSpec.any

/-- The states of `h`'s activation, with their distance to the return. -/
inductive Run (stk : List Frame) (m : Mem) : State → Nat → Prop
  | s3 : Run stk m (.stmt hBody.body (.endBlock [] .stop) hAct stk m) 3
  | s2 : Run stk m (.expr (.src (ex (.intConst 7))) .ret (.endBlock [] .stop) hAct stk m) 2
  | s1 : Run stk m (.expr (.val (.int 7) []) .ret (.endBlock [] .stop) hAct stk m) 1
  | s0 : Run stk m (.ret (.int 7) (.endBlock [] .stop) hAct stk m) 0

theorem run_step {E log stk m s n l s'} (hs : CallerStack stk) (hr : Run stk m s n) (h : Step LH E log s l s') :
    (l = none ∧ ∃ n', n' < n ∧ Run stk m s' n') ∨
      (l = some (.retOut (some seven)) ∧ ∃ m₃, s' = .wait (recordEv stk (.retOut (some seven))) m₃ ∧
        Mem.ExposeClosure [.int 7] m m₃) := by
  cases hr
  · obtain ⟨rfl, rfl⟩ := stepRet h; exact .inl ⟨rfl, 2, by omega, .s2⟩
  · obtain ⟨rfl, rfl⟩ := stepSrc h; exact .inl ⟨rfl, 1, by omega, .s1⟩
  · obtain ⟨rfl, rfl⟩ := stepVal h; exact .inl ⟨rfl, 0, by omega, .s0⟩
  · exact .inr (stepOut hs h)

theorem run_star {stk m} (hs : CallerStack stk) {c t c'} (h : Star S c t c') :
    ∀ {n}, Run stk m c.1 n → (t = [] ∧ ∃ n', Run stk m c'.1 n') ∨
      ∃ t' m₃ c₂, t = .retOut (some seven) :: t' ∧ Mem.ExposeClosure [.int 7] m m₃ ∧
        c₂.1 = .wait (recordEv stk (.retOut (some seven))) m₃ ∧ Star S c₂ t' c' := by
  induction h with
  | refl => intro n hr; exact .inl ⟨rfl, n, hr⟩
  | @step c₁ c₂ c₃ l tr hst hrest ih =>
    intro n hr
    rcases run_step hs hr hst.1 with ⟨rfl, n', -, hr'⟩ | ⟨rfl, m₃, he, hx⟩
    · simpa using ih hr'
    · exact .inr ⟨tr, m₃, c₂, rfl, hx, he, hrest⟩

theorem silent_list {l : Option Event} {tr : List Event} (h : l.toList ++ tr = []) : l = none ∧ tr = [] := by
  cases l <;> simp_all

theorem dead_star {c t c'} (h : Star S c t c') (hc : c.1 = .trapped ∨ c.1 = .envWrong ∨ c.1 = .halted) :
    t = [] ∧ c' = c := by
  cases h with
  | refl => exact ⟨rfl, rfl⟩
  | step h' _ =>
    have h1 := h'.1
    rcases hc with hc | hc | hc <;> rw [hc] at h1
    · exact (no_step_trapped h1).elim
    · exact (no_step_envWrong h1).elim
    · exact (no_step_halted h1).elim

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

theorem entry {stk m log fa args ops} {c₀ t c} (h : Star S c₀ (.callIn fa args ops :: t) c) :
    c₀ = (.wait stk m, log) → ∃ c₁, Star S c₁ t c ∧
      (c₁.1 = .envWrong ∨ (args = [] ∧ ∃ m₁, m.EnvOps EnvSpec.any.imageArea ops m₁ ∧
        c₁.1 = .stmt hBody.body (.endBlock [] .stop) hAct (recordEv stk (.callIn fa args ops)) m₁)) := by
  generalize he : Event.callIn fa args ops :: t = tr at h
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
      exact ⟨c₂, hrest, stepWaitCallIn hst.1⟩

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

theorem run_has_step {stk m s n log} (hs : CallerStack stk) (hi : Mem.EnvClosed m) (hr : Run stk m s n) :
    ∃ l s', Step LH EnvSpec.any log s l s' := by
  cases hr
  · exact ⟨_, _, .retSome⟩
  · refine ⟨_, _, Step.exprStep ?_ (by simp [PlugRed, RExpr.isBuiltin]; exact .here) .intConst⟩
    rintro ⟨n, ty, kids, r', e', hp, -⟩; cases hp
  · exact ⟨_, _, Step.retV (by simp)⟩
  · refine ⟨_, _, Step.retOut ?_ (toAbiRet7.mpr ⟨rfl, rfl⟩) (expose_done hi)⟩
    intro e c k' a' stk' he; subst he; exact hs

theorem run_not_final {stk m s n} {l : List Event} (hr : Run stk m s n) :
    ¬ S.ub (s, l) ∧ ¬ S.envBad (s, l) ∧ s ≠ .halted ∧ s ≠ .trapped ∧ ¬ S.final (s, l) ∧ ¬ S.trap (s, l) := by
  cases hr <;> simp [S, openLTS]

theorem not_inCall_ret {r t} : ¬ InCall (.retOut r :: t) := by simp [InCall, invDepth]

/-- The executions of a call of `h` from `(.wait stk m, log)`: none, if the
call in breaks the contract; otherwise `h`'s activation, then its return of
7 with the memory after the operations. -/
theorem h_cases {stk m log fa args ops t c} (hs : CallerStack stk)
    (h : Star S (.wait stk m, log) (.callIn fa args ops :: t) c) :
    (t = [] ∧ c.1 = .envWrong) ∨
      ∃ m₁, m.EnvOps EnvSpec.any.imageArea ops m₁ ∧
        ((t = [] ∧ ∃ n, Run (recordEv stk (.callIn fa args ops)) m₁ c.1 n) ∨
          ∃ t' m₃ c₂, t = .retOut (some seven) :: t' ∧ Mem.ExposeClosure [.int 7] m₁ m₃ ∧
            c₂.1 = .wait (recordEv (recordEv stk (.callIn fa args ops)) (.retOut (some seven))) m₃ ∧ Star S c₂ t' c) := by
  obtain ⟨c₁, h1, he | ⟨-, m₁, hops, he⟩⟩ := entry h rfl
  · obtain ⟨rfl, rfl⟩ := dead_star h1 (.inr (.inl he)); exact .inl ⟨rfl, he⟩
  · refine .inr ⟨m₁, hops, ?_⟩
    exact run_star (callerStack_recordEv hs _) h1 (by rw [he]; exact .s3)

/-- **`h` implements its specification** (`return 7`). -/
theorem h_seven : CImplements LH EnvSpec.any hSym (retSpec seven) := by
  intro stk m log fa args ops hs hinv _ _ _ _
  have hs' := callerStack_recordEv hs (.callIn fa args ops)
  refine ⟨⟨?safe, ?noStuck, ?ret, ?halt, ?trap, ?total⟩, ⟨?yield, ?kret⟩⟩
  case safe =>
    intro t c h hin
    rcases h_cases hs h with ⟨-, he⟩ | ⟨m₁, -, ⟨-, n, hr⟩ | ⟨t', -, -, rfl, -⟩⟩
    · simp [openLTS, he]
    · exact (run_not_final (l := c.2) hr).1
    · exact absurd hin not_inCall_ret
  case noStuck =>
    intro t c h hin hst
    rcases h_cases hs h with ⟨-, he⟩ | ⟨m₁, hops, ⟨-, n, hr⟩ | ⟨t', -, -, rfl, -⟩⟩
    · exact hst.2.2.2.1 (by simp [openLTS, he])
    · obtain ⟨l, s', hst'⟩ := run_has_step (log := c.2) hs' (hinv _ hops) hr
      exact hst.2.2.2.2.2 l (s', c.2 ++ l.toList) ⟨hst', rfl⟩
    · exact absurd hin not_inCall_ret
  case ret =>
    intro t r c stk' m' h hd hc
    rcases h_cases hs h with ⟨ht, -⟩ | ⟨m₁, -, ⟨ht, -⟩ | ⟨t', -, -, ht, -⟩⟩
    · simp at ht
    · simp at ht
    · cases t with
      | nil => simp at ht; simp [retSpec, ht.1]
      | cons x t =>
        obtain ⟨rfl, -⟩ := List.cons.inj ht; simp [invDepth] at hd
  case halt =>
    intro t c h hin hc
    rcases h_cases hs h with ⟨-, he⟩ | ⟨m₁, -, ⟨-, n, hr⟩ | ⟨t', -, -, rfl, -⟩⟩
    · rw [hc] at he; cases he
    · exact absurd hc (run_not_final (l := c.2) hr).2.2.1
    · exact absurd hin not_inCall_ret
  case trap =>
    intro t c h hin hc
    rcases h_cases hs h with ⟨-, he⟩ | ⟨m₁, -, ⟨-, n, hr⟩ | ⟨t', -, -, rfl, -⟩⟩
    · rw [hc] at he; cases he
    · exact absurd hc (run_not_final (l := c.2) hr).2.2.2.1
    · exact absurd hin not_inCall_ret
  case total =>
    intro c₁ h x hin _
    rcases h_cases hs h with ⟨-, he⟩ | ⟨m₁, -, ⟨-, n, hr⟩ | ⟨t', -, -, ht, -⟩⟩
    · have h0 := (x.steps 0).1; rw [x.start, he] at h0; exact no_step_envWrong h0
    · -- every step of `x` moves down the activation until the return, which leaves the call
      have key : ∀ j, x.traceUpTo j = [] ∧ ∃ n', n' + j ≤ n ∧ Run (recordEv stk (.callIn fa args ops)) m₁ (x.st j).1 n' := by
        intro j
        induction j with
        | zero => exact ⟨x.traceUpTo_zero, n, by omega, by rw [x.start]; exact hr⟩
        | succ j ih =>
          obtain ⟨htr, n', hn, hr'⟩ := ih
          rcases run_step hs' hr' (x.steps j).1 with ⟨hl, n'', hlt, hr''⟩ | ⟨hl, -⟩
          · exact ⟨by rw [x.traceUpTo_succ, htr, hl]; rfl, n'', by omega, hr''⟩
          · exact absurd (hin (j + 1)) (by rw [x.traceUpTo_succ, htr, hl]; exact not_inCall_ret)
      obtain ⟨-, n', hn, -⟩ := key (n + 1)
      omega
    · simp at ht
  case yield =>
    intro t ev c stk' m' h hin hy hc
    rcases h_cases hs h with ⟨ht, -⟩ | ⟨m₁, -, ⟨ht, -⟩ | ⟨t', -, -, ht, -⟩⟩
    · simp at ht
    · simp at ht
    · cases t with
      | nil => simp at ht; rw [ht.1] at hy; exact hy.elim
      | cons x t => obtain ⟨rfl, -⟩ := List.cons.inj ht; exact absurd hin not_inCall_ret
  case kret =>
    intro t r c stk' m' h hd hc
    rcases h_cases hs h with ⟨ht, -⟩ | ⟨m₁, hops, ⟨ht, -⟩ | ⟨t', m₃, c₂, ht, hx, hc₂, hrest⟩⟩
    · simp at ht
    · simp at ht
    · cases t with
      | nil =>
        simp at ht
        obtain ⟨-, rfl⟩ := ht
        rw [expose_eq (hinv _ hops) hx] at hc₂
        rcases wait_silent hrest rfl hc₂ with h' | h'
        · rw [hc] at h'; cases h'; exact hinv _ hops
        · rw [hc] at h'; cases h'
      | cons x t =>
        obtain ⟨rfl, -⟩ := List.cons.inj ht; simp [invDepth] at hd

/-! ### One-function fixtures -/

/-- A one-function memory: the function `n`, exported, shared at 64. -/
def fnMem (n : String) : Mem := mem1 (blk0 1 1 (.function (some 0) n) .unit (some 64) true)

theorem fnMem_block {n : String} {b : BlockId} {blk : Block} (h : (fnMem n).blocks b = some blk) :
    b = 0 ∧ blk = blk0 1 1 (.function (some 0) n) .unit (some 64) true := by
  by_cases hb : b = 0 <;> simp_all [fnMem, mem1]

theorem fnMem_closed (n : String) : Mem.EnvClosed (fnMem n) := fun _ _ _ hb => by
  obtain ⟨rfl, rfl⟩ := fnMem_block hb; rfl

/-- The call in at 64 of a one-function memory calls its definition. -/
theorem fn_admits {L : Linked} {n : String} {d : FunctionDecl} {body : FunctionBody}
    (hdef : L.funDefIn 0 n = some (d, body)) (hp : body.params = #[]) : CallAdmits L EnvSpec.any (fnMem n) 64 [] [] := by
  intro u d' body' m₁ m₂ vs ht _ hd
  obtain ⟨b, blk, f, hb, -, -, -, hk, hdef', -⟩ := ht
  obtain ⟨rfl, rfl⟩ := fnMem_block hb
  cases hk
  rw [hdef] at hdef'
  cases hdef'
  rw [hp] at hd ⊢
  cases hd
  exact ⟨_, _, _, .nil⟩

/-! ### `_Noreturn int h() { return 7; }` -/

/-- `h`, declared `_Noreturn`. -/
def hFN : FunctionDecl := { hF with noreturn := true }

def LN : Linked := { LH with units := [{ unitH with functions := #[hFN] }] }

/-- The steps of the `_Noreturn` `h`'s call to its return, which is
undefined (`Step.retNoreturnUB`). -/
theorem hN_runs :
    Star (openLTS LN EnvSpec.any) (.wait [] hMem, []) [hCall] (.wrong, [hCall]) := by
  have h1 : (openLTS LN EnvSpec.any).step (.wait [] hMem, []) (some hCall)
      (.stmt hBody.body (.endBlock [] .stop) (Act.start 0 hFN hBody) [] hMem, [hCall]) :=
    ⟨Step.callIn (bs := []) trivial ⟨0, _, "h", rfl, rfl, rfl, by first | rfl | trivial, rfl, rfl, rfl⟩
      (by decide) .nil .nil rfl .nil, rfl⟩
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
  simpa using Star.step h1 (Star.step h2 (Star.step h3 (Star.step h4 (Star.step h5 (.refl _)))))

/-- **A call that reaches undefined behaviour is rejected**: the
`_Noreturn` `h` returns, which is undefined, so it implements not even
the specification that `h` does (`CallInTotal.safe`). -/
theorem hN_unsafe : ¬ CImplements LN EnvSpec.any hSym (retSpec seven) := by
  intro hI
  obtain ⟨hT, -⟩ := hI [] hMem [] 64 [] [] trivial (fun _ h => by cases h; exact hMem_closed)
    ⟨0, _, rfl, rfl, rfl⟩ trivial trivial (fn_admits (n := "h") (d := hFN) (body := hBody) rfl rfl)
  exact hT.safe [] _ hN_runs (by simp [InCall, invDepth]) trivial

/-! ### `int g() { while (1); }` -/

/-- A specification every terminating call meets. -/
def anySpec : CallSpec where
  pre _ := True
  post _ _ _ _ := True
  ends _ _ := True
  trap _ _ := True

def gCond : Ast.Expr := ex (.intConst 1)

def gBody : FunctionBody := { params := #[], locals := #[], knr := false, body := .while gCond .null }

def gF : FunctionDecl := { fd "g" .external .external (some gBody) with type := .mk intTy [] false false }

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
def gLoop : InfExec (openLTS LGd EnvSpec.any) (gSt 0, [.callIn 64 [] []]) where
  st n := (gSt n, [.callIn 64 [] []])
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
waiting state, so the environment makes progress and `g` does not meet
even the specification every terminating call meets
(`CallInTotal.total`). -/
theorem g_diverges : ¬ CImplements LGd EnvSpec.any gSym anySpec := by
  intro hI
  obtain ⟨hT, -⟩ := hI [] (fnMem "g") [] 64 [] [] trivial (fun _ h => by cases h; exact fnMem_closed _)
    ⟨0, _, rfl, rfl, rfl⟩ trivial trivial (fn_admits (d := gF) (body := gBody) rfl rfl)
  have hs : (openLTS LGd EnvSpec.any).step (.wait [] (fnMem "g"), []) (some (.callIn 64 [] []))
      (.stmt gBody.body (.endBlock [] .stop) (Act.start 0 gF gBody) [] (fnMem "g"), [.callIn 64 [] []]) :=
    ⟨Step.callIn (bs := []) trivial ⟨0, _, "g", rfl, rfl, rfl, by first | rfl | trivial, rfl, rfl, rfl⟩
      (by decide) .nil .nil rfl .nil, rfl⟩
  have h1 : Star (openLTS LGd EnvSpec.any) (.wait [] (fnMem "g"), []) [.callIn 64 [] []] (gSt 0, [.callIn 64 [] []]) :=
    Star.single hs
  refine hT.total _ h1 gLoop (fun k => ?_) (fun i D _ => ⟨0, fun k _ ⟨hw, _⟩ => ?_⟩)
  · rw [gLoop.traceUpTo_silent (fun _ => rfl) k]; simp [InCall, invDepth]
  · simp only [gLoop, gSt] at hw
    split at hw <;> exact hw

/-! ### A trap, and a process end, during the call -/

/-- `int t() { return __builtin_trap(); }`, and `int x() { asm (""); }`,
during whose block the environment ends the process. -/
def tTrap : Ast.Expr := ex (.builtin .trap ⟨[]⟩ "" false)

def tBody : FunctionBody := { params := #[], locals := #[], knr := false, body := .ret (some tTrap) }

def tF : FunctionDecl := { fd "t" .external .external (some tBody) with type := .mk intTy [] false false }

def LT : Linked := { LH with units := [{ unitH with functions := #[tF] }] }

def xInfo : AsmInfo := { template := "", volatile := true, outputs := #[], inputs := #[], clobbers := #[] }

def xBody : FunctionBody := { params := #[], locals := #[], knr := false, body := .asm xInfo #[] #[] }

def xF : FunctionDecl := { fd "x" .external .external (some xBody) with type := .mk intTy [] false false }

def LX : Linked := { LH with units := [{ unitH with functions := #[xF] }] }

theorem t_runs :
    Star (openLTS LT EnvSpec.any) (.wait [] (fnMem "t"), []) [hCall] (.trapped, [hCall]) := by
  have h1 : (openLTS LT EnvSpec.any).step (.wait [] (fnMem "t"), []) (some hCall)
      (.stmt tBody.body (.endBlock [] .stop) (Act.start 0 tF tBody) [] (fnMem "t"), [hCall]) :=
    ⟨Step.callIn (bs := []) trivial ⟨0, _, "t", rfl, rfl, rfl, by first | rfl | trivial, rfl, rfl, rfl⟩
      (by decide) .nil .nil rfl .nil, rfl⟩
  have h2 : (openLTS LT EnvSpec.any).step
      (.stmt tBody.body (.endBlock [] .stop) (Act.start 0 tF tBody) [] (fnMem "t"), [hCall])
      none (.expr (.src tTrap) .ret (.endBlock [] .stop) (Act.start 0 tF tBody) [] (fnMem "t"), [hCall]) :=
    ⟨Step.retSome, by simp⟩
  have h3 : (openLTS LT EnvSpec.any).step
      (.expr (.src tTrap) .ret (.endBlock [] .stop) (Act.start 0 tF tBody) [] (fnMem "t"), [hCall]) none
      (.expr (.op (.builtin .trap ⟨[]⟩ "" false) tTrap.ty []) .ret (.endBlock [] .stop) (Act.start 0 tF tBody) []
        (fnMem "t"), [hCall]) := by
    refine ⟨Step.exprStep ?_ (by simp [PlugRed, RExpr.isBuiltin]; exact .here) (.unfold (es := []) rfl), by simp⟩
    rintro ⟨n, ty, kids, r', e', hp, -⟩
    cases hp
  have h4 : (openLTS LT EnvSpec.any).step
      (.expr (.op (.builtin .trap ⟨[]⟩ "" false) tTrap.ty []) .ret (.endBlock [] .stop) (Act.start 0 tF tBody) []
        (fnMem "t"), [hCall]) none (.trapped, [hCall]) :=
    ⟨SemTestsR1.trap_steps _ LT .any _ _ _ _ _ _, by simp⟩
  simpa using Star.step h1 (Star.step h2 (Star.step h3 (Star.step h4 (.refl _))))

/-- **A trap the specification rules out is rejected** (`CallInTotal.trap`). -/
theorem t_trap_rejected : ¬ CImplements LT EnvSpec.any ⟨none, "t"⟩ (retSpec seven) := by
  intro hI
  obtain ⟨hT, -⟩ := hI [] (fnMem "t") [] 64 [] [] trivial (fun _ h => by cases h; exact fnMem_closed _)
    ⟨0, _, rfl, rfl, rfl⟩ trivial trivial (fn_admits (d := tF) (body := tBody) rfl rfl)
  exact hT.trap [] _ t_runs (by simp [InCall, invDepth]) rfl

theorem x_runs :
    Star (openLTS LX EnvSpec.any) (.wait [] (fnMem "x"), []) [hCall, .asm xInfo [], .exit 0 []]
      (.halted, [hCall, .asm xInfo [], .exit 0 []]) := by
  have h1 : (openLTS LX EnvSpec.any).step (.wait [] (fnMem "x"), []) (some hCall)
      (.stmt xBody.body (.endBlock [] .stop) (Act.start 0 xF xBody) [] (fnMem "x"), [hCall]) :=
    ⟨Step.callIn (bs := []) trivial ⟨0, _, "x", rfl, rfl, rfl, by first | rfl | trivial, rfl, rfl, rfl⟩
      (by decide) .nil .nil rfl .nil, rfl⟩
  have h2 : (openLTS LX EnvSpec.any).step
      (.stmt xBody.body (.endBlock [] .stop) (Act.start 0 xF xBody) [] (fnMem "x"), [hCall]) (some (.asm xInfo []))
      (.wait [.asm xInfo [] [] [] [] (.endBlock [] .stop) (Act.start 0 xF xBody)] (fnMem "x"),
        [hCall, .asm xInfo []]) := by
    refine ⟨Step.asmS0 rfl .refl (fun b blk hb _ => ?_) ?_ trivial, rfl⟩
    · obtain ⟨rfl, rfl⟩ := fnMem_block hb; rfl
    · have : asmMemory xInfo = false := by decide
      exact this ▸ .none
  have h3 : (openLTS LX EnvSpec.any).step
      (.wait [.asm xInfo [] [] [] [] (.endBlock [] .stop) (Act.start 0 xF xBody)] (fnMem "x"), [hCall, .asm xInfo []])
      (some (.exit 0 [])) (.halted, [hCall, .asm xInfo [], .exit 0 []]) :=
    ⟨Step.exit ⟨trivial, by simp [asmRespOK]⟩ .nil, rfl⟩
  simpa using Star.step h1 (Star.step h2 (Star.step h3 (.refl _)))

/-- **A process end the specification rules out is rejected**
(`CallInTotal.halt`): during `x`'s block, the environment exits. -/
theorem x_halt_rejected : ¬ CImplements LX EnvSpec.any ⟨none, "x"⟩ (retSpec seven) := by
  intro hI
  obtain ⟨hT, -⟩ := hI [] (fnMem "x") [] 64 [] [] trivial (fun _ h => by cases h; exact fnMem_closed _)
    ⟨0, _, rfl, rfl, rfl⟩ trivial trivial (fn_admits (d := xF) (body := xBody) rfl rfl)
  exact hT.halt [.asm xInfo [], .exit 0 []] _ x_runs (by simp [InCall, invDepth]) rfl

end VerifiedCC.C.SemTestsCallSpec
