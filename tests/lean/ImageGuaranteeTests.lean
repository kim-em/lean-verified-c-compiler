/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.ImageGuarantee
import CallInTests
import VerifiedCC.Proof.CallSpec.TopLevel

/-! Non-vacuity of the image guarantee's statements
(`VerifiedCCSpec/ImageGuarantee.lean`, #240), on the unit
`uint64_t lffi_xor(uint64_t x) { return x ^ 0x5555555555555555UL; }`
of `CallInTests` (`LX`, proved `lffi_xor_spec`):

* **The premises are satisfiable.** `source_premises`: for the unit with
  the specification `xorSpec`, in an environment whose top-level caller
  permits nothing (`denyE`), the source premises of `ToImageStatement`
  hold at every link and loaded state: the proofs (a), startup (b),
  admission (c) and the absence of the placement fallback (d). The link
  premises it shares with the safe-program corollary are inhabited by a
  compiled unit in `CompiledLoadedTests.cc_premises`; the fixture that
  discharges every premise for one link is IMAGE-CHECK.md PR 7b.
* **Case (B) gives the specification at the machine.** `xor_machine_ret`:
  from `ImageGuarantee` for `xorSpec`, a machine behaviour that calls in
  and returns has its return register equal to its argument register
  xor `0x5555…` (`Abi.ArgsInAt`, `Abi.RetAt`), unless the environment
  broke its contract by then (case (A), or a violation inside the call)
  or the call is a callback (a call pending) whose source entry does not
  name `lffi_xor`. A call in from the top level always names it: the
  guarantee gives a symbol with a specification there.
* **Case (A) is not always available.** `callIn_no_violation`: at a
  concrete entry (`m0`, the argument 0, the environment `EnvSpec.any`)
  the call in is no violation of the environment, and the entry names
  `lffi_xor` (`CallInTests.Xor.symAddr`), so neither escape applies to
  that call. -/

namespace VerifiedCC.ImageGuaranteeTests

open LeanCFrontend VerifiedCC.Sem VerifiedCC.Target VerifiedCC.Compile VerifiedCC.Main
open VerifiedCC.C (Linked EnvSpec Mem Step State Event CallSpec SymAddr Sym)
open VerifiedCC.CallInTests.Xor
open VerifiedCC.C.SemTestsCallSpec (fn_target)

/-! ### The unit and the specifications -/

def xo : Opts :=
  { debugLines := false, debugPrefixMap := [], unitTag := "u", profile := VerifiedCC.C.Profile.base,
    codeModel := .nonPic }

abbrev xus : List (Opts × Ast.Program) := [(xo, unitX)]

theorem srcOf_xus : srcOf Target.x86_64_linux xus = LX := by
  simp only [srcOf, LX, List.map_cons, List.map_nil, Linked.mk.injEq, true_and]
  funext u
  cases u <;> simp [xo]

/-- `lffi_xor`'s specification, and none for any other symbol. -/
def xSpecs : Sym → Option CallSpec := fun s => if s = xSym then some xorSpec else none

/-! ### The premises are satisfiable -/

/-- An environment whose top-level caller permits nothing. -/
def denyE : EnvSpec := { topLevel := fun _ _ _ _ => False }

/-- The source of the unit. -/
abbrev SX : Linked := srcOf Target.x86_64_linux xus

theorem denyE_step {log : List Event} {m : Mem} {ev : Event} {s' : State}
    (h : Step SX denyE log (.wait [] m) (some ev) s') : s' = .envWrong := by
  cases h
  all_goals first | rfl | (exfalso; assumption)

/-- A state with no step ends every execution from it. -/
theorem star_dead {c c' : State × List Event} {t : List Event}
    (hd : ∀ l c'', ¬ (C.openLTS SX denyE).step c l c'') (h : Star (C.openLTS SX denyE) c t c') : c' = c ∧ t = [] := by
  cases h with
  | refl => exact ⟨rfl, rfl⟩
  | step hs _ => exact (hd _ _ hs).elim

theorem dead_wrong {c : State × List Event} (hc : c.1 = .wrong) : ∀ l c'', ¬ (C.openLTS SX denyE).step c l c'' := by
  intro l c'' h; have h1 := h.1; rw [hc] at h1; cases h1

theorem dead_trapped {c : State × List Event} (hc : c.1 = .trapped) : ∀ l c'', ¬ (C.openLTS SX denyE).step c l c'' := by
  intro l c'' h; have h1 := h.1; rw [hc] at h1; exact Proof.CallSpec.no_step_trapped h1

theorem dead_envWrong {c : State × List Event} (hc : c.1 = .envWrong) :
    ∀ l c'', ¬ (C.openLTS SX denyE).step c l c'' := by
  intro l c'' h; have h1 := h.1; rw [hc] at h1; exact Proof.CallSpec.no_step_envWrong h1

/-- From a waiting state with nothing pending, `denyE`'s executions stay
there, trap, or end in the environment's violation. -/
theorem denyE_star {c c' : State × List Event} {t : List Event} (h : Star (C.openLTS SX denyE) c t c') :
    ∀ m, c.1 = .wait [] m → (c'.1 = .wait [] m ∧ t = []) ∨ c'.1 = .trapped ∨ c'.1 = .envWrong := by
  induction h with
  | refl => exact fun _ hc => .inl ⟨hc, rfl⟩
  | @step c₀ c₁ c₂ l tr hs hr ih =>
    intro m hc
    have h1 := hs.1
    rw [hc] at h1
    cases l with
    | none =>
      rcases Proof.CallSpec.step_wait_silent h1 with he | he
      · simpa using ih m he
      · obtain ⟨rfl, -⟩ := star_dead (dead_trapped he) hr
        exact .inr (.inl he)
    | some ev =>
      obtain ⟨rfl, -⟩ := star_dead (dead_envWrong (denyE_step h1)) hr
      exact .inr (.inr (denyE_step h1))

theorem objDefs_LX (s : Sym) : LX.objDefs s = [] := by
  rcases s with ⟨_ | u, n⟩
  · simp [Linked.objDefs, Linked.objDecls, Linked.unitsOf, LX, unitX]
  · simp only [Linked.objDefs, Linked.objDecls, Linked.unitsOf, LX]
    cases u <;> simp [unitX]

/-- With no static object, the static initialisers are defined. -/
theorem startupOK_LX (m : Mem) : C.StartupOK LX m :=
  ⟨fun s _ d hd => by simp [objDefs_LX] at hd, fun s _ d hd => by simp [objDefs_LX] at hd⟩

/-- A source start matching an image is a waiting state with nothing
pending, or `.wrong`. -/
theorem imageStart_state {L : Link.Linked} {s₀ : MachineState} {c₀ : C.State × List Event}
    (h : ImageStart Target.x86_64_linux xus L s₀ c₀) : (∃ m, c₀.1 = .wait [] m) ∨ c₀.1 = .wrong := by
  obtain ⟨-, -, m, -, -, h⟩ := h
  rcases h with ⟨-, h⟩ | ⟨-, h⟩
  · exact .inl ⟨_, h⟩
  · exact .inr h

/-- A `denyE` execution from a source start matching an image reaches a
waiting configuration only with nothing pending. -/
theorem reach_wait {L : Link.Linked} {s₀ : MachineState} {c₀ : C.State × List Event} {t : List Event}
    {c : C.State × List Event} {stk : List C.Frame} {m : Mem} (hs : ImageStart Target.x86_64_linux xus L s₀ c₀)
    (h : Star (C.openLTS SX denyE) c₀ t c) (hc : c.1 = .wait stk m) : stk = [] := by
  rcases imageStart_state hs with ⟨m₀, hm₀⟩ | hw
  · rcases denyE_star h m₀ hm₀ with ⟨he, -⟩ | he | he <;> rw [hc] at he
    · cases he; rfl
    · cases he
    · cases he
  · obtain ⟨rfl, -⟩ := star_dead (dead_wrong hw) h
    rw [hc] at hw; cases hw

/-- **The source premises of `ToImageStatement` are satisfiable**: for
`lffi_xor` with `xorSpec`, in `denyE`, at every link `L` and loaded state
`s₀`: (a) the proofs, (b) startup, (c) admission and (d) no placement
fallback. -/
theorem source_premises (L : Link.Linked) (s₀ : MachineState) :
    (∀ sym spec, xSpecs sym = some spec → C.CImplements SX denyE sym spec) ∧
      StartupDefined xus L s₀ ∧ Admits xus denyE L s₀ xSpecs ∧ NoEnvPlaceUB xus denyE L s₀ := by
  refine ⟨fun sym spec h => ?_, fun m _ _ => ?_, ?_, ?_⟩
  · unfold xSpecs at h
    split at h
    · rename_i hs; cases h; subst hs; rw [show SX = LX from srcOf_xus]; exact lffi_xor_spec denyE
    · cases h
  · show C.StartupOK SX _
    rw [show SX = LX from srcOf_xus]; exact startupOK_LX _
  · rintro stk m log fa args ops lo top ⟨c₀, hs, hst, m₁, -, hok⟩
    obtain rfl := reach_wait hs hst rfl
    exact (hok : False).elim
  · intro c₀ t c l c' hs hst hstep hub
    have hub' : c'.1 = .wrong := by
      have := hub; simp only [C.openLTS] at this; split at this <;> first | assumption | exact this.elim
    rcases imageStart_state hs with ⟨m₀, hm₀⟩ | hw
    · rcases denyE_star hst m₀ hm₀ with ⟨he, -⟩ | he | he
      · have h1 := hstep.1
        rw [he] at h1
        cases l with
        | none =>
          rcases Proof.CallSpec.step_wait_silent h1 with h2 | h2 <;> rw [hub'] at h2 <;> cases h2
        | some ev =>
          have h2 := denyE_step h1
          rw [hub'] at h2; cases h2
      · exact (dead_trapped he _ _ hstep).elim
      · exact (dead_envWrong he _ _ hstep).elim
    · obtain ⟨rfl, -⟩ := star_dead (dead_wrong hw) hst
      exact (dead_wrong hw _ _ hstep).elim

/-! ### Case (B) gives the specification at the machine -/

theorem chop_append {α ε : Type} {R : α → List ε → Prop} {a a' : List α} {b b' : List ε}
    (h : Chop R a b) (h' : Chop R a' b') : Chop R (a ++ a') (b ++ b') := by
  induction h with
  | nil => simpa using h'
  | cons he _ ih => simpa [List.append_assoc] using Chop.cons he ih

/-- A state that ends the process, possibly after emitting events. -/
def Ending : State → Prop
  | .halted => True
  | .emit _ s => Ending s
  | _ => False

/-- A step that is no `exit` or `abort` reaches an ending state only from
one. -/
theorem ending_pred {L : Linked} {E : EnvSpec} {log : List Event} {x x' : State} {l : Option Event}
    (h : Step L E log x l x') (he : ∀ s ops, l ≠ some (.exit s ops)) (ha : ∀ ops, l ≠ some (.abort ops))
    (hp : Ending x') : Ending x := by
  cases h
  case call h' => cases h' <;> simp [Ending] at hp
  case exit => exact (he _ _ rfl).elim
  case abort => exact (ha _ rfl).elim
  case emitCons => exact hp
  case emitNil => exact hp
  all_goals first | (simp [Ending] at hp) | (by_cases hb : ‹Bool› = true <;> simp [hb, Ending] at hp)

theorem ending_star {L : Linked} {E : EnvSpec} {c c' : State × List Event} {t : List Event}
    (h : Star (C.openLTS L E) c t c') (hn : ∀ e ∈ t, (∀ s ops, e ≠ .exit s ops) ∧ ∀ ops, e ≠ .abort ops)
    (hp : Ending c'.1) : Ending c.1 := by
  induction h with
  | refl => exact hp
  | @step c₀ c₁ _ l tr hs _ ih =>
    refine ending_pred hs.1 (fun s ops hl => ?_) (fun ops hl => ?_) (ih (fun e he => hn e (by simp [he])) hp)
    · subst hl; exact (hn _ (by simp)).1 s ops rfl
    · subst hl; exact (hn _ (by simp)).2 ops rfl

/-- **From `ImageGuarantee` for `xorSpec`, a machine call in that returns
returns its argument xor `0x5555…`**, in the registers (`Abi.ArgsInAt`,
`Abi.RetAt`), unless a source execution from the start shows the
environment's violation by the return (case (A), or a violation inside
the call), or the call is a callback (a call pending) whose source entry
does not name `lffi_xor`; from the top level, (B) names it. -/
theorem xor_machine_ret {units : List (Opts × Ast.Program)} {E : EnvSpec} {L : Link.Linked}
    {st : Link.Linked.Stack} {s₀ : MachineState} (hG : ImageGuarantee units E L st s₀ xSpecs) :
    ∃ c₀, ImageStart Target.x86_64_linux units L s₀ c₀ ∧
      ∀ tp pc d lo top ops d',
        Behaves (Open.lts (Open.image L st (ifaceOf Target.x86_64_linux units))) (Open.init s₀)
          (.term (tp ++ [.callIn pc d lo top ops, .retOut d'])) →
        (∃ tr, Behaves (C.openLTS (srcOf Target.x86_64_linux units) E) c₀ (.envBad tr) ∧
          ∃ tt ts, tt <+: tp ++ [.callIn pc d lo top ops, .retOut d'] ∧
            Chop (abiRel Target.x86_64_linux units L st) tt ts ∧ tr <+: ts) ∨
        (∃ ts c stk m fa ops', Star (C.openLTS (srcOf Target.x86_64_linux units) E) c₀ ts c ∧
          c.1 = .wait stk m ∧ stk ≠ [] ∧ ¬ SymAddr (srcOf Target.x86_64_linux units) E m ops' xSym fa) ∨
        ∃ w, Abi.ArgsInAt [.mk 64 w] d top ∧ Abi.RetAt (some (.mk 64 (w ^^^ xorConst))) d' := by
  obtain ⟨c₀, hs, -, hcall⟩ := hG
  refine ⟨c₀, hs, fun tp pc d lo top ops d' hbt => ?_⟩
  have hp : (Beh.term (tp ++ [Abi.X64Event.callIn pc d lo top ops, .retOut d'])).HasPrefix
      (tp ++ [.callIn pc d lo top ops]) := ⟨[.retOut d'], by simp⟩
  rcases hcall _ hbt tp pc d lo top ops hp with
    ⟨tr, hb, tt, ts, h1, h2, h3⟩ | ⟨ts, c, stk, m, fa, args, ops', lo', top', bt', bs, hch, hst, hc, hR, hT, htop, hbt',
      hbs, hbsp, hperm⟩
  · exact .inl ⟨tr, hb, tt, ts, h1.trans ⟨[.retOut d'], by simp⟩, h2, h3⟩
  by_cases hsa : SymAddr (srcOf Target.x86_64_linux units) E m ops' xSym fa
  case neg =>
    by_cases hstk : stk = []
    · obtain ⟨sym, spec, hsp, hsa'⟩ := htop hstk
      unfold xSpecs at hsp
      split at hsp
      · rename_i he; subst he; exact (hsa hsa').elim
      · cases hsp
    · exact .inr (.inl ⟨ts, c, stk, m, fa, ops', hst, hc, hstk, hsa⟩)
  have hT' := hT xSym xorSpec (by simp [xSpecs]) hsa
  -- The machine behaviour after `tp`.
  have hbt'' : bt' = .term [.callIn pc d lo top ops, .retOut d'] := by
    cases bt' <;> simp [prependBeh] at hbt'
    subst hbt'; rfl
  subst hbt''
  -- The call in's arguments.
  have hargs : Abi.ArgsInAt args d top := by
    cases hR with
    | one h => exact h.2.2.1
  rcases hperm with hsame | ⟨tr, rfl, hpre⟩ | ⟨tt, tr, hf, -⟩
  · -- The same behaviour: the source returns too.
    cases bs <;> simp only [Beh.SameBy] at hsame
    rename_i trs
    · cases hsame with
      | cons hci hrest =>
        cases hrest with
        | cons hro hnil =>
          cases hnil
          cases hci with
          | one hci =>
            cases hro with
            | one hro =>
              rename_i c1 c2
              cases c2 <;> simp [Abi.AbiMatch] at hro
              rename_i v sn
              simp only [Beh.HasPrefix, List.singleton_append, List.cons_prefix_cons, List.nil_prefix,
                and_true] at hbsp
              subst hbsp
              cases hbs with
              | term hstar hfin =>
                obtain ⟨s, lg⟩ := c
                simp only at hc
                subst hc
                rename_i s'
                have hstar' : Star (C.openLTS (srcOf Target.x86_64_linux units) E) (.wait stk m, lg)
                    (.callIn fa args ops' lo' top' :: [] ++ [.retOut v sn]) s' := by simpa using hstar
                have hw : ∃ stk' m', s'.1 = .wait stk' m' := by
                  simp only [C.openLTS] at hfin
                  split at hfin
                  · exact ⟨_, _, by assumption⟩
                  · exfalso
                    have := ending_star hstar (by simp) (by rename_i h; rw [h]; trivial)
                    simp [Ending] at this
                  · exact hfin.elim
                obtain ⟨stk', m', hw⟩ := hw
                obtain ⟨w, hw', hr⟩ := hT'.ret [] v sn s' stk' m' hstar' rfl hw
                subst hw'
                exact .inr (.inr ⟨w, hargs, hr ▸ hro.1⟩)
  · -- A violation after the call in.
    obtain ⟨tt, ts', htt, hch', htr⟩ := hpre
    refine .inl ⟨ts ++ tr, ?_, tp ++ tt, ts ++ ts', ?_, chop_append hch hch', ?_⟩
    · cases hbs with
      | envBad hstar he => exact .envBad (by simpa using Star.trans hst hstar) he
    · exact (List.prefix_append_right_inj tp).mpr htt
    · exact (List.prefix_append_right_inj ts).mpr htr
  · cases hf

/-! ### Case (A) is not always available -/

/-- **At a concrete entry, the call in is no violation of the
environment**: the call in at 64 with the argument 0 and no operations,
from `lffi_xor`'s memory `m0`, in `EnvSpec.any`, takes no step to the
violation state, so a behaviour that breaks the environment's contract
there is not available to the machine behaviour making this call
(case (A)); and the entry names `lffi_xor` (`symAddr`). -/
theorem callIn_no_violation :
    ¬ Step LX EnvSpec.any [] (.wait [] m0) (some (.callIn 64 [.mk 64 0] [] 0 0)) .envWrong ∧
      SymAddr LX EnvSpec.any m0 [] xSym 64 := by
  refine ⟨fun h => ?_, symAddr⟩
  cases h with
  | envBad hv =>
    rcases hv with ⟨-, hbad⟩ | ⟨m₁, hops, -, hor⟩
    · cases hbad
    · cases hops
      obtain ⟨u, d, body, -, hsym⟩ := symAddr
      obtain ⟨ht, huniq⟩ := hsym m0 .nil
      rcases hor with hok | hno | ⟨u', d', body', ht', hin⟩ | hmeet
      · exact hok trivial
      · exact hno ⟨_, _, _, ht⟩
      · obtain ⟨rfl, rfl, rfl⟩ := fn_target hdef ht'
        exact hin ⟨_, _, _, .scalar rfl decode⟩
      · exact Mem.not_envMeets_zero _ _ hmeet
  | asmBad hv => exact hv

end VerifiedCC.ImageGuaranteeTests
