/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.ImageGuarantee
import CallInTests
import VerifiedCC.Proof.CallSpec.TopLevel
import VerifiedCC.C.RetainedFacts

/-! Non-vacuity of the image guarantee's statements
(`VerifiedCCSpec/ImageGuarantee.lean`, #240), on the unit
`uint64_t lffi_xor(uint64_t x) { return x ^ 0x5555555555555555UL; }`
of `CallInTests` (`LX`, proved `lffi_xor_spec`):

* **The premises are satisfiable.** `source_premises`: for the unit with
  the specification `xorSpec`, in an environment whose top-level caller
  permits nothing (`denyE A`, with any image area `A`, so one covering a
  link's footprint), the source premises of `ToImageStatement` hold at
  every link and loaded state: the proofs (a), startup (b), admission (c)
  and the absence of the placement fallback (d). Of the link premises it
  shares with the safe-program corollary, `CompiledLoadedTests.cc_premises`
  gives a compiled unit's `LinkedFrom` and `Open.LinkLoaded` (under its
  own conditions); the fixture that discharges every premise for one
  link, source well-formedness and footprint coverage included, is
  IMAGE-CHECK.md PR 7b.
* **The invariant-relative form's further premises are satisfiable.**
  `from_premises`: in `denyE A`, for `Mem.EnvClosed`, the
  `C.CImplementsFrom` proofs, the invariant of every pinned startup
  memory, `EnvKeeps` and `EntriesSpecified` (vacuously: `denyE` permits
  no call in; an admitted, specified entry is the joint fixture's).
* **Case (B) gives the specification at the machine.** `xor_machine_ret`:
  from `ImageGuarantee` for `xorSpec`, a terminating machine behaviour
  that ends with a call in, memory accesses (a compiled return reads its
  return slot) and the return to the environment has its return register equal to its argument register xor `0x5555…`
  (`Abi.ArgsInAt`, `Abi.RetAt`), unless the environment broke its
  contract by then (`EnvViolatedBy`, or a violation inside the call) or
  the call is a callback (a call pending) whose source entry, related to
  this call in after the events `tp` are chopped, does not name
  `lffi_xor`. A call in from the top level always names it: the
  guarantee gives a symbol with a specification there.
* **Case (A) is not always available.** `case_A_unavailable`: from
  `lffi_xor`'s waiting configuration (`m0`, a synthetic memory: with no
  handoff view it is no startup memory, `C.InitMem`; the joint fixture
  supplies a pinned one), in `EnvSpec.any`, a machine call in at its
  address with no operations, in any machine data and at any layout
  witness, satisfies no instance of case (A) (`EnvViolatedBy`): no source
  execution reaches the environment's violation after a trace that is a
  prefix of a chop of a prefix of it (the matched call in, the uncovered
  one, or nothing).
* **Case (A) is available when the contract is broken.**
  `case_A_available`: in `denyE A`, the same call in, with its argument
  in place, shows the violation, also as a strict prefix of a longer
  machine trace. -/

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
  simp only [srcOf, LX, List.map_cons, List.map_nil, Linked.mk.injEq, true_and, and_true]
  funext u
  cases u <;> simp [xo]

/-- `lffi_xor`'s specification, and none for any other symbol. -/
def xSpecs : Sym → Option CallSpec := fun s => if s = xSym then some xorSpec else none

/-! ### The premises are satisfiable -/

/-- An environment whose top-level caller permits nothing, with the image
area `A` (any area: a link's footprint, for the shared premise). -/
def denyE (A : Nat → Prop) : EnvSpec := { topLevel := fun _ _ _ _ => False, imageArea := A }

variable {A : Nat → Prop}

/-- `xus` has no common definition, so the resolved source is `LX`. -/
theorem srcAt_xus : srcAt Target.x86_64_linux xus [] = LX :=
  (srcAt_eq_srcOf [] (by decide)).2.trans srcOf_xus

/-- The source of the unit, as the link with no foreign component resolves it. -/
abbrev SX : Linked := srcAt Target.x86_64_linux xus []

theorem denyE_step {log : List Event} {m : Mem} {ev : Event} {s' : State}
    (h : Step SX (denyE A) log (.wait [] m) (some ev) s') : s' = .envWrong := by
  cases h
  all_goals first | rfl | (exfalso; assumption)

/-- A state with no step ends every execution from it. -/
theorem star_dead {c c' : State × List Event} {t : List Event}
    (hd : ∀ l c'', ¬ (C.openLTS SX (denyE A)).step c l c'') (h : Star (C.openLTS SX (denyE A)) c t c') : c' = c ∧ t = [] := by
  cases h with
  | refl => exact ⟨rfl, rfl⟩
  | step hs _ => exact (hd _ _ hs).elim

theorem dead_wrong {c : State × List Event} (hc : c.1 = .wrong) : ∀ l c'', ¬ (C.openLTS SX (denyE A)).step c l c'' := by
  intro l c'' h; have h1 := h.1; rw [hc] at h1; cases h1

theorem dead_trapped {c : State × List Event} (hc : c.1 = .trapped) : ∀ l c'', ¬ (C.openLTS SX (denyE A)).step c l c'' := by
  intro l c'' h; have h1 := h.1; rw [hc] at h1; exact Proof.CallSpec.no_step_trapped h1

theorem dead_envWrong {c : State × List Event} (hc : c.1 = .envWrong) :
    ∀ l c'', ¬ (C.openLTS SX (denyE A)).step c l c'' := by
  intro l c'' h; have h1 := h.1; rw [hc] at h1; exact Proof.CallSpec.no_step_envWrong h1

/-- From a waiting state with nothing pending, `denyE`'s executions stay
there, trap, or end in the environment's violation. -/
theorem denyE_star {c c' : State × List Event} {t : List Event} (h : Star (C.openLTS SX (denyE A)) c t c') :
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
    (h : ImageStart xus SX L s₀ c₀) : (∃ m, c₀.1 = .wait [] m) ∨ c₀.1 = .wrong := by
  obtain ⟨-, -, m, -, -, h⟩ := h
  rcases h with ⟨-, h⟩ | ⟨-, h⟩
  · exact .inl ⟨_, h⟩
  · exact .inr h

/-- A `denyE` execution from a source start matching an image reaches a
waiting configuration only with nothing pending. -/
theorem reach_wait {L : Link.Linked} {s₀ : MachineState} {c₀ : C.State × List Event} {t : List Event}
    {c : C.State × List Event} {stk : List C.Frame} {m : Mem} (hs : ImageStart xus SX L s₀ c₀)
    (h : Star (C.openLTS SX (denyE A)) c₀ t c) (hc : c.1 = .wait stk m) : stk = [] := by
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
theorem source_premises (A : Nat → Prop) (L : Link.Linked) (s₀ : MachineState) :
    (∀ sym spec, xSpecs sym = some spec → C.CImplements SX (denyE A) sym spec) ∧
      StartupDefined xus [] L s₀ ∧ Admits xus [] (denyE A) L s₀ xSpecs ∧ NoEnvPlaceUB xus [] (denyE A) L s₀ := by
  refine ⟨fun sym spec h => ?_, fun m _ _ => ?_, ?_, ?_⟩
  · unfold xSpecs at h
    split at h
    · rename_i hs; cases h; subst hs; rw [show SX = LX from srcAt_xus]; exact lffi_xor_spec (denyE A)
    · cases h
  · show C.StartupOK SX _
    rw [show SX = LX from srcAt_xus]; exact startupOK_LX _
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

/-- `prependBeh` on a reactive behaviour: the prefix's events come first,
the stream's from index `p.length` (its last prefix index and the first
of the stream). -/
theorem prependBeh_react_at : ∃ f, prependBeh [7, 8] (Beh.react (fun i => i + 100 : Nat → Nat)) = .react f ∧
    f 0 = 7 ∧ f 1 = 8 ∧ f 2 = 100 ∧ f 3 = 101 :=
  ⟨_, rfl, rfl, rfl, rfl, rfl⟩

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

theorem chop_split {α ε : Type} {R : α → List ε → Prop} {a b : List α} {t : List ε} (h : Chop R (a ++ b) t) :
    ∃ t₁ t₂, t = t₁ ++ t₂ ∧ Chop R a t₁ ∧ Chop R b t₂ := by
  induction a generalizing t with
  | nil => exact ⟨[], t, rfl, .nil, h⟩
  | cons x a ih =>
    cases h with
    | cons he hr =>
      obtain ⟨t₁, t₂, rfl, h₁, h₂⟩ := ih hr
      exact ⟨_ ++ t₁, t₂, by simp, .cons he h₁, h₂⟩

/-- A source event of a memory access: a volatile access, or `forbidden`. -/
def AccEv : Event → Prop
  | .vol .. => True
  | .volRMW .. => True
  | .forbidden => True
  | _ => False

theorem accsMatch_accEv {X : Abi.Ctx} {x : Bool} {accs : List Abi.Access} {cs : List Event}
    (h : Abi.AccsMatch X x accs cs) : ∀ e ∈ cs, AccEv e := by
  induction h with
  | nil => simp
  | skip _ _ ih => exact ih
  | vol _ _ _ _ ih => intro e he; simp at he; rcases he with rfl | he; trivial; exact ih e he
  | xchg _ _ _ _ _ ih => intro e he; simp at he; rcases he with rfl | he; trivial; exact ih e he
  | rmw => rename_i ih; intro e he; simp at he; rcases he with rfl | he; trivial; exact ih e he
  | forbidden => intro e he; simp at he; subst he; trivial

/-- The chop of memory events is made of access events. -/
theorem chop_mem_accEv {units : List (Opts × Ast.Program)} {L : Link.Linked} {st : Link.Linked.Stack}
    {foreign : List Link.Component} {mid : List Abi.X64Event} {t : List Event}
    (h : Chop (abiRel (Open.ifaceOf (srcAt Target.x86_64_linux units foreign) (units.map (·.1.unitTag))) L st) mid t)
    (hm : ∀ e ∈ mid, ∃ x accs, e = .mem x accs) : ∀ e ∈ t, AccEv e := by
  induction h with
  | nil => simp
  | @cons x b tt ts he _ ih =>
    intro e hin
    rcases List.mem_append.mp hin with hin | hin
    · obtain ⟨x', accs, rfl⟩ := hm x (by simp)
      cases he with
      | one hc => rename_i c; cases c <;> simp [Abi.AbiMatch] at hc
      | mem hc => exact accsMatch_accEv hc e hin
    · exact ih (fun e he => hm e (by simp [he])) e hin

theorem invDepth_accEv {t : List Event} (h : ∀ e ∈ t, AccEv e) (d : Nat) : C.invDepth d t = some d := by
  induction t with
  | nil => rfl
  | cons e t ih =>
    have he := h e (by simp)
    have ht := ih (fun e he => h e (by simp [he]))
    cases e <;> simp [AccEv] at he <;> cases d <;> simp [C.invDepth, ht]

/-- **From `ImageGuarantee` for `xorSpec`, a machine call in followed by
memory accesses (`mid`, the return slot's read among them) and the
return that ends a terminating trace returns its argument xor
`0x5555…`**, in the registers (`Abi.ArgsInAt`, `Abi.RetAt`), unless a
source execution from the start shows the environment's violation by the
return (case (A), or a violation inside the call), or the call is a
callback (a call pending) whose source entry, related to this call in,
does not name `lffi_xor`; from the top level, (B) names it. -/
theorem xor_machine_ret {units : List (Opts × Ast.Program)} {E : EnvSpec} {L : Link.Linked}
    {st : Link.Linked.Stack} {s₀ : MachineState} {foreign : List Link.Component}
    (hG : ImageGuarantee units foreign E L st s₀ xSpecs) :
    ∃ c₀, ImageStart units (srcAt Target.x86_64_linux units foreign) L s₀ c₀ ∧
      ∀ tp pc d lo top ops mid d', (∀ e ∈ mid, ∃ x accs, e = .mem x accs) →
        Behaves (Open.lts (Open.image L st (Open.ifaceOf (srcAt Target.x86_64_linux units foreign) (units.map (·.1.unitTag))))) (Open.init s₀)
          (.term (tp ++ .callIn pc d lo top ops :: mid ++ [.retOut d'])) →
        EnvViolatedBy units foreign E L st c₀ (tp ++ .callIn pc d lo top ops :: mid ++ [.retOut d']) ∨
        (∃ ts c stk m fa args ops' lo' top', Chop (abiRel (Open.ifaceOf (srcAt Target.x86_64_linux units foreign) (units.map (·.1.unitTag))) L st) tp ts ∧
          Star (C.openLTS (srcAt Target.x86_64_linux units foreign) E) c₀ ts c ∧
          abiRel (Open.ifaceOf (srcAt Target.x86_64_linux units foreign) (units.map (·.1.unitTag))) L st (.callIn pc d lo top ops) [.callIn fa args ops' lo' top'] ∧
          c.1 = .wait stk m ∧ stk ≠ [] ∧ ¬ SymAddr (srcAt Target.x86_64_linux units foreign) E m ops' xSym fa) ∨
        ∃ w, Abi.ArgsInAt [.mk 64 w] d top ∧ Abi.RetAt (some (.mk 64 (w ^^^ xorConst))) d' := by
  obtain ⟨c₀, hs, -, hcall⟩ := hG
  refine ⟨c₀, hs, fun tp pc d lo top ops mid d' hmid hbt => ?_⟩
  have hp : (Beh.term (tp ++ Abi.X64Event.callIn pc d lo top ops :: mid ++ [.retOut d'])).HasPrefix
      (tp ++ [.callIn pc d lo top ops]) := ⟨mid ++ [.retOut d'], by simp⟩
  rcases hcall _ hbt tp pc d lo top ops hp with
    ⟨tr, hb, tt, ts, h1, h2, h3⟩ | ⟨ts, c, stk, m, fa, args, ops', lo', top', bt', bs, hch, hst, hc, hR, hT, htop, hbt',
      hbs, hbsp, hperm⟩
  · exact .inl ⟨tr, hb, tt, ts, h1.trans ⟨mid ++ [.retOut d'], by simp⟩, h2, h3⟩
  by_cases hsa : SymAddr (srcAt Target.x86_64_linux units foreign) E m ops' xSym fa
  case neg =>
    by_cases hstk : stk = []
    · obtain ⟨sym, spec, hsp, hsa'⟩ := htop hstk
      unfold xSpecs at hsp
      split at hsp
      · rename_i he; subst he; exact (hsa hsa').elim
      · cases hsp
    · exact .inr (.inl ⟨ts, c, stk, m, fa, args, ops', lo', top', hch, hst, hR, hc, hstk, hsa⟩)
  have hT' := hT xSym xorSpec (by simp [xSpecs]) hsa
  -- The machine behaviour after `tp`.
  have hbt'' : bt' = .term (.callIn pc d lo top ops :: mid ++ [.retOut d']) := by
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
        obtain ⟨tm, tr', rfl, hcm, hro⟩ := chop_split hrest
        have hacc := chop_mem_accEv hcm hmid
        cases hro with
        | cons hro hnil =>
          cases hnil
          cases hci with
          | one hci =>
            cases hro with
            | one hro =>
              rename_i c1 c2
              cases c2 <;> simp [Abi.AbiMatch] at hro
              rename_i v sn
              simp only [Beh.HasPrefix, List.cons_append, List.cons_prefix_cons,
                List.nil_prefix, and_true] at hbsp
              subst hbsp
              cases hbs with
              | term hstar hfin =>
                obtain ⟨s, lg⟩ := c
                simp only at hc
                subst hc
                rename_i s'
                have hstar' : Star (C.openLTS (srcAt Target.x86_64_linux units foreign) E) (.wait stk m, lg)
                    (.callIn fa args ops' lo' top' :: tm ++ [.retOut v sn]) s' := by simpa using hstar
                have hw : ∃ stk' m', s'.1 = .wait stk' m' := by
                  simp only [C.openLTS] at hfin
                  split at hfin
                  · exact ⟨_, _, by assumption⟩
                  · exfalso
                    have hn : ∀ e ∈ Event.callIn fa args ops' lo' top' :: tm ++ [.retOut v sn],
                        (∀ s ops, e ≠ .exit s ops) ∧ ∀ ops, e ≠ .abort ops := by
                      intro e he
                      simp only [List.cons_append, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at he
                      rcases he with rfl | he | rfl
                      · simp
                      · have := hacc e he
                        cases e <;> simp only [AccEv] at this <;> simp
                      · simp
                    have := ending_star hstar' hn (by rename_i h; rw [h]; trivial)
                    simp [Ending] at this
                  · exact hfin.elim
                obtain ⟨stk', m', hw⟩ := hw
                obtain ⟨w, hw', hr⟩ := hT'.ret tm v sn s' stk' m' hstar' (invDepth_accEv hacc 0) hw
                subst hw'
                exact .inr (.inr ⟨w, hargs, hr ▸ hro.1⟩)
  · -- A violation after the call in.
    obtain ⟨tt, ts', htt, hch', htr⟩ := hpre
    refine .inl ⟨ts ++ tr, ?_, tp ++ tt, ts ++ ts', ?_, chop_append hch hch', ?_⟩
    · cases hbs with
      | envBad hstar he => exact .envBad (by simpa using Star.trans hst hstar) he
    · simpa using (List.prefix_append_right_inj tp).mpr htt
    · exact (List.prefix_append_right_inj ts).mpr htr
  · cases hf

/-! ### Case (A) is not always available -/

section CaseA

open VerifiedCC.C (Frame CallerStack Act recordEv)
open VerifiedCC.Logic (Exec)

/-- One labelled event: silent steps, the event's step, silent steps. -/
theorem star_one {σ ε : Type} {L : LTS σ ε} {c c' : σ} {e : ε} (h : Star L c [e] c') :
    ∃ c₁ c₂, Star L c [] c₁ ∧ L.step c₁ (some e) c₂ ∧ Star L c₂ [] c' := by
  generalize ht : [e] = t at h
  induction h with
  | refl => cases ht
  | @step c₀ c₁ _ l tr hs hr ih =>
    cases l with
    | none =>
      obtain ⟨a, b, h1, h2, h3⟩ := ih (by simpa using ht)
      exact ⟨a, b, by simpa using Star.step hs h1, h2, h3⟩
    | some e' =>
      simp only [Option.toList_some, List.singleton_append, List.cons.injEq] at ht
      obtain ⟨rfl, rfl⟩ := ht
      exact ⟨_, _, .refl _, hs, hr⟩

theorem star_nil_cases {σ ε : Type} {L : LTS σ ε} {c c' : σ} {t : List ε} (h : Star L c t c') (ht : t = []) :
    c' = c ∨ ∃ c₁, L.step c none c₁ ∧ Star L c₁ [] c' := by
  cases h with
  | refl => exact .inl rfl
  | step hs hr =>
    rename_i l tr
    cases l <;> simp at ht
    subst ht
    exact .inr ⟨_, hs, hr⟩

/-- Silent steps from a waiting state keep it, or trap, and keep the log. -/
theorem silent_wait {L : Linked} {E : EnvSpec} {c c' : State × List Event} {t : List Event}
    (h : Star (C.openLTS L E) c t c') (ht : t = []) {stk : List Frame} {m : Mem} (hc : c.1 = .wait stk m) :
    (c'.1 = .wait stk m ∨ c'.1 = .trapped) ∧ c'.2 = c.2 := by
  induction h with
  | refl => exact ⟨.inl hc, rfl⟩
  | @step c₀ c₁ _ l tr hs hr ih =>
    cases l with
    | some _ => simp at ht
    | none =>
      have h1 := hs.1
      rw [hc] at h1
      rcases Proof.CallSpec.step_wait_silent h1 with he | he
      · obtain ⟨h, h2⟩ := ih (by simpa using ht) he
        exact ⟨h, h2.trans (by simp [hs.2])⟩
      · cases hr with
        | refl => exact ⟨.inr he, by simp [hs.2]⟩
        | step hs' _ =>
          have := hs'.1; rw [he] at this; exact (Proof.CallSpec.no_step_trapped this).elim

/-- From a return to a caller stack with no result object, every silent
step is undefined behaviour or a placement refusal. -/
theorem ret_silent {L : Linked} {E : EnvSpec} {log : List Event} {v : C.Val} {k : C.Cont} {a : Act}
    {stk : List Frame} {m : Mem} {s' : State} (hd : a.resDest = none) (hs : CallerStack stk)
    (h : Step L E log (.ret v k a stk m) none s') : s' = .wrong ∨ s' = .refused := by
  cases h
  all_goals first | exact .inl rfl | exact .inr rfl | (simp [CallerStack] at hs; done) | exact nomatch hd.symm.trans ‹a.resDest = some _›

/-- Silent executions from an `Exec` state whose goal states step
silently only to undefined behaviour or a placement refusal never reach
the environment's violation. -/
theorem exec_silent {L : Linked} {E : EnvSpec} {log : List Event} {Q : State → Prop} {s : State}
    (hE : Exec L E log Q s) (hQ : ∀ s, Q s → ∀ s', Step L E log s none s' → s' = .wrong ∨ s' = .refused)
    (hQ' : ∀ s, Q s → s ≠ .envWrong) {c : State × List Event} (h : Star (C.openLTS L E) (s, log) [] c) :
    c.1 ≠ .envWrong := by
  induction hE generalizing c with
  | @done s hq =>
    rcases star_nil_cases h rfl with rfl | ⟨c₁, hs, hr⟩
    · exact hQ' _ hq
    · have := hQ _ hq _ hs.1
      rcases star_nil_cases hr rfl with rfl | ⟨c₂, hs', -⟩
      · rcases this with h | h <;> simp [h]
      · have h2 := hs'.1; rcases this with h | h <;> (rw [h] at h2; cases h2)
  | @step s hp hl _ ih =>
    rcases star_nil_cases h rfl with rfl | ⟨⟨c₁s, c₁l⟩, hs, hr⟩
    · obtain ⟨s', hs'⟩ := hp
      intro he; simp only at he; subst he; cases hs'
    · have hl' : c₁l = log := by simpa using hs.2
      subst hl'
      exact ih c₁s hs.1 hr

theorem m0_not_meets (lo top : Nat) : ¬ m0.EnvMeets lo top := by
  rintro ⟨b, blk, a, hb, -, ho, -⟩
  obtain ⟨rfl, rfl⟩ := VerifiedCC.C.SemTestsCallSpec.fnMem_block hb
  cases ho

theorem m0_ops {m₁ : Mem} {A : Nat → Prop} (h : m0.EnvOps A [] m₁) : m₁ = m0 := by
  cases h; rfl

/-- The decoding of the argument `w`. -/
theorem decodeW (w : BitVec 64) : C.OfAbiList LX.target (LX.comps 0) (LX.enums 0) m0
    (xBody.params.toList.map (·.incoming.ty.nonAtomic)) [.mk 64 w] m0 [.int w.toNat] :=
  .cons (C.OfAbi.int (k := .ulong) (n := 8) (v := w) (by decide) rfl rfl) .nil

/-- A call in at 64 whose arguments are where the psABI puts them has no
argument the environment did not pass: `lffi_xor`'s one argument is in a
register. -/
theorem args_of_shape {vs : List C.AbiVal} {d : MachineData} {top : Nat} (ha : Abi.ArgsInAt vs d top)
    (hs : C.inShapes LX 0 xF xBody = vs.map (fun a => some a.shape)) : ∃ w, vs = [.mk 64 w] := by
  have h1 : C.inShapes LX 0 xF xBody = [some (.int 64)] := by decide
  rw [h1] at hs
  match vs, hs with
  | [v], hs =>
    simp only [List.map_cons, List.map_nil, List.cons.injEq, Option.some.injEq, and_true] at hs
    cases v with
    | mk w b => simp [C.AbiVal.shape] at hs; subst hs; exact ⟨b, rfl⟩
    | sse _ _ => simp [C.AbiVal.shape] at hs
    | agg _ => simp [C.AbiVal.shape] at hs
    | unread isSse w =>
      cases isSse <;> simp [C.AbiVal.shape] at hs
      subst hs
      obtain ⟨tys, htys, -, h⟩ := ha
      simp [Abi.abiTy] at htys
      subst htys
      have := h 0 _ _ rfl rfl
      simp [Abi.Readable, C.AbiVal.isUnread] at this
  | [], hs => simp at hs
  | _ :: _ :: _, hs => simp at hs

/-- From `lffi_xor`'s waiting configuration, no execution whose trace is
the one event `ev` (silent steps around it included), a call in at 64
with no operations whose arguments are where the psABI puts them or an
uncovered call in at 64, reaches the environment's violation. A silent
execution alone is `silent_wait`'s. -/
theorem no_violation_one {ev : Event} {c : State × List Event}
    (hev : (∃ vs lo w, ev = .callIn 64 vs [] lo w ∧ ∃ d top, Abi.ArgsInAt vs d top) ∨ ev = .callInUncovered 64 [])
    (h : Star (C.openLTS LX EnvSpec.any) (.wait [] m0, []) [ev] c) : c.1 ≠ .envWrong := by
  obtain ⟨c₁, c₂, h1, h2, h3⟩ := star_one h
  obtain ⟨hw | hw, hl⟩ := silent_wait h1 rfl rfl
  · obtain ⟨s₁, l₁⟩ := c₁
    simp only at hw hl
    subst hw hl
    obtain ⟨s₂, l₂⟩ := c₂
    obtain ⟨hs, hl₂⟩ := h2
    simp only [List.nil_append, Option.toList_some] at hl₂ hs
    subst hl₂
    -- After undefined behaviour, nothing.
    have wrong_end : s₂ = .wrong → c.1 ≠ .envWrong := by
      intro hw
      subst hw
      rcases star_nil_cases h3 rfl with rfl | ⟨_, hs', -⟩
      · simp
      · exact absurd hs'.1 (by intro h; cases h)
    obtain ⟨u₀, d₀, b₀, -, hsym⟩ := symAddr
    obtain ⟨ht₀, -⟩ := hsym m0 .nil
    rcases hev with ⟨vs, lo, w, rfl, d, top, hargs⟩ | rfl
    · cases hs
      case callIn =>
        obtain rfl := m0_ops ‹Mem.EnvOps _ m0 [] _›
        obtain ⟨rfl, rfl, rfl⟩ := fn_target hdef ‹C.CallInTarget LX m0 64 _ _ _›
        obtain ⟨hd, rfl⟩ := (‹C.InArgs LX m0 _ _ _ _ _ _ _›).scalar_of_retInMem (by decide)
        have hb := ‹C.BindParams LX _ _ _ _ _ _ _›
        obtain ⟨w', rfl, hE⟩ := xor_body "lffi.c" 31 [unitX] _ EnvSpec.any xF [] [] 64 _ [] lo w m0 _ _ _ _ _ hd hb
        have hres := (VerifiedCC.Logic.CallIn.bindParams_act hb).2.2
        have hcs : CallerStack (recordEv [] (.callIn 64 [.mk 64 w'] [] lo w)) := VerifiedCC.Logic.CallIn.callerStack_recordEv (stk := []) trivial _
        refine exec_silent (L := LX) (log := [.callIn 64 [.mk 64 w'] [] lo w]) hE ?_ ?_ h3
        · rintro _ ⟨x, k, rfl, -, -⟩ s' hs'
          exact ret_silent hres hcs hs'
        · rintro _ ⟨x, k, rfl, -, -⟩ he
          cases he
      case callInVol =>
        obtain rfl := m0_ops ‹Mem.EnvOps _ m0 [] _›
        obtain ⟨rfl, rfl, rfl⟩ := fn_target hdef ‹C.CallInTarget LX m0 64 _ _ _›
        exact absurd ‹C.hasVolParam _ = true› (by decide)
      case callInUB => exact wrong_end rfl
      case envPlaceUB => exact wrong_end rfl
      case envBad hv =>
        exfalso
        rcases hv with ⟨-, hbad⟩ | ⟨m₁, hops, hshape, hor⟩
        · cases hbad
        · obtain rfl := m0_ops hops
          rcases hshape with hno | ⟨u', d', body', ht', -, hsh⟩
          · exact hno ⟨_, _, _, ht₀⟩
          obtain ⟨rfl, rfl, rfl⟩ := fn_target hdef ht'
          obtain ⟨w', rfl⟩ := args_of_shape hargs hsh
          rcases hor with hok | hno | ⟨u'', d'', body'', ht'', hin⟩ | hmeet
          · exact hok trivial
          · exact hno ⟨_, _, _, ht₀⟩
          · obtain ⟨rfl, rfl, rfl⟩ := fn_target hdef ht''
            exact hin ⟨_, _, _, .scalar rfl (decodeW w')⟩
          · exact m0_not_meets _ _ hmeet
      case asmBad hv => exact hv.elim
    · cases hs
      case envBad hv =>
        exfalso
        rcases hv with ⟨ops₁, ops₂, m₁, he, hops, ⟨u, d, body, ht, hcov⟩, -⟩ | ⟨m₁, hops, u, d, body, ht, hcov⟩
        · obtain ⟨rfl, -⟩ := List.append_eq_nil_iff.1 he.symm
          obtain rfl := m0_ops hops
          obtain ⟨rfl, rfl, rfl⟩ := fn_target hdef ht
          exact absurd hcov (by decide)
        · obtain rfl := m0_ops hops
          obtain ⟨rfl, rfl, rfl⟩ := fn_target hdef ht
          exact absurd hcov (by decide)
      case envPlaceUB => exact wrong_end rfl
      case asmBad hv => exact hv.elim
  · have := h2.1
    rw [hw] at this
    exact (Proof.CallSpec.no_step_trapped this).elim

/-- **Case (A) is not always available**: from `lffi_xor`'s waiting
configuration (`m0`, of the shape of a source start, `ImageStart`, but a
synthetic memory: with no handoff view it is no startup memory,
`C.InitMem`; a pinned startup memory of a link is the joint fixture's,
IMAGE-CHECK.md PR 7b),
in `EnvSpec.any`, a machine call in at `lffi_xor`'s address 64 with no
operations, in any machine data and at any layout witness, does not
show the environment's violation (`EnvViolatedBy`): no source execution
reaches a violation after a trace that is a prefix of a chop of a prefix
of it (the matched call in, `Abi.ArgsInAt`, whatever arguments the
registers hold, the uncovered one, or nothing). And the entry names `lffi_xor` (`symAddr`). -/
theorem case_A_unavailable (L : Link.Linked) (st : Link.Linked.Stack) (d : MachineData) (lo top : Nat) :
    ¬ EnvViolatedBy xus [] EnvSpec.any L st (.wait [] m0, []) [.callIn 64 d lo top []] ∧
      SymAddr LX EnvSpec.any m0 [] xSym 64 := by
  refine ⟨?_, symAddr⟩
  rintro ⟨tr, hb, tt, ts, htt, hch, htr⟩
  rw [srcAt_xus] at hb
  obtain ⟨c, hstar, hbad⟩ : ∃ c, Star (C.openLTS LX EnvSpec.any) (.wait [] m0, []) tr c ∧ c.1 = .envWrong := by
    cases hb with
    | envBad hs he =>
      refine ⟨_, hs, ?_⟩
      simp only [C.openLTS] at he
      split at he <;> first | assumption | exact he.elim
  -- The chop: nothing, or one source event.
  have hts : ts = [] ∨ ∃ e, ts = [e] ∧
      ((∃ vs lo w, e = .callIn 64 vs [] lo w ∧ ∃ d top, Abi.ArgsInAt vs d top) ∨ e = .callInUncovered 64 []) := by
    obtain ⟨u, hu⟩ := htt
    rcases tt with _ | ⟨x, _ | ⟨y, t⟩⟩
    · cases hch; exact .inl rfl
    · simp only [List.singleton_append, List.cons.injEq] at hu
      obtain ⟨rfl, rfl⟩ := hu
      cases hch with
      | cons hm hn =>
        cases hn
        cases hm with
        | one hm =>
          rename_i e
          right
          refine ⟨e, by simp, ?_⟩
          cases e <;> simp only [Abi.AbiMatch] at hm
          · obtain ⟨rfl, rfl, ha, -, -⟩ := hm
            exact .inl ⟨_, _, _, rfl, _, _, ha⟩
          · obtain ⟨rfl, rfl⟩ := hm
            exact .inr rfl
    · simp at hu
  rcases hts with rfl | ⟨e, rfl, he⟩
  · obtain rfl : tr = [] := List.prefix_nil.mp htr
    obtain ⟨hw | hw, -⟩ := silent_wait hstar rfl rfl <;> rw [hbad] at hw <;> cases hw
  · rcases tr with _ | ⟨x, _ | ⟨y, t⟩⟩
    · obtain ⟨hw | hw, -⟩ := silent_wait hstar rfl rfl <;> rw [hbad] at hw <;> cases hw
    · obtain rfl : x = e := by simpa using htr
      exact no_violation_one he hstar hbad
    · simpa using htr.length_le

/-- **Case (A) is available when the environment breaks its contract**:
in `denyE A`, whose top-level caller permits nothing, a machine call in at
`lffi_xor`'s address with its one argument `w` in place shows the
environment's violation, also as a strict prefix of a longer machine
trace (`rest`). -/
theorem case_A_available (A : Nat → Prop) (L : Link.Linked) (st : Link.Linked.Stack) (d : MachineData)
    (lo top : Nat) (w : BitVec 64) (ha : Abi.ArgsInAt [.mk 64 w] d top) (rest : List Abi.X64Event) :
    EnvViolatedBy xus [] (denyE A) L st (.wait [] m0, []) (.callIn 64 d lo top [] :: rest) := by
  have hstep : Step SX (denyE A) [] (.wait [] m0) (some (.callIn 64 [.mk 64 w] [] lo (Abi.inWitness d)))
      .envWrong := by
    rw [show SX = LX from srcAt_xus]
    obtain ⟨u₀, d₀, b₀, -, hsym⟩ := symAddr
    obtain ⟨ht, -⟩ := hsym m0 .nil
    obtain ⟨rfl, rfl, rfl⟩ := fn_target hdef ht
    exact .envBad (.inr ⟨m0, .nil, .inr ⟨0, xF, xBody, ht, by decide, rfl⟩, .inl id⟩)
  have hs1 : (C.openLTS SX (denyE A)).step (.wait [] m0, []) (some (.callIn 64 [.mk 64 w] [] lo (Abi.inWitness d)))
      (.envWrong, [.callIn 64 [.mk 64 w] [] lo (Abi.inWitness d)]) := ⟨hstep, rfl⟩
  have hR : abiRel (Open.ifaceOf SX (xus.map (·.1.unitTag))) L st (.callIn 64 d lo top [])
      [.callIn 64 [.mk 64 w] [] lo (Abi.inWitness d)] := Abi.EvMatch.one ⟨rfl, rfl, ha, rfl, rfl⟩
  refine ⟨[.callIn 64 [.mk 64 w] [] lo (Abi.inWitness d)], .envBad (by simpa using Star.single hs1) (by trivial),
    [.callIn 64 d lo top []], [.callIn 64 [.mk 64 w] [] lo (Abi.inWitness d)], ⟨rest, rfl⟩,
    by simpa using Chop.cons hR .nil, List.prefix_refl _⟩

/-- **The premises of `ToImageFromStatement` beyond the plain ones are
satisfiable**: in `denyE A`, for the invariant `Mem.EnvClosed`, the
proofs, the invariant at every pinned startup memory, `EnvKeeps` and
`EntriesSpecified`. -/
theorem from_premises (A : Nat → Prop) (L : Link.Linked) (s₀ : MachineState) :
    (∀ sym spec, xSpecs sym = some spec → C.CImplementsFrom SX (denyE A) Mem.EnvClosed sym spec) ∧
      (∀ m, C.InitMem SX m → ImageMem xus SX L s₀ m →
        (pin xus SX L m).EnvClosed) ∧
      EnvKeeps xus [] (denyE A) L s₀ Mem.EnvClosed ∧ EntriesSpecified xus [] (denyE A) L s₀ xSpecs := by
  refine ⟨(source_premises A L s₀).1, fun m hI _ => ?_, ?_, ?_⟩
  · exact Proof.CallSpec.startupEstablishes_envClosed SX m hI (by
      rw [show SX = LX from srcAt_xus] at hI ⊢; exact startupOK_LX _)
  · intro c₀ stk m log hs hst _
    obtain rfl := reach_wait hs hst rfl
    refine ⟨fun ev c' hstep stk' m' hw => ?_, by rintro fa args ops lo top m₁ ⟨m₂, -, hok⟩ -; exact (hok : False).elim⟩
    have := denyE_step hstep.1
    rw [hw] at this; cases this
  · rintro stk m log fa args ops lo top ⟨c₀, hs, hst, m₁, -, hok⟩
    obtain rfl := reach_wait hs hst rfl
    exact (hok : False).elim

end CaseA

end VerifiedCC.ImageGuaranteeTests

/-! ## The restated definitions against main's (Q7 re-merge onto #1350)

`OldImage` copies, verbatim apart from the `OldImage.` prefixes, the
definitions of `VerifiedCCSpec/ImageGuarantee.lean` and the statement
helpers of `VerifiedCCSpec/Correctness.lean` they read, as they were on
main at 75cfb19f1, before the source the statements read became
`srcAt`. For units with no common definition, at every foreign set, each
restated definition is the old one (`srcAt_eq_srcOf`), so none is weaker. -/

namespace VerifiedCC.Main.OldImage

open LeanCFrontend VerifiedCC.Sem VerifiedCC.Target VerifiedCC.Compile

def ifaceOf (T : Target) (units : List (Opts × Ast.Program)) : Open.Iface :=
  Open.ifaceOf (srcOf T units) (units.map (·.1.unitTag))

def ImageMem (T : Target) (units : List (Opts × Ast.Program)) (L : Link.Linked) (s₀ : MachineState) (m : C.Mem) : Prop :=
  m.next = (srcOf T units).statics.length ∧
  (∀ b s blk a, (srcOf T units).statics[b]? = some s → m.blocks b = some blk → blk.addr = some a →
    ∃ l, imageLabel units s = some l ∧ Open.addrNat L l = some a) ∧
  (∀ b s blk, (srcOf T units).syms[b]? = some s → m.blocks b = some blk → blk.owner = .env → blk.isObject = true →
    ∀ i, i < blk.size → ∃ l a w, imageLabel units s = some l ∧ Open.addrNat L l = some a ∧
      X64.byte s₀.data.dmem (a + i) = some w ∧ blk.contents i = .int w)

def pins (T : Target) (units : List (Opts × Ast.Program)) (L : Link.Linked) : List C.PlaceCon :=
  (srcOf T units).statics.zipIdx.filterMap fun (s, b) => do
    let a ← Open.addrNat L (← imageLabel units s)
    pure ⟨.blk b 0, .addr (BitVec.ofNat 64 a), true⟩

def pin (T : Target) (units : List (Opts × Ast.Program)) (L : Link.Linked) (m : C.Mem) : C.Mem :=
  { m with constraints := OldImage.pins T units L ++ m.constraints }

def ImageStart (T : Target) (units : List (Opts × Ast.Program)) (L : Link.Linked) (s₀ : MachineState)
    (c : C.State × List C.Event) : Prop :=
  (srcOf T units).WF ∧ c.2 = [] ∧ ∃ m, C.InitMem (srcOf T units) m ∧ OldImage.ImageMem T units L s₀ m ∧
    ((C.StartupOK (srcOf T units) (OldImage.pin T units L m) ∧ c.1 = .wait [] (OldImage.pin T units L m)) ∨
      (¬ C.StartupOK (srcOf T units) (OldImage.pin T units L m) ∧ c.1 = .wrong))

def abiCtx (T : Target) (units : List (Opts × Ast.Program)) (L : Link.Linked) (st : Link.Linked.Stack) : Abi.Ctx :=
  { addr := Open.addrNat L, volRanges := Open.volRangesOf L st (OldImage.ifaceOf T units) }

def abiRel (T : Target) (units : List (Opts × Ast.Program)) (L : Link.Linked) (st : Link.Linked.Stack) :
    Abi.X64Event → List C.Event → Prop :=
  Abi.EvMatch (OldImage.abiCtx T units L st)

def EnvViolatedBy (units : List (Opts × Ast.Program)) (E : C.EnvSpec) (L : Link.Linked) (st : Link.Linked.Stack)
    (c₀ : C.State × List C.Event) (tq : List Abi.X64Event) : Prop :=
  ∃ tr, Behaves (C.openLTS (srcOf Target.x86_64_linux units) E) c₀ (.envBad tr) ∧
    ∃ tt ts, tt <+: tq ∧ Chop (OldImage.abiRel Target.x86_64_linux units L st) tt ts ∧ tr <+: ts

def ImageGuarantee (units : List (Opts × Ast.Program)) (E : C.EnvSpec) (L : Link.Linked) (st : Link.Linked.Stack)
    (s₀ : MachineState) (specs : C.Sym → Option C.CallSpec) : Prop :=
  ∃ c₀, OldImage.ImageStart Target.x86_64_linux units L s₀ c₀ ∧
    (∀ bt, Behaves (Open.lts (Open.image L st (OldImage.ifaceOf Target.x86_64_linux units))) (Open.init s₀) bt →
      ∃ bs, Behaves (C.openLTS (srcOf Target.x86_64_linux units) E) c₀ bs ∧
        PermitsBy (OldImage.abiRel Target.x86_64_linux units L st) bt bs) ∧
    ∀ bt, Behaves (Open.lts (Open.image L st (OldImage.ifaceOf Target.x86_64_linux units))) (Open.init s₀) bt →
      ∀ tp pc d lo top ops, bt.HasPrefix (tp ++ [.callIn pc d lo top ops]) →
        OldImage.EnvViolatedBy units E L st c₀ (tp ++ [.callIn pc d lo top ops]) ∨
        ∃ ts c stk m fa args ops' lo' top' bt' bs,
          Chop (OldImage.abiRel Target.x86_64_linux units L st) tp ts ∧
          Star (C.openLTS (srcOf Target.x86_64_linux units) E) c₀ ts c ∧ c.1 = .wait stk m ∧
          OldImage.abiRel Target.x86_64_linux units L st (.callIn pc d lo top ops) [.callIn fa args ops' lo' top'] ∧
          (∀ sym spec, specs sym = some spec → C.SymAddr (srcOf Target.x86_64_linux units) E m ops' sym fa →
            C.CallInTotal (srcOf Target.x86_64_linux units) E spec stk m c.2 fa args ops' lo' top') ∧
          (stk = [] → ∃ sym spec, specs sym = some spec ∧
            C.SymAddr (srcOf Target.x86_64_linux units) E m ops' sym fa) ∧
          bt = prependBeh tp bt' ∧
          Behaves (C.openLTS (srcOf Target.x86_64_linux units) E) c bs ∧
          bs.HasPrefix [.callIn fa args ops' lo' top'] ∧
          PermitsBy (OldImage.abiRel Target.x86_64_linux units L st) bt' bs

def StartupDefined (units : List (Opts × Ast.Program)) (L : Link.Linked) (s₀ : MachineState) : Prop :=
  ∀ m, C.InitMem (srcOf Target.x86_64_linux units) m → OldImage.ImageMem Target.x86_64_linux units L s₀ m →
    C.StartupOK (srcOf Target.x86_64_linux units) (OldImage.pin Target.x86_64_linux units L m)

def PermittedCallIn (units : List (Opts × Ast.Program)) (E : C.EnvSpec) (L : Link.Linked) (s₀ : MachineState)
    (stk : List C.Frame) (m : C.Mem) (log : List C.Event) (fa : Nat) (args : List C.AbiVal) (ops : List C.EnvOp)
    (lo top : Nat) : Prop :=
  ∃ c₀, OldImage.ImageStart Target.x86_64_linux units L s₀ c₀ ∧
    Star (C.openLTS (srcOf Target.x86_64_linux units) E) c₀ log (.wait stk m, log) ∧ ∃ m₁, m.EnvOps (E.area log) ops m₁ ∧
      C.ContractOK (srcOf Target.x86_64_linux units) E log m₁ stk (.callIn fa args ops lo top)

def Admits (units : List (Opts × Ast.Program)) (E : C.EnvSpec) (L : Link.Linked) (s₀ : MachineState)
    (specs : C.Sym → Option C.CallSpec) : Prop :=
  ∀ stk m log fa args ops lo top, OldImage.PermittedCallIn units E L s₀ stk m log fa args ops lo top →
    (∀ sym spec, specs sym = some spec → C.SymAddr (srcOf Target.x86_64_linux units) E m ops sym fa →
      spec.pre ⟨C.Event.eraseLog (m.histView log), args, ops, m.sharedView, m.lastView⟩ ∧
        C.CallAdmits (srcOf Target.x86_64_linux units) E m fa args ops) ∧
    (stk = [] → ∃ sym spec, specs sym = some spec ∧ C.SymAddr (srcOf Target.x86_64_linux units) E m ops sym fa)

def NoEnvPlaceUB (units : List (Opts × Ast.Program)) (E : C.EnvSpec) (L : Link.Linked) (s₀ : MachineState) : Prop :=
  ∀ c₀ t c l c', OldImage.ImageStart Target.x86_64_linux units L s₀ c₀ →
    Star (C.openLTS (srcOf Target.x86_64_linux units) E) c₀ t c →
    (C.openLTS (srcOf Target.x86_64_linux units) E).step c l c' →
    (C.openLTS (srcOf Target.x86_64_linux units) E).ub c' → ¬ C.EnvPlaceStep E c l

def EnvKeeps (units : List (Opts × Ast.Program)) (E : C.EnvSpec) (L : Link.Linked) (s₀ : MachineState)
    (Inv : C.Mem → Prop) : Prop :=
  ∀ c₀ stk m log, OldImage.ImageStart Target.x86_64_linux units L s₀ c₀ →
    Star (C.openLTS (srcOf Target.x86_64_linux units) E) c₀ log (.wait stk m, log) → Inv m →
    (∀ ev c', (C.openLTS (srcOf Target.x86_64_linux units) E).step (.wait stk m, log) (some ev) c' →
      ∀ stk' m', c'.1 = .wait stk' m' → Inv m') ∧
    ∀ fa args ops lo top m₁,
      (∃ m₂, m.EnvOps (E.area log) ops m₂ ∧
        C.ContractOK (srcOf Target.x86_64_linux units) E log m₂ stk (.callIn fa args ops lo top)) →
      m.EnvOps (E.area log) ops m₁ → Inv m₁

def EntriesSpecified (units : List (Opts × Ast.Program)) (E : C.EnvSpec) (L : Link.Linked) (s₀ : MachineState)
    (specs : C.Sym → Option C.CallSpec) : Prop :=
  ∀ stk m log fa args ops lo top, OldImage.PermittedCallIn units E L s₀ stk m log fa args ops lo top →
    ∃ sym spec, specs sym = some spec ∧ C.SymAddr (srcOf Target.x86_64_linux units) E m ops sym fa

section Same

variable {units : List (Opts × Ast.Program)} (foreign : List Link.Component)
  (h : ∀ u ∈ units, ∀ g ∈ u.2.globals.toList, g.isCommonDef = false)
include h

theorem ifaceOf_same :
    Open.ifaceOf (srcAt Target.x86_64_linux units foreign) (units.map (·.1.unitTag)) =
      OldImage.ifaceOf Target.x86_64_linux units := by
  rw [(srcAt_eq_srcOf foreign h).2]; rfl

theorem imageStart_same (L : Link.Linked) (s₀ : MachineState) (c : C.State × List C.Event) :
    Main.ImageStart units (srcAt Target.x86_64_linux units foreign) L s₀ c ↔
      OldImage.ImageStart Target.x86_64_linux units L s₀ c := by
  rw [(srcAt_eq_srcOf foreign h).2]; rfl

theorem imageMem_same (L : Link.Linked) (s₀ : MachineState) (m : C.Mem) :
    Main.ImageMem units (srcAt Target.x86_64_linux units foreign) L s₀ m ↔
      OldImage.ImageMem Target.x86_64_linux units L s₀ m := by
  rw [(srcAt_eq_srcOf foreign h).2]; rfl

theorem pin_same (L : Link.Linked) (m : C.Mem) :
    Main.pin units (srcAt Target.x86_64_linux units foreign) L m = OldImage.pin Target.x86_64_linux units L m := by
  rw [(srcAt_eq_srcOf foreign h).2]; rfl

theorem abiRel_same (L : Link.Linked) (st : Link.Linked.Stack) :
    Main.abiRel (Open.ifaceOf (srcAt Target.x86_64_linux units foreign) (units.map (·.1.unitTag))) L st =
      OldImage.abiRel Target.x86_64_linux units L st := by
  rw [(srcAt_eq_srcOf foreign h).2]; rfl

theorem envViolatedBy_same (E : C.EnvSpec) (L : Link.Linked) (st : Link.Linked.Stack)
    (c₀ : C.State × List C.Event) (tq : List Abi.X64Event) :
    Main.EnvViolatedBy units foreign E L st c₀ tq ↔ OldImage.EnvViolatedBy units E L st c₀ tq := by
  unfold Main.EnvViolatedBy; rw [(srcAt_eq_srcOf foreign h).2]; rfl

theorem imageGuarantee_same (E : C.EnvSpec) (L : Link.Linked) (st : Link.Linked.Stack) (s₀ : MachineState)
    (specs : C.Sym → Option C.CallSpec) :
    Main.ImageGuarantee units foreign E L st s₀ specs ↔ OldImage.ImageGuarantee units E L st s₀ specs := by
  unfold Main.ImageGuarantee Main.EnvViolatedBy; rw [(srcAt_eq_srcOf foreign h).2]; rfl

theorem startupDefined_same (L : Link.Linked) (s₀ : MachineState) :
    Main.StartupDefined units foreign L s₀ ↔ OldImage.StartupDefined units L s₀ := by
  unfold Main.StartupDefined; rw [(srcAt_eq_srcOf foreign h).2]; rfl

theorem permittedCallIn_same (E : C.EnvSpec) (L : Link.Linked) (s₀ : MachineState) (stk : List C.Frame)
    (m : C.Mem) (log : List C.Event) (fa : Nat) (args : List C.AbiVal) (ops : List C.EnvOp) (lo top : Nat) :
    Main.PermittedCallIn units foreign E L s₀ stk m log fa args ops lo top ↔
      OldImage.PermittedCallIn units E L s₀ stk m log fa args ops lo top := by
  unfold Main.PermittedCallIn; rw [(srcAt_eq_srcOf foreign h).2]; rfl

theorem admits_same (E : C.EnvSpec) (L : Link.Linked) (s₀ : MachineState) (specs : C.Sym → Option C.CallSpec) :
    Main.Admits units foreign E L s₀ specs ↔ OldImage.Admits units E L s₀ specs := by
  unfold Main.Admits Main.PermittedCallIn; rw [(srcAt_eq_srcOf foreign h).2]; rfl

theorem noEnvPlaceUB_same (E : C.EnvSpec) (L : Link.Linked) (s₀ : MachineState) :
    Main.NoEnvPlaceUB units foreign E L s₀ ↔ OldImage.NoEnvPlaceUB units E L s₀ := by
  unfold Main.NoEnvPlaceUB; rw [(srcAt_eq_srcOf foreign h).2]; rfl

theorem envKeeps_same (E : C.EnvSpec) (L : Link.Linked) (s₀ : MachineState) (Inv : C.Mem → Prop) :
    Main.EnvKeeps units foreign E L s₀ Inv ↔ OldImage.EnvKeeps units E L s₀ Inv := by
  unfold Main.EnvKeeps; rw [(srcAt_eq_srcOf foreign h).2]; rfl

theorem entriesSpecified_same (E : C.EnvSpec) (L : Link.Linked) (s₀ : MachineState)
    (specs : C.Sym → Option C.CallSpec) :
    Main.EntriesSpecified units foreign E L s₀ specs ↔ OldImage.EntriesSpecified units E L s₀ specs := by
  unfold Main.EntriesSpecified Main.PermittedCallIn; rw [(srcAt_eq_srcOf foreign h).2]; rfl

end Same

end VerifiedCC.Main.OldImage
