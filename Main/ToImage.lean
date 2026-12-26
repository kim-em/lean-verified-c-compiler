/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import Main.ImageSafe
import VerifiedCC.Sem.Split

/-!
# `CImplements.toImage` for `Compile.compileObj` (#240 S3)

`compile_toImage : ToImageStatement Compile.compileObj`. Under its
premises the source is safe from every start matching the image
(`image_safe`), so the safe-program corollary (`compile_safe`) gives a
start `c₀` from which every machine behaviour is permitted
(`PermitsBy`): the first half of `ImageGuarantee`.

For the second half, take a machine behaviour `bt` with a call in after
`tp`, and the source behaviour `bs` that permits it. In each of the
three ways `bs` can permit `bt` (`PermitsBy`), either the source reaches
an environment violation within the events up to the call in (case
(A)), or those events are chopped to source events `ts ++ [e]` that
`bs` also has (`sameBy_split`, `hasPrefixBy_split`, `chop_append_inv`).
In the second branch, the machine call in matches the one source event
`e` (`chop_callIn`), a call in or an uncovered one, and an execution of
`bs` takes the step of `e` from a state `c` after `ts` (`behaves_split`),
a waiting state (`Nest`: `callIn_wait`, `callInUncovered_wait`):

* an uncovered call in is the environment's violation (case (A));
* a call in reaches undefined behaviour (excluded by safety), the
  environment's violation (case (A)), or the entry of a permitted call
  (`entry_at`). There `Admits` gives the precondition, the admission
  condition, and at the empty stack a specified symbol; the progress
  invariant gives `MInv` and `Nest` the caller stack; `good_star` with
  `admissible_of_contractOK` gives the `EnvClosed` waiting memory, and
  `envClosed_envOps` every outcome of the call's operations. So
  `CImplements` gives the `CallInTotal` of each specification whose
  symbol the call names at its address (`C.SymAddr`) (case (B)).
-/

namespace VerifiedCC.Main

open LeanCFrontend VerifiedCC.Sem VerifiedCC.Target VerifiedCC.Compile VerifiedCC.Proof.CallSpec

/-- The steps labelled with a call in from a waiting state: one the
contract permits in an outcome of its operations, or one to undefined
behaviour or to the environment's violation. The disjuncts overlap: a
permitted call in whose entry is undefined (`callInUB`) steps to `wrong`
and still gives the first disjunct, its permission witness. -/
theorem callIn_step_cases {S : C.Linked} {E : C.EnvSpec} {log : List C.Event} {stk : List C.Frame} {m : C.Mem}
    {fa : Nat} {args : List C.AbiVal} {ops : List C.EnvOp} {lo top : Nat} {s' : C.State}
    (h : C.Step S E log (.wait stk m) (some (.callIn fa args ops lo top)) s') :
    (∃ m₁, m.EnvOps (E.area log) ops m₁ ∧ C.ContractOK S E log m₁ stk (.callIn fa args ops lo top)) ∨
      s' = .wrong ∨ s' = .envWrong := by
  cases h
  case callIn => exact .inl ⟨_, ‹_›, ‹_›⟩
  case callInVol => exact .inl ⟨_, ‹_›, ‹_›⟩
  case callInUB => exact .inl ⟨_, ‹_›, ‹_›⟩
  all_goals simp

/-- An uncovered call in from a waiting state is the environment's
violation. -/
theorem callInUncovered_step {S : C.Linked} {E : C.EnvSpec} {log : List C.Event} {stk : List C.Frame}
    {m : C.Mem} {fa : Nat} {ops : List C.EnvOp} {s' : C.State}
    (h : C.Step S E log (.wait stk m) (some (.callInUncovered fa ops)) s') : s' = .envWrong := by
  cases h
  case envPlaceUB => simp [C.envRespOps] at *
  all_goals rfl

/-- A machine call in is chopped to one source event. -/
theorem chop_callIn {X : Abi.Ctx} {pc : Nat} {d : MachineData} {lo top : Nat} {ops : List C.EnvOp}
    {tc : List C.Event} (h : Chop (Abi.EvMatch X) [.callIn pc d lo top ops] tc) :
    ∃ e, tc = [e] ∧ Abi.AbiMatch X e (.callIn pc d lo top ops) := by
  cases h with
  | cons hm hn =>
    cases hn
    cases hm with
    | one ha => exact ⟨_, rfl, ha⟩

section

variable {prof : Link.Profile} {E : C.EnvSpec} {units : List (Opts × Ast.Program)} {bases : List (List Nat)}
  {commons : List (_root_.Label × Nat)} {foreign : List Link.Component} {envRet : _root_.Label} {L : Link.Linked}
  {st : Link.Linked.Stack}
  {s₀ : MachineState} {specs : C.Sym → Option C.CallSpec}

/-- **The entry of a call in** after `ts` from a start matching the
image: the step reaches undefined behaviour or the environment's
violation, or it is from a waiting configuration at which each
specification whose symbol the call names has its `CallInTotal`, and,
at the empty stack, some specified symbol is named. -/
theorem entry_at (hL : LinkedFrom compileObj units bases commons foreign envRet L prof)
    (hwf : (srcAt .x86_64_linux units foreign).WF) (hld : Open.LinkLoaded L st (ifaceAt .x86_64_linux units foreign) s₀ prof)
    (hin : ∀ u ∈ units, Intake u.2)
    (hspecs : ∀ sym spec, specs sym = some spec → C.CImplements (srcAt .x86_64_linux units foreign) E sym spec)
    (hsd : StartupDefined units foreign L s₀) (had : Admits units foreign E L s₀ specs)
    {c₀ : C.State × List C.Event} (hc : ImageStart units (srcAt .x86_64_linux units foreign) L s₀ c₀)
    {ts : List C.Event} {c c' : C.State × List C.Event} {fa : Nat} {args : List C.AbiVal} {ops : List C.EnvOp}
    {lo top : Nat} (h : Star (C.openLTS (srcAt .x86_64_linux units foreign) E) c₀ ts c)
    (hs : (C.openLTS (srcAt .x86_64_linux units foreign) E).step c (some (.callIn fa args ops lo top)) c') :
    c'.1 = .wrong ∨ c'.1 = .envWrong ∨ ∃ stk m, c = (.wait stk m, ts) ∧
      (∀ sym spec, specs sym = some spec → C.SymAddr (srcAt .x86_64_linux units foreign) E m ops sym fa →
        C.CallInTotal (srcAt .x86_64_linux units foreign) E spec stk m ts fa args ops lo top) ∧
      (stk = [] → ∃ sym spec, specs sym = some spec ∧ C.SymAddr (srcAt .x86_64_linux units foreign) E m ops sym fa) := by
  simp only [StartupDefined, Admits, PermittedCallIn] at hsd had
  have hc' := hc
  obtain ⟨-, hlog, m₀, hm, hi, h1⟩ := hc'
  replace h1 : c₀.1 = .wait [] (pin units (srcAt .x86_64_linux units foreign) L m₀) := by
    rcases h1 with ⟨-, h1⟩ | ⟨hnok, -⟩
    · exact h1
    · exact absurd (hsd m₀ hm hi) hnok
  obtain ⟨pl, hpl⟩ := pin_consistent hL hwf hld hm hi
  have hn := nest_star h (d := 0) (by rw [h1]; exact ⟨rfl, trivial⟩)
  obtain ⟨stk, m, hcw⟩ := callIn_wait hs.1 hn
  have hl := star_log h
  rw [hlog, List.nil_append] at hl
  have hceq : c = (.wait stk m, ts) := Prod.ext hcw hl
  have hs1 := hs.1
  rw [hcw, hl] at hs1
  rcases callIn_step_cases hs1 with ⟨m₁, he, hok⟩ | hw | hw
  · right; right
    refine ⟨stk, m, hceq, ?_, ?_⟩
    · obtain ⟨hpre, -⟩ := had _ _ _ _ _ _ _ _ ⟨c₀, hc, by rw [← hceq]; exact h, m₁, he, hok⟩
      rw [hcw] at hn
      have hcs : C.CallerStack stk := hn.2
      have hS : Proof.Progress.SInvAt ⟨true, true, false, false, false⟩ (srcAt .x86_64_linux units foreign) c₀.1 := by
        rw [h1]; exact Proof.Progress.sInv_init (initMemUpTo_pin hm hpl)
      have hM := Proof.Progress.SInvAt.star (unitsAt_of_intake foreign hin) h hS
      rw [hcw] at hM
      have hg := good_star h (by rw [h1]; exact fun _ => envClosed_pin hm)
      rw [hcw] at hg
      have hec : m.EnvClosed := hg (admissible_of_contractOK hcs hok)
      intro sym spec hsp ha
      exact (hspecs sym spec hsp stk m ts fa args ops lo top hcs hM.1 (fun _ hx => envClosed_envOps hx hec) ha
        ⟨m₁, he, hok⟩ (hpre sym spec hsp ha).1 (hpre sym spec hsp ha).2).1
    · exact (had _ _ _ _ _ _ _ _ ⟨c₀, hc, by rw [← hceq]; exact h, m₁, he, hok⟩).2
  · exact .inl hw
  · exact .inr (.inl hw)

/-- **The entries' facts from `c₀`**, as `entry_at` gives them: every
step labelled with a call in after `ts` reaches undefined behaviour or
the environment's violation, or is from a waiting configuration at which
each specification whose symbol the call names has its `CallInTotal`,
and, at the empty stack, some specified symbol is named. The
configuration's log is `ts` itself, so the facts are meant for a start
with the empty log, as `ImageStart` has. -/
def EntryFacts (units : List (Opts × Ast.Program)) (foreign : List Link.Component) (E : C.EnvSpec) (specs : C.Sym → Option C.CallSpec)
    (c₀ : C.State × List C.Event) : Prop :=
  ∀ ts c c' fa args ops lo top, Star (C.openLTS (srcAt .x86_64_linux units foreign) E) c₀ ts c →
    (C.openLTS (srcAt .x86_64_linux units foreign) E).step c (some (.callIn fa args ops lo top)) c' →
    c'.1 = .wrong ∨ c'.1 = .envWrong ∨ ∃ stk m, c = (.wait stk m, ts) ∧
      (∀ sym spec, specs sym = some spec → C.SymAddr (srcAt .x86_64_linux units foreign) E m ops sym fa →
        C.CallInTotal (srcAt .x86_64_linux units foreign) E spec stk m ts fa args ops lo top) ∧
      (stk = [] → ∃ sym spec, specs sym = some spec ∧ C.SymAddr (srcAt .x86_64_linux units foreign) E m ops sym fa)

/-- **The call in, once its source event is found**: a source behaviour
from `c₀` that makes the events `ts ++ [e]` and then `bsr`, where `ts`
chops `tp` and `e` matches the machine call in. Either the step of `e`
is the environment's violation (case (A)), or it is a permitted entry
from a waiting configuration `c` after `ts`, and the behaviour from `c`,
`e` then `bsr`, permits the machine continuation starting at the matched
call in (case (B)). -/
theorem image_callIn {c₀ : C.State × List C.Event} {m₀ : C.Mem} (h0 : c₀.1 = .wait [] m₀)
    (hent : EntryFacts units foreign E specs c₀)
    (hsafe : Safe (C.openLTS (srcAt .x86_64_linux units foreign) E) c₀)
    {tp : List Abi.X64Event} {pc : Nat} {d : MachineData} {lo top : Nat} {ops : List C.EnvOp}
    {ts : List C.Event} {e : C.Event} {bt bt'' : Beh Abi.X64Event} {bsr : Beh C.Event}
    (hR : abiRel (ifaceAt .x86_64_linux units foreign) L st (.callIn pc d lo top ops) [e])
    (hch : Chop (abiRel (ifaceAt .x86_64_linux units foreign) L st) tp ts)
    (hb : Behaves (C.openLTS (srcAt .x86_64_linux units foreign) E) c₀ (prependBeh (ts ++ [e]) bsr))
    (hP : PermitsBy (abiRel (ifaceAt .x86_64_linux units foreign) L st) (prependBeh [.callIn pc d lo top ops] bt'') (prependBeh [e] bsr))
    (hbt : bt = prependBeh tp (prependBeh [.callIn pc d lo top ops] bt'')) :
    EnvViolatedBy units foreign E L st c₀ (tp ++ [.callIn pc d lo top ops]) ∨
      ∃ ts c stk m fa args ops' lo' top' bt' bs,
        Chop (abiRel (ifaceAt .x86_64_linux units foreign) L st) tp ts ∧
        Star (C.openLTS (srcAt Target.x86_64_linux units foreign) E) c₀ ts c ∧ c.1 = .wait stk m ∧
        abiRel (ifaceAt .x86_64_linux units foreign) L st (.callIn pc d lo top ops) [.callIn fa args ops' lo' top'] ∧
        (∀ sym spec, specs sym = some spec → C.SymAddr (srcAt Target.x86_64_linux units foreign) E m ops' sym fa →
          C.CallInTotal (srcAt Target.x86_64_linux units foreign) E spec stk m c.2 fa args ops' lo' top') ∧
        (stk = [] → ∃ sym spec, specs sym = some spec ∧
          C.SymAddr (srcAt Target.x86_64_linux units foreign) E m ops' sym fa) ∧
        bt = prependBeh tp bt' ∧
        Behaves (C.openLTS (srcAt Target.x86_64_linux units foreign) E) c bs ∧
        bs.HasPrefix [.callIn fa args ops' lo' top'] ∧
        PermitsBy (abiRel (ifaceAt .x86_64_linux units foreign) L st) bt' bs := by
  obtain ⟨c, c', hst, hs, hb'⟩ := behaves_split hb
  have hchm : Chop (abiRel (ifaceAt .x86_64_linux units foreign) L st) [.callIn pc d lo top ops] [e] := by
    simpa using Chop.cons hR .nil
  -- the environment's violation at the step of `e`: case (A)
  have caseA : c'.1 = .envWrong → EnvViolatedBy units foreign E L st c₀ (tp ++ [.callIn pc d lo top ops]) :=
    fun hw => by
      unfold EnvViolatedBy
      exact ⟨ts ++ [e], .envBad (hst.trans (by simpa using Star.single hs)) (by simp [C.openLTS, hw]),
      tp ++ [.callIn pc d lo top ops], ts ++ [e], List.prefix_refl _, chop_append hch hchm, List.prefix_refl _⟩
  have hRe : Abi.AbiMatch (abiCtx (ifaceAt .x86_64_linux units foreign) L st) e (.callIn pc d lo top ops) := by
    obtain ⟨e', he', ha⟩ := chop_callIn hchm
    cases he'
    exact ha
  cases e
  case callInUncovered fa ops' =>
    left
    have hl := star_log hst
    obtain ⟨stk, m, hcw⟩ := callInUncovered_wait hs.1 (nest_star hst (d := 0) (by rw [h0]; exact ⟨rfl, trivial⟩))
    have hs1 := hs.1
    rw [hcw] at hs1
    exact caseA (callInUncovered_step hs1)
  case callIn fa args ops' lo' top' =>
    rcases hent _ _ _ _ _ _ _ _ hst hs with hw | hw | ⟨stk, m, hceq, htot, hsym⟩
    · exact absurd (.ub (hst.trans (by simpa using Star.single hs)) (by simp [C.openLTS, hw])) (hsafe _)
    · exact .inl (caseA hw)
    · right
      refine ⟨ts, c, stk, m, fa, args, ops', lo', top', _, _, hch, hst, by rw [hceq], hR, ?_, hsym, hbt,
        behaves_prepend (by simpa using Star.single hs) hb', ?_, hP⟩
      · rw [hceq]; exact htot
      · have := (hasPrefix_prepend (b := bsr) (p := [C.Event.callIn fa args ops' lo' top']) (q := [])).2
          (hasPrefix_nil _)
        simpa using this
  all_goals exact absurd hRe (by simp [Abi.AbiMatch])

/-- **The second half of the image guarantee**, from a permitting source
behaviour. -/
theorem image_case {c₀ : C.State × List C.Event} {m₀ : C.Mem} (h0 : c₀.1 = .wait [] m₀)
    (hent : EntryFacts units foreign E specs c₀)
    (hsafe : Safe (C.openLTS (srcAt .x86_64_linux units foreign) E) c₀)
    {bt : Beh Abi.X64Event} {bs : Beh C.Event} (hbs : Behaves (C.openLTS (srcAt .x86_64_linux units foreign) E) c₀ bs)
    (hP : PermitsBy (abiRel (ifaceAt .x86_64_linux units foreign) L st) bt bs)
    {tp : List Abi.X64Event} {pc : Nat} {d : MachineData} {lo top : Nat} {ops : List C.EnvOp}
    (hpre : bt.HasPrefix (tp ++ [.callIn pc d lo top ops])) :
    EnvViolatedBy units foreign E L st c₀ (tp ++ [.callIn pc d lo top ops]) ∨
      ∃ ts c stk m fa args ops' lo' top' bt' bs,
        Chop (abiRel (ifaceAt .x86_64_linux units foreign) L st) tp ts ∧
        Star (C.openLTS (srcAt Target.x86_64_linux units foreign) E) c₀ ts c ∧ c.1 = .wait stk m ∧
        abiRel (ifaceAt .x86_64_linux units foreign) L st (.callIn pc d lo top ops) [.callIn fa args ops' lo' top'] ∧
        (∀ sym spec, specs sym = some spec → C.SymAddr (srcAt Target.x86_64_linux units foreign) E m ops' sym fa →
          C.CallInTotal (srcAt Target.x86_64_linux units foreign) E spec stk m c.2 fa args ops' lo' top') ∧
        (stk = [] → ∃ sym spec, specs sym = some spec ∧
          C.SymAddr (srcAt Target.x86_64_linux units foreign) E m ops' sym fa) ∧
        bt = prependBeh tp bt' ∧
        Behaves (C.openLTS (srcAt Target.x86_64_linux units foreign) E) c bs ∧
        bs.HasPrefix [.callIn fa args ops' lo' top'] ∧
        PermitsBy (abiRel (ifaceAt .x86_64_linux units foreign) L st) bt' bs := by
  obtain ⟨bt'', hbt, -⟩ := hasPrefix_prepend_inv (p := tp ++ [.callIn pc d lo top ops]) (q := []) (by simpa using hpre)
  have hbt' : bt = prependBeh tp (prependBeh [.callIn pc d lo top ops] bt'') := by rw [hbt, prependBeh_append]
  rcases hP with hsame | ⟨tr, rfl, hpb⟩ | ⟨tt, tr, hft, hct, hbp⟩
  · rw [hbt'] at hsame
    obtain ⟨ts, bs₁, hch, rfl, hs₁⟩ := sameBy_split hsame
    obtain ⟨tc, bsr, hchm, rfl, hs₂⟩ := sameBy_split hs₁
    obtain ⟨e, rfl, he⟩ := chop_callIn hchm
    exact image_callIn h0 hent hsafe (.one he) hch (by rw [prependBeh_append]; exact hbs)
      (.inl hs₁) hbt'
  · rw [hbt] at hpb
    rcases hasPrefixBy_split hpb with ⟨tt, ts, hp, hch, htr⟩ | ⟨ts', tr', hch', rfl, hpb'⟩
    · left; unfold EnvViolatedBy; exact ⟨tr, hbs, tt, ts, hp, hch, htr⟩
    · obtain ⟨ts, tc, rfl, hch, hchm⟩ := chop_append_inv hch'
      obtain ⟨e, rfl, he⟩ := chop_callIn hchm
      refine image_callIn (bsr := .envBad tr') h0 hent hsafe (.one he) hch
        (by simpa [prependBeh] using hbs) (.inr (.inl ⟨_, rfl, ?_⟩)) hbt'
      exact hasPrefixBy_prepend (by simpa using Chop.cons (.one he) .nil) hpb'
  · subst hft
    cases bt'' <;> simp only [prependBeh, reduceCtorEq] at hbt
    case fault t'' =>
      injection hbt with hbt; subst hbt
      obtain ⟨ts', tr'', rfl, hch', hct''⟩ := chop_append_inv hct
      obtain ⟨ts, tc, rfl, hch, hchm⟩ := chop_append_inv hch'
      obtain ⟨e, rfl, he⟩ := chop_callIn hchm
      obtain ⟨bsr, rfl, hbsr⟩ := hasPrefix_prepend_inv hbp
      exact image_callIn h0 hent hsafe (.one he) hch hbs
        (.inr (.inr ⟨_, _, rfl, chop_append (by simpa using Chop.cons (.one he) .nil) hct'',
          hasPrefix_prepend.2 hbsr⟩)) hbt'

end

/-- **`CImplements.toImage` for `Compile.compileObj`** (#240). -/
theorem compile_toImage : ToImageStatement Compile.compileObj := by
  intro prof E units bases commons foreign envRet L st s₀ specs hL hwf
  intro F hld hA hin hspecs hsd had hnp
  simp only [F] at hld hA
  obtain ⟨c₀, hc, hperm⟩ := compile_safe prof E units bases commons foreign envRet L st s₀ hL hwf hld hA (by
    exact fun c₀ hc => image_safe hL hwf hld hin hspecs hsd had hnp hc)
  unfold ImageGuarantee
  have hsafe := fun c₀ hc => image_safe (c₀ := c₀) hL hwf hld hin hspecs hsd had hnp hc
  refine ⟨c₀, hc, hperm, fun bt hbt tp pc d lo top ops hpre => ?_⟩
  obtain ⟨bs, hbs, hP⟩ := hperm bt hbt
  have hsd' := hsd
  simp only [StartupDefined] at hsd'
  obtain ⟨-, -, m₀, hm, hi, h1⟩ := id hc
  replace h1 : c₀.1 = .wait [] (pin units (srcAt .x86_64_linux units foreign) L m₀) := by
    rcases h1 with ⟨-, h1⟩ | ⟨hnok, -⟩
    · exact h1
    · exact absurd (hsd' m₀ hm hi) hnok
  exact image_case h1 (fun _ _ _ _ _ _ _ _ h hs => entry_at hL hwf hld hin hspecs hsd had hc h hs) (hsafe c₀ hc)
    hbs hP hpre

end VerifiedCC.Main
