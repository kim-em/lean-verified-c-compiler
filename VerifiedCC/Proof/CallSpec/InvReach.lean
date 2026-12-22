/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.CallSpec.TopSafe

namespace VerifiedCC.Proof.CallSpec

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.C VerifiedCC.Sem

variable {L : Linked} {E : EnvSpec}

/-- A running state: a statement, an expression or a return. -/
def IsRun : State → Prop
  | .stmt .. | .expr .. | .ret .. => True
  | _ => False

theorem silent_into_wait {log : List Event} {s s' : State} {stk : List Frame} {m : Mem}
    (h : Step L E log s none s') (hw : s' = .wait stk m) (hg : Good s) : s = s' := by
  cases h
  all_goals first | rfl | (cases hw; done) | skip
  case call => cases ‹CallStep _ _ _ _ _ _ _ _ _ _ _› <;> first | rfl | (cases hw; done) | skip
  case emitNil => subst hw; exact hg.elim
  all_goals (split at hw <;> cases hw)

theorem into_wait {log : List Event} {s s' : State} {e : Event} {stk : List Frame} {m : Mem}
    (h : Step L E log s (some e) s') (hw : s' = .wait stk m) :
    (∃ stk₀ m₀, s = .wait stk₀ m₀ ∧ (Admissible stk → Admissible stk₀)) ∨
      (IsRun s ∧ ((∃ r sn, e = .retOut r sn) ∨ Yields e ∨ ¬ Admissible stk)) := by
  cases h
  all_goals first | (cases hw; done) | skip
  case call => cases ‹CallStep _ _ _ _ _ _ _ _ _ _ _› <;> first | (cases hw; done) | exact .inr ⟨trivial, .inr (.inl trivial)⟩
  case retOut => exact .inr ⟨trivial, .inl ⟨_, _, rfl⟩⟩
  case retOutMem => exact .inr ⟨trivial, .inl ⟨_, _, rfl⟩⟩
  case retOutMemMissing => exact .inr ⟨trivial, .inl ⟨_, _, rfl⟩⟩
  case envStep => exact .inl ⟨_, _, rfl, fun _ => trivial⟩
  case asmStep => cases hw; exact .inl ⟨_, _, rfl, id⟩
  all_goals
    cases hw
    refine .inr ⟨trivial, ?_⟩
    by_cases hm : asmMemory ‹AsmInfo› = true
    · exact .inr (.inl hm)
    · exact .inr (.inr hm)

theorem nest_run_pos {d : Nat} {s : State} (hn : Nest d s) (hr : IsRun s) : 1 ≤ d := by
  cases s <;> simp only [Nest, IsRun] at hn hr <;> omega

theorem invDepth_append (d : Nat) (u v : List Event) :
    invDepth d (u ++ v) = (invDepth d u).bind (invDepth · v) := by
  induction u generalizing d with
  | nil => rfl
  | cons e u ih => cases e <;> cases d <;> simp [invDepth, ih]

theorem open_split_aux (n : Nat) : ∀ {j : Nat} {t : List Event}, t.length = n → j < adjs 0 t →
    ∃ t₀ fa args ops lo top u, t = t₀ ++ .callIn fa args ops lo top :: u ∧ invDepth 0 u = some j := by
  induction n with
  | zero => intro j t hl h; rw [List.length_eq_zero_iff.1 hl] at h; simp [adjs] at h
  | succ n ih =>
    intro j t hl h
    obtain ⟨t, x, rfl⟩ : ∃ t' x, t = t' ++ [x] := by
      cases ht : t.reverse with
      | nil => simp at ht; simp [ht] at hl
      | cons x r => exact ⟨r.reverse, x, by rw [← List.reverse_reverse t, ht]; simp⟩
    have hl' : t.length = n := by simp at hl; omega
    rw [adjs_append] at h
    have hx : (∃ fa args ops lo top, x = .callIn fa args ops lo top) ∨ (∃ r sn, x = .retOut r sn) ∨
        ∀ d, adj d (some x) = d ∧ invDepth d [x] = some d := by
      cases x <;> simp <;> intro d <;> cases d <;> exact ⟨rfl, rfl⟩
    rcases hx with ⟨fa, args, ops, lo, top, rfl⟩ | ⟨r, sn, rfl⟩ | hx
    · cases j with
      | zero => exact ⟨t, fa, args, ops, lo, top, [], by simp, rfl⟩
      | succ j =>
        obtain ⟨t₀, fa', args', ops', lo', top', u, rfl, hu⟩ := ih (j := j) hl' (by simp [adjs, adj] at h; omega)
        exact ⟨t₀, fa', args', ops', lo', top', u ++ [.callIn fa args ops lo top], by simp,
          by rw [invDepth_append, hu]; rfl⟩
    · obtain ⟨t₀, fa', args', ops', lo', top', u, rfl, hu⟩ := ih (j := j + 1) hl' (by simp [adjs, adj] at h; omega)
      exact ⟨t₀, fa', args', ops', lo', top', u ++ [.retOut r sn], by simp,
        by rw [invDepth_append, hu]; rfl⟩
    · obtain ⟨t₀, fa', args', ops', lo', top', u, rfl, hu⟩ :=
        ih (j := j) hl' (by simpa [adjs, (hx _).1] using h)
      exact ⟨t₀, fa', args', ops', lo', top', u ++ [x], by simp, by rw [invDepth_append, hu]; exact (hx j).2⟩

/-- **An open invocation with `j` nested in it**: a trace after which
more than `j` invocations are open has a call in that stays open through
the rest of the trace, with exactly `j` still-open invocations nested
inside it at the end. -/
theorem open_split {j : Nat} {t : List Event} (h : j < adjs 0 t) :
    ∃ t₀ fa args ops lo top u, t = t₀ ++ .callIn fa args ops lo top :: u ∧ invDepth 0 u = some j :=
  open_split_aux _ rfl h

/-- **The last event before a waiting state**: from a `Good` state, an
execution to a waiting state with the empty trace stays at the start
state (its steps, if any, are silent and idle), or the trace ends with a
labelled step to that state, after which any silent steps are idle. -/
theorem last_event {a c : State × List Event} {t : List Event} {stk : List Frame} {m : Mem}
    (h : Star (openLTS L E) a t c) (hc : c.1 = .wait stk m) (hg : Good a.1) :
    (t = [] ∧ c.1 = a.1) ∨
      ∃ t₁ b e c', Star (openLTS L E) a t₁ b ∧ (openLTS L E).step b (some e) c' ∧ t = t₁ ++ [e] ∧ c'.1 = c.1 := by
  induction h with
  | refl => exact .inl ⟨rfl, rfl⟩
  | @step a a' c l tr hs hr ih =>
    rcases ih hc (good_step hs.1 hg) with ⟨rfl, he⟩ | ⟨t₁, b, e, c', h₁, h₂, rfl, h₃⟩
    · cases l with
      | none =>
        left
        refine ⟨rfl, ?_⟩
        rw [he, silent_into_wait hs.1 (he.symm.trans hc) hg]
      | some e => exact .inr ⟨[], a, e, a', .refl _, hs, rfl, he.symm⟩
    · exact .inr ⟨l.toList ++ t₁, b, e, c', .step hs h₁, h₂, by simp, h₃⟩

/-- The steps labelled with a call in from a waiting state: one the
contract permits in an outcome of its operations, or one to undefined
behaviour or to the environment's violation. The disjuncts overlap: a
permitted call in whose entry is undefined (`callInUB`) steps to `wrong`
and still gives the first disjunct, its permission witness. -/
theorem callIn_step_cases' {log : List Event} {stk : List Frame} {m : Mem} {fa : Nat} {args : List AbiVal}
    {ops : List EnvOp} {lo top : Nat} {s' : State}
    (h : Step L E log (.wait stk m) (some (.callIn fa args ops lo top)) s') :
    (∃ m₁, m.EnvOps (E.area log) ops m₁ ∧ ContractOK L E log m₁ stk (.callIn fa args ops lo top)) ∨
      s' = .wrong ∨ s' = .envWrong := by
  cases h
  case callIn => exact .inl ⟨_, ‹_›, ‹_›⟩
  case callInVol => exact .inl ⟨_, ‹_›, ‹_›⟩
  case callInUB => exact .inl ⟨_, ‹_›, ‹_›⟩
  all_goals simp

section

variable {Inv : Mem → Prop} {specs : Sym → Option CallSpec} {c₀ : State × List Event}

/-- The environment keeps `Inv` along executions from `c₀`: its labelled
steps from a waiting configuration with `Inv` to a waiting one, and every
outcome of a call in's operations once the contract permits the call in
some outcome. The configuration's log is the trace, so this is meant for
a start with the empty log. -/
def EnvKeepsFrom (L : Linked) (E : EnvSpec) (Inv : Mem → Prop) (c₀ : State × List Event) : Prop :=
  ∀ t stk m, Star (openLTS L E) c₀ t (.wait stk m, t) → Inv m →
    (∀ ev c', (openLTS L E).step (.wait stk m, t) (some ev) c' → ∀ stk' m', c'.1 = .wait stk' m' → Inv m') ∧
    ∀ fa args ops lo top m₁, (∃ m₂, m.EnvOps (E.area t) ops m₂ ∧ ContractOK L E t m₂ stk (.callIn fa args ops lo top)) →
      m.EnvOps (E.area t) ops m₁ → Inv m₁

/-- Every call in that the contract permits, in some outcome of its
operations, at a waiting configuration reachable from `c₀` meets the
precondition and the admission condition of each specification whose
symbol it names, and names one. The configuration's log is the trace, so
this is meant for a start with the empty log. -/
def AdmitsFrom (L : Linked) (E : EnvSpec) (specs : Sym → Option CallSpec) (c₀ : State × List Event) : Prop :=
  ∀ t stk m fa args ops lo top, Star (openLTS L E) c₀ t (.wait stk m, t) →
    (∃ m₁, m.EnvOps (E.area t) ops m₁ ∧ ContractOK L E t m₁ stk (.callIn fa args ops lo top)) →
    (∀ sym spec, specs sym = some spec → SymAddr L E m ops sym fa →
      spec.pre ⟨Event.eraseLog (m.histView t), args, ops, m.sharedView, m.lastView⟩ ∧ CallAdmits L E m fa args ops) ∧
    ∃ sym spec, specs sym = some spec ∧ SymAddr L E m ops sym fa

/-- **An admitted entry**: a permitted call in at a reachable waiting
configuration whose memory satisfies `Inv` is, for each specification
whose symbol it names, totally correct and keeps `Inv`. -/
theorem entry_from (hspecs : ∀ sym spec, specs sym = some spec → CImplementsFrom L E Inv sym spec)
    (hM : ∀ t w stk m, Star (openLTS L E) c₀ t w → w.1 = .wait stk m → MInv m)
    (hK : EnvKeepsFrom L E Inv c₀) (hA : AdmitsFrom L E specs c₀) {m₀ : Mem} (h0 : c₀.1 = .wait [] m₀)
    {t : List Event} {stk : List Frame} {m : Mem} {fa : Nat} {args : List AbiVal} {ops : List EnvOp} {lo top : Nat}
    (h : Star (openLTS L E) c₀ t (.wait stk m, t)) (hi : Inv m)
    (hok : ∃ m₁, m.EnvOps (E.area t) ops m₁ ∧ ContractOK L E t m₁ stk (.callIn fa args ops lo top)) :
    ∀ sym spec, specs sym = some spec → SymAddr L E m ops sym fa →
      CallInTotal L E spec stk m t fa args ops lo top ∧ KeepsInv L E Inv stk m t fa args ops lo top := by
  intro sym spec hs ha
  have hn := nest_star h (d := 0) (by rw [h0]; exact ⟨rfl, trivial⟩)
  have hpre := (hA t stk m fa args ops lo top h hok).1 sym spec hs ha
  exact hspecs sym spec hs stk m t fa args ops lo top hn.2 (hM t _ stk m h rfl)
    (fun m₁ he => (hK t stk m h hi).2 fa args ops lo top m₁ hok he) ha hok hpre.1 hpre.2

/-- **`Inv` at every reachable waiting configuration where a callback is
admissible**, by induction on the trace: at the start; after an
environment step (`envStep`, by `EnvKeepsFrom`); after a handoff
(`Yields`: an external call, or an `asmStep` that hands over memory;
an asm wait on operands only is not admissible) inside an invocation,
by the `KeepsInv.yield` of the innermost invocation open just before it
(`open_split`); and after a return (`retOut`), top level or nested, by
the `KeepsInv.ret` of the returning invocation. Each such invocation is
admitted at a shorter trace, so `entry_from` applies to it. -/
theorem inv_reach (hspecs : ∀ sym spec, specs sym = some spec → CImplementsFrom L E Inv sym spec)
    (hM : ∀ t w stk m, Star (openLTS L E) c₀ t w → w.1 = .wait stk m → MInv m)
    (hK : EnvKeepsFrom L E Inv c₀) (hA : AdmitsFrom L E specs c₀) {m₀ : Mem} (h0 : c₀.1 = .wait [] m₀)
    (hlog : c₀.2 = []) (hI0 : Inv m₀) (hg0 : Good c₀.1) :
    ∀ t w stk m, Star (openLTS L E) c₀ t w → w.1 = .wait stk m → Admissible stk → Inv m := by
  suffices H : ∀ n t w stk m, t.length < n → Star (openLTS L E) c₀ t w → w.1 = .wait stk m → Admissible stk →
      Inv m from fun t w stk m => H _ t w stk m (Nat.lt_succ_self _)
  intro n
  induction n with
  | zero => intro _ _ _ _ hl; omega
  | succ n ih =>
    intro t w stk m hl h hw hadm
    rcases last_event h hw hg0 with ⟨-, he⟩ | ⟨t₁, b, e, c', h₁, hs, rfl, hc'⟩
    · rw [hw, h0] at he
      cases he
      exact hI0
    have hl₁ : t₁.length < n := by simp at hl; omega
    have hb2 : b.2 = t₁ := by rw [star_log h₁, hlog, List.nil_append]
    rcases into_wait hs.1 (hc'.trans hw) with ⟨stk₀, m₁, hb, hadm₀⟩ | ⟨hr, hev⟩
    · have hbeq : b = (.wait stk₀ m₁, t₁) := Prod.ext hb hb2
      subst hbeq
      exact (hK t₁ stk₀ m₁ h₁ (ih t₁ _ stk₀ m₁ hl₁ h₁ rfl (hadm₀ hadm))).1 e c' hs stk m (hc'.trans hw)
    · have hn := nest_star h₁ (d := 0) (by rw [h0]; exact ⟨rfl, trivial⟩)
      obtain ⟨t₀, fa, args, ops, lo, top, u, rfl, hu⟩ := open_split (j := 0) (nest_run_pos hn hr)
      obtain ⟨b₀, b₁, h₂, hs₀, h₃⟩ := star_event_split h₁
      have hn₀ := nest_star h₂ (d := 0) (by rw [h0]; exact ⟨rfl, trivial⟩)
      obtain ⟨stk₀, m₁, hb₀⟩ := callIn_wait hs₀.1 hn₀
      have hb₀2 : b₀.2 = t₀ := by rw [star_log h₂, hlog, List.nil_append]
      have hbeq : b₀ = (.wait stk₀ m₁, t₀) := Prod.ext hb₀ hb₀2
      subst hbeq
      have hs₀1 := hs₀.1
      rcases callIn_step_cases' hs₀1 with hok | hw' | hw'
      · rw [hb₀] at hn₀
        have hadm₀ := admissible_of_contractOK hn₀.2 hok.choose_spec.2
        have hi₀ := ih t₀ _ stk₀ m₁ (by simp at hl₁ ⊢; omega) h₂ rfl hadm₀
        obtain ⟨sym, spec, hsp, ha⟩ := (hA t₀ stk₀ m₁ fa args ops lo top h₂ hok).2
        have hki := (entry_from hspecs hM hK hA h0 h₂ hi₀ hok sym spec hsp ha).2
        have hst : Star (openLTS L E) (.wait stk₀ m₁, t₀) (.callIn fa args ops lo top :: u ++ [e]) c' := by
          simpa using Star.step hs₀ (h₃.trans (Star.single hs))
        rcases hev with ⟨r, sn, rfl⟩ | hy | hna
        · exact hki.ret u r sn c' stk m hst hu (hc'.trans hw)
        · exact hki.yield u e c' stk m hst (by simp [InCall, hu]) hy (hc'.trans hw)
        · exact absurd hadm hna
      all_goals
        have := star_stop h₃ (by simp [hw'])
        rw [this, hw'] at hr
        exact hr.elim

end

end VerifiedCC.Proof.CallSpec
