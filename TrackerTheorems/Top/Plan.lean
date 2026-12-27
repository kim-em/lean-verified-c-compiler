/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Top.Outcome
import TrackerTheorems.Says

/-!
# The plans of the run

A whole program's top-level derivation (`TrackerTheorems/Top/Program.lean`)
calls `main` in, runs `main`'s derivation, returns a status to the
environment and takes its `.exit` response with that status. A **plan** (`Plan W`) fixes what that
derivation keeps and what every behaviour then has:
* `Mid`, the events of `main`'s run so far after the call in, and `Body`,
  those at its return with the returned status (`main`'s proof is given
  the first and must reach its return with the second);
* `Inv`, the invariant of the whole trace, which the empty trace, a
  trace of `main`'s run and a returned trace have, and which names only
  calls of functions of `W.libc` (`Plan.calls`, for `CallsOK`);
* `Tgt`, the property of behaviours, which each end of the derivation
  gives (`Plan.beh`, from `beh_of_reach`).

Two plans:
* `Plan.writes out`, in the world `{}`: `main` makes the calls of
  `putchar` for `out` (`Writes`) and returns 0, and every behaviour has the outcome
  `Outcome {} out`, the full description of the `putchar` rows;
* `Plan.says W Pt`, in any world: the text written so far is a prefix
  of a text of bytes with the property `Pt` and every call is to a
  function of `W.libc` (`SaysInv`); at `main`'s return, unless an output
  call failed, the written text has `Pt`, whatever status `main` returns;
  and every behaviour `Says W Pt`.
  Calls of functions that write nothing (`getchar`, `malloc`, `free`)
  leave the written text as it is (`Common.scan`), so a program that
  makes them is covered; `Outcome W out` is not, since its run (`Seg`)
  is of output calls only.
-/

namespace TrackerTheorems.Top

open VerifiedCC VerifiedCC.C VerifiedCC.Sem VerifiedCC.Logic TrackerTheorems.Run TrackerTheorems.Common

/-- **A plan of the run in the world `W`** (module documentation). -/
structure Plan (W : World) where
  /-- The events of `main`'s run so far, after the call in. -/
  Mid : List Event → Prop
  /-- The events of `main`'s run at its return, after the call in, with
  the returned status. -/
  Body : List Event → BitVec 32 → Prop
  /-- The invariant of the whole trace. -/
  Inv : List Event → Prop
  /-- The property of every behaviour. -/
  Tgt : Beh Event → Prop
  /-- A returned run is a run so far. -/
  mid_body : ∀ {evs st}, Body evs st → Mid evs
  inv_nil : Inv []
  inv_mid : ∀ {fa ops lo top p}, Mid p → Inv (.callIn fa [] ops lo top :: p)
  inv_ret : ∀ {fa ops lo top evs st sn}, Body evs st →
    Inv (.callIn fa [] ops lo top :: evs ++ [.retOut (some (.mk 32 st)) sn])
  /-- The invariant names only calls of functions of `W.libc`. -/
  calls : ∀ {tr f args sp}, Inv tr → Event.extCall f args sp ∈ tr → ∃ fn ∈ W.libc, fn.name = f
  tgt_nil : Tgt (.term [])
  tgt_ret : ∀ {fa ops lo top evs st sn}, Body evs st →
    Tgt (.term (.callIn fa [] ops lo top :: evs ++ [.retOut (some (.mk 32 st)) sn]))
  tgt_exit : ∀ {fa ops lo top evs st sn ops'}, Body evs st →
    Tgt (.term (.callIn fa [] ops lo top :: evs ++ [.retOut (some (.mk 32 st)) sn, .exit st ops']))
  tgt_envBad : ∀ {tr e}, Inv tr → Tgt (.envBad (tr ++ [e]))
  tgt_diverge : ∀ {tr}, Pending W tr → Inv tr → Tgt (.diverge tr)

variable {W : World} (R : Plan W)

/-- **A state waiting at the top level**, the environment in control and
nothing pending: before `main` is called in, or after it returned a
status having run as `R.Body` says. -/
def TopG (c : State × List Event) : Prop :=
  (∃ m, c.1 = .wait [] m) ∧
    (c.2 = [] ∨ ∃ fa ops lo top evs st sn, R.Body evs st ∧
      c.2 = .callIn fa [] ops lo top :: evs ++ [.retOut (some (.mk 32 st)) sn])

/-- The waiting states of the top-level derivation: pending in a call of
a function of `W.libc` (`CallW`), or at the top level. -/
def WaitG (c : State × List Event) : Prop := CallW W c ∨ TopG R c

/-- The end of the run: the modeled final state `.halted`, after `main`
returned a status and the environment responded with `.exit` of it. -/
def DoneG (c : State × List Event) : Prop :=
  c.1 = .halted ∧ ∃ fa ops lo top evs st sn ops', R.Body evs st ∧
    c.2 = .callIn fa [] ops lo top :: evs ++ [.retOut (some (.mk 32 st)) sn, .exit st ops']

/-- **The behaviours of a top-level derivation of a plan**: from the
start, with the empty trace, no undefined behaviour, and every behaviour
has the plan's property. The invariant may add a condition `X` on the
states. -/
theorem Plan.beh {L : Linked} {E : EnvSpec} {X : State × List Event → Prop} {c₀ : State × List Event}
    (hc₀ : c₀.2 = []) (h : Reach (openLTS L E) (fun c => R.Inv c.2 ∧ X c) (WaitG R) (DoneG R) c₀) :
    Safe (openLTS L E) c₀ ∧ ∀ b, Behaves (openLTS L E) c₀ b → R.Tgt b := by
  refine beh_of_reach (W := W) (fun c hw => hw.imp id fun h => h.1) (fun c hq => hq.1) ?_ ?_
    (fun c e _ hi => R.tgt_envBad hi.1) (fun c _ hc hi => R.tgt_diverge hc.2 hi.1) hc₀ h
  · rintro c ⟨-, fa, ops, lo, top, evs, st, sn, ops', hb, hc⟩
    rw [hc]; exact R.tgt_exit hb
  · rintro c m (⟨⟨_, _, _, _, _, _, _, _, _, _, h⟩, -⟩ | ⟨-, h₀ | ⟨fa, ops, lo, top, evs, st, sn, hb, hc⟩⟩) hm
    · rw [hm] at h; cases h
    · rw [h₀]; exact R.tgt_nil
    · rw [hc]; exact R.tgt_ret hb

/-! ### The plan of the `putchar` rows -/

section
variable {out : String}

theorem Seg.extCall_putchar {h : List Event} {outs : List (List Char)} {tr : List Event} (hs : Seg {} h outs tr)
    {f : String} {args : List AbiVal} {sp : Nat} (he : Event.extCall f args sp ∈ tr) : f = "putchar" := by
  induction hs with
  | nil => cases he
  | @out h fn args' sp' steps v ops piece outs tr hfn _ _ _ ih =>
    rw [List.mem_append, List.mem_cons, List.mem_cons] at he
    rcases he with (he | he) | he | he
    · cases he; simp only [List.mem_singleton] at hfn; subst hfn; rfl
    · obtain ⟨_, _, he⟩ := List.mem_map.1 he; cases he
    · cases he
    · exact ih he

theorem RunPrefix.extCall_putchar {tr : List Event} (h : RunPrefix {} out tr) {f : String} {args : List AbiVal}
    {sp : Nat} (he : Event.extCall f args sp ∈ tr) : f = "putchar" := by
  obtain ⟨full, ⟨fa, ops, lo, top, outs, evs, sn, ops', hs, -, rfl⟩, hp⟩ := h
  have he' := hp.subset he
  simp only [List.cons_append, List.mem_cons, List.mem_append, reduceCtorEq, false_or] at he'
  rcases he' with he' | he'
  · exact Top.Seg.extCall_putchar hs he'
  · cases he'

variable (hb : Bytes out.toList)
include hb

/-- The run's events up to a point of `main`'s `putchar` attempts are a
prefix of the run. -/
theorem runPrefix_of {fa : Nat} {ops : List EnvOp} {lo top : Nat} {p : List Event} (h : WritesPre out.toList p) :
    RunPrefix {} out (.callIn fa [] ops lo top :: p) := by
  obtain ⟨evs, hw, ⟨t, ht⟩⟩ := h.extend
  refine ⟨_, ⟨fa, ops, lo, top, _, evs, fun _ => none, [], hw.seg (by simp) hb _, flatten_map_singleton _, rfl⟩,
    ⟨t ++ [.retOut (some (.mk 32 0)) fun _ => none, .exit 0 []], by rw [← ht]; simp⟩⟩

theorem returned_of {fa : Nat} {ops : List EnvOp} {lo top : Nat} {evs : List Event} {sn : Snapshot}
    (hw : Writes out.toList evs) :
    Returned {} out (.callIn fa [] ops lo top :: evs ++ [.retOut (some (.mk 32 0)) sn]) :=
  ⟨fa, ops, lo, top, _, evs, sn, hw.seg (by simp) hb _, flatten_map_singleton _, rfl⟩

/-- **The plan of a program meant to write `out` with `putchar`** in the
world `{}`: `main` makes the calls of `putchar` for `out` (`Writes`) and
returns 0, the trace is a prefix of the run (`RunPrefix`), and every
behaviour has the outcome `Outcome {} out`. -/
def Plan.writes : Plan {} where
  Mid := WritesPre out.toList
  Body evs st := Writes out.toList evs ∧ st = 0
  Inv := RunPrefix {} out
  Tgt := Outcome {} out
  mid_body hw := .done hw.1
  inv_nil := by
    obtain ⟨evs₀, hw₀⟩ := Writes.exists_ out.toList
    exact ⟨_, ⟨0, [], 0, 0, _, evs₀, fun _ => none, [], hw₀.seg (by simp) hb _, flatten_map_singleton _, rfl⟩,
      List.nil_prefix⟩
  inv_mid h := runPrefix_of hb h
  inv_ret {fa ops lo top evs st sn} := fun ⟨hw, hst⟩ => by
    subst hst
    exact ⟨_, ⟨fa, ops, lo, top, _, evs, sn, [], hw.seg (by simp) hb _, flatten_map_singleton _, rfl⟩,
      ⟨[.exit 0 []], by simp⟩⟩
  calls h he := ⟨.putchar, List.mem_singleton_self _, (RunPrefix.extCall_putchar h he).symm⟩
  tgt_nil := .inr (.inl rfl)
  tgt_ret := fun ⟨hw, hst⟩ => by subst hst; exact .inr (.inr (returned_of hb hw))
  tgt_exit {fa ops lo top evs st sn ops'} := fun ⟨hw, hst⟩ => by
    subst hst
    exact .inl ⟨fa, ops, lo, top, _, evs, sn, ops', hw.seg (by simp) hb _, flatten_map_singleton _, by simp⟩
  tgt_envBad h := ⟨_, _, rfl, h⟩
  tgt_diverge hp h := ⟨hp, h⟩

end

/-! ### The plan of a stated fact -/

/-- Every call of the trace is to a function of `W.libc`. -/
def LibCalls (W : World) (tr : List Event) : Prop :=
  ∀ f args sp, Event.extCall f args sp ∈ tr → ∃ fn ∈ W.libc, fn.name = f

/-- The text written in the trace is a prefix of a text of bytes with
the property `Pt`. -/
def TextPre (Pt : List Char → Prop) (tr : List Event) : Prop :=
  ∃ T, Pt T ∧ Bytes T ∧ written tr <+: T

/-- The invariant of the plan `Plan.says W Pt`. -/
def SaysInv (W : World) (Pt : List Char → Prop) (tr : List Event) : Prop := TextPre Pt tr ∧ LibCalls W tr

/-- **The events of `main`'s run at its return** for the plan
`Plan.says W Pt`, whatever the returned status: the invariant, and,
unless an output call failed, the written text has the property `Pt`. -/
def SaysBody (W : World) (Pt : List Char → Prop) (evs : List Event) : Prop :=
  SaysInv W Pt evs ∧ (¬ OutFailed evs → Pt (written evs))

/-- Events the scan skips from any pending calls. -/
theorem scan_append_skip {t : List Event} (ht : ∀ pend, scan pend t = ([], false)) (p : List Event) :
    scan [] (p ++ t) = scan [] p := by
  rw [scan_append, ht]
  split
  · rfl
  · rename_i h; simp only [List.append_nil]; exact Prod.ext rfl (by simpa using h)

theorem scan_retOut_any (v : Option AbiVal) (sn : Snapshot) (pend : List String) :
    scan pend [.retOut v sn] = ([], false) := by
  cases pend <;> rfl

theorem scan_retOut_exit_any (v : Option AbiVal) (sn : Snapshot) (st : BitVec 32) (ops : List EnvOp)
    (pend : List String) : scan pend [.retOut v sn, .exit st ops] = ([], false) := by
  cases pend <;> rfl

theorem scan_callIn_ret {fa : Nat} {ops : List EnvOp} {lo top : Nat} {evs t : List Event}
    (ht : ∀ pend, scan pend t = ([], false)) : scan [] (.callIn fa [] ops lo top :: evs ++ t) = scan [] evs := by
  rw [List.cons_append, scan_callIn, scan_append_skip ht]

theorem libCalls_cons_callIn {W : World} {fa : Nat} {ops : List EnvOp} {lo top : Nat} {p : List Event}
    (h : LibCalls W p) : LibCalls W (.callIn fa [] ops lo top :: p) := by
  intro f args sp he
  rcases List.mem_cons.1 he with he | he
  · cases he
  · exact h f args sp he

theorem libCalls_append_ret {W : World} {p : List Event} {v : Option AbiVal} {sn : Snapshot}
    (h : LibCalls W p) : LibCalls W (p ++ [.retOut v sn]) := by
  intro f args sp he
  rcases List.mem_append.1 he with he | he
  · exact h f args sp he
  · simp at he

theorem says_term {W : World} {Pt : List Char → Prop} {evs tr : List Event} (hb : SaysBody W Pt evs)
    (hs : scan [] tr = scan [] evs) : Says W Pt (.term tr) := by
  obtain ⟨⟨⟨T, hT, hB, hp⟩, -⟩, hok⟩ := hb
  have hw : written tr = written evs := by unfold written; rw [hs]
  have hf : OutFailed tr ↔ OutFailed evs := by unfold OutFailed; rw [hs]
  by_cases h : OutFailed evs
  · exact .inr (.inr ⟨hf.2 h, T, hT, hB, hw ▸ hp⟩)
  · exact .inr (.inl ⟨fun h' => h (hf.1 h'), hw ▸ hok h⟩)

/-- **The plan of the fact `Says W Pt`** (module documentation), for a
property `Pt` that some text of bytes has. -/
def Plan.says (W : World) (Pt : List Char → Prop) (hPt : ∃ T, Pt T ∧ Bytes T) : Plan W where
  Mid := SaysInv W Pt
  Body evs _ := SaysBody W Pt evs
  Inv := SaysInv W Pt
  Tgt := Says W Pt
  mid_body hb := hb.1
  inv_nil := by
    obtain ⟨T, hT, hB⟩ := hPt
    exact ⟨⟨T, hT, hB, List.nil_prefix⟩, fun _ _ _ h => by cases h⟩
  inv_mid := fun ⟨⟨T, hT, hB, hp⟩, hc⟩ =>
    ⟨⟨T, hT, hB, by unfold written; rw [scan_callIn]; exact hp⟩, libCalls_cons_callIn hc⟩
  inv_ret := fun ⟨⟨⟨T, hT, hB, hp⟩, hc⟩, _⟩ =>
    ⟨⟨T, hT, hB, by unfold written; rw [scan_callIn_ret (scan_retOut_any _ _)]; exact hp⟩,
      libCalls_append_ret (libCalls_cons_callIn hc)⟩
  calls h he := h.2 _ _ _ he
  tgt_nil := .inl rfl
  tgt_ret hb := says_term hb (scan_callIn_ret (scan_retOut_any _ _))
  tgt_exit hb := says_term hb (scan_callIn_ret (scan_retOut_exit_any _ _ _ _))
  tgt_envBad := fun ⟨⟨T, hT, hB, hp⟩, _⟩ => ⟨_, _, T, rfl, hT, hB, hp⟩
  tgt_diverge hp := fun ⟨⟨T, hT, hB, hp'⟩, _⟩ => ⟨hp, T, hT, hB, hp'⟩

end TrackerTheorems.Top
