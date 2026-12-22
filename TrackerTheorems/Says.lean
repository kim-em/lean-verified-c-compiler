/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Statements
import TrackerTheorems.Writes

/-!
# From the full description to the stated fact

A sample theorem states one fact (`Common.Says W P`); its proof shows the
program's full description, `Common.Outcome W out`, and derives the fact
from it: when the output `out`, of bytes, has the property `P`, every
behaviour with outcome `Outcome W out` `Says W P` (`says_of_outcome`),
and the statements are monotone in the property (`CSpecOf.mono`,
`MachineSpecOf.mono`).

The written text grows with the trace (`written_append_prefix`), and a
segment writes its pieces, or a prefix of them once an output call has
failed (`Seg.scan`). A write with `putchar` (`Writes`) is a segment
(`Writes.seg`).
-/

namespace TrackerTheorems.Common

open VerifiedCC VerifiedCC.C VerifiedCC.Sem

/-! ### The written text -/

theorem LibFn.ofName?_name : ∀ fn : LibFn, LibFn.ofName? fn.name = some fn := by
  intro fn; cases fn <;> rfl

theorem isOutName_name (fn : LibFn) : isOutName fn.name = fn.isOut := by
  simp [isOutName, LibFn.ofName?_name]

/-- The pending external calls after the trace `tr`, from `pend` (as
`scan` keeps them). -/
def stk : List String → List Event → List String
  | pend, [] => pend
  | pend, .extCall f _ _ :: tr => stk (f :: pend) tr
  | f :: pend, .envStep _ :: tr => stk (f :: pend) tr
  | _ :: pend, .extRet _ _ :: tr => stk pend tr
  | pend, _ :: tr => stk pend tr

/-- **The scan of a trace's extension**: once an output call has failed,
nothing more is scanned; otherwise the extension's scan follows, from
the pending calls the trace left. -/
theorem scan_append (pend : List String) (p t : List Event) :
    scan pend (p ++ t) =
      if (scan pend p).2 then scan pend p
      else ((scan pend p).1 ++ (scan (stk pend p) t).1, (scan (stk pend p) t).2) := by
  induction p generalizing pend with
  | nil => simp [scan, stk]
  | cons e p ih =>
    cases e <;> cases pend <;> simp only [List.cons_append, scan, stk, ih]
    all_goals (repeat' split) <;> simp_all

theorem written_append_prefix (p t : List Event) : written p <+: written (p ++ t) := by
  unfold written; rw [scan_append]
  split
  · exact List.prefix_refl _
  · exact List.prefix_append _ _

theorem written_prefix {p q : List Event} (h : p <+: q) : written p <+: written q := by
  obtain ⟨t, rfl⟩ := h; exact written_append_prefix p t

theorem OutFailed.append {p : List Event} (t : List Event) (h : OutFailed p) : OutFailed (p ++ t) := by
  unfold OutFailed at *; rw [scan_append]; simp [h]

theorem scan_callIn (pend : List String) (fa : Nat) (args : List AbiVal) (ops : List EnvOp) (lo top : Nat)
    (t : List Event) : scan pend (.callIn fa args ops lo top :: t) = scan pend t := by
  cases pend <;> rfl

theorem scan_retOut_exit (v : Option AbiVal) (sn : Snapshot) (st : BitVec 32) (ops : List EnvOp) :
    scan [] [.retOut v sn, .exit st ops] = ([], false) := rfl

theorem scan_retOut (v : Option AbiVal) (sn : Snapshot) : scan [] [.retOut v sn] = ([], false) := rfl

theorem outBytes_append (a b : List EnvOp) : outBytes (a ++ b) = outBytes a ++ outBytes b := by
  simp [outBytes, List.filterMap_append]

/-- The scan of a pending call's partial responses: each writes its
bytes if the call is an output function's. -/
theorem scan_steps (f : String) (pend : List String) (steps : List (List EnvOp)) (t : List Event) :
    scan (f :: pend) (steps.map .envStep ++ t) =
      ((if isOutName f then outBytes steps.flatten else []) ++ (scan (f :: pend) t).1, (scan (f :: pend) t).2) := by
  induction steps with
  | nil => simp [outBytes]
  | cons s steps ih =>
    simp only [List.map_cons, List.cons_append, scan, ih, List.flatten_cons, outBytes_append]
    split <;> simp

theorem stk_steps (f : String) (pend : List String) (steps : List (List EnvOp)) (t : List Event) :
    stk (f :: pend) (steps.map .envStep ++ t) = stk (f :: pend) t := by
  induction steps with
  | nil => rfl
  | cons s steps ih => simp only [List.map_cons, List.cons_append, stk, ih]

theorem scan_out (fn : LibFn) (hout : fn.isOut = true) (args : List AbiVal) (sp : Nat) (steps : List (List EnvOp))
    (v : Option AbiVal) (ops : List EnvOp) (t : List Event) :
    scan [] (.extCall fn.name args sp :: steps.map .envStep ++ .extRet v ops :: t) =
      if reportsError v then (outBytes (steps.flatten ++ ops), true)
      else (outBytes (steps.flatten ++ ops) ++ (scan [] t).1, (scan [] t).2) := by
  rw [show scan [] (.extCall fn.name args sp :: steps.map .envStep ++ .extRet v ops :: t) =
    scan [fn.name] (steps.map .envStep ++ .extRet v ops :: t) from rfl, scan_steps]
  simp only [scan, isOutName_name, hout, ite_true, outBytes_append]
  split <;> simp

theorem stk_out (fn : LibFn) (args : List AbiVal) (sp : Nat) (steps : List (List EnvOp)) (v : Option AbiVal)
    (ops : List EnvOp) (t : List Event) :
    stk [] (.extCall fn.name args sp :: steps.map .envStep ++ .extRet v ops :: t) = stk [] t := by
  simp only [List.cons_append, stk, stk_steps]

/-- **A segment writes its pieces**: its scan from no pending call
leaves none pending, and its written text is the pieces, or, once an
output call failed, a prefix of them. -/
theorem Seg.scan {W : World} {h : List Event} {outs : List (List Char)} {tr : List Event} (hs : Seg W h outs tr) :
    stk [] tr = [] ∧ ((Common.scan [] tr).2 = false → (Common.scan [] tr).1 = outs.flatten) ∧
      (Common.scan [] tr).1 <+: outs.flatten := by
  induction hs with
  | nil => exact ⟨rfl, fun _ => rfl, List.prefix_refl _⟩
  | @out h fn args sp steps v ops piece outs tr _ hout hr _ ih =>
    obtain ⟨ih₁, ih₂, ih₃⟩ := ih
    rw [scan_out fn hout, stk_out, List.flatten_cons]
    refine ⟨ih₁, ?_, ?_⟩
    · rcases hr with ⟨he, hb⟩ | ⟨he, -⟩
      · simp only [he, Bool.false_eq_true, ite_false]; intro h'; rw [hb, ih₂ h']
      · simp [he]
    · rcases hr with ⟨he, hb⟩ | ⟨he, hb⟩
      · simp only [he, Bool.false_eq_true, ite_false]; rw [hb]; exact (List.prefix_append_right_inj _).2 ih₃
      · simp only [he, ite_true]; exact hb.trans (List.prefix_append _ _)

/-- The scan of a segment followed by events that scan to nothing. -/
theorem Seg.scan_tail {W : World} {h : List Event} {outs : List (List Char)} {evs t : List Event}
    (hs : Seg W h outs evs) (ht : Common.scan [] t = ([], false)) :
    (¬ (Common.scan [] (evs ++ t)).2 = true → (Common.scan [] (evs ++ t)).1 = outs.flatten) ∧
      (Common.scan [] (evs ++ t)).1 <+: outs.flatten := by
  obtain ⟨h₁, h₂, h₃⟩ := hs.scan
  rw [scan_append, h₁, ht]
  by_cases hb : (Common.scan [] evs).2 = true
  · simp only [hb, ite_true]; exact ⟨fun h => absurd trivial h, h₃⟩
  · simp only [hb, Bool.false_eq_true, ite_false, List.append_nil]
    have := h₂ (by simpa using hb)
    exact ⟨fun _ => this, this ▸ List.prefix_refl _⟩

/-- **Segments compose by appending** (section 5), the second's history
the first's extended. -/
theorem Seg.append {W : World} {h : List Event} {o₁ o₂ : List (List Char)} {t₁ t₂ : List Event}
    (h₁ : Seg W h o₁ t₁) (h₂ : Seg W (h ++ t₁) o₂ t₂) : Seg W h (o₁ ++ o₂) (t₁ ++ t₂) := by
  induction h₁ with
  | nil => simpa using h₂
  | out hfn hout hr _ ih =>
    have := Seg.out hfn hout hr (ih (by simpa using h₂))
    simpa using this

/-- **One output call is a segment**: its call, its partial responses
and its return, writing its piece whole, or a prefix of it with an
error. -/
theorem Seg.one {W : World} {h : List Event} {fn : LibFn} {args : List AbiVal} {sp : Nat}
    {steps : List (List EnvOp)} {v : Option AbiVal} {ops : List EnvOp} {piece : List Char}
    (hfn : fn ∈ W.libc) (hout : fn.isOut = true) (hr : OutResp piece v (steps.flatten ++ ops)) :
    Seg W h [piece] (.extCall fn.name args sp :: steps.map .envStep ++ [.extRet v ops]) :=
  .out hfn hout hr .nil

theorem Run.scan {W : World} {out : String} {tr : List Event} (h : Run W out tr) :
    (¬ OutFailed tr → written tr = out.toList) ∧ written tr <+: out.toList := by
  obtain ⟨fa, ops, lo, top, outs, evs, sn, ops', hs, hf, rfl⟩ := h
  unfold OutFailed written
  rw [List.cons_append, scan_callIn, ← hf]
  exact hs.scan_tail (scan_retOut_exit _ _ _ _)

theorem Returned.scan {W : World} {out : String} {tr : List Event} (h : Returned W out tr) :
    (¬ OutFailed tr → written tr = out.toList) ∧ written tr <+: out.toList := by
  obtain ⟨fa, ops, lo, top, outs, evs, sn, hs, hf, rfl⟩ := h
  unfold OutFailed written
  rw [List.cons_append, scan_callIn, ← hf]
  exact hs.scan_tail (scan_retOut _ _)

theorem RunPrefix.written {W : World} {out : String} {tr : List Event} (h : RunPrefix W out tr) :
    written tr <+: out.toList := by
  obtain ⟨full, hr, hp⟩ := h
  exact (written_prefix hp).trans hr.scan.2

/-- **The full description gives the fact**: if the output `out`, of
bytes, has the property `P`, a behaviour with outcome `Outcome W out`
says `P`. -/
theorem says_of_outcome {W : World} {P : List Char → Prop} {out : String} (hb : Bytes out.toList)
    (hP : P out.toList) : ∀ b, Outcome W out b → Says W P b
  | .term tr, h => by
    have key : ((¬ OutFailed tr → written tr = out.toList) ∧ written tr <+: out.toList) →
        Says W P (.term tr) := fun ⟨h₁, h₂⟩ => by
      by_cases hf : OutFailed tr
      · exact .inr (.inr ⟨hf, out.toList, hP, hb, h₂⟩)
      · exact .inr (.inl ⟨hf, (h₁ hf) ▸ hP⟩)
    rcases h with h | h | h
    · exact key h.scan
    · exact .inl h
    · exact key h.scan
  | .envBad _, ⟨p, e, h, hp⟩ => ⟨p, e, out.toList, h, hP, hb, hp.written⟩
  | .diverge _, ⟨hc, hp⟩ => ⟨hc, out.toList, hP, hb, hp.written⟩
  | .fault _, h | .ub _, h | .trap _, h | .stuck _, h | .react _, h => h.elim

/-! ### Writes with `putchar` -/

theorem charArg_byte {ch : Char} (hc : ch.toNat < 256) : Char.ofNat ((charArg ch).truncate 8).toNat = ch := by
  simp [charArg, Nat.mod_eq_of_lt hc]

/-- **A write with `putchar` is a segment** of a world that lists
`putchar`, each call writing its character, whole or (with `EOF`) a
prefix. -/
theorem Writes.seg {W : World} (hW : LibFn.putchar ∈ W.libc) {s : List Char} {evs : List Event} (hw : Writes s evs)
    (hb : Bytes s) (h : List Event) : Seg W h (s.map ([·])) evs := by
  induction hw generalizing h with
  | nil => exact .nil
  | @cons ch s r ops evs sp ha _ ih =>
    have h1 : ch.toNat < 256 := hb ch List.mem_cons_self
    refine .out (fn := .putchar) (steps := []) hW rfl ?_ (ih (fun c hc => hb c (List.mem_cons_of_mem _ hc)) _)
    obtain ⟨c, hc, r', ops', he, hr⟩ := ha ⟨fun _ => False, fun _ _ => False, fun _ _ => False, fun _ => False⟩
      ⟨fun _ => False, fun _ _ => False, fun _ _ => False, fun _ => False⟩
    simp only [List.cons.injEq, AbiVal.mk.injEq, heq_eq_eq, true_and, and_true] at hc
    subst hc
    simp only [Event.extRet.injEq, Option.some.injEq, AbiVal.mk.injEq, heq_eq_eq, true_and] at he
    obtain ⟨rfl, rfl⟩ := he
    have hbyte : outBytes [.output 1 ((charArg ch).truncate 8)] = [ch] := by
      simp only [outBytes, List.filterMap_cons, List.filterMap_nil]; rw [charArg_byte h1]
    rcases hr with ⟨rfl, rfl⟩ | ⟨rfl, hops⟩
    · refine .inl ⟨?_, hbyte⟩
      simp [reportsError, BitVec.msb_setWidth]
    · refine .inr ⟨by decide, ?_⟩
      rcases hops with rfl | rfl
      · exact List.nil_prefix
      · exact hbyte ▸ List.prefix_refl _

theorem flatten_map_singleton (s : List Char) : (s.map ([·])).flatten = s := by
  induction s with
  | nil => rfl
  | cons c s ih => simp [ih]

/-! ### Monotonicity of the statements -/

theorem CSpecOf.mono {units : List LeanCFrontend.Ast.Program} {W : World} {P Q : Beh Event → Prop}
    (hPQ : ∀ b, P b → Q b) (h : CSpecOf units W P) : CSpecOf units W Q :=
  fun os ho => (h os ho).imp id fun h => h.imp id fun h => h.imp id fun h A c₀ syms hi hs hh =>
    (h A c₀ syms hi hs hh).imp id fun h => h.imp id fun hb b hbs => hPQ b (hb b hbs)

theorem MachineSpecOf.mono {units : List LeanCFrontend.Ast.Program} {W : World} {P Q : Beh Event → Prop}
    (hPQ : ∀ b, P b → Q b) (h : MachineSpecOf units W P) : MachineSpecOf units W Q := by
  intro os prof bases commons foreign envRet L st s₀ A ho hL _ _ hld hfp
  obtain ⟨c₀, hst, hc, hb⟩ := h os prof bases commons foreign envRet L st s₀ A ho hL hld hfp
  exact ⟨c₀, hst, hc, fun bt hbt => (hb bt hbt).imp fun bs ⟨hbs, hp, hr⟩ => ⟨hbs, hPQ bs hp, hr⟩⟩

end TrackerTheorems.Common
