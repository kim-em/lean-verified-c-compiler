/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Says
import TrackerTheorems.Logic.OutCall

/-!
# An output call's responses as a segment

The stdio contracts judge a call's responses by the bytes they output
(`Libc.OutResp`, over `Libc.outs` and the call's history); a segment
(`Common.Seg`) reads the text from the trace (`Common.outBytes`, as
characters). A return the contract allows, after the call's partial
responses, writes the call's text whole with a result that reports no
error, or a prefix of it with one that does (`outResp_common`): so the
call is a one-call segment of its text (`seg_of_outResp`).
-/

namespace TrackerTheorems.Common

open VerifiedCC VerifiedCC.C

/-- The characters of the bytes `t`. -/
def chars (t : List (BitVec 8)) : List Char := t.map fun v => Char.ofNat v.toNat

theorem outBytes_eq (ops : List EnvOp) : outBytes ops = chars (Libc.outs ops) := by
  induction ops with
  | nil => rfl
  | cons op ops ih =>
    cases op with
    | output fd v =>
      by_cases h : fd = 1
      · subst h; simp [outBytes, Libc.outs, chars] at ih ⊢; exact ih
      · simp [outBytes, Libc.outs, chars, h] at ih ⊢; exact ih
    | _ => simp [outBytes, Libc.outs, chars] at ih ⊢; exact ih

theorem chars_append (a b : List (BitVec 8)) : chars (a ++ b) = chars a ++ chars b := List.map_append ..

theorem chars_prefix {a b : List (BitVec 8)} (h : a <+: b) : chars a <+: chars b := h.map _

theorem outs_append (a b : List EnvOp) : Libc.outs (a ++ b) = Libc.outs a ++ Libc.outs b := by
  simp [Libc.outs, List.filterMap_append]

theorem histOuts_steps (steps : List (List EnvOp)) : Libc.histOuts (steps.map .envStep) = Libc.outs steps.flatten := by
  induction steps with
  | nil => rfl
  | cons s steps ih =>
    simp only [List.map_cons, List.flatten_cons, outs_append, ← ih]
    simp [Libc.histOuts]

/-- **A return an output call's contract allows writes its text** whole
with a result that reports no error, or a prefix of it with one that
does (module documentation), where the contract's success results are
non-negative (`hok`) and its error results negative (`hbad`). -/
theorem outResp_common {R : Nat → Prop} {ok bad : BitVec 32 → Prop} {text : List (BitVec 8)}
    {steps : List (List EnvOp)} {v : Option AbiVal} {ops : List EnvOp}
    (hok : ∀ r, ok r → r.msb = false) (hbad : ∀ r, bad r → r.msb = true)
    (h : Libc.OutResp R ok bad text (steps.map .envStep) (.extRet v ops)) :
    OutResp (chars text) v (steps.flatten ++ ops) := by
  cases v with
  | none => exact h.elim
  | some av =>
  cases av with
  | mk w r =>
    by_cases hw : w = 32
    · subst hw
      obtain ⟨-, ⟨he, hr⟩ | ⟨hp, hr⟩⟩ := h
      · refine .inl ⟨by simpa [reportsError] using hok r hr, ?_⟩
        rw [outBytes_eq, outs_append, ← histOuts_steps, he]
      · refine .inr ⟨by simpa [reportsError] using hbad r hr, ?_⟩
        rw [outBytes_eq, outs_append, ← histOuts_steps]
        exact chars_prefix hp
    · cases w with
      | zero => exact h.elim
      | succ w =>
        match w, hw with
        | 31, hw => exact absurd rfl hw
        | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ | 10, _ | 11, _ | 12, _ | 13, _
        | 14, _ | 15, _ | 16, _ | 17, _ | 18, _ | 19, _ | 20, _ | 21, _ | 22, _ | 23, _ | 24, _ | 25, _ | 26, _
        | 27, _ | 28, _ | 29, _ | 30, _ => exact h.elim
        | w + 32, _ => exact h.elim
  | _ => exact h.elim

/-- **An output call is a segment of its text** (`Seg.one`). -/
theorem seg_of_outResp {W : World} {h : List Event} {fn : LibFn} {args : List AbiVal} {sp : Nat}
    {R : Nat → Prop} {ok bad : BitVec 32 → Prop} {text : List (BitVec 8)}
    {steps : List (List EnvOp)} {v : Option AbiVal} {ops : List EnvOp}
    (hfn : fn ∈ W.libc) (hout : fn.isOut = true)
    (hok : ∀ r, ok r → r.msb = false) (hbad : ∀ r, bad r → r.msb = true)
    (hr : Libc.OutResp R ok bad text (steps.map .envStep) (.extRet v ops)) :
    Seg W h [chars text] (.extCall fn.name args sp :: steps.map .envStep ++ [.extRet v ops]) :=
  Seg.one hfn hout (outResp_common hok hbad hr)

end TrackerTheorems.Common
