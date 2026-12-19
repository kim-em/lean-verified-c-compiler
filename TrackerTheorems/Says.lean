/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Statements
import TrackerTheorems.Writes

/-!
# From the full description to the stated fact

A sample theorem states one fact (`Common.Says P`); its proof shows the
program's full description, `Common.Outcome out`, and derives the fact
from it: when the output `out` has the property `P`, every behaviour
with outcome `Outcome out` `Says P` (`says_of_outcome`), and the
statements are monotone in the property (`CSpecOf.mono`,
`MachineSpecOf.mono`).
-/

namespace TrackerTheorems.Common

open VerifiedCC VerifiedCC.C VerifiedCC.Sem

theorem text_append (a b : List Event) : text (a ++ b) = text a ++ text b := List.flatMap_append

theorem text_cons (e : Event) (t : List Event) : text (e :: t) = evText e ++ text t := List.flatMap_cons

theorem charArg_text {ch : Char} (hc : ch.toNat < 256) : Char.ofNat ((charArg ch).truncate 8).toNat = ch := by
  simp [charArg, Nat.mod_eq_of_lt hc]

/-- Every character of `s` is below 256 (a byte). -/
def Bytes (s : List Char) : Prop := ∀ ch ∈ s, ch.toNat < 256

theorem Writes.text {s : List Char} {evs : List Event} (h : Writes s evs) (hb : Bytes s) : text evs = s := by
  induction h with
  | nil => rfl
  | @cons ch s r ops evs _ _ ih =>
    have h1 : ch.toNat < 256 := hb ch List.mem_cons_self
    have h2 : Bytes s := fun c hc => hb c (List.mem_cons_of_mem _ hc)
    rw [text_cons, text_cons, ih h2]
    have he : evText (.extCall "putchar" [.mk 32 (charArg ch)]) = [ch] := by
      simp only [evText]; rw [charArg_text h1]
    rw [he]; rfl

theorem Run.text {out : String} {tr : List Event} (h : Run out tr) (hb : Bytes out.toList) : text tr = out.toList := by
  obtain ⟨_, _, _, _, _, hw, rfl⟩ := h
  simp [text_cons, text_append, evText, hw.text hb]
  rfl

theorem Returned.text {out : String} {tr : List Event} (h : Returned out tr) (hb : Bytes out.toList) :
    text tr = out.toList := by
  obtain ⟨_, _, _, _, hw, rfl⟩ := h
  simp [text_cons, text_append, evText, hw.text hb]
  rfl

theorem RunPrefix.text {out : String} {tr : List Event} (h : RunPrefix out tr) (hb : Bytes out.toList) :
    text tr <+: out.toList := by
  obtain ⟨full, hr, t, rfl⟩ := h
  exact ⟨Common.text t, by rw [← text_append, hr.text hb]⟩

/-- **The full description gives the fact**: if the output `out`, of
bytes, has the property `P`, a behaviour with outcome `Outcome out` says
`P`. -/
theorem says_of_outcome {P : List Char → Prop} {out : String} (hb : Bytes out.toList) (hP : P out.toList) :
    ∀ b, Outcome out b → Says P b
  | .term tr, h => by
    rcases h with h | h | h
    · exact .inr ((h.text hb) ▸ hP)
    · exact .inl h
    · exact .inr ((h.text hb) ▸ hP)
  | .envBad _, ⟨p, e, h, hp⟩ => ⟨p, e, out.toList, h, hP, hp.text hb⟩
  | .diverge _, ⟨hc, hp⟩ => ⟨hc, out.toList, hP, hp.text hb⟩
  | .fault _, h | .ub _, h | .trap _, h | .stuck _, h | .react _, h => h.elim

theorem CSpecOf.mono {program : LeanCFrontend.Ast.Program} {P Q : Beh Event → Prop} (hPQ : ∀ b, P b → Q b)
    (h : CSpecOf program P) : CSpecOf program Q :=
  fun o A c₀ ho hi => (h o A c₀ ho hi).imp id fun hb b hbs => hPQ b (hb b hbs)

theorem MachineSpecOf.mono {program : LeanCFrontend.Ast.Program} {P Q : Beh Event → Prop} (hPQ : ∀ b, P b → Q b)
    (h : MachineSpecOf program P) : MachineSpecOf program Q := by
  intro o prof bases foreign envRet L st s₀ A ho hL hld hfp
  obtain ⟨c₀, hst, hb⟩ := h o prof bases foreign envRet L st s₀ A ho hL hld hfp
  exact ⟨c₀, hst, fun bt hbt => (hb bt hbt).imp fun bs ⟨hbs, hp, hr⟩ => ⟨hbs, hPQ bs hp, hr⟩⟩

end TrackerTheorems.Common
