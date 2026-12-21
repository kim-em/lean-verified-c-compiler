/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Target.PieTransfer

/-!
# A checked shared object's link as a library (PIC PR 6b)

docs/design/CODE-MODELS.md, section 10, D4. The linked-image check links
a shared object's components as it does an executable's, with a
placeholder return label (`CheckImage.sharedEnvRet`), and
`PieTransfer.checkFile_nil_at` gives that link at every admitted bias
(`PieTransfer.AtBias.link`). The statements' link of a shared object is
`Link.link … .lib` (`VerifiedCCSpec/Correctness.lean`, *Executables and
shared objects*). `link_lib_of_ok`: any successful link of the
components is also a successful `.lib` link, whatever return label
either is given, and the two agree but for the return label, which the
`.lib` link takes fresh (`Link.freshLabel`), and the profile. So a checked shared
object's components meet the `.lib` link premise.
-/

namespace VerifiedCC.Target.LibLink

open VerifiedCC.Target.Link

/-- **A successful link is also a successful shared-object link**: the
`.lib` link of the same components succeeds, with the same pieces,
externs, exports, symbols, volatile table and kept `PT_GNU_RELRO`
ranges, a fresh return label and the `.lib` profile. -/
theorem link_lib_of_ok {cs : List Component} {e e' : Label} {prof : Profile} {L : Linked}
    (h : link cs e prof = .ok L) :
    link cs e' .lib = .ok { L with envRet := freshLabel L.exe.program, profile := .lib } := by
  have key : ∀ (b : Prop) [Decidable b] (x : Linked) (es : List LinkError),
      b → (if b then Except.ok x else Except.error es) = Except.ok x := by
    intro b _ x es hb; simp [hb]
  unfold link at h
  obtain ⟨he, rfl⟩ := ImageCheck.ite_ok h
  unfold link
  refine key _ _ _ ?_
  simp only [List.isEmpty_iff, List.append_eq_nil_iff] at he ⊢
  exact ⟨⟨⟨⟨⟨⟨he.1.1.1.1.1.1, he.1.1.1.1.1.2⟩, he.1.1.1.1.2⟩, he.1.1.1.2⟩, by simp⟩, he.1.2⟩, he.2⟩

/-- **A link's profile is the one it was asked for.** -/
theorem link_profile {cs : List Component} {envRet : Label} {prof : Profile} {L : Linked}
    (h : link cs envRet prof = .ok L) : L.profile = prof := by
  have key : ∀ (b : Prop) [Decidable b] (x : Linked) (e : List LinkError),
      (if b then Except.ok x else Except.error e) = Except.ok L → L = x := by
    intro b _ x e h
    by_cases hb : b
    · simp only [hb, ite_true, Except.ok.injEq] at h; exact h.symm
    · simp [hb] at h
  unfold link at h
  rw [key _ _ _ h]

end VerifiedCC.Target.LibLink
