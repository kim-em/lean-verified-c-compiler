/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Emit.LinkCommons
import VerifiedCC.Target.LinkTests

/-!
# Tests of the link facts of our commons

`LinkTests.Commons.commonLink`: our unit's 4-byte common `x` and a
foreign 16-byte one, at the base `0x405000`. The link gives `LinkOut`
(`out`), so our common's request no longer stops the emission proofs'
link facts. `x` resolves to common storage, not to a strong definition
(`storage`):
* our extent is 4 bytes (`ourCommonSize`);
* the linker's nonforeign `.bss` piece `[0x405000, 0x405004)`, labelled
  `x`, is a common piece;
* the foreign tail `[0x405004, 0x405010)` is one too (the split case);
* the label starts a run of our 4 bytes in the piece.

A strong foreign `x` preempts our common instead (`preempted`).
-/

namespace VerifiedCC.Proof.Emit.LinkCommonsTests

open VerifiedCC.Target VerifiedCC.Target.Link VerifiedCC.Target.LinkTests VerifiedCC.Target.LinkTests.Commons

/-- `commonLink`'s components. -/
def cs : List Component := [ourC [comm "x" 4 4] ["x"], libc, fc [comm "x" 16 16]]

theorem ok : ∃ L, linkWith [("x", 0x405000)] cs envRetL = .ok L := by
  cases h : linkWith [("x", 0x405000)] cs envRetL with
  | ok L => exact ⟨L, rfl⟩
  | error e =>
    have : resOf commonLink "x" = some (.commonStorage 16 16) := common_storage.2.1
    rw [show commonLink = linkWith [("x", 0x405000)] cs envRetL from rfl, h] at this
    cases this

theorem strong : OursStrong cs := by
  intro c hc hf d hd
  simp only [cs, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl
  · simp only [ourC, comm, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl <;> rfl
  · cases hf
  · cases hf

/-- **The link of our common gives `LinkOut`.** -/
theorem out {L : Linked} (h : linkWith [("x", 0x405000)] cs envRetL = .ok L) : LinkOut cs L :=
  linkOut_of_linkWith h strong

/-- No row of `x` is a strong regular definition. -/
theorem no_strong_x {j : Nat} {c : Component} {d : SymDef} (hc : cs[j]? = some c) (hd : d ∈ c.defs)
    (hn : d.name = "x") (hr : d.form = .regular) (hw : d.weak = false) : False := by
  have hnil : (defsOf cs "x").filter (fun d => d.2.form == .regular && !d.2.weak) = [] := by decide +kernel
  have hm : (j, d) ∈ defsOf cs "x" := by
    unfold defsOf
    exact List.mem_flatMap.mpr ⟨(c, j), by rw [List.mem_zipIdx_iff_getElem?]; simpa using hc,
      List.mem_map.mpr ⟨d, List.mem_filter.mpr ⟨hd, by simp [hn]⟩, rfl⟩⟩
  have := (List.filter_eq_nil_iff.mp hnil) (j, d) hm
  simp [hr, hw] at this

/-- **Our common `x` resolves to common storage**, its 4 bytes a
nonforeign common piece at the base, labelled `x`, with the foreign
tail of the 16-byte allocation beside it. -/
theorem storage {L : Linked} (h : linkWith [("x", 0x405000)] cs envRetL = .ok L) :
    ourCommonSize cs "x" = 4 ∧
    ({ foreign := false, kind := .bss, base := 0x405000, dirs := [⟨.label "x", 0⟩, blank 4] } : Piece) ∈
      L.commonPieces ∧
    ({ foreign := true, kind := .bss, base := 0x405004, dirs := [blank 12] } : Piece) ∈ L.commonPieces ∧
    LabelRunIn L "x" 4 { foreign := false, kind := .bss, base := 0x405000, dirs := [⟨.label "x", 0⟩, blank 4] } := by
  have ho : ourCommonSize cs "x" = 4 := by decide +kernel
  rcases ourCommon_resolves h (i := 0) rfl rfl (d := comm "x" 4 4) (by simp [ourC]) rfl with
    ⟨j, c', d', hc', hd', hn, hr, hw⟩ | ⟨s, a, b, -, hfl, -, -, hq⟩
  · exact (no_strong_x hc' hd' hn hr hw).elim
  have hb : b = 0x405000 := by
    have hf0 : List.filter (fun x : Label × Nat => x.fst == "x") [("x", 0x405000)] = [("x", 0x405000)] := by
      decide +kernel
    have hfl' : List.filter (fun x : Label × Nat => x.fst == "x") [("x", 0x405000)] = [("x", b)] := hfl
    rw [hf0] at hfl'
    simp only [List.cons.injEq, Prod.mk.injEq, and_true, true_and] at hfl'
    exact hfl'.symm
  subst hb
  have hq : ({ foreign := false, kind := .bss, base := 0x405000, dirs := [⟨.label "x", 0⟩, blank 4] } : Piece) ∈
      L.commonPieces := by
    have : (comm "x" 4 4).name = "x" := rfl
    rw [this, ho] at hq; exact hq
  obtain ⟨n, s', a', b', hres, -, -, -, heq, htail⟩ := ourCommon_piece h hq rfl
  simp at heq
  obtain ⟨rfl, rfl, -⟩ := heq
  have hcr : commonResolved cs = [("x", 16, 16)] := by decide +kernel
  rw [hcr, List.mem_singleton] at hres
  simp only [Prod.mk.injEq] at hres
  obtain ⟨-, rfl, -⟩ := hres
  rw [ho] at htail
  exact ⟨ho, hq, htail (by decide), ourCommon_run h hq⟩

/-- A strong foreign `x` of 4 bytes at `0x403000`. -/
def csStrong : List Component := [ourC [comm "x" 4 4] ["x"], libc, strongObj "x" 0x403000 4]

/-- **A strong definition preempts our common**: the foreign `x` is the
strong regular row `ourCommon_resolves` finds, and `x` has no common
storage. -/
theorem preempted : commonResolved csStrong = [] ∧
    ∃ (j : Nat) (c : Component) (d : SymDef), csStrong[j]? = some c ∧ d ∈ c.defs ∧ d.name = "x" ∧
      d.form = .regular ∧ d.weak = false :=
  ⟨by decide +kernel, 2, strongObj "x" 0x403000 4, _, rfl, List.mem_singleton_self _, rfl, rfl, rfl⟩

end VerifiedCC.Proof.Emit.LinkCommonsTests
