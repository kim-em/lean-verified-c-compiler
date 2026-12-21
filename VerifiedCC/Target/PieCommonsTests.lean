/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Target.PieTransfer.Commons
import VerifiedCC.Target.LinkTests

/-!
# Tests of the PIE transfer of common bases (docs/design/COMMONS.md, section 5)

Issue #1075. The fixture is `LinkTests.Commons.commonLink`: our 4-byte common `x`
(alignment 4) and a larger foreign one (16 bytes, alignment 16), so the
allocation `[0x405000, 0x405010)` is split: our piece `[0x405000,
0x405004)` and the foreign tail `[0x405004, 0x405010)`. Both alignments
divide a PIE's `loadAlign` of 4096, so at the bias `0x1000` the biased
`linkWith` equation holds (`Rebase.linkWith_rebase_of_requests`), and
the common base, the symbol value and both common pieces move, with
their ownership; the tail's coordinates are the rebased ones, not the
old. An allocation aligned to 8192, more than the bias admits, is
refused at the bias (`commonBase`), as `biasAlignProblems` refuses it
for the file (`ElfTests.pie_bias_align_commons`).
-/

namespace VerifiedCC.Target.PieCommonsTests

open VerifiedCC.Target.Link VerifiedCC.Target.LinkTests VerifiedCC.Target.LinkTests.Commons
  VerifiedCC.Target.PieTransfer
  VerifiedCC.Target.LinkWithFacts

def pieCs : List Component := [ourC [comm "x" 4 4] ["x"], libc, fc [comm "x" 16 16]]

def pieL : Linked := match commonLink with
  | .ok L => L
  | .error _ => { relro := [], pieces := [], externs := [], exported := [], envRet := "", profile := .exe }

theorem pie_link_isOk : commonLink.isOk = true := by decide +kernel

theorem pie_link : linkWith [("x", 0x405000)] pieCs envRetL = .ok pieL := by
  have h := pie_link_isOk
  unfold pieL
  show commonLink = _
  revert h
  cases commonLink with
  | ok L => intro _; rfl
  | error e => intro h; cases h

/-- **The biased `linkWith` equation** at `0x1000`. -/
theorem pie_biased :
    linkWith (Rebase.shiftCommons 0x1000 [("x", 0x405000)]) (pieCs.map (·.rebase 0x1000)) envRetL =
      .ok (pieL.rebase 0x1000) :=
  Rebase.linkWith_rebase_of_requests 0x1000 pie_link
    (by intro p hp; have : ∀ p ∈ pieL.pieces, p.hi + 0x1000 ≤ 2 ^ 47 := by decide +kernel
        exact this p hp)
    (by
      have : ∀ y ∈ linkContributions pieCs, ∀ s a, y.2.form = .common s a → a ∣ 0x1000 := by
        intro y hy s a hf
        have hm : y ∈ linkContributions pieCs := hy
        simp only [pieCs, linkContributions, linkInputs, Component.inputDefs, ourC, fc, comm, libc,
          List.zipIdx_cons, List.zipIdx_nil, List.flatMap_cons, List.flatMap_nil, inputDefsFrom,
          List.map_cons, List.map_nil, List.append_nil, List.cons_append, List.nil_append, List.mem_cons,
          List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl | rfl | rfl | rfl <;>
          simp [SymDef.contribution] at hf <;> (obtain ⟨-, rfl⟩ := hf; decide)
      exact this)

/-- At the bias: the resolution does not move; the base, the symbol
value and both common pieces move by `0x1000`, with their ownership
(`none`) and classification; the split tail is at the rebased
coordinates `[0x406004, 0x406010)`, not the old `[0x405004, 0x405010)`. -/
theorem pie_biased_facts :
    let r := linkWith (Rebase.shiftCommons 0x1000 [("x", 0x405000)]) (pieCs.map (·.rebase 0x1000)) envRetL
    resOf r "x" = some (.commonStorage 16 16) ∧ addrOf r "x" = some 0x406000 ∧
      (match r with | .ok L => L.symValue "x" | .error _ => none) = some 0x406000 ∧
      commonsOf r = [(false, .bss, 0x406000, 0x406004, ["x"]), (true, .bss, 0x406004, 0x406010, [])] ∧
      tailsOf r = [(0x406004, 0x406010)] ∧ tailsOf r ≠ tailsOf commonLink ∧
      ((placedOf r).map (·.2)) = [some 0, some 1, none, none] := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- The same at the bias, read off the moved program `pieL.rebase`. -/
theorem pie_rebased_tails :
    (pieL.rebase 0x1000).commonTails = [(0x406004, 0x406010)] ∧
      (pieL.rebase 0x1000).commonPieces.map shape =
        [(false, .bss, 0x406000, 0x406004, ["x"]), (true, .bss, 0x406004, 0x406010, [])] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel

/-- An allocation aligned to 8192, more than the bias `0x1000` admits: at
the bias its moved base is misaligned, and the biased link refuses it. -/
theorem pie_align_exceeds :
    errors (linkWith [("x", 0x406000)] [ourC [comm "x" 4 4] ["x"], libc, fc [comm "x" 16 8192]] envRetL) = [] ∧
      errors (linkWith (Rebase.shiftCommons 0x1000 [("x", 0x406000)])
        ([ourC [comm "x" 4 4] ["x"], libc, fc [comm "x" 16 8192]].map (·.rebase 0x1000)) envRetL) =
        [.commonBase "x"] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel

end VerifiedCC.Target.PieCommonsTests
