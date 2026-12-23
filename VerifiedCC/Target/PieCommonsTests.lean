/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Target.PieTransfer.Commons
import VerifiedCC.Target.LinkTests
import VerifiedCC.Target.ImageTests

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
for the file (`ElfTests.pie_bias_align_commons`). At the bias, `declsFit`
(f) accepts an extent ending exactly at the moved tail's start and refuses
extents that meet it (`pie_tail_fit_bias`, on `OpenTests.tailL`); a
size-free declaration exactly at the moved tail's end fits, and one past
the first moved tail but before a second's end does not
(`pie_tail_sizefree_bias`, on `OpenTests.tailAt`).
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

/-- **The tails' disjointness at the bias** (`Rebase.linkWith_tail_piece`,
`Rebase.tails_disjoint_rebase`): the split tail `[0x405004, 0x405010)`
is a placed foreign piece of `pieL`, and an extent `[0x404004,
0x404008)` disjoint from it stays, moved by `0x1000`, disjoint from the
rebased tail `[0x406004, 0x406010)`, whose old coordinates it meets
(`0x405004 < 0x405008`). -/
theorem pie_tail_disjoint :
    (∃ p ∈ pieL.commonPieces, p ∈ pieL.pieces ∧ p.foreign = true ∧ p.base = 0x405004 ∧ p.hi = 0x405010) ∧
      (∀ t ∈ (pieL.rebase 0x1000).commonTails, 0x404008 + 0x1000 ≤ t.1 ∨ t.2 ≤ 0x404004 + 0x1000) ∧
      ¬ (∀ t ∈ pieL.commonTails, 0x404008 + 0x1000 ≤ t.1 ∨ t.2 ≤ 0x404004 + 0x1000) := by
  have ht : pieL.commonTails = [(0x405004, 0x405010)] := by decide +kernel
  refine ⟨Rebase.linkWith_tail_piece (t := (0x405004, 0x405010)) pie_link (by rw [ht]; simp), Rebase.tails_disjoint_rebase 0x1000 pieL ?_, ?_⟩
  · rw [ht]; simp
  · rw [ht]; simp

/-- `OpenTests.tailL 16` with `x`'s recorded size 24, reaching into the tail. -/
def tailX24 : Linked :=
  { OpenTests.tailL 16 with
    symbols := (OpenTests.tailL 16).symbols.map fun (d : SymDef) => if d.name == "x" then { d with size := 24 } else d }

/-- **`declsFit` (f) at a nonzero bias** (`PieTransfer.declsFitTail_rebase`),
on `OpenTests.tailL` (tail `[0x2010, 0x2018)`) moved by `0x1000`, aligned
to every declaration's alignment: the moved tail is `[0x3010, 0x3018)`;
`x`, `[0x3000, 0x3010)` at the bias, ending exactly at the moved tail's
start, fits; `x` of recorded size 24, whose recorded range meets the
moved tail, and `y`, whose source extent starts at it, do not. -/
theorem pie_tail_fit_bias :
    ((OpenTests.tailL 16).rebase 0x1000).commonTails = [(0x3010, 0x3018)] ∧
      Open.addrNat ((OpenTests.tailL 16).rebase 0x1000) "x" = some 0x3000 ∧
      Open.declsFit ((OpenTests.tailL 16).rebase 0x1000) (OpenTests.declsF [("x", 16, 8)]) = true ∧
      Open.declsFit (Linked.rebase 0x1000 tailX24) (OpenTests.declsF [("x", 16, 8)]) = false ∧
      Open.declsFit ((OpenTests.tailL 0).rebase 0x1000) (OpenTests.declsF [("y", 4, 4)]) = false := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- **Size-free placement in `declsFit` (f) at a nonzero bias**: a label
with only an `objAligns` row passes when it is at or past every moved
tail's end. On `OpenTests.tailAt` moved by `0x1000`: `y` exactly at the
moved tail's end `0x3018` fits; with a second tail `[0x2028, 0x2030)`,
`y` at `0x3020`, past the first moved tail but before the second's end
`0x3030`, does not. -/
theorem pie_tail_sizefree_bias :
    ((OpenTests.tailAt 16 0x18).rebase 0x1000).commonTails = [(0x3010, 0x3018)] ∧
      Open.addrNat ((OpenTests.tailAt 16 0x18).rebase 0x1000) "y" = some 0x3018 ∧
      Open.declsFit ((OpenTests.tailAt 16 0x18).rebase 0x1000)
        { OpenTests.declsF [] with objAligns := [("y", 4)] } = true ∧
      ((OpenTests.tailAt 4 0x20 [(0x2010, 0x2018), (0x2028, 0x2030)]).rebase 0x1000).commonTails =
        [(0x3010, 0x3018), (0x3028, 0x3030)] ∧
      Open.addrNat ((OpenTests.tailAt 4 0x20 [(0x2010, 0x2018), (0x2028, 0x2030)]).rebase 0x1000) "y" =
        some 0x3020 ∧
      Open.declsFit ((OpenTests.tailAt 4 0x20 [(0x2010, 0x2018), (0x2028, 0x2030)]).rebase 0x1000)
        { OpenTests.declsF [] with objAligns := [("y", 4)] } = false := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-! ## Two GCC objects' `.data.rel.ro` in one PIE (settled item 13)

The layout GNU ld 2.41 gives `gcc -O2 -fPIE -c a.c b.c; gcc -pie -o t
a.o b.o -Wl,-z,relro,-z,now` (GCC 11.5), where `a.c` is

    int a_v; int *const a_p = &a_v; int fa(void) { return *a_p; }

and `b.c` is

    int b_v; int *const b_p = &b_v; int fb(void) { return *b_p; }
    int fa(void); int main(void) { return fa() + fb(); }

The link map places `a.o`'s `.data.rel.ro.local` (`a_p`, 8 bytes) at
`0x3db8` and `b.o`'s at `0x3dc0`, and `readelf -l` gives the PIE
(`ET_DYN`, with `PT_INTERP`) a `PT_GNU_RELRO` at `0x3da0` of `0x260`
bytes. The candidate the check reads from that header
(`ImageCheck.relroRanges`, both ends rounded down to pages) is `[0x3000,
0x4000)`, over both objects' pieces. Our unit, at the PIE's text, has
the unreferenced common requests `a_p` and `b_p` (an `int *const a_p;`
tentative definition each), which the objects' strong definitions
preempt. As one foreign component's range over another foreign
component's piece, `linkWith` keeps it and `Link.link` (without our
commons) drops it. -/

/-- The PIE's `PT_GNU_RELRO` header: `ET_DYN`, interpreted. -/
def gccFile : Elf.File :=
  let f := ImageTests.relroFile 0x3da0 (sz := 0x260)
  { f with header := { f.header with type := Elf.ET_DYN } }

/-- The candidate of that header. -/
theorem gcc_relro_range : ImageCheck.relroRanges gccFile = [(0x3000, 0x4000)] := by
  decide +kernel

/-- Our unit with the requests `ours`, and the environment's code, in
the PIE's text at `0x1000` and `0x1010`; `a.o`, with the file's
candidate range, and `b.o`, at their link-map addresses. -/
def gccPie (ours : List SymDef := [comm "a_p" 8 8, comm "b_p" 8 8]) : List Component :=
  [{ ourC ours [] with pieces := (ourC ours []).pieces.map ({ · with base := 0x1000 }) },
   { libc with pieces := libc.pieces.map ({ · with base := 0x1010 }) },
   fc [{ name := "a_p", func := false, size := 8 }] [opaquePiece .data 0x3db8 8 [("a_p", 0)]] (ImageCheck.relroRanges gccFile),
   fc [{ name := "b_p", func := false, size := 8 }] [opaquePiece .data 0x3dc0 8 [("b_p", 0)]]]

theorem gcc_relro_kept :
    errors (linkWith [] (gccPie) envRetL) = [] ∧
      resOf (linkWith [] (gccPie) envRetL) "a_p" = some (.regular ⟨2, "a_p", 0⟩) ∧
      resOf (linkWith [] (gccPie) envRetL) "b_p" = some (.regular ⟨3, "b_p", 0⟩) ∧
      relroOf (linkWith [] (gccPie) envRetL) = [(0x3000, 0x4000)] ∧
      relroOf (link (gccPie []) envRetL) = [] := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

end VerifiedCC.Target.PieCommonsTests
