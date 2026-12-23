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

A strong foreign `x` preempts our common instead (`preempted`): the
link resolves `x` to the foreign row, and our unit's `writable` entry
of `x` keeps the foreign definition's bytes out of the read-only ranges
(`preempted_writable`). Another unit of ours that defines `x` preempts
it too (`preemptedOurs`), its piece kept. A foreign weak regular `x`
does not: our common keeps its storage (`weak_commonRes`).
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

/-- **Our common `x` resolves to common storage** of 16 bytes aligned
to 16, its 4 bytes a nonforeign common piece at the base, which the
alignment divides, labelled `x`, with the foreign tail of the 16-byte
allocation beside it. -/
theorem storage {L : Linked} (h : linkWith [("x", 0x405000)] cs envRetL = .ok L) :
    L.resolution "x" = some (.commonStorage 16 16) ∧
    ourCommonSize cs "x" = 4 ∧
    ({ foreign := false, kind := .bss, base := 0x405000, dirs := [⟨.label "x", 0⟩, blank 4] } : Piece) ∈
      L.commonPieces ∧
    ({ foreign := true, kind := .bss, base := 0x405004, dirs := [blank 12] } : Piece) ∈ L.commonPieces ∧
    LabelRunIn L "x" 4 { foreign := false, kind := .bss, base := 0x405000, dirs := [⟨.label "x", 0⟩, blank 4] } := by
  have ho : ourCommonSize cs "x" = 4 := by decide +kernel
  have hcr : commonResolved cs = [("x", 16, 16)] := by decide +kernel
  rcases ourCommon_resolves h (i := 0) rfl rfl (d := comm "x" 4 4) (by simp [ourC]) rfl with
    ⟨j, c', d', x, hc', hd', hn, hr, hw, -⟩ | ⟨s, a, b, hmem, hres, hfl, hmod, -, hge, hle0, hq⟩
  · exact (no_strong_x hc' hd' hn hr hw).elim
  -- the extent's bounds, while `s` is the lemma's
  have hext : 4 ≤ ourCommonSize cs "x" ∧ ourCommonSize cs "x" ≤ s := ⟨hge, hle0⟩
  -- the resolution and its alignment, `16`, from the lemma
  have hsa : s = 16 ∧ a = 16 := by
    have : ((comm "x" 4 4).name, s, a) ∈ commonResolved cs := hmem
    rw [hcr, List.mem_singleton] at this
    simp only [Prod.mk.injEq] at this
    exact ⟨this.2.1, this.2.2⟩
  obtain ⟨rfl, rfl⟩ := hsa
  -- the base's alignment, while `b` is the lemma's
  have halign : b % 16 = 0 := hmod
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
  obtain ⟨n, s', a', b', hres', hfl', hmod', hpos, hle, heq, htail⟩ := ourCommon_piece h hq rfl
  rw [hcr, List.mem_singleton] at hres'
  simp only [Prod.mk.injEq] at hres'
  obtain ⟨rfl, rfl, rfl⟩ := hres'
  -- the base's alignment, the one base and the extent's bounds, while `b'` is the lemma's
  have halign' : b' % 16 = 0 := hmod'
  have hone : List.filter (fun x : Label × Nat => x.fst == "x") [("x", 0x405000)] = [("x", b')] := hfl'
  have hext' : 0 < ourCommonSize cs "x" ∧ ourCommonSize cs "x" ≤ 16 := ⟨hpos, hle⟩
  have hb' : b' = 0x405000 := by simp at heq; omega
  subst hb'
  rw [ho] at htail
  exact ⟨hres, ho, hq, htail (by decide), ourCommon_run h hq⟩

/-- **`LinkOut` admits the placed piece of `x`, of its shape**: the
nonforeign piece `[0x405000, 0x405004)` is placed, `LinkOut.only` puts
it among the common pieces (it is none of our component's), and
`LinkOut.common` gives its shape, a label and 4 blank bytes. -/
theorem out_piece {L : Linked} (h : linkWith [("x", 0x405000)] cs envRetL = .ok L) :
    ({ foreign := false, kind := .bss, base := 0x405000, dirs := [⟨.label "x", 0⟩, blank 4] } : Piece) ∈
      L.commonPieces ∧
    ∃ n o b, 0 < o ∧ ({ foreign := false, kind := .bss, base := 0x405000, dirs := [⟨.label "x", 0⟩, blank 4] } : Piece) =
      { foreign := false, kind := .bss, base := b, dirs := [⟨.label n, 0⟩, blank o] } := by
  have hq := (storage h).2.2.1
  have hp := commonPiece_mem h hq
  have hc : ({ foreign := false, kind := .bss, base := 0x405000, dirs := [⟨.label "x", 0⟩, blank 4] } : Piece) ∈
      L.commonPieces := by
    rcases (out h).only _ hp rfl with ho | hc
    · exfalso
      rw [mem_ourPieces_iff] at ho
      obtain ⟨i, c, p, hci, -, hpc, he⟩ := ho
      have hpk := congrArg Piece.kind he
      simp only at hpk
      rcases i with _ | _ | _ | i <;> simp [cs, ourC, libc, fc] at hci <;> subst hci <;>
        simp at hpc <;> subst hpc <;> simp [opaquePiece] at hpk
    · exact hc
  exact ⟨hc, (out h).common _ hc rfl⟩

/-- **`LinkOut.commonRes` of our common `x`**: not preempted, so its
storage is a placed nonforeign blank `.bss` piece labelled `x` of at
least 4 bytes, at a base the request's alignment, 4, divides. -/
theorem out_commonRes {L : Linked} (h : linkWith [("x", 0x405000)] cs envRetL = .ok L) :
    ∃ b o, b % 4 = 0 ∧ 4 ≤ o ∧
      ({ foreign := false, kind := .bss, base := b, dirs := [⟨.label "x", 0⟩, blank o] } : Piece) ∈ L.pieces := by
  rcases (out h).commonRes 0 _ rfl rfl (comm "x" 4 4) (by simp [ourC]) 4 rfl with
    ⟨j, c', d', hc', hd', hn, hr, hw⟩ | ⟨-, b, o, hb, ho, hp⟩
  · exact (no_strong_x hc' hd' hn hr hw).elim
  · exact ⟨b, o, hb, ho, hp⟩

/-- Our common `x` and a foreign weak regular `x`, which loses to the
common (`LinkTests.res_weak_loses_to_common`). -/
def csWeak : List Component :=
  [ourC [comm "x" 4 4] ["x"], libc,
    fc [{ name := "x", weak := true, func := false, size := 8 }] [opaquePiece .data 0x403000 8 [("x", 0)]]]

theorem strongWeak : OursStrong csWeak := by
  intro c hc hf d hd
  simp only [csWeak, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl
  · simp only [ourC, comm, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl <;> rfl
  · cases hf
  · cases hf

theorem weak_ok : ∃ L, linkWith [("x", 0x405000)] csWeak envRetL = .ok L := by
  cases h : linkWith [("x", 0x405000)] csWeak envRetL with
  | ok L => exact ⟨L, rfl⟩
  | error e =>
    have : resOf (linkWith [("x", 0x405000)] csWeak envRetL) "x" = some (.commonStorage 4 4) :=
      res_weak_loses_to_common.2.1
    rw [h] at this
    cases this

/-- **`LinkOut.commonRes` of our common `x` beside a foreign weak regular
`x`**: a regular row of `x` exists but no strong one, so the field
takes its storage branch, a placed nonforeign blank `.bss` piece
labelled `x` of at least 4 bytes at a 4-aligned base; the preemption
branch is impossible. -/
theorem weak_commonRes {L : Linked} (h : linkWith [("x", 0x405000)] csWeak envRetL = .ok L) :
    ∃ b o, b % 4 = 0 ∧ 4 ≤ o ∧
      ({ foreign := false, kind := .bss, base := b, dirs := [⟨.label "x", 0⟩, blank o] } : Piece) ∈ L.pieces := by
  rcases (linkOut_of_linkWith h strongWeak).commonRes 0 _ rfl rfl (comm "x" 4 4) (by simp [ourC]) 4 rfl with
    ⟨j, c', d', hc', hd', hn, hr, hw⟩ | ⟨-, b, o, hb, ho, hp⟩
  · exfalso
    rcases j with _ | _ | _ | j
    · simp only [csWeak, List.getElem?_cons_zero, Option.some.injEq] at hc'
      subst hc'
      simp only [ourC, comm, List.mem_cons, List.not_mem_nil, or_false] at hd'
      rcases hd' with rfl | rfl <;> revert hn hr <;> decide
    · simp only [csWeak, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hc'
      subst hc'
      simp only [libc, List.mem_cons, List.not_mem_nil, or_false] at hd'
      rcases hd' with rfl | rfl <;> revert hn <;> decide
    · simp only [csWeak, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hc'
      subst hc'
      simp only [fc, List.mem_singleton] at hd'
      subst hd'
      cases hw
    · simp [csWeak] at hc'
  · exact ⟨b, o, hb, ho, hp⟩

/-- Our unit with the common `x`, which it may modify (`writable`). -/
def ourW : Component := { ourC [comm "x" 4 4] ["x"] with writable := [("x", 4)] }

/-- A strong foreign `x` of 4 bytes at `0x403000`, in a range the
foreign component asks to make read-only after relocation (`relro`). -/
def csStrong : List Component :=
  [ourW, libc, { strongObj "x" 0x403000 4 with relro := [(0x403000, 0x403004)] }]

theorem strong' : OursStrong csStrong := by
  intro c hc hf d hd
  simp only [csStrong, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl
  · simp only [ourW, ourC, comm, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl <;> rfl
  · cases hf
  · cases hf

/-- The preemption link succeeds, `x` resolves to the foreign row at
`0x403000`, no name has common storage, the link has no common piece,
and the read-only range over `x` is dropped. -/
theorem preempted_link :
    errors (linkWith [] csStrong envRetL) = [] ∧ resOf (linkWith [] csStrong envRetL) "x" = some (.regular ⟨2, "x", 0⟩) ∧
      addrOf (linkWith [] csStrong envRetL) "x" = some 0x403000 ∧ commonResolved csStrong = [] ∧
      relroOf (linkWith [] csStrong envRetL) = [] ∧ commonsOf (linkWith [] csStrong envRetL) = [] := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

theorem strong_ok : ∃ L, linkWith [] csStrong envRetL = .ok L := by
  cases h : linkWith [] csStrong envRetL with
  | ok L => exact ⟨L, rfl⟩
  | error e =>
    have := preempted_link.1
    rw [h] at this
    simp [errors] at this
    have := preempted_link.2.1
    rw [h] at this
    cases this

/-- **A strong definition preempts our common**: `ourCommon_resolves`
on the successful link finds the foreign row (component `2`) as the
resolution, and the provider is its definition; the storage branch is
impossible, no name having common storage. -/
theorem preempted {L : Linked} (h : linkWith [] csStrong envRetL = .ok L) :
    L.resolution "x" = some (.regular ⟨2, "x", 0⟩) ∧
      L.providerDef "x" = some { name := "x", func := false, size := 4 } := by
  rcases ourCommon_resolves h (i := 0) rfl rfl (d := comm "x" 4 4) (by simp [ourW, ourC]) rfl with
    ⟨j, c', d', x, hc', hd', hn, -, -, hx, hres, hprov⟩ | ⟨s, a, b, hmem, -⟩
  · have hr2 : L.resolution "x" = some (.regular ⟨2, "x", 0⟩) := by
      have := preempted_link.2.1
      rw [h] at this
      exact this
    have hxe : x = ⟨2, "x", 0⟩ := by
      have : L.resolution "x" = some (.regular x) := hres
      rw [hr2] at this
      simp only [Option.some.injEq, Resolution.regular.injEq] at this
      exact this.symm
    subst hxe
    have hj : j = 2 := hx.symm
    subst hj
    simp only [csStrong, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hc'
    subst hc'
    simp only [strongObj, fc, List.mem_singleton] at hd'
    subst hd'
    exact ⟨hr2, hprov⟩
  · rw [preempted_link.2.2.2.1] at hmem
    cases hmem

/-- **`LinkOut.commonRes` of our preempted common `x`**: the preempting
row it finds is the foreign definition (component `2`), and the storage
branch is impossible, a strong regular row of `x` existing. -/
theorem preempted_commonRes {L : Linked} (h : linkWith [] csStrong envRetL = .ok L) :
    ∃ (j : Nat) (c' : Component) (d' : SymDef), csStrong[j]? = some c' ∧ d' ∈ c'.defs ∧ d'.name = "x" ∧
      d'.form = .regular ∧ d'.weak = false ∧ j = 2 ∧ d' = { name := "x", func := false, size := 4 } := by
  rcases (linkOut_of_linkWith h strong').commonRes 0 _ rfl rfl (comm "x" 4 4) (by simp [ourW, ourC]) 4 rfl with
    ⟨j, c', d', hc', hd', hn, hr, hw⟩ | ⟨hns, -⟩
  · refine ⟨j, c', d', hc', hd', hn, hr, hw, ?_⟩
    rcases j with _ | _ | _ | j
    · simp only [csStrong, List.getElem?_cons_zero, Option.some.injEq] at hc'
      subst hc'
      simp only [ourW, ourC, comm, List.mem_cons, List.not_mem_nil, or_false] at hd'
      rcases hd' with rfl | rfl <;> revert hn hr <;> decide
    · simp only [csStrong, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hc'
      subst hc'
      simp only [libc, List.mem_cons, List.not_mem_nil, or_false] at hd'
      rcases hd' with rfl | rfl <;> revert hn <;> decide
    · simp only [csStrong, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hc'
      subst hc'
      simp only [strongObj, fc, List.mem_singleton] at hd'
      exact ⟨rfl, hd'⟩
    · simp [csStrong] at hc'
  · exact (hns ⟨2, _, _, rfl, List.mem_singleton_self _, rfl, rfl, rfl⟩).elim

/-- **Our common stays writable when preempted**: our unit lists `x` as
writable (`LinkOut.writable`), so none of the foreign definition's 4
bytes at `0x403000` is read-only in the image. -/
theorem preempted_writable {L : Linked} (h : linkWith [] csStrong envRetL = .ok L) (st : Linked.Stack) {y : Nat}
    (h1 : 0x403000 ≤ y) (h2 : y < 0x403004) : ¬ (L.toImage st).ReadOnlyAt y := by
  have ha : L.addr "x" = some 0x403000 := by
    have := preempted_link.2.2.1
    rw [h] at this
    exact this
  exact (linkOut_of_linkWith h strong').writable ourW (List.mem_cons_self ..) rfl (List.mem_singleton_self _) ha st
    (by simpa using h1) (by simpa using h2)

/-- A unit of ours defining `x` strongly: 4 bytes at `0x402000` in
`.data`. -/
def ourX : Component where
  relro := []
  foreign := false
  pieces := [{ foreign := false, kind := .data, base := 0x402000, dirs := [⟨.label "x", 0⟩, blank 4] }]
  defs := [{ name := "x", func := false, size := 4 }]

/-- Our common `x` and another unit of ours that defines `x`. -/
def csOurs : List Component := [ourC [comm "x" 4 4] ["x"], ourX, libc]

theorem strongOurs : OursStrong csOurs := by
  intro c hc hf d hd
  simp only [csOurs, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl
  · simp only [ourC, comm, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl <;> rfl
  · simp only [ourX, List.mem_singleton] at hd; subst hd; rfl
  · cases hf

/-- The link succeeds, `x` resolves to our other unit's row (component
`1`) at `0x402000`, and no name has common storage or a common piece. -/
theorem preemptedOurs_link :
    errors (linkWith [] csOurs envRetL) = [] ∧ resOf (linkWith [] csOurs envRetL) "x" = some (.regular ⟨1, "x", 0⟩) ∧
      addrOf (linkWith [] csOurs envRetL) "x" = some 0x402000 ∧ commonResolved csOurs = [] ∧
      commonsOf (linkWith [] csOurs envRetL) = [] := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- **`LinkOut.commonRes` of our common `x` preempted by our own
definition**: the row it finds is our other unit's (component `1`), and
the storage branch is impossible. -/
theorem preemptedOurs_commonRes {L : Linked} (h : linkWith [] csOurs envRetL = .ok L) :
    ∃ (j : Nat) (c' : Component) (d' : SymDef), csOurs[j]? = some c' ∧ d' ∈ c'.defs ∧ d'.name = "x" ∧
      d'.form = .regular ∧ d'.weak = false ∧ j = 1 ∧ d' = { name := "x", func := false, size := 4 } := by
  rcases (linkOut_of_linkWith h strongOurs).commonRes 0 _ rfl rfl (comm "x" 4 4) (by simp [ourC]) 4 rfl with
    ⟨j, c', d', hc', hd', hn, hr, hw⟩ | ⟨hns, -⟩
  · refine ⟨j, c', d', hc', hd', hn, hr, hw, ?_⟩
    rcases j with _ | _ | _ | j
    · simp only [csOurs, List.getElem?_cons_zero, Option.some.injEq] at hc'
      subst hc'
      simp only [ourC, comm, List.mem_cons, List.not_mem_nil, or_false] at hd'
      rcases hd' with rfl | rfl <;> revert hn hr <;> decide
    · simp only [csOurs, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hc'
      subst hc'
      simp only [ourX, List.mem_singleton] at hd'
      exact ⟨rfl, hd'⟩
    · simp only [csOurs, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hc'
      subst hc'
      simp only [libc, List.mem_cons, List.not_mem_nil, or_false] at hd'
      rcases hd' with rfl | rfl <;> revert hn <;> decide
    · simp [csOurs] at hc'
  · exact (hns ⟨1, _, _, rfl, List.mem_singleton_self _, rfl, rfl, rfl⟩).elim

/-- **Our own strong definition preempts our common**: `ourCommon_resolves`
on the successful link finds our other unit's row (component `1`) as the
resolution, and its definition as the provider, and that unit's piece
holding `x` is in the link unerased (`LinkOut.mem`). -/
theorem preemptedOurs {L : Linked} (h : linkWith [] csOurs envRetL = .ok L) :
    L.resolution "x" = some (.regular ⟨1, "x", 0⟩) ∧
      L.providerDef "x" = some { name := "x", func := false, size := 4 } ∧
      ({ foreign := false, kind := .data, base := 0x402000, dirs := [⟨.label "x", 0⟩, blank 4] } : Piece) ∈ L.pieces := by
  have hmem : ({ foreign := false, kind := .data, base := 0x402000, dirs := [⟨.label "x", 0⟩, blank 4] } : Piece) ∈
      L.pieces :=
    (linkOut_of_linkWith h strongOurs).mem (i := 1) (c := ourX) rfl rfl (List.mem_singleton_self _)
  rcases ourCommon_resolves h (i := 0) rfl rfl (d := comm "x" 4 4) (by simp [ourC]) rfl with
    ⟨j, c', d', x, hc', hd', hn, -, -, hx, hres, hprov⟩ | ⟨s, a, b, hm, -⟩
  · have hr1 : L.resolution "x" = some (.regular ⟨1, "x", 0⟩) := by
      have := preemptedOurs_link.2.1
      rw [h] at this
      exact this
    have hxe : x = ⟨1, "x", 0⟩ := by
      have : L.resolution "x" = some (.regular x) := hres
      rw [hr1] at this
      simp only [Option.some.injEq, Resolution.regular.injEq] at this
      exact this.symm
    subst hxe
    have hj : j = 1 := hx.symm
    subst hj
    simp only [csOurs, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hc'
    subst hc'
    simp only [ourX, List.mem_singleton] at hd'
    subst hd'
    exact ⟨hr1, hprov, hmem⟩
  · rw [preemptedOurs_link.2.2.2.1] at hm
    cases hm

end VerifiedCC.Proof.Emit.LinkCommonsTests
