/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Emit.SymPlace

/-!
# The linker's storage for our commons (issue #1077)

In a successful `Link.linkWith`, a common of our units (`.comm`,
`X64.isComm`) that no strong definition preempts resolves to common
storage: the link allocates it at its
base in `commons` (`Link.commonAllocs`) as the pieces `commonPiecesFor`
(docs/design/COMMONS.md, section 4). Our units' extent of it
(`Link.ourCommonSize`, the largest size our commons request) is a
nonforeign `.bss` piece labelled with the name at the base. When a
foreign common requests more, the rest is a foreign tail piece, split
off and unlabelled.

`ourCommon_piece` (in LinkOut.lean; `linkOut_of_linkWith` reads it to
establish `LinkOut.common`) gives such a piece's shape, from a nonforeign
piece of `Linked.commonPieces`, which `LinkOut.only` admits beside our
components' pieces:
* its name resolves to common storage of size `s` and alignment `a`;
* it has the one base `b` in `commons`, a multiple of `a`;
* it is the `.bss` piece `[b, b + o)`, labelled with the name at `b`,
  for our extent `o`, `0 < o ≤ s` (`ourCommonSize_le`);
* when `o < s`, the foreign tail `[b + o, b + s)` is a common piece too.

In LinkOut.lean:
* `ourCommon_resolves`: a common request of ours is preempted by a
  strong regular definition of the name (ours or foreign), the link's
  resolution and provider (`LinkWithOut.strong_resolution`), or the name
  resolves to common storage (the link's resolution) whose piece of our extent, at least the
  request's size (`le_ourCommonSize`), is a common piece at its aligned
  base;
* `commonPiece_mem` places a common piece among the link's pieces.

Here:
* `ourCommon_run` makes its label start a run of `o` bytes in it
  (`LabelRunIn`), so the emission proofs' run lemmas (`labelRun_addr`)
  give its address, `b`.

Its bytes are blank (`.bss`). The objects our units may modify stay
writable through `LinkOut.writable`: an emitted unit lists each of its
globals that is not read-only, commons included, among its component's
`writable` objects.
-/

namespace VerifiedCC.Proof.Emit

open VerifiedCC.Target

variable {prof : Link.Profile}

/-- **The label of our commons' storage starts a run of our extent**
(`LabelRunIn`) in its piece. -/
theorem ourCommon_run {commons : List (Kraken.Label × Nat)} {cs : List Link.Component}
    {envRet : Kraken.Label} {L : Link.Linked} (h : Link.linkWith commons cs envRet prof = .ok L)
    {n : Kraken.Label} {o b : Nat}
    (hq : ({ foreign := false, kind := .bss, base := b, dirs := [⟨.label n, 0⟩, Link.blank o] } : Link.Piece) ∈
      L.commonPieces) :
    LabelRunIn L n o { foreign := false, kind := .bss, base := b, dirs := [⟨.label n, 0⟩, Link.blank o] } := by
  refine ⟨commonPiece_mem h hq, [], [Link.blank o], [], rfl, ?_, ?_⟩
  · intro d hd l he
    rw [List.mem_singleton] at hd
    subst hd
    cases he
  · show o ≤ sizeOf [Link.blank o]
    simp [Emit.sizeOf, Link.blank]

end VerifiedCC.Proof.Emit
