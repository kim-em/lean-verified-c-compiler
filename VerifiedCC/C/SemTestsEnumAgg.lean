/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.C.SemTestsRevealShared

/-!
# A structure with an enumerated member: layout, padding and argument views (ENUMS.md E2a)

`struct e { enum E e; char c; }` (`SemTestsStructAbi.eComp`, entry 11
of `cs2`): `e` at bytes 0 to 3, `c` at byte 4, bytes 5 to 7 padding.
Each test pairs the complete entry `esE` (`enum E { A }`, compatible
with `unsigned int`, four bytes) with the incomplete one `esI` over the
one composite table, so that it fails if a site passes another table
(docs/design/ENUMS.md, section 10, the test depth deferred from the
train-5 port's review and from E1b's):

* layout and padding: `laidOut_e`, `pad_at_e`, `pad_store_e`,
  `pad_store_e_keeps`, `pad_store_e_incomplete_out`;
* an external call's argument view (`Mem.argViewAt`, `Mem.argViewsAt`):
  `argViews_e`;
* the completions' exposure (`argFragsAt`): `argFragsAt_e`;
* the completions' argument views (`Mem.argViewsFill`, which `ExtPreOK`
  and `ExtPreSome` quantify over): `argViewsFill_e`.
-/

namespace VerifiedCC.C.SemTestsEnumAgg

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.C
open VerifiedCC.C.SemTests (T)
open VerifiedCC.C.SemTestsStructAbi (cs2 eComp esE esI laidOut_flat pad_store_enum_incomplete_out)
open VerifiedCC.C.SemTestsLostFrag (bndDead)
open VerifiedCC.C.SemTestsRevealShared (bndDead_intByte0 bndDead_intByte1)

/-- `struct e`. -/
abbrev eT : CType := .composite 11

/-! ### Layout and padding -/

/-- **`struct e` is laid out with the complete entry** (`LaidOut`): its
enumerated member has its compatible type's size (`layoutSize`,
C17 6.7.2.2p4). -/
theorem laidOut_e : LaidOut T cs2 esE eT := laidOut_flat rfl (by decide)

/-- ... and not with the incomplete one, whose member has no size. -/
theorem not_laidOut_e_incomplete : ¬ LaidOut T cs2 esI eT := fun hl =>
  pad_store_enum_incomplete_out esI (.inr rfl) [] [] ⟨hl, rfl, fun _ _ _ h => by cases h⟩

theorem mem_eComp {mb : Member} (h : mb ∈ eComp.members) :
    mb = { name := some "e", type := .mk (.enum 0) {} none, offset := 0, align := 4 } ∨
      mb = { name := some "c", type := VerifiedCC.C.SemTestsStructs.charTy, offset := 4, align := 1 } := by
  simpa [eComp] using h

/-- **Byte 5 is padding, bytes 0 and 4 are not** (`PadAt`): byte 0 is of
the enumerated member's four, byte 4 is `c`'s. -/
theorem pad_at_e : PadAt T cs2 esE eT 5 ∧ ¬ PadAt T cs2 esE eT 0 ∧ ¬ PadAt T cs2 esE eT 4 := by
  refine ⟨.comp (d := eComp) rfl (by decide) (fun mb hmb hc => ?_) (fun mb hmb hc => ?_), fun h => ?_, fun h => ?_⟩
  · rcases mem_eComp hmb with rfl | rfl <;> simp [memberCovers] at hc <;> have := hc _ rfl <;>
      first | omega | exact absurd this (by decide)
  · rcases mem_eComp hmb with rfl | rfl <;> simp [memberCovers] at hc <;> have := hc _ rfl <;>
      first | omega | exact absurd this (by decide)
  · cases h with
    | comp hd _ _ hp =>
      rw [show cs2[11]? = some eComp from rfl] at hd; cases hd
      have := hp { name := some "e", type := .mk (.enum 0) {} none, offset := 0, align := 4 } (by simp [eComp])
        ⟨by decide, fun s hs => by cases hs; decide⟩
      cases this
  · cases h with
    | comp hd _ _ hp =>
      rw [show cs2[11]? = some eComp from rfl] at hd; cases hd
      have := hp { name := some "c", type := VerifiedCC.C.SemTestsStructs.charTy, offset := 4, align := 1 }
        (by simp [eComp]) ⟨by decide, fun s hs => by cases hs; decide⟩
      cases this

/-- A `struct e` holding `0x04030201` in `e`, 7 in `c`, and in its
padding 5, an indeterminate byte and 9. -/
def eBs : List AByte := [.int 1, .int 2, .int 3, .int 4, .int 7, .int 5, .undef, .int 9]

/-- The same with its padding stored as 0. -/
def eWs : List AByte := [.int 1, .int 2, .int 3, .int 4, .int 7, .int 0, .int 0, .int 0]

theorem pad_at_e_ge5 {i : Nat} (h5 : 5 ≤ i) (h8 : i < 8) : PadAt T cs2 esE eT i := by
  refine .comp (d := eComp) rfl (by show i < 8; exact h8) (fun mb hmb hc => ?_) (fun mb hmb hc => ?_)
  all_goals
    rcases mem_eComp hmb with rfl | rfl <;> simp [memberCovers] at hc <;>
      first
      | (have : i < 4 := hc 4 (by decide); omega)
      | (have : i < 4 + 1 := hc.2 1 (by decide); omega)

/-- **A store of `struct e` may replace its padding** (`PadStore`, C17
6.2.6.1p6): `eBs` stored as `eWs`, its enumerated member's and `c`'s
bytes kept, its padding (including the indeterminate byte) 0. -/
theorem pad_store_e : PadStore T cs2 esE eT eBs eWs := by
  refine ⟨laidOut_e, rfl, fun i b b' h1 h2 => ?_⟩
  match i, h1, h2 with
  | 0, h1, h2 | 1, h1, h2 | 2, h1, h2 | 3, h1, h2 | 4, h1, h2 =>
    simp [eBs, eWs] at h1 h2; subst h1 h2; exact .inl ⟨rfl, fun _ => ⟨_, rfl⟩⟩
  | 5, _, h2 => simp [eWs] at h2; subst h2; exact .inr ⟨pad_at_e_ge5 (by decide) (by decide), _, rfl⟩
  | 6, _, h2 => simp [eWs] at h2; subst h2; exact .inr ⟨pad_at_e_ge5 (by decide) (by decide), _, rfl⟩
  | 7, _, h2 => simp [eWs] at h2; subst h2; exact .inr ⟨pad_at_e_ge5 (by decide) (by decide), _, rfl⟩
  | _ + 8, h1, _ => simp [eBs] at h1

/-- **... but keeps the enumerated member's bytes and `c`'s**: every
store of `eBs` keeps byte 0 (of `e`) and byte 4 (of `c`). -/
theorem pad_store_e_keeps {ws : List AByte} (h : PadStore T cs2 esE eT eBs ws) :
    ws[0]? = some (.int 1) ∧ ws[4]? = some (.int 7) := by
  obtain ⟨_, hlen, h⟩ := h
  have hlen' : ws.length = 8 := hlen
  have key : ∀ i b, ¬ PadAt T cs2 esE eT i → eBs[i]? = some b → ws[i]? = some b := by
    intro i b hn hb
    obtain ⟨b', hb'⟩ : ∃ b', ws[i]? = some b' := by
      have : i < 8 := by have := (List.getElem?_eq_some_iff.mp hb).1; simpa [eBs] using this
      exact ⟨ws[i], List.getElem?_eq_getElem (by omega)⟩
    rcases h i b b' hb hb' with ⟨rfl, -⟩ | ⟨hp, -⟩
    · exact hb'
    · exact absurd hp hn
  exact ⟨key 0 _ pad_at_e.2.1 rfl, key 4 _ pad_at_e.2.2 rfl⟩

/-- With the incomplete entry no store of `struct e` is admitted:
`LaidOut` fails, so its padding is not known. -/
theorem pad_store_e_incomplete_out (ws : List AByte) : ¬ PadStore T cs2 esI eT eBs ws :=
  pad_store_enum_incomplete_out esI (.inr rfl) eBs ws

/-! ### The argument views

`bndDead` (`SemTestsLostFrag`) has `local`, block 2, dead at `0x1234`.
`eFr` holds fragment 0 of `&local` in `c`'s byte 4 and fragment 1 in
padding byte 5. -/

def eFr : List AByte :=
  [.int 1, .int 2, .int 3, .int 4, .frag (.blk 2 0 .whole) 0, .frag (.blk 2 0 .whole) 1, .int 0, .int 0]

theorem byteViewRes_frag (i : Nat) : bndDead.byteViewRes (.frag (.blk 2 0 .whole) i) =
    match bndDead.intByte (.frag (.blk 2 0 .whole) i) with
    | some v => .int v
    | none => .frag (bndDead.ptrView (.blk 2 0 .whole)) i := by
  simp only [Mem.byteViewRes, Mem.norm]
  cases bndDead.intByte (.frag (.blk 2 0 .whole) i) <;> rfl

/-- **An external call sees the resolvable dead-pointer fragment in
`c` as its integer byte with the complete entry, and as the fragment
with the incomplete one** (`Mem.argViewsAt`, `c17-143`; C17 6.2.6.1p6):
with `enum E` complete `struct e` is laid out and byte 4 is no padding,
so it is `Mem.byteViewRes`'s `0x34`; with `enum E` incomplete it has no
layout, so it is `Mem.byteView`'s fragment. -/
theorem argViews_e :
    (∃ vs, bndDead.argViewsAt T cs2 esE [eT] [.agg eFr] = [.agg vs] ∧ vs[4]? = some (.int 0x34)) ∧
      ∃ vs, bndDead.argViewsAt T cs2 esI [eT] [.agg eFr] = [.agg vs] ∧
        vs[4]? = some (.frag (bndDead.ptrView (.blk 2 0 .whole)) 0) := by
  refine ⟨⟨_, rfl, ?_⟩, ⟨_, rfl, ?_⟩⟩
  · simp [eFr, laidOut_e, pad_at_e.2.2]
    rw [byteViewRes_frag, bndDead_intByte0]
    rfl
  · simp [eFr, not_laidOut_e_incomplete]
    rfl

/-- **The completions' exposure drops a fragment in padding only with
the complete entry** (`argFragsAt`, C17 6.2.6.1p6): with `enum E`
complete it keeps fragment 0, in `c`'s byte 4, and drops fragment 1, in
padding byte 5; with `enum E` incomplete, the padding unknown, it keeps
both. -/
theorem argFragsAt_e :
    (.frag (.blk 2 0 .whole) 0 ∈ argFragsAt T cs2 esE [eT] [.agg eFr] ∧
      .frag (.blk 2 0 .whole) 1 ∉ argFragsAt T cs2 esE [eT] [.agg eFr]) ∧
    .frag (.blk 2 0 .whole) 0 ∈ argFragsAt T cs2 esI [eT] [.agg eFr] ∧
      .frag (.blk 2 0 .whole) 1 ∈ argFragsAt T cs2 esI [eT] [.agg eFr] := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · simp only [argFragsAt, List.append_nil, List.mem_filterMap]
    exact ⟨(.frag (.blk 2 0 .whole) 0, 4), List.mem_zipIdx_iff_getElem?.mpr (by simp [eFr]),
      by simp [laidOut_e, pad_at_e.2.2]⟩
  · simp only [argFragsAt, List.append_nil, List.mem_filterMap, not_exists, not_and]
    intro xi hxi hsome
    obtain ⟨x, i⟩ := xi
    split at hsome
    · cases hsome
    · rename_i hk
      cases hsome
      have hj := List.mem_zipIdx_iff_getElem?.mp hxi
      rcases i with _ | _ | _ | _ | _ | _ | i
      · simp [eFr] at hj
      · simp [eFr] at hj
      · simp [eFr] at hj
      · simp [eFr] at hj
      · simp [eFr] at hj
      · exact hk ⟨laidOut_e, pad_at_e.1⟩
      · simp [eFr] at hj
        have := List.mem_of_getElem? hj
        simp at this
  · simp only [argFragsAt, List.append_nil, List.mem_filterMap]
    exact ⟨(.frag (.blk 2 0 .whole) 0, 4), List.mem_zipIdx_iff_getElem?.mpr (by simp [eFr]),
      by simp [not_laidOut_e_incomplete]⟩
  · simp only [argFragsAt, List.append_nil, List.mem_filterMap]
    exact ⟨(.frag (.blk 2 0 .whole) 1, 5), List.mem_zipIdx_iff_getElem?.mpr (by simp [eFr]),
      by simp [not_laidOut_e_incomplete]⟩

/-- A completion asking 0 at byte 4 of the first argument. -/
def d4 : Nat → Nat → Option (BitVec 8) := fun _ i => if i = 4 then some 0 else none

/-- **A completion may not replace `c` with the complete entry, and may
with the incomplete one** (`Mem.argViewsFill`, the views `ExtPreOK`'s
and `ExtPreSome`'s completions present; C17 6.2.6.1p6): `eBs` holds 7
in `c`; with `enum E` complete byte 4 is a byte the conversion keeps,
so the completion asking 0 there still sees 7; with `enum E` incomplete
the padding is not known, so every byte may take the completion's
value, and it sees 0. -/
theorem argViewsFill_e :
    (∃ vs, bndDead.argViewsFill T cs2 esE d4 [eT] [.agg eBs] = [.agg vs] ∧ vs[4]? = some (.int 7)) ∧
      ∃ vs, bndDead.argViewsFill T cs2 esI d4 [eT] [.agg eBs] = [.agg vs] ∧ vs[4]? = some (.int 0) := by
  refine ⟨⟨_, rfl, ?_⟩, ⟨_, rfl, ?_⟩⟩
  · simp [eBs, laidOut_e, pad_at_e.2.2, d4, Mem.byteViewRes, Mem.byteView]
  · simp [eBs, not_laidOut_e_incomplete, d4]

end VerifiedCC.C.SemTestsEnumAgg
