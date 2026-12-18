/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.C.SemTestsMemcpy

/-!
# Regression tests of the C semantics: a copied pointer byte whose pointee dies

Definitions-only tests that pin a case less defined than C17
(docs/C-SEMANTICS.md, *Pointers through bytes*, `c17-140`; issue #514).
`__builtin_memcpy` copies abstract bytes (`Red.memcpy`), so one byte of a
live pointer copied into an `unsigned char` is that pointer's fragment,
not an integer byte. Its value is the pointee's address byte only while
the pointee lives (`Mem.intByte`): once the pointee's lifetime ends, a
character read of the copy is indeterminate, and a comparison with an
earlier read of the same byte has no step. In C17 the copied character
keeps its value (6.2.6.1p4, 7.24.1p3, 7.24.2.1p2), so the comparison is
defined and true.

The program, with `local` placed at `0x1234`:
`int local; int *p = &local; unsigned char before = ((unsigned char *)&p)[0];
__builtin_memcpy(&saved, &p, 1);` then, after `local`'s lifetime ends,
`saved == before`. Block 0 holds `p` (its eight fragments, from
`SemTestsMemcpy.srcBytes`), block 1 is `saved`, block 2 is `local`.

* `lost_frag_copy`: the copy puts `p`'s fragment 0 in `saved`;
* `lost_frag_live`: while `local` lives, reading `saved` as `unsigned
  char` gives `0x34`, the low byte of `local`'s address;
* `lost_frag_dead`: once `local` is freed, the same read gives `undef`,
  and only `undef`;
* `lost_frag_use_no_step`: `saved == before` is then undefined: neither
  the promotion of that `undef` nor a comparison of it with `before`'s
  `0x34` has a step;
* `lost_frag_use_control`: on the value C17 gives `saved`, `0x34`, both
  steps exist and the comparison gives 1, so the two refusals above are
  not vacuous.

These pin today's behaviour. The fix (the per-bit PR 4 of
docs/design/C17-PROFILE.md, section 9) makes the copied byte keep its
value, and `lost_frag_dead` and `lost_frag_use_no_step` then fail and are
replaced by tests of the defined comparison.
-/

namespace VerifiedCC.C.SemTestsLostFrag

open LeanCFrontend LeanCFrontend.Ast
open VerifiedCC.C.SemTests VerifiedCC.C.SemTestsR1 VerifiedCC.C.SemTestsMemcpy

/-- `local`: a live, exposed `int`-sized object placed at `0x1234`. -/
def localBlk : Block := { obj16 (fun _ => .int 0) with addr := some 0x1234, exposed := true }

/-- `SemTestsMemcpy.mcMem` with block 2 (`local`) placed and exposed. -/
def lfMem : Mem := { mcMem with blocks := fun b => if b = 2 then some localBlk else mcMem.blocks b }

/-- The memory after `__builtin_memcpy(&saved, &p, 1)`. -/
def lfCopied : Mem := copied lfMem 0 0 1

/-- The memory after `local`'s lifetime ends. -/
def lfDead : Mem := lfCopied.free 2 localBlk

/-- An `unsigned char` read. -/
def ucChunk : Chunk := .int 1 false

/-- **The copy**: one byte of `p` copied into `saved` is `p`'s fragment 0
(an abstract byte, not an integer). -/
theorem lost_frag_copy :
    Red ctxA (mcR (.blk 1 0) (.blk 0 0) 1) lfMem (.val (.ptr (.blk 1 0)) []) lfCopied ∧
      (lfCopied.blocks 1).map (·.contents 0) = some (.frag (.blk 2 0) 0) := by
  refine ⟨?_, ?_⟩
  · exact .memcpy noConflict_nil3 (by decide) (.blk rfl rfl rfl (by decide) (aligned_one _ _))
      (.blk rfl rfl rfl (by decide) (aligned_one _ _)) rfl rfl rfl (.inl (by decide))
  · simp [lfCopied, copied, lfMem, mcMem, Mem.update, Mem.setBytes, Mem.getBytes, obj16, srcBytes]

/-- **While `local` lives**, `saved` read as `unsigned char` is `0x34`,
the low byte of `local`'s address (the read exposes `local`, as any
integer read of a fragment does). -/
theorem lost_frag_live :
    ∃ m', Mem.Load lfCopied ucChunk 1 (.blk 1 0) 1 0 m' (.int 0x34) := by
  have hl : Mem.LivePtr lfCopied (lfCopied.norm (.blk 2 0)) := ⟨localBlk, rfl, rfl⟩
  have hp : Mem.PtrToInt lfCopied (lfCopied.norm (.blk 2 0))
      (lfCopied.update 2 { localBlk with exposed := true }) (BitVec.ofNat 64 (0x1234 + 0)) :=
    .blk (blk := localBlk) rfl (by decide) (.mk (.known rfl rfl rfl) rfl)
  have hd : Mem.Decode lfCopied ucChunk [.frag (.blk 2 0) 0]
      (lfCopied.update 2 { localBlk with exposed := true }) (.int 0x34) :=
    have h := Mem.Decode.int (n := 1) (s := false) (ints := [0x34]) (.fragLive (i := 0) hl hp .nil)
      (by decide +kernel)
    by simpa [ucChunk, intOfBytes, natOfBytes] using h
  exact ⟨_, .mk (.blk rfl rfl rfl (by decide) (aligned_one _ _)) rfl hd⟩

/-- **Once `local` is dead**, the same read of `saved` gives `undef`, and
nothing else: the fragment of a pointer to a dead object has no integer
value (`Mem.intByte`), although C17 gives the copied character the
value it had (6.2.6.1p4, 7.24.1p3). -/
theorem lost_frag_dead :
    Mem.Load lfDead ucChunk 1 (.blk 1 0) 1 0 lfDead .undef ∧
      ∀ b off m' v, Mem.Load lfDead ucChunk 1 (.blk 1 0) b off m' v → v = .undef := by
  have hnl : ¬ Mem.LivePtr lfDead (lfDead.norm (.blk 2 0)) := by
    rintro ⟨blk, hb, ha⟩
    simp [lfDead, Mem.free, Mem.update] at hb
    subst hb; simp at ha
  have hnone : lfDead.intBytes [.frag (.blk 2 0) 0] = none := by decide +kernel
  refine ⟨.mk (.blk rfl rfl rfl (by decide) (aligned_one _ _)) rfl ?_, ?_⟩
  · change Mem.Decode lfDead (.int 1 false) [.frag (.blk 2 0) 0] lfDead .undef
    have h := Mem.Decode.indet (c := .int 1 false) (by decide) (by decide) (.fragDead (i := 0) hnl .nil) hnone
    simpa [Chunk.isByte, Chunk.size] using h
  · rintro b off m' v ⟨hr, hb, hd⟩
    cases hr
    cases hb
    change Mem.Decode lfDead (.int 1 false) [.frag (.blk 2 0) 0] m' v at hd
    cases hd with
    | int he hi =>
      cases he with
      | fragLive hl _ _ => exact absurd hl hnl
      | fragDead _ he => cases he; simp [hnone] at hi
      | other hne _ => exact absurd rfl (hne _ _)
    | indet _ _ _ _ => simp [Chunk.isByte, Chunk.size]

/-- `saved`, an `unsigned char` operand (only its type matters to the rules). -/
def savedE : Ast.Expr := .mk (.var (.local "saved")) (.mk (.int .uchar) {} none) .rvalue default

/-- **The use**: `saved == before`, with `saved` the `undef` of
`lost_frag_dead` and `before` the `0x34` of `lost_frag_live`, is
undefined, where C17 defines it and gives 1. Neither the promotion of
`saved` to `int` (6.3.1.1p2) nor, on an `undef` operand, the comparison
itself has a step. -/
theorem lost_frag_use_no_step (fe : Bool) (a b : Ast.Expr) :
    (¬ ∃ r m', Red ctxA (.op (.conv .intPromotion savedE false fe) intTy [.val .undef []]) lfDead r m') ∧
      ¬ ∃ r m', Red ctxA (.op (.cmp .eq (.signed 32) a b false) intTy
        [.val .undef [], .val (.int 0x34) []]) lfDead r m' := by
  refine ⟨?_, ?_⟩
  · rintro ⟨r, m', h⟩
    cases h with
    | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
    | conv hc => cases hc <;> simp_all
    | _ => first | contradiction | simp_all
  · rintro ⟨r, m', h⟩
    cases h with
    | vmStride hk => simp [vmStride] at hk
    | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
    | _ => first | contradiction | simp_all

/-- Two operands that make no accesses do not conflict. -/
theorem noConflict_nil2 : NoConflict [[], []] := by
  rintro (_ | _ | i) (_ | _ | j) a b hne hi hj ⟨x, hx, y, hy, -⟩ <;> simp_all

/-- The control: on the `0x34` that C17 gives `saved`, both steps exist,
and the comparison gives 1. -/
theorem lost_frag_use_control (fe : Bool) (a b : Ast.Expr) :
    (∃ r m', Red ctxA (.op (.conv .intPromotion savedE false fe) intTy [.val (.int 0x34) []]) lfDead r m') ∧
      Red ctxA (.op (.cmp .eq (.signed 32) a b false) intTy
        [.val (.int 0x34) [], .val (.int 0x34) []]) lfDead (.val (.int 1) []) lfDead :=
  ⟨⟨_, _, .conv (.int (.inl rfl) rfl rfl)⟩, by
    have h := Red.cmpInt (X := ctxA) (o := .eq) (k := .signed 32) (a := a) (b := b) (fe := false) (ty := intTy)
      (x := 0x34) (y := 0x34) (f₁ := []) (f₂ := []) (m := lfDead) rfl noConflict_nil2
    simpa [cmpNum] using h⟩

end VerifiedCC.C.SemTestsLostFrag
