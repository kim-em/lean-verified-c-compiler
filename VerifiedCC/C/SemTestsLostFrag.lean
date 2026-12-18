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
pointer object holding a pointer's fragments, copied into an `unsigned
char`, is that pointer's fragment, not an integer byte. A character read
of the copy gives the byte of the pointee's address while the pointee
lives (`Mem.intByte`), and is indeterminate once the pointee's lifetime
ends, so a comparison with an earlier read of the same byte is
undefined. In C17 the copied character keeps its value (6.2.6.1p4,
7.24.1p3, 7.24.2.1p2), so the comparison is defined and gives 1.

The program, with `local` placed at `0x1234`:
`unsigned char saved, before; { int local; int *p = &local; unsigned char
*q = (unsigned char *)&p; before = q[0]; __builtin_memcpy(&saved, q, 1); }`
then `saved == before`. Block 0 is `p` (8 bytes, its pointer's eight
fragments), block 1 is `saved` (1 byte), block 2 is `local` (4 bytes,
already exposed by the read of `before`). `lf_consistent` gives the
fixture a consistent placement.

* `lost_frag_copy`: the copy has a step, and every step puts `p`'s
  fragment 0 in `saved`;
* `lost_frag_before`: the read of `before` (`q[0]`, `p`'s byte 0) gives
  `0x34`, the low byte of `local`'s address, and nothing else;
* `lost_frag_live`: while `local` lives, the lvalue conversion of
  `saved` gives `0x34`, and nothing else;
* `lost_frag_dead`: once `local` is freed, it gives `undef`, and nothing
  else;
* `lost_frag_use_no_step`: `saved == before` is then undefined: the
  promotion of that `undef` to `int` has no step, nor has a comparison
  with an `undef` operand;
* `lost_frag_use_control`: on the value C17 gives `saved`, `0x34`, the
  promotion gives `0x34` and the comparison 1, so the refusals above are
  not vacuous.

These pin today's behaviour. The fix is C2 of #267's indeterminate-read
fix (docs/design/CHOICE-ORACLE.md, section 9: a character read of a
pointer-fragment byte, live or dead, yields that byte of the pointer's
address under the run's placement). When C2 lands, `lost_frag_dead` and
`lost_frag_use_no_step` (through `lost_frag_dead`'s `undef`) fail, and are
replaced by tests of the defined comparison.
-/

namespace VerifiedCC.C.SemTestsLostFrag

open LeanCFrontend LeanCFrontend.Ast
open VerifiedCC.C.SemTests VerifiedCC.C.SemTestsR1 VerifiedCC.C.SemTestsMemcpy

/-- A live object of `n` bytes and alignment `al` holding `bytes`. -/
def objN (n al : Nat) (bytes : Nat → AByte) : Block :=
  { size := n, align := al, contents := bytes, alive := true, addr := none, exposed := false, born := 0,
    died := none, kind := .object true, volatile := [] }

/-- `p`: an `int *` holding the eight fragments of `&local`. -/
def pBlk : Block := objN 8 8 fun j => if j < 8 then .frag (.blk 2 0) j else .undef

/-- `saved`: an `unsigned char`. -/
def savedBlk : Block := objN 1 1 fun _ => .int 0

/-- `local`: an `int`, placed at `0x1234` and exposed. -/
def localBlk : Block := { objN 4 4 fun _ => .int 0 with addr := some 0x1234, exposed := true }

/-- The memory before the copy. -/
def lfMem : Mem :=
  { blocks := fun b => if b = 0 then some pBlk else if b = 1 then some savedBlk
      else if b = 2 then some localBlk else none,
    next := 3, clock := 3, vaSlots := fun _ _ => none, ambRep := id, vaLive := fun _ _ => false }

/-- The memory after `__builtin_memcpy(&saved, q, 1)`. -/
def lfCopied : Mem := lfMem.update 1 (Mem.setBytes savedBlk 0 (Mem.getBytes pBlk 0 1))

/-- The memory after `local`'s lifetime ends. -/
def lfDead : Mem := lfCopied.free 2 localBlk

/-- A placement: `p` at `0x1000`, `saved` at `0x1010`, `local` at `0x1234`. -/
def lfPl (b : BlockId) : Nat := if b = 0 then 0x1000 else if b = 1 then 0x1010 else 0x1234

/-- **The fixture is reachable in shape**: `lfPl` is a consistent
placement of the memory before the copy (alignment, the recorded
address, the address bound, disjointness). -/
theorem lf_consistent : Mem.Consistent lfMem lfPl := by
  refine ⟨?_, ?_, by simp [lfMem]⟩
  · intro b blk h
    rcases b with _ | _ | _ | b <;>
      simp [lfMem, lfPl, pBlk, savedBlk, localBlk, objN] at h ⊢ <;> subst h <;>
      simp [Block.Fits, Mem.addrBound]
  · intro b b' blk blk' hne h h' _ _
    rcases b with _ | _ | _ | b <;> rcases b' with _ | _ | _ | b' <;>
      simp [lfMem, lfPl, pBlk, savedBlk, localBlk, objN] at h h' hne ⊢ <;> subst h <;> subst h' <;> simp

/-- `unsigned char`. -/
def ucQT : QualType := .mk (.int .uchar) {} none

/-- `saved` as an lvalue (only its type matters to the rules). -/
def savedL : Ast.Expr := .mk (.var (.local "saved")) ucQT .lvalue default

/-- `saved` as an `unsigned char` operand. -/
def savedE : Ast.Expr := .mk (.var (.local "saved")) ucQT .rvalue default

/-- The lvalue conversion of `saved`, its designator evaluated. -/
def loadR : RExpr := .op (.conv .lvalue savedL false false) ucQT [.loc (.blk 1 0) []]

/-- An access resolved through a block pointer is in that block, at that
offset. -/
theorem resolve_blk {m : Mem} {b off n al b' off'} (h : Mem.Resolve m (.blk b off) n al b' off') :
    b' = b ∧ off' = off := by
  cases h; exact ⟨rfl, rfl⟩

/-- **The copy**: `__builtin_memcpy(&saved, q, 1)` has a step, and every
step puts `p`'s fragment 0 in `saved` (an abstract byte, not an
integer). -/
theorem lost_frag_copy :
    Red ctxA (mcR (.blk 1 0) (.blk 0 0) 1) lfMem (.val (.ptr (.blk 1 0)) []) lfCopied ∧
      ∀ r m', Red ctxA (mcR (.blk 1 0) (.blk 0 0) 1) lfMem r m' →
        (m'.blocks 1).map (·.contents 0) = some (.frag (.blk 2 0) 0) := by
  refine ⟨.memcpy noConflict_nil3 (by decide) (.blk rfl rfl rfl (by decide) (aligned_one _ _))
      (.blk rfl rfl rfl (by decide) (aligned_one _ _)) rfl rfl rfl (.inl (by decide)), ?_⟩
  intro r m' h
  cases h with
  | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
  | memcpy _ _ hd hs hbd _ hbs _ =>
    obtain ⟨rfl, rfl⟩ := resolve_blk hd
    obtain ⟨rfl, rfl⟩ := resolve_blk hs
    simp [lfMem] at hbd hbs
    subst hbd; subst hbs
    simp [lfMem, Mem.commit, Mem.update, Mem.setBytes, Mem.getBytes, pBlk, savedBlk, objN]
  | _ => first | contradiction | simp_all

/-- A character read of a fragment of `&local` while `local` lives:
`0x34`, and the memory with `local` (already exposed) exposed again. -/
theorem decode_live (m : Mem) (hb : m.blocks 2 = some localBlk) (hn : m.norm (.blk 2 0) = .blk 2 0)
    (m' : Mem) (v : Val) (h : Mem.Decode m (.int 1 false) [.frag (.blk 2 0) 0] m' v) : v = .int 0x34 := by
  have hm' : ∀ m₁, Mem.ExposeFrags m [.frag (.blk 2 0) 0] m₁ → m₁ = m.update 2 { localBlk with exposed := true } := by
    intro m₁ he
    cases he with
    | fragLive _ hp he =>
      rw [hn] at hp
      cases hp with
      | blk hb' _ hx =>
        cases hx with
        | mk hr hb'' =>
          cases hr with
          | known hb₁ _ _ =>
            rw [hb] at hb₁; cases hb₁; cases he; rw [hb] at hb''; cases hb''; rfl
          | fresh hb₁ _ ha => rw [hb] at hb₁; cases hb₁; simp [localBlk] at ha
    | fragDead hl _ => exact absurd (by rw [hn]; exact ⟨_, hb, rfl⟩) hl
    | other hne _ => exact absurd rfl (hne _ _)
  have hi : (m.update 2 { localBlk with exposed := true }).intBytes [.frag (.blk 2 0) 0] = some [0x34] := by
    simp [Mem.intBytes, Mem.intByte, Mem.norm, Mem.update, Mem.ptrAddr, localBlk, objN, bytesOfInt]
  cases h with
  | int he hi' => rw [hm' _ he, hi] at hi'; cases hi'; rfl
  | indet _ _ he hi' => rw [hm' _ he, hi] at hi'; cases hi'

/-- **The read of `before`**: `q[0]`, `p`'s byte 0 read as `unsigned
char`, gives `0x34` (the low byte of `local`'s address), and nothing
else. -/
theorem lost_frag_before :
    (∃ m', Mem.Load lfMem (.int 1 false) 1 (.blk 0 0) 0 0 m' (.int 0x34)) ∧
      ∀ b off m' v, Mem.Load lfMem (.int 1 false) 1 (.blk 0 0) b off m' v → v = .int 0x34 := by
  refine ⟨⟨_, .mk (.blk rfl rfl rfl (by decide) (aligned_one _ _)) rfl
    (.int (ints := [0x34]) (.fragLive (i := 0) ⟨localBlk, rfl, rfl⟩
      (.blk (blk := localBlk) rfl (by decide) (.mk (.known rfl rfl rfl) rfl)) .nil) (by decide +kernel))⟩, ?_⟩
  rintro b off m' v ⟨hr, hb, hd⟩
  cases hr; cases hb
  exact decode_live lfMem rfl rfl m' v hd

/-- **While `local` lives**, the lvalue conversion of `saved` gives
`0x34`, and nothing else. -/
theorem lost_frag_live :
    (∃ r m', Red ctxA loadR lfCopied r m') ∧
      ∀ r m', Red ctxA loadR lfCopied r m' → ∃ fp, r = .val (.int 0x34) fp := by
  have hd : Mem.Decode lfCopied (.int 1 false) [.frag (.blk 2 0) 0]
      (lfCopied.update 2 { localBlk with exposed := true }) (.int 0x34) :=
    .int (ints := [0x34]) (.fragLive (i := 0) ⟨localBlk, rfl, rfl⟩
      (.blk (blk := localBlk) rfl (by decide) (.mk (.known rfl rfl rfl) rfl)) .nil) (by decide +kernel)
  refine ⟨⟨_, _, .load rfl rfl (.mk (.blk rfl rfl rfl (by decide) (aligned_one _ _)) rfl hd)
    (fun h => by simp [WriteClash] at h)⟩, ?_⟩
  intro r m' h
  cases h with
  | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
  | load _ hc hl _ =>
    simp [accessOf, chunkOf, alignOf, ucQT, savedL] at hc
    obtain ⟨rfl, rfl⟩ := hc
    obtain ⟨hr, hb, hd'⟩ := hl
    cases hr; cases hb
    exact ⟨_, by rw [decode_live lfCopied rfl rfl _ _ hd']⟩
  | _ => first | contradiction | simp_all

/-- **Once `local` is dead**, the lvalue conversion of `saved` gives
`undef`, and nothing else: the fragment of a pointer to a dead object
has no integer value (`Mem.intByte`), although C17 gives the copied
character the value it had (6.2.6.1p4, 7.24.1p3). This flips when C2 of
#267's indeterminate-read fix lands. -/
theorem lost_frag_dead :
    (∃ r m', Red ctxA loadR lfDead r m') ∧
      ∀ r m', Red ctxA loadR lfDead r m' → ∃ fp, r = .val .undef fp := by
  have hnl : ¬ Mem.LivePtr lfDead (lfDead.norm (.blk 2 0)) := by
    rintro ⟨blk, hb, ha⟩
    simp [lfDead, Mem.free, Mem.update] at hb
    subst hb; simp at ha
  have hnone : lfDead.intBytes [.frag (.blk 2 0) 0] = none := by decide +kernel
  have hdec : ∀ m' v, Mem.Decode lfDead (.int 1 false) [.frag (.blk 2 0) 0] m' v → v = .undef := by
    intro m' v hd
    cases hd with
    | int he hi =>
      cases he with
      | fragLive hl _ _ => exact absurd hl hnl
      | fragDead _ he => cases he; simp [hnone] at hi
      | other hne _ => exact absurd rfl (hne _ _)
    | indet _ _ _ _ => simp [Chunk.isByte, Chunk.size]
  have hd : Mem.Decode lfDead (.int 1 false) [.frag (.blk 2 0) 0] lfDead .undef := by
    have h := Mem.Decode.indet (c := .int 1 false) (by decide) (by decide) (.fragDead (i := 0) hnl .nil) hnone
    simpa [Chunk.isByte, Chunk.size] using h
  refine ⟨⟨_, _, .load rfl rfl (.mk (.blk rfl rfl rfl (by decide) (aligned_one _ _)) rfl hd)
    (fun h => by simp [WriteClash] at h)⟩, ?_⟩
  intro r m' h
  cases h with
  | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
  | load _ hc hl _ =>
    simp [accessOf, chunkOf, alignOf, ucQT, savedL] at hc
    obtain ⟨rfl, rfl⟩ := hc
    obtain ⟨hr, hb, hd'⟩ := hl
    cases hr; cases hb
    exact ⟨_, by rw [hdec _ _ hd']⟩
  | _ => first | contradiction | simp_all

/-- **The use**: `saved == before`, with `saved` the `undef` that
`lost_frag_dead` gives (with any footprint) and `before` the `0x34` that
`lost_frag_before` gives, is undefined, where C17 defines it and gives 1.
The promotion of `saved` to `int` (6.3.1.1p2) has no step, nor has the
comparison on an `undef` operand. -/
theorem lost_frag_use_no_step (fe : Bool) (fp f₂ : Footprint) (a b : Ast.Expr) :
    (¬ ∃ r m', Red ctxA (.op (.conv .intPromotion savedE false fe) intTy [.val .undef fp]) lfDead r m') ∧
      ¬ ∃ r m', Red ctxA (.op (.cmp .eq (.signed 32) a b false) intTy
        [.val .undef fp, .val (.int 0x34) f₂]) lfDead r m' := by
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

/-- **The control**: on the value C17 gives `saved`, `0x34`, the
promotion gives `0x34`, and the comparison with `before`'s `0x34` gives 1. -/
theorem lost_frag_use_control (fe : Bool) (a b : Ast.Expr) :
    Red ctxA (.op (.conv .intPromotion savedE false fe) intTy [.val (.int 0x34) []]) lfDead
        (.val (.int 0x34) []) lfDead ∧
      Red ctxA (.op (.cmp .eq (.signed 32) a b false) intTy
        [.val (.int 0x34) [], .val (.int 0x34) []]) lfDead (.val (.int 1) []) lfDead := by
  refine ⟨?_, ?_⟩
  · have h := Red.conv (X := ctxA) (k := .intPromotion) (e := savedE) (cst := false) (fe := fe) (ty := intTy)
      (fp := []) (m := lfDead) (Conv.int (v := 0x34) (k₂ := .int) (.inl rfl) rfl rfl)
    have e : convInt ctxA.L.target .int 0x34 = 0x34 := by decide +kernel
    rw [e] at h; exact h
  · have h := Red.cmpInt (X := ctxA) (o := .eq) (k := .signed 32) (a := a) (b := b) (fe := false) (ty := intTy)
      (x := 0x34) (y := 0x34) (f₁ := []) (f₂ := []) (m := lfDead) rfl noConflict_nil2
    simpa [cmpNum] using h

end VerifiedCC.C.SemTestsLostFrag
