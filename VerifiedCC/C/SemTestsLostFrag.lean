/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.C.WritableTactics
import VerifiedCC.C.SemTestsMemcpy
import VerifiedCC.IR.Instr.LoadV

/-!
# Regression tests of the C semantics: a copied pointer byte whose pointee dies

Definitions-only tests that pin a case less defined than C17
(docs/C-SEMANTICS.md, *Pointers through bytes*, `c17-143`; issue #514).
`__builtin_memcpy` copies abstract bytes (`Red.memcpy`), so one byte of a
pointer object holding a pointer's fragments, copied into an `unsigned
char`, is that pointer's fragment, not an integer byte. A character read
of the copy gives the byte of the pointee's address while the pointee
lives (`Mem.intByte`), and is indeterminate once the pointee's lifetime
ends, so a comparison with an earlier read of the same byte is
undefined. In C17 the copied character keeps its value (6.2.6.1p4,
7.24.1p3, 7.24.2.1p2), and on the pinned target, where a pointer value
has one representation, the earlier read saw the same byte, so the
comparison is defined and gives 1.

The program, with `local` placed at `0x1234` (`memcpy`, C17 7.24.2.1,
written with its GNU builtin counterpart):
`unsigned char saved, before; { int local; int *p = &local; unsigned char
*q = (unsigned char *)&p; before = q[0]; __builtin_memcpy(&saved, q, 1); }`
then `saved == before`. Block 0 is `p` (8 bytes, its pointer's eight
fragments), block 1 is `saved` (1 byte), block 2 is `local` (4 bytes,
placed, not yet exposed), block 3 is `q` (8 bytes, the fragments of
`&p`). `lf_consistent` gives this synthetic fixture a consistent and
bounded placement (`Mem.Consistent`, `Mem.Bounded`; the blocks' birth
times are not those of an execution).

* `lost_frag_before`: the lvalue conversion of `q[0]` (`p`'s byte 0)
  gives `0x34`, the low byte of `local`'s address, exposes `local`, and
  nothing else;
* `lost_frag_copy`: the copy has a step, and every step puts `p`'s
  fragment 0 in `saved` (a test of `Red.memcpy` on evaluated operands:
  the builtin node is `SemTestsMemcpy.mcR`'s default, not the
  elaborated `&saved`, `q`, `1`);
* `lost_frag_live`: while `local` lives, the lvalue conversion of
  `saved` gives `0x34`, and nothing else;
* `lost_frag_scope_exit`: the block's exit (`Step.nullEnd`) is its only
  step and gives `lfDead`, where `local`, `p` and `q` are dead and
  `saved` is alive and holds the fragment;
* `lost_frag_dead`: there the lvalue conversion of `saved` gives
  `undef`, and nothing else;
* `lost_frag_use_no_step`: whatever that conversion gives, the redex of
  its promotion to `int` has no step, and neither has an `==` redex
  with an `undef` left operand; the promotion redex is in the slice
  (`RedInSlice`), so `Step.exprUB` makes the expression undefined (the
  state-level step itself is not built here);
* `bnd_read_any`, `bnd_read_wrong`: with `saved` shared after the scope
  exit, an environment read of it (`Mem.ReadOK`) accepts any byte, also
  one other than the copied `0x34`;
* `own_bytes_dead` (`c17-144`, the sibling case): a character read of
  `p`'s own byte once `local` is dead gives `undef`, and nothing else,
  and its promotion has no step; `own_copy_dead`: a copy of that byte
  into `saved` made then keeps the dead fragment, and the read of `saved`
  gives `undef`, and nothing else;
* `lost_frag_use_control`: on the value and footprint C17's run gives
  `saved` (`0x34`, the read of block 1), the promotion gives `0x34`, and
  the comparison with `before`'s `0x34` gives 1, so the refusals above
  are not vacuous;
* `wide_dead`: with an `unsigned u = 0` as the copy's destination, the
  load of `u` once `local` is dead gives a `mixed` value, and nothing
  else;
* `bool_dead`: with a `_Bool flag` holding a copy of `p`'s byte 7 (0),
  the load of `flag` once `local` is dead gives `undef`, and nothing
  else;
* `float_dead`: with a `float` as the copy's destination, its load once
  `local` is dead gives a `mixed` value, and nothing else.

These pin today's behaviour. The fix is C2 of #267's indeterminate-read
fix (docs/design/CHOICE-ORACLE.md, section 9: every decode through
`Mem.intBytes` of a pointer-fragment byte, integer at any width,
`_Bool` or floating, live or dead, yields that byte of the pointer's
address under the run's placement). When C2 lands,
`own_bytes_dead`, `own_copy_dead`, `wide_dead`, `bool_dead`, `float_dead`, `bnd_read_any`, `bnd_read_wrong`, `lost_frag_dead` and
the first part of `lost_frag_use_no_step` (which consumes the conversion's
actual result) fail, and are replaced by tests of the defined
comparison, of the boundary's agreement (a foreign read of `saved`
accepts `0x34` and rejects `0x35`) and of the wider, `_Bool` and floating loads. The replacements of `own_bytes_dead`,
`own_copy_dead`, `wide_dead`, `bool_dead` and `float_dead` should also cover a pointee
that had no address when it died (`localBlk0` here has one); the
boundary replacement should derive the shared block through `Mem.Share`
rather than build it, and the replacements of `wide_dead`, `bool_dead`
and `float_dead` should copy before the scope exit (`freeAll`) rather
than install the fragment after it (`own_copy_dead` keeps its
post-death copy).
-/

namespace VerifiedCC.C.SemTestsLostFrag

open LeanCFrontend LeanCFrontend.Ast
open VerifiedCC.C.SemTests VerifiedCC.C.SemTestsR1 VerifiedCC.C.SemTestsMemcpy

/-- A live object of declared type `ty`, `n` bytes and alignment `al`,
holding `bytes`. -/
def objN (ty : DeclTy) (n al : Nat) (bytes : Nat → AByte) : Block :=
  { size := n, align := al, contents := bytes, alive := true, addr := none, exposed := false, born := 0,
    died := none, kind := .object true, volatile := [], owner := .unit, ty }

/-- `p`: an `int *` holding the eight fragments of `&local`. -/
def pBlk : Block := objN (fixTy (fxPtr (fxQ .int))) 8 8 fun j => if j < 8 then .frag (.blk 2 0) j else .undef

/-- `saved`: an `unsigned char` (one zero-valued byte, a fixture simplification:
the example leaves it uninitialised, but the trace writes it before any
read). -/
def savedBlk : Block := objN (fixTy (fxQ .uchar)) 1 1 fun _ => .int 0

/-- `local`: an `int`, placed at `0x1234`, not yet exposed (four
zero-valued bytes, a fixture simplification: its value is never read). -/
def localBlk0 : Block := { objN fxInt 4 4 fun _ => .int 0 with addr := some 0x1234 }

/-- `local` once the `q[0]` read of `before = q[0]` has exposed it. -/
def localBlk : Block := { localBlk0 with exposed := true }

/-- `q`: an `unsigned char *` holding the eight fragments of `&p`. -/
def qBlk : Block := objN (fixTy (fxPtr (fxQ .uchar))) 8 8 fun j => if j < 8 then .frag (.blk 0 0) j else .undef

/-- The memory before the `q[0]` read of `before = q[0]`. -/
def lfMem0 : Mem :=
  { blocks := fun b => if b = 0 then some pBlk else if b = 1 then some savedBlk
      else if b = 2 then some localBlk0 else if b = 3 then some qBlk else none,
    next := 4, clock := 4, retMasks := [], vaSlots := fun _ _ => none, ambRep := id, vaLive := fun _ _ => false }

/-- The memory after the `q[0]` read of `before = q[0]` (`local` exposed). -/
def lfMem : Mem := lfMem0.update 2 localBlk

/-- The memory after `__builtin_memcpy(&saved, q, 1)`. -/
def lfCopied : Mem := lfMem.update 1 (Mem.setBytes savedBlk 0 (Mem.getBytes pBlk 0 1))

/-- The blocks the inner block's exit ends: `local`, `p`, `q`. -/
def innerBlocks : List BlockId := [2, 0, 3]

/-- The memory after the inner block's exit. -/
def lfDead : Mem := lfCopied.freeAll innerBlocks

/-- A placement: `p` at `0x1000`, `saved` at `0x1010`, `q` at `0x1018`,
`local` at `0x1234`. -/
def lfPl (b : BlockId) : Nat := if b = 0 then 0x1000 else if b = 1 then 0x1010 else if b = 3 then 0x1018 else 0x1234

/-- `lfPl` is a consistent placement of the memory before the read
(alignment, the recorded address, `Block.Fits`, disjointness), and a
bounded one (`Mem.Bounded`: every block below `Mem.addrBound`). -/
theorem lf_consistent : Mem.Consistent lfMem0 lfPl ∧ Mem.Bounded lfMem0 lfPl := by
  refine ⟨⟨?_, ?_, by simp [lfMem0]⟩, ?_⟩
  · intro b blk h
    rcases b with _ | _ | _ | _ | b <;>
      simp [lfMem0, lfPl, pBlk, savedBlk, localBlk0, qBlk, objN] at h ⊢ <;> subst h <;>
      simp [Block.Fits, Mem.addrBound]
  · intro b b' blk blk' hne h h' _ _
    rcases b with _ | _ | _ | _ | b <;> rcases b' with _ | _ | _ | _ | b' <;>
      simp [lfMem0, lfPl, pBlk, savedBlk, localBlk0, qBlk, objN] at h h' hne ⊢ <;> subst h <;> subst h' <;> simp
  · intro b blk h
    rcases b with _ | _ | _ | _ | b <;>
      simp [lfMem0, lfPl, pBlk, savedBlk, localBlk0, qBlk, objN] at h ⊢ <;> subst h <;>
      simp [Mem.addrBound]

/-- `unsigned char`. -/
def ucQT : QualType := .mk (.int .uchar) {} none

/-- `saved` as an lvalue: it gives the access's type, and as a direct
variable read it fixes the read's footprint (`lvRepr`). -/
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

/-- A character read of a fragment of `&local`, with `local` (block 2)
alive and placed at `0x1234`, gives `0x34`, and the memory with
`local` exposed. -/
theorem decode_live (m : Mem) (blk : Block) (hb : m.blocks 2 = some blk) (hal : blk.alive = true)
    (ha : blk.addr = some 0x1234) (m' : Mem) (v : Val)
    (h : Mem.Decode m (.int 1 false) [.frag (.blk 2 0) 0] m' v) :
    v = .int 0x34 ∧ m' = m.update 2 { blk with exposed := true } := by
  have hm' : ∀ m₁, Mem.ExposeFrags m [.frag (.blk 2 0) 0] m₁ → m₁ = m.update 2 { blk with exposed := true } := by
    intro m₁ he
    cases he with
    | fragLive _ hp he =>
      cases hp with
      | blk hb' _ hx =>
        cases hx with
        | mk hr hb'' =>
          cases hr with
          | known hb₁ _ _ =>
            rw [hb] at hb₁; cases hb₁; cases he; rw [hb] at hb''; cases hb''; rfl
          | fresh hb₁ _ ha' => rw [hb] at hb₁; cases hb₁; simp [ha] at ha'
    | fragDead hl _ => exact absurd ⟨_, hb, hal⟩ hl
    | other hne _ => exact absurd rfl (hne _ _)
  have hi : (m.update 2 { blk with exposed := true }).intBytes [.frag (.blk 2 0) 0] = some [0x34] := by
    simp [Mem.intBytes, Mem.intByte, Mem.norm, Mem.update, Mem.ptrAddr, hal, ha, bytesOfInt]
  cases h with
  | int he hi' => rw [hm' _ he, hi] at hi'; cases hi'; exact ⟨rfl, hm' _ he⟩
  | indet _ _ he hi' => rw [hm' _ he, hi] at hi'; cases hi'

/-- `q[0]` as an lvalue, a synthetic designator: a dereference of `q`
standing for the elaborated `*(q + 0)` (its pointer addition and `q`'s
lvalue conversion are already evaluated in the redex). -/
def qElemL : Ast.Expr :=
  .mk (.deref (.mk (.var (.local "q")) (.mk (.pointer ucQT) {} none) .rvalue default) true) ucQT .lvalue default

/-- The lvalue conversion of `q[0]`, its designator evaluated to `p`'s
byte 0 (the read of `q` in its footprint). -/
def beforeR : RExpr :=
  .op (.conv .lvalue qElemL false false) ucQT [.loc (.blk 0 0) [⟨false, 3, 0, 8, false, false, false, .plain⟩]]

/-- The read of `q[0]` and the read of `saved` touch the bytes they read
and nothing written, so they clash with nothing. -/
theorem noClash (fp : Footprint) (t : Touch) (hfp : ∀ u ∈ fp, u.write = false) :
    ¬ WriteClash fp t := by
  intro h
  simp only [WriteClash] at h
  obtain ⟨u, hu, hw, -⟩ := h
  simp_all

/-- **The `q[0]` read of `before = q[0]`**: the lvalue conversion of `q[0]` (`p`'s byte
0 as `unsigned char`) gives `0x34` (the low byte of `local`'s
address) and exposes `local` (memory `lfMem`), and nothing else. -/
theorem lost_frag_before :
    (∃ r, Red ctxA beforeR lfMem0 r lfMem) ∧
      ∀ r m', Red ctxA beforeR lfMem0 r m' → m' = lfMem ∧ ∃ fp, r = .val (.int 0x34) fp := by
  have hd : Mem.Decode lfMem0 (.int 1 false) [.frag (.blk 2 0) 0] lfMem (.int 0x34) :=
    .int (ints := [0x34]) (.fragLive (i := 0) ⟨localBlk0, rfl, rfl⟩
      (.blk (blk := localBlk0) rfl (by decide) (.mk (.known rfl rfl rfl) rfl)) .nil) (by decide +kernel)
  refine ⟨⟨_, .load rfl rfl (.ofLoadSet (.mk (.blk rfl rfl rfl (by decide) (aligned_one _ _)) rfl hd) rfl
      (by first | decide | simp_all | simp [*]))
    (noClash _ _ (by simp))⟩, ?_⟩
  intro r m' h
  cases h with
  | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
  | load _ hc hl _ =>
    simp [accessOf, chunkOf, alignOf, ucQT, qElemL] at hc
    obtain ⟨rfl, rfl⟩ := hc
    rcases hl.load_or_pick with hl | ⟨blk, _, hbk, hu, hl⟩
    rotate_left
    · exfalso
      obtain ⟨hr, -, -⟩ := hl
      obtain ⟨rfl, rfl⟩ := resolve_blk hr
      simp [lfMem0] at hbk; subst hbk
      first | (revert hu; decide) | simp_all | (simp [*] at hu)
    obtain ⟨hr, hb, hd'⟩ := hl
    obtain ⟨rfl, rfl⟩ := resolve_blk hr
    simp [lfMem0] at hb; subst hb
    obtain ⟨rfl, rfl⟩ := decode_live lfMem0 localBlk0 rfl rfl rfl _ _ hd'
    exact ⟨rfl, _, rfl⟩
  | _ => first | contradiction | simp_all

/-- The read of `q` (block 3) that gives the copy's source operand. -/
def qTouch : Touch := ⟨false, 3, 0, 8, false, false, false, .plain⟩

/-- That read, settled by the call (`Red.memcpy`'s result footprint). -/
def qSettled : Footprint := [⟨false, 3, 0, 8, true, true, false, .plain⟩]

theorem noConflict_q : NoConflict [[], [qTouch], []] := by
  rintro (_ | _ | _ | i) (_ | _ | _ | j) a b hne hi hj ⟨x, hx, y, hy, -⟩ <;> simp_all

/-- **The copy**: `__builtin_memcpy(&saved, q, 1)` has a step, every step
gives the destination with the read of `q` as its footprint, settled by
the call, and puts `p`'s fragment 0 in `saved` (an abstract byte, not an
integer). This tests `Red.memcpy` on the evaluated operands: the node is
`mcR`'s default, whose syntactic children are not the elaborated
`&saved`, `q` and `1`, which `Red.memcpy` does not consult. -/
theorem lost_frag_copy :
    Red ctxA (mcR (.blk 1 0) (.blk 0 0) 1 [] [qTouch]) lfMem
        (.val (.ptr (.blk 1 0)) qSettled) lfCopied ∧
      ∀ r m', Red ctxA (mcR (.blk 1 0) (.blk 0 0) 1 [] [qTouch]) lfMem r m' →
        r = .val (.ptr (.blk 1 0)) qSettled ∧
        (m'.blocks 1).map (·.contents 0) = some (.frag (.blk 2 0) 0) := by
  refine ⟨.memcpy noConflict_q (by decide) (.blk rfl rfl rfl (by decide) (aligned_one _ _))
      (.blk rfl rfl rfl (by decide) (aligned_one _ _)) rfl (by writable_bytes) rfl (.inl (by decide)), ?_⟩
  intro r m' h
  cases h with
  | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
  | memcpy _ _ hd hs hbd _ hbs _ =>
    obtain ⟨rfl, rfl⟩ := resolve_blk hd
    obtain ⟨rfl, rfl⟩ := resolve_blk hs
    simp [lfMem, lfMem0, Mem.update] at hbd hbs
    subst hbd; subst hbs
    exact ⟨rfl, by simp [lfMem, lfMem0, Mem.commit, Mem.update, Mem.setBytes, Mem.getBytes, pBlk, savedBlk, objN]⟩
  | _ => first | contradiction | simp_all

/-- The touch of the read of `saved`. -/
def savedTouch : Touch := ⟨false, 1, 0, 1, false, false, false, .plain⟩

/-- **While `local` lives**, the lvalue conversion of `saved` gives
`0x34`, with the read of `saved` as its footprint, and nothing else. -/
theorem lost_frag_live :
    (∃ m', Red ctxA loadR lfCopied (.val (.int 0x34) [savedTouch]) m') ∧
      ∀ r m', Red ctxA loadR lfCopied r m' → r = .val (.int 0x34) [savedTouch] := by
  have hd : Mem.Decode lfCopied (.int 1 false) [.frag (.blk 2 0) 0]
      (lfCopied.update 2 { localBlk with exposed := true }) (.int 0x34) :=
    .int (ints := [0x34]) (.fragLive (i := 0) ⟨localBlk, rfl, rfl⟩
      (.blk (blk := localBlk) rfl (by decide) (.mk (.known rfl rfl rfl) rfl)) .nil) (by decide +kernel)
  have hl : Mem.Load lfCopied (.int 1 false) 1 (.blk 1 0) 1 0
      (lfCopied.update 2 { localBlk with exposed := true }) (.int 0x34) :=
    .mk (.blk rfl rfl rfl (by decide) (aligned_one _ _)) rfl hd
  refine ⟨⟨_, .load (c := .int 1 false) (al := 1) rfl rfl (.ofLoad hl (by simp)) (noClash _ _ (by simp))⟩, ?_⟩
  intro r m' h
  cases h with
  | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
  | load _ hc hl _ =>
    simp [accessOf, chunkOf, alignOf, ucQT, savedL] at hc
    obtain ⟨rfl, rfl⟩ := hc
    rcases hl.load_or_pick with hl | ⟨blk, _, hbk, hu, hl⟩
    rotate_left
    · exfalso
      obtain ⟨hr, -, -⟩ := hl
      obtain ⟨rfl, rfl⟩ := resolve_blk hr
      simp [lfCopied, lfMem, lfMem0, Mem.update] at hbk; subst hbk
      first | (revert hu; decide) | simp_all | (simp [*] at hu)
    obtain ⟨hr, hb, hd'⟩ := hl
    obtain ⟨rfl, rfl⟩ := resolve_blk hr
    simp [lfCopied, lfMem, lfMem0, Mem.update] at hb; subst hb
    obtain ⟨rfl, -⟩ := decode_live lfCopied localBlk rfl rfl rfl _ _ hd'
    rfl
  | _ => first | contradiction | simp_all

/-- **The scope exit**: the inner block's exit (`Step.nullEnd`) ends the
lifetimes of `local`, `p` and `q` (C17 6.2.4p6), giving `lfDead`, and
that is its only step. -/
theorem lost_frag_scope_exit (L : Linked) (E : EnvSpec) (log : List Event) (k : Cont) (a : Act)
    (stk : List Frame) :
    Step L E log (.stmt .null (.endBlock innerBlocks k) a stk lfCopied) none (.stmt .null k a stk lfDead) ∧
      (∀ e s', Step L E log (.stmt .null (.endBlock innerBlocks k) a stk lfCopied) e s' →
        e = none ∧ s' = .stmt .null k a stk lfDead) ∧
      (lfDead.blocks 0).map Block.alive = some false ∧ (lfDead.blocks 2).map Block.alive = some false ∧
      (lfDead.blocks 3).map Block.alive = some false ∧ (lfDead.blocks 1).map Block.alive = some true ∧
      (lfDead.blocks 1).map (·.contents 0) = some (.frag (.blk 2 0) 0) := by
  refine ⟨.nullEnd, fun e s' h => ?_, ?_⟩
  · cases h <;> first | exact ⟨rfl, rfl⟩ | contradiction | simp_all
  · simp [lfDead, innerBlocks, lfCopied, lfMem, lfMem0, Mem.freeAll, Mem.free, Mem.update, Mem.setBytes,
      Mem.getBytes, pBlk, qBlk, savedBlk, localBlk, localBlk0, objN]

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
    simp [lfDead, innerBlocks, lfCopied, lfMem, lfMem0, Mem.freeAll, Mem.free, Mem.update] at hb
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
  refine ⟨⟨_, _, .load rfl rfl (.ofLoadSet (.mk (.blk rfl rfl rfl (by decide) (aligned_one _ _)) rfl hd) rfl
      (by first | decide | simp_all | simp [*]))
    (noClash _ _ (by simp))⟩, ?_⟩
  intro r m' h
  cases h with
  | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
  | load _ hc hl _ =>
    simp [accessOf, chunkOf, alignOf, ucQT, savedL] at hc
    obtain ⟨rfl, rfl⟩ := hc
    rcases hl.load_or_pick with hl | ⟨blk, _, hbk, hu, hl⟩
    rotate_left
    · exfalso
      obtain ⟨hr, -, -⟩ := hl
      obtain ⟨rfl, rfl⟩ := resolve_blk hr
      cases hbk
      first | (revert hu; decide) | simp_all | (simp [*] at hu)
    obtain ⟨hr, hb, hd'⟩ := hl
    obtain ⟨rfl, rfl⟩ := resolve_blk hr
    cases hb
    obtain rfl := hdec _ _ hd'
    exact ⟨_, rfl⟩
  | _ => first | contradiction | simp_all

/-- The promotion of an `undef` `unsigned char` to `int` has no step,
whatever its footprint and the memory. -/
theorem promote_undef_no_step (fe : Bool) (fp : Footprint) (m : Mem) :
    ¬ ∃ r m', Red ctxA (.op (.conv .intPromotion savedE false fe) intTy [.val .undef fp]) m r m' := by
  rintro ⟨r, m', h⟩
  cases h with
  | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
  | conv hc => cases hc <;> simp_all
  | _ => first | contradiction | simp_all

/-- **The use**: whatever the lvalue conversion of `saved` gives once
`local` is dead (`lost_frag_dead`), the redex of its promotion to `int`
(6.3.1.1p2) has no step, and the `==` redex has none with an `undef`
left operand; so `saved == before`, which C17 defines as 1 on the
pinned target (one representation per pointer value), has a stuck redex
of the slice (`RedInSlice`), which `Step.exprUB` makes undefined. -/
theorem lost_frag_use_no_step (fe : Bool) (f₂ : Footprint) (a b : Ast.Expr) :
    (∀ r m', Red ctxA loadR lfDead r m' → ∃ v fp, r = .val v fp ∧
        RedInSlice ctxA.L.target (.op (.conv .intPromotion savedE false fe) intTy [.val v fp]) ∧
        ¬ ∃ r' m'', Red ctxA (.op (.conv .intPromotion savedE false fe) intTy [.val v fp]) m' r' m'') ∧
      ∀ fp, ¬ ∃ r m', Red ctxA (.op (.cmp .eq (.signed 32) a b false) intTy
        [.val .undef fp, .val (.int 0x34) f₂]) lfDead r m' := by
  refine ⟨fun r m' h => ?_, fun fp => ?_⟩
  · obtain ⟨fp, rfl⟩ := lost_frag_dead.2 r m' h
    exact ⟨_, _, rfl, ⟨by simp [RExpr.done], .inl ⟨⟨_, rfl⟩, _, rfl⟩⟩, promote_undef_no_step fe fp m'⟩
  · rintro ⟨r, m', h⟩
    cases h with
    | vmStride hk => simp [vmStride] at hk
    | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
    | _ => first | contradiction | simp_all

/-- A touch like that of a later read of `before` (block 4: `before` is not
in the fixture; only the comparison redex sees it). -/
def beforeTouch : Touch := ⟨false, 4, 0, 1, false, false, false, .plain⟩

/-- Two operands that only read do not conflict. -/
theorem noConflict_reads : NoConflict [[savedTouch], [beforeTouch]] := by
  rintro (_ | _ | i) (_ | _ | j) a b hne hi hj ⟨x, hx, y, hy, hc⟩ <;>
    simp_all [savedTouch, beforeTouch] <;> subst hi <;> subst hj <;> simp_all

/-- **The control**: on the value C17's run gives `saved` with the
footprint its read has (`lost_frag_live`), the promotion gives `0x34`,
and the comparison with `before`'s `0x34`, read too, gives 1. -/
theorem lost_frag_use_control (fe : Bool) (a b : Ast.Expr) :
    Red ctxA (.op (.conv .intPromotion savedE false fe) intTy [.val (.int 0x34) [savedTouch]]) lfDead
        (.val (.int 0x34) [savedTouch]) lfDead ∧
      Red ctxA (.op (.cmp .eq (.signed 32) a b false) intTy
        [.val (.int 0x34) [savedTouch], .val (.int 0x34) [beforeTouch]]) lfDead
        (.val (.int 1) [savedTouch, beforeTouch]) lfDead := by
  refine ⟨?_, ?_⟩
  · have h := Red.conv (X := ctxA) (k := .intPromotion) (e := savedE) (cst := false) (fe := fe) (ty := intTy)
      (fp := [savedTouch]) (m := lfDead) (Conv.int (v := 0x34) (k₂ := .int) (.inl rfl) rfl rfl)
    have e : convInt ctxA.L.target .int 0x34 = 0x34 := by decide +kernel
    rw [e] at h; exact h
  · have h := Red.cmpInt (X := ctxA) (o := .eq) (k := .signed 32) (a := a) (b := b) (fe := false) (ty := intTy)
      (x := 0x34) (y := 0x34) (f₁ := [savedTouch]) (f₂ := [beforeTouch]) (m := lfDead) rfl noConflict_reads
    simpa [cmpNum] using h

/-! ### The environment boundary (`c17-143`)

After the scope exit, the program passes `&saved` to a foreign function
(so `saved` is shared, here placed at `0x1010`). The environment's read
of `saved` (`Mem.ReadOK`) accepts any byte, `0x35` as well as the copied
`0x34`, since the fragment's block is dead and `Mem.intByte` gives no
value; C17 keeps the copied character. -/

/-- `saved` after the copy, placed, exposed and shared, as `Mem.Share`
leaves it when `&saved` is passed out. -/
def savedShared : Block :=
  { objN (fixTy (fxQ .uchar)) 1 1 (fun j => if j = 0 then .frag (.blk 2 0) 0 else .int 0) with
    addr := some 0x1010, exposed := true, shared := true }

/-- `lfDead` with `saved` shared. -/
def bndDead : Mem := { lfDead with blocks := fun b => if b = 1 then some savedShared else lfDead.blocks b }

/-- **An environment read of `saved` accepts any byte**, also one other
than the copied `0x34`. This flips when C2 of #267's indeterminate-read
fix lands: C2 must cover the boundary reads (docs/design/CHOICE-ORACLE.md,
section 9, the C2 bullet), and then rejects `0x35`. -/
theorem bnd_read_any (v : BitVec 8) : Mem.ReadOK bndDead 0x1010 v bndDead := by
  have hnl : ¬ Mem.LivePtr bndDead (bndDead.norm (.blk 2 0)) := by
    rintro ⟨blk, hb, ha⟩
    simp [bndDead, lfDead, innerBlocks, lfCopied, lfMem, lfMem0, Mem.freeAll, Mem.free, Mem.update] at hb
    subst hb; simp at ha
  refine ⟨1, savedShared, 0x1010, bndDead, ⟨rfl, rfl, rfl, rfl, rfl, by decide, by decide⟩,
    .fragDead (i := 0) hnl .nil, .inr ?_, .done ?_⟩
  · simp only [savedShared, objN]
    simp [Mem.intByte, Mem.norm, Mem.ptrAddr, bndDead, lfDead, innerBlocks, lfCopied, lfMem, lfMem0,
      Mem.freeAll, Mem.free, Mem.update]
  · rintro b blk ⟨⟨blk', hb', ha⟩, -⟩ hb
    rcases b with _ | _ | _ | _ | b <;>
      simp [bndDead, lfDead, innerBlocks, lfCopied, lfMem, lfMem0, Mem.freeAll, Mem.free, Mem.update,
        savedShared] at hb' hb ha ⊢ <;> subst hb' <;> subst hb <;> simp_all

/-- In particular `0x35`, a byte other than the one copied. -/
theorem bnd_read_wrong : Mem.ReadOK bndDead 0x1010 0x35 bndDead := bnd_read_any 0x35

/-! ### The pointer object's own bytes (`c17-144`)

`static int *p; unsigned char *q = (unsigned char *)&p; { int x; p = &x; }
return q[0] <= 255;` (`UCHAR_MAX` is 255 on the pinned target): once `x` is dead, `p`'s value is indeterminate
(6.2.4p2), and a character read of one of its bytes gives an unspecified
byte (6.2.6.1p4, p5; `unsigned char` has no trap representation), so C17
returns 1. Here the read gives `undef`, whose promotion has no step. In
the fixture, block 0 is `p`, holding the fragments of `&x`, and block 2
is `x`, freed. -/

/-- The memory with `p` alive and `x` (block 2) dead, never exposed (no
read of `p`'s bytes came before). -/
def ownDead : Mem := lfMem0.free 2 localBlk0

/-- **The read of `q[0]`** once `x` is dead gives `undef`, and nothing
else; its promotion to `int` has no step. This flips when C2 of #267's
indeterminate-read fix lands (a dead pointer's byte then reads as that
byte of its address under the run's placement). -/
theorem own_bytes_dead (fe : Bool) :
    (∃ r m', Red ctxA beforeR ownDead r m') ∧
      ∀ r m', Red ctxA beforeR ownDead r m' → ∃ fp, r = .val .undef fp ∧
        ¬ ∃ r' m'', Red ctxA (.op (.conv .intPromotion savedE false fe) intTy [.val .undef fp]) m' r' m'' := by
  have hnl : ¬ Mem.LivePtr ownDead (ownDead.norm (.blk 2 0)) := by
    rintro ⟨blk, hb, ha⟩
    simp [ownDead, lfMem0, Mem.free, Mem.update] at hb
    subst hb; simp at ha
  have hnone : ownDead.intBytes [.frag (.blk 2 0) 0] = none := by decide +kernel
  have hdec : ∀ m' v, Mem.Decode ownDead (.int 1 false) [.frag (.blk 2 0) 0] m' v → v = .undef := by
    intro m' v hd
    cases hd with
    | int he hi =>
      cases he with
      | fragLive hl _ _ => exact absurd hl hnl
      | fragDead _ he => cases he; simp [hnone] at hi
      | other hne _ => exact absurd rfl (hne _ _)
    | indet _ _ _ _ => simp [Chunk.isByte, Chunk.size]
  have hd : Mem.Decode ownDead (.int 1 false) [.frag (.blk 2 0) 0] ownDead .undef := by
    have h := Mem.Decode.indet (c := .int 1 false) (by decide) (by decide) (.fragDead (i := 0) hnl .nil) hnone
    simpa [Chunk.isByte, Chunk.size] using h
  refine ⟨⟨_, _, .load rfl rfl (.ofLoadSet (.mk (.blk rfl rfl rfl (by decide) (aligned_one _ _)) rfl hd) rfl
      (by first | decide | simp_all | simp [*]))
    (noClash _ _ (by simp))⟩, ?_⟩
  intro r m' h
  cases h with
  | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
  | load _ hc hl _ =>
    simp [accessOf, chunkOf, alignOf, ucQT, qElemL] at hc
    obtain ⟨rfl, rfl⟩ := hc
    rcases hl.load_or_pick with hl | ⟨blk, _, hbk, hu, hl⟩
    rotate_left
    · exfalso
      obtain ⟨hr, -, -⟩ := hl
      obtain ⟨rfl, rfl⟩ := resolve_blk hr
      cases hbk
      first | (revert hu; decide) | simp_all | (simp [*] at hu)
    obtain ⟨hr, hb, hd'⟩ := hl
    obtain ⟨rfl, rfl⟩ := resolve_blk hr
    cases hb
    obtain rfl := hdec _ _ hd'
    exact ⟨_, rfl, promote_undef_no_step fe _ _⟩
  | _ => first | contradiction | simp_all

/-- The memory after `__builtin_memcpy(&saved, q, 1)` made once `x` is
dead: `saved` holds `p`'s fragment 0. -/
def ownCopied : Mem := ownDead.update 1 (Mem.setBytes savedBlk 0 (Mem.getBytes pBlk 0 1))

/-- **A copy made after death** (`c17-144`): `__builtin_memcpy(&saved,
q, 1)` once `x` is dead has a step, every step gives the destination
with the read of `q` as its footprint, settled by the call, and
`ownCopied`, where
`saved` holds `p`'s dead fragment, and the lvalue conversion of `saved`
there gives `undef`, and nothing else, where in C17 the copy is
indeterminate (DR 451) and its character read gives an unspecified byte
(6.2.6.1p5). This flips when C2
of #267's indeterminate-read fix lands. -/
theorem own_copy_dead :
    Red ctxA (mcR (.blk 1 0) (.blk 0 0) 1 [] [qTouch]) ownDead
        (.val (.ptr (.blk 1 0)) qSettled) ownCopied ∧
      (∀ r m', Red ctxA (mcR (.blk 1 0) (.blk 0 0) 1 [] [qTouch]) ownDead r m' →
        r = .val (.ptr (.blk 1 0)) qSettled ∧ m' = ownCopied) ∧
      (ownCopied.blocks 1).map (·.contents 0) = some (.frag (.blk 2 0) 0) ∧
      (∃ r m', Red ctxA loadR ownCopied r m') ∧
      ∀ r m', Red ctxA loadR ownCopied r m' → ∃ fp, r = .val .undef fp := by
  have hnl : ¬ Mem.LivePtr ownCopied (ownCopied.norm (.blk 2 0)) := by
    rintro ⟨blk, hb, ha⟩
    simp [ownCopied, ownDead, lfMem0, Mem.free, Mem.update] at hb
    subst hb; simp at ha
  have hnone : ownCopied.intBytes [.frag (.blk 2 0) 0] = none := by decide +kernel
  have hdec : ∀ m' v, Mem.Decode ownCopied (.int 1 false) [.frag (.blk 2 0) 0] m' v → v = .undef := by
    intro m' v hd
    cases hd with
    | int he hi =>
      cases he with
      | fragLive hl _ _ => exact absurd hl hnl
      | fragDead _ he => cases he; simp [hnone] at hi
      | other hne _ => exact absurd rfl (hne _ _)
    | indet _ _ _ _ => simp [Chunk.isByte, Chunk.size]
  have hd : Mem.Decode ownCopied (.int 1 false) [.frag (.blk 2 0) 0] ownCopied .undef := by
    have h := Mem.Decode.indet (c := .int 1 false) (by decide) (by decide) (.fragDead (i := 0) hnl .nil) hnone
    simpa [Chunk.isByte, Chunk.size] using h
  refine ⟨.memcpy noConflict_q (by decide) (.blk rfl rfl rfl (by decide) (aligned_one _ _))
      (.blk rfl rfl rfl (by decide) (aligned_one _ _)) rfl (by writable_bytes) rfl (.inl (by decide)), ?_, ?_, ?_, ?_⟩
  · intro r m' h
    cases h with
    | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
    | memcpy _ _ hd hs hbd _ hbs _ =>
      obtain ⟨rfl, rfl⟩ := resolve_blk hd
      obtain ⟨rfl, rfl⟩ := resolve_blk hs
      simp [ownDead, lfMem0, Mem.free, Mem.update] at hbd hbs
      subst hbd; subst hbs
      exact ⟨rfl, rfl⟩
    | _ => first | contradiction | simp_all
  · simp [ownCopied, ownDead, lfMem0, Mem.free, Mem.update, Mem.setBytes, Mem.getBytes, pBlk, savedBlk, objN]
  · exact ⟨_, _, .load rfl rfl (.ofLoadSet (.mk (.blk rfl rfl rfl (by decide) (aligned_one _ _)) rfl hd) rfl
      (by first | decide | simp_all | simp [*]))
      (noClash _ _ (by simp))⟩
  · intro r m' h
    cases h with
    | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
    | load _ hc hl _ =>
      simp [accessOf, chunkOf, alignOf, ucQT, savedL] at hc
      obtain ⟨rfl, rfl⟩ := hc
      rcases hl.load_or_pick with hl | ⟨blk, _, hbk, hu, hl⟩
      rotate_left
      · exfalso
        obtain ⟨hr, -, -⟩ := hl
        obtain ⟨rfl, rfl⟩ := resolve_blk hr
        cases hbk
        first | (revert hu; decide) | simp_all | (simp [*] at hu)
      obtain ⟨hr, hb, hd'⟩ := hl
      obtain ⟨rfl, rfl⟩ := resolve_blk hr
      cases hb
      obtain rfl := hdec _ _ hd'
      exact ⟨_, rfl⟩
    | _ => first | contradiction | simp_all

/-! ### A wider load of the copy (`c17-143`)

`unsigned u = 0; { int local = 0; int *p = &local; unsigned char *q =
(unsigned char *)&p; __builtin_memcpy(&u, q, 1); } return u != 0;`: in
C17 `u` holds the copied byte and three zero bytes, a value of
`unsigned` on the pinned target, whose `unsigned int` has no padding
bits (6.2.6.1p4, 6.2.6.2p1, 7.24.2.1p2). Here, once `local` is
dead, the load of `u` decodes a dead fragment among integer bytes
(`Decode.indet`) and gives a `mixed` value. In the fixture, block 1 is
`u`, in place of `saved`, with the fragment installed after the scope
exit: this pins the load, and `lost_frag_copy` the copy. -/

/-- `u` after the copy: `p`'s fragment 0, then three zero bytes. -/
def uBlk : Block := objN (fixTy (fxQ .uint)) 4 4 fun j => if j = 0 then .frag (.blk 2 0) 0 else .int 0

/-- The memory after the inner block's exit, with `u` as block 1. -/
def wideDead : Mem := lfDead.update 1 uBlk

/-- `unsigned int`. -/
def uintQT : QualType := .mk (.int .uint) {} none

/-- `u` as an lvalue. -/
def uL : Ast.Expr := .mk (.var (.local "u")) uintQT .lvalue default

/-- The lvalue conversion of `u`, its designator evaluated. -/
def wideR : RExpr := .op (.conv .lvalue uL false false) uintQT [.loc (.blk 1 0) []]

theorem aligned_blk (m : Mem) (b : BlockId) (blk : Block) (off al : Nat) (hb : m.blocks b = some blk)
    (h₁ : al ∣ blk.align) (h₂ : al ∣ off) : Mem.Aligned m (.blk b off) al := by
  intro pl hc
  have h := (hc.1.1 b blk hb).1
  simp only [Mem.locOf]
  exact Nat.mod_eq_zero_of_dvd (Nat.dvd_add (Nat.dvd_trans h₁ (Nat.dvd_of_mod_eq_zero h)) h₂)

/-- **A wider load once `local` is dead** gives a `mixed` value, and
nothing else, where C17 gives `u` the determinate value its bytes hold.
This flips when C2 of #267's indeterminate-read fix lands (C2 gives a
dead fragment its byte of the address under the run's placement for
every integer read, at any width). -/
theorem wide_dead :
    (∃ r m', Red ctxA wideR wideDead r m') ∧
      ∀ r m', Red ctxA wideR wideDead r m' → ∃ bs fp, r = .val (.mixed bs) fp := by
  have hnl : ¬ Mem.LivePtr wideDead (wideDead.norm (.blk 2 0)) := by
    rintro ⟨blk, hb, ha⟩
    simp [wideDead, lfDead, innerBlocks, lfCopied, lfMem, lfMem0, Mem.freeAll, Mem.free, Mem.update] at hb
    subst hb; simp at ha
  have hbytes : Mem.getBytes uBlk 0 4 = [.frag (.blk 2 0) 0, .int 0, .int 0, .int 0] := by
    simp [uBlk, objN, Mem.getBytes, List.range, List.range.loop]
  have hnone : wideDead.intBytes [.frag (.blk 2 0) 0, .int 0, .int 0, .int 0] = none := by decide +kernel
  have hex : ∀ m', Mem.ExposeFrags wideDead [.frag (.blk 2 0) 0, .int 0, .int 0, .int 0] m' → m' = wideDead := by
    intro m' h
    cases h with
    | fragLive hl _ _ => exact absurd hl hnl
    | other hne _ => exact absurd rfl (hne _ _)
    | fragDead _ h =>
      cases h with
      | other _ h =>
        cases h with
        | other _ h =>
          cases h with
          | other _ h => cases h; rfl
  have hdec : ∀ m' v, Mem.Decode wideDead (.int 4 false) [.frag (.blk 2 0) 0, .int 0, .int 0, .int 0] m' v →
      ∃ bs, v = .mixed bs := by
    intro m' v hd
    cases hd with
    | int he hi => have := hex _ he; subst this; rw [hnone] at hi; cases hi
    | indet _ _ he _ => exact ⟨_, by simp only [Chunk.isByte, Chunk.size]; rfl⟩
  have hd : Mem.Decode wideDead (.int 4 false) [.frag (.blk 2 0) 0, .int 0, .int 0, .int 0] wideDead
      (.mixed ([.frag (.blk 2 0) 0, .int 0, .int 0, .int 0].map wideDead.intAByte)) := by
    have h := Mem.Decode.indet (c := .int 4 false) (by decide) (by decide)
      (.fragDead (i := 0) hnl (.other (by simp) (.other (by simp) (.other (by simp) .nil)))) hnone
    simpa [Chunk.isByte, Chunk.size] using h
  have hblk : wideDead.blocks 1 = some uBlk := by simp [wideDead, Mem.update]
  have hl : Mem.Load wideDead (.int 4 false) 4 (.blk 1 0) 1 0 wideDead
      (.mixed ([.frag (.blk 2 0) 0, .int 0, .int 0, .int 0].map wideDead.intAByte)) :=
    .mk (.blk hblk (by decide) (by decide) (by decide) (aligned_blk _ _ _ _ _ hblk (by decide) (by decide)))
      hblk (by
        show Mem.Decode wideDead (.int 4 false) (Mem.getBytes uBlk 0 4) _ _
        rw [hbytes]; exact hd)
  refine ⟨⟨_, _, .load (c := .int 4 false) (al := 4) rfl rfl (.ofNonChar hl (fun _ h => by cases h)) (noClash _ _ (by simp))⟩, ?_⟩
  intro r m' h
  cases h with
  | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
  | load _ hc hl _ =>
    simp [accessOf, chunkOf, alignOf, uintQT, uL] at hc
    obtain ⟨rfl, rfl⟩ := hc
    replace hl := hl.load_of_nonChar (fun _ h => by cases h)
    obtain ⟨hr, hb, hd'⟩ := hl
    obtain ⟨rfl, rfl⟩ := resolve_blk hr
    rw [hblk] at hb; cases hb
    have h4 : (ctxA.L.target.intLayout IntKind.uint).size = 4 := by decide
    have hs : ctxA.L.target.isSigned IntKind.uint = false := by decide
    simp only [h4, hs, Chunk.size] at hd'
    change Mem.Decode wideDead _ (Mem.getBytes uBlk 0 4) _ _ at hd'
    rw [hbytes] at hd'
    obtain ⟨bs, rfl⟩ := hdec _ _ hd'
    exact ⟨_, _, rfl⟩
  | _ => first | contradiction | simp_all

/-! ### A `_Bool` load of the copy (`c17-143`)

`_Bool flag = 0; { int local = 0; int *p = &local; unsigned char *q =
(unsigned char *)&p; __builtin_memcpy(&flag, q + 7, 1); } return flag;`:
byte 7 of the pointer is 0 on the pinned little-endian target (the top
byte of `local`'s address, below 2^56), the representation of 0
(6.2.5p2, 6.2.6.2p5), so C17 returns 0 (6.2.6.1p4, 7.24.2.1p2). Here, once `local` is dead, the load of `flag` gives
`undef`. In the fixture, block 1 is `flag`, holding `p`'s fragment 7,
installed after the scope exit: this pins the load, not the copy. -/

/-- `flag` after the copy: `p`'s fragment 7. -/
def flagBlk : Block := objN (fixTy (fxQ .bool)) 1 1 fun _ => .frag (.blk 2 0) 7

/-- The memory after the inner block's exit, with `flag` as block 1. -/
def boolDead : Mem := lfDead.update 1 flagBlk

/-- `_Bool`. -/
def boolQT : QualType := .mk (.int .bool) {} none

/-- `flag` as an lvalue. -/
def flagL : Ast.Expr := .mk (.var (.local "flag")) boolQT .lvalue default

/-- The lvalue conversion of `flag`, its designator evaluated. -/
def boolR : RExpr := .op (.conv .lvalue flagL false false) boolQT [.loc (.blk 1 0) []]

/-- **A `_Bool` load once `local` is dead** gives `undef`, and nothing
else, where C17 gives `flag` the value 0. This flips when C2 of #267's
indeterminate-read fix lands (C2 resolves the byte, then `Decode.bool`
checks it). -/
theorem bool_dead :
    (∃ r m', Red ctxA boolR boolDead r m') ∧
      ∀ r m', Red ctxA boolR boolDead r m' → ∃ fp, r = .val .undef fp := by
  have hnl : ¬ Mem.LivePtr boolDead (boolDead.norm (.blk 2 0)) := by
    rintro ⟨blk, hb, ha⟩
    simp [boolDead, lfDead, innerBlocks, lfCopied, lfMem, lfMem0, Mem.freeAll, Mem.free, Mem.update] at hb
    subst hb; simp at ha
  have hbytes : Mem.getBytes flagBlk 0 1 = [.frag (.blk 2 0) 7] := by
    simp [flagBlk, objN, Mem.getBytes, List.range, List.range.loop]
  have hnone : boolDead.intBytes [.frag (.blk 2 0) 7] = none := by decide +kernel
  have hdec : ∀ m' v, Mem.Decode boolDead .bool [.frag (.blk 2 0) 7] m' v → v = .undef := by
    intro m' v hd
    cases hd with
    | bool he hi _ =>
      cases he with
      | fragLive hl _ _ => exact absurd hl hnl
      | fragDead _ he => cases he; simp [hnone] at hi
      | other hne _ => exact absurd rfl (hne _ _)
    | indet _ _ _ _ => simp [Chunk.isByte, Chunk.size]
  have hd : Mem.Decode boolDead .bool [.frag (.blk 2 0) 7] boolDead .undef := by
    have h := Mem.Decode.indet (c := .bool) (by decide) (by decide) (.fragDead (i := 7) hnl .nil) hnone
    simpa [Chunk.isByte, Chunk.size] using h
  have hblk : boolDead.blocks 1 = some flagBlk := by simp [boolDead, Mem.update]
  have hl : Mem.Load boolDead .bool 1 (.blk 1 0) 1 0 boolDead .undef :=
    .mk (.blk hblk (by decide) (by decide) (by decide) (aligned_one _ _)) hblk (by
        show Mem.Decode boolDead .bool (Mem.getBytes flagBlk 0 1) _ _
        rw [hbytes]; exact hd)
  refine ⟨⟨_, _, .load (c := .bool) (al := 1) rfl rfl (.ofNonChar hl (fun _ h => by cases h)) (noClash _ _ (by simp))⟩, ?_⟩
  intro r m' h
  cases h with
  | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
  | load _ hc hl _ =>
    simp [accessOf, chunkOf, alignOf, boolQT, flagL] at hc
    obtain ⟨rfl, rfl⟩ := hc
    replace hl := hl.load_of_nonChar (fun _ h => by cases h)
    obtain ⟨hr, hb, hd'⟩ := hl
    obtain ⟨rfl, rfl⟩ := resolve_blk hr
    rw [hblk] at hb; cases hb
    change Mem.Decode boolDead _ (Mem.getBytes flagBlk 0 1) _ _ at hd'
    rw [hbytes] at hd'
    obtain rfl := hdec _ _ hd'
    exact ⟨_, rfl⟩
  | _ => first | contradiction | simp_all

/-! ### A floating load of the copy (`c17-143`)

`float f = 0.0f;` in place of `u`, with `__builtin_memcpy(&f, q, 1)`:
on the pinned binary32 target the copied low byte leaves zero or a
subnormal, a value of `float` C17 keeps (6.2.6.1p4, 7.24.2.1p2). Here,
once `local` is dead, the load of `f` gives a `mixed` value (`Decode.flt`
needs every byte's integer value). Floating objects and loads are in the
compiler's default intake since #692 S3b, so this is reachable from
source (tests/lean/StructsTests.lean's `c17-143` floating guards); this
pins the semantics' load, on `wideDead`'s installed fragment, not the
copy. `double_dead` is the same for `double`. -/

/-- `float`. -/
def fltQT : QualType := .mk (.float .float) {} none

/-- `f` as an lvalue. -/
def fL : Ast.Expr := .mk (.var (.local "f")) fltQT .lvalue default

/-- The lvalue conversion of `f` (block 1, as in `wideDead`). -/
def fltR : RExpr := .op (.conv .lvalue fL false false) fltQT [.loc (.blk 1 0) []]

/-- **A floating load once `local` is dead** gives a `mixed` value, and
nothing else. This flips when C2 of #267's indeterminate-read fix lands
(C2 resolves the fragment's byte for every decode through
`Mem.intBytes`, floating ones included). -/
theorem float_dead :
    (∃ r m', Red ctxA fltR wideDead r m') ∧
      ∀ r m', Red ctxA fltR wideDead r m' → ∃ bs fp, r = .val (.mixed bs) fp := by
  have hnl : ¬ Mem.LivePtr wideDead (wideDead.norm (.blk 2 0)) := by
    rintro ⟨blk, hb, ha⟩
    simp [wideDead, lfDead, innerBlocks, lfCopied, lfMem, lfMem0, Mem.freeAll, Mem.free, Mem.update] at hb
    subst hb; simp at ha
  have hbytes : Mem.getBytes uBlk 0 4 = [.frag (.blk 2 0) 0, .int 0, .int 0, .int 0] := by
    simp [uBlk, objN, Mem.getBytes, List.range, List.range.loop]
  have hnone : wideDead.intBytes [.frag (.blk 2 0) 0, .int 0, .int 0, .int 0] = none := by decide +kernel
  have hex : ∀ m', Mem.ExposeFrags wideDead [.frag (.blk 2 0) 0, .int 0, .int 0, .int 0] m' → m' = wideDead := by
    intro m' h
    cases h with
    | fragLive hl _ _ => exact absurd hl hnl
    | other hne _ => exact absurd rfl (hne _ _)
    | fragDead _ h =>
      cases h with
      | other _ h =>
        cases h with
        | other _ h =>
          cases h with
          | other _ h => cases h; rfl
  have hdec : ∀ m' v, Mem.Decode wideDead (.flt .f32) [.frag (.blk 2 0) 0, .int 0, .int 0, .int 0] m' v →
      ∃ bs, v = .mixed bs := by
    intro m' v hd
    cases hd with
    | flt he hi => have := hex _ he; subst this; rw [hnone] at hi; cases hi
    | indet _ _ he _ => exact ⟨_, by simp only [Chunk.isByte, Chunk.size, FFmt.bytes]; rfl⟩
  have hd : Mem.Decode wideDead (.flt .f32) [.frag (.blk 2 0) 0, .int 0, .int 0, .int 0] wideDead
      (.mixed ([.frag (.blk 2 0) 0, .int 0, .int 0, .int 0].map wideDead.intAByte)) := by
    have h := Mem.Decode.indet (c := .flt .f32) (by decide) (by decide)
      (.fragDead (i := 0) hnl (.other (by simp) (.other (by simp) (.other (by simp) .nil)))) hnone
    simpa [Chunk.isByte, Chunk.size, FFmt.bytes] using h
  have hblk : wideDead.blocks 1 = some uBlk := by simp [wideDead, Mem.update]
  have hl : Mem.Load wideDead (.flt .f32) 4 (.blk 1 0) 1 0 wideDead
      (.mixed ([.frag (.blk 2 0) 0, .int 0, .int 0, .int 0].map wideDead.intAByte)) :=
    .mk (.blk hblk (by decide) (by decide) (by decide) (aligned_blk _ _ _ _ _ hblk (by decide) (by decide)))
      hblk (by
        show Mem.Decode wideDead (.flt .f32) (Mem.getBytes uBlk 0 4) _ _
        rw [hbytes]; exact hd)
  refine ⟨⟨_, _, .load (c := .flt .f32) (al := 4) rfl rfl (.ofNonChar hl (fun _ h => by cases h)) (noClash _ _ (by simp))⟩, ?_⟩
  intro r m' h
  cases h with
  | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
  | load _ hc hl _ =>
    simp [accessOf, chunkOf, alignOf, fltQT, fL, fltFmt] at hc
    obtain ⟨rfl, rfl⟩ := hc
    replace hl := hl.load_of_nonChar (fun _ h => by cases h)
    obtain ⟨hr, hb, hd'⟩ := hl
    obtain ⟨rfl, rfl⟩ := resolve_blk hr
    rw [hblk] at hb; cases hb
    change Mem.Decode wideDead _ (Mem.getBytes uBlk 0 4) _ _ at hd'
    rw [hbytes] at hd'
    obtain ⟨bs, rfl⟩ := hdec _ _ hd'
    exact ⟨_, _, rfl⟩
  | _ => first | contradiction | simp_all

/-- `d` after the copy: `p`'s fragment 0, then seven zero bytes. -/
def dBlk : Block := objN (fixTy (.mk (.float .double) {} none)) 8 8 fun j => if j = 0 then .frag (.blk 2 0) 0 else .int 0

/-- The memory after the inner block's exit, with `d` as block 1. -/
def dblDead : Mem := lfDead.update 1 dBlk

/-- `double`. -/
def dblQT : QualType := .mk (.float .double) {} none

/-- `d` as an lvalue. -/
def dL : Ast.Expr := .mk (.var (.local "d")) dblQT .lvalue default

/-- The lvalue conversion of `d` (block 1). -/
def dblR : RExpr := .op (.conv .lvalue dL false false) dblQT [.loc (.blk 1 0) []]

/-- The bytes of `d`. -/
def dBytes : List AByte := .frag (.blk 2 0) 0 :: List.replicate 7 (.int 0)

/-- **A `double` load once `local` is dead** gives a `mixed` value, and
nothing else, as `float_dead` (binary64; C17 keeps zero or a subnormal,
6.2.6.1p4, 7.24.2.1p2). This flips when C2 of #267's indeterminate-read
fix lands. -/
theorem double_dead :
    (∃ r m', Red ctxA dblR dblDead r m') ∧
      ∀ r m', Red ctxA dblR dblDead r m' → ∃ bs fp, r = .val (.mixed bs) fp := by
  have hnl : ¬ Mem.LivePtr dblDead (dblDead.norm (.blk 2 0)) := by
    rintro ⟨blk, hb, ha⟩
    simp [dblDead, lfDead, innerBlocks, lfCopied, lfMem, lfMem0, Mem.freeAll, Mem.free, Mem.update] at hb
    subst hb; simp at ha
  have hbytes : Mem.getBytes dBlk 0 8 = dBytes := by
    simp [dBlk, dBytes, objN, Mem.getBytes, List.range, List.range.loop]
  have hnone : dblDead.intBytes dBytes = none := by decide +kernel
  have hex : ∀ m', Mem.ExposeFrags dblDead dBytes m' → m' = dblDead := by
    intro m' h
    simp only [dBytes, List.replicate] at h
    cases h with
    | fragLive hl _ _ => exact absurd hl hnl
    | other hne _ => exact absurd rfl (hne _ _)
    | fragDead _ h =>
      cases h with
      | other _ h =>
        cases h with
        | other _ h =>
          cases h with
          | other _ h =>
            cases h with
            | other _ h =>
              cases h with
              | other _ h =>
                cases h with
                | other _ h =>
                  cases h with
                  | other _ h =>
                    cases h; rfl
  have hdec : ∀ m' v, Mem.Decode dblDead (.flt .f64) dBytes m' v → ∃ bs, v = .mixed bs := by
    intro m' v hd
    cases hd with
    | flt he hi => have := hex _ he; subst this; rw [hnone] at hi; cases hi
    | indet _ _ he _ => exact ⟨_, by simp only [Chunk.isByte, Chunk.size, FFmt.bytes]; rfl⟩
  have hd : Mem.Decode dblDead (.flt .f64) dBytes dblDead (.mixed (dBytes.map dblDead.intAByte)) := by
    have h := Mem.Decode.indet (c := .flt .f64) (bs := dBytes) (by decide) (by decide)
      (.fragDead (i := 0) hnl (.other (by simp) (.other (by simp) (.other (by simp) (.other (by simp) (.other (by simp) (.other (by simp) (.other (by simp) .nil)))))))) hnone
    simpa [Chunk.isByte, Chunk.size, FFmt.bytes] using h
  have hblk : dblDead.blocks 1 = some dBlk := by simp [dblDead, Mem.update]
  have hl : Mem.Load dblDead (.flt .f64) 8 (.blk 1 0) 1 0 dblDead (.mixed (dBytes.map dblDead.intAByte)) :=
    .mk (.blk hblk (by decide) (by decide) (by decide) (aligned_blk _ _ _ _ _ hblk (by decide) (by decide)))
      hblk (by
        show Mem.Decode dblDead (.flt .f64) (Mem.getBytes dBlk 0 8) _ _
        rw [hbytes]; exact hd)
  refine ⟨⟨_, _, .load (c := .flt .f64) (al := 8) rfl rfl (.ofNonChar hl (fun _ h => by cases h)) (noClash _ _ (by simp))⟩, ?_⟩
  intro r m' h
  cases h with
  | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
  | load _ hc hl _ =>
    simp [accessOf, chunkOf, alignOf, dblQT, dL, fltFmt] at hc
    obtain ⟨rfl, rfl⟩ := hc
    replace hl := hl.load_of_nonChar (fun _ h => by cases h)
    obtain ⟨hr, hb, hd'⟩ := hl
    obtain ⟨rfl, rfl⟩ := resolve_blk hr
    rw [hblk] at hb; cases hb
    change Mem.Decode dblDead _ (Mem.getBytes dBlk 0 8) _ _ at hd'
    rw [hbytes] at hd'
    obtain ⟨bs, rfl⟩ := hdec _ _ hd'
    exact ⟨_, _, rfl⟩
  | _ => first | contradiction | simp_all

end VerifiedCC.C.SemTestsLostFrag
