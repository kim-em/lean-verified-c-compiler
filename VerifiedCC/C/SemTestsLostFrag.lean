/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.C.WritableTactics
import VerifiedCC.C.SemTestsMemcpy
import VerifiedCC.IR.Instr.LoadV

/-!
# Regression tests of the C semantics: a copied pointer byte whose pointee dies

Definitions-only tests of a pointer's bytes once its pointee's lifetime
ends (docs/C-SEMANTICS.md, *Pointers through bytes*, `c17-143`,
`c17-144`, `c17-145`; issues #514, #633). `__builtin_memcpy` copies
abstract bytes (`Red.memcpy`), so one byte of a pointer object holding a
pointer's fragments, copied into an `unsigned char`, is that pointer's
fragment, not an integer byte. The tests pin its integer value, while
the pointee lives and after, to `Mem.intByte` through `Mem.fragAddr`,
with `Mem.RevealDead` and `Mem.DeadAddr` for a dead pointee that has no
address (C2 of #267's indeterminate-read fix,
docs/design/CHOICE-ORACLE.md, section 9). In C17 the copied character keeps its value (6.2.6.1p4, 7.24.1p3,
7.24.2.1p2), and on the pinned target, where a pointer value has one
representation, an earlier read of the same byte saw the same value, so
the comparison of the two is defined and gives 1.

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
  `0x34`, with the read of `saved` as its footprint, and nothing else,
  and changes nothing;
* `lost_frag_use`: on that value the promotion to `int` gives `0x34`,
  and the comparison with `before`'s `0x34` gives 1;
* `bnd_read_copied`, `bnd_read_only`, `bnd_read_other`: with `saved`
  shared after the scope exit, an environment read of it (`Mem.ReadOK`)
  gives the copied `0x34` and rejects `0x35`;
* `snap_unplaced_any`: the known gap until C2's second PR (C2b):
  `Mem.SnapOK` may give a shared byte holding the fragment of a pointer
  to an object that died with no address any value;
* `own_bytes_dead` (`c17-144`): a character read of `p`'s own byte once
  `local` is dead gives `0x34`, and nothing else;
* `own_unplaced_reads`, `own_unplaced_every`, `own_unplaced_stable`
  (`c17-144`, `c17-145`): the same read when the dead pointee never had
  an address records one (`Mem.RevealDead.fresh`, `Mem.DeadAddr`) and
  gives that address's byte; a later read gives the same byte;
* `own_copy_dead` (`c17-144`, `c17-145`): a copy of `p`'s byte into
  `saved` made once `local` is dead keeps the dead fragment, and the
  read of `saved` gives `0x34`, and nothing else;
* `wide_dead`, `float_dead`, `double_dead`: with an `unsigned`, a
  `float` or a `double` as the copy's destination, copied while `local`
  lives (`copy_wide`, `copy_dbl`), its load once `local` is dead gives
  the value of its bytes, and nothing else;
* `bool_dead`: with a `_Bool flag` holding a copy of `p`'s byte 7 (0,
  `copy_bool`), the load of `flag` once `local` is dead gives 0, and
  nothing else; `bool_dead_invalid` (issue #633, item 6): with byte 0
  (`0x34`) copied instead, the load has no step.

The boundary fixture `bndDead` is built, not derived through
`Mem.Share`.
-/

namespace VerifiedCC.C.SemTestsLostFrag

open LeanCFrontend LeanCFrontend.Ast
open VerifiedCC.C.SemTests VerifiedCC.C.SemTestsR1 VerifiedCC.C.SemTestsMemcpy

/-- A live object of declared type `ty`, `n` bytes and alignment `al`,
holding `bytes`. -/
def objN (ty : DeclTy) (n al : Nat) (bytes : Nat → AByte) : Block :=
  { size := n, align := al, contents := bytes, alive := true, addr := none, exposed := false, born := 0,
    died := none, kind := .object true, owner := .unit, ty }

/-- `p`: an `int *` holding the eight fragments of `&local`. -/
def pBlk : Block := objN (fixTy (fxPtr (fxQ .int))) 8 8 fun j => if j < 8 then .frag (.blk 2 0 .whole) j else .undef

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
def qBlk : Block := objN (fixTy (fxPtr (fxQ .uchar))) 8 8 fun j => if j < 8 then .frag (.blk 0 0 .whole) j else .undef

/-- The memory before the `q[0]` read of `before = q[0]`. -/
def lfMem0 : Mem :=
  { blocks := fun b => if b = 0 then some pBlk else if b = 1 then some savedBlk
      else if b = 2 then some localBlk0 else if b = 3 then some qBlk else none,
    next := 4, clock := 4, retMasks := [], handoffViews := [], vaSlots := fun _ _ => none, ambRep := id, vaLive := fun _ _ => false }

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

/-- `lfPl` is a consistent (`Mem.Consistent`) and bounded
(`Mem.Bounded`) placement of the memory before the read. -/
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
def loadR : RExpr := .op (.conv .lvalue savedL false false []) ucQT [.loc (.blk 1 0 .whole) []]

/-- An access resolved through a block pointer is in that block, at that
offset. -/
theorem resolve_blk {m : Mem} {b off n al b' off'} (h : Mem.Resolve m (.blk b off .whole) n al b' off') :
    b' = b ∧ off' = off := by
  cases h; exact ⟨rfl, rfl⟩

/-- A character read of a fragment of `&local`, with `local` (block 2)
alive and placed at `0x1234`, gives `0x34`, and the memory with
`local` exposed. -/
theorem decode_live (m : Mem) (blk : Block) (hb : m.blocks 2 = some blk) (hal : blk.alive = true)
    (ha : blk.addr = some 0x1234) (m' : Mem) (v : Val)
    (h : Mem.Decode m (.int 1 false) [.frag (.blk 2 0 .whole) 0] m' v) :
    v = .int 0x34 ∧ m' = m.update 2 { blk with exposed := true } := by
  have hm' : ∀ m₁, Mem.ExposeFrags m [.frag (.blk 2 0 .whole) 0] m₁ → m₁ = m.update 2 { blk with exposed := true } := by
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
  have hi : (m.update 2 { blk with exposed := true }).intBytes [.frag (.blk 2 0 .whole) 0] = some [0x34] := by
    simp [Mem.intBytes, Mem.intByte, Mem.norm, Mem.update, Mem.fragAddr, hal, ha, bytesOfInt]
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
  .op (.conv .lvalue qElemL false false []) ucQT [.loc (.blk 0 0 .whole) [⟨false, 3, 0, 8, false, false, false, .plain⟩]]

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
  have hd : Mem.Decode lfMem0 (.int 1 false) [.frag (.blk 2 0 .whole) 0] lfMem (.int 0x34) :=
    .int (ints := [0x34]) (.fragLive (i := 0) ⟨localBlk0, rfl, rfl⟩
      (.blk (blk := localBlk0) rfl .whole (by decide) (.mk (.known rfl rfl rfl) rfl)) .nil) (by decide +kernel)
  refine ⟨⟨_, .load rfl rfl (.ofLoadSet (.mk (.blk rfl rfl .whole rfl (by decide) (aligned_one _ _)) rfl hd) rfl
      (by first | decide | simp_all | simp [*]))
    (noClash _ _ (by simp))⟩, ?_⟩
  intro r m' h
  cases h with
  | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
  | load _ hc hl _ =>
    simp [accessOf, chunkOf, alignOf, ucQT, qElemL] at hc
    obtain ⟨rfl, rfl⟩ := hc
    rcases hl.load_or_pick with hl | ⟨blk, _, hbk, hu, hl⟩ | ⟨_, _, hw, -⟩
    rotate_right
    · exact absurd hw (by decide)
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
    Red ctxA (mcR (.blk 1 0 .whole) (.blk 0 0 .whole) 1 [] [qTouch]) lfMem
        (.val (.ptr (.blk 1 0 .whole)) qSettled) lfCopied ∧
      ∀ r m', Red ctxA (mcR (.blk 1 0 .whole) (.blk 0 0 .whole) 1 [] [qTouch]) lfMem r m' →
        r = .val (.ptr (.blk 1 0 .whole)) qSettled ∧
        (m'.blocks 1).map (·.contents 0) = some (.frag (.blk 2 0 .whole) 0) := by
  refine ⟨.memcpy noConflict_q (by decide) (.blk rfl rfl .whole rfl (by decide) (aligned_one _ _))
      (.blk rfl rfl .whole rfl (by decide) (aligned_one _ _)) rfl (by writable_bytes) rfl (.inl (by decide)), ?_⟩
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
  have hd : Mem.Decode lfCopied (.int 1 false) [.frag (.blk 2 0 .whole) 0]
      (lfCopied.update 2 { localBlk with exposed := true }) (.int 0x34) :=
    .int (ints := [0x34]) (.fragLive (i := 0) ⟨localBlk, rfl, rfl⟩
      (.blk (blk := localBlk) rfl .whole (by decide) (.mk (.known rfl rfl rfl) rfl)) .nil) (by decide +kernel)
  have hl : Mem.Load lfCopied (.int 1 false) 1 (.blk 1 0 .whole) 1 0
      (lfCopied.update 2 { localBlk with exposed := true }) (.int 0x34) :=
    .mk (.blk rfl rfl .whole rfl (by decide) (aligned_one _ _)) rfl hd
  refine ⟨⟨_, .load (c := .int 1 false) (al := 1) rfl rfl (.ofLoad hl (by simp)) (noClash _ _ (by simp))⟩, ?_⟩
  intro r m' h
  cases h with
  | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
  | load _ hc hl _ =>
    simp [accessOf, chunkOf, alignOf, ucQT, savedL] at hc
    obtain ⟨rfl, rfl⟩ := hc
    rcases hl.load_or_pick with hl | ⟨blk, _, hbk, hu, hl⟩ | ⟨_, _, hw, -⟩
    rotate_right
    · exact absurd hw (by decide)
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
      (lfDead.blocks 1).map (·.contents 0) = some (.frag (.blk 2 0 .whole) 0) := by
  refine ⟨.nullEnd, fun e s' h => ?_, ?_⟩
  · cases h <;> first | exact ⟨rfl, rfl⟩ | contradiction | simp_all
  · simp [lfDead, innerBlocks, lfCopied, lfMem, lfMem0, Mem.freeAll, Mem.free, Mem.update, Mem.setBytes,
      Mem.getBytes, pBlk, qBlk, savedBlk, localBlk, localBlk0, objN]

/-! ### Reading `local`'s fragments once `local` is dead

Once `local` (block 2) is dead and has an address, a read of its
fragments as integer bytes reveals nothing (`Mem.RevealDead.known`) and
gives the bytes of that address (`Mem.intByte`, `Mem.fragAddr`). -/

theorem notLive_dead {m : Mem} {blk : Block} (hb : m.blocks 2 = some blk) (hal : blk.alive = false) :
    ¬ Mem.LivePtr m (m.norm (.blk 2 0 .whole)) := by
  rintro ⟨blk', hb', hal'⟩
  rw [hb] at hb'; cases hb'; simp [hal] at hal'

theorem exposeFrags_ints {m m' : Mem} : ∀ {bs : List AByte}, (∀ x ∈ bs, ∃ v, x = .int v) →
    Mem.ExposeFrags m bs m' → m' = m
  | [], _, h => by cases h; rfl
  | x :: bs, hx, h => by
    obtain ⟨v, rfl⟩ := hx x (by simp)
    cases h with
    | other _ h => exact exposeFrags_ints (fun y hy => hx y (by simp [hy])) h

theorem exposeFrags_ints_mk (m : Mem) : ∀ {bs : List AByte}, (∀ x ∈ bs, ∃ v, x = .int v) →
    Mem.ExposeFrags m bs m
  | [], _ => .nil
  | x :: bs, hx => by
    obtain ⟨v, rfl⟩ := hx x (by simp)
    exact .other (by intro p i h; cases h) (exposeFrags_ints_mk m (fun y hy => hx y (by simp [hy])))

/-- Exposing `local`'s fragment `i`, then integer bytes, once `local` is
dead and placed, changes nothing. -/
theorem exposeFrags_dead {m m' : Mem} {blk : Block} {a i : Nat} {bs : List AByte}
    (hb : m.blocks 2 = some blk) (hal : blk.alive = false) (ha : blk.addr = some a)
    (hbs : ∀ x ∈ bs, ∃ v, x = .int v) (h : Mem.ExposeFrags m (.frag (.blk 2 0 .whole) i :: bs) m') : m' = m := by
  cases h with
  | fragLive hl _ _ => exact absurd hl (notLive_dead hb hal)
  | fragDead _ hd h =>
    change Mem.RevealDead m (.blk 2 0 .whole) _ at hd
    cases hd with
    | known => exact exposeFrags_ints hbs h
    | fresh hb' _ hn _ => rw [hb] at hb'; cases hb'; rw [ha] at hn; cases hn
    | none hb' => rw [hb] at hb'; cases hb'
    | other hne => exact absurd rfl (hne _ _)
  | other hne _ => exact absurd rfl (hne _ _)

theorem exposeFrags_dead_mk {m : Mem} {blk : Block} {a i : Nat} {bs : List AByte}
    (hb : m.blocks 2 = some blk) (hal : blk.alive = false) (ha : blk.addr = some a)
    (hbs : ∀ x ∈ bs, ∃ v, x = .int v) : Mem.ExposeFrags m (.frag (.blk 2 0 .whole) i :: bs) m :=
  .fragDead (notLive_dead hb hal) (.known hb hal ha) (exposeFrags_ints_mk m hbs)

/-- Three integer bytes. -/
theorem zeros3 : ∀ x ∈ ([.int 0, .int 0, .int 0] : List AByte), ∃ v, x = .int v :=
  fun _ hx => ⟨0, List.eq_of_mem_replicate (n := 3) hx⟩

/-- A character read of `local`'s fragment 0, once `local` is dead and
placed at `0x1234`, gives `0x34`, and changes nothing. -/
theorem decode_dead (m : Mem) (blk : Block) (hb : m.blocks 2 = some blk) (hal : blk.alive = false)
    (ha : blk.addr = some 0x1234) (m' : Mem) (v : Val)
    (h : Mem.Decode m (.int 1 false) [.frag (.blk 2 0 .whole) 0] m' v) : v = .int 0x34 ∧ m' = m := by
  have hi : m.intBytes [.frag (.blk 2 0 .whole) 0] = some [0x34] := by
    simp [Mem.intBytes, Mem.intByte, Mem.norm, Mem.fragAddr, hb, ha, bytesOfInt]
  cases h with
  | int he hi' =>
    obtain rfl := exposeFrags_dead (bs := []) hb hal ha (by simp) he
    rw [hi] at hi'; cases hi'; exact ⟨rfl, rfl⟩
  | indet _ _ he hi' =>
    obtain rfl := exposeFrags_dead (bs := []) hb hal ha (by simp) he
    rw [hi] at hi'; cases hi'

theorem decode_dead_mk (m : Mem) (blk : Block) (hb : m.blocks 2 = some blk) (hal : blk.alive = false)
    (ha : blk.addr = some 0x1234) : Mem.Decode m (.int 1 false) [.frag (.blk 2 0 .whole) 0] m (.int 0x34) :=
  .int (ints := [0x34]) (exposeFrags_dead_mk (i := 0) (bs := []) hb hal ha (by simp))
    (by simp [Mem.intBytes, Mem.intByte, Mem.norm, Mem.fragAddr, hb, ha, bytesOfInt])

/-- **Once `local` is dead**, the lvalue conversion of `saved` gives
`0x34`, the byte it gave while `local` lived (`lost_frag_live`), with the
read of `saved` as its footprint, and nothing else, and changes nothing:
the copied character keeps its value (C17 6.2.6.1p4, 7.24.1p3;
`Mem.intByte`, C2 of #267's indeterminate-read fix). -/
theorem lost_frag_dead :
    (∃ r, Red ctxA loadR lfDead r lfDead) ∧
      ∀ r m', Red ctxA loadR lfDead r m' → m' = lfDead ∧ r = .val (.int 0x34) [savedTouch] := by
  obtain ⟨dblk, hdb, hal, ha⟩ :
      ∃ blk, lfDead.blocks 2 = some blk ∧ blk.alive = false ∧ blk.addr = some 0x1234 := ⟨_, rfl, rfl, rfl⟩
  have hl : Mem.Load lfDead (.int 1 false) 1 (.blk 1 0 .whole) 1 0 lfDead (.int 0x34) :=
    .mk (.blk rfl rfl .whole rfl (by decide) (aligned_one _ _)) rfl (decode_dead_mk lfDead dblk hdb hal ha)
  refine ⟨⟨_, .load (c := .int 1 false) (al := 1) rfl rfl (.ofLoad hl (by simp)) (noClash _ _ (by simp))⟩, ?_⟩
  intro r m' h
  cases h with
  | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
  | load _ hc hl _ =>
    simp [accessOf, chunkOf, alignOf, ucQT, savedL] at hc
    obtain ⟨rfl, rfl⟩ := hc
    rcases hl.load_or_pick with hl | ⟨blk, _, hbk, hu, hl⟩ | ⟨_, _, hw, -⟩
    rotate_right
    · exact absurd hw (by decide)
    rotate_left
    · exfalso
      obtain ⟨hr, -, -⟩ := hl
      obtain ⟨rfl, rfl⟩ := resolve_blk hr
      cases hbk
      first | (revert hu; decide) | simp_all | (simp [*] at hu)
    obtain ⟨hr, hb, hd'⟩ := hl
    obtain ⟨rfl, rfl⟩ := resolve_blk hr
    cases hb
    obtain ⟨rfl, rfl⟩ := decode_dead lfDead dblk hdb hal ha _ _ hd'
    exact ⟨rfl, rfl⟩
  | _ => first | contradiction | simp_all

/-- A touch like that of a later read of `before` (block 4: `before` is not
in the fixture; only the comparison redex sees it). -/
def beforeTouch : Touch := ⟨false, 4, 0, 1, false, false, false, .plain⟩

/-- Two operands that only read do not conflict. -/
theorem noConflict_reads : NoConflict [[savedTouch], [beforeTouch]] := by
  rintro (_ | _ | i) (_ | _ | j) a b hne hi hj ⟨x, hx, y, hy, hc⟩ <;>
    simp_all [savedTouch, beforeTouch] <;> subst hi <;> subst hj <;> simp_all

/-- **The use**: on the value the lvalue conversion of `saved` gives once
`local` is dead (`lost_frag_dead`: `0x34`, with the read of `saved` as
its footprint), the promotion to `int` gives `0x34`, and the comparison
with `before`'s `0x34`, supplied as an evaluated operand (this pins the
promotion and comparison, not the storing or reload of `before`), gives 1, as C17 gives on the pinned
target, where a pointer value has one representation (6.2.6.1p4,
7.24.1p3). -/
theorem lost_frag_use (fe : Bool) (a b : Ast.Expr) :
    Red ctxA (.op (.conv .intPromotion savedE false fe []) intTy [.val (.int 0x34) [savedTouch]]) lfDead
        (.val (.int 0x34) [savedTouch]) lfDead ∧
      Red ctxA (.op (.cmp .eq (.signed 32) a b false) intTy
        [.val (.int 0x34) [savedTouch], .val (.int 0x34) [beforeTouch]]) lfDead
        (.val (.int 1) [savedTouch, beforeTouch]) lfDead := by
  refine ⟨?_, ?_⟩
  · have h := Red.conv (X := ctxA) (k := .intPromotion) (e := savedE) (cst := false) (fe := fe) (rp := []) (ty := intTy)
      (fp := [savedTouch]) (m := lfDead) (Conv.int (v := 0x34) (k₂ := .int) (.inl rfl) rfl rfl)
    have e : convInt ctxA.L.target .int 0x34 = 0x34 := by decide +kernel
    rw [e] at h; exact h
  · have h := Red.cmpInt (X := ctxA) (o := .eq) (k := .signed 32) (a := a) (b := b) (fe := false) (ty := intTy)
      (x := 0x34) (y := 0x34) (f₁ := [savedTouch]) (f₂ := [beforeTouch]) (m := lfDead) rfl noConflict_reads
    simpa [cmpNum] using h

/-! ### The environment boundary (`c17-143`)

After the scope exit, the program passes `&saved` to a foreign function
(so `saved` is shared, here placed at `0x1010`). The environment's read
of `saved` (`Mem.ReadOK`) gives the copied `0x34` and no other byte
(`Mem.ExposeFrags` takes `Mem.RevealDead.known`, then `Mem.intByte`). -/

/-- `saved` after the copy, placed, exposed and shared, as `Mem.Share`
leaves it when `&saved` is passed out. -/
def savedShared : Block :=
  { objN (fixTy (fxQ .uchar)) 1 1 (fun j => if j = 0 then .frag (.blk 2 0 .whole) 0 else .int 0) with
    addr := some 0x1010, exposed := true, shared := true }

/-- `lfDead` with `saved` shared. -/
def bndDead : Mem := { lfDead with blocks := fun b => if b = 1 then some savedShared else lfDead.blocks b }

/-- **An environment read of `saved` gives the copied byte**: `0x34` is
accepted (`bnd_read_copied`), and any read gives `0x34`
(`bnd_read_only`), so `0x35` is rejected (`bnd_read_other`). -/
theorem bnd_read_copied : Mem.ReadOK bndDead 0x1010 0x34 bndDead := by
  obtain ⟨dblk, hdb, hal, ha⟩ :
      ∃ blk, bndDead.blocks 2 = some blk ∧ blk.alive = false ∧ blk.addr = some 0x1234 := ⟨_, rfl, rfl, rfl⟩
  refine ⟨1, savedShared, 0x1010, bndDead, ⟨rfl, rfl, rfl, rfl, rfl, by decide, by decide⟩,
    exposeFrags_dead_mk (i := 0) (bs := []) hdb hal ha (by simp), .inl (by decide +kernel), .done ?_⟩
  rintro b blk ⟨⟨blk', hb', ha⟩, -⟩ hb
  rcases b with _ | _ | _ | _ | b <;>
    simp [bndDead, lfDead, innerBlocks, lfCopied, lfMem, lfMem0, Mem.freeAll, Mem.free, Mem.update,
      savedShared] at hb' hb ha ⊢ <;> subst hb' <;> subst hb <;> simp_all

theorem bnd_read_only (v : BitVec 8) (m' : Mem) (h : Mem.ReadOK bndDead 0x1010 v m') : v = 0x34 := by
  obtain ⟨b, blk, base, m₁, ⟨hb, hal, -, hsh, hadr, -, h2⟩, he, hv, -⟩ := h
  have hb1 : b = 1 := by
    rcases b with _ | _ | _ | _ | b <;>
      simp [bndDead, lfDead, innerBlocks, lfCopied, lfMem, lfMem0, Mem.freeAll, Mem.free, Mem.update] at hb <;>
      subst hb <;> simp_all
  subst hb1
  simp only [bndDead, ↓reduceIte, Option.some.injEq] at hb; subst hb
  simp only [savedShared, Option.some.injEq] at hadr; subst hadr
  have ha : (0x1010 : Nat) = 0x1010 := rfl
  obtain ⟨dblk, hdb, hal', ha⟩ :
      ∃ blk, bndDead.blocks 2 = some blk ∧ blk.alive = false ∧ blk.addr = some 0x1234 := ⟨_, rfl, rfl, rfl⟩
  have hc : savedShared.contents (0x1010 - 0x1010) = .frag (.blk 2 0 .whole) 0 := rfl
  rw [hc] at he hv
  obtain rfl := exposeFrags_dead (bs := []) hdb hal' ha (by simp) he
  have hi : bndDead.intByte (.frag (.blk 2 0 .whole) 0) = some 0x34 := by decide +kernel
  rw [hi] at hv
  simp at hv; exact hv.symm

theorem bnd_read_other : ¬ ∃ m', Mem.ReadOK bndDead 0x1010 0x35 m' :=
  fun ⟨_, h⟩ => absurd (bnd_read_only _ _ h) (by decide)

/-! ### The interim at a return's snapshot (`c17-143`, until C2b)

A return's snapshot (`Mem.SnapOK`) reveals nothing, so a shared byte
holding the fragment of a pointer to an object that died before any
address was revealed for it may be any byte there: `Mem.intByte` has no
address to take it from. This is the known gap between the two PRs of
the indeterminate-read fix's C2 that docs/C-SEMANTICS.md records under
`c17-143`; the second PR (C2b) closes it. The test checks the raw
predicate: if C2b changes `SnapOK`, it fails; if C2b instead reveals in
`Step.retOut` before `SnapOK`, C2b must replace it with a return-level
assertion. -/

/-- `bndDead` with `local` never placed (its block as `bndDead` has it,
death timestamp included, with no address and not exposed, as a block
no read ever placed is). -/
def bndDeadU : Mem :=
  { bndDead with blocks := fun b =>
      if b = 2 then (bndDead.blocks 2).map ({ · with addr := none, exposed := false })
      else bndDead.blocks b }

/-- **The interim**: a snapshot of `bndDeadU` may give `saved` any byte. -/
theorem snap_unplaced_any (v : BitVec 8) : bndDeadU.SnapOK (fun a => if a = 0x1010 then some v else none) := by
  rintro a b blk base ⟨hb, hal, -, hsh, hadr, h1, h2⟩
  have hb1 : b = 1 := by
    rcases b with _ | _ | _ | _ | b <;>
      simp [bndDeadU, bndDead, lfDead, innerBlocks, lfCopied, lfMem, lfMem0, Mem.freeAll, Mem.free,
        Mem.update] at hb <;>
      subst hb <;> simp_all
  subst hb1
  simp only [bndDeadU, bndDead, ↓reduceIte] at hb
  simp (config := { decide := true }) only [↓reduceIte, Option.some.injEq] at hb
  subst hb
  simp only [savedShared, Option.some.injEq] at hadr; subst hadr
  have ha : a = 0x1010 := by simp [savedShared, objN] at h2; omega
  subst ha
  refine ⟨v, by simp, fun w hw => ?_⟩
  have : bndDeadU.intByte (savedShared.contents (0x1010 - 0x1010)) = none := by decide +kernel
  rw [this] at hw; cases hw

/-! ### A byte of a live pointer in shared memory (`c17-1137-2`, the live case of `c17-143`)

`int x = 0; int *p = &x; __builtin_memcpy(&saved, &p, 1); host(&saved);`
with `x` still live: C17 gives `saved` the determinate first byte of
`&x`'s representation (6.2.6.1p4, 7.24.1p3). A lone byte is no whole
pointer, so nothing makes `x` reachable (`Mem.Reachable`'s `WordReach`
needs eight bytes in order), and a block no read placed has no address.
`saved` is shared and placed; `x` (block 2) is live with no address. The
shared view masks the byte, so an external precondition that asks for
it is false (a call goes `wrong` by `Step.callPreUB`), and a return's
snapshot may give it any byte. -/

/-- `saved`, shared and placed at `0x1010`, holding the first fragment of
`&x`, and `x` (block 2) live, never placed nor exposed. -/
def liveU : Mem :=
  { blocks := fun b => if b = 1 then some savedShared else if b = 2 then some (objN fxInt 4 4 fun _ => .int 0)
      else none,
    next := 3, clock := 3, retMasks := [], handoffViews := [], vaSlots := fun _ _ => none, ambRep := id, vaLive := fun _ _ => false }

/-- `x` is live, unplaced, unshared and unexposed, `saved` is a live
shared object at `0x1010`, and `x` is
unreachable by the environment from the call's root `&saved`: the lone
byte in the shared `saved` does not reach it. -/
theorem live_unreachable : liveU.isAlive 2 ∧
    (liveU.blocks 2).map (fun b => (b.addr, b.shared, b.exposed)) = some (none, false, false) ∧
    liveU.SharedAt 0x1010 1 savedShared 0x1010 ∧ ¬ liveU.Reachable [.ptr (.blk 1 0 .whole)] 2 := by
  refine ⟨⟨_, rfl, rfl⟩, rfl, ⟨rfl, rfl, rfl, rfl, rfl, by decide, by decide⟩, ?_⟩
  rintro ⟨-, ⟨blk, hb, he⟩ | ⟨v, hv, hr⟩ | ⟨b', blk', i, hb', -, -, hi, -⟩⟩
  · simp [liveU, objN] at hb; subst hb; simp at he
  · simp only [List.mem_singleton] at hv; subst hv
    rcases hr with ⟨o, h⟩ | ⟨b₁, b₂, i, h, -⟩ <;> simp [Mem.norm] at h
  · rcases b' with _ | _ | _ | b' <;> simp [liveU, savedShared, objN] at hb' <;> subst hb' <;> simp at hi

/-- **The shared view masks the byte**: no value at `saved`'s address. -/
theorem live_view_masked : ¬ ∃ v, (Mem.sharedView liveU).byte 0x1010 v := by
  rintro ⟨v, b, blk, base, ⟨hb, -, -, -, hadr, h1, h2⟩, hv⟩
  rcases b with _ | _ | _ | b <;> simp [liveU, objN] at hb <;> subst hb
  · simp [savedShared] at hadr; subst hadr
    have ha : (0x1010 : Nat) = 0x1010 := rfl
    have hc : savedShared.contents (0x1010 - 0x1010) = .frag (.blk 2 0 .whole) 0 := rfl
    rw [hc] at hv
    have : liveU.intByte (.frag (.blk 2 0 .whole) 0) = none := by decide +kernel
    rw [this] at hv; cases hv
  · simp at hadr

/-- **The snapshot may give the byte any value**. -/
theorem live_snap_any (v : BitVec 8) : liveU.SnapOK (fun a => if a = 0x1010 then some v else none) := by
  rintro a b blk base ⟨hb, -, -, -, hadr, h1, h2⟩
  rcases b with _ | _ | _ | b <;> simp [liveU, objN] at hb <;> subst hb
  · simp only [savedShared, Option.some.injEq] at hadr; subst hadr
    have ha : a = 0x1010 := by simp [savedShared, objN] at h2; omega
    subst ha
    refine ⟨v, by simp, fun w hw => ?_⟩
    have : liveU.intByte (savedShared.contents (0x1010 - 0x1010)) = none := by decide +kernel
    rw [this] at hw; cases hw
  · simp at hadr

/-- `saved` as an eight-byte shared object (`static unsigned char
saved[8]`, the memcpy of one byte into it), so that a candidate word
exists: its first byte is `&x`'s first fragment, the other seven its
zero initialisation (C17 6.7.9p10). -/
def saved8 : Block :=
  { objN (fixTy (fxArr (fxQ .uchar) 8)) 8 1 (fun j => if j = 0 then .frag (.blk 2 0 .whole) 0 else .int 0) with
    addr := some 0x1010, exposed := true, shared := true }

/-- `liveU` with the eight-byte `saved`. -/
def liveU8 : Mem := { liveU with blocks := fun b => if b = 1 then some saved8 else liveU.blocks b }

/-- **A word beginning with the lone fragment is no pointer**: the one
eight-byte window of `saved` is a candidate (`i + 8 ≤ size`), and
`WordReach` refuses it, so `x` stays unreachable. -/
theorem live_word_unreachable : ¬ liveU8.WordReach (Mem.getBytes saved8 0 8) 2 ∧
    ¬ liveU8.Reachable [.ptr (.blk 1 0 .whole)] 2 := by
  have hw : ∀ i, i + 8 ≤ 8 → ¬ liveU8.WordReach (Mem.getBytes saved8 i 8) 2 := by
    rintro i hi ⟨p, hp, -⟩
    have : i = 0 := by omega
    subst this
    have hn : Mem.wholePtr (Mem.getBytes saved8 0 8) = none := by decide +kernel
    rw [hn] at hp; cases hp
  refine ⟨hw 0 (by omega), ?_⟩
  rintro ⟨-, ⟨blk, hb, he⟩ | ⟨v, hv, hr⟩ | ⟨b', blk', i, hb', -, -, hi, hr⟩⟩
  · simp [liveU8, liveU, objN] at hb; subst hb; simp at he
  · simp only [List.mem_singleton] at hv; subst hv
    rcases hr with ⟨o, h⟩ | ⟨b₁, b₂, i, h, -⟩ <;> simp [Mem.norm] at h
  · rcases b' with _ | _ | _ | b' <;> simp [liveU8, liveU, objN] at hb' <;> subst hb'
    · exact hw i (by simpa [saved8, objN] using hi) hr
    · simp at hi

/-! ### The pointer object's own bytes (`c17-144`)

`static int *p; unsigned char *q = (unsigned char *)&p; { int x; p = &x; }
return q[0] <= 255;` (`UCHAR_MAX` is 255 on the pinned target): once `x` is dead, `p`'s value is indeterminate
(6.2.4p2), and a character read of one of its bytes gives an unspecified
byte (6.2.6.1p4, p5; `unsigned char` has no trap representation), so C17
returns 1. Here the read gives the byte of `x`'s address, one of the
bytes C17 allows, and the same one at every read (`c17-145`). In the
fixture, block 0 is `p`, holding the fragments of `&x`, and block 2 is
`x`, freed. -/

/-- The memory with `p` alive and `x` (block 2) dead, placed at `0x1234`,
never exposed (no read of `p`'s bytes came before). -/
def ownDead : Mem := lfMem0.free 2 localBlk0

/-- **The read of `q[0]`** once `x` is dead gives `0x34`, the byte of
`x`'s address, and nothing else, and changes nothing. -/
theorem own_bytes_dead :
    (∃ r, Red ctxA beforeR ownDead r ownDead) ∧
      ∀ r m', Red ctxA beforeR ownDead r m' → m' = ownDead ∧ ∃ fp, r = .val (.int 0x34) fp := by
  obtain ⟨dblk, hdb, hal, ha⟩ :
      ∃ blk, ownDead.blocks 2 = some blk ∧ blk.alive = false ∧ blk.addr = some 0x1234 := ⟨_, rfl, rfl, rfl⟩
  have hl : Mem.Load ownDead (.int 1 false) 1 (.blk 0 0 .whole) 0 0 ownDead (.int 0x34) :=
    .mk (.blk rfl rfl .whole rfl (by decide) (aligned_one _ _)) rfl (decode_dead_mk ownDead dblk hdb hal ha)
  refine ⟨⟨_, .load (c := .int 1 false) (al := 1) rfl rfl (.ofLoad hl (by simp)) (noClash _ _ (by simp))⟩, ?_⟩
  intro r m' h
  cases h with
  | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
  | load _ hc hl _ =>
    simp [accessOf, chunkOf, alignOf, ucQT, qElemL] at hc
    obtain ⟨rfl, rfl⟩ := hc
    rcases hl.load_or_pick with hl | ⟨blk, _, hbk, hu, hl⟩ | ⟨_, _, hw, -⟩
    rotate_right
    · exact absurd hw (by decide)
    rotate_left
    · exfalso
      obtain ⟨hr, -, -⟩ := hl
      obtain ⟨rfl, rfl⟩ := resolve_blk hr
      cases hbk
      first | (revert hu; decide) | simp_all | (simp [*] at hu)
    obtain ⟨hr, hb, hd'⟩ := hl
    obtain ⟨rfl, rfl⟩ := resolve_blk hr
    cases hb
    obtain ⟨rfl, rfl⟩ := decode_dead ownDead dblk hdb hal ha _ _ hd'
    exact ⟨rfl, _, rfl⟩
  | _ => first | contradiction | simp_all

/-- `x`, never placed. -/
def localBlkU : Block := objN fxInt 4 4 fun _ => .int 0

/-- The memory before `x`'s death, `x` never placed. -/
def lfMem0U : Mem := lfMem0.update 2 localBlkU

/-- The memory with `p` alive and `x` dead, `x` never placed. -/
def ownDeadU : Mem := lfMem0U.free 2 localBlkU

/-- `x` once dead in `ownDeadU`. -/
def deadU : Block := { localBlkU with alive := false, died := some 4 }

theorem ownDeadU_blocks2 : ownDeadU.blocks 2 = some deadU := rfl

/-- `lfPl` places `ownDeadU` too, `x` at `0x1234`. -/
theorem ownU_consistent : Mem.Consistent ownDeadU lfPl ∧ Mem.Bounded ownDeadU lfPl := by
  refine ⟨⟨?_, ?_, by simp [ownDeadU, lfMem0U, lfMem0, Mem.free, Mem.update]⟩, ?_⟩
  · intro b blk h
    rcases b with _ | _ | _ | _ | b <;>
      simp [ownDeadU, lfMem0U, lfMem0, Mem.free, Mem.update, lfPl, pBlk, savedBlk, localBlkU, qBlk, objN] at h ⊢ <;>
      subst h <;> simp [Block.Fits, Mem.addrBound]
  · intro b b' blk blk' hne h h' _ _
    rcases b with _ | _ | _ | _ | b <;> rcases b' with _ | _ | _ | _ | b' <;>
      simp [ownDeadU, lfMem0U, lfMem0, Mem.free, Mem.update, lfPl, pBlk, savedBlk, localBlkU, qBlk, objN] at h h' hne ⊢ <;>
      subst h <;> subst h' <;> simp
  · intro b blk h
    rcases b with _ | _ | _ | _ | b <;>
      simp [ownDeadU, lfMem0U, lfMem0, Mem.free, Mem.update, lfPl, pBlk, savedBlk, localBlkU, qBlk, objN] at h ⊢ <;>
      subst h <;> simp [Mem.addrBound]

theorem ownU_deadAddr : Mem.DeadAddr ownDeadU 2 deadU 0x1234 :=
  ⟨by decide, by decide, by simp [deadU, localBlkU, objN, Mem.addrBound],
    lfPl, Mem.placement_of_bounded ownU_consistent.1 ownU_consistent.2, rfl⟩

/-- `ownDeadU` with `saved` (block 1) placed at `0x1010`. -/
def ownDeadUS : Mem := ownDeadU.update 1 { savedBlk with addr := some 0x1010 }

/-- **A dead block's address avoids the objects alive with it**: `x`,
dead, was alive at the same time as `saved`, so `Mem.DeadAddr` (through
`Mem.Consistent`) gives it no address over `saved`'s. -/
theorem deadAddr_avoids_live : ¬ Mem.DeadAddr ownDeadUS 2 deadU 0x1010 := by
  rintro ⟨-, -, -, pl, ⟨⟨hc1, hc2, -⟩, -⟩, hpl⟩
  have h1 := (hc1 1 _ rfl).2.2.2 0x1010 rfl
  have h := hc2 2 1 deadU _ (by decide) rfl rfl
    (by simp [Mem.lifetimesOverlap, savedBlk, objN]) (by simp [Mem.lifetimesOverlap, deadU, savedBlk, objN])
  simp [deadU, localBlkU, savedBlk, objN] at h
  omega

/-- `ownDeadU` once a read has placed `x` at `a`. -/
def ownPlaced (a : Nat) : Mem := ownDeadU.update 2 { deadU with addr := some a }

theorem ownPlaced_blocks2 (a : Nat) : (ownPlaced a).blocks 2 = some { deadU with addr := some a } := by
  simp [ownPlaced, Mem.update]

theorem ownPlaced_intBytes (a : Nat) :
    (ownPlaced a).intBytes [.frag (.blk 2 0 .whole) 0] = some [(bytesOfInt 8 a).getD 0 0] := by
  simp [Mem.intBytes, Mem.intByte, Mem.norm, Mem.fragAddr, ownPlaced_blocks2]

/-- The exposures of `x`'s fragment in `ownDeadU`: each records an
address for `x` (`Mem.RevealDead.fresh`, `Mem.DeadAddr`). -/
theorem ownU_expose (m₁ : Mem) (he : Mem.ExposeFrags ownDeadU [.frag (.blk 2 0 .whole) 0] m₁) :
    ∃ a, Mem.DeadAddr ownDeadU 2 deadU a ∧ m₁ = ownPlaced a := by
  cases he with
  | fragLive hl _ _ => exact absurd hl (notLive_dead ownDeadU_blocks2 rfl)
  | other hne _ => exact absurd rfl (hne _ _)
  | fragDead _ hd he =>
    change Mem.RevealDead ownDeadU (.blk 2 0 .whole) _ at hd
    cases hd with
    | known hb _ ha => rw [ownDeadU_blocks2] at hb; cases hb; cases ha
    | none hb => rw [ownDeadU_blocks2] at hb; cases hb
    | other hne => exact absurd rfl (hne _ _)
    | fresh hb _ _ hv => rw [ownDeadU_blocks2] at hb; cases hb; cases he; exact ⟨_, hv, rfl⟩

/-- **A pointee that had no address when it died** (`c17-144`): once `x`,
never placed, is dead, the read of `q[0]` records an address for it
(`Mem.RevealDead.fresh`, `Mem.DeadAddr`) and gives the low byte of that
address: at `0x1234`, `0x34`
(`own_unplaced_reads`). Every result is of this form
(`own_unplaced_every`), and, `x` now placed, a later read gives the
same byte and changes nothing (`own_unplaced_stable`). -/
theorem own_unplaced_reads : ∃ r, Red ctxA beforeR ownDeadU r (ownPlaced 0x1234) := by
  have hd : Mem.Decode ownDeadU (.int 1 false) [.frag (.blk 2 0 .whole) 0] (ownPlaced 0x1234) (.int 0x34) :=
    .int (ints := [0x34]) (.fragDead (i := 0) (notLive_dead ownDeadU_blocks2 rfl)
      (.fresh ownDeadU_blocks2 rfl rfl ownU_deadAddr) .nil)
      (by rw [ownPlaced_intBytes]; decide)
  have hl : Mem.Load ownDeadU (.int 1 false) 1 (.blk 0 0 .whole) 0 0 (ownPlaced 0x1234) (.int 0x34) :=
    .mk (.blk rfl rfl .whole rfl (by decide) (aligned_one _ _)) rfl hd
  exact ⟨_, .load (c := .int 1 false) (al := 1) rfl rfl (.ofLoad hl (by simp)) (noClash _ _ (by simp))⟩

theorem own_unplaced_every (r : RExpr) (m' : Mem) (h : Red ctxA beforeR ownDeadU r m') :
    ∃ a fp, Mem.DeadAddr ownDeadU 2 deadU a ∧ m' = ownPlaced a ∧
      r = .val (.int (intOfBytes false [(bytesOfInt 8 a).getD 0 0])) fp := by
  cases h with
  | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
  | load _ hc hl _ =>
    simp [accessOf, chunkOf, alignOf, ucQT, qElemL] at hc
    obtain ⟨rfl, rfl⟩ := hc
    rcases hl.load_or_pick with hl | ⟨blk, _, hbk, hu, hl⟩ | ⟨_, _, hw, -⟩
    rotate_right
    · exact absurd hw (by decide)
    rotate_left
    · exfalso
      obtain ⟨hr, -, -⟩ := hl
      obtain ⟨rfl, rfl⟩ := resolve_blk hr
      cases hbk
      first | (revert hu; decide) | simp_all | (simp [*] at hu)
    obtain ⟨hr, hb, hd'⟩ := hl
    obtain ⟨rfl, rfl⟩ := resolve_blk hr
    cases hb
    change Mem.Decode ownDeadU _ [.frag (.blk 2 0 .whole) 0] _ _ at hd'
    cases hd' with
    | int he hi' =>
      obtain ⟨a, hv, rfl⟩ := ownU_expose _ he
      rw [ownPlaced_intBytes] at hi'; cases hi'
      exact ⟨a, _, hv, rfl, rfl⟩
    | indet _ _ he hi' =>
      obtain ⟨a, -, rfl⟩ := ownU_expose _ he
      rw [ownPlaced_intBytes] at hi'; cases hi'
  | _ => first | contradiction | simp_all

theorem own_unplaced_stable (a : Nat) :
    (∃ r, Red ctxA beforeR (ownPlaced a) r (ownPlaced a)) ∧
      ∀ r m', Red ctxA beforeR (ownPlaced a) r m' →
        m' = ownPlaced a ∧ ∃ fp, r = .val (.int (intOfBytes false [(bytesOfInt 8 a).getD 0 0])) fp := by
  have hex : ∀ m₁, Mem.ExposeFrags (ownPlaced a) [.frag (.blk 2 0 .whole) 0] m₁ → m₁ = ownPlaced a :=
    fun m₁ he => exposeFrags_dead (bs := []) (ownPlaced_blocks2 a) rfl rfl (by simp) he
  have hd : Mem.Decode (ownPlaced a) (.int 1 false) [.frag (.blk 2 0 .whole) 0] (ownPlaced a)
      (.int (intOfBytes false [(bytesOfInt 8 a).getD 0 0])) :=
    .int (exposeFrags_dead_mk (i := 0) (bs := []) (ownPlaced_blocks2 a) rfl rfl (by simp)) (ownPlaced_intBytes a)
  have hl : Mem.Load (ownPlaced a) (.int 1 false) 1 (.blk 0 0 .whole) 0 0 (ownPlaced a)
      (.int (intOfBytes false [(bytesOfInt 8 a).getD 0 0])) :=
    .mk (.blk rfl rfl .whole rfl (by decide) (aligned_one _ _)) rfl hd
  refine ⟨⟨_, .load (c := .int 1 false) (al := 1) rfl rfl (.ofLoad hl (by simp)) (noClash _ _ (by simp))⟩, ?_⟩
  intro r m' h
  cases h with
  | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
  | load _ hc hl _ =>
    simp [accessOf, chunkOf, alignOf, ucQT, qElemL] at hc
    obtain ⟨rfl, rfl⟩ := hc
    rcases hl.load_or_pick with hl | ⟨blk, _, hbk, hu, hl⟩ | ⟨_, _, hw, -⟩
    rotate_right
    · exact absurd hw (by decide)
    rotate_left
    · exfalso
      obtain ⟨hr, -, -⟩ := hl
      obtain ⟨rfl, rfl⟩ := resolve_blk hr
      cases hbk
      first | (revert hu; decide) | simp_all | (simp [*] at hu)
    obtain ⟨hr, hb, hd'⟩ := hl
    obtain ⟨rfl, rfl⟩ := resolve_blk hr
    cases hb
    change Mem.Decode (ownPlaced a) _ [.frag (.blk 2 0 .whole) 0] _ _ at hd'
    cases hd' with
    | int he hi' =>
      obtain rfl := hex _ he; rw [ownPlaced_intBytes] at hi'; cases hi'; exact ⟨rfl, _, rfl⟩
    | indet _ _ he hi' => obtain rfl := hex _ he; rw [ownPlaced_intBytes] at hi'; cases hi'
  | _ => first | contradiction | simp_all

/-- The memory after `__builtin_memcpy(&saved, q, 1)` made once `x` is
dead: `saved` holds `p`'s fragment 0. -/
def ownCopied : Mem := ownDead.update 1 (Mem.setBytes savedBlk 0 (Mem.getBytes pBlk 0 1))

/-- **A copy made after death** (`c17-144`, `c17-145`):
`__builtin_memcpy(&saved, q, 1)` once `x` is dead has a step, every step
gives the destination with the read of `q` as its footprint, settled by
the call, and `ownCopied`, where `saved` holds `p`'s dead fragment; the
lvalue conversion of `saved` there gives `0x34`, the byte of `x`'s
address, and nothing else. In C17 the pointer's value is indeterminate
once `x` dies (6.2.4p2), and a character read of a byte of its
representation gives an unspecified byte (6.2.6.1p4, p5, the character
exception); on this repository's reading of DR 451's proposed response
the copy is indeterminate too and its reads may differ. The fixed byte
is one of those C17 allows, and that it is the same at every read is
more defined than that reading (`c17-145`). -/
theorem own_copy_dead :
    Red ctxA (mcR (.blk 1 0 .whole) (.blk 0 0 .whole) 1 [] [qTouch]) ownDead
        (.val (.ptr (.blk 1 0 .whole)) qSettled) ownCopied ∧
      (∀ r m', Red ctxA (mcR (.blk 1 0 .whole) (.blk 0 0 .whole) 1 [] [qTouch]) ownDead r m' →
        r = .val (.ptr (.blk 1 0 .whole)) qSettled ∧ m' = ownCopied) ∧
      (ownCopied.blocks 1).map (·.contents 0) = some (.frag (.blk 2 0 .whole) 0) ∧
      (∃ r, Red ctxA loadR ownCopied r ownCopied) ∧
      ∀ r m', Red ctxA loadR ownCopied r m' → m' = ownCopied ∧ ∃ fp, r = .val (.int 0x34) fp := by
  obtain ⟨dblk, hdb, hal, ha⟩ :
      ∃ blk, ownCopied.blocks 2 = some blk ∧ blk.alive = false ∧ blk.addr = some 0x1234 := ⟨_, rfl, rfl, rfl⟩
  have hl : Mem.Load ownCopied (.int 1 false) 1 (.blk 1 0 .whole) 1 0 ownCopied (.int 0x34) :=
    .mk (.blk rfl rfl .whole rfl (by decide) (aligned_one _ _)) rfl (decode_dead_mk ownCopied dblk hdb hal ha)
  refine ⟨.memcpy noConflict_q (by decide) (.blk rfl rfl .whole rfl (by decide) (aligned_one _ _))
      (.blk rfl rfl .whole rfl (by decide) (aligned_one _ _)) rfl (by writable_bytes) rfl (.inl (by decide)), ?_, ?_,
      ⟨_, .load (c := .int 1 false) (al := 1) rfl rfl (.ofLoad hl (by simp)) (noClash _ _ (by simp))⟩, ?_⟩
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
  · intro r m' h
    cases h with
    | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
    | load _ hc hl _ =>
      simp [accessOf, chunkOf, alignOf, ucQT, savedL] at hc
      obtain ⟨rfl, rfl⟩ := hc
      rcases hl.load_or_pick with hl | ⟨blk, _, hbk, hu, hl⟩ | ⟨_, _, hw, -⟩
      rotate_right
      · exact absurd hw (by decide)
      rotate_left
      · exfalso
        obtain ⟨hr, -, -⟩ := hl
        obtain ⟨rfl, rfl⟩ := resolve_blk hr
        cases hbk
        first | (revert hu; decide) | simp_all | (simp [*] at hu)
      obtain ⟨hr, hb, hd'⟩ := hl
      obtain ⟨rfl, rfl⟩ := resolve_blk hr
      cases hb
      obtain ⟨rfl, rfl⟩ := decode_dead ownCopied dblk hdb hal ha _ _ hd'
      exact ⟨rfl, _, rfl⟩
    | _ => first | contradiction | simp_all

/-! ### Wider, `_Bool` and floating loads of a copy (`c17-143`)

`unsigned u = 0; { int local = 0; int *p = &local; unsigned char *q =
(unsigned char *)&p; __builtin_memcpy(&u, q, 1); } return u != 0;`: in
C17 `u` holds the copied byte and three zero bytes, a value of
`unsigned` on the pinned target, whose `unsigned int` has no padding
bits (6.2.6.1p4, 6.2.6.2p1, 7.24.2.1p2). In the fixture block 1 is the
destination, in place of `saved`. The copy is made while `local` lives
(`copy_wide`, and so on, from `dstMem`), then the inner block's exit
ends `local`, `p` and `q` (`deadMem`), and the load decodes the dead
fragment as the byte of `local`'s address. -/

/-- The declared types of the copy's destinations. -/
def uintTy : DeclTy := fixTy (fxQ .uint)
def boolTy : DeclTy := fixTy (fxQ .bool)
def dblTy : DeclTy := fixTy (.mk (.float .double) {} none)

/-- A zero-filled object of declared type `ty`, `n` bytes and alignment `al`. -/
def zBlk (ty : DeclTy) (n al : Nat) : Block := objN ty n al fun _ => .int 0

/-- The memory before the copy, with `d` as block 1. -/
def dstMem (d : Block) : Mem := lfMem.update 1 d

/-- The memory after `__builtin_memcpy(d, (unsigned char *)&p + o, 1)`. -/
def copiedMem (d : Block) (o : Nat) : Mem := (dstMem d).update 1 (Mem.setBytes d 0 (Mem.getBytes pBlk o 1))

/-- The memory after the inner block's exit. -/
def deadMem (d : Block) (o : Nat) : Mem := (copiedMem d o).freeAll innerBlocks

theorem deadMem_local (d : Block) (o : Nat) :
    ∃ blk, (deadMem d o).blocks 2 = some blk ∧ blk.alive = false ∧ blk.addr = some 0x1234 :=
  ⟨_, rfl, rfl, rfl⟩

theorem deadMem_dst (d : Block) (o : Nat) :
    (deadMem d o).blocks 1 = some (Mem.setBytes d 0 (Mem.getBytes pBlk o 1)) := rfl

/-- The copy into a 4-byte `unsigned` (or `float`). -/
theorem copy_wide : Red ctxA (mcR (.blk 1 0 .whole) (.blk 0 0 .whole) 1 [] [qTouch]) (dstMem (zBlk uintTy 4 4))
    (.val (.ptr (.blk 1 0 .whole)) qSettled) (copiedMem (zBlk uintTy 4 4) 0) :=
  .memcpy noConflict_q (by decide) (.blk rfl rfl .whole rfl (by decide) (aligned_one _ _))
    (.blk rfl rfl .whole rfl (by decide) (aligned_one _ _)) rfl (by writable_bytes) rfl (.inl (by decide))

/-- The copy of `p`'s byte `o` into a 1-byte `_Bool`. -/
theorem copy_bool (o : Nat) (ho : o < 8) :
    Red ctxA (mcR (.blk 1 0 .whole) (.blk 0 o .whole) 1 [] [qTouch]) (dstMem (zBlk boolTy 1 1))
      (.val (.ptr (.blk 1 0 .whole)) qSettled) (copiedMem (zBlk boolTy 1 1) o) :=
  .memcpy noConflict_q (by decide) (.blk rfl rfl .whole rfl (by decide) (aligned_one _ _))
    (.blk rfl rfl .whole rfl (by simp [pBlk, objN]; omega) (aligned_one _ _)) rfl (by writable_bytes) rfl (.inl (by decide))

/-- The copy into an 8-byte `double`. -/
theorem copy_dbl : Red ctxA (mcR (.blk 1 0 .whole) (.blk 0 0 .whole) 1 [] [qTouch]) (dstMem (zBlk dblTy 8 8))
    (.val (.ptr (.blk 1 0 .whole)) qSettled) (copiedMem (zBlk dblTy 8 8) 0) :=
  .memcpy noConflict_q (by decide) (.blk rfl rfl .whole rfl (by decide) (aligned_one _ _))
    (.blk rfl rfl .whole rfl (by decide) (aligned_one _ _)) rfl (by writable_bytes) rfl (.inl (by decide))

/-- `unsigned int`. -/
def uintQT : QualType := .mk (.int .uint) {} none

/-- `u` as an lvalue. -/
def uL : Ast.Expr := .mk (.var (.local "u")) uintQT .lvalue default

/-- The lvalue conversion of `u`, its designator evaluated. -/
def wideR : RExpr := .op (.conv .lvalue uL false false []) uintQT [.loc (.blk 1 0 .whole) []]

theorem aligned_blk (m : Mem) (b : BlockId) (blk : Block) (off al : Nat) (hb : m.blocks b = some blk)
    (h₁ : al ∣ blk.align) (h₂ : al ∣ off) : Mem.Aligned m (.blk b off .whole) al := by
  intro pl hc
  have h := (hc.1.1 b blk hb).1
  simp only [Mem.locOf]
  exact Nat.mod_eq_zero_of_dvd (Nat.dvd_add (Nat.dvd_trans h₁ (Nat.dvd_of_mod_eq_zero h)) h₂)

/-- The memory after the inner block's exit, with `u` holding `p`'s
fragment 0 and three zero bytes. -/
def wideDead : Mem := deadMem (zBlk uintTy 4 4) 0

/-- The bytes of `u`. -/
def uBytes : List AByte := [.frag (.blk 2 0 .whole) 0, .int 0, .int 0, .int 0]

theorem wide_bytes : Mem.getBytes (Mem.setBytes (zBlk uintTy 4 4) 0 (Mem.getBytes pBlk 0 1)) 0 4 = uBytes := by
  simp [zBlk, objN, pBlk, uBytes, Mem.getBytes, Mem.setBytes, List.range, List.range.loop]

theorem wide_ints : wideDead.intBytes uBytes = some [0x34, 0, 0, 0] := by
  obtain ⟨dblk, hdb, -, ha⟩ := deadMem_local (zBlk uintTy 4 4) 0
  simp [wideDead, uBytes, Mem.intBytes, Mem.intByte, Mem.norm, Mem.fragAddr, hdb, ha, bytesOfInt]

/-- A scalar read at a chunk other than a character's, with no pick of
its bytes possible, is a `Load`. -/
theorem loadV_load {m m' : Mem} {c : Chunk} {al : Nat} {p : Ptr} {b off : Nat} {v : Val}
    (h : Mem.LoadV m c al p b off m' v) (hc : ∀ s, c ≠ .int 1 s)
    (hw : ∀ m₁ v₁ xs m₀, Mem.Load m c al p b off m₁ v₁ → Mem.PickAt m b off xs m₀ → False) :
    Mem.Load m c al p b off m' v := by
  cases h with
  | char => exact absurd rfl (hc _)
  | wide _ hl₁ _ hp _ => exact (hw _ _ _ _ hl₁ hp).elim
  | other _ hl _ => exact hl

/-- `u`'s value: `0x34`. -/
theorem wide_value : intOfBytes false [0x34, 0, 0, 0] = 0x34 := by decide +kernel

/-- **A wider load once `local` is dead** gives the value of `u`'s bytes
(`0x34`, `wide_value`), and nothing else, and changes nothing (C17
6.2.6.1p4, 6.2.6.2p1). -/
theorem wide_dead :
    (∃ r, Red ctxA wideR wideDead r wideDead) ∧
      ∀ r m', Red ctxA wideR wideDead r m' → m' = wideDead ∧
        ∃ fp, r = .val (.int (intOfBytes false [0x34, 0, 0, 0])) fp := by
  obtain ⟨dblk, hdb, hal, ha⟩ : ∃ blk, wideDead.blocks 2 = some blk ∧ blk.alive = false ∧
    blk.addr = some 0x1234 := deadMem_local (zBlk uintTy 4 4) 0
  have hblk : wideDead.blocks 1 = some _ := deadMem_dst (zBlk uintTy 4 4) 0
  have hd : Mem.Decode wideDead (.int 4 false) uBytes wideDead (.int (intOfBytes false [0x34, 0, 0, 0])) :=
    .int (exposeFrags_dead_mk (i := 0) hdb hal ha zeros3) wide_ints
  have hl : Mem.Load wideDead (.int 4 false) 4 (.blk 1 0 .whole) 1 0 wideDead (.int (intOfBytes false [0x34, 0, 0, 0])) :=
    .mk (.blk hblk (by decide) .whole (by decide) (by decide) (aligned_blk _ _ _ _ _ hblk (by decide) (by decide)))
      hblk (by
        show Mem.Decode wideDead (.int 4 false) (Mem.getBytes _ 0 4) _ _
        rw [wide_bytes]; exact hd)
  refine ⟨⟨_, .load (c := .int 4 false) (al := 4) rfl rfl (.ofNonChar hl (fun _ h => by cases h)) (noClash _ _ (by simp))⟩, ?_⟩
  intro r m' h
  cases h with
  | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
  | load _ hc hl _ =>
    simp [accessOf, chunkOf, alignOf, uintQT, uL] at hc
    obtain ⟨rfl, rfl⟩ := hc
    replace hl := loadV_load hl (fun _ h => by cases h) (fun _ _ _ _ hl₁ hp => by
      obtain ⟨hr, -, -⟩ := hl₁
      obtain ⟨rfl, rfl⟩ := resolve_blk hr
      cases hp with
      | mk hb _ _ hex =>
        obtain ⟨i, -, hu⟩ := hex
        rw [hblk] at hb; cases hb
        revert hu
        rcases Nat.lt_or_ge i 1 with hi | hi
        · obtain rfl : i = 0 := by omega
          simp [zBlk, objN, pBlk, Mem.setBytes, Mem.getBytes]
        · simp only [Mem.setBytes]; rw [if_neg (by simp [Mem.getBytes]; omega)]; simp [zBlk, objN])
    obtain ⟨hr, hb, hd'⟩ := hl
    obtain ⟨rfl, rfl⟩ := resolve_blk hr
    rw [hblk] at hb; cases hb
    have h4 : (ctxA.L.target.intLayout IntKind.uint).size = 4 := by decide
    have hs : ctxA.L.target.isSigned IntKind.uint = false := by decide
    simp only [h4, hs, Chunk.size] at hd'
    change Mem.Decode wideDead _ (Mem.getBytes _ 0 4) _ _ at hd'
    rw [wide_bytes] at hd'
    cases hd' with
    | int he hi' =>
      obtain rfl := exposeFrags_dead hdb hal ha zeros3 he
      rw [wide_ints] at hi'; cases hi'; exact ⟨rfl, _, rfl⟩
    | indet _ _ he hi' =>
      obtain rfl := exposeFrags_dead hdb hal ha zeros3 he
      rw [wide_ints] at hi'; cases hi'
  | _ => first | contradiction | simp_all

/-- `_Bool`. -/
def boolQT : QualType := .mk (.int .bool) {} none

/-- `flag` as an lvalue. -/
def flagL : Ast.Expr := .mk (.var (.local "flag")) boolQT .lvalue default

/-- The lvalue conversion of `flag`, its designator evaluated. -/
def boolR : RExpr := .op (.conv .lvalue flagL false false []) boolQT [.loc (.blk 1 0 .whole) []]

/-- `_Bool flag = 0; { int local = 0; int *p = &local; unsigned char *q =
(unsigned char *)&p; __builtin_memcpy(&flag, q + o, 1); } return flag;`,
after the copy (`copy_bool`) and the inner block's exit. -/
def boolDead (o : Nat) : Mem := deadMem (zBlk boolTy 1 1) o

theorem bool_bytes (o : Nat) (ho : o < 8) :
    Mem.getBytes (Mem.setBytes (zBlk boolTy 1 1) 0 (Mem.getBytes pBlk o 1)) 0 1 = [.frag (.blk 2 0 .whole) o] := by
  simp [zBlk, objN, pBlk, Mem.getBytes, Mem.setBytes, List.range, List.range.loop, ho]

theorem bool_ints (o : Nat) :
    (boolDead o).intBytes [.frag (.blk 2 0 .whole) o] = some [(bytesOfInt 8 0x1234).getD o 0] := by
  obtain ⟨dblk, hdb, -, ha⟩ := deadMem_local (zBlk boolTy 1 1) o
  simp [boolDead, Mem.intBytes, Mem.intByte, Mem.norm, Mem.fragAddr, hdb, ha]

/-- The loads of `flag` in `boolDead o`: each gives the `_Bool` whose
representation is byte `o` of `local`'s address, and changes nothing. -/
theorem bool_loads (o : Nat) (ho : o < 8) (r : RExpr) (m' : Mem) (h : Red ctxA boolR (boolDead o) r m') :
    m' = boolDead o ∧ ((bytesOfInt 8 0x1234).getD o 0).toNat ≤ 1 ∧
      ∃ fp, r = .val (.int ((bytesOfInt 8 0x1234).getD o 0).toNat) fp := by
  obtain ⟨dblk, hdb, hal, ha⟩ : ∃ blk, (boolDead o).blocks 2 = some blk ∧ blk.alive = false ∧
    blk.addr = some 0x1234 := deadMem_local (zBlk boolTy 1 1) o
  have hblk : (boolDead o).blocks 1 = some _ := deadMem_dst (zBlk boolTy 1 1) o
  cases h with
  | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
  | load _ hc hl _ =>
    simp [accessOf, chunkOf, alignOf, boolQT, flagL] at hc
    obtain ⟨rfl, rfl⟩ := hc
    replace hl := hl.load_of_nonPick rfl
    obtain ⟨hr, hb, hd'⟩ := hl
    obtain ⟨rfl, rfl⟩ := resolve_blk hr
    rw [hblk] at hb; cases hb
    change Mem.Decode (boolDead o) _ (Mem.getBytes _ 0 1) _ _ at hd'
    rw [bool_bytes o ho] at hd'
    cases hd' with
    | bool he hi' hv =>
      obtain rfl := exposeFrags_dead (bs := []) hdb hal ha (by simp) he
      rw [bool_ints] at hi'; cases hi'; exact ⟨rfl, hv, _, rfl⟩
    | indet _ _ he hi' =>
      obtain rfl := exposeFrags_dead (bs := []) hdb hal ha (by simp) he
      rw [bool_ints] at hi'; cases hi'
  | _ => first | contradiction | simp_all

/-- **A `_Bool` load once `local` is dead**, of a copy of `p`'s byte 7:
on the pinned little-endian target that is the top byte of `local`'s
address (below 2^56), 0, the representation of 0 (6.2.5p2; the pinned
target's `_Bool` representation, docs/PROFILE.md),
and the load gives 0, and nothing else, as C17 does. -/
theorem bool_dead :
    (∃ r, Red ctxA boolR (boolDead 7) r (boolDead 7)) ∧
      ∀ r m', Red ctxA boolR (boolDead 7) r m' → m' = boolDead 7 ∧ ∃ fp, r = .val (.int 0) fp := by
  obtain ⟨dblk, hdb, hal, ha⟩ : ∃ blk, (boolDead 7).blocks 2 = some blk ∧ blk.alive = false ∧
    blk.addr = some 0x1234 := deadMem_local (zBlk boolTy 1 1) 7
  have hblk : (boolDead 7).blocks 1 = some _ := deadMem_dst (zBlk boolTy 1 1) 7
  have hd : Mem.Decode (boolDead 7) .bool [.frag (.blk 2 0 .whole) 7] (boolDead 7) (.int 0) :=
    .bool (v := 0) (exposeFrags_dead_mk (i := 7) (bs := []) hdb hal ha (by simp))
      (by rw [bool_ints]; decide) (by decide)
  have hl : Mem.Load (boolDead 7) .bool 1 (.blk 1 0 .whole) 1 0 (boolDead 7) (.int 0) :=
    .mk (.blk hblk (by decide) .whole (by decide) (by decide) (aligned_one _ _)) hblk (by
        show Mem.Decode (boolDead 7) .bool (Mem.getBytes _ 0 1) _ _
        rw [bool_bytes 7 (by decide)]; exact hd)
  refine ⟨⟨_, .load (c := .bool) (al := 1) rfl rfl (.ofNonChar hl (fun _ h => by cases h)) (noClash _ _ (by simp))⟩,
    fun r m' h => ?_⟩
  obtain ⟨rfl, -, fp, rfl⟩ := bool_loads 7 (by decide) r m' h
  have e : (((bytesOfInt 8 0x1234).getD 7 0).toNat : Int) = 0 := by decide +kernel
  exact ⟨rfl, fp, by rw [e]⟩

/-- **A dead fragment no longer hides an invalid `_Bool`** (issue #633,
item 6): with `p`'s byte 0 copied into `flag` instead, the byte is
`0x34`, the representation of no `_Bool` value on the pinned target
(docs/PROFILE.md: its `_Bool` bytes other than 0 and 1 are trap
representations; 6.2.5p2), and reading it is undefined (6.2.6.1p5): the load has no step, where
before C2 of the indeterminate-read fix it gave `undef`. -/
theorem bool_dead_invalid : ¬ ∃ r m', Red ctxA boolR (boolDead 0) r m' := by
  rintro ⟨r, m', h⟩
  have := (bool_loads 0 (by decide) r m' h).2.1
  revert this; decide +kernel

/-! ### A floating load of the copy (`c17-143`)

`float f = 0.0f;` in place of `u`, with `__builtin_memcpy(&f, q, 1)`:
on the pinned binary32 target the copied low byte leaves a subnormal,
a value of `float` C17 keeps (6.2.6.1p4, 7.24.2.1p2), and the load once
`local` is dead gives the bit pattern of its bytes (`Decode.flt`).
Floating objects and loads are in the compiler's default intake since
#692 S3b, so this is reachable from source (tests/lean/StructsTests.lean's
`c17-143` floating guards). `double_dead` is the same for `double`. -/

/-- `float`. -/
def fltQT : QualType := .mk (.float .float) {} none

/-- `f` as an lvalue. -/
def fL : Ast.Expr := .mk (.var (.local "f")) fltQT .lvalue default

/-- The lvalue conversion of `f` (block 1, as in `wideDead`). -/
def fltR : RExpr := .op (.conv .lvalue fL false false []) fltQT [.loc (.blk 1 0 .whole) []]

/-- **A floating load once `local` is dead** gives the bit pattern of
`f`'s bytes, `0x34` then three zero bytes, and nothing else. -/
theorem float_dead :
    (∃ r, Red ctxA fltR wideDead r wideDead) ∧
      ∀ r m', Red ctxA fltR wideDead r m' → m' = wideDead ∧ ∃ fp, r = .val (fltOfBytes .f32 [0x34, 0, 0, 0]) fp := by
  obtain ⟨dblk, hdb, hal, ha⟩ : ∃ blk, wideDead.blocks 2 = some blk ∧ blk.alive = false ∧
    blk.addr = some 0x1234 := deadMem_local (zBlk uintTy 4 4) 0
  have hblk : wideDead.blocks 1 = some _ := deadMem_dst (zBlk uintTy 4 4) 0
  have hd : Mem.Decode wideDead (.flt .f32) uBytes wideDead (fltOfBytes .f32 [0x34, 0, 0, 0]) :=
    .flt (exposeFrags_dead_mk (i := 0) hdb hal ha zeros3) wide_ints
  have hl : Mem.Load wideDead (.flt .f32) 4 (.blk 1 0 .whole) 1 0 wideDead (fltOfBytes .f32 [0x34, 0, 0, 0]) :=
    .mk (.blk hblk (by decide) .whole (by decide) (by decide) (aligned_blk _ _ _ _ _ hblk (by decide) (by decide)))
      hblk (by
        show Mem.Decode wideDead (.flt .f32) (Mem.getBytes _ 0 4) _ _
        rw [wide_bytes]; exact hd)
  refine ⟨⟨_, .load (c := .flt .f32) (al := 4) rfl rfl (.ofNonChar hl (fun _ h => by cases h) (fun _ h => by simp [fltOfBytes] at h)) (noClash _ _ (by simp))⟩, ?_⟩
  intro r m' h
  cases h with
  | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
  | load _ hc hl _ =>
    simp [accessOf, chunkOf, alignOf, fltQT, fL, fltFmt] at hc
    obtain ⟨rfl, rfl⟩ := hc
    replace hl := loadV_load hl (fun _ h => by cases h) (fun _ _ _ _ hl₁ hp => by
      obtain ⟨hr, -, -⟩ := hl₁
      obtain ⟨rfl, rfl⟩ := resolve_blk hr
      cases hp with
      | mk hb _ _ hex =>
        obtain ⟨i, -, hu⟩ := hex
        rw [hblk] at hb; cases hb
        revert hu
        rcases Nat.lt_or_ge i 1 with hi | hi
        · obtain rfl : i = 0 := by omega
          simp [zBlk, objN, pBlk, Mem.setBytes, Mem.getBytes]
        · simp only [Mem.setBytes]; rw [if_neg (by simp [Mem.getBytes]; omega)]; simp [zBlk, objN])
    obtain ⟨hr, hb, hd'⟩ := hl
    obtain ⟨rfl, rfl⟩ := resolve_blk hr
    rw [hblk] at hb; cases hb
    change Mem.Decode wideDead _ (Mem.getBytes _ 0 4) _ _ at hd'
    rw [wide_bytes] at hd'
    cases hd' with
    | flt he hi' =>
      obtain rfl := exposeFrags_dead hdb hal ha zeros3 he
      rw [wide_ints] at hi'; cases hi'; exact ⟨rfl, _, rfl⟩
    | indet _ _ he hi' =>
      obtain rfl := exposeFrags_dead hdb hal ha zeros3 he
      rw [wide_ints] at hi'; cases hi'
  | _ => first | contradiction | simp_all

/-- The memory after the inner block's exit, with `d` (8 bytes) holding
`p`'s fragment 0 and seven zero bytes (`copy_dbl`). -/
def dblDead : Mem := deadMem (zBlk dblTy 8 8) 0

/-- `double`. -/
def dblQT : QualType := .mk (.float .double) {} none

/-- `d` as an lvalue. -/
def dL : Ast.Expr := .mk (.var (.local "d")) dblQT .lvalue default

/-- The lvalue conversion of `d` (block 1). -/
def dblR : RExpr := .op (.conv .lvalue dL false false []) dblQT [.loc (.blk 1 0 .whole) []]

/-- The bytes of `d`. -/
def dBytes : List AByte := .frag (.blk 2 0 .whole) 0 :: List.replicate 7 (.int 0)

theorem dbl_bytes : Mem.getBytes (Mem.setBytes (zBlk dblTy 8 8) 0 (Mem.getBytes pBlk 0 1)) 0 8 = dBytes := by
  simp [zBlk, objN, pBlk, dBytes, Mem.getBytes, Mem.setBytes, List.range, List.range.loop, List.replicate]

theorem dbl_ints : dblDead.intBytes dBytes = some (0x34 :: List.replicate 7 0) := by
  obtain ⟨dblk, hdb, -, ha⟩ := deadMem_local (zBlk dblTy 8 8) 0
  simp [dblDead, dBytes, Mem.intBytes, Mem.intByte, Mem.norm, Mem.fragAddr, hdb, ha, bytesOfInt, List.replicate]

/-- **A `double` load once `local` is dead** gives the bit pattern of
`d`'s bytes, as `float_dead` (binary64; C17 keeps the subnormal,
6.2.6.1p4, 7.24.2.1p2). -/
theorem double_dead :
    (∃ r, Red ctxA dblR dblDead r dblDead) ∧
      ∀ r m', Red ctxA dblR dblDead r m' → m' = dblDead ∧
        ∃ fp, r = .val (fltOfBytes .f64 (0x34 :: List.replicate 7 0)) fp := by
  obtain ⟨dblk, hdb, hal, ha⟩ : ∃ blk, dblDead.blocks 2 = some blk ∧ blk.alive = false ∧
    blk.addr = some 0x1234 := deadMem_local (zBlk dblTy 8 8) 0
  have hblk : dblDead.blocks 1 = some _ := deadMem_dst (zBlk dblTy 8 8) 0
  have hints : ∀ x ∈ (List.replicate 7 (.int 0) : List AByte), ∃ v, x = .int v :=
    fun _ hx => ⟨0, List.eq_of_mem_replicate hx⟩
  have hd : Mem.Decode dblDead (.flt .f64) dBytes dblDead (fltOfBytes .f64 (0x34 :: List.replicate 7 0)) :=
    .flt (exposeFrags_dead_mk (i := 0) hdb hal ha hints) dbl_ints
  have hl : Mem.Load dblDead (.flt .f64) 8 (.blk 1 0 .whole) 1 0 dblDead (fltOfBytes .f64 (0x34 :: List.replicate 7 0)) :=
    .mk (.blk hblk (by decide) .whole (by decide) (by decide) (aligned_blk _ _ _ _ _ hblk (by decide) (by decide)))
      hblk (by
        show Mem.Decode dblDead (.flt .f64) (Mem.getBytes _ 0 8) _ _
        rw [dbl_bytes]; exact hd)
  refine ⟨⟨_, .load (c := .flt .f64) (al := 8) rfl rfl (.ofNonChar hl (fun _ h => by cases h) (fun _ h => by simp [fltOfBytes] at h)) (noClash _ _ (by simp))⟩, ?_⟩
  intro r m' h
  cases h with
  | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
  | load _ hc hl _ =>
    simp [accessOf, chunkOf, alignOf, dblQT, dL, fltFmt] at hc
    obtain ⟨rfl, rfl⟩ := hc
    replace hl := loadV_load hl (fun _ h => by cases h) (fun _ _ _ _ hl₁ hp => by
      obtain ⟨hr, -, -⟩ := hl₁
      obtain ⟨rfl, rfl⟩ := resolve_blk hr
      cases hp with
      | mk hb _ _ hex =>
        obtain ⟨i, -, hu⟩ := hex
        rw [hblk] at hb; cases hb
        revert hu
        rcases Nat.lt_or_ge i 1 with hi | hi
        · obtain rfl : i = 0 := by omega
          simp [zBlk, objN, pBlk, Mem.setBytes, Mem.getBytes]
        · simp only [Mem.setBytes]; rw [if_neg (by simp [Mem.getBytes]; omega)]; simp [zBlk, objN])
    obtain ⟨hr, hb, hd'⟩ := hl
    obtain ⟨rfl, rfl⟩ := resolve_blk hr
    rw [hblk] at hb; cases hb
    change Mem.Decode dblDead _ (Mem.getBytes _ 0 8) _ _ at hd'
    rw [dbl_bytes] at hd'
    cases hd' with
    | flt he hi' =>
      obtain rfl := exposeFrags_dead hdb hal ha hints he
      rw [dbl_ints] at hi'; cases hi'; exact ⟨rfl, _, rfl⟩
    | indet _ _ he hi' =>
      obtain rfl := exposeFrags_dead hdb hal ha hints he
      rw [dbl_ints] at hi'; cases hi'
  | _ => first | contradiction | simp_all

end VerifiedCC.C.SemTestsLostFrag
