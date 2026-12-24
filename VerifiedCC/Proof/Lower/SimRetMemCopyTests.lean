/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.SimRetMem
import VerifiedCC.C.SemTestsRetMem
import VerifiedCC.C.WritableFacts

/-!
# Tests: the copy of a result returned in memory

The first step of the lowered `return x;` of a result in memory is a
`copy` of `x`'s object into the result object, zeroing the padding
bytes (`aggPad`), where C stores the bytes it loaded with a `PadStore`
(`retMem_run`). On `struct p { char c; long a, b; }` (24 bytes, padding
at offsets 1 to 7), from a source whose every byte is nonzero:

* `p_padStore`: the bytes `Lc`'s copy stores (`zeroPad` of the padding
  offsets over the source's bytes) are a `PadStore` of the source's
  bytes, C's witness (C17 6.2.6.1p6 lets the store choose the padding);
* `out_pad`, `out_members`: they zero offset 1, which the source holds
  as 2, and keep every member byte (offsets 0 and 8 to 23);
* `lc_copy_pad`: `Lc`'s `copy` steps, storing exactly those bytes into
  the result object.

On `struct q { long a, b; qboolean c; }` (an enumerated member,
docs/design/ENUMS.md E4): the padding offsets are 20 to 23, none of the
member's (`q_aggPad`, from `Frontend.padB_iff`'s enumerated case), and
the copy is a `PadStore` that keeps the member's bytes (`q_padStore`,
`q_out`).

The copy's failure precedence (C17 6.2.4p2 for the dead source; the
alignment of the result object is checked at the ABI boundary, as
`Step.retOutMemGone` does):

* `dead_wrong`: with `x`'s object (and the result object) dead, C goes
  wrong at the load of `x`, before the destination check;
* `mis_envWrong`, `mis_lc_copy`: with `x` readable and the result object
  at an address not aligned to 8, C's return is the environment's
  violation, though `Lc`'s copy, at alignment 1, steps.
-/

namespace VerifiedCC.Proof.Lower.SimRetMemCopyTests

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.IR VerifiedCC.C VerifiedCC.Compile VerifiedCC.Frontend

/-! ### The structure -/

def charTy : QualType := .mk (.int .char) {} none
def longTy : QualType := .mk (.int .long) {} none
def mem (n : String) (t : QualType) (off al : Nat) : Member := { name := some n, type := t, offset := off, align := al }

/-- `struct p { char c; long a, b; }`: 24 bytes, padding at 1 to 7. -/
def pComp : Composite :=
  { tag := some "p", isUnion := false, members := #[mem "c" charTy 0 1, mem "a" longTy 8 8, mem "b" longTy 16 8],
    size := 24, align := 8, complete := true, hasFlexibleArray := false, packed := false }

def cs : Array Composite := #[pComp]

abbrev T : Target := Target.x86_64_linux

theorem p_copy : Slice.copyTyOk cs #[] (cs.size + 1) (.composite 0) = true := by
  show Slice.copyTyOk #[pComp] #[] 2 (.composite 0) = true
  simp [Slice.copyTyOk, pComp, mem, charTy, longTy, Slice.maxCopySize, QualType.ty]
  decide

theorem p_laidOut : LaidOut T cs #[] (.composite 0) := by
  have hty : ∀ mb ∈ pComp.members, mb.type = charTy ∨ mb.type = longTy := by
    intro mb hmb
    simp only [pComp, mem, List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hmb
    rcases hmb with rfl | rfl | rfl
    · exact .inl rfl
    · exact .inr rfl
    · exact .inr rfl
  refine .comp (d := pComp) rfl (fun mb hmb _ _ => ?_) (fun mb hmb _ => ?_)
  · rcases hty mb hmb with h | h <;> rw [h] <;> decide
  · rcases hty mb hmb with h | h <;> rw [h] <;> exact .leaf (fun _ h => by cases h) (fun _ _ h => by cases h)

/-- The padding offsets of the lowered copy are `PadAt`'s. -/
theorem p_pad (o : Nat) : o ∈ aggPad T cs #[] 0 24 ↔ o < 24 ∧ PadAt T cs #[] (.composite 0) o := by
  rw [mem_aggPad]
  exact and_congr_right fun _ => Frontend.padB_iff _ _ _ p_copy

/-- `padB` at `struct p`: the bytes 1 to 7. -/
theorem p_padB (o : Nat) : padB T cs #[] 2 (.composite 0) o = decide (1 ≤ o ∧ o < 8) := by
  have hc : ∀ f o, padB T cs #[] f (.int .char) o = false := fun f o => by unfold padB; rfl
  have hl : ∀ f o, padB T cs #[] f (.int .long) o = false := fun f o => by unfold padB; rfl
  have hsc : layoutSize T cs #[] (.int .char) = some 1 := rfl
  have hsl : layoutSize T cs #[] (.int .long) = some 8 := rfl
  have hd : cs[0]? = some pComp := rfl
  rw [padB, hd]
  simp only [pComp, mem, memberCoversB, charTy, longTy, hc, hl, hsc, hsl, QualType.ty, List.all_toArray, List.all_cons,
    List.all_nil, Option.isNone_none, Bool.true_and, Bool.or_false, Bool.and_true]
  by_cases h24 : o < 24
  · clear hc hl hsc hsl hd
    revert o; decide
  · have : ¬ (1 ≤ o ∧ o < 8) := by omega
    simp [h24, this]

theorem p_aggPad : aggPad T cs #[] 0 24 = [1, 2, 3, 4, 5, 6, 7] := by
  simp only [aggPad, padOffsets, show cs.size + 1 = 2 from rfl]
  rw [show padB T cs #[] 2 (.composite 0) = fun o => decide (1 ≤ o ∧ o < 8) from funext p_padB]
  decide

/-! ### The bytes -/

/-- The source's bytes: byte `i` is `i + 1`, so none is zero. -/
def srcBs : List AByte := (List.range 24).map fun i => .int (BitVec.ofNat 8 (i + 1))

/-- The bytes `Lc`'s copy stores. -/
def outBs : List AByte := zeroPad (aggPad T cs #[] 0 24) srcBs

/-- **C's witness**: the stored bytes are a `PadStore` of the source's. -/
theorem p_padStore : PadStore T cs #[] (.composite 0) srcBs outBs := by
  refine Frontend.padStore_of p_laidOut (zeroPad_length _ _) fun j hj => ?_
  simp only [outBs]
  rw [zeroPad_getElem?, List.getElem?_eq_getElem hj]
  by_cases hpj : PadAt T cs #[] (.composite 0) j
  · exact .inr ⟨hpj, by simp [(p_pad j).2 ⟨by simpa [srcBs] using hj, hpj⟩]⟩
  · exact .inl ⟨hpj, by simp [show j ∉ aggPad T cs #[] 0 24 from fun h => hpj ((p_pad j).1 h).2]⟩

/-- Offset 1, padding, is zeroed, where the source holds 2. -/
theorem out_pad : srcBs[1]? = some (.int 2) ∧ outBs[1]? = some (.int 0) := by
  simp only [outBs, p_aggPad]; decide

/-- Every member byte is kept. -/
theorem out_members : ∀ i < 24, (i = 0 ∨ 8 ≤ i) → outBs[i]? = srcBs[i]? := by
  simp only [outBs, p_aggPad]; decide

/-! ### A structure with an enumerated member (docs/design/ENUMS.md, E4)

`struct q { long a, b; qboolean c; }`, `qboolean` an enumeration
compatible with `unsigned int`: 24 bytes, the enumerated member at 16
to 19, padding at 20 to 23. The lowered copy zeroes only the padding,
keeping the enumerated member's four bytes, and that is a `PadStore`. -/

def eQ : EnumInfo :=
  { tag := none, compatible := .uint, fixedUnderlying := false, enumerators := #[("qfalse", 0), ("qtrue", 1)],
    complete := true }
def esQ : Array EnumInfo := #[eQ]
def qbTy : QualType := .mk (.enum 0) {} none

def qComp : Composite :=
  { tag := some "q", isUnion := false, members := #[mem "a" longTy 0 8, mem "b" longTy 8 8, mem "c" qbTy 16 4],
    size := 24, align := 8, complete := true, hasFlexibleArray := false, packed := false }

def csQ : Array Composite := #[qComp]

theorem q_copy : Slice.copyTyOk csQ esQ (csQ.size + 1) (.composite 0) = true := by
  show Slice.copyTyOk #[qComp] #[eQ] 2 (.composite 0) = true
  simp [Slice.copyTyOk, qComp, mem, longTy, qbTy, Slice.maxCopySize, QualType.ty]
  all_goals decide

theorem q_laidOut : LaidOut T csQ esQ (.composite 0) := by
  have hty : ∀ mb ∈ qComp.members, mb.type = longTy ∨ mb.type = qbTy := by
    intro mb hmb
    simp only [qComp, mem, List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hmb
    rcases hmb with rfl | rfl | rfl
    · exact .inl rfl
    · exact .inl rfl
    · exact .inr rfl
  refine .comp (d := qComp) rfl (fun mb hmb _ _ => ?_) (fun mb hmb _ => ?_)
  · rcases hty mb hmb with h | h <;> rw [h] <;> decide
  · rcases hty mb hmb with h | h <;> rw [h] <;> exact .leaf (fun _ h => by cases h) (fun _ _ h => by cases h)

theorem q_pad (o : Nat) : o ∈ aggPad T csQ esQ 0 24 ↔ o < 24 ∧ PadAt T csQ esQ (.composite 0) o := by
  rw [mem_aggPad]
  exact and_congr_right fun _ => Frontend.padB_iff _ _ _ q_copy

/-- `padB` at `struct q`: the bytes 20 to 23, none of the enumerated
member's. -/
theorem q_padB (o : Nat) : padB T csQ esQ 2 (.composite 0) o = decide (20 ≤ o ∧ o < 24) := by
  have hl : ∀ f o, padB T csQ esQ f (.int .long) o = false := fun f o => by unfold padB; rfl
  have he : ∀ f o, padB T csQ esQ f (.enum 0) o = false := fun f o => by unfold padB; rfl
  have hsl : layoutSize T csQ esQ (.int .long) = some 8 := rfl
  have hse : layoutSize T csQ esQ (.enum 0) = some 4 := rfl
  have hd : csQ[0]? = some qComp := rfl
  rw [padB, hd]
  simp only [qComp, mem, memberCoversB, longTy, qbTy, hl, he, hsl, hse, QualType.ty, List.all_toArray, List.all_cons,
    List.all_nil, Option.isNone_none, Bool.true_and, Bool.or_false, Bool.and_true]
  by_cases h24 : o < 24
  · clear hl he hsl hse hd
    revert o; decide
  · have : ¬ (20 ≤ o ∧ o < 24) := by omega
    simp [h24, this]

theorem q_aggPad : aggPad T csQ esQ 0 24 = [20, 21, 22, 23] := by
  simp only [aggPad, padOffsets, show csQ.size + 1 = 2 from rfl]
  rw [show padB T csQ esQ 2 (.composite 0) = fun o => decide (20 ≤ o ∧ o < 24) from funext q_padB]
  decide

/-- The bytes `Lc`'s copy stores of `struct q`. -/
def qOutBs : List AByte := zeroPad (aggPad T csQ esQ 0 24) srcBs

/-- **C's witness** for `struct q`: a `PadStore` of the source's bytes. -/
theorem q_padStore : PadStore T csQ esQ (.composite 0) srcBs qOutBs := by
  refine Frontend.padStore_of q_laidOut (zeroPad_length _ _) fun j hj => ?_
  simp only [qOutBs]
  rw [zeroPad_getElem?, List.getElem?_eq_getElem hj]
  by_cases hpj : PadAt T csQ esQ (.composite 0) j
  · exact .inr ⟨hpj, by simp [(q_pad j).2 ⟨by simpa [srcBs] using hj, hpj⟩]⟩
  · exact .inl ⟨hpj, by simp [show j ∉ aggPad T csQ esQ 0 24 from fun h => hpj ((q_pad j).1 h).2]⟩

/-- The enumerated member's bytes, 16 to 19, are kept (and so is every
other member byte); the padding is zeroed. -/
theorem q_out : (∀ i < 20, qOutBs[i]? = srcBs[i]?) ∧ ∀ i < 24, 20 ≤ i → qOutBs[i]? = some (.int 0) := by
  simp only [qOutBs, q_aggPad]; decide

/-! ### `Lc`'s copy -/

def G : Cfg.Ctx := { sym := fun _ => none, slot := fun _ => none }

/-- Temporary 1 holds the result object's address, temporary 2 the
source's. -/
def ρ : Cfg.Temps := (Cfg.Temps.init.set ⟨.ptr, ⟨1⟩⟩ (.ptr (.blk 1 0 .whole))).set ⟨.ptr, ⟨2⟩⟩ (.ptr (.blk 0 0 .whole))

/-- The source, block 0, at 8192. -/
def srcBlk : Block := { SemTestsRetMem.bufBlk with contents := fun i => srcBs.getD i .undef, addr := some 8192 }

/-- Block 0 the source, block 1 the result object (`bufBlk`, at 4096). -/
def m : Mem := SemTestsRetMem.mem fun b => if b = 0 then some srcBlk else if b = 1 then some SemTestsRetMem.bufBlk else none

theorem src_bytes : Mem.getBytes srcBlk 0 24 = srcBs := by decide

theorem noVol {b : BlockId} {off n : Nat} : NoVolHit m b off n :=
  NoVolHit.of_none fun blk hb j k h => by
    simp only [m, SemTestsRetMem.mem] at hb
    split at hb
    · cases hb; simp [Block.VolatileAt, srcBlk, SemTestsRetMem.bufBlk] at h
    · split at hb
      · cases hb; simp [Block.VolatileAt, SemTestsRetMem.bufBlk] at h
      · cases hb

/-- **`Lc`'s copy steps, storing `outBs` into the result object**: offset
1 zeroed, the member bytes kept (`out_pad`, `out_members`), the bytes of
C's `PadStore` (`p_padStore`). -/
theorem lc_copy_pad : ∃ m', InstrStep G ρ (.copy (.temp ⟨1⟩) (.temp ⟨2⟩) 24 (aggPad T cs #[] 0 24)) m ρ m' ∧
    (m'.blocks 1).map (fun blk => Mem.getBytes blk 0 24) = some outBs := by
  refine ⟨_, .copy (pd := .blk 1 0 .whole) (ps := .blk 0 0 .whole) (bd := 1) (od := 0) (bs := 0) (os := 0)
    (blkd := SemTestsRetMem.bufBlk) (blks := srcBlk) (by decide) (fun o ho => ((p_pad o).1 ho).1) (by decide) (by decide)
    (.blk rfl rfl rfl (by decide) fun _ _ => Nat.mod_one _) (.blk rfl rfl rfl (by decide) fun _ _ => Nat.mod_one _)
    rfl (Block.writableBytes_of_constFree rfl rfl 0 24) rfl (.inl (by decide)) noVol noVol, ?_⟩
  rw [src_bytes]
  simp only [Mem.update, ↓reduceIte, Option.map_some]
  congr 1


/-! ### The copy's failure precedence

On the fixture of `SemTestsRetMem` (`s` returning `struct t`, 24 bytes
aligned to 8), with the result object at offset 1 of a 25-byte block at
4096 (so at 4097) and `x`'s object, block 2, at 8192. -/

open SemTestsRetMem (LS sF sBody sBlk bufBlk tTy)

/-- The activation, with the result object at offset 1 of block 1. -/
def aMis : Act := Act.startIn 0 sF sBody (some (.blk 1 1 .whole))

/-- Block 1, 25 bytes at 4096; block 2, `x`'s object, at 8192. -/
def dst25 : Block := { bufBlk with size := 25 }
def src2 : Block := { srcBlk with owner := .unit }

def blocksOf (d s : Block) : BlockId → Option Block := fun b =>
  if b = 0 then some sBlk else if b = 1 then some d else if b = 2 then some s else none

def mMis : Mem := { SemTestsRetMem.mem (blocksOf dst25 src2) with next := 3 }

/-- A placement of `mMis`: `s` at 64, block 1 at 4096, block 2 at 8192. -/
def plMis : BlockId → Nat := fun b => if b = 0 then 64 else if b = 1 then 4096 else 8192

theorem mis_placement : mMis.Placement plMis := by
  have hcase : ∀ x : Nat, x = 0 ∨ x = 1 ∨ x = 2 ∨ (x ≠ 0 ∧ x ≠ 1 ∧ x ≠ 2) := fun x => by omega
  refine Mem.placement_of_bounded ⟨fun b blk hb => ?_, fun b b' blk blk' hne hb hb' _ _ => ?_, fun c hc => by
    simp [mMis, SemTestsRetMem.mem] at hc⟩ fun b blk hb => ?_
  · rcases hcase b with rfl | rfl | rfl | ⟨h0, h1, h2⟩ <;>
      simp [mMis, SemTestsRetMem.mem, blocksOf, *] at hb <;> subst hb <;>
      exact Block.placed_of_le (by decide) (by decide) (by decide)
        (by simp [sBlk, dst25, src2, srcBlk, bufBlk, plMis])
  · rcases hcase b with rfl | rfl | rfl | ⟨h0, h1, h2⟩ <;>
      rcases hcase b' with rfl | rfl | rfl | ⟨h0', h1', h2'⟩ <;>
      simp [mMis, SemTestsRetMem.mem, blocksOf, *] at hb hb' hne <;>
      subst hb hb' <;> simp [plMis, sBlk, dst25, src2, srcBlk, bufBlk]
  · rcases hcase b with rfl | rfl | rfl | ⟨h0, h1, h2⟩ <;>
      simp [mMis, SemTestsRetMem.mem, blocksOf, *] at hb <;> subst hb <;>
      simp [plMis, sBlk, dst25, src2, srcBlk, bufBlk, Mem.addrBound]

/-- **A destination misaligned for the result is the environment's
violation** (`Step.retOutMemGone`): the result object at 4097 is not
aligned to 8 at the placement `plMis`, so no resolution of the address
for the store exists. -/
theorem mis_envWrong {E : EnvSpec} {log : List Event} {bs : List AByte} {k : Cont} :
    Step LS E log (.ret (.agg bs) k aMis [] mMis) none .envWrong :=
  .retOutMemGone (fun _ _ _ _ _ h => nomatch h) rfl (fun h => nomatch h) rfl rfl (by
    rintro ⟨b, off, blk, hr, -, -⟩
    cases hr with
    | blk _ _ _ _ hal =>
      have := hal plMis mis_placement
      simp [Mem.locOf, Ptr.loc, plMis] at this
      exact absurd this (by decide))

def ρMis : Cfg.Temps := (Cfg.Temps.init.set ⟨.ptr, ⟨1⟩⟩ (.ptr (.blk 1 1 .whole))).set ⟨.ptr, ⟨2⟩⟩ (.ptr (.blk 2 0 .whole))

theorem noVolMis {b : BlockId} {off n : Nat} : NoVolHit mMis b off n :=
  NoVolHit.of_none fun blk hb j k h => by
    simp only [mMis, SemTestsRetMem.mem, blocksOf] at hb
    split at hb
    · cases hb; simp [Block.VolatileAt, sBlk] at h
    · split at hb
      · cases hb; simp [Block.VolatileAt, dst25, bufBlk] at h
      · split at hb
        · cases hb; simp [Block.VolatileAt, src2, srcBlk, bufBlk] at h
        · cases hb

/-- **... though `Lc`'s copy into it steps**: the lowered `copy` resolves
its pointers at alignment 1. -/
theorem mis_lc_copy : ∃ m', InstrStep G ρMis (.copy (.temp ⟨1⟩) (.temp ⟨2⟩) 24 []) mMis ρMis m' :=
  ⟨_, .copy (pd := .blk 1 1 .whole) (ps := .blk 2 0 .whole) (bd := 1) (od := 1) (bs := 2) (os := 0)
    (blkd := dst25) (blks := src2) (by decide) (fun _ h => nomatch h) (by decide) (by decide)
    (.blk rfl rfl rfl (by decide) fun _ _ => Nat.mod_one _) (.blk rfl rfl rfl (by decide) fun _ _ => Nat.mod_one _)
    rfl (Block.writableBytes_of_constFree rfl rfl 1 24) rfl (.inl (by decide)) noVolMis noVolMis⟩

/-- The same memory with `x`'s object and the result object dead. -/
def mDead : Mem := { SemTestsRetMem.mem (blocksOf { dst25 with alive := false } { src2 with alive := false }) with next := 3 }

/-- `x` bound to block 2. -/
def aX : Act := aMis.bind "x" 2

def xE : Ast.Expr := .mk (.var (.local "x")) tTy .lvalue default

/-- **With `x`'s object dead, C goes wrong at the load**, before the
return's destination check (whose failure would be the environment's
violation, `Step.retOutMemGone`): the lvalue conversion of `x` has no
step (`Red.loadAgg` needs the block alive), and the expression state
goes wrong (`Step.exprAggUB`). -/
theorem dead_wrong {E : EnvSpec} {log : List Event} {k : Cont} :
    Step LS E log (.expr (.op (.conv .lvalue xE false false []) tTy [.loc (.blk 2 0 .whole) []]) .ret k aX [] mDead)
      none .wrong := by
  refine CStep.wrong_of_aggStuck (K := fun x => x) CStep.IsCtx.id ⟨_, _, _, rfl, by simp [RExpr.done],
    Progress.aggOK_in (T := LS.target) (cs := LS.comps aX.unit) (n := .conv .lvalue xE false false []) (ty := tTy)
      ⟨rfl, fun h => ?_, ⟨0, rfl⟩, rfl⟩ _, ?_⟩
  · cases h with
    | here h => cases h
    | elem h => cases h
    | @member _ c i mb h hm hvm _ =>
      cases h
      have hmb : mb ∈ SemTestsRetMem.tComp.members := by
        change memberOf SemTestsRetMem.comps 0 i = some mb at hm
        simp only [memberOf] at hm
        exact Array.mem_of_getElem? hm
      simp only [SemTestsRetMem.tComp, SemTestsRetMem.mLong, List.mem_toArray, List.mem_cons, List.not_mem_nil,
        or_false] at hmb
      rcases hmb with rfl | rfl | rfl <;>
        (cases hvm with
          | here h => cases h
          | elem h => cases h
          | member h => cases h)
  · rintro ⟨r, m₁, hr⟩
    cases hr with
    | loadAgg _ _ _ _ _ hla =>
      cases hla with
      | mk hres _ =>
        cases hres with
        | blk hb hl => simp [mDead, SemTestsRetMem.mem, blocksOf] at hb; subst hb; cases hl
    | load _ hacc => cases hacc
    | loadNullptr _ ht => cases ht
    | pendLift _ hi => simp at hi
    | defer hs => simp [storeLhs] at hs

end VerifiedCC.Proof.Lower.SimRetMemCopyTests
