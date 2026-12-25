/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.C.WritableTactics
import VerifiedCCSpec.C.Step
import VerifiedCC.C.SemTests
import VerifiedCC.C.SemTestsVolatileTactics
import VerifiedCC.C.InitOrderFacts
import VerifiedCC.C.VolChecks
import VerifiedCC.IR.Instr.LoadV

/-!
# Semantics tests of volatile accesses (milestone 4)

One test per rule of docs/C-SEMANTICS.md, *Volatile accesses*
(`VolStep`, `Step.vol`, `Step.volUB`, `Step.initVol`, `Step.initZeroVol`,
`CallStep.internalVol`, `Step.callInVol`, `recordEv`). Like
`SemTests.lean`, they import only the definitions.

The object is an 8-byte block, revealed at 16 (not exposed); the
accesses are to the `int` at offset 4 (address 20), so the address in
the event is the block's plus the offset.
-/

namespace VerifiedCC.C.SemTestsVolatile

open LeanCFrontend LeanCFrontend.Ast

abbrev T : Target := Target.x86_64_linux

def L : Linked := { target := T, profile := fun _ => VerifiedCC.C.Profile.base, units := [] }

def intTy : QualType := .mk (.int .int) {} none
def vintTy : QualType := .mk (.int .int) { volatile := true } none

/-- An lvalue of type `t` (its node does not matter to the rules). -/
def lv (t : QualType) : Ast.Expr := .mk (.var (.global "v")) t .lvalue default
def rv (t : QualType) : Ast.Expr := .mk (.intConst 0) t .rvalue default

def zeros : Nat → AByte := fun _ => .int 0

/-- `volatile unsigned char[size]`, the declared type of a volatile
object of `size` bytes that the test names no type for. -/
def vBytes (size : Nat) : DeclTy := SemTests.fixTy (SemTests.fxArr (SemTests.fxQ .uchar { volatile := true }) size)

/-- A live block of `size` bytes, alignment 4, revealed at 16 (not
exposed or shared), with the bytes `contents`: a volatile object, of
declared type `ty` (by default `vBytes size`). -/
def blk (size : Nat) (contents : Nat → AByte := zeros) (ty : DeclTy := vBytes size) : Block :=
  { size, align := 4, contents, alive := true, addr := some 16, exposed := false, born := 0,
    died := none, shared := false, kind := .object true, owner := .unit, ty }

def mem (size : Nat := 8) (contents : Nat → AByte := zeros) (ty : DeclTy := vBytes size) : Mem :=
  { blocks := fun b => if b = 0 then some (blk size contents ty) else none, next := 1, clock := 1, retMasks := [], handoffViews := [], vaSlots := fun _ _ => none, ambRep := id, vaLive := fun _ _ => false }

/-- See `Mem.Reveal.known`. -/
theorem reveal_update_known {m : Mem} {b : BlockId} {bk : Block} {a off : Nat} {bs : List AByte}
    (hal : bk.alive) (ha : bk.addr = some a) :
    ∃ m₁ base, (m.update b (Mem.setBytes bk off bs)).Reveal b m₁ base :=
  ⟨_, _, .known (blk := Mem.setBytes bk off bs) (by simp [Mem.update]) (by simpa [Mem.setBytes] using hal) (by simpa [Mem.setBytes] using ha)⟩

/-- A block revealed at `a` is placed at `a`. -/
theorem placed {m : Mem} {b : BlockId} {bk : Block} {a : Nat} {pl : BlockId → Nat} (hb : m.blocks b = some bk)
    (ha : bk.addr = some a) (h : m.Consistent pl) : pl b = a :=
  (h.1 b bk hb).2.2.2 a ha

/-- An access at offset `off` of block 0, revealed at 16, is aligned to
`al` if `al` divides `16 + off`. -/
theorem aligned0 {m : Mem} {bk : Block} {off al : Nat} (hb : m.blocks 0 = some bk) (ha : bk.addr = some 16)
    (hal : (16 + off) % al = 0) : m.Aligned (.blk 0 off .whole) al := fun _ hc => by
  simp only [Mem.locOf, Ptr.loc, placed hb ha hc.1]; exact hal

theorem resolve4 {size : Nat} {contents : Nat → AByte} {ty : DeclTy} (hs : 8 ≤ size) :
    (mem size contents ty).Resolve (.blk 0 4 .whole) 4 4 0 4 :=
  .blk rfl rfl rfl (by simp [blk]; omega) (aligned0 rfl rfl (by decide))

theorem reveal16 {size : Nat} {contents : Nat → AByte} {ty : DeclTy} {off : Nat} :
    ((mem size contents ty).commit (.blk 0 off .whole) true).Reveal 0 (mem size contents ty) 16 :=
  .known rfl rfl rfl

/-- Integer bytes expose nothing. -/
theorem exposeInts (m : Mem) : ∀ l : List (BitVec 8), Mem.ExposeFrags m (l.map .int) m
  | [] => .nil
  | _ :: l => .other (fun _ _ h => by cases h) (exposeInts m l)

def vload : RExpr := .op (.conv .lvalue (lv vintTy) false false []) intTy [.loc (.blk 0 4 .whole) []]
def vstore (v : Val) (fp : Footprint) : RExpr :=
  .op (.assign (lv vintTy) (rv intTy)) intTy [.loc (.blk 0 4 .whole) [], .val v fp]

/-- An `int` as an ABI value is its 32 bits. -/
theorem volAbi_int {es : Array LeanCFrontend.Ast.EnumInfo} {m m' : Mem} {x : Int} {av : AbiVal} (h : VolAbi T es m (.int .int) (.int x) m' av) :
    av = .mk 32 (BitVec.ofInt 32 x) := by
  generalize hc : CType.int IntKind.int = t at h
  cases h with
  | @int k x' n hn =>
    cases hc
    have : n = 4 := by simp [scalarSize, T, Target.x86_64_linux] at hn; omega
    subst this
    rfl
  | enum => cases hc

/-! ### Reads -/

/-- The bytes of `volatile int v = 7`, at offset 4. -/
def seven : Nat → AByte := fun i => if i = 4 then .int 7 else .int 0

/-- The declared type of the object `seven` is in: `volatile int[2]`, `v`
its second element. -/
def vI2 : DeclTy := SemTests.fixTy (SemTests.fxArr vintTy 2)

theorem seven_bytes {ty : DeclTy} : Mem.getBytes (blk 8 seven ty) 4 4 = ([7, 0, 0, 0] : List (BitVec 8)).map .int := rfl

theorem decode7 {ty : DeclTy} : Mem.Decode ((mem 8 seven ty).commit (.blk 0 4 .whole) true) (.int 4 true) (Mem.getBytes (blk 8 seven ty) 4 4)
    (mem 8 seven ty) (.int 7) := by
  rw [seven_bytes]; exact .int (exposeInts _ [7, 0, 0, 0]) rfl

/-- **A volatile read sees the value stored** (the object is private: not
exposed or shared, so nothing else may have changed it): `v` holding 7
reads 7, the event has the address 20 (the block's 16 plus the offset
4) and the 32-bit value 7, and the object's bytes are unchanged. -/
theorem vol_read_stored_value {a : Act} :
    VolStep L a vload (mem 8 seven vI2) (.vol false 20 (.mk 32 7)) (.val (.int 7) [⟨false, 0, 4, 4, false, false, false, .plain⟩]) (mem 8 seven vI2) :=
  .load (c := .int 4 true) (al := 4) (b := 0) (off := 4) (base := 16) rfl rfl
    (.ofLoad (.mk (resolve4 (Nat.le_refl _)) rfl decode7) (by simp)) (by simp [WriteClash]) (reveal16 (off := 4)) (.int rfl)

/-- **A volatile read has no other value:** every read of `v` holding 7
yields 7 (the environment does not choose it). -/
theorem vol_read_only_stored {a : Act} (ev : Event) (v : Val) (fp : Footprint) (m' : Mem)
    (h : VolStep L a vload (mem 8 seven vI2) ev (.val v fp) m') : v = .int 7 := by
  cases h with
  | load _ hacc hl =>
    cases hacc
    cases hl with
    | wide _ hl₁ _ hp _ =>
      cases hl₁ with
      | mk hr _ _ =>
        cases hr
        cases hp with
        | mk hb _ _ hex =>
          obtain ⟨i, -, hu⟩ := hex
          simp only [mem, ↓reduceIte, Option.some.injEq] at hb
          subst hb
          simp only [blk, seven] at hu; split at hu <;> cases hu
    | other _ hl =>
    cases hl with
    | mk hr hb hd =>
      cases hr
      simp only [mem, ↓reduceIte, Option.some.injEq] at hb
      subst hb
      have hd' : Mem.Decode _ (.int 4 true) (([7, 0, 0, 0] : List (BitVec 8)).map .int) _ v := hd
      cases hd' with
      | int _ hi => simp [Mem.intBytes, Mem.intByte] at hi; subst hi; rfl
      | indet _ _ _ hi => simp [Mem.intBytes, Mem.intByte] at hi

/-- `volatile unsigned char`, read at offset 4 of block 0 (never written). -/
def vucTy : QualType := .mk (.int .uchar) { volatile := true } none
def ucTy : QualType := .mk (.int .uchar) {} none
def vcload : RExpr := .op (.conv .lvalue (lv vucTy) false false []) ucTy [.loc (.blk 0 4 .whole) []]
def undefs : Nat → AByte := fun _ => .undef

/-- **A volatile character read of a never-written byte picks it** (the
indeterminate-read fix's C1, `Mem.LoadChar.pick` through `VolStep.load`):
the event carries the picked byte `x`, the value read is `x`, and the
byte is written back, so the object now holds `x` (C17 5.1.2.3p6: the
access is observable; 6.2.6.1p5: a character lvalue is exempt from the trap-representation rule). -/
theorem vol_char_pick {a : Act} (x : BitVec 8) :
    ∃ fp, VolStep L a vcload (mem 8 undefs) (.vol false 20 (.mk 8 (BitVec.ofInt 8 (intOfBytes false [x]))))
      (.val (.int (intOfBytes false [x])) fp) ((mem 8 undefs).update 0 (Mem.setBytes (blk 8 undefs) 4 [.int x])) ∧
    (((mem 8 undefs).update 0 (Mem.setBytes (blk 8 undefs) 4 [.int x])).blocks 0).map (·.contents 4) = some (.int x) :=
  ⟨_, .load (c := .int 1 false) (al := 1) (b := 0) (off := 4) (base := 16) rfl rfl
    (.char (.pick (.mk (.blk rfl rfl rfl (by simp [blk, Chunk.size]) (aligned0 rfl rfl (by decide))) rfl
      (.indet (by simp [Mem.getBytes, blk, undefs]) (by simp [Mem.getBytes, blk, undefs])
        (.other (fun _ _ h => by simp [Mem.getBytes, blk, undefs, Chunk.size] at h) .nil) rfl)) rfl rfl rfl))
    (by simp [WriteClash])
    (.known (blk := Mem.setBytes (blk 8 undefs) 4 [.int x]) (by simp [Mem.update, Mem.commit]) rfl rfl)
    (.int rfl),
   by simp [Mem.update, Mem.setBytes]⟩

/-- **A volatile read is not a silent step:** no redex rule (`Red.load`
asks a non-volatile lvalue) has a step for it, so it cannot happen
without its event. -/
theorem vol_read_not_silent (a : Act) (r' : RExpr) (m' : Mem) : ¬ Red ⟨L, a⟩ vload (mem 8 zeros vI2) r' m' := by
  refine VerifiedCC.C.noStep_of_imm (by simp [RExpr.done]) (by simp) (fun r' m' h hnp => ?_) _ _
  cases h with
  | defer => exact hnp _ _ rfl
  | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
  | load hv => revert hv; decide
  | loadNullptr hv => revert hv; decide
  | loadAgg hv => revert hv; decide

/-- **Nor is a volatile store** (issue #79): no redex rule has a step for
`v = 5` (`Red.assign` asks a non-volatile left operand), so it cannot
store without its event (`VolStep.store`, `vol_store_event`). -/
theorem vol_store_not_silent (a : Act) (v : Val) (fp : Footprint) (r' : RExpr) (m' : Mem) :
    ¬ Red ⟨L, a⟩ (vstore v fp) (mem 8 zeros vI2) r' m' := by
  refine VerifiedCC.C.noStep_of_imm (by simp [RExpr.done]) (by simp) (fun r' m' h hnp => ?_) _ _
  cases h with
  | defer => exact hnp _ _ rfl
  | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
  | compoundRead _ _ _ hd => simp [RExpr.done] at hd
  | assign hv => revert hv; decide
  | assignNullptr hv => revert hv; decide
  | assignAgg hv => revert hv; decide

/-! `int *volatile p = &x; *p`, with `x` private: block 0 is `p` (8
bytes, revealed at 16), holding the pointer to block 1, `x` (revealed at
32, not exposed). -/

def ptrTy : QualType := .mk (.pointer intTy) {} none
def vptrTy : QualType := .mk (.pointer intTy) { volatile := true } none

def blkP : Block :=
  { size := 8, align := 8, contents := fun i => .frag (.blk 1 0 .whole) i, alive := true, addr := some 16,
    exposed := false, born := 0, died := none, kind := .object true, owner := .unit,
    ty := SemTests.fixTy vptrTy }

def blkX : Block :=
  { size := 4, align := 4, contents := zeros, alive := true, addr := some 32, exposed := false, born := 0,
    died := none, kind := .object true, owner := .unit, ty := SemTests.fxInt }

def memP : Mem :=
  { blocks := fun b => if b = 0 then some blkP else if b = 1 then some blkX else none, next := 2, clock := 1, retMasks := [], handoffViews := [], vaSlots := fun _ _ => none, ambRep := id, vaLive := fun _ _ => false }

def pload : RExpr := .op (.conv .lvalue (lv vptrTy) false false []) ptrTy [.loc (.blk 0 0 .whole) []]

/-- **A volatile read keeps the pointer's provenance:** reading `p` gives
the pointer to `x` it holds, though `x` was never exposed (a read is not
an integer-to-pointer conversion), and `*p` then loads `x`. The event has
`x`'s address, 32, as its value (`VolAbi`). -/
theorem vol_read_ptr_provenance {a : Act} :
    ∃ m', VolStep L a pload memP (.vol false 16 (.mk 64 32)) (.val (.ptr (.blk 1 0 .whole)) [⟨false, 0, 0, 8, false, false, false, .plain⟩]) m' ∧
      ∃ m'' v, m'.Load (.int 4 true) 4 (.blk 1 0 .whole) 1 0 m'' v := by
  refine ⟨_, .load (c := .ptr) (al := 8) (b := 0) (off := 0) (base := 16) rfl rfl
    (.ofLoad (.mk (.blk rfl rfl rfl (by decide) (aligned0 rfl rfl (by decide))) rfl (.ptrWhole (by decide))) (by simp)) (by simp [WriteClash])
    (.known rfl rfl rfl) (.ptr (show memP.LivePtr (.blk 1 0 .whole) from ⟨_, rfl, rfl⟩) (.blk (.known rfl rfl rfl)) rfl), ?_⟩
  refine ⟨_, _, .mk (.blk rfl rfl rfl (by decide) fun pl hc => ?_) rfl (.int (exposeInts _ [0, 0, 0, 0]) rfl)⟩
  simp only [Mem.locOf, Ptr.loc, placed (b := 1) rfl rfl hc.1]

/-! #### A volatile `double` read

`volatile double d` holding the NaN `0xFFF8000000000001` (a payload, the
sign bit set), at offset 0: the read makes an event with the 64 bits of
its pattern unchanged (`VolAbi.f64`), at address 16. -/

def nanPat : BitVec 64 := 0xFFF8000000000001
def nanBytes : List (BitVec 8) := [1, 0, 0, 0, 0, 0, 0xF8, 0xFF]
def nanD : Nat → AByte := fun i => .int (nanBytes.getD i 0)
def dblTy : QualType := .mk (.float .double) {} none
def vdblTy : QualType := .mk (.float .double) { volatile := true } none
def vdload : RExpr := .op (.conv .lvalue (lv vdblTy) false false []) dblTy [.loc (.blk 0 0 .whole) []]

theorem vol_read_double {a : Act} :
    VolStep L a vdload (mem 8 nanD (SemTests.fixTy vdblTy)) (.vol false 16 (.mk 64 nanPat)) (.val (.f64 nanPat) [⟨false, 0, 0, 8, false, false, false, .plain⟩])
      (mem 8 nanD (SemTests.fixTy vdblTy)) := by
  have hb : Mem.getBytes (blk 8 nanD (SemTests.fixTy vdblTy)) 0 8 = nanBytes.map .int := rfl
  have hv : fltOfBytes .f64 nanBytes = .f64 nanPat := by decide
  have hd : Mem.Decode ((mem 8 nanD (SemTests.fixTy vdblTy)).commit (.blk 0 0 .whole) true) (.flt .f64) (Mem.getBytes (blk 8 nanD (SemTests.fixTy vdblTy)) 0 8)
      (mem 8 nanD (SemTests.fixTy vdblTy)) (.f64 nanPat) := by
    rw [hb, ← hv]; exact .flt (exposeInts _ nanBytes) rfl
  exact .load (c := .flt .f64) (al := 8) (b := 0) (off := 0) (base := 16) rfl rfl
    (.ofLoad (.mk (.blk rfl rfl rfl (by decide) (aligned0 rfl rfl (by decide))) rfl hd) (by simp)) (by simp [WriteClash]) (reveal16 (off := 0)) (.f64 rfl)

/-! #### Volatile pointer accesses do not expose

`int x; int *volatile p = &x;`, then a store `p = &x` and a load of `p`:
none of them exposes `x` (`VolAbi` reveals the address for the event; it
converts nothing to an integer, TS 6010), so a later `ext()` with no
argument shares nothing (`ExposeClosure []`) and the environment cannot
write `x` (`EnvOp.write` asks `SharedAt`). -/

/-- No block is exposed or shared. -/
def Private (m : Mem) : Prop := ∀ b bk, m.blocks b = some bk → bk.exposed = false ∧ bk.shared = false

theorem private_update {m : Mem} {b : BlockId} {bk : Block} (h : Private m) (hb : m.blocks b = some bk)
    (off : Nat) (bs : List AByte) : Private (m.update b (Mem.setBytes bk off bs)) := by
  intro b' bk' h'
  simp only [Mem.update] at h'
  split at h'
  · cases h'; exact h b bk hb
  · exact h b' bk' h'

theorem private_commit {m : Mem} (h : Private m) (p : Ptr) (sd : Bool) : Private (m.commit p sd) := by
  unfold Mem.commit; split
  · split
    · exact h
    · exact h
  · exact h

theorem private_reveal {m m' : Mem} {b : BlockId} {a : Nat} (h : Private m) (hr : m.Reveal b m' a) : Private m' := by
  cases hr with
  | known => exact h
  | fresh hb =>
    intro b' bk' h'
    simp only [Mem.update] at h'
    split at h'
    · cases h'; obtain ⟨h1, h2⟩ := h _ _ hb; exact ⟨h1, h2⟩
    · exact h b' bk' h'

theorem private_revealDead {m m' : Mem} {q : Ptr} (h : Private m) (hr : m.RevealDead q m') : Private m' := by
  cases hr with
  | fresh hb =>
    intro b' bk' h'
    simp only [Mem.update] at h'
    split at h'
    · cases h'; obtain ⟨h1, h2⟩ := h _ _ hb; exact ⟨h1, h2⟩
    · exact h b' bk' h'
  | _ => exact h

theorem private_revealPtr {m m' : Mem} {p : Ptr} (h : Private m) (hr : m.RevealPtr p m') : Private m' := by
  cases hr with
  | blk hr => exact private_reveal h hr
  | addr => exact h
  | amb hr => exact private_reveal h hr

theorem private_revealFrags {m m' : Mem} {bs : List AByte} (h : Private m) (hr : m.RevealFrags bs m') : Private m' := by
  induction hr with
  | nil => exact h
  | fragLive _ hp _ ih => exact ih (private_revealPtr h hp)
  | fragDead _ hd _ ih => exact ih (private_revealDead h hd)
  | other _ _ ih => exact ih h

/-- **A volatile access's event value exposes nothing** (`VolAbi`). -/
theorem private_volAbi {es : Array LeanCFrontend.Ast.EnumInfo} {m m' : Mem} {t : CType} {v : Val} {av : AbiVal} (h : Private m) (hv : VolAbi T es m t v m' av) :
    Private m' := by
  induction hv with
  | int => exact h
  | ptr _ hr => exact private_revealPtr h hr
  | f32 | f64 => exact h
  | enum _ _ ih => exact ih

/-- A pointer-typed load exposes nothing. -/
theorem private_load_ptr {m m' : Mem} {al : Nat} {p : Ptr} {b off v} (h : Private m)
    (hl : m.Load .ptr al p b off m' v) : Private m' := by
  cases hl with
  | mk _ _ hd =>
    have hc := private_commit h p true
    generalize hk : Chunk.ptr = c at hd
    cases hd with
    | ptrWhole => exact hc
    | ptrInts _ hr => intro b' bk' h'; exact private_revealFrags hc hr b' bk' h'
    | ptrIndet _ hr => exact private_revealFrags hc hr
    | int | bool | flt | cplx | fnWhole | fnInts | fnIndet => cases hk
    | indet hne => exact absurd hk.symm hne

theorem private_store {m m' : Mem} {c : Chunk} {al : Nat} {p : Ptr} {v : Val} {b off} (h : Private m)
    (hs : m.Store c al p v b off m') : Private m' := by
  cases hs with
  | mk _ hb => exact private_update (private_commit h p true) (by unfold Mem.commit; split <;> (try split) <;> exact hb) _ _

theorem private_initialise {m m' : Mem} {c : Chunk} {al : Nat} {p : Ptr} {v : Val} {b off} (h : Private m)
    (hs : m.Initialise c al p v b off m') : Private m' := by
  cases hs with
  | mk _ hb => exact private_update (private_commit h p true) (by unfold Mem.commit; split <;> (try split) <;> exact hb) _ _

/-- **An external call with no argument shares nothing** when nothing is
exposed or shared (`Mem.ExposeClosure []`): no block is reachable. -/
theorem private_closure {m m' : Mem} (h : Private m) (hc : Mem.ExposeClosure [] m m') : m' = m := by
  cases hc with
  | done => rfl
  | step hs =>
    obtain ⟨hr, -, -, -⟩ := hs
    obtain ⟨-, ⟨bk, hb, he⟩ | ⟨v, hv, -⟩ | ⟨b', bk', -, hb', -, hsh, -⟩⟩ := hr
    · rw [(h _ _ hb).1] at he; cases he
    · cases hv
    · rw [(h _ _ hb').2] at hsh; cases hsh

/-- **So the environment cannot write `x`:** `EnvOp.write` needs the
address to be in a shared object. -/
theorem private_ext_no_write {m m' : Mem} (h : Private m) (hc : Mem.ExposeClosure [] m m') (a : Nat) (b : BlockId)
    (bk : Block) (base : Nat) : ¬ Mem.SharedAt m' a b bk base := by
  rw [private_closure h hc]
  rintro ⟨hb, -, -, hs, -⟩
  rw [(h _ _ hb).2] at hs; cases hs

theorem memP_private : Private memP := by
  intro b bk h
  simp only [memP] at h
  split at h
  · cases h; exact ⟨rfl, rfl⟩
  · split at h
    · cases h; exact ⟨rfl, rfl⟩
    · cases h

/-- **A volatile load of `p` does not expose `x`:** every step of it
leaves nothing exposed or shared. -/
theorem vol_ptr_load_private {a : Act} (ev : Event) (r' : RExpr) (m' : Mem) (h : VolStep L a pload memP ev r' m') : Private m' := by
  cases h with
  | load _ hacc hl _ hr hv =>
    cases hacc
    cases hl with
    | wide _ _ _ hpk =>
      -- No byte of `memP` is indeterminate, so there is nothing to pick.
      cases hpk with
      | mk hb _ _ hex =>
        obtain ⟨i, -, hu⟩ := hex
        simp only [memP] at hb
        split at hb
        · cases hb; simp [blkP] at hu
        · split at hb
          · cases hb; simp [blkX, zeros] at hu
          · cases hb
    | other _ hl => exact private_volAbi (private_reveal (private_load_ptr memP_private hl) hr) hv

def pstore : RExpr := .op (.assign (lv vptrTy) (rv ptrTy)) ptrTy [.loc (.blk 0 0 .whole) [], .val (.ptr (.blk 1 0 .whole)) []]

/-- **Nor does a volatile store `p = &x`.** -/
theorem vol_ptr_store_private {a : Act} (ev : Event) (r' : RExpr) (m' : Mem) (h : VolStep L a pstore memP ev r' m') :
    Private m' := by
  cases h with
  | store _ hacc _ hs _ hr hv =>
    cases hacc
    exact private_volAbi (private_reveal (private_store memP_private hs) hr) hv

/-- The volatile store `p = &x` has the event with `x`'s address. -/
theorem vol_ptr_store_event {a : Act} : ∃ m', VolStep L a pstore memP (.vol true 16 (.mk 64 32))
    (.val (.ptr (.blk 1 0 .whole)) [⟨true, 0, 0, 8, false, false, false, .plain⟩]) m' := by
  refine ⟨_, .store (c := .ptr) (al := 8) (b := 0) (off := 0) (base := 16) rfl rfl ?_
    (.mk (.blk rfl rfl rfl (by decide) (aligned0 rfl rfl (by decide))) rfl (by writable_bytes) rfl) ?_ (.known rfl rfl rfl)
    (.ptr ⟨_, rfl, rfl⟩ (.blk (.known rfl rfl rfl)) rfl)⟩
  · rintro i j f g - hf hg ⟨x, hx, -⟩
    match i, hf with
    | 0, hf => simp at hf; subst hf; simp at hx
    | 1, hf => simp at hf; subst hf; simp at hx
  · rintro ⟨x, hx, -⟩; simp at hx

/-- **Nor does the initialisation `int *volatile p = &x;`:** every step
of it with its event leaves nothing exposed or shared, so a following
`ext()` cannot write `x`. -/
theorem vol_ptr_init_private (E : EnvSpec) (log : List Event) (a : Act) (k : Cont) (l : Option Event) (m' : Mem)
    (h : Step L E log (.expr (.val (.ptr (.blk 1 0 .whole)) []) (.init 0 0 vptrTy) k a [] memP) l (.stmt .null k a [] m')) :
    Private m' ∧ ∀ m'', Mem.ExposeClosure [] m' m'' → ∀ ad bk base, ¬ Mem.SharedAt m'' ad 1 bk base := by
  have hp : Private m' := by
    cases h with
    | initV _ hv => cases hv
    | initVol _ _ hi hr hv => exact private_volAbi (private_reveal (private_initialise memP_private hi) hr) hv
    | initNullptr ht => cases ht
    | call _ hc =>
      generalize hs : State.stmt Stmt.null k a [] m' = s at hc
      cases hc <;> simp at hs
  exact ⟨hp, fun m'' hc ad bk base => private_ext_no_write hp hc ad 1 bk base⟩

/-- The initialisation `int *volatile p = &x;` has the event with `x`'s
address. -/
theorem vol_ptr_init_event (E : EnvSpec) (log : List Event) (a : Act) (k : Cont) :
    ∃ m', Step L E log (.expr (.val (.ptr (.blk 1 0 .whole)) []) (.init 0 0 vptrTy) k a [] memP)
      (some (.vol true 16 (.mk 64 32))) (.stmt .null k a [] m') :=
  ⟨_, .initVol (c := .ptr) (al := 8) (base := 16) rfl rfl
    (.mk (.blk rfl rfl rfl (by decide) (aligned0 rfl rfl (by decide))) rfl rfl) (.known rfl rfl rfl)
    (.ptr ⟨_, rfl, rfl⟩ (.blk (.known rfl rfl rfl)) rfl)⟩

/-! #### Placement-dependent undefined behaviour

`volatile _Bool v` (block 0, revealed at 16) holds the low byte of a
pointer to the `char` block 1, whose address is not revealed. Reading `v`
reads that byte: 0 or 1 for some placements, a non-value representation
for others (C11 6.2.6.1p5). The placement is the implementation's choice,
so the read is undefined (`Step.volUB` with `Mem.RevealMore`, as
`RedUB.placed` has it for the non-volatile read), although some placement
gives it a step. -/

/-- A memory of blocks 0 and 1 at most, of at most 8 bytes each, is
consistent with a placement that puts block 1 at least 8 bytes above
block 0, each aligned, in range, and at its revealed address. -/
theorem consistent2 {m : Mem} {pl : BlockId → Nat}
    (h : ∀ b bk, m.blocks b = some bk → (b = 0 ∨ b = 1) ∧ bk.size ≤ 8 ∧ pl b % bk.align = 0 ∧ 0 < pl b ∧
      pl b + bk.size ≤ Mem.addrBound ∧ ∀ a, bk.addr = some a → pl b = a)
    (hpl : pl 0 + 8 ≤ pl 1) (hc : m.constraints = []) : m.Consistent pl := by
  refine ⟨fun b bk hb => ?_, fun b b' bk bk' hne hb hb' _ _ => ?_, fun c hc' => by simp [hc] at hc'⟩
  · obtain ⟨-, -, h0, h1, h2, h3⟩ := h b bk hb
    exact Block.placed_of_le h0 h1 h2 h3
  obtain ⟨h0 | h0, hs, -⟩ := h b bk hb <;> obtain ⟨h1 | h1, hs', -⟩ := h b' bk' hb' <;> subst h0 <;> subst h1
  · exact absurd rfl hne
  · left; omega
  · right; omega
  · exact absurd rfl hne

/-- `consistent2`'s placement (see `Mem.placement_of_bounded`). -/
theorem placement2 {m : Mem} {pl : BlockId → Nat}
    (h : ∀ b bk, m.blocks b = some bk → (b = 0 ∨ b = 1) ∧ bk.size ≤ 8 ∧ pl b % bk.align = 0 ∧ 0 < pl b ∧
      pl b + bk.size ≤ Mem.addrBound ∧ ∀ a, bk.addr = some a → pl b = a)
    (hpl : pl 0 + 8 ≤ pl 1) (hc : m.constraints = []) : m.Placement pl :=
  Mem.placement_of_bounded (consistent2 h hpl hc) fun b bk hb => (h b bk hb).2.2.2.2.1

def boolTy : QualType := .mk (.int .bool) {} none
def vboolTy : QualType := .mk (.int .bool) { volatile := true } none

/-- Block 0: one byte at 16 holding the low byte of a pointer to block 1,
of declared type `ty` (by default a `volatile _Bool`). -/
def bBlk0 (ty : DeclTy := SemTests.fixTy vboolTy) : Block :=
  { size := 1, align := 1, contents := fun _ => .frag (.blk 1 0 .whole) 0, alive := true, addr := some 16, exposed := false,
    born := 0, died := none, kind := .object true, owner := .unit, ty }

def bBlk1 : Block :=
  { size := 1, align := 1, contents := zeros, alive := true, addr := none, exposed := false, born := 0, died := none, kind := .object true, owner := .unit, ty := SemTests.fxChar }

def bmem (ty : DeclTy := SemTests.fixTy vboolTy) : Mem :=
  { blocks := fun b => if b = 0 then some (bBlk0 ty) else if b = 1 then some bBlk1 else none, next := 2, clock := 1, retMasks := [], handoffViews := [], vaSlots := fun _ _ => none, ambRep := id, vaLive := fun _ _ => false }

def vbload : RExpr := .op (.conv .lvalue (lv vboolTy) false false []) boolTy [.loc (.blk 0 0 .whole) []]

/-- `bmem` with block 1 placed at `a`. -/
def bmemAt (a : Nat) (ty : DeclTy := SemTests.fixTy vboolTy) : Mem :=
  (bmem ty).update 1 { bBlk1 with addr := some a }

theorem bmem_consistent {ty : DeclTy} (a : Nat) (ha : 24 ≤ a) (hb : a < 2 ^ 40) :
    (bmem ty).Consistent (fun b => if b = 1 then a else 16) := by
  refine consistent2 (fun b bk h => ?_) (by simp; omega) rfl
  simp only [bmem] at h
  split at h
  · cases h; subst_vars; simp [bBlk0, Mem.addrBound]
  · split at h
    · cases h; subst_vars; simp [bBlk1, Mem.addrBound]; omega
    · cases h

theorem bmem_valid {ty : DeclTy} (a : Nat) (ha : 24 ≤ a) (hb : a < 2 ^ 40) :
    (bmem ty).ValidAddr 1 bBlk1 a := by
  refine ⟨Nat.mod_one _, by omega, by simp [bBlk1, Mem.addrBound]; omega, fun b' bk' a' hne hb' ha' _ => ?_,
    _, Mem.placement_of_bounded (bmem_consistent a ha hb) (fun b bk h => by
      simp only [bmem] at h
      split at h
      · cases h; subst_vars; simp [bBlk0, Mem.addrBound]
      · split at h
        · cases h; subst_vars; simp [bBlk1, Mem.addrBound]; omega
        · cases h), by simp⟩
  by_cases h0 : b' = 0
  · subst h0; simp [bmem] at hb'; subst hb'; simp [bBlk0] at ha'; subst ha'; right; simp [bBlk0]; omega
  · simp [bmem, h0, hne] at hb'

theorem bmem_reveal {ty : DeclTy} (a : Nat) (ha : 24 ≤ a) (hb : a < 2 ^ 40) :
    (bmem ty).Reveal 1 (bmemAt a ty) a :=
  .fresh rfl rfl rfl (bmem_valid a ha hb)

/-- The byte read, once block 1 is at `a`: the low byte of `a`. -/
theorem bmem_byte {ty : DeclTy} (a : Nat) (m' : Mem)
    (h : Mem.ExposeFrags (bmemAt a ty) [.frag (.blk 1 0 .whole) 0] m') :
    Mem.intBytes m' [.frag (.blk 1 0 .whole) 0] = some [(bytesOfInt 8 a).getD 0 0] := by
  cases h with
  | fragDead hd => exact absurd ⟨_, rfl, rfl⟩ hd
  | other hne => exact absurd rfl (hne _ _)
  | fragLive _ hp hr =>
    cases hr
    cases hp with
    | blk hb _ he =>
      cases he with
      | mk hrev hb' =>
        cases hrev with
        | fresh hb₁ _ ha => simp [bmemAt, Mem.update] at hb₁; subst hb₁; cases ha
        | known hb₁ _ _ =>
          simp [bmemAt, Mem.update] at hb₁ hb'; subst hb₁; subst hb'
          simp [Mem.intBytes, Mem.intByte, Mem.fragAddr, Mem.norm, Mem.update, bBlk1]

/-- **Some placement gives the read a step:** block 1 at `0x1000`, whose
low byte is 0, makes `v` read 0. -/
theorem vol_bool_some_placement {a : Act} : ∃ ev r' m', VolStep L a vbload bmem ev r' m' := by
  have hd : Mem.Decode (bmem.commit (.blk 0 0 .whole) true) .bool (Mem.getBytes bBlk0 0 1)
      ((bmemAt 0x1000).update 1 { bBlk1 with addr := some 0x1000, exposed := true }) (.int 0) := by
    refine .bool (v := 0) (.fragLive ⟨_, rfl, rfl⟩ (.blk rfl (by decide) (.mk (bmem_reveal 0x1000 (by decide) (by decide))
      rfl)) .nil) ?_ (by decide)
    simp [Mem.getBytes, bBlk0, Mem.intBytes, Mem.intByte, Mem.fragAddr, Mem.norm, Mem.update, bmemAt]
    decide
  exact ⟨_, _, _, .load (c := .bool) (al := 1) (b := 0) (off := 0) (base := 16) rfl rfl
    (.ofLoad (.mk (.blk rfl rfl rfl (by decide) (fun _ _ => Nat.mod_one _)) rfl hd) (by simp)) (by simp [WriteClash]) (.known rfl rfl rfl) (.int rfl)⟩

/-- **Another has none:** block 1 at `0x1002`, whose low byte is 2, a
non-value representation of `_Bool`. -/
theorem vol_bool_no_step {a : Act} : ¬ ∃ ev r' m', VolStep L a vbload (bmemAt 0x1002) ev r' m' := by
  rintro ⟨ev, r', m', h⟩
  cases h with
  | load _ hacc hl =>
    cases hacc
    obtain ⟨_, _, hl⟩ := hl.toLoad
    cases hl with
    | mk hr hb hd =>
      cases hr
      simp only [bmemAt, bmem, Mem.update] at hb
      simp at hb; subst hb
      change Mem.Decode (bmemAt 0x1002) .bool [.frag (.blk 1 0 .whole) 0] _ _ at hd
      generalize hk : Chunk.bool = c at hd
      cases hd with
      | bool he hi hv =>
        rw [bmem_byte _ _ he] at hi
        cases hi
        exact absurd hv (by decide)
      | flt | cplx => cases hk
      | indet _ _ he hi => rw [bmem_byte _ _ he] at hi; cases hi
      | ptrWhole | ptrInts | ptrIndet | int | fnWhole | fnInts | fnIndet => cases hk

/-- **So the read is undefined** (`Step.volUB`, with the placement of
block 1 at `0x1002`). -/
theorem vol_bool_placement_ub (E : EnvSpec) (log : List Event) (a : Act) (k : Cont) :
    Step L E log (.expr vbload .discard k a [] bmem) none .wrong :=
  .volUB (r' := .hole []) (e' := .hole []) .here
    (by refine ⟨rfl, ?_⟩; first | exact ⟨rfl, id⟩ | rfl)
    (.reveal (.step (bmem_reveal 0x1002 (by decide) (by decide)) .refl)) vol_bool_no_step

/-! #### A `_Bool` byte other than 0 and 1

A `volatile _Bool` object (block 0, revealed at 16) whose byte is 2, a
non-value representation of `_Bool` on the model's target (the AMD64
psABI's one-byte `_Bool` holds only 0 and 1; C17 6.2.5p2 requires 0 and
1 to be representable, and 6.2.6.1p5 makes the read undefined once the
representation is a non-value one): its volatile read has no step
(`Mem.Decode.bool` asks a byte of at most 1), so the read is undefined
(`Step.volUB`), never a defined value. This is the semantics' rule; the
intake refuses volatile `_Bool` objects (`Slice.volObjTy`, #1387 round
3), so no accepted program has one. -/

/-- Block 0 of `bmem`, holding the byte 2. -/
def b2Blk : Block := { bBlk0 with contents := fun _ => .int 2 }

/-- The memory of block 0 alone, `b2Blk`. -/
def b2mem : Mem := { bmem with blocks := fun b => if b = 0 then some b2Blk else none, next := 1 }

/-- **The byte 2 has no volatile read.** -/
theorem vol_bool_byte2_no_step {a : Act} : ¬ ∃ ev r' m', VolStep L a vbload b2mem ev r' m' := by
  rintro ⟨ev, r', m', h⟩
  cases h with
  | load _ hacc hl =>
    cases hacc
    obtain ⟨_, _, hl⟩ := hl.toLoad
    cases hl with
    | mk hr hb hd =>
      cases hr
      simp only [b2mem] at hb
      simp at hb; subst hb
      change Mem.Decode b2mem .bool [.int 2] _ _ at hd
      generalize hk : Chunk.bool = c at hd
      cases hd with
      | bool he hi hv =>
        cases he with
        | other _ he' =>
          cases he'
          simp [Mem.intBytes, Mem.intByte] at hi
          subst hi; exact absurd hv (by decide)
      | flt | cplx => cases hk
      | indet _ _ he hi =>
        cases he with
        | other _ he' => cases he'; simp [Mem.intBytes, Mem.intByte] at hi
      | ptrWhole | ptrInts | ptrIndet | int | fnWhole | fnInts | fnIndet => cases hk

/-- **So the read is undefined** (`Step.volUB`, with nothing revealed). -/
theorem vol_bool_byte2_ub (E : EnvSpec) (log : List Event) (a : Act) (k : Cont) :
    Step L E log (.expr vbload .discard k a [] b2mem) none .wrong :=
  .volUB (r' := .hole []) (e' := .hole []) .here
    (by refine ⟨rfl, ?_⟩; first | exact ⟨rfl, id⟩ | rfl)
    (.reveal .refl) vol_bool_byte2_no_step

/-! ### Stores -/

/-- **A volatile store is an event with the stored value,** and stores it:
`v = 5` at offset 4 has the event `(write, 20, 5)`, and the object then
holds 5 there. -/
theorem vol_store_event {a : Act} :
    ∃ m', VolStep L a (vstore (.int 5) []) (mem 8 zeros vI2) (.vol true 20 (.mk 32 5)) (.val (.int 5) [⟨true, 0, 4, 4, false, false, false, .plain⟩]) m' ∧
      ∀ blk', m'.blocks 0 = some blk' → Mem.getBytes blk' 4 4 = [.int 5, .int 0, .int 0, .int 0] := by
  refine ⟨_, .store (c := .int 4 true) (al := 4) (b := 0) (off := 4) (base := 16) rfl rfl ?_
    (.mk (resolve4 (Nat.le_refl _)) rfl (by writable_bytes) rfl) ?_ (.known rfl rfl rfl) (.int rfl), ?_⟩
  · rintro i j f g - hf hg ⟨x, hx, -⟩
    match i, hf with
    | 0, hf => simp at hf; subst hf; simp at hx
    | 1, hf => simp at hf; subst hf; simp at hx
  · rintro ⟨x, hx, -⟩; simp at hx
  · intro blk' h
    simp only [Mem.update, Mem.commit, ↓reduceIte, Option.some.injEq] at h
    subst h
    decide

/-- **The store's event has the stored value:** `v = 5` makes no event
with another value. -/
theorem vol_store_value_is_event {a : Act} (addr : Nat) (r' : RExpr) (m' : Mem) :
    ¬ VolStep L a (vstore (.int 5) []) (mem 8 zeros vI2) (.vol true addr (.mk 32 6)) r' m' := by
  intro h
  cases h with
  | store _ hacc _ _ _ _ hta =>
    cases hacc
    have := volAbi_int hta
    simp at this

def vload1 : RExpr := .op (.conv .lvalue (lv vintTy) false false []) intTy [.loc (.blk 0 1 .whole) []]

/-- A placement of `mem` at 16. -/
theorem consistent16 {ty : DeclTy} : (mem 8 zeros ty).Consistent (fun _ => 16) := by
  refine ⟨fun b blk' hb => ?_, fun b b' _ _ hne hb hb' _ _ => ?_, fun c hc => by simp [mem] at hc⟩
  · by_cases h : b = 0
    · subst h; simp only [mem, ↓reduceIte, Option.some.injEq] at hb; subst hb; simp [blk, Mem.addrBound, Block.Fits]
    · simp [mem, h] at hb
  · by_cases h : b = 0
    · subst h
      by_cases h' : b' = 0
      · exact absurd h'.symm hne
      · simp [mem, h'] at hb'
    · simp [mem, h] at hb

/-- `consistent16`'s placement (see `Mem.placement_of_bounded`). -/
theorem placement16 {ty : DeclTy} : (mem 8 zeros ty).Placement (fun _ => 16) :=
  Mem.placement_of_bounded consistent16 fun b bk hb => by
    by_cases h : b = 0
    · subst h; simp only [mem, ↓reduceIte, Option.some.injEq] at hb; subst hb; simp [blk, Mem.addrBound]
    · simp [mem, h] at hb

/-- **A misaligned volatile access is undefined:** an `int` read at offset
1 has no step (`Mem.Load`, `Mem.Resolve`), and the redex is a volatile
access, so `Step.volUB` makes it undefined. -/
theorem vol_misaligned_ub {a : Act} : VolRedex T #[] vload1 ∧ ¬ ∃ ev r' m', VolStep L a vload1 (mem 8 zeros vI2) ev r' m' := by
  refine ⟨(by refine ⟨rfl, ?_⟩; first | exact ⟨rfl, id⟩ | rfl), ?_⟩
  rintro ⟨ev, r', m', h⟩
  cases h with
  | load _ hacc hl =>
    cases hacc
    obtain ⟨_, _, hl⟩ := hl.toLoad
    cases hl with
    | mk hr =>
      cases hr with
      | blk _ _ _ _ hal =>
        exact absurd (hal _ placement16) (by decide)

/-- **Storing an indeterminate value to a volatile object is undefined:**
it has no ABI value (`ToAbi`), so `v = x` with `x` uninitialised has no
step (an explicit restriction, as for arguments). -/
theorem vol_store_indet_ub {a : Act} (ev : Event) (r' : RExpr) (m' : Mem) : ¬ VolStep L a (vstore .undef []) (mem 8 zeros vI2) ev r' m' := by
  intro h
  cases h with
  | store _ _ _ _ _ _ hta => cases hta

/-- **A volatile store keeps the unsequenced-access checks:** in
`v = (v = 1)` the outer store is unsequenced with the inner one's side
effect (C11 6.5.16p3 sequences only the operands' value computations
before it; 6.5p2, `WriteClash`). -/
theorem vol_store_clash_ub {a : Act} (ev : Event) (r' : RExpr) (m' : Mem) :
    ¬ VolStep L a (vstore (.int 1) [⟨true, 0, 4, 4, false, false, false, .plain⟩]) (mem 8 zeros vI2) ev r' m' := by
  intro h
  cases h with
  | store _ hacc _ hs hcl =>
    cases hacc
    cases hs with
    | mk hr =>
      cases hr
      exact hcl (by unfold WriteClash Touch.Same; decide)

/-! ### Steps -/

theorem touched_get_le : ∀ (kids : List RExpr) (i : Nat) (k : RExpr), kids[i]? = some k →
    k.touched.length ≤ (touchedList kids).length
  | [], _, _, h => by simp at h
  | _ :: _, 0, _, h => by simp at h; subst h; simp [touchedList]
  | _ :: ks, i + 1, k, h => by
    simp at h; have := touched_get_le ks i k h; simp [touchedList]; omega

theorem touched_two_le : ∀ (kids : List RExpr) (i j : Nat) (ki kj : RExpr), i ≠ j → kids[i]? = some ki →
    kids[j]? = some kj → ki.touched.length + kj.touched.length ≤ (touchedList kids).length
  | [], _, _, _, _, _, h, _ => by simp at h
  | _ :: _, 0, 0, _, _, h, _, _ => absurd rfl h
  | _ :: ks, 0, j + 1, _, kj, _, hi, hj => by
    simp at hi hj; subst hi; have := touched_get_le ks j kj hj; simp [touchedList]; omega
  | _ :: ks, i + 1, 0, ki, _, _, hi, hj => by
    simp at hi hj; subst hj; have := touched_get_le ks i ki hi; simp [touchedList]; omega
  | _ :: ks, i + 1, j + 1, ki, kj, h, hi, hj => by
    simp at hi hj
    have := touched_two_le ks i j ki kj (fun e => h (by rw [e])) hi hj
    simp [touchedList]; omega

theorem plug_touched_le {e n ty kids r' e'} (h : Plug e (.op n ty kids) r' e') :
    (touchedList kids).length ≤ e.touched.length := by
  generalize hr : RExpr.op n ty kids = r at h
  induction h with
  | here => subst hr; simp [RExpr.touched]
  | kid hk _ ih => have := touched_get_le _ _ _ hk; have := ih hr; simp [RExpr.touched]; omega
  | seqd _ ih => have := ih hr; simp [RExpr.touched]; omega
  | pend _ ih => have := ih hr; simp [RExpr.touched]; omega

/-- An expression that has made at most one access has no unsequenced
conflict. -/
theorem noConflict_le1 (e : RExpr) (h : e.touched.length ≤ 1) : ¬ ExprConflict e := by
  rintro ⟨n, ty, kids, r', e', hp, i, j, ki, kj, hij, hi, hj, x, hx, y, hy, -⟩
  have h1 := touched_two_le kids i j ki kj hij (unseqKids_getElem? hi) (unseqKids_getElem? hj)
  have h2 := plug_touched_le hp
  have := List.length_pos_of_mem hx
  have := List.length_pos_of_mem hy
  omega

/-- **`Step.vol` makes the event and records it** for the nearest
pending frame (`recordEv`: an external call or an `asm` block), here an
external call: a volatile read in a callback is in the call's history. -/
theorem vol_step_event (E : EnvSpec) (log : List Event) (a : Act) (k : Cont) (f : String) (args : List AbiVal)
    (rt : QualType) (e : RExpr) (c : ExprCont) (k' : Cont) (a' : Act) :
    Step L E log (.expr vload .discard k a [.pending f args [] rt e c k' a'] (mem 8 seven vI2))
      (some (.vol false 20 (.mk 32 7)))
      (.expr (.val (.int 7) [⟨false, 0, 4, 4, false, false, false, .plain⟩]) .discard k a
        [.pending f args [.vol false 20 (.mk 32 7)] rt e c k' a'] (mem 8 seven vI2)) :=
  .vol (noConflict_le1 _ (by decide)) .here vol_read_stored_value

/-- **A volatile access in a helper that a callback calls is recorded
for the nearest pending frame** (`recordEv`: an external call or an
`asm` block; here an external call), past the internal call's frame: it
happens during the external call. -/
theorem vol_step_event_internal (E : EnvSpec) (log : List Event) (a : Act) (k : Cont) (e₀ : RExpr)
    (c₀ : ExprCont) (k₀ : Cont) (a₀ : Act) (f : String) (args : List AbiVal)
    (rt : QualType) (e : RExpr) (c : ExprCont) (k' : Cont) (a' : Act) :
    Step L E log (.expr vload .discard k a [.internal e₀ c₀ k₀ a₀, .pending f args [] rt e c k' a'] (mem 8 seven vI2))
      (some (.vol false 20 (.mk 32 7)))
      (.expr (.val (.int 7) [⟨false, 0, 4, 4, false, false, false, .plain⟩]) .discard k a
        [.internal e₀ c₀ k₀ a₀, .pending f args [.vol false 20 (.mk 32 7)] rt e c k' a'] (mem 8 seven vI2)) :=
  .vol (noConflict_le1 _ (by decide)) .here vol_read_stored_value

/-- **Only the nearest pending frame records it:** with two
external calls pending (the outer one's callback made the inner call,
whose callback calls a helper that reads `v`), the event is in the inner
call's history, not the outer one's. -/
theorem vol_step_event_nearest (E : EnvSpec) (log : List Event) (a : Act) (k : Cont) (e₀ : RExpr)
    (c₀ : ExprCont) (k₀ : Cont) (a₀ : Act) (f g : String) (args args' : List AbiVal) (hist : List Event)
    (rt rt' : QualType) (e e' : RExpr) (c c' : ExprCont) (k' k'' : Cont) (a' a'' : Act) :
    Step L E log (.expr vload .discard k a
        [.internal e₀ c₀ k₀ a₀, .pending f args [] rt e c k' a', .pending g args' hist rt' e' c' k'' a''] (mem 8 seven vI2))
      (some (.vol false 20 (.mk 32 7)))
      (.expr (.val (.int 7) [⟨false, 0, 4, 4, false, false, false, .plain⟩]) .discard k a
        [.internal e₀ c₀ k₀ a₀, .pending f args [.vol false 20 (.mk 32 7)] rt e c k' a',
          .pending g args' hist rt' e' c' k'' a''] (mem 8 seven vI2)) :=
  .vol (noConflict_le1 _ (by decide)) .here vol_read_stored_value

/-- **A misaligned volatile access steps to undefined behaviour**
(`Step.volUB`). -/
theorem vol_misaligned_step_ub (E : EnvSpec) (log : List Event) (a : Act) (k : Cont) :
    Step L E log (.expr vload1 .discard k a [] (mem 8 zeros vI2)) none .wrong :=
  .volUB (r' := .hole []) (e' := .hole []) .here (vol_misaligned_ub (a := a)).1 (.reveal .refl) (vol_misaligned_ub (a := a)).2

/-! `v = (v = 1, 2)` is defined: the comma's sequence point (C11
6.5.17p2, `Red.commaL`) settles the inner store before the outer one. -/

def twoE : Ast.Expr := .mk (.intConst 2) intTy .rvalue default
def commaN : ExprNode := .comma (rv intTy) twoE
def assignN : ExprNode := .assign (lv vintTy) (rv intTy)
def wr : Touch := ⟨true, 0, 4, 4, false, false, false, .plain⟩

def cE0 : RExpr := .op assignN intTy [.loc (.blk 0 4 .whole) [], .op commaN intTy [vstore (.int 1) []]]
def cE1 : RExpr := .op assignN intTy [.loc (.blk 0 4 .whole) [], .op commaN intTy [.val (.int 1) [wr]]]
def cE2 : RExpr := .op assignN intTy [.loc (.blk 0 4 .whole) [], .seqd commaN intTy (Footprint.settle [wr]) (.src twoE)]
def cE3 : RExpr := .op assignN intTy [.loc (.blk 0 4 .whole) [], .seqd commaN intTy (Footprint.settle [wr]) (.val (.int 2) [])]
def cE4 : RExpr := .op assignN intTy [.loc (.blk 0 4 .whole) [], .val (.int 2) ((Footprint.settle [wr]) ++ [])]

/-- **`v = (v = 1, 2)` writes 1, then 2,** each a volatile write with its
event: the inner store, the comma's sequence point, its right operand,
then the outer store, which does not clash with the settled inner one. -/
theorem vol_comma_order (E : EnvSpec) (log : List Event) (a : Act) (k : Cont) :
    ∃ m₁ m₂ fp,
      Step L E log (.expr cE0 .discard k a [] (mem 8 zeros vI2)) (some (.vol true 20 (.mk 32 1))) (.expr cE1 .discard k a [] m₁) ∧
      Step L E log (.expr cE1 .discard k a [] m₁) none (.expr cE2 .discard k a [] m₁) ∧
      Step L E log (.expr cE2 .discard k a [] m₁) none (.expr cE3 .discard k a [] m₁) ∧
      Step L E log (.expr cE3 .discard k a [] m₁) none (.expr cE4 .discard k a [] m₁) ∧
      Step L E log (.expr cE4 .discard k a [] m₁) (some (.vol true 20 (.mk 32 2)))
        (.expr (.val (.int 2) fp) .discard k a [] m₂) := by
  have nc1 : NoConflict [[], []] := by
    rintro i j f g - hf hg ⟨x, hx, -⟩
    match i, hf with
    | 0, hf => simp at hf; subst hf; simp at hx
    | 1, hf => simp at hf; subst hf; simp at hx
  have nc2 : NoConflict [[], (Footprint.settle [wr]) ++ []] := by
    rintro i j f g hij hf hg ⟨x, hx, y, hy, -⟩
    match i, j, hf, hg with
    | 0, _, hf, _ => simp at hf; subst hf; simp at hx
    | _, 0, _, hg => simp at hg; subst hg; simp at hy
    | 1, 1, _, _ => exact hij rfl
    | _ + 2, _, hf, _ => simp at hf
    | _, _ + 2, _, hg => simp at hg
  refine ⟨_, _, _, .vol (noConflict_le1 _ (by decide)) (.kid (i := 1) rfl (.kid (i := 0) rfl .here))
    (.store (c := .int 4 true) (al := 4) (b := 0) (off := 4) (base := 16) rfl rfl nc1
      (.mk (resolve4 (Nat.le_refl _)) rfl (by writable_bytes) rfl) (by rintro ⟨x, hx, -⟩; simp at hx) (.known rfl rfl rfl) (.int rfl)),
    .exprStep (noConflict_le1 _ (by decide)) (.of_plug (by rfl) (.kid (i := 1) rfl .here)) (.commaL rfl),
    .exprStep (noConflict_le1 _ (by decide)) (.of_plug (by rfl) (.kid (i := 1) rfl (.seqd .here))) .intConst,
    .exprStep (noConflict_le1 _ (by decide)) (.of_plug (by rfl) (.kid (i := 1) rfl .here)) (.valR (.inr ⟨_, _, rfl⟩) (.inr ⟨fun h => (by cases h), rfl⟩)),
    .vol (noConflict_le1 _ (by decide)) .here
      (.store (c := .int 4 true) (al := 4) (b := 0) (off := 4) (base := 16) rfl rfl nc2
        (.mk (.blk rfl rfl rfl (by decide) (aligned0 rfl rfl (by decide))) rfl (by writable_bytes) rfl)
        (by unfold WriteClash Touch.Same; decide) (.known rfl rfl rfl) (.int rfl))⟩

/-! ### Initialisation -/

/-- **`volatile int v = 7;` writes 7, a volatile write with its event**
(`Step.initVol`), and the object holds 7. -/
theorem vol_init_event (E : EnvSpec) (log : List Event) (a : Act) (k : Cont) :
    ∃ m', Step L E log (.expr (.val (.int 7) []) (.init 0 4 vintTy) k a [] (mem 8 zeros vI2)) (some (.vol true 20 (.mk 32 7)))
        (.stmt .null k a [] m') ∧
      ∀ blk', m'.blocks 0 = some blk' → Mem.getBytes blk' 4 4 = [.int 7, .int 0, .int 0, .int 0] := by
  refine ⟨_, .initVol (c := .int 4 true) (al := 4) (base := 16) rfl rfl (.mk (resolve4 (Nat.le_refl _)) rfl rfl)
    (.known rfl rfl rfl) (.int rfl), ?_⟩
  intro blk' h
  simp only [Mem.update, Mem.commit, ↓reduceIte, Option.some.injEq] at h
  subst h
  decide

/-- **The initialisation of a volatile object is not silent:** it has no
step without its event (`Step.initV` asks a non-volatile type). -/
theorem vol_init_not_silent (E : EnvSpec) (log : List Event) (a : Act) (k : Cont) (m' : Mem) :
    ¬ Step L E log (.expr (.val (.int 7) []) (.init 0 4 vintTy) k a [] (mem 8 zeros vI2)) none (.stmt .null k a [] m') := by
  intro h
  cases h with
  | initV _ hv => cases hv
  | initNullptr ht => cases ht
  | call _ hc =>
    generalize hs : State.stmt Stmt.null k a [] m' = s at hc
    cases hc <;> simp at hs

def arrTy : QualType := .mk (.array vintTy (.fixed 2)) {} none


/-- **The zero initialisation of an element of a volatile array is a
volatile write of zero** (`Step.initZeroVol`): `volatile int a[2] = {x};`
writes `a[1]`, at 20, with its event. -/
theorem vol_zero_event (E : EnvSpec) (log : List Event) (a : Act) (k : Cont) :
    ∃ m', Step L E log (.stmt .null (.initRest 0 arrTy [.zero #[.element 1]] k) a [] (mem 8 (fun _ => .undef) (SemTests.fixTy arrTy)))
      (some (.vol true 20 (.mk 32 0))) (.stmt .null (.initRest 0 arrTy [] k) a [] m') :=
  ⟨_, (by apply Step.initZeroVol (base := 16) (off := 4) <;> zeroVol_tac)⟩

/-- **Nor is it silent** (`Step.initZero` asks a type with no volatile
part, `Step.initZeroSplit` an array). -/
theorem vol_zero_not_silent (E : EnvSpec) (log : List Event) (a : Act) (k : Cont) (s : State) :
    ¬ Step L E log (.stmt .null (.initRest 0 arrTy [.zero #[.element 1]] k) a [] (mem 8 (fun _ => .undef) (SemTests.fixTy arrTy))) none s := by
  intro h
  cases h with
  | initZeroBF hsub => simp [bfSubobject, arrTy] at hsub
  | initZeroBFUB hsub => simp [bfSubobject, arrTy] at hsub
  | initZero hsub hv =>
    cases hsub.symm.trans (rfl : subobject L.target (L.comps a.unit) (L.enums a.unit) arrTy [.element 1] = some (4, vintTy))
    exact absurd hv (by decide)
  | initZeroSplit hsub ht =>
    cases hsub.symm.trans (rfl : subobject L.target (L.comps a.unit) (L.enums a.unit) arrTy [.element 1] = some (4, vintTy))
    cases ht
  | initZeroVolUB _ _ _ _ hb hal _ _ _ hn =>
    simp only [mem, ↓reduceIte, Option.some.injEq] at hb; subst hb
    exact hn (reveal_update_known (m := mem 8 (fun _ => .undef) (SemTests.fixTy arrTy)) hal rfl)

/-! `volatile int a[2] = {};`: the frontend emits one zero step for the
whole array (`.zero #[]`, `SemTestsVolatileFrontend.frontend_zero_all`),
which `Step.initZeroSplit` splits into its elements' zero steps, each then
a volatile write, in order. Block 0, revealed at 16, is `a`. -/

def z0 : InitStep := .zero #[.element 0]
def z1 : InitStep := .zero #[.element 1]

/-- **`= {}` splits into the elements' zero steps** (silently). -/
theorem vol_zero_all_split (E : EnvSpec) (log : List Event) (a : Act) (k : Cont) (m : Mem) :
    Step L E log (.stmt .null (.initRest 0 arrTy [.zero #[]] k) a [] m) none
      (.stmt .null (.initRest 0 arrTy [z0, z1] k) a [] m) := by
  have h := Step.initZeroSplit (L := L) (E := E) (log := log) (b := 0) (ty := arrTy) (rest := [])
    (path := #[]) (k := k) (a := a) (stk := []) (m := m) (off := 0) (sty := arrTy) (q := vintTy) (n := 2)
    rfl rfl rfl
  exact h

/-- **Then `a[0]` is written, then `a[1]`**, each a volatile write of zero
with its event. -/
theorem vol_zero_all_events (E : EnvSpec) (log : List Event) (a : Act) (k : Cont) :
    ∃ m₁ m₂,
      Step L E log (.stmt .null (.initRest 0 arrTy [z0, z1] k) a [] (mem 8 (fun _ => .undef) (SemTests.fixTy arrTy)))
        (some (.vol true 16 (.mk 32 0))) (.stmt .null (.initRest 0 arrTy [z1] k) a [] m₁) ∧
      Step L E log (.stmt .null (.initRest 0 arrTy [z1] k) a [] m₁)
        (some (.vol true 20 (.mk 32 0))) (.stmt .null (.initRest 0 arrTy [] k) a [] m₂) :=
  ⟨_, _, (by apply Step.initZeroVol (base := 16) (off := 0) <;> zeroVol_tac),
    (by apply Step.initZeroVol (base := 16) (off := 4) <;> zeroVol_tac)⟩

/-- **And not `a[1]` first:** every step from the split steps takes the
zero step of `a[0]`, or is undefined (`Step.initZeroVolUB`, restriction
1 (b), issue #309). -/
theorem vol_zero_all_in_order (E : EnvSpec) (log : List Event) (a : Act) (k : Cont) (m : Mem) (l : Option Event)
    (s : State) (h : Step L E log (.stmt .null (.initRest 0 arrTy [z0, z1] k) a [] m) l s) :
    (∃ m', s = .stmt .null (.initRest 0 arrTy [z1] k) a [] m') ∨ s = .wrong := by
  unfold z0 at h
  cases h with
  | initEarly heq =>
    unfold z1 at heq
    rcases InitOrderFacts.split_two heq with ⟨-, h, -⟩ | ⟨-, h, -⟩ <;> cases h
  | initZeroBF hsub => simp [bfSubobject, arrTy] at hsub
  | initZeroBFUB hsub => simp [bfSubobject, arrTy] at hsub
  | initZero hsub hv =>
    cases hsub.symm.trans (rfl : subobject L.target (L.comps a.unit) (L.enums a.unit) arrTy [.element 0] = some (0, vintTy))
    exact absurd hv (by decide)
  | initZeroVol => exact .inl ⟨_, rfl⟩
  | initZeroVolUB => exact .inr rfl
  | initZeroSplit hsub ht =>
    cases hsub.symm.trans (rfl : subobject L.target (L.comps a.unit) (L.enums a.unit) arrTy [.element 0] = some (0, vintTy))
    cases ht

/-! `volatile int a[2] = {1, 2};`: the frontend's steps store `a[0]`, then
`a[1]` (`SemTestsVolatileFrontend.frontend_init_list`). The writes are
made in that order (C11 6.7.9p19): `a[1]`'s initialiser may be evaluated
first (6.7.9p23, `Step.initEarly`; as for a non-volatile array,
`SemTestsR1.init_list_order`), but its volatile write waits for `a[0]`'s
(`SemTestsR1.init_held_waits`). -/

def one : Ast.Expr := .mk (.intConst 1) intTy .rvalue default
def two : Ast.Expr := .mk (.intConst 2) intTy .rvalue default
def s0 : InitStep := .store #[.element 0] one
def s1 : InitStep := .store #[.element 1] two

/-- **`a[0]`'s initialiser is evaluated for its write, or either one is
evaluated and held**, its write to wait: no other step. -/
theorem vol_init_list_order (E : EnvSpec) (log : List Event) (b : BlockId) (a : Act) (k : Cont) (m : Mem)
    (l : Option Event) (s : State) (h : Step L E log (.stmt .null (.initRest b arrTy [s0, s1] k) a [] m) l s) :
    s = .expr (.src one) (.init b 0 vintTy) (.initRest b arrTy [s1] k) a [] m ∨
      s = .expr (.src one) (.initHold b arrTy [] #[.element 0] one [.step s1]) k a [] m ∨
      s = .expr (.src two) (.initHold b arrTy [.step s0] #[.element 1] two []) k a [] m := by
  unfold s0 at h
  cases h with
  | initStoreBF hsub => simp [bfSubobject, arrTy] at hsub
  | initStore hsub =>
    cases hsub.symm.trans (rfl : subobject L.target (L.comps a.unit) (L.enums a.unit) arrTy [.element 0] = some (0, vintTy))
    exact .inl rfl
  | initEarly heq =>
    rcases InitOrderFacts.split_two heq with ⟨rfl, h, rfl⟩ | ⟨rfl, h, rfl⟩
    · cases h; exact .inr (.inl rfl)
    · unfold s1 at h; cases h; exact .inr (.inr rfl)

/-! `volatile int a[3] = { [0] = 1, [2] = 2 };` (issue #123): explicit and
implicit volatile writes mixed. The frontend's steps store `a[0]`, zero
`a[1]` and store `a[2]`, in layout order
(`SemTestsVolatileFrontend.frontend_mixed_designators`); the semantics
makes the writes in that step order. Here layout order is also the list's
order; for designators out of order (`{ [2] = 3, [0] = 1 }`) the two differ,
and `lean-cc` refuses designators in such an initialiser
(`Driver.VolInit`). -/

def arr3Ty : QualType := .mk (.array vintTy (.fixed 3)) {} none
def t2 : InitStep := .store #[.element 2] two

/-- **`a[0]` is stored first**: no other step is taken from the three,
but the evaluation of `a[0]`'s or `a[2]`'s initialiser (6.7.9p23), its
write to wait. -/
theorem vol_mixed_first (E : EnvSpec) (log : List Event) (b : BlockId) (a : Act) (k : Cont) (m : Mem)
    (l : Option Event) (s : State) (h : Step L E log (.stmt .null (.initRest b arr3Ty [s0, z1, t2] k) a [] m) l s) :
    s = .expr (.src one) (.init b 0 vintTy) (.initRest b arr3Ty [z1, t2] k) a [] m ∨
      s = .expr (.src one) (.initHold b arr3Ty [] #[.element 0] one [.step z1, .step t2]) k a [] m ∨
      s = .expr (.src two) (.initHold b arr3Ty [.step s0, .step z1] #[.element 2] two []) k a [] m := by
  unfold s0 at h
  cases h with
  | initStoreBF hsub => simp [bfSubobject, arr3Ty] at hsub
  | initStore hsub =>
    cases hsub.symm.trans (rfl : subobject L.target (L.comps a.unit) (L.enums a.unit) arr3Ty [.element 0] = some (0, vintTy))
    exact .inl rfl
  | initEarly heq =>
    rcases InitOrderFacts.split_three heq with ⟨rfl, h, rfl⟩ | ⟨rfl, h, rfl⟩ | ⟨rfl, h, rfl⟩
    · cases h; exact .inr (.inl rfl)
    · unfold z1 at h; cases h
    · unfold t2 at h
      cases h
      exact .inr (.inr rfl)

/-- **Then `a[1]` is zeroed, a volatile write with its event at 20,** and
that is the only write: `a[2]`'s store waits for it, though its value may
be evaluated first (`vol_mixed_zero_first`). -/
theorem vol_mixed_zero (E : EnvSpec) (log : List Event) (a : Act) (k : Cont) :
    ∃ m', Step L E log (.stmt .null (.initRest 0 arr3Ty [z1, t2] k) a [] (mem 12 (fun _ => .undef) (SemTests.fixTy arr3Ty)))
      (some (.vol true 20 (.mk 32 0))) (.stmt .null (.initRest 0 arr3Ty [t2] k) a [] m') :=
  ⟨_, (by apply Step.initZeroVol (base := 16) (off := 4) <;> zeroVol_tac)⟩

theorem vol_mixed_zero_first (E : EnvSpec) (log : List Event) (b : BlockId) (a : Act) (k : Cont) (m : Mem)
    (l : Option Event) (s : State) (h : Step L E log (.stmt .null (.initRest b arr3Ty [z1, t2] k) a [] m) l s) :
    (∃ m', s = .stmt .null (.initRest b arr3Ty [t2] k) a [] m') ∨ s = .wrong ∨
      s = .expr (.src two) (.initHold b arr3Ty [.step z1] #[.element 2] two []) k a [] m := by
  unfold z1 at h
  cases h with
  | initZeroBF hsub => simp [bfSubobject, arr3Ty] at hsub
  | initZeroBFUB hsub => simp [bfSubobject, arr3Ty] at hsub
  | initZero hsub hv =>
    cases hsub.symm.trans (rfl : subobject L.target (L.comps a.unit) (L.enums a.unit) arr3Ty [.element 1] = some (4, vintTy))
    exact absurd hv (by decide)
  | initZeroVol => exact .inl ⟨_, rfl⟩
  | initZeroVolUB => exact .inr (.inl rfl)
  | initZeroSplit hsub ht =>
    cases hsub.symm.trans (rfl : subobject L.target (L.comps a.unit) (L.enums a.unit) arr3Ty [.element 1] = some (4, vintTy))
    cases ht
  | initEarly heq =>
    rcases InitOrderFacts.split_two heq with ⟨-, h, -⟩ | ⟨rfl, h, rfl⟩
    · cases h
    · unfold t2 at h
      cases h
      exact .inr (.inr rfl)

/-! ### Volatile parameters -/

def pInt : Param := { var := { name := "a", type := intTy, align := 4, loc := default }, incoming := intTy }
def pVol : Param := { var := { name := "b", type := vintTy, align := 4, loc := default }, incoming := intTy }
def bodyV : FunctionBody := { params := #[pInt, pVol], locals := #[], body := .block #[] #[] }

/-- **A function with a volatile parameter first initialises it,** with
the value its binding stored, read through a non-volatile lvalue (no
event, its lvalue conversion carrying the entry-only marker, `fromCast`):
`void f(int a, volatile int b)` runs `b = b` as an initialisation
(`Step.initVol`, a volatile write), then its body. -/
theorem vol_param_entry : hasVolParam bodyV = true ∧
    volEntry bodyV = .block #[] #[.init "b" #[.store #[] (paramRead pVol)], bodyV.body] ∧
    paramRead pVol = .mk (.conv .lvalue (.mk (.var (.local "b")) intTy .lvalue default) true false []) intTy .rvalue default :=
  ⟨rfl, rfl, rfl⟩

/-! #### The entry of `void f(int a, volatile int b)`, called as `f(3, 7)`

`BindParams` allocates `a` (block 0) and `b` (block 1), unrevealed, and
initialises them with 3 and 7 (no event: binding is not an access). Then
`volEntry` runs: the block of the prologue, the initialisation of `b`
from its bound value, read without an event, a volatile write of 7, with
its 32 bits, at `b`'s address (revealed then, at 32), and no event for
`a`; then the body. -/

def bodyEnd : Cont := .seq [bodyV.body] (.endBlock [] (.endBlock [0, 1] .stop))
def readB : Ast.Expr := .mk (.var (.local "b")) intTy .lvalue default

def pl2 : BlockId → Nat := fun b => if b = 1 then 32 else 16

theorem vol_param_entry_trace (d : FunctionDecl) (E : EnvSpec) (log : List Event) :
    ∃ a₁ m₁ m₂,
      BindParams L (Act.start 0 d bodyV) Mem.empty bodyV.params.toList [.int 3, .int 7] a₁ m₁ [0, 1] ∧
      (∀ bk, m₁.blocks 1 = some bk → bk.addr = none) ∧
      Step L E log (.stmt (volEntry bodyV) (.endBlock [0, 1] .stop) a₁ [] m₁) none
        (.stmt .null (.seq [.init "b" #[.store #[] (paramRead pVol)], bodyV.body]
          (.endBlock [] (.endBlock [0, 1] .stop))) a₁ [] m₁) ∧
      Step L E log (.stmt .null (.seq [.init "b" #[.store #[] (paramRead pVol)], bodyV.body]
          (.endBlock [] (.endBlock [0, 1] .stop))) a₁ [] m₁) none
        (.stmt (.init "b" #[.store #[] (paramRead pVol)]) bodyEnd a₁ [] m₁) ∧
      Step L E log (.stmt (.init "b" #[.store #[] (paramRead pVol)]) bodyEnd a₁ [] m₁) none
        (.stmt .null (.initRest 1 vintTy [.store #[] (paramRead pVol)] bodyEnd) a₁ [] m₁) ∧
      Step L E log (.stmt .null (.initRest 1 vintTy [.store #[] (paramRead pVol)] bodyEnd) a₁ [] m₁) none
        (.expr (.src (paramRead pVol)) (.init 1 0 vintTy) (.initRest 1 vintTy [] bodyEnd) a₁ [] m₁) ∧
      Step L E log (.expr (.src (paramRead pVol)) (.init 1 0 vintTy) (.initRest 1 vintTy [] bodyEnd) a₁ [] m₁) none
        (.expr (.op (.conv .lvalue readB true false []) intTy [.src readB]) (.init 1 0 vintTy) (.initRest 1 vintTy [] bodyEnd)
          a₁ [] m₁) ∧
      Step L E log (.expr (.op (.conv .lvalue readB true false []) intTy [.src readB]) (.init 1 0 vintTy)
          (.initRest 1 vintTy [] bodyEnd) a₁ [] m₁) none
        (.expr (.op (.conv .lvalue readB true false []) intTy [.loc (.blk 1 0 .whole) []]) (.init 1 0 vintTy)
          (.initRest 1 vintTy [] bodyEnd) a₁ [] m₁) ∧
      Step L E log (.expr (.op (.conv .lvalue readB true false []) intTy [.loc (.blk 1 0 .whole) []]) (.init 1 0 vintTy)
          (.initRest 1 vintTy [] bodyEnd) a₁ [] m₁) none
        (.expr (.val (.int 7) [⟨false, 1, 0, 4, false, false, false, .plain⟩]) (.init 1 0 vintTy) (.initRest 1 vintTy [] bodyEnd) a₁ [] m₁) ∧
      Step L E log (.expr (.val (.int 7) [⟨false, 1, 0, 4, false, false, false, .plain⟩]) (.init 1 0 vintTy) (.initRest 1 vintTy [] bodyEnd)
          a₁ [] m₁) (some (.vol true 32 (.mk 32 7)))
        (.stmt .null (.initRest 1 vintTy [] bodyEnd) a₁ [] m₂) ∧
      Step L E log (.stmt .null (.initRest 1 vintTy [] bodyEnd) a₁ [] m₂) none (.stmt .null bodyEnd a₁ [] m₂) ∧
      Step L E log (.stmt .null bodyEnd a₁ [] m₂) none
        (.stmt bodyV.body (.seq [] (.endBlock [] (.endBlock [0, 1] .stop))) a₁ [] m₂) := by
  refine ⟨_, _, _, .cons rfl rfl ⟨pl2, ?c1⟩ (.mk (.blk rfl rfl rfl (by vdecide) ?al1) rfl rfl)
      (.cons rfl rfl ⟨pl2, ?c2⟩ (.mk (.blk rfl rfl rfl (by vdecide) ?al2) rfl rfl) .nil),
    fun bk h => by injection h with h; subst h; rfl, .block .nil, .nullSeq, .initS (b := 1) (lv := pVol.var) rfl rfl (.inl rfl),
    .initStore rfl (fun _ h => nomatch h),
    .exprStep (noConflict_le1 _ (by decide)) (.of_plug (by rfl) .here)
      (.unfold (n := .conv .lvalue readB true false []) (ty := intTy) (cat := .rvalue) (loc := default) rfl),
    .exprStep (noConflict_le1 _ (by decide)) (.of_plug (by rfl) (.kid (i := 0) rfl .here)) (.localVar rfl),
    .exprStep (noConflict_le1 _ (by decide)) (.of_plug (by rfl) .here)
      (.load (c := .int 4 true) (al := 4) (b := 1) (off := 0) rfl rfl
        (.ofLoad (.mk (.blk rfl rfl rfl (by vdecide) ?al3) rfl (.int (ints := [7, 0, 0, 0]) (exposeInts _ [7, 0, 0, 0]) rfl)) (by simp)) (by simp [WriteClash])),
    .initVol (c := .int 4 true) (al := 4) (base := 32) rfl rfl (.mk (.blk rfl rfl rfl (by vdecide) ?al4) rfl rfl)
      (.fresh rfl rfl rfl ⟨by vdecide, by vdecide, by vdecide, ?disj, pl2, ?c3, rfl⟩) (.int rfl),
    .initNil, .nullSeq⟩
  case al1 => intro pl hc; exact (hc.1.1 0 _ rfl).1
  case al2 => intro pl hc; exact (hc.1.1 1 _ rfl).1
  case al3 => intro pl hc; exact (hc.1.1 1 _ rfl).1
  case al4 => intro pl hc; exact (hc.1.1 1 _ rfl).1
  case disj =>
    intro b' bk' a' hne hb ha _
    by_cases h0 : b' = 0
    · subst h0; injection hb with hb; subst hb; cases ha
    · simp [Mem.update, Mem.alloc, Mem.empty, Mem.commit, h0, hne] at hb
  all_goals
    first
    | refine consistent2 (fun b bk h => ?_) (by decide) rfl
    | refine placement2 (fun b bk h => ?_) (by decide) rfl
    by_cases h0 : b = 0
    · subst h0; cases h; exact ⟨by vdecide, by vdecide, by vdecide, by vdecide, by vdecide, fun a ha => by cases ha⟩
    · by_cases h1 : b = 1
      · subst h1
        cases h <;> exact ⟨by vdecide, by vdecide, by vdecide, by vdecide, by vdecide, fun a ha => by cases ha⟩
      · simp [Mem.update, Mem.alloc, Mem.empty, Mem.commit, h0, h1] at h

def fltTy : QualType := .mk (.float .float) {} none
def pFlt : Param := { var := { name := "x", type := fltTy, align := 4, loc := default }, incoming := fltTy }
def negZ32 : BitVec 32 := 0x80000000

/-- **A `float` parameter keeps a negative zero:** binding `float x` of
`float id(float x)` to `-0.0f` (`BindParams`) allocates it (block 0) and
stores the four bytes of `-0.0f`, the sign bit set. -/
theorem float_param_bind (d : FunctionDecl) (body : FunctionBody) :
    ∃ a₁ m₁, BindParams L (Act.start 0 d body) Mem.empty [pFlt] [.f32 negZ32] a₁ m₁ [0] ∧
      ∀ bk, m₁.blocks 0 = some bk → Mem.getBytes bk 0 4 = ([0, 0, 0, 0x80] : List (BitVec 8)).map .int := by
  refine ⟨_, _, .cons rfl rfl ⟨pl2, ?c1⟩ (.mk (.blk rfl rfl rfl (by vdecide) ?al1) rfl rfl) .nil,
    fun bk h => by injection h with h; subst h; rfl⟩
  case al1 => intro pl hc; exact (hc.1.1 0 _ rfl).1
  refine consistent2 (fun b bk h => ?_) (by decide) rfl
  by_cases h0 : b = 0
  · subst h0; cases h; exact ⟨by vdecide, by vdecide, by vdecide, by vdecide, by vdecide, fun a ha => by cases ha⟩
  · simp [Mem.alloc, Mem.empty, Mem.update, h0] at h

/-- `x` of `int g(x) float x; ...`: declared `float`, passed a `double`
(6.5.2.2p6). -/
def pKnrFlt : Param := { var := { name := "x", type := fltTy, align := 4, loc := default }, incoming := dblTy }
/-- `16777217.0`, 2^24 + 1, which `float` cannot represent. -/
def d2p24p1 : BitVec 64 := 0x4170000010000000

/-- Binding `x` of `int g(x) float x; ...` to a `double` `a` stores any
`float` `r` that `(float)a` may give (`BindParams.consFlt`), byte by byte. -/
theorem knr_float_bind_of (u : Nat) (d : FunctionDecl) (body : FunctionBody) (a : BitVec 64) (r : BitVec 32)
    (hr : X86Float.C.Double.ToFloatPermitted (.ofBits a) (.ofBits r)) :
    ∃ a₁ m₁, BindParams L (Act.start u d body) Mem.empty [pKnrFlt] [.f64 a] a₁ m₁ [0] ∧
      ∀ bk, m₁.blocks 0 = some bk → Mem.getBytes bk 0 4 = (bytesOfInt 4 r.toNat).map .int := by
  refine ⟨_, _, .consFlt (fk₁ := .double) (fk₂ := .float) (v' := .f32 r) rfl rfl ⟨pl2, ?c1⟩ rfl rfl
    (by decide) rfl rfl (.f64f32 hr) (.mk (.blk rfl rfl rfl (by dsimp only; decide) ?al1) rfl rfl) .nil,
    fun bk h => by injection h with h; subst h; rfl⟩
  case al1 => intro pl hc; exact (hc.1.1 0 _ rfl).1
  refine consistent2 (fun b bk h => ?_) (by decide) rfl
  by_cases h0 : b = 0
  · subst h0; cases h
    exact ⟨by decide, by dsimp only; decide, by dsimp only; decide, by decide, by dsimp only; decide,
      fun a ha => by cases ha⟩
  · simp [Mem.alloc, Mem.empty, Mem.update, h0] at h

/-- **A K&R `volatile float` parameter's bytes are volatile**
(`BindParams.consFlt` allocates with the declared type, as `cons` does,
whose bits are volatile, `Block.VolatileAt`): binding `x` of `int g(x)
volatile float x; ...` to a `double` gives a block whose first and last
bits are volatile. -/
def pKnrVFlt : Param :=
  { var := { name := "x", type := .mk (.float .float) { volatile := true } none, align := 4, loc := default },
    incoming := dblTy }

theorem knr_volatile_float_bind (d : FunctionDecl) (body : FunctionBody) (a : BitVec 64) (r : BitVec 32)
    (hr : X86Float.C.Double.ToFloatPermitted (.ofBits a) (.ofBits r)) :
    ∃ a₁ m₁, BindParams L (Act.start 0 d body) Mem.empty [pKnrVFlt] [.f64 a] a₁ m₁ [0] ∧
      ∀ bk, m₁.blocks 0 = some bk → bk.VolatileAt 0 0 ∧ bk.VolatileAt 3 7 := by
  refine ⟨_, _, .consFlt (fk₁ := .double) (fk₂ := .float) (v' := .f32 r) rfl rfl ⟨pl2, ?c1⟩ rfl rfl
    (by decide) rfl rfl (.f64f32 hr) (.mk (.blk rfl rfl rfl (by vdecide) ?al1) rfl rfl) .nil,
    fun bk h => by
      injection h with h; subst h
      exact ⟨Block.volatileAt_of_ty (blk' := { blk 4 with ty := L.declTy 0 pKnrVFlt.var.type }) rfl rfl
          (Block.volatileAt_of_volAtB (by decide +kernel)),
        Block.volatileAt_of_ty (blk' := { blk 4 with ty := L.declTy 0 pKnrVFlt.var.type }) rfl rfl
          (Block.volatileAt_of_volAtB (by decide +kernel))⟩⟩
  case al1 => intro pl hc; exact (hc.1.1 0 _ rfl).1
  refine consistent2 (fun b bk h => ?_) (by decide) rfl
  by_cases h0 : b = 0
  · subst h0; cases h; exact ⟨by vdecide, by vdecide, by vdecide, by vdecide, by vdecide, fun a ha => by cases ha⟩
  · simp [Mem.alloc, Mem.empty, Mem.update, h0] at h

/-- **A K&R `float` parameter is bound to its rounded argument**
(`BindParams.consFlt`, C17 6.9.1p10, 6.3.1.5): binding `x` of
`int g(x) float x; ...` to the `double` `16777217.0` succeeds, storing
`16777216.0f` (`0x4B800000`), round to nearest, ties to even. -/
theorem knr_float_param_bind (u : Nat) (d : FunctionDecl) (body : FunctionBody) :
    ∃ a₁ m₁, BindParams L (Act.start u d body) Mem.empty [pKnrFlt] [.f64 d2p24p1] a₁ m₁ [0] ∧
      ∀ bk, m₁.blocks 0 = some bk → Mem.getBytes bk 0 4 = ([0, 0, 0x80, 0x4B] : List (BitVec 8)).map .int :=
  let ⟨a₁, m₁, hb, hm⟩ := knr_float_bind_of u d body _ 0x4B800000 (by decide +kernel)
  ⟨a₁, m₁, hb, fun bk h => (hm bk h).trans (by decide)⟩

/-- **An overflowing argument enters as an infinity** (F.3, the
*Between the floating types* rule): the `double` `2^128`, beyond every
`float`, binds `x` to `+∞` (`0x7F800000`). -/
theorem knr_float_param_bind_overflow (u : Nat) (d : FunctionDecl) (body : FunctionBody) :
    ∃ a₁ m₁, BindParams L (Act.start u d body) Mem.empty [pKnrFlt] [.f64 0x47F0000000000000] a₁ m₁ [0] ∧
      ∀ bk, m₁.blocks 0 = some bk → Mem.getBytes bk 0 4 = ([0, 0, 0x80, 0x7F] : List (BitVec 8)).map .int :=
  let ⟨a₁, m₁, hb, hm⟩ := knr_float_bind_of u d body _ 0x7F800000 (by decide +kernel)
  ⟨a₁, m₁, hb, fun bk h => (hm bk h).trans (by decide)⟩

/-- **A quiet NaN argument enters as a quiet NaN**: the `double` default
NaN (`0x7FF8000000000000`) binds `x` to the `float` one (`0x7FC00000`). -/
theorem knr_float_param_bind_nan (u : Nat) (d : FunctionDecl) (body : FunctionBody) :
    ∃ a₁ m₁, BindParams L (Act.start u d body) Mem.empty [pKnrFlt] [.f64 0x7FF8000000000000] a₁ m₁ [0] ∧
      ∀ bk, m₁.blocks 0 = some bk → Mem.getBytes bk 0 4 = ([0, 0, 0xC0, 0x7F] : List (BitVec 8)).map .int :=
  let ⟨a₁, m₁, hb, hm⟩ := knr_float_bind_of u d body _ 0x7FC00000 (by decide +kernel)
  ⟨a₁, m₁, hb, fun bk h => (hm bk h).trans (by decide)⟩

/-! ### A linked K&R `float` definition: `int g(x) float x; { return 0; }`

As the frontend elaborates it (`SemTestsFloatFrontend.frontend_knr_float_def`). -/

def knrBody : FunctionBody :=
  { params := #[pKnrFlt], locals := #[], knr := true,
    body := .block #[] #[.ret (some (.mk (.intConst 0) intTy .rvalue default))] }
/-- `g`'s type, `int ()`: no prototype and no parameter types (C17
6.7.6.3p14). -/
def knrTy : FunType := .mk intTy [] false false
/-- `int (double)`, a prototype compatible with `g`'s type (C17
6.7.6.3p15: `double` is the promoted `float`). -/
def protoTy : FunType := .mk intTy [dblTy] false true
def knrDecl : FunctionDecl :=
  { name := "g", symbol := "g", type := knrTy, linkage := .external, definition := .external, isInline := false,
    noreturn := false, body := some knrBody, loc := default }
def unitK : Program where
  target := "x86_64-linux"
  composites := #[]
  enums := #[]
  strings := #[]
  globals := #[]
  functions := #[knrDecl]
def LK : Linked := { target := T, profile := fun _ => VerifiedCC.C.Profile.base, units := [unitK] }
/-- `g`'s block, shared with the environment, at 64. -/
def gBlk : Block :=
  { size := 1, align := 1, contents := fun _ => .int 0, alive := true, addr := some 64, exposed := true, born := 0,
    died := none, shared := true, kind := .function (some 0) "g", owner := .unit, ty := .untyped }
def mK : Mem := { blocks := fun b => if b = 0 then some gBlk else none, next := 1, clock := 1, retMasks := [], handoffViews := [], vaSlots := fun _ _ => none, ambRep := id, vaLive := fun _ _ => false }
def plK : BlockId → Nat := fun b => if b = 1 then 128 else 64

/-- **Entering `g` with the `double` `16777217.0` binds `x` to
`16777216.0f`** (block 1, after `g`'s block). -/
theorem knr_float_bind_linked :
    ∃ a₁ m₁, BindParams LK (Act.start 0 knrDecl knrBody) mK [pKnrFlt] [.f64 d2p24p1] a₁ m₁ [1] ∧
      ∀ bk, m₁.blocks 1 = some bk → Mem.getBytes bk 0 4 = ([0, 0, 0x80, 0x4B] : List (BitVec 8)).map .int := by
  refine ⟨_, _, .consFlt (fk₁ := .double) (fk₂ := .float) (v' := .f32 0x4B800000) rfl rfl ⟨plK, ?c1⟩ rfl rfl
    (by decide) rfl rfl (.f64f32 (by decide +kernel)) (.mk (.blk rfl rfl rfl (by decide) ?al1) rfl rfl) .nil,
    fun bk h => by injection h with h; subst h; rfl⟩
  case al1 => intro pl hc; exact (hc.1.1 1 _ rfl).1
  refine consistent2 (fun b bk h => ?_) (by decide) rfl
  by_cases h1 : b = 1
  · subst h1; cases h; exact ⟨by decide, by decide, by decide, by decide, by decide, fun a ha => by cases ha⟩
  · by_cases h0 : b = 0
    · subst h0; cases h
      exact ⟨by decide, by decide, by decide, by decide, by decide, fun a ha => by cases ha; rfl⟩
    · simp [Mem.alloc, Mem.update, mK, h0, h1] at h

/-- **The environment's call of `g` with the SSE `double` `16777217.0`
enters its body** (`Step.callIn`), `x` holding `16777216.0f`. -/
theorem knr_float_callIn_linked (log : List Event) :
    ∃ a₁ m₁, Step LK EnvSpec.any log (.wait [] mK) (some (.callIn 64 [.sse 64 d2p24p1] [] 0 0))
        (.stmt knrBody.body (.endBlock [1] .stop) a₁ (recordEv [] (.callIn 64 [.sse 64 d2p24p1] [] 0 0)) m₁) ∧
      ∀ bk, m₁.blocks 1 = some bk → Mem.getBytes bk 0 4 = ([0, 0, 0x80, 0x4B] : List (BitVec 8)).map .int := by
  obtain ⟨a₁, m₁, hb, hm⟩ := knr_float_bind_linked
  refine ⟨a₁, m₁, .callIn trivial ⟨0, _, "g", rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl .nil (.scalar rfl ?_) rfl hb
    (Mem.not_envMeets_zero _ _), hm⟩
  show OfAbiList LK.target (LK.comps 0) (LK.enums 0) mK [.float .double] _ _ _
  exact .cons (.f64 rfl) .nil

/-- **The same callback has no step to undefined behaviour**: its one
target is `g`, the environment makes no operations, the SSE `double` is
read as `16777217.0`, and that binding exists (`knr_float_bind_linked`),
so `Step.callInUB`'s last premise fails. A spurious `.wrong` here would
excuse any target behaviour after a valid callback. -/
theorem knr_float_callIn_linked_no_ub (log : List Event) :
    ¬ Step LK EnvSpec.any log (.wait [] mK) (some (.callIn 64 [.sse 64 d2p24p1] [] 0 0)) .wrong := by
  intro h
  cases h with
  | envPlaceUB he _ _ _ hn => simp only [envRespOps, Option.some.injEq] at he; subst he; exact hn ⟨_, .nil⟩
  | callInUB _ ht _ hops hv hno =>
    cases hops
    obtain ⟨b, blk, f, hb, -, -, ha, hk, hd, -⟩ := ht
    by_cases h0 : b = 0
    · subst h0
      simp only [mK, ite_true, Option.some.injEq] at hb
      subst hb
      cases hk
      cases hd
      rcases hv with ⟨-, hl⟩ | ⟨hm⟩
      rotate_left; · exact absurd hm (by decide)
      cases hl with
      | cons h₁ h₂ =>
        cases h₂
        cases h₁
        obtain ⟨a₁, m₁, hb', -⟩ := knr_float_bind_linked
        exact hno ⟨a₁, m₁, [1], hb'⟩
    · simp [mK, h0] at hb

/-- `g` is the only function the environment may call at 64. -/
theorem knr_target_unique {u d body} (h : CallInTarget LK mK 64 u d body) :
    u = 0 ∧ d = knrDecl ∧ body = knrBody := by
  obtain ⟨b, blk, f, hb, -, -, -, hk, hd, -⟩ := h
  by_cases h0 : b = 0
  · subst h0
    simp only [mK, ite_true, Option.some.injEq] at hb
    subst hb
    cases hk
    cases hd
    exact ⟨rfl, rfl, rfl⟩
  · simp [mK, h0] at hb

/-- **A forbidden callback of `g` with an SSE `double` is the
environment's violation**: the shape rule reads `g`'s parameter with the
type it receives, the promoted `double` (C17 6.5.2.2p6), so the SSE64
argument has the right shape and the forbidding contract decides. -/
theorem knr_float_callIn_forbidden (E : EnvSpec) (log : List Event)
    (hc : ¬ E.topLevel (Event.eraseLog (mK.histView log)) mK.lastView mK.sharedView (.callIn 64 [.sse 64 d2p24p1] [] 0 0)) :
    EnvViolation LK E log [] mK (.callIn 64 [.sse 64 d2p24p1] [] 0 0) :=
  .inr ⟨mK, .nil, .inr ⟨0, knrDecl, knrBody, ⟨0, _, "g", rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, by decide +kernel, rfl⟩,
    .inl hc⟩

/-- **The same callback with an SSE `float` is impossible**, not a
violation, whatever the contract: `g`'s `float` parameter is received as
a `double`, so a 32-bit SSE argument has the wrong shape. -/
theorem knr_float_callIn_sse32_impossible (E : EnvSpec) (log : List Event) (x : BitVec 32) :
    ¬ EnvViolation LK E log [] mK (.callIn 64 [.sse 32 x] [] 0 0) := by
  intro hv
  have hsh : CallInShape LK mK 64 [.sse 32 x] := by
    rcases hv with ⟨hsh, -⟩ | ⟨m₁, hops, hsh, -⟩
    · exact hsh
    · cases hops; exact hsh
  rcases hsh with hn | ⟨u, d, body, h, -, hsh⟩
  · exact hn ⟨0, knrDecl, knrBody, ⟨0, _, "g", rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
  · obtain ⟨rfl, rfl, rfl⟩ := knr_target_unique h
    rw [show [AbiVal.sse 32 x].map (fun a => some a.shape) = [some (AbiVal.sse 32 0).shape] from rfl] at hsh
    exact absurd hsh (by decide +kernel)

/-- **A call of `g` from the units with the `double` `16777217.0`
enters its body** (`CallStep.internal`), `x` holding `16777216.0f`:
through `g`'s own type, a call without a prototype (C17 6.5.2.2p6), and
through the compatible prototype `int (double)` (6.5.2.2p7). -/
theorem knr_float_internal_linked (E : EnvSpec) (log : List Event) {e c k a stk fn args fty gen ty kids e' fps}
    (hu : a.unit = 0) (hfty : fty = knrTy ∨ fty = protoTy)
    (hp : Plug e (.op (.call fn args fty gen) ty kids) (.hole fps.flatten) e')
    (hv : valsOf kids = some ([.ptr (.blk 0 0 .whole), .f64 d2p24p1], fps)) (hnc : NoConflict fps)
    (hargs : args.toList.map (·.ty.ty) = [.float .double]) :
    ∃ a₁ m₁, CallStep LK E log e c k a stk mK none
        (.stmt knrBody.body (.endBlock [1] .stop) a₁ (.internal e' c k a :: stk) m₁) ∧
      ∀ bk, m₁.blocks 1 = some bk → Mem.getBytes bk 0 4 = ([0, 0, 0x80, 0x4B] : List (BitVec 8)).map .int := by
  obtain ⟨a₁, m₁, hb, hm⟩ := knr_float_bind_linked
  have hc : LK.CompatTy 0 0 (.function knrTy) (.function fty) := by
    rcases hfty with rfl | rfl <;> exact Linked.compatBy_none (by decide)
  have hd : LK.CompatTy 0 0 (.float .double) (.float .double) := Linked.compatBy_none (by decide)
  refine ⟨a₁, m₁, .internal (u := 0) (sym := "g") (d := knrDecl) (body := knrBody) hp hv hnc rfl rfl rfl rfl rfl rfl
    (by rw [hu]; exact hc) ?_ ?_ rfl rfl hb, hm⟩
  · rw [hargs, hu]
    exact .cons (.inl hd) .nil
  · intro v hv'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv'
    subst hv'
    exact fun h => by cases h

theorem bindParams_body {L' : Linked} {a m ps vs a' m' bs} (h : BindParams L' a m ps vs a' m' bs) :
    a'.body = a.body := by
  induction h with
  | nil => rfl
  | cons _ _ _ _ _ ih => exact ih
  | consFlt _ _ _ _ _ _ _ _ _ _ _ ih => exact ih
  | consAgg _ _ _ _ _ _ _ _ ih => exact ih

/-- **A call enters a function with volatile parameters at `volEntry`:**
every internal call step is to the body, for a function with no volatile
parameter, or to its `volEntry`. -/
theorem call_vol_param_entry {L' : Linked} {E : EnvSpec} {log e c k a stk m s k' a' stk' m'}
    (h : CallStep L' E log e c k a stk m none (.stmt s k' a' stk' m')) :
    (hasVolParam a'.body = false ∧ s = a'.body.body) ∨ (hasVolParam a'.body = true ∧ s = volEntry a'.body) := by
  cases h
  case internal => have hv := ‹hasVolParam _ = _›; have hb := ‹BindParams _ _ _ _ _ _ _ _›; exact .inl ⟨by rw [bindParams_body hb]; exact hv, by rw [bindParams_body hb]; rfl⟩
  case internalVol => have hv := ‹hasVolParam _ = _›; have hb := ‹BindParams _ _ _ _ _ _ _ _›; exact .inr ⟨by rw [bindParams_body hb]; exact hv, by rw [bindParams_body hb]; rfl⟩
  case internalMem => have hv := ‹hasVolParam _ = _›; have hb := ‹BindParams _ _ _ _ _ _ _ _›; exact .inl ⟨by rw [bindParams_body hb]; exact hv, by rw [bindParams_body hb]; rfl⟩
  case internalMemVol => have hv := ‹hasVolParam _ = _›; have hb := ‹BindParams _ _ _ _ _ _ _ _›; exact .inr ⟨by rw [bindParams_body hb]; exact hv, by rw [bindParams_body hb]; rfl⟩
  case internalVa =>
    have hb := ‹BindParams _ _ _ _ _ _ _ _›
    dsimp only
    rw [bindParams_body hb]
    dsimp only [Act.start]
    cases hasVolParam _ <;> simp

/-- **So does a callback** (`Step.callInVol`). -/
theorem callIn_vol_param_entry {L' : Linked} {E : EnvSpec} {log stk m f args ops lo top s k' a' stk' m'}
    (h : Step L' E log (.wait stk m) (some (.callIn f args ops lo top)) (.stmt s k' a' stk' m')) :
    (hasVolParam a'.body = false ∧ s = a'.body.body) ∨ (hasVolParam a'.body = true ∧ s = volEntry a'.body) := by
  cases h
  case callIn => have hv := ‹hasVolParam _ = _›; have hb := ‹BindParams _ _ _ _ _ _ _ _›; exact .inl ⟨by rw [bindParams_body hb]; exact hv, by rw [bindParams_body hb]; rfl⟩
  case callInVol => have hv := ‹hasVolParam _ = _›; have hb := ‹BindParams _ _ _ _ _ _ _ _›; exact .inr ⟨by rw [bindParams_body hb]; exact hv, by rw [bindParams_body hb]; rfl⟩

/-! ### A non-volatile access to a volatile object (C17 6.7.3p7 (N1570's p6))

`*(int *)&v` for `volatile int v`: block 0 is `v`'s, volatile, and the
access is through a lvalue of type `int`. -/

def nload : RExpr := .op (.conv .lvalue (lv intTy) false false []) intTy [.loc (.blk 0 4 .whole) []]
def nstore : RExpr := .op (.assign (lv intTy) (rv intTy)) intTy [.loc (.blk 0 4 .whole) [], .val (.int 1) []]

/-- The same memory, with `v`'s block not volatile (plain `int`s, an
`int[2]`). -/
def memN : Mem :=
  { blocks := fun b => if b = 0 then some { blk 8 seven vI2 with ty := SemTests.fxInts 2 } else none, next := 1, clock := 1, retMasks := [], handoffViews := [], vaSlots := fun _ _ => none, ambRep := id, vaLive := fun _ _ => false }

/-- The read has a `Red` step (the bytes hold 7, an ordinary load would
read it) ... -/
theorem vol_obj_nonvol_read_steps (a : Act) :
    Red ⟨L, a⟩ nload (mem 8 seven vI2) (.val (.int 7) [⟨false, 0, 4, 4, false, false, false, .plain⟩]) (mem 8 seven vI2) :=
  .load rfl rfl (.ofLoad (.mk (resolve4 (Nat.le_refl _)) rfl decode7) (by simp)) (by simp [WriteClash])

/-- ... and is undefined nevertheless (`RedUB.volObj`), so the program
goes wrong there (`Step.exprUBSome`). -/
theorem vol_obj_nonvol_read_ub (a : Act) : RedUB ⟨L, a⟩ nload (mem 8 seven vI2) :=
  .volObj rfl rfl (fun h => h) rfl (resolve4 (Nat.le_refl _)) rfl (Block.volBits_255 _ (Nat.le_refl _) (by vdecide) (by decide +kernel))
    (by vslice)

theorem vol_obj_nonvol_read_wrong (E : EnvSpec) (log : List Event) (a : Act) (c : ExprCont) (k : Cont) (stk : List Frame) :
    Step L E log (.expr nload c k a stk (mem 8 seven vI2)) none .wrong :=
  .exprUBSome (r' := nload) .here (vol_obj_nonvol_read_ub a)

/-! ### `*(int *)&v` from its expression

The elaborated `*(int *)&v` for a local `v` (block 0, holding 7), read:
`(int)` lvalue conversion of `*` of the cast of `&v`. With `volatile int
v`, the block's volatile bits are those of the declared type
`AllocLocals` gives it (`v`'s: all 32), and the evaluation reaches the
read, which is undefined; with a plain `int v` (no volatile bit) the
same evaluation reaches the same read, which reads 7. -/

/-- The local `v`, of type `t`. -/
def varV (t : QualType) : Ast.Expr := .mk (.var (.local "v")) t .lvalue default

/-- `*(int *)&v` read, for `v` of type `t`. -/
def castRead (t : QualType) : Ast.Expr :=
  .mk (.conv .lvalue
    (.mk (.deref (.mk (.conv .pointerToPointer (.mk (.addrOf (varV t)) (.mk (.pointer t) {} none) .rvalue default)
      true false []) ptrTy .rvalue default) false) intTy .lvalue default) false false []) intTy .rvalue default

/-- The read with its operand evaluated. -/
def castReadR (t : QualType) : RExpr :=
  .op (.conv .lvalue
    (.mk (.deref (.mk (.conv .pointerToPointer (.mk (.addrOf (varV t)) (.mk (.pointer t) {} none) .rvalue default)
      true false []) ptrTy .rvalue default) false) intTy .lvalue default) false false []) intTy [.loc (.blk 0 0 .whole) []]

def sevenAt0 : Nat → AByte := fun i => if i = 0 then .int 7 else .int 0

/-- `v`'s block, of declared type `t` (its volatile bits are `t`'s). -/
def vBlk (t : QualType) : Block := { blk 4 sevenAt0 with ty := SemTests.fixTy t }

def vMem (t : QualType) : Mem := { blocks := fun b => if b = 0 then some (vBlk t) else none, next := 1, clock := 1, retMasks := [], handoffViews := [], vaSlots := fun _ _ => none, ambRep := id, vaLive := fun _ _ => false }

def actCV : Act := { unit := 0, fn := default, body := default, locals := fun x => if x = "v" then some 0 else none, va := none }

theorem vBlk_volatile : (vBlk vintTy).VolatileAt 0 0 ∧ (vBlk vintTy).VolatileAt 3 7 ∧ (vBlk intTy).volFree = true :=
  ⟨Block.volatileAt_of_volAtB (by decide +kernel), Block.volatileAt_of_volAtB (by decide +kernel), by decide⟩

/-- The evaluation of `*(int *)&v` up to the read, whatever `v`'s type. -/
theorem castRead_star (t : QualType) :
    RedStar ⟨L, actCV⟩ (.src (castRead t)) (vMem t) (castReadR t) (vMem t) :=
  .step .here (.unfold rfl)
    (.step (.kid (i := 0) rfl .here) (.unfold rfl)
      (.step (.kid (i := 0) rfl (.kid (i := 0) rfl .here)) (.unfold rfl)
        (.step (.kid (i := 0) rfl (.kid (i := 0) rfl (.kid (i := 0) rfl .here))) (.unfold rfl)
          (.step (.kid (i := 0) rfl (.kid (i := 0) rfl (.kid (i := 0) rfl (.kid (i := 0) rfl .here)))) (.localVar rfl)
            (.step (.kid (i := 0) rfl (.kid (i := 0) rfl (.kid (i := 0) rfl .here))) .addrOf
              (.step (.kid (i := 0) rfl (.kid (i := 0) rfl .here))
                (.conv (.ptrToPtr rfl (.inr (.inr (aligned0 rfl rfl (by decide))))))
                (.step (.kid (i := 0) rfl .here) .deref .refl)))))))

theorem castRead_resolve (t : QualType) : (vMem t).Resolve (.blk 0 0 .whole) 4 4 0 0 :=
  .blk rfl rfl rfl (by simp [vBlk, blk]) (aligned0 rfl rfl (by decide))

theorem castRead_decode : Mem.Decode ((vMem intTy).commit (.blk 0 0 .whole) true) (.int 4 true) (Mem.getBytes (vBlk intTy) 0 4)
    (vMem intTy) (.int 7) := by
  rw [show Mem.getBytes (vBlk intTy) 0 4 = ([7, 0, 0, 0] : List (BitVec 8)).map .int from rfl]
  exact .int (exposeInts _ [7, 0, 0, 0]) rfl

/-- **With `volatile int v`, the read is undefined**, and the program goes
wrong there. -/
theorem cast_read_vol_ub : RedUB ⟨L, actCV⟩ (castReadR vintTy) (vMem vintTy) :=
  .volObj rfl rfl (fun h => h) rfl (castRead_resolve _) rfl
    (Block.volBits_255 _ (Nat.le_refl _) (by vdecide) (by decide +kernel))
    (by vslice)

theorem cast_read_vol_wrong (E : EnvSpec) (log : List Event) (c : ExprCont) (k : Cont) (stk : List Frame) :
    Step L E log (.expr (castReadR vintTy) c k actCV stk (vMem vintTy)) none .wrong :=
  .exprUBSome (r' := .hole []) (e' := .hole []) .here cast_read_vol_ub

/-- **With a plain `int v`, the same read reads 7**, and is not
`RedUB.volObj`: the block has no volatile bytes. -/
theorem cast_read_plain_steps :
    Red ⟨L, actCV⟩ (castReadR intTy) (vMem intTy) (.val (.int 7) [⟨false, 0, 0, 4, false, false, false, .plain⟩]) (vMem intTy) :=
  .load rfl rfl (.ofLoad (.mk (castRead_resolve _) rfl castRead_decode) (by simp)) (by simp [WriteClash])

theorem cast_read_plain_not_volObj {b off : Nat} {blk : Block} (hb : (vMem intTy).blocks b = some blk) :
    ¬ blk.VolBits off 4 (fun _ => 255) := by
  simp only [vMem] at hb
  split at hb
  · cases hb; exact Block.not_volBits_of_volFree vBlk_volatile.2.2 _ _ _
  · cases hb

/-- **A write through a non-volatile lvalue** is undefined too. -/
theorem vol_obj_nonvol_write_ub (a : Act) : RedUB ⟨L, a⟩ nstore (mem 8 seven vI2) :=
  .volObj rfl rfl (fun h => h) rfl (resolve4 (Nat.le_refl _)) rfl (Block.volBits_255 _ (Nat.le_refl _) (by vdecide) (by decide +kernel))
    (by vslice)

/-- **Through a character type too** (`*(char *)&v`): no type is
exempt. -/
def charTy : QualType := .mk (.int .char) {} none
def cload : RExpr := .op (.conv .lvalue (lv charTy) false false []) charTy [.loc (.blk 0 4 .whole) []]

theorem vol_obj_char_read_ub (a : Act) : RedUB ⟨L, a⟩ cload (mem 8 seven vI2) :=
  .volObj (c := .int 1 true) (al := 1) rfl rfl (fun h => h) rfl (.blk rfl rfl rfl (by decide) (aligned0 rfl rfl (by decide))) rfl (Block.volBits_255 _ (Nat.le_refl _) (by vdecide) (by decide +kernel))
    (by vslice)

/-- **The volatile read of the volatile object is not undefined**: its
type is volatile, and it is no redex of `RedUB.placed` either. -/
theorem vol_obj_vol_read_defined (a : Act) : ¬ RedUB ⟨L, a⟩ vload (mem 8 seven vI2) := by
  intro h
  cases h with
  | placed _ hr _ => obtain ⟨-, hv, -⟩ := hr; revert hv; decide
  | picked _ _ _ hr _ => obtain ⟨-, hv, -⟩ := hr; revert hv; decide
  | bitField _ hb _ => cases hb
  | volBitField ha => cases ha
  | volCplxLoad _ hc => exact hc.elim
  | volVa ha => cases ha
  | volAgg ha _ _ hc => cases ha <;> cases hc
  | nullptrAccess hn => obtain ⟨hv, -⟩ := hn; revert hv; decide
  | volObj ha hv _ => simp only [accessed, vload, lv, Option.some.injEq, Prod.mk.injEq] at ha; obtain ⟨-, rfl, -⟩ := ha; revert hv; decide

/-- **An ordinary object is unaffected**: with no volatile byte in `v`'s
block, `RedUB.volObj` has no byte to apply to. -/
theorem nonvol_obj_not_volatile (b : BlockId) (blk' : Block) (hb : memN.blocks b = some blk') :
    blk'.volFree = true := by
  simp only [memN] at hb; split at hb <;> cases hb; decide

/-- `volEntry`'s read of `b`'s bound value (`paramRead pVol`), with `b`
at block 0 (volatile) in `f`'s activation. -/
def actV : Act := { unit := 0, fn := default, body := bodyV, locals := fun x => if x = "b" then some 0 else none, va := none }
def entryRd : RExpr := .op (.conv .lvalue readB true false []) intTy [.loc (.blk 0 0 .whole) []]

/-- **The entry read of a volatile parameter is the semantics' own**
(`EntryRead`: the parameter by name, through its type without
`volatile`, as `paramRead` reads it) ... -/
theorem entry_read : EntryRead ⟨L, actV⟩ entryRd :=
  ⟨pVol, List.mem_cons_of_mem _ (List.mem_singleton_self _), rfl, rfl, rfl⟩

/-- ... so `RedUB.volObj` does not make it undefined, and binding a
volatile parameter stays defined (`vol_param_entry_trace`). -/
theorem entry_read_not_volObj (h : RedUB ⟨L, actV⟩ entryRd (mem 8 seven vI2)) :
    ∃ m₁, Mem.RevealMore (mem 8 seven vI2) m₁ ∧ ¬ ∃ r' m', Red ⟨L, actV⟩ entryRd m₁ r' m' := by
  cases h with
  | placed hm _ hn => exact ⟨_, hm, hn⟩
  | picked hrm hc hpk =>
    obtain ⟨_, _, _, _, ht, ha, -, -, hres⟩ := hc; cases ht; cases ha
    have hres' : Mem.Resolve _ (.blk 0 0 .whole) _ _ _ _ := hres
    cases hres'
    obtain ⟨-, i, -, hu⟩ := hrm.pickAt rfl hpk
    simp only [blk, seven] at hu; split at hu <;> cases hu
  | bitField hm _ hn => exact ⟨_, hm, hn⟩
  | volBitField ha => cases ha
  | volCplxLoad _ hc => exact hc.elim
  | volVa ha => cases ha
  | volAgg ha _ _ hc => cases ha <;> cases hc
  | nullptrAccess _ hm hn => exact ⟨_, hm, hn⟩
  | volObj _ _ hne => exact absurd entry_read hne

/-- **Nothing else is exempt**: a read by name of a parameter that is not
volatile (`a`), or of `b` through its declared type, is no `EntryRead`,
even with the entry-only marker ... -/
theorem entry_read_narrow :
    ¬ EntryRead ⟨L, actV⟩ (.op (.conv .lvalue (.mk (.var (.local "a")) intTy .lvalue default) true false []) intTy [.loc (.blk 0 4 .whole) []]) ∧
      ¬ EntryRead ⟨L, actV⟩ (.op (.conv .lvalue (.mk (.var (.local "b")) vintTy .lvalue default) true false []) intTy [.loc (.blk 0 4 .whole) []]) := by
  refine ⟨fun ⟨p, hp, hn, hv, _⟩ => ?_, fun ⟨p, hp, hn, hv, ht⟩ => ?_⟩
  · simp [actV, bodyV] at hp; rcases hp with rfl | rfl
    · revert hv; decide
    · revert hn; decide
  · simp [actV, bodyV] at hp; rcases hp with rfl | rfl
    · revert hv; decide
    · have := congrArg (fun q : QualType => q.quals.volatile) ht; revert this; decide

/-- ... and **the shape without the marker is no `EntryRead`**: `b` read
by name through `int`, as `paramRead` reads it, but by an unmarked lvalue
conversion (`fromCast` false, as every source read is: `CastFlagOK`). -/
theorem entry_read_unmarked :
    ¬ EntryRead ⟨L, actV⟩ (.op (.conv .lvalue readB false false []) intTy [.loc (.blk 0 0 .whole) []]) := by
  simp [EntryRead]

/-- ... so `RedUB.volObj` applies to it: the unmarked read of `b` by name
through `int`, of `b`'s volatile block, is a non-volatile access to a
volatile object (C17 6.7.3p7 (N1570's p6)), undefined, where the marked
`entryRd` of the same bytes is not (`entry_read_not_volObj`). -/
theorem entry_read_unmarked_volObj :
    RedUB ⟨L, actV⟩ (.op (.conv .lvalue readB false false []) intTy [.loc (.blk 0 0 .whole) []]) (mem 8 seven vI2) :=
  .volObj rfl rfl entry_read_unmarked rfl (.blk rfl rfl rfl (by simp [blk]; decide) (aligned0 rfl rfl (by decide))) rfl
    (by
      simp [VolTouch, readB, namedObj, Act.localVar, actV, bodyV, pVol, pInt]
      rw [if_pos (by decide)]
      exact .inl ⟨rfl, ⟨0, by decide⟩, 0, by decide⟩)
    (by vslice)

/-! ### Which bytes are volatile (`volRanges`) -/

/-- A volatile object's bytes are all volatile, a plain one's none. -/
theorem volRanges_scalar : volRanges T #[] #[] 4 vintTy = [(0, 4)] ∧ volRanges T #[] #[] 4 intTy = [] := by decide

/-- An array of volatile elements is volatile throughout. -/
theorem volRanges_array : volRanges T #[] #[] 8 (.mk (.array vintTy (.fixed 2)) {} none) = [(0, 8)] := by decide

/-- `struct sv { int a; volatile int v; }`: 8 bytes, `v` at offset 4. -/
def svComp : Composite :=
  { tag := some "sv", isUnion := false, size := 8, align := 4, complete := true, hasFlexibleArray := false, packed := false,
    members := #[{ name := some "a", type := intTy, offset := 0, align := 4 }, { name := some "v", type := vintTy, offset := 4, align := 4 }] }

def svTy : QualType := .mk (.composite 0) {} none

/-- `struct n { char c; struct sv s; }`: 12 bytes, `s` at offset 4. -/
def nComp : Composite :=
  { tag := some "n", isUnion := false, size := 12, align := 4, complete := true, hasFlexibleArray := false, packed := false,
    members := #[{ name := some "c", type := charTy, offset := 0, align := 1 }, { name := some "s", type := svTy, offset := 4, align := 4 }] }

/-- **Only a volatile member's bytes are volatile**, ... -/
theorem volRanges_member : volRanges T #[svComp] #[] 8 svTy = [(4, 8)] := by decide

/-- ... in each element of an array of such structures ... -/
theorem volRanges_member_array :
    volRanges T #[svComp] #[] 16 (.mk (.array svTy (.fixed 2)) {} none) = [(4, 8), (12, 16)] := by decide

/-- ... and in a structure nested in another. -/
theorem volRanges_nested : volRanges T #[svComp, nComp] #[] 12 (.mk (.composite 1) {} none) = [(8, 12)] := by decide

/-- A volatile structure is volatile throughout. -/
theorem volRanges_vol_struct : volRanges T #[svComp] #[] 8 (.mk (.composite 0) { volatile := true } none) = [(0, 8)] := by
  decide

/-- An `x` of type `struct sv` at block 0: `v`'s bits, of bytes 4 to 8,
are volatile (`Block.VolatileAt`). -/
def svBlk : Block :=
  { blk 8 seven vI2 with ty := .declared { target := .x86_64_linux, unit := 0, comps := #[svComp], enums := #[], type := svTy } }

def memS : Mem :=
  { blocks := fun b => if b = 0 then some svBlk else none, next := 1, clock := 1, retMasks := [], handoffViews := [], vaSlots := fun _ _ => none, ambRep := id, vaLive := fun _ _ => false }

/-- **`*(int *)&x.v` is undefined** (`RedUB.volObj`): the access touches
`v`'s bytes. -/
theorem vol_member_nonvol_read_ub (a : Act) : RedUB ⟨L, a⟩ nload memS :=
  .volObj rfl rfl (fun h => h) rfl (.blk rfl rfl rfl (by vdecide) (aligned0 rfl rfl (by vdecide))) rfl
    (Block.volBits_255 _ (Nat.le_refl _) (by vdecide) (by decide +kernel))
    (by vslice)

/-- **The other member is ordinary**: an access to `x.a` (bytes 0 to 4)
touches no volatile bit (`Block.VolBits`) ... -/
theorem other_member_no_hit : ¬ svBlk.VolBits 0 4 (fun _ => 255) :=
  Block.not_volBits_of_noVolBitsB (by decide +kernel)

/-- ... but one reaching into `v` from `a` (bytes 3 to 5) does. -/
theorem straddle_hit : svBlk.VolBits 3 2 (fun _ => 255) :=
  Block.volBits_255 4 (by decide) (by decide) (by decide +kernel)

/-- An access of no bytes touches none, even inside `v`. -/
theorem empty_no_hit : ¬ svBlk.VolBits 5 0 (fun _ => 255) := fun ⟨_, _, h1, h2, _⟩ => by omega

/-- An access strictly inside `v` touches it. -/
theorem inside_hit : svBlk.VolBits 5 1 (fun _ => 255) :=
  Block.volBits_255 5 (by decide) (by decide) (by decide +kernel)

/-- `union uv { volatile int v; int i; }`: the members share bytes 0 to
4, so they are volatile (`volRanges`): `u.i` reads them through a
non-volatile lvalue (docs/C-SEMANTICS.md, *Volatile accesses*). -/
def uvComp : Composite :=
  { tag := some "uv", isUnion := true, size := 4, align := 4, complete := true, hasFlexibleArray := false, packed := false,
    members := #[{ name := some "v", type := vintTy, offset := 0, align := 4 }, { name := some "i", type := intTy, offset := 0, align := 4 }] }

theorem volRanges_union : volRanges T #[uvComp] #[] 4 (.mk (.composite 0) {} none) = [(0, 4)] := by decide

/-- `struct m2 { int a; volatile int v[2][3]; }`: an array of arrays as a
member, at offset 4, 24 bytes. -/
def m2Comp : Composite :=
  { tag := some "m2", isUnion := false, size := 28, align := 4, complete := true, hasFlexibleArray := false, packed := false,
    members := #[{ name := some "a", type := intTy, offset := 0, align := 4 },
      { name := some "v", type := .mk (.array (.mk (.array vintTy (.fixed 3)) {} none) (.fixed 2)) {} none, offset := 4, align := 4 }] }

theorem volRanges_member_2d : volRanges T #[m2Comp] #[] 28 (.mk (.composite 0) {} none) = [(4, 28)] := by decide

/-- Unions nested four deep, each holding the one before it twice,
with no volatile member: the table is settled in a few rounds, each
visiting each member once. -/
def unionOf (ms : Array Member) : Composite :=
  { tag := none, isUnion := true, size := 4, align := 4, complete := true, hasFlexibleArray := false, packed := false,
    members := ms }

def chain : Nat → List Composite
  | 0 => [unionOf #[{ name := some "i", type := intTy, offset := 0, align := 4 }]]
  | k + 1 => chain k ++ [unionOf #[{ name := some "a", type := .mk (.composite k) {} none, offset := 0, align := 4 },
      { name := some "b", type := .mk (.composite k) {} none, offset := 0, align := 4 }]]

theorem volRanges_chain : volRanges T (chain 4).toArray #[] 4 (.mk (.composite 4) {} none) = [] := by decide

/-- The same chain over a union with a volatile member: the members'
ranges are merged at each level (`mergeRanges`), so the mask stays one
range. -/
def chainV : Nat → List Composite
  | 0 => [unionOf #[{ name := some "v", type := vintTy, offset := 0, align := 4 }]]
  | k + 1 => chainV k ++ [unionOf #[{ name := some "a", type := .mk (.composite k) {} none, offset := 0, align := 4 },
      { name := some "b", type := .mk (.composite k) {} none, offset := 0, align := 4 }]]

theorem volRanges_chain_vol : volRanges T (chainV 6).toArray #[] 4 (.mk (.composite 6) {} none) = [(0, 4)] := by decide

/-- Each union's ranges are computed once (`compMemo`), so a chain 40
deep, with `2 ^ 40` paths to `v`, is evaluated. -/
theorem volRanges_chain_vol_deep : volRanges T (chainV 40).toArray #[] 4 (.mk (.composite 40) {} none) = [(0, 4)] := by
  decide +kernel

/-- A table whose union holds itself by value (no C program has one)
has no volatile bytes past the levels (`compMemo` keeps the fallback,
`[]`, for the entry that needs it): with no volatile member, none at
all; with a volatile `int` beside the cycle in the union asked for, that
member's bytes, which its own `compRanges` reads directly (a volatile
member of another entry of the cycle can be lost:
`volRanges_cyclic_overwrite`). -/
theorem volRanges_cyclic :
    volRanges T #[unionOf #[{ name := some "a", type := .mk (.composite 0) {} none, offset := 0, align := 4 }]] #[] 4
      (.mk (.composite 0) {} none) = [] := by decide

theorem volRanges_cyclic_vol :
    volRanges T #[{ unionOf #[{ name := some "a", type := .mk (.composite 0) {} none, offset := 0, align := 4 },
      { name := some "v", type := vintTy, offset := 0, align := 4 }] with size := 8 }] #[] 8
      (.mk (.composite 0) {} none) = [(0, 4)] := by decide

/-- An indirect cycle, through a one-element array (`A` holds `B[1]`,
`B` holds `A`), with no volatile qualifier, has no volatile bytes. -/
theorem volRanges_cyclic_indirect :
    volRanges T #[unionOf #[{ name := some "b", type := .mk (.array (.mk (.composite 1) {} none) (.fixed 1)) {} none, offset := 0, align := 4 }],
      unionOf #[{ name := some "a", type := .mk (.composite 0) {} none, offset := 0, align := 4 }]] #[] 4
      (.mk (.composite 0) {} none) = [] := by decide

/-- On a cyclic table a visit with no fuel left writes `[]` into the memo
over ranges an earlier visit computed (`volTable`): `A` holds `B` first
and itself second, `B` a volatile `int`; `B`'s range, computed first,
is overwritten by the visit through `A`'s cycle, and `A` has none. -/
theorem volRanges_cyclic_overwrite :
    volRanges T #[unionOf #[{ name := some "b", type := .mk (.composite 1) {} none, offset := 0, align := 4 },
        { name := some "a", type := .mk (.composite 0) {} none, offset := 0, align := 4 }],
      unionOf #[{ name := some "v", type := vintTy, offset := 0, align := 4 }]] #[] 4
      (.mk (.composite 0) {} none) = [] := by decide

/-- `compMemo` keeps the fallback past the levels in its memo, so the
entry that needs it reads it: a union holding itself, one level, a
fallback `[(0, 1)]` and a default `[]`. -/
theorem compMemo_base_kept :
    (compMemo #[unionOf #[{ name := some "a", type := .mk (.composite 0) {} none, offset := 0, align := 4 }]]
      heldComps (fun _ tab => tab 0) (fun _ => [(0, 1)]) [] 1 0 .nil).1 = [(0, 1)] := by decide

/-- A structure the object does not hold contributes no ranges: `struct
sv` in the table, with a volatile member of its own, is not among the
structures and unions a `union uv` holds (`volTable`, `heldComps`), and
does not change its mask. -/
theorem volRanges_unheld : volRanges T #[svComp, uvComp] #[] 4 (.mk (.composite 1) {} none) = [(0, 4)] := by decide

/-- **An access that touches no volatile byte is not `RedUB.volObj`**:
the read of `x.a`, bytes 0 to 4 of `memS`, is undefined only if it has
no step (`RedUB.placed`). -/
def aload : RExpr := .op (.conv .lvalue (lv intTy) false false []) intTy [.loc (.blk 0 0 .whole) []]

theorem other_member_read_not_volObj (a : Act) (h : RedUB ⟨L, a⟩ aload memS) :
    ∃ m₁, Mem.RevealMore memS m₁ ∧ ¬ ∃ r' m', Red ⟨L, a⟩ aload m₁ r' m' := by
  cases h with
  | placed hm _ hn => exact ⟨_, hm, hn⟩
  | picked hrm hc hpk =>
    obtain ⟨_, _, _, _, ht, ha, -, -, hres⟩ := hc; cases ht; cases ha
    have hres' : Mem.Resolve _ (.blk 0 0 .whole) _ _ _ _ := hres
    cases hres'
    obtain ⟨-, i, -, hu⟩ := hrm.pickAt rfl hpk
    simp only [svBlk, blk, seven] at hu; split at hu <;> cases hu
  | bitField hm _ hn => exact ⟨_, hm, hn⟩
  | volBitField ha => cases ha
  | volCplxLoad _ hc => exact hc.elim
  | volVa ha => cases ha
  | volAgg ha _ _ hc => cases ha <;> cases hc
  | nullptrAccess _ hm hn => exact ⟨_, hm, hn⟩
  | volObj ha _ _ hc hr hb hv =>
    simp only [accessed, aload, Option.some.injEq, Prod.mk.injEq] at ha
    obtain ⟨rfl, rfl, rfl⟩ := ha
    change accessOf T #[] intTy = _ at hc
    rw [show accessOf T #[] intTy = some (.int 4 true, 4) from rfl] at hc
    cases hc
    cases hr
    simp only [memS, ↓reduceIte, Option.some.injEq] at hb
    subst hb
    exact absurd hv other_member_no_hit

/-- **Nor is an access to an ordinary object** (`memN`, no volatile byte). -/
theorem nonvol_read_not_volObj (a : Act) (h : RedUB ⟨L, a⟩ nload memN) :
    ∃ m₁, Mem.RevealMore memN m₁ ∧ ¬ ∃ r' m', Red ⟨L, a⟩ nload m₁ r' m' := by
  cases h with
  | placed hm _ hn => exact ⟨_, hm, hn⟩
  | picked hrm hc hpk =>
    obtain ⟨_, _, _, _, ht, ha, -, -, hres⟩ := hc; cases ht; cases ha
    have hres' : Mem.Resolve _ (.blk 0 4 .whole) _ _ _ _ := hres
    cases hres'
    obtain ⟨-, i, -, hu⟩ := hrm.pickAt rfl hpk
    simp only [blk, seven] at hu; split at hu <;> cases hu
  | bitField hm _ hn => exact ⟨_, hm, hn⟩
  | volBitField ha => cases ha
  | volCplxLoad _ hc => exact hc.elim
  | volVa ha => cases ha
  | volAgg ha _ _ hc => cases ha <;> cases hc
  | nullptrAccess _ hm hn => exact ⟨_, hm, hn⟩
  | volObj ha _ _ _ hr hb hv =>
    simp only [accessed, nload, Option.some.injEq, Prod.mk.injEq] at ha
    obtain ⟨rfl, rfl, rfl⟩ := ha
    cases hr
    simp only [memN, ↓reduceIte, Option.some.injEq] at hb
    subst hb
    exact absurd hv (Block.not_volBits_of_volFree (by decide) _ _ _)

/-! ### Named lvalues: by designation (`namedObj`, `VolTouch`)

A unit with `union uv { volatile int v; int i; } u;` (block 0, bytes 0
to 4 volatile), `union nu { struct sv s; int w[2]; } n;` (block 1, `s.v`
at bytes 4 to 8) and `volatile int w;` (block 2). -/

/-- `struct sv`, at index 1 of this table. -/
def svU : Composite := { svComp with members := #[{ name := some "a", type := intTy, offset := 0, align := 4 },
  { name := some "v", type := vintTy, offset := 4, align := 4 }] }

def svUTy : QualType := .mk (.composite 1) {} none

def nuComp : Composite :=
  { tag := some "nu", isUnion := true, size := 8, align := 4, complete := true, hasFlexibleArray := false, packed := false,
    members := #[{ name := some "s", type := svUTy, offset := 0, align := 4 },
      { name := some "w", type := .mk (.array intTy (.fixed 2)) {} none, offset := 0, align := 4 }] }

/-- `struct sa { int a[1]; volatile int v; }`, at index 3. -/
def saComp : Composite :=
  { tag := some "sa", isUnion := false, size := 8, align := 4, complete := true, hasFlexibleArray := false, packed := false,
    members := #[{ name := some "a", type := .mk (.array intTy (.fixed 1)) {} none, offset := 0, align := 4 },
      { name := some "v", type := vintTy, offset := 4, align := 4 }] }

def uTy : QualType := .mk (.composite 0) {} none
def nTy : QualType := .mk (.composite 2) {} none

/-- `struct { double d; char c; volatile enum e a[]; }`, at index 5:
`a` at byte 12, one four-byte element fitting in 16 bytes. -/
def flexEnU : Composite :=
  { tag := none, isUnion := false, size := 16, align := 8, complete := true, hasFlexibleArray := true, packed := false,
    members := #[{ name := some "d", type := .mk (.float .double) {} none, offset := 0, align := 8 },
      { name := some "c", type := .mk (.int .char) {} none, offset := 8, align := 1 },
      { name := some "a", type := .mk (.array (.mk (.enum 0) { volatile := true } none) .incomplete) {} none,
        offset := 12, align := 4 }] }

/-- `union { int a[2]; volatile int v[2]; }`, at index 6. -/
def uawComp : Composite :=
  { tag := none, isUnion := true, size := 8, align := 4, complete := true, hasFlexibleArray := false, packed := false,
    members := #[{ name := some "a", type := .mk (.array intTy (.fixed 2)) {} none, offset := 0, align := 4 },
      { name := some "v", type := .mk (.array vintTy (.fixed 2)) {} none, offset := 0, align := 4 }] }

/-- `struct ss { union uv a[1]; int pad; }`, at index 4. -/
def ssComp : Composite :=
  { tag := some "ss", isUnion := false, size := 8, align := 4, complete := true, hasFlexibleArray := false, packed := false,
    members := #[{ name := some "a", type := .mk (.array uTy (.fixed 1)) {} none, offset := 0, align := 4 },
      { name := some "pad", type := intTy, offset := 4, align := 4 }] }

/-- `struct { volatile int v[2]; int s; }`, at index 8. -/
def svaComp : Composite :=
  { tag := none, isUnion := false, size := 12, align := 4, complete := true, hasFlexibleArray := false, packed := false,
    members := #[{ name := some "v", type := .mk (.array vintTy (.fixed 2)) {} none, offset := 0, align := 4 },
      { name := some "s", type := intTy, offset := 8, align := 4 }] }

/-- `struct __va_list_tag { unsigned gp_offset; unsigned fp_offset; void
*overflow_arg_area; void *reg_save_area; }`, at index 9: the x86-64
System V psABI's `va_list` is an array of one such structure (the psABI
leaves it unnamed; `__va_list_tag` is the frontend's name). -/
def vaTagComp : Composite :=
  { tag := some "__va_list_tag", isUnion := false, size := 24, align := 8, complete := true, hasFlexibleArray := false,
    packed := false,
    members := #[{ name := some "gp_offset", type := .mk (.int .uint) {} none, offset := 0, align := 4 },
      { name := some "fp_offset", type := .mk (.int .uint) {} none, offset := 4, align := 4 },
      { name := some "overflow_arg_area", type := .mk (.pointer (.mk .void {} none)) {} none, offset := 8, align := 8 },
      { name := some "reg_save_area", type := .mk (.pointer (.mk .void {} none)) {} none, offset := 16, align := 8 }] }

/-- `volatile va_list`: an array of one volatile `struct __va_list_tag`. -/
def vVaListTy : QualType := .mk (.array (.mk (.composite 9) { volatile := true } none) (.fixed 1)) {} none

/-- `union { volatile va_list v; char b[24]; }`, at index 10. -/
def uvaComp : Composite :=
  { tag := none, isUnion := true, size := 24, align := 8, complete := true, hasFlexibleArray := false, packed := false,
    members := #[{ name := some "v", type := vVaListTy, offset := 0, align := 8 },
      { name := some "b", type := .mk (.array (.mk (.int .char) {} none) (.fixed 24)) {} none, offset := 0, align := 1 }] }

/-- `struct { volatile va_list v; int s; }`, at index 11. -/
def svlComp : Composite :=
  { tag := none, isUnion := false, size := 32, align := 8, complete := true, hasFlexibleArray := false, packed := false,
    members := #[{ name := some "v", type := vVaListTy, offset := 0, align := 8 },
      { name := some "s", type := intTy, offset := 24, align := 4 }] }

/-- `struct S;`, incomplete in this unit, at index 7. -/
def incComp : Composite :=
  { tag := some "S", isUnion := false, size := 0, align := 0, complete := false, hasFlexibleArray := false,
    packed := false, members := #[] }

def sIncTy : QualType := .mk (.composite 7) {} none

/-- `struct S s;`, declared here and defined in another unit -/
def sInc : GlobalVar :=
  { name := "s", symbol := "s", type := sIncTy, linkage := .external, status := .declaration, threadLocal := false,
    align := 4, loc := default }

/-- `union uv g;` -/
def gU : GlobalVar :=
  { name := "g", symbol := "g", type := uTy, linkage := .external, status := .definition, threadLocal := false,
    align := 4, loc := default }

def unitU : Program where
  target := "x86_64-linux"
  composites := #[uvComp, svU, nuComp, saComp, ssComp, flexEnU, uawComp, incComp, svaComp, vaTagComp, uvaComp, svlComp]
  enums := #[]
  strings := #[]
  globals := #[gU, sInc]
  functions := #[]

def LU : Linked := { target := T, profile := fun _ => VerifiedCC.C.Profile.base, units := [unitU] }

def bodyU : FunctionBody :=
  { params := #[], body := .block #[] #[],
    locals := #[{ name := "u", type := uTy, align := 4, loc := default }, { name := "n", type := nTy, align := 4, loc := default },
      { name := "w", type := vintTy, align := 4, loc := default },
      { name := "ua", type := .mk (.array uTy (.fixed 2)) {} none, align := 4, loc := default },
      { name := "sa", type := .mk (.composite 3) {} none, align := 4, loc := default },
      { name := "ss", type := .mk (.array (.mk (.composite 4) {} none) (.fixed 2)) {} none, align := 4, loc := default },
      { name := "va", type := .mk (.array vintTy (.fixed 1)) {} none, align := 4, loc := default },
      { name := "fs", type := .mk (.composite 5) {} none, align := 8, loc := default },
      { name := "uw", type := .mk (.composite 6) {} none, align := 4, loc := default },
      { name := "sva", type := .mk (.composite 8) {} none, align := 4, loc := default },
      { name := "uva", type := .mk (.composite 10) {} none, align := 8, loc := default },
      { name := "svl", type := .mk (.composite 11) {} none, align := 8, loc := default }] }

def actU : Act :=
  { unit := 0, fn := default, body := bodyU,
    locals := fun x => if x = "u" then some 0 else if x = "n" then some 1 else if x = "w" then some 2 else none, va := none }

def XU : Ctx := ⟨LU, actU⟩

/-- The declarations of `bodyU`'s aggregates: `union uv ua[2]`, `struct
ss ss[2]`, `struct sa sa`, `volatile int va[1]`, `fs`, `uw`, `sva`, `uva` and `svl`. -/
def uaQT : QualType := .mk (.array uTy (.fixed 2)) {} none
def ssQT : QualType := .mk (.array (.mk (.composite 4) {} none) (.fixed 2)) {} none
def saQT : QualType := .mk (.composite 3) {} none
def vaQT : QualType := .mk (.array vintTy (.fixed 1)) {} none
def fsQT : QualType := .mk (.composite 5) {} none
def uwQT : QualType := .mk (.composite 6) {} none
def svaQT : QualType := .mk (.composite 8) {} none
def uvaQT : QualType := .mk (.composite 10) {} none
def svlQT : QualType := .mk (.composite 11) {} none

/-- `struct S { int a; volatile int v; }`, `s`'s type in the other unit
that defines it (its block's declared type, in that unit's table). -/
def sDefComp : Composite :=
  { tag := some "S", isUnion := false, size := 8, align := 4, complete := true, hasFlexibleArray := false,
    packed := false,
    members := #[{ name := some "a", type := intTy, offset := 0, align := 4 },
      { name := some "v", type := vintTy, offset := 4, align := 4 }] }
def sDefTy : DeclTy :=
  .declared { target := T, unit := 1, comps := #[sDefComp], enums := #[], type := .mk (.composite 0) {} none }

/-- A block of `size` bytes of declared type `ty`: these tests judge an
access by designation, and fall back to the block's volatile bits
(`VolTouch`'s `Block.VolBits`) where it designates nothing. -/
def uBT (size : Nat) (ty : DeclTy) : Block := blk size zeros ty

/-- `uBT` for a declaration `t` of `LU`'s unit. -/
def uB (size : Nat) (t : QualType) : Block := uBT size (LU.declTy 0 t)

/-- A block of `size` bytes each of whose bits is volatile (`volatile
unsigned char`s, as another unit's definition of the object may make
it, `union uv { volatile int v; volatile int i; }` say): an access to
it through a designation that names a non-volatile object touches
nothing, and the same access with its designation lost touches a
volatile bit, so a test on it tells the two apart. -/
def vB (size : Nat) : Block := uBT size (vBytes size)

def varU (x : String) (t : QualType) : Ast.Expr := .mk (.var (.local x)) t .lvalue default
def mem' (e : Ast.Expr) (c i : Nat) (t : QualType) : Ast.Expr := .mk (.member e c i) t .lvalue default

/-- `u.i`, `u.v`, `n.s`, `n.s.a`. -/
def ui : Ast.Expr := mem' (varU "u" uTy) 0 1 intTy
def uv : Ast.Expr := mem' (varU "u" uTy) 0 0 vintTy
def ns : Ast.Expr := mem' (varU "n" nTy) 2 0 svUTy
def nsa : Ast.Expr := mem' ns 1 0 intTy

/-- The masks of `u` and `n` are the bytes of their volatile members. -/
theorem volRanges_u_n : volRanges T unitU.composites unitU.enums 4 uTy = [(0, 4)] ∧ volRanges T unitU.composites unitU.enums 8 nTy = [(4, 8)] := by
  decide

/-- **`u.i` touches no volatile object** (C17 6.5.2.3p3: it designates
`i`), though its bytes are `v`'s. -/
theorem union_member_not_touch (blk : Block) : ¬ VolTouch XU (some ui) blk 0 4 (fun _ => 255) := by
  intro h
  rcases h with h | h
  · cases h.1
  · obtain ⟨r, hr, -⟩ := h
    cases hr

/-- So `u.i = 1` is not `RedUB.volObj`. -/
def uiStore : RExpr := .op (.assign ui (rv intTy)) intTy [.loc (.blk 0 0 .whole) [], .val (.int 1) []]

theorem union_member_write_not_volObj (m : Mem) (h : RedUB XU uiStore m) :
    ∃ m₁, Mem.RevealMore m m₁ ∧ ¬ ∃ r' m', Red XU uiStore m₁ r' m' := by
  cases h with
  | placed hm _ hn => exact ⟨_, hm, hn⟩
  | picked _ hc => obtain ⟨_, _, _, _, ht, ha, -⟩ := hc; cases ht
  | bitField hm _ hn => exact ⟨_, hm, hn⟩
  | volBitField ha => cases ha
  | volCplxStore _ hc => exact hc.elim
  | volVa ha => cases ha
  | volAgg ha _ _ hc => cases ha <;> cases hc
  | nullptrAccess _ hm hn => exact ⟨_, hm, hn⟩
  | earlyRead _ _ _ _ hd => simp [RExpr.done] at hd
  | earlyVolObj _ _ _ _ hd => simp [RExpr.done] at hd
  | volObj ha _ _ hc hr _ hv =>
    simp only [accessed, uiStore, Option.some.injEq, Prod.mk.injEq] at ha
    obtain ⟨rfl, rfl, rfl⟩ := ha
    change accessOf T #[] intTy = _ at hc
    rw [show accessOf T #[] intTy = some (.int 4 true, 4) from rfl] at hc
    cases hc
    cases hr
    exact absurd hv (union_member_not_touch _)

/-- **Nor does `n.s.a`** (in a structure in a union, beside the volatile
`n.s.v`). -/
theorem nested_member_not_touch : ¬ VolTouch XU (some nsa) (uB 16 nTy) 0 4 (fun _ => 255) := by
  intro h
  rcases h with h | h
  · cases h.1
  · exact absurd h (VolFacts.not_range_volBits (by decide +kernel))

/-- **A named access of no bits touches nothing**, even of the object
declared `volatile`: `w`, through an empty mask (`VolTouch` asks the
named shortcut for an accessed bit). -/
theorem named_empty_mask_not_touch : ¬ VolTouch XU (some (varU "w" intTy)) (uB 16 vintTy) 0 4 (fun _ => 0) := by
  rintro (⟨-, j, k, -, -, hk⟩ | ⟨r, -, j, k, -, -, hk, -⟩) <;> simp at hk

/-- **Through a named lvalue, a declared `volatile` object is touched**:
`w` (a volatile local), `u.v` and `n.s.v` (volatile members), and `sa`
whole (`struct sa { int a[1]; volatile int v; }`, an object with a
volatile member whose bits no other member shares), each through a type
without `volatile`. -/
theorem named_touch :
    VolTouch XU (some (varU "w" intTy)) (uB 16 vintTy) 0 4 (fun _ => 255) ∧
      VolTouch XU (some (mem' (varU "u" uTy) 0 0 intTy)) (uB 16 uTy) 0 4 (fun _ => 255) ∧
      VolTouch XU (some (mem' ns 1 1 intTy)) (uB 16 nTy) 4 4 (fun _ => 255) ∧
      VolTouch XU (some (varU "sa" saQT)) (uB 8 saQT) 0 8 (fun _ => 255) :=
  ⟨.inl ⟨rfl, _, 0, Nat.le_refl _, by omega, by decide⟩, .inl ⟨rfl, _, 0, Nat.le_refl _, by omega, by decide⟩, .inl ⟨rfl, _, 0, Nat.le_refl _, by omega, by decide⟩, .inr ⟨(4, 8), by decide, Block.volBits_255 4 (by decide) (by decide) (by decide +kernel)⟩⟩

/-- **`n` or `n.s` whole touches no volatile bit** (`Block.VolBits`):
`n.s.v`'s bytes, 4 to 8, are in `n.s`'s volatile ranges (`volRanges`),
but `union nu`'s other member `w[1]` covers each of their bits too, so
none is volatile (`Block.VolatileAt`: volatile at every leaf covering
it). Before volatility per bit, the ranges alone made these accesses
undefined. -/
theorem named_union_whole_not_touch :
    ¬ VolTouch XU (some (varU "n" nTy)) (uB 16 nTy) 0 8 (fun _ => 255) ∧
      ¬ VolTouch XU (some ns) (uB 16 nTy) 0 8 (fun _ => 255) := by
  refine ⟨fun h => ?_, fun h => ?_⟩ <;> rcases h with h | h
  · cases h.1
  · exact absurd h (VolFacts.not_range_volBits (by decide +kernel))
  · cases h.1
  · exact absurd h (VolFacts.not_range_volBits (by decide +kernel))

/-- **`(&u)->i` is `u.i`** (C17 6.5.2.3p4): `*&u` designates `u`. -/
def arrowUi : Ast.Expr :=
  mem' (.mk (.deref (.mk (.addrOf (varU "u" uTy)) (.mk (.pointer uTy) {} none) .rvalue default) false) uTy .lvalue default)
    0 1 intTy

theorem arrow_member_not_touch : ¬ VolTouch XU (some arrowUi) (uB 16 uTy) 0 4 (fun _ => 255) := by
  intro h
  rcases h with h | h
  · cases h.1
  · exact absurd h (VolFacts.not_range_volBits (by decide +kernel))

/-- An index that is not a constant: `k`. -/
def idxV : Ast.Expr := .mk (.var (.local "k")) intTy .rvalue default

/-- A constant index. -/
def idxC (k : Int) : Ast.Expr := .mk (.intConst k) intTy .rvalue default

/-- **`ua[k].i` is an element's `i`** (C17 6.5.2.1p2), for `union uv
ua[2]`: the frontend's `*(ua + k)` on the decayed array designates an
element of `ua`, the one the access's offset is in. -/
def uaElem : Ast.Expr :=
  .mk (.deref (.mk (.ptrAdd (.mk (.conv .arrayDecay (varU "ua" (.mk (.array uTy (.fixed 2)) {} none)) false false [])
      (.mk (.pointer uTy) {} none) .rvalue default) idxV 4 false) (.mk (.pointer uTy) {} none) .rvalue default) true)
    uTy .lvalue default

theorem subscript_member_not_touch : ¬ VolTouch XU (some (mem' uaElem 0 1 intTy)) (vB 16) 0 4 (fun _ => 255) := by
  intro h
  rcases h with h | h
  · cases h.1
  · exact absurd h (VolFacts.not_range_volBits (by decide +kernel))

theorem subscript_vol_member_touch : VolTouch XU (some (mem' uaElem 0 0 intTy)) (uB 16 uaQT) 0 4 (fun _ => 255) := .inl ⟨rfl, _, 0, Nat.le_refl _, by omega, by decide⟩

/-- **`ua[1].i` is element 1's `i`**: an access at byte 4, in `ua[1]`,
through `ua[k].i` touches nothing, through `ua[k].v` it does; an access
at byte 8, past `ua`'s two elements, is judged by the block's bits (of a block of `volatile unsigned char`s here). -/
theorem subscript_later_member_not_touch : ¬ VolTouch XU (some (mem' uaElem 0 1 intTy)) (vB 16) 4 4 (fun _ => 255) := by
  intro h
  rcases h with h | h
  · cases h.1
  · exact absurd h (VolFacts.not_range_volBits (by decide +kernel))

theorem subscript_later_vol_member_touch : VolTouch XU (some (mem' uaElem 0 0 intTy)) (uB 16 uaQT) 4 4 (fun _ => 255) := .inl ⟨rfl, _, 0, Nat.le_refl _, by omega, by decide⟩

theorem subscript_past_array_bytes :
    VolTouch XU (some (mem' uaElem 0 1 intTy)) (uBT 12 (vBytes 12)) 8 4 (fun _ => 255) :=
  Block.volBits_255 _ (Nat.le_refl _) (by decide) (by decide +kernel)

/-- **`(*ua).i` and `ua->i` are `ua[0].i`** (C17 6.3.2.1p3): `*` of the
decayed array designates its first element. -/
def uaDeref : Ast.Expr :=
  .mk (.deref (.mk (.conv .arrayDecay (varU "ua" (.mk (.array uTy (.fixed 2)) {} none)) false false [])
    (.mk (.pointer uTy) {} none) .rvalue default) false) uTy .lvalue default

theorem deref_array_member_not_touch : ¬ VolTouch XU (some (mem' uaDeref 0 1 intTy)) (vB 16) 0 4 (fun _ => 255) := by
  intro h
  rcases h with h | h
  · cases h.1
  · exact absurd h (VolFacts.not_range_volBits (by decide +kernel))

/-- **An access out of the designated object's bytes is judged by the
bytes**: `(*ua).i` is `ua[0].i`, bytes 0 to 4; an access at byte 4 is
outside them, so it is decided by the block's volatile bits (`Block.VolBits`). -/
theorem deref_array_past_first_bytes :
    VolTouch XU (some (mem' uaDeref 0 1 intTy)) (uBT 8 (vBytes 8)) 4 4 (fun _ => 255) :=
  Block.volBits_255 _ (Nat.le_refl _) (by decide) (by decide +kernel)

/-- **`(&u)[0].i` is `(&u)->i`** (C17 6.5.2.1p2, 6.5.6p7): `u` as an
array of one element, so it touches nothing; `(&u)[1].i`, out of `u`, is
judged by the block's bits (of a block of `volatile unsigned char`s
here). -/
def addrSub (e : Ast.Expr) (k : Ast.Expr) : Ast.Expr :=
  .mk (.deref (.mk (.ptrAdd (.mk (.addrOf e) (.mk (.pointer uTy) {} none) .rvalue default) k 4 false)
    (.mk (.pointer uTy) {} none) .rvalue default) true) uTy .lvalue default

theorem addr_subscript_not_touch :
    ¬ VolTouch XU (some (mem' (addrSub (varU "u" uTy) (idxC 0)) 0 1 intTy)) (vB 16) 0 4 (fun _ => 255) := by
  intro h
  rcases h with h | h
  · cases h.1
  · exact absurd h (VolFacts.not_range_volBits (by decide +kernel))

theorem addr_subscript_var_not_touch :
    ¬ VolTouch XU (some (mem' (addrSub (varU "u" uTy) idxV) 0 1 intTy)) (uB 16 uTy) 0 4 (fun _ => 255) := by
  intro h
  rcases h with h | h
  · cases h.1
  · exact absurd h (VolFacts.not_range_volBits (by decide +kernel))

theorem addr_subscript_past_bytes :
    VolTouch XU (some (mem' (addrSub (varU "u" uTy) (idxC 1)) 0 1 intTy)) (uBT 8 (vBytes 8)) 4 4 (fun _ => 255) :=
  Block.volBits_255 _ (Nat.le_refl _) (by decide) (by decide +kernel)

/-- **Nested subscripts**: for `struct ss { union uv a[1]; int pad; }
ss[2]`, `ss[1].a[0].i` (constant indices) and `ss[k].a[0].i` touch
nothing at byte 8; `ss[k].a[j].i` with neither constant may be
`ss[0].a[2]`, out of `ss[0].a`, so it is judged by the block's bits (of a block of `volatile unsigned char`s here). -/
def ssA (i j : Ast.Expr) : Ast.Expr :=
  let ssTy : QualType := .mk (.composite 4) {} none
  let elem : Ast.Expr :=
    .mk (.deref (.mk (.ptrAdd (.mk (.conv .arrayDecay (varU "ss" (.mk (.array ssTy (.fixed 2)) {} none)) false false [])
      (.mk (.pointer ssTy) {} none) .rvalue default) i 8 false) (.mk (.pointer ssTy) {} none) .rvalue default) true)
      ssTy .lvalue default
  .mk (.deref (.mk (.ptrAdd (.mk (.conv .arrayDecay (mem' elem 4 0 (.mk (.array uTy (.fixed 1)) {} none)) false false [])
      (.mk (.pointer uTy) {} none) .rvalue default) j 4 false) (.mk (.pointer uTy) {} none) .rvalue default) true)
    uTy .lvalue default

theorem nested_subscript_const_not_touch :
    ¬ VolTouch XU (some (mem' (ssA (idxC 1) (idxC 0)) 0 1 intTy)) (vB 16) 8 4 (fun _ => 255) := by
  intro h
  rcases h with h | h
  · cases h.1
  · exact absurd h (VolFacts.not_range_volBits (by decide +kernel))

theorem nested_subscript_inner_const_not_touch :
    ¬ VolTouch XU (some (mem' (ssA idxV (idxC 0)) 0 1 intTy)) (uB 16 ssQT) 8 4 (fun _ => 255) := by
  intro h
  rcases h with h | h
  · cases h.1
  · exact absurd h (VolFacts.not_range_volBits (by decide +kernel))

theorem nested_subscript_bytes :
    VolTouch XU (some (mem' (ssA idxV idxV) 0 1 intTy)) (uBT 16 (vBytes 16)) 8 4 (fun _ => 255) :=
  Block.volBits_255 _ (Nat.le_refl _) (by decide) (by decide +kernel)

/-- **`ss[k].a[1 - 1].i` is `ss[k].a[0].i`**: `1 - 1` is an integer
constant expression (C17 6.6p6), the frontend's subtraction node. -/
def oneMinusOne : Ast.Expr := .mk (.arith .sub (.signed 32) (idxC 1) (idxC 1) false) intTy .rvalue default

theorem nested_subscript_const_expr_not_touch :
    ¬ VolTouch XU (some (mem' (ssA idxV oneMinusOne) 0 1 intTy)) (vB 16) 8 4 (fun _ => 255) := by
  intro h
  rcases h with h | h
  · cases h.1
  · exact absurd h (VolFacts.not_range_volBits (by decide +kernel))

/-- **`ss[k].a[1 / 2].i` too**: `/` truncates (C17 6.5.5p6), so `1 / 2`
is `0`. -/
def oneHalf : Ast.Expr := .mk (.arith .div (.signed 32) (idxC 1) (idxC 2) false) intTy .rvalue default

theorem nested_subscript_const_div_not_touch :
    ¬ VolTouch XU (some (mem' (ssA idxV oneHalf) 0 1 intTy)) (vB 16) 8 4 (fun _ => 255) := by
  intro h
  rcases h with h | h
  · cases h.1
  · exact absurd h (VolFacts.not_range_volBits (by decide +kernel))

/-- **`4294967295U + 1U` is `0`** (C17 6.2.5p9: unsigned arithmetic
wraps), as the semantics evaluates it (`intArith`), so
`ss[k].a[4294967295U + 1U].i` is `ss[k].a[0].i`. -/
def uintTy : QualType := .mk (.int .uint) {} none

def uWrap : Ast.Expr :=
  .mk (.arith .add (.unsigned 32) (.mk (.intConst 4294967295) uintTy .rvalue default)
    (.mk (.intConst 1) uintTy .rvalue default) false) uintTy .rvalue default

theorem nested_subscript_const_wrap_not_touch :
    ¬ VolTouch XU (some (mem' (ssA idxV uWrap) 0 1 intTy)) (vB 16) 8 4 (fun _ => 255) := by
  intro h
  rcases h with h | h
  · cases h.1
  · exact absurd h (VolFacts.not_range_volBits (by decide +kernel))

theorem constVal_ops :
    constVal T oneHalf = some 0 ∧
      constVal T (.mk (.arith .rem (.signed 32) (idxC 7) (idxC 3) false) intTy .rvalue default) = some 1 ∧
      constVal T (.mk (.arith .shl (.signed 32) (idxC 1) (idxC 3) false) intTy .rvalue default) = some 8 ∧
      constVal T (.mk (.arith .shl (.signed 32) (idxC 1) (idxC 32) false) intTy .rvalue default) = none ∧
      constVal T (.mk (.arith .bitAnd (.signed 32) (idxC 6) (idxC 3) false) intTy .rvalue default) = some 2 ∧
      constVal T (.mk (.arith .div (.signed 32) (idxC 1) (idxC 0) false) intTy .rvalue default) = none ∧
      constVal T uWrap = some 0 := by
  decide

/-- **Comparisons, `!`, `&&`, `||` and `?:` of constants are constants**
(C17 6.6p6; 6.5.8p6, 6.5.9p3, 6.5.3.3p5, 6.5.13p3, 6.5.14p3, 6.5.15p4),
1 or 0 for the first four; an operand that is not evaluated need have
no value, so `0 && 1 / 0`, `0 && k` and `1 ? 0 : k` are 0, `1 && k` has
none. -/
def iNot (e : Ast.Expr) : Ast.Expr := .mk (.logNot e) intTy .rvalue default

def oneEqZero : Ast.Expr := .mk (.cmp .eq (.signed 32) (idxC 1) (idxC 0) false) intTy .rvalue default

theorem constVal_logic :
    constVal T oneEqZero = some 0 ∧
      constVal T (.mk (.cmp .lt (.signed 32) (idxC 1) (idxC 2) false) intTy .rvalue default) = some 1 ∧
      constVal T (iNot (idxC 0)) = some 1 ∧ constVal T (iNot (idxC 5)) = some 0 ∧
      constVal T (.mk (.logAnd (idxC 1) (idxC 0)) intTy .rvalue default) = some 0 ∧
      constVal T (.mk (.logAnd (idxC 2) (idxC 3)) intTy .rvalue default) = some 1 ∧
      constVal T (.mk (.logOr (idxC 0) (idxC 2)) intTy .rvalue default) = some 1 ∧
      constVal T (.mk (.logOr (idxC 0) (idxC 0)) intTy .rvalue default) = some 0 ∧
      constVal T (.mk (.cond (idxC 1) (idxC 0) (idxC 3)) intTy .rvalue default) = some 0 ∧
      constVal T (.mk (.cond (idxC 0) (idxC 0) (idxC 3)) intTy .rvalue default) = some 3 ∧
      constVal T (.mk (.logAnd (idxC 0)
        (.mk (.arith .div (.signed 32) (idxC 1) (idxC 0) false) intTy .rvalue default)) intTy .rvalue default) = some 0 ∧
      constVal T (.mk (.logAnd (idxC 0) idxV) intTy .rvalue default) = some 0 ∧
      constVal T (.mk (.logAnd (idxC 1) idxV) intTy .rvalue default) = none ∧
      constVal T (.mk (.logOr (idxC 3) idxV) intTy .rvalue default) = some 1 ∧
      constVal T (.mk (.cond (idxC 1) (idxC 0) idxV) intTy .rvalue default) = some 0 := by
  decide

/-- **`ss[k].a[1 == 0].i` is `ss[k].a[0].i`**: `1 == 0` is an integer
constant expression of value 0. -/
theorem nested_subscript_const_cmp_not_touch :
    ¬ VolTouch XU (some (mem' (ssA idxV oneEqZero) 0 1 intTy)) (vB 16) 8 4 (fun _ => 255) := by
  intro h
  rcases h with h | h
  · cases h.1
  · exact absurd h (VolFacts.not_range_volBits (by decide +kernel))

/-- **`(&ua[0])[1].i` is `ua[1].i`** (C17 6.5.6p8: `&ua[0]` points into
`ua`, so `+ 1` moves within it), and so are `(&(&ua[0])[0])[1].i` and
`(&ua[1])[0].i`: none touches anything at byte 4. -/
def uaAt (k : Ast.Expr) : Ast.Expr :=
  .mk (.deref (.mk (.ptrAdd (.mk (.conv .arrayDecay (varU "ua" (.mk (.array uTy (.fixed 2)) {} none)) false false [])
      (.mk (.pointer uTy) {} none) .rvalue default) k 4 false) (.mk (.pointer uTy) {} none) .rvalue default) true)
    uTy .lvalue default

theorem elem_addr_subscript_not_touch :
    ¬ VolTouch XU (some (mem' (uaAt (idxC 1)) 0 1 intTy)) (vB 16) 4 4 (fun _ => 255) ∧
      ¬ VolTouch XU (some (mem' (addrSub (uaAt (idxC 0)) (idxC 1)) 0 1 intTy)) (vB 16) 4 4 (fun _ => 255) ∧
      ¬ VolTouch XU (some (mem' (addrSub (addrSub (uaAt (idxC 0)) (idxC 0)) (idxC 1)) 0 1 intTy)) (vB 16) 4 4 (fun _ => 255) ∧
      ¬ VolTouch XU (some (mem' (addrSub (uaAt (idxC 1)) (idxC 0)) 0 1 intTy)) (vB 16) 4 4 (fun _ => 255) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩ <;>
  · rcases h with h | h
    · cases h.1
    · exact absurd h (VolFacts.not_range_volBits (by decide +kernel))

/-- **A copy from `&u.i` copies `u.i`** (`RedUB.volCopy` by `addrObj`):
`__builtin_memcpy(d, &u.i, 4)` touches nothing in `u`'s block (bytes 0
to 4 volatile, `u.v`'s); one from `(void *)&u.v` does. -/
def addrArg (e : Ast.Expr) : Ast.Expr :=
  .mk (.conv .pointerToPointer (.mk (.addrOf e) ptrTy .rvalue default) false false []) ptrTy .rvalue default

theorem memcpy_member_designation :
    ¬ VolTouch XU ((some (addrArg (mem' (varU "u" uTy) 0 1 intTy))).bind addrObj) (uB 4 uTy) 0 4 (fun _ => 255) ∧
      VolTouch XU ((some (addrArg (mem' (varU "u" uTy) 0 0 vintTy))).bind addrObj) (uB 4 uTy) 0 4 (fun _ => 255) := by
  refine ⟨fun h => ?_, .inl ⟨rfl, _, 0, Nat.le_refl _, by omega, by decide⟩⟩
  rcases h with h | h
  · cases h.1
  · exact absurd h (VolFacts.not_range_volBits (by decide +kernel))

/-- `__builtin_memcpy(d, &u.i, 4)` with `u` at block 0 (bytes 0 to 4
volatile) and `d` pointing to block 1 (none), operands evaluated. -/
def mcUArgs : Array Ast.Expr :=
  #[.mk (.var (.local "d")) ptrTy .rvalue default, addrArg (mem' (varU "u" uTy) 0 1 intTy),
    .mk (.intConst 4) intTy .rvalue default]

def mcUR : RExpr :=
  .op (.builtin .memcpy mcUArgs "__builtin_memcpy" false) ptrTy
    [.val (.ptr (.blk 1 0 .whole)) [], .val (.ptr (.blk 0 0 .whole)) [], .val (.int 4) []]

def mcUMem : Mem :=
  { blocks := fun b => if b = 0 then some { blk 4 with ty := vBytes 4 }
      else if b = 1 then some { blk 4 with ty := SemTests.fxBytes 4 } else none,
    next := 2, clock := 1, retMasks := [], handoffViews := [], vaSlots := fun _ _ => none, ambRep := id, vaLive := fun _ _ => false }

/-- **The copy from `&u.i` is not `RedUB.volCopy`**, though the bytes it
reads are `u.v`'s too. -/
theorem memcpy_member_not_volCopy (h : RedUB XU mcUR mcUMem) :
    ∃ m₁, Mem.RevealMore mcUMem m₁ ∧ ¬ ∃ r' m', Red XU mcUR m₁ r' m' := by
  cases h with
  | placed hm _ hn => exact ⟨_, hm, hn⟩
  | picked _ hc => obtain ⟨_, _, _, _, ht, ha, -⟩ := hc; cases ht
  | bitField hm _ hn => exact ⟨_, hm, hn⟩
  | volBitField ha => cases ha
  | volVa ha => cases ha
  | volAgg ha _ _ hc => cases ha <;> cases hc
  | nullptrAccess _ hm hn => exact ⟨_, hm, hn⟩
  | volObj ha => simp [accessed, mcUR] at ha
  | volCopy _ hq hr hb hv =>
    rcases hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · cases hr; simp [mcUMem] at hb; subst hb
      exact absurd hv (Block.not_volBits_of_volFree (by decide) _ _ _)
    · cases hr; simp [mcUMem] at hb; subst hb
      rcases hv with h | h
      · cases h.1
      · exact absurd h (VolFacts.not_range_volBits (by decide +kernel))

/-- **A subscript out of its array is judged by the bytes**: `sa.a[1]`
reaches `sa.v` (bytes 4 to 8), outside `sa.a`'s bytes, so it touches
the volatile `v`; `sa.a[0]` (bytes 0 to 4) does not. -/
def saA : Ast.Expr :=
  .mk (.deref (.mk (.ptrAdd (.mk (.conv .arrayDecay (mem' (varU "sa" (.mk (.composite 3) {} none)) 3 0
      (.mk (.array intTy (.fixed 1)) {} none)) false false []) ptrTy .rvalue default) idxV 4 false) ptrTy .rvalue default) true)
    intTy .lvalue default

theorem subscript_out_of_array_touch :
    VolTouch XU (some saA) (uB 8 saQT) 4 4 (fun _ => 255) ∧
      ¬ VolTouch XU (some saA) (uB 8 saQT) 0 4 (fun _ => 255) := by
  refine ⟨Block.volBits_255 _ (Nat.le_refl _) (by decide) (by decide +kernel), fun h => ?_⟩
  rcases h with h | h
  · cases h.1
  · exact absurd h (VolFacts.not_range_volBits (by decide +kernel))

/-- **A global's member, by its declaration**: `g.i` for a global
`union uv g` touches nothing, `g.v` through `int` does. -/
def varG (x : String) (t : QualType) : Ast.Expr := .mk (.var (.global x)) t .lvalue default

theorem global_member_designation :
    ¬ VolTouch XU (some (mem' (varG "g" uTy) 0 1 intTy)) (uB 16 uTy) 0 4 (fun _ => 255) ∧
      VolTouch XU (some (mem' (varG "g" uTy) 0 0 intTy)) (uB 16 uTy) 0 4 (fun _ => 255) := by
  refine ⟨fun h => ?_, .inl ⟨rfl, _, 0, Nat.le_refl _, by omega, by decide⟩⟩
  rcases h with h | h
  · cases h.1
  · exact absurd h (VolFacts.not_range_volBits (by decide +kernel))

/-- **A global of a type incomplete in this unit is judged by the
bytes**: for `struct S s;`, declared here, with `S` incomplete here (another unit
defines `s` with a volatile member, so its block's mask has the member's
bytes, here 4 to 8), a copy of `s`'s first 8 bytes from `&s` touches
them (`hasLayout`); one of the first 4 does not. -/
theorem memcpy_incomplete_global :
    VolTouch XU ((some (addrArg (varG "s" sIncTy))).bind addrObj) (uBT 8 sDefTy) 0 8 (fun _ => 255) ∧
      ¬ VolTouch XU ((some (addrArg (varG "s" sIncTy))).bind addrObj) (uBT 8 sDefTy) 0 4 (fun _ => 255) := by
  refine ⟨Block.volBits_255 4 (by decide) (by decide) (by decide +kernel), fun h => ?_⟩
  exact absurd h (Block.not_volBits_of_noVolBitsB (by decide +kernel))

/-- **A conversion between pointers to the same type keeps the
designation** (C17 6.5.4, 6.3.2.3p2): `*(int *)&u.i` and
`*(const int *)&u.i` are `u.i`, so they touch nothing beside the
volatile `u.v`; `*(int *)&u.v` is `u.v`, and touches it. -/
def vptrIntTy : QualType := .mk (.pointer vintTy) {} none
def cptrIntTy : QualType := .mk (.pointer (.mk (.int .int) { const := true } none)) {} none
def uPtrTy : QualType := .mk (.pointer uTy) {} none

def castStar (k : ConvKind) (e : Ast.Expr) (from_ to_ : QualType) : Ast.Expr :=
  .mk (.deref (.mk (.conv k (.mk (.addrOf e) from_ .rvalue default) true false []) to_ .rvalue default) true)
    intTy .lvalue default

def viaUnion : Ast.Expr :=
  .mk (.conv .pointerToPointer (.mk (.conv .pointerToPointer (.mk (.addrOf ui) ptrTy .rvalue default) true false [])
    uPtrTy .rvalue default) true false []) ptrTy .rvalue default

theorem identity_cast_designation :
    ¬ VolTouch XU (some (castStar .cast ui ptrTy ptrTy)) (uB 16 uTy) 0 4 (fun _ => 255) ∧
      ¬ VolTouch XU (some (castStar .pointerToPointer ui ptrTy cptrIntTy)) (uB 16 uTy) 0 4 (fun _ => 255) ∧
      VolTouch XU (some (castStar .pointerToPointer (mem' (varU "u" uTy) 0 0 vintTy) vptrIntTy ptrTy)) (uB 16 uTy) 0 4 (fun _ => 255) := by
  refine ⟨fun h => ?_, fun h => ?_, .inl ⟨rfl, _, 0, Nat.le_refl _, by omega, by decide⟩⟩ <;>
  · rcases h with h | h
    · cases h.1
    · exact absurd h (VolFacts.not_range_volBits (by decide +kernel))

/-- **Through a pointer to the union, by the block's bits**:
`*(int *)(union uv *)&u.i`, which may point to any member (6.7.2.1p16),
keeps no designation, and is judged by the block's volatile bits
(`Block.VolBits`); `u.i` covers each bit of `u.v` too, so none is
volatile (`Block.VolatileAt`), and the read is defined, more defined
than C17 (docs/C-SEMANTICS.md, *Volatile accesses*). Before volatility
per bit, `u.v`'s bytes made it undefined. A block of `volatile unsigned
char`s is touched by the same access. -/
theorem union_ptr_cast_bits :
    ¬ VolTouch XU (some (.mk (.deref viaUnion true) intTy .lvalue default)) (uB 16 uTy) 0 4 (fun _ => 255) ∧
      VolTouch XU (some (.mk (.deref viaUnion true) intTy .lvalue default)) (uBT 16 (vBytes 16)) 0 4 (fun _ => 255) :=
  ⟨Block.not_volBits_of_noVolBitsB (by decide +kernel), Block.volBits_255 0 (by decide) (by decide) (by decide +kernel)⟩

/-- **Through a character pointer and a `void *` round trip**:
`*(unsigned char *)&u.i` and `((unsigned char *)&u.i)[1]` are bytes of
`u.i` (C17 6.3.2.3p7), and `*(int *)(void *)&u.i` and
`*(unsigned char *)(void *)(unsigned char *)&u.i` are `u.i` and its
first byte (6.3.2.3p1): none touches `u.v`. -/
def ucharTy : QualType := .mk (.int .uchar) {} none
def ucPtrTy : QualType := .mk (.pointer ucharTy) {} none
def vdPtrTy : QualType := .mk (.pointer (.mk .void {} none)) {} none

def ucOfUi : Ast.Expr :=
  .mk (.conv .pointerToPointer (.mk (.addrOf ui) ptrTy .rvalue default) true false []) ucPtrTy .rvalue default

def tripUi : Ast.Expr :=
  .mk (.conv .pointerToPointer (.mk (.conv .pointerToPointer (.mk (.addrOf ui) ptrTy .rvalue default) true false [])
    vdPtrTy .rvalue default) true false []) ptrTy .rvalue default

def ucTripUi : Ast.Expr :=
  .mk (.conv .pointerToPointer (.mk (.conv .pointerToPointer ucOfUi true false []) vdPtrTy .rvalue default) true false [])
    ucPtrTy .rvalue default

theorem char_and_void_trip_designation :
    ¬ VolTouch XU (some (.mk (.deref ucOfUi true) ucharTy .lvalue default)) (vB 16) 0 1 (fun _ => 255) ∧
      ¬ VolTouch XU (some (.mk (.deref tripUi true) intTy .lvalue default)) (vB 16) 0 4 (fun _ => 255) ∧
      ¬ VolTouch XU (some (.mk (.deref (.mk (.ptrAdd ucOfUi (idxC 1) 1 false) ucPtrTy .rvalue default) true) ucharTy
        .lvalue default)) (vB 16) 1 1 (fun _ => 255) ∧
      ¬ VolTouch XU (some (.mk (.deref ucTripUi true) ucharTy .lvalue default)) (vB 16) 0 1 (fun _ => 255) ∧
      addrObj ucOfUi = some ui ∧ addrObj tripUi = some ui ∧ addrObj ucTripUi = some ui := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, rfl, rfl, rfl⟩ <;>
  · rcases h with h | h
    · cases h.1
    · exact absurd h (VolFacts.not_range_volBits (by decide +kernel))

/-- **`addrObj` likewise**: a copy from `(void *)&u.i` or `(const int *)&u.i`
copies `u.i`; one from `(int *)(union uv *)&u.i` names no object. -/
theorem addrObj_conversions :
    addrObj (.mk (.conv .pointerToPointer (.mk (.addrOf ui) ptrTy .rvalue default) false false [])
        (.mk (.pointer (.mk .void {} none)) {} none) .rvalue default) = some ui ∧
      addrObj (.mk (.conv .pointerToPointer (.mk (.addrOf ui) ptrTy .rvalue default) true false []) cptrIntTy .rvalue default)
        = some ui ∧
      addrObj viaUnion = none := ⟨rfl, rfl, rfl⟩

/-- **`typeSize` sizes what `objSize` does not**: `long double` (16
bytes on x86-64), `double _Complex` (16) and arrays of arrays of them
(`long double [2][3]`, 96), whose values are not modelled. -/
theorem typeSize_storage :
    typeSize T #[] #[] (.mk (.float .longDouble) {} none) = some 16 ∧
      typeSize T #[] #[] (.mk (.complex .double) {} none) = some 16 ∧
      typeSize T #[] #[] (.mk (.array (.mk (.array (.mk (.float .longDouble) {} none) (.fixed 3)) {} none) (.fixed 2)) {} none)
        = some 96 := by
  decide

/-- **A member whose values are not modelled is still sized**: a
`volatile long double` member (16 bytes on x86-64, `typeSize`). -/
def ldComp : Composite :=
  { tag := some "ld", isUnion := false, size := 16, align := 16, complete := true, hasFlexibleArray := false, packed := false,
    members := #[{ name := some "v", type := .mk (.float .longDouble) { volatile := true } none, offset := 0, align := 16 }] }

theorem volRanges_long_double : volRanges T #[ldComp] #[] 16 (.mk (.composite 0) {} none) = [(0, 16)] := by decide

/-- **Complex and enumerated members are sized**: `struct { volatile
double _Complex z; }` is volatile throughout; for `struct { int a;
volatile enum e x; int b; }`, `x`'s bytes (up to `b`) are. -/
def cxComp : Composite :=
  { tag := none, isUnion := false, size := 16, align := 8, complete := true, hasFlexibleArray := false, packed := false,
    members := #[{ name := some "z", type := .mk (.complex .double) { volatile := true } none, offset := 0, align := 8 }] }

def enComp : Composite :=
  { tag := none, isUnion := false, size := 12, align := 4, complete := true, hasFlexibleArray := false, packed := false,
    members := #[{ name := some "a", type := intTy, offset := 0, align := 4 },
      { name := some "x", type := .mk (.enum 0) { volatile := true } none, offset := 4, align := 4 },
      { name := some "b", type := intTy, offset := 8, align := 4 }] }

theorem volRanges_complex_enum : volRanges T #[cxComp] #[] 16 (.mk (.composite 0) {} none) = [(0, 16)] ∧
    volRanges T #[enComp] #[] 12 (.mk (.composite 0) {} none) = [(4, 8)] := by decide

/-- **Adjacent volatile members make one range**, so an array of such
structures is one range too. -/
def vvComp : Composite :=
  { tag := none, isUnion := false, size := 8, align := 4, complete := true, hasFlexibleArray := false, packed := false,
    members := #[{ name := some "x", type := vintTy, offset := 0, align := 4 }, { name := some "y", type := vintTy, offset := 4, align := 4 }] }

theorem volRanges_adjacent : volRanges T #[vvComp] #[] 8 (.mk (.composite 0) {} none) = [(0, 8)] ∧
    volRanges T #[vvComp] #[] 24 (.mk (.array (.mk (.composite 0) {} none) (.fixed 3)) {} none) = [(0, 24)] := by decide

/-- **Arrays of such elements, as objects**: `volatile long double
a[2]`, `volatile double _Complex z[2]` and `volatile int m[2][3]` are
volatile throughout (`typeSize` sizes their elements). -/
theorem volRanges_unmodelled_arrays :
    volRanges T #[] #[] 32 (.mk (.array (.mk (.float .longDouble) { volatile := true } none) (.fixed 2)) {} none) = [(0, 32)] ∧
    volRanges T #[] #[] 32 (.mk (.array (.mk (.complex .double) { volatile := true } none) (.fixed 2)) {} none) = [(0, 32)] ∧
    volRanges T #[] #[] 24 (.mk (.array (.mk (.array vintTy (.fixed 3)) {} none) (.fixed 2)) {} none) = [(0, 24)] := by
  decide

/-- **A union's members' ranges are merged in order**: `union { struct sv
s; volatile char c; }` has `c`'s byte 0 and `s.v`'s bytes 4 to 8. -/
def ordComp : Composite :=
  { tag := none, isUnion := true, size := 8, align := 4, complete := true, hasFlexibleArray := false, packed := false,
    members := #[{ name := some "s", type := svTy, offset := 0, align := 4 },
      { name := some "c", type := .mk (.int .char) { volatile := true } none, offset := 0, align := 1 }] }

theorem volRanges_union_order : volRanges T #[svComp, ordComp] #[] 8 (.mk (.composite 1) {} none) = [(0, 1), (4, 8)] := by decide

/-- **A flexible array member has the whole elements that fit**:
`struct { double d; char c; volatile struct big { char b[8]; } a[]; }`
is 16 bytes, `a` at byte 9, so no element fits and no byte is volatile
(C17 6.7.2.1p18). -/
def bigComp : Composite :=
  { tag := some "big", isUnion := false, size := 8, align := 1, complete := true, hasFlexibleArray := false, packed := false,
    members := #[{ name := some "b", type := .mk (.array (.mk (.int .char) {} none) (.fixed 8)) {} none, offset := 0, align := 1 }] }

def flexComp : Composite :=
  { tag := none, isUnion := false, size := 16, align := 8, complete := true, hasFlexibleArray := true, packed := false,
    members := #[{ name := some "d", type := .mk (.float .double) {} none, offset := 0, align := 8 },
      { name := some "c", type := .mk (.int .char) {} none, offset := 8, align := 1 },
      { name := some "a", type := .mk (.array (.mk (.composite 0) { volatile := true } none) .incomplete) {} none,
        offset := 9, align := 1 }] }

theorem volRanges_flexible : volRanges T #[bigComp, flexComp] #[] 16 (.mk (.composite 1) {} none) = [] := by decide

/-- **A flexible array of volatile enumerated elements**:
`struct { double d; char c; volatile enum e a[]; }` is 16 bytes, `a` at
byte 12, which one four-byte element fills; the table at hand gives no
enumerated type a size, so the bytes from `a` to the end are volatile. -/
def flexEnComp : Composite :=
  { tag := none, isUnion := false, size := 16, align := 8, complete := true, hasFlexibleArray := true, packed := false,
    members := #[{ name := some "d", type := .mk (.float .double) {} none, offset := 0, align := 8 },
      { name := some "c", type := .mk (.int .char) {} none, offset := 8, align := 1 },
      { name := some "a", type := .mk (.array (.mk (.enum 0) { volatile := true } none) .incomplete) {} none,
        offset := 12, align := 4 }] }

theorem volRanges_flexible_enum : volRanges T #[flexEnComp] #[] 16 (.mk (.composite 0) {} none) = [(12, 16)] := by decide

/-- **A volatile bit-field has the bytes its bits are in**:
`struct { volatile unsigned v : 8; unsigned w : 8; unsigned x : 4; volatile unsigned y : 8; }`
in one four-byte unit: `v` byte 0, `y` (bits 20 to 28) bytes 2 and 3. -/
def bfComp : Composite :=
  let uq : QualType := .mk (.int .uint) {} none
  let vuq : QualType := .mk (.int .uint) { volatile := true } none
  { tag := none, isUnion := false, size := 4, align := 4, complete := true, hasFlexibleArray := false, packed := false,
    members := #[
      { name := some "v", type := vuq, offset := 0, align := 4,
        bitField := some { unitOffset := 0, unitSize := 4, bitPos := 0, width := 8, signed := false } },
      { name := some "w", type := uq, offset := 0, align := 4,
        bitField := some { unitOffset := 0, unitSize := 4, bitPos := 8, width := 8, signed := false } },
      { name := some "x", type := uq, offset := 0, align := 4,
        bitField := some { unitOffset := 0, unitSize := 4, bitPos := 16, width := 4, signed := false } },
      { name := some "y", type := vuq, offset := 0, align := 4,
        bitField := some { unitOffset := 0, unitSize := 4, bitPos := 20, width := 8, signed := false } }] }

theorem volRanges_bitfield : volRanges T #[bfComp] #[] 4 (.mk (.composite 0) {} none) = [(0, 1), (2, 4)] := by decide

/-- **Ranges that meet across elements are joined**: two `struct { volatile
char a; char b; volatile char c; }` give `[0, 1)`, `[2, 4)`, `[5, 6)`. -/
def acComp : Composite :=
  { tag := none, isUnion := false, size := 3, align := 1, complete := true, hasFlexibleArray := false, packed := false,
    members := #[{ name := some "a", type := .mk (.int .char) { volatile := true } none, offset := 0, align := 1 },
      { name := some "b", type := .mk (.int .char) {} none, offset := 1, align := 1 },
      { name := some "c", type := .mk (.int .char) { volatile := true } none, offset := 2, align := 1 }] }

theorem volRanges_elements_join :
    volRanges T #[acComp] #[] 6 (.mk (.array (.mk (.composite 0) {} none) (.fixed 2)) {} none) = [(0, 1), (2, 4), (5, 6)] := by
  decide

/-- **A wide range swallows every narrow one it covers** (`pushRange`). -/
theorem merge_wide : mergeRanges 4 [(0, 16)] [(0, 4), (8, 12)] = [(0, 16)] := by decide

/-- **Through a pointer, by the bits**: `*(int *)&u.v = 1` (an `int *`
that keeps no designation) is judged by the block's volatile bits
(`Block.VolBits`), and `u.i` covers each bit of `u.v`, so none is
volatile (`Block.VolatileAt`): the store touches no volatile object. So
does `*(int *)&n.s.v = 1`, whose bits `n.w[1]` covers too. Both are more
defined than C17 (docs/C-SEMANTICS.md, *Volatile accesses*); before
volatility per bit, `u.v`'s and `n.s.v`'s bytes made them undefined. -/
def derefLv (t : QualType) : Ast.Expr := .mk (.deref (rv ptrTy) false) t .lvalue default

def memU : Mem :=
  { blocks := fun b =>
      if b = 0 then some { blk 4 with ty := LU.declTy 0 uTy }
      else if b = 1 then some { blk 8 with addr := some 32, ty := LU.declTy 0 nTy } else none,
    next := 2, clock := 1, retMasks := [], handoffViews := [], vaSlots := fun _ _ => none, ambRep := id, vaLive := fun _ _ => false }

def pStore (p : Ptr) : RExpr := .op (.assign (derefLv intTy) (rv intTy)) intTy [.loc p [], .val (.int 1) []]

theorem union_vol_ptr_not_touch :
    ¬ VolTouch XU (some (derefLv intTy)) { blk 4 with ty := LU.declTy 0 uTy } 0 4 (fun _ => 255) ∧
      ¬ VolTouch XU (some (derefLv intTy)) { blk 8 with addr := some 32, ty := LU.declTy 0 nTy } 4 4 (fun _ => 255) :=
  ⟨Block.not_volBits_of_noVolBitsB (by decide +kernel), Block.not_volBits_of_noVolBitsB (by decide +kernel)⟩

/-- So the store at `u` is not `RedUB.volObj`: undefined only if it has
no step. -/
theorem union_vol_ptr_defined (h : RedUB XU (pStore (.blk 0 0 .whole)) memU) :
    ∃ m₁, Mem.RevealMore memU m₁ ∧ ¬ ∃ r' m', Red XU (pStore (.blk 0 0 .whole)) m₁ r' m' := by
  cases h with
  | placed hm _ hn => exact ⟨_, hm, hn⟩
  | picked _ hc => obtain ⟨_, _, _, _, ht, ha, -⟩ := hc; cases ht
  | bitField hm _ hn => exact ⟨_, hm, hn⟩
  | volBitField ha => cases ha
  | volCplxStore _ hc => exact hc.elim
  | volVa ha => cases ha
  | volAgg ha _ _ hc => cases ha <;> cases hc
  | nullptrAccess _ hm hn => exact ⟨_, hm, hn⟩
  | earlyRead _ _ _ _ hd => simp [RExpr.done] at hd
  | earlyVolObj _ _ _ _ hd => simp [RExpr.done] at hd
  | volObj ha _ _ hc hr hb hv =>
    simp only [accessed, pStore, Option.some.injEq, Prod.mk.injEq] at ha
    obtain ⟨rfl, rfl, rfl⟩ := ha
    change accessOf T #[] intTy = _ at hc
    rw [show accessOf T #[] intTy = some (.int 4 true, 4) from rfl] at hc
    cases hc
    cases hr
    simp only [memU, ↓reduceIte, Option.some.injEq] at hb
    subst hb
    exact absurd hv union_vol_ptr_not_touch.1

/-- ... nor the store at `n.s.v`. -/
theorem nested_vol_ptr_defined (h : RedUB XU (pStore (.blk 1 4 .whole)) memU) :
    ∃ m₁, Mem.RevealMore memU m₁ ∧ ¬ ∃ r' m', Red XU (pStore (.blk 1 4 .whole)) m₁ r' m' := by
  cases h with
  | placed hm _ hn => exact ⟨_, hm, hn⟩
  | picked _ hc => obtain ⟨_, _, _, _, ht, ha, -⟩ := hc; cases ht
  | bitField hm _ hn => exact ⟨_, hm, hn⟩
  | volBitField ha => cases ha
  | volCplxStore _ hc => exact hc.elim
  | volVa ha => cases ha
  | volAgg ha _ _ hc => cases ha <;> cases hc
  | nullptrAccess _ hm hn => exact ⟨_, hm, hn⟩
  | earlyRead _ _ _ _ hd => simp [RExpr.done] at hd
  | earlyVolObj _ _ _ _ hd => simp [RExpr.done] at hd
  | volObj ha _ _ hc hr hb hv =>
    simp only [accessed, pStore, Option.some.injEq, Prod.mk.injEq] at ha
    obtain ⟨rfl, rfl, rfl⟩ := ha
    change accessOf T #[] intTy = _ at hc
    rw [show accessOf T #[] intTy = some (.int 4 true, 4) from rfl] at hc
    cases hc
    cases hr
    simp only [memU, Option.some.injEq, show (1 : Nat) ≠ 0 from by decide, ↓reduceIte] at hb
    subst hb
    exact absurd hv union_vol_ptr_not_touch.2

/-- **No longer stricter than C17**: `int *p = &u.i; *p = 1;` was
undefined, a store through a pointer to bytes that `u.i` shares with
the volatile `u.v`, since the memory keeps no more of the designation
than the block and offset; with volatility per bit it touches no
volatile bit, as C17 has it. -/
theorem union_ptr_residual_defined (h : RedUB XU (pStore (.blk 0 0 .whole)) memU) :
    ∃ m₁, Mem.RevealMore memU m₁ ∧ ¬ ∃ r' m', Red XU (pStore (.blk 0 0 .whole)) m₁ r' m' :=
  union_vol_ptr_defined h

/-- **A volatile access to an ordinary object is defined**, and is a
volatile access with its event (6.3.2.3p2): `*(volatile int *)&x` for a
plain `int x` (`memN`, no volatile byte). -/
theorem vol_read_plain_object {a : Act} :
    VolStep L a vload memN (.vol false 20 (.mk 32 7)) (.val (.int 7) [⟨false, 0, 4, 4, false, false, false, .plain⟩]) memN :=
  .load (c := .int 4 true) (al := 4) (b := 0) (off := 4) (base := 16) rfl rfl
    (.ofLoad (.mk (.blk rfl rfl rfl (by decide) (aligned0 rfl rfl (by decide))) rfl
      (show Mem.Decode _ _ (([7, 0, 0, 0] : List (BitVec 8)).map .int) _ _ from .int (exposeInts _ [7, 0, 0, 0]) rfl)) (by simp))
    (by simp [WriteClash]) (.known rfl rfl rfl) (.int rfl)

/-! ### Each access `accessed` names -/

/-- `*(int *)&v += 1`. -/
def compR : RExpr :=
  .op (.compoundAssign .add (.signed 32) (lv intTy) (rv intTy) intTy .usualArith .assign false) intTy
    [.loc (.blk 0 4 .whole) [], .val (.int 1) []]

theorem vol_obj_compound_ub (a : Act) : RedUB ⟨L, a⟩ compR (mem 8 seven vI2) :=
  .volObj rfl rfl (fun h => h) rfl (resolve4 (Nat.le_refl _)) rfl
    (Block.volBits_255 _ (Nat.le_refl _) (by vdecide) (by decide +kernel))
    (by vslice)

/-- `++*(int *)&v`. -/
def incR : RExpr := .op (.incDec true true (lv intTy) (.signed 32) intTy false) intTy [.loc (.blk 0 4 .whole) []]

theorem vol_obj_inc_ub (a : Act) : RedUB ⟨L, a⟩ incR (mem 8 seven vI2) :=
  .volObj rfl rfl (fun h => h) rfl (resolve4 (Nat.le_refl _)) rfl
    (Block.volBits_255 _ (Nat.le_refl _) (by vdecide) (by decide +kernel))
    (by vslice)

/-- `int *volatile vp`, 8 bytes, at block 0. -/
def vP : DeclTy := SemTests.fixTy vptrTy

/-- A pointer at block 0, offset 0: 8 bytes, aligned to 8. -/
theorem resolve0 : (mem 8 seven vP).Resolve (.blk 0 0 .whole) 8 8 0 0 :=
  .blk rfl rfl rfl (by decide) (aligned0 rfl rfl (by decide))

/-- `*(int **)&vp += 1` for `int *volatile vp`. -/
def ptrCompR : RExpr := .op (.ptrCompoundAssign (lv ptrTy) (rv intTy) 4 false) ptrTy [.loc (.blk 0 0 .whole) [], .val (.int 1) []]

theorem vol_obj_ptr_compound_ub (a : Act) : RedUB ⟨L, a⟩ ptrCompR (mem 8 seven vP) :=
  .volObj rfl rfl (fun h => h) rfl resolve0 rfl (Block.volBits_255 _ (Nat.le_refl _) (by vdecide) (by decide +kernel))
    (by vslice)

/-- `(*(int **)&vp)++`. -/
def ptrIncR : RExpr := .op (.ptrIncDec false true (lv ptrTy) 4) ptrTy [.loc (.blk 0 0 .whole) []]

theorem vol_obj_ptr_inc_ub (a : Act) : RedUB ⟨L, a⟩ ptrIncR (mem 8 seven vP) :=
  .volObj rfl rfl (fun h => h) rfl resolve0 rfl (Block.volBits_255 _ (Nat.le_refl _) (by vdecide) (by decide +kernel))
    (by vslice)

/-- `__builtin_add_overflow(1, 2, (int *)&v)`: the store to the result's
object. -/
def ovfR : RExpr :=
  .op (.builtin (.overflow .add) ⟨[rv intTy, rv intTy, .mk (.var (.local "p")) ptrTy .rvalue default]⟩ "" false) boolTy
    [.val (.int 1) [], .val (.int 2) [], .val (.ptr (.blk 0 4 .whole)) []]

theorem vol_obj_overflow_ub (a : Act) : RedUB ⟨L, a⟩ ovfR (mem 8 seven vI2) :=
  .volObj rfl rfl (fun h => h) rfl (resolve4 (Nat.le_refl _)) rfl
    (Block.volBits_255 _ (Nat.le_refl _) (by vdecide) (by decide +kernel))
    (by vslice)

/-- **A volatile local's block is volatile by its declared type**
(`AllocLocals`, `Block.VolatileAt`), and a plain local's has no
volatile bit. -/
theorem alloc_vol_local (m : Mem) :
    (∀ blk, (m.alloc 4 4 (SemTests.fixTy vintTy) (.object true) .unit false).1.blocks m.next = some blk →
      blk.VolatileAt 0 0 ∧ blk.VolatileAt 3 7) ∧
      ∀ blk, (m.alloc 4 4 (SemTests.fixTy intTy) (.object true) .unit false).1.blocks m.next = some blk →
        blk.volFree = true := by
  refine ⟨fun blk h => ?_, fun blk h => ?_⟩ <;> simp only [Mem.alloc, Mem.update, ↓reduceIte, Option.some.injEq] at h <;>
    subst h
  · exact ⟨Block.volatileAt_of_ty (blk' := { blk 4 with ty := SemTests.fixTy vintTy }) rfl rfl
      (Block.volatileAt_of_volAtB (by decide +kernel)),
      Block.volatileAt_of_ty (blk' := { blk 4 with ty := SemTests.fixTy vintTy }) rfl rfl
      (Block.volatileAt_of_volAtB (by decide +kernel))⟩
  · rfl

/-- **A startup block's volatile bits are its type's** (`InitBlock`): a
unit's object has the declared type of its definition. -/
theorem initBlock_volatile {L' : Linked} {s : Sym} {b : Block} {u : Nat} {g : GlobalVar} (hd : L'.objDefs s = [(u, g)])
    (h : InitBlock L' s b) (hf : L'.funDefs s = []) (hfd : L'.funDecls s = []) :
    b.ty = L'.declTy u g.type := by
  cases h with
  | fnUnit h' => rw [hf] at h'; cases h'
  | fnEnv h' => exact absurd hfd h'
  | objUnit h' _ _ _ _ _ _ _ hty => rw [hd] at h'; cases h'; exact hty
  | objEnv _ h' => rw [hd] at h'; cases h'

/-- **Allocating a local gives it its declared type** (`AllocLocals`),
and with it its volatile bits. -/
theorem allocLocals_volatile {L' : Linked} {a a' : Act} {m m' : Mem} {x : String} {lv : LocalVar} {bs : List BlockId}
    (hx : a.localVar x = some lv) (h : AllocLocals L' a m [x] a' m' bs) :
    ∃ blk, m'.blocks m.next = some blk ∧ blk.ty = L'.declTy a.unit lv.type := by
  cases h with
  | cons hlv _ _ h =>
    rw [hx] at hlv; cases hlv
    cases h with
    | nil => simp only [Mem.alloc, Mem.update, ↓reduceIte]; exact ⟨_, rfl, rfl⟩

/-- **So does binding a parameter** (`BindParams`). -/
theorem bindParams_volatile {L' : Linked} {a a' : Act} {m m' : Mem} {p : Param} {v : Val} {bs : List BlockId}
    (h : BindParams L' a m [p] [v] a' m' bs) :
    ∃ blk, m'.blocks m.next = some blk ∧ blk.ty = L'.declTy a.unit p.var.type := by
  cases h with
  | cons _ _ _ hi h =>
    cases h with
    | nil =>
      cases hi with
      | mk _ hb _ =>
        simp only [Mem.alloc, Mem.update, ↓reduceIte, Option.some.injEq] at hb
        subst hb
        simp only [Mem.update, Mem.alloc, ↓reduceIte]; exact ⟨_, rfl, rfl⟩
  | consFlt _ _ _ _ _ _ _ _ _ hi h =>
    cases h with
    | nil =>
      cases hi with
      | mk _ hb _ =>
        simp only [Mem.alloc, Mem.update, ↓reduceIte, Option.some.injEq] at hb
        subst hb
        simp only [Mem.update, Mem.alloc, ↓reduceIte]; exact ⟨_, rfl, rfl⟩
  | consAgg _ _ _ _ _ _ hi h =>
    cases h with
    | nil =>
      cases hi with
      | mk _ hb _ =>
        simp only [Mem.alloc, Mem.update, ↓reduceIte, Option.some.injEq] at hb
        subst hb
        simp only [Mem.update, Mem.commit, Mem.alloc, ↓reduceIte]; exact ⟨_, rfl, rfl⟩

/-- **An object no unit defines has the declared type of a declaration
of it** (`InitBlock.objEnv`), and with it that declaration's volatile
bits. -/
theorem initBlock_env_volatile {L' : Linked} {s : Sym} {b : Block} (hd : L'.objDefs s = [])
    (hf : L'.funDefs s = []) (hfd : L'.funDecls s = []) (h : InitBlock L' s b) :
    ∃ d ∈ L'.objDecls s, b.ty = L'.declTy d.1 d.2.type := by
  cases h with
  | fnUnit h' => rw [hf] at h'; cases h'
  | fnEnv h' => exact absurd hfd h'
  | objUnit h' => rw [hd] at h'; cases h'
  | objEnv _ _ _ _ _ _ _ _ hv => obtain ⟨d, hd, hty, -⟩ := hv; exact ⟨d, hd, hty⟩

/-- **The environment's own static storage is not volatile**
(`EnvStatic`: no declared type is known, `DeclTy.unknown`). -/
theorem envStatic_not_volatile {blk : Block} (h : EnvStatic blk) (j k : Nat) : ¬ blk.VolatileAt j k :=
  Block.not_volatileAt_of_volFree (by unfold Block.volFree; rw [h.2.2.2.2.2.2]) j k

/-- **Nor is an object the environment allocates** (`EnvOp.alloc`). -/
theorem envOps_alloc_not_volatile {A : Nat → Prop} {m m' : Mem} {a n : Nat} (h : Mem.EnvOps A m [.alloc a n] m') :
    ∃ blk, m'.blocks m.next = some blk ∧ blk.volFree = true := by
  cases h with
  | alloc _ _ hb _ _ h =>
    cases h with
    | nil =>
      simp only [Mem.alloc, Mem.update, ↓reduceIte, Option.some.injEq] at hb
      subst hb
      simp only [Mem.update, ↓reduceIte]; exact ⟨_, rfl, rfl⟩

/-! ### Designated operands of the builtins, by their bytes -/

/-- **A copy meets the volatile bytes it copies, not the object's**:
`__builtin_memcpy(d, &sa, 4)` for `struct sa { int a[1]; volatile int v; }
sa` copies `sa.a` only, so it touches nothing; one of 8 bytes does. -/
theorem memcpy_named_partial :
    ¬ VolTouch XU ((some (addrArg (varU "sa" (.mk (.composite 3) {} none)))).bind addrObj) (uB 16 saQT) 0 4 (fun _ => 255) ∧
      VolTouch XU ((some (addrArg (varU "sa" (.mk (.composite 3) {} none)))).bind addrObj) (uB 16 saQT) 0 8 (fun _ => 255) := by
  refine ⟨fun h => ?_, .inr ⟨(4, 8), by decide, Block.volBits_255 4 (by decide) (by decide) (by decide +kernel)⟩⟩
  rcases h with h | h
  · cases h.1
  · exact absurd h (VolFacts.not_range_volBits (by decide +kernel))

/-- **One byte of `volatile int va[1]`** (the array passed, decayed)
touches it, though it holds no whole element. -/
def decayArg (e : Ast.Expr) : Ast.Expr := .mk (.conv .arrayDecay e false false []) ptrTy .rvalue default

theorem memcpy_named_one_byte :
    VolTouch XU ((some (decayArg (varU "va" (.mk (.array vintTy (.fixed 1)) {} none)))).bind addrObj) (uB 16 vaQT) 0 1 (fun _ => 255) :=
  .inr ⟨(0, 4), by decide, Block.volBits_255 0 (by decide) (by decide) (by decide +kernel)⟩

/-- **No designation through an integer**: `(void *)(unsigned long)&u.i`
is not `&u.i` to `addrObj` (the conversion back may give another
object's address), so a copy through it is judged by the block's bits (of a block of `volatile unsigned char`s here). -/
def intCastArg : Ast.Expr :=
  .mk (.conv .intToPointer (.mk (.conv .pointerToInt (.mk (.addrOf (mem' (varU "u" uTy) 0 1 intTy)) ptrTy .rvalue default)
    true false []) (.mk (.int .ulong) {} none) .rvalue default) true false []) ptrTy .rvalue default

theorem addrObj_int_cast : (some intCastArg).bind addrObj = none := rfl

/-- **An overflow builtin's store to `&u.i` is to `u.i`**: the store's
lvalue is the member, so it is not `RedUB.volObj` beside `u.v`; through
`(int *)&u.v` it is `u.v`, and touches it. -/
def ovfU (res : Ast.Expr) : RExpr :=
  .op (.builtin (.overflow .add) ⟨[rv intTy, rv intTy, res]⟩ "" false) (.mk (.int .bool) {} none)
    [.val (.int 1) [], .val (.int 2) [], .val (.ptr (.blk 0 0 .whole)) []]

theorem ovf_member_designation :
    (accessed (ovfU (addrArg ui))) = some (.blk 0 0 .whole, intTy, some ui) ∧
      VolTouch XU (some (mem' (varU "u" uTy) 0 0 vintTy)) (uB 16 uTy) 0 4 (fun _ => 255) := ⟨rfl, .inl ⟨rfl, _, 0, Nat.le_refl _, by omega, by decide⟩⟩

theorem ovf_member_not_volObj (m : Mem) (h : RedUB XU (ovfU (addrArg ui)) m) :
    ∃ m₁, Mem.RevealMore m m₁ ∧ ¬ ∃ r' m', Red XU (ovfU (addrArg ui)) m₁ r' m' := by
  cases h with
  | placed hm _ hn => exact ⟨_, hm, hn⟩
  | picked _ hc => obtain ⟨_, _, _, _, ht, ha, -⟩ := hc; cases ht
  | bitField hm _ hn => exact ⟨_, hm, hn⟩
  | volBitField ha => cases ha
  | volVa ha => cases ha
  | volAgg ha _ _ hc => cases ha <;> cases hc
  | nullptrAccess _ hm hn => exact ⟨_, hm, hn⟩
  | volObj ha _ _ hc hr _ hv =>
    rw [(ovf_member_designation).1] at ha
    simp only [Option.some.injEq, Prod.mk.injEq] at ha
    obtain ⟨rfl, rfl, rfl⟩ := ha
    rw [show volAccessOf XU.L.target (XU.L.enums XU.act.unit) intTy = some (.int 4 true, 4) from rfl] at hc
    cases hc
    cases hr
    exact absurd hv (union_member_not_touch _)

/-- **A copy from a named flexible array of volatile enumerated
elements whose type has no size touches nothing**: one byte of `fs.a`
(passed decayed) lies in its declaration's volatile ranges
(`volRanges`), but the enum table gives the elements no size, so the
block's type has no element there (`Sub.famElem`): the byte is the
structure's padding, whose bits are not volatile (`Block.VolatileAt`).
Before volatility per bit, the ranges alone made the copy undefined. -/
def fsA : Ast.Expr :=
  mem' (varU "fs" (.mk (.composite 5) {} none)) 5 2
    (.mk (.array (.mk (.enum 0) { volatile := true } none) .incomplete) {} none)

theorem memcpy_named_flex_enum : ¬ VolTouch XU ((some (decayArg fsA)).bind addrObj) (uB 16 fsQT) 12 1 (fun _ => 255) := by
  intro h
  rcases h with h | h
  · cases h.1
  · exact absurd h (VolFacts.not_range_volBits (by decide +kernel))

/-- **A copy from `&uw.a[0]` of `uw.a`'s bytes is a copy of `uw.a`**
(C17 6.3.2.1p3: `uw.a` decays to `&uw.a[0]`), for `union { int a[2];
volatile int v[2]; } uw`: neither spelling touches `uw.v`. -/
def uwA : Ast.Expr := mem' (varU "uw" (.mk (.composite 6) {} none)) 6 0 (.mk (.array intTy (.fixed 2)) {} none)

def uwA0 : Ast.Expr :=
  .mk (.deref (.mk (.ptrAdd (.mk (.conv .arrayDecay uwA false false []) ptrTy .rvalue default) (idxC 0) 4 false)
    ptrTy .rvalue default) true) intTy .lvalue default

theorem memcpy_first_element_array :
    ¬ VolTouch XU ((some (decayArg uwA)).bind addrObj) (vB 16) 0 8 (fun _ => 255) ∧
      ¬ VolTouch XU ((some (addrArg uwA0)).bind addrObj) (vB 16) 0 8 (fun _ => 255) := by
  refine ⟨fun h => ?_, fun h => ?_⟩ <;>
  · rcases h with h | h
    · cases h.1
    · exact absurd h (VolFacts.not_range_volBits (by decide +kernel))

/-- **`&(&uw.a[0])[0]` is `uw.a` too** (C17 6.5.6p8, 6.5.3.2p3): `addrObj`
looks through `&*(p + k)` to what `p` points to, so a copy from it of
`uw.a`'s bytes does not touch `uw.v`; `&*p` for a pointer object `p` is
`*p` (an lvalue conversion gives no address). -/
def uwAA0 : Ast.Expr :=
  .mk (.addrOf (.mk (.deref (.mk (.ptrAdd (.mk (.addrOf uwA0) ptrTy .rvalue default) (idxC 0) 4 false)
    ptrTy .rvalue default) true) intTy .lvalue default)) ptrTy .rvalue default

def starP : Ast.Expr :=
  .mk (.deref (.mk (.conv .lvalue (.mk (.var (.local "p")) ptrTy .lvalue default) false false []) ptrTy .rvalue default)
    true) intTy .lvalue default

theorem memcpy_nested_element_array :
    addrObj uwAA0 = some uwA ∧ addrObj (.mk (.addrOf starP) ptrTy .rvalue default) = some starP ∧
      ¬ VolTouch XU (addrObj uwAA0) (uB 16 uwQT) 0 8 (fun _ => 255) := by
  refine ⟨rfl, rfl, fun h => ?_⟩
  rcases h with h | h
  · cases h.1
  · exact absurd h (VolFacts.not_range_volBits (by decide +kernel))

/-- **A copy from `uw.a + 0` is a copy of `uw.a`** (C17 6.5.6p8,
6.5.3.2p3: `uw.a + 0` is `&uw.a[0]`): it does not touch `uw.v`. -/
def uwPlus0 : Ast.Expr :=
  .mk (.ptrAdd (.mk (.conv .arrayDecay uwA false false []) ptrTy .rvalue default) (idxC 0) 4 false) ptrTy .rvalue default

theorem memcpy_ptr_add_array :
    addrObj uwPlus0 = some uwA ∧ ¬ VolTouch XU (addrObj uwPlus0) (uB 16 uwQT) 0 8 (fun _ => 255) := by
  refine ⟨rfl, fun h => ?_⟩
  rcases h with h | h
  · cases h.1
  · exact absurd h (VolFacts.not_range_volBits (by decide +kernel))

/-- `volatile int *`, and a pointer to `volatile int [2]`. -/
def vintP : QualType := .mk (.pointer vintTy) {} none
def vArrP : QualType := .mk (.pointer (.mk (.array vintTy (.fixed 2)) {} none)) {} none

/-- `(const void *)a` for an array `a` of `volatile int`: the decay, of
type `volatile int *` (C17 6.3.2.1p3), converted to the copy's operand
type. -/
def vdArg (a : Ast.Expr) : Ast.Expr :=
  .mk (.conv .cast (.mk (.conv .arrayDecay a false false []) vintP .rvalue default) true false []) vdPtrTy .rvalue default

/-- **A copy from a union's volatile array member, named, is judged by
the bits** (pins today's behaviour; see #1296, docs/C-SEMANTICS.md
c17-1296-1): for `union { int a[2]; volatile int v[2]; } uw`, the
operand `(const void *)uw.v` designates the array `uw.v` (`addrObj`),
whose own type is not volatile (C17 6.7.3p10, N1570's p9, qualifies its
elements), so `namedObj` gives it no volatility, and its bytes are
`uw.a`'s too, so none is a volatile bit: a copy of all of it, or of its
first byte, touches nothing here. Under the model's reading of the
copy as `unsigned char` accesses (`RedUB.volCopy`) C17 6.7.3p7 (N1570's
p6) makes it undefined. Over a block all of whose bits are volatile, the
same copy touches them. -/
def uwV : Ast.Expr := mem' (varU "uw" uwQT) 6 1 (.mk (.array vintTy (.fixed 2)) {} none)

theorem memcpy_union_vol_array_member :
    ¬ VolTouch XU ((some (vdArg uwV)).bind addrObj) (uB 16 uwQT) 0 8 (fun _ => 255) ∧
      ¬ VolTouch XU ((some (vdArg uwV)).bind addrObj) (uB 16 uwQT) 0 1 (fun _ => 255) ∧
      VolTouch XU ((some (vdArg uwV)).bind addrObj) (vB 16) 0 8 (fun _ => 255) := by
  refine ⟨fun h => ?_, fun h => ?_,
    .inr ⟨(0, 8), by decide, Block.volBits_255 0 (by decide) (by decide) (by decide +kernel)⟩⟩ <;>
  · rcases h with h | h
    · cases h.1
    · exact absurd h (VolFacts.not_range_volBits (by decide +kernel))

/-- **A character access to a union's volatile array member through
`&` of the whole array is judged by the bits too, and an element is
volatile** (#1296, c17-1296-1): `*(unsigned char *)&uw.v` designates
the array `uw.v` (`ptrObj` of `&uw.v`), with no volatility, so its read
touches nothing over the union's block, though it refers to a volatile
object through a non-volatile lvalue (C17 6.7.3p7, N1570's p6; 6.5p7
allows the character type); `*(int *)uw.v` designates the element
`uw.v[0]` (`subscriptObj`), of type `volatile int`, and touches it. -/
def ucP : QualType := .mk (.pointer ucharTy) {} none

def uwVc : Ast.Expr :=
  .mk (.deref (.mk (.conv .cast (.mk (.addrOf uwV) vArrP .rvalue default) true false []) ucP .rvalue default) true)
    ucharTy .lvalue default

def uwVe : Ast.Expr :=
  .mk (.deref (.mk (.conv .cast (.mk (.conv .arrayDecay uwV false false []) vintP .rvalue default) true false [])
    ptrTy .rvalue default) true) intTy .lvalue default

theorem char_pun_union_vol_array_member :
    ¬ VolTouch XU (some uwVc) (uB 16 uwQT) 0 1 (fun _ => 255) ∧
      VolTouch XU (some uwVe) (uB 16 uwQT) 0 1 (fun _ => 255) := by
  refine ⟨fun h => ?_, .inl ⟨rfl, _, 0, Nat.le_refl _, by omega, by decide⟩⟩
  rcases h with h | h
  · cases h.1
  · exact absurd h (VolFacts.not_range_volBits (by decide +kernel))

/-- **A copy from a structure's volatile array member, named, touches
it** (#1296): for `struct { volatile int v[2]; int s; } sva`, `sva.v`
names an array whose type is not volatile (`namedObj` gives it no
volatility, as for `uw.v`), but no other member covers its bytes, so
they are volatile bits (`volRanges`, `Block.VolBits`): a copy of all of
`sva.v` from `(const void *)sva.v`, or of one byte from `(const void
*)(sva.v + 1)`, at byte 4, touches them, and one of `sva.s` from
`(const void *)&sva.s` does not. -/
def svaV : Ast.Expr := mem' (varU "sva" svaQT) 8 0 (.mk (.array vintTy (.fixed 2)) {} none)

def svaV1 : Ast.Expr :=
  .mk (.conv .cast (.mk (.ptrAdd (.mk (.conv .arrayDecay svaV false false []) vintP .rvalue default) (idxC 1) 4 false)
    vintP .rvalue default) true false []) vdPtrTy .rvalue default

def svaS : Ast.Expr :=
  .mk (.conv .cast (addrArg (mem' (varU "sva" svaQT) 8 1 intTy)) true false []) vdPtrTy .rvalue default

theorem memcpy_struct_vol_array_member :
    VolTouch XU ((some (vdArg svaV)).bind addrObj) (uB 16 svaQT) 0 8 (fun _ => 255) ∧
      VolTouch XU ((some svaV1).bind addrObj) (uB 16 svaQT) 4 1 (fun _ => 255) ∧
      ¬ VolTouch XU ((some svaS).bind addrObj) (uB 16 svaQT) 8 4 (fun _ => 255) := by
  refine ⟨.inr ⟨(0, 8), by decide, Block.volBits_255 0 (by decide) (by decide) (by decide +kernel)⟩,
    .inr ⟨(0, 8), by decide, Block.volBits_255 4 (by decide) (by decide) (by decide +kernel)⟩, fun h => ?_⟩
  rcases h with h | h
  · cases h.1
  · exact absurd h (VolFacts.not_range_volBits (by decide +kernel))

/-- **A `va_list` operand that is a union's volatile `va_list` member,
named, is judged by the bits** (pins today's behaviour; see #1296,
docs/C-SEMANTICS.md c17-1296-1): `va_end(uva.v)` for `union { volatile
va_list v; char b[24]; } uva` (which the frontend accepts by the
pointee's shape; strict C would spell it `va_end(*(va_list *)&uva.v)`)
hands `RedUB.volVa` the decayed `uva.v`
(`vaAccessed`), which names an array whose own type is not volatile, and
`uva.b` covers its bytes, so its `vaListSize` bytes touch nothing,
though, under the model's reading of the macros as accessing the list
through non-volatile lvalues of type `va_list` (`RedUB.volVa`, which
checks those bytes; C17 7.16p3, 6.7.3p7, N1570's p6), C17 makes the
access undefined. In `struct { volatile va_list v; int s; } svl`
nothing else covers `svl.v`'s bytes, and they touch it. -/
def uvaV : Ast.Expr := mem' (varU "uva" uvaQT) 10 0 vVaListTy
def svlV : Ast.Expr := mem' (varU "svl" svlQT) 11 0 vVaListTy

/-- The decay of a `volatile va_list`, of type `volatile struct
__va_list_tag *` (C17 6.3.2.1p3). -/
def vaDecay (e : Ast.Expr) : Ast.Expr :=
  .mk (.conv .arrayDecay e false false []) (.mk (.pointer (.mk (.composite 9) { volatile := true } none)) {} none)
    .rvalue default

def vaEndOf (e : Ast.Expr) : RExpr :=
  .op (.builtin .vaEnd ⟨[e]⟩ "" false) (.mk .void {} none) [.val (.ptr (.blk 0 0 .whole)) []]

theorem va_union_vol_va_list_member :
    vaAccessed (vaEndOf (vaDecay uvaV)) = [(.blk 0 0 .whole, some (vaDecay uvaV))] ∧
      ¬ VolTouch XU ((some (vaDecay uvaV)).bind addrObj) (uB 32 uvaQT) 0 vaListSize (fun _ => 255) ∧
      VolTouch XU ((some (vaDecay svlV)).bind addrObj) (uB 32 svlQT) 0 vaListSize (fun _ => 255) := by
  refine ⟨rfl, fun h => ?_,
    .inr ⟨(0, 24), by decide +kernel, Block.volBits_255 0 (by decide) (by decide) (by decide +kernel)⟩⟩
  rcases h with h | h
  · cases h.1
  · exact absurd h (VolFacts.not_range_volBits (by decide +kernel))

/-- **`(int)1.5` is 1** (C17 6.6p6: a floating constant cast to an
integer type is in an integer constant expression; 6.3.1.4p1 truncates),
so `ss[k].a[(int)0.0]` has the constant index 0. -/
def castDbl (b : BitVec 64) : Ast.Expr :=
  .mk (.conv .cast (.mk (.floatConst (.binary64 b)) dblTy .rvalue default) true false []) intTy .rvalue default

def boolDbl (b : BitVec 64) : Ast.Expr :=
  .mk (.conv .toBool (.mk (.floatConst (.binary64 b)) dblTy .rvalue default) true false []) (.mk (.int .bool) {} none)
    .rvalue default

/-- `(unsigned __int128)d` for a floating constant `d`: a cast to an
integer type of more than 64 bits, as `Conv.fltToWide` evaluates it. -/
def wideDbl (b : BitVec 64) : Ast.Expr :=
  .mk (.conv .cast (.mk (.floatConst (.binary64 b)) dblTy .rvalue default) true false []) (.mk (.int .uint128) {} none)
    .rvalue default

/-- `(_Bool)0.25` is 1 and `(_Bool)0.0` is 0 (6.3.1.2: the truth value,
not the truncation); `(unsigned __int128)1.5` is 1 and
`(unsigned __int128)0.0` is 0 (`Conv.fltToWide`). -/
theorem constVal_float_cast :
    constVal T (castDbl 0x3FF8000000000000) = some 1 ∧ constVal T (castDbl 0) = some 0 ∧
      constVal T (boolDbl 0x3FD0000000000000) = some 1 ∧ constVal T (boolDbl 0) = some 0 ∧
      constVal T (wideDbl 0x3FF8000000000000) = some 1 ∧ constVal T (wideDbl 0) = some 0 := by
  decide +kernel

end VerifiedCC.C.SemTestsVolatile
