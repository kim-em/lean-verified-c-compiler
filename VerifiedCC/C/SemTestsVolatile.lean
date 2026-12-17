/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.C.Step
import VerifiedCC.C.SemTests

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

open CFrontend CFrontend.Ast

abbrev T : Target := Target.x86_64_linux

def L : Linked := { target := T, units := [] }

def intTy : QualType := .mk (.int .int) {} none
def vintTy : QualType := .mk (.int .int) { volatile := true } none

/-- An lvalue of type `t` (its node does not matter to the rules). -/
def lv (t : QualType) : Ast.Expr := .mk (.var (.global "v")) t .lvalue default
def rv (t : QualType) : Ast.Expr := .mk (.intConst 0) t .rvalue default

def zeros : Nat → AByte := fun _ => .int 0

/-- A live block of `size` bytes, alignment 4, revealed at 16 (not
exposed or shared), with the bytes `contents`. -/
def blk (size : Nat) (contents : Nat → AByte := zeros) : Block :=
  { size, align := 4, contents, alive := true, addr := some 16, exposed := false, born := 0,
    died := none, shared := false, kind := .object true, owner := .unit }

def mem (size : Nat := 8) (contents : Nat → AByte := zeros) : Mem :=
  { blocks := fun b => if b = 0 then some (blk size contents) else none, next := 1, clock := 1, vaSlots := fun _ _ => none, vaLive := fun _ _ => false }

/-- A block revealed at `a` is placed at `a`. -/
theorem placed {m : Mem} {b : BlockId} {bk : Block} {a : Nat} {pl : BlockId → Nat} (hb : m.blocks b = some bk)
    (ha : bk.addr = some a) (h : m.Consistent pl) : pl b = a :=
  (h.1 b bk hb).2.2.2 a ha

/-- An access at offset `off` of block 0, revealed at 16, is aligned to
`al` if `al` divides `16 + off`. -/
theorem aligned0 {m : Mem} {bk : Block} {off al : Nat} (hb : m.blocks 0 = some bk) (ha : bk.addr = some 16)
    (hal : (16 + off) % al = 0) : m.Aligned (.blk 0 off) al := fun _ hc => by
  simp only [Mem.locOf, placed hb ha hc]; exact hal

theorem resolve4 {size : Nat} {contents : Nat → AByte} (hs : 8 ≤ size) :
    (mem size contents).Resolve (.blk 0 4) 4 4 0 4 :=
  .blk rfl rfl rfl (by simp [blk]; omega) (aligned0 rfl rfl (by decide))

theorem reveal16 {size : Nat} {contents : Nat → AByte} {off : Nat} :
    ((mem size contents).commit (.blk 0 off) true).Reveal 0 (mem size contents) 16 :=
  .known rfl rfl rfl

/-- Integer bytes expose nothing. -/
theorem exposeInts (m : Mem) : ∀ l : List (BitVec 8), Mem.ExposeFrags m (l.map .int) m
  | [] => .nil
  | _ :: l => .other (fun _ _ h => by cases h) (exposeInts m l)

def vload : RExpr := .op (.conv .lvalue (lv vintTy) false false) intTy [.loc (.blk 0 4) []]
def vstore (v : Val) (fp : Footprint) : RExpr :=
  .op (.assign (lv vintTy) (rv intTy)) intTy [.loc (.blk 0 4) [], .val v fp]

/-- An `int` as an ABI value is its 32 bits. -/
theorem volAbi_int {m m' : Mem} {x : Int} {av : AbiVal} (h : VolAbi T m (.int .int) (.int x) m' av) :
    av = .mk 32 (BitVec.ofInt 32 x) := by
  generalize hc : CType.int IntKind.int = t at h
  cases h with
  | @int k x' n hn =>
    cases hc
    have : n = 4 := by simp [scalarSize, T, Target.x86_64_linux] at hn; omega
    subst this
    rfl

/-! ### Reads -/

/-- The bytes of `volatile int v = 7`, at offset 4. -/
def seven : Nat → AByte := fun i => if i = 4 then .int 7 else .int 0

theorem seven_bytes : Mem.getBytes (blk 8 seven) 4 4 = ([7, 0, 0, 0] : List (BitVec 8)).map .int := rfl

theorem decode7 : Mem.Decode ((mem 8 seven).commit (.blk 0 4) true) (.int 4 true) (Mem.getBytes (blk 8 seven) 4 4)
    (mem 8 seven) (.int 7) := by
  rw [seven_bytes]; exact .int (exposeInts _ [7, 0, 0, 0]) rfl

/-- **A volatile read sees the value stored** (the object is private: not
exposed or shared, so nothing else may have changed it): `v` holding 7
reads 7, the event has the address 20 (the block's 16 plus the offset
4) and the 32-bit value 7, and the object's bytes are unchanged. -/
theorem vol_read_stored_value :
    VolStep L vload (mem 8 seven) (.vol false 20 (.mk 32 7)) (.val (.int 7) [⟨false, 0, 4, 4, false, false, false⟩]) (mem 8 seven) :=
  .load (c := .int 4 true) (al := 4) (b := 0) (off := 4) (base := 16) rfl rfl
    (.mk (resolve4 (Nat.le_refl _)) rfl decode7) (by simp [WriteClash]) (reveal16 (off := 4)) (.int rfl)

/-- **A volatile read has no other value:** every read of `v` holding 7
yields 7 (the environment does not choose it). -/
theorem vol_read_only_stored (ev : Event) (v : Val) (fp : Footprint) (m' : Mem)
    (h : VolStep L vload (mem 8 seven) ev (.val v fp) m') : v = .int 7 := by
  cases h with
  | load _ hacc hl =>
    cases hacc
    cases hl with
    | mk hr hb hd =>
      cases hr
      simp only [mem, ↓reduceIte, Option.some.injEq] at hb
      subst hb
      have hd' : Mem.Decode _ (.int 4 true) (([7, 0, 0, 0] : List (BitVec 8)).map .int) _ v := hd
      cases hd' with
      | int _ hi => simp [Mem.intBytes, Mem.intByte] at hi; subst hi; rfl
      | indet _ _ _ hi => simp [Mem.intBytes, Mem.intByte] at hi

/-- **A volatile read is not a silent step:** no redex rule (`Red.load`
asks a non-volatile lvalue) has a step for it, so it cannot happen
without its event. -/
theorem vol_read_not_silent (a : Act) (r' : RExpr) (m' : Mem) : ¬ Red ⟨L, a⟩ vload (mem) r' m' := by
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
    ¬ Red ⟨L, a⟩ (vstore v fp) (mem) r' m' := by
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
  { size := 8, align := 8, contents := fun i => .frag (.blk 1 0) i, alive := true, addr := some 16,
    exposed := false, born := 0, died := none }

def blkX : Block :=
  { size := 4, align := 4, contents := zeros, alive := true, addr := some 32, exposed := false, born := 0,
    died := none }

def memP : Mem :=
  { blocks := fun b => if b = 0 then some blkP else if b = 1 then some blkX else none, next := 2, clock := 1, vaSlots := fun _ _ => none, vaLive := fun _ _ => false }

def pload : RExpr := .op (.conv .lvalue (lv vptrTy) false false) ptrTy [.loc (.blk 0 0) []]

/-- **A volatile read keeps the pointer's provenance:** reading `p` gives
the pointer to `x` it holds, though `x` was never exposed (a read is not
an integer-to-pointer conversion), and `*p` then loads `x`. The event has
`x`'s address, 32, as its value (`VolAbi`). -/
theorem vol_read_ptr_provenance :
    ∃ m', VolStep L pload memP (.vol false 16 (.mk 64 32)) (.val (.ptr (.blk 1 0)) [⟨false, 0, 0, 8, false, false, false⟩]) m' ∧
      ∃ m'' v, m'.Load (.int 4 true) 4 (.blk 1 0) 1 0 m'' v := by
  refine ⟨_, .load (c := .ptr) (al := 8) (b := 0) (off := 0) (base := 16) rfl rfl
    (.mk (.blk rfl rfl rfl (by decide) (aligned0 rfl rfl (by decide))) rfl (.ptrWhole (by decide))) (by simp [WriteClash])
    (.known rfl rfl rfl) (.ptr (show memP.LivePtr (.blk 1 0) from ⟨_, rfl, rfl⟩) (.blk (.known rfl rfl rfl)) rfl), ?_⟩
  refine ⟨_, _, .mk (.blk rfl rfl rfl (by decide) fun pl hc => ?_) rfl (.int (exposeInts _ [0, 0, 0, 0]) rfl)⟩
  simp only [Mem.locOf, placed (b := 1) rfl rfl hc]

/-! #### A volatile `double` read

`volatile double d` holding the NaN `0xFFF8000000000001` (a payload, the
sign bit set), at offset 0: the read makes an event with the 64 bits of
its pattern unchanged (`VolAbi.f64`), at address 16. -/

def nanPat : BitVec 64 := 0xFFF8000000000001
def nanBytes : List (BitVec 8) := [1, 0, 0, 0, 0, 0, 0xF8, 0xFF]
def nanD : Nat → AByte := fun i => .int (nanBytes.getD i 0)
def dblTy : QualType := .mk (.float .double) {} none
def vdblTy : QualType := .mk (.float .double) { volatile := true } none
def vdload : RExpr := .op (.conv .lvalue (lv vdblTy) false false) dblTy [.loc (.blk 0 0) []]

theorem vol_read_double :
    VolStep L vdload (mem 8 nanD) (.vol false 16 (.mk 64 nanPat)) (.val (.f64 nanPat) [⟨false, 0, 0, 8, false, false, false⟩])
      (mem 8 nanD) := by
  have hb : Mem.getBytes (blk 8 nanD) 0 8 = nanBytes.map .int := rfl
  have hv : fltOfBytes .f64 nanBytes = .f64 nanPat := by decide
  have hd : Mem.Decode ((mem 8 nanD).commit (.blk 0 0) true) (.flt .f64) (Mem.getBytes (blk 8 nanD) 0 8)
      (mem 8 nanD) (.f64 nanPat) := by
    rw [hb, ← hv]; exact .flt (exposeInts _ nanBytes) rfl
  exact .load (c := .flt .f64) (al := 8) (b := 0) (off := 0) (base := 16) rfl rfl
    (.mk (.blk rfl rfl rfl (by decide) (aligned0 rfl rfl (by decide))) rfl hd) (by simp [WriteClash]) (reveal16 (off := 0)) (.f64 rfl)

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

theorem private_revealPtr {m m' : Mem} {p : Ptr} (h : Private m) (hr : m.RevealPtr p m') : Private m' := by
  cases hr with
  | blk hr => exact private_reveal h hr
  | addr => exact h
  | amb hr => exact private_reveal h hr

theorem private_revealFrags {m m' : Mem} {bs : List AByte} (h : Private m) (hr : m.RevealFrags bs m') : Private m' := by
  induction hr with
  | nil => exact h
  | fragLive _ hp _ ih => exact ih (private_revealPtr h hp)
  | fragDead _ _ ih => exact ih h
  | other _ _ ih => exact ih h

/-- **A volatile access's event value exposes nothing** (`VolAbi`). -/
theorem private_volAbi {m m' : Mem} {t : CType} {v : Val} {av : AbiVal} (h : Private m) (hv : VolAbi T m t v m' av) :
    Private m' := by
  cases hv with
  | int => exact h
  | ptr _ hr => exact private_revealPtr h hr
  | f32 | f64 => exact h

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
    | int | bool | flt | fnWhole | fnInts | fnIndet => cases hk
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
theorem vol_ptr_load_private (ev : Event) (r' : RExpr) (m' : Mem) (h : VolStep L pload memP ev r' m') : Private m' := by
  cases h with
  | load _ hacc hl _ hr hv =>
    cases hacc
    exact private_volAbi (private_reveal (private_load_ptr memP_private hl) hr) hv

def pstore : RExpr := .op (.assign (lv vptrTy) (rv ptrTy)) ptrTy [.loc (.blk 0 0) [], .val (.ptr (.blk 1 0)) []]

/-- **Nor does a volatile store `p = &x`.** -/
theorem vol_ptr_store_private (ev : Event) (r' : RExpr) (m' : Mem) (h : VolStep L pstore memP ev r' m') :
    Private m' := by
  cases h with
  | store _ hacc _ hs _ hr hv =>
    cases hacc
    exact private_volAbi (private_reveal (private_store memP_private hs) hr) hv

/-- The volatile store `p = &x` has the event with `x`'s address. -/
theorem vol_ptr_store_event : ∃ m', VolStep L pstore memP (.vol true 16 (.mk 64 32))
    (.val (.ptr (.blk 1 0)) [⟨true, 0, 0, 8, false, false, false⟩]) m' := by
  refine ⟨_, .store (c := .ptr) (al := 8) (b := 0) (off := 0) (base := 16) rfl rfl ?_
    (.mk (.blk rfl rfl rfl (by decide) (aligned0 rfl rfl (by decide))) rfl rfl rfl) ?_ (.known rfl rfl rfl)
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
    (h : Step L E log (.expr (.val (.ptr (.blk 1 0)) []) (.init 0 0 vptrTy) k a [] memP) l (.stmt .null k a [] m')) :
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
    ∃ m', Step L E log (.expr (.val (.ptr (.blk 1 0)) []) (.init 0 0 vptrTy) k a [] memP)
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
  refine ⟨fun b bk hb => (h b bk hb).2.2, fun b b' bk bk' hne hb hb' _ _ => ?_, fun c hc' => by simp [hc] at hc'⟩
  obtain ⟨h0 | h0, hs, -⟩ := h b bk hb <;> obtain ⟨h1 | h1, hs', -⟩ := h b' bk' hb' <;> subst h0 <;> subst h1
  · exact absurd rfl hne
  · left; omega
  · right; omega
  · exact absurd rfl hne

def boolTy : QualType := .mk (.int .bool) {} none
def vboolTy : QualType := .mk (.int .bool) { volatile := true } none

def bBlk0 : Block :=
  { size := 1, align := 1, contents := fun _ => .frag (.blk 1 0) 0, alive := true, addr := some 16, exposed := false,
    born := 0, died := none }

def bBlk1 : Block :=
  { size := 1, align := 1, contents := zeros, alive := true, addr := none, exposed := false, born := 0, died := none }

def bmem : Mem :=
  { blocks := fun b => if b = 0 then some bBlk0 else if b = 1 then some bBlk1 else none, next := 2, clock := 1, vaSlots := fun _ _ => none, vaLive := fun _ _ => false }

def vbload : RExpr := .op (.conv .lvalue (lv vboolTy) false false) boolTy [.loc (.blk 0 0) []]

/-- `bmem` with block 1 placed at `a`. -/
def bmemAt (a : Nat) : Mem := bmem.update 1 { bBlk1 with addr := some a }

theorem bmem_consistent (a : Nat) (ha : 24 ≤ a) (hb : a < 2 ^ 40) :
    bmem.Consistent (fun b => if b = 1 then a else 16) := by
  refine consistent2 (fun b bk h => ?_) (by simp; omega) rfl
  simp only [bmem] at h
  split at h
  · cases h; subst_vars; simp [bBlk0, Mem.addrBound]
  · split at h
    · cases h; subst_vars; simp [bBlk1, Mem.addrBound]; omega
    · cases h

theorem bmem_valid (a : Nat) (ha : 24 ≤ a) (hb : a < 2 ^ 40) : bmem.ValidAddr 1 bBlk1 a := by
  refine ⟨Nat.mod_one _, by omega, by simp [bBlk1, Mem.addrBound]; omega, fun b' bk' a' hne hb' ha' _ => ?_,
    _, bmem_consistent a ha hb, by simp⟩
  by_cases h0 : b' = 0
  · subst h0; simp [bmem] at hb'; subst hb'; simp [bBlk0] at ha'; subst ha'; right; simp [bBlk0]; omega
  · simp [bmem, h0, hne] at hb'

theorem bmem_reveal (a : Nat) (ha : 24 ≤ a) (hb : a < 2 ^ 40) : bmem.Reveal 1 (bmemAt a) a :=
  .fresh rfl rfl rfl (bmem_valid a ha hb)

/-- The byte read, once block 1 is at `a`: the low byte of `a`. -/
theorem bmem_byte (a : Nat) (m' : Mem) (h : Mem.ExposeFrags (bmemAt a) [.frag (.blk 1 0) 0] m') :
    Mem.intBytes m' [.frag (.blk 1 0) 0] = some [(bytesOfInt 8 a).getD 0 0] := by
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
          simp [Mem.intBytes, Mem.intByte, Mem.ptrAddr, Mem.norm, Mem.update, bBlk1]

/-- **Some placement gives the read a step:** block 1 at `0x1000`, whose
low byte is 0, makes `v` read 0. -/
theorem vol_bool_some_placement : ∃ ev r' m', VolStep L vbload bmem ev r' m' := by
  have hd : Mem.Decode (bmem.commit (.blk 0 0) true) .bool (Mem.getBytes bBlk0 0 1)
      ((bmemAt 0x1000).update 1 { bBlk1 with addr := some 0x1000, exposed := true }) (.int 0) := by
    refine .bool (v := 0) (.fragLive ⟨_, rfl, rfl⟩ (.blk rfl (by decide) (.mk (bmem_reveal 0x1000 (by decide) (by decide))
      rfl)) .nil) ?_ (by decide)
    simp [Mem.getBytes, bBlk0, Mem.intBytes, Mem.intByte, Mem.ptrAddr, Mem.norm, Mem.update, bmemAt]
    decide
  exact ⟨_, _, _, .load (c := .bool) (al := 1) (b := 0) (off := 0) (base := 16) rfl rfl
    (.mk (.blk rfl rfl rfl (by decide) (fun _ _ => Nat.mod_one _)) rfl hd) (by simp [WriteClash]) (.known rfl rfl rfl) (.int rfl)⟩

/-- **Another has none:** block 1 at `0x1002`, whose low byte is 2, a
non-value representation of `_Bool`. -/
theorem vol_bool_no_step : ¬ ∃ ev r' m', VolStep L vbload (bmemAt 0x1002) ev r' m' := by
  rintro ⟨ev, r', m', h⟩
  cases h with
  | load _ hacc hl =>
    cases hacc
    cases hl with
    | mk hr hb hd =>
      cases hr
      simp only [bmemAt, bmem, Mem.update] at hb
      simp at hb; subst hb
      change Mem.Decode (bmemAt 0x1002) .bool [.frag (.blk 1 0) 0] _ _ at hd
      generalize hk : Chunk.bool = c at hd
      cases hd with
      | bool he hi hv =>
        rw [bmem_byte _ _ he] at hi
        cases hi
        exact absurd hv (by decide)
      | flt => cases hk
      | indet _ _ he hi => rw [bmem_byte _ _ he] at hi; cases hi
      | ptrWhole | ptrInts | ptrIndet | int | fnWhole | fnInts | fnIndet => cases hk

/-- **So the read is undefined** (`Step.volUB`, with the placement of
block 1 at `0x1002`). -/
theorem vol_bool_placement_ub (E : EnvSpec) (log : List Event) (a : Act) (k : Cont) :
    Step L E log (.expr vbload .discard k a [] bmem) none .wrong :=
  .volUB (r' := .hole []) (e' := .hole []) .here ⟨rfl, rfl⟩
    (.step (bmem_reveal 0x1002 (by decide) (by decide)) .refl) vol_bool_no_step

/-! ### Stores -/

/-- **A volatile store is an event with the stored value,** and stores it:
`v = 5` at offset 4 has the event `(write, 20, 5)`, and the object then
holds 5 there. -/
theorem vol_store_event :
    ∃ m', VolStep L (vstore (.int 5) []) (mem) (.vol true 20 (.mk 32 5)) (.val (.int 5) [⟨true, 0, 4, 4, false, false, false⟩]) m' ∧
      ∀ blk', m'.blocks 0 = some blk' → Mem.getBytes blk' 4 4 = [.int 5, .int 0, .int 0, .int 0] := by
  refine ⟨_, .store (c := .int 4 true) (al := 4) (b := 0) (off := 4) (base := 16) rfl rfl ?_
    (.mk (resolve4 (Nat.le_refl _)) rfl rfl rfl) ?_ (.known rfl rfl rfl) (.int rfl), ?_⟩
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
theorem vol_store_value_is_event (addr : Nat) (r' : RExpr) (m' : Mem) :
    ¬ VolStep L (vstore (.int 5) []) (mem) (.vol true addr (.mk 32 6)) r' m' := by
  intro h
  cases h with
  | store _ hacc _ _ _ _ hta =>
    cases hacc
    have := volAbi_int hta
    simp at this

def vload1 : RExpr := .op (.conv .lvalue (lv vintTy) false false) intTy [.loc (.blk 0 1) []]

/-- A placement of `mem` at 16. -/
theorem consistent16 : (mem).Consistent (fun _ => 16) := by
  refine ⟨fun b blk' hb => ?_, fun b b' _ _ hne hb hb' _ _ => ?_, fun c hc => by simp [mem] at hc⟩
  · by_cases h : b = 0
    · subst h; simp only [mem, ↓reduceIte, Option.some.injEq] at hb; subst hb; simp [blk, Mem.addrBound]
    · simp [mem, h] at hb
  · by_cases h : b = 0
    · subst h
      by_cases h' : b' = 0
      · exact absurd h'.symm hne
      · simp [mem, h'] at hb'
    · simp [mem, h] at hb

/-- **A misaligned volatile access is undefined:** an `int` read at offset
1 has no step (`Mem.Load`, `Mem.Resolve`), and the redex is a volatile
access, so `Step.volUB` makes it undefined. -/
theorem vol_misaligned_ub : VolRedex T vload1 ∧ ¬ ∃ ev r' m', VolStep L vload1 (mem) ev r' m' := by
  refine ⟨⟨rfl, rfl⟩, ?_⟩
  rintro ⟨ev, r', m', h⟩
  cases h with
  | load _ hacc hl =>
    cases hacc
    cases hl with
    | mk hr =>
      cases hr with
      | blk _ _ _ _ hal =>
        exact absurd (hal _ consistent16) (by decide)

/-- **Storing an indeterminate value to a volatile object is undefined:**
it has no ABI value (`ToAbi`), so `v = x` with `x` uninitialised has no
step (an explicit restriction, as for arguments). -/
theorem vol_store_indet_ub (ev : Event) (r' : RExpr) (m' : Mem) : ¬ VolStep L (vstore .undef []) (mem) ev r' m' := by
  intro h
  cases h with
  | store _ _ _ _ _ _ hta => cases hta

/-- **A volatile store keeps the unsequenced-access checks:** in
`v = (v = 1)` the outer store is unsequenced with the inner one's side
effect (C11 6.5.16p3 sequences only the operands' value computations
before it; 6.5p2, `WriteClash`). -/
theorem vol_store_clash_ub (ev : Event) (r' : RExpr) (m' : Mem) :
    ¬ VolStep L (vstore (.int 1) [⟨true, 0, 4, 4, false, false, false⟩]) (mem) ev r' m' := by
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
  have h1 := touched_two_le kids i j ki kj hij hi hj
  have h2 := plug_touched_le hp
  have := List.length_pos_of_mem hx
  have := List.length_pos_of_mem hy
  omega

/-- **`Step.vol` makes the event and records it** for the pending
external call: a volatile read in a callback is in the call's history. -/
theorem vol_step_event (E : EnvSpec) (log : List Event) (a : Act) (k : Cont) (f : String) (args : List AbiVal)
    (rt : QualType) (e : RExpr) (c : ExprCont) (k' : Cont) (a' : Act) :
    Step L E log (.expr vload .discard k a [.pending f args [] rt e c k' a'] (mem 8 seven))
      (some (.vol false 20 (.mk 32 7)))
      (.expr (.val (.int 7) [⟨false, 0, 4, 4, false, false, false⟩]) .discard k a
        [.pending f args [.vol false 20 (.mk 32 7)] rt e c k' a'] (mem 8 seven)) :=
  .vol (noConflict_le1 _ (by decide)) .here vol_read_stored_value

/-- **A volatile access in a helper that a callback calls is recorded
for the external call** (`recordEv`), past the internal call's frame: it
happens during the external call. -/
theorem vol_step_event_internal (E : EnvSpec) (log : List Event) (a : Act) (k : Cont) (e₀ : RExpr)
    (c₀ : ExprCont) (k₀ : Cont) (a₀ : Act) (f : String) (args : List AbiVal)
    (rt : QualType) (e : RExpr) (c : ExprCont) (k' : Cont) (a' : Act) :
    Step L E log (.expr vload .discard k a [.internal e₀ c₀ k₀ a₀, .pending f args [] rt e c k' a'] (mem 8 seven))
      (some (.vol false 20 (.mk 32 7)))
      (.expr (.val (.int 7) [⟨false, 0, 4, 4, false, false, false⟩]) .discard k a
        [.internal e₀ c₀ k₀ a₀, .pending f args [.vol false 20 (.mk 32 7)] rt e c k' a'] (mem 8 seven)) :=
  .vol (noConflict_le1 _ (by decide)) .here vol_read_stored_value

/-- **Only the nearest pending external call records it:** with two
external calls pending (the outer one's callback made the inner call,
whose callback calls a helper that reads `v`), the event is in the inner
call's history, not the outer one's. -/
theorem vol_step_event_nearest (E : EnvSpec) (log : List Event) (a : Act) (k : Cont) (e₀ : RExpr)
    (c₀ : ExprCont) (k₀ : Cont) (a₀ : Act) (f g : String) (args args' : List AbiVal) (hist : List Event)
    (rt rt' : QualType) (e e' : RExpr) (c c' : ExprCont) (k' k'' : Cont) (a' a'' : Act) :
    Step L E log (.expr vload .discard k a
        [.internal e₀ c₀ k₀ a₀, .pending f args [] rt e c k' a', .pending g args' hist rt' e' c' k'' a''] (mem 8 seven))
      (some (.vol false 20 (.mk 32 7)))
      (.expr (.val (.int 7) [⟨false, 0, 4, 4, false, false, false⟩]) .discard k a
        [.internal e₀ c₀ k₀ a₀, .pending f args [.vol false 20 (.mk 32 7)] rt e c k' a',
          .pending g args' hist rt' e' c' k'' a''] (mem 8 seven)) :=
  .vol (noConflict_le1 _ (by decide)) .here vol_read_stored_value

/-- **A misaligned volatile access steps to undefined behaviour**
(`Step.volUB`). -/
theorem vol_misaligned_step_ub (E : EnvSpec) (log : List Event) (a : Act) (k : Cont) :
    Step L E log (.expr vload1 .discard k a [] (mem)) none .wrong :=
  .volUB (r' := .hole []) (e' := .hole []) .here vol_misaligned_ub.1 .refl vol_misaligned_ub.2

/-! `v = (v = 1, 2)` is defined: the comma's sequence point (C11
6.5.17p2, `Red.commaL`) settles the inner store before the outer one. -/

def twoE : Ast.Expr := .mk (.intConst 2) intTy .rvalue default
def commaN : ExprNode := .comma (rv intTy) twoE
def assignN : ExprNode := .assign (lv vintTy) (rv intTy)
def wr : Touch := ⟨true, 0, 4, 4, false, false, false⟩

def cE0 : RExpr := .op assignN intTy [.loc (.blk 0 4) [], .op commaN intTy [vstore (.int 1) []]]
def cE1 : RExpr := .op assignN intTy [.loc (.blk 0 4) [], .op commaN intTy [.val (.int 1) [wr]]]
def cE2 : RExpr := .op assignN intTy [.loc (.blk 0 4) [], .seqd commaN intTy (Footprint.settle [wr]) (.src twoE)]
def cE3 : RExpr := .op assignN intTy [.loc (.blk 0 4) [], .seqd commaN intTy (Footprint.settle [wr]) (.val (.int 2) [])]
def cE4 : RExpr := .op assignN intTy [.loc (.blk 0 4) [], .val (.int 2) ((Footprint.settle [wr]) ++ [])]

/-- **`v = (v = 1, 2)` writes 1, then 2,** each a volatile write with its
event: the inner store, the comma's sequence point, its right operand,
then the outer store, which does not clash with the settled inner one. -/
theorem vol_comma_order (E : EnvSpec) (log : List Event) (a : Act) (k : Cont) :
    ∃ m₁ m₂ fp,
      Step L E log (.expr cE0 .discard k a [] (mem)) (some (.vol true 20 (.mk 32 1))) (.expr cE1 .discard k a [] m₁) ∧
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
      (.mk (resolve4 (Nat.le_refl _)) rfl rfl rfl) (by rintro ⟨x, hx, -⟩; simp at hx) (.known rfl rfl rfl) (.int rfl)),
    .exprStep (noConflict_le1 _ (by decide)) (.of_plug (by rfl) (.kid (i := 1) rfl .here)) (.commaL rfl),
    .exprStep (noConflict_le1 _ (by decide)) (.of_plug (by rfl) (.kid (i := 1) rfl (.seqd .here))) .intConst,
    .exprStep (noConflict_le1 _ (by decide)) (.of_plug (by rfl) (.kid (i := 1) rfl .here)) (.valR (.inr ⟨_, _, rfl⟩) (.inr ⟨fun h => (by cases h), rfl⟩)),
    .vol (noConflict_le1 _ (by decide)) .here
      (.store (c := .int 4 true) (al := 4) (b := 0) (off := 4) (base := 16) rfl rfl nc2
        (.mk (.blk rfl rfl rfl (by decide) (aligned0 rfl rfl (by decide))) rfl rfl rfl)
        (by unfold WriteClash Touch.Same; decide) (.known rfl rfl rfl) (.int rfl))⟩

/-! ### Initialisation -/

/-- **`volatile int v = 7;` writes 7, a volatile write with its event**
(`Step.initVol`), and the object holds 7. -/
theorem vol_init_event (E : EnvSpec) (log : List Event) (a : Act) (k : Cont) :
    ∃ m', Step L E log (.expr (.val (.int 7) []) (.init 0 4 vintTy) k a [] (mem)) (some (.vol true 20 (.mk 32 7)))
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
    ¬ Step L E log (.expr (.val (.int 7) []) (.init 0 4 vintTy) k a [] (mem)) none (.stmt .null k a [] m') := by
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
    ∃ m', Step L E log (.stmt .null (.initRest 0 arrTy [.zero #[.element 1]] k) a [] (mem 8 fun _ => .undef))
      (some (.vol true 20 (.mk 32 0))) (.stmt .null (.initRest 0 arrTy [] k) a [] m') :=
  ⟨_, .initZeroVol (i := 0) (base := 16) (off := 4) rfl rfl rfl (by simp) rfl rfl rfl (by decide) rfl
    (.known rfl rfl rfl) (fun h => by cases h)⟩

/-- **Nor is it silent** (`Step.initZero` asks a type with no volatile
part, `Step.initZeroSplit` an array). -/
theorem vol_zero_not_silent (E : EnvSpec) (log : List Event) (a : Act) (k : Cont) (s : State) :
    ¬ Step L E log (.stmt .null (.initRest 0 arrTy [.zero #[.element 1]] k) a [] (mem 8 fun _ => .undef)) none s := by
  intro h
  cases h with
  | @initString _ _ _ i _ _ _ _ _ _ _ _ _ _ _ _ _ hs => rcases i with _ | _ | _ | i <;> simp at hs
  | @initStoreBF _ _ _ i _ _ _ _ _ _ _ _ hs hsub => rcases i with _ | _ | _ | i <;> simp at hs <;>
      first | (cases hs <;> simp [bfSubobject, arrTy] at hsub) | (obtain ⟨rfl, -⟩ := hs; simp [bfSubobject, arrTy] at hsub)
  | @initZeroBF _ _ _ i _ _ _ _ _ _ _ _ hs hsub => rcases i with _ | _ | _ | i <;> simp at hs <;>
      first | (cases hs <;> simp [bfSubobject, arrTy] at hsub) | (obtain ⟨rfl, -⟩ := hs; simp [bfSubobject, arrTy] at hsub)
  | @initStore _ _ _ i _ _ _ _ _ _ _ _ hs => rcases i with _ | i <;> simp at hs
  | @initZero _ _ _ i _ _ _ _ _ _ sty _ _ hs hsub hv =>
    rcases i with _ | i
    · simp at hs; subst hs
      cases hsub.symm.trans (rfl : subobject L.target (L.comps a.unit) arrTy [.element 1] = some (4, vintTy))
      exact absurd hv (by decide)
    · simp at hs
  | @initZeroSplit _ _ _ i _ _ _ _ _ _ sty _ _ hs hsub ht =>
    rcases i with _ | i
    · simp at hs; subst hs
      cases hsub.symm.trans (rfl : subobject L.target (L.comps a.unit) arrTy [.element 1] = some (4, vintTy))
      cases ht
    · simp at hs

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
  have h := Step.initZeroSplit (L := L) (E := E) (log := log) (b := 0) (ty := arrTy) (steps := [.zero #[]]) (i := 0)
    (path := #[]) (k := k) (a := a) (stk := []) (m := m) (off := 0) (sty := arrTy) (q := vintTy) (n := 2)
    rfl rfl rfl rfl
  exact h

/-- **Then `a[0]` is written, then `a[1]`**, each a volatile write of zero
with its event. -/
theorem vol_zero_all_events (E : EnvSpec) (log : List Event) (a : Act) (k : Cont) :
    ∃ m₁ m₂,
      Step L E log (.stmt .null (.initRest 0 arrTy [z0, z1] k) a [] (mem 8 fun _ => .undef))
        (some (.vol true 16 (.mk 32 0))) (.stmt .null (.initRest 0 arrTy [z1] k) a [] m₁) ∧
      Step L E log (.stmt .null (.initRest 0 arrTy [z1] k) a [] m₁)
        (some (.vol true 20 (.mk 32 0))) (.stmt .null (.initRest 0 arrTy [] k) a [] m₂) :=
  ⟨_, _, .initZeroVol (i := 0) (base := 16) (off := 0) rfl rfl rfl (by simp) rfl rfl rfl (by decide) rfl
      (.known rfl rfl rfl) (fun h => by cases h),
    .initZeroVol (i := 0) (base := 16) (off := 4) rfl rfl rfl (by simp) rfl rfl rfl (by decide) rfl
      (.known rfl rfl rfl) (fun h => by cases h)⟩

/-- **And not `a[1]` first:** every step from the split steps takes the
zero step of `a[0]` (C11 6.7.9p19: initialisation occurs in initialiser
list order; `Step.initZeroVol` waits for the volatile steps before it). -/
theorem vol_zero_all_in_order (E : EnvSpec) (log : List Event) (a : Act) (k : Cont) (m : Mem) (l : Option Event)
    (s : State) (h : Step L E log (.stmt .null (.initRest 0 arrTy [z0, z1] k) a [] m) l s) :
    ∃ m', s = .stmt .null (.initRest 0 arrTy [z1] k) a [] m' := by
  cases h with
  | @initString _ _ _ i _ _ _ _ _ _ _ _ _ _ _ _ _ hs => rcases i with _ | _ | _ | i <;> simp [z0, z1] at hs
  | @initStoreBF _ _ _ i _ _ _ _ _ _ _ _ hs hsub => rcases i with _ | _ | _ | i <;> simp at hs <;>
      first | (cases hs <;> simp [bfSubobject, arrTy] at hsub) | (obtain ⟨rfl, -⟩ := hs; simp [bfSubobject, arrTy] at hsub)
  | @initZeroBF _ _ _ i _ _ _ _ _ _ _ _ hs hsub => rcases i with _ | _ | _ | i <;> simp at hs <;>
      first | (cases hs <;> simp [bfSubobject, arrTy] at hsub) | (obtain ⟨rfl, -⟩ := hs; simp [bfSubobject, arrTy] at hsub)
  | @initStore _ _ _ i _ _ _ _ _ _ _ _ hs => rcases i with _ | _ | i <;> simp [z0, z1] at hs
  | @initZero _ _ _ i _ _ _ _ _ _ sty _ _ hs hsub hv =>
    rcases i with _ | _ | i
    · simp [z0] at hs; subst hs
      cases hsub.symm.trans (rfl : subobject L.target (L.comps a.unit) arrTy [.element 0] = some (0, vintTy))
      exact absurd hv (by decide)
    · simp [z1] at hs; subst hs
      cases hsub.symm.trans (rfl : subobject L.target (L.comps a.unit) arrTy [.element 1] = some (4, vintTy))
      exact absurd hv (by decide)
    · simp at hs
  | @initZeroVol _ _ _ i _ _ _ _ _ _ _ _ _ _ _ _ hs _ _ hord =>
    rcases i with _ | _ | i
    · exact ⟨_, rfl⟩
    · have h0 : volStep L.target (L.comps a.unit) arrTy z0 = true := rfl
      exact absurd (.inl h0) (hord z0 (by simp))
    · simp at hs
  | @initZeroSplit _ _ _ i _ _ _ _ _ _ sty _ _ hs hsub ht =>
    rcases i with _ | _ | i
    · simp [z0] at hs; subst hs
      cases hsub.symm.trans (rfl : subobject L.target (L.comps a.unit) arrTy [.element 0] = some (0, vintTy))
      cases ht
    · simp [z1] at hs; subst hs
      cases hsub.symm.trans (rfl : subobject L.target (L.comps a.unit) arrTy [.element 1] = some (4, vintTy))
      cases ht
    · simp at hs

/-! `volatile int a[2] = {1, 2};`: the frontend's steps store `a[0]`, then
`a[1]` (`SemTestsVolatileFrontend.frontend_init_list`). The writes are
made in that order (C11 6.7.9p19), so `a[1]`'s initialiser is not taken
first (for a non-volatile array it may be, `SemTestsR1.init_any_order`). -/

def one : Ast.Expr := .mk (.intConst 1) intTy .rvalue default
def two : Ast.Expr := .mk (.intConst 2) intTy .rvalue default
def s0 : InitStep := .store #[.element 0] one
def s1 : InitStep := .store #[.element 1] two

theorem s01_not_zero (i : Nat) (path : Array SubobjectStep) : [s0, s1][i]? ≠ some (.zero path) := by
  intro h; rcases i with _ | _ | i <;> simp [s0, s1] at h

/-- **`a[0]`'s initialiser is taken first**, and it is the only step. -/
theorem vol_init_list_order (E : EnvSpec) (log : List Event) (b : BlockId) (a : Act) (k : Cont) (m : Mem)
    (l : Option Event) (s : State) (h : Step L E log (.stmt .null (.initRest b arrTy [s0, s1] k) a [] m) l s) :
    s = .expr (.src one) (.init b 0 vintTy) (.initRest b arrTy [s1] k) a [] m := by
  cases h with
  | @initString _ _ _ i _ _ _ _ _ _ _ _ _ _ _ _ _ hs => rcases i with _ | _ | _ | i <;> simp [s0, s1] at hs
  | @initStoreBF _ _ _ i _ _ _ _ _ _ _ _ hs hsub => rcases i with _ | _ | _ | i <;> simp at hs <;>
      first | (cases hs <;> simp [bfSubobject, arrTy] at hsub) | (obtain ⟨rfl, -⟩ := hs; simp [bfSubobject, arrTy] at hsub)
  | @initZeroBF _ _ _ i _ _ _ _ _ _ _ _ hs hsub => rcases i with _ | _ | _ | i <;> simp at hs <;>
      first | (cases hs <;> simp [bfSubobject, arrTy] at hsub) | (obtain ⟨rfl, -⟩ := hs; simp [bfSubobject, arrTy] at hsub)
  | @initStore _ _ _ i _ _ _ _ _ _ _ _ hs hsub _ hord =>
    rcases i with _ | _ | i
    · simp [s0] at hs; obtain ⟨rfl, rfl⟩ := hs
      cases hsub.symm.trans (rfl : subobject L.target (L.comps a.unit) arrTy [.element 0] = some (0, vintTy))
      rfl
    · simp [s1] at hs; obtain ⟨rfl, rfl⟩ := hs
      cases hsub.symm.trans (rfl : subobject L.target (L.comps a.unit) arrTy [.element 1] = some (4, vintTy))
      have h0 : volStep L.target (L.comps a.unit) arrTy s0 = true := rfl
      exact absurd (.inl h0) (hord (.inl rfl) s0 (by simp))
    · simp at hs
  | initZero hs => exact absurd hs (s01_not_zero _ _)
  | initZeroVol hs => exact absurd hs (s01_not_zero _ _)
  | initZeroSplit hs => exact absurd hs (s01_not_zero _ _)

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

/-- **`a[0]` is stored first**: no other step is taken from the three. -/
theorem vol_mixed_first (E : EnvSpec) (log : List Event) (b : BlockId) (a : Act) (k : Cont) (m : Mem)
    (l : Option Event) (s : State) (h : Step L E log (.stmt .null (.initRest b arr3Ty [s0, z1, t2] k) a [] m) l s) :
    s = .expr (.src one) (.init b 0 vintTy) (.initRest b arr3Ty [z1, t2] k) a [] m := by
  have h0 : volStep L.target (L.comps a.unit) arr3Ty s0 = true := rfl
  cases h with
  | @initString _ _ _ i _ _ _ _ _ _ _ _ _ _ _ _ _ hs => rcases i with _ | _ | _ | i <;> simp [s0, z1, t2] at hs
  | @initStoreBF _ _ _ i _ _ _ _ _ _ _ _ hs hsub => rcases i with _ | _ | _ | i <;> simp at hs <;>
      first | (cases hs <;> simp [bfSubobject, arr3Ty] at hsub) | (obtain ⟨rfl, -⟩ := hs; simp [bfSubobject, arrTy] at hsub)
  | @initZeroBF _ _ _ i _ _ _ _ _ _ _ _ hs hsub => rcases i with _ | _ | _ | i <;> simp at hs <;>
      first | (cases hs <;> simp [bfSubobject, arr3Ty] at hsub) | (obtain ⟨rfl, -⟩ := hs; simp [bfSubobject, arrTy] at hsub)
  | @initStore _ _ _ i _ _ _ _ _ _ _ _ hs hsub _ hord =>
    rcases i with _ | _ | _ | i
    · simp [s0] at hs; obtain ⟨rfl, rfl⟩ := hs
      cases hsub.symm.trans (rfl : subobject L.target (L.comps a.unit) arr3Ty [.element 0] = some (0, vintTy))
      rfl
    · simp [z1] at hs
    · simp [t2] at hs; obtain ⟨rfl, rfl⟩ := hs
      cases hsub.symm.trans (rfl : subobject L.target (L.comps a.unit) arr3Ty [.element 2] = some (8, vintTy))
      exact absurd (.inl h0) (hord (.inl rfl) s0 (by simp))
    · simp at hs
  | @initZero _ _ _ i _ _ _ _ _ _ sty _ _ hs hsub hv =>
    rcases i with _ | _ | _ | i
    · simp [s0] at hs
    · simp [z1] at hs; subst hs
      cases hsub.symm.trans (rfl : subobject L.target (L.comps a.unit) arr3Ty [.element 1] = some (4, vintTy))
      exact absurd hv (by decide)
    · simp [t2] at hs
    · simp at hs
  | @initZeroVol _ _ _ i _ _ _ _ _ _ _ _ _ _ _ _ hs _ _ hord =>
    rcases i with _ | _ | _ | i
    · simp [s0] at hs
    · exact absurd (.inl h0) (hord s0 (by simp))
    · simp [t2] at hs
    · simp at hs
  | @initZeroSplit _ _ _ i _ _ _ _ _ _ sty _ _ hs hsub ht =>
    rcases i with _ | _ | _ | i
    · simp [s0] at hs
    · simp [z1] at hs; subst hs
      cases hsub.symm.trans (rfl : subobject L.target (L.comps a.unit) arr3Ty [.element 1] = some (4, vintTy))
      cases ht
    · simp [t2] at hs
    · simp at hs

/-- **Then `a[1]` is zeroed, a volatile write with its event at 20,** and
that is the only step: `a[2]`'s store waits for it. -/
theorem vol_mixed_zero (E : EnvSpec) (log : List Event) (a : Act) (k : Cont) :
    ∃ m', Step L E log (.stmt .null (.initRest 0 arr3Ty [z1, t2] k) a [] (mem 12 fun _ => .undef))
      (some (.vol true 20 (.mk 32 0))) (.stmt .null (.initRest 0 arr3Ty [t2] k) a [] m') :=
  ⟨_, .initZeroVol (i := 0) (base := 16) (off := 4) rfl rfl rfl (by simp) rfl rfl rfl (by decide) rfl
    (.known rfl rfl rfl) (fun h => by cases h)⟩

theorem vol_mixed_zero_first (E : EnvSpec) (log : List Event) (b : BlockId) (a : Act) (k : Cont) (m : Mem)
    (l : Option Event) (s : State) (h : Step L E log (.stmt .null (.initRest b arr3Ty [z1, t2] k) a [] m) l s) :
    ∃ m', s = .stmt .null (.initRest b arr3Ty [t2] k) a [] m' := by
  have h1 : volStep L.target (L.comps a.unit) arr3Ty z1 = true := rfl
  cases h with
  | @initString _ _ _ i _ _ _ _ _ _ _ _ _ _ _ _ _ hs => rcases i with _ | _ | _ | i <;> simp [z1, t2] at hs
  | @initStoreBF _ _ _ i _ _ _ _ _ _ _ _ hs hsub => rcases i with _ | _ | _ | i <;> simp at hs <;>
      first | (cases hs <;> simp [bfSubobject, arr3Ty] at hsub) | (obtain ⟨rfl, -⟩ := hs; simp [bfSubobject, arrTy] at hsub)
  | @initZeroBF _ _ _ i _ _ _ _ _ _ _ _ hs hsub => rcases i with _ | _ | _ | i <;> simp at hs <;>
      first | (cases hs <;> simp [bfSubobject, arr3Ty] at hsub) | (obtain ⟨rfl, -⟩ := hs; simp [bfSubobject, arrTy] at hsub)
  | @initStore _ _ _ i _ _ _ _ _ _ _ _ hs hsub _ hord =>
    rcases i with _ | _ | i
    · simp [z1] at hs
    · simp [t2] at hs; obtain ⟨rfl, rfl⟩ := hs
      cases hsub.symm.trans (rfl : subobject L.target (L.comps a.unit) arr3Ty [.element 2] = some (8, vintTy))
      exact absurd (.inl h1) (hord (.inl rfl) z1 (by simp))
    · simp at hs
  | @initZero _ _ _ i _ _ _ _ _ _ sty _ _ hs hsub hv =>
    rcases i with _ | _ | i
    · simp [z1] at hs; subst hs
      cases hsub.symm.trans (rfl : subobject L.target (L.comps a.unit) arr3Ty [.element 1] = some (4, vintTy))
      exact absurd hv (by decide)
    · simp [t2] at hs
    · simp at hs
  | @initZeroVol _ _ _ i _ _ _ _ _ _ _ _ _ _ _ _ hs _ _ hord =>
    rcases i with _ | _ | i
    · exact ⟨_, rfl⟩
    · simp [t2] at hs
    · simp at hs
  | @initZeroSplit _ _ _ i _ _ _ _ _ _ sty _ _ hs hsub ht =>
    rcases i with _ | _ | i
    · simp [z1] at hs; subst hs
      cases hsub.symm.trans (rfl : subobject L.target (L.comps a.unit) arr3Ty [.element 1] = some (4, vintTy))
      cases ht
    · simp [t2] at hs
    · simp at hs

/-! ### Volatile parameters -/

def pInt : Param := { var := { name := "a", type := intTy, align := 4, loc := default }, incoming := intTy }
def pVol : Param := { var := { name := "b", type := vintTy, align := 4, loc := default }, incoming := intTy }
def bodyV : FunctionBody := { params := #[pInt, pVol], locals := #[], body := .block #[] #[] }

/-- **A function with a volatile parameter first initialises it,** with
the value its binding stored, read through a non-volatile lvalue (no
event): `void f(int a, volatile int b)` runs `b = b` as an initialisation
(`Step.initVol`, a volatile write), then its body. -/
theorem vol_param_entry : hasVolParam bodyV = true ∧
    volEntry bodyV = .block #[] #[.init "b" #[.store #[] (paramRead pVol)], bodyV.body] ∧
    paramRead pVol = .mk (.conv .lvalue (.mk (.var (.local "b")) intTy .lvalue default) false false) intTy .rvalue default :=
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
        (.expr (.op (.conv .lvalue readB false false) intTy [.src readB]) (.init 1 0 vintTy) (.initRest 1 vintTy [] bodyEnd)
          a₁ [] m₁) ∧
      Step L E log (.expr (.op (.conv .lvalue readB false false) intTy [.src readB]) (.init 1 0 vintTy)
          (.initRest 1 vintTy [] bodyEnd) a₁ [] m₁) none
        (.expr (.op (.conv .lvalue readB false false) intTy [.loc (.blk 1 0) []]) (.init 1 0 vintTy)
          (.initRest 1 vintTy [] bodyEnd) a₁ [] m₁) ∧
      Step L E log (.expr (.op (.conv .lvalue readB false false) intTy [.loc (.blk 1 0) []]) (.init 1 0 vintTy)
          (.initRest 1 vintTy [] bodyEnd) a₁ [] m₁) none
        (.expr (.val (.int 7) [⟨false, 1, 0, 4, false, false, false⟩]) (.init 1 0 vintTy) (.initRest 1 vintTy [] bodyEnd) a₁ [] m₁) ∧
      Step L E log (.expr (.val (.int 7) [⟨false, 1, 0, 4, false, false, false⟩]) (.init 1 0 vintTy) (.initRest 1 vintTy [] bodyEnd)
          a₁ [] m₁) (some (.vol true 32 (.mk 32 7)))
        (.stmt .null (.initRest 1 vintTy [] bodyEnd) a₁ [] m₂) ∧
      Step L E log (.stmt .null (.initRest 1 vintTy [] bodyEnd) a₁ [] m₂) none (.stmt .null bodyEnd a₁ [] m₂) ∧
      Step L E log (.stmt .null bodyEnd a₁ [] m₂) none
        (.stmt bodyV.body (.seq [] (.endBlock [] (.endBlock [0, 1] .stop))) a₁ [] m₂) := by
  refine ⟨_, _, _, .cons rfl rfl ⟨pl2, ?c1⟩ (.mk (.blk rfl rfl rfl (by decide) ?al1) rfl rfl)
      (.cons rfl rfl ⟨pl2, ?c2⟩ (.mk (.blk rfl rfl rfl (by decide) ?al2) rfl rfl) .nil),
    fun bk h => by injection h with h; subst h; rfl, .block .nil, .nullSeq, .initS (b := 1) (lv := pVol.var) rfl rfl (.inl rfl),
    .initStore (i := 0) rfl rfl (fun _ h => nomatch h) (fun _ _ h => by simp at h) (fun _ h => by simp at h),
    .exprStep (noConflict_le1 _ (by decide)) (.of_plug (by rfl) .here)
      (.unfold (n := .conv .lvalue readB false false) (ty := intTy) (cat := .rvalue) (loc := default) rfl),
    .exprStep (noConflict_le1 _ (by decide)) (.of_plug (by rfl) (.kid (i := 0) rfl .here)) (.localVar rfl),
    .exprStep (noConflict_le1 _ (by decide)) (.of_plug (by rfl) .here)
      (.load (c := .int 4 true) (al := 4) (b := 1) (off := 0) rfl rfl
        (.mk (.blk rfl rfl rfl (by decide) ?al3) rfl (.int (ints := [7, 0, 0, 0]) (exposeInts _ [7, 0, 0, 0]) rfl)) (by simp [WriteClash])),
    .initVol (c := .int 4 true) (al := 4) (base := 32) rfl rfl (.mk (.blk rfl rfl rfl (by decide) ?al4) rfl rfl)
      (.fresh rfl rfl rfl ⟨by decide, by decide, by decide, ?disj, pl2, ?c3, rfl⟩) (.int rfl),
    .initNil, .nullSeq⟩
  case al1 => intro pl hc; exact (hc.1 0 _ rfl).1
  case al2 => intro pl hc; exact (hc.1 1 _ rfl).1
  case al3 => intro pl hc; exact (hc.1 1 _ rfl).1
  case al4 => intro pl hc; exact (hc.1 1 _ rfl).1
  case disj =>
    intro b' bk' a' hne hb ha _
    by_cases h0 : b' = 0
    · subst h0; injection hb with hb; subst hb; cases ha
    · simp [Mem.update, Mem.alloc, Mem.empty, Mem.commit, h0, hne] at hb
  all_goals
    refine consistent2 (fun b bk h => ?_) (by decide) rfl
    by_cases h0 : b = 0
    · subst h0; cases h; exact ⟨by decide, by decide, by decide, by decide, by decide, fun a ha => by cases ha⟩
    · by_cases h1 : b = 1
      · subst h1
        cases h <;> exact ⟨by decide, by decide, by decide, by decide, by decide, fun a ha => by cases ha⟩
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
  refine ⟨_, _, .cons rfl rfl ⟨pl2, ?c1⟩ (.mk (.blk rfl rfl rfl (by decide) ?al1) rfl rfl) .nil,
    fun bk h => by injection h with h; subst h; rfl⟩
  case al1 => intro pl hc; exact (hc.1 0 _ rfl).1
  refine consistent2 (fun b bk h => ?_) (by decide) rfl
  by_cases h0 : b = 0
  · subst h0; cases h; exact ⟨by decide, by decide, by decide, by decide, by decide, fun a ha => by cases ha⟩
  · simp [Mem.alloc, Mem.empty, Mem.update, h0] at h

/-- `x` of `int g(x) float x; ...`: declared `float`, passed a `double`
(6.5.2.2p6). -/
def pKnrFlt : Param := { var := { name := "x", type := fltTy, align := 4, loc := default }, incoming := dblTy }
/-- `16777217.0`, 2^24 + 1, which `float` cannot represent. -/
def d2p24p1 : BitVec 64 := 0x4170000010000000

/-- Binding `x` of `int g(x) float x; ...` to a `double` `a` stores any
`float` `r` that `(float)a` may give (`BindParams.consFlt`), byte by byte. -/
theorem knr_float_bind_of (u : Nat) (d : FunctionDecl) (body : FunctionBody) (a : BitVec 64) (r : BitVec 32)
    (hr : X86Float.C.Double.ToFloatPermitted a r) :
    ∃ a₁ m₁, BindParams L (Act.start u d body) Mem.empty [pKnrFlt] [.f64 a] a₁ m₁ [0] ∧
      ∀ bk, m₁.blocks 0 = some bk → Mem.getBytes bk 0 4 = (bytesOfInt 4 r.toNat).map .int := by
  refine ⟨_, _, .consFlt (fk₁ := .double) (fk₂ := .float) (v' := .f32 r) rfl rfl ⟨pl2, ?c1⟩ rfl rfl
    (by decide) rfl rfl (.f64f32 hr) (.mk (.blk rfl rfl rfl (by decide) ?al1) rfl rfl) .nil,
    fun bk h => by injection h with h; subst h; rfl⟩
  case al1 => intro pl hc; exact (hc.1 0 _ rfl).1
  refine consistent2 (fun b bk h => ?_) (by decide) rfl
  by_cases h0 : b = 0
  · subst h0; cases h; exact ⟨by decide, by decide, by decide, by decide, by decide, fun a ha => by cases ha⟩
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
def LK : Linked := { target := T, units := [unitK] }
/-- `g`'s block, shared with the environment, at 64. -/
def gBlk : Block :=
  { size := 1, align := 1, contents := fun _ => .int 0, alive := true, addr := some 64, exposed := true, born := 0,
    died := none, shared := true, kind := .function (some 0) "g", owner := .unit }
def mK : Mem := { blocks := fun b => if b = 0 then some gBlk else none, next := 1, clock := 1, vaSlots := fun _ _ => none, vaLive := fun _ _ => false }
def plK : BlockId → Nat := fun b => if b = 1 then 128 else 64

/-- **Entering `g` with the `double` `16777217.0` binds `x` to
`16777216.0f`** (block 1, after `g`'s block). -/
theorem knr_float_bind_linked :
    ∃ a₁ m₁, BindParams LK (Act.start 0 knrDecl knrBody) mK [pKnrFlt] [.f64 d2p24p1] a₁ m₁ [1] ∧
      ∀ bk, m₁.blocks 1 = some bk → Mem.getBytes bk 0 4 = ([0, 0, 0x80, 0x4B] : List (BitVec 8)).map .int := by
  refine ⟨_, _, .consFlt (fk₁ := .double) (fk₂ := .float) (v' := .f32 0x4B800000) rfl rfl ⟨plK, ?c1⟩ rfl rfl
    (by decide) rfl rfl (.f64f32 (by decide +kernel)) (.mk (.blk rfl rfl rfl (by decide) ?al1) rfl rfl) .nil,
    fun bk h => by injection h with h; subst h; rfl⟩
  case al1 => intro pl hc; exact (hc.1 1 _ rfl).1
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
    ∃ a₁ m₁, Step LK EnvSpec.any log (.wait [] mK) (some (.callIn 64 [.sse 64 d2p24p1] []))
        (.stmt knrBody.body (.endBlock [1] .stop) a₁ (recordEv [] (.callIn 64 [.sse 64 d2p24p1] [])) m₁) ∧
      ∀ bk, m₁.blocks 1 = some bk → Mem.getBytes bk 0 4 = ([0, 0, 0x80, 0x4B] : List (BitVec 8)).map .int := by
  obtain ⟨a₁, m₁, hb, hm⟩ := knr_float_bind_linked
  refine ⟨a₁, m₁, .callIn trivial ⟨0, _, "g", rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ .nil ?_ rfl hb, hm⟩
  show OfAbiList LK.target (LK.comps 0) mK [.float .double] _ _ _
  exact .cons (.f64 rfl) .nil

/-- **The same callback has no step to undefined behaviour**: its one
target is `g`, the environment makes no operations, the SSE `double` is
read as `16777217.0`, and that binding exists (`knr_float_bind_linked`),
so `Step.callInUB`'s last premise fails. A spurious `.wrong` here would
excuse any target behaviour after a valid callback. -/
theorem knr_float_callIn_linked_no_ub (log : List Event) :
    ¬ Step LK EnvSpec.any log (.wait [] mK) (some (.callIn 64 [.sse 64 d2p24p1] [])) .wrong := by
  intro h
  cases h with
  | callInUB _ ht hops hv _ _ hno =>
    obtain ⟨b, blk, f, hb, -, -, ha, hk, hd, -⟩ := ht
    by_cases h0 : b = 0
    · subst h0
      simp only [mK, ite_true, Option.some.injEq] at hb
      subst hb
      cases hk
      cases hd
      cases hops
      cases hv with
      | cons h₁ h₂ =>
        cases h₂
        cases h₁
        obtain ⟨a₁, m₁, hb', -⟩ := knr_float_bind_linked
        exact hno ⟨a₁, m₁, [1], hb'⟩
    · simp [mK, h0] at hb

/-- **A call of `g` from the units with the `double` `16777217.0`
enters its body** (`CallStep.internal`), `x` holding `16777216.0f`:
through `g`'s own type, a call without a prototype (C17 6.5.2.2p6), and
through the compatible prototype `int (double)` (6.5.2.2p7). -/
theorem knr_float_internal_linked (E : EnvSpec) (log : List Event) {e c k a stk fn args fty ty kids e' fps}
    (hu : a.unit = 0) (hfty : fty = knrTy ∨ fty = protoTy)
    (hp : Plug e (.op (.call fn args fty) ty kids) (.hole fps.flatten) e')
    (hv : valsOf kids = some ([.ptr (.blk 0 0), .f64 d2p24p1], fps)) (hnc : NoConflict fps)
    (hargs : args.toList.map (·.ty.ty) = [.float .double]) :
    ∃ a₁ m₁, CallStep LK E log e c k a stk mK none
        (.stmt knrBody.body (.endBlock [1] .stop) a₁ (.internal e' c k a :: stk) m₁) ∧
      ∀ bk, m₁.blocks 1 = some bk → Mem.getBytes bk 0 4 = ([0, 0, 0x80, 0x4B] : List (BitVec 8)).map .int := by
  obtain ⟨a₁, m₁, hb, hm⟩ := knr_float_bind_linked
  have hc : LK.CompatTy 0 0 (.function knrTy) (.function fty) := by
    rcases hfty with rfl | rfl <;> exact Linked.compatBy_none (by decide)
  have hd : LK.CompatTy 0 0 (.float .double) (.float .double) := Linked.compatBy_none (by decide)
  refine ⟨a₁, m₁, .internal (u := 0) (sym := "g") (d := knrDecl) (body := knrBody) hp hv hnc rfl rfl rfl rfl rfl rfl
    (by rw [hu]; exact hc) ?_ ?_ rfl hb, hm⟩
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
  case internalVa =>
    have hb := ‹BindParams _ _ _ _ _ _ _ _›
    dsimp only
    rw [bindParams_body hb]
    dsimp only [Act.start]
    cases hasVolParam _ <;> simp

/-- **So does a callback** (`Step.callInVol`). -/
theorem callIn_vol_param_entry {L' : Linked} {E : EnvSpec} {log stk m f args ops s k' a' stk' m'}
    (h : Step L' E log (.wait stk m) (some (.callIn f args ops)) (.stmt s k' a' stk' m')) :
    (hasVolParam a'.body = false ∧ s = a'.body.body) ∨ (hasVolParam a'.body = true ∧ s = volEntry a'.body) := by
  cases h
  case callIn => have hv := ‹hasVolParam _ = _›; have hb := ‹BindParams _ _ _ _ _ _ _ _›; exact .inl ⟨by rw [bindParams_body hb]; exact hv, by rw [bindParams_body hb]; rfl⟩
  case callInVol => have hv := ‹hasVolParam _ = _›; have hb := ‹BindParams _ _ _ _ _ _ _ _›; exact .inr ⟨by rw [bindParams_body hb]; exact hv, by rw [bindParams_body hb]; rfl⟩

end VerifiedCC.C.SemTestsVolatile
