/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Bridge.FlatTests
import VerifiedCC.C.VolChecks
import VerifiedCC.C.SemTestsVolBits

/-!
# Tests: the live frames' volatile slot bytes in the flat machine

The third volatile flip (docs/design/VOLATILE.md): a slot whose declared
type has a volatile bit puts its volatile bytes, exactly those bytes, in
the bytes an ordinary access may not touch (`Cfg.ordReserved`, through
`Cfg.volAllB` and `Cfg.FAct.volSlotB`), for the running activation and
for a suspended one, internal or pending (`Cfg.stackVolB`); an atomic
access to them hits (`Cfg.FAct.atomHit`) and makes its event, or goes
wrong; and an entry load (`IR.Instr.isEntryLoad`) is checked against
`Cfg.entryReserved`: the reserved bytes (`Cfg.accReserved`) and the
static volatile bytes, not the frames'.

`vAct` is `fActD` (`Bridge/FlatTests.lean`: frame `[0x1FF20, 0x1FF40)`,
slot 0 at offset 12, so at `[0x1FF34, 0x1FF38)`) running `vFun`, whose
slot 0 is a `volatile int`; `fActD` itself runs `fFun`, whose slot 0 is
a plain `int`, whose bytes are no volatile byte, which `decide` shows
(the computable test `Bridge.mayVolB` fails on it).
-/

namespace VerifiedCC.Bridge.FrameVolTests

open VerifiedCC.IR VerifiedCC.IR.Cfg VerifiedCC.Bridge VerifiedCC.Bridge.Flat VerifiedCC.Bridge.FlatTests

/-! ### A `volatile int` slot -/

/-- `volatile int`. -/
def volIntQT : LeanCFrontend.Ast.QualType := .mk (.int .int) { volatile := true } none

def vSlot : SlotDecl := { slot0 with type := volIntQT }

/-- `fFun` with its slot 0 a `volatile int`. -/
def vFun : Func := { fFun with slots := [vSlot] }

def vAct : FAct := { fActD with fn := vFun }

/-- A block of slot 0's declared type and size. -/
def vBlk : C.Block :=
  { size := 4, align := 4, contents := fun _ => .undef, alive := true, addr := none, exposed := false, born := 0,
    died := none, kind := .object true, owner := .unit, ty := vFun.tables.declTy 0 volIntQT }

/-- Every byte of a `volatile int` has a volatile bit. -/
theorem vint_volatileAt : ∀ j, j < 4 → C.VolatileAt .empty (slotObjTy vFun.tables 0 volIntQT) 4 j 0 := by
  have hall : ∀ j, j < 4 → vBlk.volAtB j 0 = true := by decide +kernel
  intro j hj
  exact (C.Block.volatileAt_of_volAtB (hall j hj)).2

/-- The volatile slot bytes of a frame with one slot. -/
theorem slotVolB_single {tb : ObjTables} {u : Nat} {d : SlotDecl} {fl : FrameLayout} {base o : Nat}
    (ho : fl.slotOff d.id = some o) (x : Nat) :
    slotVolB tb u [d] fl base x =
      (decide (base - o ≤ x ∧ x < base - o + d.size) && volByteB (slotObjTy tb u d.type) d.size (x - (base - o))) := by
  simp [slotVolB, ho]

/-- **An activation of `vFun` has slot 0's four bytes as its volatile slot
bytes**, wherever its frame is. -/
theorem vFun_volSlotB {a : FAct} (hf : a.fn = vFun) (hu : a.unit = 0) {o : Nat} (ho : a.fl.slotOff 0 = some o)
    (x : Nat) : a.volSlotB x = decide (a.base - o ≤ x ∧ x < a.base - o + 4) := by
  unfold FAct.volSlotB
  rw [hf, hu]
  rw [show vFun.slots = [vSlot] from rfl, slotVolB_single (d := vSlot) ho]
  show (decide (a.base - o ≤ x ∧ x < a.base - o + 4) && volByteB (slotObjTy vFun.tables 0 volIntQT) 4 (x - (a.base - o)))
    = _
  by_cases h : a.base - o ≤ x ∧ x < a.base - o + 4
  · rw [decide_eq_true h, Bool.true_and]
    exact volByteB_iff.2 ⟨0, vint_volatileAt _ (by omega)⟩
  · rw [decide_eq_false h, Bool.false_and]

theorem vAct_volSlotB (x : Nat) : vAct.volSlotB x = decide (0x1FF34 ≤ x ∧ x < 0x1FF38) :=
  vFun_volSlotB (a := vAct) rfl rfl (o := 12) rfl x

def ldP : Instr := .load (ti 0) (.slot 0) 4 .plain
def ldE : Instr := .load (ti 0) (.slot 0) 4 .entry
def aldI : Instr := .aload (ti 0) (.slot 0) 4 .seqCst .char
def astI : Instr := .astore (.slot 0) (Expr.const (w := .b32) (s := true) 0x12345678) 4 .seqCst
def armI : Instr := .armw .add (ti 0) (.slot 0) (Expr.const (w := .b32) (s := true) 1) 4 .seqCst .char

theorem vAct_volAllB :
    volAllB FL1 vAct [] = fun x => FL1.volB x || decide (0x1FF34 ≤ x ∧ x < 0x1FF38) := by
  funext x; simp only [volAllB, frameVolB, stackVolB, vAct_volSlotB, Bool.or_false]

theorem vAct_ordReserved :
    ordReserved FL1 vAct [] = fun x => accReserved FL1 vAct [] x || (FL1.volB x || decide (0x1FF34 ≤ x ∧ x < 0x1FF38)) := by
  funext x; simp only [ordReserved, vAct_volAllB]

/-! ### Ordinary accesses -/

/-- **An ordinary load of a volatile slot is undefined in the flat
machine**: it steps to `.wrong`, though the same load of the plain slot
is defined. -/
theorem vslot_plain_load_wrong :
    vAct.instr FL1 (instrReserved FL1 vAct [] ldP) (fun _ => false) m1 ldP = none ∧
      (fActD.instr FL1 (instrReserved FL1 fActD [] ldP) (fun _ => false) m1 ldP).isSome = true ∧
      (flatLTS [unit1] FL1).step (.run vAct [.op ldP] fTerm [] m1) none .wrong := by
  have h : vAct.instr FL1 (instrReserved FL1 vAct [] ldP) (fun _ => false) m1 ldP = none := by
    rw [instrReserved_of_not_entry rfl, vAct_ordReserved]; decide
  refine ⟨h, by decide, ?_⟩
  exact .instrWrong (fun _ _ _ _ e => by cases e) rfl rfl (by rw [← h]; rfl)

def stI : Instr := .store (.slot 0) (Expr.const (w := .b32) (s := true) 0x12345678) 4
def initI : Instr := .init (.slot 0) (Expr.const (w := .b32) (s := true) 0x12345678) 4
/-- A copy into the slot, from `0x1FF10`, and one out of it, to `0x1FF10`. -/
def cpInI : Instr := .copy (.slot 0) (Expr.temp ⟨1⟩) 4 []
def cpOutI : Instr := .copy (Expr.temp ⟨1⟩) (.slot 0) 4 []
def vstI : Instr := .vstore (.slot 0) (Expr.const (w := .b32) (s := true) 0x12345678) 4

def vActP (x : BitVec 64) : FAct := { vAct with temps := vAct.temps.set (⟨1⟩ : Temp .ptr) x }
def fActP (x : BitVec 64) : FAct := { fActD with temps := fActD.temps.set (⟨1⟩ : Temp .ptr) x }

theorem vActP_ordReserved (y : BitVec 64) :
    ordReserved FL1 (vActP y) [] =
      fun x => accReserved FL1 (vActP y) [] x || (FL1.volB x || decide (0x1FF34 ≤ x ∧ x < 0x1FF38)) := by
  funext x
  simp only [ordReserved, volAllB, frameVolB, stackVolB, vFun_volSlotB (a := vActP y) rfl rfl (o := 12) rfl,
    Bool.or_false]
  rfl

/-- **Ordinary stores, initialisations and copies through either operand
of a volatile slot are undefined**, and defined on the plain slot; a
volatile store to the volatile slot makes its event. -/
theorem vslot_ordinary_writes_wrong :
    vAct.instr FL1 (instrReserved FL1 vAct [] stI) (fun _ => false) m1 stI = none ∧
      vAct.instr FL1 (instrReserved FL1 vAct [] initI) (fun _ => false) m1 initI = none ∧
      (vActP 0x1FF10).instr FL1 (instrReserved FL1 (vActP 0x1FF10) [] cpInI) (fun _ => false) m1 cpInI = none ∧
      (vActP 0x1FF10).instr FL1 (instrReserved FL1 (vActP 0x1FF10) [] cpOutI) (fun _ => false) m1 cpOutI = none ∧
      (fActD.instr FL1 (instrReserved FL1 fActD [] stI) (fun _ => false) m1 stI).isSome = true ∧
      (fActD.instr FL1 (instrReserved FL1 fActD [] initI) (fun _ => false) m1 initI).isSome = true ∧
      ((fActP 0x1FF10).instr FL1 (instrReserved FL1 (fActP 0x1FF10) [] cpInI) (fun _ => false) m1 cpInI).isSome = true ∧
      ((fActP 0x1FF10).instr FL1 (instrReserved FL1 (fActP 0x1FF10) [] cpOutI) (fun _ => false) m1 cpOutI).isSome = true ∧
      ∃ s, (flatLTS [unit1] FL1).step (.run vAct [.op vstI] fTerm [] m1)
        (some (.vol true 0x1FF34 (.mk 32 0x12345678))) s ∧ s ≠ .wrong := by
  refine ⟨?_, ?_, ?_, ?_, by decide, by decide, by decide, by decide, ⟨_, .vol rfl rfl, nofun⟩⟩
  · rw [instrReserved_of_not_entry rfl, vAct_ordReserved]; decide
  · rw [instrReserved_of_not_entry rfl, vAct_ordReserved]; decide
  · rw [instrReserved_of_not_entry rfl, vActP_ordReserved]; decide
  · rw [instrReserved_of_not_entry rfl, vActP_ordReserved]; decide

/-! ### Entry loads -/

/-- **The entry read stays defined**: an entry load of the same volatile
slot reads it (`Cfg.entryReserved`). -/
theorem vslot_entry_load_defined :
    (vAct.instr FL1 (instrReserved FL1 vAct [] ldE) (fun _ => false) m1 ldE).isSome = true := by
  rw [instrReserved_of_entry rfl]
  decide

def ldEt : Instr := .load (t := .int .b32 false) ⟨2⟩ (Expr.temp ⟨1⟩) 4 .entry

/-- `FL1` with a static volatile range at `0x1FF10`, below `vAct`'s frame. -/
def FLE : FlatLayout := { FL1 with vols := [(0x1FF10, 0x1FF14)] }

/-- **An entry load keeps the other checks**: one of `vAct`'s reserved
return-address bytes (`0x1FF38`) goes wrong, and so does one of a
static volatile range, which is defined with no range. -/
theorem entry_load_checks :
    (vActP 0x1FF38).instr FL1 (instrReserved FL1 (vActP 0x1FF38) [] ldEt) (fun _ => false) m1 ldEt = none ∧
      (vActP 0x1FF10).instr FLE (instrReserved FLE (vActP 0x1FF10) [] ldEt) (fun _ => false) m1 ldEt = none ∧
      ((vActP 0x1FF10).instr FL1 (instrReserved FL1 (vActP 0x1FF10) [] ldEt) (fun _ => false) m1 ldEt).isSome = true := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [instrReserved_of_entry rfl] <;> decide

/-! ### Entry of a volatile parameter, through a call -/

/-- `int vp(volatile int p) { return p; }`: parameter `p` in slot 0, read
by an entry load. -/
def vpFun : Func where
  name := { name := "vp" }
  sig := { params := [.cint], ret := some .cint }
  slots := [vSlot]
  params := [(0, .cint)]
  entry := 0
  blocks := [(0, { params := [], body := [.op ldE], term := fTerm })]

def vpSym : C.Sym := ⟨none, "vp"⟩

def unitVP : Cfg.Unit := { unit1 with funcs := [vpFun, hFun] }

def FLVP : FlatLayout :=
  { FL1 with symAddr := fun s => if s = vpSym then some 0x1040 else FL1.symAddr s,
             frame := fun s => if s = vpSym then some frame32 else FL1.frame s }

def vpCall : Inst :=
  .op (.call (some ⟨.cint, ti 0⟩) (.direct ⟨"vp", false⟩) { params := [.cint], ret := some .cint }
    [⟨.cint, Expr.const (w := .b32) (s := true) 7⟩])

/-- **`h` calls `vp(7)`; `vp`'s entry read of its volatile parameter is a
silent step that reads the bound 7**, though the parameter's slot is
volatile. -/
theorem vparam_entry_read : ∃ a stk m, Sem.Star (flatLTS [unitVP] FLVP) (.run hAct [vpCall] hTerm [] m1) []
    (.run a [] fTerm stk m) ∧ a.temps.get (ti 0) = 7 ∧ a.fn = vpFun := by
  apply Exists.intro; apply Exists.intro; apply Exists.intro
  refine ⟨?_, ?_, ?_⟩
  · refine FlatTests.Star.silent (.call (.internal (gs := [unitVP]) (FL := FLVP) (a := hAct) (s := vpSym) (fl := frame32)
      rfl rfl rfl rfl rfl (by decide) (Nat.zero_le _) .plain rfl rfl)) ?_
    exact FlatTests.Star.silent (.instr rfl) (.refl _)
  all_goals rfl

/-! ### Atomic accesses -/

/-- `m1` with 7 at `0x1FF34`, and `m1` with `0x1FF37` unmapped. -/
def mS : FMem := fun a => if a = 0x1FF34 then some 7 else m1 a
def mU : FMem := fun a => if a = 0x1FF37 then none else m1 a

theorem vAct_atomHit (i : Instr) (hi : i = aldI ∨ i = astI ∨ i = armI) : vAct.atomHit FL1 [] i = true := by
  rcases hi with rfl | rfl | rfl <;> simp only [FAct.atomHit, aldI, astI, armI] <;> rw [vAct_volAllB] <;> decide

/-- **An atomic access to a volatile slot hits** (`Cfg.FAct.atomHit`), and
one of the plain slot does not; a load, a store and a read-modify-write
of it make their events, and one with an unmapped byte goes wrong
(`atomVolWrong`). -/
theorem vslot_atomic :
    fActD.atomHit FL1 [] aldI = false ∧
      (∃ s, (flatLTS [unit1] FL1).step (.run vAct [.op aldI] fTerm [] mS) (some (.vol false 0x1FF34 (.mk 32 7))) s ∧
        s ≠ .wrong) ∧
      (∃ s, (flatLTS [unit1] FL1).step (.run vAct [.op astI] fTerm [] m1)
        (some (.vol true 0x1FF34 (.mk 32 0x12345678))) s ∧ s ≠ .wrong) ∧
      (∃ s, (flatLTS [unit1] FL1).step (.run vAct [.op armI] fTerm [] mS)
        (some (.volRMW 0x1FF34 (.mk 32 7) (.mk 32 8))) s ∧ s ≠ .wrong) ∧
      (flatLTS [unit1] FL1).step (.run vAct [.op aldI] fTerm [] mU) none .wrong :=
  ⟨by decide, ⟨_, .atomVol (vAct_atomHit _ (.inl rfl)) rfl, nofun⟩,
    ⟨_, .atomVol (vAct_atomHit _ (.inr (.inl rfl))) rfl, nofun⟩,
    ⟨_, .atomVol (vAct_atomHit _ (.inr (.inr rfl))) rfl, nofun⟩,
    .atomVolWrong (vAct_atomHit _ (.inl rfl)) rfl⟩

/-! ### Suspended frames -/

def ldPt : Instr := .load (t := .int .b32 false) ⟨2⟩ (Expr.temp ⟨1⟩) 4 .plain

/-- A callee of `vAct` (or `fActD`), with frame `[0x1FF10, 0x1FF20)` below
the caller's stack pointer `0x1FF20`, holding a pointer into the
caller's slot. -/
def cAct (x : BitVec 64) : FAct :=
  { hAct with base := 0x1FF20, callerSp := 0x1FF20, sp := 0x1FF10, temps := hAct.temps.set (⟨1⟩ : Temp .ptr) x }

theorem ordReserved_stk (a : FAct) (ha : ∀ x, a.volSlotB x = false) (d : Option ATemp) (r : List Inst) (t : Term) :
    ordReserved FL1 a [.internal vAct d r t] =
      fun x => accReserved FL1 a [.internal vAct d r t] x || (FL1.volB x || decide (0x1FF34 ≤ x ∧ x < 0x1FF38)) := by
  funext x
  simp only [ordReserved, volAllB, frameVolB, stackVolB, ha, vAct_volSlotB, Bool.false_or, Bool.or_false]

/-- **An internal callee may not access its caller's volatile slot
ordinarily** (`Cfg.stackVolB`): through a pointer into it, the load
goes wrong, and the same load of a plain caller's slot is defined. -/
theorem callee_caller_vslot :
    (cAct 0x1FF34).instr FL1 (instrReserved FL1 (cAct 0x1FF34) [.internal vAct none [] fTerm] ldPt) (fun _ => false)
        m1 ldPt = none ∧
      ((cAct 0x1FF34).instr FL1 (instrReserved FL1 (cAct 0x1FF34) [.internal fActD none [] fTerm] ldPt)
        (fun _ => false) m1 ldPt).isSome = true ∧
      (flatLTS [unit1] FL1).step (.run (cAct 0x1FF34) [.op ldPt] fTerm [.internal vAct none [] fTerm] m1) none .wrong := by
  have h : (cAct 0x1FF34).instr FL1 (instrReserved FL1 (cAct 0x1FF34) [.internal vAct none [] fTerm] ldPt)
      (fun _ => false) m1 ldPt = none := by
    rw [instrReserved_of_not_entry rfl, ordReserved_stk _ (fun _ => rfl)]; decide
  refine ⟨h, by decide, ?_⟩
  exact .instrWrong (fun _ _ _ _ e => by cases e) rfl rfl (by rw [← h]; rfl)

/-- `vFun` (or `fFun`) pending at a call out from the frame
`[0x1FF60, 0x20000)`, with a 128-byte outgoing area, its argument window
`[0x1FF60, 0x1FFE0)`, and slot 0 at offset 16, at `[0x1FFF0, 0x1FFF4)`,
above the window. -/
def pfl : FrameLayout := { size := 0xA0, outArea := 128, slotOff := fun s => if s = 0 then some 16 else none }
def pAct (fn : Func) : FAct := ⟨0, fn, pfl, 0x20000, 0x20000, FTemps.zero, [], 0x1FF60, [], 0⟩
def pStk (fn : Func) : List FFrame := [.pending (pAct fn) none (some .cint) "e" [] fTerm]

/-- A call in of the environment's below it, at `[0x1FF40, 0x1FF50)`,
holding a pointer `x`, with the environment's buffer `h`. -/
def ciAct (x : BitVec 64) (h : Heap) : FAct :=
  { hAct with base := 0x1FF50, callerSp := 0x1FF50, sp := 0x1FF40, temps := hAct.temps.set (⟨1⟩ : Temp .ptr) x, heap := h }

theorem pAct_volSlotB (x : Nat) : (pAct vFun).volSlotB x = decide (0x1FFF0 ≤ x ∧ x < 0x1FFF4) :=
  vFun_volSlotB (a := pAct vFun) rfl rfl (o := 16) rfl x

theorem ordReserved_pstk (a : FAct) (ha : ∀ x, a.volSlotB x = false) :
    ordReserved FL1 a (pStk vFun) =
      fun x => accReserved FL1 a (pStk vFun) x || (FL1.volB x || decide (0x1FFF0 ≤ x ∧ x < 0x1FFF4)) := by
  funext x
  simp only [ordReserved, volAllB, frameVolB, pStk, stackVolB, ha, pAct_volSlotB, Bool.false_or, Bool.or_false]

/-- **A call in under a pending frame may not access the pending frame's
volatile slot ordinarily**, above its argument window, while a plain
slot there is readable; and a buffer the environment announced in the
window is readable, which without the announcement goes wrong. -/
theorem callIn_pending_vslot :
    (ciAct 0x1FFF0 []).instr FL1 (instrReserved FL1 (ciAct 0x1FFF0 []) (pStk vFun) ldPt) (fun _ => false) m1 ldPt
        = none ∧
      ((ciAct 0x1FFF0 []).instr FL1 (instrReserved FL1 (ciAct 0x1FFF0 []) (pStk fFun) ldPt) (fun _ => false)
        m1 ldPt).isSome = true ∧
      ((ciAct 0x1FF80 [(0x1FF80, 0x1FF90)]).instr FL1
        (instrReserved FL1 (ciAct 0x1FF80 [(0x1FF80, 0x1FF90)]) (pStk vFun) ldPt) (fun _ => false) m1 ldPt).isSome
        = true ∧
      (ciAct 0x1FF80 []).instr FL1 (instrReserved FL1 (ciAct 0x1FF80 []) (pStk vFun) ldPt) (fun _ => false) m1 ldPt
        = none := by
  refine ⟨?_, by decide, ?_, ?_⟩ <;> rw [instrReserved_of_not_entry rfl, ordReserved_pstk _ (fun _ => rfl)] <;> decide

/-! ### Exact bytes: a structure with a plain and a volatile member -/

open VerifiedCC.C.SemTestsVolBits in
/-- `struct P { int a; volatile int b; }` (`SemTestsVolBits.comps` 4) and
`union U1 { volatile int v; int i; }` (0), in the tables of `SemTestsVolBits`. -/
def tbP : ObjTables := { comps := comps }

open VerifiedCC.C.SemTestsVolBits in
def sSlot (c : Nat) : SlotDecl := { id := 0, size := 8, align := 4, type := compT c }

/-- `fFun` with slot 0 of composite type `c`, in a frame with slot 0 at
offset 16, so at `[0x1FF30, 0x1FF38)` below base `0x1FF40`. -/
def sFun (c : Nat) : Func := { fFun with slots := [sSlot c], tables := tbP }
def sfl : FrameLayout := { size := 32, outArea := 0, slotOff := fun s => if s = 0 then some 16 else none }
def sAct (c : Nat) (x : BitVec 64) : FAct :=
  ⟨0, sFun c, sfl, 0x1FF40, 0x1FF48, FTemps.zero.set (⟨1⟩ : Temp .ptr) x, [], 0x1FF20, [], 0⟩

def sBlk (c n : Nat) : C.Block :=
  { size := n, align := 4, contents := fun _ => .undef, alive := true, addr := none, exposed := false, born := 0,
    died := none, kind := .object true, owner := .unit, ty := tbP.declTy 0 (sSlot c).type }

open VerifiedCC.C.SemTestsVolBits in
theorem structP_bytes (j : Nat) (hj : j < 8) :
    volByteB (slotObjTy tbP 0 (compT 4)) 8 j = decide (4 ≤ j) := by
  have hpos' : ∀ j, j < 8 → 4 ≤ j → (sBlk 4 8).volAtB j 0 = true := by decide +kernel
  have hpos : ∀ j, 4 ≤ j → j < 8 → (sBlk 4 8).volAtB j 0 = true := fun j h1 h2 => hpos' j h2 h1
  have hneg : ∀ j, j < 4 → ∀ k, k < 8 → (sBlk 4 8).noVolAtB j k = true := by decide +kernel
  by_cases h : 4 ≤ j
  · rw [decide_eq_true h]
    exact volByteB_iff.2 ⟨0, (C.Block.volatileAt_of_volAtB (hpos j h hj)).2⟩
  · rw [decide_eq_false h]
    cases hv : volByteB (slotObjTy tbP 0 (compT 4)) 8 j
    · rfl
    · obtain ⟨k, hk⟩ := volByteB_iff.1 hv
      exact absurd ⟨hj, hk⟩ (C.Block.not_volatileAt_byte (blk := sBlk 4 8) (hneg j (by omega)) k)

open VerifiedCC.C.SemTestsVolBits in
theorem unionU1_bytes (j : Nat) (hj : j < 8) : volByteB (slotObjTy tbP 0 (compT 0)) 8 j = false := by
  have hneg : ∀ j, j < 8 → ∀ k, k < 8 → (sBlk 0 8).noVolAtB j k = true := by decide +kernel
  cases hv : volByteB (slotObjTy tbP 0 (compT 0)) 8 j
  · rfl
  · obtain ⟨k, hk⟩ := volByteB_iff.1 hv
    exact absurd ⟨hj, hk⟩ (C.Block.not_volatileAt_byte (blk := sBlk 0 8) (hneg j hj) k)

/-- **Only the volatile member's bytes are volatile slot bytes**: `b`'s
`[0x1FF34, 0x1FF38)` of `struct P`, not `a`'s; and none of a union whose
other member covers the volatile one's bytes with a plain one
(`C.VolatileAt` needs every covering leaf volatile). -/
theorem sAct_volSlotB (x : BitVec 64) (y : Nat) :
    (sAct 4 x).volSlotB y = decide (0x1FF34 ≤ y ∧ y < 0x1FF38) ∧ (sAct 0 x).volSlotB y = false := by
  unfold FAct.volSlotB
  simp only [sAct, sFun, sfl]
  rw [slotVolB_single (d := sSlot 4) (o := 16) rfl, slotVolB_single (d := sSlot 0) (o := 16) rfl]
  by_cases h : 0x1FF30 ≤ y ∧ y < 0x1FF38
  · have e1 : decide (0x1FF40 - 16 ≤ y ∧ y < 0x1FF40 - 16 + (sSlot 4).size) = true :=
      decide_eq_true (show 0x1FF40 - 16 ≤ y ∧ y < 0x1FF40 - 16 + 8 by omega)
    have e0 : decide (0x1FF40 - 16 ≤ y ∧ y < 0x1FF40 - 16 + (sSlot 0).size) = true :=
      decide_eq_true (show 0x1FF40 - 16 ≤ y ∧ y < 0x1FF40 - 16 + 8 by omega)
    rw [e1, e0, Bool.true_and, Bool.true_and]
    refine ⟨?_, unionU1_bytes _ (by omega)⟩
    rw [show (sSlot 4).type = VerifiedCC.C.SemTestsVolBits.compT 4 from rfl, show (sSlot 4).size = 8 from rfl,
      structP_bytes _ (by omega)]
    simp only [decide_eq_decide]; omega
  · have e1 : decide (0x1FF40 - 16 ≤ y ∧ y < 0x1FF40 - 16 + (sSlot 4).size) = false :=
      decide_eq_false (show ¬ (0x1FF40 - 16 ≤ y ∧ y < 0x1FF40 - 16 + 8) by omega)
    have e0 : decide (0x1FF40 - 16 ≤ y ∧ y < 0x1FF40 - 16 + (sSlot 0).size) = false :=
      decide_eq_false (show ¬ (0x1FF40 - 16 ≤ y ∧ y < 0x1FF40 - 16 + 8) by omega)
    rw [e1, e0, Bool.false_and, Bool.false_and]
    exact ⟨(decide_eq_false (by omega)).symm, rfl⟩

theorem sAct_ordReserved (c : Nat) (x : BitVec 64) (V : Nat → Bool) (hV : ∀ y, (sAct c x).volSlotB y = V y) :
    ordReserved FL1 (sAct c x) [] = fun y => accReserved FL1 (sAct c x) [] y || (FL1.volB y || V y) := by
  funext y; simp only [ordReserved, volAllB, frameVolB, stackVolB, hV, Bool.or_false]

/-- **The ordinary loads of the structure's slot**: `a` is readable, `b`
is not, nor is a span across both; with the union, all are readable. -/
theorem structP_loads :
    ((sAct 4 0x1FF30).instr FL1 (instrReserved FL1 (sAct 4 0x1FF30) [] ldPt) (fun _ => false) m1 ldPt).isSome = true ∧
      (sAct 4 0x1FF34).instr FL1 (instrReserved FL1 (sAct 4 0x1FF34) [] ldPt) (fun _ => false) m1 ldPt = none ∧
      (sAct 4 0x1FF32).instr FL1 (instrReserved FL1 (sAct 4 0x1FF32) [] ldPt) (fun _ => false) m1 ldPt = none ∧
      ((sAct 0 0x1FF34).instr FL1 (instrReserved FL1 (sAct 0 0x1FF34) [] ldPt) (fun _ => false) m1 ldPt).isSome
        = true := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [instrReserved_of_not_entry rfl]
  all_goals first
    | rw [sAct_ordReserved 4 _ _ (fun y => (sAct_volSlotB _ y).1)]; decide
    | rw [sAct_ordReserved 0 _ _ (fun y => (sAct_volSlotB _ y).2)]; decide

end VerifiedCC.Bridge.FrameVolTests
