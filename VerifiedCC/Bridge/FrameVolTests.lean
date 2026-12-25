/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Bridge.FlatTests
import VerifiedCC.C.VolChecks

/-!
# Tests: the live frames' volatile slot bytes in the flat machine

The third volatile flip (docs/design/VOLATILE.md): a slot whose declared
type has a volatile bit puts its volatile bytes in the bytes an ordinary
access may not touch (`Cfg.ordReserved`, through `Cfg.volAllB` and
`Cfg.FAct.volSlotB`), for the running activation and for a suspended
one (`Cfg.stackVolB`); an atomic access to them hits (`Cfg.FAct.atomHit`);
and the entry read of a volatile parameter (`IR.Instr.isEntryLoad`)
stays defined, checked against the static volatile bytes alone
(`Cfg.entryReserved`).

`vAct` is `fActD` (`Bridge/FlatTests.lean`: frame `[0x1FF20, 0x1FF40)`,
slot 0 at offset 12, so at `[0x1FF34, 0x1FF38)`) running `vFun`, whose
slot 0 is a `volatile int`; `fActD` itself runs `fFun`, whose slot 0 is
a plain `int`, whose bytes are no volatile byte, which `decide` shows
(the computable test `Bridge.mayVolB` fails on it).
-/

namespace VerifiedCC.Bridge.FrameVolTests

open VerifiedCC.IR VerifiedCC.IR.Cfg VerifiedCC.Bridge VerifiedCC.Bridge.Flat VerifiedCC.Bridge.FlatTests

/-- `volatile int`. -/
def volIntQT : LeanCFrontend.Ast.QualType := .mk (.int .int) { volatile := true } none

/-- `fFun` with its slot 0 a `volatile int`. -/
def vFun : Func := { fFun with slots := [{ slot0 with type := volIntQT }] }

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

/-- **`vAct`'s volatile slot bytes are slot 0's four bytes.** -/
theorem vAct_volSlotB (x : Nat) : vAct.volSlotB x = decide (0x1FF34 ≤ x ∧ x < 0x1FF38) := by
  apply Bool.eq_iff_iff.2
  simp only [decide_eq_true_eq]
  unfold FAct.volSlotB
  rw [slotVolB_iff]
  constructor
  · rintro ⟨d, hd, o, ho, h1, h2, -⟩
    simp only [vAct, vFun, List.mem_singleton] at hd
    subst hd
    simp only [vAct, fActD, frame32] at ho h1 h2
    simp at ho
    obtain ⟨-, rfl⟩ := ho
    simp only [slot0] at h2
    omega
  · intro h
    refine ⟨{ slot0 with type := volIntQT }, List.mem_singleton_self _, 12, rfl, by simp [vAct, fActD]; omega,
      by simp [vAct, fActD, slot0]; omega, 0, ?_⟩
    simp only [vAct, fActD]
    exact vint_volatileAt _ (by omega)

def ldP : Instr := .load (ti 0) (.slot 0) 4 .plain
def ldE : Instr := .load (ti 0) (.slot 0) 4 .entry
def aldI : Instr := .aload (ti 0) (.slot 0) 4 .seqCst .char

theorem vAct_ordReserved :
    ordReserved FL1 vAct [] = fun x => accReserved FL1 vAct [] x || FL1.volB x || decide (0x1FF34 ≤ x ∧ x < 0x1FF38) := by
  funext x
  simp only [ordReserved, volAllB, frameVolB, stackVolB, vAct_volSlotB, Bool.or_false, Bool.or_assoc]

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

/-- **The entry read of a volatile parameter stays defined**: an entry
load of the same volatile slot reads it (`Cfg.entryReserved`). -/
theorem vslot_entry_load_defined :
    (vAct.instr FL1 (instrReserved FL1 vAct [] ldE) (fun _ => false) m1 ldE).isSome = true := by
  rw [instrReserved_of_entry rfl]
  decide

/-- **An atomic load of a volatile slot hits** (`Cfg.FAct.atomHit`), and
one of the plain slot does not. -/
theorem vslot_atomHit : vAct.atomHit FL1 [] aldI = true ∧ fActD.atomHit FL1 [] aldI = false := by
  refine ⟨?_, by decide⟩
  have e : volAllB FL1 vAct [] = fun x => FL1.volB x || decide (0x1FF34 ≤ x ∧ x < 0x1FF38) := by
    funext x; simp only [volAllB, frameVolB, stackVolB, vAct_volSlotB, Bool.or_false]
  simp only [FAct.atomHit, aldI]
  rw [e]
  decide

/-- **A suspended frame's volatile slot bytes are reserved too**: a
callee of `vAct` may not access them ordinarily (`Cfg.stackVolB`). -/
theorem vslot_suspended_reserved :
    ordReserved FL1 fActD [.internal vAct none [] fTerm] 0x1FF34 = true ∧
      ordReserved FL1 fActD [.internal fActD none [] fTerm] 0x1FF34 = false := by
  refine ⟨?_, by decide⟩
  simp [ordReserved, volAllB, frameVolB, stackVolB, vAct_volSlotB]

end VerifiedCC.Bridge.FrameVolTests
