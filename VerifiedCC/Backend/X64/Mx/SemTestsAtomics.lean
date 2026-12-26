/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Backend.X64.Mx.SemTests
import VerifiedCC.Backend.X64.Emit
import VerifiedCC.Backend.X64.Rules
import VerifiedCC.Backend.X64.Select
import VerifiedCC.Backend.X64.Mx.Rename
import VerifiedCC.Bridge.FrameVolTests

/-!
# Tests: `Mx`'s atomic operations (docs/design/ATOMICS.md, PRs A3-i, A3-ii and A5-1c-iii-b)

Under the sequential semantics an atomic operation is an ordinary
access run by `exec`, silent, unless its access touches a volatile byte
(A5-1c-iii-b: then each form but `aloop` makes the volatile event,
`Step.atomVol`, with the values it reads and writes, or goes wrong; a
hitting `aloop` has no step, see the loop's section below):

* `aload` reads as `mov` from memory, zero-extended at its width;
* `astore` writes as `store`, at every order (the order chooses only the
  code);
* `axchg`, `axadd` and `alock` read the object's `w.bytes` bytes and write the
  new ones in one step, wrapping at the width; `axchg` and `axadd` give
  the old value, read before the destination is written (so a
  destination that is also the source is sound);
* a read-modify-write on a read-only object is undefined, though a load
  of it is defined; any access of a reserved byte is undefined;
* `afence` changes nothing.

`uses` and `defs` give each form's registers, and the renaming keeps the
shape. The code (A3-ii): `aload` is `mov`'s from memory; the others are
`X86Asm.Atomic`'s directives on `[rcx]`: a store's order chooses `mov`
or `xchg`, the read-modify-writes are locked (`xchg` implicitly, a
subtraction `neg` first), and `afence` is `mfence`; only `afence` is
`straight` (an access may hit, and a rule's code runs by `exec`).
-/

namespace VerifiedCC.Backend.X64.Mx.SemTestsAtomics

open VerifiedCC.IR VerifiedCC.Bridge VerifiedCC.Backend.X64.Mx VerifiedCC.Backend.X64.Mx.SemTests

/-- Run `i` in `inc`'s activation over `memV` (slot 0's first bytes `0x12, 0x93`). -/
def runV (ρ : Regs) (i : Instr) : Res (Regs × FMem) :=
  exec [U] FL (act0 ρ).reserved (act0 ρ) memV i

def regV (ρ : Regs) (i : Instr) (x : VReg) : Option (BitVec 64) :=
  match runV ρ i with
  | .ok (ρ', _) => some (ρ' x)
  | _ => none

def memV' (ρ : Regs) (i : Instr) (x : Nat) : Option (Option (BitVec 8)) :=
  match runV ρ i with
  | .ok (_, m) => some (m x)
  | _ => none

def slot0 : Addr := { base := .slot 0 }

/-! ### Loads and stores -/

theorem aload16 : regV (regs2 0 0) (.aload .b16 (r 1) slot0) (r 1) = some 0x9312 := by decide
/-- The 8-bit load zero-extends. -/
theorem aload8_zext : regV (regs2 0 0xFFFF) (.aload .b8 (r 1) { slot0 with disp := 1 }) (r 1) = some 0x93 := by
  decide
/-- An atomic load of a read-only object is defined. -/
theorem aload_readonly_ok :
    regV (regs2 0 0) (.aload .b8 (r 1) { base := .sym { name := "k" }, disp := 7 }) (r 1) = some 0x17 := by
  decide

theorem astore_relaxed : memV' (regs2 0xAB01 0) (.astore .b16 .relaxed slot0 (r 0)) 0x3F1 = some (some 0xAB) := by
  decide
/-- The order chooses only the code: a `seq_cst` store means the same. -/
theorem astore_seqCst_same (o : LeanCFrontend.Ast.MemOrder) :
    runV (regs2 0xAB01 0) (.astore .b16 o slot0 (r 0)) = runV (regs2 0xAB01 0) (.astore .b16 .relaxed slot0 (r 0)) :=
  rfl
theorem astore_readonly_wrong :
    isWrong (runV (regs2 1 0) (.astore .b8 .seqCst { base := .sym { name := "k" } } (r 0))) = true := by decide

/-! ### Read-modify-writes -/

/-- Exchange: the old value to the destination, the source to memory. -/
theorem axchg_old : regV (regs2 0x0102 0) (.axchg .b16 (r 1) slot0 (r 0)) (r 1) = some 0x9312 := by decide
theorem axchg_new : memV' (regs2 0x0102 0) (.axchg .b16 (r 1) slot0 (r 0)) 0x3F0 = some (some 0x02) := by decide
/-- The source is read before the destination, the same register, is written. -/
theorem axchg_alias_reg : regV (regs2 0x0102 0) (.axchg .b16 (r 0) slot0 (r 0)) (r 0) = some 0x9312 := by decide
theorem axchg_alias_mem : memV' (regs2 0x0102 0) (.axchg .b16 (r 0) slot0 (r 0)) 0x3F1 = some (some 0x01) := by
  decide
/-- The address register too is read before the destination is written. -/
theorem axchg_alias_addr :
    memV' (regs2 0x3F0 0x77) (.axchg .b8 (r 0) { base := .reg (r 0) } (r 1)) 0x3F0 = some (some 0x77) := by decide

/-- Fetch-and-add wraps at its width and gives the old value. -/
theorem axadd_wraps : memV' (regs2 0xFF 0) (.axadd false .b8 (r 1) slot0 (r 0)) 0x3F0 = some (some 0x11) := by
  decide
theorem axadd_old : regV (regs2 0xFF 0) (.axadd false .b8 (r 1) slot0 (r 0)) (r 1) = some 0x12 := by decide
/-- Only the object's bytes change: the next byte keeps its value. -/
theorem axadd_no_carry_out :
    memV' (regs2 0xFF 0) (.axadd false .b8 (r 1) slot0 (r 0)) 0x3F1 = some (some 0x93) := by decide
theorem axsub_wraps : memV' (regs2 0x13 0) (.axadd true .b8 (r 1) slot0 (r 0)) 0x3F0 = some (some 0xFF) := by
  decide
theorem axsub_old16 : regV (regs2 1 0) (.axadd true .b16 (r 1) slot0 (r 0)) (r 1) = some 0x9312 := by decide
theorem axsub16 : memV' (regs2 0x13 0) (.axadd true .b16 (r 1) slot0 (r 0)) 0x3F1 = some (some 0x92) := by decide

theorem alock_add : memV' (regs2 0xF0 0) (.alock .add .b8 slot0 (r 0)) 0x3F0 = some (some 0x02) := by decide
theorem alock_sub : memV' (regs2 0x13 0) (.alock .sub .b8 slot0 (r 0)) 0x3F0 = some (some 0xFF) := by decide
theorem alock_and : memV' (regs2 0x0F 0) (.alock .and .b8 slot0 (r 0)) 0x3F0 = some (some 0x02) := by decide
theorem alock_or : memV' (regs2 0x0F 0) (.alock .or .b8 slot0 (r 0)) 0x3F0 = some (some 0x1F) := by decide
theorem alock_xor : memV' (regs2 0x0F 0) (.alock .xor .b8 slot0 (r 0)) 0x3F0 = some (some 0x1D) := by decide
/-- A locked operation writes no register. -/
theorem alock_regs : regV (regs2 0x0F 5) (.alock .or .b8 slot0 (r 0)) (r 1) = some 5 := by decide

/-- A read-modify-write on a read-only object is undefined (its write),
though its read alone is defined (`aload_readonly_ok`). -/
theorem axchg_readonly_wrong :
    isWrong (runV (regs2 1 0) (.axchg .b8 (r 1) { base := .sym { name := "k" } } (r 0))) = true := by decide
theorem axadd_readonly_wrong :
    isWrong (runV (regs2 1 0) (.axadd false .b8 (r 1) { base := .sym { name := "k" } } (r 0))) = true := by decide
theorem alock_readonly_wrong :
    isWrong (runV (regs2 1 0) (.alock .and .b8 { base := .sym { name := "k" } } (r 0))) = true := by decide
/-- On the return address (a reserved byte) it is undefined. -/
theorem axchg_retaddr_wrong :
    isWrong (runV (regs2 1 0) (.axchg .b8 (r 1) { slot0 with disp := 8 } (r 0))) = true := by decide
/-- On an unmapped byte it is undefined. -/
theorem alock_unmapped_wrong :
    isWrong (runV (regs2 0x400 0) (.alock .add .b8 { base := .reg (r 0) } (r 1))) = true := by decide

/-- A fence changes nothing. -/
theorem afence_nothing : runV (regs2 1 2) .afence = .ok ((act0 (regs2 1 2)).regs, memV) := rfl

/-! ### Wide accesses -/

/-- Slot 0's eight bytes `0x10, ..., 0x17`. -/
def memW : FMem := fun x => if 0x3F0 ≤ x ∧ x < 0x3F8 then some (BitVec.ofNat 8 (x - 0x3E0)) else mem0 x

def runW (ρ : Regs) (i : Instr) : Res (Regs × FMem) :=
  exec [U] FL (act0 ρ).reserved (act0 ρ) memW i

def regW (ρ : Regs) (i : Instr) (x : VReg) : Option (BitVec 64) :=
  match runW ρ i with
  | .ok (ρ', _) => some (ρ' x)
  | _ => none

def memW' (ρ : Regs) (i : Instr) (x : Nat) : Option (Option (BitVec 8)) :=
  match runW ρ i with
  | .ok (_, m) => some (m x)
  | _ => none

theorem aload64 : regW (regs2 0 0) (.aload .b64 (r 1) slot0) (r 1) = some 0x1716151413121110 := by decide
/-- A 32-bit load into a dirty register: the upper half is cleared. -/
theorem aload32_dirty : regW (regs2 0 0xFFFFFFFFFFFFFFFF) (.aload .b32 (r 1) slot0) (r 1) = some 0x13121110 := by
  decide
/-- A load leaves memory alone. -/
theorem aload_keeps_mem : memW' (regs2 0 0) (.aload .b64 (r 1) slot0) 0x3F7 = some (some 0x17) := by decide
/-- A 16-bit store writes both its bytes and no more. -/
theorem astore16_lo : memV' (regs2 0xAB01 0) (.astore .b16 .relaxed slot0 (r 0)) 0x3F0 = some (some 0x01) := by
  decide
theorem astore16_sentinel :
    memW' (regs2 0xAB01 0) (.astore .b16 .seqCst slot0 (r 0)) 0x3F2 = some (some 0x12) := by decide
theorem astore64_hi :
    memW' (regs2 0xC1C2C3C4C5C6C7C8 0) (.astore .b64 .seqCst slot0 (r 0)) 0x3F7 = some (some 0xC1) := by decide
theorem axchg64_old :
    regW (regs2 0xC1C2C3C4C5C6C7C8 0) (.axchg .b64 (r 1) slot0 (r 0)) (r 1) = some 0x1716151413121110 := by decide
theorem axchg64_new :
    memW' (regs2 0xC1C2C3C4C5C6C7C8 0) (.axchg .b64 (r 1) slot0 (r 0)) 0x3F7 = some (some 0xC1) := by decide
/-- A 32-bit fetch-and-add carries across bytes and wraps at 32 bits. -/
theorem axadd32 :
    memW' (regs2 0xFFFFFFFFECEDEEF0 0) (.axadd false .b32 (r 1) slot0 (r 0)) 0x3F3 = some (some 0x00) := by decide
theorem axadd32_keeps_next :
    memW' (regs2 0xFFFFFFFFECEDEEF0 0) (.axadd false .b32 (r 1) slot0 (r 0)) 0x3F4 = some (some 0x14) := by decide
/-- Subtracting the most negative 64-bit value wraps. -/
theorem axsub64_min :
    memW' (regs2 0x8000000000000000 0) (.axadd true .b64 (r 1) slot0 (r 0)) 0x3F7 = some (some 0x97) := by decide
/-- The destination is the source: the old value, and the sum written. -/
theorem axadd_alias_reg : regV (regs2 0xFF 0) (.axadd false .b8 (r 0) slot0 (r 0)) (r 0) = some 0x12 := by decide
theorem axadd_alias_mem :
    memV' (regs2 0xFF 0) (.axadd false .b8 (r 0) slot0 (r 0)) 0x3F0 = some (some 0x11) := by decide
/-- The destination is the address's base: the write is at the original address. -/
theorem axadd_alias_addr :
    memV' (regs2 0x3F0 1) (.axadd false .b8 (r 0) { base := .reg (r 0) } (r 1)) 0x3F0 = some (some 0x13) := by decide
theorem alock32_xor :
    memW' (regs2 0xFF000000 0) (.alock .xor .b32 slot0 (r 0)) 0x3F3 = some (some 0xEC) := by decide
/-- A locked operation keeps its source. -/
theorem alock_keeps_src : regV (regs2 0x0F 5) (.alock .or .b8 slot0 (r 0)) (r 0) = some 0x0F := by decide

/-! ### Registers -/

def ad : Addr := { base := .reg (r 5), index := some (r 6, .s4) }

theorem uses_axchg : (Instr.axchg .b32 (r 1) ad (r 2)).uses = [r 5, r 6, r 2] := rfl
theorem defs_axchg : (Instr.axchg .b32 (r 1) ad (r 2)).defs = [r 1] := rfl
theorem uses_axadd : (Instr.axadd true .b32 (r 1) ad (r 2)).uses = [r 5, r 6, r 2] := rfl
theorem defs_axadd : (Instr.axadd true .b32 (r 1) ad (r 2)).defs = [r 1] := rfl
theorem uses_aload : (Instr.aload .b32 (r 1) ad).uses = [r 5, r 6] := rfl
theorem defs_aload : (Instr.aload .b32 (r 1) ad).defs = [r 1] := rfl
theorem uses_astore : (Instr.astore .b32 .seqCst ad (r 2)).uses = [r 5, r 6, r 2] := rfl
theorem defs_astore : (Instr.astore .b32 .seqCst ad (r 2)).defs = [] := rfl
theorem uses_alock : (Instr.alock .xor .b32 ad (r 2)).uses = [r 5, r 6, r 2] := rfl
theorem defs_alock : (Instr.alock .xor .b32 ad (r 2)).defs = [] := rfl
theorem uses_afence : Instr.afence.uses = [] ∧ Instr.afence.defs = [] := ⟨rfl, rfl⟩

theorem rename_axadd :
    (Instr.axadd true .b16 (r 1) ad (r 2)).rename (fun v => ⟨v.id + 10⟩) =
      .axadd true .b16 (r 11) { base := .reg (r 15), index := some (r 16, .s4) } (r 12) := rfl
theorem rename_astore_keeps_order :
    (Instr.astore .b8 .release ad (r 2)).rename (fun v => ⟨v.id + 10⟩) =
      .astore .b8 .release { base := .reg (r 15), index := some (r 16, .s4) } (r 12) := rfl

theorem slots_alock : (Instr.alock .add .b8 slot0 (r 0)).slots = [0] := rfl
theorem refSyms_axchg :
    (Instr.axchg .b8 (r 1) { base := .sym { name := "k" } } (r 0)).refSyms = [{ name := "k" }] := rfl

/-! ### An access that hits a volatile byte (A5-1c-iii-b)

Under `FLV` the upper half of `v`, `[0x2004, 0x2008)`, is volatile. An
atomic access that touches one of its bytes makes the volatile event
(`Step.atomVol`), with the value it reads and the one it writes, and no
other step, when its access succeeds; when it fails it goes wrong
silently (`Step.atomVolWrong`). One that touches none is the ordinary
silent step. (The loop, `aloop`, is the exception: a hit has no step;
its section below.) -/

/-- `act0` with registers `ρ`, about to run `i`. -/
def stA (ρ : Regs) (i : Instr) : State := .run (act0 ρ) [i] (.ret none) [] memVol

/-- The steps of a state other than the one: none is an ordinary step
on a hit, nor an event on a miss, nor goes wrong where the access is
defined. -/
macro "only_step" : tactic => `(tactic| (
  intro l s h
  cases h <;> first
    | exact ⟨rfl, rfl⟩
    | (rename_i h; cases h; exact ⟨rfl, rfl⟩)
    | (rename_i h; cases h; done)
    | (rename_i hh _; exact absurd hh (by decide))))

theorem aload_hit_only_step :
    OnlyStep LV (stA (regs2 0 0) (.aload .b32 (r 1) (vAt 4))) (some (.vol false 0x2004 (.mk 32 0x17161514)))
      (fun s => regOf s (r 1) = some 0x17161514) :=
  ⟨_, Step.atomVol (by decide) rfl, nofun, rfl, by only_step⟩
/-- One volatile byte, the access's last, is a hit: the event is the
whole access's. -/
theorem aload_last_byte_hit_only_step :
    OnlyStep LV (stA (regs2 0 0) (.aload .b32 (r 1) (vAt 1))) (some (.vol false 0x2001 (.mk 32 0x14131211)))
      (fun s => regOf s (r 1) = some 0x14131211) :=
  ⟨_, Step.atomVol (by decide) rfl, nofun, rfl, by only_step⟩
/-- An access across both halves is a hit. -/
theorem aload_partial_hit_only_step :
    OnlyStep LV (stA (regs2 0 0) (.aload .b64 (r 1) (vAt 0)))
      (some (.vol false 0x2000 (.mk 64 0x1716151413121110))) (fun s => regOf s (r 1) = some 0x1716151413121110) :=
  ⟨_, Step.atomVol (by decide) rfl, nofun, rfl, by only_step⟩
/-- An access of the lower half alone is no hit: the ordinary step. -/
theorem aload_miss_only_step :
    OnlyStep LV (stA (regs2 0 0) (.aload .b32 (r 1) (vAt 0))) none (fun s => regOf s (r 1) = some 0x13121110) :=
  ⟨_, Step.exec rfl, nofun, rfl, by only_step⟩

/-- A store's event is a volatile write, at every order. -/
theorem astore_hit_only_step (o : LeanCFrontend.Ast.MemOrder) :
    OnlyStep LV (stA (regs2 0xAB01 0) (.astore .b16 o (vAt 4) (r 0))) (some (.vol true 0x2004 (.mk 16 0xAB01)))
      (fun s => memOf s 0x2004 = some 0x01 ∧ memOf s 0x2005 = some 0xAB ∧ memOf s 0x2006 = some 0x16 ∧
        regOf s (r 0) = some 0xAB01) := by
  cases o <;> exact ⟨_, Step.atomVol (by decide) rfl, nofun, ⟨rfl, rfl, rfl, rfl⟩, by only_step⟩

/-- A read-modify-write's event is `volRMW`, with the old and the new
value; the destination's old high bits are gone (zero extension), and
both bytes are written. -/
theorem axchg_hit_only_step :
    OnlyStep LV (stA (regs2 0x0102 0xFFFFFFFFFFFFFFFF) (.axchg .b16 (r 1) (vAt 4) (r 0)))
      (some (.volRMW 0x2004 (.mk 16 0x1514) (.mk 16 0x0102)))
      (fun s => regOf s (r 1) = some 0x1514 ∧ memOf s 0x2004 = some 0x02 ∧ memOf s 0x2005 = some 0x01 ∧
        memOf s 0x2006 = some 0x16) :=
  ⟨_, Step.atomVol (by decide) rfl, nofun, ⟨rfl, rfl, rfl, rfl⟩, by only_step⟩
/-- The destination is the source: the event's new word is the source's
value before the destination is written. -/
theorem axchg_hit_alias_only_step :
    OnlyStep LV (stA (regs2 0x0102 0) (.axchg .b16 (r 0) (vAt 4) (r 0)))
      (some (.volRMW 0x2004 (.mk 16 0x1514) (.mk 16 0x0102)))
      (fun s => regOf s (r 0) = some 0x1514 ∧ memOf s 0x2005 = some 0x01) :=
  ⟨_, Step.atomVol (by decide) rfl, nofun, ⟨rfl, rfl⟩, by only_step⟩
/-- A store whose last byte alone is volatile: one write event of the
whole access. -/
theorem astore_last_byte_hit_only_step :
    OnlyStep LV (stA (regs2 0xA1B2C3D4 7) (.astore .b32 .relaxed (vAt 1) (r 0)))
      (some (.vol true 0x2001 (.mk 32 0xA1B2C3D4)))
      (fun s => memOf s 0x2001 = some 0xD4 ∧ memOf s 0x2004 = some 0xA1 ∧ memOf s 0x2000 = some 0x10 ∧
        regOf s (r 1) = some 7) :=
  ⟨_, Step.atomVol (by decide) rfl, nofun, ⟨rfl, rfl, rfl, rfl⟩, by only_step⟩
/-- A store of the lower half alone, and a one-byte load at the range's
end `0x2008`, are no hits: the ordinary step. -/
theorem astore_miss_only_step :
    OnlyStep LV (stA (regs2 0xA1B2C3D4 0) (.astore .b32 .seqCst (vAt 0) (r 0))) none
      (fun s => memOf s 0x2000 = some 0xD4) :=
  ⟨_, Step.exec rfl, nofun, rfl, by only_step⟩
theorem aload_end_miss_only_step :
    OnlyStep LV (stA (regs2 0 0) (.aload .b8 (r 1) (uAt 0))) none (fun s => regOf s (r 1) = some 0x55) :=
  ⟨_, Step.exec rfl, nofun, rfl, by only_step⟩
/-- A fetch-add wraps at its width. -/
theorem axadd_hit_only_step :
    OnlyStep LV (stA (regs2 0xF0 0) (.axadd false .b8 (r 1) (vAt 4) (r 0)))
      (some (.volRMW 0x2004 (.mk 8 0x14) (.mk 8 0x04)))
      (fun s => regOf s (r 1) = some 0x14 ∧ memOf s 0x2004 = some 0x04 ∧ memOf s 0x2005 = some 0x15) :=
  ⟨_, Step.atomVol (by decide) rfl, nofun, ⟨rfl, rfl, rfl⟩, by only_step⟩
theorem axsub_hit_only_step :
    OnlyStep LV (stA (regs2 0x15 0) (.axadd true .b8 (r 1) (vAt 4) (r 0)))
      (some (.volRMW 0x2004 (.mk 8 0x14) (.mk 8 0xFF))) (fun s => regOf s (r 1) = some 0x14 ∧ memOf s 0x2004 = some 0xFF) :=
  ⟨_, Step.atomVol (by decide) rfl, nofun, ⟨rfl, rfl⟩, by only_step⟩
/-- Each locked operation's new word, on `0x17` with `0x0F`. -/
theorem alock_ops_hit_only_step :
    OnlyStep LV (stA (regs2 0x0F 5) (.alock .add .b8 (vAt 7) (r 0)))
        (some (.volRMW 0x2007 (.mk 8 0x17) (.mk 8 0x26))) (fun s => memOf s 0x2007 = some 0x26) ∧
      OnlyStep LV (stA (regs2 0x0F 5) (.alock .sub .b8 (vAt 7) (r 0)))
        (some (.volRMW 0x2007 (.mk 8 0x17) (.mk 8 0x08))) (fun s => memOf s 0x2007 = some 0x08) ∧
      OnlyStep LV (stA (regs2 0x0F 5) (.alock .and .b8 (vAt 7) (r 0)))
        (some (.volRMW 0x2007 (.mk 8 0x17) (.mk 8 0x07))) (fun s => memOf s 0x2007 = some 0x07) ∧
      OnlyStep LV (stA (regs2 0x0F 5) (.alock .xor .b8 (vAt 7) (r 0)))
        (some (.volRMW 0x2007 (.mk 8 0x17) (.mk 8 0x18))) (fun s => memOf s 0x2007 = some 0x18) :=
  ⟨⟨_, Step.atomVol (by decide) rfl, nofun, rfl, by only_step⟩,
    ⟨_, Step.atomVol (by decide) rfl, nofun, rfl, by only_step⟩,
    ⟨_, Step.atomVol (by decide) rfl, nofun, rfl, by only_step⟩,
    ⟨_, Step.atomVol (by decide) rfl, nofun, rfl, by only_step⟩⟩
theorem alock_hit_only_step :
    OnlyStep LV (stA (regs2 0x0F 5) (.alock .or .b8 (vAt 7) (r 0)))
      (some (.volRMW 0x2007 (.mk 8 0x17) (.mk 8 0x1F))) (fun s => regOf s (r 1) = some 5 ∧ memOf s 0x2007 = some 0x1F) :=
  ⟨_, Step.atomVol (by decide) rfl, nofun, ⟨rfl, rfl⟩, by only_step⟩

/-- An undefined access that hits goes wrong silently, and only so: a
read-modify-write of volatile read-only bytes (`ro` under `FLVR`), whose
load is defined. -/
theorem axchg_ro_hit_only_wrong : OnlyWrong LVR (stA (regs2 0 0) (.axchg .b32 (r 1) roAt (r 0))) :=
  ⟨Step.atomVolWrong (by decide) (eq_wrong_of_isWrong (by decide)), by only_step⟩
theorem writers_ro_hit_only_wrong :
    OnlyWrong LVR (stA (regs2 0 0) (.astore .b32 .relaxed roAt (r 0))) ∧
      OnlyWrong LVR (stA (regs2 0 0) (.axadd false .b32 (r 1) roAt (r 0))) ∧
      OnlyWrong LVR (stA (regs2 0 0) (.alock .or .b32 roAt (r 0))) :=
  ⟨⟨Step.atomVolWrong (by decide) (eq_wrong_of_isWrong (by decide)), by only_step⟩,
    ⟨Step.atomVolWrong (by decide) (eq_wrong_of_isWrong (by decide)), by only_step⟩,
    ⟨Step.atomVolWrong (by decide) (eq_wrong_of_isWrong (by decide)), by only_step⟩⟩
/-- An address with no symbol is no hit: the ordinary step goes wrong. -/
theorem aload_nosym_only_wrong :
    OnlyWrong LV (stA (regs2 0 0) (.aload .b32 (r 1) { base := .sym { name := "nope" } })) :=
  ⟨Step.execWrong (by decide) (eq_wrong_of_isWrong (by decide)), by only_step⟩
theorem aload_ro_hit_only_step :
    OnlyStep LVR (stA (regs2 0 0) (.aload .b32 (r 1) roAt)) (some (.vol false 0x2010 (.mk 32 0x66666666)))
      (fun s => regOf s (r 1) = some 0x66666666) :=
  ⟨_, Step.atomVol (by decide) rfl, nofun, rfl, by only_step⟩

/-! #### The reserved bytes, an unmapped byte, and a destination that is the base -/

/-- `aexec` under `FLV` with reserved bytes `R`, from `act0` with `r 0`
holding `0x0102`. -/
def aexecR (R : Nat → Bool) (i : Instr) : Res (C.Event × Regs × FMem) :=
  aexec [UV] FLV R (act0 (regs2 0x0102 0)) memVol i

/-- `R` reserving only `0x2005`, the second byte of a 2-byte access at
`0x2004` to writable, mapped volatile storage. -/
def rsv2005 (x : Nat) : Bool := x == 0x2005

/-- **`aexec` checks its reserved bytes** on every byte of the span, not
only the first: the load, the store and each read-modify-write go wrong
under `rsv2005`, and succeed with nothing reserved. -/
theorem aexec_reserved_second_byte :
    isWrong (aexecR rsv2005 (.aload .b16 (r 1) (vAt 4))) = true ∧
      isWrong (aexecR rsv2005 (.astore .b16 .relaxed (vAt 4) (r 0))) = true ∧
      isWrong (aexecR rsv2005 (.axchg .b16 (r 1) (vAt 4) (r 0))) = true ∧
      isWrong (aexecR rsv2005 (.axadd false .b16 (r 1) (vAt 4) (r 0))) = true ∧
      isWrong (aexecR rsv2005 (.alock .or .b16 (vAt 4) (r 0))) = true ∧
      isOk (aexecR (fun _ => false) (.aload .b16 (r 1) (vAt 4))) = true ∧
      isOk (aexecR (fun _ => false) (.astore .b16 .relaxed (vAt 4) (r 0))) = true ∧
      isOk (aexecR (fun _ => false) (.axchg .b16 (r 1) (vAt 4) (r 0))) = true ∧
      isOk (aexecR (fun _ => false) (.axadd false .b16 (r 1) (vAt 4) (r 0))) = true ∧
      isOk (aexecR (fun _ => false) (.alock .or .b16 (vAt 4) (r 0))) = true := by
  decide

/-- `memVol` with the volatile byte `0x2005` unmapped. -/
def memHole : FMem := fun x => if x = 0x2005 then none else memVol x

/-- `stA` over `memHole`. -/
def stH (ρ : Regs) (i : Instr) : State := .run (act0 ρ) [i] (.ret none) [] memHole

/-- **A hit whose span also touches an unmapped byte** (`[0x2004,
0x2006)` with `0x2005` unmapped) is a hit (`atomHit`), and it goes wrong
silently, with no other step, whether it reads, writes, or both. -/
theorem hit_unmapped_only_wrong :
    atomHit FLV (act0 (regs2 0x0102 0)) [] (.aload .b16 (r 1) (vAt 4)) = true ∧
      OnlyWrong LV (stH (regs2 0x0102 0) (.aload .b16 (r 1) (vAt 4))) ∧
      OnlyWrong LV (stH (regs2 0x0102 0) (.astore .b16 .seqCst (vAt 4) (r 0))) ∧
      OnlyWrong LV (stH (regs2 0x0102 0) (.axchg .b16 (r 1) (vAt 4) (r 0))) ∧
      OnlyWrong LV (stH (regs2 0x0102 0) (.axadd true .b16 (r 1) (vAt 4) (r 0))) ∧
      OnlyWrong LV (stH (regs2 0x0102 0) (.alock .xor .b16 (vAt 4) (r 0))) :=
  ⟨by decide,
    ⟨Step.atomVolWrong (by decide) (eq_wrong_of_isWrong (by decide)), by only_step⟩,
    ⟨Step.atomVolWrong (by decide) (eq_wrong_of_isWrong (by decide)), by only_step⟩,
    ⟨Step.atomVolWrong (by decide) (eq_wrong_of_isWrong (by decide)), by only_step⟩,
    ⟨Step.atomVolWrong (by decide) (eq_wrong_of_isWrong (by decide)), by only_step⟩,
    ⟨Step.atomVolWrong (by decide) (eq_wrong_of_isWrong (by decide)), by only_step⟩⟩

/-- The address `[r 1]`. -/
def atR1 : Addr := { base := .reg (r 1) }

/-- **The destination is the address's base register**: the access is
at the address the register held before the step (`0x2004`), and the
register then holds the old word. -/
theorem axchg_hit_dst_base_only_step :
    OnlyStep LV (stA (regs2 0x0102 0x2004) (.axchg .b16 (r 1) atR1 (r 0)))
      (some (.volRMW 0x2004 (.mk 16 0x1514) (.mk 16 0x0102)))
      (fun s => regOf s (r 1) = some 0x1514 ∧ memOf s 0x2004 = some 0x02 ∧ memOf s 0x2005 = some 0x01) :=
  ⟨_, Step.atomVol (by decide) rfl, nofun, ⟨rfl, rfl, rfl⟩, by only_step⟩
theorem aload_hit_dst_base_only_step :
    OnlyStep LV (stA (regs2 0 0x2004) (.aload .b16 (r 1) atR1)) (some (.vol false 0x2004 (.mk 16 0x1514)))
      (fun s => regOf s (r 1) = some 0x1514) :=
  ⟨_, Step.atomVol (by decide) rfl, nofun, rfl, by only_step⟩
theorem axadd_hit_dst_base_only_step :
    OnlyStep LV (stA (regs2 0x0102 0x2004) (.axadd false .b16 (r 1) atR1 (r 0)))
      (some (.volRMW 0x2004 (.mk 16 0x1514) (.mk 16 0x1616)))
      (fun s => regOf s (r 1) = some 0x1514 ∧ memOf s 0x2004 = some 0x16 ∧ memOf s 0x2005 = some 0x16) :=
  ⟨_, Step.atomVol (by decide) rfl, nofun, ⟨rfl, rfl, rfl⟩, by only_step⟩

/-! #### Selected code, stepped (PR A4)

The code selection gives an atomic load of `v` (`Select.selInstr`), then
its step: at 64 bits the access's last four bytes are volatile, one
event of the whole access; at 32 bits it touches none, the ordinary
silent step. -/

def vSym : IR.Expr .ptr := .sym { name := "v" }
def xq : IR.Temp (.int .b64 false) := ⟨1⟩
def xd : IR.Temp .cint := ⟨1⟩

theorem selected_aload_steps :
    (Select.selInstr [] (Select.vaFn none) (.aload xq vSym 8 .seqCst .plain) 0).1 =
        [.aload .b64 (Select.tempReg xq) { base := .sym { name := "v" } }] ∧
      OnlyStep LV (stA (regs2 0 0) (.aload .b64 (Select.tempReg xq) { base := .sym { name := "v" } }))
        (some (.vol false 0x2000 (.mk 64 0x1716151413121110)))
        (fun s => regOf s (Select.tempReg xq) = some 0x1716151413121110) ∧
      (Select.selInstr [] (Select.vaFn none) (.aload xd vSym 4 .seqCst .plain) 0).1 =
        [.aload .b32 (Select.tempReg xd) { base := .sym { name := "v" } }] ∧
      OnlyStep LV (stA (regs2 0 0) (.aload .b32 (Select.tempReg xd) { base := .sym { name := "v" } })) none
        (fun s => regOf s (Select.tempReg xd) = some 0x13121110) :=
  ⟨by decide +kernel, ⟨_, Step.atomVol (by decide) rfl, nofun, rfl, by only_step⟩, by decide +kernel,
    ⟨_, Step.exec rfl, nofun, rfl, by only_step⟩⟩

/-! ### The code (`SCtx.instr`, `X86Asm.Atomic`'s directives) -/

section Code

open X86Asm.Atomic (storeIns xchgIns)

/-- `rax` at width `w`. -/
abbrev rax' (w : Width) : Reg w := .low .rax w

/-- The object's operand, `[rcx]`. -/
abbrev obj : AddrExpr := X86Asm.Block.Addr.op atomAt

/-- A store's order chooses its code: a plain `mov` for relaxed and
release, an `xchg` (locked without the prefix) for every other order. -/
theorem astore_code_orders (c : SCtx) (a : Addr) (s : VReg) :
    [LeanCFrontend.Ast.MemOrder.relaxed, .consume, .acquire, .release, .acqRel, .seqCst].map
      (fun o => c.instr (.astore .b16 o a s)) =
    [c.ldV .rax s ++ c.addr a ++ [storeIns .W16 atomAt .rax], c.ldV .rax s ++ c.addr a ++ [xchgIns .W16 atomAt .rax],
      c.ldV .rax s ++ c.addr a ++ [xchgIns .W16 atomAt .rax], c.ldV .rax s ++ c.addr a ++ [storeIns .W16 atomAt .rax],
      c.ldV .rax s ++ c.addr a ++ [xchgIns .W16 atomAt .rax], c.ldV .rax s ++ c.addr a ++ [xchgIns .W16 atomAt .rax]] :=
  rfl

/-- `axchg`: `xchg` with `[rcx]`, then the old value zero-extended to
the destination. -/
theorem axchg_code (c : SCtx) (d s : VReg) (a : Addr) :
    c.instr (.axchg .b8 d a s) =
      c.ldV .rax s ++ c.addr a ++ [X86Asm.Atomic.ins .W8 (.xchg (.mem obj) (rax' .W8))] ++ zext .b8 .rax ++ c.stV d .rax :=
  rfl

/-- `axadd`: `lock xadd`, after an unlocked `neg` of the source at the
object's width for a subtraction. -/
theorem axadd_code (c : SCtx) (d s : VReg) (a : Addr) :
    c.instr (.axadd false .b32 d a s) =
        c.ldV .rax s ++ c.addr a ++ [X86Asm.Atomic.ins .W32 (.xadd (.mem obj) (rax' .W32)) true] ++ zext .b32 .rax ++
          c.stV d .rax ∧
      c.instr (.axadd true .b16 d a s) =
        c.ldV .rax s ++ c.addr a ++
          [X86Asm.Atomic.ins .W16 (.neg (.reg (rax' .W16))), X86Asm.Atomic.ins .W16 (.xadd (.mem obj) (rax' .W16)) true] ++ zext .b16 .rax ++
          c.stV d .rax :=
  ⟨rfl, rfl⟩

/-- `alock`: the operation's own locked instruction. -/
theorem alock_code (c : SCtx) (s : VReg) (a : Addr) :
    [LockOp.add, .sub, .and, .or, .xor].map (fun op => c.instr (.alock op .b64 a s)) =
      [.add (.mem obj) (.regOrMem (.reg (rax' .W64))), .sub (.mem obj) (.regOrMem (.reg (rax' .W64))),
        .and (.mem obj) (.regOrMem (.reg (rax' .W64))), .or (.mem obj) (.regOrMem (.reg (rax' .W64))),
        .xor (.mem obj) (.regOrMem (.reg (rax' .W64)))].map
        (fun (o : Operation .W64) => c.ldV .rax s ++ c.addr a ++ [X86Asm.Atomic.ins .W64 o true]) :=
  rfl

/-- `afence` is one `mfence`. -/
theorem afence_code (c : SCtx) : c.instr .afence = [X86Asm.Atomic.ins .W64 .mfence] := rfl

/-- `aload` is `mov`'s code from memory: `movzx` at 8 and 16 bits, `mov`
at 32 and 64, then the destination. -/
theorem aload_code (c : SCtx) (d : VReg) (a : Addr) :
    [Bits.b8, .b16, .b32, .b64].map (fun w => c.instr (.aload w d a)) =
      [Bits.b8, .b16, .b32, .b64].map (fun w => c.instr (.mov w d (.mem a))) :=
  rfl

end Code

/-- No atomic access is `straight` (docs/design/ATOMICS.md, A5-1c-iii-b:
one that hits a volatile byte has an event, which a rule's code, run by
`exec`, cannot make); only `afence` is, and a rule's code may contain
it. -/
theorem atomics_straight (i : Instr) (h : i.isAtomic = true) : i.straight = (i == .afence) := by
  cases i <;> simp_all [Instr.isAtomic, Instr.straight]


/-! ### An access that hits a frame's volatile slot byte (A4)

The frames' volatile slot bytes are hit bytes too (`Mx.volByte`, as the
flat machine's `Cfg.volAllB`): `actVS` runs `inc` with its slot 0 a
`volatile int` (`Bridge.FrameVolTests.volIntQT`), at `[0x3F0, 0x3F4)`.
An atomic load of it makes the volatile event, and that is its only
step, though its ordinary `exec` succeeds (`ordReserved` holds the
static volatile bytes only, so that the entry read of a volatile
parameter stays defined): `Step.exec` asks no hit. -/

/-- `inc` with its slot 0 a 4-byte `volatile int`. -/
def slotVS : IR.SlotDecl := { id := 0, size := 4, align := 4, type := FrameVolTests.volIntQT }

def fnVS : Func := { incF with slots := [slotVS], tables := FrameVolTests.vFun.tables }

def actVS : Act := { act0 (regs2 0 0) with fn := fnVS }

def ldVS : Instr := .aload .b32 (r 1) slot0

theorem actVS_volByte (x : Nat) : volByte FLV actVS [] x = (FLV.volB x || decide (0x3F0 ≤ x ∧ x < 0x3F4)) := by
  have hs : actVS.volSlotB x = decide (0x3F0 ≤ x ∧ x < 0x3F4) := by
    unfold Act.volSlotB
    rw [show actVS.fn.slots = [slotVS] from rfl,
      FrameVolTests.slotVolB_single (o := 16) rfl]
    show (decide (0x400 - 16 ≤ x ∧ x < 0x400 - 16 + 4) &&
      volByteB (slotObjTy FrameVolTests.vFun.tables 0 FrameVolTests.volIntQT) 4 (x - (0x400 - 16))) = _
    by_cases h : 0x3F0 ≤ x ∧ x < 0x3F4
    · have h1 : 0x400 - 16 ≤ x ∧ x < 0x400 - 16 + 4 := by omega
      simp only [h1]
      exact volByteB_iff.2 ⟨0, FrameVolTests.vint_volatileAt _ (by omega)⟩
    · have h1 : ¬(0x400 - 16 ≤ x ∧ x < 0x400 - 16 + 4) := by omega
      simp only [h1, decide_false, Bool.false_and]
  simp only [volByte, hs, stkVolB, Bool.or_false]

theorem actVS_hit : atomHit FLV actVS [] ldVS = true := by
  have e : volByte FLV actVS [] = fun x => FLV.volB x || decide (0x3F0 ≤ x ∧ x < 0x3F4) := funext actVS_volByte
  simp only [atomHit, ldVS, e]
  decide

/-- **A hit of a frame's volatile slot byte** is the volatile event, its
only step; the ordinary `exec` of the access would succeed. -/
theorem frame_slot_hit_only_step :
    isOk (exec [UV] FLV (ordReserved FLV actVS []) actVS memVol ldVS) = true ∧
      OnlyStep LV (.run actVS [ldVS] (.ret none) [] memVol) (some (.vol false 0x3F0 (.mk 32 0)))
        (fun s => regOf s (r 1) = some 0) := by
  refine ⟨by decide, _, Step.atomVol actVS_hit rfl, nofun, rfl, ?_⟩
  intro l s h
  cases h with
  | exec _ hn => rw [actVS_hit] at hn; cases hn
  | execWrong hh _ => rw [actVS_hit] at hh; cases hh
  | atomVol _ h => cases h; exact ⟨rfl, rfl⟩
  | atomVolWrong _ h => cases h
  | vol h | volWrong h => cases h
  | dynFault h0 _ _ | dynWrong h0 _ => cases h0

/-! ### A hit of a suspended frame's volatile slot byte (A4)

A callee with no slots of its own, holding the address `0x3F0` of its
caller `actVS`'s `volatile int` slot in a register, loads it atomically:
a hit only because the caller's frame is on the stack (`stkVolB`), past a
plain frame, as an internal and as a pending caller; with no caller it
is a miss. -/

/-- A slotless callee, `r 0` = `0x3F0`. -/
def actCallee : Act := { act0 (regs2 0x3F0 0) with fn := { incF with slots := [] } }

/-- A plain suspended activation (no slots). -/
def actPlain : Act := { act0 (regs2 0 0) with fn := { incF with slots := [] } }

def ldReg : Instr := .aload .b32 (r 1) { base := .reg (r 0) }

theorem suspended_frame_hit :
    atomHit FLV actCallee [.internal actPlain none [] (.ret none), .internal actVS none [] (.ret none)] ldReg = true ∧
      atomHit FLV actCallee [.pending actPlain none [] (.ret none), .pending actVS none [] (.ret none)] ldReg = true := by
  have hc : ∀ x, actCallee.volSlotB x = false := fun _ => rfl
  have hp : ∀ x, actPlain.volSlotB x = false := fun _ => rfl
  have e : ∀ stk, (stk = [.internal actPlain none [] (.ret none), .internal actVS none [] (.ret none)] ∨
      stk = [.pending actPlain none [] (.ret none), .pending actVS none [] (.ret none)]) →
      volByte FLV actCallee stk = fun x => FLV.volB x || decide (0x3F0 ≤ x ∧ x < 0x3F4) := by
    rintro _ (rfl | rfl) <;> funext x <;>
      simp only [volByte, stkVolB, hc, hp, Bool.or_false, Bool.false_or] <;>
      rw [(actVS_volByte x).symm] <;> simp only [volByte, stkVolB, Bool.or_false]
  constructor
  · simp only [atomHit, ldReg, e _ (.inl rfl)]; decide
  · simp only [atomHit, ldReg, e _ (.inr rfl)]; decide

/-- With no caller on the stack the same load is a miss. -/
theorem no_caller_miss : atomHit FLV actCallee [] ldReg = false := by
  have e : volByte FLV actCallee [] = FLV.volB := by
    funext x; simp only [volByte, stkVolB, show actCallee.volSlotB x = false from rfl, Bool.or_false]
  simp only [atomHit, ldReg, e]; decide

/-! ### The `cmpxchg` loop (`aloop`, PR A7)

`aloop op w dst a src` stores `old op src` at width `w`, wrapping, and
gives the old word to `dst`, zero-extended and read before `dst` is
written. Selection gives it to a bitwise read-modify-write whose
destination is not write-only (`Rules.armwInstr`), and
`Select.scaleOkB` still refuses that case: an `aloop` that hits a
volatile byte has no step (`aexec` has no `aloop` case; how the loop's
hit matches the source is ledger 233's), while a miss whose access
succeeds is the ordinary step (one that fails goes wrong,
`Step.execWrong`). -/

/-- An 8-bit subtraction wraps (`0x12 - 0x13`), takes only the source's
low byte (`0x113`), gives the old byte zero-extended over a dirty
destination, and leaves the next byte alone. -/
theorem aloop_sub8 :
    memV' (regs2 0x113 0xFFFFFFFFFFFFFFFF) (.aloop .sub .b8 (r 1) slot0 (r 0)) 0x3F0 = some (some 0xFF) ∧
      regV (regs2 0x113 0xFFFFFFFFFFFFFFFF) (.aloop .sub .b8 (r 1) slot0 (r 0)) (r 1) = some 0x12 ∧
      memV' (regs2 0x113 0xFFFFFFFFFFFFFFFF) (.aloop .sub .b8 (r 1) slot0 (r 0)) 0x3F1 = some (some 0x93) := by
  decide

/-- The new byte of add, and, or and xor, on `0x12` with `0x0F` (sub:
`aloop_sub8`). -/
theorem aloop_ops8 :
    memV' (regs2 0x0F 0) (.aloop .add .b8 (r 1) slot0 (r 0)) 0x3F0 = some (some 0x21) ∧
      memV' (regs2 0x0F 0) (.aloop .and .b8 (r 1) slot0 (r 0)) 0x3F0 = some (some 0x02) ∧
      memV' (regs2 0x0F 0) (.aloop .or .b8 (r 1) slot0 (r 0)) 0x3F0 = some (some 0x1F) ∧
      memV' (regs2 0x0F 0) (.aloop .xor .b8 (r 1) slot0 (r 0)) 0x3F0 = some (some 0x1D) := by
  decide

/-- Each wider width, on slot 0's bytes `0x10, ..., 0x17`: the old word is the
whole access's, and the new word's top byte is written. -/
theorem aloop_widths :
    regW (regs2 0xFFFF 0) (.aloop .xor .b16 (r 1) slot0 (r 0)) (r 1) = some 0x1110 ∧
      memW' (regs2 0xFFFF 0) (.aloop .xor .b16 (r 1) slot0 (r 0)) 0x3F1 = some (some 0xEE) ∧
      regW (regs2 0x0F0F0F0F 0) (.aloop .and .b32 (r 1) slot0 (r 0)) (r 1) = some 0x13121110 ∧
      memW' (regs2 0x0F0F0F0F 0) (.aloop .and .b32 (r 1) slot0 (r 0)) 0x3F3 = some (some 0x03) ∧
      regW (regs2 0x8000000000000000 0) (.aloop .or .b64 (r 1) slot0 (r 0)) (r 1) = some 0x1716151413121110 ∧
      memW' (regs2 0x8000000000000000 0) (.aloop .or .b64 (r 1) slot0 (r 0)) 0x3F7 = some (some 0x97) := by
  decide

/-- The destination is the source: the new byte is computed from the
source before the destination gets the old one. -/
theorem aloop_alias_reg :
    memV' (regs2 0x0F 0) (.aloop .or .b8 (r 0) slot0 (r 0)) 0x3F0 = some (some 0x1F) ∧
      regV (regs2 0x0F 0) (.aloop .or .b8 (r 0) slot0 (r 0)) (r 0) = some 0x12 := by
  decide

/-- The destination is the address's base: the access is at the address
before the destination is written. -/
theorem aloop_alias_addr :
    memV' (regs2 0x3F0 0x0F) (.aloop .xor .b8 (r 0) { base := .reg (r 0) } (r 1)) 0x3F0 = some (some 0x1D) ∧
      regV (regs2 0x3F0 0x0F) (.aloop .xor .b8 (r 0) { base := .reg (r 0) } (r 1)) (r 0) = some 0x12 := by
  decide

/-- On a read-only object it is undefined (its write), though a load of
it is defined (`aload_readonly_ok`). -/
theorem aloop_readonly_wrong :
    isWrong (runV (regs2 1 0) (.aloop .and .b8 (r 1) { base := .sym { name := "k" } } (r 0))) = true := by decide

/-- Over `SemTests.memHole` (slot 0's second byte unmapped): a two-byte loop is
undefined, the one-byte loop of the first byte is defined. -/
theorem aloop_partly_unmapped_wrong :
    isWrong (exec [U] FL (act0 (regs2 1 0)).reserved (act0 (regs2 1 0)) SemTests.memHole
      (.aloop .or .b16 (r 1) slot0 (r 0))) = true := by decide
theorem aloop_first_byte_ok :
    isOk (exec [U] FL (act0 (regs2 1 0)).reserved (act0 (regs2 1 0)) SemTests.memHole
      (.aloop .or .b8 (r 1) slot0 (r 0))) = true := by decide

theorem uses_aloop : (Instr.aloop .xor .b32 (r 1) ad (r 2)).uses = [r 5, r 6, r 2] := rfl
theorem defs_aloop : (Instr.aloop .xor .b32 (r 1) ad (r 2)).defs = [r 1] := rfl
theorem slots_aloop : (Instr.aloop .and .b8 (r 1) slot0 (r 0)).slots = [0] := rfl
theorem aloop_not_straight : (Instr.aloop .and .b8 (r 1) slot0 (r 0)).straight = false := rfl

/-! #### Hits and misses of `aloop`

A two-byte loop that hits a volatile byte has no step: one whose second
byte alone is in a static range (`FLV`'s `[0x2004, 0x2008)`, at
`0x2003`; the two bytes below it, at `0x2001`, are no hit: the ordinary
step, its only one), and one of bytes 2 and 3 of the active frame's
`volatile int` slot (`actVS`'s `[0x3F0, 0x3F4)`; the same loop in
`inc`'s frame, whose slot 0 is not volatile, is no hit). -/

theorem aloop_static_hit_no_step :
    atomHit FLV (act0 (regs2 0x0F 5)) [] (.aloop .or .b16 (r 1) (vAt 3) (r 0)) = true ∧
      ∀ l s, ¬ LV.step (stA (regs2 0x0F 5) (.aloop .or .b16 (r 1) (vAt 3) (r 0))) l s := by
  have hh : atomHit FLV (act0 (regs2 0x0F 5)) [] (.aloop .or .b16 (r 1) (vAt 3) (r 0)) = true := by decide
  refine ⟨hh, fun l s h => ?_⟩
  cases h with
  | exec _ hn => rw [hh] at hn; cases hn
  | execWrong hh' _ => rw [hh] at hh'; cases hh'
  | atomVol _ h => cases h
  | atomVolWrong _ h => cases h
  | vol h | volWrong h => cases h
  | dynFault h0 _ _ | dynWrong h0 _ => cases h0

theorem aloop_static_miss_only_step :
    OnlyStep LV (stA (regs2 0x0F 5) (.aloop .or .b16 (r 1) (vAt 1) (r 0))) none
      (fun s => regOf s (r 1) = some 0x1211 ∧ memOf s 0x2001 = some 0x1F ∧ memOf s 0x2002 = some 0x12) :=
  ⟨_, Step.exec rfl, nofun, ⟨rfl, rfl, rfl⟩, by only_step⟩

def loopVS : Instr := .aloop .add .b16 (r 1) { slot0 with disp := 2 } (r 0)

theorem loopVS_hit : atomHit FLV actVS [] loopVS = true := by
  have e : volByte FLV actVS [] = fun x => FLV.volB x || decide (0x3F0 ≤ x ∧ x < 0x3F4) := funext actVS_volByte
  simp only [atomHit, loopVS, e]
  decide

/-- A loop of bytes 2 and 3 of `actVS`'s `volatile int` slot hits and
has no step. -/
theorem aloop_frame_slot_hit_no_step : ∀ l s, ¬ LV.step (.run actVS [loopVS] (.ret none) [] memVol) l s := by
  intro l s h
  cases h with
  | exec _ hn => rw [loopVS_hit] at hn; cases hn
  | execWrong hh _ => rw [loopVS_hit] at hh; cases hh
  | atomVol _ h => cases h
  | atomVolWrong _ h => cases h
  | vol h | volWrong h => cases h
  | dynFault h0 _ _ | dynWrong h0 _ => cases h0

/-- The same loop in `inc`'s frame, whose slot 0 is not volatile, is no
hit: the ordinary step, its only one. -/
theorem aloop_frame_slot_miss_only_step :
    OnlyStep LV (stA (regs2 0x0F 5) loopVS) none (fun s => regOf s (r 1) = some 0 ∧ memOf s 0x3F2 = some 0x0F) :=
  ⟨_, Step.exec rfl, nofun, ⟨rfl, rfl⟩, by only_step⟩

end VerifiedCC.Backend.X64.Mx.SemTestsAtomics
