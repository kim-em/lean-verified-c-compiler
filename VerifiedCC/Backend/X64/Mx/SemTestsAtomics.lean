/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Backend.X64.Mx.SemTests
import VerifiedCC.Backend.X64.Emit
import VerifiedCC.Backend.X64.Rules
import VerifiedCC.Backend.X64.Mx.Rename

/-!
# Tests: `Mx`'s atomic operations (docs/design/ATOMICS.md, PR A3-i)

Under the sequential semantics an atomic operation is an ordinary
access run by `exec`, silent:

* `aload` reads as `mov` from memory, zero-extended at its width;
* `astore` writes as `store`, at every order (the order chooses only the
  code);
* `axchg`, `axadd` and `alock` read the object's `w` bytes and write the
  new ones in one step, wrapping at the width; `axchg` and `axadd` give
  the old value, read before the destination is written (so a
  destination that is also the source is sound);
* a read-modify-write on a read-only object, or on a reserved byte, is
  undefined, though a load of the object is defined;
* `afence` changes nothing.

`uses` and `defs` give each form's registers, and the renaming keeps the
shape. Until PR A3-ii, `emit` refuses a unit with an atomic operation
(`Emit.NoAtomForms`) and no rule's code contains one (`straight`).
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

/-! ### The interim refusals (removed by A3-ii) -/

/-- No rule's code contains an atomic operation yet. -/
theorem not_straight :
    [Instr.aload .b8 (r 1) slot0, .astore .b8 .seqCst slot0 (r 0), .axchg .b8 (r 1) slot0 (r 0),
      .axadd false .b8 (r 1) slot0 (r 0), .alock .and .b8 slot0 (r 0), .afence].all (!·.straight) = true := by
  decide

/-- `emit`'s interim condition fails for a unit with an atomic operation ... -/
theorem noAtomForms_refuses :
    Emit.noAtomForms { U with funcs := [{ incF with blocks := [(0, { incB with body := [.afence] })] }] } = false := by
  decide
/-- ... and holds for one without. -/
theorem noAtomForms_holds : Emit.noAtomForms U = true := by decide

end VerifiedCC.Backend.X64.Mx.SemTestsAtomics
