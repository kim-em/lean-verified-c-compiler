/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Backend.X64.Mx.Sem

/-!
# Regression tests of the `Mx` semantics, independent of the proofs

These import only the definitions (`Mx`, `Mx.Sem`), so that a change to a
definition is checked here even when it also breaks a proof downstream.
`scripts/mutation-check.sh` checks that each rejects its mutation
(docs/design/MUTATIONS.md, *Milestone 3, lane D*):

* widths (`writeW`): `add32_zero_extends` (a 32-bit write clears the upper
  half), `mov8_keeps_upper` (an 8-bit write keeps the other bits);
* division (`exec`, `.div`): `div_zero_wrong`, `sdiv_overflow_wrong` (the
  hardware faults: undefined), `udiv_same_defined` (the same bits,
  unsigned, are defined), `sdiv_truncates` (towards zero), `srem_sign`;
* shifts (`shiftMask`): `shl32_masks`, `shl64_masks`, `shl8_wide` (an
  8-bit shift by 9 is not masked to 1), `sar_fills`;
* comparisons (`Cond.eval`): `setcc_signed`, `setcc_unsigned`;
* addresses and memory (`addrOf`, `loadBytes`, `storeBytes`,
  `Act.reserved`, `readOnly`): `store_slot_ok`, `store_retaddr_wrong`,
  `store_spill_wrong`, `load_unmapped_wrong`, `store_readonly_wrong`,
  `load_le` (little-endian), `lea_slot` (a slot at `B - off`);
* the boundary (`Step`): `inc_trace` (a call in, the body, the return
  out), `callIn_wrong_width_envBad`, `env_write_retaddr_envBad`,
  `env_write_retaddr_not_ok`, `env_alloc_unmapped_not_ok` (an
  allocation covers mapped bytes), `env_alloc_mapped_ok`, `callInt_fault` (a frame below the stack's
  lowest address faults), `edge_simultaneous` (block parameters are
  assigned simultaneously).
-/

namespace VerifiedCC.Backend.X64.Mx.SemTests

open VerifiedCC.IR VerifiedCC.Sem VerifiedCC.Bridge VerifiedCC.Backend.X64.Mx
open VerifiedCC.Bridge.Flat (FMem)

def r (i : Nat) : VReg := ⟨i⟩

/-- A frame of 24 bytes: slot 0 (8 bytes) at `B - 16`; the return
address at `B - 8`, a spill slot at `B - 24`. -/
def fr : FrameLayout := { size := 24, slotOff := fun s => if s = 0 then some 16 else none }

/-- The body of `inc`. -/
def incB : Block := { params := [], body := [.alu .add .b32 (r 1) (r 0) (.imm 1)], term := .ret (some (.b32, r 1)) }

/-- `inc(x) = x + 1`, at 32 bits. -/
def incF : Func :=
  { name := { name := "inc" }, sig := { params := [.cint], ret := some .cint },
    slots := [{ id := 0, size := 8, align := 8 }], params := [(.b32, r 0)], entry := 0, blocks := [(0, incB)] }

/-- `deep()` calls `inc`; its frame is large. -/
def deepF : Func :=
  { name := { name := "deep" }, sig := { params := [], ret := none }, slots := [], params := [], entry := 0,
    blocks := [(0, { params := [], body := [.call { name := "inc" } [⟨.b32, true, r 0⟩] none], term := .ret none })] }

/-- A read-only global `k` of 8 bytes. -/
def kG : Lc.Global := { name := { name := "k" }, size := 8, align := 8, readOnly := true, init := some #[] }

def U : Unit := { target := "x86_64-linux", globals := [kG], decls := [], funcs := [incF, deepF] }

/-- `deep`'s frame: `0x2F8` bytes, no slots. -/
def deepFr : FrameLayout := { size := 0x2F8, slotOff := fun _ => none }

def FL : FlatLayout :=
  { symAddr := fun s => if s = ⟨none, "inc"⟩ then some 0x1000 else if s = ⟨none, "k"⟩ then some 0x2000 else none,
    frame := fun s => if s = ⟨none, "inc"⟩ then some fr else if s = ⟨none, "deep"⟩ then some deepFr else none,
    stackLo := 0x100, top := 0x400 }

/-- The stack `[0x100, 0x400)` and the global `k` at `0x2000` are mapped. -/
def mem0 : FMem := fun x =>
  if 0x100 ≤ x ∧ x < 0x400 then some 0 else if 0x2000 ≤ x ∧ x < 0x2008 then some (BitVec.ofNat 8 (x - 0x1FF0))
  else none

def act0 (ρ : Regs) : Act := { unit := 0, fn := incF, base := 0x400, frame := fr, outSP := 0x400, regs := ρ }

def run (ρ : Regs) (i : Instr) : Res (Regs × FMem) :=
  exec [U] FL (act0 ρ).reserved (act0 ρ) mem0 i

def regAfter (ρ : Regs) (i : Instr) (x : VReg) : Option (BitVec 64) :=
  match run ρ i with
  | .ok (ρ', _) => some (ρ' x)
  | _ => none

def isWrong {α : Type} : Res α → Bool
  | .wrong => true
  | _ => false

def regs2 (a b : BitVec 64) : Regs := fun x => if x = r 0 then a else if x = r 1 then b else 0xAAAAAAAAAAAAAAAA

/-! ### Widths -/

theorem add32_zero_extends :
    regAfter (regs2 0xFFFFFFFF00000005 0xFFFFFFFFFFFFFFFF) (.alu .add .b32 (r 1) (r 0) (.imm 1)) (r 1) = some 6 := by
  decide

theorem mov8_keeps_upper :
    regAfter (regs2 0x1234 0xFFFFFFFFFFFFFFFF) (.mov .b8 (r 1) (.reg (r 0))) (r 1) = some 0xFFFFFFFFFFFFFF34 := by
  decide

/-! ### Division -/

theorem div_zero_wrong : isWrong (run (regs2 7 0) (.div false .b32 (some (r 2)) none (r 0) (r 1))) = true := by
  decide

theorem sdiv_overflow_wrong :
    isWrong (run (regs2 0x80000000 0xFFFFFFFF) (.div true .b32 (some (r 2)) none (r 0) (r 1))) = true := by decide

theorem udiv_same_defined :
    regAfter (regs2 0x80000000 0xFFFFFFFF) (.div false .b32 (some (r 2)) none (r 0) (r 1)) (r 2) = some 0 := by
  decide

theorem sdiv_truncates :
    regAfter (regs2 0xFFFFFFF9 2) (.div true .b32 (some (r 2)) none (r 0) (r 1)) (r 2) = some 0xFFFFFFFD := by
  decide

theorem srem_sign :
    regAfter (regs2 0xFFFFFFF9 2) (.div true .b32 none (some (r 2)) (r 0) (r 1)) (r 2) = some 0xFFFFFFFF := by
  decide

/-! ### Shifts -/

theorem shl32_masks : regAfter (regs2 1 33) (.shift .shl .b32 (r 2) (r 0) (.reg (r 1))) (r 2) = some 2 := by
  decide

theorem shl64_masks : regAfter (regs2 1 65) (.shift .shl .b64 (r 2) (r 0) (.reg (r 1))) (r 2) = some 2 := by
  decide

theorem shl8_wide :
    regAfter (regs2 1 9) (.shift .shl .b8 (r 2) (r 0) (.reg (r 1))) (r 2) = some 0xAAAAAAAAAAAAAA00 := by decide

theorem sar_fills :
    regAfter (regs2 0x80000000 4) (.shift .sar .b32 (r 2) (r 0) (.reg (r 1))) (r 2) = some 0xF8000000 := by decide

/-! ### Comparisons -/

theorem setcc_signed :
    regAfter (regs2 0xFFFFFFFF 1) (.setcc .b32 .l (r 2) (r 0) (.reg (r 1))) (r 2) = some 1 := by decide

theorem setcc_unsigned :
    regAfter (regs2 0xFFFFFFFF 1) (.setcc .b32 .b (r 2) (r 0) (.reg (r 1))) (r 2) = some 0 := by decide

/-! ### Memory -/

def memAfter (ρ : Regs) (i : Instr) (x : Nat) : Option (Option (BitVec 8)) :=
  match run ρ i with
  | .ok (_, m) => some (m x)
  | _ => none

theorem store_slot_ok : memAfter (regs2 0x0102 0) (.store .b16 { base := .slot 0 } (.reg (r 0))) 0x3F1 = some (some 1) := by
  decide

theorem store_retaddr_wrong :
    isWrong (run (regs2 0 0) (.store .b8 { base := .slot 0, disp := 8 } (.imm 0))) = true := by decide

theorem store_spill_wrong :
    isWrong (run (regs2 0 0) (.store .b8 { base := .slot 0, disp := -1 } (.imm 0))) = true := by decide

theorem load_unmapped_wrong :
    isWrong (run (regs2 0x400 0) (.mov .b8 (r 1) (.mem { base := .reg (r 0) }))) = true := by decide

theorem store_readonly_wrong :
    isWrong (run (regs2 0 0) (.store .b8 { base := .sym { name := "k" }, disp := 7 } (.imm 0))) = true := by decide

theorem load_le :
    regAfter (regs2 0 0) (.mov .b16 (r 1) (.mem { base := .sym { name := "k" }, disp := 1 })) (r 1) = some 0x1211 := by
  decide

theorem lea_slot : regAfter (regs2 0 0) (.lea (r 1) { base := .slot 0, disp := 2 }) (r 1) = some 0x3F2 := by decide

/-! ### The boundary -/

def L := lts [U] FL

/-- The registers of `inc` after the call in with argument 5. -/
def ρin : Regs := fun x => if x = r 0 then 5 else 0

/-- The environment calls `inc(5)`; it returns 6. -/
theorem inc_trace : ∃ m', Star L (init FL mem0) [.callIn "inc" [.mk 32 5] [], .retOut (some (.mk 32 6))]
    (.wait [] m' 0x400) := by
  refine ⟨mem0, ?_⟩
  have h1 : L.step (init FL mem0) (some (.callIn "inc" [.mk 32 5] []))
      (.run (enter 0 incF fr 0x400 0x400 ρin) [.alu .add .b32 (r 1) (r 0) (.imm 1)] (.ret (some (.b32, r 1))) [] mem0) := by
    exact Step.callIn (u := 0) (fn := incF) (fr := fr) (b := incB) (sp' := 0x400)
      ⟨mem0, fun _ => ⟨fun _ => rfl, fun _ => rfl⟩, .nil⟩ rfl rfl rfl (by unfold EnvSP; decide) (by decide) rfl
      (show ArgsIn _ _ _ from ⟨rfl, by decide, trivial⟩)
  have h2 : L.step (.run (enter 0 incF fr 0x400 0x400 ρin) [.alu .add .b32 (r 1) (r 0) (.imm 1)] (.ret (some (.b32, r 1))) [] mem0) none
      (.run { enter 0 incF fr 0x400 0x400 ρin with regs := ρin.setW .b32 (r 1) 6 } [] (.ret (some (.b32, r 1))) []
        mem0) :=
    Step.exec (a := enter 0 incF fr 0x400 0x400 ρin) rfl
  have h3 : L.step (.run { enter 0 incF fr 0x400 0x400 ρin with regs := ρin.setW .b32 (r 1) 6 } []
      (.ret (some (.b32, r 1))) [] mem0) (some (.retOut (some (.mk 32 6)))) (.wait [] mem0 0x400) :=
    Step.retOut (fun _ _ _ _ _ h => nomatch h) (fun x => ⟨fun _ => rfl, fun _ => rfl⟩)
  exact .step h1 (.step h2 (.step h3 (.refl _)))

/-- A call in with a 64-bit argument for the 32-bit parameter breaks
the contract. -/
theorem callIn_wrong_width_envBad : L.step (init FL mem0) (some (.callIn "inc" [.mk 64 5] [])) .envWrong :=
  Step.envBad (Or.inr (Or.inr ⟨0, incF, mem0, rfl, ⟨mem0, fun _ => ⟨fun _ => rfl, fun _ => rfl⟩, .nil⟩, rfl⟩))

/-- The state during an external call of `inc`'s activation, at its
stack pointer `0x3E8`. -/
def pendSt : State := .wait [.pending (act0 (regs2 0 0)) none [] (.ret none)] mem0 0x3E8

/-- The environment writing the return address of `inc` breaks the
contract. -/
theorem env_write_retaddr_envBad : L.step pendSt (some (.extRet none [.write 0x3F8 0])) .envWrong :=
  Step.envBad ⟨_, _, _, _, _, rfl, Or.inl ⟨mem0, fun _ => ⟨fun _ => rfl, fun _ => rfl⟩, .writeBad (Or.inl (by decide))⟩⟩

/-- ... and has no accepted effect. -/
theorem env_write_retaddr_not_ok (m m' : FMem) :
    ¬ EnvResp [U] FL [.pending (act0 (regs2 0 0)) none [] (.ret none)] 0x3E8 m [.write 0x3F8 0] m' := by
  rintro ⟨_, _, h⟩
  cases h with
  | write hr _ _ _ => exact hr (by decide)

/-- An allocation over unmapped memory is impossible (the environment maps
memory before using it): it is neither accepted ... -/
theorem env_alloc_unmapped_not_ok (m' : FMem) :
    ¬ EnvResp [U] FL [] 0x400 mem0 [.alloc 0x3000 4] m' := by
  rintro ⟨mh, hm, h⟩
  cases h with
  | alloc ha _ =>
    have h1 := (ha 0 (by decide)).2
    have h2 : mh 0x3000 = mem0 0x3000 := (hm 0x3000).2 (by decide)
    rw [h2] at h1
    exact absurd h1 (by decide)

/-- ... but over mapped memory it is (`Mx` does not protect the units'
memory from allocation: the flat semantics' violation is refinement's
freedom). -/
theorem env_alloc_mapped_ok : EnvResp [U] FL [] 0x400 mem0 [.alloc 0x2000 8] mem0 :=
  ⟨mem0, fun _ => ⟨fun _ => rfl, fun _ => rfl⟩, .alloc (by decide) .nil⟩

/-- `deep`'s frame of `0x2F8` bytes, below the aligned stack pointer
`0x3E0` of `inc`'s... here: called in at `0x400`, `deep` runs at
`0x108`; its call of `inc` needs 24 bytes below `0x100`: a fault. -/
def deepAct : Act :=
  { unit := 0, fn := deepF, base := 0x400, frame := deepFr, outSP := 0x400, regs := fun _ => 0 }

theorem callInt_fault :
    L.step (.run deepAct [.call { name := "inc" } [⟨.b32, true, r 0⟩] none] (.ret none) [] mem0) none .fault :=
  Step.callFault (u := 0) (fn := incF) (fr := fr) rfl rfl (by decide) (by decide)

/-- A function with a loop whose back edge swaps its two parameters. -/
def swapF : Func :=
  { name := { name := "swap" }, sig := { params := [], ret := none }, slots := [], params := [], entry := 0,
    blocks := [(0, { params := [], body := [], term := .jmp ⟨1, [r 0, r 1]⟩ }),
      (1, { params := [r 0, r 1], body := [], term := .jmp ⟨1, [r 1, r 0]⟩ })] }

theorem edge_simultaneous :
    (takeEdge { unit := 0, fn := swapF, base := 0, frame := fr, outSP := 0, regs := regs2 3 4 } ⟨1, [r 1, r 0]⟩).map
      (fun (ρ, _) => (ρ (r 0), ρ (r 1))) = some (4, 3) := by decide

/-- The checker accepts these functions. -/
theorem U_ok : U.check = true := by
  simp only [Unit.check, Func.check, U, incF, deepF, incB, List.all_cons, List.all_nil]
  decide

end VerifiedCC.Backend.X64.Mx.SemTests
