/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.IR.Lc.SemTestsVa
import VerifiedCC.IR.Lc.Sem

/-!
# Semantics tests: a `va_arg` that goes wrong at a placement (varargs PR 2-ii)

`Lc.Step.vaArgPlacedUB`: a `va_arg` that has no step at some
placement of the blocks its reads reveal goes wrong, as the C semantics'
`RedUB.placed`. The fixture is the one a `memcpy` of 4 bytes of a
pointer to block 4 into `ap`'s `gp_offset` leaves (`mW`). Block 4 is
live and not yet placed. The overflow area (block 2, 32 bytes) is used
up: `overflow_arg_area` is at its end.

At the placement that puts block 4 at `0x1000` (`mP`), `gp_offset`
reads as the low 32 bits of that address, 4096, past the register save
area, and the overflow read is out of bounds. The IR has no step there
(`no_step_at_placement`), so `va_arg(ap, int)` goes wrong
(`lc_vaArg_wrong`).
-/

namespace VerifiedCC.IR.SemTestsVaPlaced

open VerifiedCC.C VerifiedCC.C.SemTestsVarargs VerifiedCC.IR.SemTestsVa

/-- Block 4: a live 8-byte object, not yet placed. -/
def blk4 : Block := { blkOf .untyped 8 8 0 with addr := none }

/-- `ap`'s bytes after the copy: `gp_offset` holds the low 4 fragments of
a pointer to block 4, `overflow_arg_area` is at the end of the 32-byte
overflow area, `reg_save_area` at the register save area. -/
def wBytes : List AByte :=
  ((List.range 4).map fun i => .frag (.blk 4 0 .whole) i) ++ (bytesOfInt 4 vaGpEnd).map .int ++
    ptrFrags (.blk 2 32 .whole) ++ ptrFrags (.blk 1 0 .whole)

/-- The memory before the `va_arg`. -/
def mW : Mem := ({ base with blocks := fun b => if b = 4 then some blk4 else base.blocks b, next := 5 } : Mem).setAt 0 0 wBytes

/-- `mW` with block 4 placed at `0x1000`. -/
def mP : Mem := mW.update 4 { blk4 with addr := some 0x1000 }

/-- A placement of `mW`: block 4 at `0x1000`, the others where they are. -/
def plW : BlockId → Nat := fun b => if b = 0 then 16 else if b = 1 then 128 else if b = 2 then 512 else
  if b = 3 then 48 else 0x1000

theorem mW_blocks (b : BlockId) (blk : Block) (hb : mW.blocks b = some blk) :
    (b = 0 ∧ blk = Mem.setBytes (blkOf vaListTy 24 8 16) 0 wBytes) ∨ (b = 1 ∧ blk = blkOf .untyped 176 16 128) ∨
      (b = 2 ∧ blk = blkOf .untyped 32 16 512) ∨ (b = 3 ∧ blk = blkOf vaListTy 24 8 48) ∨ (b = 4 ∧ blk = blk4) := by
  by_cases h0 : b = 0
  · subst h0; simp [mW, Mem.setAt, Mem.update, base] at hb; exact .inl ⟨rfl, hb.symm⟩
  by_cases h1 : b = 1
  · subst h1; simp [mW, Mem.setAt, Mem.update, base] at hb; exact .inr (.inl ⟨rfl, hb.symm⟩)
  by_cases h2 : b = 2
  · subst h2; simp [mW, Mem.setAt, Mem.update, base] at hb; exact .inr (.inr (.inl ⟨rfl, hb.symm⟩))
  by_cases h3 : b = 3
  · subst h3; simp [mW, Mem.setAt, Mem.update, base] at hb; exact .inr (.inr (.inr (.inl ⟨rfl, hb.symm⟩)))
  by_cases h4 : b = 4
  · subst h4; simp [mW, Mem.setAt, Mem.update, base] at hb; exact .inr (.inr (.inr (.inr ⟨rfl, hb.symm⟩)))
  simp [mW, Mem.setAt, Mem.update, base, h0, h1, h2, h3, h4] at hb

theorem consistent_W : Mem.Consistent mW plW := by
  refine ⟨fun b blk hb => ?_, fun b b' blk blk' hne hb hb' _ _ => ?_, fun _ hc => by simp [mW, Mem.setAt, Mem.update, base] at hc⟩
  · rcases mW_blocks b blk hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp [plW, blk4, blkOf, Mem.setBytes, Mem.addrBound, Block.Fits]
  · rcases mW_blocks b blk hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases mW_blocks b' blk' hb' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp_all [plW, blk4, blkOf, Mem.setBytes]

theorem bounded_W : Mem.Bounded mW plW := by
  intro b blk hb
  rcases mW_blocks b blk hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp [plW, blk4, blkOf, Mem.setBytes, Mem.addrBound]

/-- `0x1000` is a valid address for block 4: aligned, inside the address
space, clear of the placed blocks. -/
theorem validW : Mem.ValidAddr mW 4 blk4 0x1000 := by
  refine ⟨by decide, by decide, by decide, fun b' blk' a' hne hb' ha' _ => ?_, plW,
    Mem.placement_of_bounded consistent_W bounded_W, rfl⟩
  rcases mW_blocks b' blk' hb' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp_all [blk4, blkOf, Mem.setBytes] <;> omega

/-- **`mP` is a placement of `mW`'s reveals** (`Mem.RevealMore`). -/
theorem reveal_mP : Mem.RevealMore mW mP := .step (.fresh rfl rfl rfl validW) .refl

/-- The fragments of `gp_offset`. -/
def frags4 : List AByte := (List.range 4).map fun i => .frag (.blk 4 0 .whole) i

/-- Exposing fragments of a pointer to block 4, once it is placed, keeps
it placed there and changes no other block. -/
theorem expose4 {M m' : Mem} {bs : List AByte} (h : Mem.ExposeFrags M bs m') :
    (∀ x ∈ bs, ∃ i, x = .frag (.blk 4 0 .whole) i) → ∀ {B : Block}, M.blocks 4 = some B → B.alive = true →
      B.addr = some 0x1000 →
      (∃ B', m'.blocks 4 = some B' ∧ B'.alive = true ∧ B'.addr = some 0x1000) ∧ ∀ b, b ≠ 4 → m'.blocks b = M.blocks b := by
  induction h with
  | nil => intro _ B h4 hal ha; exact ⟨⟨B, h4, hal, ha⟩, fun _ _ => rfl⟩
  | @fragLive m m₁ m₂ p i bs v _ hp _ ih =>
    intro hbs B h4 hal ha
    obtain ⟨j, hj⟩ := hbs _ (List.mem_cons_self ..)
    cases hj
    change Mem.PtrToInt m (.blk 4 0 .whole) m₁ v at hp
    cases hp with
    | blk _ _ he =>
      cases he with
      | mk hr hb' =>
        cases hr with
        | known _ _ _ =>
          rw [h4] at hb'; cases hb'
          obtain ⟨h₁, h₂⟩ := ih (fun x hx => hbs x (List.mem_cons_of_mem _ hx))
            (B := { B with exposed := true }) (by simp [Mem.update]) hal ha
          exact ⟨h₁, fun b hb => by rw [h₂ b hb]; simp [Mem.update, hb]⟩
        | fresh h4' _ hn => rw [h4] at h4'; cases h4'; rw [ha] at hn; cases hn
  | fragDead hl _ _ _ =>
    intro hbs B h4 hal _
    obtain ⟨j, hj⟩ := hbs _ (List.mem_cons_self ..)
    cases hj
    exact absurd ⟨B, h4, hal⟩ hl
  | other hne _ _ =>
    intro hbs
    obtain ⟨j, hj⟩ := hbs _ (List.mem_cons_self ..)
    exact absurd hj (hne _ _)

/-- Once block 4 is at `0x1000`, `gp_offset`'s fragments are the integer
bytes of that address. -/
theorem intBytes4 {m : Mem} {B : Block} (h4 : m.blocks 4 = some B) (ha : B.addr = some 0x1000) :
    m.intBytes frags4 = some [0, 0x10, 0, 0] := by
  simp [frags4, Mem.intBytes, Mem.intByte, Mem.fragAddr, Mem.norm, h4, ha, List.range_succ]
  decide

def B0 : Block := Mem.setBytes (blkOf vaListTy 24 8 16) 0 wBytes

theorem mP_b0 : mP.blocks 0 = some B0 := rfl
theorem mP_b2 : mP.blocks 2 = some (blkOf .untyped 32 16 512) := rfl
theorem mP_b4 : mP.blocks 4 = some { blk4 with addr := some 0x1000 } := rfl

theorem B0_gp : Mem.getBytes B0 0 4 = frags4 := by decide
theorem B0_ovf : Mem.getBytes B0 (0 + 8) 8 = ptrFrags (.blk 2 32 .whole) := by decide
theorem B0_reg : Mem.getBytes B0 (0 + 16) 8 = ptrFrags (.blk 1 0 .whole) := by decide

/-- At `mP`, `gp_offset` reads as 4096 and `overflow_arg_area` as the end
of the overflow area; the reading changes only block 4. -/
theorem get_mP {b off m₁ gp ovf reg} (h : VaListGet mP ap b off m₁ gp ovf reg) :
    gp = 4096 ∧ ovf = .blk 2 32 .whole ∧ ∀ b', b' ≠ 4 → m₁.blocks b' = mP.blocks b' := by
  cases h with
  | mk hR hb hd₁ hd₂ hd₃ =>
    cases hR
    rw [mP_b0] at hb; cases hb
    rw [B0_gp] at hd₁
    rw [B0_ovf] at hd₂
    rw [B0_reg] at hd₃
    obtain ⟨e₂, rfl⟩ := field_frags_eq hd₂
    obtain ⟨e₃, rfl⟩ := field_frags_eq hd₃
    subst e₃; subst e₂
    have hfr : ∀ x ∈ frags4, ∃ i, x = .frag (.blk 4 0 .whole) i := by
      intro x hx; simp only [frags4, List.mem_map] at hx; obtain ⟨i, -, rfl⟩ := hx; exact ⟨i, rfl⟩
    change Mem.Decode mP _ _ _ _ at hd₁
    cases hd₁ with
    | int he hi =>
      obtain ⟨⟨B', h4', -, ha'⟩, hrest⟩ := expose4 he hfr mP_b4 rfl rfl
      rw [intBytes4 h4' ha'] at hi; cases hi
      exact ⟨by decide, rfl, hrest⟩

/-- `va_arg(ap, int)`. -/
abbrev iW : Instr := .vaArg (t := .int .b32 true) ⟨2⟩ (.temp ⟨1⟩) false

/-- **At the placement `mP`, `va_arg(ap, int)` has no step**: `gp_offset`
is 4096, past the register save area, and the overflow area has no
byte left. -/
theorem no_step_at_placement (X : Cfg.Ctx) : ¬ ∃ ρ' m', InstrStep X ρAp iW mP ρ' m' := by
  rintro ⟨ρ', m', h⟩
  cases h with
  | vaArgReg _ hp hg hle =>
    cases hp
    obtain ⟨rfl, -, -⟩ := get_mP hg
    exact absurd hle (by decide)
  | vaArgOvf _ hp hg _ hc hl =>
    cases hp
    obtain ⟨-, rfl, hrest⟩ := get_mP hg
    cases hc with
    | blk hn =>
      cases hn
      cases hl with
      | mk hR _ _ =>
        change Mem.Resolve _ (.blk 2 32 .whole) _ _ _ _ at hR
        cases hR with
        | blk hb _ _ hsz =>
          have hcm : ∀ m : Mem, m.commit (.blk 2 32 .whole) true = m := fun _ => rfl
          rw [hcm, hrest 2 (by decide), mP_b2] at hb
          cases hb
          exact absurd hsz (by decide)
    | ambLo hn => cases hn
    | ambHi hn => cases hn
  | vaArgSse h0 => cases h0
  | vaArgSseOvf h0 => cases h0

/-- **`va_arg(ap, int)` goes wrong** (`Lc.Step.vaArgPlacedUB`), in any
activation whose temporaries are `ρAp`: it has no step at the placement
`mP` of `mW`'s reveals. -/
theorem lc_vaArg_wrong {us : List Lc.Unit} {E : EnvSpec} {log : List Event} {a : Lc.Act} {k : Lc.Cont}
    {stk : List Lc.Frame} (ht : a.temps = ρAp) :
    Lc.Step us E log (.stmt (.instr iW) k a stk mW) none .wrong :=
  .vaArgPlacedUB rfl reveal_mP (by rw [ht]; exact no_step_at_placement _)

end VerifiedCC.IR.SemTestsVaPlaced
