/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.C.Step

/-!
# The end of the environment's write access to a call out's buffer

Facts about `C.Mem.endEnvWrite` (Quake Q5 PR C2, F2), which `C.Step.extRet`
applies to the memory it resumes with: it sets `Block.envNoWrite` on the
call's result buffer, if it has one, and changes nothing else. Every field
of the memory but `blocks` is the same (`endEnvWrite_next`, ...), each block
is the same but for `envNoWrite` (`endEnvWrite_blocks`), and with no buffer
it is the identity (`endEnvWrite_none`).
-/

namespace VerifiedCC.C.Mem

/-- With no result buffer the memory is unchanged. -/
@[simp] theorem endEnvWrite_none (m : Mem) : m.endEnvWrite none = m := rfl

/-- `endEnvWrite` changes a block's `envNoWrite` only: block `b` after it
is block `b` before it, or that block with the flag set. -/
theorem endEnvWrite_blocks (m : Mem) (p : Option Ptr) (b : BlockId) :
    (m.endEnvWrite p).blocks b = m.blocks b ∨
      (m.endEnvWrite p).blocks b = (m.blocks b).map ({ · with envNoWrite := true }) := by
  rcases p with _ | (⟨b', _, _⟩ | _ | _) <;> simp only [endEnvWrite, true_or]
  by_cases h : b = b' <;> simp [h]

/-- `endEnvWrite` keeps every field of a block other than `envNoWrite`:
any property `P` of blocks that ignores the flag holds of block `b` after
it exactly when it holds before. -/
theorem endEnvWrite_blocks_map {m : Mem} {p : Option Ptr} {b : BlockId} {P : Option Block → Prop}
    (hP : ∀ ob, P (ob.map ({ · with envNoWrite := true })) ↔ P ob) :
    P ((m.endEnvWrite p).blocks b) ↔ P (m.blocks b) := by
  rcases endEnvWrite_blocks m p b with h | h <;> rw [h]
  exact hP _

/-- A block after `endEnvWrite` is a block before it, perhaps with the
flag set. -/
theorem endEnvWrite_blocks_some {m : Mem} {p : Option Ptr} {b : BlockId} {blk' : Block}
    (h : (m.endEnvWrite p).blocks b = some blk') :
    ∃ blk, m.blocks b = some blk ∧ (blk' = blk ∨ blk' = { blk with envNoWrite := true }) := by
  rcases endEnvWrite_blocks m p b with e | e <;> rw [e] at h
  · exact ⟨blk', h, .inl rfl⟩
  · cases hb : m.blocks b with
    | none => rw [hb] at h; cases h
    | some blk => rw [hb] at h; cases h; exact ⟨blk, rfl, .inr rfl⟩

/-- A block before `endEnvWrite` is a block after it, perhaps with the
flag set. -/
theorem blocks_endEnvWrite_some {m : Mem} {p : Option Ptr} {b : BlockId} {blk : Block}
    (h : m.blocks b = some blk) :
    (m.endEnvWrite p).blocks b = some blk ∨ (m.endEnvWrite p).blocks b = some { blk with envNoWrite := true } := by
  rcases endEnvWrite_blocks m p b with e | e <;> rw [e, h]
  · exact .inl rfl
  · exact .inr rfl

section fields
variable (m : Mem) (p : Option Ptr)

@[simp] theorem endEnvWrite_next : (m.endEnvWrite p).next = m.next := by
  rcases p with _ | (_ | _ | _) <;> rfl
@[simp] theorem endEnvWrite_clock : (m.endEnvWrite p).clock = m.clock := by
  rcases p with _ | (_ | _ | _) <;> rfl
@[simp] theorem endEnvWrite_ambChoice : (m.endEnvWrite p).ambChoice = m.ambChoice := by
  rcases p with _ | (_ | _ | _) <;> rfl
@[simp] theorem endEnvWrite_ambRep : (m.endEnvWrite p).ambRep = m.ambRep := by
  rcases p with _ | (_ | _ | _) <;> rfl
@[simp] theorem endEnvWrite_ambNext : (m.endEnvWrite p).ambNext = m.ambNext := by
  rcases p with _ | (_ | _ | _) <;> rfl
@[simp] theorem endEnvWrite_constraints : (m.endEnvWrite p).constraints = m.constraints := by
  rcases p with _ | (_ | _ | _) <;> rfl
@[simp] theorem endEnvWrite_extCalls : (m.endEnvWrite p).extCalls = m.extCalls := by
  rcases p with _ | (_ | _ | _) <;> rfl
@[simp] theorem endEnvWrite_vaSlots : (m.endEnvWrite p).vaSlots = m.vaSlots := by
  rcases p with _ | (_ | _ | _) <;> rfl
@[simp] theorem endEnvWrite_vaLive : (m.endEnvWrite p).vaLive = m.vaLive := by
  rcases p with _ | (_ | _ | _) <;> rfl
@[simp] theorem endEnvWrite_retMasks : (m.endEnvWrite p).retMasks = m.retMasks := by
  rcases p with _ | (_ | _ | _) <;> rfl
@[simp] theorem endEnvWrite_handoffViews : (m.endEnvWrite p).handoffViews = m.handoffViews := by
  rcases p with _ | (_ | _ | _) <;> rfl
@[simp] theorem endEnvWrite_handedOff : (m.endEnvWrite p).handedOff = m.handedOff := by
  rcases p with _ | (_ | _ | _) <;> rfl
@[simp] theorem endEnvWrite_loaderOn : (m.endEnvWrite p).loaderOn = m.loaderOn := by
  rcases p with _ | (_ | _ | _) <;> rfl

end fields

end VerifiedCC.C.Mem
