/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.IR.Lc.Sem

/-!
# Facts about `Lc`'s jumps

What `keptPart` keeps and leaves of a jump's path, how `Enter` builds
the continuation at its target, and how `seek` finds it
(`Lc.Stmt.cands`).
-/

namespace VerifiedCC.IR.Lc

open VerifiedCC.C

/-- The rest of the path that `keptPart` leaves to enter is a suffix of
the path. -/
theorem keptPart_suffix (a : Act) (keep : List BlockId) :
    ∀ {fs : List PathFrame} {k k₁ : Cont} {rest : List PathFrame},
      keptPart a keep fs k = (k₁, rest) → ∃ pre, fs = pre ++ rest
  | [], _, _, _, h => by simp only [keptPart, Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h; exact ⟨[], rfl⟩
  | .seq _ :: fs, _, _, _, h => by
    simp only [keptPart] at h
    obtain ⟨pre, rfl⟩ := keptPart_suffix a keep h; exact ⟨_ :: pre, rfl⟩
  | .block :: fs, _, _, _, h => by
    simp only [keptPart] at h
    obtain ⟨pre, rfl⟩ := keptPart_suffix a keep h; exact ⟨_ :: pre, rfl⟩
  | .loop _ :: fs, _, _, _, h => by
    simp only [keptPart] at h
    obtain ⟨pre, rfl⟩ := keptPart_suffix a keep h; exact ⟨_ :: pre, rfl⟩
  | .scope ss :: fs, k, _, _, h => by
    simp only [keptPart] at h
    split at h
    · obtain ⟨pre, rfl⟩ := keptPart_suffix a keep h; exact ⟨_ :: pre, rfl⟩
    · simp only [Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h; exact ⟨[], rfl⟩

end VerifiedCC.IR.Lc
