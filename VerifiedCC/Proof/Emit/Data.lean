/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Backend.X64

/-!
# Emission: the data bytes (towards `Emit.data`)

`Emit.data` (COMPILER-ARCH.md, section 3.5; lane C's `Bridge.init` uses
it): the initial bytes of our units' data in a linked image are the
encodings of the `DataItem`s at the linked addresses. This file has its
item-level part: the model directive emission gives each item
(`dataItem`), placed anywhere in a linked program `L`, has as its bytes
(`Link.Linked.dirBytes`) the item's encoding (`itemBytes`) — for
integers, floating-point bit patterns and zero fill exactly
(`dirBytes_dataItem`), and for an address word by the relocation
arithmetic of `Link.Linked.wordBytes` (its unfolding to `S + A` is
owed). The placement part (each object's label at its section's base
plus the offset `EItem.lower` computes, and the padding zero) is owed
with `Emit.correct`'s placement lemmas.
-/

namespace VerifiedCC.Proof.Emit

open VerifiedCC.Backend.X64 VerifiedCC.Target

/-- The encoding of an initialiser item emitted without a relocation. -/
def itemBytes : LeanCFrontend.Ast.DataItem → Option (List UInt8)
  | .zeros n => some (List.replicate n 0)
  | .int w v => some (VerifiedAsm.Item.leBytes w v).toList
  | .float32 b => some (VerifiedAsm.Item.leBytes 4 b.toNat).toList
  | .float64 b => some (VerifiedAsm.Item.leBytes 8 b.toNat).toList
  | .float80 b => some (VerifiedAsm.Item.leBytes 16 b.toNat).toList
  | .float128 b => some (VerifiedAsm.Item.leBytes 16 b.toNat).toList
  -- Emitted as eight zero bytes (`dataItem`; not reached when compiling an
  -- intake-accepted unit, as the intake refuses a label's address).
  | .labelAddr .. => some (List.replicate 8 0)
  | .addr _ _ => none

/-- The model directive of an item emitted without a relocation has the item's bytes,
wherever it is placed. -/
theorem dirBytes_dataItem (L : Link.Linked) (o : VerifiedCC.Compile.Opts) (u : Mx.Unit)
    (it : LeanCFrontend.Ast.DataItem) (bs : List UInt8) (h : itemBytes it = some bs) (a : Nat) :
    ∃ sd ∈ (EItem.lower 0 [dataItem o u it]).2, L.dirBytes sd a = some bs := by
  cases it with
  | zeros n =>
    simp only [itemBytes, Option.some.injEq] at h; subst h
    refine ⟨Link.blank n, by simp [EItem.lower, dataItem], ?_⟩
    by_cases hn : n = 0
    · subst hn; simp [Link.Linked.dirBytes, Link.blank]
    · simp [Link.Linked.dirBytes, Link.blank, ByteArray.size_empty, Ne.symm hn]
  | int w v | float32 v | float64 v | float80 v | float128 v =>
    simp only [itemBytes, Option.some.injEq] at h; subst h
    refine ⟨_, by simp only [EItem.lower, dataItem]; exact List.mem_singleton_self _, ?_⟩
    simp [Link.Linked.dirBytes, dirSize]
  | labelAddr =>
    simp only [itemBytes, Option.some.injEq] at h; subst h
    refine ⟨Link.blank 8, by simp [EItem.lower, dataItem], ?_⟩
    simp [Link.Linked.dirBytes, Link.blank, ByteArray.size_empty]
  | addr => simp [itemBytes] at h

end VerifiedCC.Proof.Emit
