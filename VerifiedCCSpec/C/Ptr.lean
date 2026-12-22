/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/

/-!
# Pointer values and abstract bytes of the C semantics

The data the C semantics' memory model is built on: block identifiers,
pointer values, abstract bytes and the recorded placement constraints.
They are copied from the milestone-2 spike (`VerifiedCCSpec/Spike/Mem.lean`),
which keeps its own copies, unchanged with its proofs, so that the C
semantics can change its pointer representation without touching the
spike (docs/design/SUBOBJECT-PTR.md, section 2.1, slice S0; #599's
minimal separation, which C17-PROFILE's PR 4 also waits for). This
module holds data only.
-/

namespace VerifiedCC.C

/-- Block identifiers. Fresh identifiers are never reused. -/
abbrev BlockId := Nat

/-- Pointer values. -/
inductive Ptr where
  /-- Provenance `b`, byte offset `off`, with `off ≤ size b`. -/
  | blk (b : BlockId) (off : Nat)
  /-- Empty provenance, address `a`. The null pointer is `addr 0`. -/
  | addr (a : BitVec 64)
  /-- TS 6010 user disambiguation: an integer-to-pointer conversion of an
  address that is one past the end of exposed block `b₁` and the start of
  exposed block `b₂`. The first use that tells them apart picks one, and
  memory records the pick under the ambiguity identifier `i` (one per
  conversion; copies of the value share it), so every later use, of this
  value or of any copy, agrees (`Mem.norm`). -/
  | amb (b₁ b₂ : BlockId) (i : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- Abstract bytes. -/
inductive AByte where
  /-- An indeterminate byte. -/
  | undef
  | int (v : BitVec 8)
  /-- Byte `i` (`i < 8`, little-endian) of the representation of `p`. -/
  | frag (p : Ptr) (i : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- A recorded pointer comparison whose result was unspecified: `p == q`
returned `eq` (`Mem.observe`). Every later placement must agree with it. -/
structure PlaceCon where
  p : Ptr
  q : Ptr
  eq : Bool

end VerifiedCC.C
