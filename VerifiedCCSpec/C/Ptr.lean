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
  exposed block `b₂`. While both are alive, the first use that tells them
  apart picks one, and memory records the pick (`Mem.commit`) under the
  representative of `i`'s class (`Mem.ambRep`): `i` is the ambiguity
  identifier, one per conversion, which copies of the value share, and a
  relational comparison can link two identifiers into one class
  (`Mem.link`, `Mem.SameObj.ambLink`). Every later use of this value, of
  a copy, or of a linked value follows the pick (`Mem.choiceOf`,
  `Mem.norm`). If a candidate's lifetime ends while no pick is recorded
  (6.2.4p2), `Mem.norm` reads the value, without recording a pick, as
  `b₂`'s start if only `b₂` is alive, and otherwise as one past `b₁`. -/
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

/-- A recorded pointer comparison: `p == q` had the equality bit `eq`
(`Mem.observe`; `!=` records the equality bit too). Comparisons are
recorded whether or not the result was determinate (C17 6.5.9p6); what
matters is the ones whose result depends on where blocks are placed.
Every later placement must agree with each recorded comparison. -/
structure PlaceCon where
  p : Ptr
  q : Ptr
  eq : Bool

end VerifiedCC.C
