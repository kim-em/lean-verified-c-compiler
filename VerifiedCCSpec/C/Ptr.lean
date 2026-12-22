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

A pointer value is a location (`Loc`, which has the constructors of the
spike's pointer type `Spike.Ptr`) and, when it has provenance, the
subobject part of its provenance (`PtrSub`). For now `PtrSub` has no
fields, so every `Loc` is the location (`Ptr.loc`) of exactly one `Ptr`
(SUBOBJECT-PTR section 8, *The subsingleton stage*, slice S1). Recorded
comparisons are over locations.
-/

namespace VerifiedCC.C

/-- Block identifiers. Fresh identifiers are never reused. -/
abbrev BlockId := Nat

/-- Where a pointer is, without the subobject part of its provenance:
what placements, recorded comparisons, the environment and the flat
memory see. -/
inductive Loc where
  /-- Provenance `b`, byte offset `off`. Any offset can be represented;
  which offsets an operation accepts is that operation's premise. -/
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

/-- The subobject part of a pointer's provenance. It has no fields yet
(SUBOBJECT-PTR section 8, *The subsingleton stage*); slice S2a adds the
pointer's bound, designation and identity evidence (section 2.2). -/
structure PtrSub where
  deriving DecidableEq, Repr, Inhabited

/-- The subobject part of a pointer that records no subobject narrower
than its block: its range is the whole block. Whether a use of the
pointer is allowed is up to that use's own rule. -/
def PtrSub.whole : PtrSub := ⟨⟩

/-- Pointer values: a location (`Ptr.loc`, see `Loc`) and, for a pointer
with provenance, the subobject part of its provenance. -/
inductive Ptr where
  /-- `Loc.blk b off`, with the pointer's `PtrSub`. -/
  | blk (b : BlockId) (off : Nat) (sub : PtrSub)
  /-- `Loc.addr a`. The null pointer is `addr 0`. -/
  | addr (a : BitVec 64)
  /-- `Loc.amb b₁ b₂ i`; `sub` is the pointer's `PtrSub` when it resolves
  to the start of `b₂`, and resolving to the end of `b₁` gives
  `PtrSub.whole` (SUBOBJECT-PTR section 3.2, *An ambiguous base*). -/
  | amb (b₁ b₂ : BlockId) (i : Nat) (sub : PtrSub)
  deriving DecidableEq, Repr, Inhabited

/-- A pointer's location. -/
@[simp] def Ptr.loc : Ptr → Loc
  | .blk b off _ => .blk b off
  | .addr a => .addr a
  | .amb b₁ b₂ i _ => .amb b₁ b₂ i

/-- Abstract bytes. -/
inductive AByte where
  /-- An indeterminate byte. -/
  | undef
  | int (v : BitVec 8)
  /-- Byte `i` (`i < 8`, little-endian) of the representation of `p`. -/
  | frag (p : Ptr) (i : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- A recorded pointer comparison: `p == q` had the equality bit `eq`
(`Mem.observe`; `!=` records the equality bit too). Which pointers
compare equal is C17 6.5.9p6's; that the record holds only the two
pointers' locations, not their `PtrSub`s, and that every outcome is
recorded, determinate or not, is the model's (`Mem.PtrEq`,
`Mem.observe`): what matters is the outcomes that depend on where
blocks are placed. Every later placement must agree with each recorded
comparison. -/
structure PlaceCon where
  p : Loc
  q : Loc
  eq : Bool

end VerifiedCC.C
