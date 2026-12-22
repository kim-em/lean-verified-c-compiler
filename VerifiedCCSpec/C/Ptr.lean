/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LeanCFrontend.Check.WellTyped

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
subobject part of its provenance (`PtrSub`): the bytes it may range
over (`Bound`), how an lvalue chain designated its object (`Des`) and
its identity evidence (`Ev`) (SUBOBJECT-PTR section 2.2, slice S2a).
The types they mention are the frontend's (`QualType`, with its
`DecidableEq` from `Check/WellTyped.lean`, and `SubobjectStep`). The
constructors that compute them are in `C/PtrSub.lean`. Every `.blk`
and `.amb` pointer the semantics makes has `PtrSub.whole` (an `.addr`
has no sub), for two reasons: no rule calls those constructors yet,
and every pointer that enters from outside is whole (a foreign startup
fragment, `EnvBytes`, and any other startup slot a contract sees,
`InitMem.fragsWhole`; an initialiser's relocation; `argv`; a pointer
from integer bytes or an ABI value, `Mem.IntToPtr`,
`Mem.IntToFunPtr`). The sub is still part of a pointer's structural
equality, so `Mem.wholePtr`, `Mem.WordReach` and `heldBytes`
would tell apart fragments of pointers with different subs if any were
present. Recorded comparisons are over locations.
-/

namespace VerifiedCC.C

open LeanCFrontend.Ast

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

/-- The bytes `[lo, hi)` of its block that a pointer may range over.
Arithmetic stays within `[lo, hi]` (one past included, C17 6.5.6p8),
and an access within `[lo, hi)` (SUBOBJECT-PTR section 2.2). -/
structure Bound where
  lo : Nat
  hi : Nat
  deriving DecidableEq, Repr, Inhabited

/-- How an lvalue chain designated an object (SUBOBJECT-PTR section
2.2): a root view (an object of type `ty`, in unit `unit`'s tables, at
byte `at` of the block, whose storage ends at byte `lim`), and the path
from it (`SubobjectStep`s, outermost first, in `unit`'s indices).
* `elems`: the pointer ranges over the elements of the array at `path`
  (after a decay), rather than designating the object at `path`.
* `chr`: the pointer took a character view since a constructor last
  reset it: a conversion to a character type (section 3.5, case 1) or a
  character reload (section 3.6). Member selection and a decay that
  builds a new designation clear it.
* `top`: the bound of the root view itself: the object's range for a
  root of section 3.1, the base's bound for a fresh root; `none` is the
  whole block.
* `part`: the pointer was formed by `__real__` or `__imag__` (section
  3.2, *Complex parts*).
* `fresh`: the root is a view that member selection, decay or a complex
  part's formation made through a base whose designation did not
  resolve (or whose member step did not translate into the
  designation's unit), not an object, so no bound is computed from it:
  every bound derived from it is `top` (section 3, *Positive
  witnesses*).
Whether an array on `path` is flexible-like is not recorded: it is a
function of `ty`, `path` and the program's one trailing-array level
(section 3.8, *One declared view*). -/
structure Des where
  «at» : Nat
  lim : Nat
  unit : Nat
  ty : QualType
  path : List SubobjectStep
  elems : Bool
  chr : Bool
  top : Option Bound
  part : Bool
  fresh : Bool
  deriving DecidableEq, Repr, Inhabited

/-- Identity evidence (SUBOBJECT-PTR section 3.5, *Identity evidence*):
what a pointer was just before a conversion to a `void` pointer type
widened it: its pointee type `ty` (in the tables of the unit the full
expression acts in, with its evaluated dimension vector `dims`), its
bound and its designation. It lives only on a value of `void` pointer
type within one full expression (and on the transient `void`
designator of `&*` on it, 6.5.3.2p3): a conversion from that `void`
pointer type back to a type that matches `ty` restores `bound` and
`des` together, `des` with `part := false` (C17 6.3.2.3p1, p7; section
3.5, case 4's first branch);
conversions between `void` pointer types and the value moves of section
3.5 keep it; every other step clears it. -/
structure Ev where
  ty : QualType
  dims : List (Option Nat)
  bound : Bound
  des : Option Des
  deriving DecidableEq, Repr, Inhabited

/-- The subobject part of a pointer's provenance (SUBOBJECT-PTR section
2.2). `bound = none`: the bound is the whole block. `des = none`: no
designation is known. `ev`: identity evidence, set only on a widened
pointer. -/
structure PtrSub where
  bound : Option Bound
  des : Option Des
  ev : Option Ev
  deriving DecidableEq, Repr, Inhabited

/-- The subobject part of a pointer that records no subobject narrower
than its block: its range is the whole block, with no designation and
no evidence. Whether a use of the pointer is allowed is up to that
use's own rule. -/
def PtrSub.whole : PtrSub := ⟨none, none, none⟩

/-- The same subobject part without identity evidence: what a store, a
load and every step but the evidence-keeping ones of SUBOBJECT-PTR
section 3.5 leave of it. -/
def PtrSub.clearEv (s : PtrSub) : PtrSub := { s with ev := none }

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
