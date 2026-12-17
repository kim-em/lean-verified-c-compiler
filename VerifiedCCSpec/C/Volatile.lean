/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.C.Subobject

/-!
# Objects with a volatile part

Which bytes of an object are those of its volatile-qualified subobjects
(`volRanges`). The block of an object records those bytes
(`Mem.Block.volatile`). An access through a non-volatile lvalue to an
object defined `volatile` is undefined (C17 6.7.3p6, `RedUB.volObj`;
docs/C-SEMANTICS.md, *Volatile accesses*): judged by the designation
when the lvalue names its object (`VolTouch`, `namedObj`: `u.i = 1`
beside a volatile `u.v` touches nothing, though the two share bytes),
and by these bytes only otherwise, through a pointer. Which bytes a
whole copy of a structure or union accesses (`aggCopyRanges`).
-/

namespace VerifiedCC.C

open CFrontend CFrontend.Ast

/-- The byte range `[lo, hi)` shifted by `k`. -/
def shiftRange (k : Nat) (r : Nat × Nat) : Nat × Nat := (k + r.1, k + r.2)

/-- The size of an object of type `t`, arrays of arrays included: a
fixed array is its length times its element's size. A floating,
complex or atomic type takes its storage size whether or not its values
are modelled (x86-64 `long double`, 16 bytes). An enumerated type has
none here (the table of enumerated types is not at hand;
`compRanges`). -/
def typeSize (T : Target) (cs : Array Composite) : QualType → Option Nat
  | .mk (.array e (.fixed n)) _ _ => (typeSize T cs e).map (n * ·)
  | .mk (.float k) _ _ => some (T.floatLayout k).size
  | .mk (.complex k) _ _ => some (T.complexLayout k).size
  | .mk (.atomic _ sz _) _ _ => some sz
  | .mk t _ _ => objSize T cs t

/-- All of an object of `size` bytes, as ranges. -/
def wholeRange (size : Nat) : List (Nat × Nat) := if size = 0 then [] else [(0, size)]

/-- Add the range `r` in front of the ranges `rs`, joined with each of
the first of them that it overlaps or meets. -/
def pushRange (r : Nat × Nat) : List (Nat × Nat) → List (Nat × Nat)
  | s :: rs => if s.1 ≤ r.2 ∧ r.1 ≤ s.2 then pushRange (min r.1 s.1, max r.2 s.2) rs else r :: s :: rs
  | [] => [r]

/-- `volRanges`, with the ranges of each structure or union of the table
(relative to its start) given by `tab`. An array of elements `typeSize`
does not size (an enumerated type) with a volatile part has all its
bytes. -/
def volRangesWith (T : Target) (cs : Array Composite) (tab : Array (List (Nat × Nat))) (size : Nat) :
    QualType → List (Nat × Nat)
  | .mk (.array e _) q _ =>
    if q.volatile then wholeRange size else
    match typeSize T cs e with
    | some sz =>
      if sz = 0 then [] else
      let rs := volRangesWith T cs tab sz e
      if rs = [] then []
      else if rs = [(0, sz)] then wholeRange (size / sz * sz)
      else ((List.range (size / sz)).flatMap fun k => rs.map (shiftRange (k * sz))).foldr pushRange []
    | none => if hasVolatile e then wholeRange size else []
  | .mk (.composite c) q _ => if q.volatile then wholeRange size else tab.getD c []
  | .mk _ q _ => if q.volatile then wholeRange size else []

/-- The ranges of `a` and of `b`, merged by their starts (both in order,
as `volRanges` gives them), joined where they overlap or meet. The bytes
are those of `a` and `b` whatever the order; the order only keeps the
list short. -/
def mergeRanges : Nat → List (Nat × Nat) → List (Nat × Nat) → List (Nat × Nat)
  | 0, a, b => a ++ b
  | _ + 1, [], b => b
  | _ + 1, a, [] => a
  | fuel + 1, x :: a, y :: b =>
    if x.1 ≤ y.1 then pushRange x (mergeRanges fuel a (y :: b)) else pushRange y (mergeRanges fuel (x :: a) b)

/-- Where the member of `d` at offset `off` ends at the latest: the next
member's offset, or the end of `d`. -/
def memberEnd (d : Composite) (off : Nat) : Nat :=
  if d.isUnion then d.size
  else d.members.toList.foldl (fun e m => if off < m.offset ∧ m.offset < e then m.offset else e) d.size

/-- The ranges of a structure or union `d`, those of each member at its
offset, with those of the structures and unions it contains given by
`tab`. A structure's members are in order of their offsets (C17
6.7.2.1p15), so their ranges are too, and those that meet are joined
(`pushRange`); a union's share their bytes, and are merged
(`mergeRanges`), so nesting unions does not multiply ranges. A flexible
array member has the elements that fit in the structure's size (C17
6.7.2.1p18: as if it were the longest array that does not make the
structure larger). A volatile member of another type `typeSize` does
not size (an enumerated type) takes every byte up to the next member,
its padding included, and a flexible array member of such elements
every byte to the end of the structure. A volatile bit-field has the
bytes its bits are in (its storage unit's layout, from the frontend),
shared with any other bit-field in them; an unnamed one is padding, not
a member (C17 6.7.2.1p12), and has none. -/
def compRanges (T : Target) (cs : Array Composite) (tab : Array (List (Nat × Nat))) (d : Composite) :
    List (Nat × Nat) :=
  let each := d.members.toList.map fun m =>
    if m.bitField.isNone then
      match typeSize T cs m.type with
      | some n => (volRangesWith T cs tab n m.type).map (shiftRange m.offset)
      | none =>
        match m.type with
        | .mk (.array _ .incomplete) _ _ => (volRangesWith T cs tab (d.size - m.offset) m.type).map (shiftRange m.offset)
        | _ => if hasVolatile m.type then [(m.offset, memberEnd d m.offset)] else []
    else match m.bitField with
      | some bf =>
        if hasVolatile m.type ∧ 0 < bf.width ∧ m.name.isSome then
          [(bf.unitOffset + bf.bitPos / 8, bf.unitOffset + (bf.bitPos + bf.width + 7) / 8)]
        else []
      | none => []
  if d.isUnion then each.foldl (fun acc rs => mergeRanges (acc.length + rs.length + 1) acc rs) []
  else each.flatten.foldr pushRange []

/-- The value of entry `c` of the composite table `cs`, by `f` from the
values of the entries `deps d` it needs, each computed once and kept in
`memo`: work in the entries reached, not in the table. `base d` past
`fuel` levels (a table whose entries held themselves by value, which no
C program has; `cs.size + 1` levels reach every entry otherwise), and
`dflt` for an entry outside the table. -/
def compMemo {α : Type} (cs : Array Composite) (deps : Composite → List Nat)
    (f : Composite → (Nat → α) → α) (base : Composite → α) (dflt : α) :
    Nat → Nat → List (Nat × α) → α × List (Nat × α)
  | 0, c, memo => ((cs[c]?.map base).getD dflt, memo)
  | fuel + 1, c, memo =>
    match memo.lookup c with
    | some a => (a, memo)
    | none =>
      match cs[c]? with
      | none => (dflt, memo)
      | some d =>
        let memo' := (deps d).foldl (fun m c' => (compMemo cs deps f base dflt fuel c' m).2) memo
        let a := f d fun c' => (memo'.lookup c').getD dflt
        (a, (c, a) :: memo')

/-- The structures and unions a whole read or assignment of `d` needs the
ranges of (`aggCopyOne`): a union's members'. -/
def aggCopyDeps (d : Composite) : List Nat :=
  if d.isUnion then
    d.members.toList.filterMap fun m => match m.bitField, m.type with
      | none, .mk (.composite c') _ _ => some c'
      | _, _ => none
  else []

/-- The bytes a whole read or assignment of `d` accesses, with `tab`
those of each structure and union (`aggCopyRanges`). -/
def aggCopyOne (T : Target) (cs : Array Composite) (tab : Nat → List (Nat × Nat)) (d : Composite) :
    List (Nat × Nat) :=
  if d.isUnion then
    (d.members.toList.map fun m => match m.bitField with
      | some bf =>
        if m.name.isNone then []
        else [(bf.unitOffset + bf.bitPos / 8, bf.unitOffset + (bf.bitPos + bf.width + 7) / 8)]
      | none => match m.type with
        | .mk (.composite c') _ _ => tab c'
        | t => wholeRange ((typeSize T cs t).getD d.size)).foldl
      (fun acc rs => mergeRanges (acc.length + rs.length + 1) acc rs) []
  else if d.hasFlexibleArray then wholeRange ((d.members.back?.map (·.offset)).getD d.size)
  else wholeRange d.size

/-- The bytes, from its start, that a whole read or assignment of the
structure or union `c` accesses. A structure's are all its bytes,
padding included, but those of its flexible array member, which the
assignment ignores (C17 6.7.2.1p18). A union's are those of each of its
members: a structure or union member gives its own (so a structure with
a flexible array member, which may be a union's member, 6.7.2.1p3,
leaves out that member's bytes), a bit-field the bytes its bits are in
(its storage unit's layout, from the frontend; an unnamed one none, it
is padding, 6.7.2.1p12), any other member all its bytes
(`typeSize`; all the union's when it has no size here, an enumerated
type). They are computed once for each structure or union the copy
reaches (`compMemo`), so a union whose members are two of another union
costs no more than one; a table whose unions held themselves by value
would be judged by all the bytes past `cs.size + 1` levels. These are the bytes `RedUB.volAgg` judges, not the
bytes the copy reads or writes: `Mem.LoadAgg` and `Mem.StoreAgg` copy
all `sizeof` bytes, a flexible array member's within them too
(6.7.2.1p25). -/
def aggCopyRanges (T : Target) (cs : Array Composite) (c : Nat) : List (Nat × Nat) :=
  (compMemo cs aggCopyDeps (fun d tab => aggCopyOne T cs tab d) (fun d => wholeRange d.size) [] (cs.size + 1) c []).1

/-- The structures and unions an object of type `t` holds at its top
level (itself, or its elements). -/
def topComps : QualType → List Nat
  | .mk (.array e _) _ _ => topComps e
  | .mk (.composite c) _ _ => [c]
  | _ => []

/-- Iterate `f` from `x` until it no longer changes, within `fuel`
rounds. -/
def settle {α : Type} [DecidableEq α] (f : α → α) : Nat → α → α
  | 0, x => x
  | fuel + 1, x => if f x = x then x else settle f fuel (f x)

/-- The structures and unions a member of structure or union `c` holds
at its top level. -/
def heldComps (cs : Array Composite) (c : Nat) : List Nat :=
  match cs[c]? with
  | some d => d.members.toList.flatMap (topComps ·.type)
  | none => []

/-- Visit the worklist `wl`: each entry, then the structures and unions
it holds that are neither visited nor waiting, within `fuel` visits. -/
def reachGo (cs : Array Composite) : Nat → List Nat → List Nat → List Nat
  | 0, _, vis => vis
  | _ + 1, [], vis => vis
  | fuel + 1, c :: wl, vis =>
    let new := ((heldComps cs c).filter fun c' => c' != c && !vis.contains c' && !wl.contains c').eraseDups
    reachGo cs fuel (wl ++ new) (c :: vis)

/-- The structures and unions an object of type `t` holds by value, at
any depth. Each enters the worklist once, so `cs.size + 1` visits
suffice for a table whose members name its own entries. Only these are
looked at: the cost is that of the types the object holds, not of the
unit's table. -/
def reachComps (cs : Array Composite) (t : QualType) : List Nat :=
  reachGo cs (cs.size + 1) (topComps t) []

/-- Of the structures and unions `r`, those in `v` and those a member of
which has a volatile part (`hasVolatile`) or holds one of `v`. -/
def hasVolStep (cs : Array Composite) (r v : List Nat) : List Nat :=
  r.filter fun c => v.contains c ||
    match cs[c]? with
    | some d => d.members.toList.any fun m => hasVolatile m.type || (topComps m.type).any (v.contains ·)
    | none => false

/-- The structures and unions whose ranges an object of type `t` needs:
those it holds by value, at any depth (`reachComps`), that contain a
volatile part. -/
def liveComps (cs : Array Composite) (t : QualType) : List Nat :=
  let r := reachComps cs t
  settle (hasVolStep cs r) (r.length + 1) []

/-- Refine the table `tab` of the ranges of the structures and unions
`live` until it no longer changes, within `fuel` rounds; the others have
none. -/
def volTableGo (T : Target) (cs : Array Composite) (live : List Nat) :
    Nat → Array (List (Nat × Nat)) → Array (List (Nat × Nat))
  | 0, tab => tab
  | fuel + 1, tab =>
    let tab' := live.foldl (fun a c => match cs[c]? with
      | some d => a.setIfInBounds c (compRanges T cs tab d)
      | none => a) tab
    if tab' = tab then tab else volTableGo T cs live fuel tab'

/-- The ranges, relative to its start, of each structure and union an
object of type `t` needs (`liveComps`); none when it needs none. Round
`k` is right for those that nest structures and unions at most `k - 1`
deep; the live ones nest by value at most as deep as there are of them
(a structure cannot contain itself, C17 6.7.2.1p3), so the table is
settled after one round more than there are, each visiting each member
of each once. -/
def volTable (T : Target) (cs : Array Composite) (t : QualType) : Array (List (Nat × Nat)) :=
  let live := liveComps cs t
  if live = [] then #[] else volTableGo T cs live (live.length + 1) (Array.replicate cs.size [])

/-- The bytes of an object of type `t` and `size` bytes that belong to a
volatile-qualified subobject, as ranges `[lo, hi)`: all of it when `t` is
volatile; for an array, those of each of its `size / typeSize` elements
(an array of unknown length takes the size of its block; arrays of arrays
included); for a structure or union, those of each member at its offset
(a volatile bit-field, the bytes its bits are in; `volTable`). The members
of a union share their bytes, so a non-volatile member's bytes are
volatile where a volatile member's are (docs/C-SEMANTICS.md, *Volatile
accesses*). -/
def volRanges (T : Target) (cs : Array Composite) (size : Nat) (t : QualType) : List (Nat × Nat) :=
  volRangesWith T cs (volTable T cs t) size t

/-- An access of `n > 0` bytes at offset `off` touches a byte of the
ranges `rs`. -/
def VolHit (rs : List (Nat × Nat)) (off n : Nat) : Prop :=
  0 < n ∧ ∃ r ∈ rs, r.1 < off + n ∧ off < r.2 ∧ r.1 < r.2

instance (rs : List (Nat × Nat)) (off n : Nat) : Decidable (VolHit rs off n) := by
  unfold VolHit; infer_instance

/-- An access of `n > 0` bytes at offset `off` touches a byte both of the
ranges `rs`, shifted by `lo`, and of the ranges `bs`. -/
def VolHitIn (rs : List (Nat × Nat)) (lo : Nat) (bs : List (Nat × Nat)) (off n : Nat) : Prop :=
  ∃ r ∈ rs, ∃ b ∈ bs, VolHit [(max (r.1 + lo) b.1, min (r.2 + lo) b.2)] off n

instance (rs : List (Nat × Nat)) (lo : Nat) (bs : List (Nat × Nat)) (off n : Nat) :
    Decidable (VolHitIn rs lo bs off n) := by
  unfold VolHitIn; infer_instance

end VerifiedCC.C
