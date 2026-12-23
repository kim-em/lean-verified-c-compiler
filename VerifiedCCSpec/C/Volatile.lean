/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.C.Subobject

/-!
# Objects with a volatile part

Which bytes of an object are those of its volatile-qualified subobjects
(`volRanges`), as ranges of its type's layout. An access through a
non-volatile lvalue to an object defined `volatile` is undefined (C17
6.7.3p7 (N1570's p6), `RedUB.volObj`; docs/C-SEMANTICS.md, *Volatile
accesses*): judged by the designation when the lvalue names its object
(`VolTouch`, `namedObj`: `u.i = 1` beside a volatile `u.v` touches
nothing, though the two share bytes), against these ranges of the named
type, and otherwise by the block's volatile bits (`Block.VolBits`).
-/

namespace VerifiedCC.C

open LeanCFrontend LeanCFrontend.Ast

/-- The byte range `[lo, hi)` shifted by `k`. -/
def shiftRange (k : Nat) (r : Nat × Nat) : Nat × Nat := (k + r.1, k + r.2)

/-- The size of an object of type `t`, arrays of arrays included: a
fixed array is its length times its element's size. A floating,
complex or atomic type takes its storage size whether or not its values
are modelled (x86-64 `long double`, 16 bytes). An enumerated type has
none here (`objSize` does not size one yet, though the table is
passed; `compRanges`). -/
def typeSize (T : Target) (cs : Array Composite) (es : Array EnumInfo) : QualType → Option Nat
  | .mk (.array e (.fixed n)) _ _ => (typeSize T cs es e).map (n * ·)
  | .mk (.float k) _ _ => some (T.floatLayout k).size
  | .mk (.complex k) _ _ => some (T.complexLayout k).size
  | .mk (.atomic _ sz _) _ _ => some sz
  | .mk t _ _ => objSize T cs es t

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
def volRangesWith (T : Target) (cs : Array Composite) (es : Array EnumInfo) (tab : Nat → List (Nat × Nat)) (size : Nat) :
    QualType → List (Nat × Nat)
  | .mk (.array e _) q _ =>
    if q.volatile then wholeRange size else
    match typeSize T cs es e with
    | some sz =>
      if sz = 0 then [] else
      let rs := volRangesWith T cs es tab sz e
      if rs = [] then []
      else if rs = [(0, sz)] then wholeRange (size / sz * sz)
      else ((List.range (size / sz)).flatMap fun k => rs.map (shiftRange (k * sz))).foldr pushRange []
    | none => if hasVolatile e then wholeRange size else []
  | .mk (.composite c) q _ => if q.volatile then wholeRange size else tab c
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
def compRanges (T : Target) (cs : Array Composite) (es : Array EnumInfo) (tab : Nat → List (Nat × Nat)) (d : Composite) :
    List (Nat × Nat) :=
  let each := d.members.toList.map fun m =>
    if m.bitField.isNone then
      match typeSize T cs es m.type with
      | some n => (volRangesWith T cs es tab n m.type).map (shiftRange m.offset)
      | none =>
        match m.type with
        | .mk (.array _ .incomplete) _ _ => (volRangesWith T cs es tab (d.size - m.offset) m.type).map (shiftRange m.offset)
        | _ => if hasVolatile m.type then [(m.offset, memberEnd d m.offset)] else []
    else match m.bitField with
      | some bf =>
        if hasVolatile m.type ∧ 0 < bf.width ∧ m.name.isSome then
          [(bf.unitOffset + bf.bitPos / 8, bf.unitOffset + (bf.bitPos + bf.width + 7) / 8)]
        else []
      | none => []
  if d.isUnion then each.foldl (fun acc rs => mergeRanges (acc.length + rs.length + 1) acc rs) []
  else each.flatten.foldr pushRange []

/-- A finite map from natural numbers, a binary trie on their bits
(`compMemo`'s memo): a lookup or an insertion costs the key's bit
length, and an empty map nothing, whatever the keys may be. -/
inductive NatMap (α : Type) where
  | nil
  | node (v : Option α) (zero one : NatMap α)

/-- The value at `n`, within `fuel` bits (`NatMap.get?`). -/
def NatMap.getGo {α : Type} : Nat → NatMap α → Nat → Option α
  | _, .nil, _ => none
  | 0, .node v _ _, _ => v
  | fuel + 1, .node v z o, n =>
    if n = 0 then v else if n % 2 = 0 then getGo fuel z (n / 2) else getGo fuel o (n / 2)

/-- `m` with `a` at `n`, within `fuel` bits (`NatMap.insert`). -/
def NatMap.insertGo {α : Type} : Nat → NatMap α → Nat → α → NatMap α
  | fuel, m, n, a =>
    let (v, z, o) := match m with
      | .nil => (none, NatMap.nil, NatMap.nil)
      | .node v z o => (v, z, o)
    match fuel with
    | 0 => .node (some a) z o
    | fuel + 1 =>
      if n = 0 then .node (some a) z o
      else if n % 2 = 0 then .node v (insertGo fuel z (n / 2) a) o
      else .node v z (insertGo fuel o (n / 2) a)

/-- The value at `n` (`n + 1` bits bound its length). -/
def NatMap.get? {α : Type} (m : NatMap α) (n : Nat) : Option α := m.getGo (n + 1) n

/-- `m` with `a` at `n`. -/
def NatMap.insert {α : Type} (m : NatMap α) (n : Nat) (a : α) : NatMap α := m.insertGo (n + 1) n a

/-- The value of entry `c` of the composite table `cs`, by `f` from the
values of the entries `deps d` it needs, each computed once and kept in
`memo` (a `NatMap`, empty at the start) when the walk is acyclic and the
fuel covers every entry it reaches (`volTable`'s bound does; on a cyclic
walk an entry is computed at each level of the cycle before it is kept,
and a visit with no fuel left replaces it): the number of entries
computed is that of the entries reached, not of the table. `base d` past
`fuel` levels, kept in the memo too, so the entry that needs it reads it (a table whose entries held themselves by value, which no
C program has; `cs.size + 1` levels reach every entry otherwise), and
`dflt` for an entry outside the table. -/
def compMemo {α : Type} (cs : Array Composite) (deps : Composite → List Nat)
    (f : Composite → (Nat → α) → α) (base : Composite → α) (dflt : α) :
    Nat → Nat → NatMap α → α × NatMap α
  | 0, c, memo =>
    match cs[c]? with
    | some d => (base d, memo.insert c (base d))
    | none => (dflt, memo)
  | fuel + 1, c, memo =>
    match memo.get? c with
    | some a => (a, memo)
    | none =>
      match cs[c]? with
      | none => (dflt, memo)
      | some d =>
        let memo' := (deps d).foldl (fun m c' => (compMemo cs deps f base dflt fuel c' m).2) memo
        let a := f d fun c' => (memo'.get? c').getD dflt
        (a, memo'.insert c a)

/-- The structures and unions an object of type `t` holds at its top
level (itself, or its elements). -/
def topComps : QualType → List Nat
  | .mk (.array e _) _ _ => topComps e
  | .mk (.composite c) _ _ => [c]
  | _ => []

/-- The structures and unions a member of `d` holds at its top level. -/
def heldComps (d : Composite) : List Nat :=
  d.members.toList.flatMap (topComps ·.type)

/-- The ranges, relative to its start, of each structure and union an
object of type `t` needs: those of `compRanges`, computed once for each
structure or union the object holds by value, at any depth (`compMemo`,
from the entry asked for; once each on an acyclic table), so the number
of computations is that of the structures and unions the object holds,
not of the unit's table (each one's cost is `compRanges`'). A
structure cannot contain itself (C17 6.7.2.1p3), so `cs.size + 1` levels
reach every entry reachable on an acyclic walk: `compMemo` descends one
level per `heldComps` edge and stops at an index outside the table
(`dflt`, leaving the memo as it is), so running out of fuel takes a
chain of `cs.size + 2` entries of the table, two of them the same, and
fuel-out happens only on a cyclic table (C17 6.7.2.1p3: none in C). On
such a table a visit with no fuel left to an index of the table writes
`[]` into the memo (the base), which may replace the ranges an earlier visit of that entry
computed, so an object of a type no C program has can have fewer
volatile bytes than its members do. -/
def volTable (T : Target) (cs : Array Composite) (es : Array EnumInfo) (_t : QualType) : Nat → List (Nat × Nat) := fun c =>
  (compMemo cs heldComps (fun d tab => compRanges T cs es tab d) (fun _ => []) [] (cs.size + 1) c .nil).1

/-- The bytes of an object of type `t` and `size` bytes that belong to a
volatile-qualified subobject, as ranges `[lo, hi)`: all of it when `t` is
volatile; for an array, those of each of its `size / typeSize` elements
(an array of unknown length takes the size of its block; arrays of arrays
included); for a structure or union, those of each member at its offset
(a volatile bit-field, the bytes its bits are in; `volTable`). The members
of a union share their bytes, so a non-volatile member's bytes are
volatile where a volatile member's are (docs/C-SEMANTICS.md, *Volatile
accesses*). -/
def volRanges (T : Target) (cs : Array Composite) (es : Array EnumInfo) (size : Nat) (t : QualType) : List (Nat × Nat) :=
  volRangesWith T cs es (volTable T cs es t) size t

end VerifiedCC.C
