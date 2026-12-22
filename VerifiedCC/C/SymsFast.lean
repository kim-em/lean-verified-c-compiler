/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.C.Program
import Std.Data.HashSet

/-!
# The symbols of a link, computed with less repeated work (untrusted)

The trusted `C.unitSyms`, `C.Linked.syms`, `C.Linked.blockOf`,
`C.Linked.strBlock` and `C.Linked.resolve` (`VerifiedCCSpec/C/Program.lean`)
are written for reading, not speed. `unitSyms` evaluates `usedSyms P` (a
walk over every function body and every initialiser of the unit) once for
each declaration-status global and each function without a body, and
`Linked.syms` ends in a quadratic `dedup`. The functions here compute the
same values: `unitSymsFast` computes `usedSyms P` at most once per unit,
into a hash set, only when some declaration needs it, and `symsFast` uses
a hash-set `dedup` (expected linear time, for an ordinary spread of hash
values; a local copy of `LinkWithFast`'s). The `@[csimp]` lemmas prove
each equal to its spec definition.

A `@[csimp]` lemma replaces only the references in code compiled where it
is in scope; code compiled earlier, such as the spec's own compiled
`blockOf`, `strBlock` and `resolve`, keeps calling the spec's `syms`. So
these three are compiled again here (`blockOfFast`, `strBlockFast`,
`resolveFast`, each the spec's text), and their references to `syms` are
`symsFast`'s. `Driver/CLinkCheck.lean`, which calls `Linked.syms` and
`Linked.resolve`, imports this module. Nothing here is trusted; the
correctness statements and the checked objects mention only the spec's
constants (the replacement equalities here mention both).
-/

namespace VerifiedCC.C.SymsFast

open LeanCFrontend.Ast

/-! ## Hash sets of a list, and a hash-set `eraseDups` -/

section Generic

variable {α : Type} [BEq α] [Hashable α] [LawfulBEq α] [LawfulHashable α]

/-- The set of the elements of `l`. -/
def setOf (l : List α) : Std.HashSet α := l.foldl (·.insert ·) ∅

theorem foldl_insert_contains : ∀ (l : List α) (s : Std.HashSet α) (x : α),
    (l.foldl (·.insert ·) s).contains x = (s.contains x || l.contains x)
  | [], s, x => by simp
  | a :: l, s, x => by
    rw [List.foldl_cons, foldl_insert_contains l, Std.HashSet.contains_insert, List.contains_cons, BEq.comm]
    cases s.contains x <;> cases (x == a) <;> simp

theorem setOf_contains (l : List α) (x : α) : (setOf l).contains x = l.contains x := by
  simp [setOf, foldl_insert_contains]

/-- `eraseDupsBy.loop` with a hash set of the kept elements. -/
def dedupLoop (seen : Std.HashSet α) (acc : List α) : List α → List α
  | [] => acc.reverse
  | a :: as => if seen.contains a then dedupLoop seen acc as else dedupLoop (seen.insert a) (a :: acc) as

theorem dedupLoop_eq : ∀ (l : List α) (seen : Std.HashSet α) (acc : List α),
    (∀ x, seen.contains x = acc.any (x == ·)) →
      dedupLoop seen acc l = List.eraseDupsBy.loop (· == ·) l acc
  | [], _, _, _ => rfl
  | a :: as, seen, acc, h => by
    have ha : acc.any (fun b => a == b) = seen.contains a := (h a).symm
    rw [dedupLoop, List.eraseDupsBy.loop, ha]
    cases hc : seen.contains a
    · simp only [Bool.false_eq_true, ite_false]
      apply dedupLoop_eq
      intro x
      rw [Std.HashSet.contains_insert, List.any_cons, h x, BEq.comm]
    · simp only [ite_true]
      exact dedupLoop_eq as seen acc h

/-- `List.eraseDups` with a hash set, in expected linear time (`dedup_eq`). -/
def dedup (l : List α) : List α := dedupLoop ∅ [] l

theorem dedup_eq (l : List α) : dedup l = l.eraseDups :=
  dedupLoop_eq l ∅ [] (fun _ => by simp)

end Generic

/-- A hash of symbols, for the hash sets of `C.Sym`. -/
instance : Hashable C.Sym := ⟨fun s => mixHash (hash s.unit) (hash s.name)⟩

/-! ## `C.unitSyms`, `C.Linked.syms` and the blocks of symbols -/

/-- The set of `usedSyms P`, computed when first needed. -/
def usedSet (P : LeanCFrontend.Ast.Program) : Thunk (Std.HashSet String) :=
  Thunk.mk fun _ => setOf (C.usedSyms P)

theorem usedSet_contains (P : LeanCFrontend.Ast.Program) (s : String) :
    (usedSet P).get.contains s = (C.usedSyms P).contains s := by
  simp [usedSet, Thunk.get, setOf_contains]

/-- `C.unitSyms`, with the unit's used symbols computed at most once
(`usedSet`). -/
def unitSymsFast (u : Nat) (P : LeanCFrontend.Ast.Program) (keep : List String := []) : List C.Sym :=
  let used := usedSet P
  (P.globals.toList.filter fun g =>
      g.status != .declaration || used.get.contains g.symbol || keep.contains g.symbol).map
      (fun g => C.symOf u g.symbol g.linkage) ++
    (P.functions.toList.filter fun f => f.body.isSome || used.get.contains f.symbol).map
      (fun f => C.symOf u f.symbol f.linkage)

@[csimp] theorem unitSyms_eq_fast : @C.unitSyms = @unitSymsFast := by
  funext u P keep
  simp only [C.unitSyms, unitSymsFast, usedSet_contains]

/-- The spec's `dedup` is `List.eraseDups`. -/
theorem foldl_dedup_eq {α : Type} [DecidableEq α] : ∀ (l acc : List α),
    l.foldl (fun acc a => if a ∈ acc then acc else acc ++ [a]) acc =
      List.eraseDupsBy.loop (· == ·) l acc.reverse
  | [], acc => by simp [List.eraseDupsBy.loop]
  | a :: l, acc => by
    rw [List.foldl_cons, List.eraseDupsBy.loop]
    have h : acc.reverse.any (fun b => a == b) = decide (a ∈ acc) := by
      rw [List.any_reverse]
      first
        | simp only [List.any_beq, List.elem_eq_mem]
        | simp only [List.any_beq, List.contains_eq_mem]
        | simp only [List.any_beq, List.contains_iff_mem]
    rw [h]
    by_cases hm : a ∈ acc
    · simp only [hm, ite_true, decide_true]
      exact foldl_dedup_eq l acc
    · simp only [hm, ite_false, decide_false]
      rw [foldl_dedup_eq l (acc ++ [a]), List.reverse_append]
      rfl

theorem C_dedup_eq {α : Type} [DecidableEq α] (l : List α) : C.dedup l = l.eraseDups := by
  simp only [C.dedup, foldl_dedup_eq l [], List.reverse_nil, List.eraseDups, List.eraseDupsBy]

/-- `C.Linked.syms`, with the hash-set `dedup` (and `unitSymsFast`, by the
lemma above). -/
def symsFast (L : C.Linked) : List C.Sym :=
  dedup (L.units.zipIdx.flatMap fun (P, u) => C.unitSyms u P (L.retained u))

@[csimp] theorem syms_eq_fast : @C.Linked.syms = @symsFast := by
  funext L
  simp only [C.Linked.syms, symsFast, C_dedup_eq, dedup_eq]

/-- `C.Linked.blockOf`, compiled here, so that its `syms` is `symsFast`. -/
def blockOfFast (L : C.Linked) (s : C.Sym) : Option C.BlockId :=
  let syms := L.syms
  if s ∈ syms then some (syms.idxOf s) else none

@[csimp] theorem blockOf_eq_fast : @C.Linked.blockOf = @blockOfFast := rfl

/-- `C.Linked.strBlock`, compiled here, so that its `syms` is `symsFast`. -/
def strBlockFast (L : C.Linked) (u : Nat) (name : String) : Option C.BlockId :=
  (L.strs.findIdx? fun x => x.1 == u && x.2.symbol == name).map (L.syms.length + ·)

@[csimp] theorem strBlock_eq_fast : @C.Linked.strBlock = @strBlockFast := rfl

/-- `C.Linked.resolve`, compiled here, so that it calls `blockOfFast` and
`strBlockFast`. -/
def resolveFast (L : C.Linked) (u : Nat) (name : String) : Option C.BlockId :=
  match L.units[u]? with
  | some P => match C.declLinkage P name with
    | some l => blockOfFast L (C.symOf u name l)
    | none => strBlockFast L u name
  | none => none

@[csimp] theorem resolve_eq_fast : @C.Linked.resolve = @resolveFast := rfl

end VerifiedCC.C.SymsFast
