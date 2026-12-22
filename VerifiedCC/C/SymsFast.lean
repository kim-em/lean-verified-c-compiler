/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.C.Program
import Std.Data.HashSet

/-!
# The symbols of a link, computed once (untrusted)

The trusted `C.unitSyms`, `C.Linked.syms`, `C.Linked.blockOf`,
`C.Linked.strBlock` and `C.Linked.resolve` (`VerifiedCCSpec/C/Program.lean`)
are written for reading, not speed. `unitSyms` evaluates `usedSyms P`, a
walk over every function body of the unit, once per global and once per
function of the unit; `Linked.syms` ends in a quadratic `dedup`; and
`blockOf` evaluates `syms` twice. The functions here compute the same
values, with `usedSyms P` computed once per unit into a hash set and a
hash-set `dedup`, and the `@[csimp]` lemmas prove each equal to its spec
definition, so the compiled code of every module that imports this one
runs them. A `@[csimp]` lemma changes only the code compiled where it is
in scope, so `blockOf`, `strBlock` and `resolve` are compiled again here
(their compiled spec bodies call the spec's `syms`). The driver's
linking checks (`Driver/CLinkCheck.lean`) import this module; nothing
here is trusted and no statement mentions these functions.
-/

namespace VerifiedCC.C.SymsFast

open LeanCFrontend.Ast

/-! ## Hash sets of a list, and a linear `eraseDups` -/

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

/-- `List.eraseDups` in linear time (`dedup_eq`). -/
def dedup (l : List α) : List α := dedupLoop ∅ [] l

theorem dedup_eq (l : List α) : dedup l = l.eraseDups :=
  dedupLoop_eq l ∅ [] (fun _ => by simp)

end Generic

/-- A hash of symbols, for the hash sets of `C.Sym`. -/
instance : Hashable C.Sym := ⟨fun s => mixHash (hash s.unit) (hash s.name)⟩

/-! ## `C.unitSyms`, `C.Linked.syms` and the blocks of symbols -/

/-- `C.unitSyms`, with the unit's used symbols computed once. -/
def unitSymsFast (u : Nat) (P : LeanCFrontend.Ast.Program) : List C.Sym :=
  let used := setOf (C.usedSyms P)
  (P.globals.toList.filter fun g => g.status != .declaration || used.contains g.symbol).map
      (fun g => C.symOf u g.symbol g.linkage) ++
    (P.functions.toList.filter fun f => f.body.isSome || used.contains f.symbol).map
      (fun f => C.symOf u f.symbol f.linkage)

@[csimp] theorem unitSyms_eq_fast : @C.unitSyms = @unitSymsFast := by
  funext u P
  simp only [C.unitSyms, unitSymsFast, setOf_contains]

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

/-- `C.Linked.syms`, with the linear `dedup` of `LinkWithFast`. -/
def symsFast (L : C.Linked) : List C.Sym :=
  dedup (L.units.zipIdx.flatMap fun (P, u) => C.unitSyms u P)

@[csimp] theorem syms_eq_fast : @C.Linked.syms = @symsFast := by
  funext L
  simp only [C.Linked.syms, symsFast, C_dedup_eq, dedup_eq]

/-- `C.Linked.blockOf`, with the link's symbols computed once (and by
`symsFast`). -/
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
