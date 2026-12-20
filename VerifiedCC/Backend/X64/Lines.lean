/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.Target.X64.Obj
import VerifiedCC.IR.Pos
import Std.Data.HashMap
import Std.Data.HashSet

/-!
# Line rows: `.loc` items and the file table

Milestone 11, D1b2 (docs/design/HARDENING.md, *D: debug information*).
Emission (`Backend/X64/Emit.lean`) writes, when a unit is compiled with
line rows (`Compile.Opts.debugLines`, at a debug level above 0), a `.loc file line 0` item before the
instructions of each function's code from a new source line, and the
file table (`Program.files`) they number into. This file has the parts
that do not depend on the code: the rows of positions, the insertion of
the rows into a function's items (`locate`), and their facts.

**The rows.** A row is a file number (from 1, into the file table) and a
line. A position (`IR.LinePos`) has the row of its file's entry and its
line when the asm library's checker accepts both (`fileNameOk`, the
checker's `fileErrors` rule; `lineOk`, its `badLocLine` rule), else the
placeholder row: the placeholder file `placeholderFile`, an entry of its
own after the positions' files, at line 1 (docs/DRIVER.md, *Line
tables*). A refused line affects only its row, never its file's entry;
a refused name is kept out of the table.

**The insertion** (`locate`), one function at a time, over the
function's items, with one position per Kraken directive of them (the
CFI directives take none):

* an instruction whose position differs from the current row gets a
  `.loc` just before it, which `as` attaches to it, and the row becomes
  current (coalescing: an instruction at the current row gets none);
* an instruction with no position continues the current row, except the
  function's first instruction, which gets the function's start row:
  its definition's position (`Mx.Func.declPos`), or the placeholder.
  So the rows before a function's first positioned code (the prologue)
  are the definition's, and no row's range runs on from one function
  into the next one's unpositioned code.

A `.loc` is only ever written just before an instruction, so none is
left pending (`locsFollowed_locate`). The rows are metadata: the object
model passes over `.loc` items (`itemsModel`, D1a), and erasing them
gives back the items (`eraseLocs_locate`).
-/

namespace VerifiedCC.Backend.X64

open VerifiedCC.IR
open VerifiedAsm (Item)
open VerifiedCC.Target

/-- A line row: a file number into the file table (from 1) and a line. -/
abbrev Row := Nat × Nat

/-- The placeholder file's name (docs/DRIVER.md, *Line tables*): the
file of a row whose position the line table cannot represent. It has an
entry of its own, after the positions' files, even if a position's file
has the same name. -/
def placeholderFile : String := "<unknown>"

/-- The placeholder row's line. -/
def placeholderLine : Nat := 1

/-- A file name the asm library's checker accepts in the file table
(`Check.fileErrors`): nonempty, not ending in `/` (`as` splits a name at
its last `/`, and an empty base name ends the DWARF file table), and
without a NUL. -/
def fileNameOk (f : String) : Bool := !f.isEmpty && !f.endsWith "/" && !f.toList.contains '\x00'

/-- A line the asm library's checker accepts in a `.loc` (`Check.itemErrors`,
`badLocLine`): from 1 (`as` writes no row for line 0) and below `2 ^ 31`
(`as` reads it as signed). -/
def lineOk (l : Nat) : Bool := decide (0 < l) && decide (l < 2 ^ 31)

/-- A file name under the debug prefix maps `maps` (`Compile.Opts.debugPrefixMap`,
in command-line order): rewritten by the last map whose old prefix is a
prefix of it, as a string, to that map's new prefix followed by the rest
of the name; at most one map applies; a name no map matches is kept. -/
def mapName (maps : List (String × String)) (f : String) : String :=
  match maps.reverse.find? (fun m => m.1.isPrefixOf f) with
  | some (old, new) => new ++ String.ofList (f.toList.drop old.length)
  | none => f

/-- A position with its file name under the debug prefix maps `maps` (`mapName`). -/
def mapPos (maps : List (String × String)) (p : LinePos) : LinePos := { p with file := mapName maps p.file }

/-- The index of each name of a file table (its first entry's). -/
def fileIndex (tbl : List String) : Std.HashMap String Nat :=
  tbl.zipIdx.foldl (fun m (s, i) => if m.contains s then m else m.insert s i) {}

/-- The row of position `p`, in a file table of `n` entries indexed by
`idx` (`fileIndex`): its file's entry and its line, if the table has its
file and the checker accepts its line, else the placeholder row
(the placeholder file is entry `n + 1`). -/
def rowOf (idx : Std.HashMap String Nat) (n : Nat) (p : LinePos) : Row :=
  match idx[p.file]? with
  | some i => if i < n && lineOk p.line then (i + 1, p.line) else (n + 1, placeholderLine)
  | none => (n + 1, placeholderLine)

/-- The names, each once, in order of first appearance. -/
def dedupNames (l : List String) : List String :=
  (l.foldl (fun (acc : Array String × Std.HashSet String) s =>
    if acc.2.contains s then acc else (acc.1.push s, acc.2.insert s)) (#[], {})).1.toList

/-- Insert the rows into a function's items (see the module
documentation): `start` is the function's start row, `cur` the current
row (`none` before the first instruction), and `ps` the positions' rows,
one per Kraken directive of the items. -/
def locate (start : Row) : Option Row → List (Option Row) → List (Item X86Asm.x86_64) → List (Item X86Asm.x86_64)
  | _, _, [] => []
  | cur, ps, it :: its =>
    match it with
    | .kraken (.instr i) =>
      let r := (ps.head?.join.orElse fun _ => cur).getD start
      if cur = some r then .kraken (.instr i) :: locate start cur ps.tail its
      else .loc r.1 r.2 0 :: .kraken (.instr i) :: locate start (some r) ps.tail its
    | .kraken d => .kraken d :: locate start cur ps.tail its
    | _ => it :: locate start cur ps its

/-- The item is a `.loc`. -/
def isLoc : Item X86Asm.x86_64 → Bool
  | .loc .. => true
  | _ => false

/-- The item is an instruction. -/
def isInstr : Item X86Asm.x86_64 → Bool
  | .kraken (.instr _) => true
  | _ => false

/-- The items without their `.loc` rows. -/
def eraseLocs (its : List (Item X86Asm.x86_64)) : List (Item X86Asm.x86_64) :=
  its.filter fun it => !isLoc it

/-- Every `.loc` is followed at once by an instruction, the one `as`
attaches it to (so none is left pending, and none is followed by another
`.loc` first). -/
def locsFollowed : List (Item X86Asm.x86_64) → Bool
  | [] => true
  | [x] => !isLoc x
  | x :: y :: r => (!isLoc x || isInstr y) && locsFollowed (y :: r)

/-! ### Facts -/

@[simp] theorem eraseLocs_nil : eraseLocs [] = [] := rfl

theorem eraseLocs_cons (it : Item X86Asm.x86_64) (its : List (Item X86Asm.x86_64)) :
    eraseLocs (it :: its) = if isLoc it then eraseLocs its else it :: eraseLocs its := by
  cases h : isLoc it <;> simp [eraseLocs, h]

theorem eraseLocs_locate (start : Row) : ∀ (cur : Option Row) (ps : List (Option Row)) (its : List (Item X86Asm.x86_64)),
    eraseLocs (locate start cur ps its) = eraseLocs its
  | _, _, [] => rfl
  | cur, ps, it :: its => by
    unfold locate
    split
    · dsimp only
      split <;> simp only [eraseLocs_cons, isLoc, eraseLocs_locate, ite_false, Bool.false_eq_true, ite_true]
    · simp only [eraseLocs_cons, isLoc, eraseLocs_locate, Bool.false_eq_true, ite_false]
    · simp only [eraseLocs_cons, eraseLocs_locate]

theorem eraseLocs_of_noLoc {its : List (Item X86Asm.x86_64)} (h : ∀ it ∈ its, isLoc it = false) :
    eraseLocs its = its :=
  List.filter_eq_self.mpr fun it hit => by simp [h it hit]

theorem eraseLocs_append (a b : List (Item X86Asm.x86_64)) : eraseLocs (a ++ b) = eraseLocs a ++ eraseLocs b :=
  List.filter_append ..

theorem eraseLocs_flatMap {α : Type} (l : List α) (F : α → List (Item X86Asm.x86_64)) :
    eraseLocs (l.flatMap F) = l.flatMap fun x => eraseLocs (F x) := by
  induction l with
  | nil => rfl
  | cons x l ih => rw [List.flatMap_cons, eraseLocs_append, ih, List.flatMap_cons]

/-- A non-`.loc` item of the items with their rows is one of the items. -/
theorem mem_of_mem_locate {start : Row} {cur : Option Row} {ps : List (Option Row)} {its : List (Item X86Asm.x86_64)}
    {it : Item X86Asm.x86_64} (h : it ∈ locate start cur ps its) (hl : isLoc it = false) : it ∈ its := by
  have : it ∈ eraseLocs (locate start cur ps its) := List.mem_filter.mpr ⟨h, by simp [hl]⟩
  rw [eraseLocs_locate] at this
  exact (List.mem_filter.mp this).1

/-- Every row a `.loc` of `locate` writes is the start row, the current
row, or one of the positions' rows, with column 0. -/
theorem locate_rows (R : Row → Prop) (start : Row) (hs : R start) :
    ∀ (cur : Option Row) (ps : List (Option Row)) (its : List (Item X86Asm.x86_64)),
    (∀ r, cur = some r → R r) → (∀ r, some r ∈ ps → R r) → (∀ it ∈ its, isLoc it = false) →
    ∀ f l c, Item.loc f l c ∈ locate start cur ps its → R (f, l) ∧ c = 0
  | _, _, [], _, _, _ => by simp [locate]
  | cur, ps, it :: its, hc, hp, hi => by
    have hi' : ∀ it ∈ its, isLoc it = false := fun x hx => hi x (List.mem_cons_of_mem _ hx)
    have hp' : ∀ r, some r ∈ ps.tail → R r := fun r h => hp r (List.mem_of_mem_tail h)
    have hr : R ((ps.head?.join.orElse fun _ => cur).getD start) := by
      cases hh : ps.head? with
      | none =>
        cases cur with
        | none => exact hs
        | some c => exact hc c rfl
      | some x =>
        cases x with
        | none =>
          cases cur with
          | none => exact hs
          | some c => exact hc c rfl
        | some r => exact hp r (List.mem_of_head? hh)
    intro f l c hm
    unfold locate at hm
    split at hm
    · dsimp only at hm
      split at hm
      · simp only [List.mem_cons, reduceCtorEq, false_or] at hm
        exact locate_rows R start hs cur ps.tail its hc hp' hi' f l c hm
      · simp only [List.mem_cons, reduceCtorEq, false_or] at hm
        rcases hm with hm | hm
        · cases hm; exact ⟨hr, rfl⟩
        · exact locate_rows R start hs _ ps.tail its (fun r h => by cases h; exact hr) hp' hi' f l c hm
    · simp only [List.mem_cons, reduceCtorEq, false_or] at hm
      exact locate_rows R start hs cur ps.tail its hc hp' hi' f l c hm
    · simp only [List.mem_cons] at hm
      rcases hm with hm | hm
      · subst hm; simp [isLoc] at hi
      · exact locate_rows R start hs cur ps its hc hp hi' f l c hm

theorem locsFollowed_cons (x : Item X86Asm.x86_64) (r : List (Item X86Asm.x86_64)) :
    locsFollowed (x :: r) = ((!isLoc x || (r.head?.map isInstr).getD false) && locsFollowed r) := by
  cases r with
  | nil => simp [locsFollowed]
  | cons y r => simp [locsFollowed]

theorem locsFollowed_append {a b : List (Item X86Asm.x86_64)} (ha : locsFollowed a = true)
    (hb : locsFollowed b = true) : locsFollowed (a ++ b) = true := by
  induction a with
  | nil => exact hb
  | cons x a ih =>
    rw [locsFollowed_cons] at ha
    simp only [Bool.and_eq_true] at ha
    rw [List.cons_append, locsFollowed_cons]
    simp only [Bool.and_eq_true]
    refine ⟨?_, ih ha.2⟩
    cases a with
    | nil =>
      have : isLoc x = false := by simpa using ha.1
      simp [this]
    | cons y a => simpa using ha.1

theorem locsFollowed_flatMap {α : Type} (l : List α) (F : α → List (Item X86Asm.x86_64))
    (h : ∀ x ∈ l, locsFollowed (F x) = true) : locsFollowed (l.flatMap F) = true := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.flatMap_cons]
    exact locsFollowed_append (h x List.mem_cons_self) (ih fun y hy => h y (List.mem_cons_of_mem _ hy))

theorem locsFollowed_of_noLoc : ∀ {its : List (Item X86Asm.x86_64)}, (∀ it ∈ its, isLoc it = false) →
    locsFollowed its = true
  | [], _ => rfl
  | x :: r, h => by
    rw [locsFollowed_cons]
    simp only [h x List.mem_cons_self, Bool.not_false, Bool.true_or, Bool.true_and]
    exact locsFollowed_of_noLoc fun y hy => h y (List.mem_cons_of_mem _ hy)

/-- **No `.loc` of `locate` is left pending**: each is followed at once by
the instruction it is written for. -/
theorem locsFollowed_locate (start : Row) : ∀ (cur : Option Row) (ps : List (Option Row)) (its : List (Item X86Asm.x86_64)),
    (∀ it ∈ its, isLoc it = false) → locsFollowed (locate start cur ps its) = true
  | _, _, [], _ => rfl
  | cur, ps, it :: its, h => by
    have h' : ∀ it ∈ its, isLoc it = false := fun x hx => h x (List.mem_cons_of_mem _ hx)
    have hx : isLoc it = false := h it List.mem_cons_self
    unfold locate
    split
    · dsimp only
      split
      · rw [locsFollowed_cons]; simp [isLoc, locsFollowed_locate start cur ps.tail its h']
      · rw [locsFollowed_cons, locsFollowed_cons]
        simp [isLoc, isInstr, locsFollowed_locate start _ ps.tail its h']
    · rw [locsFollowed_cons]; simp [isLoc, locsFollowed_locate start cur ps.tail its h']
    · rw [locsFollowed_cons]; simp [hx, locsFollowed_locate start cur ps its h']

/-- A `.loc` followed by another item, in a list whose `.loc`s are
followed: that item is an instruction. -/
theorem locsFollowed_next {pre suf : List (Item X86Asm.x86_64)} {x y : Item X86Asm.x86_64}
    (h : locsFollowed (pre ++ x :: y :: suf) = true) (hx : isLoc x = true) : isInstr y = true := by
  induction pre with
  | nil => simp only [List.nil_append, locsFollowed, hx, Bool.not_true, Bool.false_or, Bool.and_eq_true] at h; exact h.1
  | cons z pre ih =>
    rw [List.cons_append, locsFollowed_cons] at h
    exact ih (by simp only [Bool.and_eq_true] at h; exact h.2)

/-- In a list whose `.loc`s are followed, the last item is not a `.loc`. -/
theorem locsFollowed_last {pre : List (Item X86Asm.x86_64)} {x : Item X86Asm.x86_64}
    (h : locsFollowed (pre ++ [x]) = true) : isLoc x = false := by
  induction pre with
  | nil => simpa [locsFollowed] using h
  | cons z pre ih =>
    rw [List.cons_append, locsFollowed_cons] at h
    exact ih (by simp only [Bool.and_eq_true] at h; exact h.2)

/-- The object model passes over `.loc` items (`itemsModel`, D1a). -/
theorem itemsModel_eraseLocs : ∀ (pos : Nat) (its : List (Item X86Asm.x86_64)),
    itemsModel pos its = itemsModel pos (eraseLocs its)
  | _, [] => rfl
  | pos, it :: its => by
    cases it with
    | loc f l c =>
      simp only [eraseLocs, isLoc, List.filter_cons, Bool.not_true, Bool.false_eq_true, ite_false]
      exact itemsModel_eraseLocs pos its
    | cfi d =>
      simp only [eraseLocs, isLoc, List.filter_cons, Bool.not_false, ite_true, itemsModel]
      exact itemsModel_eraseLocs pos its
    | _ =>
      simp only [eraseLocs, isLoc, List.filter_cons, Bool.not_false, ite_true]
      simp only [itemsModel]
      congr 1; funext d; rw [itemsModel_eraseLocs]; rfl

theorem alignOf_eraseLocs : ∀ its : List (Item X86Asm.x86_64), alignOf its = alignOf (eraseLocs its)
  | [] => rfl
  | it :: its => by
    cases it with
    | loc f l c =>
      simp only [eraseLocs, isLoc, List.filter_cons, Bool.not_true, Bool.false_eq_true, ite_false, alignOf]
      exact alignOf_eraseLocs its
    | align k f =>
      simp only [eraseLocs, isLoc, List.filter_cons, Bool.not_false, ite_true, alignOf]
      rw [alignOf_eraseLocs its]; rfl
    | _ =>
      simp only [eraseLocs, isLoc, List.filter_cons, Bool.not_false, ite_true, alignOf]
      rw [alignOf_eraseLocs its]; rfl

/-- The rows `rowOf` gives are ones the checker accepts, in a table of
`n` entries and the placeholder's. -/
def RowOk (n : Nat) (r : Row) : Prop := 0 < r.1 ∧ r.1 ≤ n + 1 ∧ 0 < r.2 ∧ r.2 < 2 ^ 31

theorem rowOf_ok (idx : Std.HashMap String Nat) (n : Nat) (p : LinePos) : RowOk n (rowOf idx n p) := by
  unfold rowOf RowOk
  split
  · split
    · rename_i h
      simp only [Bool.and_eq_true, decide_eq_true_eq, lineOk] at h
      exact ⟨by omega, by omega, h.2.1, h.2.2⟩
    · simp [placeholderLine]
  · simp [placeholderLine]

theorem fileNameOk_placeholder : fileNameOk placeholderFile = true := by decide +kernel

end VerifiedCC.Backend.X64
