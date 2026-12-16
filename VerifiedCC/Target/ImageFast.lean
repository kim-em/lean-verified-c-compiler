/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Target.Disasm

/-!
# The linked-image check in one pass (issues #70, #94 and #109)

The specifications of the image check (`LinkCheck.check`,
`Disasm.decodeErrors` and `Disasm.disasmErrors`) look up each label in
the whole program. `Linked.addr` lays the program out again
(`Linked.exe`) and searches it, and the model's symbol values
(`Linked.symValue`, `Linked.modValue`) are `Linked.addr`'s. They also
number each piece's directives by `Piece.withAddrs`, which appends to the
end of a list for each directive, and search the image's symbol table
for each symbol (`LinkCheck.symOk`). All are quadratic in the size of the
image; on a large generated program they took most of the delivery time
(issue #94).

The specifications are instances of checks over the looked-up values and
the numbering: `LinkCheck.contentErrorsWith`, `LinkCheck.symErrorsWith`,
`Disasm.decodeErrorsWith` and `Disasm.disasmErrorsWith`, at the model's
values, `Piece.withAddrs` and the lists' searches. The fast checks here
(`checkFast`, `decodeErrorsFast`, `disasmErrorsFast`) run the same
definitions with the labels' addresses in a hash map (`labelMap`, from
one layout of the program, built without stack growth: `addressed`;
issue #109), the model of that map (`modelOfMap`), each piece's
directives numbered in one pass (`addrsOf`), and the image's symbols and
the external functions in hash maps (`symErrorsFast`). `checkFast_eq`,
`decodeErrorsFast_eq` and `disasmErrorsFast_eq` prove them equal to the
specifications at `labelMap L`, so `ImageCheck.checkFile`, which builds
that map once for the three, need not run the specifications.

Only these checks, the relocation check (`relocProblemsFast`) and our
branches' targets (`callTargetProblemsFast`) are in one pass. What is
shared is the labels' map: `checkFile` builds `labelMap` once, from one
layout (`addressed`), for the content check, the read-back and the
boundary's, the exports' and the loader's checks. The other work is per
check (issue #117). `checkFast` and each of the two read-back checks
number every piece's directives on their own (`addrsOf`).
`callTargetProblemsFast`, when there are direct branches, lays the
program out again and indexes its labels and instruction starts on its
own. The exports' check (`exportProblemsWith`) lays it out again for
each export it resolves (`fetchOk`). Neither scan is constant-time per
item: `relocProblemsFast` computes our pieces' intervals once but scans
them for each relocation, and `callTargetProblemsWith` searches the
external functions' addresses (`extAddrs`, a list) for each branch
target. The link
model sorts the foreign labels (`Link.sortBy`, by insertion); `checkFile`
runs it with a merge sort proved equal (`sortByFast_eq`; issue #116), and
the boundary's, the exports' and the dynamic loader's checks with
`labelMap` for `Linked.addr` (`ImageCheck.imageProblemsFast`).
-/

namespace VerifiedCC.Target.ImageCheck

open VerifiedCC.Target.X64 VerifiedCC.Target.Link VerifiedCC.Target.LinkCheck VerifiedCC.Target.Disasm
open X86Asm.Encode

/-! ## Labels in a hash map, directives numbered in one pass -/

/-- The map from each key of `l` to its first value. -/
def ofFirst {α β : Type} [BEq α] [Hashable α] (l : List (α × β)) : Std.HashMap α β :=
  l.foldl (fun m (k, v) => m.insertIfNew k v) ∅

theorem ofFirst_go {α β : Type} [BEq α] [Hashable α] [LawfulBEq α] [LawfulHashable α] :
    ∀ (l : List (α × β)) (m : Std.HashMap α β) (k : α),
      (l.foldl (fun m (k, v) => m.insertIfNew k v) m)[k]? = (m[k]?).or ((l.find? (·.1 == k)).map (·.2))
  | [], m, k => by simp
  | (k', v) :: l, m, k => by
    rw [List.foldl_cons, ofFirst_go l, Std.HashMap.getElem?_insertIfNew]
    by_cases h : k' = k
    · subst h
      by_cases hm : k' ∈ m <;> simp [hm]
    · simp [h]

theorem ofFirst_get {α β : Type} [BEq α] [Hashable α] [LawfulBEq α] [LawfulHashable α] (l : List (α × β)) (k : α) :
    (ofFirst l)[k]? = (l.find? (·.1 == k)).map (·.2) := by
  simp [ofFirst, ofFirst_go]

/-- The labels of the laid-out directives `ws`, with their addresses, in
order. -/
def labelsAt (ws : List (Kraken.Addressable Directive)) : List (Label × Int64) :=
  ws.filterMap fun x => match x.directive with
    | .label l => some (l, x.addr)
    | _ => none

theorem labelsAt_find (l : Label) : ∀ ws : List (Kraken.Addressable Directive),
    ((labelsAt ws).find? (·.1 == l)).map (·.2) =
      ws.findSome? (fun x => if x.directive.isLabel l then some x.addr else none)
  | [] => rfl
  | x :: ws => by
    have ih := labelsAt_find l ws
    simp only [labelsAt, List.filterMap_cons, List.findSome?_cons] at ih ⊢
    cases hd : x.directive with
    | label l' =>
      by_cases h : l' = l
      · subst h; simp [Kraken.Directive.isLabel]
      · simpa [Kraken.Directive.isLabel, h] using ih
    | _ => simpa [Kraken.Directive.isLabel] using ih

/-- Each directive with its address, from `a`. -/
def addrsFrom : Nat → List SDir → List (Nat × SDir)
  | _, [] => []
  | a, d :: ds => (a, d) :: addrsFrom (a + d.size) ds

theorem withAddrs_fold : ∀ (ds : List SDir) (acc : List (Nat × SDir)) (a : Nat),
    (ds.foldl (fun (acc : List (Nat × SDir) × Nat) d => (acc.1 ++ [(acc.2, d)], acc.2 + d.size)) (acc, a)).1 =
      acc ++ addrsFrom a ds
  | [], acc, a => by simp [addrsFrom]
  | d :: ds, acc, a => by
    simp only [List.foldl_cons, addrsFrom]
    rw [withAddrs_fold ds]; simp

theorem withAddrs_eq (p : Piece) : p.withAddrs = addrsFrom p.base p.dirs := by
  simp only [Piece.withAddrs]; rw [withAddrs_fold]; simp

theorem mem_addrsFrom {x : Nat × SDir} : ∀ {a : Nat} {ds : List SDir}, x ∈ addrsFrom a ds → x.2 ∈ ds
  | _, [], h => by simp [addrsFrom] at h
  | a, d :: ds, h => by
    simp only [addrsFrom, List.mem_cons] at h
    rcases h with h | h
    · subst h; simp
    · exact List.mem_cons_of_mem _ (mem_addrsFrom h)

theorem fastAddr_eq (L : Linked) (l : Label) : (ofFirst (labelsAt L.exe.withAddresses))[l]? = L.addr l := by
  rw [ofFirst_get, labelsAt_find]
  exact Linked.labelFrom_eq l L.exe.program L.exe.startAddr L.exe.resolve?

/-- `addrsFrom a ds` without stack growth. -/
def addrsOf (a : Nat) (ds : List SDir) : List (Nat × SDir) :=
  (ds.foldl (fun (acc : List (Nat × SDir) × Nat) d => ((acc.2, d) :: acc.1, acc.2 + d.size)) ([], a)).1.reverse

theorem addrsOf_fold : ∀ (ds : List SDir) (acc : List (Nat × SDir)) (a : Nat),
    (ds.foldl (fun (acc : List (Nat × SDir) × Nat) d => ((acc.2, d) :: acc.1, acc.2 + d.size)) (acc, a)).1 =
      (addrsFrom a ds).reverse ++ acc
  | [], acc, a => by simp [addrsFrom]
  | d :: ds, acc, a => by
    simp only [List.foldl_cons, addrsFrom]
    rw [addrsOf_fold ds]; simp

theorem addrsOf_eq (a : Nat) (ds : List SDir) : addrsOf a ds = addrsFrom a ds := by
  simp [addrsOf, addrsOf_fold]

/-- The pieces' directives numbered by `addrsOf`: `Piece.withAddrs`. -/
theorem addrsOf_withAddrs : (fun p : Piece => addrsOf p.base p.dirs) = Piece.withAddrs :=
  funext fun p => by rw [addrsOf_eq, withAddrs_eq]

/-! ## The layout without stack growth

`Linked.exe`'s program (`layoutFrom`) recurs once for each piece, and
Kraken's `withAddresses` once for each directive, neither by a tail
call, so their stack grows with the number of pieces and of directives
respectively (issue #117): on a program of hundreds of thousands of
pieces or directives they overflow the stack (issue #109).
`layoutRev` and `addressedRev` build the same lists in reverse by
accumulation, and `addressed` reverses them. -/

/-- `Linked.layoutFrom pos ps`, reversed, onto `acc` (`layoutRev_eq`). -/
def layoutRev : Nat → List Piece → List SDir → List SDir
  | _, [], acc => acc
  | pos, p :: ps, acc => layoutRev p.hi ps (p.dirs.reverse ++ ((if pos < p.base then [blank (p.base - pos)] else []) ++ acc))

theorem layoutRev_eq : ∀ (pos : Nat) (ps : List Piece) (acc : List SDir),
    layoutRev pos ps acc = (Linked.layoutFrom pos ps).reverse ++ acc
  | _, [], acc => by simp [layoutRev, Linked.layoutFrom]
  | pos, p :: ps, acc => by
    rw [layoutRev, layoutRev_eq p.hi ps, Linked.layoutFrom]
    split <;> simp

/-- The directives `ds` laid out from `a`, reversed, onto `acc`
(`addressedRev_eq`). -/
def addressedRev : Int64 → List SDir → List (Kraken.Addressable Directive) → List (Kraken.Addressable Directive)
  | _, [], acc => acc
  | a, d :: ds, acc => addressedRev (a + .ofNat d.size) ds ({ d with addr := a } :: acc)

theorem addressedRev_eq : ∀ (ds : List SDir) (a : Int64) (acc : List (Kraken.Addressable Directive)),
    addressedRev a ds acc = (Kraken.Executable.withAddresses { startAddr := a, program := ds }).reverse ++ acc
  | [], a, acc => by rw [Kraken.Executable.withAddresses]; simp [addressedRev]
  | d :: ds, a, acc => by
    rw [addressedRev, addressedRev_eq ds, Kraken.Executable.withAddresses]
    simp

/-- **`Linked.exe.withAddresses` without stack growth** (`addressed_eq`). -/
def addressed (L : Linked) : List (Kraken.Addressable Directive) :=
  match L.pieces with
  | [] => []
  | p :: ps => (addressedRev (Int64.ofNat p.base) (layoutRev p.base (p :: ps) []).reverse []).reverse

theorem addressed_eq (L : Linked) : addressed L = L.exe.withAddresses := by
  unfold addressed Linked.exe
  cases L.pieces with
  | nil => rw [Kraken.Executable.withAddresses]
  | cons p ps => simp [addressedRev_eq, layoutRev_eq]

/-- The labels' addresses in the model from one layout of the program, in
a hash map (`labelMap_get`), built without stack growth (`addressed`). -/
def labelMap (L : Linked) : Std.HashMap Label Int64 := ofFirst (labelsAt (addressed L))

theorem labelMap_get (L : Linked) : (fun l => (labelMap L)[l]?) = L.addr := by
  funext l; simp only [labelMap, addressed_eq]; exact fastAddr_eq L l

/-! ## The link model of a labelling -/

/-- `Linked.model` with the labels at `addr`. -/
def modelOf (addr : Label → Option Int64) : X86Asm.Link.LinkModel where
  pre _ := false
  localDef l := (addr l).map fun a => { addr := a }
  sel l := (addr l).map fun a => { addr := a }
  got _ := none
  plt _ := none
  tp := 0
  gottpoff _ := none
  tlsgd _ := none
  tlsld _ := none
  tlsBlock _ := none

theorem model_eq (L : Linked) : L.model = modelOf L.addr := rfl

/-- The link model with the labels at their addresses in the map `m`.
The fast checks build `m` once (`labelMap`) and pass it here, so that each
lookup is one hash lookup, not a new layout. -/
def modelOfMap (m : Std.HashMap Label Int64) : X86Asm.Link.LinkModel := modelOf fun l => m[l]?

theorem modelOfMap_eq (L : Linked) : modelOfMap (labelMap L) = L.model := by
  rw [modelOfMap, labelMap_get]; rfl

/-! ## A link model's data bytes

The fast checks run the specifications' own text (`LinkCheck.contentErrorsWith`,
`Disasm.decodeErrorsWith`, `Disasm.disasmErrorsWith`) with the model built
from `labelMap` and the numbering `addrsOf`; only `Linked.dirBytes` is
restated here over a model. -/

/-- `Linked.wordBytes` in the model `M`. -/
def wordBytesOf (M : X86Asm.Link.LinkModel) (n : Nat) (e : ConstExpr) (a : Nat) : Option (List UInt8) :=
  match X86Asm.X86.wordShape n e with
  | some (.constant v) => some (X86Asm.Encode.leBytes n v)
  | some (.diff x y) => do
    let ax ← M.symValue x
    let ay ← M.symValue y
    some (X86Asm.Encode.leBytes n (ax - ay))
  | some (.abs _ _) | some (.pcRel _ _) => do
    let f ← X86Asm.X86.wordFixup n e
    match f.value M.symValue a M.modValue with
    | .ok v => some (X86Asm.Encode.leBytes n v)
    | .error _ => none
  | _ => none

/-- `Linked.dirBytes` in the model `M`. -/
def dirBytesOf (M : X86Asm.Link.LinkModel) (d : SDir) (a : Nat) : Option (List UInt8) :=
  match d.directive with
  | .label _ => if d.size = 0 then some [] else none
  | .byteArray arr =>
    if arr.size = d.size then some arr.toList
    else if arr.size = 0 then some (List.replicate d.size 0)
    else none
  | .word n e => if n = d.size then wordBytesOf M n e a else none
  | .instr _ => none

theorem dirBytes_eq (L : Linked) : L.dirBytes = dirBytesOf L.model := rfl

/-! ## The symbols in hash maps -/

/-- The image's symbols by name, the first of each name (`symMap_get`). -/
def symMap (R : RawImage) : Std.HashMap String RawSym := ofFirst (R.symbols.map fun s => (s.name, s))

theorem symMap_get (R : RawImage) : (fun n => (symMap R)[n]?) = fun n => R.symbols.find? (·.name == n) := by
  funext n; rw [symMap, ofFirst_get, List.find?_map, Option.map_map]
  exact Option.map_id'

/-- The names of the model's external functions (`extMap_get`). -/
def extMap (L : Linked) : Std.HashMap Label Unit := ofFirst (L.externs.map fun e => (e.1, ()))

theorem extMap_get (L : Linked) : (fun n => ((extMap L)[n]?).isSome) = fun n => L.externs.any (·.1 == n) := by
  funext n; rw [extMap, ofFirst_get, List.find?_map, Option.isSome_map, Option.isSome_map]
  rw [Bool.eq_iff_iff, List.find?_isSome, List.any_eq_true]; rfl

/-- **`LinkCheck.symErrors` in one pass** (`symErrorsFast_eq`): the image's
symbols, the model's labels (`m`, `labelMap`) and its external
functions in hash maps. -/
def symErrorsFast (m : Std.HashMap Label Int64) (L : Linked) (R : RawImage) : List ImageError :=
  let syms := symMap R
  let exts := extMap L
  symErrorsWith L (fun n => syms[n]?) (fun l => m[l]?) fun n => (exts[n]?).isSome

theorem symErrorsFast_eq (L : Linked) (R : RawImage) : symErrorsFast (labelMap L) L R = symErrors L R := by
  simp only [symErrorsFast, symMap_get, labelMap_get, extMap_get]; rfl

/-! ## The fast checks

Each takes the labels' map `m`, so that the driver lays the program out
once for all three (`ImageCheck.checkFile`); at `labelMap L` each is its
specification. -/

/-- **`LinkCheck.check` in one pass** (`checkFast_eq`). -/
def checkFast (m : Std.HashMap Label Int64) (L : Linked) (R : RawImage) : List ImageError :=
  let M := modelOfMap m
  sectionErrors L R ++ pieceErrors L R ++
    contentErrorsWith L R (instrOkWith R M.symValue M.modValue) (dirBytesOf M) (fun p => addrsOf p.base p.dirs) ++
    symErrorsFast m L R

theorem checkFast_eq (L : Linked) (R : RawImage) : checkFast (labelMap L) L R = check L R := by
  simp only [checkFast, modelOfMap_eq, addrsOf_withAddrs, symErrorsFast_eq]; rfl

/-- **`Disasm.decodeErrors` in one pass** (`decodeErrorsFast_eq`). -/
def decodeErrorsFast (m : Std.HashMap Label Int64) (L : Linked) (R : RawImage) : List (Nat × String) :=
  let M := modelOfMap m
  decodeErrorsWith R (ourInstrsWith L fun p => addrsOf p.base p.dirs) (expectedWith M.symValue M.modValue)

theorem decodeErrorsFast_eq (L : Linked) (R : RawImage) : decodeErrorsFast (labelMap L) L R = decodeErrors L R := by
  simp only [decodeErrorsFast, modelOfMap_eq, addrsOf_withAddrs]; rfl

/-- **`Disasm.disasmErrors` in one pass** (`disasmErrorsFast_eq`). -/
def disasmErrorsFast (m : Std.HashMap Label Int64) (L : Linked) (R : RawImage) (listing : String) :
    List (Nat × String) :=
  let M := modelOfMap m
  disasmErrorsWith R listing (ourInstrsWith L fun p => addrsOf p.base p.dirs) (expectedWith M.symValue M.modValue)

theorem disasmErrorsFast_eq (L : Linked) (R : RawImage) (listing : String) :
    disasmErrorsFast (labelMap L) L R listing = disasmErrors L R listing := by
  simp only [disasmErrorsFast, modelOfMap_eq, addrsOf_withAddrs]; rfl

/-! ## A merge sort for `Link.sortBy` (issue #116) -/

/-- `Link.sortBy` by a merge sort (stable, as `sortBy` is). -/
def sortByFast {α : Type} (key : α → Nat) (l : List α) : List α :=
  l.mergeSort fun a b => decide (key a ≤ key b)

theorem insertBy_append {α : Type} (key : α → Nat) (a : α) (l₂ : List α)
    (h₂ : ∀ y ∈ l₂, key a ≤ key y) : ∀ l₁ : List α, (∀ b ∈ l₁, ¬ key a ≤ key b) →
    insertBy key a (l₁ ++ l₂) = l₁ ++ a :: l₂
  | [], _ => by
    cases l₂ with
    | nil => rfl
    | cons y ys => simp [insertBy, h₂ y (by simp)]
  | b :: bs, h₁ => by
    simp only [List.cons_append, insertBy, h₁ b (by simp), ite_false]
    rw [insertBy_append key a l₂ h₂ bs fun c hc => h₁ c (by simp [hc])]

/-- **The merge sort is `Link.sortBy`**: inserting `a` into the merge
sort of `l` puts it where the merge sort of `a :: l` has it, after the
elements of smaller key and before the others (`List.mergeSort_cons`). -/
theorem sortByFast_eq {α : Type} (key : α → Nat) : ∀ l : List α, sortByFast key l = sortBy key l
  | [] => by simp [sortByFast, sortBy]
  | a :: l => by
    have trans : ∀ x y z : α, decide (key x ≤ key y) → decide (key y ≤ key z) → decide (key x ≤ key z) := by
      intro x y z h1 h2; simp only [decide_eq_true_eq] at *; omega
    have total : ∀ x y : α, (decide (key x ≤ key y) || decide (key y ≤ key x)) := by
      intro x y; simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
    obtain ⟨l₁, l₂, h1, h2, h3⟩ := List.mergeSort_cons trans total a l
    have hs := List.pairwise_mergeSort trans total (a :: l)
    rw [h1, List.pairwise_append] at hs
    have ha : ∀ y ∈ l₂, key a ≤ key y := by
      intro y hy; have := (List.pairwise_cons.1 hs.2.1).1 y hy; simpa using this
    show _ = insertBy key a (sortBy key l)
    rw [← sortByFast_eq key l]
    unfold sortByFast
    rw [h1, h2, insertBy_append key a l₂ ha l₁ fun b hb => by simpa using h3 b hb]

end VerifiedCC.Target.ImageCheck
