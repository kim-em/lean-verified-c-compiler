/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Target.Disasm

/-!
# The linked-image check in one pass (issues #70 and #94)

The specifications of the image check (`LinkCheck.check`,
`Disasm.decodeErrors` and `Disasm.disasmErrors`) look up each label in
the whole program. `Linked.addr` lays the program out again
(`Linked.exe`) and searches it, and the model's symbol values
(`Linked.symValue`, `Linked.modValue`) are `Linked.addr`'s. They also
number each piece's directives by `Piece.withAddrs`, which appends to the
end of a list for each directive. Both are quadratic in the size of the
image; on a large generated program they took most of the delivery time
(issue #94).

This file gives the same checks with the labels' addresses in a hash map
(`labelMap`, built from one layout: `ofFirst`, `labelsAt`) and each
piece's directives numbered in one pass (`addrsOf`). Each check is
written once more, over a link model `M` and a numbering `dirs`
(`contentErrorsOf`, `decodeErrorsOf`, `disasmErrorsOf`). Each is the
specification at the model's own values by definition
(`contentErrors_eq`, `decodeErrors_eq`, `disasmErrors_eq`), and the fast
check at the fast values. `checkFast_eq`, `decodeErrorsFast_eq` and
`disasmErrorsFast_eq` prove the fast checks equal to the specifications,
which `ImageCheck.checkFile` therefore need not run.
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

/-- The labels' addresses in the model from one layout of the program, in
a hash map (`labelMap_get`). -/
def labelMap (L : Linked) : Std.HashMap Label Int64 := ofFirst (labelsAt L.exe.withAddresses)

theorem labelMap_get (L : Linked) : (fun l => (labelMap L)[l]?) = L.addr := funext (fastAddr_eq L)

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

/-! ## The fast checks -/

/-- **`LinkCheck.check` in one pass** (`checkFast_eq`). -/
def checkFast (L : Linked) (R : RawImage) : List ImageError :=
  let M := modelOfMap (labelMap L)
  sectionErrors L R ++ pieceErrors L R ++
    contentErrorsWith L R (instrOkWith R M.symValue M.modValue) (dirBytesOf M) (fun p => addrsOf p.base p.dirs) ++
    symErrors L R

theorem checkFast_eq (L : Linked) (R : RawImage) : checkFast L R = check L R := by
  simp only [checkFast, modelOfMap_eq, addrsOf_withAddrs]; rfl

/-- **`Disasm.decodeErrors` in one pass** (`decodeErrorsFast_eq`). -/
def decodeErrorsFast (L : Linked) (R : RawImage) : List (Nat × String) :=
  let M := modelOfMap (labelMap L)
  decodeErrorsWith R (ourInstrsWith L fun p => addrsOf p.base p.dirs) (expectedWith M.symValue M.modValue)

theorem decodeErrorsFast_eq (L : Linked) (R : RawImage) : decodeErrorsFast L R = decodeErrors L R := by
  simp only [decodeErrorsFast, modelOfMap_eq, addrsOf_withAddrs]; rfl

/-- **`Disasm.disasmErrors` in one pass** (`disasmErrorsFast_eq`). -/
def disasmErrorsFast (L : Linked) (R : RawImage) (listing : String) : List (Nat × String) :=
  let M := modelOfMap (labelMap L)
  disasmErrorsWith R listing (ourInstrsWith L fun p => addrsOf p.base p.dirs) (expectedWith M.symValue M.modValue)

theorem disasmErrorsFast_eq (L : Linked) (R : RawImage) (listing : String) :
    disasmErrorsFast L R listing = disasmErrors L R listing := by
  simp only [disasmErrorsFast, modelOfMap_eq, addrsOf_withAddrs]; rfl

end VerifiedCC.Target.ImageCheck
