/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Target.ImageCheck

/-!
# A linked program moved by a load bias (milestone 6)

The definitions `PieTransfer.checkFile_nil_at` is stated with
(`Linked.rebase`, `RawImage.shift`) and the facts about them that do not
depend on the check: moving every piece by `β` moves the layout's start
and every label by `β` and leaves the directives as they were; in a
well-formed linked program every label is at most `2 ^ 47`, so the
symbols' values (`Linked.symValue`) move by `β` too. Nothing here is
trusted.
-/

namespace VerifiedCC.Target.PieTransfer

open VerifiedCC.Target.X64 VerifiedCC.Target.Link VerifiedCC.Target.LinkCheck VerifiedCC.Target.ImageCheck

/-! ## Moving the model and the image -/

/-- The piece moved by `β`. -/
def _root_.VerifiedCC.Target.Link.Piece.rebase (β : Nat) (p : Piece) : Piece := { p with base := p.base + β }

/-- A range `[lo, hi)` moved by `β`. -/
def rebaseRange (β : Nat) (r : Nat × Nat) : Nat × Nat := (r.1 + β, r.2 + β)

/-- A GOT slot (`Component.gotSlots`, `Linked.got`) moved by `β`. -/
def rebaseSlot (β : Nat) (s : Label × Nat) : Label × Nat := (s.1, s.2 + β)

/-- The component with every piece, every candidate range
(`Component.relro`) and every GOT slot (`Component.gotSlots`) moved by
`β`. -/
def _root_.VerifiedCC.Target.Link.Component.rebase (β : Nat) (c : Component) : Component :=
  { c with pieces := c.pieces.map (·.rebase β), relro := c.relro.map (rebaseRange β),
           gotSlots := c.gotSlots.map (rebaseSlot β) }

/-- **The linked program at its run-time addresses**: every piece, every
kept range (`Linked.relro`; docs/design/CODE-MODELS.md, D5), and the
generated common pieces and split tails (`Linked.commonPieces`,
`Linked.commonTails`; docs/design/COMMONS.md, section 5), and the GOT
slots (`Linked.got`), moved by the load bias `β`. -/
def _root_.VerifiedCC.Target.Link.Linked.rebase (β : Nat) (L : Linked) : Linked :=
  { L with pieces := L.pieces.map (·.rebase β), relro := L.relro.map (rebaseRange β),
           commonPieces := L.commonPieces.map (·.rebase β), commonTails := L.commonTails.map (rebaseRange β),
           got := L.got.map (rebaseSlot β) }

/-- The image's sections and symbols moved by `β`, with the file's bytes
(no relocation applied: the code's bytes, which no relocation writes,
`Elf.codeByteAt`). -/
def _root_.VerifiedCC.Target.LinkCheck.RawImage.shift (β : Nat) (R : RawImage) : RawImage where
  sections := R.sections.map fun s => { s with addr := s.addr + β }
  symbols := R.symbols.map fun s => { s with value := s.value + β }

/-! ## The layout at a bias

Moving every piece by `β` moves the layout's start by `β` and leaves its
directives, gaps included, as they were. -/

namespace Rebase

variable (β : Nat)

@[simp] theorem piece_base (p : Piece) : (p.rebase β).base = p.base + β := rfl
@[simp] theorem piece_dirs (p : Piece) : (p.rebase β).dirs = p.dirs := rfl
@[simp] theorem piece_kind (p : Piece) : (p.rebase β).kind = p.kind := rfl
@[simp] theorem piece_foreign (p : Piece) : (p.rebase β).foreign = p.foreign := rfl
@[simp] theorem piece_image (p : Piece) : (p.rebase β).image = p.image := rfl
@[simp] theorem piece_size (p : Piece) : (p.rebase β).size = p.size := rfl
@[simp] theorem piece_hi (p : Piece) : (p.rebase β).hi = p.hi + β := by
  simp only [Piece.hi, piece_base, piece_size]; omega
@[simp] theorem piece_labels (p : Piece) : (p.rebase β).labels = p.labels := rfl
@[simp] theorem piece_mentions (p : Piece) : (p.rebase β).mentions = p.mentions := rfl
@[simp] theorem comp_pieces (c : Component) : (c.rebase β).pieces = c.pieces.map (·.rebase β) := rfl
@[simp] theorem comp_defs (c : Component) : (c.rebase β).defs = c.defs := rfl
@[simp] theorem comp_foreign (c : Component) : (c.rebase β).foreign = c.foreign := rfl
@[simp] theorem comp_writable (c : Component) : (c.rebase β).writable = c.writable := rfl
@[simp] theorem linked_pieces (L : Linked) : (L.rebase β).pieces = L.pieces.map (·.rebase β) := rfl
@[simp] theorem linked_externs (L : Linked) : (L.rebase β).externs = L.externs := rfl
@[simp] theorem linked_exported (L : Linked) : (L.rebase β).exported = L.exported := rfl
@[simp] theorem linked_envRet (L : Linked) : (L.rebase β).envRet = L.envRet := rfl
@[simp] theorem linked_symbols (L : Linked) : (L.rebase β).symbols = L.symbols := rfl
@[simp] theorem comp_relro (c : Component) : (c.rebase β).relro = c.relro.map (rebaseRange β) := rfl
@[simp] theorem comp_gotSlots (c : Component) : (c.rebase β).gotSlots = c.gotSlots.map (rebaseSlot β) := rfl
@[simp] theorem comp_fixedLoad (c : Component) : (c.rebase β).fixedLoad = c.fixedLoad := rfl
@[simp] theorem linked_got (L : Linked) : (L.rebase β).got = L.got.map (rebaseSlot β) := rfl
@[simp] theorem linked_fixedLoad (L : Linked) : (L.rebase β).fixedLoad = L.fixedLoad := rfl
@[simp] theorem linked_relro (L : Linked) : (L.rebase β).relro = L.relro.map (rebaseRange β) := rfl
@[simp] theorem linked_commonPieces (L : Linked) :
    (L.rebase β).commonPieces = L.commonPieces.map (·.rebase β) := rfl
@[simp] theorem linked_commonTails (L : Linked) :
    (L.rebase β).commonTails = L.commonTails.map (rebaseRange β) := rfl

theorem comp_labels (c : Component) : (c.rebase β).labels = c.labels := by
  simp [Component.labels, List.flatMap_map]

theorem comp_mentions (c : Component) : (c.rebase β).mentions = c.mentions := by
  simp [Component.mentions, List.flatMap_map]

theorem comp_refs (c : Component) : (c.rebase β).refs = c.refs := by
  simp [Component.refs, comp_mentions, comp_labels]

theorem withAddrs_fold (ds : List SDir) (acc : List (Nat × SDir)) (a : Nat) :
    (ds.foldl (fun (acc : List (Nat × SDir) × Nat) d => (acc.1 ++ [(acc.2, d)], acc.2 + d.size))
      (acc.map (fun x => (x.1 + β, x.2)), a + β)) =
    let r := ds.foldl (fun (acc : List (Nat × SDir) × Nat) d => (acc.1 ++ [(acc.2, d)], acc.2 + d.size)) (acc, a)
    (r.1.map (fun x => (x.1 + β, x.2)), r.2 + β) := by
  induction ds generalizing acc a with
  | nil => rfl
  | cons d ds ih =>
    simp only [List.foldl_cons]
    have := ih (acc ++ [(a, d)]) (a + d.size)
    simp only [List.map_append, List.map_cons, List.map_nil] at this
    rw [show a + β + d.size = a + d.size + β by omega]
    exact this

theorem piece_withAddrs (p : Piece) :
    (p.rebase β).withAddrs = p.withAddrs.map (fun x => (x.1 + β, x.2)) := by
  have := withAddrs_fold β p.dirs [] p.base
  simp only [List.map_nil] at this
  simp only [Piece.withAddrs, piece_dirs, piece_base, this]

theorem layoutFrom (pos : Nat) (ps : List Piece) :
    Linked.layoutFrom (pos + β) (ps.map (·.rebase β)) = Linked.layoutFrom pos ps := by
  induction ps generalizing pos with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.map_cons, Linked.layoutFrom, piece_base, piece_dirs, piece_hi, ih]
    congr 2
    by_cases h : pos < p.base
    · simp [h, show pos + β < p.base + β by omega, show p.base + β - (pos + β) = p.base - pos by omega]
    · simp [h, show ¬ pos + β < p.base + β by omega]

theorem exe_program (L : Linked) : (L.rebase β).exe.program = L.exe.program := by
  unfold Linked.exe
  cases h : L.pieces with
  | nil => simp [h]
  | cons p ps => simp [h, ← layoutFrom β p.base (p :: ps)]

theorem exe_start (L : Linked) (h : L.pieces ≠ []) :
    (L.rebase β).exe.startAddr = L.exe.startAddr + Int64.ofNat β := by
  unfold Linked.exe
  cases hp : L.pieces with
  | nil => exact absurd hp h
  | cons p ps => simp [hp, Int64.ofNat_add]

@[simp] theorem exe_resolve (L : Linked) : (L.rebase β).exe.resolve? = L.exe.resolve? := by
  unfold Linked.exe
  cases h : L.pieces <;> simp [h]

theorem labelFrom_add (l : Label) (c : Int64) : ∀ (ds : List SDir) (a : Int64),
    Linked.labelFrom l (a + c) ds = (Linked.labelFrom l a ds).map (· + c)
  | [], _ => rfl
  | d :: ds, a => by
    simp only [Linked.labelFrom]
    split
    · rfl
    · rw [show a + c + Int64.ofNat d.size = a + Int64.ofNat d.size + c by
        rw [Int64.add_assoc, Int64.add_comm c, ← Int64.add_assoc]]
      exact labelFrom_add l c ds _

/-- **A label's address moves by `β`** (modulo `2 ^ 64`, as Kraken adds). -/
theorem addr (L : Linked) (l : Label) : (L.rebase β).addr l = (L.addr l).map (· + Int64.ofNat β) := by
  by_cases h : L.pieces = []
  · simp [Linked.addr, Linked.exe, h, Linked.labelFrom]
  · simp only [Linked.addr, exe_program, exe_start β L h, labelFrom_add]

end Rebase

/-! ## Addresses as natural numbers

In a well-formed linked program every label's address is at most `2 ^ 47`
(`Linked.wfErrors`: the pieces in order, ending by then), so Kraken's
`Int64` sums do not wrap and the bias adds to the address. -/

namespace Bound

/-- `Linked.labelFrom` on natural numbers. -/
def labelFromN (l : Label) : Nat → List SDir → Option Nat
  | _, [] => none
  | a, d :: ds => if d.directive.isLabel l then some a else labelFromN l (a + d.size) ds

theorem labelFrom_ofNat (l : Label) : ∀ (ds : List SDir) (a : Nat),
    Linked.labelFrom l (Int64.ofNat a) ds = (labelFromN l a ds).map Int64.ofNat
  | [], _ => rfl
  | d :: ds, a => by
    simp only [Linked.labelFrom, labelFromN]
    split
    · rfl
    · rw [← Int64.ofNat_add]; exact labelFrom_ofNat l ds _

theorem labelFromN_le (l : Label) : ∀ (ds : List SDir) (a r : Nat),
    labelFromN l a ds = some r → r ≤ a + (ds.map (·.size)).sum
  | [], _, _, h => by simp [labelFromN] at h
  | d :: ds, a, r, h => by
    simp only [labelFromN] at h
    split at h
    · cases h; simp
    · have := labelFromN_le l ds _ r h; simp only [List.map_cons, List.sum_cons]; omega

@[simp] theorem blank_size (n : Nat) : (blank n).size = n := rfl

theorem dirs_size (p : Piece) : (p.dirs.map (·.size)).sum = p.size := rfl

/-- The layout from `pos` of pieces in order, each ending by `B`, ends by `B`. -/
theorem layout_le (B : Nat) : ∀ (ps : List Piece) (pos : Nat), (∀ x ∈ ps.zip ps.tail, x.1.hi ≤ x.2.base) →
    (∀ q ∈ ps.head?, pos ≤ q.base) → (∀ q ∈ ps, q.hi ≤ B) → pos ≤ B →
    pos + ((Linked.layoutFrom pos ps).map (·.size)).sum ≤ B
  | [], pos, _, _, _, h => by simpa [Linked.layoutFrom] using h
  | p :: ps, pos, ho, hh, hb, _ => by
    have hp : pos ≤ p.base := hh p (by simp)
    have ih := layout_le B ps p.hi (fun x hx => ho x (by
        cases ps with
        | nil => simp at hx
        | cons q qs => exact List.mem_cons_of_mem _ hx))
      (fun q hq => by
        cases ps with
        | nil => simp at hq
        | cons q' qs =>
          simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hq
          subst hq; exact ho (p, q') (by simp))
      (fun q hq => hb q (List.mem_cons_of_mem _ hq)) (hb p (by simp))
    simp only [Linked.layoutFrom, List.map_append, List.sum_append, dirs_size]
    have hhi : p.hi = p.base + p.size := rfl
    split
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, blank_size]; omega
    · simp only [List.map_nil, List.sum_nil]; omega

theorem wf_order {L : Linked} (h : L.wfErrors = []) : ∀ x ∈ L.pieces.zip L.pieces.tail, x.1.hi ≤ x.2.base := by
  intro x hx
  simp only [Linked.wfErrors, List.append_eq_nil_iff] at h
  have := List.filterMap_eq_nil_iff.mp h.1.1.1.1.1.1 x hx
  revert this; split <;> simp_all

theorem wf_high {L : Linked} (h : L.wfErrors = []) : ∀ p ∈ L.pieces, p.hi ≤ 2 ^ 47 := by
  simp only [Linked.wfErrors, List.append_eq_nil_iff] at h
  have := h.1.1.1.1.1.2
  revert this; split
  · rename_i ha; intro _; exact fun p hp => by simpa using List.all_eq_true.mp ha p hp
  · simp

/-- **A label's address in the linked program**, as a natural number,
ends by `B` when every piece does. -/
theorem addr_le {L : Linked} (h : L.wfErrors = []) (B : Nat) (hB : ∀ p ∈ L.pieces, p.hi ≤ B) {l : Label}
    {a : Int64} (ha : L.addr l = some a) : ∃ r, a = Int64.ofNat r ∧ r ≤ B := by
  unfold Linked.addr Linked.exe at ha
  cases hp : L.pieces with
  | nil => simp [hp, Linked.labelFrom] at ha
  | cons p ps =>
    simp only [hp, labelFrom_ofNat] at ha
    cases hr : labelFromN l p.base (Linked.layoutFrom p.base (p :: ps)) with
    | none => simp [hr] at ha
    | some r =>
      simp only [hr, Option.map_some, Option.some.injEq] at ha
      refine ⟨r, ha.symm, ?_⟩
      have := labelFromN_le l _ _ r hr
      have hl := layout_le B (p :: ps) p.base (hp ▸ wf_order h) (by simp) (hp ▸ hB)
        (Nat.le_trans (Nat.le_add_right _ _) (hB p (by simp [hp])))
      omega

theorem toNat_ofNat {r : Nat} (h : r < 2 ^ 64) : (Int64.ofNat r).toBitVec.toNat = r := by
  simp [Nat.mod_eq_of_lt h]

theorem toInt_ofNat {r : Nat} (h : r < 2 ^ 63) : (Int64.ofNat r).toInt = r := by
  rw [Int64.toInt_ofNat_of_lt h]

end Bound

/-! ## Symbol values at a bias -/

namespace Rebase

variable (β : Nat)

theorem symValue_eq (L : Linked) (l : Label) : L.symValue l = (L.addr l).map Int64.toInt := by
  simp only [Linked.symValue, X86Asm.Link.LinkModel.symValue, VerifiedAsm.Link.LinkCore.bind, Linked.model]
  cases L.addr l <;> rfl

/-- The pieces of the moved program end by `2 ^ 47`. -/
def Fits (L : Linked) : Prop := ∀ p ∈ L.pieces, p.hi + β ≤ 2 ^ 47

/-- A label's address, moved, as a natural number: the bias adds. -/
theorem addr_nat {L : Linked} (hwf : L.wfErrors = []) {β : Nat} (hβ : Fits β L) {l : Label} {a : Int64}
    (ha : L.addr l = some a) :
    a.toBitVec.toNat + β ≤ 2 ^ 47 ∧ (a + Int64.ofNat β).toBitVec.toNat = a.toBitVec.toNat + β ∧
      (a + Int64.ofNat β).toInt = a.toInt + β ∧ a.toInt = a.toBitVec.toNat := by
  obtain ⟨r, rfl, hr⟩ := Bound.addr_le hwf (2 ^ 47 - β) (fun p hp => by have := hβ p hp; omega) ha
  have hβ' : r + β ≤ 2 ^ 47 := by
    have : β ≤ 2 ^ 47 := by
      cases hp : L.pieces with
      | nil => simp [Linked.addr, Linked.exe, hp, Linked.labelFrom] at ha
      | cons p ps => have := hβ p (by simp [hp]); omega
    omega
  have h1 : (Int64.ofNat r).toBitVec.toNat = r := Bound.toNat_ofNat (by omega)
  have h2 : Int64.ofNat r + Int64.ofNat β = Int64.ofNat (r + β) := (Int64.ofNat_add r β).symm
  refine ⟨by omega, ?_, ?_, ?_⟩
  · rw [h2, Bound.toNat_ofNat (by omega), h1]
  · rw [h2, Bound.toInt_ofNat (by omega), Bound.toInt_ofNat (by omega)]; push_cast; rfl
  · rw [Bound.toInt_ofNat (by omega), h1]

/-- **The symbols' values move by `β`** (`S` of a relocation). -/
theorem symValue {L : Linked} (hwf : L.wfErrors = []) {β : Nat} (hβ : Fits β L) (l : Label) :
    (L.rebase β).symValue l = (L.symValue l).map (· + (β : Int)) := by
  rw [symValue_eq, symValue_eq, addr]
  cases ha : L.addr l with
  | none => rfl
  | some a => simp [(addr_nat hwf hβ ha).2.2.1]

theorem ofKind (L : Linked) (k : SecKind) : (L.rebase β).ofKind k = (L.ofKind k).map (·.rebase β) := by
  simp [Linked.ofKind, List.filter_map, Function.comp_def]

theorem hull (L : Linked) (k : SecKind) :
    (L.rebase β).hull k = if L.ofKind k = [] then (0, 0) else ((L.hull k).1 + β, (L.hull k).2 + β) := by
  unfold Linked.hull
  rw [ofKind]
  cases h : L.ofKind k with
  | nil => simp
  | cons p ps =>
    simp only [List.map_cons, reduceCtorEq, ite_false, piece_base, List.getLast?_map]
    cases ps.getLast? <;> simp

theorem images (L : Linked) : (L.rebase β).images = L.images := by
  simp [Linked.images, Linked.rebase, Function.comp_def]

theorem ofKindIn (L : Linked) (i : Nat) (k : SecKind) :
    (L.rebase β).ofKindIn i k = (L.ofKindIn i k).map (·.rebase β) := by
  simp [Linked.ofKindIn, Linked.rebase, List.filter_map, Function.comp_def]

theorem hullIn (L : Linked) (i : Nat) (k : SecKind) :
    (L.rebase β).hullIn i k = (L.hullIn i k).map (rebaseRange β) := by
  unfold Linked.hullIn
  rw [ofKindIn]
  cases L.ofKindIn i k with
  | nil => rfl
  | cons p ps =>
    simp only [List.map_cons, piece_base, List.getLast?_map, Option.map_some, rebaseRange]
    cases ps.getLast? <;> simp

/-- **The ranges of every section kind move by `β`**, one by one: the
code ranges (`hulls .text`) and the read-only ones (`hulls .rodata`). -/
theorem hulls (L : Linked) (k : SecKind) : (L.rebase β).hulls k = (L.hulls k).map (rebaseRange β) := by
  unfold Linked.hulls
  rw [images, List.map_filterMap]
  congr 1
  funext i
  rw [hullIn]

end Rebase

end VerifiedCC.Target.PieTransfer
