/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Emit.TotalOk

/-!
# The asm library's checker on emission's fragment

`checkSpec : CheckSpec` (`Proof/Emit/TotalOk.lean`): every `CheckOk`
program passes `Program.check`. It is proved against the checker's code
(`VerifiedAsm/Program/Check.lean` in the asm library). `TotalOk.lean` proves the section, item,
label, file and location passes (`check_nil_of`). This file proves the two
passes that read the label table's entries:

* `labelDefs_get`: on distinct, valid labels, the table maps each label to
  its item's position, section and index, and to the alignment state just
  after it (`alignState`, which replays the pass's alignment bookkeeping).
  `CheckOk.get_align` reads `AlignedAt` off it, and `CheckOk.get_later`
  reads `LaterIn`;
* `symbolErrors_nil`: the symbol pass, its table of symbols being the
  program's own (distinct names), and every non-local label a symbol
  defined at it;
* `referenceErrors_nil`: the reference pass. Every reference is `Known`,
  plain and not reserved, and no name is thread-local: the sections are
  standard and no symbol is a `tlsObject`.

The specification was requested upstream (kim-em/lean-verified-asm#14); the
proof is here so that it can move there.
-/

namespace VerifiedCC.Proof.Emit

open VerifiedAsm (Item Symbol Section SectionName Program Pos)
open X86Asm (x86_64)

abbrev PItem := Pos × SectionName × Item x86_64

/-- The fragment of an item's position. -/
def fragOf : Pos → Option Nat
  | .item si _ => some si
  | _ => none

/-- The label pass's alignment state after an item. -/
def alignStep (st : Nat × Option Nat) (x : PItem) : Nat × Option Nat :=
  let a := if fragOf x.1 != st.2 then 0 else st.1
  (match x.2.2 with
    | .align j _ => max a j
    | .kraken (.label _) | .loc .. | .cfi _ | .comment _ | .comm _ | .zero 0 => a
    | _ => 0, fragOf x.1)

def alignState (xs : List PItem) : Nat × Option Nat := xs.foldl alignStep (0, none)

theorem zipIdx_split_rank {α : Type} {xs : List α} {pre suf : List (α × Nat)} {a : α × Nat}
    (h : xs.zipIdx = pre ++ a :: suf) : a.2 = pre.length ∧ xs[pre.length]? = some a.1 := by
  have h1 := congrArg (·[pre.length]?) h
  simp only [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero,
    List.getElem?_zipIdx] at h1
  cases hx : xs[pre.length]? with
  | none => rw [hx] at h1; cases h1
  | some y => rw [hx] at h1; simp at h1; subst h1; simp

theorem map_fst_zipIdx_prefix {α : Type} {xs : List α} {pre suf : List (α × Nat)}
    (h : xs.zipIdx = pre ++ suf) : pre.map (·.1) = xs.take pre.length := by
  have := congrArg (fun l => (l.map (·.1)).take pre.length) h
  simp only [List.zipIdx_map_fst, List.map_append, List.take_left' (List.length_map ..)] at this
  exact this.symm

theorem alignState_append (xs : List PItem) (x : PItem) :
    alignState (xs ++ [x]) = alignStep (alignState xs) x := by
  simp [alignState, List.foldl_append]

theorem mem_labelsIn_of_getElem {pre : List ((Pos × SectionName × Item x86_64) × Nat)} {i : Nat} {x : PItem}
    {l : String} (h : (pre.map (·.1))[i]? = some x) (hl : x.2.2 = .kraken (.label l)) : l ∈ labelsIn pre := by
  rw [List.getElem?_map] at h
  cases hp : pre[i]? with
  | none => rw [hp] at h; cases h
  | some y =>
    rw [hp] at h
    simp only [Option.map_some, Option.some.injEq] at h
    subst h
    simp only [labelsIn, List.mem_filterMap]
    exact ⟨y, List.mem_of_getElem? hp, by rw [hl]; rfl⟩

/-- **The label table**: on distinct, valid labels, every label's entry
records its item's position, section, index and the alignment state just
after it. -/
theorem labelDefs_get (p : Program x86_64) (hnd : (labelsIn (VerifiedAsm.Check.items p).zipIdx).Nodup)
    (hok : ∀ l ∈ labelsIn (VerifiedAsm.Check.items p).zipIdx, VerifiedAsm.Names.validName l = true ∧
      l ∉ VerifiedAsm.Check.reservedNames ∧ l ∉ p.sections.map (·.name.name) ++ SectionName.standardNames)
    {i : Nat} {x : PItem} {l : String} (hx : (VerifiedAsm.Check.items p)[i]? = some x)
    (hl : x.2.2 = .kraken (.label l)) :
    (VerifiedAsm.Check.labelDefs p).1[l]? =
      some ⟨x.1, x.2.1, i, (alignState ((VerifiedAsm.Check.items p).take (i + 1))).1⟩ := by
  unfold VerifiedAsm.Check.labelDefs
  change (forIn (m := Id) (VerifiedAsm.Check.items p).zipIdx
    (((∅ : Std.HashMap String VerifiedAsm.Check.LabelDef), (#[] : Array VerifiedAsm.CheckError), (0 : Nat), (none : Option Nat))) _).1[l]? = _
  refine forIn_id_inv' (fun pre (st : Std.HashMap String VerifiedAsm.Check.LabelDef × Array VerifiedAsm.CheckError × Nat × Option Nat) =>
      st.2.1 = #[] ∧ (st.2.2.1, st.2.2.2) = alignState (pre.map (·.1)) ∧
      (∀ l, st.1.contains l = true ↔ l ∈ labelsIn pre) ∧
      ∀ (i : Nat) (x : PItem) (l : String), (pre.map (·.1))[i]? = some x → x.2.2 = .kraken (.label l) →
        st.1[l]? = some (⟨x.1, x.2.1, i, (alignState ((pre.map (·.1)).take (i + 1))).1⟩ : VerifiedAsm.Check.LabelDef))
    (fun (r : Std.HashMap String VerifiedAsm.Check.LabelDef × Array VerifiedAsm.CheckError × Nat × Option Nat) => r.1[l]? = some (⟨x.1, x.2.1, i, (alignState ((VerifiedAsm.Check.items p).take (i + 1))).1⟩ : VerifiedAsm.Check.LabelDef))
    ⟨rfl, rfl, by simp [labelsIn], by simp⟩ ?_ ?_
  · intro pre a suf b hsplit hP
    obtain ⟨hrk, -⟩ := zipIdx_split_rank hsplit
    obtain ⟨⟨pos, sec, it⟩, rank⟩ := a
    simp only at hrk
    subst hrk
    obtain ⟨defs, errs, al, fr⟩ := b
    obtain ⟨he, hA, hc, hg⟩ := hP
    simp only at he hA hc hg
    subst he
    have hrest : ∀ l, l ∈ labelsIn (pre ++ [((pos, sec, it), pre.length)]) ↔ l ∈ labelsIn pre ∨ itemLabel it = some l := by
      intro l; simp [labelsIn, List.filterMap_append]
    have hA' : alignState ((pre ++ [((pos, sec, it), pre.length)]).map (·.1)) = alignStep (al, fr) (pos, sec, it) := by
      rw [List.map_append, List.map_singleton, alignState_append, ← hA]
    -- indices of the extended prefix
    have hidx : ∀ i x, ((pre ++ [((pos, sec, it), pre.length)]).map (·.1))[i]? = some x →
        (i < pre.length ∧ (pre.map (·.1))[i]? = some x ∧
          ((pre ++ [((pos, sec, it), pre.length)]).map (·.1)).take (i + 1) = (pre.map (·.1)).take (i + 1)) ∨
        (i = pre.length ∧ x = (pos, sec, it) ∧
          ((pre ++ [((pos, sec, it), pre.length)]).map (·.1)).take (i + 1) = (pre ++ [((pos, sec, it), pre.length)]).map (·.1)) := by
      intro i x h
      rw [List.map_append] at h ⊢
      by_cases hi : i < pre.length
      · left
        have hi' : i < (pre.map (·.1)).length := by simpa using hi
        rw [List.getElem?_append_left hi'] at h
        exact ⟨hi, h, List.take_append_of_le_length (by simp; omega)⟩
      · right
        have hi' : (pre.map (·.1)).length ≤ i := by simpa using hi
        rw [List.getElem?_append_right hi'] at h
        have : i - (pre.map (·.1)).length = 0 := by
          cases h' : i - (pre.map (·.1)).length with
          | zero => rfl
          | succ k => rw [h'] at h; simp at h
        rw [this] at h
        simp at h
        have hil : i = pre.length := by simp at this hi'; omega
        subst hil
        refine ⟨rfl, h.symm, ?_⟩
        rw [List.take_of_length_le (by simp)]
    by_cases hlab : ∃ l, it = .kraken (.label l)
    · obtain ⟨l, rfl⟩ := hlab
      have hmem : l ∈ labelsIn (VerifiedAsm.Check.items p).zipIdx := by
        rw [hsplit]; simp [labelsIn, List.filterMap_append, itemLabel]
      obtain ⟨hv, hr, hsn⟩ := hok l hmem
      have hnd' := hnd
      rw [hsplit] at hnd'
      simp only [labelsIn, List.filterMap_append, List.filterMap_cons, itemLabel] at hnd'
      have hfresh : l ∉ labelsIn pre := by
        intro h
        exact (List.nodup_append.mp hnd').2.2 l h l (by simp) rfl
      have hcl : defs.contains l = false := by
        cases h : defs.contains l
        · rfl
        · exact absurd ((hc l).mp h) hfresh
      simp only [hv, hcl, Bool.not_true, Bool.false_eq_true, ite_false]
      have hr' : VerifiedAsm.Check.reservedNames.contains l = false := by
        cases h : VerifiedAsm.Check.reservedNames.contains l
        · rfl
        · exact absurd (List.contains_iff_mem.mp h) hr
      have hsn' : (List.map (fun x => x.name.name) p.sections ++ SectionName.standardNames).contains l = false := by
        cases h : (List.map (fun x => x.name.name) p.sections ++ SectionName.standardNames).contains l
        · rfl
        · exact absurd (List.contains_iff_mem.mp h) hsn
      simp only [hr', hsn', Bool.false_eq_true, ite_false]
      (repeat' split) <;> rename_i hfr <;> refine ⟨_, rfl, rfl, ?_, ?_, ?_⟩
      all_goals first
        | (rw [hA']; simp only [alignStep, fragOf, hfr]; done)
        | (rw [hA']; simp only [alignStep, fragOf]; simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hfr;
           simp [hfr]; done)
        | (intro l'; simp only [Std.HashMap.contains_insert, Bool.or_eq_true, beq_iff_eq, hc, hrest, itemLabel,
            Option.some.injEq]; exact Or.comm)
        | (intro i' x' l' h hl'
           rcases hidx i' x' h with ⟨-, h1, ht⟩ | ⟨rfl, rfl, ht⟩
           · rw [ht, Std.HashMap.getElem?_insert]
             have hne : ¬ (l == l') = true := by
               intro he; simp only [beq_iff_eq] at he; subst he
               exact hfresh (mem_labelsIn_of_getElem h1 hl')
             simp only [hne, Bool.false_eq_true, ite_false]
             exact hg i' x' l' h1 hl'
           · simp only [Item.kraken.injEq, Kraken.Directive.label.injEq] at hl'
             subst hl'
             rw [ht, hA', Std.HashMap.getElem?_insert_self]
             simp only [alignStep, fragOf]
             first
               | simp [hfr]
               | (simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hfr; simp [hfr]))
    · have hnone : itemLabel it = none := by
        cases it with
        | kraken d => cases d with
          | label l => exact absurd ⟨l, rfl⟩ hlab
          | _ => rfl
        | _ => rfl
      have hc' : ∀ l, defs.contains l = true ↔ l ∈ labelsIn (pre ++ [((pos, sec, it), pre.length)]) := by
        intro l; rw [hrest, hnone, hc]; simp
      have hg' : ∀ (i : Nat) (x : PItem) (l : String),
          ((pre ++ [((pos, sec, it), pre.length)]).map (·.1))[i]? = some x → x.2.2 = .kraken (.label l) →
          defs[l]? = some (⟨x.1, x.2.1, i, (alignState (((pre ++ [((pos, sec, it), pre.length)]).map (·.1)).take (i + 1))).1⟩ :
            VerifiedAsm.Check.LabelDef) := by
        intro i' x' l' h hl'
        rcases hidx i' x' h with ⟨-, h1, ht⟩ | ⟨rfl, rfl, ht⟩
        · rw [ht]; exact hg i' x' l' h1 hl'
        · exact absurd ⟨l', hl'⟩ hlab
      have fin : ∀ al' fr', (al', fr') = alignStep (al, fr) (pos, sec, it) →
          ∃ b', (pure (ForInStep.yield (defs, (#[] : Array VerifiedAsm.CheckError), al', fr')) :
            Id (ForInStep (Std.HashMap String VerifiedAsm.Check.LabelDef × Array VerifiedAsm.CheckError × Nat × Option Nat))) = ForInStep.yield b' ∧
            b'.2.1 = #[] ∧ (b'.2.2.1, b'.2.2.2) = alignState ((pre ++ [((pos, sec, it), pre.length)]).map (·.1)) ∧
            (∀ l, b'.1.contains l = true ↔ l ∈ labelsIn (pre ++ [((pos, sec, it), pre.length)])) ∧
            ∀ (i : Nat) (x : PItem) (l : String),
              ((pre ++ [((pos, sec, it), pre.length)]).map (·.1))[i]? = some x → x.2.2 = .kraken (.label l) →
              b'.1[l]? = some (⟨x.1, x.2.1, i, (alignState (((pre ++ [((pos, sec, it), pre.length)]).map (·.1)).take (i + 1))).1⟩ :
                VerifiedAsm.Check.LabelDef) :=
        fun al' fr' h => ⟨_, rfl, rfl, h.trans hA'.symm, hc', hg'⟩
      cases it with
      | kraken d =>
        cases d with
        | label l => exact absurd ⟨l, rfl⟩ hlab
        | _ => (dsimp only; repeat' split) <;> rename_i hfr <;> apply fin <;>
            ((try simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hfr); first | (subst hfr; simp [alignStep, fragOf]; done) | simp [alignStep, fragOf])
      | zero n => cases n <;> (simp only; repeat' split) <;> rename_i hfr <;> apply fin <;>
            ((try simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hfr); first | (subst hfr; simp [alignStep, fragOf]; done) | simp [alignStep, fragOf, hfr])
      | _ => (dsimp only; repeat' split) <;> rename_i hfr <;> apply fin <;>
            ((try simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hfr); first | (subst hfr; simp [alignStep, fragOf]; done) | simp [alignStep, fragOf, hfr])
  · intro b hb
    obtain ⟨-, -, -, hg⟩ := hb
    have hm : ((VerifiedAsm.Check.items p).zipIdx.map (·.1)) = VerifiedAsm.Check.items p := List.zipIdx_map_fst ..
    rw [← hm] at hx ⊢
    exact hg i x l hx hl


/-! ### Positions of the items of a section -/

/-- The items of a section, as the checker lists them. -/
def secItems (si : Nat) (s : Section x86_64) (k : Nat) (its : List (Item x86_64)) : List PItem :=
  (its.zipIdx k).map fun x => (Pos.item si x.2, s.name, x.1)

theorem secItems_append (si : Nat) (s : Section x86_64) (k : Nat) (a b : List (Item x86_64)) :
    secItems si s k (a ++ b) = secItems si s k a ++ secItems si s (k + a.length) b := by
  simp [secItems, List.zipIdx_append]

theorem secItems_cons (si : Nat) (s : Section x86_64) (k : Nat) (a : Item x86_64) (b : List (Item x86_64)) :
    secItems si s k (a :: b) = (Pos.item si k, s.name, a) :: secItems si s (k + 1) b := by
  simp [secItems, List.zipIdx_cons]

theorem items_section {p : Program x86_64} {s : Section x86_64} (hs : s ∈ p.sections) :
    ∃ si X Y, VerifiedAsm.Check.items p = X ++ secItems si s 0 s.items ++ Y := by
  obtain ⟨si, hsi⟩ : ∃ si, (s, si) ∈ p.sections.zipIdx := by
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hs
    exact ⟨i, List.mem_zipIdx_iff_getElem?.mpr hi⟩
  obtain ⟨A, B, hAB⟩ := List.append_of_mem hsi
  refine ⟨si, A.flatMap (fun (x : Section x86_64 × Nat) => x.1.items.zipIdx.map fun (it, ii) => (Pos.item x.2 ii, x.1.name, it)),
    B.flatMap (fun (x : Section x86_64 × Nat) => x.1.items.zipIdx.map fun (it, ii) => (Pos.item x.2 ii, x.1.name, it)), ?_⟩
  unfold VerifiedAsm.Check.items
  rw [hAB]
  simp [secItems, List.flatMap_append]

theorem getElem_take_of_split {X Y : List PItem} {y : PItem} {L : List PItem} (h : L = X ++ y :: Y) :
    L[X.length]? = some y ∧ L.take (X.length + 1) = X ++ [y] := by
  subst h
  refine ⟨by simp, ?_⟩
  simp [List.take_append, List.take_of_length_le]

/-- Transparent items in fragment `si` keep the alignment state at least `j`. -/
theorem alignState_mono {si j : Nat} :
    ∀ (M : List PItem) (st : Nat × Option Nat), j ≤ st.1 → st.2 = some si →
      (∀ m ∈ M, fragOf m.1 = some si ∧ Item.transparent m.2.2 = true) →
      j ≤ (M.foldl alignStep st).1 ∧ (M.foldl alignStep st).2 = some si
  | [], st, h1, h2, _ => ⟨h1, h2⟩
  | m :: M, st, h1, h2, hM => by
    obtain ⟨hf, ht⟩ := hM m (by simp)
    apply alignState_mono M
    · obtain ⟨pos, sec, it⟩ := m
      simp only [alignStep, hf, h2, bne_self_eq_false, Bool.false_eq_true, ite_false]
      simp only [Item.transparent] at ht
      split at ht <;> simp_all <;> omega
    · obtain ⟨pos, sec, it⟩ := m
      simp only [alignStep, hf]
    · exact fun m' hm' => hM m' (by simp [hm'])

theorem alignState_label_ge {X M : List PItem} {si a b j : Nat} {f : VerifiedAsm.AlignFill} {sn : SectionName}
    {n : String} (hM : ∀ m ∈ M, fragOf m.1 = some si ∧ Item.transparent m.2.2 = true) :
    j ≤ (alignState (X ++ (Pos.item si a, sn, .align j f) :: M ++ [(Pos.item si b, sn, .kraken (.label n))])).1 := by
  have := alignState_mono (si := si) (j := j) (M ++ [(Pos.item si b, sn, .kraken (.label n))])
    (alignStep (alignState X) (Pos.item si a, sn, .align j f)) (by simp [alignStep, fragOf]; omega)
    (by simp [alignStep, fragOf])
    (by
      intro m hm
      simp only [List.mem_append, List.mem_singleton] at hm
      rcases hm with hm | rfl
      · exact hM m hm
      · exact ⟨rfl, rfl⟩)
  simpa [alignState, List.foldl_append] using this.1

/-- An item of the program lies in one of its sections. -/
theorem items_sec {p : Program x86_64} {x : PItem} (hx : x ∈ VerifiedAsm.Check.items p) :
    ∃ s ∈ p.sections, x.2.1 = s.name := by
  simp only [VerifiedAsm.Check.items, List.mem_flatMap, List.mem_map] at hx
  obtain ⟨⟨s, si⟩, hs, ⟨it, ii⟩, -, rfl⟩ := hx
  exact ⟨s, List.fst_mem_of_mem_zipIdx hs, rfl⟩

/-- A label of `labelsOf` is an item of the program, in its section. -/
theorem labelsOf_item {p : Program x86_64} {l : String} {sec : SectionName} (h : (l, sec) ∈ labelsOf p) :
    ∃ (i : Nat) (x : PItem), (VerifiedAsm.Check.items p)[i]? = some x ∧ x.2 = (sec, .kraken (.label l)) := by
  simp only [labelsOf, List.mem_flatMap, List.mem_filterMap] at h
  obtain ⟨s, hs, it, hit, he⟩ := h
  cases it with
  | kraken d =>
    cases d with
    | label l' =>
      simp only [Option.some.injEq, Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      obtain ⟨si, X, Y, hL⟩ := items_section hs
      obtain ⟨P, Q, hPQ⟩ := List.append_of_mem hit
      rw [hPQ, secItems_append, secItems_cons] at hL
      have := getElem_take_of_split (L := VerifiedAsm.Check.items p) (X := X ++ secItems si s 0 P) (y := (Pos.item si (0 + P.length), s.name, .kraken (.label l')))
        (Y := secItems si s (0 + P.length + 1) Q ++ Y) (by rw [hL]; simp)
      exact ⟨_, _, this.1, rfl⟩
    | _ => cases he
  | _ => cases he


/-! ### The label table of a `CheckOk` program -/

theorem CheckOk.get {p : Program x86_64} (h : CheckOk p) {X Y : List PItem} {y : PItem} {l : String}
    (hL : VerifiedAsm.Check.items p = X ++ y :: Y) (hl : y.2.2 = .kraken (.label l)) :
    (VerifiedAsm.Check.labelDefs p).1[l]? = some ⟨y.1, y.2.1, X.length, (alignState (X ++ [y])).1⟩ := by
  obtain ⟨h1, h2⟩ := getElem_take_of_split hL
  rw [labelDefs_get p (by rw [labelsIn_items]; exact h.labelsNodup)
    (fun l hl => by
      rw [labelsIn_items] at hl
      obtain ⟨h1, h2, h3, -⟩ := h.labels l hl
      exact ⟨h1, h2, h3⟩) h1 hl, h2]

/-- A label of a `CheckOk` program has an entry in its section. -/
theorem CheckOk.get_sec {p : Program x86_64} (h : CheckOk p) {l : String} {sec : SectionName}
    (hl : (l, sec) ∈ labelsOf p) : ∃ d, (VerifiedAsm.Check.labelDefs p).1[l]? = some d ∧ d.sec = sec := by
  obtain ⟨i, x, hx, hxe⟩ := labelsOf_item hl
  obtain ⟨X, Y, hL, hlen⟩ : ∃ X Y, VerifiedAsm.Check.items p = X ++ x :: Y ∧ X.length = i := by
    obtain ⟨hi, he⟩ := List.getElem?_eq_some_iff.mp hx
    refine ⟨(VerifiedAsm.Check.items p).take i, (VerifiedAsm.Check.items p).drop (i + 1), ?_, by simp; omega⟩
    rw [← he, List.getElem_cons_drop, List.take_append_drop]
  refine ⟨_, h.get hL (by rw [hxe]), ?_⟩
  simp [hxe]

theorem std_not_tls {s : SectionName} (h : StdSection s) : s.isTls = false := by
  rcases h with rfl | rfl | rfl | rfl <;> rfl

/-- Every entry of the label table is in a standard section. -/
theorem CheckOk.get_std {p : Program x86_64} (h : CheckOk p) {l : String} {d : VerifiedAsm.Check.LabelDef}
    (hd : (VerifiedAsm.Check.labelDefs p).1[l]? = some d) : StdSection d.sec := by
  have hc : (VerifiedAsm.Check.labelDefs p).1.contains l = true := by
    rw [Std.HashMap.contains_eq_isSome_getElem?, hd]; rfl
  have hm := (h.labelDefs.2 l).mp hc
  simp only [List.mem_map] at hm
  obtain ⟨⟨l', sec⟩, hm, rfl⟩ := hm
  obtain ⟨d', hd', hs⟩ := h.get_sec hm
  rw [hd] at hd'
  cases hd'
  obtain ⟨i, x, hx, hxe⟩ := labelsOf_item hm
  obtain ⟨s, hs', hn⟩ := items_sec (List.mem_of_getElem? hx)
  rw [hs, ← show x.2.1 = sec by rw [hxe], hn]
  exact h.sections s hs'

/-- An alignment before a symbol's label is recorded in its entry. -/
theorem CheckOk.get_align {p : Program x86_64} (h : CheckOk p) {n : String} {k : Nat} (ha : AlignedAt p n k)
    {d : VerifiedAsm.Check.LabelDef} (hd : (VerifiedAsm.Check.labelDefs p).1[n]? = some d) : k ≤ d.align := by
  rcases ha with rfl | ⟨s, hs, pre, mid, post, j, f, hit, hk, hmid⟩
  · exact Nat.zero_le _
  obtain ⟨si, X, Y, hL⟩ := items_section hs
  rw [hit] at hL
  simp only [secItems_append, secItems_cons, List.append_assoc, List.cons_append,
    List.nil_append] at hL
  have hL' : VerifiedAsm.Check.items p = (X ++ secItems si s 0 pre ++ (Pos.item si (0 + pre.length), s.name, .align j f) ::
      secItems si s (0 + pre.length + 1) mid) ++ (Pos.item si (0 + pre.length + 1 + mid.length), s.name, .kraken (.label n)) ::
      (secItems si s (0 + pre.length + 1 + mid.length + 1) post ++ Y) := by
    rw [hL]; simp
  rw [h.get hL' rfl] at hd
  cases hd
  refine Nat.le_trans hk ?_
  simp only [List.append_assoc, List.cons_append]
  have := alignState_label_ge (X := X ++ secItems si s 0 pre) (M := secItems si s (0 + pre.length + 1) mid)
    (si := si) (a := 0 + pre.length) (b := 0 + pre.length + 1 + mid.length) (j := j) (f := f) (sn := s.name) (n := n)
    (by
      intro m hm
      simp only [secItems, List.mem_map] at hm
      obtain ⟨⟨it, ii⟩, hii, rfl⟩ := hm
      exact ⟨rfl, hmid it (List.fst_mem_of_mem_zipIdx hii)⟩)
  simpa [List.append_assoc] using this

/-- A size label after a symbol's label is in its section, at a later rank. -/
theorem CheckOk.get_later {p : Program x86_64} (h : CheckOk p) {n e : String} (hl : LaterIn p n e)
    {d : VerifiedAsm.Check.LabelDef} (hd : (VerifiedAsm.Check.labelDefs p).1[n]? = some d) :
    ∃ de, (VerifiedAsm.Check.labelDefs p).1[e]? = some de ∧ de.sec = d.sec ∧ d.rank ≤ de.rank := by
  obtain ⟨s, hs, pre, mid, post, hit⟩ := hl
  obtain ⟨si, X, Y, hL⟩ := items_section hs
  rw [hit] at hL
  simp only [secItems_append, secItems_cons, List.append_assoc, List.cons_append,
    List.nil_append] at hL
  have h1 : VerifiedAsm.Check.items p = (X ++ secItems si s 0 pre) ++ (Pos.item si (0 + pre.length), s.name, .kraken (.label n)) ::
      (secItems si s (0 + pre.length + 1) mid ++ (Pos.item si (0 + pre.length + 1 + mid.length), s.name, .kraken (.label e)) ::
      (secItems si s (0 + pre.length + 1 + mid.length + 1) post ++ Y)) := by
    rw [hL]; simp
  have h2 : VerifiedAsm.Check.items p = (X ++ secItems si s 0 pre ++ (Pos.item si (0 + pre.length), s.name, .kraken (.label n)) ::
      secItems si s (0 + pre.length + 1) mid) ++ (Pos.item si (0 + pre.length + 1 + mid.length), s.name, .kraken (.label e)) ::
      (secItems si s (0 + pre.length + 1 + mid.length + 1) post ++ Y) := by
    rw [hL]; simp
  rw [h.get h1 rfl] at hd
  cases hd
  refine ⟨_, h.get h2 rfl, rfl, ?_⟩
  simp


/-! ### The symbol pass -/

theorem bool_contains_false {l : List String} {n : String} (h : n ∉ l) : l.contains n = false := by
  cases hc : l.contains n
  · rfl
  · exact absurd (List.contains_iff_mem.mp hc) h

theorem symbolErrors_nil {p : Program x86_64} (h : CheckOk p) :
    VerifiedAsm.Check.symbolErrors p (VerifiedAsm.Check.labelDefs p).1 = [] := by
  unfold VerifiedAsm.Check.symbolErrors
  change (forIn (m := Id) (VerifiedAsm.Check.items p)
    ((forIn (m := Id) (VerifiedAsm.Check.items p)
      (forIn (m := Id) p.symbols.zipIdx ((#[] : Array VerifiedAsm.CheckError), (∅ : Std.HashMap String Symbol)) _).1 _),
      (∅ : Std.HashSet String)) _).1.toList = []
  -- The `.comm` pass: emission makes no `.comm` item (`ItemOk`).
  rw [forIn_id_fix (VerifiedAsm.Check.items p) (_, (∅ : Std.HashSet String))]
  rotate_left
  · intro x hx
    obtain ⟨pos, sec, it⟩ := x
    cases it with
    | comm l =>
      exfalso
      simp only [VerifiedAsm.Check.items, List.mem_flatMap, List.mem_map] at hx
      obtain ⟨⟨s, si⟩, hs, ⟨it, ii⟩, hii, he⟩ := hx
      cases he
      exact h.items s (List.fst_mem_of_mem_zipIdx hs) _ (List.fst_mem_of_mem_zipIdx hii)
    | _ => rfl
  dsimp only
  generalize hr : forIn (m := Id) p.symbols.zipIdx ((#[] : Array VerifiedAsm.CheckError), (∅ : Std.HashMap String Symbol)) _ = r
  have key : r.1 = #[] ∧ ∀ s ∈ p.symbols, r.2[s.name]? = some s := by
    rw [← hr]
    clear hr
    refine forIn_id_inv' (fun pre (st : Array VerifiedAsm.CheckError × Std.HashMap String Symbol) =>
        st.1 = #[] ∧ (∀ n, st.2.contains n = true ↔ n ∈ pre.map (·.1.name)) ∧
          ∀ s ∈ pre.map (·.1), st.2[s.name]? = some s)
      (fun (r : Array VerifiedAsm.CheckError × Std.HashMap String Symbol) => r.1 = #[] ∧ ∀ s ∈ p.symbols, r.2[s.name]? = some s)
      ⟨rfl, by simp, by simp⟩ ?_ ?_
    · intro pre a suf b hsplit hP
      obtain ⟨s, i⟩ := a
      obtain ⟨errs, syms⟩ := b
      obtain ⟨he, hc, hg⟩ := hP
      simp only at he hc hg
      subst he
      have hs : s ∈ p.symbols := by
        have : (s, i) ∈ p.symbols.zipIdx := by rw [hsplit]; simp
        exact List.fst_mem_of_mem_zipIdx this
      have hnd := h.symbolsNodup
      have hm : p.symbols.map (·.name) = pre.map (·.1.name) ++ s.name :: suf.map (·.1.name) := by
        have := congrArg (List.map (·.1.name)) hsplit
        simp only [List.map_append, List.map_cons] at this
        rw [← this, show (fun x : Symbol × Nat => x.1.name) = (fun x : Symbol => x.name) ∘ Prod.fst from rfl,
          ← List.map_map, List.zipIdx_map_fst]
      rw [hm] at hnd
      have hfresh : s.name ∉ pre.map (·.1.name) := fun hh =>
        (List.nodup_append.mp hnd).2.2 _ hh _ (by simp) rfl
      have hcs : syms.contains s.name = false := by
        cases hh : syms.contains s.name
        · rfl
        · exact absurd ((hc _).mp hh) hfresh
      obtain ⟨hv, hres, hloc, hsec, hvis, htls, hdef⟩ := h.symbols s hs
      -- A symbol of another visibility than the default is global.
      have hlv : (s.binding == .local && s.visibility != .default) = false := by
        rcases hvis with hvis | ⟨hvis, hb⟩
        · simp [hvis]
        · simp [hb]
      simp only [hv, bool_contains_false hres, hloc, hcs, hlv, Bool.not_true, Bool.false_eq_true, ite_false,
        bne_self_eq_false, Bool.and_false]
      have hsec' : (List.map (fun x => x.name.name) p.sections ++ SectionName.standardNames ++
          [".note.GNU-stack", ".note.gnu.property"]).contains s.name = false := bool_contains_false hsec
      simp only [hsec', Bool.false_eq_true, ite_false]
      have fin : ∃ b', (pure (ForInStep.yield ((#[] : Array VerifiedAsm.CheckError), syms.insert s.name s)) :
          Id (ForInStep (Array VerifiedAsm.CheckError × Std.HashMap String Symbol))) = ForInStep.yield b' ∧
          b'.1 = #[] ∧ (∀ n, b'.2.contains n = true ↔ n ∈ (pre ++ [(s, i)]).map (·.1.name)) ∧
          ∀ s' ∈ (pre ++ [(s, i)]).map (·.1), b'.2[s'.name]? = some s' := by
        refine ⟨_, rfl, rfl, fun n => ?_, fun s' hs' => ?_⟩
        · simp only [Std.HashMap.contains_insert, Bool.or_eq_true, beq_iff_eq, hc, List.map_append,
            List.map_cons, List.map_nil, List.mem_append, List.mem_singleton]
          rw [eq_comm (a := s.name)]; exact Or.comm
        · simp only [List.map_append, List.map_cons, List.map_nil, List.mem_append, List.mem_singleton] at hs'
          rw [Std.HashMap.getElem?_insert]
          rcases hs' with hs' | rfl
          · have hne : ¬ (s.name == s'.name) = true := by
              intro he; simp only [beq_iff_eq] at he
              apply hfresh
              rw [he]
              simp only [List.mem_map] at hs' ⊢
              obtain ⟨y, hy, rfl⟩ := hs'
              exact ⟨y, hy, rfl⟩
            simp only [hne, Bool.false_eq_true, ite_false]
            exact hg s' hs'
          · simp
      cases hd : s.definition with
      | none =>
        rw [hd] at hdef
        have hb : (s.binding == VerifiedAsm.Binding.local) = false := by
          cases hh : s.binding <;> rw [hh] at hdef <;> first | rfl | exact absurd rfl hdef
        simp only [hb, Bool.false_eq_true, ite_false]
        exact fin
      | some df =>
        rw [hd] at hdef
        cases df with
        | common size align =>
          obtain ⟨hb, ht, hsz, k, rfl, hk⟩ := hdef
          -- No label has the common's name: a label of a name that is not
          -- a local label's is a symbol defined at it, and symbols are
          -- named once.
          have hnl : (VerifiedAsm.Check.labelDefs p).1.contains s.name = false := by
            cases hc' : (VerifiedAsm.Check.labelDefs p).1.contains s.name
            · rfl
            · exfalso
              obtain ⟨-, -, -, hsym⟩ := h.labels _ ((h.labelDefs.2 _).mp hc')
              obtain ⟨sy, hsy, hn, size', k', hd'⟩ := hsym hloc
              have := eq_of_nodup_map' h.symbolsNodup hsy hs hn
              subst this
              rw [hd] at hd'; cases hd'
          have hal : ¬ ((2 ^ k == 0 || 2 ^ k &&& (2 ^ k - 1) != 0 || decide (2 ^ k > 2 ^ VerifiedAsm.maxLog2Align)) = true) := by
            have h1 : (2 ^ k == 0) = false := by simp
            have h2 : 2 ^ k &&& (2 ^ k - 1) = 0 := by rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_self]
            have h3 : ¬ 2 ^ k > 2 ^ VerifiedAsm.maxLog2Align := Nat.not_lt.mpr (Nat.pow_le_pow_right (by decide) hk)
            simp [h1, h2, h3]
          have hsz' : ¬ size ≥ 2 ^ 64 := Nat.not_le.mpr hsz
          simp only [hnl, hb, ht, Bool.false_eq_true, ite_false, bne_self_eq_false, reduceCtorEq, beq_iff_eq,
            hsz', hal]
          exact fin
        | atLabel size k =>
          obtain ⟨⟨sec, hsl, hfun⟩, hk, hal, hsz⟩ := hdef
          obtain ⟨d, hdd, hds⟩ := h.get_sec hsl
          simp only [hdd]
          have hstd := h.get_std hdd
          have hk' : ¬ k > VerifiedAsm.maxLog2Align := Nat.not_lt.mpr hk
          have hal' : ¬ d.align < k := Nat.not_lt.mpr (h.get_align hal hdd)
          have hdt : d.sec.isTls = false := std_not_tls hstd
          cases ht : s.type
          · have hcd : d.sec.isCode = true := by rw [hds, hfun ht]; rfl
            simp only [hcd, hdt]
            simp only [hk', hal', Bool.not_true, Bool.not_false, Bool.and_true, Bool.false_eq_true, ite_false]
            cases size with
            | bytes b =>
              have : ¬ b ≥ 2 ^ 64 := Nat.not_le.mpr hsz
              simp only [this, ite_false]
              exact fin
            | untilLabel e =>
              obtain ⟨de, hde, hsec2, hrk⟩ := h.get_later hsz hdd
              have : ¬ ((de.sec != d.sec || decide (de.rank < d.rank)) = true) := by
                simp [hsec2]; omega
              simp only [hde, this]
              exact fin
          · simp only [hdt]
            simp only [hk', hal', Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_false]
            cases size with
            | bytes b =>
              have : ¬ b ≥ 2 ^ 64 := Nat.not_le.mpr hsz
              simp only [this, ite_false]
              exact fin
            | untilLabel e =>
              obtain ⟨de, hde, hsec2, hrk⟩ := h.get_later hsz hdd
              have : ¬ ((de.sec != d.sec || decide (de.rank < d.rank)) = true) := by
                simp [hsec2]; omega
              simp only [hde, this]
              exact fin
          · exact absurd ht htls
          · simp only [hdt]
            simp only [hk', hal', Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_false]
            cases size with
            | bytes b =>
              have : ¬ b ≥ 2 ^ 64 := Nat.not_le.mpr hsz
              simp only [this, ite_false]
              exact fin
            | untilLabel e =>
              obtain ⟨de, hde, hsec2, hrk⟩ := h.get_later hsz hdd
              have : ¬ ((de.sec != d.sec || decide (de.rank < d.rank)) = true) := by
                simp [hsec2]; omega
              simp only [hde, this]
              exact fin
    · intro b hb
      refine ⟨hb.1, fun s hs => hb.2.2 s ?_⟩
      simpa using hs
  obtain ⟨r1, r2⟩ := r
  obtain ⟨h1, h2⟩ := key
  simp only at h1 h2
  subst h1
  clear hr
  rw [forIn_id_fix]
  · intro x hx
    obtain ⟨pos, sec, it⟩ := x
    cases it with
    | kraken dd =>
      cases dd with
      | label l =>
        dsimp only
        split
        · next hc =>
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
          have hlab : l ∈ (labelsOf p).map (·.1) := by
            rw [← labelsIn_items]
            simp only [labelsIn, List.mem_filterMap]
            obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hx
            exact ⟨((pos, sec, .kraken (.label l)), i), List.mem_zipIdx_iff_getElem?.mpr hi, rfl⟩
          obtain ⟨-, -, -, hsym⟩ := h.labels l hlab
          obtain ⟨sy, hsy, hn, size, k, hdef⟩ := hsym hc.1
          have := h2 sy hsy
          rw [hn] at this
          rw [this]
          obtain ⟨name, binding, vis, type, df⟩ := sy
          simp only at hdef
          subst hdef
          rfl
        · rfl
      | _ => rfl
    | _ => rfl



/-! ### The reference pass -/

theorem items_mem {p : Program x86_64} {x : PItem} (hx : x ∈ VerifiedAsm.Check.items p) :
    ∃ s ∈ p.sections, x.2.1 = s.name ∧ x.2.2 ∈ s.items := by
  simp only [VerifiedAsm.Check.items, List.mem_flatMap, List.mem_map] at hx
  obtain ⟨⟨s, si⟩, hs, ⟨it, ii⟩, hii, rfl⟩ := hx
  exact ⟨s, List.fst_mem_of_mem_zipIdx hs, rfl, List.fst_mem_of_mem_zipIdx hii⟩

/-- The reference pass's table of symbols, its first occurrence of each name. -/
theorem declared_facts {P : Symbol → Prop} : ∀ (syms : List Symbol) (m : Std.HashMap String Symbol),
    (∀ (l : String) (s : Symbol), m[l]? = some s → P s) → (∀ s ∈ syms, P s) →
    let r := syms.foldl (fun m s => if m.contains s.name then m else m.insert s.name s) m
    (∀ l, r.contains l = true ↔ m.contains l = true ∨ l ∈ syms.map (·.name)) ∧
      ∀ (l : String) (s : Symbol), r[l]? = some s → P s
  | [], m, hm, _ => ⟨by simp, hm⟩
  | s :: syms, m, hm, hs => by
    have hm' : ∀ (l : String) (s' : Symbol), (if m.contains s.name then m else m.insert s.name s)[l]? = some s' → P s' := by
      intro l s' h'
      split at h'
      · exact hm l s' h'
      · rw [Std.HashMap.getElem?_insert] at h'
        split at h'
        · cases h'; exact hs s (by simp)
        · exact hm l s' h'
    obtain ⟨h1, h2⟩ := declared_facts syms _ hm' (fun s' h' => hs s' (by simp [h']))
    refine ⟨fun l => ?_, h2⟩
    simp only [List.foldl_cons]
    rw [h1 l]
    split
    · next hc =>
      simp only [List.map_cons, List.mem_cons]
      constructor
      · rintro (h | h)
        · exact .inl h
        · exact .inr (.inr h)
      · rintro (h | h | h)
        · exact .inl h
        · subst h; exact .inl hc
        · exact .inr h
    · simp only [Std.HashMap.contains_insert, Bool.or_eq_true, beq_iff_eq, List.map_cons, List.mem_cons]
      constructor
      · rintro ((h | h) | h)
        · exact .inr (.inl h.symm)
        · exact .inl h
        · exact .inr (.inr h)
      · rintro (h | h | h)
        · exact .inl (.inr h)
        · exact .inl (.inl h.symm)
        · exact .inr h

theorem referenceErrors_nil {p : Program x86_64} (h : CheckOk p) :
    VerifiedAsm.Check.referenceErrors p (VerifiedAsm.Check.labelDefs p).1 = [] := by
  unfold VerifiedAsm.Check.referenceErrors
  dsimp only
  have hdecl := declared_facts (P := fun s => s ∈ p.symbols) p.symbols ∅ (by simp) (fun s hs => hs)
  simp only at hdecl
  generalize p.symbols.foldl (fun (m : Std.HashMap String Symbol) s => if m.contains s.name then m else m.insert s.name s) ∅ = decl at hdecl ⊢
  obtain ⟨hdc, hdg⟩ := hdecl
  have hknown : ∀ l, Known p l → ((VerifiedAsm.Check.labelDefs p).1.contains l || decl.contains l) = true := by
    intro l hl
    rcases hl with hl | hl
    · simp [(h.labelDefs.2 l).mpr hl]
    · simp [(hdc l).mpr (.inr hl)]
  have htls : ∀ l : String, (((VerifiedAsm.Check.labelDefs p).1[l]?.any (fun (x : VerifiedAsm.Check.LabelDef) => x.sec.isTls)) ||
      (decl[l]?.any (fun (x : Symbol) => x.type == VerifiedAsm.SymType.tlsObject))) = false := by
    intro l
    have e1 : ((VerifiedAsm.Check.labelDefs p).1[l]?.any (fun (x : VerifiedAsm.Check.LabelDef) => x.sec.isTls)) = false := by
      cases h1 : (VerifiedAsm.Check.labelDefs p).1[l]? with
      | none => rfl
      | some d => simp only [Option.any_some, std_not_tls (h.get_std h1)]
    have e2 : (decl[l]?.any (fun (x : Symbol) => x.type == VerifiedAsm.SymType.tlsObject)) = false := by
      cases h2 : decl[l]? with
      | none => rfl
      | some s =>
        have := (h.symbols s (hdg l s h2)).2.2.2.2.2.1
        simp only [Option.any_some]
        cases ht : s.type <;> first | rfl | exact absurd ht this
    rw [e1, e2]; rfl
  rw [List.flatMap_eq_nil_iff]
  intro x hx
  obtain ⟨s, hs, hsec, hit⟩ := items_mem hx
  obtain ⟨pos, sec, it⟩ := x
  simp only at hsec hit ⊢
  subst hsec
  have hok := h.items s hs it hit
  have hres : ∀ l, l ∉ VerifiedAsm.Check.reservedNames → VerifiedAsm.Check.reservedNames.contains l = false :=
    fun l hl => bool_contains_false hl
  cases it with
  | kraken dd =>
    cases dd with
    | instr i =>
      obtain ⟨-, -, hmod, hplt, hdiff, hrefs⟩ := hok
      have hrefs' : ∀ l ∈ x86_64.instrRefs i, VerifiedAsm.Names.isPlain l = true ∧ Known p l ∧
          l ∉ VerifiedAsm.Check.reservedNames := hrefs
      simp only [hmod, hplt, hdiff, List.flatMap_nil, List.filterMap_nil, List.append_nil,
        List.append_eq_nil_iff]
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · rw [List.flatMap_eq_nil_iff]
        intro l hl
        obtain ⟨-, hk, hr⟩ := hrefs' l hl
        simp [hknown l hk, hr]
      · rw [List.filterMap_eq_nil_iff]
        intro l _
        simp [htls l]
      · rw [List.filterMap_eq_nil_iff]
        intro l hl
        simp [VerifiedAsm.Check.instrNameError, (hrefs' l hl).1]
    | word n e =>
      obtain ⟨-, l, a, hsh, hk, hr⟩ := hok
      simp only [hsh, hknown l hk, hres l hr, htls l, List.flatMap_cons, List.flatMap_nil, List.filterMap_cons,
        List.filterMap_nil, ite_true, ite_false, Bool.false_eq_true, List.append_nil]
    | _ => rfl
  | _ => rfl

/-! ## The specification -/

/-- **`CheckSpec`, proved against the checker's code**: on emission's
fragment (`CheckOk`), `Program.check` reports no error. -/
theorem checkSpec : CheckSpec := fun _ h => check_nil_of h (symbolErrors_nil h) (referenceErrors_nil h)

end VerifiedCC.Proof.Emit
