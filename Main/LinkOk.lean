/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.Correctness
import VerifiedCC.Proof.Emit.DataLink
import VerifiedCC.Target.LinkWithOut

/-!
# The link succeeds (`link_ok`)

The model's linker (`Link.linkWith`, with the common bases `commons`)
succeeds on our components `ours` followed by foreign components fit for
the units (`ForeignFor`), placed apart with the common storage at its
bases (`PlacedW`, `Placed`'s layout half), when our components satisfy `OursOk`:
what the compiled objects of linked C units satisfy (`Main/Links.lean`
proves it of `compileObj`'s objects). This file is the combinatorics of
`Link.linkWith`'s checks, one by one; it knows nothing of the compiler.
-/

set_option linter.unusedVariables false

namespace VerifiedCC.Main.LinkOk

variable {prof : VerifiedCC.Target.Link.Profile}

open VerifiedCC.Target VerifiedCC.Compile VerifiedCC.Proof.Emit

/-! ## The source's names -/

section names
variable {units : List (Opts × LeanCFrontend.Ast.Program)}

theorem mem_definedNames {n : Label} :
    n ∈ definedNames units ↔ ∃ s ∈ (srcOf LeanCFrontend.Target.x86_64_linux units).syms, s.unit = none ∧ s.name = n ∧
      ((srcOf LeanCFrontend.Target.x86_64_linux units).objDefs s ≠ [] ∨ (srcOf LeanCFrontend.Target.x86_64_linux units).funDefs s ≠ []) := by
  unfold definedNames
  rw [List.mem_map]
  constructor
  · rintro ⟨s, hs, rfl⟩
    obtain ⟨hs, hp⟩ := List.mem_filter.mp hs
    simp only [Bool.and_eq_true, Option.isNone_iff_eq_none, Bool.or_eq_true, Bool.not_eq_true',
      List.isEmpty_eq_false_iff] at hp
    exact ⟨s, hs, hp.1, rfl, hp.2⟩
  · rintro ⟨s, hs, hu, rfl, hd⟩
    refine ⟨s, List.mem_filter.mpr ⟨hs, ?_⟩, rfl⟩
    simp only [Bool.and_eq_true, Option.isNone_iff_eq_none, Bool.or_eq_true, Bool.not_eq_true',
      List.isEmpty_eq_false_iff]
    exact ⟨hu, hd⟩

theorem mem_foreignSyms {n : Label} :
    n ∈ foreignSyms units ↔ ∃ s ∈ (srcOf LeanCFrontend.Target.x86_64_linux units).syms, s.unit = none ∧ s.name = n ∧
      (srcOf LeanCFrontend.Target.x86_64_linux units).objDefs s = [] ∧ (srcOf LeanCFrontend.Target.x86_64_linux units).funDefs s = [] := by
  unfold foreignSyms
  rw [List.mem_map]
  constructor
  · rintro ⟨s, hs, rfl⟩
    obtain ⟨hs, hp⟩ := List.mem_filter.mp hs
    simp only [Bool.and_eq_true, Option.isNone_iff_eq_none, List.isEmpty_iff] at hp
    exact ⟨s, hs, hp.1.1, rfl, hp.1.2, hp.2⟩
  · rintro ⟨s, hs, hu, rfl, ho, hf⟩
    refine ⟨s, List.mem_filter.mpr ⟨hs, ?_⟩, rfl⟩
    simp only [Bool.and_eq_true, Option.isNone_iff_eq_none, List.isEmpty_iff]
    exact ⟨⟨hu, ho⟩, hf⟩

theorem sym_eq {s s' : C.Sym} (hu : s.unit = none) (hu' : s'.unit = none) (hn : s.name = s'.name) : s = s' := by
  cases s; cases s'; simp_all

theorem not_defined_of_foreign {n : Label} (h : n ∈ foreignSyms units) : n ∉ definedNames units := by
  intro hd
  obtain ⟨s, -, hu, hn, ho, hf⟩ := mem_foreignSyms.mp h
  obtain ⟨s', -, hu', hn', hd'⟩ := mem_definedNames.mp hd
  have := sym_eq hu hu' (hn.trans hn'.symm)
  subst this
  rcases hd' with h | h
  · exact h ho
  · exact h hf

theorem foreign_of_writable {n : Label} (h : n ∈ writableNames units) : n ∈ foreignSyms units := by
  unfold writableNames at h
  unfold foreignSyms
  rw [List.mem_map] at h ⊢
  obtain ⟨s, hs, rfl⟩ := h
  obtain ⟨hs, hp⟩ := List.mem_filter.mp hs
  simp only [Bool.and_eq_true] at hp
  exact ⟨s, List.mem_filter.mpr ⟨hs, by simp only [Bool.and_eq_true]; exact hp.1⟩, rfl⟩

end names

/-! ## Symbol resolution -/

theorem mem_defsOf {cs : List Link.Component} {l : Label} {i : Nat} {d : Link.SymDef} :
    (i, d) ∈ Link.defsOf cs l ↔ ∃ c, cs[i]? = some c ∧ d ∈ c.defs ∧ d.name = l := by
  unfold Link.defsOf
  simp only [List.mem_flatMap, List.mem_map, List.mem_filter, beq_iff_eq, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨c, j⟩, hc, d', ⟨hd, hn⟩, rfl, rfl⟩
    exact ⟨c, by rw [List.mem_zipIdx_iff_getElem?] at hc; simpa using hc, hd, hn⟩
  · rintro ⟨c, hc, hd, hn⟩
    exact ⟨(c, i), by rw [List.mem_zipIdx_iff_getElem?]; simpa using hc, d, ⟨hd, hn⟩, rfl, rfl⟩

theorem flatMap_fst {α β : Type} (g : α → List β) :
    ∀ l : List (α × Nat), l.flatMap (fun x => g x.1) = (l.map Prod.fst).flatMap g
  | [] => rfl
  | x :: xs => by simp [flatMap_fst g xs]

theorem defsOf_snd (cs : List Link.Component) (l : Label) :
    (Link.defsOf cs l).map (·.2) = (cs.flatMap (·.defs)).filter (·.name == l) := by
  unfold Link.defsOf
  rw [List.map_flatMap]
  have : ∀ x : Link.Component × Nat, ((x.1.defs.filter (·.name == l)).map (x.2, ·)).map (·.2) =
      x.1.defs.filter (·.name == l) := by
    intro x; rw [List.map_map]; exact List.map_id' _
  simp only [this]
  rw [flatMap_fst (fun c : Link.Component => c.defs.filter (·.name == l)), List.zipIdx_map_fst, List.filter_flatMap]

/-- The strong definitions of `l`, as `Link.link`'s check counts them. -/
theorem strong_length (cs : List Link.Component) (l : Label) :
    ((Link.defsOf cs l).filter (!·.2.weak)).length =
      ((cs.flatMap (·.defs)).filter fun d => d.name == l && !d.weak).length := by
  have h1 : ((Link.defsOf cs l).filter (!·.2.weak)).length =
      (((Link.defsOf cs l).filter (!·.2.weak)).map (·.2)).length := (List.length_map _).symm
  have h2 : ((Link.defsOf cs l).filter (!·.2.weak)).map (·.2) = ((Link.defsOf cs l).map (·.2)).filter (!·.weak) := by
    rw [List.filter_map]; rfl
  rw [h1, h2, defsOf_snd, List.filter_filter]
  congr 2; funext d; exact Bool.and_comm _ _

theorem winner_mem {cs : List Link.Component} {l : Label} {i : Nat} {d : Link.SymDef}
    (h : Link.winner cs l = some (i, d)) : (i, d) ∈ Link.defsOf cs l := by
  simp only [Link.winner] at h
  split at h
  · rename_i x hx; cases h; exact List.mem_of_find?_eq_some hx
  · exact List.mem_of_mem_head? h

theorem winner_isSome {cs : List Link.Component} {l : Label} {x : Nat × Link.SymDef}
    (h : x ∈ Link.defsOf cs l) : (Link.winner cs l).isSome := by
  simp only [Link.winner]
  split
  · rfl
  · cases hd : Link.defsOf cs l with
    | nil => rw [hd] at h; cases h
    | cons y ys => rfl

/-- The one strong definition of `l` is the winner. -/
theorem winner_strong {cs : List Link.Component} {l : Label} {x : Nat × Link.SymDef}
    (hx : x ∈ Link.defsOf cs l) (hw : x.2.weak = false)
    (h1 : ((Link.defsOf cs l).filter (!·.2.weak)).length ≤ 1) : Link.winner cs l = some x := by
  simp only [Link.winner]
  have hxf : x ∈ (Link.defsOf cs l).filter (!·.2.weak) := List.mem_filter.mpr ⟨hx, by simp [hw]⟩
  cases hf : (Link.defsOf cs l).find? (fun d => !d.2.weak) with
  | none =>
    have := List.find?_eq_none.mp hf x hx
    simp [hw] at this
  | some y =>
    have hy : y ∈ (Link.defsOf cs l).filter (!·.2.weak) :=
      List.mem_filter.mpr ⟨List.mem_of_find?_eq_some hf, by have := List.find?_some hf; simpa using this⟩
    have : y = x := by
      generalize (Link.defsOf cs l).filter (!·.2.weak) = F at h1 hxf hy
      match F, h1, hxf, hy with
      | [a], _, hx', hy' => simp at hx' hy'; rw [hx', hy']
      | a :: b :: _, h, _, _ => simp at h
    simp [this]

/-! ## Erasure -/

theorem erase_base (cs : List Link.Component) (i : Nat) (p : Link.Piece) (c : Link.Component) :
    (Link.erase cs i p c).base = p.base := rfl

theorem erase_kind (cs : List Link.Component) (i : Nat) (p : Link.Piece) (c : Link.Component) :
    (Link.erase cs i p c).kind = p.kind := rfl

theorem erase_foreign (cs : List Link.Component) (i : Nat) (p : Link.Piece) (c : Link.Component) :
    (Link.erase cs i p c).foreign = c.foreign := rfl

theorem erase_size (cs : List Link.Component) (i : Nat) (p : Link.Piece) (c : Link.Component) :
    (Link.erase cs i p c).size = p.size := by
  unfold Link.erase Link.Piece.size
  simp only [List.map_map]
  congr 1
  apply List.map_congr_left
  intro d _
  simp only [Function.comp_apply]
  split
  · split <;> rfl
  · rfl

theorem erase_hi (cs : List Link.Component) (i : Nat) (p : Link.Piece) (c : Link.Component) :
    (Link.erase cs i p c).hi = p.hi := by
  unfold Link.Piece.hi; rw [erase_size]; rfl

/-- A label is erased when its component defines it and loses resolution. -/
def Erased (cs : List Link.Component) (i : Nat) (c : Link.Component) (l : Label) : Bool :=
  c.defs.any (·.name == l) && Link.preempted cs i l

theorem erase_labels (cs : List Link.Component) (i : Nat) (p : Link.Piece) (c : Link.Component) :
    (Link.erase cs i p c).labels = p.labels.filter (fun l => !Erased cs i c l) := by
  unfold Link.erase Link.Piece.labels
  simp only [List.filterMap_map]
  rw [List.filter_filterMap]
  congr 1
  funext d
  simp only [Function.comp_apply]
  cases hd : d.directive with
  | label l =>
    unfold Erased
    cases hb : (c.defs.any (·.name == l) && Link.preempted cs i l) <;> simp [hd, hb, Option.filter]
  | _ => simp [hd]

/-- Erasure changes only labels, into opaque bytes of the same size. -/
theorem mem_erase_dirs {cs : List Link.Component} {i : Nat} {p : Link.Piece} {c : Link.Component}
    {d : Link.SDir} (h : d ∈ (Link.erase cs i p c).dirs) :
    d ∈ p.dirs ∨ (d.directive = .byteArray ByteArray.empty ∧ ∃ l d', d' ∈ p.dirs ∧ d'.directive = .label l) := by
  unfold Link.erase at h
  simp only [List.mem_map] at h
  obtain ⟨d', hd', rfl⟩ := h
  split
  · rename_i l hl
    split
    · exact .inr ⟨rfl, l, d', hd', hl⟩
    · exact .inl hd'
  · exact .inl hd'

/-! ## Sorting -/

theorem insertBy_sorted {α : Type} (key : α → Nat) (x : α) :
    ∀ l : List α, l.Pairwise (fun a b => key a ≤ key b) → (Link.insertBy key x l).Pairwise (fun a b => key a ≤ key b)
  | [], _ => List.pairwise_singleton _ _
  | y :: ys, h => by
    unfold Link.insertBy
    split
    · rename_i hxy
      refine List.Pairwise.cons ?_ h
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact hxy
      · exact Nat.le_trans hxy (List.rel_of_pairwise_cons h hz)
    · rename_i hxy
      refine List.Pairwise.cons ?_ (insertBy_sorted key x ys (List.Pairwise.of_cons h))
      intro z hz
      rcases (mem_insertBy key x z ys).mp hz with rfl | hz'
      · omega
      · exact List.rel_of_pairwise_cons h hz'

theorem sortBy_sorted {α : Type} (key : α → Nat) :
    ∀ l : List α, (Link.sortBy key l).Pairwise (fun a b => key a ≤ key b)
  | [] => List.Pairwise.nil
  | x :: xs => by
    simp only [Link.sortBy, List.foldr_cons]
    exact insertBy_sorted key x _ (sortBy_sorted key xs)

/-! ## Our components -/

/-- The `content` check of `Link.Linked.wfErrors` on one piece. -/
def contentOk (p : Link.Piece) : Bool :=
  p.dirs.all fun d => match p.kind, d.directive with
    | .text, _ => true
    | .bss, .label _ => true
    | .bss, .byteArray arr => arr.size == 0
    | .bss, _ => false
    | _, .instr _ => false
    | _, _ => true

/-- The units' contributions with their input definitions: the first
part of `inputContributions`. -/
def srcContribs (units : List (Opts × LeanCFrontend.Ast.Program)) : List (Link.InputDefId × Link.Contribution) :=
  (List.range units.length).flatMap fun i => withInputIds i (sourceContributions units i)

/-- A regular definition of ours has the name `n`. -/
def OursReg (ours : List Link.Component) (n : Label) : Prop :=
  ∃ c ∈ ours, ∃ d ∈ c.defs, d.name = n ∧ d.form = .regular

/-- **What the link asks of our components**: what the compiled objects
of linked C units satisfy (`Main/Links.lean`). -/
structure OursOk (units : List (Opts × LeanCFrontend.Ast.Program)) (ours : List Link.Component) : Prop where
  notForeign : ∀ c ∈ ours, c.foreign = false
  strong : ∀ c ∈ ours, ∀ d ∈ c.defs, d.weak = false
  /-- A regular definition names a label of its component. -/
  defLabel : ∀ c ∈ ours, ∀ d ∈ c.defs, d.form = .regular → d.name ∈ c.labels
  /-- A common request (a common global's, `X64.isComm`) is valid
  (`Link.SymDef.commonValid`: an object, strong, of positive size and a
  positive power-of-two alignment, naming no label of its component). -/
  commonOk : ∀ c ∈ ours, ∀ d ∈ c.defs, ∀ a, d.form = .common a → d.commonValid c = true
  /-- The source needs storage of a common request's name, of no more
  bytes than the request (the complete declarations agree on size under
  `WF.sameSize`). -/
  commonNeed : ∀ c ∈ ours, ∀ d ∈ c.defs, ∀ a, d.form = .common a →
    ∃ sz al w, need units d.name = some (.storage sz al w) ∧ sz ≤ d.size
  defDefined : ∀ c ∈ ours, ∀ d ∈ c.defs, d.name ∈ definedNames units
  definedHas : ∀ n ∈ definedNames units, ∃ c ∈ ours, ∃ d ∈ c.defs, d.name = n
  labelsNodup : (ours.flatMap Link.Component.labels).Nodup
  /-- A label is in the compiler's namespace or names a regular
  definition of its component. -/
  labelsIn : ∀ c ∈ ours, ∀ l ∈ c.labels, Reserved units l ∨ ∃ d ∈ c.defs, d.name = l ∧ d.form = .regular
  /-- No definition is of a name in the compiler's namespace. -/
  defsApart : ∀ c ∈ ours, ∀ d ∈ c.defs, ¬ Reserved units d.name
  mentions : ∀ c ∈ ours, ∀ l ∈ c.mentions, l ∈ c.labels ∨ l ∈ definedNames units ∨ l ∈ foreignSyms units
  content : ∀ c ∈ ours, ∀ p ∈ c.pieces, contentOk p = true
  noMods : ∀ c ∈ ours, ∀ p ∈ c.pieces, ∀ d ∈ p.dirs, Directive.symMods d.directive = []
  labelSize : ∀ c ∈ ours, ∀ p ∈ c.pieces, ∀ d ∈ p.dirs, ∀ l, d.directive = .label l → d.size = 0
  /-- A modifiable object is labelled in a modifiable piece of ours, or
  is a name the units declare modifiable and do not define, or is one
  ours requests only as a common, which the source needs as modifiable
  storage. -/
  writable : ∀ c ∈ ours, ∀ x ∈ c.writable,
    (∃ c' ∈ ours, ∃ p ∈ c'.pieces, (p.kind = .data ∨ p.kind = .bss) ∧ x.1 ∈ p.labels) ∨ x.1 ∈ writableNames units ∨
      ((∃ c' ∈ ours, ∃ d ∈ c'.defs, ∃ a, d.name = x.1 ∧ d.form = .common a) ∧ ¬ OursReg ours x.1 ∧
        ∃ sz al, need units x.1 = some (.storage sz al true))
  funcs : ∀ n, (∃ c ∈ ours, ∃ d ∈ c.defs, d.func = true ∧ d.name = n) ↔ n ∈ definedFuns units
  /-- One component per unit. -/
  len : ours.length = units.length
  /-- Name by name, each component contributes what its unit does
  (`sourceContributions`). -/
  unitContribs : ∀ i c, ours[i]? = some c → ∀ n,
    (c.defs.map Link.SymDef.contribution).filter (·.name == n) = (sourceContributions units i).filter (·.name == n)

/-! ## Contributions with their input definitions -/

/-- `withInputIds` after the contributions `pre`. -/
def withIdsAfter (i : Nat) (pre cs : List Link.Contribution) : List (Link.InputDefId × Link.Contribution) :=
  cs.zipIdx.map fun (c, k) => (⟨i, c.name, ((pre ++ cs.take k).filter (·.name == c.name)).length⟩, c)

theorem withIdsAfter_cons (i : Nat) (pre : List Link.Contribution) (c : Link.Contribution) (cs : List Link.Contribution) :
    withIdsAfter i pre (c :: cs) =
      (⟨i, c.name, (pre.filter (·.name == c.name)).length⟩, c) :: withIdsAfter i (pre ++ [c]) cs := by
  unfold withIdsAfter
  rw [List.zipIdx_cons, List.zipIdx_eq_map_add (i := 1) (l := cs), List.map_cons, List.map_map]
  congr 1
  · simp
  · apply List.map_congr_left
    rintro ⟨d, k⟩ -
    simp [Nat.add_comm, List.take_succ_cons, List.append_assoc]

theorem withInputIds_eq (i : Nat) (cs : List Link.Contribution) : withInputIds i cs = withIdsAfter i [] cs := by
  simp [withInputIds, withIdsAfter]

theorem withIdsAfter_filter (i : Nat) (n : Label) :
    ∀ (cs pre : List Link.Contribution), (withIdsAfter i pre cs).filter (·.2.name == n) =
      withIdsAfter i (pre.filter (·.name == n)) (cs.filter (·.name == n))
  | [], _ => by simp [withIdsAfter]
  | c :: cs, pre => by
    rw [withIdsAfter_cons, List.filter_cons]
    by_cases h : c.name = n
    · subst h
      rw [List.filter_cons_of_pos (by simp), withIdsAfter_cons, if_pos (by simp), withIdsAfter_filter i _ cs,
        List.filter_append, List.filter_filter]
      simp
    · rw [if_neg (by simpa using h), List.filter_cons_of_neg (by simpa using h), withIdsAfter_filter i _ cs,
        List.filter_append]
      simp [h]

theorem inputDefsFrom_contribs (i : Nat) :
    ∀ (ds : List Link.SymDef) (seen : List Label) (pre : List Link.Contribution),
      (∀ x, seen.count x = (pre.filter (·.name == x)).length) →
      (Link.inputDefsFrom i seen ds).map (fun (x, d) => (x, d.contribution)) =
        withIdsAfter i pre (ds.map Link.SymDef.contribution)
  | [], _, _, _ => by simp [Link.inputDefsFrom, withIdsAfter]
  | d :: ds, seen, pre, h => by
    rw [Link.inputDefsFrom, List.map_cons, List.map_cons, withIdsAfter_cons,
      inputDefsFrom_contribs i ds (d.name :: seen) (pre ++ [d.contribution]) fun x => ?_]
    · simp only [Link.SymDef.contribution, h]
    · rw [List.count_cons, h, List.filter_append]
      by_cases hx : d.name = x <;> simp [Link.SymDef.contribution, hx]

theorem zipIdx_flatMap_range' {α β : Type} (f : α × Nat → List β) (g : Nat → List β) :
    ∀ (l : List α) (s : Nat), (∀ i a, l[i]? = some a → f (a, s + i) = g (s + i)) →
      (l.zipIdx s).flatMap f = (List.range' s l.length).flatMap g
  | [], _, _ => rfl
  | a :: l, s, h => by
    rw [List.zipIdx_cons, List.length_cons, List.range'_succ, List.flatMap_cons, List.flatMap_cons,
      show f (a, s) = g s from by simpa using h 0 a rfl,
      zipIdx_flatMap_range' f g l (s + 1) fun i b hb => by
        have := h (i + 1) b (by simpa using hb); simpa [Nat.add_assoc, Nat.add_comm 1 i] using this]

/-- **Name by name, the components contribute what the units do**, with
the same input definitions. -/
theorem OursOk.contribs {units : List (Opts × LeanCFrontend.Ast.Program)} {ours : List Link.Component}
    (hO : OursOk units ours) (n : Label) :
    (Link.linkContributions ours).filter (·.2.name == n) = (srcContribs units).filter (·.2.name == n) := by
  rw [Link.linkContributions, Link.linkInputs, List.map_flatMap, List.filter_flatMap, srcContribs,
    List.filter_flatMap, List.range_eq_range', ← hO.len]
  refine zipIdx_flatMap_range' _ _ ours 0 fun i c hc => ?_
  simp only [Nat.zero_add, Link.Component.inputDefs]
  rw [inputDefsFrom_contribs i c.defs [] [] (by simp), withInputIds_eq, withIdsAfter_filter, withIdsAfter_filter,
    hO.unitContribs i c hc n]

/-! ## List facts -/

theorem perm_insertBy' {α : Type} (key : α → Nat) (x : α) : ∀ l : List α, (Link.insertBy key x l).Perm (x :: l)
  | [] => .refl _
  | y :: ys => by
    unfold Link.insertBy
    split
    · exact .refl _
    · exact ((perm_insertBy' key x ys).cons y).trans (.swap x y ys)

theorem perm_sortBy' {α : Type} (key : α → Nat) : ∀ l : List α, (Link.sortBy key l).Perm l
  | [] => .refl _
  | x :: xs => by
    show (Link.insertBy key x (Link.sortBy key xs)).Perm (x :: xs)
    exact (perm_insertBy' key x _).trans ((perm_sortBy' key xs).cons x)

theorem rel_of_zip_tail {α : Type} {R : α → α → Prop} : ∀ {l : List α}, l.Pairwise R →
    ∀ {x y : α}, (x, y) ∈ l.zip l.tail → R x y
  | [], _, _, _, h => by cases h
  | [_], _, _, _, h => by simp at h
  | a :: b :: rest, hp, x, y, h => by
    simp only [List.tail_cons, List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩ | h
    · exact List.rel_of_pairwise_cons hp (List.mem_cons_self)
    · exact rel_of_zip_tail (List.Pairwise.of_cons hp) h

/-- Two elements of a list whose images have distinct elements, sharing an
element of their images, are at one index. -/
theorem idx_eq_of_nodup {α β : Type} {f : α → List β} {L : List α} (h : (L.flatMap f).Nodup)
    {i j : Nat} {a b : α} (ha : L[i]? = some a) (hb : L[j]? = some b) {x : β} (hxa : x ∈ f a) (hxb : x ∈ f b) :
    i = j := by
  have hp := (List.pairwise_flatMap.mp h).2
  rw [List.pairwise_iff_getElem] at hp
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp ha
  obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.mp hb
  rcases Nat.lt_trichotomy i j with hlt | heq | hlt
  · exact absurd rfl (hp i j hi hj hlt x hxa x hxb)
  · exact heq
  · exact absurd rfl (hp j i hj hi hlt x hxb x hxa)

theorem nodup_of_mem_flatMap {α β : Type} {f : α → List β} {L : List α} (h : (L.flatMap f).Nodup) {a : α}
    (ha : a ∈ L) : (f a).Nodup :=
  (List.pairwise_flatMap.mp h).1 a ha

theorem mem_append_idx {α : Type} {xs ys : List α} {i : Nat} {c : α} (h : (xs ++ ys)[i]? = some c) :
    (i < xs.length ∧ xs[i]? = some c) ∨ (xs.length ≤ i ∧ ys[i - xs.length]? = some c) := by
  by_cases hi : i < xs.length
  · rw [List.getElem?_append_left hi] at h; exact .inl ⟨hi, h⟩
  · rw [List.getElem?_append_right (by omega)] at h; exact .inr ⟨by omega, h⟩

/-! ## The link with commons -/

section link
variable {units : List (Opts × LeanCFrontend.Ast.Program)} {ours foreign : List Link.Component}
  {commons : List (Label × Nat)} {envRet : Label}

/-- A component of the link that is not foreign is one of ours. -/
theorem idx_cases (hF : ForeignFor units foreign commons envRet prof) {i : Nat} {c : Link.Component}
    (h : (ours ++ foreign)[i]? = some c) :
    (i < ours.length ∧ ours[i]? = some c) ∨ (ours.length ≤ i ∧ foreign[i - ours.length]? = some c ∧ c.foreign = true) := by
  rcases mem_append_idx h with h | ⟨hl, h⟩
  · exact .inl h
  · exact .inr ⟨hl, h, hF.isForeign c (List.mem_of_getElem? h)⟩

theorem ours_idx {i : Nat} {c : Link.Component} (hc : ours[i]? = some c) : (ours ++ foreign)[i]? = some c := by
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hc).1]; exact hc

theorem foreign_idx {j : Nat} {c : Link.Component} (hc : foreign[j]? = some c) :
    (ours ++ foreign)[ours.length + j]? = some c := by
  rw [List.getElem?_append_right (by omega)]; simpa using hc

/-! ### Resolution: the link's is the statement's -/

theorem linkInputs_append (a b : List Link.Component) :
    Link.linkInputs (a ++ b) = Link.linkInputs a ++ b.zipIdx.flatMap fun (c, j) => c.inputDefs (a.length + j) := by
  unfold Link.linkInputs
  rw [List.zipIdx_append, List.flatMap_append, Nat.zero_add]
  congr 1
  rw [List.zipIdx_eq_map_add, List.flatMap_map]

theorem contribs_append (hO : OursOk units ours) :
    Link.linkContributions (ours ++ foreign) =
      Link.linkContributions ours ++ (foreignInputs units foreign).map fun (x, d) => (x, d.contribution) := by
  unfold Link.linkContributions foreignInputs
  rw [linkInputs_append, List.map_append, hO.len]

theorem res_filter (hO : OursOk units ours) (n : Label) :
    (Link.linkContributions (ours ++ foreign)).filter (·.2.name == n) =
      (inputContributions units foreign).filter (·.2.name == n) := by
  rw [contribs_append hO, List.filter_append, hO.contribs n, inputContributions, List.filter_append]; rfl

theorem expRes_congr {a b : List (Link.InputDefId × Link.Contribution)} {n : Label}
    (h : a.filter (·.2.name == n) = b.filter (·.2.name == n)) :
    Link.expectedResolution a n = Link.expectedResolution b n := by
  unfold Link.expectedResolution; dsimp only; rw [h]

/-- **The link resolves each name as the statement does.** -/
theorem res_eq (hO : OursOk units ours) (n : Label) :
    Link.expectedResolution (Link.linkContributions (ours ++ foreign)) n =
      Link.expectedResolution (inputContributions units foreign) n :=
  expRes_congr (res_filter hO n)

theorem strong_le (hO : OursOk units ours) (hF : ForeignFor units foreign commons envRet prof) (n : Label) :
    (((Link.linkContributions (ours ++ foreign)).filter (·.2.name == n)).filter (·.2.form == .strong)).length ≤ 1 := by
  rw [res_filter hO, List.filter_filter]
  have := hF.oneStrong n
  have he : (inputContributions units foreign).filter (fun a => a.2.form == .strong && a.2.name == n) =
      (inputContributions units foreign).filter (fun x => x.2.name == n && x.2.form == .strong) :=
    List.filter_congr fun x _ => Bool.and_comm _ _
  rw [he]; exact this

theorem defsOf_strong_len (cs : List Link.Component) (l : Label) :
    ((Link.defsOf cs l).filter fun d => d.2.form == .regular && !d.2.weak).length =
      (((Link.linkContributions cs).filter (·.2.name == l)).filter (·.2.form == .strong)).length := by
  rw [← LinkWithFacts.linkInputs_filter, LinkWithFacts.contribs_filter, List.filter_map, List.filter_map,
    List.length_map, List.length_map]
  congr 1
  apply List.filter_congr
  intro y _
  simp only [Function.comp_apply]
  exact (LinkWithOut.contribution_strong y.2).symm

theorem eq_single {α : Type} {l : List α} {a : α} (ha : a ∈ l) (h : l.length ≤ 1) : l = [a] := by
  match l, ha, h with
  | [b], hb, _ => simp only [List.mem_singleton] at hb; rw [hb]
  | [], hb, _ => simp at hb
  | _ :: _ :: _, _, h => simp at h

/-- A definition of a component is an input definition of the link. -/
theorem input_of_def {cs : List Link.Component} {i : Nat} {c : Link.Component} (hc : cs[i]? = some c)
    {d : Link.SymDef} (hd : d ∈ c.defs) : ∃ x, x.comp = i ∧ x.name = d.name ∧ (x, d) ∈ Link.linkInputs cs := by
  have hm : (i, d) ∈ Link.defsOf cs d.name := mem_defsOf.mpr ⟨c, hc, hd, rfl⟩
  rw [← LinkWithFacts.linkInputs_filter] at hm
  obtain ⟨y, hy, he⟩ := List.mem_map.mp hm
  simp only [Prod.mk.injEq] at he
  obtain ⟨hy1, hy2⟩ := List.mem_filter.mp hy
  refine ⟨y.1, he.1, ?_, ?_⟩
  · obtain ⟨-, -, -, hn⟩ := LinkWithFacts.linkInputs_mem hy1
    rw [hn, he.2]
  · have : y = (y.1, d) := by rw [← he.2]
    rw [← this]; exact hy1

/-- **A strong regular definition wins**: the one strong definition of
its name resolves it, and is its winning row. -/
theorem strong_res (hO : OursOk units ours) (hF : ForeignFor units foreign commons envRet prof) {i : Nat}
    {c : Link.Component} (hc : (ours ++ foreign)[i]? = some c) {d : Link.SymDef} (hd : d ∈ c.defs)
    (hw : d.weak = false) (hr : d.form = .regular) :
    ∃ x, x.comp = i ∧ (x, d) ∈ Link.linkInputs (ours ++ foreign) ∧
      Link.expectedResolution (Link.linkContributions (ours ++ foreign)) d.name = some (.regular x) ∧
      Link.winningDef (ours ++ foreign) d.name = some (x, d) := by
  obtain ⟨x, hx, hxn, hm⟩ := input_of_def hc hd
  have hmem : (x, d.contribution) ∈
      ((Link.linkContributions (ours ++ foreign)).filter (·.2.name == d.name)).filter (·.2.form == .strong) := by
    simp only [List.mem_filter, Link.linkContributions, List.mem_map]
    refine ⟨⟨⟨(x, d), hm, rfl⟩, by simp [Link.SymDef.contribution]⟩, ?_⟩
    simp [Link.SymDef.contribution, hr, hw]
  have hS := eq_single hmem (strong_le hO hF d.name)
  have hres := LinkWithOut.expectedResolution_of_strong hS
  exact ⟨x, hx, hm, hres, LinkWithFacts.winningDef_of (y := (x, d)) hres hm⟩

/-- **A regular definition of ours wins** its name. -/
theorem ours_res (hO : OursOk units ours) (hF : ForeignFor units foreign commons envRet prof) {i : Nat}
    {c : Link.Component} (hc : ours[i]? = some c) {d : Link.SymDef} (hd : d ∈ c.defs) (hr : d.form = .regular) :
    ∃ x, x.comp = i ∧ (x, d) ∈ Link.linkInputs (ours ++ foreign) ∧
      Link.expectedResolution (Link.linkContributions (ours ++ foreign)) d.name = some (.regular x) ∧
      Link.winningDef (ours ++ foreign) d.name = some (x, d) :=
  strong_res hO hF (ours_idx hc) hd (hO.strong c (List.mem_of_getElem? hc) d hd) hr

/-- A name with a definition has a resolution. -/
theorem res_isSome (hO : OursOk units ours) (hF : ForeignFor units foreign commons envRet prof) {i : Nat}
    {c : Link.Component} (hc : (ours ++ foreign)[i]? = some c) {d : Link.SymDef} (hd : d ∈ c.defs) :
    ∃ r, Link.expectedResolution (Link.linkContributions (ours ++ foreign)) d.name = some r := by
  obtain ⟨x, -, -, hm⟩ := input_of_def hc hd
  have hmem : (x, d.contribution) ∈ (Link.linkContributions (ours ++ foreign)).filter (·.2.name == d.name) := by
    simp only [List.mem_filter, Link.linkContributions, List.mem_map]
    exact ⟨⟨(x, d), hm, rfl⟩, by simp [Link.SymDef.contribution]⟩
  have hle := strong_le hO hF d.name
  unfold Link.expectedResolution
  dsimp only
  generalize hds : (Link.linkContributions (ours ++ foreign)).filter (·.2.name == d.name) = ds at hmem hle
  split
  · exact ⟨_, rfl⟩
  · rename_i h; rw [h] at hle; simp at hle
  · split
    · cases ds with
      | nil => cases hmem
      | cons y ys => exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩

theorem expRes_mem {cs : List (Link.InputDefId × Link.Contribution)} {n : Label} {x : Link.InputDefId}
    (h : Link.expectedResolution cs n = some (.regular x)) : ∃ c, (x, c) ∈ cs.filter (·.2.name == n) := by
  unfold Link.expectedResolution at h
  dsimp only at h
  split at h
  · rename_i d c' hd
    have hx : d = x := by injection h with h; injection h
    subst hx
    have : (d, c') ∈ (cs.filter (·.2.name == n)).filter (·.2.form == .strong) := by rw [hd]; simp
    exact ⟨c', (List.mem_filter.mp this).1⟩
  · cases h
  · split at h
    · obtain ⟨y, hy, he⟩ := Option.map_eq_some_iff.mp h
      have hx : y.1 = x := by injection he
      exact ⟨y.2, by rw [← hx]; exact List.mem_of_mem_head? hy⟩
    · cases h

theorem expRes_mem' {cs : List (Link.InputDefId × Link.Contribution)} {n : Label} {x : Link.InputDefId}
    (h : Link.expectedResolution cs n = some (.regular x)) :
    ∃ c, (x, c) ∈ cs.filter (·.2.name == n) ∧ ∀ s a, c.form ≠ .common s a := by
  unfold Link.expectedResolution at h
  dsimp only at h
  split at h
  · rename_i d c' hd
    have hx : d = x := by injection h with h; injection h
    subst hx
    have : (d, c') ∈ (cs.filter (·.2.name == n)).filter (·.2.form == .strong) := by rw [hd]; simp
    obtain ⟨h1, h2⟩ := List.mem_filter.mp this
    refine ⟨c', h1, fun s a he => ?_⟩
    rw [he] at h2; cases h2
  · cases h
  · rename_i hS
    split at h
    · rename_i hc
      obtain ⟨y, hy, he⟩ := Option.map_eq_some_iff.mp h
      have hx : y.1 = x := by injection he
      refine ⟨y.2, by rw [← hx]; exact List.mem_of_mem_head? hy, fun s a hf => ?_⟩
      have : (s, a) ∈ Link.commonRequests (cs.filter (·.2.name == n)) := by
        unfold Link.commonRequests
        exact List.mem_filterMap.mpr ⟨y, List.mem_of_mem_head? hy, by simp [hf]⟩
      rw [hc] at this; cases this
    · cases h

theorem foreignInputs_mem {y : Link.InputDefId × Link.SymDef} (h : y ∈ foreignInputs units foreign) :
    ∃ j c, foreign[j]? = some c ∧ y.1.comp = units.length + j ∧ y.2 ∈ c.defs ∧ y.1.name = y.2.name := by
  unfold foreignInputs at h
  obtain ⟨j, c, hc, hy⟩ := LinkWithFacts.zipIdx_flatMap_mem foreign 0 y h
  obtain ⟨h1, h2, h3, -⟩ := LinkWithFacts.inputDefsFrom_mem _ _ _ y hy
  exact ⟨j, c, hc, by rw [h1]; omega, h3, h2⟩

theorem notOursReg_of (hO : OursOk units ours) {n : Label} (hn : n ∉ definedNames units) : ¬ OursReg ours n := by
  rintro ⟨c, hc, d, hd, rfl, -⟩
  exact hn (hO.defDefined c hc d hd)

/-- A row of a name no regular definition of ours has, other than a
common request, is in the foreign half of the contributions. -/
theorem foreign_row (hO : OursOk units ours) {n : Label} (hn : ¬ OursReg ours n) {x : Link.InputDefId}
    {c : Link.Contribution} (h : (x, c) ∈ (Link.linkContributions (ours ++ foreign)).filter (·.2.name == n))
    (hnc : ∀ s a, c.form ≠ .common s a) :
    ∃ j fc d, foreign[j]? = some fc ∧ x.comp = ours.length + j ∧ d ∈ fc.defs ∧ x.name = d.name ∧
      c = d.contribution ∧ (x, d) ∈ foreignInputs units foreign := by
  rw [contribs_append hO, List.filter_append] at h
  rcases List.mem_append.mp h with h | h
  · exfalso
    obtain ⟨h1, h2⟩ := List.mem_filter.mp h
    obtain ⟨⟨zx, zd⟩, hz, he⟩ := List.mem_map.mp h1
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    obtain ⟨c', hc', hd, -⟩ := LinkWithFacts.linkInputs_mem hz
    have hzn : zd.name = n := by simpa [Link.SymDef.contribution] using h2
    cases hf : zd.form with
    | regular => exact hn ⟨c', List.mem_of_getElem? hc', zd, hd, hzn, hf⟩
    | common a => exact hnc zd.size a (by simp [Link.SymDef.contribution, hf])
  obtain ⟨h, -⟩ := List.mem_filter.mp h
  obtain ⟨y, hy, he⟩ := List.mem_map.mp h
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  obtain ⟨j, fc, hfc, hx, hd, hxn⟩ := foreignInputs_mem hy
  exact ⟨j, fc, y.2, hfc, by rw [hx, hO.len], hd, hxn, rfl, hy⟩

/-- A resolution's regular provider of a name with no regular definition
of ours (`OursReg`) is foreign. -/
theorem res_foreign (hO : OursOk units ours) {n : Label} (hn : ¬ OursReg ours n) {x : Link.InputDefId}
    (h : Link.expectedResolution (Link.linkContributions (ours ++ foreign)) n = some (.regular x)) :
    ∃ j fc d, foreign[j]? = some fc ∧ x.comp = ours.length + j ∧ d ∈ fc.defs ∧ x.name = d.name ∧
      (x, d) ∈ foreignInputs units foreign := by
  obtain ⟨c, hc, hnc⟩ := expRes_mem' h
  obtain ⟨j, fc, d, h1, h2, h3, h4, -, h6⟩ := foreign_row hO hn hc hnc
  exact ⟨j, fc, d, h1, h2, h3, h4, h6⟩

/-! ### Erasure with the link's resolution -/

/-- `Link.eraseWith`'s condition: the component defines `l` by a regular
row and does not keep its label. -/
def ErasedW (cs : List Link.Component) (i : Nat) (c : Link.Component) (l : Label) : Bool :=
  c.defs.any (fun e => e.name == l && e.form == .regular) && !Link.keepsLabel cs i l

theorem eraseWith_base (cs : List Link.Component) (i : Nat) (p : Link.Piece) (c : Link.Component) :
    (Link.eraseWith cs i p c).base = p.base := rfl

theorem eraseWith_kind (cs : List Link.Component) (i : Nat) (p : Link.Piece) (c : Link.Component) :
    (Link.eraseWith cs i p c).kind = p.kind := rfl

theorem eraseWith_foreign (cs : List Link.Component) (i : Nat) (p : Link.Piece) (c : Link.Component) :
    (Link.eraseWith cs i p c).foreign = c.foreign := rfl

theorem eraseWith_size (cs : List Link.Component) (i : Nat) (p : Link.Piece) (c : Link.Component) :
    (Link.eraseWith cs i p c).size = p.size := by
  unfold Link.eraseWith Link.Piece.size
  simp only [List.map_map]
  congr 1
  apply List.map_congr_left
  intro d _
  simp only [Function.comp_apply]
  split
  · split <;> rfl
  · rfl

theorem eraseWith_hi (cs : List Link.Component) (i : Nat) (p : Link.Piece) (c : Link.Component) :
    (Link.eraseWith cs i p c).hi = p.hi := by
  unfold Link.Piece.hi; rw [eraseWith_size]; rfl

theorem eraseWith_labels (cs : List Link.Component) (i : Nat) (p : Link.Piece) (c : Link.Component) :
    (Link.eraseWith cs i p c).labels = p.labels.filter (fun l => !ErasedW cs i c l) := by
  unfold Link.eraseWith Link.Piece.labels
  simp only [List.filterMap_map]
  rw [List.filter_filterMap]
  congr 1
  funext d
  simp only [Function.comp_apply]
  cases hd : d.directive with
  | label l =>
    unfold ErasedW
    cases hb : (c.defs.any (fun e => e.name == l && e.form == .regular) && !Link.keepsLabel cs i l) <;>
      simp [hd, hb, Option.filter]
  | _ => simp [hd]

theorem mem_eraseWith_dirs {cs : List Link.Component} {i : Nat} {p : Link.Piece} {c : Link.Component}
    {d : Link.SDir} (h : d ∈ (Link.eraseWith cs i p c).dirs) :
    d ∈ p.dirs ∨ (d.directive = .byteArray ByteArray.empty ∧ ∃ l d', d' ∈ p.dirs ∧ d'.directive = .label l) := by
  unfold Link.eraseWith at h
  simp only [List.mem_map] at h
  obtain ⟨d', hd', rfl⟩ := h
  split
  · rename_i l hl
    split
    · exact .inr ⟨rfl, l, d', hd', hl⟩
    · exact .inl hd'
  · exact .inl hd'

theorem mem_eraseWith_labels {cs : List Link.Component} {i : Nat} {p : Link.Piece} {c : Link.Component}
    {l : Label} : l ∈ (Link.eraseWith cs i p c).labels ↔ l ∈ p.labels ∧ ErasedW cs i c l = false := by
  rw [eraseWith_labels, List.mem_filter]; simp

/-- **Our components lose no label.** -/
theorem not_erased_ours (hO : OursOk units ours) (hF : ForeignFor units foreign commons envRet prof) {i : Nat}
    {c : Link.Component} (hc : ours[i]? = some c) (l : Label) : ErasedW (ours ++ foreign) i c l = false := by
  unfold ErasedW
  cases hany : c.defs.any (fun e => e.name == l && e.form == .regular)
  · rfl
  · obtain ⟨e, he, hen⟩ := List.any_eq_true.mp hany
    simp only [Bool.and_eq_true, beq_iff_eq] at hen
    obtain ⟨hn, hr⟩ := hen
    obtain ⟨x, hx, -, hres, -⟩ := ours_res hO hF hc he hr
    rw [hn] at hres
    simp [Link.keepsLabel, hres, hx]

/-- Our pieces are placed as they are. -/
theorem eraseWith_ours (hO : OursOk units ours) (hF : ForeignFor units foreign commons envRet prof) {i : Nat}
    {c : Link.Component} (hc : ours[i]? = some c) (p : Link.Piece) :
    Link.eraseWith (ours ++ foreign) i p c = { p with foreign := false } := by
  have hnf := hO.notForeign c (List.mem_of_getElem? hc)
  unfold Link.eraseWith
  rw [hnf]
  congr 1
  conv => rhs; rw [← List.map_id p.dirs]
  apply List.map_congr_left
  intro d _
  split
  · next l _ =>
    have := not_erased_ours hO hF hc l
    unfold ErasedW at this
    rw [this]; rfl
  · rfl

/-- **A foreign label survives as the statement says** (`keepsLabel`). -/
theorem keeps_foreign (hO : OursOk units ours) (hF : ForeignFor units foreign commons envRet prof) {j : Nat}
    {c : Link.Component} (hc : foreign[j]? = some c) (l : Label) :
    (!ErasedW (ours ++ foreign) (ours.length + j) c l) = keepsLabel units foreign j c l := by
  unfold ErasedW keepsLabel keepsLabelIn
  cases hany : c.defs.any (fun e => e.name == l && e.form == .regular)
  · simp
  · obtain ⟨e, he, hen⟩ := List.any_eq_true.mp hany
    have hn : e.name = l := by simp only [Bool.and_eq_true, beq_iff_eq] at hen; exact hen.1
    obtain ⟨r, hr⟩ := res_isSome hO hF (foreign_idx hc) he
    rw [hn, res_eq hO] at hr
    simp only [Bool.true_and, Bool.not_not, Bool.not_true, Bool.false_or]
    unfold Link.keepsLabel
    rw [res_eq hO]
    show _ = match Link.expectedResolution (inputContributions units foreign) l with
      | some (.regular x) => x.comp == units.length + j
      | _ => false
    rw [hr]
    cases r with
    | regular x => simp [hO.len]
    | commonStorage => rfl

/-! ### The winning rows -/

theorem linkInputs_split (hO : OursOk units ours) :
    Link.linkInputs (ours ++ foreign) = Link.linkInputs ours ++ foreignInputs units foreign := by
  rw [linkInputs_append, foreignInputs, hO.len]

theorem winningDef_name {cs : List Link.Component} {n : Label} {y : Link.InputDefId × Link.SymDef}
    (h : Link.winningDef cs n = some y) : y.2.name = n ∧ y ∈ Link.linkInputs cs := by
  obtain ⟨hres, hy⟩ := LinkWithFacts.winningDef_some h
  obtain ⟨c, hc⟩ := expRes_mem hres
  obtain ⟨hc1, hc2⟩ := List.mem_filter.mp hc
  obtain ⟨z, hz, he⟩ := List.mem_map.mp hc1
  simp only [Prod.mk.injEq] at he
  have hzy : z = y := LinkWithFacts.ids_unique (LinkWithFacts.linkInputs_nodup cs) hz hy he.1
  subst hzy
  refine ⟨?_, hy⟩
  rw [← he.2] at hc2
  simpa [Link.SymDef.contribution] using hc2

/-- **A foreign winning row is the statement's foreign winner.** -/
theorem winningDef_foreign (hO : OursOk units ours) {n : Label} (hn : ¬ OursReg ours n)
    {y : Link.InputDefId × Link.SymDef} (h : Link.winningDef (ours ++ foreign) n = some y) :
    foreignWinner units foreign n = some y ∧ ∃ j fc, foreign[j]? = some fc ∧ y.1.comp = ours.length + j ∧
      y.2 ∈ fc.defs ∧ y.2.name = n := by
  obtain ⟨hres, hy⟩ := LinkWithFacts.winningDef_some h
  obtain ⟨j, fc, d, hfc, hx, hd, -, hfi⟩ := res_foreign hO hn hres
  have hnd := LinkWithFacts.linkInputs_nodup (ours ++ foreign)
  rw [linkInputs_split hO] at hnd hy
  have hyd : y = (y.1, d) := LinkWithFacts.ids_unique hnd hy (List.mem_append_right _ hfi) rfl
  have hnd' : ((foreignInputs units foreign).map (·.1)).Nodup := by
    rw [List.map_append] at hnd; exact (List.nodup_append.mp hnd).2.1
  refine ⟨?_, j, fc, hfc, hx, ?_, (winningDef_name h).1⟩
  · unfold foreignWinner
    rw [← res_eq hO, hres]
    dsimp only
    rw [hyd]
    exact LinkWithFacts.find_id hnd' hfi
  · rw [hyd]; exact hd

/-! ### The common allocations -/

theorem mem_commonAllocs {cs : List Link.Component} {n : Label} {s o b : Nat}
    (h : (n, s, o, b) ∈ Link.commonAllocs commons cs) :
    (∃ a, (n, s, a) ∈ Link.commonResolved cs) ∧ (n, b) ∈ commons ∧ o = Link.ourCommonSize cs n := by
  unfold Link.commonAllocs at h
  obtain ⟨⟨n', s', a⟩, hm, he⟩ := List.mem_filterMap.mp h
  dsimp only at he
  split at he
  · rename_i x b' hf
    simp only [Option.some.injEq, Prod.mk.injEq] at he
    obtain ⟨rfl, rfl, rfl, rfl⟩ := he
    have hx : (x, b') ∈ commons.filter (·.1 == n') := by rw [hf]; simp
    obtain ⟨h1, h2⟩ := List.mem_filter.mp hx
    have : x = n' := by simpa using h2
    subst this
    exact ⟨⟨a, hm⟩, h1, rfl⟩
  · cases he

theorem mem_commonResolved {cs : List Link.Component} {n : Label} {s a : Nat}
    (h : (n, s, a) ∈ Link.commonResolved cs) :
    Link.expectedResolution (Link.linkContributions cs) n = some (.commonStorage s a) := by
  unfold Link.commonResolved at h
  obtain ⟨n', -, he⟩ := List.mem_filterMap.mp h
  split at he
  · rename_i s' a' hr
    simp only [Option.some.injEq, Prod.mk.injEq] at he
    obtain ⟨rfl, rfl, rfl⟩ := he
    exact hr
  · cases he

theorem filterMap_map_sublist {α β γ : Type} {f : α → Option β} {g : β → γ} {k : α → γ}
    (h : ∀ a b, f a = some b → g b = k a) : ∀ l : List α, ((l.filterMap f).map g).Sublist (l.map k)
  | [] => .slnil
  | a :: l => by
    cases hf : f a with
    | none => simp only [List.filterMap_cons, hf, List.map_cons]; exact (filterMap_map_sublist h l).cons _
    | some b =>
      simp only [List.filterMap_cons, hf, List.map_cons, h a b hf]
      exact (filterMap_map_sublist h l).cons_cons _

theorem eraseDups_nodup {α : Type} [BEq α] [LawfulBEq α] : ∀ (l : List α), l.eraseDups.Nodup
  | [] => List.nodup_nil
  | a :: l => by
    rw [List.eraseDups_cons, List.nodup_cons]
    refine ⟨fun hm => ?_, eraseDups_nodup _⟩
    rw [List.mem_eraseDups, List.mem_filter] at hm
    simp at hm
  termination_by l => l.length
  decreasing_by exact Nat.lt_succ_of_le (List.length_filter_le _ _)

theorem commonResolved_nodup (cs : List Link.Component) : ((Link.commonResolved cs).map (·.1)).Nodup := by
  have hs := filterMap_map_sublist (g := fun x : Label × Nat × Nat => x.1) (k := id) (f := fun n =>
      match Link.expectedResolution (Link.linkContributions cs) n with
      | some (.commonStorage s a) => some (n, s, a)
      | _ => none) (by intro a b h; split at h <;> first | (cases h; rfl) | cases h)
    ((cs.flatMap (·.defs)).map (·.name)).eraseDups
  rw [List.map_id] at hs
  exact hs.nodup (eraseDups_nodup _)

theorem commonAllocs_nodup (cs : List Link.Component) : ((Link.commonAllocs commons cs).map (·.1)).Nodup := by
  have hs := filterMap_map_sublist (g := fun x : Label × Nat × Nat × Nat => x.1) (k := fun x : Label × Nat × Nat => x.1)
    (f := fun (x : Label × Nat × Nat) => match commons.filter (·.1 == x.1) with
      | [(_, b)] => some (x.1, x.2.1, Link.ourCommonSize cs x.1, b)
      | _ => none) (by intro a b h; split at h <;> first | (cases h; rfl) | cases h) (Link.commonResolved cs)
  exact hs.nodup (commonResolved_nodup cs)

/-- The piece of a common allocation of size `s` at `b` when our units
have no part of it: foreign `.bss`, labelled `n` at its start. -/
def cpiece (n : Label) (s b : Nat) : Link.Piece :=
  { foreign := true, kind := .bss, base := b, dirs := [⟨.label n, 0⟩, Link.blank s] }

theorem cpiece_labels (n : Label) (s b : Nat) : (cpiece n s b).labels = [n] := rfl

/-- The nonforeign piece of our extent `o` of a common allocation at `b`. -/
def opiece (n : Label) (o b : Nat) : Link.Piece :=
  { foreign := false, kind := .bss, base := b, dirs := [⟨.label n, 0⟩, Link.blank o] }

/-- The foreign tail of a split common allocation. -/
def tpiece (s o b : Nat) : Link.Piece :=
  { foreign := true, kind := .bss, base := b + o, dirs := [Link.blank (s - o)] }

theorem commonPiecesFor_eq (n : Label) (s o b : Nat) :
    Link.commonPiecesFor n s o b =
      (if 0 < o then [opiece n o b] else []) ++
        (if o < s then [if o = 0 then cpiece n s b else tpiece s o b] else []) := rfl

/-- **The pieces of a common allocation**: our extent's nonforeign piece,
the whole allocation's foreign piece (no extent of ours), or the foreign
tail; all `.bss`, of zero-sized labels and blank bytes. -/
theorem mem_commonPiecesFor {n : Label} {s o b : Nat} {q : Link.Piece} (h : q ∈ Link.commonPiecesFor n s o b) :
    (0 < o ∧ q = opiece n o b) ∨ (o = 0 ∧ 0 < s ∧ q = cpiece n s b) ∨ (0 < o ∧ o < s ∧ q = tpiece s o b) := by
  rw [commonPiecesFor_eq] at h
  rcases List.mem_append.mp h with h | h
  · by_cases ho : 0 < o
    · rw [ite_eq_left ho, List.mem_singleton] at h; exact .inl ⟨ho, h⟩
    · rw [ite_eq_right ho] at h; cases h
  · by_cases hs : o < s
    · rw [ite_eq_left hs, List.mem_singleton] at h
      by_cases h0 : o = 0
      · rw [ite_eq_left h0] at h; exact .inr (.inl ⟨h0, by omega, h⟩)
      · rw [ite_eq_right h0] at h; exact .inr (.inr ⟨by omega, hs, h⟩)
    · rw [ite_eq_right hs] at h; cases h

theorem commonPiecesFor_dirs {n : Label} {s o b : Nat} {q : Link.Piece} (h : q ∈ Link.commonPiecesFor n s o b) :
    q.kind = .bss ∧ ∀ d ∈ q.dirs, (∃ l, d = ⟨.label l, 0⟩) ∨ d.directive = .byteArray ByteArray.empty := by
  rcases mem_commonPiecesFor h with ⟨-, rfl⟩ | ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ <;>
    refine ⟨rfl, fun d hd => ?_⟩ <;>
    simp only [opiece, cpiece, tpiece, List.mem_cons, List.mem_nil_iff, or_false] at hd <;>
    rcases hd with rfl | rfl <;> first | exact .inl ⟨_, rfl⟩ | exact .inr rfl

theorem commonPiecesFor_labels (n : Label) (s o b : Nat) :
    ((Link.commonPiecesFor n s o b).flatMap Link.Piece.labels).Sublist [n] := by
  rw [commonPiecesFor_eq]
  rcases Nat.eq_zero_or_pos o with rfl | ho
  · by_cases hs : 0 < s <;> simp [hs, cpiece, Link.Piece.labels, Link.blank]
  · have h0 : ¬ o = 0 := by omega
    by_cases hs : o < s <;> simp [ho, hs, h0, opiece, tpiece, Link.Piece.labels, Link.blank]

theorem mem_cps {q : Link.Piece} {cs : List Link.Component} (hq : q ∈ commonPiecesOf commons cs) :
    ∃ n s o b, (n, s, o, b) ∈ Link.commonAllocs commons cs ∧ q ∈ Link.commonPiecesFor n s o b := by
  unfold commonPiecesOf at hq
  obtain ⟨⟨n, s, o, b⟩, hx, hq⟩ := List.mem_flatMap.mp hq
  exact ⟨n, s, o, b, hx, hq⟩

theorem flatMap_sublist_map {α β : Type} (f : α → List β) (g : α → β) (h : ∀ a, (f a).Sublist [g a]) :
    ∀ l : List α, (l.flatMap f).Sublist (l.map g)
  | [] => .slnil
  | a :: l => by
    simp only [List.flatMap_cons, List.map_cons]
    exact (List.singleton_append (x := g a) ▸ List.Sublist.append (h a) (flatMap_sublist_map f g h l))

theorem cps_labels_sub (cs : List Link.Component) :
    ((commonPiecesOf commons cs).flatMap Link.Piece.labels).Sublist
      ((Link.commonAllocs commons cs).map (·.1)) := by
  unfold commonPiecesOf
  rw [List.flatMap_assoc]
  exact flatMap_sublist_map _ (fun x : Label × Nat × Nat × Nat => x.1)
    (fun x => commonPiecesFor_labels x.1 x.2.1 x.2.2.1 x.2.2.2) _

/-- A name resolving to common storage of alignment `a` is requested by a
common row of that alignment. -/
theorem common_def {cs : List Link.Component} {n : Label} {s a : Nat}
    (h : Link.expectedResolution (Link.linkContributions cs) n = some (.commonStorage s a)) :
    ∃ c ∈ cs, ∃ d ∈ c.defs, d.name = n ∧ d.form = .common a := by
  obtain ⟨y, hy, hyn, s', hf⟩ := LinkWithFacts.commonStorage_align h
  obtain ⟨⟨zx, zd⟩, hz, rfl⟩ := List.mem_map.mp hy
  simp only at hf hyn
  obtain ⟨c, hc, hd, -⟩ := LinkWithFacts.linkInputs_mem hz
  refine ⟨c, List.mem_of_getElem? hc, zd, hd, by simpa [Link.SymDef.contribution] using hyn, ?_⟩
  unfold Link.SymDef.contribution at hf
  cases hzf : zd.form with
  | regular => rw [hzf] at hf; cases hw : zd.weak <;> simp [hw] at hf
  | common al => rw [hzf] at hf; simp only [Link.Contribution.Form.common.injEq] at hf; rw [hf.2]

/-! ### The placed pieces -/

/-- What `Apart` reads of a piece. -/
def pkey (p : Link.Piece) : Nat × Nat × Nat := (p.base, p.hi, p.kind.rank)

def KApart (x y : Nat × Nat × Nat) : Prop :=
  (x.1 ≤ y.1 → x.2.1 ≤ y.1 ∧ x.2.2 ≤ y.2.2) ∧ (y.1 < x.1 → y.2.1 ≤ x.1 ∧ y.2.2 ≤ x.2.2)

theorem pairwise_apart_iff (l : List Link.Piece) : l.Pairwise Apart ↔ (l.map pkey).Pairwise KApart := by
  rw [List.pairwise_map]; rfl

/-- `linkWith`'s pieces before sorting: the components', erased
(`eraseWith`), then the common pieces. -/
def placedPiecesW (commons : List (Label × Nat)) (cs : List Link.Component) : List Link.Piece :=
  (cs.zipIdx.flatMap fun x => x.1.pieces.map fun p => Link.eraseWith cs x.2 p x.1) ++ commonPiecesOf commons cs

theorem placedW_fst (cs : List Link.Component) :
    (LinkWithFacts.placedW commons cs).map (·.1) = Link.sortBy (·.base) (placedPiecesW commons cs) := by
  unfold LinkWithFacts.placedW
  rw [LinkWithFacts.sortBy_map_fst (fun y : Link.Piece × Option Nat => y.1.base) (fun p : Link.Piece => p.base)
    (fun _ => rfl)]
  congr 1
  simp only [List.map_append, List.map_flatMap, List.map_map, Function.comp_def, List.map_id']
  rfl

/-- **A placed piece is one of ours as it is, or foreign and opaque.** -/
theorem placed_cases (hO : OursOk units ours) (hF : ForeignFor units foreign commons envRet prof)
    {q : Link.Piece} (hq : q ∈ placedPiecesW commons (ours ++ foreign)) :
    (q.foreign = false ∧ ∃ c ∈ ours, ∃ p ∈ c.pieces, q = { p with foreign := false }) ∨
      (∀ d ∈ q.dirs, (∃ l, d = ⟨.label l, 0⟩) ∨ d.directive = .byteArray ByteArray.empty) := by
  rcases List.mem_append.mp hq with hq | hq
  · obtain ⟨⟨c, i⟩, hci, hq⟩ := List.mem_flatMap.mp hq
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
    have hc : (ours ++ foreign)[i]? = some c := by simpa using List.mem_zipIdx_iff_getElem?.mp hci
    rcases idx_cases hF hc with ⟨-, hc'⟩ | ⟨-, hc', hf⟩
    · exact .inl ⟨rfl.trans (hO.notForeign c (List.mem_of_getElem? hc')) |>.symm ▸ by
        rw [eraseWith_foreign, hO.notForeign c (List.mem_of_getElem? hc')], c, List.mem_of_getElem? hc', p, hp,
        eraseWith_ours hO hF hc' p⟩
    · refine .inr fun d hd => ?_
      rcases mem_eraseWith_dirs hd with hd | ⟨hd, -⟩
      · exact hF.opaqueDirs c (List.mem_of_getElem? hc') p hp d hd
      · exact .inr hd
  · obtain ⟨n, s, o, b, -, hq⟩ := mem_cps hq
    exact .inr (commonPiecesFor_dirs hq).2

theorem placed_keys (cs : List Link.Component) :
    (placedPiecesW commons cs).map pkey = (cs.flatMap (·.pieces) ++ commonPiecesOf commons cs).map pkey := by
  unfold placedPiecesW
  rw [List.map_append, List.map_append]
  congr 1
  rw [List.map_flatMap, List.map_flatMap]
  have : ∀ x : Link.Component × Nat, (x.1.pieces.map fun p => Link.eraseWith cs x.2 p x.1).map pkey = x.1.pieces.map pkey := by
    intro x
    rw [List.map_map]
    apply List.map_congr_left
    intro p _
    simp only [Function.comp_apply, pkey, eraseWith_base, eraseWith_hi, eraseWith_kind]
  simp only [this]
  rw [flatMap_fst (fun c : Link.Component => c.pieces.map pkey), List.zipIdx_map_fst]

/-- The labels the link keeps of the components `cs`, the first at index `k`. -/
def keptOfW (all cs : List Link.Component) (k : Nat) : List Label :=
  (cs.zipIdx k).flatMap fun x => (x.1.pieces.map fun p => Link.eraseWith all x.2 p x.1).flatMap Link.Piece.labels

theorem keptOfW_ours (hO : OursOk units ours) (hF : ForeignFor units foreign commons envRet prof) :
    keptOfW (ours ++ foreign) ours 0 = ours.flatMap Link.Component.labels := by
  unfold keptOfW
  rw [show ours.flatMap Link.Component.labels = (ours.zipIdx.map Prod.fst).flatMap Link.Component.labels by
    rw [List.zipIdx_map_fst], ← flatMap_fst]
  apply LinkWithFacts.flatMap_congr'
  intro ⟨c, i⟩ hx
  have hc : ours[i]? = some c := by simpa using List.mem_zipIdx_iff_getElem?.mp hx
  simp only [List.flatMap_map, Link.Component.labels]
  apply LinkWithFacts.flatMap_congr'
  intro p _
  rw [eraseWith_ours hO hF hc]; rfl

theorem keptOfW_foreign (hO : OursOk units ours) (hF : ForeignFor units foreign commons envRet prof) :
    keptOfW (ours ++ foreign) foreign ours.length = keptLabels units foreign := by
  unfold keptOfW keptLabels
  rw [List.zipIdx_eq_map_add, List.flatMap_map]
  apply LinkWithFacts.flatMap_congr'
  intro ⟨c, j⟩ hx
  have hc : foreign[j]? = some c := by simpa using List.mem_zipIdx_iff_getElem?.mp hx
  simp only [List.flatMap_map, Link.Component.labels]
  rw [List.filter_flatMap]
  apply LinkWithFacts.flatMap_congr'
  intro p _
  rw [eraseWith_labels]
  apply List.filter_congr
  intro l _
  exact keeps_foreign hO hF hc l

theorem mem_keptLabels {l : Label} : l ∈ keptLabels units foreign ↔
    ∃ j c, foreign[j]? = some c ∧ l ∈ c.labels ∧ keepsLabel units foreign j c l = true := by
  unfold keptLabels
  simp only [List.mem_flatMap, List.mem_filter]
  constructor
  · rintro ⟨⟨c, j⟩, hx, hl, hk⟩
    exact ⟨j, c, by simpa using List.mem_zipIdx_iff_getElem?.mp hx, hl, hk⟩
  · rintro ⟨j, c, hc, hl, hk⟩
    exact ⟨(c, j), List.mem_zipIdx_iff_getElem?.mpr (by simpa using hc), hl, hk⟩

/-- A foreign label of a name a regular definition of ours has does not
survive (that definition wins the name). -/
theorem kept_not_ours (hO : OursOk units ours) (hF : ForeignFor units foreign commons envRet prof) {l : Label}
    (h : l ∈ keptLabels units foreign) {c' : Link.Component} (hc' : c' ∈ ours) {d' : Link.SymDef} (hd' : d' ∈ c'.defs)
    (hn : d'.name = l) (hr : d'.form = .regular) : False := by
  subst hn
  obtain ⟨j, c, hc, hl, hk⟩ := mem_keptLabels.mp h
  have hd : d'.name ∈ definedNames units := hO.defDefined c' hc' d' hd'
  obtain ⟨d, hdc, hdn, hdr⟩ := hF.definedLabels c (List.mem_of_getElem? hc) _ hl hd
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hc'
  obtain ⟨x, hx, -, hres, -⟩ := ours_res (foreign := foreign) (commons := commons) (envRet := envRet) (prof := prof)
    hO hF hi hd' hr
  have hil : i < ours.length := (List.getElem?_eq_some_iff.mp hi).1
  rw [← keeps_foreign hO hF hc] at hk
  unfold ErasedW Link.keepsLabel at hk
  have hany : c.defs.any (fun e => e.name == d'.name && e.form == .regular) = true :=
    List.any_eq_true.mpr ⟨d, hdc, by simp [hdn, hdr]⟩
  rw [hany, hres] at hk
  simp only [Bool.true_and, Bool.not_not, beq_iff_eq] at hk
  omega

/-- **The labels of the placed pieces are distinct.** -/
theorem placed_labels_nodup (hO : OursOk units ours) (hF : ForeignFor units foreign commons envRet prof) :
    ((placedPiecesW commons (ours ++ foreign)).flatMap Link.Piece.labels).Nodup := by
  have he : (placedPiecesW commons (ours ++ foreign)).flatMap Link.Piece.labels =
      (keptOfW (ours ++ foreign) ours 0 ++ keptOfW (ours ++ foreign) foreign ours.length) ++
        (commonPiecesOf commons (ours ++ foreign)).flatMap Link.Piece.labels := by
    unfold placedPiecesW keptOfW
    rw [List.flatMap_append, List.flatMap_assoc, List.zipIdx_append, List.flatMap_append, Nat.zero_add]
  rw [he, keptOfW_ours hO hF, keptOfW_foreign hO hF]
  have hcs := cps_labels_sub (commons := commons) (ours ++ foreign)
  have hcn : ((commonPiecesOf commons (ours ++ foreign)).flatMap Link.Piece.labels).Nodup :=
    hcs.nodup (commonAllocs_nodup _)
  have hcin : ∀ l ∈ (commonPiecesOf commons (ours ++ foreign)).flatMap Link.Piece.labels,
      l ∈ commons.map (·.1) ∧ ∃ s a, (l, s, a) ∈ Link.commonResolved (ours ++ foreign) := by
    intro l hl
    obtain ⟨⟨n, s, o, b⟩, hx, rfl⟩ := List.mem_map.mp (hcs.subset hl)
    obtain ⟨⟨a, ha⟩, hb, -⟩ := mem_commonAllocs hx
    exact ⟨List.mem_map.mpr ⟨(n, b), hb, rfl⟩, s, a, ha⟩
  have hKC := hF.labelsNodup
  rw [List.nodup_append] at hKC ⊢
  refine ⟨?_, hcn, ?_⟩
  · rw [List.nodup_append]
    refine ⟨hO.labelsNodup, hKC.1, ?_⟩
    intro l hl l' hl' heq
    subst heq
    obtain ⟨c, hc, hlc⟩ := List.mem_flatMap.mp hl
    rcases hO.labelsIn c hc l hlc with h | ⟨d, hd, hdn, hdr⟩
    · exact hF.labelsApart l hl' h
    · exact kept_not_ours hO hF hl' hc hd hdn hdr
  · intro l hl l' hl' heq
    subst heq
    obtain ⟨hlc, s, a, hr⟩ := hcin l hl'
    rcases List.mem_append.mp hl with hl | hl
    · obtain ⟨c, hc, hlc'⟩ := List.mem_flatMap.mp hl
      have hres := mem_commonResolved hr
      obtain ⟨c'', hc''m, d'', hd'', hn'', -⟩ := common_def hres
      rcases hO.labelsIn c hc l hlc' with h | ⟨d', hd', hn', hdr'⟩
      · rcases List.mem_append.mp hc''m with h' | h'
        · exact hO.defsApart c'' h' d'' hd'' (hn'' ▸ h)
        · exact hF.defsApart c'' h' d'' hd'' (hn'' ▸ h)
      · obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hc
        obtain ⟨x, -, -, hres', -⟩ := ours_res (foreign := foreign) (commons := commons) (envRet := envRet)
          (prof := prof) hO hF hi hd' hdr'
        rw [hn', hres] at hres'; cases hres'
    · exact hKC.2.2 l hl l hlc rfl

/-- What `Apart` asks of two pieces, the first placed first: the `order`
check of `Link.Linked.wfErrors` with the ranks compared across loaded
objects too, so it implies the check. -/
def Sep (p q : Link.Piece) : Prop := p.hi ≤ q.base ∧ p.kind.rank ≤ q.kind.rank

theorem insertBy_sep (x : Link.Piece) : ∀ ys : List Link.Piece, ys.Pairwise (fun a b => a.base ≤ b.base) →
    ys.Pairwise Sep → (∀ y ∈ ys, Apart x y) → (Link.insertBy (·.base) x ys).Pairwise Sep
  | [], _, _, _ => List.pairwise_singleton _ _
  | y :: ys, hs, h, hx => by
    unfold Link.insertBy
    split
    · rename_i hxy
      refine List.Pairwise.cons ?_ h
      intro z hz
      have hle : x.base ≤ z.base := by
        rcases List.mem_cons.mp hz with rfl | hz
        · exact hxy
        · exact Nat.le_trans hxy (List.rel_of_pairwise_cons hs hz)
      exact (hx z hz).1 hle
    · rename_i hxy
      refine List.Pairwise.cons ?_ (insertBy_sep x ys (List.Pairwise.of_cons hs) (List.Pairwise.of_cons h)
        fun z hz => hx z (List.mem_cons_of_mem _ hz))
      intro z hz
      rcases (mem_insertBy (·.base) x z ys).mp hz with rfl | hz'
      · exact (hx y List.mem_cons_self).2 (by omega)
      · exact List.rel_of_pairwise_cons h hz'

/-- The linker's stable sort puts pieces apart in the order its check reads. -/
theorem sortBy_sep : ∀ l : List Link.Piece, l.Pairwise Apart → (Link.sortBy (·.base) l).Pairwise Sep
  | [], _ => List.Pairwise.nil
  | x :: xs, h => by
    simp only [Link.sortBy, List.foldr_cons]
    exact insertBy_sep x _ (sortBy_sorted _ xs) (sortBy_sep xs (List.Pairwise.of_cons h))
      fun y hy => List.rel_of_pairwise_cons h ((perm_sortBy' _ xs).subset hy)


theorem content_dir (k : Link.SecKind) (d : Link.SDir)
    (h : (∃ l, d.directive = .label l) ∨ d.directive = .byteArray ByteArray.empty) :
    (match k, d.directive with
      | .text, _ => true
      | .bss, .label _ => true
      | .bss, .byteArray arr => arr.size == 0
      | .bss, _ => false
      | _, .instr _ => false
      | _, _ => true) = true := by
  rcases h with ⟨l, h⟩ | h <;> rw [h] <;> cases k <;> rfl

/-- Every directive of a placed piece: one of its component's (labels
or opaque bytes for a foreign one), or opaque bytes from erasure. -/

theorem dups_nil {ls : List Label} (h : ls.Nodup) :
    (ls.zipIdx.filter fun (x : Label × Nat) => (ls.take x.2).contains x.1) = [] := by
  apply List.filter_eq_nil_iff.mpr
  intro ⟨l, i⟩ hm
  have hi := List.mem_zipIdx_iff_getElem?.mp hm
  simp only at hi ⊢
  rw [List.contains_iff_mem]
  intro ht
  obtain ⟨j, hj, hjl⟩ := List.getElem_of_mem ht
  rw [List.getElem_take] at hjl
  have hj' : j < i := by simpa using (Nat.lt_min.mp (List.length_take ▸ hj)).1
  obtain ⟨hil, hil'⟩ := List.getElem?_eq_some_iff.mp hi
  have := (List.nodup_iff_pairwise_ne.mp h)
  rw [List.pairwise_iff_getElem] at this
  exact this j i (by omega) hil hj' (hjl.trans hil'.symm)


/-- An address of a label directive of size zero in a `.data` or `.bss`
piece is past every `.rodata` piece, in a link whose pieces are in the
`Sep` order across loaded objects (which `wfErrors` alone does not give:
one object's `.data` may lie below another's `.rodata`). -/
theorem after_of_piece {L : Link.Linked} (hwf : L.wfErrors = []) (hSA : L.pieces.Pairwise Sep)
    {q : Link.Piece} (hq : q ∈ L.pieces)
    (hqk : q.kind = .data ∨ q.kind = .bss) {l : Label} (hdq : (⟨.label l, 0⟩ : Link.SDir) ∈ q.dirs) {a : Int64}
    (ha : L.addr l = some a) : (L.hull .rodata).2 ≤ a.toBitVec.toNat := by
  obtain ⟨pre, post, hsplit⟩ := List.append_of_mem hdq
  have hpl := labelPlacement hwf q hq pre l post hsplit
  unfold symNat at hpl
  rw [ha] at hpl
  simp only [Option.map_some, Option.some.injEq] at hpl
  rw [hpl]
  unfold Link.Linked.hull
  split
  · exact Nat.zero_le _
  · rename_i r rs hrs
    have hz : (rs.getLast?.getD r) ∈ L.ofKind .rodata := by
      rw [hrs]
      cases h : rs.getLast? with
      | none => exact List.mem_cons_self
      | some z => exact List.mem_cons_of_mem _ (List.mem_of_getLast? h)
    unfold Link.Linked.ofKind at hz
    obtain ⟨hzm, hzk⟩ := List.mem_filter.mp hz
    have hzk : (rs.getLast?.getD r).kind = .rodata := by simpa using hzk
    rcases pairwise_total hSA hzm hq with he | hle | hle
    · rw [he] at hzk; rcases hqk with h | h <;> rw [h] at hzk <;> cases hzk
    · have := hle.1; omega
    · have := hle.2
      rw [hzk] at this
      rcases hqk with h | h <;> rw [h] at this <;> simp [Link.SecKind.rank] at this

theorem mem_placed_comp {cs : List Link.Component} {i : Nat} {c : Link.Component} (hc : cs[i]? = some c)
    {p : Link.Piece} (hp : p ∈ c.pieces) : Link.eraseWith cs i p c ∈ placedPiecesW commons cs :=
  List.mem_append_left _ (List.mem_flatMap.mpr ⟨(c, i), List.mem_zipIdx_iff_getElem?.mpr (by simpa using hc),
    List.mem_map.mpr ⟨p, hp, rfl⟩⟩)

/-- The placement premises, as `Placed` gives them for the link's components. -/
structure PlacedW (commons : List (Label × Nat)) (cs : List Link.Component) : Prop where
  bases : ∀ n s a, (n, s, a) ∈ Link.commonResolved cs → ∃ b, commons.filter (·.1 == n) = [(n, b)] ∧ b % a = 0
  only : ∀ e ∈ commons, ∃ s a, (e.1, s, a) ∈ Link.commonResolved cs
  high : ∀ p ∈ cs.flatMap (·.pieces) ++ commonPiecesOf commons cs, p.hi ≤ 2 ^ 47
  apart : (cs.flatMap (·.pieces) ++ commonPiecesOf commons cs).Pairwise Apart

theorem wf_of (hO : OursOk units ours) (hF : ForeignFor units foreign commons envRet prof)
    (hP : PlacedW commons (ours ++ foreign))
    (L : Link.Linked) (hp : L.pieces = Link.sortBy (·.base) (placedPiecesW commons (ours ++ foreign)))
    (hext : ∀ x ∈ L.externs, x.2 ≤ 6) : L.wfErrors = [] := by
  have hperm := perm_sortBy' (·.base) (placedPiecesW commons (ours ++ foreign))
  rw [← hp] at hperm
  have hap : (placedPiecesW commons (ours ++ foreign)).Pairwise Apart := by
    rw [pairwise_apart_iff, placed_keys, ← pairwise_apart_iff]; exact hP.apart
  have hsorted : L.pieces.Pairwise (fun a b => a.base ≤ b.base) := hp ▸ sortBy_sorted _ _
  have hSA : L.pieces.Pairwise Sep := hp ▸ sortBy_sep _ hap
  have hmem : ∀ q ∈ L.pieces, q ∈ placedPiecesW commons (ours ++ foreign) := fun q hq => hperm.subset hq
  unfold Link.Linked.wfErrors
  simp only [List.append_eq_nil_iff]
  refine ⟨⟨⟨⟨⟨⟨?order, ?high⟩, ?dups⟩, ?content⟩, ?opq⟩, ?arity⟩, ?mods⟩
  case order =>
    apply List.filterMap_eq_nil_iff.mpr
    intro ⟨x, y⟩ hxy
    have hA : Sep x y := rel_of_zip_tail hSA hxy
    simp [hA.1, hA.2]
  case high =>
    rw [ite_eq_left]
    apply List.all_eq_true.mpr
    intro q hq
    have hk : pkey q ∈ (placedPiecesW commons (ours ++ foreign)).map pkey := List.mem_map_of_mem (hmem q hq)
    rw [placed_keys] at hk
    obtain ⟨p, hp', he⟩ := List.mem_map.mp hk
    have : p.hi = q.hi := congrArg (fun x => x.2.1) he
    simpa [← this] using hP.high p hp'
  case dups =>
    rw [dups_nil, List.map_nil]
    exact (hperm.flatMap_right _).nodup_iff.mpr (placed_labels_nodup hO hF)
  case content =>
    apply List.filterMap_eq_nil_iff.mpr
    intro q hq
    rw [ite_eq_left]
    rcases placed_cases hO hF (hmem q hq) with ⟨-, c, hc, p, hp', rfl⟩ | hd
    · exact hO.content c hc p hp'
    · apply List.all_eq_true.mpr
      intro d hdm
      rcases hd d hdm with ⟨l, rfl⟩ | hb
      · exact content_dir _ _ (.inl ⟨l, rfl⟩)
      · exact content_dir _ _ (.inr hb)
  case opq =>
    apply List.filterMap_eq_nil_iff.mpr
    intro q hq
    rw [ite_eq_left]
    rcases placed_cases hO hF (hmem q hq) with ⟨hf, -⟩ | hd
    · simp [hf]
    · apply Bool.or_eq_true_iff.mpr ∘ Or.inr
      apply List.all_eq_true.mpr
      intro d hdm
      rcases hd d hdm with ⟨l, rfl⟩ | hb
      · rfl
      · rw [hb]; rfl
  case arity =>
    apply List.filterMap_eq_nil_iff.mpr
    intro ⟨g, n⟩ hx
    simp [hext _ hx]
  case mods =>
    apply List.flatMap_eq_nil_iff.mpr
    intro q hq
    apply List.flatMap_eq_nil_iff.mpr
    intro d hdm
    rcases placed_cases hO hF (hmem q hq) with ⟨-, c, hc, p, hp', rfl⟩ | hd
    · rw [hO.noMods c hc p hp' d hdm]; rfl
    · rcases hd d hdm with ⟨l, rfl⟩ | hb
      · rfl
      · rw [hb]; rfl

/-- **A name with a regular foreign provider**: the provider's row,
regular, at a label its component keeps. -/
theorem foreign_provider (hO : OursOk units ours) (hF : ForeignFor units foreign commons envRet prof) {n : Label}
    (hn : ¬ OursReg ours n) {x : Link.InputDefId}
    (h : Link.expectedResolution (Link.linkContributions (ours ++ foreign)) n = some (.regular x)) :
    ∃ j fc d, foreign[j]? = some fc ∧ x.comp = ours.length + j ∧ d ∈ fc.defs ∧ d.name = n ∧ d.form = .regular ∧
      (x, d) ∈ foreignInputs units foreign ∧ n ∈ fc.labels ∧ keepsLabel units foreign j fc n = true ∧
      Link.winningDef (ours ++ foreign) n = some (x, d) := by
  obtain ⟨c, hc, hnc⟩ := expRes_mem' h
  obtain ⟨j, fc, d, hfc, hx, hd, hxn, rfl, hfi⟩ := foreign_row hO hn hc hnc
  have hdn : d.name = n := by simpa [Link.SymDef.contribution] using (List.mem_filter.mp hc).2
  have hdr : d.form = .regular := by
    cases hf : d.form with
    | regular => rfl
    | common a => exact absurd (by simp [Link.SymDef.contribution, hf]) (hnc d.size a)
  have hl : n ∈ fc.labels := hdn ▸ hF.defLabels fc (List.mem_of_getElem? hfc) d hd hdr
  have hkeep : keepsLabel units foreign j fc n = true := by
    rw [← keeps_foreign hO hF hfc]
    unfold ErasedW Link.keepsLabel
    rw [h]; simp [hx]
  have hin : (x, d) ∈ Link.linkInputs (ours ++ foreign) := by
    rw [linkInputs_split hO]; exact List.mem_append_right _ hfi
  exact ⟨j, fc, d, hfc, hx, hd, hdn, hdr, hfi, hl, hkeep, LinkWithFacts.winningDef_of (y := (x, d)) h hin⟩

theorem interface_of_defined {n : Label} (h : n ∈ definedNames units) : n ∈ interfaceNames units := by
  obtain ⟨s, hs, hu, rfl, -⟩ := mem_definedNames.mp h
  exact List.mem_map.mpr ⟨s, List.mem_filter.mpr ⟨hs, by simp [hu]⟩, rfl⟩

/-- **A name ours requests as a common and defines by no regular row**:
its winner is an object (`y.2.func = false`), as the foreign provider
fits the storage the source needs (`ForeignFor.providerFits`); that the
winner is foreign is `winningDef_foreign`. -/
theorem winner_obj (hO : OursOk units ours) (hF : ForeignFor units foreign commons envRet prof) {l : Label}
    (hn : ¬ OursReg ours l) {c : Link.Component} (hc : c ∈ ours) {d : Link.SymDef} (hd : d ∈ c.defs)
    (hdn : d.name = l) {y : Link.InputDefId × Link.SymDef} (hw : Link.winningDef (ours ++ foreign) l = some y) :
    y.2.func = false := by
  subst hdn
  obtain ⟨a, hda⟩ : ∃ a, d.form = .common a := by
    cases hf : d.form with
    | regular => exact absurd ⟨c, hc, d, hd, rfl, hf⟩ hn
    | common a => exact ⟨a, rfl⟩
  obtain ⟨sz, al, w, hk, -⟩ := hO.commonNeed c hc d hd a hda
  obtain ⟨hfw, j, fc, hfc, hx, -, -⟩ := winningDef_foreign hO hn hw
  obtain ⟨hres, -⟩ := LinkWithFacts.winningDef_some hw
  have hpf := hF.providerFits _ (interface_of_defined (hO.defDefined c hc d hd))
  unfold ProviderFor at hpf
  rw [← res_eq hO, hres] at hpf
  obtain ⟨k, d', c', p, a', hnk, hfw', -, -, -, hfit⟩ := hpf (by rw [hx, hO.len]; omega)
  rw [hk, Option.some.injEq] at hnk
  subst hnk
  obtain ⟨y1, y2⟩ := y
  rw [hfw] at hfw'
  simp only [Option.some.injEq, Prod.mk.injEq] at hfw'
  rw [← hfw'.2] at hfit
  exact hfit.1

theorem commonStorage_size {cs : List (Link.InputDefId × Link.Contribution)} {n : Label} {s a : Nat}
    (h : Link.expectedResolution cs n = some (.commonStorage s a)) {y : Link.InputDefId × Link.Contribution}
    (hy : y ∈ cs) (hyn : y.2.name = n) {s' a' : Nat} (hf : y.2.form = .common s' a') : s' ≤ s ∧ a' ≤ a := by
  unfold Link.expectedResolution at h
  dsimp only at h
  split at h
  · cases h
  · cases h
  · have hm : (s', a') ∈ Link.commonRequests (cs.filter (·.2.name == n)) := by
      unfold Link.commonRequests
      exact List.mem_filterMap.mpr ⟨y, List.mem_filter.mpr ⟨hy, by simp [hyn]⟩, by simp [hf]⟩
    generalize hrs : Link.commonRequests (cs.filter (·.2.name == n)) = rs at h hm
    cases rs with
    | nil => cases hm
    | cons r rs' =>
      dsimp only at h
      simp only [Option.some.injEq, Link.Resolution.commonStorage.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨LinkWithFacts.foldl_max_le (·.1) _ 0 _ hm, LinkWithFacts.foldl_max_le (·.2) _ 0 _ hm⟩

theorem infix_flatMap {α β : Type} (f : α → List β) {a : α} {l : List α} (h : a ∈ l) : f a <:+: l.flatMap f := by
  obtain ⟨s, t, rfl⟩ := List.append_of_mem h
  exact ⟨s.flatMap f, t.flatMap f, by simp⟩

/-- Every common row, ours or foreign, is valid. -/
theorem commonValid_of (hO : OursOk units ours) (hF : ForeignFor units foreign commons envRet prof)
    {c : Link.Component} (hc : c ∈ ours ++ foreign) {d : Link.SymDef} (hd : d ∈ c.defs) {al : Nat}
    (hf : d.form = .common al) : d.commonValid c = true := by
  rcases List.mem_append.mp hc with h | h
  · exact hO.commonOk c h d hd al hf
  · exact hF.commonValid c h d hd

/-- **A name resolving to common storage**: its allocation, of positive
size `s`, at its base `b`, with our extent `o ≤ s`, whose pieces are in
the link's common pieces. -/
theorem common_piece (hO : OursOk units ours) (hF : ForeignFor units foreign commons envRet prof)
    (hP : PlacedW commons (ours ++ foreign)) {n : Label} {s a : Nat}
    (h : Link.expectedResolution (Link.linkContributions (ours ++ foreign)) n = some (.commonStorage s a)) :
    ∃ b, (n, s, a) ∈ Link.commonResolved (ours ++ foreign) ∧ (n, b) ∈ commons ∧ b % a = 0 ∧ 0 < s ∧
      (n, s, Link.ourCommonSize (ours ++ foreign) n, b) ∈ Link.commonAllocs commons (ours ++ foreign) ∧
      Link.ourCommonSize (ours ++ foreign) n ≤ s ∧
      Link.commonPiecesFor n s (Link.ourCommonSize (ours ++ foreign) n) b <:+:
        commonPiecesOf commons (ours ++ foreign) := by
  obtain ⟨c, hcm, d, hd, hdn, -⟩ := common_def h
  have hmr : (n, s, a) ∈ Link.commonResolved (ours ++ foreign) := by
    unfold Link.commonResolved
    refine List.mem_filterMap.mpr ⟨n, List.mem_eraseDups.mpr (List.mem_map.mpr
      ⟨d, List.mem_flatMap.mpr ⟨c, hcm, hd⟩, hdn⟩), ?_⟩
    rw [h]
  obtain ⟨b, hb, hba⟩ := hP.bases n s a hmr
  -- the size is positive: some common of the name requests it
  obtain ⟨y, hy, hyn, s', hf⟩ := LinkWithFacts.commonStorage_align h
  obtain ⟨⟨zx, zd⟩, hz, rfl⟩ := List.mem_map.mp hy
  simp only at hf hyn
  obtain ⟨c', hc', hd', -⟩ := LinkWithFacts.linkInputs_mem hz
  have hzc : ∃ al, zd.form = .common al ∧ s' = zd.size := by
    unfold Link.SymDef.contribution at hf
    cases hzf : zd.form with
    | regular => rw [hzf] at hf; cases hw : zd.weak <;> simp [hw] at hf
    | common al => rw [hzf] at hf; simp only [Link.Contribution.Form.common.injEq] at hf; exact ⟨al, rfl, hf.1.symm⟩
  obtain ⟨al, hzf, rfl⟩ := hzc
  have hv := commonValid_of hO hF (List.mem_of_getElem? hc') hd' hzf
  unfold Link.SymDef.commonValid at hv
  rw [hzf] at hv
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hv
  have hsz := (commonStorage_size h hy hyn hf).1
  have hspos : 0 < s := by omega
  have hal : (n, s, Link.ourCommonSize (ours ++ foreign) n, b) ∈ Link.commonAllocs commons (ours ++ foreign) := by
    unfold Link.commonAllocs
    refine List.mem_filterMap.mpr ⟨(n, s, a), hmr, ?_⟩
    dsimp only
    rw [hb]
  refine ⟨b, hmr, ?_, hba, hspos, hal, ourCommonSize_le h, ?_⟩
  · have : (n, b) ∈ commons.filter (·.1 == n) := by rw [hb]; simp
    exact (List.mem_filter.mp this).1
  · unfold commonPiecesOf
    exact infix_flatMap (fun x : Label × Nat × Nat × Nat => Link.commonPiecesFor x.1 x.2.1 x.2.2.1 x.2.2.2) hal

/-- **The pieces of a common allocation** of positive size `s` at `b`,
our extent `o ≤ s`: a first `.bss` piece at `b` labelled with the name
alone (our extent's when `0 < o`, else the whole allocation's), of `s`
bytes or our `o`, then unlabelled pieces
contiguous with it, of `s` bytes in all. -/
theorem commonPiecesFor_shape {n : Label} {s o b : Nat} (hs : 0 < s) (hos : o ≤ s) :
    ∃ p ps, Link.commonPiecesFor n s o b = p :: ps ∧ p.kind = .bss ∧ p.base = b ∧ p.labels = [n] ∧
      p.dirs.head? = some ⟨.label n, 0⟩ ∧ (b, (⟨.label n, 0⟩ : Link.SDir)) ∈ p.withAddrs ∧
      p.size = (if o = 0 then s else o) ∧ (∀ q ∈ ps, q.labels = []) ∧
      (∀ (i : Nat) q q', (p :: ps)[i]? = some q → (p :: ps)[i + 1]? = some q' → q.hi = q'.base) ∧
      ((p :: ps).map Link.Piece.size).sum = s := by
  rw [commonPiecesFor_eq]
  rcases Nat.eq_zero_or_pos o with rfl | ho
  · refine ⟨cpiece n s b, [], by simp [hs], rfl, rfl, rfl, rfl, by rw [withAddrs_eq]; simp [cpiece, addrsFrom],
      by simp [cpiece, Link.Piece.size, Link.blank], by simp, ?_, by simp [cpiece, Link.Piece.size, Link.blank]⟩
    intro i q q' _ h'; simp at h'
  · have h0 : ¬ o = 0 := by omega
    by_cases hlt : o < s
    · refine ⟨opiece n o b, [tpiece s o b], by simp [ho, hlt, h0], rfl, rfl,
        by simp [opiece, Link.Piece.labels, Link.blank], rfl, by rw [withAddrs_eq]; simp [opiece, addrsFrom],
        by simp [opiece, Link.Piece.size, Link.blank, h0], by simp [tpiece, Link.Piece.labels, Link.blank], ?_,
        by simp [opiece, tpiece, Link.Piece.size, Link.blank]; omega⟩
      intro i q q' h h'
      rcases i with _ | i
      · simp only [List.getElem?_cons_zero, Option.some.injEq, List.getElem?_cons_succ] at h h'
        subst h h'
        simp [opiece, tpiece, Link.Piece.hi, Link.Piece.size, Link.blank]
      · simp at h'
    · have hoe : o = s := by omega
      subst hoe
      refine ⟨opiece n o b, [], by simp [ho], rfl, rfl,
        by simp [opiece, Link.Piece.labels, Link.blank], rfl, by rw [withAddrs_eq]; simp [opiece, addrsFrom],
        by simp [opiece, Link.Piece.size, Link.blank, h0], by simp, ?_,
        by simp [opiece, Link.Piece.size, Link.blank]⟩
      intro i q q' _ h'; simp at h'

theorem mem_addrsFrom : ∀ {b : Nat} {ds : List Link.SDir} {a : Nat} {d : Link.SDir}, (a, d) ∈ addrsFrom b ds →
    ∃ pre post, ds = pre ++ d :: post ∧ a = b + Proof.Emit.sizeOf pre
  | _, [], _, _, h => by simp [addrsFrom] at h
  | b, e :: es, a, d, h => by
    simp only [addrsFrom, List.mem_cons, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩ | h
    · exact ⟨[], es, rfl, by simp [Proof.Emit.sizeOf]⟩
    · obtain ⟨pre, post, rfl, rfl⟩ := mem_addrsFrom h
      exact ⟨e :: pre, post, rfl, by simp only [sizeOf_cons]; omega⟩

theorem addrsFrom_map (f : Link.SDir → Link.SDir) (hf : ∀ d, (f d).size = d.size) :
    ∀ (b : Nat) (ds : List Link.SDir), addrsFrom b (ds.map f) = (addrsFrom b ds).map fun x => (x.1, f x.2)
  | _, [] => rfl
  | b, d :: ds => by simp only [List.map_cons, addrsFrom, hf, addrsFrom_map f hf _ ds]

/-- A label kept by erasure retains its address. -/
theorem labelAt_eraseWith {cs : List Link.Component} {i : Nat} {p : Link.Piece} {c : Link.Component} {n : Label}
    {a : Nat} (h : LabelAt p n a) (hk : ErasedW cs i c n = false) : LabelAt (Link.eraseWith cs i p c) n a := by
  obtain ⟨sz, h⟩ := h
  refine ⟨sz, ?_⟩
  rw [withAddrs_eq] at h ⊢
  show (a, _) ∈ addrsFrom p.base (p.dirs.map _)
  rw [addrsFrom_map _ (fun d => by split <;> (try split) <;> rfl)]
  refine List.mem_map.mpr ⟨_, h, ?_⟩
  unfold ErasedW at hk
  simp [hk]


theorem labelAt_mem {p : Link.Piece} {n : Label} {a : Nat} (h : LabelAt p n a) : n ∈ p.labels := by
  obtain ⟨sz, h⟩ := h
  rw [withAddrs_eq] at h
  obtain ⟨pre, post, hd, -⟩ := mem_addrsFrom h
  unfold Link.Piece.labels
  rw [hd, List.filterMap_append, List.filterMap_cons]
  simp

theorem labelAt_zero {p : Link.Piece} {n : Label} {a : Nat} (h : LabelAt p n a)
    (hz : ∀ d ∈ p.dirs, ∀ l, d.directive = .label l → d.size = 0) :
    (a, (⟨.label n, 0⟩ : Link.SDir)) ∈ p.withAddrs := by
  obtain ⟨sz, h⟩ := h
  have hm := h
  rw [withAddrs_eq] at hm
  obtain ⟨pre, post, hd, -⟩ := mem_addrsFrom hm
  have := hz (⟨.label n, sz⟩ : Link.SDir) (by rw [hd]; simp) n rfl
  simp only at this
  rw [this] at h; exact h

/-- **Our modifiable objects are after the `.rodata` hull.** -/
theorem writable_after (hO : OursOk units ours) (hF : ForeignFor units foreign commons envRet prof)
    (hP : PlacedW commons (ours ++ foreign))
    (L : Link.Linked) (hp : L.pieces = Link.sortBy (·.base) (placedPiecesW commons (ours ++ foreign)))
    (hwf : L.wfErrors = []) {c : Link.Component} (hc : c ∈ ours) {x : Label × Nat} (hx : x ∈ c.writable)
    {a : Int64} (ha : L.addr x.1 = some a) : (L.hull .rodata).2 ≤ a.toBitVec.toNat := by
  have hmem : ∀ {q}, q ∈ placedPiecesW commons (ours ++ foreign) → q ∈ L.pieces := fun hq => by
    rw [hp, mem_sortBy]; exact hq
  have hSA : L.pieces.Pairwise Sep := by
    have hap : (placedPiecesW commons (ours ++ foreign)).Pairwise Apart := by
      rw [pairwise_apart_iff, placed_keys, ← pairwise_apart_iff]; exact hP.apart
    exact hp ▸ sortBy_sep _ hap
  have hlab : ∀ {p : Link.Piece} {l : Label}, l ∈ p.labels → ∃ d ∈ p.dirs, d.directive = .label l := by
    intro p l h
    unfold Link.Piece.labels at h
    obtain ⟨d, hd, hdl⟩ := List.mem_filterMap.mp h
    refine ⟨d, hd, ?_⟩
    split at hdl
    · rename_i l' h'; cases hdl; exact h'
    · cases hdl
  rcases hO.writable c hc x hx with ⟨c', hc'm, p, hp', hk, hl⟩ | hw | ⟨⟨c₀, hc₀, d₀, hd₀, a₀, hn₀, -⟩, hreg, sz, al, hnk⟩
  · obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hc'm
    have hq := mem_placed_comp (commons := commons) (ours_idx (foreign := foreign) hi) hp'
    rw [eraseWith_ours hO hF hi] at hq
    obtain ⟨d, hd, hdl⟩ := hlab hl
    have hd0 := hO.labelSize c' hc'm p hp' d hd _ hdl
    have : d = ⟨.label x.1, 0⟩ := by cases d; simp_all
    exact after_of_piece hwf hSA (hmem hq) hk (q := { p with foreign := false }) (this ▸ hd) ha
  · have hfs := foreign_of_writable hw
    have hnd := not_defined_of_foreign hfs
    obtain ⟨c₀, hc₀, d₀, hd₀, hn₀⟩ := hF.defines _ hfs
    obtain ⟨j₀, hj₀⟩ := List.mem_iff_getElem?.mp hc₀
    obtain ⟨r, hr⟩ := res_isSome hO hF (foreign_idx hj₀) hd₀
    rw [hn₀] at hr
    cases r with
    | regular y =>
      obtain ⟨j, fc, d, hfc, hy, hd, hdn, hdr, -, hl, hkeep, -⟩ := foreign_provider hO hF (notOursReg_of hO hnd) hr
      obtain ⟨p, hp', hlp⟩ := List.mem_flatMap.mp hl
      have hk := hF.writable j fc hfc p hp' x.1 hlp hkeep hw
      have hq := mem_placed_comp (commons := commons) (foreign_idx (ours := ours) hfc) hp'
      obtain ⟨dd, hdd, hddl⟩ := hlab hlp
      have hdd' : dd = ⟨.label x.1, 0⟩ := by
        rcases hF.opaqueDirs fc (List.mem_of_getElem? hfc) p hp' dd hdd with ⟨l', rfl⟩ | hb
        · simp_all
        · rw [hb] at hddl; cases hddl
      have hdq : (⟨.label x.1, 0⟩ : Link.SDir) ∈ (Link.eraseWith (ours ++ foreign) (ours.length + j) p fc).dirs := by
        unfold Link.eraseWith
        refine List.mem_map.mpr ⟨_, hdd'.symm ▸ hdd, ?_⟩
        dsimp only
        have : ErasedW (ours ++ foreign) (ours.length + j) fc x.1 = false := by
          have := keeps_foreign hO hF hfc x.1
          rw [hkeep] at this; simpa using this
        unfold ErasedW at this
        rw [this]; rfl
      exact after_of_piece hwf hSA (hmem hq) hk hdq ha
    | commonStorage s al =>
      obtain ⟨b, -, -, -, hs, -, hos, hcp⟩ := common_piece hO hF hP hr
      obtain ⟨p, ps, he, hk, -, -, hd, -⟩ := commonPiecesFor_shape (n := x.1) (b := b) hs hos
      have hq : p ∈ placedPiecesW commons (ours ++ foreign) :=
        List.mem_append_right _ (hcp.subset (by rw [he]; exact List.mem_cons_self))
      exact after_of_piece hwf hSA (hmem hq) (.inr hk) (List.mem_of_mem_head? hd) ha
  · -- only a common request of ours: a foreign object or the common storage
    have hdn : x.1 ∈ definedNames units := hn₀ ▸ hO.defDefined c₀ hc₀ d₀ hd₀
    obtain ⟨i₀, hi₀⟩ := List.mem_iff_getElem?.mp hc₀
    obtain ⟨r, hr⟩ := res_isSome hO hF (ours_idx hi₀) hd₀
    rw [hn₀] at hr
    have hpf := hF.providerFits x.1 (interface_of_defined hdn)
    unfold ProviderFor at hpf
    rw [← res_eq hO, hr] at hpf
    cases r with
    | regular y =>
      obtain ⟨j, fc, d, hfc, hy, -, -, -, -, -, hkeep, -⟩ := foreign_provider hO hF hreg hr
      have hyl : units.length ≤ y.comp := by rw [hy, hO.len]; omega
      obtain ⟨k, d', c', p, a', hnk', -, hc', hp, hla, hfit'⟩ := hpf hyl
      have hcj : y.comp - units.length = j := by rw [hy, hO.len]; omega
      rw [hcj, hfc] at hc'
      cases hc'
      obtain rfl := Option.some.inj (hnk'.symm.trans hnk)
      have hk : p.kind = .data ∨ p.kind = .bss := by
        rcases hfit'.2.2.2.2.2 with h | h | ⟨h, -⟩
        · exact .inl h
        · exact .inr h
        · cases h
      have hE : ErasedW (ours ++ foreign) (ours.length + j) fc x.1 = false := by
        have := keeps_foreign hO hF hfc x.1; rw [hkeep] at this; simpa using this
      have hq := mem_placed_comp (commons := commons) (foreign_idx (ours := ours) hfc) hp
      have hz : (a', (⟨.label x.1, 0⟩ : Link.SDir)) ∈ (Link.eraseWith (ours ++ foreign) (ours.length + j) p fc).withAddrs := by
        refine labelAt_zero (labelAt_eraseWith hla hE) fun dd hdd l hdl => ?_
        rcases mem_eraseWith_dirs hdd with hdd | ⟨hb, -⟩
        · rcases hF.opaqueDirs fc (List.mem_of_getElem? hfc) p hp dd hdd with ⟨l', rfl⟩ | hb
          · rfl
          · rw [hb] at hdl; cases hdl
        · rw [hb] at hdl; cases hdl
      rw [withAddrs_eq] at hz
      obtain ⟨pre, post, hds, -⟩ := mem_addrsFrom hz
      exact after_of_piece hwf hSA (hmem hq) hk (by rw [hds]; simp) ha
    | commonStorage s al' =>
      obtain ⟨b, -, -, -, hs, -, hos, hcp⟩ := common_piece hO hF hP hr
      obtain ⟨p, ps, he, hk, -, -, hd, -⟩ := commonPiecesFor_shape (n := x.1) (b := b) hs hos
      have hq : p ∈ placedPiecesW commons (ours ++ foreign) :=
        List.mem_append_right _ (hcp.subset (by rw [he]; exact List.mem_cons_self))
      exact after_of_piece hwf hSA (hmem hq) (.inr hk) (List.mem_of_mem_head? hd) ha

theorem dupLabels_count {ls : List Label} {l : Label} (h : l ∈ Link.dupLabels ls) : 2 ≤ ls.count l := by
  unfold Link.dupLabels at h
  obtain ⟨⟨l', i⟩, hm, rfl⟩ := List.mem_map.mp h
  obtain ⟨hz, ht⟩ := List.mem_filter.mp hm
  have hget := List.mem_zipIdx_iff_getElem?.mp hz
  simp only at hget ht
  have hi : i < ls.length := (List.getElem?_eq_some_iff.mp hget).1
  have hl : ls[i] = l' := (List.getElem?_eq_some_iff.mp hget).2
  have hc : ls.count l' = (ls.take i).count l' + (ls.drop i).count l' := by
    rw [← List.count_append, List.take_append_drop]
  have hd : ls.drop i = l' :: ls.drop (i + 1) := by rw [List.drop_eq_getElem_cons hi, hl]
  rw [hc, hd, List.count_cons_self]
  have : 0 < (ls.take i).count l' := List.count_pos_iff.mpr (by simpa using ht)
  omega

theorem externs_le (hO : OursOk units ours) (hF : ForeignFor units foreign commons envRet prof) :
    ∀ x ∈ (LinkWithFacts.linkWithL0 commons (ours ++ foreign) envRet prof).externs, x.2 ≤ 6 := by
  intro x hx
  simp only [LinkWithFacts.linkWithL0] at hx
  obtain ⟨⟨f, d⟩, hy, hx⟩ := List.mem_filterMap.mp hx
  obtain ⟨l, -, hy⟩ := List.mem_filterMap.mp hy
  obtain ⟨⟨y, d'⟩, hw, he⟩ := Option.map_eq_some_iff.mp hy
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  split at hx
  · rename_i hfl
    obtain ⟨n, hn, rfl⟩ := Option.map_eq_some_iff.mp hx
    simp only [Bool.and_eq_true] at hfl
    by_cases hdn : OursReg ours l
    · obtain ⟨c, hc, dd, hdd, rfl, hr⟩ := hdn
      obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hc
      obtain ⟨x', hx', -, -, hw'⟩ := ours_res hO hF hi hdd hr
      rw [hw'] at hw
      simp only [Option.some.injEq, Prod.mk.injEq] at hw
      obtain ⟨rfl, rfl⟩ := hw
      rw [hx', ours_idx hi] at hfl
      simp [hO.notForeign c hc] at hfl
    · obtain ⟨hfw, -⟩ := winningDef_foreign hO hdn hw
      exact hF.arity l y d' hfw hfl.2 n hn
  · cases hx

/-- **The link succeeds** on our components and foreign ones fit for the
units, placed apart, with bases for the common allocations. -/
theorem link_ok (hO : OursOk units ours) (hF : ForeignFor units foreign commons envRet prof)
    (hP : PlacedW commons (ours ++ foreign)) :
    Link.linkWith commons (ours ++ foreign) envRet prof =
      .ok (LinkWithFacts.linkWithL commons (ours ++ foreign) envRet prof) := by
  have hbad : Link.badCommons (ours ++ foreign) = [] := by
    unfold Link.badCommons
    rw [List.flatMap_eq_nil_iff]; intro c hc
    rw [List.map_eq_nil_iff, List.filter_eq_nil_iff]; intro d hd
    rcases List.mem_append.mp hc with h | h
    · cases hdf : d.form with
      | regular => simp [Link.SymDef.commonValid, hdf]
      | common al => simp [hO.commonOk c h d hd al hdf]
    · simp [hF.commonValid c h d hd]
  have hpL : (LinkWithFacts.linkWithL0 commons (ours ++ foreign) envRet prof).pieces =
      Link.sortBy (·.base) (placedPiecesW commons (ours ++ foreign)) := placedW_fst _
  have hwf := wf_of hO hF hP _ hpL (externs_le hO hF)
  have herrs : LinkWithFacts.linkWithErrs commons (ours ++ foreign) envRet prof = [] := by
    unfold LinkWithFacts.linkWithErrs
    simp only [List.append_eq_nil_iff]
    refine ⟨⟨⟨⟨⟨⟨⟨⟨?multi, ?undef⟩, ?notLabel⟩, ?two⟩, ?base⟩, ?noArity⟩, hwf⟩, ?env⟩, ?ro⟩
    case multi =>
      unfold LinkWithFacts.multiErrsW
      apply List.filterMap_eq_nil_iff.mpr
      intro l _
      rw [if_pos (by rw [defsOf_strong_len]; exact strong_le hO hF l)]
    case undef =>
      unfold LinkWithFacts.undefErrsW
      apply List.flatMap_eq_nil_iff.mpr
      intro ⟨c, i⟩ hci
      have hc : (ours ++ foreign)[i]? = some c := by simpa using List.mem_zipIdx_iff_getElem?.mp hci
      dsimp only
      split
      · rfl
      · rename_i hfor
        rcases idx_cases hF hc with ⟨-, hc'⟩ | ⟨-, -, hf⟩
        · apply List.map_eq_nil_iff.mpr
          apply List.filter_eq_nil_iff.mpr
          intro l hl
          have hl := List.mem_eraseDups.mp hl
          obtain ⟨hm, hnl⟩ := List.mem_filter.mp hl
          have hnl : l ∉ c.labels := by simpa using hnl
          have hne : Link.defsOf (ours ++ foreign) l ≠ [] := by
            rcases hO.mentions c (List.mem_of_getElem? hc') l hm with h | h | h
            · exact absurd h hnl
            · obtain ⟨c', hc'', d, hd, rfl⟩ := hO.definedHas _ h
              obtain ⟨i', hi'⟩ := List.mem_iff_getElem?.mp hc''
              exact List.ne_nil_of_mem (mem_defsOf.mpr ⟨c', ours_idx (foreign := foreign) hi', hd, rfl⟩)
            · obtain ⟨c', hc'', d, hd, rfl⟩ := hF.defines l h
              obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hc''
              exact List.ne_nil_of_mem (mem_defsOf.mpr ⟨c', foreign_idx (ours := ours) hj, hd, rfl⟩)
          simpa [List.isEmpty_iff] using hne
        · exact absurd hf hfor
    case notLabel =>
      unfold LinkWithFacts.notLabelErrsW
      apply List.flatMap_eq_nil_iff.mpr
      intro ⟨c, i⟩ hci
      have hc : (ours ++ foreign)[i]? = some c := by simpa using List.mem_zipIdx_iff_getElem?.mp hci
      apply List.map_eq_nil_iff.mpr
      apply List.filter_eq_nil_iff.mpr
      intro d hd
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, not_and, Classical.not_not]
      intro hr
      rcases idx_cases hF hc with ⟨-, hc'⟩ | ⟨-, hc', -⟩
      · exact hO.defLabel c (List.mem_of_getElem? hc') d hd hr
      · exact hF.defLabels c (List.mem_of_getElem? hc') d hd hr
    case two =>
      unfold LinkWithFacts.twoLabelErrs
      apply List.flatMap_eq_nil_iff.mpr
      intro ⟨c, i⟩ hci
      have hc : (ours ++ foreign)[i]? = some c := by simpa using List.mem_zipIdx_iff_getElem?.mp hci
      dsimp only
      split
      · rename_i hf
        apply List.map_eq_nil_iff.mpr
        apply List.filter_eq_nil_iff.mpr
        intro l hl h
        simp only [Bool.and_eq_true] at h
        obtain ⟨e, he, hen⟩ := List.any_eq_true.mp h.1
        have hn : e.name = l := by simp only [Bool.and_eq_true, beq_iff_eq] at hen; exact hen.1
        have hcf : c ∈ foreign := by
          rcases idx_cases hF hc with ⟨-, hc'⟩ | ⟨-, hc', -⟩
          · rw [hO.notForeign c (List.mem_of_getElem? hc')] at hf; cases hf
          · exact List.mem_of_getElem? hc'
        have h1 := hF.oneLabel c hcf e he
        have h2 := dupLabels_count hl
        rw [hn] at h1; omega
      · rfl
    case base =>
      unfold Link.commonBaseErrors
      rw [List.append_eq_nil_iff]
      constructor
      · apply List.filterMap_eq_nil_iff.mpr
        intro ⟨n, s, a⟩ hm
        obtain ⟨b, hb, hba⟩ := hP.bases n s a hm
        dsimp only
        rw [hb]; simp [hba]
      · apply List.filterMap_eq_nil_iff.mpr
        intro n hn
        obtain ⟨e, he, rfl⟩ := List.mem_map.mp (List.mem_eraseDups.mp hn)
        obtain ⟨s, a, hm⟩ := hP.only e he
        have : (Link.commonResolved (ours ++ foreign)).any (·.1 == e.1) = true :=
          List.any_eq_true.mpr ⟨_, hm, by simp⟩
        simp [this]
    case noArity =>
      unfold LinkWithFacts.noArityErrsW
      apply List.filterMap_eq_nil_iff.mpr
      intro l hl
      obtain ⟨c, hcf, hm⟩ := List.mem_flatMap.mp (List.mem_eraseDups.mp hl)
      obtain ⟨hc, hnf⟩ := List.mem_filter.mp hcf
      have hco : c ∈ ours := by
        rcases List.mem_append.mp hc with h | h
        · exact h
        · simp [hF.isForeign c h] at hnf
      split
      · rename_i y d hw
        by_cases hd : OursReg ours l
        · obtain ⟨c', hc', dd, hdd, rfl, hr⟩ := hd
          obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hc'
          obtain ⟨x', hx', -, -, hw'⟩ := ours_res hO hF hi hdd hr
          rw [hw'] at hw
          simp only [Option.some.injEq, Prod.mk.injEq] at hw
          obtain ⟨rfl, rfl⟩ := hw
          rw [hx', ours_idx hi]
          simp [hO.notForeign c' hc']
        · obtain ⟨hfw, j, fc, hfc, -, hdfc, hdn⟩ := winningDef_foreign hO hd hw
          rcases hO.mentions c hco l hm with h | h | h
          · rcases hO.labelsIn c hco l h with hr | ⟨e, he, hen, her⟩
            · exact absurd (hdn ▸ hr) (hF.defsApart fc (List.mem_of_getElem? hfc) d hdfc)
            · exact absurd ⟨c, hco, e, he, hen, her⟩ hd
          · -- a name ours defines by common requests only: the winner is an object
            obtain ⟨c', hc', dd, hdd, hddn⟩ := hO.definedHas _ h
            have hfn : d.func = false := winner_obj hO hF hd hc' hdd hddn hw
            simp [hfn]
          · cases hfunc : d.func
            · simp
            · have := hF.hasArity l h y d hfw hfunc
              simp [Option.isSome_iff_ne_none.mp this]
      · rfl
    case env =>
      unfold LinkWithFacts.envErrsL
      cases prof
      case lib => simp
      obtain ⟨-, j, c, hj, p, hp, hk, hl, hkeep⟩ := hF.envRetLabel rfl
      simp only [show (Link.Profile.exe == Link.Profile.lib) = false from rfl, Bool.false_or]
      rw [ite_eq_left]
      apply List.any_eq_true.mpr
      refine ⟨Link.eraseWith (ours ++ foreign) (ours.length + j) p c, ?_, ?_⟩
      · rw [hpL, mem_sortBy]; exact mem_placed_comp (foreign_idx hj) hp
      · have hE : ErasedW (ours ++ foreign) (ours.length + j) c envRet = false := by
          have := keeps_foreign hO hF hj envRet; rw [hkeep] at this; simpa using this
        simp only [eraseWith_foreign, eraseWith_kind, hk, hF.isForeign c (List.mem_of_getElem? hj), Bool.true_and,
          beq_self_eq_true, decide_eq_true_eq]
        exact mem_eraseWith_labels.mpr ⟨hl, hE⟩
    case ro =>
      unfold Link.Linked.readOnlyObjects
      split
      · rfl
      · apply List.filterMap_eq_nil_iff.mpr
        intro ⟨l, n⟩ hx
        obtain ⟨c, hcf, hxc⟩ := List.mem_flatMap.mp hx
        obtain ⟨hc, hnf⟩ := List.mem_filter.mp hcf
        have hco : c ∈ ours := by
          rcases List.mem_append.mp hc with h | h
          · exact h
          · simp [hF.isForeign c h] at hnf
        dsimp only
        split
        next a ha =>
          rw [ite_eq_left_of_eq_true]
          apply eq_true
          apply List.all_eq_true.mpr
          intro r hr
          apply decide_eq_true
          have h1 := (hulls_sub_hull hwf hr).2.2
          have h2 := writable_after hO hF hP _ hpL hwf hco hxc (x := (l, n)) ha
          exact Or.inr (Nat.le_trans h1 h2)
        next => rfl
  rw [LinkWithFacts.linkWith_eq]
  simp [hbad, herrs]

/-- A function of ours is a regular definition (a common request is an
object, `Link.SymDef.commonValid`). -/
theorem func_regular (hO : OursOk units ours) {c : Link.Component} (hc : c ∈ ours) {d : Link.SymDef}
    (hd : d ∈ c.defs) (hf : d.func = true) : d.form = .regular := by
  cases hdf : d.form with
  | regular => rfl
  | common a =>
    have := hO.commonOk c hc d hd a hdf
    simp [Link.SymDef.commonValid, hdf, hf] at this

/-- **The link exports exactly the functions the units define.** -/
theorem exported_iff (hO : OursOk units ours) (hF : ForeignFor units foreign commons envRet prof) (n : Label) :
    n ∈ (LinkWithFacts.linkWithL commons (ours ++ foreign) envRet prof).exported ↔ n ∈ definedFuns units := by
  show n ∈ (LinkWithFacts.linkWithL0 commons (ours ++ foreign) envRet prof).exported ↔ _
  simp only [LinkWithFacts.linkWithL0, List.mem_filterMap]
  constructor
  · rintro ⟨⟨f, d⟩, hw, hx⟩
    obtain ⟨l, -, hl⟩ := hw
    obtain ⟨⟨y, d'⟩, hwin, he⟩ := Option.map_eq_some_iff.mp hl
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    obtain ⟨-, hy⟩ := winningDef_name hwin
    obtain ⟨c, hc, hd, -⟩ := LinkWithFacts.linkInputs_mem hy
    simp only [hc, Option.map_some, Option.getD_some] at hx
    split at hx
    · rename_i hfl
      cases hx
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hfl
      rcases idx_cases hF hc with ⟨-, hc'⟩ | ⟨-, -, hf⟩
      · exact (hO.funcs _).mp ⟨c, List.mem_of_getElem? hc', d', hd, hfl.2, rfl⟩
      · rw [hf] at hfl; cases hfl.1
    · cases hx
  · intro hn
    obtain ⟨c, hc, d, hd, hfn, rfl⟩ := (hO.funcs n).mpr hn
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hc
    obtain ⟨x, hx, -, -, hw⟩ := ours_res hO hF hi hd (func_regular hO hc hd hfn)
    refine ⟨(false, d), ⟨d.name, List.mem_eraseDups.mpr (List.mem_map.mpr
      ⟨d, List.mem_flatMap.mpr ⟨c, List.mem_append_left _ hc, hd⟩, rfl⟩), ?_⟩, ?_⟩
    · rw [hw]; simp [hx, ours_idx hi, hO.notForeign c hc]
    · simp [hfn]

/-! ### The realisation of the interface names -/

/-- **The address of a label of size zero** in a piece of a well-formed
link. -/
theorem addrNat_of {L : Link.Linked} (hwf : L.wfErrors = []) {q : Link.Piece} (hq : q ∈ L.pieces) {n : Label}
    {a : Nat} (h : (a, (⟨.label n, 0⟩ : Link.SDir)) ∈ q.withAddrs) : Open.addrNat L n = some a := by
  rw [withAddrs_eq] at h
  obtain ⟨pre, post, hd, rfl⟩ := mem_addrsFrom h
  exact labelPlacement hwf q hq pre n post hd

/-- The labels of a well-formed linked program are distinct. -/
theorem wf_labels_nodup' {L : Link.Linked} (h : L.wfErrors = []) : (L.pieces.flatMap Link.Piece.labels).Nodup := by
  unfold Link.Linked.wfErrors at h
  simp only [List.append_eq_nil_iff] at h
  apply nodup_of_dups
  intro x hx hc
  have := h.1.1.1.1.2
  simp only [List.map_eq_nil_iff, List.filter_eq_nil_iff] at this
  exact this x hx hc

theorem int64_ofNat_toNat (A : Int64) : Int64.ofNat A.toBitVec.toNat = A := by
  apply Int64.toBitVec_inj.mp
  simp

/-- **A label of a well-formed link is its symbol's value.** -/
theorem symbolValue_of {L : Link.Linked} (hwf : L.wfErrors = []) {q : Link.Piece} (hq : q ∈ L.pieces) {n : Label}
    {a : Nat} (h : (a, (⟨.label n, 0⟩ : Link.SDir)) ∈ q.withAddrs) : SymbolValue L n a := by
  have ha := addrNat_of hwf hq h
  refine ⟨?_, ?_⟩
  · have hnd := wf_labels_nodup' hwf
    rw [List.Nodup.count hnd, if_pos]
    refine List.mem_flatMap.mpr ⟨q, hq, ?_⟩
    rw [withAddrs_eq] at h
    obtain ⟨pre, post, hd, -⟩ := mem_addrsFrom h
    unfold Link.Piece.labels
    rw [hd, List.filterMap_append, List.filterMap_cons]
    simp
  · unfold Open.addrNat at ha
    obtain ⟨A, hA, he⟩ := Option.map_eq_some_iff.mp ha
    rw [hA, ← he, int64_ofNat_toNat]

/-- The link `link_ok` builds. -/
abbrev linkL (commons : List (Label × Nat)) (cs : List Link.Component) (envRet : Label) (prof : Link.Profile) :
    Link.Linked := LinkWithFacts.linkWithL commons cs envRet prof

theorem linkL_pieces (cs : List Link.Component) :
    (linkL commons cs envRet prof).pieces = Link.sortBy (·.base) (placedPiecesW commons cs) := placedW_fst cs

theorem linkL_wf (hO : OursOk units ours) (hF : ForeignFor units foreign commons envRet prof)
    (hP : PlacedW commons (ours ++ foreign)) : (linkL commons (ours ++ foreign) envRet prof).wfErrors = [] :=
  wf_of hO hF hP _ (linkL_pieces _) (externs_le hO hF)

theorem mem_linkL {cs : List Link.Component} {q : Link.Piece} (h : q ∈ placedPiecesW commons cs) :
    q ∈ (linkL commons cs envRet prof).pieces := by
  rw [linkL_pieces, mem_sortBy]; exact h

/-- A placed piece of a component, with its owner. -/
theorem owner_of {cs : List Link.Component} {i : Nat} {c : Link.Component} (hc : cs[i]? = some c)
    {p : Link.Piece} (hp : p ∈ c.pieces) : ∃ k : Nat, (linkL commons cs envRet prof).pieces[k]? = some (Link.eraseWith cs i p c) ∧
      (linkL commons cs envRet prof).owners[k]? = some (some i) := by
  have hm : (Link.eraseWith cs i p c, some i) ∈ LinkWithFacts.placedW commons cs := by
    unfold LinkWithFacts.placedW
    rw [LinkWithFacts.mem_sortBy]
    exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨(c, i), List.mem_zipIdx_iff_getElem?.mpr (by simpa using hc),
      List.mem_map.mpr ⟨p, hp, rfl⟩⟩)
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hm
  refine ⟨k, ?_, ?_⟩
  · show ((LinkWithFacts.placedW commons cs).map (·.1))[k]? = _
    rw [List.getElem?_map, hk]; rfl
  · show ((LinkWithFacts.placedW commons cs).map (·.2))[k]? = _
    rw [List.getElem?_map, hk]; rfl

/-- **What totality asks of our components' definitions**: each regular
one fits its need at a label of one of its component's pieces (a common
request has no label of its own; its storage is the link's, `realise`),
and two objects of one piece lie apart. -/
structure OursFit (units : List (Opts × LeanCFrontend.Ast.Program)) (ours : List Link.Component) : Prop where
  fit : ∀ c ∈ ours, ∀ d ∈ c.defs, d.form = .regular → ∃ p ∈ c.pieces, ∃ a k, LabelAt p d.name a ∧ need units d.name = some k ∧
    ProviderFits k d p a
  apart : ∀ c ∈ ours, ∀ p ∈ c.pieces, ∀ d ∈ c.defs, ∀ d' ∈ c.defs, d.name ≠ d'.name → ∀ a a' sz al w sz' al' w',
    LabelAt p d.name a → LabelAt p d'.name a' → need units d.name = some (.storage sz al w) →
    need units d'.name = some (.storage sz' al' w') → a + sz ≤ a' ∨ a' + sz' ≤ a

theorem providerFits_with {k : Need} {d : Link.SymDef} {p : Link.Piece} {a : Nat} (b : Bool)
    (h : ProviderFits k d p a) : ProviderFits k d { p with foreign := b } a := by
  cases k <;> exact h

theorem providerFits_storage {k : Need} {d : Link.SymDef} {p : Link.Piece} {a : Nat} (h : ProviderFits k d p a) :
    ∀ sz al w, k = .storage sz al w → p.base ≤ a ∧ a + sz ≤ p.hi := by
  intro sz al w hk
  subst hk
  obtain ⟨-, -, h1, h2, h3, -⟩ := h
  exact ⟨h2, by omega⟩

/-- How an interface name is provided: by one of our pieces, a foreign
piece at a label the link keeps, or a common allocation's piece. -/
inductive Prov (units : List (Opts × LeanCFrontend.Ast.Program)) (ours foreign : List Link.Component) (n : Label)
    (a : Nat) (P : Link.Piece) : Prop where
  | ours (c : Link.Component) (hc : c ∈ ours) (hP : P ∈ c.pieces) (d : Link.SymDef) (hd : d ∈ c.defs)
      (hdn : d.name = n) (hla : LabelAt P n a)
  | foreign (h : ForeignAt units foreign n a) (hd : ¬ OursReg ours n) (hr : ¬ Reserved units n)
      (hl : n ∈ P.labels)
  | common (hl : P.labels = [n])

theorem eq_of_label {l : List Link.Piece} (hnd : (l.flatMap Link.Piece.labels).Nodup) {p q : Link.Piece}
    (hp : p ∈ l) (hq : q ∈ l) {n : Label} (hnp : n ∈ p.labels) (hnq : n ∈ q.labels) : p = q := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hq
  have := idx_eq_of_nodup hnd (List.getElem?_eq_getElem hi) (List.getElem?_eq_getElem hj) hnp hnq
  subst this; rfl


theorem iface_cases {units : List (Opts × LeanCFrontend.Ast.Program)} {n : Label} (hn : n ∈ interfaceNames units) :
    n ∈ definedNames units ∨ n ∈ foreignSyms units := by
  unfold interfaceNames at hn
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hn
  obtain ⟨hs, hu⟩ := List.mem_filter.mp hs
  have hu : s.unit = none := by simpa using hu
  by_cases h : (srcOf LeanCFrontend.Target.x86_64_linux units).objDefs s = [] ∧
      (srcOf LeanCFrontend.Target.x86_64_linux units).funDefs s = []
  · exact .inr (mem_foreignSyms.mpr ⟨s, hs, hu, rfl, h.1, h.2⟩)
  · exact .inl (mem_definedNames.mpr ⟨s, hs, hu, rfl, by
      by_cases h1 : (srcOf LeanCFrontend.Target.x86_64_linux units).objDefs s = []
      · exact .inr fun h2 => h ⟨h1, h2⟩
      · exact .inl h1⟩)

/-- Our extent of a common allocation is empty when ours requests none. -/
theorem ourCommonSize_eq_zero (hF : ∀ c ∈ foreign, c.foreign = true) {n : Label}
    (h : ¬ ∃ c ∈ ours, ∃ d ∈ c.defs, d.name = n ∧ ∃ a, d.form = .common a) :
    Link.ourCommonSize (ours ++ foreign) n = 0 := by
  unfold Link.ourCommonSize
  refine Nat.le_zero.mp (ourFold_ub n _ 0 (Nat.le_refl _) fun d hd hn hr => ?_)
  obtain ⟨c, hc, hd⟩ := List.mem_flatMap.mp hd
  obtain ⟨hc, hnf⟩ := List.mem_filter.mp hc
  rcases List.mem_append.mp hc with hc | hc
  · cases hf : d.form with
    | regular => exact absurd hf hr
    | common a => exact absurd ⟨c, hc, d, hd, hn, a, hf⟩ h
  · simp [hF c hc] at hnf

/-- **Every interface name is realised.** -/
theorem realise (hO : OursOk units ours) (hfit : OursFit units ours)
    (hF : ForeignFor units foreign commons envRet prof) (hP : PlacedW commons (ours ++ foreign))
    {n : Label} (hn : n ∈ interfaceNames units) :
    ∃ k r a, need units n = some k ∧
      Link.expectedResolution (inputContributions units foreign) n = some r ∧
      (linkL commons (ours ++ foreign) envRet prof).resolution n = some r ∧
      RealizesStorageOrCode (linkL commons (ours ++ foreign) envRet prof) n k r a ∧
      SymbolValue (linkL commons (ours ++ foreign) envRet prof) n a ∧
      Open.addrNat (linkL commons (ours ++ foreign) envRet prof) n = some a ∧
      ∃ P ∈ (ours ++ foreign).flatMap (·.pieces) ++ commonPiecesOf commons (ours ++ foreign),
        (∀ sz al w, k = .storage sz al w → P.base ≤ a ∧ a + sz ≤ P.hi) ∧ Prov units ours foreign n a P := by
  have hwf := linkL_wf hO hF hP
  have hres : ∀ r, Link.expectedResolution (Link.linkContributions (ours ++ foreign)) n = some r →
      (linkL commons (ours ++ foreign) envRet prof).resolution n = some r := by
    intro r h; rw [Link.Linked.resolution]; exact h
  by_cases hreg : OursReg ours n
  · -- one of our regular definitions
    obtain ⟨c, hc, d, hdc, rfl, hdr⟩ := hreg
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hc
    obtain ⟨x, hx, -, hr, hw⟩ := ours_res hO hF hi hdc hdr
    obtain ⟨p, hp, a, k, hla, hnk, hpf⟩ := hfit.fit c hc d hdc hdr
    obtain ⟨idx, hpi, hoi⟩ := owner_of (commons := commons) (envRet := envRet) (prof := prof) (ours_idx (foreign := foreign) hi) hp
    rw [eraseWith_ours hO hF hi] at hpi
    have hz : (a, (⟨.label d.name, 0⟩ : Link.SDir)) ∈ ({ p with foreign := false } : Link.Piece).withAddrs :=
      labelAt_zero hla (hO.labelSize c hc p hp)
    have hq : ({ p with foreign := false } : Link.Piece) ∈ (linkL commons (ours ++ foreign) envRet prof).pieces :=
      List.mem_of_getElem? hpi
    refine ⟨k, _, a, hnk, (res_eq hO _).symm.trans hr, hres _ hr, ⟨d, hw, idx, _, hpi, by rw [hoi, hx], hla, providerFits_with false hpf⟩,
      symbolValue_of hwf hq hz, addrNat_of hwf hq hz, p,
      List.mem_append_left _ (List.mem_flatMap.mpr ⟨c, List.mem_append_left _ hc, hp⟩), providerFits_storage hpf,
      .ours c hc hp d hdc rfl hla⟩
  -- no regular definition of ours: a foreign provider or common storage
  obtain ⟨r, hr⟩ : ∃ r, Link.expectedResolution (Link.linkContributions (ours ++ foreign)) n = some r := by
    rcases iface_cases hn with hd | hfs
    · obtain ⟨c, hc, d, hdc, rfl⟩ := hO.definedHas _ hd
      obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hc
      exact res_isSome hO hF (ours_idx hi) hdc
    · obtain ⟨c₀, hc₀, d₀, hd₀, hn₀⟩ := hF.defines _ hfs
      obtain ⟨j₀, hj₀⟩ := List.mem_iff_getElem?.mp hc₀
      obtain ⟨r, hr⟩ := res_isSome hO hF (foreign_idx hj₀) hd₀
      exact ⟨r, hn₀ ▸ hr⟩
  have hpf := hF.providerFits n hn
  unfold ProviderFor at hpf
  rw [← res_eq hO, hr] at hpf
  cases r with
  | regular y =>
    obtain ⟨j, fc, d, hfc, hy, hd, hdn, hdr, hfi, hl, hkeep, hwin⟩ := foreign_provider hO hF hreg hr
    have hyl : units.length ≤ y.comp := by rw [hy, hO.len]; omega
    obtain ⟨k, d', c, p, a, hnk, hfw, hc, hp, hla, hfit'⟩ := hpf hyl
    have hcj : y.comp - units.length = j := by rw [hy, hO.len]; omega
    rw [hcj, hfc] at hc
    cases hc
    have hd' : d' = d := by
      rw [(winningDef_foreign hO hreg hwin).1] at hfw
      simp only [Option.some.injEq, Prod.mk.injEq] at hfw; exact hfw.2.symm
    subst hd'
    have hE : ErasedW (ours ++ foreign) (ours.length + j) fc n = false := by
      have := keeps_foreign hO hF hfc n; rw [hkeep] at this; simpa using this
    obtain ⟨idx, hpi, hoi⟩ := owner_of (commons := commons) (envRet := envRet) (prof := prof)
      (foreign_idx (ours := ours) hfc) hp
    have hq := List.mem_of_getElem? hpi
    have hla' := labelAt_eraseWith hla hE
    have hz : (a, (⟨.label n, 0⟩ : Link.SDir)) ∈ (Link.eraseWith (ours ++ foreign) (ours.length + j) p fc).withAddrs := by
      refine labelAt_zero hla' fun dd hdd l hdl => ?_
      rcases mem_eraseWith_dirs hdd with hdd | ⟨hb, -⟩
      · rcases hF.opaqueDirs fc (List.mem_of_getElem? hfc) p hp dd hdd with ⟨l', rfl⟩ | hb
        · rfl
        · rw [hb] at hdl; cases hdl
      · rw [hb] at hdl; cases hdl
    have hfit'' : ProviderFits k d' (Link.eraseWith (ours ++ foreign) (ours.length + j) p fc) a := by
      cases k <;> simp only [ProviderFits, eraseWith_kind, eraseWith_base, eraseWith_hi] <;> exact hfit'
    refine ⟨k, _, a, hnk, (res_eq hO _).symm.trans hr, hres _ hr,
      ⟨d', hwin, idx, _, hpi, by rw [hoi, hy], hla', hfit''⟩, symbolValue_of hwf hq hz, addrNat_of hwf hq hz, p,
      List.mem_append_left _ (List.mem_flatMap.mpr ⟨fc, List.mem_append_right _ (List.mem_of_getElem? hfc), hp⟩),
      providerFits_storage hfit', .foreign ⟨y, fc, p, (res_eq hO _).symm.trans hr, hyl, by rw [hcj]; exact hfc, hp, hla⟩
      hreg (hdn ▸ hF.defsApart fc (List.mem_of_getElem? hfc) d' hd) (labelAt_mem hla)⟩
  | commonStorage s al =>
    obtain ⟨sz, al', w, hnk, hsz, hal'⟩ := hpf
    obtain ⟨b, -, -, hba, hs, -, hos, hcp⟩ := common_piece hO hF hP hr
    obtain ⟨p, ps, he, hk, hb, hpl, -, hz, hps, hpsl, hcont, hsum⟩ := commonPiecesFor_shape (n := n) (b := b) hs hos
    -- the need's extent fits the first piece: our extent covers each of our requests
    have hszp : sz ≤ p.size := by
      rw [hps]
      split
      · exact hsz
      · rename_i h0
        by_cases hex : ∃ c ∈ ours, ∃ d ∈ c.defs, d.name = n ∧ ∃ a, d.form = .common a
        · obtain ⟨c, hc, d, hd, rfl, a, hda⟩ := hex
          obtain ⟨sz', al'', w', hk', hsz'⟩ := hO.commonNeed c hc d hd a hda
          rw [hnk, Option.some.injEq, Need.storage.injEq] at hk'
          obtain ⟨rfl, -, -⟩ := hk'
          exact Nat.le_trans hsz' (le_ourCommonSize (List.mem_append_left foreign hc) (hO.notForeign c hc) hd hda)
        · exact absurd (ourCommonSize_eq_zero hF.isForeign hex) h0
    have hmemc : ∀ q ∈ p :: ps, q ∈ commonPiecesOf commons (ours ++ foreign) := fun q hq =>
      hcp.subset (by rw [he]; exact hq)
    have hq : p ∈ (linkL commons (ours ++ foreign) envRet prof).pieces :=
      mem_linkL (List.mem_append_right _ (hmemc p List.mem_cons_self))
    have hb' : p.base = b := hb
    refine ⟨_, _, b, hnk, (res_eq hO _).symm.trans hr, hres _ hr, ⟨hba, p, ps, ?_, ?_, hb', hpl, ⟨0, hz⟩, hpsl,
      hcont, hsum, ?_, sz, al', w, rfl, hszp, ?_⟩, symbolValue_of hwf hq hz, addrNat_of hwf hq hz, p,
      List.mem_append_right _ (hmemc p List.mem_cons_self), ?_, .common hpl⟩
    · rw [← he]; exact hcp
    · intro q hqm
      refine ⟨mem_linkL (List.mem_append_right _ (hmemc q hqm)), ?_⟩
      have : q ∈ Link.commonPiecesFor n s (Link.ourCommonSize (ours ++ foreign) n) b := by rw [he]; exact hqm
      exact (commonPiecesFor_dirs this).1
    · intro q hq' hnq
      exact eq_of_label (wf_labels_nodup' hwf) hq' hq hnq (by rw [hpl]; exact List.mem_singleton_self n)
    · exact Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (Nat.dvd_of_mod_eq_zero hal') (Nat.dvd_of_mod_eq_zero hba))
    · intro sz' al'' w' hke
      simp only [Need.storage.injEq] at hke
      obtain ⟨rfl, rfl, rfl⟩ := hke
      refine ⟨by rw [hb']; exact Nat.le_refl _, ?_⟩
      show b + sz ≤ p.base + p.size
      omega

theorem pairwise_pair {α : Type} {R : α → α → Prop} :
    ∀ {l : List α}, l.Pairwise R → ∀ {x y : α}, x ∈ l → y ∈ l → x ≠ y → R x y ∨ R y x
  | [], _, _, _, hx, _, _ => absurd hx List.not_mem_nil
  | z :: l, h, x, y, hx, hy, hne => by
    rw [List.pairwise_cons] at h
    rcases List.mem_cons.mp hx with hxz | hx'
    · rcases List.mem_cons.mp hy with hyz | hy'
      · exact absurd (hxz.trans hyz.symm) hne
      · subst hxz; exact .inl (h.1 y hy')
    · rcases List.mem_cons.mp hy with hyz | hy'
      · subst hyz; exact .inr (h.1 x hx')
      · exact pairwise_pair h.2 hx' hy' hne

theorem eq_of_flatMap_nodup {α β : Type} {f : α → List β} :
    ∀ {l : List α}, (l.flatMap f).Nodup → ∀ {a a' : α} {x : β}, a ∈ l → a' ∈ l → x ∈ f a → x ∈ f a' → a = a'
  | [], _, _, _, _, ha, _, _, _ => absurd ha List.not_mem_nil
  | z :: l, h, a, a', x, ha, ha', hx, hx' => by
    rw [List.flatMap_cons, List.nodup_append] at h
    rcases List.mem_cons.mp ha with haz | hal
    · rcases List.mem_cons.mp ha' with ha'z | ha'l
      · exact haz.trans ha'z.symm
      · subst haz; exact absurd rfl (h.2.2 x hx x (List.mem_flatMap.mpr ⟨a', ha'l, hx'⟩))
    · rcases List.mem_cons.mp ha' with ha'z | ha'l
      · subst ha'z; exact absurd rfl (h.2.2 x hx' x (List.mem_flatMap.mpr ⟨a, hal, hx⟩))
      · exact eq_of_flatMap_nodup h.2.1 hal ha'l hx hx'

theorem prov_label {n : Label} {a : Nat} {P : Link.Piece} (h : Prov units ours foreign n a P) : n ∈ P.labels := by
  cases h with
  | ours _ _ _ _ _ _ hla => exact labelAt_mem hla
  | foreign _ _ _ hl => exact hl
  | common hl => rw [hl]; exact List.mem_singleton_self n

theorem prov_common_ne {n m : Label} {a' : Nat} {P : Link.Piece} (hl : P.labels = [n])
    (h : Prov units ours foreign m a' P) (hne : n ≠ m) : False := by
  have := prov_label h; rw [hl, List.mem_singleton] at this; exact hne this.symm

theorem prov_ours_foreign (hO : OursOk units ours) {m : Label} {P : Link.Piece} {c : Link.Component}
    (hc : c ∈ ours) (hP : P ∈ c.pieces) (hd : ¬ OursReg ours m) (hr : ¬ Reserved units m)
    (hl : m ∈ P.labels) : False := by
  rcases hO.labelsIn c hc m (List.mem_flatMap.mpr ⟨P, hP, hl⟩) with h | ⟨d, hdc, hdn, hdr⟩
  · exact hr h
  · exact hd ⟨c, hc, d, hdc, hdn, hdr⟩

/-- **The storage of distinct interface names is apart.** -/
theorem objects_apart (hO : OursOk units ours) (hfit : OursFit units ours)
    (hF : ForeignFor units foreign commons envRet prof) (hP : PlacedW commons (ours ++ foreign)) :
    ObjectsApart (linkL commons (ours ++ foreign) envRet prof) (need units) (interfaceNames units) := by
  intro n hn m hm hne sz al w sz' al' w' a a' hk hk' ha ha'
  obtain ⟨k, -, a₀, hnk, -, -, -, -, ha₀, P, hPm, hext, hprov⟩ := realise hO hfit hF hP hn
  obtain ⟨k', -, a₀', hnk', -, -, -, -, ha₀', Q, hQm, hext', hprov'⟩ := realise hO hfit hF hP hm
  rw [ha, Option.some.injEq] at ha₀
  rw [ha', Option.some.injEq] at ha₀'
  subst ha₀ ha₀'
  rw [hk, Option.some.injEq] at hnk
  rw [hk', Option.some.injEq] at hnk'
  subst hnk hnk'
  obtain ⟨h1, h2⟩ := hext sz al w rfl
  obtain ⟨h1', h2'⟩ := hext' sz' al' w' rfl
  by_cases hfor : ForeignAt units foreign n a ∧ ForeignAt units foreign m a'
  · exact hF.providersApart n hn m hm hne sz al w sz' al' w' a a' hk hk' hfor.1 hfor.2
  by_cases hPQ : P = Q
  · subst hPQ
    cases hprov with
    | common hl => exact (prov_common_ne hl hprov' hne).elim
    | foreign hfa hd hr hl =>
      cases hprov' with
      | common hl' => exact (prov_common_ne hl' (Prov.foreign (ours := ours) hfa hd hr hl) (Ne.symm hne)).elim
      | foreign hfa' => exact (hfor ⟨hfa, hfa'⟩).elim
      | ours c hc hPc => exact (prov_ours_foreign hO hc hPc hd hr hl).elim
    | ours c hc hPc d hd hdn hla =>
      cases hprov' with
      | common hl' => exact (prov_common_ne hl' (Prov.ours (units := units) (foreign := foreign) c hc hPc d hd hdn hla) (Ne.symm hne)).elim
      | foreign _ hd' hr' hl' => exact (prov_ours_foreign hO hc hPc hd' hr' hl').elim
      | ours c' hc' hPc' d' hd' hdn' hla' =>
        have hcc : c = c' := eq_of_flatMap_nodup hO.labelsNodup hc hc'
          (List.mem_flatMap.mpr ⟨P, hPc, labelAt_mem hla⟩) (List.mem_flatMap.mpr ⟨P, hPc', labelAt_mem hla⟩)
        subst hcc hdn hdn'
        exact hfit.apart c hc P hPc d hd d' hd' hne a a' sz al w sz' al' w' hla hla' hk hk'
  · rcases pairwise_pair hP.apart hPm hQm hPQ with h | h
    · by_cases hb : P.base ≤ Q.base
      · have := (h.1 hb).1; omega
      · have := (h.2 (by omega)).1; omega
    · by_cases hb : Q.base ≤ P.base
      · have := (h.1 hb).1; omega
      · have := (h.2 (by omega)).1; omega

/-! ### The common storage of a request of ours (for the start memory) -/

/-- The extent `foldl` of `Link.ourCommonSize` is its start or one of
the folded definitions' sizes. -/
theorem ourFold_attained (n : Label) : ∀ (ds : List Link.SymDef) (m : Nat),
    ds.foldl (fun m d => if d.name == n && d.form != .regular then max m d.size else m) m = m ∨
      ∃ d ∈ ds, d.name = n ∧ d.form ≠ .regular ∧
        ds.foldl (fun m d => if d.name == n && d.form != .regular then max m d.size else m) m = d.size
  | [], _ => .inl rfl
  | e :: ds, m => by
    simp only [List.foldl_cons]
    have key : ∀ m', (m' = m ∨ ∃ d ∈ e :: ds, d.name = n ∧ d.form ≠ .regular ∧ m' = d.size) →
        (ds.foldl (fun m d => if d.name == n && d.form != .regular then max m d.size else m) m' = m ∨
          ∃ d ∈ e :: ds, d.name = n ∧ d.form ≠ .regular ∧
            ds.foldl (fun m d => if d.name == n && d.form != .regular then max m d.size else m) m' = d.size) := by
      intro m' hm'
      rcases ourFold_attained n ds m' with h | ⟨d, hd, hdn, hdf, h⟩
      · rw [h]; exact hm'
      · exact .inr ⟨d, List.mem_cons_of_mem _ hd, hdn, hdf, h⟩
    split
    · rename_i he
      simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at he
      refine key _ ?_
      rcases Nat.le_total m e.size with h | h
      · exact .inr ⟨e, List.mem_cons_self .., he.1, he.2, Nat.max_eq_right h⟩
      · exact .inl (Nat.max_eq_left h)
    · exact key m (.inl rfl)

/-- **Where a common request lives in a successful link when its name
resolves to common storage** (`commonStorage s al`), as the start memory
needs it. This is a fact of any link `L` that `Link.linkWith` gives, not
only one built from totality's premises. The request is a row of a
nonforeign component. The name's address is the allocation's base `b`,
a multiple of the storage's and the request's alignments. The extent of
the nonforeign components (`Link.ourCommonSize`, at least the request's
size and at most `s`) is the size of one of their common requests of the
name. The link has the nonforeign `.bss` piece of that extent at `b`: a
label, then blank (zero) bytes. -/
theorem common_storage_of {cs : List Link.Component} {L : Link.Linked}
    (h : Link.linkWith commons cs envRet prof = .ok L) {i : Nat} {c : Link.Component} (hc : cs[i]? = some c)
    (hf : c.foreign = false) {d : Link.SymDef} (hd : d ∈ c.defs) {a : Nat} (hform : d.form = .common a)
    {s al : Nat} (hr : L.resolution d.name = some (.commonStorage s al)) :
    ∃ b, Open.addrNat L d.name = some b ∧ b % al = 0 ∧ b % a = 0 ∧
      d.size ≤ Link.ourCommonSize cs d.name ∧ Link.ourCommonSize cs d.name ≤ s ∧
      (∃ c' ∈ cs, c'.foreign = false ∧ ∃ d' ∈ c'.defs, ∃ a', d'.name = d.name ∧ d'.form = .common a' ∧
        d'.size = Link.ourCommonSize cs d.name) ∧
      opiece d.name (Link.ourCommonSize cs d.name) b ∈ L.pieces := by
  rcases ourCommon_resolves h hc hf hd hform with
    ⟨-, -, -, x, -, -, -, -, -, -, hx, -⟩ | ⟨s', al', b, -, hres, -, hba, hbal, hle, hos, hpc⟩
  · rw [hr] at hx; cases hx
  rw [hr] at hres
  obtain ⟨rfl, rfl⟩ : s = s' ∧ al = al' := by simpa using hres
  have hwf := LinkWithOut.linkWith_wf h
  obtain ⟨-, -, rfl⟩ := LinkWithFacts.linkWith_ok h
  have hq : opiece d.name (Link.ourCommonSize cs d.name) b ∈
      (linkL commons cs envRet prof).pieces :=
    mem_linkL (List.mem_append_right _ hpc)
  have hz : (b, (⟨.label d.name, 0⟩ : Link.SDir)) ∈ (opiece d.name (Link.ourCommonSize cs d.name) b).withAddrs := by
    rw [withAddrs_eq]; simp [opiece, addrsFrom]
  refine ⟨b, addrNat_of hwf hq hz, hba, hbal, hle, hos, ?_, hq⟩
  -- the extent is the size of one nonforeign request: the request's size is positive
  have hv := Proof.Emit.commonValid_of h (List.mem_of_getElem? hc) hd
  have hpos : 0 < d.size := by
    unfold Link.SymDef.commonValid at hv
    rw [hform] at hv
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hv
    omega
  unfold Link.ourCommonSize at hle ⊢
  rcases ourFold_attained d.name _ 0 with e | ⟨d', hd', hdn, hdf, e⟩
  · rw [e] at hle; omega
  · obtain ⟨c', hc', hd'c⟩ := List.mem_flatMap.mp hd'
    obtain ⟨hc', hnf⟩ := List.mem_filter.mp hc'
    cases hfm : d'.form with
    | regular => exact absurd hfm hdf
    | common a' => exact ⟨c', hc', by simpa using hnf, d', hd'c, a', hdn, hfm, e.symm⟩


/-- **The loaded bytes of our common storage are zero**: in a successful
`linkWith`, a common request of ours whose name resolves to common
storage has an address `b` (`Proof.Emit.symNat`), and the loader's
initial memory (`Link.InitMem`) holds zero at each of the request's
`d.size` bytes, from the nonforeign `.bss` piece that backs it
(`common_storage_of`; a larger foreign request's tail is a separate,
foreign piece). -/
theorem common_zero {cs : List Link.Component} {L : Link.Linked} {mem : Nat → Option (BitVec 8)}
    (h : Link.linkWith commons cs envRet prof = .ok L) (hI : Link.InitMem L mem) {i : Nat} {c : Link.Component}
    (hc : cs[i]? = some c) (hf : c.foreign = false) {d : Link.SymDef} (hd : d ∈ c.defs) {a : Nat}
    (hform : d.form = .common a) {s al : Nat} (hr : L.resolution d.name = some (.commonStorage s al)) :
    ∃ b, Proof.Emit.symNat L d.name = some b ∧ ∀ j, j < d.size → mem (b + j) = some 0 := by
  obtain ⟨b, hb, -, -, hle, -, -, hp⟩ := common_storage_of h hc hf hd hform hr
  refine ⟨b, hb, fun j hj => hI.zero _ hp rfl rfl _ (Nat.le_add_right _ _) ?_⟩
  show b + j < b + Proof.Emit.sizeOf [⟨.label d.name, 0⟩, Link.blank (Link.ourCommonSize cs d.name)]
  simp [Proof.Emit.sizeOf, Link.blank]
  omega
end link

end VerifiedCC.Main.LinkOk
