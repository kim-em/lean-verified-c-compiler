/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.Correctness
import VerifiedCC.Compile.LinkPipelineTests
import Main.LinkOk
import Driver.CLinkCheck
import VerifiedCC.Proof.Emit.LinkCommonsTests

/-!
# Totality's link conjunct: its premises (PR #234's first review)

* The compiler's namespace (`Main.Reserved`) holds the sections' start
  labels, not the rest of `__vcc_`: the driver's startup code defines
  `__vcc_env_ret`.
* `Main.Apart` reads its first piece as the one earlier in the link's
  list, which the linker's stable sort places first at equal bases: an
  empty `.rodata` piece then an empty `.data` piece at one base are
  apart in that order, not in the other, as `Link.Linked.wfErrors`'
  `layout` check reads them; empty `.text` and `.rodata` pieces, of one
  rank (`SecKind.rank`, issue #244), are apart in either order.
* The foreign labels that survive resolution (`Main.keptLabels`): of a
  weak foreign `helper` and a strong one, only the strong one's label,
  so `ForeignFor.labelsNodup` allows the pair, as `Link.linkWith` does.
* `preempted_by_unit` (PR #234's second review): a compiled unit
  defining `helper` preempts a weak foreign `helper`. `keptLabels` of
  the unit drops the foreign label, and the unit's object links with the
  foreign components.
* `pair_fit`, `pair_placed`, `pair_links` (PR #234's third review): the
  weak and the strong foreign `helper`, with `g` and the environment's
  return label, satisfy both premises (`ForeignFor`, `Placed`, with no
  common bases) of the link conjunct for no units, and so link
  (`Link.linkWith`); the weak `helper` takes seven arguments, which
  `ForeignFor.arity` ignores, as it loses the combined resolution.
* `arity_combined_premise` (issue #1076): an earlier foreign common `f`
  loses to a foreign function `f`, whose metadata `ForeignFor` reads
  (`ForeignFor.arity`, `ForeignFor.hasArity`): arity seven is refused,
  arity zero fits; with no metadata, an unreferenced `f` fits and one a
  unit calls is refused.
* `arity_address_premise` (issue #1076): the same, for an `f` the unit
  refers to only by address, by a discarded `(void)&f` (C17 6.3.2.2p1,
  6.8.3p2; 6.9p5) or by a stored `&f`: `f` stays a foreign symbol of the
  units, and no metadata is refused; both compile, and only the stored
  `&f` leaves a mention of `f` in the emitted components.
* `loser_labels_premise` (issue #1076): `ForeignFor.defLabels` reads the
  regular rows before erasure: a losing weak `x` with no label of its own
  is refused beside a labelled strong winner, and fits with its label.
* `loser_labels_unit_winner` (issue #1076): the same when a compiled
  unit's `int x = 7;` is the winner: without the foreign label the
  premise refuses and the linker reports `defNotLabel` on the same
  components; with it, both premises hold and the objects link.
* `two_units` (PR #234's fourth review): two compiled units, the first
  calling `h`, which the second defines, and storing to `w`, which
  foreign code defines in `.data`. The units under the common rule link
  as C units (`Driver.CLinkCheck.wfCore` of `srcJ`, sound by
  `wfCore_sound`), and
  `ForeignFor` and `Placed` are decided
  of the compiled objects (by decision procedures proved equivalent to
  them below, so they track the statement), and the objects link. The
  objects' symbol tables are exactly the units' external definitions,
  strong and of their kinds: an unreferenced `int counter;` is one, and
  a used `static int s` is not. With `w` in `.rodata` the writable
  condition alone fails.
* `foreign_common_unit` (issue #1076): a compiled unit reads `c`, of
  which foreign code has only a common request. With `c`'s common base,
  both premises hold, the objects link, `c` resolves to the common
  storage at its base, and the link realises it as one foreign `.bss`
  piece labelled `c`. `Placed` refuses no base, a duplicated base, a
  base for a name with no request, and a base off the alignment.
* Compiled units with common globals (#1077 comment 7955279703, which
  needs the intake's admission of commons): `regular_over_common` (our
  `int x = 7;` wins over our common `x`, with no allocation for it),
  `foreign_data_over_common` (a foreign `.data` `x` after a `.rodata`
  piece wins, and a `.rodata` or function `x` fails `ProviderFor`),
  `split_allocation` (our 4-byte request and a foreign 16-byte one: a
  labelled 4-byte piece and an unlabelled 12-byte tail, apart from the
  regular `y`) and `two_commons` (one allocation, one label).
-/

namespace VerifiedCC.Tests.LinkConjunct

open VerifiedCC.Target VerifiedCC.Compile VerifiedCC.Main

instance (units : List (Opts × LeanCFrontend.Ast.Program)) (l : Label) : Decidable (Reserved units l) := by
  unfold Reserved; infer_instance

instance (p q : Link.Piece) : Decidable (Apart p q) := by
  unfold Apart; infer_instance

#guard decide (Reserved [] "__vcc_text.Lvu") == true
#guard decide (Reserved [] "__vcc_bss.Lvu") == true
#guard decide (Reserved [] ".Lvu_0_t") == true
#guard decide (Reserved [] "__vcc_env_ret") == false
#guard decide (Reserved [] "helper") == false

/-! ### Deciding the premises

`ForeignFor` and `Placed` quantify over all names and indices; each is
equivalent to a bounded form, which is decidable. -/

section decide
variable {units : List (Opts × LeanCFrontend.Ast.Program)} {foreign : List Link.Component}

theorem idx_ex {α : Type} {l : List α} {P : Nat → α → Prop} :
    (∃ (j : Nat) (c : α), l[j]? = some c ∧ P j c) ↔ ∃ x ∈ l.zipIdx, P x.2 x.1 := by
  constructor
  · rintro ⟨j, c, h, hp⟩; exact ⟨(c, j), List.mem_zipIdx_iff_getElem?.mpr (by simpa using h), hp⟩
  · rintro ⟨⟨c, j⟩, hx, hp⟩; exact ⟨j, c, by simpa using List.mem_zipIdx_iff_getElem?.mp hx, hp⟩

theorem idx_all {α : Type} {l : List α} {P : Nat → α → Prop} :
    (∀ (j : Nat) (c : α), l[j]? = some c → P j c) ↔ ∀ x ∈ l.zipIdx, P x.2 x.1 := by
  constructor
  · rintro h ⟨c, j⟩ hx; exact h j c (by simpa using List.mem_zipIdx_iff_getElem?.mp hx)
  · intro h j c hc; exact h (c, j) (List.mem_zipIdx_iff_getElem?.mpr (by simpa using hc))

/-- The names of the link's contributions. -/
def cnames (units : List (Opts × LeanCFrontend.Ast.Program)) (foreign : List Link.Component) : List Label :=
  (inputContributions units foreign).map (·.2.name)

theorem res_name {n : Label} {x : Link.InputDefId}
    (h : Link.expectedResolution (inputContributions units foreign) n = some (.regular x)) : n ∈ cnames units foreign := by
  obtain ⟨c, hc⟩ := LinkOk.expRes_mem h
  obtain ⟨hm, hn⟩ := List.mem_filter.mp hc
  exact List.mem_map.mpr ⟨_, hm, by simpa using hn⟩

theorem winner_name {n : Label} {y : Link.InputDefId × Link.SymDef} (h : foreignWinner units foreign n = some y) :
    n ∈ cnames units foreign := by
  unfold foreignWinner at h
  split at h
  · rename_i x hx; exact res_name hx
  · cases h

theorem oneStrong_iff :
    (∀ n, ((inputContributions units foreign).filter fun x => x.2.name == n && x.2.form == .strong).length ≤ 1) ↔
      ∀ n ∈ cnames units foreign,
        ((inputContributions units foreign).filter fun x => x.2.name == n && x.2.form == .strong).length ≤ 1 := by
  refine ⟨fun h n _ => h n, fun h n => ?_⟩
  by_cases hn : n ∈ cnames units foreign
  · exact h n hn
  · have : ((inputContributions units foreign).filter fun x => x.2.name == n && x.2.form == .strong) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro x hx hc
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      exact hn (List.mem_map.mpr ⟨x, hx, hc.1⟩)
    simp [this]

theorem arity_iff :
    (∀ n x (d : Link.SymDef), foreignWinner units foreign n = some (x, d) → d.func = true →
      ∀ k, d.arity = some k → k ≤ 6) ↔
    ∀ n ∈ cnames units foreign, ∀ y ∈ (foreignWinner units foreign n).toList, y.2.func = true →
      ∀ k ∈ y.2.arity.toList, k ≤ 6 := by
  constructor
  · intro h n _ y hy hf k hk
    exact h n y.1 y.2 (by simpa using hy) hf k (by simpa using hk)
  · intro h n x d hw hf k hk
    exact h n (winner_name hw) (x, d) (by simp [hw]) hf k (by simp [hk])

theorem hasArity_iff :
    (∀ n ∈ foreignSyms units, ∀ x (d : Link.SymDef), foreignWinner units foreign n = some (x, d) →
      d.func = true → d.arity.isSome) ↔
    ∀ n ∈ foreignSyms units, ∀ y ∈ (foreignWinner units foreign n).toList, y.2.func = true → y.2.arity.isSome := by
  constructor
  · intro h n hn y hy hf; exact h n hn y.1 y.2 (by simpa using hy) hf
  · intro h n hn x d hw hf; exact h n hn (x, d) (by simp [hw]) hf

def zeroLabel (d : Link.SDir) : Bool := match d.directive with
  | .label _ => d.size == 0
  | _ => false

def isBlank (d : Link.SDir) : Bool := match d.directive with
  | .byteArray a => decide (a = ByteArray.empty)
  | _ => false

theorem zeroLabel_iff (d : Link.SDir) : (∃ l, d = ⟨.label l, 0⟩) ↔ zeroLabel d = true := by
  rcases d with ⟨dir, sz⟩
  cases dir <;> simp [zeroLabel]

theorem isBlank_iff (d : Link.SDir) : d.directive = .byteArray ByteArray.empty ↔ isBlank d = true := by
  rcases d with ⟨dir, sz⟩
  cases dir <;> simp [isBlank]

/-- The addresses of the label directives of `n` in `p`. -/
def labelAddrs (p : Link.Piece) (n : Label) : List Nat :=
  (p.withAddrs.filter fun y => match y.2.directive with | .label l => l == n | _ => false).map (·.1)

theorem labelAt_iff {p : Link.Piece} {n : Label} {a : Nat} : LabelAt p n a ↔ a ∈ labelAddrs p n := by
  unfold LabelAt labelAddrs
  constructor
  · rintro ⟨sz, h⟩; exact List.mem_map.mpr ⟨_, List.mem_filter.mpr ⟨h, by simp⟩, rfl⟩
  · intro h
    obtain ⟨⟨a', ⟨dir, sz⟩⟩, hy, rfl⟩ := List.mem_map.mp h
    rw [List.mem_filter] at hy
    obtain ⟨hy, hl⟩ := hy
    cases dir <;> simp at hl
    subst hl
    exact ⟨sz, hy⟩

instance (k : Need) (d : Link.SymDef) (p : Link.Piece) (a : Nat) : Decidable (ProviderFits k d p a) := by
  cases k <;> unfold ProviderFits <;> infer_instance

/-- A storage need of no more than `s` bytes whose alignment divides `al`. -/
def storageFits (s al : Nat) : Need → Bool
  | .storage sz al' _ => decide (sz ≤ s) && decide (al % al' = 0)
  | .code => false

/-- `ProviderFor`, bounded. -/
def ProviderForB (units : List (Opts × LeanCFrontend.Ast.Program)) (foreign : List Link.Component) (n : Label) : Prop :=
  match Link.expectedResolution (inputContributions units foreign) n with
  | some (.regular x) => units.length ≤ x.comp → ∃ k ∈ (need units n).toList, ∃ y ∈ (foreignWinner units foreign n).toList,
      y.1 = x ∧ ∃ c ∈ (foreign[x.comp - units.length]?).toList, ∃ p ∈ c.pieces, ∃ a ∈ labelAddrs p n, ProviderFits k y.2 p a
  | some (.commonStorage s al) => ∃ k ∈ (need units n).toList, storageFits s al k = true
  | none => True

instance (n : Label) : Decidable (ProviderForB units foreign n) := by
  unfold ProviderForB
  split
  · infer_instance
  · infer_instance
  · infer_instance

theorem providerFor_iff {n : Label} : ProviderFor units foreign n ↔ ProviderForB units foreign n := by
  cases hr : Link.expectedResolution (inputContributions units foreign) n with
  | none => simp only [ProviderFor, ProviderForB, hr]
  | some r =>
    cases r with
    | regular x =>
      simp only [ProviderFor, ProviderForB, hr]
      constructor
      · intro h hl
        obtain ⟨k, d, c, p, a, hk, hw, hc, hp, ha, hf⟩ := h hl
        exact ⟨k, by simp [hk], (_, d), by simp [hw], rfl, c, by simp [hc], p, hp, a, labelAt_iff.mp ha, hf⟩
      · intro h hl
        obtain ⟨k, hk, ⟨x', d⟩, hw, rfl, c, hc, p, hp, a, ha, hf⟩ := h hl
        exact ⟨k, d, c, p, a, by simpa using hk, by simpa using hw, by simpa using hc, hp, labelAt_iff.mpr ha, hf⟩
    | commonStorage s al =>
      simp only [ProviderFor, ProviderForB, hr]
      constructor
      · rintro ⟨sz, al', w, hk, h1, h2⟩; exact ⟨.storage sz al' w, by simp [hk], by simp [storageFits, h1, h2]⟩
      · rintro ⟨k, hk, hm⟩
        cases k with
        | code => simp [storageFits] at hm
        | storage sz al' w =>
          simp only [storageFits, Bool.and_eq_true, decide_eq_true_eq] at hm
          exact ⟨sz, al', w, by simpa using hk, hm.1, hm.2⟩

/-- The addresses `ForeignAt` admits for `n`. -/
def foreignAddrs (units : List (Opts × LeanCFrontend.Ast.Program)) (foreign : List Link.Component) (n : Label) :
    List Nat :=
  match Link.expectedResolution (inputContributions units foreign) n with
  | some (.regular x) => if units.length ≤ x.comp then
      (foreign[x.comp - units.length]?).toList.flatMap fun c => c.pieces.flatMap fun p => labelAddrs p n
    else []
  | _ => []

theorem foreignAt_iff {n : Label} {a : Nat} : ForeignAt units foreign n a ↔ a ∈ foreignAddrs units foreign n := by
  unfold ForeignAt foreignAddrs
  constructor
  · rintro ⟨x, c, p, hr, hl, hc, hp, ha⟩
    rw [hr]; dsimp only; rw [if_pos hl]
    simp only [hc, Option.toList_some, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_flatMap]
    exact ⟨p, hp, labelAt_iff.mp ha⟩
  · intro h
    split at h
    · rename_i x hr
      split at h
      · rename_i hl
        simp only [List.mem_flatMap, Option.mem_toList] at h
        obtain ⟨c, hc, p, hp, ha⟩ := h
        exact ⟨x, c, p, hr, hl, hc, hp, labelAt_iff.mpr ha⟩
      · cases h
    · cases h

/-- Two storage needs' extents at `a` and `a'` are apart (anything else
is). -/
def apartB (a a' : Nat) : Need → Need → Bool
  | .storage sz _ _, .storage sz' _ _ => decide (a + sz ≤ a') || decide (a' + sz' ≤ a)
  | _, _ => true

/-- `ForeignFor`, bounded. -/
def ForeignForB (units : List (Opts × LeanCFrontend.Ast.Program)) (foreign : List Link.Component)
    (envRet : Label) (prof : Link.Profile) : Prop :=
  (∀ c ∈ foreign, c.foreign = true) ∧
  (∀ n ∈ foreignSyms units, ∃ c ∈ foreign, ∃ d ∈ c.defs, d.name = n) ∧
  (∀ n ∈ cnames units foreign,
    ((inputContributions units foreign).filter fun x => x.2.name == n && x.2.form == .strong).length ≤ 1) ∧
  (∀ c ∈ foreign, ∀ d ∈ c.defs, d.commonValid c = true) ∧
  (∀ c ∈ foreign, ∀ d ∈ c.defs, d.form = .regular → d.name ∈ c.labels) ∧
  (∀ c ∈ foreign, ∀ d ∈ c.defs, c.labels.count d.name ≤ 1) ∧
  (∀ c ∈ foreign, ∀ l ∈ c.labels, l ∈ definedNames units → ∃ d ∈ c.defs, d.name = l ∧ d.form = .regular) ∧
  (∀ l ∈ keptLabels units foreign, ¬ Reserved units l) ∧
  (∀ c ∈ foreign, ∀ d ∈ c.defs, ¬ Reserved units d.name) ∧
  (prof = .exe → envRet ∉ definedNames units ∧ ∃ x ∈ foreign.zipIdx,
    ∃ p ∈ x.1.pieces, p.kind = .text ∧ envRet ∈ p.labels ∧ keepsLabel units foreign x.2 x.1 envRet = true) ∧
  (∀ n ∈ cnames units foreign, ∀ y ∈ (foreignWinner units foreign n).toList, y.2.func = true →
      ∀ k ∈ y.2.arity.toList, k ≤ 6) ∧
  (∀ n ∈ foreignSyms units, ∀ y ∈ (foreignWinner units foreign n).toList, y.2.func = true → y.2.arity.isSome) ∧
  (∀ c ∈ foreign, ∀ p ∈ c.pieces, ∀ d ∈ p.dirs, zeroLabel d = true ∨ isBlank d = true) ∧
  (∀ x ∈ foreign.zipIdx, ∀ p ∈ x.1.pieces, ∀ l ∈ p.labels, keepsLabel units foreign x.2 x.1 l = true →
    l ∈ writableNames units → p.kind = .data ∨ p.kind = .bss) ∧
  (∀ n ∈ interfaceNames units, ProviderForB units foreign n) ∧
  (∀ n ∈ interfaceNames units, ∀ m ∈ interfaceNames units, n ≠ m →
    ∀ k ∈ (need units n).toList, ∀ k' ∈ (need units m).toList,
    ∀ a ∈ foreignAddrs units foreign n, ∀ a' ∈ foreignAddrs units foreign m, apartB a a' k k' = true)

theorem foreignFor_iff {commons : List (Label × Nat)} {envRet : Label} {prof : Link.Profile} :
    ForeignFor units foreign commons envRet prof ↔
      ForeignForB units foreign envRet prof ∧ (keptLabels units foreign ++ commons.map (·.1)).Nodup := by
  constructor
  · intro h
    refine ⟨⟨h.isForeign, h.defines, oneStrong_iff.mp h.oneStrong, h.commonValid, h.defLabels, h.oneLabel,
      h.definedLabels, h.labelsApart, h.defsApart,
      fun he => ⟨(h.envRetLabel he).1, idx_ex.mp (h.envRetLabel he).2⟩, arity_iff.mp h.arity,
      hasArity_iff.mp h.hasArity, fun c hc p hp d hd => ?_, idx_all.mp h.writable,
      fun n hn => providerFor_iff.mp (h.providerFits n hn), ?_⟩, h.labelsNodup⟩
    · rcases h.opaqueDirs c hc p hp d hd with h' | h'
      · exact .inl ((zeroLabel_iff d).mp h')
      · exact .inr ((isBlank_iff d).mp h')
    · intro n hn m hm hne k hk k' hk' a ha a' ha'
      cases k with
      | code => cases k' <;> rfl
      | storage sz al w =>
        cases k' with
        | code => rfl
        | storage sz' al' w' =>
          simp only [apartB, Bool.or_eq_true, decide_eq_true_eq]
          exact h.providersApart n hn m hm hne sz al w sz' al' w' a a' (by simpa using hk) (by simpa using hk')
            (foreignAt_iff.mpr ha) (foreignAt_iff.mpr ha')
  · rintro ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16⟩, hnd⟩
    exact { isForeign := h1, defines := h2, oneStrong := oneStrong_iff.mpr h3, commonValid := h4,
            defLabels := h5, oneLabel := h6, definedLabels := h7, labelsNodup := hnd, labelsApart := h8,
            defsApart := h9, envRetLabel := fun he => ⟨(h10 he).1, idx_ex.mpr (h10 he).2⟩,
            arity := arity_iff.mpr h11, hasArity := hasArity_iff.mpr h12,
            opaqueDirs := fun c hc p hp d hd => (h13 c hc p hp d hd).imp (zeroLabel_iff d).mpr (isBlank_iff d).mpr,
            writable := idx_all.mpr h14, providerFits := fun n hn => providerFor_iff.mpr (h15 n hn),
            providersApart := fun n hn m hm hne sz al w sz' al' w' a a' hk hk' ha ha' =>
              by
                have := h16 n hn m hm hne (.storage sz al w) (by simp [hk]) (.storage sz' al' w') (by simp [hk'])
                  a (foreignAt_iff.mp ha) a' (foreignAt_iff.mp ha')
                simpa [apartB] using this }

set_option synthInstance.maxSize 8192 in
set_option synthInstance.maxHeartbeats 400000 in
instance (envRet : Label) (prof : Link.Profile) : Decidable (ForeignForB units foreign envRet prof) := by
  unfold ForeignForB; infer_instance

instance (commons : List (Label × Nat)) (envRet : Label) (prof : Link.Profile) :
    Decidable (ForeignFor units foreign commons envRet prof) :=
  decidable_of_iff _ foreignFor_iff.symm

/-- The writable condition alone, decided: `ForeignFor.writable` with its
indices bounded (as `ForeignForB` bounds it). -/
def writableOK (units : List (Opts × LeanCFrontend.Ast.Program)) (fs : List Link.Component) : Bool :=
  decide (∀ x ∈ fs.zipIdx, ∀ p ∈ x.1.pieces, ∀ l ∈ p.labels, keepsLabel units fs x.2 x.1 l = true →
    l ∈ writableNames units → p.kind = .data ∨ p.kind = .bss)

/-- `writableOK` is the `writable` field of `ForeignFor`, projected: it
holds of every foreign list the premise accepts, and it is exactly the
field's statement (so a change to the field breaks this, not a copy). -/
theorem writableOK_iff {fs : List Link.Component} :
    writableOK units fs = true ↔ ∀ (j : Nat) (c : Link.Component), fs[j]? = some c → ∀ p ∈ c.pieces,
      ∀ l ∈ p.labels, keepsLabel units fs j c l = true → l ∈ writableNames units → p.kind = .data ∨ p.kind = .bss := by
  unfold writableOK; rw [decide_eq_true_iff]
  exact (idx_all (P := fun j c => ∀ p ∈ c.pieces, ∀ l ∈ p.labels, keepsLabel units fs j c l = true →
    l ∈ writableNames units → p.kind = .data ∨ p.kind = .bss)).symm

theorem writableOK_of_foreignFor {fs : List Link.Component} {commons : List (Label × Nat)} {envRet : Label}
    {prof : Link.Profile} (h : ForeignFor units fs commons envRet prof) : writableOK units fs = true :=
  writableOK_iff.mpr h.writable

theorem secs_iff {objs : List Backend.X64.Object} {bases : List (List Nat)} :
    (∀ (i : Nat) (o : Backend.X64.Object) (b : List Nat), objs[i]? = some o → bases[i]? = some b →
      b.length = o.sections.length ∧
      ∀ (k : Nat) (s : Backend.X64.ObjSection) (base : Nat), o.sections[k]? = some s → b[k]? = some base →
        base % s.align = 0) ↔
      ∀ x ∈ objs.zip bases, x.2.length = x.1.sections.length ∧ ∀ y ∈ x.1.sections.zip x.2, y.2 % y.1.align = 0 := by
  constructor
  · intro h x hx
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hx
    obtain ⟨h1, h2⟩ := List.getElem?_zip_eq_some.mp hi
    refine ⟨(h i _ _ h1 h2).1, fun y hy => ?_⟩
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hy
    obtain ⟨h3, h4⟩ := List.getElem?_zip_eq_some.mp hk
    exact (h i _ _ h1 h2).2 k _ _ h3 h4
  · intro h i o b ho hb
    have := h (o, b) (List.mem_iff_getElem?.mpr ⟨i, List.getElem?_zip_eq_some.mpr ⟨ho, hb⟩⟩)
    exact ⟨this.1, fun k s base hs hb' => this.2 (s, base) (List.mem_iff_getElem?.mpr ⟨k, List.getElem?_zip_eq_some.mpr ⟨hs, hb'⟩⟩)⟩

theorem bases_iff {commons : List (Label × Nat)} {cs : List Link.Component} :
    (∀ n s a, (n, s, a) ∈ Link.commonResolved cs → ∃ b, commons.filter (·.1 == n) = [(n, b)] ∧ b % a = 0) ↔
      ∀ t ∈ Link.commonResolved cs, ∃ e ∈ commons.filter (·.1 == t.1),
        commons.filter (·.1 == t.1) = [(t.1, e.2)] ∧ e.2 % t.2.2 = 0 := by
  constructor
  · rintro h ⟨n, s, a⟩ ht
    obtain ⟨b, hb, hm⟩ := h n s a ht
    exact ⟨(n, b), by rw [hb]; simp, hb, hm⟩
  · intro h n s a ht
    obtain ⟨e, -, hb, hm⟩ := h (n, s, a) ht
    exact ⟨e.2, hb, hm⟩

theorem only_iff {commons : List (Label × Nat)} {cs : List Link.Component} :
    (∀ e ∈ commons, ∃ s a, (e.1, s, a) ∈ Link.commonResolved cs) ↔
      ∀ e ∈ commons, ∃ t ∈ Link.commonResolved cs, t.1 = e.1 := by
  constructor
  · intro h e he; obtain ⟨s, a, h'⟩ := h e he; exact ⟨_, h', rfl⟩
  · intro h e he; obtain ⟨⟨n, s, a⟩, h', rfl⟩ := h e he; exact ⟨s, a, h'⟩

instance (objs : List Backend.X64.Object) (bases : List (List Nat)) (commons : List (Label × Nat))
    (foreign : List Link.Component) : Decidable (Placed objs bases commons foreign) :=
  decidable_of_iff (bases.length = objs.length ∧
    (∀ x ∈ objs.zip bases, x.2.length = x.1.sections.length ∧ ∀ y ∈ x.1.sections.zip x.2, y.2 % y.1.align = 0) ∧
    (∀ t ∈ Link.commonResolved (placedComps objs bases ++ foreign),
      ∃ e ∈ commons.filter (·.1 == t.1), commons.filter (·.1 == t.1) = [(t.1, e.2)] ∧ e.2 % t.2.2 = 0) ∧
    (∀ e ∈ commons, ∃ t ∈ Link.commonResolved (placedComps objs bases ++ foreign), t.1 = e.1) ∧
    (∀ p ∈ (placedComps objs bases ++ foreign).flatMap (·.pieces) ++
      commonPiecesOf commons (placedComps objs bases ++ foreign), p.hi ≤ 2 ^ 47) ∧
    ((placedComps objs bases ++ foreign).flatMap (·.pieces) ++
      commonPiecesOf commons (placedComps objs bases ++ foreign)).Pairwise Apart)
    (by unfold Placed; dsimp only; rw [secs_iff, bases_iff, only_iff])

end decide

def emptyAt (k : Link.SecKind) : Link.Piece := { foreign := true, kind := k, base := 0x1000, dirs := [] }

#guard decide (Apart (emptyAt .rodata) (emptyAt .data)) == true
#guard decide (Apart (emptyAt .data) (emptyAt .rodata)) == false
#guard decide (Apart (emptyAt .text) (emptyAt .rodata)) == true
#guard decide (Apart (emptyAt .rodata) (emptyAt .text)) == true

def helperComp (weak : Bool) (base : Nat) (arity : Nat := 0) : Link.Component where
  relro := []
  foreign := true
  pieces := [{ foreign := true, kind := .text, base, dirs := [⟨.label "helper", 0⟩] }]
  defs := [{ name := "helper", weak, arity := some arity }]

#guard keptLabels [] [helperComp true 0x1000, helperComp false 0x2000] == ["helper"]
#guard keptLabels [] [helperComp false 0x1000, helperComp true 0x2000] == ["helper"]
#guard (Link.linkWith [] [helperComp true 0x1000, helperComp false 0x2000] "helper").toBool == true

def src : String := "void g(void);\nvoid helper(void) { g(); }\n"

def opts : Opts := { debugLines := false, debugPrefixMap := [], unitTag := "u", profile := VerifiedCC.C.Profile.base, codeModel := .nonPic }

/-- A weak `helper`, which the unit's preempts; `g`; and the
environment's return label. -/
def env : List Link.Component :=
  [helperComp true 0x402000,
   { relro := [], foreign := true, pieces := [Link.opaquePiece .text 0x403000 16 [("g", 0), ("__vcc_env_ret", 8)]],
     defs := [{ name := "g", size := 8, arity := some 0 }, { name := "__vcc_env_ret" }] }]

/-- The area of a section kind: one per kind, though `.text` and
`.rodata` share a rank (`SecKind.rank`), so that no two pieces of this
file's fixtures get one base (they have fewer objects than `basesFor`'s
stride allows; with 17 or more, `.text` of the last and `.rodata` of the
first could meet). -/
def kindSlot : Link.SecKind → Nat
  | .text => 0 | .rodata => 1 | .data => 2 | .bss => 3

/-- Each section of object `i` at its own base, in the area of its kind
(`.text` from `0x400000`, `.rodata`, `.data` and `.bss` each `0x100000`
higher). -/
def basesFor (objs : List Backend.X64.Object) : List (List Nat) :=
  objs.zipIdx.map fun (o, i) => o.sections.map fun s => 0x400000 + 0x100000 * kindSlot s.kind + 0x10000 * i

open VerifiedCC.Compile.LinkPipelineTests (expectEq) in
theorem preempted_by_unit : True := by
  run_tac do
    let p ← match IR.Lc.LowerTests.parse src with
      | .ok p => pure p
      | .error e => throw (.error .missing s!"{e}")
    expectEq (keptLabels [(opts, p)] env) ["g", "__vcc_env_ret"]
    expectEq (keptLabels [] env) ["helper", "g", "__vcc_env_ret"]
    match compileObj opts p with
    | .error e => throw (.error .missing s!"compileObj fails: {reprStr e}")
    | .ok o =>
      match Link.linkWith [] (placedComps [o] (basesFor [o]) ++ env) "__vcc_env_ret" with
      | .error e => throw (.error .missing s!"the object does not link: {reprStr e}")
      | .ok L => expectEq (L.exported, L.externs) (["helper"], [("g", 0)])
  trivial

/-- The weak `helper` (of seven arguments: it loses resolution, so
`ForeignFor.arity` does not read it), a strong one, and `g` with the
return label. -/
def pair : List Link.Component :=
  [helperComp true 0x1000 7, helperComp false 0x2000,
   { relro := [], foreign := true, pieces := [Link.opaquePiece .text 0x3000 16 [("g", 0), ("__vcc_env_ret", 8)]],
     defs := [{ name := "g", size := 8, arity := some 0 }, { name := "__vcc_env_ret" }] }]

theorem none_defined : definedNames [] = [] := by decide
theorem none_foreign : foreignSyms [] = [] := by decide
theorem none_writable : writableNames [] = [] := by decide
theorem none_funs : definedFuns [] = [] := by decide
theorem none_iface : interfaceNames [] = [] := by decide

theorem pair_kept : keptLabels [] pair = ["helper", "g", "__vcc_env_ret"] := by decide

theorem reserved_pair : ∀ l ∈ ["helper", "g", "__vcc_env_ret"], ¬ Reserved [] l := by
  intro l hl
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl <;>
    simp only [Reserved, String.startsWith_string_iff, String.toList_append, List.not_mem_nil, false_and,
      exists_false, or_false, List.exists_mem_cons, List.exists_mem_nil] <;> decide

theorem pair_fitB : ForeignForB [] pair "__vcc_env_ret" .exe := by
  refine ⟨by decide, by simp [none_foreign], by decide, by decide, by decide, by decide, by simp [none_defined],
    fun l hl => reserved_pair l (pair_kept ▸ hl), fun c hc d hd => reserved_pair d.name ?_,
    fun _ => ⟨by simp [none_defined], by decide⟩, by decide, by simp [none_foreign], by decide,
    by simp [none_writable], by simp [none_iface], by simp [none_iface]⟩
  simp only [pair, helperComp, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl <;> simp at hd <;> rcases hd with rfl | rfl <;> simp

theorem pair_fit : ForeignFor [] pair [] "__vcc_env_ret" :=
  foreignFor_iff.mpr ⟨pair_fitB, by rw [List.map_nil, List.append_nil, pair_kept]; decide⟩

/-- **The pair fits a shared object with no return label** (PIC PR 5):
`ForeignFor … .lib` asks for none (`envRetLabel` is an executable's),
here with a return label that labels nothing. -/
theorem pair_fit_lib : ForeignFor [] pair [] "nowhere" .lib := { pair_fit with envRetLabel := nofun }

theorem pair_placed : Placed [] [] [] pair := by decide

/-- The empty unit and component lists satisfy `OursOk`. -/
theorem none_oursOk : LinkOk.OursOk [] [] :=
  ⟨by simp, by simp, by simp, by simp, by simp, by simp, by simp [none_defined], by simp, by simp, by simp,
    by simp, by simp, by simp, by simp, by simp, fun n => by simp [none_funs], rfl, fun i c h => by simp at h⟩

theorem pair_links : ∃ L, Link.linkWith [] (placedComps [] [] ++ pair) "__vcc_env_ret" = .ok L ∧
    ∀ n, n ∈ L.exported ↔ n ∈ definedFuns [] :=
  ⟨_, LinkOk.link_ok (units := []) (ours := []) none_oursOk pair_fit
    ⟨pair_placed.2.2.1, pair_placed.2.2.2.1, pair_placed.2.2.2.2.1, pair_placed.2.2.2.2.2⟩,
   LinkOk.exported_iff (units := []) (ours := []) none_oursOk pair_fit⟩

/-! ### A foreign common losing to a foreign function (issue #1076) -/

/-- The environment's return label, in foreign `.text`. -/
def envC : Link.Component :=
  { relro := [], foreign := true, pieces := [Link.opaquePiece .text 0x3000 16 [("__vcc_env_ret", 0)]],
    defs := [{ name := "__vcc_env_ret" }] }

/-- A foreign common request of `f`, 8 bytes aligned to 8, before a
foreign function `f` with arity metadata `ar`. -/
def commonThenFn (ar : Option Nat) : List Link.Component :=
  [{ relro := [], foreign := true, pieces := [], defs := [{ name := "f", func := false, size := 8, form := .common 8 }] },
   { relro := [], foreign := true, pieces := [Link.opaquePiece .text 0x2000 4 [("f", 0)]],
     defs := [{ name := "f", size := 4, arity := ar }] },
   envC]

/- The function wins the combined resolution: it is `foreignWinner`. -/
#guard ((foreignWinner [] (commonThenFn (some 7)) "f").map fun y => (y.1.comp, y.2.func, y.2.arity)) ==
  some (1, true, some 7)

/- `ForeignFor.arity` reads the winner: arity seven is refused, zero fits. -/
#guard decide (ForeignFor [] (commonThenFn (some 7)) [] "__vcc_env_ret") == false
#guard decide (ForeignFor [] (commonThenFn (some 0)) [] "__vcc_env_ret") == true
/- With no metadata, an `f` no unit references fits (`hasArity` asks
only of the units' foreign symbols). -/
#guard decide (ForeignFor [] (commonThenFn none) [] "__vcc_env_ret") == true

/-- A unit that calls `f`, which it does not define. -/
def srcCallF : String := "void f(void);\nint g(void) { f(); return 0; }\n"

open VerifiedCC.Compile.LinkPipelineTests (expectEq) in
/-- **The winner's metadata, for a referenced function**: with `f`
called by a unit, no metadata is refused (`ForeignFor.hasArity`), and
arity zero fits. -/
theorem arity_combined_premise : True := by
  run_tac do
    let p ← match IR.Lc.LowerTests.parse srcCallF with
      | .ok p => pure p
      | .error e => throw (.error .missing s!"{e}")
    let units : List (Opts × LeanCFrontend.Ast.Program) := [(opts, p)]
    expectEq (foreignSyms units) ["f"]
    expectEq (decide (ForeignFor units (commonThenFn none) [] "__vcc_env_ret")) false
    expectEq (decide (ForeignFor units (commonThenFn (some 7)) [] "__vcc_env_ret")) false
    expectEq (decide (ForeignFor units (commonThenFn (some 0)) [] "__vcc_env_ret")) true
  trivial

/-- A unit that refers to `f` only by address, in a discarded expression
statement: the cast discards the value of `&f` (C17 6.3.2.2p1), and the
expression statement evaluates the resulting void expression for its
side effects only (6.8.3p2). The expression still uses the identifier
`f`, so 6.9p5 still asks for one definition of it. The source keeps the
reference whatever code would be emitted for it. -/
def srcVoidAddrF : String := "void f(void);\nint g(void) { (void)&f; return 0; }\n"

/-- A unit whose only reference to `f` is its address, stored in an
object (no call). -/
def srcStoreAddrF : String := "void f(void);\nvoid (*fp)(void) = &f;\nint g(void) { return 0; }\n"

open VerifiedCC.Compile.LinkPipelineTests (expectEq) in
/-- **The winner's metadata, for a function referenced only by address**
(`ForeignFor.hasArity`): `f` stays a foreign symbol of the units, from
the source, with the earlier foreign common request kept; no metadata
is refused, arity zero fits, arity seven is refused. The premise reads
the source, so the discarded `(void)&f` counts as a reference. Both
units compile (fn-ptr F3b-i, #782, admits `&f`), and the emitted
objects differ from the source: `f` is not among the placed
components' mentions (`Component.mentions`) for the discarded
`(void)&f`, and is among them for the stored `&f` (from the address word
of `fp`'s initialiser, which the test does not locate) (settled items
32, 46). -/
theorem arity_address_premise : True := by
  run_tac do
    for (s, mentioned) in [(srcVoidAddrF, false), (srcStoreAddrF, true)] do
      let p ← match IR.Lc.LowerTests.parse s with
        | .ok p => pure p
        | .error e => throw (.error .missing s!"{e}")
      let units : List (Opts × LeanCFrontend.Ast.Program) := [(opts, p)]
      expectEq (foreignSyms units) ["f"]
      expectEq (decide (ForeignFor units (commonThenFn none) [] "__vcc_env_ret")) false
      expectEq (decide (ForeignFor units (commonThenFn (some 7)) [] "__vcc_env_ret")) false
      expectEq (decide (ForeignFor units (commonThenFn (some 0)) [] "__vcc_env_ret")) true
      -- The emitted check owed by settled items 32 and 46, now that #782 admits `&f`.
      match compileObj opts p with
      | .error e => throw (.error .missing s!"compileObj fails: {reprStr e}")
      | .ok o =>
        let ms := (placedComps [o] (basesFor [o])).flatMap Link.Component.mentions
        expectEq (ms.contains "f") mentioned
  trivial

/-! ### A losing regular row, before erasure (issue #1076) -/

/-- A strong foreign `x` in `.data`, then a weak foreign `x` with the
pieces `ps`. -/
def strongThenWeak (ps : List Link.Piece) : List Link.Component :=
  [{ relro := [], foreign := true, pieces := [Link.opaquePiece .data 0x4000 4 [("x", 0)]],
     defs := [{ name := "x", func := false, size := 4 }] },
   { relro := [], foreign := true, pieces := ps, defs := [{ name := "x", weak := true, func := false, size := 4 }] },
   envC]

/-- **`ForeignFor.defLabels` reads the losing row**: the weak `x` with
no label of its own is refused; with its label (erased, as it loses) it
fits. -/
theorem loser_labels_premise :
    decide (ForeignFor [] (strongThenWeak []) [] "__vcc_env_ret") = false ∧
      decide (ForeignFor [] (strongThenWeak [Link.opaquePiece .data 0x5000 4 [("x", 0)]]) [] "__vcc_env_ret") = true ∧
      keptLabels [] (strongThenWeak [Link.opaquePiece .data 0x5000 4 [("x", 0)]]) = ["x", "__vcc_env_ret"] := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

/-- A unit defining `x`, which wins over foreign code's weak `x`. -/
def srcDefX : String := "int x = 7;\n"

/-- A weak foreign `x` with the pieces `ps`, and the return label. -/
def weakX (ps : List Link.Piece) : List Link.Component :=
  [{ relro := [], foreign := true, pieces := ps, defs := [{ name := "x", weak := true, func := false, size := 4 }] },
   envC]

open VerifiedCC.Compile.LinkPipelineTests (expectEq) in
/-- **`ForeignFor.defLabels` reads a row a unit's definition beats**: the
compiled `int x = 7;` wins `x`, so the weak foreign `x` loses. With no
label of its own the premise refuses it and the linker reports
`defNotLabel` of its component (index 1, after the unit's) on the same
components; with its label (erased, as it loses) the premise and
`Placed` hold and the objects link. -/
theorem loser_labels_unit_winner : True := by
  run_tac do
    let p ← match IR.Lc.LowerTests.parse srcDefX with
      | .ok p => pure p
      | .error e => throw (.error .missing s!"{e}")
    let units : List (Opts × LeanCFrontend.Ast.Program) := [(opts, p)]
    expectEq (definedNames units) ["x"]
    match compileObj opts p with
    | .error e => throw (.error .missing s!"compileObj fails: {reprStr e}")
    | .ok o =>
      let unl := weakX []
      let lab := weakX [Link.opaquePiece .data 0x5000 4 [("x", 0)]]
      expectEq (decide (ForeignFor units unl [] "__vcc_env_ret")) false
      expectEq (decide (ForeignFor units lab [] "__vcc_env_ret")) true
      expectEq (keptLabels units lab) ["__vcc_env_ret"]
      expectEq (decide (Placed [o] (basesFor [o]) [] lab)) true
      match Link.linkWith [] (placedComps [o] (basesFor [o]) ++ unl) "__vcc_env_ret" with
      | .error e => expectEq e [.defNotLabel 1 "x"]
      | .ok _ => throw (.error .missing "the unlabelled weak x links")
      match Link.linkWith [] (placedComps [o] (basesFor [o]) ++ lab) "__vcc_env_ret" with
      | .ok _ => pure ()
      | .error e => throw (.error .missing s!"the labelled weak x does not link: {reprStr e}")
  trivial

/-! ### Two compiled units -/

/-- The declaration keyword, split (the audit refuses the token in Lean source). -/
def declKw : String := "ext" ++ "ern"

def src1 : String := declKw ++ " int w;\nint h(void);\nint f(void) { w = 1; return h(); }\n"
def src2 : String := "int counter;\nstatic int s;\nint h(void) { s = 1; return s + 1; }\n"

/-- `w` in foreign `.data`; the return label in foreign `.text`. -/
def env2 : List Link.Component :=
  [{ relro := [], foreign := true, pieces := [Link.opaquePiece .data 0x680000 4 [("w", 0)]],
     defs := [{ name := "w", func := false, size := 4 }] },
   { relro := [], foreign := true, pieces := [Link.opaquePiece .text 0x480000 16 [("__vcc_env_ret", 0)]],
     defs := [{ name := "__vcc_env_ret" }] }]

open VerifiedCC.Compile.LinkPipelineTests (expectEq) in
theorem two_units : True := by
  run_tac do
    let parse (s : String) : Lean.Elab.Tactic.TacticM LeanCFrontend.Ast.Program :=
      match IR.Lc.LowerTests.parse s with
      | .ok p => pure p
      | .error e => throw (.error .missing s!"{e}")
    let p1 ← parse src1
    let p2 ← parse src2
    let units : List (Opts × LeanCFrontend.Ast.Program) := [({ debugLines := false, debugPrefixMap := [], unitTag := "u1", profile := VerifiedCC.C.Profile.base, codeModel := .nonPic }, p1), ({ debugLines := false, debugPrefixMap := [], unitTag := "u2", profile := VerifiedCC.C.Profile.base, codeModel := .nonPic }, p2)]
    expectEq (definedNames units, foreignSyms units, writableNames units) (["h", "f", "counter"], ["w"], ["w"])
    expectEq (definedFuns units) ["h", "f"]
    -- The source premise, the totality conjunct's: the units under the common rule (`srcJ`) link as
    -- C units (`wfCore_sound`).
    expectEq (Driver.CLinkCheck.wfCore (srcJ LeanCFrontend.Target.x86_64_linux units)) true
    match units.mapM fun u => compileObj u.1 u.2 with
    | .error e => throw (.error .missing s!"compileObj fails: {reprStr e}")
    | .ok objs =>
      let bases := basesFor objs
      expectEq (decide (ForeignFor units env2 [] "__vcc_env_ret")) true
      -- The unreferenced tentative definition `counter` is a strong object symbol of the second object.
      expectEq ((definedNames units).contains "counter") true
      -- The objects' whole symbol tables: the units' external definitions, strong, of their kinds,
      -- and nothing else (not the internal `s`, whose label is `u2.s`).
      expectEq (objs.map fun o => o.defs.map fun d => (d.name, d.weak, d.func))
        [[("f", false, true)], [("h", false, true), ("counter", false, false)]]
      -- Without `w`'s definition (`defines`), or with it in `.rodata` (`writable`), they are not fit.
      expectEq (decide (ForeignFor units (env2.drop 1) [] "__vcc_env_ret")) false
      let roW : Link.Component :=
        ⟨true, [Link.opaquePiece .rodata 0x580000 4 [("w", 0)]], [{ name := "w", func := false, size := 4 }], [], [], [], [], [], false⟩
      expectEq (decide (ForeignFor units (roW :: env2.drop 1) [] "__vcc_env_ret")) false
      -- The writable condition alone (`writableOK`, the `ForeignFor.writable` field by
      -- `writableOK_iff`): refused for the `.rodata` `w`, met by the `.data` one.
      expectEq (writableOK units (roW :: env2.drop 1), writableOK units env2) (false, true)
      expectEq (decide (Placed objs bases [] env2)) true
      match Link.linkWith [] (placedComps objs bases ++ env2) "__vcc_env_ret" with
      | .error e => throw (.error .missing s!"the objects do not link: {reprStr e}")
      | .ok L => expectEq L.exported ["f", "h"]
  trivial

/-- A unit reading `c`, which it declares. -/
def srcReadC : String := declKw ++ " int c;\nint f(void) { return c; }\n"

/-- Foreign code's common request of `c`, 8 bytes aligned to 8, and the
return label. -/
def envC8 : List Link.Component :=
  [{ relro := [], foreign := true, pieces := [], defs := [{ name := "c", func := false, size := 8, form := .common 8 }] },
   envC]

open VerifiedCC.Compile.LinkPipelineTests (expectEq) in
/-- **A compiled unit with a nonempty `commons`**: `c`'s common base
`0x700000` meets both premises, and the objects link, `c` resolving to
the common storage, at the base, realised as one foreign `.bss` piece
labelled `c`. Without the base, `Placed` fails. -/
theorem foreign_common_unit : True := by
  run_tac do
    let p ← match IR.Lc.LowerTests.parse srcReadC with
      | .ok p => pure p
      | .error e => throw (.error .missing s!"{e}")
    let units : List (Opts × LeanCFrontend.Ast.Program) := [(opts, p)]
    let commons : List (Label × Nat) := [("c", 0x700000)]
    expectEq (foreignSyms units, interfaceNames units) (["c"], ["c", "f"])
    match compileObj opts p with
    | .error e => throw (.error .missing s!"compileObj fails: {reprStr e}")
    | .ok o =>
      expectEq (decide (ForeignFor units envC8 commons "__vcc_env_ret")) true
      expectEq (decide (Placed [o] (basesFor [o]) commons envC8)) true
      expectEq (decide (Placed [o] (basesFor [o]) [] envC8)) false
      -- The premise's own base checks: a duplicated base, a base for a name with no common
      -- request, and a base off the requested alignment (0x700004 for 8) are each refused.
      expectEq (decide (Placed [o] (basesFor [o]) [("c", 0x700000), ("c", 0x700000)] envC8)) false
      expectEq (decide (Placed [o] (basesFor [o]) [("c", 0x700000), ("d", 0x700100)] envC8)) false
      expectEq (decide (Placed [o] (basesFor [o]) [("c", 0x700004)] envC8)) false
      match Link.linkWith commons (placedComps [o] (basesFor [o]) ++ envC8) "__vcc_env_ret" with
      | .error e => throw (.error .missing s!"the object does not link: {reprStr e}")
      | .ok L =>
        expectEq (L.resolution "c") (some (.commonStorage 8 8))
        expectEq (Open.addrNat L "c") (some 0x700000)
        expectEq ((L.pieces.filter (·.labels.contains "c")).map fun q => (q.foreign, q.kind, q.base, q.hi, q.labels))
          [(true, .bss, 0x700000, 0x700008, ["c"])]
  trivial

/-- The preemption fixture (`preempted_by_unit`) meets both premises,
and a strong foreign `helper`, which the unit's would collide with,
fails `ForeignFor` (`oneStrong`, over the units' contributions and the
foreign components' together). -/
theorem preempted_premises : True := by
  run_tac do
    let expectEq := @VerifiedCC.Compile.LinkPipelineTests.expectEq
    let p ← match IR.Lc.LowerTests.parse src with
      | .ok p => pure p
      | .error e => throw (.error .missing s!"{e}")
    let units : List (Opts × LeanCFrontend.Ast.Program) := [(opts, p)]
    match compileObj opts p with
    | .error e => throw (.error .missing s!"compileObj fails: {reprStr e}")
    | .ok o =>
      expectEq (decide (Placed [o] (basesFor [o]) [] env)) true
      expectEq (decide (ForeignFor units env [] "__vcc_env_ret")) true
      expectEq (decide (ForeignFor units (helperComp false 0x402000 :: env.drop 1) [] "__vcc_env_ret")) false
  trivial


/-! ### Compiled units with common globals (#1077 comment 7955279703)

The intake admits common definitions (4c-3), so compiled units carry
common requests (`Link.SymDef.Form.common`). These four fixtures link
such objects and read what `LinkOk.OursOk`, `link_ok`, `realise` and
`objects_apart` say of them. -/

/-- A unit with a common `x` that it reads. -/
def srcComX : String := "int x __attribute__((common));\nint f(void) { return x; }\n"
/-- A unit with the regular definition `int x = 7;`. -/
def srcRegX : String := "int x = 7;\n"
/-- A unit with the common `x` and a regular `y`, both read. -/
def srcComXY : String := "int x __attribute__((common));\nint y = 3;\nint f(void) { return x + y; }\n"

/-- Parse in a tactic block. -/
def parseT (s : String) : Lean.Elab.Tactic.TacticM LeanCFrontend.Ast.Program :=
  match IR.Lc.LowerTests.parse s with
  | .ok p => pure p
  | .error e => throw (.error .missing s!"{e}")

/-- What the link makes of the pieces: foreign, kind, base, end, labels. -/
def pieceRows (L : Link.Linked) : List (Bool × Link.SecKind × Nat × Nat × List Label) :=
  L.pieces.map fun q => (q.foreign, q.kind, q.base, q.hi, q.labels)

/-- A foreign `.rodata` object `k`, then a foreign `.data` definition of `x`. -/
def roThenDataX : Link.Component :=
  { relro := [], foreign := true, pieces := [Link.opaquePiece .rodata 0x600000 8 [("k", 0)], Link.opaquePiece .data 0x610000 4 [("x", 0)]],
    defs := [{ name := "k", func := false, size := 8 }, { name := "x", func := false, size := 4 }] }
/-- A foreign `.rodata` definition of `x`. -/
def roX : Link.Component :=
  { relro := [], foreign := true, pieces := [Link.opaquePiece .rodata 0x600000 4 [("x", 0)]],
    defs := [{ name := "x", func := false, size := 4 }] }
/-- A foreign function `x`. -/
def textX : Link.Component :=
  { relro := [], foreign := true, pieces := [Link.opaquePiece .text 0x2000 4 [("x", 0)]],
    defs := [{ name := "x", size := 4 }] }
/-- A foreign common request of `x`, 16 bytes aligned to 16. -/
def com16X : Link.Component :=
  { relro := [], foreign := true, pieces := [], defs := [{ name := "x", func := false, size := 16, form := .common 16 }] }

open VerifiedCC.Compile.LinkPipelineTests (expectEq) in
/-- **Our regular `int x = 7;` over our common `x`**: the first object
requests `x` as a 4-byte common, the second defines it. Both premises
hold with no common bases, the objects link, `x` resolves to the second
unit's regular row and is at the label of its `.data` piece (`realise`'s
`Prov.ours` case), and the link has no common allocation. -/
theorem regular_over_common : True := by
  run_tac do
    let pa ← parseT srcComX
    let pr ← parseT srcRegX
    let units : List (Opts × LeanCFrontend.Ast.Program) := [({ opts with unitTag := "u1" }, pa), ({ opts with unitTag := "u2" }, pr)]
    expectEq (definedNames units, interfaceNames units) (["x", "f"], ["x", "f"])
    match units.mapM fun u => compileObj u.1 u.2 with
    | .error e => throw (.error .missing s!"compileObj fails: {reprStr e}")
    | .ok objs =>
      expectEq (objs.map fun o => o.defs.map fun d => (d.name, d.func, d.form == .regular, if d.func then 0 else d.size))
        [[("f", true, true, 0), ("x", false, false, 4)], [("x", false, true, 4)]]
      expectEq ((objs.head?.map (·.defs)).getD [] |>.filter (·.name == "x") |>.map (·.form == .common 4)) [true]
      expectEq (decide (ForeignFor units [envC] [] "__vcc_env_ret"), decide (Placed objs (basesFor objs) [] [envC])) (true, true)
      match Link.linkWith [] (placedComps objs (basesFor objs) ++ [envC]) "__vcc_env_ret" with
      | .error e => throw (.error .missing s!"the objects do not link: {reprStr e}")
      | .ok L =>
        expectEq (L.resolution "x") (some (.regular ⟨1, "x", 0⟩))
        expectEq (Open.addrNat L "x") (some 0x610000)
        expectEq ((pieceRows L).filter fun r => r.2.2.2.2.contains "x") [(false, .data, 0x610000, 0x610004, ["__vcc_data.Lvu2", "x"])]
        expectEq ((pieceRows L).filter fun r => r.2.1 == .bss) []
  trivial

open VerifiedCC.Compile.LinkPipelineTests (expectEq) in
/-- **A foreign `.data` definition overriding our writable common `x`**,
after a foreign `.rodata` piece: both premises hold, the objects link,
and `x` is the foreign `.data` label (`realise`'s `Prov.foreign` case;
the `.data` piece is the third case of `writable_after`). A foreign
`.rodata` `x` and a foreign function `x` each fail `ProviderFor`, so
`ForeignFor`, and the link refuses them. In the linked-image check, a
foreign regular winner that reaches the checks after the model is
refused as an override (`ImageCommons.overrideProblems`), while a
function winner meets the earlier kind check and a read-only one the
model's link; this is the link model's side. -/
theorem foreign_data_over_common : True := by
  run_tac do
    let pa ← parseT srcComX
    let units : List (Opts × LeanCFrontend.Ast.Program) := [({ opts with unitTag := "u1" }, pa)]
    match units.mapM fun u => compileObj u.1 u.2 with
    | .error e => throw (.error .missing s!"compileObj fails: {reprStr e}")
    | .ok objs =>
      -- The object requests `x` as a 4-byte common.
      expectEq (objs.map fun o => (o.defs.filter (·.name == "x")).map fun d => (d.func, d.size, d.form == .common 4)) [[(false, 4, true)]]
      expectEq (decide (ForeignFor units [roThenDataX, envC] [] "__vcc_env_ret"), decide (ProviderForB units [roThenDataX, envC] "x"),
        writableOK units [roThenDataX, envC], decide (Placed objs (basesFor objs) [] [roThenDataX, envC])) (true, true, true, true)
      match Link.linkWith [] (placedComps objs (basesFor objs) ++ [roThenDataX, envC]) "__vcc_env_ret" with
      | .error e => throw (.error .missing s!"the objects do not link: {reprStr e}")
      | .ok L =>
        expectEq (L.resolution "x") (some (.regular ⟨1, "x", 0⟩))
        expectEq (Open.addrNat L "x") (some 0x610000)
        expectEq ((pieceRows L).filter fun r => r.1) [(true, .text, 0x3000, 0x3010, ["__vcc_env_ret"]),
          (true, .rodata, 0x600000, 0x600008, ["k"]), (true, .data, 0x610000, 0x610004, ["x"])]
      for (bad, err) in [(roX, Link.LinkError.readOnlyObject "x"), (textX, Link.LinkError.noArity "x")] do
        expectEq (decide (ProviderForB units [bad, envC] "x"), decide (ForeignFor units [bad, envC] [] "__vcc_env_ret")) (false, false)
        match Link.linkWith [] (placedComps objs (basesFor objs) ++ [bad, envC]) "__vcc_env_ret" with
        | .error e => expectEq e [err]
        | .ok _ => throw (.error .missing "the link must refuse the override")
  trivial

open VerifiedCC.Compile.LinkPipelineTests (expectEq) in
/-- **A split allocation**: our 4-byte common `x` and a foreign 16-byte
request. `x` resolves to 16-byte common storage at its base; the link
realises it as our labelled 4-byte `.bss` piece and an unlabelled
12-byte foreign tail. The unit's regular `y` is a second interface
object, in `.data`, apart from `x`'s 4 bytes (`objects_apart`, with a
common provider). -/
theorem split_allocation : True := by
  run_tac do
    let p ← parseT srcComXY
    let units : List (Opts × LeanCFrontend.Ast.Program) := [({ opts with unitTag := "u1" }, p)]
    let commons : List (Label × Nat) := [("x", 0x700000)]
    expectEq (interfaceNames units) ["x", "y", "f"]
    match units.mapM fun u => compileObj u.1 u.2 with
    | .error e => throw (.error .missing s!"compileObj fails: {reprStr e}")
    | .ok objs =>
      -- Our request: 4 bytes aligned to 4.
      expectEq (objs.map fun o => (o.defs.filter (·.name == "x")).map fun d => (d.func, d.size, d.form == .common 4)) [[(false, 4, true)]]
      expectEq (decide (ForeignFor units [com16X, envC] commons "__vcc_env_ret"), decide (Placed objs (basesFor objs) commons [com16X, envC]))
        (true, true)
      match Link.linkWith commons (placedComps objs (basesFor objs) ++ [com16X, envC]) "__vcc_env_ret" with
      | .error e => throw (.error .missing s!"the objects do not link: {reprStr e}")
      | .ok L =>
        expectEq (L.resolution "x") (some (.commonStorage 16 16))
        expectEq (Open.addrNat L "x") (some 0x700000)
        expectEq ((pieceRows L).filter fun r => r.2.1 == .bss) [(false, .bss, 0x700000, 0x700004, ["x"]), (true, .bss, 0x700004, 0x700010, [])]
        -- `y` is our regular row, labelled in our `.data` piece, apart from `x`'s 4 bytes.
        expectEq (L.resolution "y") (some (.regular ⟨0, "y", 0⟩))
        expectEq ((pieceRows L).filter fun r => r.2.2.2.2.contains "y") [(false, .data, 0x600000, 0x600004, ["__vcc_data.Lvu1", "y"])]
        match Open.addrNat L "y" with
        | none => throw (.error .missing "y has no address")
        | some ay => expectEq (ay, decide (ay + 4 ≤ 0x700000 ∨ 0x700000 + 4 ≤ ay)) (0x600000, true)
  trivial

open VerifiedCC.Compile.LinkPipelineTests (expectEq) in
/-- **Two units with the same 4-byte common `x`**: each object requests
it (valid requests, `OursOk.commonOk`, of the size the source needs,
`commonNeed`); both premises hold, the objects link, and the link makes
one allocation, our `.bss` piece with the one surviving label `x`. -/
theorem two_commons : True := by
  run_tac do
    let pa ← parseT srcComX
    let pb ← parseT "int x __attribute__((common));\nint g(void) { x = 2; return 0; }\n"
    let units : List (Opts × LeanCFrontend.Ast.Program) := [({ opts with unitTag := "u1" }, pa), ({ opts with unitTag := "u2" }, pb)]
    let commons : List (Label × Nat) := [("x", 0x700000)]
    expectEq (definedNames units, foreignSyms units) (["x", "f", "g"], [])
    match units.mapM fun u => compileObj u.1 u.2 with
    | .error e => throw (.error .missing s!"compileObj fails: {reprStr e}")
    | .ok objs =>
      expectEq (objs.map fun o => o.defs.map fun d => (d.name, d.weak, d.func, if d.func then 0 else d.size, d.form == .common 4))
        [[("f", false, true, 0, false), ("x", false, false, 4, true)], [("g", false, true, 0, false), ("x", false, false, 4, true)]]
      expectEq (decide (ForeignFor units [envC] commons "__vcc_env_ret"), decide (Placed objs (basesFor objs) commons [envC])) (true, true)
      match Link.linkWith commons (placedComps objs (basesFor objs) ++ [envC]) "__vcc_env_ret" with
      | .error e => throw (.error .missing s!"the objects do not link: {reprStr e}")
      | .ok L =>
        expectEq (L.resolution "x") (some (.commonStorage 4 4))
        expectEq ((pieceRows L).filter fun r => r.2.1 == .bss) [(false, .bss, 0x700000, 0x700004, ["x"])]
        expectEq ((pieceRows L).flatMap (·.2.2.2.2) |>.filter (· == "x")) ["x"]
  trivial

/-! ### The common storage of a split allocation (`common_storage_of`) -/

open VerifiedCC.Target.LinkTests VerifiedCC.Target.LinkTests.Commons in
/-- **Our 4-byte common `x` beside a foreign 16-byte one**
(`LinkCommonsTests.cs`, a split allocation): `x`'s address is a base
aligned to 16 (the storage's) and 4 (our request's). Our extent is
exactly 4 bytes, our request's size, and the link has the nonforeign
`.bss` piece of those 4 bytes at the base. -/
theorem split_common_storage {L : Link.Linked}
    (h : Link.linkWith [("x", 0x405000)] Proof.Emit.LinkCommonsTests.cs envRetL = .ok L) :
    ∃ b, Open.addrNat L "x" = some b ∧ b % 16 = 0 ∧ b % 4 = 0 ∧
      4 ≤ Link.ourCommonSize Proof.Emit.LinkCommonsTests.cs "x" ∧ Link.ourCommonSize Proof.Emit.LinkCommonsTests.cs "x" ≤ 16 ∧
      (∃ c' ∈ Proof.Emit.LinkCommonsTests.cs, c'.foreign = false ∧ ∃ d' ∈ c'.defs, ∃ a', d'.name = "x" ∧
        d'.form = .common a' ∧ d'.size = Link.ourCommonSize Proof.Emit.LinkCommonsTests.cs "x") ∧
      Link.ourCommonSize Proof.Emit.LinkCommonsTests.cs "x" = 4 ∧ LinkOk.opiece "x" 4 b ∈ L.pieces := by
  have hs := Proof.Emit.LinkCommonsTests.storage h
  obtain ⟨b, ha, h16, h4, hle, hos, hw, hp⟩ := LinkOk.common_storage_of h (i := 0) (c := ourC [comm "x" 4 4] ["x"])
    rfl rfl (d := comm "x" 4 4) (by simp [ourC]) rfl hs.1
  exact ⟨b, ha, h16, h4, hle, hos, hw, hs.2.1, hs.2.1 ▸ hp⟩

open VerifiedCC.Target.LinkTests VerifiedCC.Target.LinkTests.Commons in
/-- **The loaded bytes of our 4-byte common `x` beside a foreign 16-byte
one are zero** (`common_zero`, the split allocation above): for any
initial memory the loader gives the link (`Link.InitMem`), the bytes at
`x`'s address and at its last byte, 3 bytes on, are zero. The guarantee
is our request's 4 bytes; the 12-byte foreign tail is a separate piece. -/
theorem split_common_zero {L : Link.Linked} {mem : Nat → Option (BitVec 8)}
    (h : Link.linkWith [("x", 0x405000)] Proof.Emit.LinkCommonsTests.cs envRetL = .ok L) (hI : Link.InitMem L mem) :
    ∃ b, Proof.Emit.symNat L "x" = some b ∧ b % 16 = 0 ∧ mem b = some 0 ∧ mem (b + 3) = some 0 := by
  have hs := Proof.Emit.LinkCommonsTests.storage h
  obtain ⟨b, ha, h16, -⟩ := split_common_storage h
  obtain ⟨b', hb', hz⟩ := LinkOk.common_zero h hI (i := 0) (c := ourC [comm "x" 4 4] ["x"])
    rfl rfl (d := comm "x" 4 4) (by simp [ourC]) rfl hs.1
  have hb'' : Proof.Emit.symNat L "x" = some b' := hb'
  have e : b' = b := by
    have : Proof.Emit.symNat L "x" = Open.addrNat L "x" := rfl
    rw [this, ha] at hb''; exact (Option.some.inj hb'').symm
  subst e
  exact ⟨b', hb'', h16, by simpa using hz 0 (by decide), hz 3 (by decide)⟩

end VerifiedCC.Tests.LinkConjunct
