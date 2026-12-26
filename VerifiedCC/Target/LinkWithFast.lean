/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Target.LinkWithFacts
import Std.Data.HashMap
import Std.Data.HashSet

/-!
# The link with commons in one resolution pass (untrusted)

`linkWithFast` computes the trusted `Link.linkWith`
(`VerifiedCCSpec/Target/X64/Link.lean`) and `linkWithFast_eq` proves the
two equal as functions, unconditionally: the same result on every input,
the error lists included, in the same order. Nothing here is trusted; the
spec stays as written and this file only gives a faster way to evaluate
it (obligation (b) of issue #1068; docs/design/COMMON-EVIDENCE.md,
section 7).

The spec is written for reading, not speed: `inputDefsFrom` counts the
earlier rows of each name with `List.count`, `keepsLabel`, `winningDef`
and `commonResolved` recompute `linkContributions` and
`expectedResolution` over the whole link for each label and each name,
`eraseDups` and the `∈ c.labels` tests are quadratic, and
`commonBaseErrors` scans `commonResolved` for each base. `linkWithFast`
builds one index per call (`LinkIndex.build`):

* the input definitions (`linkInputsFast`, with a per-name counter in a
  hash map; `linkInputsFast_eq`);
* the rows of each name in link order (`groupRev`, prepend then reverse,
  so a name with many rows stays linear), and from them, once per name,
  its resolution, winning row and the component that keeps its label
  (`NameInfo.of`; `info_build`: `expectedResolution` filters by name
  first, so the name's own rows decide it);
* the distinct defined names in order of first definition (`dedup`, a
  hash-set `eraseDups`; `dedup_eq`), our units' largest common size per
  name, and the components' classifications as an array.

The passes then read the index; every list they build follows the
spec's order (names, components, first occurrence in `commons`), never a
hash map's. The parts not on the hot path (`sortBy`, `Linked.wfErrors`,
`relroKept`, ...) are the spec's own functions.
-/

namespace VerifiedCC.Target.LinkWithFast

open VerifiedCC.Target.Link VerifiedCC.Target.LinkWithFacts

/-! ## Generic helpers: a hash-set `eraseDups`, label sets, grouping -/

section Generic

variable {α : Type} [BEq α] [Hashable α] [LawfulBEq α] [LawfulHashable α]

/-- `eraseDupsBy.loop` with a hash set of the kept elements. -/
def dedupLoop (seen : Std.HashSet α) (acc : List α) : List α → List α
  | [] => acc.reverse
  | a :: as => if seen.contains a then dedupLoop seen acc as else dedupLoop (seen.insert a) (a :: acc) as

/-- `List.eraseDups` in linear time (`dedup_eq`). -/
def dedup (l : List α) : List α := dedupLoop ∅ [] l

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

theorem dedup_eq (l : List α) : dedup l = l.eraseDups :=
  dedupLoop_eq l ∅ [] (fun _ => by simp)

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

/-- The elements of `xs` grouped by `key` onto `m`, each group in reverse
order (prepend; `groupRev_getD`). -/
def groupRev {β : Type} (key : β → α) : Std.HashMap α (List β) → List β → Std.HashMap α (List β)
  | m, [] => m
  | m, x :: xs => groupRev key (m.insert (key x) (x :: m.getD (key x) [])) xs

theorem groupRev_getD {β : Type} (key : β → α) : ∀ (xs : List β) (m : Std.HashMap α (List β)) (n : α),
    (groupRev key m xs).getD n [] = (xs.filter (key · == n)).reverse ++ m.getD n []
  | [], m, n => by simp [groupRev]
  | x :: xs, m, n => by
    rw [groupRev, groupRev_getD key xs, Std.HashMap.getD_insert, List.filter_cons]
    by_cases h : key x = n
    · subst h; simp
    · simp [h]

/-- The group of `n`, in the order of `xs` (`groupOf_eq`). -/
def groupOf {β : Type} (g : Std.HashMap α (List β)) (n : α) : List β := (g.getD n []).reverse

theorem groupOf_eq {β : Type} (key : β → α) (xs : List β) (n : α) :
    groupOf (groupRev key ∅ xs) n = xs.filter (key · == n) := by
  simp [groupOf, groupRev_getD]

/-- The second and later occurrences of the elements of a list, after the
elements `seen` (`dupLoop_eq`). -/
def dupLoop (seen : Std.HashSet α) : List α → List α
  | [] => []
  | l :: ls => if seen.contains l then l :: dupLoop seen ls else dupLoop (seen.insert l) ls

end Generic

theorem zipIdx_filter_take {α : Type} [BEq α] (p : α → List α → Bool) : ∀ (ls pre : List α) (k : Nat),
    ((ls.zipIdx k).filter fun (l, i) => p l (pre ++ ls.take (i - k))) =
      match ls with
      | [] => []
      | l :: ls' => (if p l pre then [(l, k)] else []) ++
          ((ls'.zipIdx (k + 1)).filter fun (l', i) => p l' ((pre ++ [l]) ++ ls'.take (i - (k + 1))))
  | [], _, _ => rfl
  | l :: ls', pre, k => by
    simp only [List.zipIdx_cons, List.filter_cons, Nat.sub_self, List.take_zero, List.append_nil]
    have : ((ls'.zipIdx (k + 1)).filter fun (x : α × Nat) => p x.1 (pre ++ (l :: ls').take (x.2 - k))) =
        ((ls'.zipIdx (k + 1)).filter fun (x : α × Nat) => p x.1 ((pre ++ [l]) ++ ls'.take (x.2 - (k + 1)))) := by
      apply List.filter_congr
      intro ⟨x, i⟩ hx
      have hi : k + 1 ≤ i := (List.mem_zipIdx hx).1
      obtain ⟨j, rfl⟩ : ∃ j, i = k + 1 + j := ⟨i - (k + 1), by omega⟩
      simp only [show k + 1 + j - k = j + 1 by omega, show k + 1 + j - (k + 1) = j by omega, List.take_succ_cons,
        List.append_assoc, List.singleton_append]
    split <;> simp_all

theorem dupLoop_eq : ∀ (ls pre : List Label) (seen : Std.HashSet Label) (k : Nat),
    (∀ x, seen.contains x = pre.contains x) →
      dupLoop seen ls = (((ls.zipIdx k).filter fun (l, i) => (pre ++ ls.take (i - k)).contains l)).map (·.1)
  | [], _, _, _, _ => rfl
  | l :: ls, pre, seen, k, h => by
    rw [zipIdx_filter_take (fun l q => q.contains l) (l :: ls) pre k]
    dsimp only
    rw [dupLoop, h l]
    cases hc : pre.contains l
    · simp only [Bool.false_eq_true, ite_false, List.nil_append]
      apply dupLoop_eq ls (pre ++ [l]) (seen.insert l) (k + 1)
      intro x
      rw [Std.HashSet.contains_insert, h x, List.contains_append, BEq.comm]
      by_cases hx : x = l <;> simp [hx, Bool.or_comm]
    · simp only [ite_true, List.singleton_append, List.map_cons]
      congr 1
      apply dupLoop_eq ls (pre ++ [l]) seen (k + 1)
      intro x
      rw [h x, List.contains_append]
      by_cases hx : x = l
      · subst hx; simpa using hc
      · simp [hx]

/-- `dupLabels` in linear time (`dupLabelsFast_eq`). -/
def dupLabelsFast (ls : List Label) : List Label := dupLoop ∅ ls

theorem dupLabelsFast_eq (ls : List Label) : dupLabelsFast ls = dupLabels ls := by
  rw [dupLabelsFast, dupLoop_eq ls [] ∅ 0 (fun _ => by simp), dupLabels]
  simp

/-! ## The input definitions -/

/-- `inputDefsFrom` with a per-name counter in place of `List.count`. -/
def inputDefsFast (i : Nat) : Std.HashMap Label Nat → List SymDef → List (InputDefId × SymDef)
  | _, [] => []
  | m, d :: ds => (⟨i, d.name, m.getD d.name 0⟩, d) :: inputDefsFast i (m.insert d.name (m.getD d.name 0 + 1)) ds

theorem inputDefsFast_eq (i : Nat) : ∀ (ds : List SymDef) (m : Std.HashMap Label Nat) (seen : List Label),
    (∀ n, m.getD n 0 = seen.count n) → inputDefsFast i m ds = inputDefsFrom i seen ds
  | [], _, _, _ => rfl
  | d :: ds, m, seen, h => by
    rw [inputDefsFast, inputDefsFrom, h d.name, inputDefsFast_eq i ds _ (d.name :: seen)]
    intro n
    rw [Std.HashMap.getD_insert, List.count_cons, h]
    by_cases hn : d.name = n
    · subst hn; simp
    · simp [hn]

/-- `linkInputs` with `inputDefsFast` (`linkInputsFast_eq`). -/
def linkInputsFast (cs : List Component) : List (InputDefId × SymDef) :=
  cs.zipIdx.flatMap fun (c, i) => inputDefsFast i ∅ c.defs

theorem linkInputsFast_eq (cs : List Component) : linkInputsFast cs = linkInputs cs := by
  unfold linkInputsFast linkInputs
  congr 1
  funext ⟨c, i⟩
  exact inputDefsFast_eq i c.defs ∅ [] (fun _ => by simp)

/-! ## One name's resolution, from its rows -/

/-- Which components keep their label of a name (`keepsLabel`): one, none
or all. -/
inductive Keeper where
  | one (j : Nat)
  | none
  | all

def Keeper.keeps : Keeper → Nat → Bool
  | .one j, i => j == i
  | .none, _ => false
  | .all, _ => true

/-- What the link reads of one name, computed once from its rows. -/
structure NameInfo where
  rows : List (InputDefId × SymDef)
  res : Option Resolution
  win : Option (InputDefId × SymDef)
  keeper : Keeper

/-- The `NameInfo` of `n` from its rows `rows`, in link order. -/
def NameInfo.of (n : Label) (rows : List (InputDefId × SymDef)) : NameInfo :=
  let res := expectedResolution (rows.map fun (x, d) => (x, d.contribution)) n
  { rows, res
    win := match res with
      | some (.regular x) => rows.find? (·.1 == x)
      | _ => none
    keeper := match res with
      | some (.regular x) => .one x.comp
      | some (.commonStorage ..) => .none
      | none =>
        match rows.find? fun y => y.2.form == .regular && !y.2.weak with
        | some y => .one y.1.comp
        | none => .all }

/-! ## The index -/

/-- Our units' largest common size per name (`ourCommonSize`), folded
onto `m`. -/
def ourSizesFrom : Std.HashMap Label Nat → List SymDef → Std.HashMap Label Nat
  | m, [] => m
  | m, d :: ds => ourSizesFrom (if d.form != .regular then m.insert d.name (max (m.getD d.name 0) d.size) else m) ds

theorem ourSizesFrom_getD (n : Label) : ∀ (ds : List SymDef) (m : Std.HashMap Label Nat),
    (ourSizesFrom m ds).getD n 0 =
      ds.foldl (fun acc d => if d.name == n && d.form != .regular then max acc d.size else acc) (m.getD n 0)
  | [], m => rfl
  | d :: ds, m => by
    rw [ourSizesFrom, ourSizesFrom_getD n ds, List.foldl_cons]
    congr 1
    by_cases hf : (d.form != .regular) = true
    · rw [ite_eq_left hf, Std.HashMap.getD_insert]
      by_cases hn : d.name = n
      · subst hn; simp [hf]
      · simp [hn]
    · rw [ite_eq_right hf]
      simp only [Bool.not_eq_true] at hf
      simp [hf]

/-- **The index of a link** (`LinkIndex.build`). -/
structure LinkIndex where
  /-- The distinct defined names, in order of first definition. -/
  names : List Label
  /-- `linkInputs`. -/
  inputs : List (InputDefId × SymDef)
  /-- Each defined name's `NameInfo`. -/
  infos : Std.HashMap Label NameInfo
  /-- Our units' largest common size per name. -/
  ourSizes : Std.HashMap Label Nat
  /-- Each component's classification (`Component.foreign`). -/
  foreignAt : Array Bool

namespace LinkIndex

variable (ix : LinkIndex)

def info (n : Label) : NameInfo := ix.infos[n]?.getD (NameInfo.of n [])

def res (n : Label) : Option Resolution := (ix.info n).res

def win (n : Label) : Option (InputDefId × SymDef) := (ix.info n).win

def keeps (i : Nat) (n : Label) : Bool := (ix.info n).keeper.keeps i

def defsOf (n : Label) : List (Nat × SymDef) := (ix.info n).rows.map fun y => (y.1.comp, y.2)

def foreignOf (i : Nat) : Bool := ix.foreignAt[i]?.getD true

def ourSize (n : Label) : Nat := ix.ourSizes.getD n 0

/-- The names that resolve to common storage (`commonResolved`). -/
def commonResolved : List (Label × Nat × Nat) :=
  ix.names.filterMap fun n =>
    match ix.res n with
    | some (.commonStorage s a) => some (n, s, a)
    | _ => none

/-- The index of the link of `cs`. -/
def build (cs : List Component) : LinkIndex :=
  let inputs := linkInputsFast cs
  { names := dedup ((cs.flatMap (·.defs)).map (·.name))
    inputs
    infos := (groupRev (·.2.name) ∅ inputs).map fun n rs => NameInfo.of n rs.reverse
    ourSizes := ourSizesFrom ∅ ((cs.filter (!·.foreign)).flatMap (·.defs))
    foreignAt := (cs.map (·.foreign)).toArray }

end LinkIndex

/-! ## The index computes the spec's functions -/

section Build

variable (cs : List Component)

theorem names_build : (LinkIndex.build cs).names = ((cs.flatMap (·.defs)).map (·.name)).eraseDups :=
  dedup_eq _

theorem inputs_build : (LinkIndex.build cs).inputs = linkInputs cs := linkInputsFast_eq cs

theorem info_build (n : Label) :
    (LinkIndex.build cs).info n = NameInfo.of n ((linkInputs cs).filter (·.2.name == n)) := by
  simp only [LinkIndex.info, LinkIndex.build, Std.HashMap.getElem?_map, linkInputsFast_eq]
  rw [← groupOf_eq (fun y : InputDefId × SymDef => y.2.name) (linkInputs cs) n, groupOf,
    Std.HashMap.getD_eq_getD_getElem?]
  generalize (groupRev (fun y : InputDefId × SymDef => y.2.name) ∅ (linkInputs cs))[n]? = o
  cases o <;> rfl

/-- `expectedResolution` reads only the contributions of its name. -/
theorem expectedResolution_filter (ds : List (InputDefId × Contribution)) (n : Label) :
    expectedResolution (ds.filter (·.2.name == n)) n = expectedResolution ds n := by
  simp only [expectedResolution, List.filter_filter, Bool.and_self]

theorem res_build (n : Label) :
    (LinkIndex.build cs).res n = expectedResolution (linkContributions cs) n := by
  rw [LinkIndex.res, info_build, NameInfo.of, ← expectedResolution_filter (linkContributions cs), contribs_filter]

theorem defsOf_build (n : Label) : (LinkIndex.build cs).defsOf n = defsOf cs n := by
  rw [LinkIndex.defsOf, info_build, ← linkInputs_filter]
  rfl

theorem find?_filter_of {α : Type} (p q : α → Bool) : ∀ (l : List α), (∀ a ∈ l, p a = true → q a = true) →
    (l.filter q).find? p = l.find? p
  | [], _ => rfl
  | a :: l, h => by
    have ih := find?_filter_of p q l (fun b hb => h b (List.mem_cons_of_mem _ hb))
    rw [List.filter_cons, List.find?_cons]
    by_cases hp : p a = true
    · have hq := h a (List.mem_cons_self ..) hp
      simp [hq, hp]
    · simp only [Bool.not_eq_true] at hp
      split <;> simp [hp, ih]

theorem win_build (n : Label) : (LinkIndex.build cs).win n = winningDef cs n := by
  rw [LinkIndex.win, info_build, NameInfo.of, winningDef, winningRow]
  dsimp only
  rw [← contribs_filter, expectedResolution_filter,
    show ((linkInputs cs).map fun (x, d) => (x, d.contribution)) = linkContributions cs from rfl]
  cases hx : expectedResolution (linkContributions cs) n with
  | none => rfl
  | some r =>
  cases r with
  | commonStorage => rfl
  | regular x =>
    apply find?_filter_of
    intro y hy he
    simp only [beq_iff_eq] at he ⊢
    obtain ⟨c, hc⟩ := expectedResolution_mem
      (show expectedResolution ((linkContributions cs).filter (·.2.name == n)) n = some (.regular x) by
        rw [expectedResolution_filter]; exact hx)
    rw [contribs_filter] at hc
    obtain ⟨z, hz', hze⟩ := List.mem_map.mp hc
    have hz := (List.mem_filter.mp hz').1
    have hzn := (List.mem_filter.mp hz').2
    obtain ⟨-, -, -, hz1⟩ := linkInputs_mem hz
    obtain ⟨-, -, -, hy1⟩ := linkInputs_mem hy
    have : z.1 = x := congrArg Prod.fst hze
    simp only [beq_iff_eq] at hzn
    rw [hy1.symm.trans (congrArg InputDefId.name he), ← this, hz1]
    exact hzn

theorem keeps_build (i : Nat) (n : Label) : (LinkIndex.build cs).keeps i n = keepsLabel cs i n := by
  rw [LinkIndex.keeps, info_build, NameInfo.of, keepsLabel, ← linkInputs_filter, ← contribs_filter,
    expectedResolution_filter]
  dsimp only
  cases expectedResolution (linkContributions cs) n with
  | some r => cases r <;> rfl
  | none =>
    simp only [List.find?_map, Function.comp_def]
    cases (((linkInputs cs).filter (·.2.name == n)).find? fun y => y.2.form == .regular && !y.2.weak) <;> rfl

theorem foreignOf_build (i : Nat) :
    (LinkIndex.build cs).foreignOf i = (cs[i]?.map Component.foreign).getD true := by
  simp [LinkIndex.foreignOf, LinkIndex.build]

theorem ourSize_build (n : Label) : (LinkIndex.build cs).ourSize n = ourCommonSize cs n := by
  simp only [LinkIndex.ourSize, LinkIndex.build, ourSizesFrom_getD, ourCommonSize]
  simp

theorem commonResolved_build : (LinkIndex.build cs).commonResolved = commonResolved cs := by
  (simp only [LinkIndex.commonResolved, commonResolved, names_build, res_build]) <;> rfl

/-- A name some row defines is a defined name. -/
theorem mem_names_of_res {n : Label} {r : Resolution} (h : expectedResolution (linkContributions cs) n = some r) :
    n ∈ ((cs.flatMap (·.defs)).map (·.name)).eraseDups := by
  rw [← expectedResolution_filter, contribs_filter] at h
  cases hl : (linkInputs cs).filter (·.2.name == n) with
  | nil => rw [hl] at h; simp [expectedResolution, commonRequests] at h
  | cons y ys =>
    have hy := List.mem_filter.mp (hl ▸ List.mem_cons_self : y ∈ (linkInputs cs).filter (·.2.name == n))
    obtain ⟨c, hc, hd, -⟩ := linkInputs_mem hy.1
    simp only [beq_iff_eq] at hy
    rw [List.mem_eraseDups]
    simp only [List.mem_map, List.mem_flatMap]
    exact ⟨y.2, ⟨c, List.mem_of_getElem? hc, hd⟩, hy.2⟩

/-- Whether `n` resolves to common storage (the spec's `any` over
`commonResolved`). -/
def isCommon : Option Resolution → Bool
  | some (.commonStorage ..) => true
  | _ => false

theorem commonResolved_any (n : Label) :
    (commonResolved cs).any (·.1 == n) = isCommon (expectedResolution (linkContributions cs) n) := by
  apply Bool.eq_iff_iff.mpr
  simp only [commonResolved, List.any_eq_true, List.mem_filterMap, beq_iff_eq]
  constructor
  · rintro ⟨_, ⟨m, -, hm⟩, rfl⟩
    split at hm
    · rename_i s a he; cases hm; rw [he]; rfl
    · cases hm
  · intro h
    cases he : expectedResolution (linkContributions cs) n with
    | none => rw [he] at h; cases h
    | some r =>
      cases r with
      | regular x => rw [he] at h; cases h
      | commonStorage s a =>
        exact ⟨(n, s, a), ⟨n, mem_names_of_res cs he, by rw [he]⟩, rfl⟩

end Build

/-! ## The passes -/

/-- `SymDef.commonValid` with `c`'s label set `ls`. -/
def commonValidFast (ls : Std.HashSet Label) (d : SymDef) : Bool :=
  match d.form with
  | .regular => true
  | .common a => !d.weak && !d.func && 0 < d.size && 0 < a && a &&& (a - 1) == 0 && !ls.contains d.name

def badCommonsFast (cs : List Component) : List LinkError :=
  cs.flatMap fun c =>
    let ls := setOf c.labels
    (c.defs.filter fun d => !commonValidFast ls d).map (LinkError.badCommon ·.name)

theorem badCommonsFast_eq (cs : List Component) : badCommonsFast cs = badCommons cs := by
  (simp only [badCommonsFast, badCommons, commonValidFast, SymDef.commonValid, setOf_contains]) <;> rfl

/-- The names `c` defines by a regular row. -/
def regSet (c : Component) : Std.HashSet Label := setOf ((c.defs.filter (·.form == .regular)).map (·.name))

theorem regSet_contains (c : Component) (l : Label) :
    (regSet c).contains l = c.defs.any (fun e => e.name == l && e.form == .regular) := by
  rw [regSet, setOf_contains]
  apply Bool.eq_iff_iff.mpr
  simp only [List.contains_iff_mem, List.mem_map, List.mem_filter, List.any_eq_true, Bool.and_eq_true,
    beq_iff_eq]
  constructor
  · rintro ⟨e, ⟨he, hf⟩, rfl⟩; exact ⟨e, he, rfl, hf⟩
  · rintro ⟨e, he, rfl, hf⟩; exact ⟨e, ⟨he, hf⟩, rfl⟩

/-- `eraseWith`, reading the index and `c`'s set of regular names `rs`. -/
def eraseFast (ix : LinkIndex) (i : Nat) (rs : Std.HashSet Label) (p : Piece) (c : Component) : Piece :=
  { p with
    foreign := c.foreign
    dirs := p.dirs.map fun d => match d.directive with
      | .label l =>
        if rs.contains l && !ix.keeps i l then ⟨.byteArray ByteArray.empty, d.size⟩ else d
      | _ => d }

theorem eraseFast_eq (cs : List Component) (i : Nat) (p : Piece) (c : Component) :
    eraseFast (LinkIndex.build cs) i (regSet c) p c = eraseWith cs i p c := by
  (simp only [eraseFast, eraseWith, regSet_contains, keeps_build]) <;> rfl

/-- `commonAllocs`, reading the index and the bases grouped by name `cb`. -/
def commonAllocsFast (ix : LinkIndex) (cb : Std.HashMap Label (List (Label × Nat))) : List (Label × Nat × Nat × Nat) :=
  ix.commonResolved.filterMap fun (n, s, _) =>
    match groupOf cb n with
    | [(_, b)] => some (n, s, ix.ourSize n, b)
    | _ => none

theorem commonAllocsFast_eq (commons : List (Label × Nat)) (cs : List Component) :
    commonAllocsFast (LinkIndex.build cs) (groupRev (·.1) ∅ commons) = commonAllocs commons cs := by
  (simp only [commonAllocsFast, commonAllocs, commonResolved_build, groupOf_eq, ourSize_build]) <;> rfl

/-- `commonBaseErrors`, reading the index and the bases grouped by name. -/
def commonBaseErrorsFast (ix : LinkIndex) (cb : Std.HashMap Label (List (Label × Nat))) (commons : List (Label × Nat)) :
    List LinkError :=
  (ix.commonResolved.filterMap fun (n, _, a) =>
    match groupOf cb n with
    | [(_, b)] => if b % a == 0 then none else some (LinkError.commonBase n)
    | _ => some (LinkError.commonBase n)) ++
  ((dedup (commons.map (·.1))).filterMap fun n =>
    if isCommon (ix.res n) then none else some (LinkError.commonBase n))

theorem commonBaseErrorsFast_eq (commons : List (Label × Nat)) (cs : List Component) :
    commonBaseErrorsFast (LinkIndex.build cs) (groupRev (·.1) ∅ commons) commons = commonBaseErrors commons cs := by
  simp only [commonBaseErrorsFast, commonBaseErrors, commonResolved_build, groupOf_eq, dedup_eq, res_build,
    commonResolved_any]
  rfl

/-- The common pieces (`cpsW`). -/
def cpsFast (ix : LinkIndex) (cb : Std.HashMap Label (List (Label × Nat))) : List Piece :=
  (commonAllocsFast ix cb).flatMap fun (n, s, o, b) => commonPiecesFor n s o b

/-- The placed pieces with their owners (`placedW`). -/
def placedFast (ix : LinkIndex) (cb : Std.HashMap Label (List (Label × Nat))) (cs : List Component) :
    List (Piece × Option Nat) :=
  sortBy (·.1.base)
    ((cs.zipIdx.flatMap fun (c, i) =>
      let rs := regSet c
      c.pieces.map fun p => (eraseFast ix i rs p c, some i)) ++
      (cpsFast ix cb).map (·, none))

/-- `linkWithL0`, reading the index. -/
def linkL0Fast (ix : LinkIndex) (cb : Std.HashMap Label (List (Label × Nat))) (cs : List Component) (envRet : Label)
    (prof : Profile) : Linked :=
  let names := ix.names
  let allocs := commonAllocsFast ix cb
  let cps := cpsFast ix cb
  let placed := placedFast ix cb cs
  let wins := names.filterMap fun l =>
    (ix.win l).map fun (x, d) => (ix.foreignOf x.comp, d)
  { pieces := placed.map (·.1)
    externs := wins.filterMap fun (f, d) => if f && d.func then d.arity.map (d.name, ·) else none
    exported := wins.filterMap fun (f, d) => if !f && d.func then some d.name else none
    envRet
    symbols := names.filterMap fun l =>
      match ix.win l with
      | some (_, d) => some d
      | none =>
        match ix.res l with
        | some (.commonStorage s _) => some { name := l, weak := false, func := false, size := s }
        | _ => none
    vols := (cs.filter (!·.foreign)).flatMap Component.ownVols
    relro := []
    profile := prof
    inputs := ix.inputs
    owners := placed.map (·.2)
    commonPieces := cps
    commonTails := allocs.flatMap fun (_, s, o, b) => commonTailFor s o b
    got := gotKept cs
    fixedLoad := cs.any (·.fixedLoad) }

theorem linkL0Fast_eq (commons : List (Label × Nat)) (cs : List Component) (envRet : Label) (prof : Profile) :
    linkL0Fast (LinkIndex.build cs) (groupRev (·.1) ∅ commons) cs envRet prof = linkWithL0 commons cs envRet prof := by
  simp only [linkL0Fast, linkWithL0, placedFast, placedW, cpsFast, cpsW, commonAllocsFast_eq, eraseFast_eq,
    names_build, win_build, res_build, foreignOf_build, inputs_build]
  rfl

def multiFast (ix : LinkIndex) : List LinkError :=
  ix.names.filterMap fun l =>
    if ((ix.defsOf l).filter fun d => d.2.form == .regular && !d.2.weak).length ≤ 1 then none
    else some (LinkError.multiplyDefined l)

theorem multiFast_eq (cs : List Component) : multiFast (LinkIndex.build cs) = multiErrsW cs := by
  (simp only [multiFast, multiErrsW, names_build, defsOf_build]) <;> rfl

/-- `Component.refs` with `c`'s label set `ls`. -/
def refsFast (ls : Std.HashSet Label) (c : Component) : List Label := c.mentions.filter (!ls.contains ·)

theorem refsFast_eq (c : Component) : refsFast (setOf c.labels) c = c.refs := by
  simp only [refsFast, Component.refs, setOf_contains]
  apply List.filter_congr
  intro x _
  simp

def undefFast (ix : LinkIndex) (cs : List Component) : List LinkError :=
  cs.zipIdx.flatMap fun (c, i) =>
    if c.foreign then [] else
      (dedup (refsFast (setOf c.labels) c) |>.filter fun l => (ix.defsOf l).isEmpty).map (LinkError.undefinedRef i)

theorem undefFast_eq (cs : List Component) : undefFast (LinkIndex.build cs) cs = undefErrsW cs := by
  (simp only [undefFast, undefErrsW, refsFast_eq, dedup_eq, defsOf_build]) <;> rfl

def notLabelFast (cs : List Component) : List LinkError :=
  cs.zipIdx.flatMap fun (c, i) =>
    let ls := setOf c.labels
    (c.defs.filter fun d => d.form == .regular && !ls.contains d.name).map fun d => LinkError.defNotLabel i d.name

theorem notLabelFast_eq (cs : List Component) : notLabelFast cs = notLabelErrsW cs := by
  simp only [notLabelFast, notLabelErrsW, setOf_contains]
  congr 1

def twoLabelFast (ix : LinkIndex) (cs : List Component) : List LinkError :=
  cs.zipIdx.flatMap fun (c, i) => if c.foreign then
      let rs := regSet c
      ((dupLabelsFast c.labels).filter fun l => rs.contains l && !ix.keeps i l).map LinkError.duplicateLabel
    else []

theorem twoLabelFast_eq (cs : List Component) : twoLabelFast (LinkIndex.build cs) cs = twoLabelErrs cs := by
  (simp only [twoLabelFast, twoLabelErrs, dupLabelsFast_eq, regSet_contains, keeps_build]) <;> rfl

def noArityFast (ix : LinkIndex) (cs : List Component) : List LinkError :=
  (dedup ((cs.filter (!·.foreign)).flatMap Component.mentions)).filterMap fun l =>
    match ix.win l with
    | some (x, d) =>
      if ix.foreignOf x.comp && d.func && d.arity.isNone then some (LinkError.noArity l)
      else none
    | none => none

theorem noArityFast_eq (cs : List Component) : noArityFast (LinkIndex.build cs) cs = noArityErrsW cs := by
  (simp only [noArityFast, noArityErrsW, dedup_eq, win_build, foreignOf_build]) <;> rfl

/-! ## The checks of the linked program -/

/-- `Linked.wfErrors`, its repeated labels found with a hash set
(`dupLabelsFast`) in place of `take`/`contains`. -/
def wfErrorsFast (L : Linked) : List LinkError :=
  let order := (L.pieces.zip L.pieces.tail).filterMap fun (p, q) =>
    if p.hi ≤ q.base ∧ (p.image = q.image → p.kind.rank ≤ q.kind.rank) then none
    else some (LinkError.layout q.base)
  let high := if L.pieces.all (·.hi ≤ 2 ^ 47) then [] else [LinkError.tooHigh]
  let labels := L.pieces.flatMap Piece.labels
  let dups := (dupLabelsFast labels).map LinkError.duplicateLabel
  let content := L.pieces.filterMap fun p =>
    let ok := p.dirs.all fun d => match p.kind, d.directive with
      | .text, _ => true
      | .bss, .label _ => true
      | .bss, .byteArray arr => arr.size == 0
      | .bss, _ => false
      | _, .instr _ => false
      | _, _ => true
    if ok then none else some (LinkError.content p.base)
  let opq := L.pieces.filterMap fun p =>
    let ok := p.dirs.all fun d => match d.directive with
      | .label _ => true
      | .byteArray arr => arr.size == 0
      | _ => false
    if !p.foreign || ok then none else some (LinkError.notOpaque p.base)
  let arity := L.externs.filterMap fun (g, n) => if n ≤ 6 then none else some (LinkError.arity g)
  let mods := L.pieces.flatMap fun p =>
    p.dirs.flatMap fun d => (Directive.symMods d.directive).map fun (m, l) => LinkError.modifier p.base m l
  order ++ high ++ dups ++ content ++ opq ++ arity ++ mods

theorem wfErrorsFast_eq (L : Linked) : wfErrorsFast L = L.wfErrors := by
  simp only [wfErrorsFast, Linked.wfErrors, dupLabelsFast_eq, dupLabels, List.map_map]
  rfl

/-- The first address of every label of `L` (`Linked.pieceIndex`, one
pass; `labelAddrs_get`). -/
def labelAddrs (L : Linked) : Std.TreeMap Label Int64 :=
  match L.pieces with
  | [] => ∅
  | p :: ps => Linked.pieceIndex ∅ (Int64.ofNat p.base) p.base (p :: ps)

theorem labelAddrs_get (L : Linked) (l : Label) : (labelAddrs L)[l]? = L.addr l := by
  unfold labelAddrs Linked.addr Linked.exe
  cases L.pieces with
  | nil => simp [Linked.labelFrom]
  | cons p ps =>
    simp only [← Linked.pieceIndex_eq, Linked.labelIndex_get, Std.TreeMap.getElem?_emptyc, Option.none_or]

/-- `Linked.readOnlyObjects`, the addresses read off one label index
(`labelAddrs`) and the `.rodata` ranges computed once. -/
def roObjFast (L : Linked) (cs : List Component) : List LinkError :=
  if L.ofKind .rodata = [] then [] else
    let idx := labelAddrs L
    let ro := L.hulls .rodata
    ((cs.filter (!·.foreign)).flatMap Component.writable).filterMap fun (l, n) =>
      match idx[l]? with
      | some a =>
        if ro.all fun r => a.toBitVec.toNat + n ≤ r.1 ∨ r.2 ≤ a.toBitVec.toNat then none
        else some (LinkError.readOnlyObject l)
      | none => none

theorem roObjFast_eq (L : Linked) (cs : List Component) : roObjFast L cs = L.readOnlyObjects cs := by
  simp only [roObjFast, Linked.readOnlyObjects, labelAddrs_get]
  rfl

/-! ## The link -/

/-- **The link with commons in one resolution pass**: `Link.linkWith`
(`linkWithFast_eq`), reading one index of the link (`LinkIndex.build`). -/
def linkWithFast (commons : List (Label × Nat)) (cs : List Component) (envRet : Label) (prof : Profile := .exe) :
    Except (List LinkError) Linked :=
  let bad := badCommonsFast cs
  if !bad.isEmpty then .error bad else
  let ix := LinkIndex.build cs
  let cb := groupRev (·.1) ∅ commons
  let L := linkL0Fast ix cb cs envRet prof
  let errs := multiFast ix ++ undefFast ix cs ++ notLabelFast cs ++ twoLabelFast ix cs ++
    commonBaseErrorsFast ix cb commons ++ noArityFast ix cs ++ wfErrorsFast L ++ envErrsL L prof envRet ++
    roObjFast L cs
  if errs.isEmpty then
    let relro := Linked.relroKept (Linked.relroCandidatesWith cs L.commonPieces) cs L
    .ok { L with relro, envRet := if prof == .lib then freshLabel L.exe.program else envRet }
  else .error errs

/-- **`linkWithFast` is `Link.linkWith`**, on every input: the same
linked program, or the same errors in the same order. -/
theorem linkWithFast_apply (commons : List (Label × Nat)) (cs : List Component) (envRet : Label) (prof : Profile) :
    linkWithFast commons cs envRet prof = Link.linkWith commons cs envRet prof := by
  rw [linkWith_eq]
  simp only [linkWithFast, linkWithErrs, linkWithL, badCommonsFast_eq, linkL0Fast_eq, multiFast_eq, undefFast_eq,
    notLabelFast_eq, twoLabelFast_eq, commonBaseErrorsFast_eq, noArityFast_eq, wfErrorsFast_eq, roObjFast_eq]
  rfl

/-- **`linkWithFast` is `Link.linkWith`**, as functions of all four
arguments. The `@`s matter: unapplied, `linkWithFast = Link.linkWith`
would elaborate with the default `prof := .exe` filled in, a statement
about executables only. -/
theorem linkWithFast_eq : @linkWithFast = @Link.linkWith := by
  funext commons cs envRet prof
  exact linkWithFast_apply commons cs envRet prof

end VerifiedCC.Target.LinkWithFast
