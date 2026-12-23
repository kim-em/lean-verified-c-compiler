/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Target.ImageCheck
import VerifiedCC.Target.CommonEvidence
import VerifiedCC.Target.LinkWithFacts
import VerifiedCC.Target.LinkWithFast

/-!
# The linked-image check of a link with commons (docs/design/COMMON-EVIDENCE.md)

`checkFileCommons` is the common-aware entry of the linked-image check:
the one that admits units with a common-form definition
(`ourCommonNames units` nonempty; the legacy `ImageCheck.checkFile`
refuses them, `commonEntry`). Beside the image, `objdump`'s listing and
the units, it reads an input witness (`CommonEvidence.InputWitness`: the
link's selected static inputs, by occurrence, with their own tables, and
GNU ld's map records about them) and, for each unit, its replayed
object's tables (`UnitObj`). It runs, in this order (section 5.3,
*Which guard reports*), each phase reporting before the next runs:

1. the occurrences' identities (`InputObj.occ`) are distinct; the
   witness is then read in the order of those identities only
   (`canonWitness`);
2. over every selected input (`preStage`): the dynamic refusals of
   section 6 (`dynProblems`), the owners and spellings
   (`ownerProblems`), the input order (`orderOf`, over the relevant
   inputs' rows), and the input forms of section 3.2 (`formProblemsOf`);
3. from here on only the relevant inputs are read (`focusOf`: those
   with a unit's note or an admitted defined row of our names,
   renumbered in order, with their rows and our names' table rows), so
   the verdict does not depend on where the other inputs sit, what
   they are numbered, or where their map rows are
   (`checkFileCommons_unassoc`, settled item 16): intake again on them,
   each unit's input and `UnitIdentity` (`unitProblems`), and the
   association (`associate`);
4. the active assignments (`assignProblems`);
5. the image row of each name (`imageRowOf`; an `STT_COMMON` row is
   read as an object's, by #1102's kind rule, `sameKind`);
6. request validity (`requestProblems`);
7. the provider-kind guard (`kindProblems`);
8. every regular row's placement (`placeRows`);
9. the common allocations (`allocOf`), giving the bases;
10. the model (`modelLink`, the one link, `Link.linkWith` by `linkWithFast_apply`), its own
    errors, and the model-stage problems (`ImageCheck.modelWith`'s,
    on the component list `ours ++ evidence ++ [opaque]`);
11. phase 4 (`phase4Problems`): `commonContribution`, `commonProvider`,
    `commonProviderUnsized`, `commonRow`;
12. the checks after the model (`postProblems`): `LinkCheck.check`, the
    relocations, the read-back, `imageProblems`, the ABI checks, the
    interface, the PIE rules with the winning common alignments
    (obligation (a), section 5.5), the shared exports, and section 6's
    copy into a common allocation.

`checkFileCommons_nil` states what an accepted verdict establishes
(section 5.7): the parse, the placement of our units, the model link
`Link.linkWith commons (ours ++ foreign) envRet = .ok L`, `ImageFacts`,
the model-stage problem lists empty, `CommonEvidence`, the dynamic
refusals' facts and the witness's validity.
-/

namespace VerifiedCC.Target.ImageCommons

open VerifiedCC.Target.X64 VerifiedCC.Target.Link VerifiedCC.Target.LinkCheck VerifiedCC.Target.ImageCheck
open VerifiedCC.Target.CommonEvidence

/-! ## One-pass helpers (section 7) -/

/-- The elements of `xs` without repeats, in order of first occurrence,
in one pass (`mem_dedup`). -/
def dedup {α : Type} [BEq α] [Hashable α] (xs : List α) : List α :=
  (xs.foldl (fun (p : Std.HashSet α × List α) x =>
    if p.1.contains x then p else (p.1.insert x, x :: p.2)) ({}, [])).2.reverse

theorem dedup_go {α : Type} [BEq α] [Hashable α] [LawfulBEq α] [LawfulHashable α] (y : α) :
    ∀ (xs : List α) (s : Std.HashSet α) (acc : List α), (∀ z, s.contains z = true ↔ z ∈ acc) →
      (y ∈ (xs.foldl (fun (p : Std.HashSet α × List α) x =>
        if p.1.contains x then p else (p.1.insert x, x :: p.2)) (s, acc)).2 ↔ y ∈ acc ∨ y ∈ xs)
  | [], s, acc, _ => by simp
  | x :: xs, s, acc, hs => by
    rw [List.foldl_cons]
    by_cases hx : s.contains x = true
    · simp only [hx, ite_true]
      rw [dedup_go y xs s acc hs]
      have hxa := (hs x).mp hx
      constructor
      · rintro (h | h)
        · exact .inl h
        · exact .inr (List.mem_cons_of_mem _ h)
      · rintro (h | h)
        · exact .inl h
        · rcases List.mem_cons.mp h with rfl | h
          · exact .inl hxa
          · exact .inr h
    · simp only [hx, Bool.false_eq_true, ite_false]
      have hs' : ∀ z, (s.insert x).contains z = true ↔ z ∈ x :: acc := fun z => by
        rw [Std.HashSet.contains_insert, Bool.or_eq_true, beq_iff_eq, hs, List.mem_cons]
        exact ⟨fun h => h.elim (fun h => .inl h.symm) .inr, fun h => h.elim (fun h => .inl h.symm) .inr⟩
      rw [dedup_go y xs (s.insert x) (x :: acc) hs']
      simp only [List.mem_cons]
      constructor
      · rintro ((h | h) | h)
        · exact .inr (.inl h)
        · exact .inl h
        · exact .inr (.inr h)
      · rintro (h | h | h)
        · exact .inl (.inr h)
        · exact .inl (.inl h)
        · exact .inr h

theorem mem_dedup {α : Type} [BEq α] [Hashable α] [LawfulBEq α] [LawfulHashable α] {y : α} {xs : List α} :
    y ∈ dedup xs ↔ y ∈ xs := by
  unfold dedup
  rw [List.mem_reverse, dedup_go y xs {} [] (by simp)]
  simp

/-- **A one-pass index** (section 7): the elements of `xs` by key, each
key's in their order in `xs` (`groupBy_getD`). -/
def groupBy {α : Type} (key : α → Label) (xs : List α) : Std.HashMap Label (List α) :=
  xs.foldr (fun x m => m.insert (key x) (x :: m.getD (key x) [])) {}

theorem groupBy_getD {α : Type} (key : α → Label) (n : Label) :
    ∀ xs : List α, (groupBy key xs).getD n [] = xs.filter (key · == n)
  | [] => by simp [groupBy]
  | x :: xs => by
    have ih := groupBy_getD key n xs
    simp only [groupBy, List.foldr_cons] at ih ⊢
    rw [Std.HashMap.getD_insert, List.filter_cons]
    by_cases h : key x = n
    · subst h; simp [ih]
    · simp [h, ih]

/-- The elements of `xs` by a key, each key's in their order in `xs`. -/
def groupByK {α κ : Type} [BEq κ] [Hashable κ] (key : α → κ) (xs : List α) : Std.HashMap κ (List α) :=
  xs.foldr (fun x m => m.insert (key x) (x :: m.getD (key x) [])) {}

theorem groupByK_getD {α κ : Type} [BEq κ] [Hashable κ] [LawfulBEq κ] (key : α → κ) (k : κ) :
    ∀ xs : List α, (groupByK key xs).getD k [] = xs.filter (key · == k)
  | [] => by simp [groupByK]
  | x :: xs => by
    have ih := groupByK_getD key k xs
    simp only [groupByK, List.foldr_cons] at ih ⊢
    rw [Std.HashMap.getD_insert, List.filter_cons]
    by_cases h : key x = k
    · subst h; simp [ih]
    · simp [h, ih]

/-- Whether the elements of `xs` are distinct, in one pass
(`nodup_of_distinctB`). -/
def distinctB {α : Type} [BEq α] [Hashable α] (xs : List α) : Bool :=
  (xs.foldl (fun (p : Std.HashSet α × Bool) x => (p.1.insert x, p.2 && !p.1.contains x)) ({}, true)).2

theorem distinctB_go {α : Type} [BEq α] [Hashable α] [LawfulBEq α] [LawfulHashable α] :
    ∀ (xs : List α) (s : Std.HashSet α) (ok : Bool) (pre : List α), (∀ z, s.contains z = true ↔ z ∈ pre) →
      (xs.foldl (fun (p : Std.HashSet α × Bool) x => (p.1.insert x, p.2 && !p.1.contains x)) (s, ok)).2 = true →
        ok = true ∧ xs.Nodup ∧ ∀ x ∈ xs, x ∉ pre
  | [], _, ok, _, _, h => by simpa using h
  | x :: xs, s, ok, pre, hs, h => by
    rw [List.foldl_cons] at h
    have hs' : ∀ z, (s.insert x).contains z = true ↔ z ∈ x :: pre := fun z => by
      rw [Std.HashSet.contains_insert, Bool.or_eq_true, beq_iff_eq, hs, List.mem_cons, eq_comm]
    obtain ⟨hok, hn, hpre⟩ := distinctB_go xs (s.insert x) _ (x :: pre) hs' h
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hok
    have hx : x ∉ pre := fun hm => by rw [← hs] at hm; rw [hm] at hok; exact Bool.false_ne_true hok.2.symm
    refine ⟨hok.1, List.nodup_cons.mpr ⟨fun hm => hpre x hm (List.mem_cons_self ..), hn⟩, ?_⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact hx
    · exact fun hm => hpre y hy (List.mem_cons_of_mem _ hm)

theorem nodup_of_distinctB {α : Type} [BEq α] [Hashable α] [LawfulBEq α] [LawfulHashable α] {xs : List α}
    (h : distinctB xs = true) : xs.Nodup :=
  (distinctB_go xs {} true [] (fun z => by simp) h).2.1

/-! ## The names and the replayed objects -/

/-- **The names to which a unit of ours contributes a common request**:
the names of the common-form definitions of every unit, in order of
first occurrence (section 1). The driver takes it over every recorded
unit, kept or discarded whole (section 5.6). -/
def ourCommonNames (units : List CompiledUnit) : List Label :=
  dedup (((units.flatMap (·.defs)).filter (·.form != .regular)).map (·.name))

/-- A unit's replayed object, as `UnitIdentity` reads it (section 4):
the note its input must carry (the unit's record, or on the explicit
path a note with the replay's tag), and the replayed object's section
and symbol tables (`STT_SECTION` and `STT_FILE` rows left out). -/
structure UnitObj where
  note : String
  secs : List InputSec
  syms : List InputSym
  deriving Repr, Inhabited

/-! ## ELF constants the input forms read -/

def SHF_MERGE : Nat := 0x10
def SHF_STRINGS : Nat := 0x20
def SHF_GROUP : Nat := 0x200
/-- `SHF_LINK_ORDER`: GNU ld orders such sections by the sections they
link to, not by input order (the ELF gABI, *Sections*). -/
def SHF_LINK_ORDER : Nat := 0x80

/-! ## The canonical order of the occurrences -/

/-- The witness's inputs in the order of their identities
(`InputObj.occ`): the only order the check reads them in. -/
def canonInputs (xs : List InputObj) : List InputObj :=
  xs.mergeSort fun a b => decide (a.occ ≤ b.occ)

/-- The witness with its inputs in canonical order. -/
def canonWitness (w : InputWitness) : InputWitness := { w with inputs := canonInputs w.inputs }

/-- The occurrences' identities are distinct. -/
def occDistinct (w : InputWitness) : Bool := decide (w.inputs.map (·.occ)).Nodup

/-! ## Contributions (section 3.2) -/

/-- The form of an admitted defined input row. -/
inductive WForm where
  | strong
  | weak
  | common (size align : Nat) (large : Bool)
  deriving DecidableEq, Repr, Inhabited

/-- **An admitted defined input row** of one of our names: its
occurrence and that input's spelling, its definition ordinal `nth` (the
input's earlier admitted definitions of the name, in `.symtab` order),
its raw `.symtab` row, its form and whether it is a function. -/
structure WRow where
  occ : Nat
  input : String
  nth : Nat
  sym : InputSym
  form : WForm
  func : Bool
  deriving DecidableEq, Repr, Inhabited

/-- How section 3.2's table reads one non-local row: a defined row with
its form and `func`, a reference, or a refusal with its reason. -/
inductive RowClass where
  | defined (form : WForm) (func : Bool)
  | ref
  | bad (why : String)
  deriving DecidableEq, Repr

/-- **Section 3.2's table** for a non-local row `s` of input `o`. -/
def classify (secs : Array InputSec) (s : InputSym) : RowClass :=
  if s.bind != Elf.STB_GLOBAL && s.bind != Elf.STB_WEAK then .bad s!"binding {s.bind} (STB_GNU_UNIQUE, or another)"
  else if s.type == Elf.STT_TLS || s.type == Elf.STT_GNU_IFUNC then .bad s!"type {s.type} (STT_TLS or STT_GNU_IFUNC)"
  else match s.place with
  | .undef =>
    if [Elf.STT_NOTYPE, Elf.STT_OBJECT, Elf.STT_FUNC, Elf.STT_COMMON].contains s.type then .ref
    else .bad s!"an undefined row of type {s.type}"
  | .common size align large =>
    if s.bind != Elf.STB_GLOBAL then .bad "a weak common"
    else if [Elf.STT_OBJECT, Elf.STT_COMMON, Elf.STT_NOTYPE].contains s.type then .defined (.common size align large) false
    else .bad s!"a common of type {s.type}"
  | .section k v =>
    if ![Elf.STT_OBJECT, Elf.STT_NOTYPE, Elf.STT_FUNC].contains s.type then .bad s!"a defined row of type {s.type}"
    else match secs[k]? with
    | none => .bad s!"section index {k}, which the input does not have"
    | some sec =>
      if sec.flags &&& Elf.SHF_ALLOC == 0 then .bad s!"in the section {sec.name}, which is not allocated"
      else if sec.flags &&& (SHF_MERGE ||| SHF_STRINGS ||| Elf.SHF_COMPRESSED ||| SHF_GROUP) != 0 then
        .bad s!"in the section {sec.name}, which is SHF_MERGE, SHF_STRINGS, SHF_COMPRESSED or SHF_GROUP"
      else if sec.size < v + s.size then .bad s!"past the end of its section {sec.name}"
      else .defined (if s.bind == Elf.STB_WEAK then .weak else .strong) (s.type == Elf.STT_FUNC)
  | .other shndx _ => .bad s!"section index {shndx} (absolute, or another reserved index)"

/-- The non-local rows of the names `ns` of input `o` (`STB_LOCAL` rows
are filtered out first). -/
def ourSyms (ns : Std.HashSet Label) (o : InputObj) : List InputSym :=
  o.syms.filter fun s => s.bind != Elf.STB_LOCAL && ns.contains s.name

/-- The admitted defined rows of `o` among `syms`, numbered per name
(`counts`: the earlier definitions of each name); `secs`, `o`'s
sections as an array, made once per input. -/
def rowsFrom (o : InputObj) (secs : Array InputSec) : Std.HashMap Label Nat → List InputSym → List WRow
  | _, [] => []
  | counts, s :: ss =>
    match classify secs s with
    | .defined form func =>
      let k := counts.getD s.name 0
      { occ := o.occ, input := o.name, nth := k, sym := s, form, func } :: rowsFrom o secs (counts.insert s.name (k + 1)) ss
    | _ => rowsFrom o secs counts ss

/-- **The admitted defined rows of one input** of the names `ns`. -/
def inputRows (ns : Std.HashSet Label) (o : InputObj) : List WRow := rowsFrom o o.secs.toArray {} (ourSyms ns o)

/-- The refused rows of one input (`commonInputForm`). -/
def formProblemsOf (ns : Std.HashSet Label) (o : InputObj) : List Problem :=
  let secs := o.secs.toArray
  (ourSyms ns o).filterMap fun s => match classify secs s with
    | .bad why => some (.commonInputForm o.name s.name why)
    | _ => none

/-! ## The association (section 4) -/

/-- An allocated section's projection, for `UnitIdentity`. -/
def secProj (s : InputSec) : String × Nat × Nat × Nat × Nat := (s.name, s.type, s.flags, s.size, s.align)

/-- How a row's place is compared by `UnitIdentity`: a section by its
name, type and flags with the value; a common with its size, alignment
and `large`; undefined; another index with its value. -/
inductive PlaceProj where
  | undef
  | common (size align : Nat) (large : Bool)
  | section (name : String) (type flags value : Nat)
  | other (shndx value : Nat)
  | unknown (index value : Nat)
  deriving DecidableEq, Repr, Hashable

/-- The section index of a place (0 for any other place). -/
def secIndexOf : InputPlace → Nat
  | .section k _ => k
  | _ => 0

def placeProj (secs : Array InputSec) : InputPlace → PlaceProj
  | .undef => .undef
  | .common s a l => .common s a l
  | .section k v => match secs[k]? with
    | some sec => .section sec.name sec.type sec.flags v
    | none => .unknown k v
  | .other i v => .other i v

/-- A row's projection, for `UnitIdentity`. -/
def symProj (secs : Array InputSec) (s : InputSym) : String × Nat × Nat × Nat × PlaceProj × Nat :=
  (s.name, s.bind, s.type, s.vis, placeProj secs s.place, s.size)

/-- The two lists are equal as multisets, in one pass over each: of
equal length, and each element of `xs` as often in `ys`. -/
def bagEq {β : Type} [BEq β] [Hashable β] (xs ys : List β) : Bool :=
  let count (zs : List β) : Std.HashMap β Nat := zs.foldl (fun m z => m.insert z (m.getD z 0 + 1)) {}
  let cx := count xs
  let cy := count ys
  xs.length == ys.length && cx.toList.all fun (k, c) => cy.getD k 0 == c

/-- **`UnitIdentity`** of a unit's replayed object `u` and an input
`o`: `o` carries exactly the note `u.note`, and the two objects'
allocated sections and symbol rows are equal as multisets of their
projections. -/
def unitIdentity (u : UnitObj) (o : InputObj) : Option String :=
  if o.notes != [u.note] then some s!"its input {o.name} carries the notes {o.notes}, not exactly its own"
  else if !bagEq ((o.secs.filter (·.flags &&& Elf.SHF_ALLOC != 0)).map secProj)
      ((u.secs.filter (·.flags &&& Elf.SHF_ALLOC != 0)).map secProj) then
    some s!"its input {o.name}'s allocated sections are not the replayed object's"
  else if !bagEq (o.syms.map (symProj o.secs.toArray)) (u.syms.map (symProj u.secs.toArray)) then
    some s!"its input {o.name}'s symbol table is not the replayed object's"
  else none

/-! ## The input order (section 3.1) -/

/-- The statements of the memory map, in order of their first kept row,
each with its kept rows' owners and input-section names in order,
grouped by the statement (its map line and text) wherever its rows
sit. -/
def statements (rows : List MapRow) : List ((Nat × String) × List (String × String)) :=
  let kept := rows.filterMap fun r => match r.out, r.stmt with
    | some _, some st => some (st, (r.owner, r.name))
    | _, _ => none
  let byKey := groupByK (·.1) kept
  (dedup (kept.map (·.1))).map fun st => (st, (byKey.getD st []).map (·.2))

/-- The `(input, section name)` pairs of the inputs `xs` whose section of
that name has `SHF_LINK_ORDER`, built once. -/
def linkOrderSecs (xs : List InputObj) : Std.HashSet (String × String) :=
  xs.foldl (fun h o => o.secs.foldl (fun h s =>
    if s.flags &&& SHF_LINK_ORDER != 0 then h.insert (o.name, s.name) else h) h) {}

/-- A selector's text names a sort (`SORT`, `SORT_BY_NAME`, ...). -/
def hasSort (t : String) : Bool := 1 < (t.splitOn "SORT").length

/-- A linker-script wildcard `p` matches the name `s`: `*` any run of
characters, `?` one character, any other character itself. A pattern
with a character class (`[`) matches nothing, so a statement using one is
not read (fails closed). -/
def globMatch : List Char → List Char → Bool
  | [], s => s.isEmpty
  | '*' :: ps, s => globMatch ps s || (match s with
      | [] => false
      | _ :: cs => globMatch ('*' :: ps) cs)
  | '[' :: _, _ => false
  | '?' :: ps, _ :: cs => globMatch ps cs
  | p :: ps, c :: cs => p == c && globMatch ps cs
  | _ :: _, [] => false
termination_by p s => p.length + s.length

/-- The section patterns of a selector line whose file pattern is `*`:
`*(P1 … Pn)`, possibly inside `KEEP (…)`. Any other form (a named file,
`EXCLUDE_FILE`, `INPUT_SECTION_FLAGS`) gives `none`, and the statement's
rows cannot be checked against it. -/
def selectorPatterns (t : String) : Option (List String) :=
  if 1 < (t.splitOn "EXCLUDE_FILE").length || 1 < (t.splitOn "INPUT_SECTION_FLAGS").length then none else
  let toks := ((((t.replace "\t" " ").replace "(" " ( ").replace ")" " ) ").splitOn " ").filter (· ≠ "")
  -- `KEEP (` wrappers, as whole tokens before the selector: a `KEEP`
  -- inside a section pattern (`*(.aKEEPb)`) is part of the pattern.
  let (k, rest) := keepPrefix toks 0
  match rest with
  | "*" :: "(" :: more =>
    let ps := more.takeWhile fun s => s != "(" && s != ")"
    if !ps.isEmpty && more.drop ps.length == List.replicate (k + 1) ")" then some ps else none
  | _ => none
where
  /-- The number of leading `KEEP (` token pairs, and the tokens after them. -/
  keepPrefix : List String → Nat → Nat × List String
    | "KEEP" :: "(" :: r, n => keepPrefix r (n + 1)
    | r, n => (n, r)

/-- Of the rows `rs` (`(owner, input-section name)`) of the statement
`t`, the first whose name none of `t`'s patterns matches, or `("", "")`
when `t`'s patterns cannot be read (`selectorPatterns`); `none` when
every row is one the statement names. -/
def unnamedRow (t : String) (rs : List (String × String)) : Option (String × String) :=
  match selectorPatterns t with
  | none => some ("", "")
  | some ps => rs.find? fun (_, n) => !ps.any fun q => globMatch q.toList n.toList

/-- **The relative order of the relevant occurrences** (their spellings
`rel`, sections from `xs`): read from every `SORT`-free statement with a
row for every one of them, which must list each once and agree on their
order; that order. Else `commonOrderUnknown`. A covering statement with
a row of a relevant input's `SHF_LINK_ORDER` section is refused too:
GNU ld orders those by the sections they link to, whatever the input
order (P22: `*(.ordered)` listed `c.o b.o` for inputs `a.o b.o c.o`).
So is one with a relevant row its patterns do not name, or whose
patterns cannot be read (`unnamedRow`): GNU ld appends an orphan input
section to an existing output section of its name after that section's
last statement, and the map then prints it under that statement's
selector, after the statement's own rows, whatever the input order
(P24). Each statement is read once. -/
def orderOf (xs : List InputObj) (rows : List MapRow) (rel : List String) : Except Problem (List String) :=
  let relSet : Std.HashSet String := Std.HashSet.ofList rel
  let relCount := (dedup rel).length
  let lo := linkOrderSecs xs
  let readings := (statements rows).filterMap fun (st, os) =>
    if hasSort st.2 then none else
    let rs := os.filter (relSet.contains ·.1)
    let listed := rs.map (·.1)
    if (dedup listed).length == relCount then some (st, listed, rs.any lo.contains, unnamedRow st.2 rs) else none
  if let some (st', _, _) := readings.find? (·.2.2.1) then
    .error (.commonOrderUnknown
      s!"the statement {reprStr st'.2} has a relevant input's SHF_LINK_ORDER section, which GNU ld orders by its linked section")
  else
  if let some (st', _, _, u) := readings.find? (·.2.2.2.isSome) then
    .error (.commonOrderUnknown (match u with
      | some (o, n) =>
        if o.isEmpty then s!"the statement {reprStr st'.2} is not a plain *(…) selector, so its rows cannot be checked against it"
        else s!"the statement {reprStr st'.2} lists {o}'s section {n}, which none of its patterns names (an orphan GNU ld appended after it)"
      | none => ""))
  else
  match readings with
  | [] => .error (.commonOrderUnknown
      "no input-section statement without SORT lists every relevant input (a sorted link, or one whose inputs have no common section)")
  | (st, listed, _, _) :: rest =>
    if (dedup listed).length != listed.length then
      .error (.commonOrderUnknown s!"the statement {reprStr st.2} lists a relevant input twice")
    else if rest.any (·.2.1 != listed) then
      .error (.commonOrderUnknown "two input-section statements list the relevant inputs in different orders")
    else .ok listed

/-! ## Intake -/

/-- The owner and spelling rules (section 3.1): every row's owner is a
selected input; a spelling two occurrences share is not one the
evidence reads; no input is LTO intermediate code; an input with a row
of our names has a map row of its own (`--just-symbols`), whatever the
common table says. -/
def ownerProblems (ns : Std.HashSet Label) (w : InputWitness) : List Problem :=
  let names : Std.HashSet String := Std.HashSet.ofList (w.inputs.map (·.name))
  let owners : Std.HashSet String := Std.HashSet.ofList (w.rows.map (·.owner))
  let counts : Std.HashMap String Nat := w.inputs.foldl (fun m o => m.insert o.name (m.getD o.name 0 + 1)) {}
  ((w.rows.filter fun r => !names.contains r.owner).map fun r =>
      Problem.commonInputUnknown s!"the map row {r.name} of {r.owner}, which is not a selected input") ++
  ((w.inputs.filter fun o => o.secs.any (·.name.startsWith ".gnu.lto_")).map fun o =>
      Problem.commonInputUnknown s!"the input {o.name} is LTO intermediate code") ++
  ((w.inputs.filter fun o => (ourSyms ns o).length != 0 && !owners.contains o.name).map fun o =>
      Problem.commonInputUnknown s!"the input {o.name} has a row of our names and no section row in the map (--just-symbols?)") ++
  ((w.inputs.filter fun o => 1 < counts.getD o.name 0 && ((ourSyms ns o).length != 0 || owners.contains o.name)).map
      (·.name) |> dedup |>.map Problem.commonInputAmbiguous)

/-- The inputs carrying each note, in input order, built once. -/
def notesIdx (w : InputWitness) : Std.HashMap String (List InputObj) :=
  w.inputs.foldr (fun o m => (dedup o.notes).foldl (fun m nt => m.insert nt (o :: m.getD nt [])) m) {}

/-- The occurrence carrying each unit's note (`none`: none or several),
in unit order. -/
def noteOccs (w : InputWitness) (objs : List UnitObj) : List (Option InputObj) :=
  let idx := notesIdx w
  objs.map fun o => match idx.getD o.note [] with
    | [i] => some i
    | _ => none

/-- The evidence occurrences: every occurrence carrying no unit's note
with an admitted defined row of our names. -/
def evidenceOccs (ns : Std.HashSet Label) (w : InputWitness) (uo : List (Option InputObj)) : List InputObj :=
  let uocc : Std.HashSet Nat := Std.HashSet.ofList (uo.filterMap (·.map (·.occ)))
  w.inputs.filter fun o => !uocc.contains o.occ && !(inputRows ns o).isEmpty

/-- Each unit's input is the one occurrence carrying its note, and
corresponds to its replayed object (`unitIdentity`; `commonUnitInput`). -/
def unitProblems (w : InputWitness) (units : List CompiledUnit) (objs : List UnitObj) : List Problem :=
  let idx := notesIdx w
  (if units.length != objs.length then
    [.commonUnitInput "" s!"{units.length} units and {objs.length} replayed objects"] else []) ++
  (units.zip objs).filterMap fun (u, o) =>
    match idx.getD o.note [] with
    | [i] => (unitIdentity o i).map (.commonUnitInput u.name ·)
    | [] => some (.commonUnitInput u.name "no selected input carries its record")
    | _ => some (.commonUnitInput u.name "several selected inputs carry its record")

/-- **The association** (section 4): our units' occurrences first, then
the evidence occurrences in the input order `order`. The witness does
not carry one: the check computes it, and the theorems are stated over
it. -/
def associate (uo : List InputObj) (evs : List InputObj) (order : List String) : List (Nat × Nat) :=
  let byName := ofFirst (evs.map fun o => (o.name, o))
  let evOrdered := order.filterMap (byName[·]?)
  (uo.map (·.occ) ++ evOrdered.map (·.occ)).zipIdx.map fun (o, i) => (i, o)

/-! ## The image row (section 5.3, phase 1) -/

/-- The candidate image rows of `n`: the parsed `.symtab`'s defined rows
of the name, less the null row, `STT_SECTION` and `STT_FILE`. -/
def rowCands (f : Elf.File) (n : Label) : List Elf.Symbol :=
  f.symbols.filter fun s =>
    s.index != 0 && s.name == n && s.type != Elf.STT_SECTION && s.type != Elf.STT_FILE && s.defined

/-- `imageRowOf` of the candidate rows `rows` of `n`. -/
def imageRowOfC (rows : List Elf.Symbol) (n : Label) : Except Problem (Option Elf.Symbol) :=
  match rows.filter (·.bind != Elf.STB_LOCAL) with
  | [s] => .ok (some s)
  | _ :: _ :: _ => .error (.commonAllocation n "the image has two non-local defined rows of it")
  | [] =>
    match rows with
    | [] => .ok none
    | [s] => .ok (some s)
    | _ => .error (.commonAllocation n "the image has two local defined rows of it")

/-- **The image row of `n`**, from the parsed `.symtab` (`f.symbols`,
not the reader's): the one defined non-local row; else the one defined
local row; else none. Two candidates are refused (`commonAllocation`).
A local row is selected whatever the visibility our units give `n`, so
that the allocation and placement checks pass it and the model's
`visProblems` judges it: admitted as a hidden name's localisation, a
default name's refused (`defaultLocalized`); the final row's binding
(`finalRowProblems`) admits `STB_LOCAL` only for a hidden name. -/
def imageRowOf (f : Elf.File) (n : Label) : Except Problem (Option Elf.Symbol) :=
  imageRowOfC (rowCands f n) n

/-- The candidate image rows of every name, built once
(`candIdx_getD`). -/
def candIdx (f : Elf.File) : Std.HashMap Label (List Elf.Symbol) :=
  groupBy (·.name) (f.symbols.filter fun s =>
    s.index != 0 && s.type != Elf.STT_SECTION && s.type != Elf.STT_FILE && s.defined)

theorem candIdx_getD (f : Elf.File) (n : Label) : (candIdx f).getD n [] = rowCands f n := by
  unfold candIdx rowCands
  rw [groupBy_getD, List.filter_filter]
  congr 1
  funext s
  cases (s.index != 0) <;> cases (s.name == n) <;> cases (s.type != Elf.STT_SECTION) <;>
    cases (s.type != Elf.STT_FILE) <;> cases s.defined <;> rfl

/-- One name's step of the image rows: its row (`imageRowOf`), of any
type; an `STT_COMMON` row is an object's (`sameKind`, #1102's reader). -/
def imageRowStep (ci : Std.HashMap Label (List Elf.Symbol))
    (m : Std.HashMap Label Elf.Symbol) (n : Label) : Except Problem (Std.HashMap Label Elf.Symbol) := do
  match ← imageRowOfC (ci.getD n []) n with
  | some s => pure (m.insert n s)
  | none => pure m

/-! ## The per-name evidence -/

/-- The evidence the pre-model phases gather, read by the model and
phase 4. -/
structure Gathered where
  /-- Our names (`ourCommonNames`). -/
  names : List Label
  /-- The association, `(component, occurrence)`. -/
  assoc : List (Nat × Nat)
  /-- The admitted defined rows of our names, in component order. -/
  rows : List WRow
  /-- The image row of each name. -/
  imageRows : Std.HashMap Label Elf.Symbol
  /-- The placement of each `(occurrence, section index)` holding a
  regular row: its address and output section. -/
  placed : Std.HashMap (Nat × Nat) (Nat × String)
  /-- The common bases. -/
  bases : List (Label × Nat)
  /-- The size of each common allocation. -/
  allocSizes : List (Label × Nat)

/-- The component of an occurrence (the inverse of the association). -/
def compOf (assoc : List (Nat × Nat)) : Std.HashMap Nat Nat :=
  assoc.foldl (fun m (c, o) => m.insert o c) {}

/-- A row's contribution. -/
def WRow.contribution (r : WRow) : Contribution.Form :=
  match r.form with
  | .strong => .strong
  | .weak => .weak
  | .common s a _ => .common s a

/-- **The witness side of `contributions`** (section 5.3, phase 4): the
rows of `n`, each `(component, nth, contribution, func)`. -/
def witnessCanon (assoc : List (Nat × Nat)) (rows : List WRow) (n : Label) : List (Nat × Nat × Contribution.Form × Bool) :=
  let cm := compOf assoc
  (rows.filter (·.sym.name == n)).map fun r => (cm.getD r.occ 0, r.nth, r.contribution, r.func)

/-- **The model side of `contributions`**: the input definitions of `n`
(`Linked.inputs`, `linkInputs` for `linkWith`), each `(component, nth,
contribution, func)`. -/
def modelCanon (L : Linked) (n : Label) : List (Nat × Nat × Contribution.Form × Bool) :=
  (L.inputs.filter (·.2.name == n)).map fun (x, d) => (x.comp, x.nth, d.contribution.form, d.func)

/-- The predicted resolution of `n` from the witness rows (phase 2). -/
def predict (assoc : List (Nat × Nat)) (rows : List WRow) (n : Label) : Option Resolution :=
  let cm := compOf assoc
  expectedResolution ((rows.filter (·.sym.name == n)).map fun r =>
    (({ comp := cm.getD r.occ 0, name := n, nth := r.nth } : InputDefId),
      ({ name := n, form := r.contribution, func := r.func } : Contribution))) n

/-- The witness row of an input definition. -/
def rowOfId (assoc : List (Nat × Nat)) (rows : List WRow) (x : InputDefId) : Option WRow :=
  let cm := compOf assoc
  rows.find? fun r => r.sym.name == x.name && cm.getD r.occ 0 == x.comp && r.nth == x.nth

/-- The witness rows of `n` from the index `byName` (`groupBy` of the
rows by name), with the components `cm` (`compOf`): `witnessCanon`
(`witnessCanonIdx_eq`). -/
def witnessCanonIdx (cm : Std.HashMap Nat Nat) (byName : Std.HashMap Label (List WRow)) (n : Label) :
    List (Nat × Nat × Contribution.Form × Bool) :=
  (byName.getD n []).map fun r => (cm.getD r.occ 0, r.nth, r.contribution, r.func)

theorem witnessCanonIdx_eq (assoc : List (Nat × Nat)) (rows : List WRow) (n : Label) :
    witnessCanonIdx (compOf assoc) (groupBy (·.sym.name) rows) n = witnessCanon assoc rows n := by
  unfold witnessCanonIdx witnessCanon
  rw [groupBy_getD]

/-- The witness row of an input definition from the index: `rowOfId`
(`rowOfIdx_eq`). -/
def rowOfIdx (cm : Std.HashMap Nat Nat) (byName : Std.HashMap Label (List WRow)) (x : InputDefId) : Option WRow :=
  (byName.getD x.name []).find? fun r => cm.getD r.occ 0 == x.comp && r.nth == x.nth

theorem rowOfIdx_eq (assoc : List (Nat × Nat)) (rows : List WRow) (x : InputDefId) :
    rowOfIdx (compOf assoc) (groupBy (·.sym.name) rows) x = rowOfId assoc rows x := by
  unfold rowOfIdx rowOfId
  rw [groupBy_getD, List.find?_filter]
  congr 1
  funext r
  cases (r.sym.name == x.name) <;> cases ((compOf assoc).getD r.occ 0 == x.comp) <;> cases (r.nth == x.nth) <;> rfl

/-- The predicted resolution of `n` from the index (`predictIdx_eq`). -/
def predictIdx (cm : Std.HashMap Nat Nat) (byName : Std.HashMap Label (List WRow)) (n : Label) : Option Resolution :=
  expectedResolution ((byName.getD n []).map fun r =>
    (({ comp := cm.getD r.occ 0, name := n, nth := r.nth } : InputDefId),
      ({ name := n, form := r.contribution, func := r.func } : Contribution))) n

theorem predictIdx_eq (assoc : List (Nat × Nat)) (rows : List WRow) (n : Label) :
    predictIdx (compOf assoc) (groupBy (·.sym.name) rows) n = predict assoc rows n := by
  unfold predictIdx predict
  rw [groupBy_getD]

/-- The model definition a witness row stands for (section 5.2): a
common is `form := .common align`, `func := false`, `size := st_size`;
a regular row keeps its binding, `func` and input `st_size`. -/
def WRow.toDef (r : WRow) : SymDef :=
  match r.form with
  | .common s a _ => { name := r.sym.name, weak := false, func := false, size := s, form := .common a }
  | .strong => { name := r.sym.name, weak := false, func := r.func, size := r.sym.size }
  | .weak => { name := r.sym.name, weak := true, func := r.func, size := r.sym.size }

/-- **The placement of a section** (section 5.3, phase 2): the one map
row of the occurrence's section `k`, kept, of its `sh_size`, with no
other section of that occurrence of the same name. -/
def placeSection (byOwnerSec : Std.HashMap (String × String) (List MapRow)) (secCount : Std.HashMap (Nat × String) Nat)
    (n : Label) (o : InputObj) (k : Nat) : Except Problem (Nat × String) :=
  match o.secs[k]? with
  | none => .error (.commonInputSection o.name n s!"section index {k}, which the input does not have")
  | some sec =>
    let rs := byOwnerSec.getD (o.name, sec.name) []
    if rs.isEmpty then .error (.commonMapIncomplete n s!"the section {sec.name} of {o.name}")
    else if rs.all (·.out.isNone) then .error (.commonDiscarded n s!"the section {sec.name} of {o.name}")
    else if 1 < secCount.getD (o.occ, sec.name) 0 then
      .error (.commonInputSection o.name n s!"another section of the input is named {sec.name}")
    else match rs with
      | [r] => match r.out with
        | some out =>
          if r.size != sec.size then
            .error (.commonInputSection o.name n s!"the map gives {sec.name} the size {r.size}, not its sh_size {sec.size}")
          else .ok (r.addr, out)
        | none => .error (.commonDiscarded n s!"the section {sec.name} of {o.name}")
      | _ => .error (.commonInputSection o.name n s!"the section {sec.name} has {rs.length} map rows")

/-- The witness's common table, map rows and symbol rows, indexed once
for `allocOf`: the table by name; the rows by index; the symbol rows by
`(row, text)` and by text; the owners of discarded `COMMON` rows; and,
for each `(row, text)`, the symbol row after its first one under the same
row. -/
structure AllocIdx where
  allocs : Std.HashMap Label (List CommonRow)
  rows : Array MapRow
  syms : Std.HashMap (Nat × String) (List SymRow)
  byText : Std.HashMap String (List SymRow)
  discarded : Std.HashSet String
  next : Std.HashMap (Nat × String) SymRow

def allocIdx (w : InputWitness) : AllocIdx :=
  let byRow := groupByK (·.row) w.symRows
  let next := byRow.fold (fun m _ ys => (ys.zip ys.tail).foldl (fun m (y, y') =>
    if m.contains (y.row, y.text) then m else m.insert (y.row, y.text) y') m) {}
  { allocs := groupBy (·.name) w.allocs, rows := w.rows.toArray,
    syms := groupByK (fun y => (y.row, y.text)) w.symRows, byText := groupBy (·.text) w.symRows,
    discarded := w.rows.foldl (fun h r => if r.out.isNone && r.name == "COMMON" then h.insert r.owner else h) {},
    next }

/-- **The common allocation of `n`** (section 5.3, phase 2), of size
`s` and alignment `a`, with the image row `img` and the witness rows of
`n` `rowsOfN`: its base, or why it is not witnessed. -/
def allocOf (f : Elf.File) (ai : AllocIdx) (rowsOfN : List WRow) (n : Label) (s a : Nat)
    (img : Option Elf.Symbol) : Except Problem Nat := do
  let table := ai.allocs.getD n []
  let some c := (match table with | [c] => some c | _ => none)
    | throw (.commonAllocation n s!"the common table has {table.length} rows of it, not one")
  let symOf (i : Nat) := ai.syms.getD (i, n) []
  let rowsWith := (dedup ((ai.byText.getD n []).map (·.row))).filterMap fun i => (ai.rows[i]?).map (·, i)
  let kept := rowsWith.filter fun (r, _) => r.out.isSome && r.name == "COMMON"
  if (rowsWith.any fun (r, _) => r.out.isSome && r.name == "LARGE_COMMON") then
    throw (.commonAllocation n "it is allocated in a LARGE_COMMON row")
  match img with
  | none =>
    if !kept.isEmpty then throw (.commonAllocation n "the kept allocation has no final symbol in the image")
    else if ai.discarded.contains c.file then
      throw (.commonDiscarded n s!"the COMMON row of {c.file}")
    else throw (.commonMapIncomplete n s!"the COMMON row of {c.file}")
  | some sym =>
    unless Elf.SHN_UNDEF < sym.shndx && sym.shndx < Elf.SHN_LORESERVE do
      throw (.commonAllocation n "its image symbol is not in an ordinary section")
    let b := sym.value
    let (r, i) ← match kept with
      | [x] => pure x
      | _ => throw (.commonAllocation n s!"{kept.length} kept COMMON rows have a symbol row of it, not one")
    let ys := symOf i
    unless ys.length == 1 && ys.all (·.addr == b) do
      throw (.commonAllocation n "its symbol row is not one, at the image symbol's address")
    unless r.addr ≤ b && b + s ≤ r.addr + r.size do
      throw (.commonAllocation n "its extent is not inside its COMMON row")
    -- The next symbol row of the COMMON row after `n`'s, whatever its name.
    match ai.next[(i, n)]? with
    | some y => unless b + s ≤ y.addr do throw (.commonAllocation n s!"the next symbol {y.text} starts inside it")
    | none => pure ()
    unless rowsOfN.any fun x => x.input == r.owner && (x.form matches .common ..) do
      throw (.commonAllocation n s!"its COMMON row's owner {r.owner} has no common request of it")
    let some sec := f.sections[sym.shndx]? | throw (.commonAllocation n "its image section is missing")
    unless sec.name == r.out.getD "" && sec.addr ≤ b && b + s ≤ sec.addr + sec.size && sec.type == Elf.SHT_NOBITS &&
        sec.alloc && sec.write && !sec.tls do
      throw (.commonAllocation n s!"its image section {sec.name} is not its COMMON row's writable NOBITS output section holding it")
    unless c.size == s && c.file == r.owner do
      throw (.commonAllocation n s!"the common table's row ({c.size} bytes, {c.file}) is not the allocation's")
    unless b % a == 0 do throw (.commonAllocation n s!"its base {Elf.hex b} is not a multiple of its alignment {a}")
    pure b

/-! ## The pre-model phases -/

/-- A phase that reports its problems, if any, and stops the check. -/
def need (ps : List Problem) : Except (List Problem) Unit := if ps.isEmpty then .ok () else .error ps

/-- `.dynsym` by index, the first row of each, built once (`dynIndex_get`). -/
def dynIndex (f : Elf.File) : Std.HashMap Nat Elf.Symbol := ofFirst (f.dynsyms.map fun s => (s.index, s))

theorem dynIndex_get (f : Elf.File) (i : Nat) : (dynIndex f)[i]? = f.dynsyms.find? (·.index == i) := by
  rw [dynIndex, ofFirst_get, List.find?_map, Option.map_map]
  exact Option.map_id'

/-- **The dynamic refusals** (section 6), on the parsed ELF, for every
name of `names`, whatever its resolution: a shared object
(`commonShared`); the name in `.dynsym` (`commonDynamic`); an
`R_X86_64_COPY` relocation naming it (`commonCopy`). All are reported. -/
def dynProblems (f : Elf.File) (names : List Label) : List Problem :=
  let ns : Std.HashSet Label := Std.HashSet.ofList names
  let dyn : Std.HashSet Label := f.dynsyms.foldl (fun h s => if s.index != 0 then h.insert s.name else h) {}
  let byIndex := dynIndex f
  let copies := (f.dynRelocs.flatMap (·.relocs)).filterMap fun r =>
    if r.type == 5 then (byIndex[r.sym]?).map (·.name) else none
  (if f.isShared then [.commonShared] else []) ++
    (names.filter dyn.contains).map .commonDynamic ++
    ((dedup (copies.filter ns.contains)).map .commonCopy)

/-- **The active assignments** to our names (`commonAssigned`). -/
def assignProblems (ns : Std.HashSet Label) (w : InputWitness) : List Problem :=
  (dedup ((w.assigns.filter fun a => ns.contains a.target).map (·.target))).map .commonAssigned

/-- **Request validity** (section 5.3, phase 1): every common request of
our names, winning or losing, has a positive size and a power-of-two
alignment (`SymDef.commonValid`'s conditions), else `linkWith`'s own
`badCommon`. -/
def requestProblems (rows : List WRow) : List Problem :=
  (rows.filterMap fun r => match r.form with
    | .common s a _ => if 0 < s && 0 < a && a &&& (a - 1) == 0 then none else some r.sym.name
    | _ => none) |> dedup |>.map (.link ∘ .badCommon)

/-- **The provider-kind guard** (section 5.3, phase 2): a predicted
regular winner that is `STT_FUNC`, or `STT_NOTYPE` with a function
contract (`fnNames`: the `--foreign` contracts and our prototypes), is
refused (`commonProviderKind`). -/
def kindProblems (cm : Std.HashMap Nat Nat) (byName : Std.HashMap Label (List WRow)) (fnNames : Std.HashSet Label)
    (names : List Label) : List Problem :=
  names.filterMap fun n => match predictIdx cm byName n with
    | some (.regular x) => match rowOfIdx cm byName x with
      | some r =>
        if r.sym.type == Elf.STT_FUNC || (r.sym.type == Elf.STT_NOTYPE && fnNames.contains n) then
          some (.commonProviderKind n)
        else none
      | none => none
    | _ => none


/-- **Every regular row's placement** (section 5.3, phase 2), losers
included: each `(occurrence, section index)` holding one, placed once. -/
def placeRows (w : InputWitness) (rows : List WRow) : Except Problem (Std.HashMap (Nat × Nat) (Nat × String)) := do
  let byOwnerSec := groupByK (fun r : MapRow => (r.owner, r.name)) w.rows
  let secCount : Std.HashMap (Nat × String) Nat := w.inputs.foldl (fun m o =>
    o.secs.foldl (fun m s => m.insert (o.occ, s.name) (m.getD (o.occ, s.name) 0 + 1)) m) {}
  let byOcc : Std.HashMap Nat InputObj := w.inputs.foldl (fun m o => m.insert o.occ o) {}
  rows.foldlM (fun m r => match r.sym.place, byOcc[r.occ]? with
    | .section k _, some o =>
      if m.contains (r.occ, k) then pure m
      else do
        let p ← placeSection byOwnerSec secCount r.sym.name o k
        pure (m.insert (r.occ, k) p)
    | _, _ => pure m) {}

/-- **The pre-model phases** (sections 3, 4, 6 and 5.3's phases 1 and 2,
in the order of *Which guard reports*): the evidence they gather, or the
first phase's problems. `fnNames` are the names with a function contract
(the `--foreign` contracts and our prototypes). -/
def gather (f : Elf.File) (units : List CompiledUnit) (fnNames : Std.HashSet Label) (w : InputWitness)
    (objs : List UnitObj) : Except (List Problem) Gathered := do
  let names := ourCommonNames units
  let ns : Std.HashSet Label := Std.HashSet.ofList names
  need (dynProblems f names)
  need (ownerProblems ns w)
  let uo := noteOccs w objs
  let evs := evidenceOccs ns w uo
  let order ← (orderOf w.inputs w.rows (uo.filterMap (·.map (·.name)) ++ evs.map (·.name))).mapError ([·])
  need (w.inputs.flatMap (formProblemsOf ns))
  need (unitProblems w units objs)
  let assoc := associate (uo.filterMap id) evs order
  -- Injective, checked before any component is built: two units' replays
  -- can name one selected input (each lookup finding it once).
  need (if distinctB (assoc.map (·.2)) then [] else
    [.commonUnitInput "" "two units, or a unit and an evidence input, are associated with one selected input"])
  need (if (order.filterMap ((ofFirst (evs.map fun o => (o.name, o)))[·]?)).length == evs.length then []
    else [.commonOrderUnknown "the evidence inputs' spellings are not unique in the input order"])
  need (assignProblems ns w)
  let ci := candIdx f
  let imageRows ← (names.foldlM (imageRowStep ci) {}).mapError ([·])
  let byOcc : Std.HashMap Nat InputObj := w.inputs.foldl (fun m o => m.insert o.occ o) {}
  let rows := assoc.flatMap fun (_, o) => match byOcc[o]? with
    | some i => inputRows ns i
    | none => []
  let cm := compOf assoc
  let byName := groupBy (·.sym.name) rows
  need (requestProblems rows)
  need (kindProblems cm byName fnNames names)
  let placed ← (placeRows w rows).mapError ([·])
  let ai := allocIdx w
  let allocs ← (names.filterMapM fun n => match predictIdx cm byName n with
    | some (.commonStorage s a) => do
      let b ← allocOf f ai (byName.getD n []) n s a imageRows[n]?
      pure (some (n, b, s))
    | _ => pure none).mapError ([·])
  pure { names, assoc, rows, imageRows, placed, bases := allocs.map fun (n, b, _) => (n, b),
         allocSizes := allocs.map fun (n, _, s) => (n, s) }

/-! ## The model (section 5.2) -/

/-- **The model's link**: the one link of the check, the one-pass
`LinkWithFast.linkWithFast`, equal to the trusted `Link.linkWith`
(`linkWithFast_apply`; an executable's profile: `dynProblems` refuses a
shared object). -/
def modelLink (commons : List (Label × Nat)) (cs : List Component) (envRet : Label) :
    Except (List LinkError) Linked :=
  LinkWithFast.linkWithFast commons cs envRet

/-- The model a link with commons is checked against: our placed units,
the evidence components, the opaque one, the common bases, the foreign
symbols outside our pieces and the reserved ranges, and the link. -/
structure CommonModel where
  ours : List Component
  evs : List Component
  opq : Component
  commons : List (Label × Nat)
  fsyms : List RawSym
  L : Linked

/-- The model's components, `ours ++ evidence ++ [opq]`. -/
def CommonModel.cs (M : CommonModel) : List Component := M.ours ++ M.evs ++ [M.opq]

/-- The foreign components, `evidence ++ [opq]`. -/
def CommonModel.foreign (M : CommonModel) : List Component := M.evs ++ [M.opq]

/-- An evidence occurrence's pieces (section 5.2), from its witness rows
`rs`: one per section holding a regular row of our names, as placed,
opaque, of the kind of the image's output section, with one label per
distinct `(name, offset)`. Rows of one name at two places are refused
(`commonInputSection`). Each piece comes with its base and size. -/
def evidencePieces (R : RawImage) (g : Gathered) (rs : List WRow) (o : InputObj) :
    Except Problem (List (Nat × Nat × SecKind × List (Label × Nat))) := do
  let regs := rs.filterMap fun r => match r.sym.place with
    | .section k v => some (r.sym.name, k, v)
    | _ => none
  -- One place per name: the first row of a name with two places.
  let first : Std.HashMap Label (Nat × Nat) := regs.foldl (fun m (n, k, v) =>
    if m.contains n then m else m.insert n (k, v)) {}
  let twice : Std.HashSet Label := regs.foldl (fun h (n, k, v) =>
    if first[n]? != some (k, v) then h.insert n else h) {}
  match regs.find? fun (n, _, _) => twice.contains n with
  | some (n, _, _) => throw (.commonInputSection o.name n "rows of it at two places of one input")
  | none => pure ()
  let byK := groupByK (·.2.1) regs
  (dedup (regs.map (·.2.1))).mapM fun k => do
    let some sec := o.secs[k]? | throw (.commonInputSection o.name "" s!"section index {k}")
    let some (a, out) := g.placed[(o.occ, k)]? | throw (.commonInputSection o.name "" s!"section {sec.name} is not placed")
    let some kind := (R.sections.find? (·.name == out)).bind (·.kind)
      | throw (.commonInputSection o.name "" s!"its output section {out} is not one of the image's, or has no model kind")
    let labels := dedup ((byK.getD k []).map fun (n, _, v) => (n, v))
    pure (a, sec.size, kind, labels)

/-- The ranges `[a, b)` of `xs` that are nonempty, sorted by start and
merged where they meet or overlap, for `inRanges` (as `rangesOf`). -/
def rangesOfList (xs : List (Nat × Nat)) : Array (Nat × Nat) :=
  (sortByFast (·.1) (xs.filter fun (a, b) => a < b)).foldl
    (fun acc (b, h) =>
      match acc.back? with
      | some (b', h') => if b ≤ h' then acc.pop.push (b', max h h') else acc.push (b, h)
      | none => acc.push (b, h)) #[]

/-- The evidence pieces' nonempty extents, sorted by start, with the
component of each by its start; refused if two overlap
(`commonInputSection`, naming both input sections by `ident`: a
component and a piece's start give its input and section name), so an
address lies in at most one, the last starting at or below it
(`lastAtOrBelow`). -/
def evidenceExtents (ident : Nat → Nat → String × String)
    (evPieces : List (List (Nat × Nat × SecKind × List (Label × Nat)))) :
    Except Problem (Array (Nat × Nat) × Std.HashMap Nat Nat) := do
  let xs := evPieces.zipIdx.flatMap fun (ps, j) => ps.filterMap fun (a, sz, _, ls) =>
    if 0 < sz then some (a, a + sz, j, (ls.head?.map (·.1)).getD "") else none
  let sorted : Array (Nat × Nat × Nat × Label) := (sortByFast (·.1) xs).toArray
  for i in [1:sorted.size] do
    let (a, _, j, n) := sorted[i]!
    let (a', _, j', n') := sorted[i - 1]!
    if a < sorted[i - 1]!.2.1 then
      let (o, sn) := ident j a
      let (o', sn') := ident j' a'
      throw (.commonInputSection o n
        s!"its section {sn} at {Elf.hex a} overlaps {o'}'s section {sn'} (of {n'}) at {Elf.hex a'}")
  pure (sorted.map fun (a, b, _) => (a, b), sorted.foldl (fun m (a, _, j, _) => m.insert a j) {})

/-- **The external names of a foreign input** (`Component.extSyms` of
its evidence component): the names of its non-local (not `STB_LOCAL`)
undefined `.symtab` rows, each once, in the order of the table. Every
non-local relocation target the input does not define is such a row,
but a row may be named by no relocation (`ld -r -u n` writes one), so
the list may hold names the input does not reference. -/
def inputExtSyms (o : InputObj) : List Label :=
  dedup ((o.syms.filter fun s => s.bind != Elf.STB_LOCAL && s.place == .undef).map (·.name))

/-- **The external names of the components built from inputs, checked**:
each pair's component lists exactly its input's (`inputExtSyms`), so a
component cannot claim names other than its input's. -/
def extSymsProblems (pairs : List (InputObj × Component)) : List Problem :=
  pairs.filterMap fun (o, c) =>
    let want := inputExtSyms o
    if c.extSyms == want then none else some (.foreignExtSyms o.name c.extSyms want)

/-- **The model of a link with commons** (section 5.2): the placed units,
the evidence components, the opaque component (today's foreign pieces
less our pieces and the reserved ranges, with today's definitions less
our names and the symbols in reserved ranges), `modelLink` of them with
the common bases, and the model-stage problems, which `modelWith`
reports today, on the full component list. Every per-name and
per-address lookup is through an index built once. -/
def modelCommons (f : Elf.File) (R : RawImage) (units : List CompiledUnit) (contracts : List ForeignFn)
    (envRet : Label) (w : InputWitness) (g : Gathered) : Except (List Problem) (List Problem × CommonModel) := do
  let ns : Std.HashSet Label := Std.HashSet.ofList g.names
  let syms := f.definedSymbols
  let ours ← (units.mapM (place f.sections syms)).mapError ([·])
  let ourPieces := ours.flatMap (·.pieces)
  let ourRanges := rangesOf ourPieces
  let strongOurs : Std.HashSet Label := Std.HashSet.ofList (units.flatMap fun u => (u.defs.filter (!·.weak)).map (·.name))
  let weakOurs := units.flatMap fun u => (u.defs.filter (·.weak)).map (·.name)
  let byOcc : Std.HashMap Nat InputObj := w.inputs.foldl (fun m o => m.insert o.occ o) {}
  let rowsByOcc := groupByK (·.occ) g.rows
  let k := units.length
  let evOccs := (g.assoc.filter (k ≤ ·.1)).filterMap fun (_, o) => byOcc[o]?
  let evPieces ← (evOccs.mapM fun o => evidencePieces R g (rowsByOcc.getD o.occ []) o).mapError ([·])
  -- An evidence piece's input and section name, for the overlap refusal.
  let ident (j a : Nat) : String × String := match evOccs[j]? with
    | some o => (o.name, (((List.range o.secs.length).find? fun i =>
        (g.placed[(o.occ, i)]?).map (·.1) == some a).bind (o.secs[·]?)).elim "" (·.name))
    | none => ("", "")
  let (evArr, evStart) ← (evidenceExtents ident evPieces).mapError ([·])
  let sizes : Std.HashMap Label Nat := ofFirst g.allocSizes
  let allocIvs := g.bases.filterMap fun (n, b) => (sizes[n]?).map fun s => (b, b + s)
  let allocRanges := rangesOfList allocIvs
  let evIvs := evPieces.flatten.map fun (a, sz, _, _) => (a, a + sz)
  let inForeign (v : Nat) := !inRanges ourRanges v && !inRanges allocRanges v &&
    R.sections.any fun s => s.addr ≤ v && v < s.addr + s.size
  let localNames : Std.HashSet String := syms.foldl (fun h s =>
    if s.bind == Elf.STB_LOCAL then h.insert s.name else h) {}
  let nonLocal : Std.HashSet String := f.symbols.foldl (fun h s =>
    if s.index != 0 && s.bind != Elf.STB_LOCAL then h.insert s.name else h) {}
  let dynNames : Std.HashSet String := f.dynsyms.foldl (fun h s => if s.index != 0 then h.insert s.name else h) {}
  let localised : Std.HashSet String := R.symbols.foldl (fun h s =>
    if localNames.contains s.name && !nonLocal.contains s.name && !dynNames.contains s.name then h.insert s.name
    else h) {}
  let fsyms := R.symbols.filter fun s => (f.isShared || !localised.contains s.name) && !ns.contains s.name &&
    !strongOurs.contains s.name && inForeign s.value
  let decls : Std.HashMap Label ForeignFn := ofFirst (contracts.map fun c => (c.name, c))
  -- A contract makes only an `STT_NOTYPE` label a function, as in
  -- `ImageCheck.modelWith` (#1102): an object, or a symbol of any other
  -- type, is not made one.
  let fdef (s : RawSym) : SymDef :=
    let decl := (decls[s.name]?).map (·.arity)
    { name := s.name, weak := s.weak, func := s.func || (decl.isSome && s.notype), size := s.size, arity := decl }
  -- The evidence piece holding an address (by its start), and its component.
  let pieceAt (v : Nat) : Option Nat := match lastAtOrBelow evArr v evArr.size 0 evArr.size with
    | some (a, b) => if a ≤ v && v < b then some a else none
    | none => none
  let evAt (v : Nat) : Option Nat := (pieceAt v).bind (evStart[·]?)
  let envLabel ← match syms.filter (·.name == envRet) with
    | [s] => pure (if fsyms.any (·.name == envRet) then [] else [(envRet, s.value)])
    | _ => throw [Problem.envRetMissing envRet]
  let symsAt := groupByK (fun (_, j) => j) (fsyms.filterMap fun s => (evAt s.value).map (s, ·))
  let labelsAt := groupByK (fun (_, a) => a) ((fsyms.map (fun s => (s.name, s.value)) ++ envLabel).filterMap
    fun (l, v) => (pieceAt v).map ((l, v), ·))
  let evs : List Component := (evOccs.zip evPieces).zipIdx.map fun ((o, ps), j) =>
    { foreign := true, relro := [], extSyms := inputExtSyms o,
      defs := ((rowsByOcc.getD o.occ []).map WRow.toDef) ++ (symsAt.getD j []).map (fdef ·.1),
      pieces := ps.map fun (a, sz, kind, ls) =>
        opaquePiece kind a sz (sortByFast (·.2)
          (ls ++ (if 0 < sz then labelsAt.getD a [] else []).map fun ((l, v), _) => (l, v - a))) }
  let reserved : List Piece := (evIvs ++ allocIvs).map fun (a, b) =>
    { foreign := true, kind := .bss, base := a, dirs := [blank (b - a)] }
  let opSyms := fsyms.filter fun s => (evAt s.value).isNone
  let opq : Component :=
    { foreign := true,
      pieces := foreignPiecesFast R (ourPieces ++ reserved) (opSyms.map (fun s => (s.name, s.value)) ++
        envLabel.filter fun x => (evAt x.2).isNone),
      defs := opSyms.map fdef, relro := (relroRanges f).filter fun (lo, hi) => lo < hi,
      extSyms := imageExtSyms f (rangesOf (ourPieces ++ reserved)) (opSyms.map (·.name)) }
  let cs := ours ++ evs ++ [opq]
  let fdefs := fsyms.map fdef
  let funcs : Std.HashSet Label := Std.HashSet.ofList ((fdefs.filter (·.func)).map (·.name))
  let missing := contracts.filter (fun g => !funcs.contains g.name) |>.map (Problem.foreignMissing ·.name)
  let code := foreignCodeLabels R fsyms (piecesCallees ourPieces) ++ [envRet]
  let missing := foreignConflicts contracts ++ missing ++ contractProblems ours code contracts ++
    extSymsProblems (evOccs.zip evs) ++
    visProblems syms units cs f.isShared localised f.isDynamic ++
    weakTies fsyms weakOurs ++
    -- Our names are phase 4's (`finalRowProblems`): left out of the scan
    -- (a name's winner reads only its own definitions).
    symTypeProblems syms (cs.map fun c => if c.foreign then c else { c with defs := c.defs.filter (!ns.contains ·.name) }) ++
    (alignErrors (placements units ours)).map .image
  match modelLink g.bases cs envRet with
  | .ok L =>
    pure (missing ++ (opq.relro.filter (!L.relro.contains ·)).map (fun (lo, hi) => .relroDropped lo hi),
      { ours, evs, opq, commons := g.bases, fsyms, L })
  | .error es => throw (missing ++ linkProblems R (cs.flatMap (·.pieces)) es)

/-! ## Phase 4: after the model (section 5.3) -/

/-- The model's rows by name, built once from `L.inputs`. -/
def modelIndex (L : Linked) : Std.HashMap Label (List (InputDefId × SymDef)) := groupBy (·.2.name) L.inputs

/-- The resolution of `n` from the index: `Linked.resolution`
(`indexResolution_eq`). -/
def indexResolution (idx : Std.HashMap Label (List (InputDefId × SymDef))) (n : Label) : Option Resolution :=
  expectedResolution ((idx.getD n []).map fun (x, d) => (x, d.contribution)) n

theorem expectedResolution_filter (cs : List (InputDefId × Contribution)) (n : Label) :
    expectedResolution (cs.filter (·.2.name == n)) n = expectedResolution cs n := by
  unfold expectedResolution
  rw [List.filter_filter]
  simp only [Bool.and_self]

theorem indexResolution_eq (L : Linked) (n : Label) : indexResolution (modelIndex L) n = L.resolution n := by
  unfold indexResolution modelIndex Linked.resolution
  rw [groupBy_getD]
  conv => rhs; rw [← expectedResolution_filter, List.filter_map]
  congr 2

/-- The model side of `contributions` from the index: `modelCanon`
(`indexCanon_eq`). -/
def indexCanon (idx : Std.HashMap Label (List (InputDefId × SymDef))) (n : Label) :
    List (Nat × Nat × Contribution.Form × Bool) :=
  (idx.getD n []).map fun (x, d) => (x.comp, x.nth, d.contribution.form, d.func)

theorem indexCanon_eq (L : Linked) (n : Label) : indexCanon (modelIndex L) n = modelCanon L n := by
  unfold indexCanon modelIndex modelCanon
  rw [groupBy_getD]

/-- The common alignments of the link (obligation (a), section 5.5): for
each name with a common-form input definition whose resolution is
common storage, its alignment, foreign requests included. -/
def commonAligns (L : Linked) (idx : Std.HashMap Label (List (InputDefId × SymDef))) : List (Label × Nat) :=
  (dedup ((L.inputs.filter (·.2.form != .regular)).map (·.2.name))).filterMap fun n =>
    match indexResolution idx n with
    | some (.commonStorage _ a) => some (n, a)
    | _ => none

/-- **The kind rule of the reader** (`Elf.objType`, #1102) on a final
row's type: the expected type `t`, or both object types (`STT_OBJECT`,
`STT_COMMON`): an allocated `STT_COMMON` row is an object's, as on
every reader path. -/
def sameKind (u t : Nat) : Bool := u == t || (Elf.objType u && Elf.objType t)

/-- **The final row** of `n` (section 5.3, phase 4, `commonRow`): the
image row `sym` is at the model's address, of the size `size` (which is
also the model's symbol's), `STB_GLOBAL` (or `STB_LOCAL` for a hidden
name of ours), of the kind of `type` (`sameKind`, #1102: on both paths, so a
regular `STT_OBJECT` winner's final row may be `STT_COMMON`, the gABI's
object kind; settled item 23), and the reader's row passes
`LinkCheck.symOkWith` against the model's symbol (`isExt`: the model's
external functions, `extMap`). -/
def finalRowProblems (m : Std.HashMap Label Int64) (isExt : Label → Bool)
    (symIdx : Std.HashMap Label SymDef) (rIdx : Std.HashMap String RawSym) (hidden : Std.HashSet Label)
    (n : Label) (sym : Elf.Symbol) (size type : Nat) : List Problem :=
  if (m[n]?).map (·.toBitVec.toNat) != some sym.value then [.commonRow n "the image row is not at the model's address"]
  else if sym.size != size then [.commonRow n s!"its st_size is {sym.size}, not {size}"]
  else if (symIdx[n]?).map (·.size) != some size then [.commonRow n "the model's symbol has another size"]
  else if !(sym.bind == Elf.STB_GLOBAL || (sym.bind == Elf.STB_LOCAL && hidden.contains n)) then
    [.commonRow n s!"its binding is {sym.bind}, not STB_GLOBAL"]
  else if !sameKind sym.type type then [.commonRow n s!"its type is {sym.type}, not of the kind of {type}"]
  else match symIdx[n]? with
    | some d =>
      if symOkWith (rIdx[·]?) (m[·]?) isExt d then []
      else [.commonRow n "the reader's row of it fails the symbol comparison with the model's"]
    | none => [.commonRow n "the model has no symbol of it"]

/-- **The final row's type for a regular winner** of an evidenced name
(phase 4), from its input row's type `t` and input section `isec`: the
input row's own type, except that an untyped (`STT_NOTYPE`) row in a
non-executable section gives an `STT_OBJECT` final row. GNU ld 2.41
merges the type of our common request (an object's) into the winning
definition's: probe P23 (`.globl x; .size x,4` with no `.type`, in
`.data`, `.rodata` or `.bss`, beside `.comm x,4,4`, in both input
orders) wrote `OBJECT` every time. The rule is no wider than the probe
needs: an untyped row in an executable section keeps `STT_NOTYPE`, so
a final `STT_OBJECT` row there is refused (`commonRow`). -/
def winnerOutType (t : Nat) (isec : InputSec) : Nat :=
  if t == Elf.STT_NOTYPE && isec.flags &&& Elf.SHF_EXECINSTR == 0 then Elf.STT_OBJECT else t

/-- The key of an input definition in `provIndex`. -/
def idKey (x : InputDefId) : Nat × String × Nat := (x.comp, x.name, x.nth)

/-- The model's input definitions by `InputDefId`, the first of each,
built once (`provIndex_eq`: the provider lookup). -/
def provIndex (L : Linked) : Std.HashMap (Nat × String × Nat) SymDef :=
  ofFirst (L.inputs.map fun (x, d) => (idKey x, d))

theorem provIndex_eq {L : Linked} {n : Label} {x : InputDefId} (h : L.resolution n = some (.regular x)) :
    (provIndex L)[idKey x]? = L.providerDef n := by
  unfold provIndex Linked.providerDef winningRow
  unfold Linked.resolution at h
  rw [h, ofFirst_get, List.find?_map, Option.map_map]
  have hp : ((fun p : (Nat × String × Nat) × SymDef => p.1 == idKey x) ∘
      fun q : InputDefId × SymDef => (idKey q.1, q.2)) = fun q => q.1 == x := by
    funext q
    rcases q with ⟨⟨c1, n1, t1⟩, d⟩
    rcases x with ⟨c2, n2, t2⟩
    show ((c1, n1, t1) == (c2, n2, t2)) =
      (({ comp := c1, name := n1, nth := t1 } : InputDefId) == { comp := c2, name := n2, nth := t2 })
    rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
    constructor
    · intro h; cases h; rfl
    · intro h; cases h; rfl
  rw [hp]
  rfl

/-- The `(component, base)` pairs of the model's pieces with an owner,
built once (`ownerBases_contains`). -/
def ownerBases (L : Linked) : Std.HashSet (Nat × Nat) :=
  (L.pieces.zip L.owners).foldl (fun s (p, o) => match o with | some c => s.insert (c, p.base) | none => s) {}

theorem ownerBases_go (c a : Nat) : ∀ (xs : List (Piece × Option Nat)) (s : Std.HashSet (Nat × Nat)),
    (xs.foldl (fun s (p, o) => match o with | some c => s.insert (c, p.base) | none => s) s).contains (c, a) = true ↔
      s.contains (c, a) = true ∨ (xs.any fun (p, o) => o == some c && p.base == a) = true
  | [], s => by simp
  | (p, o) :: xs, s => by
    rw [List.foldl_cons, ownerBases_go c a xs, List.any_cons]
    cases o with
    | none => simp
    | some c' =>
      simp only [Std.HashSet.contains_insert, Bool.or_eq_true, beq_iff_eq, Prod.mk.injEq, Option.some.injEq,
        Bool.and_eq_true]
      constructor
      · rintro ((⟨h1, h2⟩ | h) | h)
        · exact .inr (.inl ⟨h1, h2⟩)
        · exact .inl h
        · exact .inr (.inr h)
      · rintro (h | ⟨h1, h2⟩ | h)
        · exact .inl (.inr h)
        · exact .inl (.inl ⟨h1, h2⟩)
        · exact .inr h

theorem ownerBases_contains (L : Linked) (c a : Nat) :
    (ownerBases L).contains (c, a) = (L.pieces.zip L.owners).any fun (p, o) => o == some c && p.base == a := by
  rw [Bool.eq_iff_iff, ownerBases, ownerBases_go]
  simp

/-- **Phase 4 for one name** (section 5.3): `contributions`, `storage`,
`provider`, `sized` and the final row, in that order, from the indexes
built once (`phase4Problems`). `k` is the number of our units (the
components before `k` are ours). -/
def phase4Name (f : Elf.File) (m : Std.HashMap Label Int64) (isExt : Label → Bool)
    (idx : Std.HashMap Label (List (InputDefId × SymDef))) (prov : Std.HashMap (Nat × String × Nat) SymDef)
    (ownB : Std.HashSet (Nat × Nat)) (symIdx : Std.HashMap Label SymDef)
    (rIdx : Std.HashMap String RawSym) (hidden : Std.HashSet Label) (byOcc : Std.HashMap Nat InputObj)
    (cm : Std.HashMap Nat Nat) (byName : Std.HashMap Label (List WRow))
    (g : Gathered) (k : Nat) (n : Label) : List Problem :=
  if indexCanon idx n != witnessCanonIdx cm byName n then [.commonContribution n] else
  -- The model's resolution is the one phase 2 predicted, and checked the
  -- allocation or the placement of.
  if decide (indexResolution idx n ≠ predictIdx cm byName n) then [.commonContribution n] else
  match indexResolution idx n, g.imageRows[n]? with
  | some (.commonStorage s _), some sym => finalRowProblems m isExt symIdx rIdx hidden n sym s Elf.STT_OBJECT
  | some (.regular x), some sym =>
    match rowOfIdx cm byName x with
    | none => [.commonProvider n "the winning input definition has no witness row"]
    | some r => match r.sym.place, (byOcc[r.occ]?).bind (·.secs[secIndexOf r.sym.place]?) with
      | .section sk v, some isec => match g.placed[(r.occ, sk)]? with
        | some (a, out) =>
          if sym.value != a + v then [.commonProvider n s!"the image symbol is at {Elf.hex sym.value}, not at the placed {Elf.hex (a + v)}"]
          else if !(match f.sections[sym.shndx]? with
              | some sec => sec.name == out && sec.addr ≤ a && a + isec.size ≤ sec.addr + sec.size
              | none => false) then
            [.commonProvider n "the image symbol's section is not the placed section's output section holding it"]
          else if x.comp < k && (m[n]?).map (·.toBitVec.toNat) != some (a + v) then
            [.commonProvider n "our placed label is elsewhere"]
          else if k ≤ x.comp && prov[idKey x]? != some r.toDef then
            [.commonProvider n "the model's provider is not the witnessed row"]
          else if k ≤ x.comp && !ownB.contains (x.comp, a) then
            [.commonProvider n "no piece of the provider's component is at the placed section"]
          else if k ≤ x.comp && r.sym.size == 0 then [.commonProviderUnsized n]
          else finalRowProblems m isExt symIdx rIdx hidden n sym r.sym.size (winnerOutType r.sym.type isec)
        | none => [.commonProvider n "the winning row's section is not placed"]
      | _, _ => [.commonProvider n "the winning row is not in a section of its input"]
  | some _, none => [.commonRow n "the image has no row of it"]
  | none, _ => [.commonContribution n]

/-- **Phase 4** for every name of ours, every index built once. -/
def phase4Problems (f : Elf.File) (R : RawImage) (units : List CompiledUnit) (w : InputWitness) (g : Gathered)
    (L : Linked) (m : Std.HashMap Label Int64) (idx : Std.HashMap Label (List (InputDefId × SymDef))) :
    List Problem :=
  let symIdx : Std.HashMap Label SymDef := L.symbols.foldr (fun d s => s.insert d.name d) {}
  let rIdx : Std.HashMap String RawSym := R.symbols.foldr (fun d s => s.insert d.name d) {}
  let hidden : Std.HashSet Label := Std.HashSet.ofList (units.flatMap (·.hidden))
  let byOcc : Std.HashMap Nat InputObj := w.inputs.foldl (fun m o => m.insert o.occ o) {}
  -- The indexes, built once, outside the per-name closure.
  let ext := extMap L
  let prov := provIndex L
  let ownB := ownerBases L
  g.names.flatMap (phase4Name f m (fun x => (ext[x]?).isSome) idx prov ownB symIdx rIdx
    hidden byOcc (compOf g.assoc) (groupBy (·.sym.name) g.rows) g units.length)

/-! ## After the model -/

/-- **A copy into a common allocation** (section 6): an `R_X86_64_COPY`
of any name whose target `[r_offset, r_offset + st_size)` meets a common
piece of `L` (`commonCopy`). -/
def copyIntoProblems (f : Elf.File) (L : Linked) : List Problem :=
  ((f.dynRelocs.flatMap (·.relocs)).filterMap fun r =>
    if r.type != 5 then none else
    let s := f.dynsyms.find? (·.index == r.sym)
    let sz := (s.map (·.size)).getD 0
    if L.commonPieces.any fun p => p.base < p.hi && r.offset < p.hi && p.base < r.offset + max sz 1 then
      some (.commonCopy ((s.map (·.name)).getD s!"at {Elf.hex r.offset}"))
    else none)

/-- **A foreign regular definition overriding a common of ours**: a
name of ours (`ourCommonNames`) whose resolution in `L` is a regular
definition of a foreign component (one after the unit components,
`units.length ≤ x.comp`). The resolution is read from the model's index
(`modelIndex`, built once; `indexResolution_eq`), one lookup per name,
as section 7 asks. The check refuses it, a completeness limit
(docs/COMPLETENESS.md): the statements read the source as the link
resolves it (`Main.srcAt`), which makes such a common a declaration, and
the interface the driver passes is that of the source with no common
overridden (`CUnit.ifaceOfTagged`). -/
def overrideProblems (L : Linked) (units : List CompiledUnit) : List Problem :=
  let idx := modelIndex L
  let k := units.length
  (ourCommonNames units).filterMap fun n =>
    match indexResolution idx n with
    | some (.regular x) => if k ≤ x.comp then
        some (.commonProvider n "a foreign regular definition overrides a common of ours, which the check refuses (docs/COMPLETENESS.md)")
      else none
    | _ => none

/-- **The checks after the model** (section 5.2), as `checkFile` runs
them, with the common alignments in the PIE rules (obligation (a)),
section 6's copy into an allocation, and the refusal of a foreign
override of a common of ours (`overrideProblems`). -/
def postProblems (f : Elf.File) (R : RawImage) (L : Linked) (m : Std.HashMap Label Int64) (listing : String)
    (start : Option Label) (iface : Option Open.Iface) (protos contracts : List ForeignFn)
    (units : List CompiledUnit) (aligns : List (Label × Nat)) : List Problem :=
  (checkFast m L R).map .image ++ relocProblemsFast f L ++ readBackProblemsFast m L R listing ++
    imageProblemsFast m f R L start ++ arityProblems protos contracts ++ sseProblems contracts ++
    (match iface with | some F => ifaceProblems L F (addrOfMap m) | none => []) ++
    pieProblemsFast m f L units iface aligns ++ sharedExportProblems (m[·]?) f L units ++ copyIntoProblems f L ++
    overrideProblems L units

/-- The stages up to phase 4: the evidence gathered, the model, the
model-stage problems (empty), and phase 4 passed. -/
def commonStage (f : Elf.File) (R : RawImage) (units : List CompiledUnit) (contracts : List ForeignFn)
    (envRet : Label) (protos : List ForeignFn) (w : InputWitness) (objs : List UnitObj) :
    Except (List Problem) (Gathered × CommonModel) := do
  let fnNames : Std.HashSet Label := Std.HashSet.ofList (contracts.map (·.name) ++ protos.map (·.name))
  let g ← gather f units fnNames w objs
  let (ps, M) ← modelCommons f R units contracts envRet w g
  need ps
  need (phase4Problems f R units w g M.L (labelMap M.L) (modelIndex M.L))
  pure (g, M)

/-- `checkFileCommonsWith` of the parsed file `f`, its loader view `R`,
and the witness `w`: the problems, and, when there are none, the model
the stages built and the checks after it passed on (`M.L`). -/
def checkParsedWith (f : Elf.File) (R : RawImage) (listing : String) (units : List CompiledUnit)
    (contracts : List ForeignFn) (envRet : Label) (start : Option Label) (iface : Option Open.Iface)
    (protos : List ForeignFn) (w : InputWitness) (objs : List UnitObj) : List Problem × Option Linked :=
  match commonStage f R units contracts envRet protos w objs with
  | .error ps => (if ps.isEmpty then [.commonInputUnknown "the common check failed without a diagnostic"] else ps, none)
  | .ok (_, M) =>
    let ps := postProblems f R M.L (labelMap M.L) listing start iface protos contracts units
      (commonAligns M.L (modelIndex M.L))
    (ps, if ps.isEmpty then some M.L else none)

/-- `checkParsedWith`'s problems. -/
def checkParsed (f : Elf.File) (R : RawImage) (listing : String) (units : List CompiledUnit)
    (contracts : List ForeignFn) (envRet : Label) (start : Option Label) (iface : Option Open.Iface)
    (protos : List ForeignFn) (w : InputWitness) (objs : List UnitObj) : List Problem :=
  (checkParsedWith f R listing units contracts envRet start iface protos w objs).1

/-! ## The relevant inputs (section 4, settled item 16) -/

/-- The notes of the units' replayed objects. -/
def noteSet (objs : List UnitObj) : Std.HashSet String := Std.HashSet.ofList (objs.map (·.note))

/-- **An input the evidence reads**: one carrying a unit's note, or one
with an admitted defined row of our names. Every other selected input is
unassociated: intake checks it (the owner and spelling rules and the
input forms, `preStage`), and nothing after intake reads it, its
occurrence identity or its map rows (`focus`). -/
def relevant (notes : Std.HashSet String) (ns : Std.HashSet Label) (o : InputObj) : Bool :=
  o.notes.any notes.contains || !(inputRows ns o).isEmpty

/-- The relevant inputs, in the order of their identities. -/
def relevantInputs (objs : List UnitObj) (ns : Std.HashSet Label) (w : InputWitness) : List InputObj :=
  canonInputs (w.inputs.filter (relevant (noteSet objs) ns))

/-- The relevant inputs' spellings. -/
def relevantNames (objs : List UnitObj) (ns : Std.HashSet Label) (w : InputWitness) : Std.HashSet String :=
  Std.HashSet.ofList ((relevantInputs objs ns w).map (·.name))

/-- The map rows of the relevant inputs, in map order. -/
def relevantRows (objs : List UnitObj) (ns : Std.HashSet Label) (w : InputWitness) : List MapRow :=
  w.rows.filter ((relevantNames objs ns w).contains ·.owner)

/-- The symbol rows under the relevant inputs' map rows, each renumbered
to its row's place among `relevantRows`. -/
def focusSymRows (objs : List UnitObj) (ns : Std.HashSet Label) (w : InputWitness) : List SymRow :=
  let names := relevantNames objs ns w
  let idx : Std.HashMap Nat Nat := ((w.rows.zipIdx.filter fun (r, _) => names.contains r.owner).zipIdx).foldl
    (fun m ((_, i), j) => m.insert i j) {}
  w.symRows.filterMap fun y => (idx[y.row]?).map fun j => { y with row := j }

/-- The rows `rows`, each statement's map line renumbered to its place
among the rows' distinct statement lines in order of first appearance.
The renumbering is injective on those lines, so it keeps the grouping
`statements` reads (a statement is its line and text), and drops where
the map printed the selector: moving an unrelated row across it, which
shifts every later line, leaves the result alone. -/
def renumberStmts (rows : List MapRow) : List MapRow :=
  let lines := dedup (rows.filterMap fun r => r.stmt.map (·.1))
  let idx : Std.HashMap Nat Nat := lines.zipIdx.foldl (fun m (n, i) => m.insert n i) {}
  rows.map fun r => { r with stmt := r.stmt.map fun (n, t) => (idx.getD n 0, t) }

/-- **The witness the evidence reads** (settled item 16): the relevant
inputs, in the order of their identities, renumbered `0, 1, ...` in that
order; their map rows, their statements renumbered (`renumberStmts`),
and the symbol rows under them; the common table's rows and the
assignments of our names. The unassociated inputs, their
identities and their map rows are gone, so where they sit, and what they
are numbered, cannot reach the verdict after intake
(`checkFileCommons_unassoc`). -/
def focus (objs : List UnitObj) (ns : Std.HashSet Label) (w : InputWitness) : InputWitness :=
  { inputs := (relevantInputs objs ns w).zipIdx.map fun (o, i) => { o with occ := i },
    rows := renumberStmts (relevantRows objs ns w), symRows := focusSymRows objs ns w,
    assigns := w.assigns.filter (ns.contains ·.target), allocs := w.allocs.filter (ns.contains ·.name),
    loads := [], needed := [] }

/-- `focus` for the units' names. -/
def focusOf (units : List CompiledUnit) (objs : List UnitObj) (w : InputWitness) : InputWitness :=
  focus objs (Std.HashSet.ofList (ourCommonNames units)) w

/-- **Intake on every selected input** (section 3.1, in the order of
*Which guard reports*): the dynamic refusals, the owner and spelling
rules, the input order (read from the relevant inputs' rows), and the
input forms. The pre-model phases then run again on `focus`, where they
pass. -/
def preStage (f : Elf.File) (units : List CompiledUnit) (w : InputWitness) (objs : List UnitObj) :
    Except (List Problem) Unit := do
  let names := ourCommonNames units
  let ns : Std.HashSet Label := Std.HashSet.ofList names
  need (dynProblems f names)
  need (ownerProblems ns w)
  let fw := focus objs ns w
  let _ ← (orderOf fw.inputs fw.rows (fw.inputs.map (·.name))).mapError ([·])
  need (w.inputs.flatMap (formProblemsOf ns))

/-- **The linked-image check of a link with commons** (see the module
documentation): every problem found, `[]` when the image is the linked
program of our units, the evidence components and the opaque foreign
component, with the witness's evidence for each name of
`ourCommonNames units`. `units` are the kept units (the driver's
common-aware discard classification, `commonDiscardProblems`, runs
first, on every unit), `objs` their replayed objects, in order;
`contracts` the declared foreign contracts. The witness is read in the
canonical order of its occurrences (`canonWitness`); intake reads every
input (`preStage`), and the rest only the relevant ones (`focusOf`).

With no problem, `checkFileCommonsWith` also gives the image and the
model the checks passed on, from the one run (`checkFileCommons_accepted`:
the pair `checkFileCommons_nil` is about), for the driver's freestanding
start-call check; no second model is built. -/
def checkFileCommonsWith (b : ByteArray) (listing : String) (units : List CompiledUnit) (contracts : List ForeignFn)
    (envRet : Label) (start : Option Label) (iface : Option Open.Iface) (protos : List ForeignFn)
    (w : InputWitness) (objs : List UnitObj) (ld : Elf.Loader := .glibc) :
    List Problem × Option (Elf.File × Linked) :=
  if !occDistinct w then ([.commonInputUnknown "two selected inputs have one occurrence identity"], none) else
  match Elf.parse b >>= fun f => (f.toRawImage ld).map (f, ·) with
  | .error e => ([.elf e], none)
  | .ok (f, R) =>
    match preStage f units (canonWitness w) objs with
    | .error ps => (if ps.isEmpty then [.commonInputUnknown "the intake failed without a diagnostic"] else ps, none)
    | .ok () =>
      let r := checkParsedWith f R listing units contracts envRet start iface protos
        (focusOf units objs (canonWitness w)) objs
      (r.1, r.2.map (f, ·))

/-- **The common check's verdict**: `checkFileCommonsWith`'s problems. -/
def checkFileCommons (b : ByteArray) (listing : String) (units : List CompiledUnit) (contracts : List ForeignFn)
    (envRet : Label) (start : Option Label) (iface : Option Open.Iface) (protos : List ForeignFn)
    (w : InputWitness) (objs : List UnitObj) (ld : Elf.Loader := .glibc) : List Problem :=
  (checkFileCommonsWith b listing units contracts envRet start iface protos w objs ld).1

end VerifiedCC.Target.ImageCommons

namespace VerifiedCC.Target.ImageCommons

open VerifiedCC.Target.X64 VerifiedCC.Target.Link VerifiedCC.Target.LinkCheck VerifiedCC.Target.ImageCheck
open VerifiedCC.Target.CommonEvidence

theorem checkParsed_eq {f : Elf.File} {R : RawImage} {listing : String} {units : List CompiledUnit}
    {contracts : List ForeignFn} {envRet : Label} {start : Option Label} {iface : Option Open.Iface}
    {protos : List ForeignFn} {w : InputWitness} {objs : List UnitObj} :
    checkParsed f R listing units contracts envRet start iface protos w objs =
      match commonStage f R units contracts envRet protos w objs with
      | .error ps => if ps.isEmpty then [.commonInputUnknown "the common check failed without a diagnostic"] else ps
      | .ok (_, M) => postProblems f R M.L (labelMap M.L) listing start iface protos contracts units
          (commonAligns M.L (modelIndex M.L)) := by
  unfold checkParsed checkParsedWith
  split <;> rfl

theorem checkFileCommons_eq {ld : Elf.Loader} {b : ByteArray} {listing : String} {units : List CompiledUnit}
    {contracts : List ForeignFn} {envRet : Label} {start : Option Label} {iface : Option Open.Iface}
    {protos : List ForeignFn} {w : InputWitness} {objs : List UnitObj} :
    checkFileCommons b listing units contracts envRet start iface protos w objs ld =
      if !occDistinct w then [.commonInputUnknown "two selected inputs have one occurrence identity"] else
      match Elf.parse b >>= fun f => (f.toRawImage ld).map (f, ·) with
      | .error e => [.elf e]
      | .ok (f, R) =>
        match preStage f units (canonWitness w) objs with
        | .error ps => if ps.isEmpty then [.commonInputUnknown "the intake failed without a diagnostic"] else ps
        | .ok () => checkParsed f R listing units contracts envRet start iface protos
            (focusOf units objs (canonWitness w)) objs := by
  unfold checkFileCommons checkFileCommonsWith
  split
  · rfl
  · split
    · rfl
    · split
      · rfl
      · rfl

/-! ## The verdict does not read where the inputs sit (section 3.1, settled item 16) -/

theorem occ_inj_of_nodup {xs : List InputObj} (h : (xs.map (·.occ)).Nodup) :
    ∀ {a b : InputObj}, a ∈ xs → b ∈ xs → a.occ = b.occ → a = b := by
  induction xs with
  | nil => intro a b ha; cases ha
  | cons x xs ih =>
    intro a b ha hb he
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at h
    obtain ⟨hx, hn⟩ := h
    rcases List.mem_cons.mp ha with ha' | ha' <;> rcases List.mem_cons.mp hb with hb' | hb'
    · rw [ha', hb']
    · subst ha'; exact absurd ⟨b, hb', he.symm⟩ hx
    · subst hb'; exact absurd ⟨a, ha', he⟩ hx
    · exact ih hn ha' hb' he

/-- Two permutations of one list of inputs with distinct identities have
one canonical order. -/
theorem canonInputs_perm {xs ys : List InputObj} (hp : xs.Perm ys) (hn : (ys.map (·.occ)).Nodup) :
    canonInputs xs = canonInputs ys := by
  have trans : ∀ a b c : InputObj, decide (a.occ ≤ b.occ) = true → decide (b.occ ≤ c.occ) = true →
      decide (a.occ ≤ c.occ) = true := by
    intro a b c h1 h2; simp only [decide_eq_true_eq] at *; omega
  have total : ∀ a b : InputObj, (decide (a.occ ≤ b.occ) || decide (b.occ ≤ a.occ)) = true := by
    intro a b; simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
  have hpx : (canonInputs xs).Perm ys := (List.mergeSort_perm xs _).trans hp
  have hpy : (canonInputs ys).Perm ys := List.mergeSort_perm ys _
  apply List.Perm.eq_of_pairwise (le := fun a b => decide (a.occ ≤ b.occ) = true)
  · intro a b ha hb h1 h2
    simp only [decide_eq_true_eq] at h1 h2
    exact occ_inj_of_nodup hn (hpx.subset ha) (hpy.subset hb) (by omega)
  · exact List.pairwise_mergeSort trans total xs
  · exact List.pairwise_mergeSort trans total ys
  · exact hpx.trans hpy.symm

/-- **`checkFileCommons_unassoc_perm`**: the result is equal under any
permutation of the witness's inputs, the rest of the witness unchanged:
the check reads the inputs only in the order of their identities
(`canonWitness`), never in their list order. Renumbering, and moving
the other inputs' map rows, is `checkFileCommons_unassoc`. -/
theorem checkFileCommons_unassoc_perm {b : ByteArray} {listing : String} {units : List CompiledUnit}
    {contracts : List ForeignFn} {envRet : Label} {start : Option Label} {iface : Option Open.Iface}
    {protos : List ForeignFn} {objs : List UnitObj} {w w' : InputWitness}
    (hperm : w'.inputs.Perm w.inputs) (hrest : { w' with inputs := w.inputs } = w) :
    checkFileCommons b listing units contracts envRet start iface protos w' objs =
      checkFileCommons b listing units contracts envRet start iface protos w objs := by
  have hd : occDistinct w' = occDistinct w := by
    unfold occDistinct
    exact decide_eq_decide.mpr (hperm.map _).nodup_iff
  have hc : (w.inputs.map (·.occ)).Nodup → canonWitness w' = canonWitness w := by
    intro hn
    unfold canonWitness
    rw [canonInputs_perm hperm hn, ← hrest]
  rw [checkFileCommons_eq, checkFileCommons_eq]
  rw [hd]
  by_cases hn : (w.inputs.map (·.occ)).Nodup
  · rw [hc hn]
  · have : occDistinct w = false := by simp [occDistinct, hn]
    simp [this]


/-! ## What an accepted verdict establishes (section 5.7) -/

theorem need_ok {α : Type} {ps : List Problem} {k : Unit → Except (List Problem) α} {x : α}
    (h : (need ps >>= k) = .ok x) : ps = [] ∧ k () = .ok x := by
  unfold need at h
  by_cases he : ps.isEmpty
  · simp only [he, ite_true, bind, Except.bind] at h; exact ⟨List.isEmpty_iff.mp he, h⟩
  · simp [he, bind, Except.bind] at h

theorem bind_ok {α β ε : Type} {x : Except ε α} {k : α → Except ε β} {y : β}
    (h : (x >>= k) = .ok y) : ∃ a, x = .ok a ∧ k a = .ok y := by
  cases x with
  | error e => simp [bind, Except.bind] at h
  | ok a => exact ⟨a, rfl, h⟩

theorem mapError_ok {α ε ε' : Type} {x : Except ε α} {f : ε → ε'} {a : α} (h : x.mapError f = .ok a) :
    x = .ok a := by
  cases x with
  | error e => simp [Except.mapError] at h
  | ok b => simp only [Except.mapError, Except.ok.injEq] at h; rw [h]

/-- **Every name with a common-storage resolution has its alignment among
`commonAligns`** (obligation (a)): it has a common-form input
definition. -/
theorem mem_commonAligns {L : Linked} {n : Label} {s a : Nat}
    (h : L.resolution n = some (.commonStorage s a)) : (n, a) ∈ commonAligns L (modelIndex L) := by
  unfold commonAligns
  rw [List.mem_filterMap]
  refine ⟨n, ?_, by rw [indexResolution_eq, h]⟩
  rw [mem_dedup, List.mem_map]
  unfold Linked.resolution expectedResolution at h
  simp only at h
  split at h
  · cases h
  · cases h
  · split at h
    · simp at h
    · rename_i hrs
      apply Classical.byContradiction
      intro hno
      apply hrs
      unfold commonRequests
      rw [List.filterMap_eq_nil_iff]
      rintro ⟨x, c⟩ hy
      rw [List.mem_filter, List.mem_map] at hy
      obtain ⟨⟨⟨x', d⟩, hd, he⟩, hn⟩ := hy
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      cases hf : d.form with
      | regular => cases hw : d.weak <;> simp [SymDef.contribution, hf, hw]
      | common al =>
        exact absurd ⟨(x', d), List.mem_filter.mpr ⟨hd, by simp [hf]⟩, by simpa [SymDef.contribution] using hn⟩ hno


/-- A successful `linkWith` is well formed (`Linked.wfErrors`). -/
theorem linkWith_wf {commons : List (Label × Nat)} {cs : List Component} {envRet : Label} {prof : Profile}
    {L : Linked} (h : linkWith commons cs envRet prof = .ok L) : L.wfErrors = [] := by
  obtain ⟨-, he, rfl⟩ := LinkWithFacts.linkWith_ok h
  simp only [LinkWithFacts.linkWithErrs, List.append_eq_nil_iff] at he
  exact (LinkWithFacts.wfErrors_congr rfl rfl).trans he.1.1.2

theorem biasAlignProblems_split {f : Elf.File} {units : List CompiledUnit} {iface : Option Open.Iface}
    {aligns : List (Label × Nat)} (h : biasAlignProblems f units iface aligns = []) :
    biasAlignProblems f units iface = [] ∧ ∀ x ∈ aligns, x.2 ≠ 0 ∧ f.biasAlign % x.2 = 0 := by
  unfold biasAlignProblems at h ⊢
  simp only [List.append_eq_nil_iff] at h
  refine ⟨by simp only [h.1.1, h.1.2, List.filterMap_nil, List.append_nil], fun x hx => ?_⟩
  have := List.filterMap_eq_nil_iff.mp h.2 x hx
  revert this
  split
  · rename_i hc; intro _; simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at hc; exact hc
  · intro h; cases h

/-- **The checks after the model** establish `ImageFacts`, with the
common alignments `aligns` covering every common-storage resolution of
`L` (`mem_commonAligns`), and section 6's copy check. -/
theorem postProblems_facts {f : Elf.File} {R : RawImage} {L : Linked} {listing : String} {start : Option Label}
    {iface : Option Open.Iface} {protos contracts : List ForeignFn} {units : List CompiledUnit}
    {aligns : List (Label × Nat)}
    (h : postProblems f R L (labelMap L) listing start iface protos contracts units aligns = [])
    (hwf : L.wfErrors = [])
    (hca : ∀ n s a, L.resolution n = some (.commonStorage s a) → (n, a) ∈ aligns) :
    ImageFacts f R L listing start iface protos contracts units ∧ copyIntoProblems f L = [] ∧
      overrideProblems L units = [] := by
  unfold postProblems at h
  simp only [List.append_eq_nil_iff, List.map_eq_nil_iff] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hc, hrel⟩, hrb⟩, him⟩, har⟩, -⟩, hif⟩, hpie⟩, hsh⟩, hcopy⟩, hov⟩ := h
  rw [checkFast_eq] at hc
  rw [relocProblemsFast_eq] at hrel
  rw [readBackProblemsFast_eq] at hrb
  rw [imageProblemsFast_eq] at him
  replace hpie := pieProblemsFast_nil hpie
  have hpie0 : pieProblems f L units iface = [] ∧ (f.isPie = true → ∀ x ∈ aligns, x.2 ≠ 0 ∧ f.biasAlign % x.2 = 0) := by
    unfold pieProblems at hpie ⊢
    by_cases hp : f.isPie
    · simp only [hp, ite_true, List.append_eq_nil_iff] at hpie ⊢
      have hb := biasAlignProblems_split hpie.1.2
      exact ⟨⟨⟨hpie.1.1, hb.1⟩, hpie.2⟩, fun _ => hb.2⟩
    · simp [hp]
  have him' := him
  unfold imageProblems at him'
  simp only [List.append_eq_nil_iff] at him'
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hb, hs⟩, hro⟩, he⟩, hx⟩, -⟩, hz⟩, -⟩, -⟩ := him'
  have hent := fun (hsf : f.isShared = false) =>
    entryProblems_nil (by simpa only [entryProblemsOf, hsf, Bool.false_eq_true, ite_false] using he)
  refine ⟨⟨hc, hrel, hrb, him, hpie0.1, hwf, check_initMem L R hc, check_code_unmapped L R hc,
    segmentProblems_nil hs, roSegmentProblems_nil hro, boundaryProblems_nil hb, exportProblems_nil hx,
    fun hsf => (hent hsf).1, fun hsf => (hent hsf).2.1, fun hsf => (hent hsf).2.2, zeroPieceProblems_nil hz,
    arityProblems_nil har, fun F hF => ifaceProblems_nil (addrOfMap_labelMap L) (by subst hF; exact hif),
    by rwa [labelMap_get] at hsh, fun hp n s a hr => hpie0.2 hp _ (hca n s a hr)⟩, hcopy, hov⟩

/-- With no override problem, no name of ours resolves to a foreign
regular definition. -/
theorem overrideProblems_nil {L : Linked} {units : List CompiledUnit} (h : overrideProblems L units = []) :
    ∀ n ∈ ourCommonNames units, ∀ x, L.resolution n = some (.regular x) → x.comp < units.length := by
  intro n hn x hr
  have := List.filterMap_eq_nil_iff.mp h n hn
  simp only [indexResolution_eq, hr] at this
  revert this; split
  · intro h; cases h
  · rename_i hk; intro _; omega


/-- **The witness's internal consistency** (section 5.7, `w.valid`), as
the check decides it: the occurrences' identities are distinct; the
owner and spelling rules hold; every row of our names has an admitted
form; each unit's input is the one occurrence carrying its note and its
`UnitIdentity` holds; the input order the association is read in (our
units', then the evidence occurrences, from one `SORT`-free statement;
the association, `associate`, is total by construction, and injective
as checked: no selected input is associated twice) is read; and no
active assignment targets our names. -/
structure WitnessValid (units : List CompiledUnit) (objs : List UnitObj) (w : InputWitness) : Prop where
  occs : (w.inputs.map (·.occ)).Nodup
  owners : ownerProblems (Std.HashSet.ofList (ourCommonNames units)) w = []
  forms : w.inputs.flatMap (formProblemsOf (Std.HashSet.ofList (ourCommonNames units))) = []
  unitInputs : unitProblems w units objs = []
  order : ∃ order, orderOf w.inputs w.rows ((noteOccs w objs).filterMap (·.map (·.name)) ++
      (evidenceOccs (Std.HashSet.ofList (ourCommonNames units)) w (noteOccs w objs)).map (·.name)) = .ok order ∧
    ((associate ((noteOccs w objs).filterMap id) (evidenceOccs (Std.HashSet.ofList (ourCommonNames units)) w
      (noteOccs w objs)) order).map (·.2)).Nodup
  assigns : assignProblems (Std.HashSet.ofList (ourCommonNames units)) w = []

/-- The pre-model phases' success: the dynamic refusals passed, the
witness is valid, and the evidence gathered is about our names and the
association the check computes from the inputs. -/
theorem gather_ok {f : Elf.File} {units : List CompiledUnit} {fnNames : Std.HashSet Label} {w : InputWitness}
    {objs : List UnitObj} {g : Gathered} (hd : (w.inputs.map (·.occ)).Nodup)
    (h : gather f units fnNames w objs = .ok g) :
    dynProblems f (ourCommonNames units) = [] ∧ WitnessValid units objs w ∧
      g.names = ourCommonNames units ∧ ∃ order, orderOf w.inputs w.rows ((noteOccs w objs).filterMap (·.map (·.name)) ++
        (evidenceOccs (Std.HashSet.ofList (ourCommonNames units)) w (noteOccs w objs)).map (·.name)) = .ok order ∧
      g.assoc = associate ((noteOccs w objs).filterMap id)
        (evidenceOccs (Std.HashSet.ofList (ourCommonNames units)) w (noteOccs w objs)) order := by
  unfold gather at h
  obtain ⟨h1, h⟩ := need_ok h
  obtain ⟨h2, h⟩ := need_ok h
  obtain ⟨order, ho, h⟩ := bind_ok h
  obtain ⟨h3, h⟩ := need_ok h
  obtain ⟨h4, h⟩ := need_ok h
  obtain ⟨hinj, h⟩ := need_ok h
  obtain ⟨-, h⟩ := need_ok h
  obtain ⟨h7, h⟩ := need_ok h
  obtain ⟨_, -, h⟩ := bind_ok h
  obtain ⟨-, h⟩ := need_ok h
  obtain ⟨-, h⟩ := need_ok h
  obtain ⟨_, -, h⟩ := bind_ok h
  obtain ⟨_, -, h⟩ := bind_ok h
  cases h
  have hn : ((associate ((noteOccs w objs).filterMap id) (evidenceOccs (Std.HashSet.ofList (ourCommonNames units)) w
      (noteOccs w objs)) order).map (·.2)).Nodup := by
    split at hinj
    · rename_i hb; exact nodup_of_distinctB hb
    · cases hinj
  exact ⟨h1, ⟨hd, h2, h3, h4, ⟨order, mapError_ok ho, hn⟩, h7⟩, rfl, order, mapError_ok ho, rfl⟩


/-- **An image row of `n`** as phase 1 selects it (`imageRowOf`): a row
of the parsed `.symtab` (not the reader's), not the null row, named `n`,
neither `STT_SECTION` nor `STT_FILE`, and defined (an `STT_COMMON` row
included: #1102's reader reads it as an object's);
either the one such non-local row, or, with none, the one such local
row. -/
structure ImageRow (f : Elf.File) (units : List CompiledUnit) (n : Label) (s : Elf.Symbol) : Prop where
  mem : s ∈ f.symbols
  cand : s.index ≠ 0 ∧ s.name = n ∧ s.type ≠ Elf.STT_SECTION ∧ s.type ≠ Elf.STT_FILE ∧ s.defined = true
  unique : (rowCands f n).filter (·.bind != Elf.STB_LOCAL) = [s] ∨
    ((rowCands f n).filter (·.bind != Elf.STB_LOCAL) = [] ∧ rowCands f n = [s])

theorem imageRow_of {f : Elf.File} {units : List CompiledUnit} {n : Label} {s : Elf.Symbol}
    (h : imageRowOf f n = .ok (some s)) : ImageRow f units n s := by
  have hu : (rowCands f n).filter (·.bind != Elf.STB_LOCAL) = [s] ∨
      ((rowCands f n).filter (·.bind != Elf.STB_LOCAL) = [] ∧ rowCands f n = [s]) := by
    unfold imageRowOf imageRowOfC at h
    split at h
    · rename_i t ht; simp only [Except.ok.injEq, Option.some.injEq] at h; subst h; exact .inl ht
    · cases h
    · rename_i ht
      split at h
      · cases h
      · rename_i t ht'; simp only [Except.ok.injEq, Option.some.injEq] at h; subst h; exact .inr ⟨ht, ht'⟩
      · cases h
  have hm : s ∈ rowCands f n := by
    rcases hu with hu | ⟨-, hu⟩
    · exact (List.mem_filter.mp (hu ▸ List.mem_singleton_self s)).1
    · exact hu ▸ List.mem_singleton_self s
  unfold rowCands at hm
  rw [List.mem_filter] at hm
  obtain ⟨hm, hp⟩ := hm
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at hp
  exact ⟨hm, ⟨hp.1.1.1.1, hp.1.1.1.2, hp.1.1.2, hp.1.2, hp.2⟩, hu⟩

theorem foldlM_imageRowStep {f : Elf.File} :
    ∀ (ns : List Label) (m0 m : Std.HashMap Label Elf.Symbol),
      ns.foldlM (imageRowStep (candIdx f)) m0 = .ok m → ∀ n s, m[n]? = some s →
        m0[n]? = some s ∨ (n ∈ ns ∧ imageRowOf f n = .ok (some s))
  | [], m0, m, h, n, s, hs => by
    simp only [List.foldlM, pure, Except.pure, Except.ok.injEq] at h; subst h; exact .inl hs
  | x :: xs, m0, m, h, n, s, hs => by
    rw [List.foldlM_cons] at h
    obtain ⟨m1, h1, h⟩ := bind_ok h
    rcases foldlM_imageRowStep xs m1 m h n s hs with h0 | ⟨hm, hr⟩
    · unfold imageRowStep at h1
      rw [candIdx_getD] at h1
      obtain ⟨o, ho, h1⟩ := bind_ok h1
      cases o with
      | none => simp only [pure, Except.pure, Except.ok.injEq] at h1; subst h1; exact .inl h0
      | some t =>
        simp only [pure, Except.pure, Except.ok.injEq] at h1; subst h1
        rw [Std.HashMap.getElem?_insert] at h0
        split at h0
        · rename_i hx
          simp only [beq_iff_eq] at hx; subst hx
          simp only [Option.some.injEq] at h0; subst h0
          exact .inr ⟨List.mem_cons_self .., ho⟩
        · exact .inl h0
    · exact .inr ⟨List.mem_cons_of_mem _ hm, hr⟩

/-- **The gathered image rows are the parsed `.symtab`'s** (section 5.3,
phase 1): each is the row `imageRowOf` selects for one of our names. -/
theorem gather_imageRows {f : Elf.File} {units : List CompiledUnit} {fnNames : Std.HashSet Label}
    {w : InputWitness} {objs : List UnitObj} {g : Gathered}
    (h : gather f units fnNames w objs = .ok g) :
    ∀ n s, g.imageRows[n]? = some s → n ∈ ourCommonNames units ∧ ImageRow f units n s := by
  unfold gather at h
  obtain ⟨-, h⟩ := need_ok h
  obtain ⟨-, h⟩ := need_ok h
  obtain ⟨_, -, h⟩ := bind_ok h
  obtain ⟨-, h⟩ := need_ok h
  obtain ⟨-, h⟩ := need_ok h
  obtain ⟨-, h⟩ := need_ok h
  obtain ⟨-, h⟩ := need_ok h
  obtain ⟨-, h⟩ := need_ok h
  obtain ⟨rows, hrows, h⟩ := bind_ok h
  obtain ⟨-, h⟩ := need_ok h
  obtain ⟨-, h⟩ := need_ok h
  obtain ⟨_, -, h⟩ := bind_ok h
  obtain ⟨_, -, h⟩ := bind_ok h
  cases h
  intro n s hs
  rcases foldlM_imageRowStep _ _ _ (mapError_ok hrows) n s hs with h0 | ⟨hm, hr⟩
  · simp at h0
  · exact ⟨hm, imageRow_of hr⟩

theorem foldl_index_contains (xs : List Elf.Symbol) (x : Label) : ∀ h0 : Std.HashSet Label,
    (xs.foldl (fun h s => if s.index != 0 then h.insert s.name else h) h0).contains x = true ↔
      h0.contains x = true ∨ ∃ s ∈ xs, s.index ≠ 0 ∧ s.name = x := by
  induction xs with
  | nil => intro h0; simp
  | cons y ys ih =>
    intro h0
    rw [List.foldl_cons, ih]
    by_cases hy : y.index = 0
    · simp only [hy, bne_self_eq_false, Bool.false_eq_true, ite_false, List.mem_cons]
      constructor
      · rintro (h | ⟨s, hs, h⟩)
        · exact .inl h
        · exact .inr ⟨s, .inr hs, h⟩
      · rintro (h | ⟨s, rfl | hs, h⟩)
        · exact .inl h
        · exact absurd hy h.1
        · exact .inr ⟨s, hs, h⟩
    · have : (y.index != 0) = true := by simpa using hy
      simp only [this, ite_true, Std.HashSet.contains_insert, Bool.or_eq_true, beq_iff_eq, List.mem_cons]
      constructor
      · rintro ((h | h) | ⟨s, hs, h⟩)
        · exact .inr ⟨y, .inl rfl, hy, h⟩
        · exact .inl h
        · exact .inr ⟨s, .inr hs, h⟩
      · rintro (h | ⟨s, rfl | hs, h⟩)
        · exact .inl (.inr h)
        · exact .inl (.inl h.2)
        · exact .inr ⟨s, hs, h⟩

/-- **The dynamic refusals, per symbol** (section 6): not a shared object;
no name of `names` in `.dynsym`; no `R_X86_64_COPY` naming one. -/
theorem dynProblems_facts {f : Elf.File} {names : List Label} (h : dynProblems f names = []) :
    f.isShared = false ∧ (∀ n ∈ names, ∀ s ∈ f.dynsyms, s.index ≠ 0 → s.name ≠ n) ∧
      (∀ r ∈ f.dynRelocs.flatMap (·.relocs), r.type = 5 → ∀ s, f.dynsyms.find? (·.index == r.sym) = some s →
        s.name ∉ names) := by
  refine ⟨by unfold dynProblems at h; cases hs : f.isShared <;> simp_all, ?_, ?_⟩
  · intro n hn s hs hi he
    unfold dynProblems at h
    simp only [List.append_eq_nil_iff, List.map_eq_nil_iff, List.filter_eq_nil_iff] at h
    have := h.1.2 n hn
    rw [foldl_index_contains] at this
    exact this (.inr ⟨s, hs, hi, he⟩)
  · intro r hr ht s hs hn
    unfold dynProblems at h
    simp only [List.append_eq_nil_iff, List.map_eq_nil_iff] at h
    have hmem : s.name ∈ dedup ((((f.dynRelocs.flatMap (·.relocs)).filterMap fun r =>
        if r.type == 5 then ((dynIndex f)[r.sym]?).map (·.name) else none).filter
          (Std.HashSet.ofList names).contains)) := by
      rw [mem_dedup, List.mem_filter, List.mem_filterMap]
      refine ⟨⟨r, hr, by simp [ht, hs, dynIndex_get]⟩, ?_⟩
      simp only [Std.HashSet.contains_ofList, List.contains_iff_mem]; exact hn
    rw [h.2] at hmem; cases hmem

/-- **No copy into a common allocation, per relocation** (section 6). -/
theorem copyIntoProblems_facts {f : Elf.File} {L : Linked} (h : copyIntoProblems f L = []) :
    ∀ r ∈ f.dynRelocs.flatMap (·.relocs), r.type = 5 → ∀ p ∈ L.commonPieces,
      ¬ (p.base < p.hi ∧ r.offset < p.hi ∧
        p.base < r.offset + max (((f.dynsyms.find? (·.index == r.sym)).map (·.size)).getD 0) 1) := by
  intro r hr ht p hp hc
  unfold copyIntoProblems at h
  have := List.filterMap_eq_nil_iff.mp h r hr
  simp only [ht, bne_self_eq_false, Bool.false_eq_true, ite_false] at this
  revert this
  split
  · intro h; cases h
  · rename_i hn; intro _
    apply hn
    rw [List.any_eq_true]
    exact ⟨p, hp, by simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨⟨hc.1, hc.2.1⟩, hc.2.2⟩⟩

/-- The witness's inputs by occurrence, as phase 4 reads them. -/
def byOccOf (w : InputWitness) : Std.HashMap Nat InputObj := w.inputs.foldl (fun m o => m.insert o.occ o) {}

theorem foldr_insert_get {α : Type} (key : α → String) (n : String) :
    ∀ xs : List α, (xs.foldr (fun d s => s.insert (key d) d) ({} : Std.HashMap String α))[n]? =
      xs.find? (key · == n)
  | [] => by simp
  | x :: xs => by
    simp only [List.foldr_cons, Std.HashMap.getElem?_insert, List.find?_cons, foldr_insert_get key n xs]
    cases h : key x == n <;> simp [h]

/-- **The final row** of `n` (section 5.3): the image row `sym` is at
the model's address, of size `size`, which is also the size of the
model's symbol of `n`, against which the loader-view row passes
`LinkCheck.symOk`; it is `STB_GLOBAL`, or `STB_LOCAL` for a hidden name
of ours, of the kind of type `ty` (`sameKind`: `STT_COMMON` is an
object's type, as #1102's reader reads it). -/
structure FinalRow (L : Linked) (R : RawImage) (units : List CompiledUnit) (n : Label) (sym : Elf.Symbol)
    (sz ty : Nat) : Prop where
  addr : (L.addr n).map (·.toBitVec.toNat) = some sym.value
  size : sym.size = sz
  model : ∃ d, L.symbols.find? (·.name == n) = some d ∧ d.size = sz ∧ symOk L R d = true
  bind : sym.bind = Elf.STB_GLOBAL ∨ (sym.bind = Elf.STB_LOCAL ∧ n ∈ units.flatMap (·.hidden))
  type : sameKind sym.type ty = true

theorem finalRowProblems_nil {L : Linked} {R : RawImage} {units : List CompiledUnit} {n : Label}
    {sym : Elf.Symbol} {size type : Nat}
    (h : finalRowProblems (labelMap L) (fun x => ((extMap L)[x]?).isSome) (L.symbols.foldr (fun d s => s.insert d.name d) {})
      (R.symbols.foldr (fun d s => s.insert d.name d) {}) (Std.HashSet.ofList (units.flatMap (·.hidden)))
      n sym size type = []) : FinalRow L R units n sym size type := by
  have hm : ∀ l, (labelMap L)[l]? = L.addr l := fun l => congrFun (labelMap_get L) l
  have hs := foldr_insert_get SymDef.name n L.symbols
  have hr : ∀ x, (R.symbols.foldr (fun d s => s.insert d.name d) ({} : Std.HashMap String RawSym))[x]? =
      R.symbols.find? (·.name == x) := fun x => foldr_insert_get RawSym.name x R.symbols
  unfold finalRowProblems at h
  rw [extMap_get] at h
  simp only [hm, hs, hr] at h
  split at h
  · cases h
  rename_i h1
  split at h
  · cases h
  rename_i h2
  split at h
  · cases h
  rename_i h3
  split at h
  · cases h
  rename_i h4
  split at h
  · cases h
  rename_i h5
  simp only [bne_iff_ne, ne_eq, Decidable.not_not] at h1 h2 h3
  simp only [Bool.not_eq_true', Bool.not_eq_false] at h5
  simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
    Std.HashSet.contains_ofList, List.contains_iff_mem] at h4
  split at h
  · rename_i d hd
    split at h
    · rename_i hok
      refine ⟨h1, h2, ⟨d, hd, ?_, hok⟩, h4, h5⟩
      rw [hd] at h3; simpa using h3
    · cases h
  · cases h

/-- **The common allocation of `n`** (section 5.3, phase 2; COMMONS.md
section 8), of size `s` and alignment `a`, at the image row `sym`, as
`allocOf` checks it, in the witness's terms: the image row is in an
ordinary section; a kept `COMMON` row `r` of the map (the `i`-th) has
one symbol row of `n`, at the row's address, and holds its extent; the
common table's one row of `n` is of size `s` and names `r`'s owner,
which has a common request of `n` among the witness rows `rows`; the
image section holding the extent is `r`'s output section, writable,
allocated, `SHT_NOBITS` and not TLS; and the base is aligned to `a`. -/
structure AllocFact (f : Elf.File) (w : InputWitness) (rows : List WRow) (n : Label) (s a : Nat)
    (sym : Elf.Symbol) : Prop where
  ordinary : Elf.SHN_UNDEF < sym.shndx ∧ sym.shndx < Elf.SHN_LORESERVE
  kept : ∃ r i, w.rows[i]? = some r ∧ r.name = "COMMON" ∧ r.out.isSome = true ∧
    (∃ y ∈ w.symRows, y.row = i ∧ y.text = n ∧ y.addr = sym.value) ∧
    r.addr ≤ sym.value ∧ sym.value + s ≤ r.addr + r.size ∧
    (∃ c, w.allocs.filter (·.name == n) = [c] ∧ c.size = s ∧ c.file = r.owner) ∧
    (∃ x ∈ rows, x.sym.name = n ∧ x.input = r.owner ∧ ∃ cs ca cl, x.form = .common cs ca cl) ∧
    ∃ sec, f.sections[sym.shndx]? = some sec ∧ sec.name = r.out.getD "" ∧ sec.addr ≤ sym.value ∧
      sym.value + s ≤ sec.addr + sec.size ∧ sec.type = Elf.SHT_NOBITS ∧ sec.alloc = true ∧ sec.write = true ∧
      sec.tls = false
  aligned : sym.value % a = 0

theorem allocOf_ok {f : Elf.File} {w : InputWitness} {rows : List WRow} {n : Label} {s a b : Nat}
    {img : Option Elf.Symbol}
    (h : allocOf f (allocIdx w) (rows.filter (·.sym.name == n)) n s a img = .ok b) :
    ∃ sym, img = some sym ∧ sym.value = b ∧ AllocFact f w rows n s a sym := by
  unfold allocOf at h
  simp only [allocIdx, groupBy_getD] at h
  split at h
  rotate_left
  · simp [throw, throwThe, MonadExceptOf.throw] at h
  rename_i c hc
  split at h <;> try (focus (simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h; done))
  split at h
  · split at h
    · simp [throw, throwThe, MonadExceptOf.throw] at h
    · have hne : ∀ (p : Bool) (e1 e2 : Problem),
          (if p = true then throw e1 else throw e2 : Except Problem Nat) ≠ .ok b := by
        intro p e1 e2; cases p <;> simp [throw, throwThe, MonadExceptOf.throw]
      exact absurd h (hne _ _ _)
  rename_i sym
  split at h <;> try (focus (simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h; done))
  rename_i hord
  split at h
  rotate_left
  · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
  rename_i x hkept
  simp only [pure, Except.pure, bind, Except.bind] at h
  split at h <;> try (focus (simp [throw, throwThe, MonadExceptOf.throw] at h; done))
  rename_i hys
  split at h <;> try (focus (simp [throw, throwThe, MonadExceptOf.throw] at h; done))
  rename_i hext
  split at h
  · rename_i y _
    split at h <;> try (focus (simp [throw, throwThe, MonadExceptOf.throw] at h; done))
    split at h <;> try (focus (simp [throw, throwThe, MonadExceptOf.throw] at h; done))
    rename_i hown
    split at h
    rotate_left
    · simp [throw, throwThe, MonadExceptOf.throw] at h
    rename_i _ sec hsec
    split at h <;> try (focus (simp [throw, throwThe, MonadExceptOf.throw] at h; done))
    rename_i hs
    split at h <;> try (focus (simp [throw, throwThe, MonadExceptOf.throw] at h; done))
    rename_i htab
    split at h <;> try (focus (simp [throw, throwThe, MonadExceptOf.throw] at h; done))
    rename_i hal
    simp only [Except.ok.injEq] at h
    subst h
    refine ⟨sym, rfl, rfl, ?_⟩
    have hc' : w.allocs.filter (·.name == n) = [c] := by
      revert hc
      cases w.allocs.filter (·.name == n) with
      | nil => simp
      | cons c' t => cases t with
        | nil => simp only [Option.some.injEq]; intro hc; rw [hc]
        | cons _ _ => simp
    obtain ⟨r, i⟩ := x
    have hm : (r, i) ∈ [(r, i)] := List.mem_singleton_self _
    rw [← hkept, List.mem_filter, List.mem_filterMap] at hm
    obtain ⟨⟨i', -, hi'⟩, hrk⟩ := hm
    simp only [Option.map_eq_some_iff, Prod.mk.injEq] at hi'
    obtain ⟨r', hr', rfl, rfl⟩ := hi'
    simp only [List.getElem?_toArray] at hr'
    simp only [Bool.and_eq_true, beq_iff_eq] at hrk
    simp only [groupByK_getD, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hys
    obtain ⟨hy1, hy2⟩ := hys
    obtain ⟨y, hy⟩ : ∃ y, y ∈ w.symRows.filter (fun y => (y.row, y.text) == (i', n)) :=
      List.exists_mem_of_length_pos (by omega)
    have hya := hy2 y hy
    rw [List.mem_filter] at hy
    obtain ⟨hy, hyk⟩ := hy
    simp only [beq_iff_eq, Prod.mk.injEq] at hyk hya
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hext hord
    simp only [List.any_eq_true, List.mem_filter, Bool.and_eq_true, beq_iff_eq] at hown
    obtain ⟨x, ⟨hx, hxn⟩, hxo, hxf⟩ := hown
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Bool.not_eq_true'] at hs
    simp only [Bool.and_eq_true, beq_iff_eq] at htab
    simp only [beq_iff_eq] at hal
    have hxf' : ∃ cs ca cl, x.form = .common cs ca cl := by
      revert hxf; cases x.form <;> simp
    exact ⟨hord, ⟨r', i', hr', hrk.2, hrk.1, ⟨y, hy, hyk.1, hyk.2, hya⟩, hext.1, hext.2, ⟨c, hc', htab.1, htab.2⟩,
      ⟨x, hx, hxn, hxo, hxf'⟩, sec, hsec, hs.1.1.1.1.1.1, hs.1.1.1.1.1.2, hs.1.1.1.1.2, hs.1.1.1.2, hs.1.1.2, hs.1.2,
      hs.2⟩, hal⟩
  · split at h <;> try (focus (simp [throw, throwThe, MonadExceptOf.throw] at h; done))
    rename_i hown
    split at h
    rotate_left
    · simp [throw, throwThe, MonadExceptOf.throw] at h
    rename_i _ sec hsec
    split at h <;> try (focus (simp [throw, throwThe, MonadExceptOf.throw] at h; done))
    rename_i hs
    split at h <;> try (focus (simp [throw, throwThe, MonadExceptOf.throw] at h; done))
    rename_i htab
    split at h <;> try (focus (simp [throw, throwThe, MonadExceptOf.throw] at h; done))
    rename_i hal
    simp only [Except.ok.injEq] at h
    subst h
    refine ⟨sym, rfl, rfl, ?_⟩
    have hc' : w.allocs.filter (·.name == n) = [c] := by
      revert hc
      cases w.allocs.filter (·.name == n) with
      | nil => simp
      | cons c' t => cases t with
        | nil => simp only [Option.some.injEq]; intro hc; rw [hc]
        | cons _ _ => simp
    obtain ⟨r, i⟩ := x
    have hm : (r, i) ∈ [(r, i)] := List.mem_singleton_self _
    rw [← hkept, List.mem_filter, List.mem_filterMap] at hm
    obtain ⟨⟨i', -, hi'⟩, hrk⟩ := hm
    simp only [Option.map_eq_some_iff, Prod.mk.injEq] at hi'
    obtain ⟨r', hr', rfl, rfl⟩ := hi'
    simp only [List.getElem?_toArray] at hr'
    simp only [Bool.and_eq_true, beq_iff_eq] at hrk
    simp only [groupByK_getD, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hys
    obtain ⟨hy1, hy2⟩ := hys
    obtain ⟨y, hy⟩ : ∃ y, y ∈ w.symRows.filter (fun y => (y.row, y.text) == (i', n)) :=
      List.exists_mem_of_length_pos (by omega)
    have hya := hy2 y hy
    rw [List.mem_filter] at hy
    obtain ⟨hy, hyk⟩ := hy
    simp only [beq_iff_eq, Prod.mk.injEq] at hyk hya
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hext hord
    simp only [List.any_eq_true, List.mem_filter, Bool.and_eq_true, beq_iff_eq] at hown
    obtain ⟨x, ⟨hx, hxn⟩, hxo, hxf⟩ := hown
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Bool.not_eq_true'] at hs
    simp only [Bool.and_eq_true, beq_iff_eq] at htab
    simp only [beq_iff_eq] at hal
    have hxf' : ∃ cs ca cl, x.form = .common cs ca cl := by
      revert hxf; cases x.form <;> simp
    exact ⟨hord, ⟨r', i', hr', hrk.2, hrk.1, ⟨y, hy, hyk.1, hyk.2, hya⟩, hext.1, hext.2, ⟨c, hc', htab.1, htab.2⟩,
      ⟨x, hx, hxn, hxo, hxf'⟩, sec, hsec, hs.1.1.1.1.1.1, hs.1.1.1.1.1.2, hs.1.1.1.1.2, hs.1.1.1.2, hs.1.1.2, hs.1.2,
      hs.2⟩, hal⟩

theorem filterMapM_loop_ok {α β ε : Type} {g : α → Except ε (Option β)} :
    ∀ (xs : List α) (acc ys : List β), List.filterMapM.loop g xs acc = .ok ys → ∀ x ∈ xs, ∃ r, g x = .ok r
  | [], _, _, _, x, hx => by simp at hx
  | y :: xs, acc, ys, h, x, hx => by
    unfold List.filterMapM.loop at h
    obtain ⟨o, ho, h⟩ := bind_ok h
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨o, ho⟩
    · cases o with
      | none => exact filterMapM_loop_ok xs acc ys h x hx
      | some b => exact filterMapM_loop_ok xs (b :: acc) ys h x hx

/-- **Every predicted common allocation was checked** (section 5.3,
phase 2): for each name of ours that the witness predicts common
storage of size `s` and alignment `a`, its image row is selected and
`AllocFact` holds of it. -/
theorem gather_allocs {f : Elf.File} {units : List CompiledUnit} {fnNames : Std.HashSet Label}
    {w : InputWitness} {objs : List UnitObj} {g : Gathered}
    (h : gather f units fnNames w objs = .ok g) :
    ∀ n ∈ ourCommonNames units, ∀ s a, predict g.assoc g.rows n = some (.commonStorage s a) →
      ∃ sym, g.imageRows[n]? = some sym ∧ AllocFact f w g.rows n s a sym := by
  unfold gather at h
  obtain ⟨-, h⟩ := need_ok h
  obtain ⟨-, h⟩ := need_ok h
  obtain ⟨_, -, h⟩ := bind_ok h
  obtain ⟨-, h⟩ := need_ok h
  obtain ⟨-, h⟩ := need_ok h
  obtain ⟨-, h⟩ := need_ok h
  obtain ⟨-, h⟩ := need_ok h
  obtain ⟨-, h⟩ := need_ok h
  obtain ⟨rows, -, h⟩ := bind_ok h
  obtain ⟨-, h⟩ := need_ok h
  obtain ⟨-, h⟩ := need_ok h
  obtain ⟨_, -, h⟩ := bind_ok h
  obtain ⟨allocs, ha, h⟩ := bind_ok h
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h
  intro n hn s a hp
  have ha' := mapError_ok ha
  unfold List.filterMapM at ha'
  obtain ⟨r, hr⟩ := filterMapM_loop_ok _ _ _ ha' n hn
  simp only [predictIdx_eq] at hr
  simp only at hp
  rw [hp] at hr
  obtain ⟨b, hb, -⟩ := bind_ok hr
  rw [groupBy_getD] at hb
  obtain ⟨sym, hs, -, hf⟩ := allocOf_ok hb
  exact ⟨sym, hs, hf⟩

/-- **The storage fact** of `n` (section 5.3, phase 4), keyed by its
resolution in `L`: for common storage, the image's row of `n` is the
final row of the allocation's size, and the allocation is witnessed
(`AllocFact`: the kept `COMMON` row and its symbol row, the common
table's owner, the `SHT_NOBITS` output section and extent, and the
alignment); for a regular winner, the row the
witness selects by `InputDefId` is in a section of its input, placed at
`a` in the output section `out`, and the image's row of `n` is at the
placed `a + value`, in the image section `out` holding the placed
section; for our own winner the placed label is there too; for a foreign
one the model's provider is the row, a piece of its component is at
`a`, and the row is sized; and the image's row is the final row of the
selected row's size, of the type `winnerOutType` gives it (P23). No
resolution is never accepted. -/
def StorageFact (f : Elf.File) (R : RawImage) (L : Linked) (units : List CompiledUnit) (w : InputWitness)
    (g : Gathered) (n : Label) : Prop :=
  match L.resolution n with
  | some (.commonStorage s a) => ∃ sym, g.imageRows[n]? = some sym ∧ FinalRow L R units n sym s Elf.STT_OBJECT ∧
      AllocFact f w g.rows n s a sym
  | some (.regular x) => ∃ r sym sk v isec a out, rowOfId g.assoc g.rows x = some r ∧ g.imageRows[n]? = some sym ∧
      r.sym.place = .section sk v ∧ ((byOccOf w)[r.occ]?).bind (·.secs[secIndexOf r.sym.place]?) = some isec ∧
      g.placed[(r.occ, sk)]? = some (a, out) ∧ sym.value = a + v ∧
      (∃ sec, f.sections[sym.shndx]? = some sec ∧ sec.name = out ∧ sec.addr ≤ a ∧
        a + isec.size ≤ sec.addr + sec.size) ∧
      (x.comp < units.length → (L.addr n).map (·.toBitVec.toNat) = some (a + v)) ∧
      (units.length ≤ x.comp → L.providerDef n = some r.toDef ∧
        ((L.pieces.zip L.owners).any fun (p, o) => o == some x.comp && p.base == a) = true ∧ 0 < r.sym.size) ∧
      FinalRow L R units n sym r.sym.size (winnerOutType r.sym.type isec)
  | none => False

theorem phase4Name_nil {f : Elf.File} {R : RawImage} {L : Linked} {units : List CompiledUnit}
    {w : InputWitness} {g : Gathered} {n : Label}
    (h : phase4Name f (labelMap L) (fun x => ((extMap L)[x]?).isSome) (modelIndex L) (provIndex L) (ownerBases L)
      (L.symbols.foldr (fun d s => s.insert d.name d) {})
      (R.symbols.foldr (fun d s => s.insert d.name d) {}) (Std.HashSet.ofList (units.flatMap (·.hidden)))
      (byOccOf w) (compOf g.assoc) (groupBy (·.sym.name) g.rows) g units.length n = [])
    (halloc : ∀ s a, predict g.assoc g.rows n = some (.commonStorage s a) →
      ∃ sym, g.imageRows[n]? = some sym ∧ AllocFact f w g.rows n s a sym) :
    modelCanon L n = witnessCanon g.assoc g.rows n ∧ StorageFact f R L units w g n := by
  have hm : ∀ l, (labelMap L)[l]? = L.addr l := fun l => congrFun (labelMap_get L) l
  unfold phase4Name at h
  rw [indexCanon_eq, indexResolution_eq, witnessCanonIdx_eq, predictIdx_eq] at h
  simp only [rowOfIdx_eq] at h
  split at h
  · cases h
  rename_i hc
  split at h
  · cases h
  rename_i hpr
  simp only [ne_eq, decide_eq_true_eq, Decidable.not_not] at hpr
  refine ⟨by simpa using hc, ?_⟩
  unfold StorageFact
  split at h
  · rename_i s a sym hr hi
    rw [hr]
    obtain ⟨sym', hi', haf⟩ := halloc s a (hpr ▸ hr)
    rw [hi] at hi'
    cases hi'
    exact ⟨sym, hi, finalRowProblems_nil h, haf⟩
  · rename_i x sym hr hi
    rw [hr]
    split at h
    · cases h
    rename_i r hrow
    split at h
    · rename_i sk v isec hpl hsec
      split at h
      · rename_i a out hp
        split at h
        · cases h
        rename_i h1
        cases hsec' : f.sections[sym.shndx]? with
        | none => simp [hsec'] at h
        | some sec =>
        simp only [hsec'] at h
        split at h
        · cases h
        rename_i h2
        split at h
        · cases h
        rename_i h3
        split at h
        · cases h
        rename_i h4
        split at h
        · cases h
        rename_i h5
        split at h
        · cases h
        rename_i h6
        simp only [bne_iff_ne, ne_eq, Decidable.not_not] at h1
        simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h2
        rw [provIndex_eq hr] at h4
        rw [ownerBases_contains] at h5
        simp only [hm, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq, not_and,
          Decidable.not_not, Bool.not_eq_true', beq_iff_eq, Bool.not_eq_false] at h3 h4 h5 h6
        refine ⟨r, sym, sk, v, isec, a, out, hrow, hi, hpl, hsec, hp, h1, ⟨sec, hsec', h2.1.1, h2.1.2, h2.2⟩, h3,
          fun hk => ⟨h4 hk, h5 hk, ?_⟩, finalRowProblems_nil h⟩
        have := h6 hk; omega
      · cases h
    · cases h
  · cases h
  · cases h


/-- **The evidence of a link with commons** (section 1; COMMONS.md's
`CommonEvidence`), for the gathered evidence `g` of the witness `w`:
the association `g.assoc`, the one the inputs give; for each name of ours, `contributions`
(the model's canonical contributions are the witness's through the
association), `storage` (`StorageFact`), each image row read being the
parsed `.symtab`'s (`ImageRow`); and, for a foreign regular
winner, `provider` (the model's provider is the row the witness selects
by `InputDefId`) and `sized` (that row's `st_size` is positive); and
`notOverridden`: no name of ours resolves to a foreign regular
definition (`overrideProblems`), so `provider` and `sized` hold
vacuously, kept for when the check admits such a link. -/
structure CommonEvidence (units : List CompiledUnit) (objs : List UnitObj) (f : Elf.File) (R : RawImage)
    (w : InputWitness) (g : Gathered) (L : Linked) : Prop where
  assoc : ∃ order, orderOf w.inputs w.rows ((noteOccs w objs).filterMap (·.map (·.name)) ++
      (evidenceOccs (Std.HashSet.ofList (ourCommonNames units)) w (noteOccs w objs)).map (·.name)) = .ok order ∧
    g.assoc = associate ((noteOccs w objs).filterMap id)
      (evidenceOccs (Std.HashSet.ofList (ourCommonNames units)) w (noteOccs w objs)) order
  contributions : ∀ n ∈ ourCommonNames units, modelCanon L n = witnessCanon g.assoc g.rows n
  storage : ∀ n ∈ ourCommonNames units, StorageFact f R L units w g n
  imageRows : ∀ n s, g.imageRows[n]? = some s → n ∈ ourCommonNames units ∧ ImageRow f units n s
  provider : ∀ n ∈ ourCommonNames units, ∀ x, L.resolution n = some (.regular x) → units.length ≤ x.comp →
    ∃ r, rowOfId g.assoc g.rows x = some r ∧ L.providerDef n = some r.toDef
  sized : ∀ n ∈ ourCommonNames units, ∀ x, L.resolution n = some (.regular x) → units.length ≤ x.comp →
    ∃ r, rowOfId g.assoc g.rows x = some r ∧ 0 < r.sym.size
  notOverridden : ∀ n ∈ ourCommonNames units, ∀ x, L.resolution n = some (.regular x) → x.comp < units.length

/-- **The dynamic refusals** of section 6 passed for `f` and `L`: `f` is
not a shared object, no name of ours is in `.dynsym` or named by an
`R_X86_64_COPY` (`dynProblems`), and no copy relocation's target
`[r_offset, r_offset + max st_size 1)` meets a nonempty common piece of
`L` (`copyIntoProblems`); per symbol, and as the problem lists. -/
structure DynamicFacts (f : Elf.File) (units : List CompiledUnit) (L : Linked) : Prop where
  notShared : f.isShared = false
  notDynamic : ∀ n ∈ ourCommonNames units, ∀ s ∈ f.dynsyms, s.index ≠ 0 → s.name ≠ n
  notCopied : ∀ r ∈ f.dynRelocs.flatMap (·.relocs), r.type = 5 → ∀ s, f.dynsyms.find? (·.index == r.sym) = some s →
    s.name ∉ ourCommonNames units
  copyApart : ∀ r ∈ f.dynRelocs.flatMap (·.relocs), r.type = 5 → ∀ p ∈ L.commonPieces,
    ¬ (p.base < p.hi ∧ r.offset < p.hi ∧
      p.base < r.offset + max (((f.dynsyms.find? (·.index == r.sym)).map (·.size)).getD 0) 1)
  refusals : dynProblems f (ourCommonNames units) = []
  copies : copyIntoProblems f L = []

theorem dynProblems_shared {f : Elf.File} {names : List Label} (h : dynProblems f names = []) :
    f.isShared = false := by
  unfold dynProblems at h
  cases hs : f.isShared
  · rfl
  · simp [hs] at h

theorem modelCommons_ok {f : Elf.File} {R : RawImage} {units : List CompiledUnit} {contracts : List ForeignFn}
    {envRet : Label} {w : InputWitness} {g : Gathered} {ps : List Problem} {M : CommonModel}
    (h : modelCommons f R units contracts envRet w g = .ok (ps, M)) :
    units.mapM (place f.sections f.definedSymbols) = .ok M.ours ∧ M.commons = g.bases ∧
      modelLink M.commons M.cs envRet = .ok M.L := by
  unfold modelCommons at h
  obtain ⟨ours, ho, h⟩ := bind_ok h
  replace ho := mapError_ok ho
  obtain ⟨_, -, h⟩ := bind_ok h
  obtain ⟨_, -, h⟩ := bind_ok h
  dsimp only at h
  split at h
  · simp only [pure, bind, Except.pure, Except.bind] at h
    split at h
    · rename_i L hL
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      exact ⟨ho, rfl, hL⟩
    · simp [throw, throwThe, MonadExceptOf.throw, throwThe] at h
  · simp [throw, throwThe, MonadExceptOf.throw, throwThe, bind, Except.bind] at h

theorem commonStage_ok {f : Elf.File} {R : RawImage} {units : List CompiledUnit} {contracts : List ForeignFn}
    {envRet : Label} {protos : List ForeignFn} {w : InputWitness} {objs : List UnitObj} {g : Gathered}
    {M : CommonModel} (h : commonStage f R units contracts envRet protos w objs = .ok (g, M)) :
    gather f units (Std.HashSet.ofList (contracts.map (·.name) ++ protos.map (·.name))) w objs = .ok g ∧
      modelCommons f R units contracts envRet w g = .ok ([], M) ∧
      phase4Problems f R units w g M.L (labelMap M.L) (modelIndex M.L) = [] := by
  unfold commonStage at h
  obtain ⟨g', hg, h⟩ := bind_ok h
  obtain ⟨⟨ps, M'⟩, hm, h⟩ := bind_ok h
  obtain ⟨hps, h⟩ := need_ok h
  obtain ⟨h4, h⟩ := need_ok h
  simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  subst hps
  exact ⟨hg, hm, h4⟩

theorem canonWitness_nodup {w : InputWitness} (h : occDistinct w = true) :
    ((canonWitness w).inputs.map (·.occ)).Nodup :=
  ((List.mergeSort_perm _ _).map _).nodup_iff.mpr (of_decide_eq_true h)

theorem focus_nodup {units : List CompiledUnit} {objs : List UnitObj} {w : InputWitness} :
    ((focusOf units objs w).inputs.map (·.occ)).Nodup := by
  unfold focusOf focus
  simp only [List.map_map]
  have : ((fun x : InputObj => x.occ) ∘ fun (p : InputObj × Nat) => { p.1 with occ := p.2 }) = (·.2) := by
    funext p; rfl
  rw [this, List.zipIdx_map_snd]
  exact List.nodup_range' ..

/-- **What an accepted common check establishes** (section 5.7): the
image parses, `ours` is our units placed on it, the model's link is the
trusted `Link.linkWith` of the commons and `ours ++ foreign`, with the
model-stage problems empty (`modelCommons … = .ok ([], M)`); the image
facts of `checkFile_nil` hold of that link; intake passed on every
selected input (`preStage`); and, for the witness the evidence reads
(`focusOf`: the relevant inputs, in the order of their identities,
renumbered from 0), the common evidence, the dynamic refusals and the
witness's internal consistency. -/
theorem checkFileCommons_nil {ld : Elf.Loader} {b : ByteArray} {listing : String} {units : List CompiledUnit}
    {contracts : List ForeignFn} {envRet : Label} {start : Option Label} {iface : Option Open.Iface}
    {protos : List ForeignFn} {w : InputWitness} {objs : List UnitObj}
    (h : checkFileCommons b listing units contracts envRet start iface protos w objs ld = []) :
    ∃ f R ours foreign commons L g M, Elf.parse b = .ok f ∧ f.toRawImage ld = .ok R ∧
      units.mapM (place f.sections f.definedSymbols) = .ok ours ∧
      Link.linkWith commons (ours ++ foreign) envRet = .ok L ∧
      gather f units (Std.HashSet.ofList (contracts.map (·.name) ++ protos.map (·.name))) (focusOf units objs (canonWitness w)) objs =
        .ok g ∧
      modelCommons f R units contracts envRet (focusOf units objs (canonWitness w)) g = .ok ([], M) ∧
      M.ours = ours ∧ M.foreign = foreign ∧ M.commons = commons ∧ M.L = L ∧
      ImageFacts f R L listing start iface protos contracts units ∧
      CommonEvidence units objs f R (focusOf units objs (canonWitness w)) g L ∧ DynamicFacts f units L ∧
      WitnessValid units objs (focusOf units objs (canonWitness w)) ∧ preStage f units (canonWitness w) objs = .ok () := by
  rw [checkFileCommons_eq] at h
  by_cases hd : occDistinct w = true
  · simp only [hd, Bool.not_true, Bool.false_eq_true, ite_false] at h
    cases hp : Elf.parse b with
    | error e => simp [hp, bind, Except.bind] at h
    | ok f =>
    cases hr : f.toRawImage ld with
    | error e => simp [hp, hr, bind, Except.bind, Except.map] at h
    | ok R =>
    simp only [hp, hr, bind, Except.bind, Except.map] at h
    split at h
    · split at h
      · cases h
      · rename_i hne; subst h; simp at hne
    rename_i hpre
    rw [checkParsed_eq] at h
    split at h
    · split at h
      · cases h
      · rename_i hne; subst h; simp at hne
    · rename_i g M hst
      obtain ⟨hg, hm, h4⟩ := commonStage_ok hst
      obtain ⟨hdyn, hv, hnames, hassoc⟩ := gather_ok focus_nodup hg
      obtain ⟨hours, -, hlink⟩ := modelCommons_ok hm
      have hlink' : Link.linkWith M.commons (M.ours ++ M.foreign) envRet = .ok M.L := by
        have : M.cs = M.ours ++ M.foreign := by simp [CommonModel.cs, CommonModel.foreign]
        rw [← this, ← LinkWithFast.linkWithFast_apply]; exact hlink
      obtain ⟨hif, hcopy, hov⟩ := postProblems_facts h (linkWith_wf hlink') (fun _ _ _ hr => mem_commonAligns hr)
      unfold phase4Problems at h4
      have h4' := List.flatMap_eq_nil_iff.mp h4
      have hph : ∀ n ∈ ourCommonNames units, modelCanon M.L n = witnessCanon g.assoc g.rows n ∧
          StorageFact f R M.L units (focusOf units objs (canonWitness w)) g n := fun n hn =>
        phase4Name_nil (h4' n (hnames ▸ hn)) (gather_allocs hg n hn)
      refine ⟨f, R, M.ours, M.foreign, M.commons, M.L, g, M, rfl, hr, hours, hlink', hg, hm, rfl, rfl, rfl, rfl,
        hif, ⟨hassoc, fun n hn => (hph n hn).1, fun n hn => (hph n hn).2, gather_imageRows hg, ?_, ?_, ?_⟩,
        ⟨(dynProblems_facts hdyn).1, (dynProblems_facts hdyn).2.1, (dynProblems_facts hdyn).2.2,
          copyIntoProblems_facts hcopy, hdyn, hcopy⟩, hv, hpre⟩
      · intro n hn x hres hk
        have := (hph n hn).2
        unfold StorageFact at this; rw [hres] at this
        obtain ⟨r, _, _, _, _, _, _, hrow, -, -, -, -, -, -, -, hfor, -⟩ := this
        exact ⟨r, hrow, (hfor hk).1⟩
      · intro n hn x hres hk
        have := (hph n hn).2
        unfold StorageFact at this; rw [hres] at this
        obtain ⟨r, _, _, _, _, _, _, hrow, -, -, -, -, -, -, -, hfor, -⟩ := this
        exact ⟨r, hrow, (hfor hk).2.2⟩
      · exact overrideProblems_nil hov
  · simp [hd] at h


/-! ## The verdict does not read the unassociated inputs (settled item 16) -/

/-- An input less its occurrence identity. -/
def eraseOcc (o : InputObj) : InputObj := { o with occ := 0 }

theorem relevantInputs_canon {objs : List UnitObj} {ns : Std.HashSet Label} {w : InputWitness}
    (hn : (w.inputs.map (·.occ)).Nodup) : relevantInputs objs ns (canonWitness w) = relevantInputs objs ns w := by
  unfold relevantInputs canonWitness
  apply canonInputs_perm ((List.mergeSort_perm _ _).filter _)
  exact hn.sublist ((List.filter_sublist).map _)

theorem focus_canon {objs : List UnitObj} {ns : Std.HashSet Label} {w : InputWitness}
    (hn : (w.inputs.map (·.occ)).Nodup) : focus objs ns (canonWitness w) = focus objs ns w := by
  unfold focus relevantRows focusSymRows relevantNames
  rw [relevantInputs_canon hn]
  rfl

theorem zipIdx_setOcc : ∀ (xs ys : List InputObj) (k : Nat), xs.map eraseOcc = ys.map eraseOcc →
    (xs.zipIdx k).map (fun (o, i) => { o with occ := i }) = (ys.zipIdx k).map (fun (o, i) => { o with occ := i })
  | [], [], _, _ => rfl
  | x :: xs, y :: ys, k, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    simp only [List.zipIdx_cons, List.map_cons, List.cons.injEq]
    refine ⟨?_, zipIdx_setOcc xs ys (k + 1) h.2⟩
    have := congrArg (fun o : InputObj => { o with occ := k }) h.1
    cases x; cases y
    exact this
  | [], _ :: _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h

/-- The owner and spelling rules as a statement about the inputs and the
map rows (`ownerProblems_nil_iff`). -/
def OwnOK (ns : Std.HashSet Label) (xs : List InputObj) (rows : List MapRow) : Prop :=
  (∀ r ∈ rows, r.owner ∈ xs.map (·.name)) ∧
  (∀ o ∈ xs, ¬(o.secs.any fun x => x.name.startsWith ".gnu.lto_") = true) ∧
  (∀ o ∈ xs, ¬((ourSyms ns o).length != 0 && !(rows.map (·.owner)).contains o.name) = true) ∧
  (∀ o ∈ xs, ¬(decide (1 < (xs.map (·.name)).count o.name) &&
    ((ourSyms ns o).length != 0 || (rows.map (·.owner)).contains o.name)) = true)

theorem foldl_count (xs : List InputObj) (k : String) : ∀ m : Std.HashMap String Nat,
    (xs.foldl (fun m o => m.insert o.name (m.getD o.name 0 + 1)) m).getD k 0 = m.getD k 0 + (xs.map (·.name)).count k := by
  induction xs with
  | nil => intro m; simp
  | cons x xs ih =>
    intro m
    rw [List.foldl_cons, ih, Std.HashMap.getD_insert, List.map_cons, List.count_cons]
    by_cases hx : x.name = k
    · subst hx; simp; omega
    · simp [hx]

theorem ownerProblems_nil_iff (ns : Std.HashSet Label) (w : InputWitness) :
    ownerProblems ns w = [] ↔ OwnOK ns w.inputs w.rows := by
  unfold ownerProblems OwnOK
  simp only [List.append_eq_nil_iff, List.map_eq_nil_iff, List.filter_eq_nil_iff, Std.HashSet.contains_ofList,
    List.contains_iff_mem, Bool.not_eq_true', Bool.not_eq_false, foldl_count, Std.HashMap.getD_empty, Nat.zero_add]
  have hd : ∀ l : List String, dedup l = [] ↔ l = [] := fun l => by
    constructor
    · intro h; apply List.eq_nil_iff_forall_not_mem.mpr; intro x hx
      have := mem_dedup.mpr hx; rw [h] at this; cases this
    · intro h; subst h; rfl
  rw [hd, List.map_eq_nil_iff, List.filter_eq_nil_iff]
  constructor
  · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩; exact ⟨h1, h2, h3, h4⟩
  · rintro ⟨h1, h2, h3, h4⟩; exact ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩

theorem ourSyms_erase {ns : Std.HashSet Label} {o : InputObj} : ourSyms ns (eraseOcc o) = ourSyms ns o := rfl

theorem formProblemsOf_erase {ns : Std.HashSet Label} {o : InputObj} :
    formProblemsOf ns (eraseOcc o) = formProblemsOf ns o := rfl

theorem map_name_erase (xs : List InputObj) : (xs.map eraseOcc).map (·.name) = xs.map (·.name) := by
  rw [List.map_map]; rfl

theorem OwnOK_erase {ns : Std.HashSet Label} {xs : List InputObj} {rows : List MapRow} :
    OwnOK ns xs rows ↔ OwnOK ns (xs.map eraseOcc) rows := by
  simp only [OwnOK, map_name_erase, List.forall_mem_map]
  exact Iff.rfl

theorem OwnOK_perm {ns : Std.HashSet Label} {xs xs' : List InputObj} {rows rows' : List MapRow}
    (hx : xs.Perm xs') (hr : (rows.map (·.owner)).Perm (rows'.map (·.owner))) (h : OwnOK ns xs rows) :
    OwnOK ns xs' rows' := by
  have hc : ∀ n, (rows.map (·.owner)).contains n = (rows'.map (·.owner)).contains n := fun n => by
    rw [Bool.eq_iff_iff, List.contains_iff_mem, List.contains_iff_mem]; exact hr.mem_iff
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨fun r hr' => ?_, fun o ho => h2 o (hx.mem_iff.mpr ho),
    fun o ho => by rw [← hc]; exact h3 o (hx.mem_iff.mpr ho), fun o ho => ?_⟩
  · obtain ⟨r0, hr0, he⟩ := List.mem_map.mp (hr.mem_iff.mpr (List.mem_map_of_mem (f := (·.owner)) hr'))
    rw [← he]
    exact (hx.map _).mem_iff.mp (h1 r0 hr0)
  · rw [← hc, ← (hx.map (·.name)).count_eq]
    exact h4 o (hx.mem_iff.mpr ho)

theorem forms_perm {ns : Std.HashSet Label} {xs xs' : List InputObj} (hx : (xs.map eraseOcc).Perm (xs'.map eraseOcc))
    (h : xs.flatMap (formProblemsOf ns) = []) : xs'.flatMap (formProblemsOf ns) = [] := by
  rw [List.flatMap_eq_nil_iff] at h ⊢
  intro o ho
  have : eraseOcc o ∈ xs.map eraseOcc := hx.mem_iff.mpr (List.mem_map_of_mem ho)
  obtain ⟨o', ho', he⟩ := List.mem_map.mp this
  rw [← formProblemsOf_erase, ← he, formProblemsOf_erase]
  exact h o' ho'

theorem need_eq_ok {ps : List Problem} (h : need ps = .ok ()) : ps = [] := by
  unfold need at h
  by_cases he : ps.isEmpty
  · exact List.isEmpty_iff.mp he
  · simp [he] at h

/-- `preStage` passes exactly when its four checks do. -/
theorem preStage_ok_iff {f : Elf.File} {units : List CompiledUnit} {w : InputWitness} {objs : List UnitObj} :
    preStage f units w objs = .ok () ↔
      dynProblems f (ourCommonNames units) = [] ∧ ownerProblems (Std.HashSet.ofList (ourCommonNames units)) w = [] ∧
      (∃ o, orderOf (focusOf units objs w).inputs (focusOf units objs w).rows ((focusOf units objs w).inputs.map (·.name)) = .ok o) ∧
      w.inputs.flatMap (formProblemsOf (Std.HashSet.ofList (ourCommonNames units))) = [] := by
  constructor
  · intro h
    unfold preStage at h
    obtain ⟨h1, h⟩ := need_ok h
    obtain ⟨h2, h⟩ := need_ok h
    obtain ⟨o, ho, h⟩ := bind_ok h
    exact ⟨h1, h2, ⟨o, mapError_ok ho⟩, need_eq_ok h⟩
  · rintro ⟨h1, h2, ⟨o, ho⟩, h4⟩
    unfold focusOf at ho
    unfold preStage
    simp only [h1, h2, h4, ho, need, List.isEmpty_nil, ite_true, bind, Except.bind, Except.mapError]

/-- **`checkFileCommons_unassoc`** (settled item 16): the verdict does not
depend on where the unassociated inputs sit, what they are numbered, or
where their map rows are. Take two witnesses `w` and `w'`, each with
distinct occurrence identities, such that:

* their relevant inputs (`relevant`: those carrying a unit's note or
  with an admitted defined row of our names), in the order of their
  identities, are equal up to those identities (`h1`): an injective
  relabelling that keeps their relative order;
* their other inputs are a permutation of each other up to their
  identities (`h2`): they may be numbered anyhow, and interleaved
  anyhow among the relevant ones;
* the relevant inputs' map rows are equal, in map order, up to a
  consistent renumbering of their statements' map lines
  (`renumberStmts`, `h3`), and the map rows' owners are a permutation of
  each other (`h4`): the other inputs' rows may sit anywhere, and
  moving them shifts no verdict;
* the symbol rows under the relevant inputs' rows, renumbered to them,
  are equal (`h5`), and so are the common table's rows and the
  assignments of our names (`h6`, `h7`).

Then the two checks read the same witness after intake (`focusOf`),
intake passes for one exactly when it passes for the other (`preStage`),
and one accepts exactly when the other does. The problems of two
refusals are not stated equal. -/
theorem checkFileCommons_unassoc {b : ByteArray} {listing : String} {units : List CompiledUnit}
    {contracts : List ForeignFn} {envRet : Label} {start : Option Label} {iface : Option Open.Iface}
    {protos : List ForeignFn} {objs : List UnitObj} {w w' : InputWitness}
    (hd : occDistinct w = true) (hd' : occDistinct w' = true)
    (h1 : (relevantInputs objs (Std.HashSet.ofList (ourCommonNames units)) w).map eraseOcc =
      (relevantInputs objs (Std.HashSet.ofList (ourCommonNames units)) w').map eraseOcc)
    (h2 : ((w.inputs.filter fun o => !relevant (noteSet objs) (Std.HashSet.ofList (ourCommonNames units)) o).map
      eraseOcc).Perm
      ((w'.inputs.filter fun o => !relevant (noteSet objs) (Std.HashSet.ofList (ourCommonNames units)) o).map eraseOcc))
    (h3 : renumberStmts (relevantRows objs (Std.HashSet.ofList (ourCommonNames units)) w) =
      renumberStmts (relevantRows objs (Std.HashSet.ofList (ourCommonNames units)) w'))
    (h4 : (w.rows.map (·.owner)).Perm (w'.rows.map (·.owner)))
    (h5 : focusSymRows objs (Std.HashSet.ofList (ourCommonNames units)) w =
      focusSymRows objs (Std.HashSet.ofList (ourCommonNames units)) w')
    (h6 : w.allocs.filter (fun c => (Std.HashSet.ofList (ourCommonNames units)).contains c.name) =
      w'.allocs.filter (fun c => (Std.HashSet.ofList (ourCommonNames units)).contains c.name))
    (h7 : w.assigns.filter (fun a => (Std.HashSet.ofList (ourCommonNames units)).contains a.target) =
      w'.assigns.filter (fun a => (Std.HashSet.ofList (ourCommonNames units)).contains a.target)) :
    focusOf units objs (canonWitness w) = focusOf units objs (canonWitness w') ∧
      (∀ f, preStage f units (canonWitness w) objs = .ok () ↔ preStage f units (canonWitness w') objs = .ok ()) ∧
      (checkFileCommons b listing units contracts envRet start iface protos w objs = [] ↔
        checkFileCommons b listing units contracts envRet start iface protos w' objs = []) := by
  have hn := of_decide_eq_true hd
  have hn' := of_decide_eq_true hd'
  -- The focused witnesses are equal.
  have hfoc : focusOf units objs (canonWitness w) = focusOf units objs (canonWitness w') := by
    unfold focusOf
    rw [focus_canon hn, focus_canon hn']
    unfold focus
    rw [zipIdx_setOcc _ _ 0 h1, h3, h5, h6, h7]
  -- The inputs, less their identities, are a permutation of each other.
  have hall : ((canonWitness w).inputs.map eraseOcc).Perm ((canonWitness w').inputs.map eraseOcc) := by
    have split : ∀ v : InputWitness, ((canonWitness v).inputs.map eraseOcc).Perm
        ((relevantInputs objs (Std.HashSet.ofList (ourCommonNames units)) v).map eraseOcc ++
          (v.inputs.filter fun o => !relevant (noteSet objs) (Std.HashSet.ofList (ourCommonNames units)) o).map
            eraseOcc) := fun v => by
      rw [← List.map_append]
      apply List.Perm.map
      unfold canonWitness relevantInputs
      exact ((List.mergeSort_perm _ _).trans (List.filter_append_perm _ _).symm).trans
        (((List.mergeSort_perm _ _).symm).append_right _)
    have sw := split w
    rw [h1] at sw
    exact sw.trans (((List.Perm.refl _).append h2).trans (split w').symm)
  have hrows : ((canonWitness w).rows.map (·.owner)).Perm ((canonWitness w').rows.map (·.owner)) := h4
  have hpre : ∀ f, preStage f units (canonWitness w) objs = .ok () ↔ preStage f units (canonWitness w') objs = .ok () := by
    intro f
    rw [preStage_ok_iff, preStage_ok_iff, ownerProblems_nil_iff, ownerProblems_nil_iff, hfoc]
    have ho : ∀ {v v' : InputWitness}, ((canonWitness v).inputs.map eraseOcc).Perm ((canonWitness v').inputs.map eraseOcc) →
        ((canonWitness v).rows.map (·.owner)).Perm ((canonWitness v').rows.map (·.owner)) →
        OwnOK (Std.HashSet.ofList (ourCommonNames units)) (canonWitness v).inputs (canonWitness v).rows →
        OwnOK (Std.HashSet.ofList (ourCommonNames units)) (canonWitness v').inputs (canonWitness v').rows :=
      fun hp hr h => OwnOK_erase.mpr (OwnOK_perm hp hr (OwnOK_erase.mp h))
    exact ⟨fun ⟨a, b, c, d⟩ => ⟨a, ho hall hrows b, c, forms_perm hall d⟩,
      fun ⟨a, b, c, d⟩ => ⟨a, ho hall.symm hrows.symm b, c, forms_perm hall.symm d⟩⟩
  refine ⟨hfoc, hpre, ?_⟩
  rw [checkFileCommons_eq, checkFileCommons_eq]
  simp only [hd, hd', Bool.not_true, Bool.false_eq_true, ite_false]
  cases hp : (Elf.parse b >>= fun f => f.toRawImage.map (f, ·)) with
  | error e => exact Iff.rfl
  | ok fR =>
    obtain ⟨f, R⟩ := fR
    simp only
    have hne : ∀ ps : List Problem,
        (if ps.isEmpty then [Problem.commonInputUnknown "the intake failed without a diagnostic"] else ps) ≠ [] := by
      intro ps; split
      · simp
      · rename_i h; intro he; subst he; simp at h
    cases ha : preStage f units (canonWitness w) objs with
    | error ps =>
      cases hb : preStage f units (canonWitness w') objs with
      | error ps' => simp only; exact ⟨fun h => absurd h (hne ps), fun h => absurd h (hne ps')⟩
      | ok u => cases u; exact absurd ((hpre f).mpr hb) (by rw [ha]; simp)
    | ok u =>
      cases u
      have hb := (hpre f).mp ha
      rw [hb]
      simp only
      rw [hfoc]


/-- **The accepted pair is the verdict's** (section 5.7): when
`checkFileCommonsWith` gives an image and a model, the verdict is
empty, the image is the parsed `b`, and the model is the link
`checkFileCommons_nil` is about, from the same run: every fact it
states holds of that `f` and `L`. -/
theorem checkFileCommons_accepted {ld : Elf.Loader} {b : ByteArray} {listing : String} {units : List CompiledUnit}
    {contracts : List ForeignFn} {envRet : Label} {start : Option Label} {iface : Option Open.Iface}
    {protos : List ForeignFn} {w : InputWitness} {objs : List UnitObj} {f : Elf.File} {L : Linked}
    (h : (checkFileCommonsWith b listing units contracts envRet start iface protos w objs ld).2 = some (f, L)) :
    checkFileCommons b listing units contracts envRet start iface protos w objs ld = [] ∧ Elf.parse b = .ok f ∧
    ∃ R ours foreign commons g M, f.toRawImage ld = .ok R ∧
      units.mapM (place f.sections f.definedSymbols) = .ok ours ∧
      Link.linkWith commons (ours ++ foreign) envRet = .ok L ∧
      gather f units (Std.HashSet.ofList (contracts.map (·.name) ++ protos.map (·.name))) (focusOf units objs (canonWitness w)) objs =
        .ok g ∧
      modelCommons f R units contracts envRet (focusOf units objs (canonWitness w)) g = .ok ([], M) ∧
      M.ours = ours ∧ M.foreign = foreign ∧ M.commons = commons ∧ M.L = L ∧
      ImageFacts f R L listing start iface protos contracts units ∧
      CommonEvidence units objs f R (focusOf units objs (canonWitness w)) g L ∧ DynamicFacts f units L ∧
      WitnessValid units objs (focusOf units objs (canonWitness w)) ∧ preStage f units (canonWitness w) objs = .ok () := by
  -- The run that gave the pair.
  have hrun : ∃ R g M, Elf.parse b = .ok f ∧ f.toRawImage ld = .ok R ∧ occDistinct w = true ∧
      preStage f units (canonWitness w) objs = .ok () ∧
      commonStage f R units contracts envRet protos (focusOf units objs (canonWitness w)) objs = .ok (g, M) ∧
      postProblems f R M.L (labelMap M.L) listing start iface protos contracts units
        (commonAligns M.L (modelIndex M.L)) = [] ∧ M.L = L := by
    unfold checkFileCommonsWith at h
    split at h
    · simp at h
    rename_i hd
    split at h
    · simp at h
    rename_i f' R' hpr
    split at h
    · simp at h
    rename_i hpre
    simp only at h
    unfold checkParsedWith at h
    split at h
    · simp at h
    rename_i g M hst
    simp only at h
    split at h
    · rename_i hps
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      cases hp : Elf.parse b with
      | error e => simp [hp, bind, Except.bind] at hpr
      | ok f₀ =>
        cases hr : f₀.toRawImage ld with
        | error e => simp [hp, hr, bind, Except.bind, Except.map] at hpr
        | ok R₀ =>
          simp only [hp, hr, bind, Except.bind, Except.map, Except.ok.injEq, Prod.mk.injEq] at hpr
          obtain ⟨rfl, rfl⟩ := hpr
          simp only [Bool.not_eq_true', Bool.not_eq_false] at hd
          exact ⟨R₀, g, M, rfl, hr, by simpa using hd, hpre, hst, List.isEmpty_iff.mp hps, rfl⟩
    · simp at h
  obtain ⟨R, g, M, hp, hr, hd, hpre, hst, hpost, hL⟩ := hrun
  have h0 : checkFileCommons b listing units contracts envRet start iface protos w objs ld = [] := by
    rw [checkFileCommons_eq]
    simp only [hd, Bool.not_true, Bool.false_eq_true, ite_false, hp, hr, bind, Except.bind, Except.map, hpre]
    rw [checkParsed_eq]
    simp only [hst]
    exact hpost
  obtain ⟨f₁, R₁, ours, foreign, commons, L₁, g₁, M₁, hp1, hr1, hpl, hlk, hg1, hm1, ho, hf, hc, hL1, rest⟩ :=
    checkFileCommons_nil h0
  rw [hp] at hp1
  cases hp1
  rw [hr] at hr1
  cases hr1
  obtain ⟨hg, hm, -⟩ := commonStage_ok hst
  rw [hg] at hg1
  cases hg1
  rw [hm] at hm1
  cases hm1
  have e : L₁ = L := hL1.symm.trans hL
  subst e
  exact ⟨h0, hp, R, ours, foreign, commons, g, M, hr, hpl, hlk, hg, hm, ho, hf, hc, hL1, rest⟩
end VerifiedCC.Target.ImageCommons
