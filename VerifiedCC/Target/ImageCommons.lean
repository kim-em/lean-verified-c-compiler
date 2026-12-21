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
   (`canonWitness`), so the verdict does not depend on where the
   inputs sit in `InputWitness.inputs` (`checkFileCommons_unassoc_perm`);
2. the dynamic refusals of section 6 (`dynProblems`);
3. intake: the owners and spellings (`ownerProblems`), the input order
   (`orderOf`), the input forms of section 3.2 (`formProblemsOf`), each
   unit's input and `UnitIdentity` (`unitProblems`), and the association
   (`associate`; a witness's own association, when it gives one, must
   be it);
4. the active assignments (`assignProblems`);
5. the image row of each name (`imageRowOf`) and the interim
   `STT_COMMON` guard;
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

/-! ## The names and the replayed objects -/

/-- **The names to which a unit of ours contributes a common request**:
the names of the common-form definitions of every unit, in order of
first occurrence (section 1). The driver takes it over every recorded
unit, kept or discarded whole (section 5.6). -/
def ourCommonNames (units : List CompiledUnit) : List Label :=
  (((units.flatMap (·.defs)).filter (·.form != .regular)).map (·.name)).eraseDups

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

def STT_COMMON : Nat := 5
def SHF_MERGE : Nat := 0x10
def SHF_STRINGS : Nat := 0x20
def SHF_GROUP : Nat := 0x200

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
def classify (o : InputObj) (s : InputSym) : RowClass :=
  if s.bind != Elf.STB_GLOBAL && s.bind != Elf.STB_WEAK then .bad s!"binding {s.bind} (STB_GNU_UNIQUE, or another)"
  else if s.type == Elf.STT_TLS || s.type == Elf.STT_GNU_IFUNC then .bad s!"type {s.type} (STT_TLS or STT_GNU_IFUNC)"
  else match s.place with
  | .undef =>
    if [Elf.STT_NOTYPE, Elf.STT_OBJECT, Elf.STT_FUNC, STT_COMMON].contains s.type then .ref
    else .bad s!"an undefined row of type {s.type}"
  | .common size align large =>
    if s.bind != Elf.STB_GLOBAL then .bad "a weak common"
    else if [Elf.STT_OBJECT, STT_COMMON, Elf.STT_NOTYPE].contains s.type then .defined (.common size align large) false
    else .bad s!"a common of type {s.type}"
  | .section k v =>
    if ![Elf.STT_OBJECT, Elf.STT_NOTYPE, Elf.STT_FUNC].contains s.type then .bad s!"a defined row of type {s.type}"
    else match o.secs[k]? with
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
(`counts`: the earlier definitions of each name). -/
def rowsFrom (o : InputObj) : Std.HashMap Label Nat → List InputSym → List WRow
  | _, [] => []
  | counts, s :: ss =>
    match classify o s with
    | .defined form func =>
      let k := counts.getD s.name 0
      { occ := o.occ, input := o.name, nth := k, sym := s, form, func } :: rowsFrom o (counts.insert s.name (k + 1)) ss
    | _ => rowsFrom o counts ss

/-- **The admitted defined rows of one input** of the names `ns`. -/
def inputRows (ns : Std.HashSet Label) (o : InputObj) : List WRow := rowsFrom o {} (ourSyms ns o)

/-- The refused rows of one input (`commonInputForm`). -/
def formProblemsOf (ns : Std.HashSet Label) (o : InputObj) : List Problem :=
  (ourSyms ns o).filterMap fun s => match classify o s with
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
  deriving DecidableEq, Repr

/-- The section index of a place (0 for any other place). -/
def secIndexOf : InputPlace → Nat
  | .section k _ => k
  | _ => 0

def placeProj (secs : List InputSec) : InputPlace → PlaceProj
  | .undef => .undef
  | .common s a l => .common s a l
  | .section k v => match secs[k]? with
    | some sec => .section sec.name sec.type sec.flags v
    | none => .unknown k v
  | .other i v => .other i v

/-- A row's projection, for `UnitIdentity`. -/
def symProj (secs : List InputSec) (s : InputSym) : String × Nat × Nat × Nat × PlaceProj × Nat :=
  (s.name, s.bind, s.type, s.vis, placeProj secs s.place, s.size)

/-- **`UnitIdentity`** of a unit's replayed object `u` and an input
`o`: `o` carries exactly the note `u.note`, and the two objects'
allocated sections and symbol rows are equal as multisets of their
projections. -/
def unitIdentity (u : UnitObj) (o : InputObj) : Option String :=
  if o.notes != [u.note] then some s!"its input {o.name} carries the notes {o.notes}, not exactly its own"
  else if !((o.secs.filter (·.flags &&& Elf.SHF_ALLOC != 0)).map secProj).isPerm
      ((u.secs.filter (·.flags &&& Elf.SHF_ALLOC != 0)).map secProj) then
    some s!"its input {o.name}'s allocated sections are not the replayed object's"
  else if !(o.syms.map (symProj o.secs)).isPerm (u.syms.map (symProj u.secs)) then
    some s!"its input {o.name}'s symbol table is not the replayed object's"
  else none

/-! ## The input order (section 3.1) -/

/-- The statements of the memory map in order, each with its kept rows'
owners in order. -/
def statements (rows : List MapRow) : List ((Nat × String) × List String) :=
  let go := rows.foldl (fun (acc : List ((Nat × String) × List String)) r =>
    match r.out, r.stmt with
    | some _, some st =>
      match acc with
      | (st', os) :: rest => if st'.1 == st.1 then (st', r.owner :: os) :: rest else (st, [r.owner]) :: acc
      | [] => [(st, [r.owner])]
    | _, _ => acc) []
  (go.map fun (st, os) => (st, os.reverse)).reverse

/-- A selector's text names a sort (`SORT`, `SORT_BY_NAME`, ...). -/
def hasSort (t : String) : Bool := 1 < (t.splitOn "SORT").length

/-- **The relative order of the relevant occurrences** (their spellings
`rel`): the first `SORT`-free statement with a row for every one of
them, which must list each once; its order. Else `commonOrderUnknown`. -/
def orderOf (rows : List MapRow) (rel : List String) : Except Problem (List String) :=
  let covering := (statements rows).filter fun (st, os) =>
    !hasSort st.2 && rel.all os.contains
  match covering with
  | [] => .error (.commonOrderUnknown
      "no input-section statement without SORT lists every relevant input (a sorted link, or one whose inputs have no common section)")
  | (st, os) :: _ =>
    let listed := os.filter rel.contains
    if listed.Nodup then .ok listed
    else .error (.commonOrderUnknown s!"the statement {reprStr st.2} lists a relevant input twice")

/-! ## Intake -/

/-- The owner and spelling rules (section 3.1): every row's owner is a
selected input; a spelling two occurrences share is not one the
evidence reads; no input is LTO intermediate code; an input with a row
of our names has a map row (`--just-symbols`). -/
def ownerProblems (ns : Std.HashSet Label) (w : InputWitness) : List Problem :=
  let names : Std.HashSet String := Std.HashSet.ofList (w.inputs.map (·.name))
  let owners : Std.HashSet String := Std.HashSet.ofList (w.rows.map (·.owner) ++ w.allocs.map (·.file))
  let counts : Std.HashMap String Nat := w.inputs.foldl (fun m o => m.insert o.name (m.getD o.name 0 + 1)) {}
  ((w.rows.filter fun r => !names.contains r.owner).map fun r =>
      Problem.commonInputUnknown s!"the map row {r.name} of {r.owner}, which is not a selected input") ++
  ((w.inputs.filter fun o => o.secs.any (·.name.startsWith ".gnu.lto_")).map fun o =>
      Problem.commonInputUnknown s!"the input {o.name} is LTO intermediate code") ++
  ((w.inputs.filter fun o => (ourSyms ns o).length != 0 && !owners.contains o.name).map fun o =>
      Problem.commonInputUnknown s!"the input {o.name} has a row of our names and no section row in the map (--just-symbols?)") ++
  ((w.inputs.filter fun o => 1 < counts.getD o.name 0 && ((ourSyms ns o).length != 0 || owners.contains o.name)).map
      (·.name) |>.eraseDups |>.map Problem.commonInputAmbiguous)

/-- The occurrence carrying each unit's note (`none`: none or several),
in unit order. -/
def noteOccs (w : InputWitness) (objs : List UnitObj) : List (Option InputObj) :=
  objs.map fun o => match w.inputs.filter (·.notes.contains o.note) with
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
  (if units.length != objs.length then
    [.commonUnitInput "" s!"{units.length} units and {objs.length} replayed objects"] else []) ++
  (units.zip objs).filterMap fun (u, o) =>
    match w.inputs.filter (·.notes.contains o.note) with
    | [i] => (unitIdentity o i).map (.commonUnitInput u.name ·)
    | [] => some (.commonUnitInput u.name "no selected input carries its record")
    | _ => some (.commonUnitInput u.name "several selected inputs carry its record")

/-- **The association** (section 4): our units' occurrences first, then
the evidence occurrences in the input order `order`. The witness does
not carry one: the check computes it, and the theorems are stated over
it. -/
def associate (uo : List InputObj) (evs : List InputObj) (order : List String) : List (Nat × Nat) :=
  let evOrdered := order.filterMap fun sp => evs.find? (·.name == sp)
  (uo.map (·.occ) ++ evOrdered.map (·.occ)).zipIdx.map fun (o, i) => (i, o)

/-! ## The image row (section 5.3, phase 1) -/

/-- The candidate image rows of `n`: the parsed `.symtab`'s defined rows
of the name, less the null row, `STT_SECTION` and `STT_FILE`. -/
def rowCands (f : Elf.File) (n : Label) : List Elf.Symbol :=
  f.symbols.filter fun s =>
    s.index != 0 && s.name == n && s.type != Elf.STT_SECTION && s.type != Elf.STT_FILE && s.defined

/-- **The image row of `n`**, from the parsed `.symtab` (`f.symbols`,
not the reader's): the one defined non-local row; else, for a name our
units make hidden (`hidden`), the one defined local row; else none. Two
candidates are refused (`commonAllocation`). -/
def imageRowOf (f : Elf.File) (hidden : Std.HashSet Label) (n : Label) : Except Problem (Option Elf.Symbol) :=
  let rows := rowCands f n
  match rows.filter (·.bind != Elf.STB_LOCAL) with
  | [s] => .ok (some s)
  | _ :: _ :: _ => .error (.commonAllocation n "the image has two non-local defined rows of it")
  | [] =>
    if !hidden.contains n then .ok none
    else match rows with
      | [] => .ok none
      | [s] => .ok (some s)
      | _ => .error (.commonAllocation n "the image has two local defined rows of it")

/-- One name's step of the image rows: its row (`imageRowOf`), refused if
`STT_COMMON` (until #1102). -/
def imageRowStep (f : Elf.File) (hidden : Std.HashSet Label) (m : Std.HashMap Label Elf.Symbol) (n : Label) :
    Except Problem (Std.HashMap Label Elf.Symbol) := do
  match ← imageRowOf f hidden n with
  | some s =>
    if s.type == STT_COMMON then throw (Problem.commonRow n "a final STT_COMMON row (refused until #1102)")
    else pure (m.insert n s)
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
def placeSection (byOwner : Std.HashMap String (List MapRow)) (n : Label) (o : InputObj) (k : Nat) :
    Except Problem (Nat × String) :=
  match o.secs[k]? with
  | none => .error (.commonInputSection o.name n s!"section index {k}, which the input does not have")
  | some sec =>
    let rs := (byOwner.getD o.name []).filter (·.name == sec.name)
    if rs.isEmpty then .error (.commonMapIncomplete n s!"the section {sec.name} of {o.name}")
    else if rs.all (·.out.isNone) then .error (.commonDiscarded n s!"the section {sec.name} of {o.name}")
    else if (o.secs.zipIdx.filter fun (s, i) => i != k && s.name == sec.name).length != 0 then
      .error (.commonInputSection o.name n s!"another section of the input is named {sec.name}")
    else match rs with
      | [r] => match r.out with
        | some out =>
          if r.size != sec.size then
            .error (.commonInputSection o.name n s!"the map gives {sec.name} the size {r.size}, not its sh_size {sec.size}")
          else .ok (r.addr, out)
        | none => .error (.commonDiscarded n s!"the section {sec.name} of {o.name}")
      | _ => .error (.commonInputSection o.name n s!"the section {sec.name} has {rs.length} map rows")

/-- **The common allocation of `n`** (section 5.3, phase 2), of size
`s` and alignment `a`, with the image row `img`: its base, or why it is
not witnessed. -/
def allocOf (f : Elf.File) (w : InputWitness) (rows : List WRow) (n : Label) (s a : Nat)
    (img : Option Elf.Symbol) : Except Problem Nat := do
  let table := w.allocs.filter (·.name == n)
  let some c := (match table with | [c] => some c | _ => none)
    | throw (.commonAllocation n s!"the common table has {table.length} rows of it, not one")
  let rowsIdx := w.rows.zipIdx
  let symOf (i : Nat) := w.symRows.filter fun y => y.row == i && y.text == n
  let kept := rowsIdx.filter fun (r, i) => r.out.isSome && r.name == "COMMON" && !(symOf i).isEmpty
  if (rowsIdx.any fun (r, i) => r.out.isSome && r.name == "LARGE_COMMON" && !(symOf i).isEmpty) then
    throw (.commonAllocation n "it is allocated in a LARGE_COMMON row")
  match img with
  | none =>
    if !kept.isEmpty then throw (.commonAllocation n "the kept allocation has no final symbol in the image")
    else if w.rows.any fun r => r.out.isNone && r.name == "COMMON" && r.owner == c.file then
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
    let after := (w.symRows.dropWhile fun y => !(y.row == i && y.text == n)).drop 1
    match after.find? (·.row == i) with
    | some y => unless b + s ≤ y.addr do throw (.commonAllocation n s!"the next symbol {y.text} starts inside it")
    | none => pure ()
    unless rows.any fun x => x.input == r.owner && x.sym.name == n && (x.form matches .common ..) do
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

/-- **The dynamic refusals** (section 6), on the parsed ELF, for every
name of `names`, whatever its resolution: a shared object
(`commonShared`); the name in `.dynsym` (`commonDynamic`); an
`R_X86_64_COPY` relocation naming it (`commonCopy`). All are reported. -/
def dynProblems (f : Elf.File) (names : List Label) : List Problem :=
  let ns : Std.HashSet Label := Std.HashSet.ofList names
  let dyn : Std.HashSet Label := f.dynsyms.foldl (fun h s => if s.index != 0 then h.insert s.name else h) {}
  let copies := (f.dynRelocs.flatMap (·.relocs)).filterMap fun r =>
    if r.type == 5 then (f.dynsyms.find? (·.index == r.sym)).map (·.name) else none
  (if f.isShared then [.commonShared] else []) ++
    (names.filter dyn.contains).map .commonDynamic ++
    ((copies.filter ns.contains).eraseDups.map .commonCopy)

/-- **The active assignments** to our names (`commonAssigned`). -/
def assignProblems (ns : Std.HashSet Label) (w : InputWitness) : List Problem :=
  ((w.assigns.filter fun a => ns.contains a.target).map (·.target)).eraseDups.map .commonAssigned

/-- **Request validity** (section 5.3, phase 1): every common request of
our names, winning or losing, has a positive size and a power-of-two
alignment (`SymDef.commonValid`'s conditions), else `linkWith`'s own
`badCommon`. -/
def requestProblems (rows : List WRow) : List Problem :=
  (rows.filterMap fun r => match r.form with
    | .common s a _ => if 0 < s && 0 < a && a &&& (a - 1) == 0 then none else some r.sym.name
    | _ => none).eraseDups.map (.link ∘ .badCommon)

/-- **The provider-kind guard** (section 5.3, phase 2): a predicted
regular winner that is `STT_FUNC`, or `STT_NOTYPE` with a function
contract (`fnNames`: the `--foreign` contracts and our prototypes), is
refused (`commonProviderKind`). -/
def kindProblems (assoc : List (Nat × Nat)) (rows : List WRow) (fnNames : Std.HashSet Label) (names : List Label) :
    List Problem :=
  names.filterMap fun n => match predict assoc rows n with
    | some (.regular x) => match rowOfId assoc rows x with
      | some r =>
        if r.sym.type == Elf.STT_FUNC || (r.sym.type == Elf.STT_NOTYPE && fnNames.contains n) then
          some (.commonProviderKind n)
        else none
      | none => none
    | _ => none

/-- The map rows by owner, built once. -/
def rowsByOwner (rows : List MapRow) : Std.HashMap String (List MapRow) :=
  rows.foldr (fun r m => m.insert r.owner (r :: m.getD r.owner [])) {}

/-- **Every regular row's placement** (section 5.3, phase 2), losers
included: each `(occurrence, section index)` holding one, placed once. -/
def placeRows (w : InputWitness) (rows : List WRow) : Except Problem (Std.HashMap (Nat × Nat) (Nat × String)) := do
  let byOwner := rowsByOwner w.rows
  let byOcc : Std.HashMap Nat InputObj := w.inputs.foldl (fun m o => m.insert o.occ o) {}
  rows.foldlM (fun m r => match r.sym.place, byOcc[r.occ]? with
    | .section k _, some o =>
      if m.contains (r.occ, k) then pure m
      else do
        let p ← placeSection byOwner r.sym.name o k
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
  let order ← (orderOf w.rows (uo.filterMap (·.map (·.name)) ++ evs.map (·.name))).mapError ([·])
  need (w.inputs.flatMap (formProblemsOf ns))
  need (unitProblems w units objs)
  let assoc := associate (uo.filterMap id) evs order
  need (if (order.filterMap fun sp => evs.find? (·.name == sp)).length == evs.length then []
    else [.commonOrderUnknown "the evidence inputs' spellings are not unique in the input order"])
  need (assignProblems ns w)
  let hidden : Std.HashSet Label := Std.HashSet.ofList (units.flatMap (·.hidden))
  let imageRows ← (names.foldlM (imageRowStep f hidden) {}).mapError ([·])
  let byOcc : Std.HashMap Nat InputObj := w.inputs.foldl (fun m o => m.insert o.occ o) {}
  let rows := assoc.flatMap fun (_, o) => match byOcc[o]? with
    | some i => inputRows ns i
    | none => []
  need (requestProblems rows)
  need (kindProblems assoc rows fnNames names)
  let placed ← (placeRows w rows).mapError ([·])
  let allocs ← (names.filterMapM fun n => match predict assoc rows n with
    | some (.commonStorage s a) => do
      let b ← allocOf f w rows n s a imageRows[n]?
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

/-- An evidence occurrence's pieces (section 5.2): one per section
holding a regular row of our names, as placed, opq, of the kind of
the image's output section, with one label per distinct `(name,
offset)`. Rows of one name at two places are refused
(`commonInputSection`). Each piece comes with its base and size. -/
def evidencePieces (R : RawImage) (g : Gathered) (o : InputObj) : Except Problem (List (Nat × Nat × SecKind × List (Label × Nat))) := do
  let rs := g.rows.filter (·.occ == o.occ)
  let regs := rs.filterMap fun r => match r.sym.place with
    | .section k v => some (r.sym.name, k, v)
    | _ => none
  -- One place per name.
  for (n, k, v) in regs do
    if regs.any fun (n', k', v') => n' == n && (k' != k || v' != v) then
      throw (.commonInputSection o.name n "rows of it at two places of one input")
  let ks := (regs.map (·.2.1)).eraseDups
  ks.mapM fun k => do
    let some sec := o.secs[k]? | throw (.commonInputSection o.name "" s!"section index {k}")
    let some (a, out) := g.placed[(o.occ, k)]? | throw (.commonInputSection o.name "" s!"section {sec.name} is not placed")
    let some kind := (R.sections.find? (·.name == out)).bind (·.kind)
      | throw (.commonInputSection o.name "" s!"its output section {out} is not one of the image's, or has no model kind")
    let labels := ((regs.filter (·.2.1 == k)).map fun (n, _, v) => (n, v)).eraseDups
    pure (a, sec.size, kind, labels)

/-- `[b, b + s)` meets the extents `ivs`. -/
def inAny (ivs : List (Nat × Nat)) (v : Nat) : Bool := ivs.any fun (a, b) => a ≤ v && v < b

/-- **The model of a link with commons** (section 5.2): the placed units,
the evidence components, the opaque component (today's foreign pieces
less our pieces and the reserved ranges, with today's definitions less
our names and the symbols in reserved ranges), `modelLink` of them with
the common bases, and the model-stage problems, which `modelWith`
reports today, on the full component list. -/
def modelCommons (f : Elf.File) (R : RawImage) (units : List CompiledUnit) (contracts : List ForeignFn)
    (envRet : Label) (w : InputWitness) (g : Gathered) : Except (List Problem) (List Problem × CommonModel) := do
  let ns : Std.HashSet Label := Std.HashSet.ofList g.names
  let syms := f.definedSymbols
  let ours ← (units.mapM (place f.sections syms)).mapError ([·])
  let ourPieces := ours.flatMap (·.pieces)
  let inOurs (v : Nat) := ourPieces.any fun p => p.base ≤ v && v < p.hi
  let strongOurs := units.flatMap fun u => (u.defs.filter (!·.weak)).map (·.name)
  let weakOurs := units.flatMap fun u => (u.defs.filter (·.weak)).map (·.name)
  let byOcc : Std.HashMap Nat InputObj := w.inputs.foldl (fun m o => m.insert o.occ o) {}
  let k := units.length
  let evOccs := (g.assoc.filter (k ≤ ·.1)).filterMap fun (_, o) => byOcc[o]?
  let evPieces ← (evOccs.mapM (evidencePieces R g)).mapError ([·])
  let allocIvs := g.bases.filterMap fun (n, b) => (g.allocSizes.lookup n).map fun s => (b, b + s)
  let evIvs := evPieces.flatten.map fun (a, sz, _, _) => (a, a + sz)
  let inForeign (v : Nat) := !inOurs v && !inAny allocIvs v && R.sections.any fun s => s.addr ≤ v && v < s.addr + s.size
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
  let fdef (s : RawSym) : SymDef :=
    let decl := (contracts.find? (·.name == s.name)).map (·.arity)
    { name := s.name, weak := s.weak, func := s.func || (decl.isSome && !s.obj), size := s.size, arity := decl }
  -- The evidence component, by index in `evPieces`, holding an address.
  let evAt (v : Nat) : Option Nat := evPieces.zipIdx.findSome? fun (ps, j) =>
    if ps.any fun (a, sz, _, _) => a ≤ v && v < a + sz then some j else none
  let envLabel ← match syms.filter (·.name == envRet) with
    | [s] => pure (if fsyms.any (·.name == envRet) then [] else [(envRet, s.value)])
    | _ => throw [Problem.envRetMissing envRet]
  let labelsAt (j : Nat) := (fsyms.filter (evAt ·.value == some j)).map (fun s => (s.name, s.value)) ++
    envLabel.filter (evAt ·.2 == some j)
  let evs : List Component := (evOccs.zip evPieces).zipIdx.map fun ((o, ps), j) =>
    let extra := labelsAt j
    { foreign := true, relro := [],
      defs := ((g.rows.filter (·.occ == o.occ)).map WRow.toDef) ++
        (fsyms.filter (evAt ·.value == some j)).map fdef,
      pieces := ps.map fun (a, sz, kind, ls) =>
        opaquePiece kind a sz (sortByFast (·.2)
          (ls ++ (extra.filter fun (_, v) => a ≤ v && v < a + sz).map fun (l, v) => (l, v - a))) }
  let reserved : List Piece := (evIvs ++ allocIvs).map fun (a, b) =>
    { foreign := true, kind := .bss, base := a, dirs := [blank (b - a)] }
  let opSyms := fsyms.filter fun s => (evAt s.value).isNone
  let opq : Component :=
    { foreign := true,
      pieces := foreignPiecesFast R (ourPieces ++ reserved) (opSyms.map (fun s => (s.name, s.value)) ++
        envLabel.filter fun x => (evAt x.2).isNone),
      defs := opSyms.map fdef, relro := (relroRanges f).filter fun (lo, hi) => lo < hi }
  let cs := ours ++ evs ++ [opq]
  let fdefs := fsyms.map fdef
  let missing := contracts.filter (fun g => !fdefs.any fun d => d.name == g.name && d.func)
    |>.map (Problem.foreignMissing ·.name)
  let code := foreignCodeLabels R fsyms (piecesCallees ourPieces) ++ [envRet]
  let missing := foreignConflicts contracts ++ missing ++ contractProblems ours code contracts ++
    visProblems syms units cs f.isShared localised f.isDynamic ++
    weakTies fsyms weakOurs ++
    ((symTypeProblems syms cs).filter fun p => match p with | .symType l _ => !ns.contains l | _ => true) ++
    (alignErrors (placements units ours)).map .image
  match modelLink g.bases cs envRet with
  | .ok L =>
    pure (missing ++ (opq.relro.filter (!L.relro.contains ·)).map (fun (lo, hi) => .relroDropped lo hi),
      { ours, evs, opq, commons := g.bases, fsyms, L })
  | .error es => throw (missing ++ linkProblems R (cs.flatMap (·.pieces)) es)

/-! ## Phase 4: after the model (section 5.3) -/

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
  ((L.inputs.filter (·.2.form != .regular)).map (·.2.name)).eraseDups.filterMap fun n =>
    match indexResolution idx n with
    | some (.commonStorage _ a) => some (n, a)
    | _ => none

/-- **The final row** of `n` (section 5.3, phase 4, `commonRow`): the
image row `sym` is at the model's address, of the size `size` (which is
also the model's symbol's), `STB_GLOBAL` (or `STB_LOCAL` for a hidden
name of ours), of type `type`, and the reader's row passes
`LinkCheck.symOkWith` against the model's symbol. -/
def finalRowProblems (m : Std.HashMap Label Int64) (L : Linked)
    (symIdx : Std.HashMap Label SymDef) (rIdx : Std.HashMap String RawSym) (hidden : Std.HashSet Label)
    (n : Label) (sym : Elf.Symbol) (size type : Nat) : List Problem :=
  if (m[n]?).map (·.toBitVec.toNat) != some sym.value then [.commonRow n "the image row is not at the model's address"]
  else if sym.size != size then [.commonRow n s!"its st_size is {sym.size}, not {size}"]
  else if (symIdx[n]?).map (·.size) != some size then [.commonRow n "the model's symbol has another size"]
  else if !(sym.bind == Elf.STB_GLOBAL || (sym.bind == Elf.STB_LOCAL && hidden.contains n)) then
    [.commonRow n s!"its binding is {sym.bind}, not STB_GLOBAL"]
  else if sym.type != type then [.commonRow n s!"its type is {sym.type}, not {type}"]
  else match symIdx[n]? with
    | some d =>
      if symOkWith (rIdx[·]?) (m[·]?) (fun x => L.externs.any (·.1 == x)) d then []
      else [.commonRow n "the reader's row of it fails the symbol comparison with the model's"]
    | none => [.commonRow n "the model has no symbol of it"]

/-- **Phase 4 for one name** (section 5.3): `contributions`, `storage`,
`provider`, `sized` and the final row, in that order. `k` is the number
of our units (the components before `k` are ours). -/
def phase4Name (f : Elf.File) (m : Std.HashMap Label Int64) (L : Linked)
    (idx : Std.HashMap Label (List (InputDefId × SymDef))) (symIdx : Std.HashMap Label SymDef)
    (rIdx : Std.HashMap String RawSym) (hidden : Std.HashSet Label) (byOcc : Std.HashMap Nat InputObj)
    (g : Gathered) (k : Nat) (n : Label) : List Problem :=
  if indexCanon idx n != witnessCanon g.assoc g.rows n then [.commonContribution n] else
  match indexResolution idx n, g.imageRows[n]? with
  | some (.commonStorage s _), some sym => finalRowProblems m L symIdx rIdx hidden n sym s Elf.STT_OBJECT
  | some (.regular x), some sym =>
    match rowOfId g.assoc g.rows x with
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
          else if k ≤ x.comp && L.providerDef n != some r.toDef then
            [.commonProvider n "the model's provider is not the witnessed row"]
          else if k ≤ x.comp && !((L.pieces.zip L.owners).any fun (p, o) => o == some x.comp && p.base == a) then
            [.commonProvider n "no piece of the provider's component is at the placed section"]
          else if k ≤ x.comp && r.sym.size == 0 then [.commonProviderUnsized n]
          else finalRowProblems m L symIdx rIdx hidden n sym r.sym.size r.sym.type
        | none => [.commonProvider n "the winning row's section is not placed"]
      | _, _ => [.commonProvider n "the winning row is not in a section of its input"]
  | some _, none => [.commonRow n "the image has no row of it"]
  | none, _ => [.commonContribution n]

/-- **Phase 4** for every name of ours. -/
def phase4Problems (f : Elf.File) (R : RawImage) (units : List CompiledUnit) (w : InputWitness) (g : Gathered)
    (L : Linked) (m : Std.HashMap Label Int64) (idx : Std.HashMap Label (List (InputDefId × SymDef))) :
    List Problem :=
  let symIdx : Std.HashMap Label SymDef := L.symbols.foldr (fun d s => s.insert d.name d) {}
  let rIdx : Std.HashMap String RawSym := R.symbols.foldr (fun d s => s.insert d.name d) {}
  let hidden : Std.HashSet Label := Std.HashSet.ofList (units.flatMap (·.hidden))
  let byOcc : Std.HashMap Nat InputObj := w.inputs.foldl (fun m o => m.insert o.occ o) {}
  g.names.flatMap (phase4Name f m L idx symIdx rIdx hidden byOcc g units.length)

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

/-- **The checks after the model** (section 5.2), as `checkFile` runs
them, with the common alignments in the PIE rules (obligation (a)) and
section 6's copy into an allocation. -/
def postProblems (f : Elf.File) (R : RawImage) (L : Linked) (m : Std.HashMap Label Int64) (listing : String)
    (start : Option Label) (iface : Option Open.Iface) (protos contracts : List ForeignFn)
    (units : List CompiledUnit) (aligns : List (Label × Nat)) : List Problem :=
  (checkFast m L R).map .image ++ relocProblemsFast f L ++ readBackProblemsFast m L R listing ++
    imageProblemsFast m f R L start ++ arityProblems protos contracts ++ sseProblems contracts ++
    (match iface with | some F => ifaceProblems L F (addrOfMap m) | none => []) ++
    pieProblemsFast m f L units iface aligns ++ sharedExportProblems (m[·]?) f L units ++ copyIntoProblems f L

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

/-- `checkFileCommons` of the parsed file `f`, its loader view `R`, and
the witness in canonical order. -/
def checkParsed (f : Elf.File) (R : RawImage) (listing : String) (units : List CompiledUnit)
    (contracts : List ForeignFn) (envRet : Label) (start : Option Label) (iface : Option Open.Iface)
    (protos : List ForeignFn) (w : InputWitness) (objs : List UnitObj) : List Problem :=
  match commonStage f R units contracts envRet protos w objs with
  | .error ps => if ps.isEmpty then [.commonInputUnknown "the common check failed without a diagnostic"] else ps
  | .ok (_, M) => postProblems f R M.L (labelMap M.L) listing start iface protos contracts units
      (commonAligns M.L (modelIndex M.L))

/-- **The linked-image check of a link with commons** (see the module
documentation): every problem found, `[]` when the image is the linked
program of our units, the evidence components and the opaque foreign
component, with the witness's evidence for each name of
`ourCommonNames units`. `units` are the kept units (the driver's
common-aware discard classification, `commonDiscardProblems`, runs
first, on every unit), `objs` their replayed objects, in order;
`contracts` the declared foreign contracts. The witness is read in the
canonical order of its occurrences (`canonWitness`). -/
def checkFileCommons (b : ByteArray) (listing : String) (units : List CompiledUnit) (contracts : List ForeignFn)
    (envRet : Label) (start : Option Label) (iface : Option Open.Iface) (protos : List ForeignFn)
    (w : InputWitness) (objs : List UnitObj) : List Problem :=
  if !occDistinct w then [.commonInputUnknown "two selected inputs have one occurrence identity"] else
  match Elf.parse b >>= fun f => f.toRawImage.map (f, ·) with
  | .error e => [.elf e]
  | .ok (f, R) => checkParsed f R listing units contracts envRet start iface protos (canonWitness w) objs

end VerifiedCC.Target.ImageCommons

namespace VerifiedCC.Target.ImageCommons

open VerifiedCC.Target.X64 VerifiedCC.Target.Link VerifiedCC.Target.LinkCheck VerifiedCC.Target.ImageCheck
open VerifiedCC.Target.CommonEvidence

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

/-- **`checkFileCommons_unassoc_perm`**: the verdict is invariant under
any permutation of the witness's inputs, the rest of the witness
unchanged. In particular under permuting or interleaving the
occurrences the association does not name, the associated ones keeping
their relative order, records and rows (settled item 16): the check
reads the inputs only in the order of their identities
(`canonWitness`), never in their list order. -/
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
  unfold checkFileCommons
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
  rw [List.mem_eraseDups, List.mem_map]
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
    ImageFacts f R L listing start iface protos contracts units ∧ copyIntoProblems f L = [] := by
  unfold postProblems at h
  simp only [List.append_eq_nil_iff, List.map_eq_nil_iff] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hc, hrel⟩, hrb⟩, him⟩, har⟩, -⟩, hif⟩, hpie⟩, hsh⟩, hcopy⟩ := h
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
  obtain ⟨⟨⟨⟨⟨⟨⟨hb, hs⟩, hro⟩, he⟩, hx⟩, -⟩, hz⟩, -⟩ := him'
  have hent := fun (hsf : f.isShared = false) =>
    entryProblems_nil (by simpa only [entryProblemsOf, hsf, Bool.false_eq_true, ite_false] using he)
  refine ⟨⟨hc, hrel, hrb, him, hpie0.1, hwf, check_initMem L R hc, check_code_unmapped L R hc,
    segmentProblems_nil hs, roSegmentProblems_nil hro, boundaryProblems_nil hb, exportProblems_nil hx,
    fun hsf => (hent hsf).1, fun hsf => (hent hsf).2.1, fun hsf => (hent hsf).2.2, zeroPieceProblems_nil hz,
    arityProblems_nil har, fun F hF => ifaceProblems_nil (addrOfMap_labelMap L) (by subst hF; exact hif),
    by rwa [labelMap_get] at hsh, fun hp n s a hr => hpie0.2 hp _ (hca n s a hr)⟩, hcopy⟩


/-- **The witness's internal consistency** (section 5.7, `w.valid`), as
the check decides it: the occurrences' identities are distinct; the
owner and spelling rules hold; every row of our names has an admitted
form; each unit's input is the one occurrence carrying its note and its
`UnitIdentity` holds; the input order the association is read in (our
units', then the evidence occurrences, from one `SORT`-free statement;
the association, `associate`, is total and injective by construction)
is read; and no
active assignment targets our names. -/
structure WitnessValid (units : List CompiledUnit) (objs : List UnitObj) (w : InputWitness) : Prop where
  occs : (w.inputs.map (·.occ)).Nodup
  owners : ownerProblems (Std.HashSet.ofList (ourCommonNames units)) w = []
  forms : w.inputs.flatMap (formProblemsOf (Std.HashSet.ofList (ourCommonNames units))) = []
  unitInputs : unitProblems w units objs = []
  order : ∃ order, orderOf w.rows ((noteOccs w objs).filterMap (·.map (·.name)) ++
      (evidenceOccs (Std.HashSet.ofList (ourCommonNames units)) w (noteOccs w objs)).map (·.name)) = .ok order
  assigns : assignProblems (Std.HashSet.ofList (ourCommonNames units)) w = []

/-- The pre-model phases' success: the dynamic refusals passed, the
witness is valid, and the evidence gathered is about our names and the
association the check computes from the inputs. -/
theorem gather_ok {f : Elf.File} {units : List CompiledUnit} {fnNames : Std.HashSet Label} {w : InputWitness}
    {objs : List UnitObj} {g : Gathered} (hd : (w.inputs.map (·.occ)).Nodup)
    (h : gather f units fnNames w objs = .ok g) :
    dynProblems f (ourCommonNames units) = [] ∧ WitnessValid units objs w ∧
      g.names = ourCommonNames units ∧ ∃ order, orderOf w.rows ((noteOccs w objs).filterMap (·.map (·.name)) ++
        (evidenceOccs (Std.HashSet.ofList (ourCommonNames units)) w (noteOccs w objs)).map (·.name)) = .ok order ∧
      g.assoc = associate ((noteOccs w objs).filterMap id)
        (evidenceOccs (Std.HashSet.ofList (ourCommonNames units)) w (noteOccs w objs)) order := by
  unfold gather at h
  obtain ⟨h1, h⟩ := need_ok h
  obtain ⟨h2, h⟩ := need_ok h
  obtain ⟨order, ho, h⟩ := bind_ok h
  obtain ⟨h3, h⟩ := need_ok h
  obtain ⟨h4, h⟩ := need_ok h
  obtain ⟨-, h⟩ := need_ok h
  obtain ⟨h7, h⟩ := need_ok h
  obtain ⟨_, -, h⟩ := bind_ok h
  obtain ⟨-, h⟩ := need_ok h
  obtain ⟨-, h⟩ := need_ok h
  obtain ⟨_, -, h⟩ := bind_ok h
  obtain ⟨_, -, h⟩ := bind_ok h
  cases h
  exact ⟨h1, ⟨hd, h2, h3, h4, ⟨order, mapError_ok ho⟩, h7⟩, rfl, order, mapError_ok ho, rfl⟩


/-- **An image row of `n`** as phase 1 selects it (`imageRowOf`): a row
of the parsed `.symtab` (not the reader's), not the null row, named `n`,
neither `STT_SECTION` nor `STT_FILE`, defined, and not `STT_COMMON`;
either the one such non-local row, or, with none, the one such local
row of a name our units make hidden. -/
structure ImageRow (f : Elf.File) (units : List CompiledUnit) (n : Label) (s : Elf.Symbol) : Prop where
  mem : s ∈ f.symbols
  cand : s.index ≠ 0 ∧ s.name = n ∧ s.type ≠ Elf.STT_SECTION ∧ s.type ≠ Elf.STT_FILE ∧ s.defined = true
  notCommon : s.type ≠ STT_COMMON
  unique : (rowCands f n).filter (·.bind != Elf.STB_LOCAL) = [s] ∨
    ((rowCands f n).filter (·.bind != Elf.STB_LOCAL) = [] ∧ n ∈ units.flatMap (·.hidden) ∧ rowCands f n = [s])

theorem imageRow_of {f : Elf.File} {units : List CompiledUnit} {n : Label} {s : Elf.Symbol}
    (h : imageRowOf f (Std.HashSet.ofList (units.flatMap (·.hidden))) n = .ok (some s))
    (hc : s.type ≠ STT_COMMON) : ImageRow f units n s := by
  have hu : (rowCands f n).filter (·.bind != Elf.STB_LOCAL) = [s] ∨
      ((rowCands f n).filter (·.bind != Elf.STB_LOCAL) = [] ∧ n ∈ units.flatMap (·.hidden) ∧
        rowCands f n = [s]) := by
    unfold imageRowOf at h
    simp only at h
    split at h
    · rename_i t ht; simp only [Except.ok.injEq, Option.some.injEq] at h; subst h; exact .inl ht
    · cases h
    · rename_i ht
      split at h
      · cases h
      · rename_i hh
        simp only [Bool.not_eq_true', Bool.not_eq_false, Std.HashSet.contains_ofList,
          List.contains_iff_mem] at hh
        split at h
        · cases h
        · rename_i t ht'; simp only [Except.ok.injEq, Option.some.injEq] at h; subst h; exact .inr ⟨ht, hh, ht'⟩
        · cases h
  have hm : s ∈ rowCands f n := by
    rcases hu with hu | ⟨-, -, hu⟩
    · exact (List.mem_filter.mp (hu ▸ List.mem_singleton_self s)).1
    · exact hu ▸ List.mem_singleton_self s
  unfold rowCands at hm
  rw [List.mem_filter] at hm
  obtain ⟨hm, hp⟩ := hm
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at hp
  exact ⟨hm, ⟨hp.1.1.1.1, hp.1.1.1.2, hp.1.1.2, hp.1.2, hp.2⟩, hc, hu⟩

theorem foldlM_imageRowStep {f : Elf.File} {hidden : Std.HashSet Label} :
    ∀ (ns : List Label) (m0 m : Std.HashMap Label Elf.Symbol),
      ns.foldlM (imageRowStep f hidden) m0 = .ok m → ∀ n s, m[n]? = some s →
        m0[n]? = some s ∨ (n ∈ ns ∧ imageRowOf f hidden n = .ok (some s) ∧ s.type ≠ STT_COMMON)
  | [], m0, m, h, n, s, hs => by
    simp only [List.foldlM, pure, Except.pure, Except.ok.injEq] at h; subst h; exact .inl hs
  | x :: xs, m0, m, h, n, s, hs => by
    rw [List.foldlM_cons] at h
    obtain ⟨m1, h1, h⟩ := bind_ok h
    rcases foldlM_imageRowStep xs m1 m h n s hs with h0 | ⟨hm, hr⟩
    · unfold imageRowStep at h1
      obtain ⟨o, ho, h1⟩ := bind_ok h1
      cases o with
      | none => simp only [pure, Except.pure, Except.ok.injEq] at h1; subst h1; exact .inl h0
      | some t =>
        simp only at h1
        split at h1
        · simp [throw, throwThe, MonadExceptOf.throw] at h1
        · rename_i hc
          simp only [pure, Except.pure, Except.ok.injEq] at h1; subst h1
          rw [Std.HashMap.getElem?_insert] at h0
          split at h0
          · rename_i hx
            simp only [beq_iff_eq] at hx; subst hx
            simp only [Option.some.injEq] at h0; subst h0
            exact .inr ⟨List.mem_cons_self .., ho, by simpa using hc⟩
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
  obtain ⟨rows, hrows, h⟩ := bind_ok h
  obtain ⟨-, h⟩ := need_ok h
  obtain ⟨-, h⟩ := need_ok h
  obtain ⟨_, -, h⟩ := bind_ok h
  obtain ⟨_, -, h⟩ := bind_ok h
  cases h
  intro n s hs
  rcases foldlM_imageRowStep _ _ _ (mapError_ok hrows) n s hs with h0 | ⟨hm, hr, hc⟩
  · simp at h0
  · exact ⟨hm, imageRow_of hr hc⟩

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
    have hmem : s.name ∈ ((((f.dynRelocs.flatMap (·.relocs)).filterMap fun r =>
        if r.type == 5 then (f.dynsyms.find? (·.index == r.sym)).map (·.name) else none).filter
          (Std.HashSet.ofList names).contains).eraseDups) := by
      rw [List.mem_eraseDups, List.mem_filter, List.mem_filterMap]
      refine ⟨⟨r, hr, by simp [ht, hs]⟩, ?_⟩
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
of ours, of type `type`. -/
structure FinalRow (L : Linked) (R : RawImage) (units : List CompiledUnit) (n : Label) (sym : Elf.Symbol)
    (sz ty : Nat) : Prop where
  addr : (L.addr n).map (·.toBitVec.toNat) = some sym.value
  size : sym.size = sz
  model : ∃ d, L.symbols.find? (·.name == n) = some d ∧ d.size = sz ∧ symOk L R d = true
  bind : sym.bind = Elf.STB_GLOBAL ∨ (sym.bind = Elf.STB_LOCAL ∧ n ∈ units.flatMap (·.hidden))
  type : sym.type = ty

theorem finalRowProblems_nil {L : Linked} {R : RawImage} {units : List CompiledUnit} {n : Label}
    {sym : Elf.Symbol} {size type : Nat}
    (h : finalRowProblems (labelMap L) L (L.symbols.foldr (fun d s => s.insert d.name d) {})
      (R.symbols.foldr (fun d s => s.insert d.name d) {}) (Std.HashSet.ofList (units.flatMap (·.hidden)))
      n sym size type = []) : FinalRow L R units n sym size type := by
  have hm : ∀ l, (labelMap L)[l]? = L.addr l := fun l => congrFun (labelMap_get L) l
  have hs := foldr_insert_get SymDef.name n L.symbols
  have hr : ∀ x, (R.symbols.foldr (fun d s => s.insert d.name d) ({} : Std.HashMap String RawSym))[x]? =
      R.symbols.find? (·.name == x) := fun x => foldr_insert_get RawSym.name x R.symbols
  unfold finalRowProblems at h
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
  simp only [bne_iff_ne, ne_eq, Decidable.not_not] at h1 h2 h3 h5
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

/-- **The storage fact** of `n` (section 5.3, phase 4), keyed by its
resolution in `L`: for common storage, the image's row of `n` is the
final row of the allocation's size; for a regular winner, the row the
witness selects by `InputDefId` is in a section of its input, placed at
`a` in the output section `out`, and the image's row of `n` is at the
placed `a + value`, in the image section `out` holding the placed
section; for our own winner the placed label is there too; for a foreign
one the model's provider is the row, a piece of its component is at
`a`, and the row is sized; and the image's row is the final row of the
selected row's size and type. No resolution is never accepted. -/
def StorageFact (f : Elf.File) (R : RawImage) (L : Linked) (units : List CompiledUnit) (w : InputWitness)
    (g : Gathered) (n : Label) : Prop :=
  match L.resolution n with
  | some (.commonStorage s _) => ∃ sym, g.imageRows[n]? = some sym ∧ FinalRow L R units n sym s Elf.STT_OBJECT
  | some (.regular x) => ∃ r sym sk v isec a out, rowOfId g.assoc g.rows x = some r ∧ g.imageRows[n]? = some sym ∧
      r.sym.place = .section sk v ∧ ((byOccOf w)[r.occ]?).bind (·.secs[secIndexOf r.sym.place]?) = some isec ∧
      g.placed[(r.occ, sk)]? = some (a, out) ∧ sym.value = a + v ∧
      (∃ sec, f.sections[sym.shndx]? = some sec ∧ sec.name = out ∧ sec.addr ≤ a ∧
        a + isec.size ≤ sec.addr + sec.size) ∧
      (x.comp < units.length → (L.addr n).map (·.toBitVec.toNat) = some (a + v)) ∧
      (units.length ≤ x.comp → L.providerDef n = some r.toDef ∧
        ((L.pieces.zip L.owners).any fun (p, o) => o == some x.comp && p.base == a) = true ∧ 0 < r.sym.size) ∧
      FinalRow L R units n sym r.sym.size r.sym.type
  | none => False

theorem phase4Name_nil {f : Elf.File} {R : RawImage} {L : Linked} {units : List CompiledUnit}
    {w : InputWitness} {g : Gathered} {n : Label}
    (h : phase4Name f (labelMap L) L (modelIndex L) (L.symbols.foldr (fun d s => s.insert d.name d) {})
      (R.symbols.foldr (fun d s => s.insert d.name d) {}) (Std.HashSet.ofList (units.flatMap (·.hidden)))
      (byOccOf w) g units.length n = []) :
    modelCanon L n = witnessCanon g.assoc g.rows n ∧ StorageFact f R L units w g n := by
  have hm : ∀ l, (labelMap L)[l]? = L.addr l := fun l => congrFun (labelMap_get L) l
  unfold phase4Name at h
  rw [indexCanon_eq, indexResolution_eq] at h
  split at h
  · cases h
  rename_i hc
  refine ⟨by simpa using hc, ?_⟩
  unfold StorageFact
  split at h
  · rename_i s _ sym hr hi
    rw [hr]; exact ⟨sym, hi, finalRowProblems_nil h⟩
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
by `InputDefId`) and `sized` (that row's `st_size` is positive). -/
structure CommonEvidence (units : List CompiledUnit) (objs : List UnitObj) (f : Elf.File) (R : RawImage)
    (w : InputWitness) (g : Gathered) (L : Linked) : Prop where
  assoc : ∃ order, orderOf w.rows ((noteOccs w objs).filterMap (·.map (·.name)) ++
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

/-- **What an accepted common check establishes** (section 5.7): the
image parses, `ours` is our units placed on it, the model's link is the
trusted `Link.linkWith` of the commons and `ours ++ foreign`, with the
model-stage problems empty (`modelCommons … = .ok ([], M)`); the image
facts of `checkFile_nil` hold of that link; and, for the witness in
canonical order (`canonWitness`, a permutation of its inputs), the
common evidence, the dynamic refusals and the witness's internal
consistency. -/
theorem checkFileCommons_nil {b : ByteArray} {listing : String} {units : List CompiledUnit}
    {contracts : List ForeignFn} {envRet : Label} {start : Option Label} {iface : Option Open.Iface}
    {protos : List ForeignFn} {w : InputWitness} {objs : List UnitObj}
    (h : checkFileCommons b listing units contracts envRet start iface protos w objs = []) :
    ∃ f R ours foreign commons L g M, Elf.parse b = .ok f ∧ f.toRawImage = .ok R ∧
      units.mapM (place f.sections f.definedSymbols) = .ok ours ∧
      Link.linkWith commons (ours ++ foreign) envRet = .ok L ∧
      gather f units (Std.HashSet.ofList (contracts.map (·.name) ++ protos.map (·.name))) (canonWitness w) objs =
        .ok g ∧
      modelCommons f R units contracts envRet (canonWitness w) g = .ok ([], M) ∧
      M.ours = ours ∧ M.foreign = foreign ∧ M.commons = commons ∧ M.L = L ∧
      ImageFacts f R L listing start iface protos contracts units ∧
      CommonEvidence units objs f R (canonWitness w) g L ∧ DynamicFacts f units L ∧
      WitnessValid units objs (canonWitness w) := by
  unfold checkFileCommons at h
  by_cases hd : occDistinct w = true
  · simp only [hd, Bool.not_true, Bool.false_eq_true, ite_false] at h
    cases hp : Elf.parse b with
    | error e => simp [hp, bind, Except.bind] at h
    | ok f =>
    cases hr : f.toRawImage with
    | error e => simp [hp, hr, bind, Except.bind, Except.map] at h
    | ok R =>
    simp only [hp, hr, bind, Except.bind, Except.map] at h
    unfold checkParsed at h
    split at h
    · split at h
      · cases h
      · rename_i hne; subst h; simp at hne
    · rename_i g M hst
      obtain ⟨hg, hm, h4⟩ := commonStage_ok hst
      obtain ⟨hdyn, hv, hnames, hassoc⟩ := gather_ok (canonWitness_nodup hd) hg
      obtain ⟨hours, -, hlink⟩ := modelCommons_ok hm
      have hlink' : Link.linkWith M.commons (M.ours ++ M.foreign) envRet = .ok M.L := by
        have : M.cs = M.ours ++ M.foreign := by simp [CommonModel.cs, CommonModel.foreign]
        rw [← this, ← LinkWithFast.linkWithFast_apply]; exact hlink
      obtain ⟨hif, hcopy⟩ := postProblems_facts h (linkWith_wf hlink') (fun _ _ _ hr => mem_commonAligns hr)
      unfold phase4Problems at h4
      have h4' := List.flatMap_eq_nil_iff.mp h4
      have hph : ∀ n ∈ ourCommonNames units, modelCanon M.L n = witnessCanon g.assoc g.rows n ∧
          StorageFact f R M.L units (canonWitness w) g n := fun n hn =>
        phase4Name_nil (h4' n (hnames ▸ hn))
      refine ⟨f, R, M.ours, M.foreign, M.commons, M.L, g, M, rfl, hr, hours, hlink', hg, hm, rfl, rfl, rfl, rfl,
        hif, ⟨hassoc, fun n hn => (hph n hn).1, fun n hn => (hph n hn).2, gather_imageRows hg, ?_, ?_⟩,
        ⟨(dynProblems_facts hdyn).1, (dynProblems_facts hdyn).2.1, (dynProblems_facts hdyn).2.2,
          copyIntoProblems_facts hcopy, hdyn, hcopy⟩, hv⟩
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
  · simp [hd] at h

end VerifiedCC.Target.ImageCommons
