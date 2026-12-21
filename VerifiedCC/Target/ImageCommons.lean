/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Target.ImageCheck
import VerifiedCC.Target.CommonEvidence
import VerifiedCC.Target.LinkWithFacts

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
   (`orderOf`), the input forms of section 3.2 (`formProblems`), the
   association and each unit's `UnitIdentity` (`assocProblems`);
4. the active assignments (`assignProblems`);
5. the image row of each name (`imageRowOf`) and the interim
   `STT_COMMON` guard;
6. request validity (`requestProblems`);
7. the provider-kind guard (`kindProblems`);
8. every regular row's placement (`placementProblems`);
9. the common allocations (`allocOf`), giving the bases;
10. the model (`modelLink`, the one call of `Link.linkWith`), its own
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
the evidence occurrences in the input order `order`. Checked equal to
`w.assoc`. -/
def associate (uo : List InputObj) (evs : List InputObj) (order : List String) : List (Nat × Nat) :=
  let evOrdered := order.filterMap fun sp => evs.find? (·.name == sp)
  (uo.map (·.occ) ++ evOrdered.map (·.occ)).zipIdx.map fun (o, i) => (i, o)

/-! ## The image row (section 5.3, phase 1) -/

/-- **The image row of `n`**, from the parsed `.symtab` (`f.symbols`,
not the reader's): the one defined non-local row; else, for a name our
units make hidden (`hidden`), the one defined local row; else none. Two
candidates are refused (`commonAllocation`). -/
def imageRowOf (f : Elf.File) (hidden : Std.HashSet Label) (n : Label) : Except Problem (Option Elf.Symbol) :=
  let rows := f.symbols.filter fun s =>
    s.index != 0 && s.name == n && s.type != Elf.STT_SECTION && s.type != Elf.STT_FILE && s.defined
  match rows.filter (·.bind != Elf.STB_LOCAL) with
  | [s] => .ok (some s)
  | _ :: _ :: _ => .error (.commonAllocation n "the image has two non-local defined rows of it")
  | [] =>
    if !hidden.contains n then .ok none
    else match rows with
      | [] => .ok none
      | [s] => .ok (some s)
      | _ => .error (.commonAllocation n "the image has two local defined rows of it")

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
def placements (w : InputWitness) (rows : List WRow) : Except Problem (Std.HashMap (Nat × Nat) (Nat × String)) := do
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
  need (if w.assoc == assoc then []
    else [.commonUnitInput "" s!"the witness's association {w.assoc} is not the one its inputs give, {assoc}"])
  need (assignProblems ns w)
  let hidden : Std.HashSet Label := Std.HashSet.ofList (units.flatMap (·.hidden))
  let imageRows ← (names.foldlM (fun (m : Std.HashMap Label Elf.Symbol) n => do
      match ← imageRowOf f hidden n with
      | some s =>
        if s.type == STT_COMMON then throw (Problem.commonRow n "a final STT_COMMON row (refused until #1102)")
        else pure (m.insert n s)
      | none => pure m) {}).mapError ([·])
  let byOcc : Std.HashMap Nat InputObj := w.inputs.foldl (fun m o => m.insert o.occ o) {}
  let rows := assoc.flatMap fun (_, o) => match byOcc[o]? with
    | some i => inputRows ns i
    | none => []
  need (requestProblems rows)
  need (kindProblems assoc rows fnNames names)
  let placed ← (placements w rows).mapError ([·])
  let allocs ← (names.filterMapM fun n => match predict assoc rows n with
    | some (.commonStorage s a) => do
      let b ← allocOf f w rows n s a imageRows[n]?
      pure (some (n, b, s))
    | _ => pure none).mapError ([·])
  pure { names, assoc, rows, imageRows, placed, bases := allocs.map fun (n, b, _) => (n, b),
         allocSizes := allocs.map fun (n, _, s) => (n, s) }

end VerifiedCC.Target.ImageCommons
