/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.C.Value
import VerifiedCCSpec.C.Strings
import VerifiedCCSpec.C.Volatile
import VerifiedCCSpec.C.Profile
import VerifiedCCSpec.C.Env

/-!
# Linked programs, symbols and the startup state

The semantics is defined for a list of translation units, each the
frontend's elaborated `Program`, linked together (`Linked`). One
translation unit is the list of length one. Linking is symbol
resolution: every symbol with external linkage names one block, shared by
every unit that declares it, and the definition (if any unit has one)
says what the block is; a symbol with internal (or no) linkage names a
block of its own unit. A call through a function pointer whose block is
defined by one of the units runs that definition, so calls between
linked units are internal and produce no event (docs/C-SEMANTICS.md,
*Linking*). A symbol that no unit defines belongs to the environment.

The startup state (`InitMem`) has one block per symbol, holding the
units' initialisers, before any code runs (C11 5.1.2p1: objects with
static storage duration are initialised before program startup).
-/

namespace VerifiedCC.C

open LeanCFrontend LeanCFrontend.Ast

/-- A linked set of translation units for one target. -/
structure Linked where
  target : Target
  units : List Program
  /-- The profile of unit `u` (`Profile`, docs/C-SEMANTICS.md,
  *Linking*, *The profile of each unit*): the choices its options select (GCC's flags
  are per translation unit, and one link may mix them, but for the
  trailing-array level, `Linked.WF.flexLevel`). The library contracts
  read its edition and `Linked.WF.flexLevel` its trailing-array level;
  no other rule reads it yet. -/
  profile : Nat → Profile
  /-- The declarations unit `u` retains whether or not it uses them, by
  symbol (docs/design/COMMONS.md, section 3): a common definition that a
  rewrite of the linked source made a declaration
  (`Linked.dropShadowedCommons`, `Linked.overrideCommons`) stays a symbol
  of the link at its own position (`unitSyms`), so the symbols' order,
  and so the numbering of the startup blocks, is unchanged (for a unit
  with one global entry per symbol, as the frontend's: retaining a
  symbol keeps every entry of it), and an entity
  no unit names (a foreign `int *p = &x;` read through by our code) keeps
  its block. None for the units as elaborated (`srcOf`). -/
  retained : Nat → List String := fun _ => []
  /-- **The loader's data objects** (ledger 195 T a; docs/C-SEMANTICS.md,
  *Linking*): the external symbols of the units' objects that a dynamic
  loader running before the program may write (`EnvOp.loaderWrite`,
  `Block.loaderData`). A conservative list of candidates: for musl
  1.2.5's `libc.so` its inventory's `loader_data_objects`, of which the
  pinned loader writes some in every run (`__environ`), some only in some
  runs (`__malloc_replaced`, when lookup binds a replacement `malloc`),
  and only reads one (`__libc_version`, `const`, so not modifiable, C17
  6.7.3p6). Empty by default, and then the environment performs neither
  loader operation (`EnvOp.loaderWrite`, `EnvOp.handoff`; `Mem.loaderOn`);
  its other operations keep their own rules. A link without a list so
  permits the executions it did, and its target traces are unchanged; a
  response with a loader operation is there the environment's violation
  (`Mem.EnvBadOps`). -/
  loaderObjs : List String := []

/-- The composite table of unit `u` (its structures and unions, which
its types name by index). -/
def Linked.comps (L : Linked) (u : Nat) : Array Composite :=
  match L.units[u]? with
  | some P => P.composites
  | none => #[]

/-- The enum table of unit `u` (its enumerated types, which its types
name by index). -/
def Linked.enums (L : Linked) (u : Nat) : Array EnumInfo :=
  match L.units[u]? with
  | some P => P.enums
  | none => #[]

/-- The declared type `t` of an object of unit `u`, with that unit's
tables (`ObjType`, `Block.ty`). -/
def Linked.declTy (L : Linked) (u : Nat) (t : QualType) : DeclTy :=
  .declared { target := L.target, unit := u, comps := L.comps u, enums := L.enums u, type := t }

/-- The compatible integer type of entry `e` of unit `u`'s enum table
(C17 6.7.2.2p4, `EnumInfo.compatible`, GCC's choice), if the entry is
complete: an incomplete one (a GNU forward reference) has none yet. -/
def Linked.enumInt (L : Linked) (u : Nat) (e : Nat) : Option IntKind :=
  enumKind (L.enums u) e

/-- The enumerated types of unit `u₁` and unit `u₂` as `tyCompatIn`
compares them (`EnumCmp`). Compatible entries (C11 6.2.7p1): within one
unit, an entry only with itself (a unit's table has one entry per
enumerated type, so two entries are two types, 6.7.2.2p4 and 6.7.2.3p5);
across units, entries with the same tag and constants (`enumMatch`).
Each unit's entries have the compatible integer types of its own table
(`enumInt`). -/
def Linked.enumRel (L : Linked) (u₁ u₂ : Nat) : EnumCmp where
  rel a b :=
    if u₁ = u₂ then a == b else
      match (L.enums u₁)[a]?, (L.enums u₂)[b]? with
      | some e, some e' => enumMatch e e'
      | _, _ => false
  left := L.enumInt u₁
  right := L.enumInt u₂

/-- The program of unit `u` (an empty one for a unit that does not
exist). -/
def Linked.prog (L : Linked) (u : Nat) : Program := (L.units[u]?).getD default

/-- A symbol of the linked program: one with external linkage is global
(`unit = none`); one with internal or no linkage belongs to its unit (C11
6.2.2: the same identifier with internal linkage in two units denotes two
entities). -/
structure Sym where
  unit : Option Nat
  name : String
  deriving DecidableEq, Repr

/-- The symbol that `name`, declared in unit `u` with linkage `l`,
denotes. -/
def symOf (u : Nat) (name : String) (l : Linkage) : Sym :=
  if l = .external then ⟨none, name⟩ else ⟨some u, name⟩

/-- The linkage of the global object or function `name` in `P` (the
frontend gives the final linkage, C11 6.2.2, after every redeclaration). -/
def declLinkage (P : Program) (name : String) : Option Linkage :=
  match P.globals.toList.find? (·.symbol == name) with
  | some g => some g.linkage
  | none => (P.functions.toList.find? (·.symbol == name)).map (·.linkage)

/-! ### The symbols a unit uses

An unused declaration adds no symbol to the linked program, as in the
intake (`VerifiedCCSpec/Frontend/Slice.lean`, *Programs*: a declaration is
checked only when the unit refers to it, so an unused declaration of `double
unused` from a header is ignored): only the symbols a unit defines, and those
its definitions refer to, are symbols of the linked program (`unitSyms`), and
only they get symbol blocks at startup (`Linked.syms`; the other startup
blocks are `InitMem`'s). Declarations still count where the semantics asks
about every declaration of a symbol (`Linked.funDecls`), as
`Linked.NoreturnFn` does. -/

mutual
/-- The global symbols an expression refers to (`var (.global s _)`,
through the symbol's own name or another C name of it: the symbol is the
entity either way),
including inside the subexpressions, initialisers and statements of
every form the frontend has. -/
def exprRefs : Ast.Expr → List String
  | .mk n _ _ _ => nodeRefs n

def nodeRefs : ExprNode → List String
  | .var (.global s _) => [s]
  | .var (.local _) | .intConst _ | .floatConst _ | .complexConst .. | .stringLit _ | .sizeofType ..
  | .alignofType .. | .atomicFence _ | .atomicSignalFence _ => []
  -- A label's address (GNU `&&label`) names a function's label, not a
  -- symbol the program links; outside the slice (`Slice`, `slice.label-address`).
  | .labelAddr .. => []
  | .vlaSizeof _ e | .conv _ e _ _ _ | .unary _ _ e | .logNot e | .deref e _ | .addrOf e | .member e _ _
  | .bitField e _ _ | .complexPart _ e | .incDec _ _ e _ _ _ | .ptrIncDec _ _ e _ | .vaArg e
  | .atomicLoad e _ _ => exprRefs e
  | .arith _ _ a b _ | .cmp _ _ a b _ | .ptrAdd a b _ _ | .ptrDiff a b _ | .logAnd a b | .logOr a b
  | .comma a b | .assign a b | .compoundAssign _ _ a b _ _ _ _ | .ptrCompoundAssign a b _ _
  | .intPtrAddAssign a b _ _ | .atomicStore a b _ _ | .atomicExchange a b _ _ | .atomicRMW _ a b _ _
  | .vlaBoundExpr _ a b | .vmPtrIncDec _ _ a b =>
      exprRefs a ++ exprRefs b
  | .cond a b c | .vmPtrAdd a b c _ | .vmPtrDiff a b c | .atomicCompareExchange a b c _ _ _ _ _
  | .vmPtrCompoundAssign a b c _ =>
      exprRefs a ++ exprRefs b ++ exprRefs c
  | .call f args _ _ => exprRefs f ++ exprArrRefs args
  | .builtin _ args _ _ => exprArrRefs args
  | .compoundLit _ steps => stepArrRefs steps
  | .stmtExpr _ body v => stmtArrRefs body ++ optRefs v

def exprArrRefs : Array Ast.Expr → List String
  | ⟨es⟩ => exprListRefs es

def exprListRefs : List Ast.Expr → List String
  | [] => []
  | e :: es => exprRefs e ++ exprListRefs es

def optRefs : Option Ast.Expr → List String
  | none => []
  | some e => exprRefs e

def stepArrRefs : Array InitStep → List String
  | ⟨st⟩ => stepListRefs st

def stepListRefs : List InitStep → List String
  | [] => []
  | .store _ e :: st => exprRefs e ++ stepListRefs st
  | _ :: st => stepListRefs st

def stmtRefs : Stmt → List String
  | .expr e => exprRefs e
  | .init _ steps => stepArrRefs steps
  | .block _ body => stmtArrRefs body
  | .ite c t e => exprRefs c ++ stmtRefs t ++ stmtRefs e
  | .while c b | .switch c b => exprRefs c ++ stmtRefs b
  | .doWhile b c => stmtRefs b ++ exprRefs c
  | .for c st b _ => optRefs c ++ optRefs st ++ stmtRefs b
  | .case _ _ b | .default b | .label _ b => stmtRefs b
  | .ret e => optRefs e
  | .vlaBound _ e | .vlaAlloc _ e _ => exprRefs e
  | .vlaExit _ j => stmtRefs j
  | .asm _ outs ins => exprArrRefs outs ++ exprArrRefs ins
  | .computedGoto e => exprRefs e
  | .goto _ | .break | .continue | .null | .vlaFree _ | .vmDecl _ | .vmStatic .. | .pragma _ => []

def stmtArrRefs : Array Stmt → List String
  | ⟨ss⟩ => stmtListRefs ss

def stmtListRefs : List Stmt → List String
  | [] => []
  | st :: ss => stmtRefs st ++ stmtListRefs ss
end

-- Thread-local storage: the names a typed static initialiser refers to.
mutual
/-- The global symbols the scalar expressions of a typed static
initialiser refer to (`exprRefs`), for `Linked.WF.tlsNoRef`. -/
def staticInitRefs : StaticInit → List String
  | .scalar e => exprRefs e
  | .array es | .struct es => staticArrRefs es
  | .union _ i => staticInitRefs i
  | .string _ | .zero => []

def staticArrRefs : Array StaticInit → List String
  | ⟨is⟩ => staticListRefs is

def staticListRefs : List StaticInit → List String
  | [] => []
  | i :: is => staticInitRefs i ++ staticListRefs is
end

/-- The global symbols the definitions of `P` refer to: in the bodies of
its function definitions, and in the initialisers of its object
definitions, as addresses of the flattened form and as the names of the
typed form (`staticInitRefs`). A name only the typed form keeps, as `a`
in `int *p = (int *)((char *)a + 1) ? &b : 0;`, whose flattened form is
the address of `b`, is used (C17 6.9p5: used in an expression), so it
has a block and `InitExprsOK` evaluates the initialiser's operations on
it (issue #922). -/
def usedSyms (P : Program) : List String :=
  P.functions.toList.flatMap (fun f => match f.body with
    | some b => stmtRefs b.body
    | none => []) ++
  P.globals.toList.flatMap (fun g => if g.status = .declaration then [] else match g.init with
    | some i => i.flat.toList.filterMap (fun
      | .addr s _ => some s
      | _ => none) ++ staticInitRefs i.typed
    | none => [])

/-- The symbols unit `u` defines, or declares and uses (`usedSyms`), or
declares and retains (`keep`, `Linked.retained`). -/
def unitSyms (u : Nat) (P : Program) (keep : List String := []) : List Sym :=
  (P.globals.toList.filter fun g =>
      g.status != .declaration || (usedSyms P).contains g.symbol || keep.contains g.symbol).map
      (fun g => symOf u g.symbol g.linkage) ++
    (P.functions.toList.filter fun f => f.body.isSome || (usedSyms P).contains f.symbol).map
      (fun f => symOf u f.symbol f.linkage)

/-- Remove later duplicates. -/
def dedup {α : Type} [DecidableEq α] : List α → List α :=
  List.foldl (fun acc a => if a ∈ acc then acc else acc ++ [a]) []

/-- Every symbol of the linked program (defined, or declared and used,
by some unit, or retained, `Linked.retained`), once each, in order of
first included occurrence (an entry `unitSyms` filters out does not
count). Block `i` of the startup memory is symbol `i`. -/
def Linked.syms (L : Linked) : List Sym := dedup (L.units.zipIdx.flatMap fun (P, u) => unitSyms u P (L.retained u))

/-- The loader's data object that the startup block `b` is
(`Linked.loaderObjs`, `Block.loaderData`): the name of the external
symbol `L.syms[b]`, if it is listed. -/
def Linked.loaderDataOf (L : Linked) (b : Nat) : Option String :=
  match L.syms[b]? with
  | some ⟨none, s⟩ => if s ∈ L.loaderObjs then some s else none
  | _ => none

theorem Linked.loaderDataOf_nil {L : Linked} (h : L.loaderObjs = []) (b : Nat) : L.loaderDataOf b = none := by
  unfold Linked.loaderDataOf; split <;> simp_all

/-- The block of a symbol. -/
def Linked.blockOf (L : Linked) (s : Sym) : Option BlockId :=
  if s ∈ L.syms then some (L.syms.idxOf s) else none

/-! ### String literals (the strings slice)

The array objects of string literals (C11 6.4.5p6: static storage
duration) are no symbols of the program: they have no linkage, the
units never declare them, and the linking checks say nothing of them.
Their blocks follow the symbols' in the startup memory, one per
`StringData` of each unit, in unit order (`Linked.strs`, `InitMem.strs`).
Each literal has its own object: the frontend gives every occurrence of
a literal its own `StringData`, and the semantics never merges two of
them (C11 6.4.5p7 leaves unspecified whether arrays with the same
elements are distinct; docs/C-SEMANTICS.md, *String literals*). -/

/-- The string-literal objects of the linked units, each with its unit,
in unit order: block `L.syms.length + i` of the startup memory is the
`i`-th. -/
def Linked.strs (L : Linked) : List (Nat × StringData) :=
  L.units.zipIdx.flatMap fun (P, u) => P.strings.toList.map (u, ·)

/-- **The static objects of the linked units** (ledger decision 49:d),
one per block of the startup memory below the environment's own storage
(`InitMem`): the symbols (`syms`), then the units' anonymous static
objects, each named as its unit names it, `⟨some u, name⟩`: the string
literals (`strs`, the literal's symbol `.str.N`, which no C identifier
spells, so no name of a symbol). Block `i` is the `i`-th. -/
def Linked.statics (L : Linked) : List Sym :=
  L.syms ++ L.strs.map fun x => ⟨some x.1, x.2.symbol⟩

theorem Linked.statics_length (L : Linked) : L.statics.length = L.syms.length + L.strs.length := by
  simp [Linked.statics]

/-- The block of the string literal `name` of unit `u` (the first of
that symbol, which the frontend makes unique in its unit). -/
def Linked.strBlock (L : Linked) (u : Nat) (name : String) : Option BlockId :=
  (L.strs.findIdx? fun x => x.1 == u && x.2.symbol == name).map (L.syms.length + ·)

/-- The block the global `name` denotes in unit `u` (C11 6.2.2), or,
for a name that is no global or function of the unit, the string literal
of that symbol (`Linked.strBlock`: an address in a static initialiser,
`const char *s = "x";`, names the literal's object by its symbol). -/
def Linked.resolve (L : Linked) (u : Nat) (name : String) : Option BlockId :=
  match L.units[u]? with
  | some P => match declLinkage P name with
    | some l => L.blockOf (symOf u name l)
    | none => L.strBlock u name
  | none => none

/-- The units, with their indices, that may declare symbol `s`. -/
def Linked.unitsOf (L : Linked) (s : Sym) : List (Nat × Program) :=
  match s.unit with
  | some u => match L.units[u]? with
    | some P => [(u, P)]
    | none => []
  | none => L.units.zipIdx.map fun (P, u) => (u, P)

/-- Every declaration of the object `s`, with its unit (used or not:
C11 6.2.7p2 asks all of them to be compatible). -/
def Linked.objDecls (L : Linked) (s : Sym) : List (Nat × GlobalVar) :=
  (L.unitsOf s).flatMap fun (u, P) =>
    (P.globals.toList.filter fun g => decide (symOf u g.symbol g.linkage = s)).map (u, ·)

/-- **A common definition** (docs/design/COMMONS.md, sections 2 and 3):
an external tentative definition with no initialiser whose frontend
entry is common (`GlobalVar.common`, the frontend's resolved decision
under `-fcommon` and the `common` and `nocommon` attributes). The one
predicate the contributions of the statements
(`Main.sourceContributions`) and the rewrites of the linked source
(`Linked.dropShadowedCommons`, `Linked.overrideCommons`) read. -/
def _root_.LeanCFrontend.Ast.GlobalVar.isCommonDef (g : GlobalVar) : Bool :=
  g.linkage == .external && g.status == .tentative && g.common && g.init.isNone

/-- Of a symbol's definitions, in link order, the first common one
(`GlobalVar.common`) and every one that is not common: each later common
definition is dropped. -/
def keepFirstCommon : List (Nat × GlobalVar) → List (Nat × GlobalVar)
  | [] => []
  | d :: ds => d :: if d.2.common then ds.filter (fun e => !e.2.common) else keepFirstCommon ds

/-- The definitions of the object `s` (a tentative definition is a
definition, with a zero initialiser: C11 6.9.2p2).

**Common symbols** (GCC's `-fcommon` and `common` attribute, C17 J.5.11;
docs/C-SEMANTICS.md, *Common symbols*): the common definitions of
`s` in several units are one object, as the linker merges them. Only the
first in link order (`keepFirstCommon`; `objDecls` lists the units in
order) counts as the definition; each later one is a declaration of it
(it stays in `objDecls`, so `Linked.WF` still checks it against the
others). Which one is kept does not matter in a well-formed link
(`Linked.WF.commons`, with `sameSize`): each would give the same block
(`Linked.commonDefs_agree`, VerifiedCC/C/ObjDefs.lean). A common
definition together with one that is not common is two definitions
(`oneDef`), refused: the linker would let the other prevail (a weak one
aside, which resolution drops, `defsExt`). -/
def Linked.objDefs (L : Linked) (s : Sym) : List (Nat × GlobalVar) :=
  keepFirstCommon ((L.objDecls s).filter fun (_, g) => g.status != .declaration)

/-- Every declaration of the function `s`, with its unit. -/
def Linked.funDecls (L : Linked) (s : Sym) : List (Nat × FunctionDecl) :=
  (L.unitsOf s).flatMap fun (u, P) =>
    (P.functions.toList.filter fun f => decide (symOf u f.symbol f.linkage = s)).map (u, ·)

/-- The definitions of the function `s`, with their bodies. -/
def Linked.funDefs (L : Linked) (s : Sym) : List (Nat × FunctionDecl × FunctionBody) :=
  (L.funDecls s).filterMap fun (u, f) => f.body.map fun b => (u, f, b)

/-- The definition of the function `sym` of unit `u`, as named by a
function block (`BlockKind.function (some u) sym`). -/
def Linked.funDefIn (L : Linked) (u : Nat) (sym : String) : Option (FunctionDecl × FunctionBody) :=
  match L.units[u]? with
  | some P => match P.functions.toList.find? (·.symbol == sym) with
    | some f => f.body.map (f, ·)
    | none => none
  | none => none

/-! ### Linking

`Linked.WF` is what linking checks (C11 6.9p5, 6.2.7p2); a set of units
that fails it does not link, and has no semantics. The slice's
restrictions on declarations are part of it. -/

/-- The flattened initialiser of a defined object, as abstract bytes
(lean-c-frontend `docs/AST.md`, *Static and thread storage*): zero runs,
little-endian integers, the little-endian bit patterns of floating
values (as folded by the frontend, C11 6.6p5, F.8.2), and the addresses of
symbols plus offsets, named by symbol as the unit sees them. Whether an address is within its object (C11 6.5.6p8) is checked
against the startup memory (`InitAddrsOK`); a negative offset, which
never is, is recorded as offset 0 here. -/
def initItemBytes (L : Linked) (u : Nat) : DataItem → Option (List AByte)
  | .zeros n => some (List.replicate n (.int 0))
  | .int w v => some ((bytesOfInt w v).map .int)
  | .float32 bits => some ((bytesOfInt 4 bits.toNat).map .int)
  | .float64 bits => some ((bytesOfInt 8 bits.toNat).map .int)
  | .addr sym off => match L.resolve u sym with
    | some b => some ((List.range 8).map fun i => (.frag (.blk b off.toNat .whole) i : AByte))
    | none => none
  -- A label's address (GNU `&&label`) has no bytes here: outside the
  -- slice (`Slice.checkGlobal`, `slice.label-address`).
  | .float80 _ | .float128 _ | .labelAddr .. => none

/-- The initial bytes of the object `g` defined in unit `u`: its
initialiser, or zeros for a tentative definition (C11 6.9.2p2,
6.7.9p10). -/
def initBytes (L : Linked) (u : Nat) (g : GlobalVar) (size : Nat) : Option (List AByte) :=
  match g.init with
  | some i => (i.flat.toList.mapM (initItemBytes L u)).map List.flatten
  | none => some (List.replicate size (.int 0))

/-- `R` relates entries of unit `u₁`'s composite table to entries of unit
`u₂`'s only when they are compatible structure or union types, member by
member (`CompMatch`, C11 6.2.7p1), with `R` for the entries their members
name: compatibility of recursive types (`struct node { struct node
*next; }`) is the largest such relation, so any one shows it. -/
def Linked.CompRel (L : Linked) (u₁ u₂ : Nat) (R : Nat → Nat → Bool) : Prop :=
  ∀ a b, R a b = true → ∃ c c', (L.comps u₁)[a]? = some c ∧ (L.comps u₂)[b]? = some c' ∧
    CompMatch R (L.enumRel u₁ u₂) c c'

/-- A compatibility check `P` of the types of unit `u₁` against those of
unit `u₂` holds for a relation of their composite tables' entries
(`CompRel`); within one unit (`u₁ = u₂`), the relation relates an entry
only to itself (a unit's table has one entry per structure or union
type, so two entries are two types, C11 6.7.2.3p5). -/
def Linked.CompatBy (L : Linked) (u₁ u₂ : Nat) (P : (Nat → Nat → Bool) → Bool) : Prop :=
  ∃ R, L.CompRel u₁ u₂ R ∧ (u₁ = u₂ → ∀ a b, R a b = true → a = b) ∧ P R = true

/-- `t₁`, as unit `u₁` writes it, and `t₂`, as unit `u₂` writes it, are
compatible types (C11 6.2.7p1; `tyCompatIn`): typedef spellings ignored,
qualifiers of nested types compared, structures and unions compared
member by member through the units' tables (`CompatBy`), and enumerated
types by their constants, and with their compatible integer types, each
read in its unit's table (`enumRel`). -/
def Linked.CompatTy (L : Linked) (u₁ u₂ : Nat) (t₁ t₂ : CType) : Prop :=
  L.CompatBy u₁ u₂ (tyCompatIn · (L.enumRel u₁ u₂) t₁ t₂)

/-- A compatibility check that relates no entries (of types naming no
structure or union) holds. -/
theorem Linked.compatBy_none {L : Linked} {u₁ u₂ : Nat} {P : (Nat → Nat → Bool) → Bool}
    (h : P (fun _ _ => false) = true) : L.CompatBy u₁ u₂ P :=
  ⟨fun _ _ => false, fun _ _ h => (nomatch h), by first | exact ⟨fun _ _ _ h => (nomatch h), h⟩ | exact h⟩

/-- Types naming no structure or union are compatible if they are with
the empty relation (`decide` shows it). -/
theorem Linked.compatTy_none {L : Linked} {u₁ u₂ : Nat} {t₁ t₂ : CType}
    (h : tyCompatIn (fun _ _ => false) (L.enumRel u₁ u₂) t₁ t₂ = true) : L.CompatTy u₁ u₂ t₁ t₂ :=
  Linked.compatBy_none h

/-- A type an object may be declared with: one of the slice, with a
size (`objSize`, structures and unions of its unit's table `cs`
included). The semantics has no object of incomplete array type (C11
6.7.6.2p4): a used declaration `int a[];`, declared and not defined,
is outside it.
Admitting one needs its environment block's size tied to the image
(`Main.ImageMem`, with the loader assumption's matching fit), since
nothing else bounds the block of an object no declaration sizes (#1107). -/
def DeclTypeOK (T : Target) (cs : Array Composite) (es : Array EnumInfo) (t : CType) : Prop :=
  (objSize T cs es t).isSome

/-- The declaration `d` of a global object, with its unit, is a
definition, or its unit uses the symbol (`usedSyms`, as `unitSyms` asks
of the symbols a unit contributes). -/
def Linked.DeclUsed (L : Linked) (d : Nat × GlobalVar) : Prop :=
  d.2.status ≠ .declaration ∨ ∃ P, L.units[d.1]? = some P ∧ d.2.symbol ∈ usedSyms P

/-- The symbol attributes `Linked.WF` admits: none, or a visibility
attribute, `visibility("default")` (`LEAN_EXPORT`'s) or
`visibility("hidden")`. `-fvisibility=hidden` is an emission option
(`Opts.hiddenDefault`), not an attribute: an unannotated definition
compiled with it has none. -/
def _root_.LeanCFrontend.Ast.SymbolAttrs.visOnly (a : SymbolAttrs) : Bool :=
  decide (a = {}) || decide (a = { visibility := some .default }) || decide (a = { visibility := some .hidden })

/-- Unit `u` refers to the symbol named `n` (`usedSyms`, the references
the elaborated AST retains: the global references of function bodies
and the addresses of flattened initialisers; an operand the frontend
drops, as `_Generic`'s controlling expression, is none). For an external
declaration, a compiler may emit an undefined symbol whether or not it
is referred to (lean-cc's assembly can leave a default one), but makes
it hidden, with the declaration's visibility, only for a reference its
emitted code or data keeps, which may be fewer (GCC drops references in
code it discards; the image check refuses a definition made hidden only
by such a reference, `ImageCheck.hiddenByReference`).
An external definition of the compiler's slice is emitted whether or
not it is used (GCC may omit an unused internal inline one). -/
def Linked.unitUses (L : Linked) (u : Nat) (n : String) : Bool :=
  match L.units[u]? with
  | some P => (usedSyms P).contains n
  | none => false

/-- The symbols GNU ld makes whatever the object files define: those its
default x86-64 ELF script (`ld --verbose`) assigns unconditionally, and
`_DYNAMIC` and `_GLOBAL_OFFSET_TABLE_`, which it makes for a dynamically
linked executable, all of which it gives its own value over any
definition in an object file; and `__GNU_EH_FRAME_HDR`, which it makes
with `--eh-frame-hdr` when the link has frame entries to build the
header from (with none, an object's definition stays), replacing a weak
definition and rejecting a strong one as a multiple definition. The
semantics takes the link to be GCC 11's default x86-64 one here, a
dynamically linked non-PIE executable (GNU ld's `elf_x86_64.x` script),
for which GCC passes `--eh-frame-hdr` (**model restriction**: a
`-static` link has neither `_DYNAMIC` nor, with GCC 11, the header, and
a PIE link's script does not provide `__rela_iplt_start`, so each may
leave a weak reference undefined; the queued driver follow-up, lean-cc
refusing `-static`, `-static-pie`, `-pie` and `-nostdlib` links with an
attributed unit or checking them likewise, and a host GCC that defaults
to PIE, enforces the profile; with M6 making PIE a supported code
model, that follow-up may model a PIE profile instead of refusing it). -/
def ldAssigned : List String :=
  ["__bss_start", "_edata", "_end", "_DYNAMIC", "_GLOBAL_OFFSET_TABLE_", "__GNU_EH_FRAME_HDR"]

/-- The C names (`FunctionDecl.name`) of an external symbol are one when
any declaration of it is `_Noreturn` (or has GNU's `noreturn`
attribute): over every unit's functions, its entries and the other C
names of their symbols (`sharedFunctions`), with external linkage.
`Linked.NoreturnFn` finds the promise by symbol, while GCC keeps it on
the declarations of the identifier, and C17 6.2.2p2 makes one function
only of the declarations of one identifier: with `int f(int)` declared
`noreturn` in one unit and `int r(int) __asm__("f")` defined in another,
a return of `r` called as `r` is defined in GNU C, and would be
undefined in the model (`Step.retNoreturnUB`). Such a link is refused
(`Linked.WF.noreturnNames`; **model restriction**, issue #875). -/
def Linked.noreturnNamesOK (L : Linked) : Bool :=
  let ext := L.units.flatMap fun P =>
    (P.functions.toList ++ P.sharedFunctions.toList).filter (·.linkage == .external)
  ext.all fun f => !f.noreturn || ext.all fun g => g.symbol != f.symbol || g.name == f.name

/-- What linking requires of the units (and the slice's restrictions on
declarations, docs/C-SEMANTICS.md, *Linking* and *Restrictions*). -/
structure Linked.WF (L : Linked) : Prop where
  /-- Every unit was elaborated for the target. -/
  target : ∀ P ∈ L.units, P.target = L.target.name
  /-- At most one definition of each symbol (C11 6.9p5: one external
  definition of an identifier with external linkage in the whole program;
  6.9.2p2: a tentative definition is a definition, so two units with
  `int n;` do not link, as with GCC's default `-fno-common`; but the
  common definitions of a symbol count as one, `objDefs`, C17 J.5.11). -/
  oneDef : ∀ s ∈ L.syms, (L.objDefs s).length + (L.funDefs s).length ≤ 1
  /-- A symbol is an object or a function, not both. -/
  oneKind : ∀ s ∈ L.syms, L.objDecls s = [] ∨ L.funDecls s = []
  /-- All declarations of a symbol have compatible types (C11 6.2.7p2),
  qualifiers included and typedef names ignored (`Linked.CompatTy`). The
  alignment an aligned typedef gives (`Quals.align`) is no qualifier
  (`Quals.cvr`): a declaration of `g` as `AI` and the definition `int g;`,
  for `typedef int AI __attribute__((aligned(8)))`, are compatible, as GCC has them; the
  alignments are compared by `alignDef`. -/
  sameObjType : ∀ s ∈ L.syms, ∀ d ∈ L.objDecls s, ∀ d' ∈ L.objDecls s,
    d.2.type.quals.cvr = d'.2.type.quals.cvr ∧ L.CompatTy d.1 d'.1 d.2.type.ty d'.2.type.ty
  sameFunType : ∀ s ∈ L.syms, ∀ d ∈ L.funDecls s, ∀ d' ∈ L.funDecls s,
    L.CompatTy d.1 d'.1 (.function d.2.type) (.function d'.2.type)
  /-- An old-style definition and a declaration with a prototype agree:
  the prototype has no ellipsis, and as many parameters as the
  definition, each compatible with the promoted type of the definition's
  parameter (C11 6.7.6.3p15, 6.2.7p2; `Param.incoming`), whether or not
  any call is made through the prototype. An old-style definition is a
  K&R one (`FunctionBody.knr`) or one whose final recorded type
  (`FunctionDecl.type`, the composite of its unit's declarations, C17
  6.2.7p3, p4) has no prototype: `int f() { ... }` with no `int
  f(void);` in its unit, before or after it. It has no parameters, so
  `int f(int);` does not agree with it. A restriction: no
  parameter of such a definition has a recorded incoming type that is
  atomic and that the promotions could change (`promoChanges`: of an
  integer type of rank below `int`, `float` or an enumerated type),
  whatever the prototype. Since lean-c-frontend 1c6036c (#143) the
  frontend records an atomic parameter's incoming type with its base
  promoted (`_Atomic short` comes in as `_Atomic int`), so the guard does
  not fire on what it gives for an integer or floating base. It still
  fires for an `_Atomic enum E` whose compatible type the promotions keep
  (`unsigned int`), which the frontend keeps as it is (its promotion would
  only replace `E` by that type) and `promoChanges` counts as changed, so
  such a definition agrees with no prototype, a matching one included. A
  packed enumeration whose compatible type is `unsigned char` promotes,
  and it comes in as `_Atomic int`, as GCC has it, so the guard does not fire on
  it. `int f(_Atomic int);` against `int f(x)
  _Atomic short x; ...` agrees (GCC 11 accepts it, Clang 15 does not),
  and `int f(_Atomic short);` against it does not (the incoming `_Atomic
  int` is not compatible with `_Atomic short`). Other atomic parameters
  (`_Atomic int`, `_Atomic(int *)`) promote to themselves and are
  compared as recorded. -/
  knrProto : ∀ s ∈ L.syms, ∀ d ∈ L.funDefs s, (d.2.2.knr = true ∨ d.2.1.type.prototyped = false) →
    ∀ d' ∈ L.funDecls s,
    d'.2.type.prototyped = true →
      d'.2.type.variadic = false ∧
        L.CompatBy d'.1 d.1 (paramsCompatIn · (L.enumRel d'.1 d.1) d'.2.type.params (d.2.2.params.toList.map (·.incoming))) ∧
        d.2.2.params.all (fun p => !(p.incoming.ty.isAtomic && promoChanges p.incoming.ty)) = true
  /-- A symbol with internal (or no) linkage that the program uses is
  defined in its own unit (C11 6.9p3): the environment cannot define it,
  so `static int f(void);` called but never defined does not link. -/
  localDef : ∀ s ∈ L.syms, s.unit.isSome → (L.objDefs s).length + (L.funDefs s).length = 1
  /-- Objects are declared with a type of the slice: a scalar, a
  structure or union, or an array of fixed length of any of these, arrays
  of arrays included (`objSize`; the compiler's intake still refuses
  arrays of arrays), so not an array of unknown length (`DeclTypeOK`);
  a definition's type is complete. A declaration its unit does not use
  (`Linked.DeclUsed`) need not have such a type: a unit that declares
  `g` of the incomplete type `struct s`, with no definition, and never
  names it (C11 6.7.2.3p8; tests/link-units/inc-decl.c) is completed by
  another unit's definition; the declaration must still be compatible
  (`compat`), and its alignment divide the definition's (`align`). -/
  objTypes : ∀ s ∈ L.syms, ∀ d ∈ L.objDecls s, L.DeclUsed d → DeclTypeOK L.target (L.comps d.1) (L.enums d.1) d.2.type.ty
  defTypes : ∀ s ∈ L.syms, ∀ d ∈ L.objDefs s, (objSize L.target (L.comps d.1) (L.enums d.1) d.2.type.ty).isSome
  /-- The declarations of an object that have a size agree on it: a
  requirement of this model, beyond C11 6.2.7p2's compatible types, so
  that the object is one block at startup (compatible types need not
  have one size: a structure ending in `char data[]` and one ending in
  `char data[1]` can have compatible members and sizes 1 and 2; stated
  of the sizes the units' tables give, which the proofs use). -/
  sameSize : ∀ s ∈ L.syms, ∀ d ∈ L.objDecls s, ∀ d' ∈ L.objDecls s, ∀ n n',
    objSize L.target (L.comps d.1) (L.enums d.1) d.2.type.ty = some n →
    objSize L.target (L.comps d'.1) (L.enums d'.1) d'.2.type.ty = some n' → n = n'
  -- Thread-local storage (docs/C-SEMANTICS.md, *Thread-local storage*).
  /-- Every declaration of an object agrees on whether it is thread-local
  (C11 6.7.1p3: "If `_Thread_local` appears in any declaration of an
  object, it shall be present in every declaration of that object"; the
  declarations of an object with external linkage in different units
  declare one object, 6.2.2p2). ELF agrees: `ld` refuses a TLS
  definition or reference (`STT_TLS`) against a non-TLS one of the same
  symbol, two references included. -/
  tlsAgree : ∀ s ∈ L.syms, ∀ d ∈ L.objDecls s, ∀ d' ∈ L.objDecls s, d.2.threadLocal = d'.2.threadLocal
  /-- No static initialiser takes the address of a thread-local object:
  an address constant points to an object of static storage duration
  (C11 6.6p9), and each expression in an initialiser of an object of
  static or thread storage duration is a constant expression or a string
  literal (6.7.9p4, a constraint), so
  `int *p = &t;` and `_Thread_local int *q = &t;` for a thread-local `t`
  do not translate (GCC: "initializer element is not constant"; no
  relocation gives the address of a thread's instance). -/
  tlsNoAddr : ∀ s ∈ L.syms, ∀ d ∈ L.objDefs s, ∀ i, d.2.init = some i →
    ∀ sym off, DataItem.addr sym off ∈ i.flat.toList → ∀ b s', L.resolve d.1 sym = some b →
      L.syms[b]? = some s' → ∀ d' ∈ L.objDecls s', d'.2.threadLocal = false
  /-- Nor does the typed form of a static initialiser name a thread-local
  object anywhere: neither an arithmetic constant expression nor an
  address constant may designate one (6.6p7, p9; the operand of a
  `sizeof` whose type is not a variable length array type, or of
  `_Alignof`, is not evaluated, 6.5.3.4p2, and the frontend folds it), so that a
  `_Bool b = (_Bool)&t;`, whose flattened form is an integer, does not
  link either. It is checked against the unit's own declaration of the
  name, whether or not the program otherwise uses the symbol (a name
  only the typed form mentions has no relocation, so it need not be in
  `L.syms`). GCC accepts that initialiser as an extension (6.6p10) and
  folds it to `1`; the pinned frontend refuses it, and so does the
  semantics, a subset choice. -/
  tlsNoRef : ∀ (u : Nat) (P : Program), L.units[u]? = some P → ∀ g ∈ P.globals.toList, ∀ i, g.init = some i →
    ∀ sym ∈ staticInitRefs i.typed, ∀ g' ∈ P.globals.toList, g'.symbol = sym → g'.threadLocal = false
  /-- No symbol attributes but a visibility, the default or hidden
  (`SymbolAttrs.visOnly`: no weak, alias, section, used, protected or
  internal), and no inline-only function definitions (C11 6.7.4p7). A
  visibility decides link admission (here and `visDef`: a hidden
  declaration referred to needs a definition in a C unit), but does not
  change the C semantics of an admitted executable
  (docs/C-SEMANTICS.md, *Visibility and interposition*): no definition
  in it can be interposed, and the environment may reach every external
  definition by name (`ExportReach`), a hidden one too, which
  over-approximates what a shared library can do; a loader data object
  (`Linked.loaderObjs`) excepted, which the loader writes instead
  (`EnvOp.loaderWrite`). -/
  noObjAttrs : ∀ s ∈ L.syms, ∀ d ∈ L.objDecls s, d.2.attrs.visOnly = true
  noFunAttrs : ∀ s ∈ L.syms, ∀ d ∈ L.funDecls s, d.2.attrs.visOnly = true
  /-- An external symbol that a unit declares hidden and refers to is
  defined by a unit (GCC ignores the visibility of an internal one). A
  hidden reference binds only to a definition within the static link
  (an object file's, or a linker-defined symbol's), never to a shared library's, and the semantics does not say
  which component defines a symbol the units do not, so that case is
  refused, as resolution refuses it (`Linked.ResolveOK.visDef`). A
  hidden declaration its unit does not refer to does not count (GCC
  emits no symbol for it): another unit's default reference to the name
  may bind to a shared library's definition. -/
  visDef : ∀ s ∈ L.syms, s.unit = none →
    ((L.objDecls s).any (fun d => d.2.attrs.visibility == some .hidden && L.unitUses d.1 s.name) ||
      (L.funDecls s).any (fun d => d.2.attrs.visibility == some .hidden && L.unitUses d.1 s.name)) = true →
    (L.objDefs s ≠ [] ∨ L.funDefs s ≠ [])
  noInlineOnly : ∀ s ∈ L.syms, ∀ d ∈ L.funDecls s, d.2.definition ≠ .inlineOnly
  /-- A definition is at least as aligned as every declaration of its
  object (C11 6.7.5p7: a declaration with an alignment specifier needs an
  equivalent one on the definition; different specifiers in different
  units are undefined). -/
  alignDef : ∀ s ∈ L.syms, ∀ d ∈ L.objDefs s, ∀ d' ∈ L.objDecls s, d'.2.align ∣ d.2.align
  /-- Every defined object's initialiser is in the slice, and covers it. -/
  initOK : ∀ s ∈ L.syms, ∀ d ∈ L.objDefs s, ∀ n, objSize L.target (L.comps d.1) (L.enums d.1) d.2.type.ty = some n →
    ∃ bs, initBytes L d.1 d.2 n = some bs ∧ bs.length = n
  /-- Every common definition of an object (`GlobalVar.common`) is a
  tentative definition with no initialiser and a size, and all of them
  have one alignment and give the object the same volatile bytes, so
  that the one `objDefs` keeps gives the object no property another
  would not (`Linked.commonDefs_agree`): a requirement of this model
  (C17 J.5.11 leaves definitions that disagree undefined; GCC's linker
  would merge different alignments into the largest). The volatile bytes
  may differ between compatible types of one size: a flexible array
  member and an array of one element (6.7.2.1p18), or a volatile member
  of an enumerated type and one of its compatible integer type
  (6.7.2.2p4), through `volRanges`'s approximation of the former (it
  takes the bytes up to the next member, `compRanges`; issue #956). Nor
  has a common definition a symbol GNU ld assigns or makes itself
  (`ldAssigned`: ld would place `_edata` where another object may be),
  or a weak alternate name in its unit (`Program.sharedGlobals`, used or
  not: GCC may emit `.weak c` beside `.comm c`, which GNU as refuses,
  when a reference to the alternate name survives), as
  `ResolveOK.ldAssign` and `ResolveOK.commonWeak` refuse on the
  resolution's side. -/
  commons : ∀ s ∈ L.syms, ∀ d ∈ L.objDecls s, d.2.common = true →
    d.2.status = .tentative ∧ d.2.init = none ∧ ldAssigned.contains d.2.symbol = false ∧
    (∀ P ∈ L.units[d.1]?, ∀ g ∈ P.sharedGlobals.toList, g.symbol = d.2.symbol → g.attrs.weak = false) ∧
    ∃ n, objSize L.target (L.comps d.1) (L.enums d.1) d.2.type.ty = some n ∧
      ∀ d' ∈ L.objDecls s, d'.2.common = true → d'.2.align = d.2.align ∧
        volRanges L.target (L.comps d'.1) (L.enums d'.1) n d'.2.type = volRanges L.target (L.comps d.1) (L.enums d.1) n d.2.type
  /-- An external symbol that a unit declares `_Noreturn` has one C name
  in the units (`Linked.noreturnNamesOK`). -/
  noreturnNames : L.noreturnNamesOK = true
  /-- Every unit has one trailing-array level (`Profile.flexArrays`):
  a link of units compiled at different `-fstrict-flex-arrays` levels is
  refused, a completeness limit (docs/C-SEMANTICS.md, *Linking*;
  docs/design/SUBOBJECT-PTR.md, section 3.8, *One declared view*). -/
  flexLevel : ∀ u < L.units.length, ∀ u' < L.units.length,
    (L.profile u).flexArrays = (L.profile u').flexArrays

@[simp] theorem keepFirstCommon_nil : keepFirstCommon [] = [] := rfl

/-! ### The startup state -/

/-- `blk` is the startup block of symbol `s`, apart from its address,
exposure and sharing (which `InitMem` constrains):
* a function: size 1, alignment 1, defined by the unit that defines it,
  or by the environment;
* an object defined by a unit: of its type's size and its alignment,
  holding its initial bytes;
* an object no unit defines: owned by the environment, of the size of
  every declaration of it that has one (a used declaration has one,
  `Linked.WF.objTypes`), with an alignment that every declaration's divides (C11 6.7.5p7: if
  one declaration has an alignment specifier, the definition has an
  equivalent one, so a declaration of `_Alignas(32) int x` in one unit
  and of `int x` in another give a block aligned to 32), holding bytes
  the environment chose (`EnvBytes`, constrained by `InitMem`), of
  positive size (C17 6.2.6.1p2, 6.7.6.2p1: an object has nonzero size).

An object a unit defines has kind `object true` and its writability
comes from the declared type (`Block.ConstAt` of `Block.ty`: C17
6.7.3p6). An object no unit defines is read-only storage (`object
false`) when every declaration of it is `const` (`constObj`; the
definition is too, 6.2.7p2, 6.7.3p10, and the environment may place it
read-only, as `Correctness.writableNames` lets it), so that its bytes
are read-only also where its declared type has no layout or the block
is larger than that type; otherwise `object true`, writable as its
declared type says, and so are its volatile bits
(`Block.VolatileAt`; compatible declarations have the same qualifiers,
C17 6.2.7p2, 6.7.3p10). The block's
declared type (`Block.ty`) is the definition's type, with its unit's
tables; for an object no unit defines, the type of one of its
declarations of complete type (one `typedSize` sizes, so an array of a
complete enumerated type is complete, 6.7.2.2p4; a used declaration is
one, `Linked.WF.objTypes`; 6.2.7p2: they are compatible); a function's
block has none (`untyped`). -/
inductive InitBlock (L : Linked) (s : Sym) : Block → Prop
  | fnUnit {u f body blk} : L.funDefs s = [(u, f, body)] → blk.kind = .function (some u) s.name →
      blk.owner = .unit → blk.size = 1 → blk.align = 1 → blk.ty = .untyped → InitBlock L s blk
  | fnEnv {blk} : L.funDecls s ≠ [] → L.funDefs s = [] → blk.kind = .function none s.name →
      blk.owner = .env → blk.size = 1 → blk.align = 1 → blk.ty = .untyped → InitBlock L s blk
  | objUnit {u g n bs blk} : L.objDefs s = [(u, g)] → objSize L.target (L.comps u) (L.enums u) g.type.ty = some n →
      initBytes L u g n = some bs → blk.size = n → blk.align = g.align →
      blk.kind = .object true → blk.owner = .unit →
      (∀ i, blk.contents i = bs.getD i .undef) →
      blk.ty = L.declTy u g.type → InitBlock L s blk
  | objEnv {u g blk} : (u, g) ∈ L.objDecls s → L.objDefs s = [] →
      (∀ d ∈ L.objDecls s, ∀ n, objSize L.target (L.comps d.1) (L.enums d.1) d.2.type.ty = some n → blk.size = n) →
      blk.align = g.align → (∀ d ∈ L.objDecls s, d.2.align ∣ blk.align) →
      blk.kind = .object ((L.objDecls s).any fun d => !constObj d.2.type) → blk.owner = .env → 0 < blk.size →
      (∃ d ∈ L.objDecls s, blk.ty = L.declTy d.1 d.2.type ∧
        (typedSize L.target (L.comps d.1) (L.enums d.1) d.2.type.ty).isSome) →
      InitBlock L s blk

/-- The blocks the environment can reach before any code runs: the
symbols with external linkage (exported by the units or owned by the
environment) but the loader's data objects, the environment's own
storage, and every block a pointer stored whole in a reachable block
points to (as `Mem.Reachable`; the spike's `ExportReach`). A loader data
object (`Linked.loaderDataOf`, ledger 195 T a, #1304) is private at
startup: the environment reaches it only by the loader's writes before
the handoff (`EnvOp.loaderWrite`), or once a unit exposes its address.
With no list (`Linked.loaderDataOf_nil`) every external symbol is
reached. The startup-derived regression is
`SemTestsLoader.listed_private_at_startup`. -/
inductive ExportReach (L : Linked) (m : Mem) : BlockId → Prop
  | sym {b s} : L.syms[b]? = some s → s.unit = none → L.loaderDataOf b = none → ExportReach L m b
  | env {b blk} : m.blocks b = some blk → blk.owner = .env → ExportReach L m b
  | word {b b' blk' i} : ExportReach L m b' → m.blocks b' = some blk' → i + 8 ≤ blk'.size →
      Mem.WordReach m (Mem.getBytes blk' i 8) b → ExportReach L m b

/-- A block of the environment's own static storage that no symbol of
the units names (the private static object of a foreign component, say),
reachable at startup through the external objects (as a pointer `int *p`
the environment defines to point to it): a live object the environment
owns, born at time 0, of positive size (C17 6.2.6.1p2: an object is one
or more bytes), holding bytes it chose (`EnvBytes`, through
`InitMem.envBytes`), and with no volatile bytes:
the semantics records an object's volatile bytes only from a type of a
linked symbol, and this block has none. So one the foreign code defines
`volatile`, or one a unit only declares (a declaration of `volatile int v`
with external linkage that is no definition: not the file-scope `volatile
int v;`, a tentative definition, C17 6.9.2p2) but reaches only through a
pointer foreign code passes, so that it has no symbol in
the link, is not told apart (docs/C-SEMANTICS.md, *Volatile
accesses*). Its declared type is not available (`DeclTy.unknown`). -/
def EnvStatic (blk : Block) : Prop :=
  blk.isObject = true ∧ blk.owner = .env ∧ blk.alive = true ∧ blk.born = 0 ∧ blk.died = none ∧ 0 < blk.size ∧
    blk.ty = .unknown

/-- The startup bytes of an object of the environment (an external
object, or its own static storage, `EnvStatic`): each an integer it
chose, or one of the eight fragments, in order, of a pointer stored whole,
with no subobject metadata (`PtrSub.whole`: foreign code gives a block and
an offset, not a subobject; docs/design/SUBOBJECT-PTR.md §11) (a foreign definition `int (*p)(void) = f;` or `int *q = &y;` holds the
relocated address of `f` or `y`, which keeps its provenance, as PLAN.md's
provenance model asks: `ExportReach.word` then shares the block, and the
units can call `p()` through it). The pointer is to a block the
environment can name: a symbol with external linkage or a block of its
own, within it (one past its end included, C11 6.5.6p8; a function
pointer to its function). The pointer is never to a symbol with a
thread-local declaration (the main thread's instance of one of the
units' thread-local objects, or the environment's): an address constant
designates an object of static storage duration (C11 6.6p9, 6.7.9p4),
so no static initialiser, foreign or ours, gives one, and no relocation
gives an instance's address. A block of the environment's own storage
that no symbol names (`EnvStatic`) is not classified by storage
duration, so a pointer to one is admitted whatever the environment's
own declaration of it was. -/
def EnvBytes (L : Linked) (m : Mem) (blk : Block) : Prop :=
  ∀ i, i < blk.size → (∃ v, blk.contents i = .int v) ∨
    ∃ j b off tb, j ≤ i ∧ i < j + 8 ∧ j + 8 ≤ blk.size ∧
      Mem.getBytes blk j 8 = (List.range 8).map (fun k => (.frag (.blk b off .whole) k : AByte)) ∧
      m.blocks b = some tb ∧ ((∃ s, L.syms[b]? = some s ∧ s.unit = none) ∨ tb.owner = .env) ∧
      (if tb.isObject then off ≤ tb.size else off = 0) ∧
      -- Thread-local storage: no startup pointer to an instance.
      (∀ s, L.syms[b]? = some s → ∀ d ∈ L.objDecls s, d.2.threadLocal = false)

/-- A byte that is no fragment of a pointer with subobject metadata
(`PtrSub.whole`; an address has none), as `EnvBytes` asks in range. -/
def AByte.Whole : AByte → Prop
  | .frag (.blk _ _ s) _ | .frag (.amb _ _ _ s) _ => s = .whole
  | _ => True

/-- `m` is a startup memory of `L` (docs/C-SEMANTICS.md, *Startup*): one
live block per symbol, in `L.syms` order, born at time 0, then one per
string literal of the units (`Linked.strs`), then any number
of blocks of the environment's own static storage (`EnvStatic`); the
blocks the environment can reach (`ExportReach`) are shared, exposed and
at their load addresses, and the others are unrevealed and unexposed;
some placement of all of them is consistent. -/
structure InitMem (L : Linked) (m : Mem) : Prop where
  next : L.syms.length + L.strs.length ≤ m.next
  clock : m.clock = 1
  blocks : ∀ b s, L.syms[b]? = some s → ∃ blk, m.blocks b = some blk ∧ InitBlock L s blk ∧
    blk.alive = true ∧ blk.born = 0 ∧ blk.died = none
  /-- The string literals' objects (the strings slice), after the
  symbols' blocks: live from time 0, holding their code units, read-only
  (`StrBlock`; C11 6.4.5p6, p7), of the array type of their unit
  (`strTy`). -/
  strs : ∀ i x, L.strs[i]? = some x → ∃ blk, m.blocks (L.syms.length + i) = some blk ∧
    StrBlock L.target x.2 blk ∧ blk.alive = true ∧ blk.born = 0 ∧ blk.died = none ∧
    blk.ty = L.declTy x.1 (strTy x.2)
  envStatic : ∀ b, L.syms.length + L.strs.length ≤ b → b < m.next → ∃ blk, m.blocks b = some blk ∧ EnvStatic blk
  noOther : ∀ b, m.next ≤ b → m.blocks b = none
  /-- The environment's objects hold integers and whole pointers. -/
  envBytes : ∀ b blk, m.blocks b = some blk → blk.owner = .env → blk.isObject = true → EnvBytes L m blk
  sharedIff : ∀ b blk, m.blocks b = some blk → (blk.shared = true ↔ ExportReach L m b)
  exposedShared : ∀ b blk, m.blocks b = some blk → blk.exposed = blk.shared
  revealed : ∀ b blk, m.blocks b = some blk → (blk.addr.isSome = blk.shared)
  ambFresh : ∀ i, m.ambChoice i = none
  /-- No ambiguity is linked to another yet (`Mem.link`). -/
  ambRepId : ∀ i, m.ambRep i = i
  ambNext : m.ambNext = 0
  constraints : m.constraints = []
  extCalls : ∀ f, m.extCalls f = none
  /-- No return to the environment yet, so no snapshot mask (`Mem.retMasks`, #699). -/
  retMasks : m.retMasks = []
  /-- Control is the environment's from the start, with nothing pending,
  so the one view at a handoff is the top-level caller's, the startup
  memory's (`Mem.handoffViews`, #699). -/
  handoffViews : m.handoffViews = [m.sharedView]
  placed : ∃ pl, Mem.Consistent m pl
  -- Varargs (docs/C-SEMANTICS.md, *Variadic functions*).
  /-- No variadic argument slot and no initialised `va_list` yet: they come
  only from a call to a variadic definition and from `va_start` or
  `va_copy` (a `static va_list` starts uninitialised, C11 7.16.1.3p2). -/
  vaSlots : ∀ b o, m.vaSlots b o = none
  vaLive : ∀ b o, m.vaLive b o = false
  /-- No startup block is `register`-like: every object here has static
  or thread storage duration (the symbols' objects, thread-local ones'
  main instances among them, the string literals, the environment's
  static storage; a function's block is no object, and is not
  `register`-like either), and C17 6.3.2.1p2's `register` case covers
  only objects of automatic storage duration, so a character or wide read of a
  byte of one stored as `.undef` picks a byte (`Mem.LoadChar.pick`, `Mem.LoadV.wide`; a
  pointer's fragment is not `.undef`, and reads as its address byte,
  `Mem.intByte`). -/
  notRegLike : ∀ b blk, m.blocks b = some blk → blk.regLike = false
  /-- No byte holds a stored effective-type tag (`Block.eff`:
  representation only, set by no rule; a declared object's effective type
  is its declared type, C17 6.5p6, which `Block.ty` records). -/
  noEff : ∀ b blk, m.blocks b = some blk → blk.eff = fun _ => none
  /-- The loader's data objects (`Linked.loaderObjs`): the block of each
  listed external symbol is marked with its name (`Block.loaderData`),
  and no other block is. -/
  loaderData : ∀ b blk, m.blocks b = some blk → blk.loaderData = L.loaderDataOf b
  /-- The loader has not handed control to the program yet (`EnvOp.handoff`). -/
  handedOff : m.handedOff = false
  /-- The handoff's gate (`Mem.loaderOn`) is on exactly when the link
  lists a loader data object (`Linked.loaderObjs`). A startup invariant,
  apart from the checks of each operation: a handoff needs the gate
  (`Mem.EnvOps.handoff`), a loader write instead its block's mark
  (`loaderData` above, `Mem.EnvOps.loaderWrite`). -/
  loaderOn : m.loaderOn = !L.loaderObjs.isEmpty
  /-- Every slot of a function's block and of the environment's objects,
  past its end too, is `AByte.Whole`: a contract sees them all
  (`Mem.envView`, `AsmContract.pre`). -/
  fragsWhole : ∀ b blk, m.blocks b = some blk → (blk.owner = .env ∨ blk.isObject = false) →
    ∀ i, (blk.contents i).Whole
  /-- No startup block is marked as a returned call out's result buffer
  (`Block.envNoWrite`; Quake Q5 PR C2, F2): no call has returned yet, and
  only `Step.extRet` sets the mark. This holds of every startup block,
  read-only and function blocks included; for a writable object, such
  as a global `int g;` of static storage duration (C17 6.2.4p3), it
  leaves the environment's store to it defined as the units' would be
  (6.5.16p3), its other permissions (`Block.EnvWritable`) unchanged. -/
  noEnvMark : ∀ b blk, m.blocks b = some blk → blk.envNoWrite = false

/-- Every address in the units' flattened static initialisers is within
its object, one past the end included (C11 6.5.6p8: an address constant
`&x + n`, 6.6p9, is evaluated as pointer arithmetic). Otherwise the
program is undefined from startup (`StartupOK`, `openInit`,
`CStep.bootUB`). The operations of the typed initialiser, which the
flattened address does not show, are checked by `InitExprsOK`. -/
def InitAddrsOK (L : Linked) (m : Mem) : Prop :=
  ∀ s ∈ L.syms, ∀ d ∈ L.objDefs s, ∀ i, d.2.init = some i → ∀ sym off, DataItem.addr sym off ∈ i.flat.toList →
    ∃ b blk, L.resolve d.1 sym = some b ∧ m.blocks b = some blk ∧ 0 ≤ off ∧ off ≤ blk.size

end VerifiedCC.C
