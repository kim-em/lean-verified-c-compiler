/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.C.Value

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

/-- The symbols unit `u` declares or defines. -/
def unitSyms (u : Nat) (P : Program) : List Sym :=
  P.globals.toList.map (fun g => symOf u g.symbol g.linkage) ++
    P.functions.toList.map (fun f => symOf u f.symbol f.linkage)

/-- Remove later duplicates. -/
def dedup {α : Type} [DecidableEq α] : List α → List α :=
  List.foldl (fun acc a => if a ∈ acc then acc else acc ++ [a]) []

/-- Every symbol of the linked program, once each, in order of first
declaration. Block `i` of the startup memory is symbol `i`. -/
def Linked.syms (L : Linked) : List Sym := dedup (L.units.zipIdx.flatMap fun (P, u) => unitSyms u P)

/-- The block of a symbol. -/
def Linked.blockOf (L : Linked) (s : Sym) : Option BlockId :=
  if s ∈ L.syms then some (L.syms.idxOf s) else none

/-- The block the global `name` denotes in unit `u` (C11 6.2.2). -/
def Linked.resolve (L : Linked) (u : Nat) (name : String) : Option BlockId :=
  match L.units[u]? with
  | some P => (declLinkage P name).bind fun l => L.blockOf (symOf u name l)
  | none => none

/-- The units, with their indices, that may declare symbol `s`. -/
def Linked.unitsOf (L : Linked) (s : Sym) : List (Nat × Program) :=
  match s.unit with
  | some u => match L.units[u]? with
    | some P => [(u, P)]
    | none => []
  | none => L.units.zipIdx.map fun (P, u) => (u, P)

/-- Every declaration of the object `s`, with its unit. -/
def Linked.objDecls (L : Linked) (s : Sym) : List (Nat × GlobalVar) :=
  (L.unitsOf s).flatMap fun (u, P) =>
    (P.globals.toList.filter fun g => decide (symOf u g.symbol g.linkage = s)).map (u, ·)

/-- The definitions of the object `s` (a tentative definition is a
definition, with a zero initialiser: C11 6.9.2p2). -/
def Linked.objDefs (L : Linked) (s : Sym) : List (Nat × GlobalVar) :=
  (L.objDecls s).filter fun (_, g) => g.status != .declaration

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
little-endian integers, and the addresses of symbols plus offsets, named
by symbol as the unit sees them. Floating-point items are outside the
slice. -/
def initItemBytes (L : Linked) (u : Nat) : DataItem → Option (List AByte)
  | .zeros n => some (List.replicate n (.int 0))
  | .int w v => some ((bytesOfInt w v).map .int)
  | .addr sym off => match L.resolve u sym with
    | some b => if 0 ≤ off then some ((List.range 8).map fun i => (.frag (.blk b off.toNat) i : AByte)) else none
    | none => none
  | _ => none

/-- The initial bytes of the object `g` defined in unit `u`: its
initialiser, or zeros for a tentative definition (C11 6.9.2p2,
6.7.9p10). -/
def initBytes (L : Linked) (u : Nat) (g : GlobalVar) (size : Nat) : Option (List AByte) :=
  match g.init with
  | some i => (i.flat.toList.mapM (initItemBytes L u)).map List.flatten
  | none => some (List.replicate size (.int 0))

/-- What linking requires of the units (and the slice's restrictions on
declarations, docs/C-SEMANTICS.md, *Linking* and *Restrictions*). -/
structure Linked.WF (L : Linked) : Prop where
  /-- Every unit was elaborated for the target. -/
  target : ∀ P ∈ L.units, P.target = L.target.name
  /-- At most one definition of each symbol (C11 6.9p5: one external
  definition of an identifier with external linkage in the whole program;
  6.9.2p2: a tentative definition is a definition, so two units with
  `int n;` do not link, as with GCC's default `-fno-common`). -/
  oneDef : ∀ s ∈ L.syms, (L.objDefs s).length + (L.funDefs s).length ≤ 1
  /-- A symbol is an object or a function, not both. -/
  oneKind : ∀ s ∈ L.syms, L.objDecls s = [] ∨ L.funDecls s = []
  /-- All declarations of a symbol have the same type (C11 6.2.7p2 asks
  for compatible types; the slice asks for identical ones). -/
  sameObjType : ∀ s ∈ L.syms, ∀ d ∈ L.objDecls s, ∀ d' ∈ L.objDecls s, d.2.type.ty = d'.2.type.ty
  sameFunType : ∀ s ∈ L.syms, ∀ d ∈ L.funDecls s, ∀ d' ∈ L.funDecls s, d.2.type = d'.2.type
  /-- Objects have a type of the slice: a scalar, or a one-dimensional
  array of scalars of fixed length. -/
  objTypes : ∀ s ∈ L.syms, ∀ d ∈ L.objDecls s, (sizeOf L.target d.2.type.ty).isSome
  /-- No thread-local objects, no symbol attributes (weak, alias, section,
  visibility), and no inline-only function definitions (C11 6.7.4p7). -/
  noTls : ∀ s ∈ L.syms, ∀ d ∈ L.objDecls s, d.2.threadLocal = false
  noObjAttrs : ∀ s ∈ L.syms, ∀ d ∈ L.objDecls s, d.2.attrs = {}
  noFunAttrs : ∀ s ∈ L.syms, ∀ d ∈ L.funDecls s, d.2.attrs = {}
  noInlineOnly : ∀ s ∈ L.syms, ∀ d ∈ L.funDecls s, d.2.definition ≠ .inlineOnly
  /-- Every defined object's initialiser is in the slice, and covers it. -/
  initOK : ∀ s ∈ L.syms, ∀ d ∈ L.objDefs s, ∀ n, sizeOf L.target d.2.type.ty = some n →
    ∃ bs, initBytes L d.1 d.2 n = some bs ∧ bs.length = n

/-! ### The startup state -/

/-- `blk` is the startup block of symbol `s`, apart from its address,
exposure and sharing (which `InitMem` constrains):
* a function: size 1, alignment 1, defined by the unit that defines it,
  or by the environment;
* an object defined by a unit: of its type's size and its alignment,
  holding its initial bytes, writable unless the frontend marks it
  read-only (`const`, C11 6.7.3p6);
* an object no unit defines: owned by the environment, holding integer
  bytes the environment chose (unknown to the units). -/
inductive InitBlock (L : Linked) (s : Sym) : Block → Prop
  | fnUnit {u f body blk} : L.funDefs s = [(u, f, body)] → blk.kind = .function (some u) s.name →
      blk.owner = .unit → blk.size = 1 → blk.align = 1 → InitBlock L s blk
  | fnEnv {blk} : L.funDecls s ≠ [] → L.funDefs s = [] → blk.kind = .function none s.name →
      blk.owner = .env → blk.size = 1 → blk.align = 1 → InitBlock L s blk
  | objUnit {u g n bs blk} : L.objDefs s = [(u, g)] → sizeOf L.target g.type.ty = some n →
      initBytes L u g n = some bs → blk.size = n → blk.align = g.align →
      blk.kind = .object (!g.readOnly) → blk.owner = .unit →
      (∀ i, blk.contents i = bs.getD i .undef) → InitBlock L s blk
  | objEnv {u g n blk} : (u, g) ∈ L.objDecls s → L.objDefs s = [] → sizeOf L.target g.type.ty = some n →
      blk.size = n → blk.align = g.align → blk.kind = .object (!g.readOnly) → blk.owner = .env →
      (∀ i, i < n → ∃ v, blk.contents i = .int v) → InitBlock L s blk

/-- The blocks the environment can reach before any code runs: the
symbols with external linkage (exported by the units or owned by the
environment), and every block a pointer stored whole in a reachable
block points to (as `Mem.Reachable`; the spike's `ExportReach`). -/
inductive ExportReach (L : Linked) (m : Mem) : BlockId → Prop
  | sym {b s} : L.syms[b]? = some s → s.unit = none → ExportReach L m b
  | word {b b' blk' i} : ExportReach L m b' → m.blocks b' = some blk' → i + 8 ≤ blk'.size →
      Mem.WordReach m (Mem.getBytes blk' i 8) b → ExportReach L m b

/-- `m` is a startup memory of `L` (docs/C-SEMANTICS.md, *Startup*): one
live block per symbol, in `L.syms` order, born at time 0; the blocks the
environment can reach (`ExportReach`) are shared, exposed and at their
load addresses, and the others are unrevealed and unexposed; some
placement of all of them is consistent. -/
structure InitMem (L : Linked) (m : Mem) : Prop where
  next : m.next = L.syms.length
  clock : m.clock = 1
  blocks : ∀ b s, L.syms[b]? = some s → ∃ blk, m.blocks b = some blk ∧ InitBlock L s blk ∧
    blk.alive = true ∧ blk.born = 0 ∧ blk.died = none
  noOther : ∀ b, L.syms.length ≤ b → m.blocks b = none
  sharedIff : ∀ b blk, m.blocks b = some blk → (blk.shared = true ↔ ExportReach L m b)
  exposedShared : ∀ b blk, m.blocks b = some blk → blk.exposed = blk.shared
  revealed : ∀ b blk, m.blocks b = some blk → (blk.addr.isSome = blk.shared)
  ambFresh : ∀ i, m.ambChoice i = none
  ambNext : m.ambNext = 0
  constraints : m.constraints = []
  placed : ∃ pl, Mem.Consistent m pl

end VerifiedCC.C
