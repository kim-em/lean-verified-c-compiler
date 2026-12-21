/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.C.Closed

/-!
# GNU linkage attributes and inline-only definitions: symbol resolution

`EXT` in these comments stands for the C storage-class keyword for external
linkage, which may not be spelt in Lean source.

The semantics of linked units (`Linked.WF`, `InitMem`, `openLTS`,
`closedLTS`) is defined for units without symbol attributes on the
entries of the link's symbols (`Linked.syms`: `Linked.WF` does not read
an attribute on a declaration of no symbol of the link; resolution
keeps one only when the link is `Linked.plain`, whose inert entries are
also named by no typed initialiser and are no alias), but for a default or hidden visibility (`SymbolAttrs.visOnly`,
with `Linked.WF.visDef`; #245), and without inline-only definitions. This file gives a meaning to units that have
them, as the static linker does: by *symbol resolution*
(`Linked.Resolves`), which maps them to attribute-free units, whose
semantics is then the existing one. The semantics of `L` is the union,
over its resolutions `L'`, of the semantics of `L'` (`openLTSA`,
`closedLTSA`: a state carries the resolution it runs).

Resolution is a function of the rest of the link (`LinkEnv`: which
symbols the environment leaves undefined, and which it defines with a
definition that prevails over a weak one) and of a choice for the
inline-only definitions (`LinkChoice`), which C leaves unspecified (C17
6.7.4p7). For units that `Linked.plain` admits (sketch: no attributes
but on inert entries, no inline-only entry of `functions`, no
common symbol; the definition is normative), and
the environment that overrides and leaves undefined nothing
(`LinkEnv.plain`), the only resolution is the units themselves
(`resolves_plain`), so the two semantics coincide (`openInitA_plain`,
`closedInitA_plain`), except that the closed one has no start for units
with a function of C name `main` declared `inline` or `_Noreturn` (C17
6.7.4p4), or with an external function of symbol `main` under another C
name (`int entry(void) __asm__("main")`; `Linked.noInlineMain`), neither of
which the semantics without attributes checks, nor for units none of
which defines `main` (`Linked.mainDefined`: a shared library's `main`
would be the entry).

* `weak` (GCC manual, *Common Function Attributes*): a weak definition
  is dropped (becomes a declaration) when another unit has a strong one,
  when the environment's prevails (`LinkEnv.overrides`), or when an
  earlier unit has a weak one (the first in link order is kept, as the
  ELF linker keeps it). A weak reference to a symbol that nothing
  defines (`LinkEnv.undefined`) has the null address: every reference
  to it becomes `*(T *)0` (`nullDesig`), so `&w` is a null pointer and
  any access to `w`, or call of it, is undefined.
* `alias("t")`: the alias `a` and its target `t` are one entity (one
  block): every reference to `a`, and every declaration of it, in every
  unit, becomes one to `t`, and the alias itself a declaration of `t`
  with the alias's type, which `Linked.WF` checks for compatibility
  (6.2.7p2). Only an external alias (not `main`) of an external target
  defined (not as an alias, and not dropped) in the alias's unit, and
  not internal in any unit that declares the alias, is modelled.
* `section`, `visibility`, `used`: no effect on the C semantics; dropped.
  Only sections of an allowed name (`sectionOK`) are modelled, with no
  reference to their linker-made bounds (`__start_S`, `__stop_S`), and
  a visibility other than the default only on a symbol a unit defines.
* A common symbol (`GlobalVar.common`: GCC's `common` attribute, or
  `-fcommon`): resolution keeps the `common` flag (it clears the
  attributes of the `globals` and `functions` entries, keeping
  `ownAttrs` and the shared-name entries), but a link with one is
  resolved (not
  `Linked.plain`), so that resolution's checks apply to it: a non-empty
  assembler template, which may enlarge or define it, is refused
  (`asmPlain`), and so is a name GNU ld's script assigns (`ldAssign`)
  and a weak common symbol, one with a weak alternate name in its unit,
  or one whose name has a definition weak only by another name's `weak`
  (`commonWeak`). To resolution it is a definition as strong
  as any other (it makes a weak definition be dropped, `defsExt`, and
  the environment's storage for it is refused, `LinkEnv.overrides`,
  `envStrong`), and the common definitions of a name in several units
  are one object of the linked units themselves (`Linked.objDefs`, C17
  J.5.11).
* An inline-only definition (C99: every file-scope declaration of the
  function in its unit is `inline` and none has the storage class for
  external linkage; or GNU's `inline` with that storage class and
  `gnu_inline`; `FunctionDef.inlineOnly`) provides
  no external definition (6.7.4p7): it becomes a declaration, plus an
  internal copy under a fresh name (`LinkChoice.copy`), and each direct
  call of the function in its unit calls the copy or the external
  definition, as the choice says, per call position
  (`LinkChoice.inlineAt`). An inline-only definition that uses
  `__builtin_va_arg_pack` or `__builtin_va_arg_pack_len` is never called
  (so those builtins are never evaluated); a variadic one without them
  is called as any other. An inline
  definition that breaks 6.7.4p3 (it refers to an identifier with
  internal linkage or defines a modifiable static object, used or not)
  is refused, and so is one without a prototype. Only direct calls may
  use the copy (a model restriction).

docs/C-SEMANTICS.md, *Linkage attributes and inline definitions*.
-/

namespace VerifiedCC.C

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.Sem

/-! ### The rest of the link -/

/-- What the rest of the link (the foreign components and the libraries,
the environment) does with the units' external symbols, as far as
symbol resolution sees it:

* `undefined s`: no component the link selects defines `s`. Only a weak
  reference may stay undefined; it is then null.
* `overrides s`: an object file of the environment linked into the
  executable has a strong definition of `s` (whether or not the units
  have one: with a strong one of theirs the link does not succeed), or a
  common one where the units have only weak definitions of `s`, which
  then prevails over them; or, for a common symbol `s` of the units, the
  storage the link gives it is foreign or merged with foreign storage,
  or its contents are a foreign definition's (a copy relocation),
  whatever the foreign definition's binding and the relocations that
  reach it. A shared library's definition overrides only in the last
  case. Resolution counts a unit's common definition as strong
  (`defsExt`; a classification of this model, not GNU ld's precedence),
  so `ResolveOK.envStrong` refuses every case where the units have a
  strong or common definition of `s`. How foreign storage reaches a
  common symbol: docs/C-SEMANTICS.md, *The link environment* (a sketch;
  this definition is normative).
* `bounds n`: a component of the environment refers to `__start_n` or
  `__stop_n`, the linker's bounds of section `n`.

**Premise** (docs/TRUST.md, *Distinct foreign definitions*): the
environment's definitions of distinct symbols are distinct objects and
functions. A foreign strong alias `w` of a foreign `v` overriding a
weak `w` of the units would put both names at one address, so `&w == &v`
would hold in the executable but not in the semantics, which gives each
symbol the environment defines its own block. The linked-image check
enforces this only for objects of a nonzero declared size already in its
interface (`Open.declsFit`: the objects of `Iface.objs` are disjoint).
`Open.objsOf` leaves out every symbol a unit defines, so the example
above, a weak `w` a unit defines, is not compared: a check of linked
units with attributes needs an interface built from the resolved units
(docs/TRUST.md). It does not check functions yet (a queued follow-up
adds it to `declsFit`). -/
structure LinkEnv where
  undefined : String → Bool
  overrides : String → Bool
  bounds : String → Bool

/-- The environment that defines every symbol the units do not, and
overrides none of theirs (nor gives storage to a common one of theirs,
`overrides`): the one the semantics without attributes
assumes. -/
def LinkEnv.plain : LinkEnv := ⟨fun _ => false, fun _ => false, fun _ => false⟩

/-- The unspecified choices of resolution (C17 6.7.4p7): the fresh name
of unit `u`'s internal copy of its inline-only definition of `f`, and
whether the call at a position of unit `u` calls that copy (true) or the
external definition. -/
structure LinkChoice where
  copy : Nat → String → String
  inlineAt : Nat → SrcPos → Bool

/-! ### Rewriting references -/

/-- How resolution rewrites the references of one unit: a global symbol
is renamed (`ren`, aliases) or null (`null`, undefined weak references);
the direct call at a position of the function named `f` calls the
function `callee pos f` instead, if any (an inline copy). -/
structure RefMap where
  ren : String → String
  null : String → Bool
  callee : SrcPos → String → Option String

/-- The designator `*(T *)0` of type `T` that replaces a reference to an
undefined weak symbol: its address is a null pointer (`&*e` is `e`, C17
6.5.3.2p3), and accessing or calling it is undefined (6.5.3.2p4). The
decay of an undefined weak array is a null pointer itself (`mapNode`),
as the array designator `*(T *)0` designates no array object
(`Red.arrayDecay`). -/
def nullDesig (ty : QualType) (cat : ValueCat) (loc : SrcPos) : Ast.Expr :=
  .mk (.deref (.mk (.conv .nullToPointer (.mk (.intConst 0) (.mk (.int .int) {} none) .rvalue loc) false false [])
    (.mk (.pointer ty) {} none) .rvalue loc) false) ty cat loc

/-- The function a callee expression names directly: `f` in `f(...)`,
the function designator decayed to a pointer. -/
def directCallee : Ast.Expr → Option String
  | .mk (.conv .functionDecay (.mk (.var (.global f none)) _ _ _) _ _ _) _ _ _ => some f
  | _ => none

/-- The direct callee expression with the function `g` instead. -/
def setCallee (g : String) : Ast.Expr → Ast.Expr
  | .mk (.conv .functionDecay (.mk (.var (.global _ none)) t₁ c₁ l₁) x y rp) t₂ c₂ l₂ =>
      .mk (.conv .functionDecay (.mk (.var (.global g none)) t₁ c₁ l₁) x y rp) t₂ c₂ l₂
  | e => e

mutual
/-- `e` designates an undefined weak array: `xs`, or `*p` for a `p`
that is its address (`nullAddr`), as in `*&xs` or
`*(volatile int (*)[])&xs`. -/
def nullArr (r : RefMap) : Ast.Expr → Bool
  | .mk (.var (.global s none)) (.mk (.array _ _) _ _) _ _ => r.null s
  | .mk (.deref p _) _ _ _ => nullAddr r p
  | _ => false

/-- `p` is the address of an undefined weak array: `&e` for such an
`e`, possibly converted to another pointer type (6.3.2.3p4: a null
pointer converts to a null pointer; the frontend gives a cast to the
same pointer type as `.cast`). -/
def nullAddr (r : RefMap) : Ast.Expr → Bool
  | .mk (.addrOf e) _ _ _ => nullArr r e
  | .mk (.conv .pointerToPointer p _ _ _) _ _ _ => nullAddr r p
  | .mk (.conv .cast p _ _ _) (.mk (.pointer _) _ _) _ _ => nullAddr r p
  | _ => false
end

mutual
/-- Rewrite the references of an expression (`RefMap`). -/
def mapExpr (r : RefMap) : Ast.Expr → Ast.Expr
  | .mk (.var (.global s none)) ty cat loc =>
      if r.null s then nullDesig ty cat loc else .mk (.var (.global (r.ren s) none)) ty cat loc
  | .mk n ty cat loc => .mk (mapNode r loc n) ty cat loc

/-- Rewrite the references of a node at position `loc`. -/
def mapNode (r : RefMap) (loc : SrcPos) : ExprNode → ExprNode
  | .var v => .var v
  | .intConst v => .intConst v
  | .floatConst v => .floatConst v
  | .complexConst a b => .complexConst a b
  | .stringLit s => .stringLit s
  | .sizeofType t v e => .sizeofType t v e
  | .alignofType t v e => .alignofType t v e
  | .labelAddr f l => .labelAddr f l
  | .vlaSizeof t e => .vlaSizeof t (mapExpr r e)
  | .conv .arrayDecay e a b rp =>
      -- An undefined weak array decays to a null pointer (the ELF linker's
      -- value for the undefined symbol): `xs != 0` is false.
      if nullArr r e then .conv .nullToPointer (.mk (.intConst 0) (.mk (.int .int) {} none) .rvalue loc) a b []
      else .conv .arrayDecay (mapExpr r e) a b rp
  | .conv k e a b rp => .conv k (mapExpr r e) a b rp
  | .unary o k e => .unary o k (mapExpr r e)
  | .logNot e => .logNot (mapExpr r e)
  | .arith o k a b f => .arith o k (mapExpr r a) (mapExpr r b) f
  | .cmp o k a b f => .cmp o k (mapExpr r a) (mapExpr r b) f
  | .ptrAdd a b n s => .ptrAdd (mapExpr r a) (mapExpr r b) n s
  | .ptrDiff a b n => .ptrDiff (mapExpr r a) (mapExpr r b) n
  | .vmPtrAdd a b c s => .vmPtrAdd (mapExpr r a) (mapExpr r b) (mapExpr r c) s
  | .vmPtrDiff a b c => .vmPtrDiff (mapExpr r a) (mapExpr r b) (mapExpr r c)
  | .vlaBoundExpr x a b => .vlaBoundExpr x (mapExpr r a) (mapExpr r b)
  | .vmPtrCompoundAssign a b c d => .vmPtrCompoundAssign (mapExpr r a) (mapExpr r b) (mapExpr r c) d
  | .vmPtrIncDec p i a b => .vmPtrIncDec p i (mapExpr r a) (mapExpr r b)
  | .logAnd a b => .logAnd (mapExpr r a) (mapExpr r b)
  | .logOr a b => .logOr (mapExpr r a) (mapExpr r b)
  | .cond a b c => .cond (mapExpr r a) (mapExpr r b) (mapExpr r c)
  | .comma a b => .comma (mapExpr r a) (mapExpr r b)
  | .deref e s => .deref (mapExpr r e) s
  | .addrOf e => .addrOf (mapExpr r e)
  | .member e c i => .member (mapExpr r e) c i
  | .bitField e c i => .bitField (mapExpr r e) c i
  | .complexPart i e => .complexPart i (mapExpr r e)
  | .assign a b => .assign (mapExpr r a) (mapExpr r b)
  | .compoundAssign o k a b t c₁ c₂ f => .compoundAssign o k (mapExpr r a) (mapExpr r b) t c₁ c₂ f
  | .ptrCompoundAssign a b n s => .ptrCompoundAssign (mapExpr r a) (mapExpr r b) n s
  | .intPtrAddAssign a b n k => .intPtrAddAssign (mapExpr r a) (mapExpr r b) n k
  | .incDec p i e k t f => .incDec p i (mapExpr r e) k t f
  | .ptrIncDec p i e n => .ptrIncDec p i (mapExpr r e) n
  | .call fn args fty gen =>
      .call (match (directCallee fn).bind (r.callee loc) with
        | some g => setCallee g fn
        | none => mapExpr r fn) (mapExprs r args) fty gen
  | .builtin b args n f => .builtin b (mapExprs r args) n f
  | .vaArg e => .vaArg (mapExpr r e)
  | .compoundLit n st => .compoundLit n (mapSteps r st)
  | .stmtExpr ls body v => .stmtExpr ls (mapStmts r body) (mapOpt r v)
  | .atomicLoad e o f => .atomicLoad (mapExpr r e) o f
  | .atomicStore a b o f => .atomicStore (mapExpr r a) (mapExpr r b) o f
  | .atomicExchange a b o f => .atomicExchange (mapExpr r a) (mapExpr r b) o f
  | .atomicRMW op a b f o => .atomicRMW op (mapExpr r a) (mapExpr r b) f o
  | .atomicCompareExchange a b c w s f bu wb =>
      .atomicCompareExchange (mapExpr r a) (mapExpr r b) (mapExpr r c) w s f bu wb
  | .atomicFence o => .atomicFence o
  | .atomicSignalFence o => .atomicSignalFence o

def mapExprs (r : RefMap) : Array Ast.Expr → Array Ast.Expr
  | ⟨es⟩ => ⟨mapExprList r es⟩

def mapExprList (r : RefMap) : List Ast.Expr → List Ast.Expr
  | [] => []
  | e :: es => mapExpr r e :: mapExprList r es

def mapOpt (r : RefMap) : Option Ast.Expr → Option Ast.Expr
  | none => none
  | some e => some (mapExpr r e)

def mapSteps (r : RefMap) : Array InitStep → Array InitStep
  | ⟨st⟩ => ⟨mapStepList r st⟩

def mapStepList (r : RefMap) : List InitStep → List InitStep
  | [] => []
  | .store p e :: st => .store p (mapExpr r e) :: mapStepList r st
  | .zero p :: st => .zero p :: mapStepList r st
  | .string p u n :: st => .string p u n :: mapStepList r st

/-- Rewrite the references of a statement. -/
def mapStmt (r : RefMap) : Stmt → Stmt
  | .expr e => .expr (mapExpr r e)
  | .init n st => .init n (mapSteps r st)
  | .block ls body => .block ls (mapStmts r body)
  | .ite c t e => .ite (mapExpr r c) (mapStmt r t) (mapStmt r e)
  | .while c b => .while (mapExpr r c) (mapStmt r b)
  | .doWhile b c => .doWhile (mapStmt r b) (mapExpr r c)
  | .for c st b i => .for (mapOpt r c) (mapOpt r st) (mapStmt r b) i
  | .switch e b => .switch (mapExpr r e) (mapStmt r b)
  | .case lo hi s => .case lo hi (mapStmt r s)
  | .default s => .default (mapStmt r s)
  | .label n s => .label n (mapStmt r s)
  | .goto n => .goto n
  | .computedGoto e => .computedGoto (mapExpr r e)
  | .break => .break
  | .continue => .continue
  | .ret e => .ret (mapOpt r e)
  | .null => .null
  | .vlaBound b e => .vlaBound b (mapExpr r e)
  | .vlaAlloc n e a => .vlaAlloc n (mapExpr r e) a
  | .vlaFree ns => .vlaFree ns
  | .vlaExit ns j => .vlaExit ns (mapStmt r j)
  | .vmDecl n => .vmDecl n
  | .vmStatic s t => .vmStatic s t
  | .asm i outs ins => .asm i (mapExprs r outs) (mapExprs r ins)
  | .pragma p => .pragma p

def mapStmts (r : RefMap) : Array Stmt → Array Stmt
  | ⟨ss⟩ => ⟨mapStmtList r ss⟩

def mapStmtList (r : RefMap) : List Stmt → List Stmt
  | [] => []
  | s :: ss => mapStmt r s :: mapStmtList r ss
end

mutual
/-- Rewrite the references of a typed static initialiser. -/
def mapStatic (r : RefMap) : StaticInit → StaticInit
  | .scalar e => .scalar (mapExpr r e)
  | .array es => .array (mapStatics r es)
  | .struct es => .struct (mapStatics r es)
  | .union i x => .union i (mapStatic r x)
  | .string u => .string u
  | .zero => .zero

def mapStatics (r : RefMap) : Array StaticInit → Array StaticInit
  | ⟨is⟩ => ⟨mapStaticList r is⟩

def mapStaticList (r : RefMap) : List StaticInit → List StaticInit
  | [] => []
  | i :: is => mapStatic r i :: mapStaticList r is
end

/-- Rewrite an item of a flattened static initialiser: the address of an
undefined weak symbol is a null pointer, eight zero bytes (an offset from
it is undefined, which the typed initialiser's `ptrAdd` shows,
`InitExprsOK`). -/
def mapItem (r : RefMap) : DataItem → DataItem
  | .addr s off => if r.null s then .zeros 8 else .addr (r.ren s) off
  | i => i

/-- Merge consecutive zero runs: a flattened initialiser has none
(`DataItem.zeros`: "Consecutive runs are always merged"; the frontend's
`zerosMerged`), and a null relocation `mapItem` makes eight zero bytes
may sit next to another or to existing zeros (`int *ps[2] = { &w, 0 };`). -/
def mergeZeros (l : List DataItem) : List DataItem :=
  l.foldr (fun i acc => match i, acc with
    | .zeros a, .zeros b :: rest => .zeros (a + b) :: rest
    | i, acc => i :: acc) []

/-- Rewrite the references of an object's initialiser, in both forms. -/
def mapInit (r : RefMap) (i : GlobalInit) : GlobalInit :=
  { i with typed := mapStatic r i.typed, flat := ⟨mergeZeros (i.flat.toList.map (mapItem r))⟩ }

/-! ### Definitions and their resolution -/

/-- Unit `P` defines the external symbol `s`, weakly (`w`) or not. An
alias is a definition. -/
def defsExt (P : Program) (s : String) (w : Bool) : Bool :=
  -- Every object: external ones only, which a dead static is not.
  P.globals.toList.any (fun g => g.linkage == .external && g.symbol == s && g.status != .declaration && g.attrs.weak == w) ||
  P.functions.toList.any (fun f => f.linkage == .external && f.symbol == s && f.definition == .external && f.attrs.weak == w)

/-- Some unit defines the external symbol `s` strongly. -/
def Linked.strongDef (L : Linked) (s : String) : Bool := L.units.any (defsExt · s false)

/-- Some unit defines the external symbol `s`, weakly or strongly. -/
def Linked.anyDef (L : Linked) (s : String) : Bool := L.units.any fun P => defsExt P s true || defsExt P s false

/-- A weak definition of `s` in unit `u` is dropped: a unit defines `s`
strongly, the environment's definition prevails, or an earlier unit
defines it weakly too (the ELF linker keeps the first weak definition in
link order). -/
def Linked.overridden (LE : LinkEnv) (L : Linked) (u : Nat) (s : String) : Bool :=
  L.strongDef s || LE.overrides s || (L.units.take u).any (defsExt · s true)

/-- A definition of the symbol `s`, with linkage `l` and attributes `a`,
in unit `u` is dropped: weak and overridden. -/
def Linked.dropped (LE : LinkEnv) (L : Linked) (u : Nat) (s : String) (l : Linkage) (a : SymbolAttrs) : Bool :=
  l == .external && a.weak && L.overridden LE u s

/-- The target of the alias definition of the external symbol `s` that
resolution keeps, if any. -/
def Linked.aliasOf? (LE : LinkEnv) (L : Linked) (s : String) : Option String :=
  L.units.zipIdx.findSome? fun (P, u) =>
    -- Every object: external ones only.
    (P.globals.toList.findSome? fun g =>
      if g.linkage == .external && g.symbol == s && !L.dropped LE u s g.linkage g.attrs then g.attrs.aliasOf
      else none) <|>
    (P.functions.toList.findSome? fun f =>
      if f.linkage == .external && f.symbol == s && !L.dropped LE u s f.linkage f.attrs then f.attrs.aliasOf
      else none)

/-- Some unit defines the external function `s` by an alias. Such a
definition has no body, so `unitSyms` does not count it when no unit
refers to `s`. -/
def Linked.funAliasDef (L : Linked) (s : String) : Bool :=
  L.units.any fun P => P.functions.toList.any fun f =>
    f.symbol == s && f.linkage == .external && f.attrs.aliasOf.isSome

/-- An undefined weak reference: no unit defines the external symbol
`s`, and the environment does not either. -/
def Linked.nullSym (LE : LinkEnv) (L : Linked) (s : String) : Bool :=
  LE.undefined s && !LE.overrides s && !L.anyDef s

mutual
/-- An expression uses `__builtin_va_arg_pack()` or
`__builtin_va_arg_pack_len()` (`Builtin.vaArgPack`, `vaArgPackLen`). -/
def exprPacks : Ast.Expr → Bool
  | .mk n _ _ _ => nodePacks n

def nodePacks : ExprNode → Bool
  | .vlaSizeof _ e | .conv _ e _ _ _ | .unary _ _ e | .logNot e | .deref e _ | .addrOf e | .member e _ _
  | .bitField e _ _ | .complexPart _ e | .incDec _ _ e _ _ _ | .ptrIncDec _ _ e _ | .vaArg e
  | .atomicLoad e _ _ => exprPacks e
  | .arith _ _ a b _ | .cmp _ _ a b _ | .ptrAdd a b _ _ | .ptrDiff a b _ | .logAnd a b | .logOr a b
  | .comma a b | .assign a b | .compoundAssign _ _ a b _ _ _ _ | .ptrCompoundAssign a b _ _
  | .intPtrAddAssign a b _ _ | .atomicStore a b _ _ | .atomicExchange a b _ _ | .atomicRMW _ a b _ _
  | .vlaBoundExpr _ a b | .vmPtrIncDec _ _ a b =>
      exprPacks a || exprPacks b
  | .cond a b c | .vmPtrAdd a b c _ | .vmPtrDiff a b c | .atomicCompareExchange a b c _ _ _ _ _
  | .vmPtrCompoundAssign a b c _ =>
      exprPacks a || exprPacks b || exprPacks c
  | .call f args _ _ => exprPacks f || exprArrPacks args
  | .builtin .vaArgPack _ _ _ | .builtin .vaArgPackLen _ _ _ => true
  | .builtin _ args _ _ => exprArrPacks args
  | .compoundLit _ steps => stepArrPacks steps
  | .stmtExpr _ body v => stmtArrPacks body || optPacks v
  | _ => false

def exprArrPacks : Array Ast.Expr → Bool
  | ⟨es⟩ => exprListPacks es

def exprListPacks : List Ast.Expr → Bool
  | [] => false
  | e :: es => exprPacks e || exprListPacks es

def optPacks : Option Ast.Expr → Bool
  | none => false
  | some e => exprPacks e

def stepArrPacks : Array InitStep → Bool
  | ⟨st⟩ => stepListPacks st

def stepListPacks : List InitStep → Bool
  | [] => false
  | .store _ e :: st => exprPacks e || stepListPacks st
  | _ :: st => stepListPacks st

/-- A statement uses `__builtin_va_arg_pack()` or
`__builtin_va_arg_pack_len()`. -/
def stmtPacks : Stmt → Bool
  | .expr e => exprPacks e
  | .init _ steps => stepArrPacks steps
  | .block _ body => stmtArrPacks body
  | .ite c t e => exprPacks c || stmtPacks t || stmtPacks e
  | .while c b | .switch c b => exprPacks c || stmtPacks b
  | .doWhile b c => stmtPacks b || exprPacks c
  | .for c st b _ => optPacks c || optPacks st || stmtPacks b
  | .case _ _ b | .default b | .label _ b => stmtPacks b
  | .ret e => optPacks e
  | .vlaBound _ e | .vlaAlloc _ e _ => exprPacks e
  | .vlaExit _ j => stmtPacks j
  | .asm _ outs ins => exprArrPacks outs || exprArrPacks ins
  | _ => false

def stmtArrPacks : Array Stmt → Bool
  | ⟨ss⟩ => stmtListPacks ss

def stmtListPacks : List Stmt → Bool
  | [] => false
  | st :: ss => stmtPacks st || stmtListPacks ss
end

/-- The definition `g` uses `__builtin_va_arg_pack()` or
`__builtin_va_arg_pack_len()` in its body. -/
def usesVaPack (g : FunctionDecl) : Bool :=
  match g.body with
  | some b => stmtPacks b.body
  | none => false

/-- Unit `P` has an inline-only definition of `f` that a call may use:
one whose body uses neither `__builtin_va_arg_pack()` nor
`__builtin_va_arg_pack_len()` (`usesVaPack`). Those stand for the
variadic arguments of the call being inlined, which a call of the copy
does not have, so a definition with them is never used: every call uses
the external definition, as GCC does when it does not inline. A
variadic one without them is used as any other (`CallStep.internalVa`). -/
def inlineUsable (P : Program) (f : String) : Bool :=
  P.functions.toList.any fun g => g.symbol == f && g.definition == .inlineOnly && !usesVaPack g

/-- A scalar of a typed static initialiser that may refer to a null
symbol: `&w`, the decay of an undefined weak function or array
(`nullArr`), a conversion of one of those to a pointer type
(`(int *)&w`, the frontend's same-type `.cast`; `void *q = &w`,
`pointerToPointer`), which keeps the null pointer (6.3.2.3p4), `&*` of one of those (`&*&w`, which is `&w`,
6.5.3.2p3), the decay of `*` of one of those (`*f`, which GCC folds
to the null address, as the semantics does, an extension: 6.5.3.2p4
makes the indirection undefined), or a conversion of one of those to an
integer (`(long)&w`, 6.3.2.3p6, zero on x86-64; `Conv.ptrToInt`). -/
def nullInitOK (r : RefMap) : Ast.Expr → Bool
  | .mk (.addrOf (.mk (.var (.global s none)) _ _ _)) _ _ _ => r.null s
  | .mk (.conv .functionDecay (.mk (.var (.global s none)) _ _ _) _ _ _) _ _ _ => r.null s
  | .mk (.conv .arrayDecay e _ _ _) _ _ _ => nullArr r e
  | .mk (.conv .pointerToPointer p _ _ _) _ _ _ => nullInitOK r p
  | .mk (.conv .cast p _ _ _) (.mk (.pointer _) _ _) _ _ => nullInitOK r p
  | .mk (.addrOf (.mk (.deref p _) _ _ _)) _ _ _ => nullInitOK r p
  | .mk (.conv .functionDecay (.mk (.deref p _) _ _ _) _ _ _) _ _ _ => nullInitOK r p
  | .mk (.conv .pointerToInt p _ _ _) _ _ _ => nullInitOK r p
  | _ => false

/-- The declaration `g` is of the function that resolution makes of the
inline-only definition `f`: of `f`'s symbol and linkage, or an external
declaration that resolves to the same symbol (`aliasOf?`: the alias
target `f` resolves to, another alias of it, or an alias of `f`; a kept
alias's target is external, `AliasOK`, so a `static` namesake is
another function, 6.2.2p3). -/
def Linked.inlineSameFn (LE : LinkEnv) (L : Linked) (f g : FunctionDecl) : Bool :=
  (g.symbol == f.symbol && g.linkage == f.linkage) ||
    (g.linkage == .external && (L.aliasOf? LE g.symbol).getD g.symbol == (L.aliasOf? LE f.symbol).getD f.symbol)

/-- The references' rewriting of unit `u`. -/
def Linked.refMap (LE : LinkEnv) (L : Linked) (ch : LinkChoice) (u : Nat) (P : Program) : RefMap where
  ren s := if declLinkage P s == some .external then (L.aliasOf? LE s).getD s else s
  null s := declLinkage P s == some .external && L.nullSym LE s
  callee pos f := if ch.inlineAt u pos && inlineUsable P f then some (ch.copy u f) else none

/-- An object of unit `u`, resolved: without attributes; a declaration if
it is a dropped weak definition or an alias (whose entity is its
target's); its symbol and initialiser rewritten. -/
def Linked.resolveGlobal (LE : LinkEnv) (L : Linked) (u : Nat) (r : RefMap) (g : GlobalVar) : GlobalVar :=
  let drop := g.status != .declaration &&
    (L.dropped LE u g.symbol g.linkage g.attrs || g.attrs.aliasOf.isSome)
  { g with symbol := r.ren g.symbol, attrs := {}, status := if drop then .declaration else g.status,
           init := if drop then none else g.init.map (mapInit r) }

/-- The C name of the function definition of symbol `s` in the units
(the first external one with a body that is not an alias), or `s` if
there is none. -/
def Linked.defCName (L : Linked) (s : String) : String :=
  (L.units.findSome? fun P => (P.functions.toList.find? fun g =>
    g.symbol == s && g.linkage == .external && g.body.isSome && g.attrs.aliasOf.isNone).map (·.name)).getD s

/-- The C name of the first function alias definition of the external
symbol `s` in the units, if any. When the units have two with different
C names (a weak one that a later definition overrides, say), both are
redirected to the target, and whichever this picks, the other is a
second C name of the target's symbol (`Linked.noreturnNamesOK`), unless
it is spelled as the target's own identifier. -/
def Linked.aliasCName (L : Linked) (s : String) : Option String :=
  L.units.findSome? fun P => (P.functions.toList.find? fun f =>
    f.linkage == .external && f.symbol == s && f.attrs.aliasOf.isSome).map (·.name)

/-- The C name of a function entry of a unit, resolved. An alias denotes
its target, so a declaration of the identifier of an alias definition of its symbol
(`aliasCName`: the alias's own, or another declaration of that
identifier, in any unit and under any assembler name, C17 6.2.2p2),
which resolution redirects to the target, takes the C name of the
target's definition (`defCName`; the name `Linked.noreturnNamesOK`
compares: an alias is not a second C name of its target's symbol,
`ResolveOK.aliasNoreturn` checks its promise). Any other identifier
declared with the alias's symbol keeps its own C name: a second one,
unless it is spelled as the target's own identifier, which is the same
function (C17 6.2.2p2). -/
def Linked.resolvedName (L : Linked) (r : RefMap) (f : FunctionDecl) : String :=
  if r.ren f.symbol != f.symbol && L.aliasCName f.symbol == some f.name then L.defCName (r.ren f.symbol)
  else f.name

/-- A function of unit `u`, resolved: without attributes; a declaration
if it is a dropped weak definition, an alias, or an inline-only
definition; its symbol, C name (`resolvedName`) and body rewritten. -/
def Linked.resolveFun (LE : LinkEnv) (L : Linked) (u : Nat) (r : RefMap) (f : FunctionDecl) : FunctionDecl :=
  let drop := (f.definition == .external &&
    (L.dropped LE u f.symbol f.linkage f.attrs || f.attrs.aliasOf.isSome)) || f.definition == .inlineOnly
  { f with symbol := r.ren f.symbol, attrs := {}, definition := if drop then .none else f.definition,
           name := L.resolvedName r f,
           body := if drop then none else f.body.map fun b => { b with body := mapStmt r b.body } }

/-- Another C name of a symbol of a unit (`sharedFunctions`), resolved:
its symbol rewritten as an entry's (`resolveFun`), so that
`Linked.noreturnNamesOK` compares it with the declarations of the symbol
it denotes. Its C name stays: it is not the entry's, so it is a second C
name of that symbol unless it is spelled as the target's resolved C name
(then the same identifier, C17 6.2.2p2, `noreturn_alias_target_spelling`). -/
def Linked.resolveShared (r : RefMap) (f : FunctionDecl) : FunctionDecl :=
  { f with symbol := r.ren f.symbol }

/-- The reference map that marks every direct call of `f` as one of
`f ++ "()"` (no identifier has that spelling), and changes nothing else. -/
def callMark : RefMap := ⟨id, fun _ => false, fun _ f => some (f ++ "()")⟩

/-- The function definition of `P` that a block-scope declaration at
byte offset `o` of the translation unit is in: the last one whose
declarator is before it (function definitions do not nest). -/
def bodyAt (P : Program) (o : Nat) : Option String :=
  ((P.functions.toList.filter fun f => f.body.isSome && f.loc.offset ≤ o).foldl
    (fun acc f => match acc with
      | some (o', _) => if o' ≤ f.loc.offset then some (f.loc.offset, f.symbol) else acc
      | none => some (f.loc.offset, f.symbol)) none).map (·.2)

/-- `g` is a block-scope `static` object of the definition of `f`, which
the frontend lifts to an object of no linkage (`declLocs` at block
scope, inside `f`'s body by position). -/
def ownedBy (P : Program) (f : String) (g : GlobalVar) : Bool :=
  g.linkage == .none && g.declLocs.toList.any (·.scope == .block) && bodyAt P g.loc.offset == some f

/-- The symbols that the typed static initialisers of `P`'s definitions
refer to. The flat initialisers' symbols are in `usedSyms`. A typed one
may also refer to a symbol whose address its value does not need, as
`_Bool b = f;` does. -/
def typedRefs (P : Program) : List String :=
  -- Every object; `liveTypedRefs` is the emitted ones'.
  P.globals.toList.flatMap fun g => if g.status = .declaration then [] else match g.init with
    | some i => (staticScalars i.typed).flatMap exprRefs
    | none => []

/-- The body of `g` calls `f` directly (`directCallee`), not through a
pointer: only such a call may use the copy of an inline-only definition
of `f` (`Linked.refMap`); `p = f` or `int (*p)(void) = f;` names the
external definition. -/
def callsIn (g : FunctionDecl) (f : String) : Bool :=
  match g.body with
  | some b => (stmtRefs (mapStmt callMark b.body)).contains (f ++ "()")
  | none => false

/-- The references of `g`'s body: calls and addresses alike. -/
def fnRefs (g : FunctionDecl) : List String :=
  match g.body with
  | some b => stmtRefs b.body
  | none => []

/-- The references of the initialiser of `h`, in both forms. -/
def initRefs (h : GlobalVar) : List String :=
  if h.status = .declaration then [] else match h.init with
    | some i => i.flat.toList.filterMap (fun | .addr s _ => some s | _ => none) ++
        (staticScalars i.typed).flatMap exprRefs
    | none => []

/-- `step` applied `n` times from `l`, stopping early once a round
changes nothing: from that round on, every round would give the same
list. -/
def liveLoop (step : List String → List String) : Nat → List String → List String
  | 0, l => l
  | n + 1, l => let l' := step l; if l' == l then l else liveLoop step n l'

/-- `g` is a function body counted as emitted whether or not anything
refers to it: an external definition or a `static` one. GCC 11.5 at
`-O0` emits an unreferenced `static int s(void)`, and the block-scope
statics of an `always_inline` inline-only function it calls; at `-O2`
it emits neither. It emits no unreferenced `static inline` function
(unless marked `used`), but whether the definition itself was declared
`inline` is lost: the frontend merges `isInline` over the declarations,
and GCC emits `static int t(void) { ... }` followed by `static inline
int t(void);` at `-O0`, but not with the two in the other order. So
every `static` definition counts, the conservative direction (a
spurious refusal at worst, while dropping a static GCC emits would hide
it from `envBounds` and the section checks). This also counts the
`static` target of an alias, which GCC emits before the linker decides
whether the alias prevails. An inline-only definition is no root, `used`
or not: GCC 11.5 at `-O0` emits nothing for an unreferenced `inline
__attribute__((used)) int g(void)`. -/
def rootFn (g : FunctionDecl) : Bool :=
  g.definition == .external || g.definition == .internal

/-- The inline-only functions of `P` whose block-scope statics and
references GCC may emit: those that what GCC emits refers to, by a call
or by its address. With `int (*p)(void) = f;` the only use of `f`, GCC
11.5 at `-O2 -fno-pie` may emit `f`'s block-scope statics (a `static
const volatile int k` in a section), but no definition of `f`: `p`
holds a relocation to the external `f`, which the link must define
(C17 6.9p5, `weakRefs`). An inline-only one using `__builtin_va_arg_pack`
is among them: no call of the model uses it (`inlineUsable`), but GCC
inlines a call of it (it is `always_inline`), emitting its block-scope
statics and what its body refers to (GCC 11.5 at `-O0`). What GCC
emits: the roots' bodies, the functions found so far, and the
initialisers of the objects other than the block-scope statics of a
function not found (every `Linked.ownedBy`-like static whose owner,
`bodyAt`, is neither). An uncalled inline-only `helper` that is the
only caller of `f` keeps neither, nor does a call of `f` in its own
body. Each round adds what the functions found so far
refer to (the rounds only grow the set, `liveLoop`), so the set is
complete after as many rounds as `P` has functions (a chain of
references visits each at most once): the bound is exact, not a
cut-off. The references of each body and initialiser, and the owner of
each block-scope static, are found once, before the rounds. -/
def liveFns (P : Program) : List String :=
  let fns := P.functions.toList.map fun g => (g, fnRefs g)
  -- Every object: the roots of liveness, a dead static excluded by its owner.
  let objs := P.globals.toList.map fun h =>
    (if h.linkage == .none && h.declLocs.toList.any (·.scope == .block) then some (bodyAt P h.loc.offset) else none,
      initRefs h)
  liveLoop (fun live =>
      let root (g : FunctionDecl) : Bool := rootFn g || live.contains g.symbol
      let emitted (o : String) : Bool := P.functions.toList.any fun g => g.symbol == o && root g
      let refs := (fns.filter fun gr => root gr.1).flatMap
          (·.2) ++
        (objs.filter fun (o, _) => o.all fun b => b.all emitted).flatMap (·.2)
      P.functions.toList.filterMap fun f =>
        if f.definition == .inlineOnly && refs.contains f.symbol then
          some f.symbol
        else none)
    P.functions.size []

/-- `f` is one of `liveFns P`. -/
def liveFn (P : Program) (f : String) : Bool := (liveFns P).contains f

/-- `bodyDead`, given the functions `liveFns` finds (`live`). -/
def bodyDeadIn (live : List String) (f : FunctionDecl) : Bool :=
  f.definition == .inlineOnly && !live.contains f.symbol

/-- An inline-only definition of `P` that GCC emits nothing for, at any
optimisation level: one that nothing GCC emits refers to (`liveFn`).
GCC 11.5 at `-O0` and `-O2` emits neither the body nor its block-scope
statics. -/
def bodyDead (P : Program) (f : FunctionDecl) : Bool := bodyDeadIn (liveFns P) f

/-- `emittedFn`, given the functions `liveFns` finds (`live`). -/
def emittedFnIn (live : List String) (g : FunctionDecl) : Bool :=
  rootFn g || live.contains g.symbol

/-- `g` is a function body counted as emitted: a root (`rootFn`) or one
of `liveFns P` (an inline-only one that what GCC emits refers to). -/
def emittedFn (P : Program) (g : FunctionDecl) : Bool := emittedFnIn (liveFns P) g

/-- A body of unit `u` (`P`) that resolution keeps (not a dropped weak
definition's) and GCC emits (`emittedFn`) calls `f` directly
(`directCallee`, the calls whose callee a resolution may make a copy,
`Linked.refMap`), not through a pointer: a reference to `f` that is no
direct call (`p = f`) is not one. The body of an inline-only definition
GCC emits nothing for (`bodyDead`) is not counted: its calls never run. -/
def Linked.directlyCalled (LE : LinkEnv) (L : Linked) (u : Nat) (P : Program) (f : String) : Bool :=
  let live := liveFns P
  P.functions.toList.any fun g => !L.dropped LE u g.symbol g.linkage g.attrs && emittedFnIn live g && callsIn g f

/-- `deadStatic`, given the functions `liveFns` finds (`live`). -/
def deadStaticIn (P : Program) (live : List String) (g : GlobalVar) : Bool :=
  P.functions.toList.any fun f => bodyDeadIn live f && ownedBy P f.symbol g

/-- `g` is a block-scope `static` of such a definition (`ownedBy`), which
GCC emits neither (GCC 11 at `-O0` emits no `p` for `static int *const p
= &missing;` in it, and no relocation for `missing`). -/
def deadStatic (P : Program) (g : GlobalVar) : Bool := deadStaticIn P (liveFns P) g

/-- The objects of `P` GCC emits (`emittedObj`), the functions `liveFns`
finds computed once. -/
def emittedObjs (P : Program) : List GlobalVar :=
  let live := liveFns P
  P.globals.toList.filter fun g => !deadStaticIn P live g

/-- **The objects of unit `P` that GCC emits**: all but the block-scope
statics of inline-only bodies GCC emits nothing for (`deadStatic`), which
resolution drops (`resolveUnit`). Every check of `ResolveOK` about what
an object file holds goes through it: what the unit refers to
(`liveProg`, `liveUsedSyms`, `liveTypedRefs`), its sections
(`sectionUses`, `objSection`, `sectionSyms`), its symbols' spelling and
the linker's names (`symSpell`, `ldAssign`), its null-weak initialisers
(`nullItems`, `nullTyped`: unobservable, since `deadInit` already
refuses every dead initialiser they would refuse) and the symbols
resolution keeps (`localKept`, `Linked.deadSym`). A dead static's own
initialiser is still checked for undefined behaviour (`deadInit`). The checks left on every object are
marked where they are stated; each concerns an entity a dead static
cannot be (one with linkage, a dropped weak definition, an alias) or a
constraint GCC applies when it compiles the declaration, emitted or not
(C17 6.7.4p3, `weak` on an object without linkage). -/
def emittedObj (P : Program) (g : GlobalVar) : Bool := !deadStatic P g

/-- `P` without what GCC emits nothing for: the inline-only definitions
GCC emits nothing for (`bodyDead`) and their block-scope statics
(`deadStatic`). Every `static` body stays (`rootFn`): resolution keeps
it, so its references stay symbols of the link (`unitSyms`), which
must resolve, even where GCC emits nothing for an unreferenced `static
inline` body (a spurious refusal, the conservative direction). -/
def liveProg (P : Program) : Program :=
  let live := liveFns P
  { P with functions := ⟨P.functions.toList.filter fun f => !bodyDeadIn live f⟩,
           globals := ⟨emittedObjs P⟩ }

/-- The symbols `P` uses (`usedSyms`) in what GCC emits (`liveProg`),
not those of what it emits nothing for: GCC 11 at `-O0` emits no
relocation for a `missing` that only an inline-only body nothing calls
calls. -/
def liveUsedSyms (P : Program) : List String := usedSyms (liveProg P)

/-- The type is a pointer type. -/
def ptrQT : QualType → Bool
  | .mk (.pointer _) _ _ => true
  | _ => false

/-- A literal, possibly converted to a type that is not a pointer type (the
conversion of an integer constant expression is a constant in range, C17
6.6p4), or to a pointer type as a null pointer constant (`nullToPointer`):
a conversion to a pointer type may be undefined, 6.3.2.3p7
(`(int *)(char *)1`, misaligned). -/
def litConst : Ast.Expr → Bool
  | .mk (.intConst _) _ _ _ | .mk (.floatConst _) _ _ _ | .mk (.complexConst ..) _ _ _ => true
  | .mk (.conv .nullToPointer e _ _ _) _ _ _ => litConst e
  | .mk (.conv _ e _ _ _) t _ _ => !ptrQT t && litConst e
  | _ => false

/-- An initialiser expression with no operation that may be undefined: a
literal, possibly converted (`litConst`), or the address of an object or
function or the decay of an array (a string literal, an array of static
storage duration, 6.4.5p6, included, its address too, 6.6p9) or
function, not converted (a pointer conversion may be undefined,
6.3.2.3p7: `(int *)&c` for a `char c` not aligned for `int`). -/
def litInit : Ast.Expr → Bool
  | .mk (.addrOf (.mk (.var _) _ _ _)) _ _ _ => true
  | .mk (.conv .functionDecay (.mk (.var _) _ _ _) _ _ _) _ _ _ => true
  | .mk (.conv .arrayDecay (.mk (.var _) _ _ _) _ _ _) _ _ _ => true
  | .mk (.conv .arrayDecay (.mk (.stringLit _) _ _ _) _ _ _) _ _ _ => true
  | .mk (.addrOf (.mk (.stringLit _) _ _ _)) _ _ _ => true
  | e => litConst e

/-- The internal copy of an inline-only definition of unit `u`, under its
fresh name. -/
def inlineCopy (ch : LinkChoice) (u : Nat) (r : RefMap) (f : FunctionDecl) : FunctionDecl :=
  { f with symbol := ch.copy u f.symbol, linkage := .internal, definition := .internal, attrs := {},
           body := f.body.map fun b => { b with body := mapStmt r b.body } }

/-- Unit `u`, resolved. The entries renamed to an alias's target come
after the others, so that the target's own entry is the one found by
symbol (`declLinkage`, `Linked.funDefIn`); the inline copies come last,
none for an inline-only definition GCC emits nothing for (`bodyDead`),
whose block-scope statics are dropped (`deadStatic`), or for one using
`__builtin_va_arg_pack`, which no call uses (`inlineUsable`). The other
C names of its symbols are redirected too (`resolveShared`). -/
def Linked.resolveUnit (LE : LinkEnv) (L : Linked) (ch : LinkChoice) (u : Nat) (P : Program) : Program :=
  let r := L.refMap LE ch u P
  let live := liveFns P
  { P with
    globals := ⟨(P.globals.toList.filter (fun g => r.ren g.symbol == g.symbol && !deadStaticIn P live g)).map
        (L.resolveGlobal LE u r) ++
      -- Every renamed object: an alias, which a dead static is not.
      (P.globals.toList.filter (fun g => r.ren g.symbol != g.symbol)).map (L.resolveGlobal LE u r)⟩,
    functions := ⟨(P.functions.toList.filter (fun f => r.ren f.symbol == f.symbol)).map (L.resolveFun LE u r) ++
      (P.functions.toList.filter (fun f => r.ren f.symbol != f.symbol)).map (L.resolveFun LE u r) ++
      (P.functions.toList.filter fun f => f.definition == .inlineOnly && !bodyDeadIn live f && !usesVaPack f).map
        (inlineCopy ch u r)⟩,
    sharedFunctions := ⟨P.sharedFunctions.toList.map (Linked.resolveShared r)⟩ }

/-- The typed initialisers' references of what GCC emits (`liveProg`): a
block-scope `static` of an inline-only body GCC emits nothing for is
not emitted (`deadStatic`). -/
def liveTypedRefs (P : Program) : List String := typedRefs (liveProg P)

/-- An entry of unit `u` (`P`) that is a declaration of no symbol of the
link (`Linked.syms`: nothing defines it, and nothing in `P` uses it) and
that no typed initialiser of `P` refers to. Its attributes have no
effect, and the intake does not look at them (`Slice.check` looks at the
declarations its definitions refer to). -/
-- Every object's references (`typedRefs`, `Linked.syms`): a unit with a dead static has an
-- inline-only definition, so it is never `Linked.plain`; counting a dead static's use only
-- keeps a declaration's attributes, which GCC checks when it compiles the declaration.
def Linked.inertObj (L : Linked) (u : Nat) (P : Program) (g : GlobalVar) : Bool :=
  decide (g.status = .declaration) && (!(typedRefs P).contains g.symbol &&
    !L.syms.contains (symOf u g.symbol g.linkage))

def Linked.inertFun (L : Linked) (u : Nat) (P : Program) (f : FunctionDecl) : Bool :=
  decide (f.definition = .none) && (!(typedRefs P).contains f.symbol &&
    !L.syms.contains (symOf u f.symbol f.linkage))

/-- No unit has a symbol attribute (other than on a declaration of no
symbol of the link, `Linked.inertObj`, `Linked.inertFun`, and not an
alias), a common symbol or an inline-only definition: there is nothing
to resolve. -/
def Linked.plain (L : Linked) : Bool :=
  L.units.zipIdx.all fun (P, u) =>
    -- Every object: a dead static comes with an inline-only definition, so its unit is not plain anyway.
    P.globals.toList.all (fun g =>
      (decide (g.attrs = {}) || (L.inertObj u P g && g.attrs.aliasOf.isNone)) && !g.common) &&
    P.functions.toList.all (fun f =>
      (decide (f.attrs = {}) || (L.inertFun u P f && f.attrs.aliasOf.isNone)) && decide (f.definition ≠ .inlineOnly))

/-- The units resolved with the choice `ch`: those without anything to
resolve unchanged. -/
def Linked.resolveWith (LE : LinkEnv) (ch : LinkChoice) (L : Linked) : Linked :=
  if L.plain then L else { L with units := L.units.zipIdx.map fun (P, u) => L.resolveUnit LE ch u P }

/-! ### What resolution requires -/

/-- A section name that has no effect on the C semantics (an allowlist):
for a function, `.text` or `.text.*`; for a modifiable object, `.data`
or `.data.*` but not `.data.rel.ro` or `.data.rel.ro.*` (which the
linker may make read-only after relocation, `PT_GNU_RELRO`); for a
`const` object, `.data`, `.data.*` including `.data.rel.ro` and
`.data.rel.ro.*`, and `.rodata` or `.rodata.*`; for
either, a name made of letters, digits and underscores (a user section).
Every name is made of letters, digits, underscores and dots only (GCC
writes it unquoted in a `.section` directive, which GNU `as` rejects
with, say, a space in it). Others (`.init_array`, `.ctors`, `.bss` with
nonzero data, `.tdata`, ...) are interpreted by the linker or the
runtime, and refused, and so are GCC's mergeable `.rodata.str*` and
`.rodata.cst*`, which it fills with literals itself. -/
def sectionOK (fn isConst : Bool) (n : String) : Bool :=
  let pre (p : String) : Bool := n.toList == p.toList || (p ++ ".").toList.isPrefixOf n.toList
  -- GNU ld's RELRO input sections: `.data.rel.ro`, `.data.rel.ro.*` and
  -- `.data.rel.ro.local*`, all of which this prefix covers.
  let relro : Bool := ".data.rel.ro".toList.isPrefixOf n.toList
  -- GCC's mergeable sections for string literals and constants, which
  -- it fills itself (`.rodata.str1.1`, `.rodata.cst8`): an object
  -- placed there may meet them in a section type conflict.
  let merge : Bool := ".rodata.str".toList.isPrefixOf n.toList || ".rodata.cst".toList.isPrefixOf n.toList
  -- The input-section names the x86-64 GNU ld default script interprets
  -- (common symbols, into `.bss` and `.lbss`), not user sections.
  let reserved : Bool := n == "COMMON" || n == "LARGE_COMMON"
  (n.toList.all fun c => c.isAlphanum || c == '_' || c == '.') &&
  ((!n.toList.isEmpty && n.toList.all (fun c => c.isAlphanum || c == '_') && !reserved) ||
  (if fn then pre ".text"
   else (pre ".data" && !relro) || (isConst && ((pre ".rodata" && !merge) || relro))))

/-- An object of type `t` that GCC places in read-only data: `const`
and not `volatile`. -/
def roObj : QualType → Bool
  | .mk (.array e _) q _ => (q.const || roConst e) && !(q.volatile || roVol e)
  | .mk _ q _ => q.const && !q.volatile
where
  /-- Some array dimension, or the element, is `const`. -/
  roConst : QualType → Bool
    | .mk (.array e _) q _ => q.const || roConst e
    | .mk _ q _ => q.const
  /-- Some array dimension, or the element, is `volatile`. -/
  roVol : QualType → Bool
    | .mk (.array e _) q _ => q.volatile || roVol e
    | .mk _ q _ => q.volatile

/-- The sections of unit `P`'s definitions (a declaration puts nothing
in a section, nor does a block-scope `static` GCC does not emit,
`deadStatic`), with what each holds: code (0), modifiable data (1) or
read-only data (2). -/
def sectionUses (P : Program) : List (String × Nat) :=
  let live := liveFns P
  P.globals.toList.filterMap (fun g => if g.status = .declaration ∨ deadStaticIn P live g then none else
    g.attrs.sectionName.map fun n => (n, if roObj g.type then 2 else 1)) ++
  P.functions.toList.filterMap (fun f => if f.definition = .none then none else
    f.attrs.sectionName.map fun n => (n, 0))

/-- Some declaration among `ds` is written at block scope (not an
implicit declaration at a call). -/
def blockDecl (ds : Array DeclLoc) : Bool :=
  ds.toList.any fun d => d.scope == .block && !d.implicit

/-- The section names that unit `Q` gives its definitions. -/
def sectionNames (Q : Program) : List String := (sectionUses Q).map (·.1)

/-- A name of the characters of C identifiers (letters, digits and `_`,
a leading digit included): GNU ld makes the bounds `__start_S` and
`__stop_S` only of a section `S` named so. -/
def cIdent (n : String) : Bool :=
  !n.isEmpty && n.toList.all (fun c => c.isAlphanum || c == '_')

/-- The bounds symbols that the linker makes for unit `Q`'s sections. -/
def boundSyms (Q : Program) : List String :=
  ((sectionNames Q).filter cIdent).flatMap fun n => ["__start_" ++ n, "__stop_" ++ n]

/-- `s` is, in unit `P`, an external identifier that names a bound the
linker makes for a section of the units (a `static` of that spelling is
the unit's own object, and GNU ld makes no bound that a unit defines:
the ordinary definition is the symbol, a unit's or the environment's,
`LinkEnv.overrides`). -/
def Linked.boundRef (LE : LinkEnv) (L : Linked) (P : Program) (s : String) : Bool :=
  declLinkage P s == some .external && !L.anyDef s && !LE.overrides s && L.units.any fun Q => (boundSyms Q).contains s

/-- Unit `P` refers to no section bound (`Linked.boundRef`), counting the
uses GCC emits (`liveUsedSyms`) and its typed initialisers. -/
def Linked.boundsFree (LE : LinkEnv) (L : Linked) (P : Program) : Bool :=
  (liveUsedSyms P ++ liveTypedRefs P).all fun s => !L.boundRef LE P s

mutual
/-- The templates of the `asm` statements in an expression (inside a
statement expression). -/
def exprAsms : Ast.Expr → List String
  | .mk n _ _ _ => nodeAsms n

def nodeAsms : ExprNode → List String
  | .vlaSizeof _ e | .conv _ e _ _ _ | .unary _ _ e | .logNot e | .deref e _ | .addrOf e | .member e _ _
  | .bitField e _ _ | .complexPart _ e | .incDec _ _ e _ _ _ | .ptrIncDec _ _ e _ | .vaArg e
  | .atomicLoad e _ _ => exprAsms e
  | .arith _ _ a b _ | .cmp _ _ a b _ | .ptrAdd a b _ _ | .ptrDiff a b _ | .logAnd a b | .logOr a b
  | .comma a b | .assign a b | .compoundAssign _ _ a b _ _ _ _ | .ptrCompoundAssign a b _ _
  | .intPtrAddAssign a b _ _ | .atomicStore a b _ _ | .atomicExchange a b _ _ | .atomicRMW _ a b _ _
  | .vlaBoundExpr _ a b | .vmPtrIncDec _ _ a b =>
      exprAsms a ++ exprAsms b
  | .cond a b c | .vmPtrAdd a b c _ | .vmPtrDiff a b c | .atomicCompareExchange a b c _ _ _ _ _
  | .vmPtrCompoundAssign a b c _ =>
      exprAsms a ++ exprAsms b ++ exprAsms c
  | .call f args _ _ => exprAsms f ++ exprArrAsms args
  | .builtin _ args _ _ => exprArrAsms args
  | .compoundLit _ steps => stepArrAsms steps
  | .stmtExpr _ body v => stmtArrAsms body ++ optAsms v
  | _ => []

def exprArrAsms : Array Ast.Expr → List String
  | ⟨es⟩ => exprListAsms es

def exprListAsms : List Ast.Expr → List String
  | [] => []
  | e :: es => exprAsms e ++ exprListAsms es

def optAsms : Option Ast.Expr → List String
  | none => []
  | some e => exprAsms e

def stepArrAsms : Array InitStep → List String
  | ⟨st⟩ => stepListAsms st

def stepListAsms : List InitStep → List String
  | [] => []
  | .store _ e :: st => exprAsms e ++ stepListAsms st
  | _ :: st => stepListAsms st

/-- The templates of the `asm` statements in a statement. -/
def stmtAsms : Stmt → List String
  | .expr e => exprAsms e
  | .init _ steps => stepArrAsms steps
  | .block _ body => stmtArrAsms body
  | .ite c t e => exprAsms c ++ stmtAsms t ++ stmtAsms e
  | .while c b | .switch c b => exprAsms c ++ stmtAsms b
  | .doWhile b c => stmtAsms b ++ exprAsms c
  | .for c st b _ => optAsms c ++ optAsms st ++ stmtAsms b
  | .case _ _ b | .default b | .label _ b => stmtAsms b
  | .ret e => optAsms e
  | .vlaBound _ e | .vlaAlloc _ e _ => exprAsms e
  | .vlaExit _ j => stmtAsms j
  | .computedGoto t => exprAsms t
  | .asm i outs ins => i.template :: (exprArrAsms outs ++ exprArrAsms ins)
  | _ => []

def stmtArrAsms : Array Stmt → List String
  | ⟨ss⟩ => stmtListAsms ss

def stmtListAsms : List Stmt → List String
  | [] => []
  | st :: ss => stmtAsms st ++ stmtListAsms ss
end

/-- The assembler templates of unit `P`: of its file-scope `asm`s and of
the `asm` statements of every function body, kept or not, those of
`sharedFunctions` included (another C name's inline definition of a
symbol, which GCC may emit, and its template with it, though no call
reaches it). -/
def asmTemplates (P : Program) : List String :=
  P.fileAsms.toList.map (·.template) ++
    (P.functions.toList ++ P.sharedFunctions.toList).flatMap fun f => match f.body with
      | some b => stmtAsms b.body
      | none => []

/-- A unit's body refers to `s` as its external identifier (not a
`static` of that unit with the same name, another entity, 6.2.2); the
bodies no call may use do not count (`liveUsedSyms`). -/
def Linked.usedExt (L : Linked) (s : String) : Bool :=
  L.units.any fun Q => (liveUsedSyms Q).contains s && declLinkage Q s == some .external

/-- A unit's typed initialiser refers to `s` as its external identifier. -/
def Linked.typedRefExt (L : Linked) (s : String) : Bool :=
  L.units.any fun Q => (liveTypedRefs Q).contains s && declLinkage Q s == some .external

/-- The link refers to the external symbol `s` in what GCC emits: a
unit's body (`usedExt`, not an inline-only body no call may use) or
typed initialiser (`typedRefExt`). -/
def Linked.liveExtRef (L : Linked) (s : String) : Bool :=
  L.usedExt s || L.typedRefExt s

/-- The unit `P` defines `t`, other than inline-only, as a function
(`fn`) or as an object: GCC refuses, unit by unit, an alias whose target
it does not define or is of the other kind. -/
def aliasDefIn (P : Program) (t : String) (fn : Bool) : Bool :=
  if fn then P.functions.toList.any fun h => h.symbol == t && (h.definition == .external || h.definition == .internal)
  else P.globals.toList.any fun h => emittedObj P h && h.symbol == t && h.status != .declaration

/-- A visibility other than the default. -/
def nonDefaultVis (a : SymbolAttrs) : Bool :=
  match a.visibility with
  | none | some .default => false
  | some _ => true

/-- The attributes of the entity of symbol `s` in `P` (the one
`declLinkage` finds). -/
def declAttrs (P : Program) (s : String) : Option SymbolAttrs :=
  -- Every object: a name lookup, as `declLinkage`; the callers ask about external symbols.
  match P.globals.toList.find? (·.symbol == s) with
  | some g => some g.attrs
  | none => (P.functions.toList.find? (·.symbol == s)).map (·.attrs)

/-- Unit `P` names two external objects that resolution makes one
object (an alias and its target, or two aliases of one target) only if
it declares each alias it names with the `alias` attribute, naming the
target resolution selects (a unit's weak `a` aliasing `u`, overridden by
another unit's strong `a` aliasing `t`, does not see that `a` is `t`;
GCC 11 at `-O2` keeps `a` and `t` distinct there). GCC's
documentation of the variable attribute: "in the absence of the
attribute GCC assumes that distinct declarations with external linkage
denote distinct objects. Using both the alias and the alias target to
access the same object is undefined in a translation unit without a
declaration of the alias with the attribute." (GCC 11 at `-O2` returns 3
for `a = 3; t = 2; return a;`.) The function attribute has no such
clause, and GCC 11 at `-O2` compares `&f == &g` at run time, so names
the unit declares as functions are not checked. -/
def Linked.aliasSeen (LE : LinkEnv) (L : Linked) (P : Program) : Bool :=
  -- Every object: a name lookup among the unit's declarations, as `declLinkage`; the
  -- references are already the live ones, and an external name is never a dead static.
  let refs := (liveUsedSyms P ++ liveTypedRefs P).filter fun s =>
    declLinkage P s == some .external && P.globals.toList.any (·.symbol == s)
  refs.all fun s => (L.aliasOf? LE s).isNone || (declAttrs P s).any (·.aliasOf == L.aliasOf? LE s) ||
    !(refs.any fun s' => s' != s && (L.aliasOf? LE s').getD s' == (L.aliasOf? LE s).getD s)

/-- Unit `P` (index `u`) defines the external symbol `t`, other than by
an alias and not as a dropped weak definition: an alias may target it.
A common definition counts, though GNU as refuses an alias of a common
symbol: the frontend refuses such a unit (`decl.alias-common`,
lean-c-frontend `docs/AST.md`), which units given to resolution are
assumed to have passed. -/
def Linked.aliasable (LE : LinkEnv) (L : Linked) (u : Nat) (P : Program) (t : String) : Prop :=
  -- Every object: external ones only.
  (∃ g ∈ P.globals.toList, g.linkage = .external ∧ g.symbol = t ∧ g.status ≠ .declaration ∧
    g.attrs.aliasOf = none ∧ L.dropped LE u t g.linkage g.attrs = false) ∨
  (∃ f ∈ P.functions.toList, f.linkage = .external ∧ f.symbol = t ∧ f.definition = .external ∧
    f.attrs.aliasOf = none ∧ L.dropped LE u t f.linkage f.attrs = false)

/-- The number of strong definitions of the external symbol `s`. -/
def Linked.strongCount (L : Linked) (s : String) : Nat :=
  (L.units.map fun P =>
    -- Every object: external ones only.
    (P.globals.toList.filter fun g => g.linkage == .external && g.symbol == s && g.status != .declaration &&
      !g.attrs.weak).length +
    (P.functions.toList.filter fun f => f.linkage == .external && f.symbol == s && f.definition == .external &&
      !f.attrs.weak).length).sum

/-- An alias `s` → `t` of unit `u` that resolution keeps is modelled: it
and its target have external linkage, the target is another symbol,
defined in the unit other than by an alias and kept (`aliasable`), and
not itself an alias; the alias is the only strong definition of `s`
(two would not link, and resolution would hide it); it is not `main`
(which startup finds by name, `MainDef`); and no unit that refers to the
alias has an identifier `t` of its own (internal or no linkage), which
the renamed references would otherwise denote. -/
def Linked.AliasOK (LE : LinkEnv) (L : Linked) (u : Nat) (P : Program) (s : String) (l : Linkage)
    (a : SymbolAttrs) : Prop :=
  ∀ t, a.aliasOf = some t → l = .external ∧ a.sectionName = none ∧
    (L.dropped LE u s l a = false →
      t ≠ s ∧ declLinkage P t = some .external ∧ L.aliasable LE u P t ∧ L.aliasOf? LE t = none ∧
        L.strongCount s ≤ 1 ∧ s ≠ "main" ∧
        ∀ Q ∈ L.units, declLinkage Q s = some .external →
          declLinkage Q t = some .external ∨ declLinkage Q t = none)

/-- C17 6.7.4p3: an inline definition `f` (body `b`) of a function with
external linkage refers to no identifier with internal linkage, and
defines no modifiable object with static storage duration: every
block-scope `static` of it (`ownedBy`, used or not) is `const`, and its
initialiser's addresses name no identifier with internal linkage. A
reference that the frontend erases (an operand of `sizeof`) is not seen
(docs/C-SEMANTICS.md, *Linkage attributes and inline definitions*). -/
def InlineRefsOK (P : Program) (f : String) (b : FunctionBody) : Prop :=
  -- Every object: a C constraint, which GCC checks whether or not it emits the body.
  (∀ s ∈ stmtRefs b.body, declLinkage P s ≠ some .internal ∧
    (declLinkage P s = some .none → ∃ g ∈ P.globals.toList, g.symbol = s ∧ constObj g.type = true)) ∧
  ∀ g ∈ P.globals.toList, ownedBy P f g = true → constObj g.type = true ∧
    ∀ i, g.init = some i → (∀ s off, DataItem.addr s off ∈ i.flat.toList → declLinkage P s ≠ some .internal) ∧
      ∀ e ∈ staticScalars i.typed, ∀ s ∈ exprRefs e, declLinkage P s ≠ some .internal

/-- A character GNU as keeps in a symbol as written. -/
def symChar (c : Char) : Bool := c.isAlphanum || c == '_' || c == '$' || c == '.'

/-- A character that may begin a symbol GCC's x86-64 output names
directly: a letter or `_` (GNU as reads `9f` as a local label
reference, `$f` as an immediate, and a leading `.` as above). -/
def symStart (c : Char) : Bool := c.isAlpha || c == '_'

/-- A symbol is spelt as the ELF symbol GNU as makes of it: it does not
begin with `.` (an assembler name such as `__asm__(".text")`: GNU as
predefines the section symbols `.text`, `.data`, `.bss` and keeps `.L`
names local, so such a symbol may collide with one the AST does not
show, which resolution could then erase), and it has only ASCII
letters, digits, `_`, `$` and `.` (`symChar`): GNU as reads
`__asm__("\"x\"")` and `__asm__("x ")` as the symbol `x`, which the
frontend keeps with the quotes or the space, so two spellings of one
ELF symbol would be two symbols of the AST. -/
def symSpellOK (s : String) : Bool :=
  match s.toList with
  | c :: cs => symStart c && cs.all symChar
  | [] => false

/-- A symbol of an entity of linkage `l` is spelt as GNU as names it
(`symSpellOK`), and has no `.` if the entity has linkage: the frontend
names a block-scope `static` `x.0` (no linkage), renaming it when an
assembler name `x.0` is taken, where GCC gives both the one symbol
`x.0`, so such an assembler name could be a symbol GCC merges with a
`static`. -/
def symLinkOK (l : Linkage) (s : String) : Bool :=
  symSpellOK s && (l == .none || !s.toList.contains '.')

/-- The symbols GNU ld defines when a reference leaves them undefined:
the default script's `PROVIDE` and `PROVIDE_HIDDEN` symbols, and
`__ehdr_start`. -/
def ldProvided : List String :=
  ["__ehdr_start", "__etext", "__executable_start", "__fini_array_end", "__fini_array_start",
    "__init_array_end", "__init_array_start", "__preinit_array_end", "__preinit_array_start",
    "__rela_iplt_end", "__rela_iplt_start", "__tdata_start", "_etext", "edata", "end", "etext"]

/-- The environment does not leave undefined a symbol GNU ld defines
that a unit refers to and none defines (`usedExt`, `anyDef`: ld does not
`PROVIDE` a symbol a unit defines; a declaration alone does not make ld
`PROVIDE` it). -/
def Linked.LdEnvOK (L : Linked) (LE : LinkEnv) : Prop :=
  ∀ s ∈ ldAssigned ++ ldProvided, L.usedExt s = true → L.anyDef s = false → LE.undefined s = false

/-- An external reference to `s` is to a definition the semantics has,
not to a boundary GNU ld makes: never for `ldAssigned` (ld's value
prevails); for an `ldProvided` name (`PROVIDE`), when a unit defines it
or the environment strongly does (`LinkEnv.overrides`), which ld uses
instead; for a section bound `__start_n` or `__stop_n`, also when it is
a bound of a section of the units (`boundSyms`, `boundRef`), since a
foreign object's section `n` would make ld define it at that object's
data. -/
def Linked.ldRefOK (L : Linked) (LE : LinkEnv) (s : String) : Bool :=
  if ldAssigned.contains s then false
  else if ldProvided.contains s then L.anyDef s || LE.overrides s
  else if "__start_".toList.isPrefixOf s.toList || "__stop_".toList.isPrefixOf s.toList then
    L.anyDef s || LE.overrides s || L.units.any fun Q => (boundSyms Q).contains s
  else true

/-- `s` is a block-scope `static` of an inline-only body GCC emits
nothing for in its unit (`deadStatic`), which resolution drops. -/
def Linked.deadSym (L : Linked) (s : Sym) : Bool :=
  match s.unit with
  | some u => (L.units[u]?).any fun P => P.globals.toList.any fun g =>
      deadStatic P g && symOf u g.symbol g.linkage == s
  | none => false

/-- Every external symbol unit `u` (`P`) gives a visibility other than
the default, and itself refers to (`liveUsedSyms`, its typed
initialisers), is defined by a unit (`ResolveOK.visDef`). -/
def Linked.visOK (L : Linked) (u : Nat) (P : Program) : Bool :=
  P.globals.toList.all (fun g => L.inertObj u P g || !nonDefaultVis g.attrs || g.linkage != .external ||
    !(liveUsedSyms P ++ liveTypedRefs P).contains g.symbol || L.anyDef g.symbol) &&
  P.functions.toList.all (fun f => L.inertFun u P f || !nonDefaultVis f.attrs || f.linkage != .external ||
    !(liveUsedSyms P ++ liveTypedRefs P).contains f.symbol || L.anyDef f.symbol)

/-- A name the compiler may call without the unit naming it, which a
section of that name would capture (GNU as binds a reference to `n` to
the section's local symbol `n`): a reserved identifier (C17 7.1.3:
`__` or `_` and an uppercase letter, the runtime's and libgcc's, as
`__stack_chk_fail`, `__udivti3`), or an identifier without an `_` after
its first character, the spelling of every library function GCC
synthesises calls to: the four it requires even freestanding
(`memcpy`, `memmove`, `memset`, `memcmp`), and those its builtin
folding introduces, which may be any function of the C library or the
maths library (`printf` to `puts`, `sprintf` to `strcpy`, `round` on a
`float` to `roundf`, `sin` and `cos` to `sincos`, and so on). A list of
them would miss one; the spelling rule does not, and leaves the user
sections of the `my_sec` kind (**model restriction**: a section `sec` or
`data1` is refused). -/
def compilerCalls (n : String) : Bool :=
  (match n.toList with
    | '_' :: '_' :: _ => true
    | '_' :: c :: _ => c.isUpper
    | _ => false) ||
  (cIdent n && !(n.toList.drop 1).contains '_')

/-- What resolution requires of the units, the environment and the
choice (docs/C-SEMANTICS.md, *Linkage attributes and inline definitions*,
*Refusals*). Units that fail it have no semantics. -/
structure Linked.ResolveOK (LE : LinkEnv) (L : Linked) (ch : LinkChoice) : Prop where
  /-- The environment does not both define and leave undefined a symbol. -/
  env : ∀ s, ¬ (LE.undefined s = true ∧ LE.overrides s = true)
  /-- No common symbol is weak (a conservative refusal of the merged
  AST: where GCC emits both `.comm c` and `.weak c`, GNU as refuses the
  pair, though GCC may omit `.weak c` when the weak name's reference is
  dead). The frontend's typed check refuses such an entry, so it
  arises only in an AST that has not passed that check, and resolution
  would then erase the attribute and keep the common. Nor has a common
  symbol
  a weak alternate name in its unit (`sharedGlobals`, whether or not a
  reference merges it: an inline definition's copy may make the
  reference, as with `inline int r(void) { return wc; }` called from
  another function of the unit, where GCC emits `.comm c` and `.weak c`
  again). Nor is a definition of a common symbol's name, in any unit,
  weak only by another name's `weak` (`GlobalVar.ownAttrs`): the frontend
  merges it when it counts a reference to that name, which GCC may drop
  (`if (0) return wc;`), emitting the definition strong, so that GNU ld
  would take its storage and initialiser where resolution drops it for
  the common. Every object: a block-scope `static` is never common. -/
  commonWeak : ∀ P ∈ L.units, ∀ g ∈ P.globals.toList, g.common = true → g.attrs.weak = false ∧
    (∀ g' ∈ P.sharedGlobals.toList, g'.symbol = g.symbol → g'.attrs.weak = false) ∧
    ∀ Q ∈ L.units, ∀ h ∈ Q.globals.toList, h.symbol = g.symbol → h.status ≠ .declaration →
      h.attrs.weak = true → (h.ownAttrs.getD h.attrs).weak = true
  /-- Sections only of the allowed names (`sectionOK`), and none for a
  thread-local object: GCC makes the named section a TLS section
  (flags `WAT`, refusing an ordinary object in it as a "section type
  conflict"), whose `__start_`/`__stop_` bounds delimit the
  initialisation image rather than any thread's instance (C11 6.2.4p4),
  a corner refused rather than modelled. -/
  objSection : ∀ P ∈ L.units, ∀ g ∈ P.globals.toList, emittedObj P g = true → g.status ≠ .declaration →
    ∀ n, g.attrs.sectionName = some n →
    g.threadLocal = false ∧ sectionOK false (constObj g.type) n = true
  funSection : ∀ P ∈ L.units, ∀ f ∈ P.functions.toList, f.definition ≠ .none → ∀ n, f.attrs.sectionName = some n →
    sectionOK true false n = true
  /-- No entity with linkage that has a block-scope declaration
  (`blockDecl`) has an alias or a section: GCC ignores `alias` on a
  block-scope `EXT` and rejects `section` there, but the frontend
  merges the attribute into the entity, and which declaration supplied
  it is not in the AST, so every such case is refused (**model
  restriction**; a block-scope `static`, of no linkage, may have a
  section; an inert declaration, `inertObj`, `inertFun`, takes no
  part). -/
  blockAttrs : ∀ (u : Nat) P, L.units[u]? = some P →
    -- Every object of linkage: a dead static has none.
    (∀ g ∈ P.globals.toList, L.inertObj u P g = false → g.linkage ≠ .none → blockDecl g.declLocs = true →
      g.attrs.aliasOf = none ∧ g.attrs.sectionName = none) ∧
    (∀ f ∈ P.functions.toList, L.inertFun u P f = false → blockDecl f.declLocs = true →
      f.attrs.aliasOf = none ∧ f.attrs.sectionName = none)
  /-- No entity of a unit has the name of one of its sections: GNU as
  makes a local symbol of each section's name, so a reference of the
  unit to an external `s` binds to the start of its section `s` (and a
  definition of `s` there does not assemble). Every entity of that
  symbol in the unit is refused, used or not (**model restriction**). -/
  sectionSyms : ∀ P ∈ L.units, ∀ n ∈ sectionNames P,
    (∀ g ∈ P.globals.toList, emittedObj P g = true → g.symbol ≠ n) ∧ ∀ f ∈ P.functions.toList, f.symbol ≠ n
  /-- One section of a unit holds one kind of entity (`sectionUses`):
  GCC refuses a section type conflict. -/
  sectionKinds : ∀ P ∈ L.units, ∀ x ∈ sectionUses P, ∀ y ∈ sectionUses P, x.1 = y.1 → x.2 = y.2
  /-- Aliases only as modelled (`AliasOK`). -/
  objAlias : ∀ (u : Nat) P, L.units[u]? = some P →
    -- Every object: `AliasOK` refuses an alias without external linkage, which GCC rejects, emitted or not.
    ∀ g ∈ P.globals.toList, L.AliasOK LE u P g.symbol g.linkage g.attrs
  funAlias : ∀ (u : Nat) P, L.units[u]? = some P → ∀ f ∈ P.functions.toList, L.AliasOK LE u P f.symbol f.linkage f.attrs
  /-- Every alias, kept or dropped, has a target its unit defines, of
  its own kind (`aliasDefIn`): GCC refuses the unit otherwise, before
  any link. -/
  aliasLocal : ∀ P ∈ L.units,
    -- Every object: an alias is external (`objAlias`), which a dead static is not.
    (∀ g ∈ P.globals.toList, ∀ t, g.attrs.aliasOf = some t → aliasDefIn P t false = true) ∧
    (∀ f ∈ P.functions.toList, ∀ t, f.attrs.aliasOf = some t → aliasDefIn P t true = true)
  /-- A kept function alias that some unit declares `_Noreturn` has a
  target its unit declares `_Noreturn` too. Resolution renames the
  alias's declarations to the target (`resolveFun`), so their
  `_Noreturn` would reach every call of the target (`Linked.NoreturnFn`),
  a direct one too, where GCC keeps the promise to calls through the
  alias: a return from the target called directly would be spuriously
  undefined (6.7.4p8 is about the function declared `_Noreturn`). -/
  aliasNoreturn : ∀ (u : Nat) P, L.units[u]? = some P → ∀ f ∈ P.functions.toList, ∀ t,
    f.attrs.aliasOf = some t → L.dropped LE u f.symbol f.linkage f.attrs = false →
    (L.units.any fun Q => Q.functions.toList.any fun g =>
      g.symbol == f.symbol && g.linkage == .external && g.noreturn) = true →
    (P.functions.toList.any fun g => g.symbol == t && g.noreturn) = true
  /-- The environment's definition does not meet a strong one of the
  units (two strong definitions do not link). -/
  envStrong : ∀ s, LE.overrides s = true → L.strongDef s = false
  /-- A symbol nothing defines that a unit uses is declared weak there
  (an undefined strong reference does not link); a use in the body of an
  inline-only definition no call may use does not count (`liveUsedSyms`:
  GCC emits nothing for it). -/
  weakRefs : ∀ (u : Nat) P, L.units[u]? = some P → ∀ s ∈ liveUsedSyms P ++ liveTypedRefs P, declLinkage P s = some .external →
    L.nullSym LE s = true → (declAttrs P s).map (·.weak) = some true
  /-- No reference to the bounds the linker makes for a section of the
  units (`__start_S`, `__stop_S`), whose addresses the semantics does
  not place. -/
  noBounds : ∀ P ∈ L.units, L.boundsFree LE P = true
  /-- Units with a non-empty assembler template (`asmTemplates`,
  file-scope or in a body) have nothing to resolve (`Linked.plain`): an
  `asm` block's text reaches the assembler, which may change a symbol's
  binding (`.weak f` makes a unit's ordinary `f` weak, so GNU ld keeps
  another unit's weak `f`), and may name a section's bounds
  (`__start_S`), neither of which the AST shows. The text cannot be
  searched (an assembler macro forms names from pieces, `.include` reads
  another file), so every such link is refused (**model
  restriction**), one with a common symbol among them, which the text
  may enlarge or define, included (`Linked.plain`). -/
  asmPlain : (L.units.any fun P => (asmTemplates P).any (· != "")) = true → L.plain = true
  /-- An external symbol with a visibility other than the default is
  defined by a unit (GCC ignores the visibility of an internal one): what a hidden or protected reference binds to depends on which
  component defines the symbol (an object file or a shared library),
  which `LinkEnv` does not say. Only a reference of the unit with the
  visibility counts: GCC emits no symbol for a hidden declaration its
  unit does not use, so another unit's default-visibility reference may
  bind to a shared library's definition. -/
  visDef : ∀ (u : Nat) P, L.units[u]? = some P → L.visOK u P = true
  /-- An external thread-local symbol that the link refers to in what
  GCC emits (in any unit, as its external identifier, `Linked.liveExtRef`:
  not in an inline-only body no call may use; its other
  declarations, used or not, are removed with it) is
  not null (`Linked.nullSym`): `&t` designates the evaluating thread's
  instance of `t` (C11 6.2.4p4, `Linked.resolveIn`), never a null
  pointer, and an undefined weak one is not null with GCC either (its
  address is the thread pointer plus an offset), so the null replacement
  would disagree with the executable. -/
  nullTls : ∀ P ∈ L.units,
    -- Every object: only external ones, which a dead static is not.
    ∀ g ∈ P.globals.toList, g.threadLocal = true → g.linkage = .external →
    L.liveExtRef g.symbol = true → L.nullSym LE g.symbol = false
  /-- An alias's target is not the symbol of a string literal of any
  unit (`.str.0` as an assembler name): resolution renames the alias's
  declarations in every unit to the target, and a unit's relocation to
  its own literal would then resolve to the target. -/
  aliasStrings : ∀ P ∈ L.units,
    -- Every object: aliases only, which a dead static is not (`objAlias`).
    (∀ g ∈ P.globals.toList, ∀ t, g.attrs.aliasOf = some t → ∀ Q ∈ L.units, ∀ d ∈ Q.strings.toList, d.symbol ≠ t) ∧
    (∀ f ∈ P.functions.toList, ∀ t, f.attrs.aliasOf = some t → ∀ Q ∈ L.units, ∀ d ∈ Q.strings.toList,
      d.symbol ≠ t)
  /-- A null symbol (`Linked.nullSym`) is in a static initialiser only
  with offset 0 (`&w`). With another offset the address would be
  pointer arithmetic on a null pointer (6.5.6p8), whose undefinedness
  the typed initialiser does not always reach. A block-scope `static`
  that GCC does not emit (`deadStatic`), which resolution drops, is not
  checked. -/
  nullItems : ∀ P ∈ L.units, ∀ g ∈ P.globals.toList, emittedObj P g = true → ∀ i, g.init = some i → ∀ s off,
    DataItem.addr s off ∈ i.flat.toList → declLinkage P s = some .external → L.nullSym LE s = true → off = 0
  /-- A scalar of a typed static initialiser that refers to a null
  symbol is `&w` itself, the decay of the weak function or array, or a
  pointer conversion of one of those (`nullInitOK`). Anything else
  (`(int *)&w + 0`) would be arithmetic on a null pointer, or an
  operation on it, whose undefinedness the typed initialiser does not
  always reach, while the flat form would boot with a null pointer. Not
  for a `deadStatic`, which resolution drops. -/
  nullTyped : ∀ (u : Nat) P, L.units[u]? = some P → ∀ g ∈ P.globals.toList, emittedObj P g = true →
    ∀ i, g.init = some i →
    ∀ e ∈ staticScalars i.typed, (exprRefs e).any (L.refMap LE ch u P).null = true →
      nullInitOK (L.refMap LE ch u P) e = true
  /-- No component of the environment refers to the bounds of a section
  of the units: it could reach the section's contents through them,
  which the semantics does not model. -/
  envBounds : ∀ Q ∈ L.units, ∀ n ∈ sectionNames Q, LE.bounds n = false
  /-- A reference of a typed initialiser that resolves in the units
  still resolves after resolution. `unitSyms` counts `usedSyms`, which
  a typed-only reference is not in, so the symbol could lose its block
  (its definitions dropped for the environment's, or its only other
  reference in a dropped weak body), and the typed initialiser could
  not be evaluated at startup. -/
  typedKept : ∀ (u : Nat) P', (L.resolveWith LE ch).units[u]? = some P' → ∀ s ∈ typedRefs P',
    L.resolve u s ≠ none → (L.resolveWith LE ch).resolve u s ≠ none
  /-- The external declarations of a symbol of the units that is no
  symbol after resolution (a null symbol, or one referred to only in
  dropped weak bodies) meet `Linked.WF`'s checks of one kind and
  compatible types (6.2.7p2; qualifiers compared as `Linked.WF.sameObjType`
  does, `Quals.cvr`, an aligned typedef's alignment no qualifier),
  through the units' composite tables, and
  of agreement on `_Thread_local` (C11 6.7.1p3, `Linked.WF.tlsAgree`;
  `ld` refuses a TLS reference against a non-TLS one):
  `Linked.WF` of the resolved link no longer makes them. -/
  goneKind : ∀ s, (⟨none, s⟩ ∈ L.syms ∨ L.funAliasDef s = true) → ⟨none, s⟩ ∉ (L.resolveWith LE ch).syms →
    L.objDecls ⟨none, s⟩ = [] ∨ L.funDecls ⟨none, s⟩ = []
  goneDecls : ∀ s, (⟨none, s⟩ ∈ L.syms ∨ L.funAliasDef s = true) → ⟨none, s⟩ ∉ (L.resolveWith LE ch).syms →
    (∀ d ∈ L.objDecls ⟨none, s⟩, ∀ d' ∈ L.objDecls ⟨none, s⟩,
      d.2.type.quals.cvr = d'.2.type.quals.cvr ∧ L.CompatTy d.1 d'.1 d.2.type.ty d'.2.type.ty ∧
        d.2.threadLocal = d'.2.threadLocal) ∧
    (∀ d ∈ L.funDecls ⟨none, s⟩, ∀ d' ∈ L.funDecls ⟨none, s⟩,
      L.CompatTy d.1 d'.1 (.function d.2.type) (.function d'.2.type))
  /-- A weak symbol has external linkage (GCC: "weak declaration must be
  public"; the frontend records `weak` on a block-scope `static`). -/
  weakExt : ∀ (u : Nat) P, L.units[u]? = some P →
    -- Every object: GCC rejects `weak` without linkage when it compiles the declaration.
    (∀ g ∈ P.globals.toList, L.inertObj u P g = false → g.attrs.weak = true → g.linkage = .external) ∧
    (∀ f ∈ P.functions.toList, L.inertFun u P f = false → f.attrs.weak = true → f.linkage = .external)
  /-- A symbol of the units with internal linkage is still a symbol
  after resolution, so `Linked.WF.localDef` checks it (C17 6.9p3): a
  dropped weak body's call of a `static` function that is never
  defined violates 6.9p3 (GCC 11 at `-O0` only warns and leaves `s`
  undefined, which GNU ld may bind to another unit's external `s`).
  A block-scope `static` of an inline-only body GCC emits nothing for
  is dropped on purpose (`Linked.deadSym`: only that body, which
  resolution drops too, can name it). -/
  localKept : ∀ s ∈ L.syms, s.unit.isSome → L.deadSym s = false → s ∈ (L.resolveWith LE ch).syms
  /-- An external symbol of the units is still a symbol after
  resolution, unless it is null or an alias (renamed to its target).
  Otherwise its definition, the environment's (overriding a weak one,
  or referred to only in a dropped weak body), would have no block
  (`InitBlock.fnEnv`, `objEnv`), and a foreign object's pointer to it
  (`p = f`, called as `p()` by a unit) would have none to point to.
  An inline-only body that nothing refers to is not a definition of the
  symbol (6.9p5 needs none for an unused function), so it does not count:
  the symbol has a unit's external definition, or a reference as an
  external identifier (`Linked.usedExt`: a unit's `static` of that name is
  another entity). -/
  extKept : ∀ s, (⟨none, s⟩ ∈ L.syms ∨ L.funAliasDef s = true) →
    (L.anyDef s = true ∨ L.usedExt s = true) → L.nullSym LE s = false → L.aliasOf? LE s = none →
    ⟨none, s⟩ ∈ (L.resolveWith LE ch).syms
  /-- No unit declares an inline-only definition's function `_Noreturn`
  (`inlineSameFn`): not the definition itself, no declaration of its
  external symbol, and no external declaration that resolution makes
  the same function. The copy is an alternative
  definition of that function (6.7.4p7) under a fresh internal symbol,
  which no `_Noreturn` declaration names, so a call of it that returns
  would resume the caller (`Step.retInternal`) where 6.7.4p8 makes the
  return undefined (`Step.retNoreturnUB` is reached only through a
  `_Noreturn` declaration of the function called). -/
  inlineNoreturn : ∀ P ∈ L.units, ∀ f ∈ P.functions.toList, f.definition = .inlineOnly →
    ∀ Q ∈ L.units, ∀ g ∈ Q.functions.toList, L.inlineSameFn LE f g = true → g.noreturn = false
  /-- An inline-only definition that its unit calls directly (only such a
  call may use the copy, `directlyCalled`) has an external
  definition in the units that prevails over the environment: the copy is
  an alternative to it (6.7.4p7), and the checks that a call of the
  external function makes of the environment's definition (its type,
  6.2.7p2, `ExtDefOK`; its contract, a `_Noreturn` one) would not be made
  of a call of the copy. -/
  inlineExt : ∀ (u : Nat) P, L.units[u]? = some P → ∀ f ∈ P.functions.toList, f.definition = .inlineOnly →
    inlineUsable P f.symbol = true → L.directlyCalled LE u P f.symbol = true →
    L.anyDef f.symbol = true ∧ LE.overrides f.symbol = false
  /-- A function definition declared `inline` is not weak: GCC ignores
  `weak` on an inline function ("inline function declared weak"); where
  it emits the function the symbol is strong, so resolution would drop a
  definition that the linker keeps, and accept a duplicate it rejects
  (an inline-only definition emits no symbol, weak or not). -/
  weakInline : ∀ (u : Nat) P, L.units[u]? = some P → ∀ f ∈ P.functions.toList, L.inertFun u P f = false →
    f.isInline = true → f.attrs.weak = false
  /-- A weak function definition that is dropped has a prototype and is
  not K&R: an old-style one would need its parameters checked against
  the prevailing definition's prototype (C17 6.7.6.3p15), which the
  declaration it becomes no longer meets (`Linked.WF.knrProto`). -/
  weakProto : ∀ (u : Nat) P, L.units[u]? = some P → ∀ f ∈ P.functions.toList, f.definition ≠ .none →
    L.dropped LE u f.symbol f.linkage f.attrs = true → f.type.prototyped = true ∧ ∀ b, f.body = some b → b.knr = false
  /-- An inline-only definition has no symbol attributes and keeps
  6.7.4p3 (`InlineRefsOK`). -/
  inlineAttrs : ∀ P ∈ L.units, ∀ f ∈ P.functions.toList, f.definition = .inlineOnly → f.attrs = {}
  /-- An inline-only definition has no assembler name that changes its
  symbol (`__asm__("g")` on `f`; one repeating the C name changes
  nothing): the frontend keys entries by symbol, so a direct call of
  another declaration of that symbol would look like a call of it. -/
  inlineAsm : ∀ P ∈ L.units, ∀ f ∈ P.functions.toList, f.definition = .inlineOnly → f.name = f.symbol
  inlineRefs : ∀ P ∈ L.units, ∀ f ∈ P.functions.toList, f.definition = .inlineOnly → ∀ b, f.body = some b →
    InlineRefsOK P f.symbol b
  /-- An inline-only definition has a prototype and is not K&R: an
  old-style one would need its parameters checked against the external
  definition's prototypes (C17 6.7.6.3p15), which its copy no longer
  meets (`Linked.WF.knrProto`). -/
  inlineProto : ∀ P ∈ L.units, ∀ f ∈ P.functions.toList, f.definition = .inlineOnly →
    f.type.prototyped = true ∧ ∀ b, f.body = some b → b.knr = false
  /-- The copies' names are fresh (no symbol of any unit), and two
  inline-only definitions of one unit have two copies. -/
  fresh : ∀ (u : Nat) P, L.units[u]? = some P → ∀ f ∈ P.functions.toList, f.definition = .inlineOnly →
    -- Every object: a fresh name avoids every entity, dropped or not.
    ∀ Q ∈ L.units, (∀ g ∈ Q.globals.toList, g.symbol ≠ ch.copy u f.symbol) ∧
      (∀ g ∈ Q.functions.toList, g.symbol ≠ ch.copy u f.symbol) ∧
      (∀ d ∈ Q.strings.toList, d.symbol ≠ ch.copy u f.symbol)
  copyInj : ∀ (u : Nat) P, L.units[u]? = some P → ∀ f ∈ P.functions.toList, ∀ f' ∈ P.functions.toList,
    f.definition = .inlineOnly → f'.definition = .inlineOnly → ch.copy u f.symbol = ch.copy u f'.symbol →
    f.symbol = f'.symbol
  /-- Every entity's symbol is spelt as GNU as names it (`symSpellOK`):
  not empty, beginning with a `symStart`, and of `symChar`s only
  (**model restriction**; units with nothing to resolve are as without
  attributes). -/
  symSpell : L.plain = false → ∀ P ∈ L.units,
    (∀ g ∈ P.globals.toList, emittedObj P g = true → symLinkOK g.linkage g.symbol = true) ∧
    ∀ f ∈ P.functions.toList, symLinkOK f.linkage f.symbol = true
  /-- No entity has a symbol GNU ld's script assigns over any definition
  (`ldAssigned`): ld would give `_end` its own value, so the unit's
  references to it would not bind to the unit's entity, nor an alias's to
  its target (**model restriction**; units with nothing to resolve are
  as without attributes). -/
  ldAssign : L.plain = false → ∀ P ∈ L.units,
    (∀ g ∈ P.globals.toList, emittedObj P g = true → ldAssigned.contains g.symbol = false) ∧
    ∀ f ∈ P.functions.toList, ldAssigned.contains f.symbol = false
  /-- The environment does not leave undefined a symbol GNU ld defines
  (`ldAssigned`, `ldProvided`) that a unit refers to (`usedExt`): a
  weak reference to `end` is not null. One nothing refers to may be
  absent, declared or not (GNU ld emits no `end` then). -/
  ldEnv : L.LdEnvOK LE
  /-- Every external declaration of a symbol GNU ld may define is of a
  definition the semantics has (`Linked.ldRefOK`): ld's own is a section
  boundary (a zero-size `NOTYPE` symbol), neither an object nor a
  function, which the environment's definitions do not model (**model
  restriction**; units with nothing to resolve are as without
  attributes). -/
  ldRefs : L.plain = false → ∀ P ∈ L.units,
    -- Every object: external ones only, which a dead static is not.
    (∀ g ∈ P.globals.toList, g.linkage = .external → L.ldRefOK LE g.symbol = true) ∧
    ∀ f ∈ P.functions.toList, f.linkage = .external → L.ldRefOK LE f.symbol = true
  /-- The typed initialiser of a dropped weak definition has only
  operations that cannot be undefined (`litInit`): resolution removes the
  definition, so `InitExprsOK` no longer checks it, where C17 6.6p9 makes
  `int *w __attribute__((weak)) = (a + 3) - 2;` for `static int a[2]`
  undefined whichever definition prevails (**model restriction**). -/
  droppedInit : ∀ (u : Nat) P, L.units[u]? = some P →
    -- Every object: a dropped weak definition is external, which a dead static is not.
    ∀ g ∈ P.globals.toList, g.status ≠ .declaration →
    L.dropped LE u g.symbol g.linkage g.attrs = true → ∀ i, g.init = some i →
      ∀ e ∈ staticScalars i.typed, litInit e = true
  /-- The typed initialiser of a block-scope `static` that GCC does not
  emit (`deadStatic`) has only operations that cannot be undefined
  (`litInit`), as `droppedInit` asks of a dropped weak definition: the
  object has static storage duration in C (6.2.4p3, initialised before
  startup, 5.1.2), so `(a + 3) - 2` for `int a[2]` (6.5.6p8), or `w + 1`
  for a null weak `w`, is undefined, while resolution removes the object
  before `InitExprsOK` sees it (**model restriction**: GCC links both). -/
  deadInit : ∀ P ∈ L.units, ∀ g ∈ P.globals.toList, deadStatic P g = true → ∀ i, g.init = some i →
    ∀ e ∈ staticScalars i.typed, litInit e = true
  /-- A unit naming an object alias and its target declares the alias
  with the attribute (`Linked.aliasSeen`). -/
  aliasSeen : ∀ P ∈ L.units, L.aliasSeen LE P = true
  /-- Every object alias, kept or dropped, agrees with its target in its
  unit on `_Thread_local`: GCC emits the alias with its target's symbol
  type (`STT_TLS` or not) whatever the alias's own declaration says, so
  a weak non-TLS alias of a thread-local `x` dropped for another unit's
  ordinary `int a = 2;` would not link (GNU ld refuses a TLS definition
  against a non-TLS one), while resolution would see two ordinary
  declarations of `a`. -/
  aliasTls : ∀ P ∈ L.units,
    -- Every object: an alias is external (`objAlias`), which a dead static is not.
    ∀ g ∈ P.globals.toList, ∀ t, g.attrs.aliasOf = some t →
      ∀ h ∈ P.globals.toList, h.symbol = t → h.threadLocal = g.threadLocal
  /-- No section of a unit has a name the compiler may call without the
  unit naming it (`compilerCalls`): GCC 11.5 at `-O0` turns
  `printf("hello\n")` into a call of `puts`, which GNU as binds to a
  section `puts` of the unit, so the call branches into data (a
  segmentation fault), while the semantics, which erases the attribute,
  calls `printf` (**model restriction**). -/
  sectionLib : ∀ P ∈ L.units, ∀ n ∈ sectionNames P, compilerCalls n = false

/-- **Symbol resolution**: `L'` is a resolution of `L` in the link
environment `LE`, for some choice of the inline-only definitions' uses
(C17 6.7.4p7 leaves it unspecified). Every choice `ResolveOK` admits is a
resolution, and the semantics has the behaviours of all of them; those
are not all the choices C17 allows: a `LinkChoice` fixes one choice per
call position for the whole execution, where 6.7.4p7 allows each
evaluation its own (docs/C-SEMANTICS.md, *Model choice*). -/
def Linked.Resolves (LE : LinkEnv) (L L' : Linked) : Prop :=
  ∃ ch, L.ResolveOK LE ch ∧ L' = L.resolveWith LE ch

/-! ### The semantics of units with linkage attributes -/

/-- The open semantics of units with linkage attributes: that of a
resolution, which the state carries. -/
def openLTSA (E : EnvSpec) : LTS (Linked × (State × List Event)) Event where
  step c l c' := c'.1 = c.1 ∧ (openLTS c.1 E).step c.2 l c'.2
  final c := (openLTS c.1 E).final c.2
  ub c := (openLTS c.1 E).ub c.2
  envBad c := (openLTS c.1 E).envBad c.2
  trap c := (openLTS c.1 E).trap c.2
  fault c := (openLTS c.1 E).fault c.2

/-- The initial states: those of the open semantics of a resolution. -/
def openInitA (LE : LinkEnv) (L : Linked) (c : Linked × (State × List Event)) : Prop :=
  L.Resolves LE c.1 ∧ openInit c.1 c.2

/-- The whole-program semantics of units with linkage attributes: that of
a resolution, which the state carries. -/
def closedLTSA (E : EnvSpec) : LTS (Linked × CState) Event where
  step c l c' := c'.1 = c.1 ∧ (closedLTS c.1 E).step c.2 l c'.2
  final c := (closedLTS c.1 E).final c.2
  ub c := (closedLTS c.1 E).ub c.2
  trap c := (closedLTS c.1 E).trap c.2
  fault c := (closedLTS c.1 E).fault c.2

/-- No unit declares `main` `inline` or `_Noreturn` (or GNU `noreturn`,
which the frontend records the same way): C17 6.7.4p4 forbids a function
specifier on `main` in a hosted environment. An inline-only `main` would
also leave startup to another unit's `main`. -/
def Linked.noInlineMain (L : Linked) : Bool :=
  L.units.all fun P => P.functions.toList.all fun f =>
    !((f.name == "main" && (f.isInline || f.noreturn)) ||
      (f.symbol == "main" && f.linkage == .external && f.name != "main"))

/-- A unit defines the external function `main` (by a body: an alias
does not count). -/
def Linked.mainDefined (L : Linked) : Bool :=
  L.units.any fun P => P.functions.toList.any fun f =>
    f.linkage == .external && f.symbol == "main" && f.definition == .external && f.body.isSome

/-- The initial states of the whole program: those of a resolution,
when the environment does not override `main` and a unit defines it (a
foreign `main`, prevailing over the units' weak one or the only one, as
a shared library's, would be the program's entry, which the closed
semantics, booting a unit's `main`, does not model). -/
def closedInitA (LE : LinkEnv) (L : Linked) (c : Linked × CState) : Prop :=
  LE.overrides "main" = false ∧ L.noInlineMain = true ∧ L.mainDefined = true ∧ L.Resolves LE c.1 ∧
    closedInit c.1 c.2

/-! ### Units without attributes -/

/-- A choice for units with no inline-only definitions. -/
def LinkChoice.none : LinkChoice := ⟨fun _ _ => "", fun _ _ => false⟩

theorem resolveOK_plain {L : Linked} (h : L.plain = true) : Linked.ResolveOK LinkEnv.plain L LinkChoice.none := by
  have h0 := h
  have hres : L.resolveWith LinkEnv.plain LinkChoice.none = L := by simp only [Linked.resolveWith, h0, ite_true]
  simp only [Linked.plain, List.all_eq_true, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  have h' : ∀ (u : Nat) P, L.units[u]? = some P →
      (∀ g ∈ P.globals.toList, (g.attrs = {} ∨ (L.inertObj u P g = true ∧ g.attrs.aliasOf.isNone = true)) ∧
        g.common = false) ∧
      (∀ f ∈ P.functions.toList, (f.attrs = {} ∨ (L.inertFun u P f = true ∧ f.attrs.aliasOf.isNone = true)) ∧
        f.definition ≠ .inlineOnly) :=
    fun u P hP => h (P, u) (List.mem_zipIdx_iff_getElem?.2 hP)
  have hidx : ∀ P ∈ L.units, ∃ u, L.units[u]? = some P := fun P hP => List.mem_iff_getElem?.1 hP
  have hg : ∀ P ∈ L.units, ∀ g ∈ P.globals.toList, (g.attrs = {} ∨ (g.status = .declaration ∧
      g.attrs.aliasOf.isNone = true)) ∧ g.common = false := by
    intro P hP g hg'
    obtain ⟨u, hu⟩ := hidx P hP
    obtain ⟨h1, h2⟩ := (h' u P hu).1 g hg'
    refine ⟨?_, h2⟩
    rcases h1 with h1 | ⟨hi, ha⟩
    · exact .inl h1
    · simp only [Linked.inertObj, Bool.and_eq_true, decide_eq_true_eq] at hi; exact .inr ⟨hi.1, ha⟩
  have hf : ∀ P ∈ L.units, ∀ f ∈ P.functions.toList, (f.attrs = {} ∨ (f.definition = .none ∧
      f.attrs.aliasOf.isNone = true)) ∧ f.definition ≠ .inlineOnly := by
    intro P hP f hf'
    obtain ⟨u, hu⟩ := hidx P hP
    obtain ⟨h1, h2⟩ := (h' u P hu).2 f hf'
    refine ⟨?_, h2⟩
    rcases h1 with h1 | ⟨hi, ha⟩
    · exact .inl h1
    · simp only [Linked.inertFun, Bool.and_eq_true, decide_eq_true_eq] at hi; exact .inr ⟨hi.1, ha⟩
  have hna : ∀ s, L.funAliasDef s = false := by
    intro s
    refine Bool.eq_false_iff.2 fun hc => ?_
    simp only [Linked.funAliasDef, List.any_eq_true, Bool.and_eq_true] at hc <;>
      obtain ⟨P, hP, f, hf', -, ha⟩ := hc <;>
      rcases (hf P hP f hf').1 with e | ⟨-, e⟩ <;>
      cases h : f.attrs.aliasOf <;> simp_all
  have hgd : ∀ P ∈ L.units, ∀ g ∈ P.globals.toList, g.status ≠ .declaration → g.attrs = {} := by
    intro P hP g hg' hd
    rcases (hg P hP g hg').1 with h | ⟨hi, -⟩
    · exact h
    · exact absurd hi hd
  have hfd : ∀ P ∈ L.units, ∀ f ∈ P.functions.toList, f.definition ≠ .none → f.attrs = {} := by
    intro P hP f hf' hd
    rcases (hf P hP f hf').1 with h | ⟨hi, -⟩
    · exact h
    · exact absurd hi hd
  have hgi : ∀ (u : Nat) P, L.units[u]? = some P → ∀ g ∈ P.globals.toList, L.inertObj u P g = false →
      g.attrs = {} := by
    intro u P hP g hg' hd
    rcases ((h' u P hP).1 g hg').1 with h | ⟨hi, -⟩
    · exact h
    · rw [hd] at hi; cases hi
  have hfi : ∀ (u : Nat) P, L.units[u]? = some P → ∀ f ∈ P.functions.toList, L.inertFun u P f = false →
      f.attrs = {} := by
    intro u P hP f hf' hd
    rcases ((h' u P hP).2 f hf').1 with h | ⟨hi, -⟩
    · exact h
    · rw [hd] at hi; cases hi
  have hga : ∀ P ∈ L.units, ∀ g ∈ P.globals.toList, g.attrs.aliasOf = none := by
    intro P hP g hg'
    rcases (hg P hP g hg').1 with h | ⟨-, h⟩
    · rw [h]
    · simpa using h
  have hfa : ∀ P ∈ L.units, ∀ f ∈ P.functions.toList, f.attrs.aliasOf = none := by
    intro P hP f hf'
    rcases (hf P hP f hf').1 with h | ⟨-, h⟩
    · rw [h]
    · simpa using h
  have hu : ∀ (u : Nat) P, L.units[u]? = some P → P ∈ L.units := fun _ _ hP => List.mem_of_getElem? hP
  have hsu : ∀ P ∈ L.units, sectionUses P = [] := by
    intro P hP
    simp only [sectionUses, List.append_eq_nil_iff, List.filterMap_eq_nil_iff]
    refine ⟨fun g hg' => ?_, fun f hf' => ?_⟩
    · by_cases hd : g.status = .declaration
      · simp [hd]
      · simp [hd, hgd P hP g hg' hd]
    · by_cases hd : f.definition = .none
      · simp [hd]
      · simp [hd, hfd P hP f hf' hd]
  constructor
  · intro s hs; exact Bool.false_ne_true hs.1
  · intro P hP g hg' hc; rw [(hg P hP g hg').2] at hc; cases hc
  · intro P hP g hg' _ hd n hn; rw [hgd P hP g hg' hd] at hn; cases hn
  · intro P hP f hf' hd n hn; rw [hfd P hP f hf' hd] at hn; cases hn
  · intro u P hP
    refine ⟨fun g hg' hi _ _ => ?_, fun f hf' hi _ => ?_⟩
    · rw [hgi u P hP g hg' hi] <;> first | exact ⟨rfl, rfl⟩ | rfl
    · rw [hfi u P hP f hf' hi] <;> first | exact ⟨rfl, rfl⟩ | rfl
  · intro P hP n hn; simp [sectionNames, hsu P hP] at hn
  · intro P hP x hx; rw [hsu P hP] at hx; cases hx
  · intro u P hP g hg' t ht; rw [hga P (hu u P hP) g hg'] at ht; cases ht
  · intro u P hP f hf' t ht; rw [hfa P (hu u P hP) f hf'] at ht; cases ht
  · intro P hP
    exact ⟨fun g hg' t ht => (by rw [hga P hP g hg'] at ht; cases ht),
      fun f hf' t ht => (by rw [hfa P hP f hf'] at ht; cases ht)⟩
  · intro u P hP f hf' t ht; rw [hfa P (hu u P hP) f hf'] at ht; cases ht
  · intro s hs; exact absurd hs Bool.false_ne_true
  · intro u P hP s _ _ hs; simp [Linked.nullSym, LinkEnv.plain] at hs
  · intro P _
    unfold Linked.boundsFree; rw [List.all_eq_true]; intro s _
    have hb : L.units.any (fun Q => (boundSyms Q).contains s) = false := by
      rw [List.any_eq_false]; intro Q hQ; simp [boundSyms, sectionNames, hsu Q hQ]
    simp only [Linked.boundRef, hb, Bool.and_false, Bool.not_false]
  · first | (intro _; exact h0) | trivial
  · intro u P hP
    unfold Linked.visOK; rw [Bool.and_eq_true, List.all_eq_true, List.all_eq_true]
    refine ⟨fun g hg' => ?_, fun f hf' => ?_⟩
    · cases hi : L.inertObj u P g
      · rw [hgi u P hP g hg' hi]; simp [nonDefaultVis]
      · simp
    · cases hi : L.inertFun u P f
      · rw [hfi u P hP f hf' hi]; simp [nonDefaultVis]
      · simp
  · intro P _ g _ _ _ _; simp [Linked.nullSym, LinkEnv.plain]
  · intro P hP
    refine ⟨fun g hg' t ht => ?_, fun f hf' t ht => ?_⟩
    · rcases (hg P hP g hg').1 with e | ⟨-, e⟩
      · rw [e] at ht; cases ht
      · rw [ht] at e; cases e
    · rcases (hf P hP f hf').1 with e | ⟨-, e⟩
      · rw [e] at ht; cases ht
      · rw [ht] at e; cases e
  · intro P _ g _ _ i _ s off _ _ hs; simp [Linked.nullSym, LinkEnv.plain] at hs
  · intro u P _ g _ _ i _ e _ hn
    simp [Linked.refMap, Linked.nullSym, LinkEnv.plain] at hn
  · intro Q hQ n hn; simp only [sectionNames, hsu Q hQ] at hn; cases hn
  · intro u P' _ s _ hr; first | (rw [hres]; exact hr) | trivial
  · intro s h1 h2; rw [hres] at h2
    rcases h1 with h1 | h1
    · exact absurd h1 h2
    · rw [hna s] at h1; cases h1
  · intro s h1 h2; rw [hres] at h2
    rcases h1 with h1 | h1
    · exact absurd h1 h2
    · rw [hna s] at h1; cases h1
  · intro u P hP
    exact ⟨fun g hg' hi hw => absurd hw (by rw [hgi u P hP g hg' hi]; decide),
      fun f hf' hi hw => absurd hw (by rw [hfi u P hP f hf' hi]; decide)⟩
  · intro s h1 _ _; first | (rw [hres]; exact h1) | trivial
  · intro s h1 _ _ _
    rcases h1 with h1 | h1
    · first | (rw [hres]; exact h1) | trivial
    · first | (rw [hna s] at h1; cases h1) | exact h1.elim
  · intro P hP f hf' hi; exact absurd hi (hf P hP f hf').2
  · intro u P hP f hf' hi; exact absurd hi (hf P (hu u P hP) f hf').2
  · intro u P hP f hf' hi _; first | (rw [hfi u P hP f hf' hi]) | (rw [hfd P (hu u P hP) f hf' hi]) | trivial
  · intro u P hP f hf' hd hdr
    simp [Linked.dropped, hfd P (hu u P hP) f hf' hd] at hdr
  · intro P hP f hf' hi; exact absurd hi (hf P hP f hf').2
  · intro P hP f hf' hi; exact absurd hi (hf P hP f hf').2
  · intro P hP f hf' hi; exact absurd hi (hf P hP f hf').2
  · intro P hP f hf' hi; exact absurd hi (hf P hP f hf').2
  · intro u P hP f hf' hi; exact absurd hi (hf P (hu u P hP) f hf').2
  · intro u P hP f hf' _ _ hi; exact absurd hi (hf P (hu u P hP) f hf').2
  · intro hn; rw [h0] at hn; cases hn
  · intro hn; rw [h0] at hn; cases hn
  · unfold Linked.LdEnvOK; intros; rfl
  · intro hn; rw [h0] at hn; cases hn
  · intro u P hP g hg' hd hdr
    simp [Linked.dropped, hgd P (hu u P hP) g hg' hd] at hdr
  · intro P hP g _ hd
    exfalso
    simp only [deadStatic, deadStaticIn, bodyDeadIn, List.any_eq_true, Bool.and_eq_true] at hd
    obtain ⟨f, hf', hb⟩ := hd
    have hi : (f.definition == .inlineOnly) = true := by first | exact hb.1.1 | exact hb.1
    exact (hf P hP f hf').2 (by revert hi; cases f.definition <;> decide)
  · intro P _
    have hao : ∀ s, L.aliasOf? LinkEnv.plain s = none := by
      intro s
      simp only [Linked.aliasOf?, List.findSome?_eq_none_iff]
      rintro ⟨P, u⟩ hm
      have hP : P ∈ L.units := List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.1 hm)
      have g1 : (P.globals.toList.findSome? fun g =>
          if g.linkage == .external && g.symbol == s && !L.dropped LinkEnv.plain u s g.linkage g.attrs then
            g.attrs.aliasOf
          else none) = none :=
        List.findSome?_eq_none_iff.2 fun g hg' => by simp [hga P hP g hg']
      have f1 : (P.functions.toList.findSome? fun f =>
          if f.linkage == .external && f.symbol == s && !L.dropped LinkEnv.plain u s f.linkage f.attrs then
            f.attrs.aliasOf
          else none) = none :=
        List.findSome?_eq_none_iff.2 fun f hf' => by simp [hfa P hP f hf']
      simp only [g1, f1]; rfl
    simp [Linked.aliasSeen, hao]
  · intro P hP g hg' t ht; rw [hga P hP g hg'] at ht; cases ht
  · intro P hP n hn; simp [sectionNames, hsu P hP] at hn

/-- **Units without attributes resolve to themselves**, and only to
themselves, in the environment that overrides and leaves undefined
nothing: the semantics of this file is the existing one for them. -/
theorem resolves_plain {L L' : Linked} (h : L.plain = true) : L.Resolves LinkEnv.plain L' ↔ L' = L := by
  constructor
  · rintro ⟨ch, -, rfl⟩; simp [Linked.resolveWith, h]
  · rintro rfl; exact ⟨.none, resolveOK_plain h, by simp [Linked.resolveWith, h]⟩

/-- The open semantics coincides with the existing one for units without
attributes: the initial states are those of `openInit L`, and the steps
from them those of `openLTS L` (`openLTSA` keeps the units). -/
theorem openInitA_plain {L : Linked} (h : L.plain = true) (c : Linked × (State × List Event)) :
    openInitA LinkEnv.plain L c ↔ c.1 = L ∧ openInit L c.2 := by
  unfold openInitA; rw [resolves_plain h]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1, h1 ▸ h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, h1 ▸ h2⟩

/-- The same for the whole-program semantics (`closedInit`, `closedLTS`),
except that there is no closed start here (`Linked.noInlineMain`) for
units declaring a function with the C name `main` `inline` or
`_Noreturn` (C17 6.7.4p4), or giving the external symbol `main` another
C name through an assembler name (`int entry(void) __asm__("main")`,
even without a specifier: a model restriction, since the frontend may
have merged a `_Noreturn` declaration into it), nor for units none of
which defines `main` with a body (`Linked.mainDefined`: a shared
library's `main` would be the entry), though `closedInit` has such
start states. The semantics without attributes checks none of these. -/
theorem closedInitA_plain {L : Linked} (h : L.plain = true) (c : Linked × CState) :
    closedInitA LinkEnv.plain L c ↔
      L.noInlineMain = true ∧ L.mainDefined = true ∧ c.1 = L ∧ closedInit L c.2 := by
  unfold closedInitA; rw [resolves_plain h]
  constructor
  · rintro ⟨-, hm, hd, h1, h2⟩; exact ⟨hm, hd, h1, h1 ▸ h2⟩
  · rintro ⟨hm, hd, h1, h2⟩; exact ⟨by first | rfl | trivial, hm, hd, h1, h1 ▸ h2⟩

end VerifiedCC.C
