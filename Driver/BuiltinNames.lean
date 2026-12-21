/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LeanCFrontend.Frontend

/-!
# GNU builtins' reserved names in the syntax tree

A GNU builtin's name (`__builtin_trap`, `__builtin_abs`) is reserved for
every use (C17 7.1.3p1), and declaring one gives programs on which GCC and
lean-c-frontend disagree:

* the pinned frontend calls a builtin by its spelling before ordinary
  lookup, so a call of a declared `__builtin_trap` (a local pointer to a
  function, say) is the builtin's trap, not a call of what the declaration
  denotes, where GCC calls the declared entity;
* GCC may bind a declared builtin to a library function (`__builtin_abs`
  to `abs`), which the frontend's folding of a static initialiser does not
  follow;
* the elaborated program loses some declarations before the slice sees
  them: `Slice.prune` removes unused definitions of system headers (and a
  shared name with its owner), and the frontend moves an object declared
  in an unevaluated operand (an unselected `_Generic` association, the
  operand of `__builtin_constant_p`) out of the program
  (`TypedSource.SourceOnly`).

So the driver refuses (`slice.builtin`) every unit whose syntax tree,
system headers included, declares such a name in any scope, before the
elaboration's result is checked or pruned (`declaredIn`): a declarator's
name (an object, function, parameter, typedef name or member, and a K&R
parameter's), an enumeration constant, an `__asm__` label, and a string
argument of an attribute that is a builtin's name, whole
(`alias("__builtin_abs")`), as an expression or a run of tokens. The
intake's own `Slice.checkBuiltinNames` checks the elaborated program, for
a unit given as an AST (a frozen compile); this is the check of the
source. A use of a builtin, undeclared, is no declaration: its call
is in the slice when the frontend and the slice support the builtin. Tags
and labels have name spaces of their own (C17 6.2.3p1), which neither
GCC's builtins nor the frontend's dispatch use.

The traversal matches every constructor of the syntax tree by name, with
no wildcard arm, so that a constructor the frontend adds fails the build
here rather than going unvisited. (`Syntax.TranslationUnit.nodes` visits
the nodes with a location but gives a declarator only as its kind, not
its name, so it cannot serve.)
-/

namespace Driver.BuiltinNames

open LeanCFrontend LeanCFrontend.Syntax

/-- Whether `s` is a GNU builtin's reserved name. -/
def builtinName (s : String) : Bool := s.startsWith "__builtin_"

/-- The text of a string literal, by code point. -/
def strText (s : StrLit) : String :=
  String.ofList (s.elems.toList.map fun
    | .unit v | .codePoint v => Char.ofNat v)

/-- A declared reserved name: where, the phrase for what gives it, and the
name. -/
abbrev Hit := SrcPos × String × String

abbrev Acc := Array Hit

def hitIf (acc : Acc) (l : Loc) (what n : String) : Acc :=
  if builtinName n then acc.push (l.pos, what, n) else acc

/-- A string argument of an attribute that is, whole, a GNU builtin's
reserved name (`alias("__builtin_abs")`), not text that begins with one
(`deprecated("__builtin_popcount is preferred")`). -/
def hitAttr (acc : Acc) (l : Loc) (s : String) : Acc :=
  if s.all (fun c => c.isAlphanum || c == '_') then hitIf acc l "the attribute argument" s else acc

/-- The text of a token of an attribute's arguments that is a string
literal. -/
def tokStr? : TokKind → Option String
  | .str s => some (strText s)
  | .ident _ | .kw _ | .int _ | .float _ | .char _ | .punct _ | .pragma _ | .eof => none

/-- The tokens of an attribute's arguments: each run of adjacent string
literals, concatenated (C17 6.4.5p5), checked as one argument. -/
def cToks (l : Loc) (acc : Acc) (ts : Array TokKind) : Acc :=
  let flush (acc : Acc) : Option String → Acc
    | some r => hitAttr acc l r
    | none => acc
  let (acc, run) := ts.foldl (init := (acc, (none : Option String))) fun (acc, run) t =>
    match tokStr? t with
    | some s => (acc, some (run.getD "" ++ s))
    | none => (flush acc run, none)
  flush acc run

mutual

/-- An expression. With `attr`, the location of the attribute it is an
argument of: a string literal there is checked as one. -/
partial def cExpr (acc : Acc) (e : Expr) (attr : Option Loc := none) : Acc :=
  match e with
  | .string _ s => match attr with
    | some l => hitAttr acc l (strText s)
    | none => acc
  | .ident .. | .int .. | .float .. | .char .. | .bool .. | .nullptr _ | .labelAddr .. => acc
  -- Transparent (C17 6.5.1p5): an attribute's string argument still.
  | .paren _ e | .extension _ e => cExpr acc e attr
  | .postInc _ e | .postDec _ e | .unary _ _ e | .sizeofExpr _ e
  | .alignofExpr _ e | .realImag _ _ e | .member _ e _ | .arrow _ e _ =>
    cExpr acc e
  | .generic _ c as => as.foldl cGenericAssoc (cExpr acc c)
  | .stmtExpr _ b => cStmt acc b
  | .index _ a i => cExpr (cExpr acc a) i
  | .call _ f as => as.foldl (cExpr · ·) (cExpr acc f)
  | .compoundLit _ t is _ => is.foldl cInitItem (cTypeName acc t)
  | .sizeofType _ t | .alignofType _ _ t => cTypeName acc t
  | .cast _ t e => cExpr (cTypeName acc t) e
  | .binary _ _ a b | .assign _ _ a b | .comma _ a b => cExpr (cExpr acc a) b
  | .cond _ c t e => cExpr (cExpr (cExpr acc c) t) e
  | .vaArg _ ap t => cTypeName (cExpr acc ap) t
  | .offsetof _ t ds => ds.foldl cDesignator (cTypeName acc t)
  | .typesCompatible _ a b => cTypeName (cTypeName acc a) b

partial def cGenericAssoc (acc : Acc) : GenericAssoc → Acc
  | .mk _ (some t) e => cExpr (cTypeName acc t) e
  | .mk _ none e => cExpr acc e

partial def cDesignator (acc : Acc) : Designator → Acc
  | .field .. => acc
  | .index _ e => cExpr acc e
  | .range _ lo hi => cExpr (cExpr acc lo) hi

partial def cInitItem (acc : Acc) : InitItem → Acc
  | .mk ds i => cInitializer (ds.foldl cDesignator acc) i

partial def cInitializer (acc : Acc) : Initializer → Acc
  | .expr e => cExpr acc e
  | .list _ is => is.foldl cInitItem acc

/-- An attribute: a string argument naming a builtin (`alias`), as an
expression or among its tokens, and its expressions. -/
partial def cAttribute (acc : Acc) : Attribute → Acc
  | .mk l _ _ (.exprs es) _ => es.foldl (fun acc e => cExpr acc e (some l)) acc
  | .mk l _ _ (.tokens ts) _ => cToks l acc ts
  | .mk _ _ _ .none _ => acc

partial def cTypeSpec (acc : Acc) : TypeSpec → Acc
  | .base .. | .typedefName .. => acc
  | .struct _ s => cStructSpec acc s
  | .enum _ s => cEnumSpec acc s
  | .typeofExpr _ _ _ e => cExpr acc e
  | .typeofType _ _ _ t | .atomic _ t => cTypeName acc t

partial def cDeclSpec (acc : Acc) : DeclSpec → Acc
  | .storage .. | .qual .. | .func .. => acc
  | .type t => cTypeSpec acc t
  | .attr a => cAttribute acc a
  | .alignasType _ t => cTypeName acc t
  | .alignasExpr _ e => cExpr acc e

partial def cStructSpec (acc : Acc) : StructSpec → Acc
  | .mk _ as _ (some ms) tr _ => tr.foldl cAttribute (ms.foldl cStructMember (as.foldl cAttribute acc))
  | .mk _ as _ none tr _ => tr.foldl cAttribute (as.foldl cAttribute acc)

partial def cStructMember (acc : Acc) : StructMember → Acc
  | .field _ ss ds => ds.foldl cStructDeclarator (ss.foldl cDeclSpec acc)
  | .staticAssert _ c _ => cExpr acc c
  | .pragma .. => acc

partial def cOptExpr (acc : Acc) : Option Expr → Acc
  | some e => cExpr acc e
  | none => acc

partial def cStructDeclarator (acc : Acc) : StructDeclarator → Acc
  | .mk _ (some d) w as => as.foldl cAttribute (cOptExpr (cDeclarator acc d) w)
  | .mk _ none w as => as.foldl cAttribute (cOptExpr acc w)

partial def cOptTypeName (acc : Acc) : Option TypeName → Acc
  | some t => cTypeName acc t
  | none => acc

partial def cEnumSpec (acc : Acc) : EnumSpec → Acc
  | .mk as _ u (some es) tr _ =>
    tr.foldl cAttribute (es.foldl cEnumerator (cOptTypeName (as.foldl cAttribute acc) u))
  | .mk as _ u none tr _ => tr.foldl cAttribute (cOptTypeName (as.foldl cAttribute acc) u)

partial def cEnumerator (acc : Acc) : Enumerator → Acc
  | .mk l n as v => cOptExpr (as.foldl cAttribute (hitIf acc l "a declaration of the enumeration constant" n)) v

partial def cPointer (acc : Acc) : Pointer → Acc
  | .mk _ _ as => as.foldl cAttribute acc

partial def cDeclarator (acc : Acc) : Declarator → Acc
  | .mk ps d => cDirectDecl (ps.foldl cPointer acc) d

partial def cArraySize (acc : Acc) : ArraySize → Acc
  | .none | .star => acc
  | .expr e => cExpr acc e

partial def cParams (acc : Acc) : Params → Acc
  | .prototype ps _ => ps.foldl cParamDecl acc
  | .identList ns => ns.foldl (fun acc (l, n) => hitIf acc l "a declaration of" n) acc
  | .empty => acc

/-- A declarator's name: `declaredIn`'s identifiers. -/
partial def cDirectDecl (acc : Acc) : DirectDecl → Acc
  | .name l n as => as.foldl cAttribute (hitIf acc l "a declaration of" n)
  | .abstract => acc
  | .paren _ as d => cDeclarator (as.foldl cAttribute acc) d
  | .array _ d _ _ sz as => as.foldl cAttribute (cArraySize (cDirectDecl acc d) sz)
  | .func _ d ps as => as.foldl cAttribute (cParams (cDirectDecl acc d) ps)

partial def cParamDecl (acc : Acc) : ParamDecl → Acc
  | .mk _ ss d as => as.foldl cAttribute (cDeclarator (ss.foldl cDeclSpec acc) d)

partial def cTypeName (acc : Acc) : TypeName → Acc
  | .mk _ ss d => cDeclarator (ss.foldl cDeclSpec acc) d

partial def cOptInitializer (acc : Acc) : Option Initializer → Acc
  | some i => cInitializer acc i
  | none => acc

partial def cInitDeclarator (acc : Acc) : InitDeclarator → Acc
  | .mk l lead d (some s) as i =>
    cOptInitializer (as.foldl cAttribute (cDeclarator (hitIf (lead.foldl cAttribute acc) l "the __asm__ label" (strText s)) d)) i
  | .mk _ lead d none as i =>
    cOptInitializer (as.foldl cAttribute (cDeclarator (lead.foldl cAttribute acc) d)) i

partial def cDeclaration (acc : Acc) : Declaration → Acc
  | .mk _ ss is => is.foldl cInitDeclarator (ss.foldl cDeclSpec acc)
  | .staticAssert _ c _ => cExpr acc c

partial def cAsmOperand (acc : Acc) : AsmOperand → Acc
  | .mk _ _ _ e => cExpr acc e

partial def cAsmStmt (acc : Acc) : AsmStmt → Acc
  | .mk _ _ _ _ outs ins _ _ => ins.foldl cAsmOperand (outs.foldl cAsmOperand acc)

partial def cForInit (acc : Acc) : ForInit → Acc
  | .none => acc
  | .expr e => cExpr acc e
  | .decl d => cDeclaration acc d

partial def cBlockItem (acc : Acc) : BlockItem → Acc
  | .decl d => cDeclaration acc d
  | .stmt s => cStmt acc s

partial def cOptStmt (acc : Acc) : Option Stmt → Acc
  | some s => cStmt acc s
  | none => acc

partial def cStmt (acc : Acc) : Stmt → Acc
  | .labeled _ _ as s => cStmt (as.foldl cAttribute acc) s
  | .case _ e s => cStmt (cExpr acc e) s
  | .caseRange _ lo hi s => cStmt (cExpr (cExpr acc lo) hi) s
  | .default _ s | .withPragma _ _ s => cStmt acc s
  | .compound _ is => is.foldl cBlockItem acc
  | .expr _ as e => cOptExpr (as.foldl cAttribute acc) e
  | .if _ c t e => cOptStmt (cStmt (cExpr acc c) t) e
  | .switch _ e b | .while _ e b => cStmt (cExpr acc e) b
  | .doWhile _ b c => cExpr (cStmt acc b) c
  | .for _ i c st b => cStmt (cOptExpr (cOptExpr (cForInit acc i) c) st) b
  | .return _ e => cOptExpr acc e
  | .asm a => cAsmStmt acc a
  | .computedGoto _ e => cExpr acc e
  | .goto .. | .continue _ | .break _ | .pragma .. => acc

end

def cExternalDecl (acc : Acc) : ExternalDecl → Acc
  | .decl d => cDeclaration acc d
  | .func f => cStmt (f.krDecls.foldl cDeclaration (cDeclarator (f.specs.foldl cDeclSpec acc) f.decl)) f.body
  | .asm .. | .pragma .. | .empty _ => acc

/-- Every reserved builtin name the unit's syntax tree declares, in
pre-order (*GNU builtins' reserved names in the syntax tree*). -/
def declaredIn (tu : TranslationUnit) : Acc :=
  tu.decls.foldl cExternalDecl #[]

end Driver.BuiltinNames
