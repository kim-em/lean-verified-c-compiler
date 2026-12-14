/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import CFrontend.Frontend

/-!
# Remainders folded by the frontend

C17 6.5.5p6: when the quotient `a / b` is not representable, the
behaviour of both `a / b` and `a % b` is undefined, so `INT_MIN % -1` is
undefined although its mathematical value, 0, is representable. The
pinned lean-c-frontend folds the constant expressions it must evaluate
(array bounds, static initialisers, enumerators, `case` labels, the
operands of `sizeof`, ...) with `ConstEval.foldIntArith`, which checks
the remainder's range but not the quotient's: `1 + (LLONG_MIN % -1L)`
folds to `1` with no `const.overflow` warning, and the elaborated
program, where only the folded constant is left, no longer shows the
undefined behaviour to the semantics (issue #48: `long a[1 + ((-9223372036854775807L - 1L) % -1L)];`
was accepted as a one-element array).

Every other undefined operation of the fold is reported (an overflow by
`const.overflow`, which the driver refuses; a division by zero and an
invalid shift count by an error), so the remainder is the one hole.
Until the frontend checks it, the driver refuses every `%` operator
that the elaborated program does not keep (`foldedRems`): a `%` token of
the unit outside the system headers whose position is that of no
remainder node (`.arith .rem`) of an elaborated function body. The
frontend gives an arithmetic node the position of its operator token
(the parser's `binary`, the elaborator's `arithmetic`), so a remainder
that is evaluated at run time, where the semantics sees it, is matched,
and one folded at translation time is not. This also refuses a
remainder that is never evaluated (`sizeof (x % y)`), and a folded one
whose value is defined (`int a[10 % 3];`): a restriction, not a
semantic rule (docs/C-SEMANTICS.md, *Known restrictions*).

A `%` written in a system header and left there is not looked at, as for
`const.overflow`, whose warnings the frontend drops there. The token's
system-header flag alone does not say that: GCC also marks with flag 3
(`# 2 "m.c" 3`) the tokens of a system-header macro expanded into a
user file (PR #53, review 1: `int a[N];` with `N` defined in a system
header as `1 + ((-2147483647 - 1) % -1)`). So a `%` is exempt only when
its presumed file is a system header itself (`sysFiles`): a file that
some line marker enters or returns to (flag 1 or 2) with flag 3. A user
file is never entered with flag 3 (unless the user puts it on a system
include path), so every `%` expanded into user code is checked, wherever
its macro was defined. A user header marked `#pragma GCC system_header`
is entered without flag 3, so its own `%` tokens are checked too (a
restriction).
-/

namespace Driver.FoldedRem

open CFrontend CFrontend.Ast

mutual
/-- The positions of the remainder nodes of an expression. -/
def exprRems : Ast.Expr → List SrcPos
  | .mk n _ _ loc => match n with
    | .arith .rem _ a b => loc :: (exprRems a ++ exprRems b)
    | n => nodeRems n

def nodeRems : ExprNode → List SrcPos
  | .var _ | .intConst _ | .floatConst _ | .stringLit _ => []
  | .conv _ e | .unary _ _ e | .logNot e | .deref e | .addrOf e | .member e _ _ | .bitField e _ _
  | .incDec _ _ e _ _ | .ptrIncDec _ _ e _ | .vaArg e => exprRems e
  | .arith _ _ a b | .cmp _ _ a b | .ptrAdd a b _ _ | .ptrDiff a b _ | .logAnd a b | .logOr a b
  | .comma a b | .assign a b | .compoundAssign _ _ a b _ _ _ | .ptrCompoundAssign a b _ _ =>
      exprRems a ++ exprRems b
  | .cond c t e => exprRems c ++ exprRems t ++ exprRems e
  | .call f args _ => exprRems f ++ exprArrRems args
  | .builtin _ args => exprArrRems args
  | .compoundLit _ steps => stepArrRems steps
  | .stmtExpr _ body v => stmtArrRems body ++ optRems v

def exprArrRems : Array Ast.Expr → List SrcPos
  | ⟨es⟩ => exprListRems es

def exprListRems : List Ast.Expr → List SrcPos
  | [] => []
  | e :: es => exprRems e ++ exprListRems es

def optRems : Option Ast.Expr → List SrcPos
  | none => []
  | some e => exprRems e

def stepArrRems : Array InitStep → List SrcPos
  | ⟨st⟩ => stepListRems st

def stepListRems : List InitStep → List SrcPos
  | [] => []
  | .store _ e :: st => exprRems e ++ stepListRems st
  | _ :: st => stepListRems st

def stmtRems : Stmt → List SrcPos
  | .expr e => exprRems e
  | .init _ steps => stepArrRems steps
  | .block _ body => stmtArrRems body
  | .ite c t e => exprRems c ++ stmtRems t ++ stmtRems e
  | .while c b | .switch c b => exprRems c ++ stmtRems b
  | .doWhile b c => stmtRems b ++ exprRems c
  | .for c st b => optRems c ++ optRems st ++ stmtRems b
  | .case _ _ b | .default b | .label _ b => stmtRems b
  | .ret e => optRems e
  | .goto _ | .break | .continue | .null => []

def stmtArrRems : Array Stmt → List SrcPos
  | ⟨ss⟩ => stmtListRems ss

def stmtListRems : List Stmt → List SrcPos
  | [] => []
  | st :: ss => stmtRems st ++ stmtListRems ss
end

/-- The positions of the remainder nodes of every function body of `p`. -/
def programRems (p : Program) : Std.HashSet SrcPos :=
  p.functions.foldl (fun acc f => match f.body with
    | some b => (stmtRems b.body).foldl (·.insert ·) acc
    | none => acc) {}

/-- The flags of a line marker `# N "file" flags` (the words after the
file name's closing quote), or `none` for any other line. -/
def markerFlags (l : String) : Option (List String) :=
  match l.toList with
  | '#' :: rest =>
    match rest.dropWhile (fun c => c == ' ' || c == '\t') with
    | c :: _ =>
      if c.isDigit then
        match l.splitOn "\"" with
        | _ :: _ :: q :: qs => some (((q :: qs).getLastD "").splitOn " " |>.filter (· ≠ ""))
        | _ => none
      else none
    | [] => none
  | _ => none

/-- A line marker that enters (flag 1) or returns to (flag 2) a file the
preprocessor flags as a system header (flag 3). -/
def entersSysHeader (l : String) : Bool :=
  match markerFlags l with
  | some fs => fs.contains "3" && (fs.contains "1" || fs.contains "2")
  | none => false

/-- The system headers of the preprocessed `text`: the presumed files of
the line markers that enter or return to a system header. The names are
the lexer's (its unescaping of the marker's file name): each such marker
is lexed again followed by one token, whose presumed file is the
marker's. -/
def sysFiles (d : Dialect) (file text : String) : Std.HashSet String :=
  let marks := (text.splitOn "\n").filter entersSysHeader
  let derived := String.intercalate "\n" (marks.flatMap fun l => [l, "x"])
  (Syntax.lex d file derived).1.foldl (fun acc t =>
    if t.kind == .ident "x" then acc.insert t.pos.file else acc) {}

/-- The `%` tokens of `toks` that are no remainder node of `p`
(remainders the frontend folded, or dropped), but for those of a system
header `sys` (a token flagged as in a system header whose presumed file
is one; not one expanded from a system header's macro into user code). -/
def foldedRems (toks : Array Syntax.Token) (sys : Std.HashSet String) (p : Program) : List SrcPos :=
  let kept := programRems p
  toks.toList.filterMap fun t =>
    if t.kind == .punct .percent && !(t.sysHeader && sys.contains t.pos.file) && !kept.contains t.pos
    then some t.pos else none

/-- `foldedRems` of the tokens of the preprocessed `text` of `file` (as
the frontend lexes it, `Syntax.parseTextFull`), elaborated as `p`. -/
def foldedRemsIn (d : Dialect) (file text : String) (p : Program) : List SrcPos :=
  foldedRems (Syntax.lex d file text).1 (sysFiles d file text) p

end Driver.FoldedRem
