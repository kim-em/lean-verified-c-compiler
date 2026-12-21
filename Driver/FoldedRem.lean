/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LeanCFrontend.Frontend

/-!
# Remainders folded by the frontend

C17 6.5.5p6: when the quotient `a / b` is not representable, the
behaviour of both `a / b` and `a % b` is undefined, so `INT_MIN % -1` is
undefined although its mathematical value, 0, is representable. The
lean-c-frontend this repository first pinned folded the constant
expressions it must evaluate (array bounds, static initialisers,
enumerators, `case` labels, ...) with a check of the remainder's range
but not the quotient's: `1 + (LLONG_MIN % -1L)` folded to `1` with no
warning (issue #48: `long a[1 + ((-9223372036854775807L - 1L) % -1L)];`
was accepted as a one-element array). The pinned frontend now reports
that quotient's overflow (`decl.array-size-overflow` in an array bound,
`const.overflow` elsewhere, which the driver refuses), but the driver
keeps refusing every folded remainder: the check below does not depend
on how complete the frontend's fold checks are. An ordinary operand
expression of `sizeof` is another case: it is not evaluated (C17
6.5.3.4p2, except for a variable length array, which is outside the
slice), so the frontend neither folds nor keeps it, and only its type is
used; a remainder there is discarded, not folded (issue #62). A constant
expression nested in the operand is still folded where C requires one:
an array bound in a type the operand names (in
`sizeof *(int (*)[1 + 4 % 3])0` the dereference is not evaluated, but
`4 % 3` is folded for the bound), or the initialiser of a compound
literal at file scope (`sizeof (int){4 % 3}`, C17 6.5.2.5p3; issue #54).

Every other undefined operation of the fold is reported (an overflow by
`const.overflow`, which the driver refuses; a division by zero and an
invalid shift count by an error). The driver refuses every `%` and `%=`
operator that the elaborated program does not evaluate at run time
(`foldedRems`): a `%` or `%=` token anywhere in the preprocessed unit,
system headers included, whose position is that of no remainder node
(`.arith .rem`, `.compoundAssign .rem`) of an elaborated function body.
The frontend gives such a node the position of its operator token (the
parser's `binary`, the elaborator's `arithmetic`), so a remainder that
is evaluated at run time, where the semantics sees it, is matched; one
folded at translation time (an array bound, a static initialiser, an
enumerator, a `case` label) is not, nor one in an operand that is never
evaluated (`sizeof (x % y)`, C17 6.5.3.4p2), which is discarded rather
than evaluated. The check refuses both kinds, also when the value is
defined (`int a[10 % 3];`, `sizeof (1 % 0)`): a restriction, not a
semantic rule (docs/C-SEMANTICS.md, *Restrictions of the supported
domain*).

There is no exemption for system headers (PR #53, reviews 1 and 2: the
preprocessor's system-header flags also mark a system macro expanded into
user code, and a return from a nested include into a user header marked
`#pragma GCC system_header`). No `%` token is in the preprocessed glibc
headers the slice includes (`stdio.h`, `stdlib.h`, `string.h`,
`limits.h`, `stdint.h`, `stddef.h`, `stdbool.h`, `inttypes.h`,
`ctype.h`, `errno.h`, `assert.h`, with GCC 11), so this refuses no unit
for its headers' sake.
-/

namespace Driver.FoldedRem

open LeanCFrontend LeanCFrontend.Ast

mutual
/-- The positions of the remainder nodes of an expression. -/
def exprRems : Ast.Expr → List SrcPos
  | .mk n _ _ loc => match n with
    | .arith .rem _ a b _ => loc :: (exprRems a ++ exprRems b)
    | .compoundAssign .rem _ a b _ _ _ _ => loc :: (exprRems a ++ exprRems b)
    | n => nodeRems n

def nodeRems : ExprNode → List SrcPos
  | .var _ | .intConst _ | .floatConst _ | .complexConst .. | .stringLit _ | .sizeofType ..
  | .alignofType .. | .atomicFence _ | .atomicSignalFence _ | .labelAddr .. => []
  | .vlaSizeof _ e | .conv _ e _ _ _ | .unary _ _ e | .logNot e | .deref e _ | .addrOf e | .member e _ _
  | .bitField e _ _ | .complexPart _ e | .incDec _ _ e _ _ _ | .ptrIncDec _ _ e _ | .vaArg e
  | .atomicLoad e _ _ => exprRems e
  | .arith _ _ a b _ | .cmp _ _ a b _ | .ptrAdd a b _ _ | .ptrDiff a b _ | .logAnd a b | .logOr a b
  | .comma a b | .assign a b | .compoundAssign _ _ a b _ _ _ _ | .ptrCompoundAssign a b _ _
  | .intPtrAddAssign a b _ _ | .atomicStore a b _ _ | .atomicExchange a b _ _ | .atomicRMW _ a b _ _
  | .vlaBoundExpr _ a b | .vmPtrIncDec _ _ a b =>
      exprRems a ++ exprRems b
  | .cond a b c | .vmPtrAdd a b c _ | .vmPtrDiff a b c | .atomicCompareExchange a b c _ _ _ _ _
  | .vmPtrCompoundAssign a b c _ =>
      exprRems a ++ exprRems b ++ exprRems c
  | .call f args _ _ => exprRems f ++ exprArrRems args
  | .builtin _ args _ _ => exprArrRems args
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
  | .for c st b _ => optRems c ++ optRems st ++ stmtRems b
  | .case _ _ b | .default b | .label _ b => stmtRems b
  | .ret e => optRems e
  | .vlaBound _ e | .vlaAlloc _ e _ | .computedGoto e => exprRems e
  | .vlaExit _ j => stmtRems j
  | .asm _ outs ins => exprArrRems outs ++ exprArrRems ins
  | .goto _ | .break | .continue | .null | .vlaFree _ | .vmDecl _ | .vmStatic .. | .pragma _ => []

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

/-- The `%` and `%=` tokens of `toks` (system headers included) that are
no remainder node of `p`: remainders the frontend folded, or discarded. -/
def foldedRems (toks : Array Syntax.Token) (p : Program) : List SrcPos :=
  let kept := programRems p
  toks.toList.filterMap fun t =>
    if (t.kind == .punct .percent || t.kind == .punct .modAssign) && !kept.contains t.pos
    then some t.pos else none

/-- `foldedRems` of the tokens of the preprocessed `text` of `file` (as
the frontend lexes it, `Syntax.parseTextFull`), elaborated as `p`. -/
def foldedRemsIn (d : Dialect) (file text : String) (p : Program) : List SrcPos :=
  foldedRems (Syntax.lex d file text).1 p

end Driver.FoldedRem
