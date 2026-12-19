/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.C.Program
import Driver.Refusal

/-!
# The address of a function with external linkage in a PIC compile

A `-shared` link binds the library's own references to its exported
functions locally (`-Bsymbolic-functions`, docs/design/CODE-MODELS.md
§10). A non-PIE consumer can take such a function's address as its
canonical PLT entry. GCC 11's `-fno-pie -no-pie` build does, and then the
two addresses of one function compare unequal, an outcome C17 6.5.9p6
excludes. A `-fpic`/`-fPIC` compile cannot know what a later `-shared`
link exports, so in a PIC compile the driver refuses forming the address
of any function with external linkage, defined in the unit or only
declared there (`refusal`). That covers explicit `&f` (which the slice
refuses whatever the code model until fn-ptr F3b) and the implicit
conversion of a function designator to a pointer (C17 6.3.2.1p4: `= f`,
`return f;`, an argument `apply(f)`, a static initialiser naming `f`). A
direct call `f()` does not form the address. The address of a `static`
function, which no link exports, is unaffected, and so is every PIE or
non-PIC compile.

The refusal depends on the code model, so it is not a rejection of the
compiler Theorem 1 covers (its totality gives `Accepted` the program for
every `Opts`): lean-cc's driver makes it before that compiler runs, and
docs/COMPLETENESS.md lists it as a driver refusal.

Four entry points apply it (`picRefusal`): the driver's compile
(`compileToAsm`), `-fsyntax-only`, `--emit-c-unit` (`CUnit.compileC`)
and the reconstruction of `--check-image --c-unit`
(`CUnit.compileCSrc`). The replay of a recorded unit
(`CUnit.compileRecorded`, `AstRecord.checkSource`) does not: it
recompiles a record an earlier compile, which applied it, made.

The scan reads every global name the unit's function bodies refer to
(as `C.exprRefs` does), except a direct callee, and the address items of
its object definitions' flattened initialisers. A body's reference is
reported at its own position; an initialiser's address item, which the
flattened initialiser does not place, at the object's declaration.
-/

namespace Driver.FnAddr

open LeanCFrontend LeanCFrontend.Ast

mutual
/-- The global names an expression refers to, with their positions,
except the callee of a direct call `f(...)`. -/
def exprAddrs : Expr → List (String × SrcPos)
  | .mk (.var (.global s _)) _ _ loc => [(s, loc)]
  | .mk n _ _ _ => nodeAddrs n

def nodeAddrs : ExprNode → List (String × SrcPos)
  | .var _ | .intConst _ | .floatConst _ | .complexConst .. | .stringLit _ | .sizeofType ..
  | .alignofType .. | .atomicFence _ | .atomicSignalFence _ | .labelAddr .. => []
  | .vlaSizeof _ e | .conv _ e _ _ | .unary _ _ e | .logNot e | .deref e _ | .addrOf e | .member e _ _
  | .bitField e _ _ | .complexPart _ e | .incDec _ _ e _ _ _ | .ptrIncDec _ _ e _ | .vaArg e
  | .atomicLoad e _ _ => exprAddrs e
  | .arith _ _ a b _ | .cmp _ _ a b _ | .ptrAdd a b _ _ | .ptrDiff a b _ | .logAnd a b | .logOr a b
  | .comma a b | .assign a b | .compoundAssign _ _ a b _ _ _ _ | .ptrCompoundAssign a b _ _
  | .intPtrAddAssign a b _ _ | .atomicStore a b _ _ | .atomicExchange a b _ _ | .atomicRMW _ a b _ _
  | .vlaBoundExpr _ a b | .vmPtrIncDec _ _ a b =>
      exprAddrs a ++ exprAddrs b
  | .cond a b c | .vmPtrAdd a b c _ | .vmPtrDiff a b c | .atomicCompareExchange a b c _ _ _ _ _
  | .vmPtrCompoundAssign a b c _ =>
      exprAddrs a ++ exprAddrs b ++ exprAddrs c
  | .call (.mk (.conv .functionDecay (.mk (.var (.global _ _)) _ _ _) _ _) _ _ _) args _ _ => exprArrAddrs args
  | .call f args _ _ => exprAddrs f ++ exprArrAddrs args
  | .builtin _ args _ _ => exprArrAddrs args
  | .compoundLit _ steps => stepArrAddrs steps
  | .stmtExpr _ body v => stmtArrAddrs body ++ optAddrs v

def exprArrAddrs : Array Expr → List (String × SrcPos)
  | ⟨es⟩ => exprListAddrs es

def exprListAddrs : List Expr → List (String × SrcPos)
  | [] => []
  | e :: es => exprAddrs e ++ exprListAddrs es

def optAddrs : Option Expr → List (String × SrcPos)
  | none => []
  | some e => exprAddrs e

def stepArrAddrs : Array InitStep → List (String × SrcPos)
  | ⟨st⟩ => stepListAddrs st

def stepListAddrs : List InitStep → List (String × SrcPos)
  | [] => []
  | .store _ e :: st => exprAddrs e ++ stepListAddrs st
  | _ :: st => stepListAddrs st

def stmtAddrs : Stmt → List (String × SrcPos)
  | .expr e => exprAddrs e
  | .init _ steps => stepArrAddrs steps
  | .block _ body => stmtArrAddrs body
  | .ite c t e => exprAddrs c ++ stmtAddrs t ++ stmtAddrs e
  | .while c b | .switch c b => exprAddrs c ++ stmtAddrs b
  | .doWhile b c => stmtAddrs b ++ exprAddrs c
  | .for c st b _ => optAddrs c ++ optAddrs st ++ stmtAddrs b
  | .case _ _ b | .default b | .label _ b => stmtAddrs b
  | .ret e => optAddrs e
  | .vlaBound _ e | .vlaAlloc _ e _ => exprAddrs e
  | .vlaExit _ j => stmtAddrs j
  | .asm _ outs ins => exprArrAddrs outs ++ exprArrAddrs ins
  | .computedGoto e => exprAddrs e
  | .goto _ | .break | .continue | .null | .vlaFree _ | .vmDecl _ | .vmStatic .. | .pragma _ => []

def stmtArrAddrs : Array Stmt → List (String × SrcPos)
  | ⟨ss⟩ => stmtListAddrs ss

def stmtListAddrs : List Stmt → List (String × SrcPos)
  | [] => []
  | st :: ss => stmtAddrs st ++ stmtListAddrs ss
end

/-- Whether `s` names a function of `P` with external linkage. -/
def externalFn (P : Program) (s : String) : Bool :=
  match P.functions.toList.find? (·.symbol == s) with
  | some f => f.linkage == .external
  | none => false

/-- The first place `P` forms the address of a function with external
linkage, with the function's symbol: in a function body (not as a direct
callee), or as an address item of an object definition's initialiser. -/
def firstExternalAddr (P : Program) : Option (String × SrcPos) :=
  let inBodies := P.functions.toList.flatMap fun f => match f.body with
    | some b => stmtAddrs b.body
    | none => []
  let inData := P.globals.toList.flatMap fun g => if g.status = .declaration then [] else
    match g.init with
    | some i => i.flat.toList.filterMap fun
      | .addr s _ => some (s, g.loc)
      | _ => none
    | none => []
  (inBodies ++ inData).find? (externalFn P ·.1)

/-- The refusal's text after the position. -/
def refusalText (s : String) : String × String :=
  (s!"the address of '{s}', a function with external linkage, taken in a PIC compile (-fpic or -fPIC) is ",
   " (a -shared link binds a library's references to its exported functions locally, -Bsymbolic-functions, so a non-PIE consumer's canonical PLT address of the same function could compare unequal to it, which C17 6.5.9p6 excludes; docs/design/CODE-MODELS.md §10). Direct calls are not affected, nor is a static function's address; to compile it, give the function internal linkage (static), or call it directly, or compile as a PIE (-fPIE, or the host compiler's default where that is PIE) or without -fpic")

/-- The refusal, in a PIC compile (`pic`), of the first address of a
function with external linkage `P` forms (`firstExternalAddr`), if any. -/
def picRefusal (pic : Bool) (P : Program) : Option String :=
  if pic then (firstExternalAddr P).map fun (f, pos) =>
    let (before, after) := refusalText f
    subsetRefusal .fnAddrPic (toString pos) before after
  else none

end Driver.FnAddr
