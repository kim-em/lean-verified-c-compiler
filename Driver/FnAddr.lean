/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.C.Program
import Driver.Refusal
import Std.Data.HashSet

/-!
# The address of a function with external linkage in a PIC or non-PIE build

A `-shared` link binds the library's own references to its exported
functions locally (`-Bsymbolic-functions`, docs/design/CODE-MODELS.md
§10). A non-PIE consumer can take such a function's address as its
canonical PLT entry. GCC 11's `-fno-pie -no-pie` build does, and then the
two addresses of one function compare unequal, an outcome C17 6.5.9p6
excludes. A `-fpic`/`-fPIC` compile cannot know what a later `-shared`
link exports, so in a PIC compile the driver refuses forming the address
of any function with external linkage, defined in the unit or only
declared there (`picRefusal`). That covers explicit `&f` (in the slice
since fn-ptr F3b-i) and the implicit
conversion of a function designator to a pointer (C17 6.3.2.1p4: `= f`,
`return f;`, an argument `apply(f)`, a static initialiser naming `f`). In
a direct call `f()` the designator converts too (6.3.2.1p4, 6.5.2.2p1),
but the call is lowered to a direct one, which forms no address, so the
scan skips that pattern (a direct callee). The address of a `static`
function, which no link exports, is unaffected, and so is every PIE or
non-PIC compile (but see the non-PIE refusal below).

The refusal depends on the code model, so it is not a rejection of the
compiler Theorem 1 covers (its totality gives `Accepted` the program for
every `Opts`): lean-cc's driver makes it before that compiler runs, and
docs/COMPLETENESS.md lists it as a driver refusal.

**In a non-PIE build** our body reference (PC-relative) to a function a
shared library defines resolves to a PLT entry of the executable's, and
that is its address in the library too only when the link makes it
canonical: a library that binds its references locally, or a library
function a `-no-pie` link resolves our reference to without one, gives
the library another address (fn-ptr F3a's sixth review: a GCC library's
`grab()` storing `inc`'s address, compared with our `-fno-pie` unit's,
unequal). An address word in our data (`static F p = f;` alone), with no
canonical entry, can instead be left to the loader, which resolves it to
the library's own address, where the model, whose block for the
function is at the PLT entry, has none.
The model has no GOT to take the library's own address through (section
2 of docs/design/CODE-MODELS.md), so the driver refuses, in a
dynamically linked non-PIE executable, the address of a function with
external linkage that a unit only declares and no kept lean-cc unit of
the link defines with external linkage (`linkNoPieRefusal`; another
compiler's object does not count: the check reads the lean-cc units'
sources): body references and address words alike. The address of a
function such a unit defines is the body's where the reference binds to
that definition (the linked-image comparison shows it; a `--wrap` of the
name, or a partial link that dropped the unit's code, would not): `ld`
resolves both references to it, with no PLT entry and no dynamic
relocation, and in the loader's ordinary lookup the executable's
definition comes first (a
library that binds its own reference locally, `-Bsymbolic-functions`,
reaches its own function of that name, another function). The refusal
is the link's, not a `-fno-pie` or `-fPIE` compile's (a PIC compile
refuses the address of every function with external linkage,
`picRefusal`): for the same elaborated unit (the preprocessor's
`__PIE__` can select other source) a non-PIE compile emits the code a
PIE compile does (only a PIC compile's differs, `Backend.X64.hasAlias`)
and cannot know what its link defines. It is made by the delivery
link's check, by `--check-image`, and by the driver's own dynamically
linked non-PIE links outside the check's scope (`-z lazy`,
`Build.uncheckedReason`), which skip the linked-image comparison (the
common-symbol gate still runs): its address sites are those of the
units compiled there and of every recorded unit replayed (those the
link included by its map, or, where no readable map settles an
occurrence, every one it may have included); its definitions only those
of units known to be in the image (compiled there, an object named on
the command line, or a unit whose note the output holds), and only where
the image binds the name in the executable (`CheckImage.dynBound`); a
recorded unit whose replay fails is not scanned, and its definitions do not
count (`Driver/Main.lean`; the refusal names it, `lazyNoPieWords`). An
image with no dynamic segment or interpreter (a static link) is not
judged. A lean-cc
object linked `-no-pie` by another driver with no `--check-image` gets
no refusal, and no guarantee (docs/TRUST.md, *The linked-image check in
the driver*). `--check-image` of a shared object refuses what a
PIC compile does, whatever code model its units were compiled with
(`sharedRefusal`): a separate `-shared` link of `-fPIE` units.

Four entry points apply the compile's refusal (`addrRefusal`): the driver's compile
(`compileToAsm`), `-fsyntax-only`, `--emit-c-unit` (`CUnit.compileC`),
and the reconstruction of `--check-image --c-unit`
(`CUnit.compileCSrc`); `--compile-frozen` (`Frozen.compile`) is never
PIC, so it applies none. The replay of a recorded unit
(`CUnit.compileRecorded`, `AstRecord.checkSource`) does not: it
recompiles a record an earlier compile, which applied it, made.

The scan is conservative, of the elaborated unit, not of what lowering
emits: it refuses a reference whose address lowering then drops (`(void)
ext;`, a discarded decay, 6.3.2.2p1, whose output names no `ext`), and it
does not see a reference in neither its bodies nor its flattened
initialisers' address items, such as a static initialiser's constant
condition the frontend folds (`static F p = ext ? impl : 0;` and `(&ext
!= 0) ? impl : 0` are admitted, their output naming no `ext`: #862;
`&ext ? impl : 0` too since fn-ptr F3b-i, whose slice admits `&ext` in
the retained condition, while this scan sees only `impl` in the
flattened initialiser). It reads every global name the unit's function bodies refer to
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
  | .vlaSizeof _ e | .conv _ e _ _ _ | .unary _ _ e | .logNot e | .deref e _ | .addrOf e | .member e _ _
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
  | .call (.mk (.conv .functionDecay (.mk (.var (.global _ _)) _ _ _) _ _ _) _ _ _) args _ _ => exprArrAddrs args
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

/-- The symbols of the functions `P` defines (gives a body that emits a
symbol): all of them, or (`external`) those with external linkage alone,
which another unit's reference can resolve to (a `static` function of
the same name is another function, C17 6.2.2p2, p3). An inline
definition alone (`FunctionDef.inlineOnly`: C17 6.7.4p7's inline
definition, which is no external definition, or GNU's external-definition `inline` form (gnu_inline)
with `gnu_inline`) emits no symbol, so it defines none here: a
reference to the function resolves to an external definition
elsewhere, perhaps a shared library's. The intake refuses such a unit
today (`Slice`), so this is defensive. -/
def definedFns (P : Program) (external : Bool := false) : Std.HashSet String :=
  P.functions.foldl (init := {}) fun acc f =>
    if f.body.isSome && f.definition != .inlineOnly && (!external || f.linkage == .external) then
      acc.insert f.symbol
    else acc

/-- The symbols of `P`'s functions with external linkage: all of them, or
(`declaredOnly`) those `P` only declares, defining none of that symbol. -/
def externalFns (P : Program) (declaredOnly : Bool := false) : Std.HashSet String :=
  let defined := definedFns P
  P.functions.foldl (init := {}) fun acc f =>
    if f.linkage == .external && (!declaredOnly || !defined.contains f.symbol) then acc.insert f.symbol else acc

/-- Every place `P` forms the address of a global, with the global's
symbol: in a function body (not as a direct callee), or as an address item
of an object definition's initialiser. -/
def addrSites (P : Program) : List (String × SrcPos) :=
  let inBodies := P.functions.toList.flatMap fun f => match f.body with
    | some b => stmtAddrs b.body
    | none => []
  let inData := P.globals.toList.flatMap fun g => if g.status = .declaration then [] else
    match g.init with
    | some i => i.flat.toList.filterMap fun
      | .addr s _ => some (s, g.loc)
      | _ => none
    | none => []
  inBodies ++ inData

/-- The first place `P` forms the address of a function with external
linkage (`addrSites`), with the function's symbol. -/
def firstExternalAddr (P : Program) : Option (String × SrcPos) :=
  let ext := externalFns P
  (addrSites P).find? (ext.contains ·.1)

/-- The first place `P` forms the address of a function it only declares
(`externalFns`, `addrSites`), with the function's symbol. -/
def firstDeclaredAddr (P : Program) : Option (String × SrcPos) :=
  let decl := externalFns P (declaredOnly := true)
  (addrSites P).find? (decl.contains ·.1)

/-- The refusal's text after the position. -/
def refusalText (s : String) (how : String := "taken in a PIC compile (-fpic or -fPIC)")
    (remedy : String := "to compile it, give the function internal linkage (static), or call it directly, or, if a unit of the executable defines it, compile as a PIE (-fPIE, or the host compiler's default where that is PIE) rather than with -fpic; a shared library's function's address needs the GOT (and an address word in our data naming one, a loader write the model does not check yet), which lean-cc does not emit yet (#859)") :
    String × String :=
  (s!"the address of '{s}', a function with external linkage, {how} is ",
   s!" (a -shared link binds a library's references to its exported functions locally, -Bsymbolic-functions, so a non-PIE consumer's canonical PLT address of the same function could compare unequal to it, which C17 6.5.9p6 excludes; docs/design/CODE-MODELS.md §10). Direct calls are not affected, nor is a static function's address; {remedy}")

/-- The refusal, in a PIC compile (`pic`), of the first address of a
function with external linkage `P` forms (`firstExternalAddr`), if any. -/
def picRefusal (pic : Bool) (P : Program) : Option String :=
  if pic then (firstExternalAddr P).map fun (f, pos) =>
    let (before, after) := refusalText f
    subsetRefusal .fnAddrPic (toString pos) before after
  else none

/-- The non-PIE refusal's text, around the position, of the address of
`s`, taken `how`. -/
def noPieText (s how remedy : String) : String × String :=
  (s!"the address of '{s}', a function with external linkage {how}, is ",
   s!" (if a shared library defines the function, a non-PIE link resolves our PC-relative reference to a PLT entry of the executable's, which is the function's address only if the link makes it the canonical one; a shared library that binds its own references locally, or whose function the link does not give a canonical entry, takes it at another address, and the two compare unequal, which C17 6.5.9p6 excludes; an address word in our data, with no canonical entry, the loader may resolve to the library's own address instead, which the model, with the function's block at the PLT entry, does not give it; docs/design/CODE-MODELS.md section 2). Direct calls are not affected; to link it, call it directly, or {remedy}, or, if another compiler's object of the executable defines it, link as a PIE (-pie, or the host compiler's default where that is PIE), with every input compiled to allow it (-fPIE, or -fPIC, for one another compiler built -fno-pie); a PIE takes a shared library's function's address through the GOT (and an address word in our data naming one, by a loader write the model does not check yet), which lean-cc does not emit yet (#859)")

/-- The wording of the `-z lazy` link's refusal (`linkNoPieRefusal`'s
`how` and `remedy`), given the recorded units whose replay failed
(`failed`, by name and reason), whose definitions it could not read. -/
def lazyNoPieWords (failed : List (String × String)) : String × String :=
  let tail := match failed with
    | [] => ""
    | fs => s!", or rebuild what the driver could not replay ({"; ".intercalate ((fs.take 3).map fun (p : String × String) => s!"{p.1}: {p.2}")}{if fs.length > 3 then "; …" else ""}), whose definitions it therefore cannot count"
  ("no lean-cc C unit of the link defines with external linkage in the image, as far as this -z lazy link can establish (it counts a unit compiled here, one in an object or assembly named on the command line, or one whose note the image holds, replayed, and only where the image's dynamic symbol table, which must be readable, binds the name in the executable; another compiler's object does not count), taken by a unit the link may have put into a non-PIE executable (-no-pie)",
   s!"define it, with external linkage, in a lean-cc unit of the link{tail}")

/-- The refusal, for the C units `ps` linked into a dynamically linked
non-PIE executable, of the first address one of them takes of a function
it only declares and no unit of `defs` (by default `ps`) defines, if
any. It covers every code model the units were compiled with: a non-PIE
compile (`-fno-pie`) emits, for the same elaborated unit, the code a
PIE compile does. `defs` are the
units known to be in the image; `ps` may also hold units only possibly
in it, whose addresses are refused conservatively. A link outside the
check's scope also gives `bound` (`CheckImage.dynBound`): whether the image
binds the name to a definition of the executable's, not a shared
library's, which a definition in `defs` alone does not establish (its code
dropped by a partial link, or the reference redirected by `--wrap`); the
linked-image comparison establishes it for a checked link. `how` and
`remedy` word the refusal (the lazy link's says what it could not
establish). -/

def linkNoPieRefusal (ps : List Program) (defs : List Program := ps)
    (bound : String → Bool := fun _ => true)
    (how : String := "no lean-cc C unit of the link defines with external linkage in the image (another compiler's object does not count, nor does a definition whose code the link dropped, or one a --wrap of the name bypasses), taken by a unit linked into a non-PIE executable (-no-pie)")
    (remedy : String := "define it, with external linkage, in a lean-cc unit of the link") : Option String :=
  let defined : Std.HashSet String := defs.foldl (fun acc P => (definedFns P (external := true)).fold (·.insert ·) acc) {}
  ps.findSome? fun P =>
    let decl := externalFns P (declaredOnly := true)
    ((addrSites P).find? fun (s, _) => decl.contains s && (!defined.contains s || !bound s)).map
    fun (f, pos) =>
      let (before, after) := noPieText f how remedy
      subsetRefusal .fnAddrNoPie (toString pos) before after

/-- The refusal, for the C units `ps` of a shared object, of the first
address one of them takes of a function with external linkage, as a PIC
compile refuses it (`picRefusal`), whatever code model they were
compiled with: `--check-image` of a shared object a separate link made
from units compiled as PIEs. -/
def sharedRefusal (ps : List Program) : Option String :=
  ps.findSome? fun P => (firstExternalAddr P).map fun (f, pos) =>
    let (before, after) := refusalText f "taken by a unit of a shared object"
      "to link it, give the function internal linkage (static), or call it directly, or, if one of these units defines it, link them into a PIE executable rather than a shared object (the unit's code model does not matter here); a shared library's function's address needs the GOT (and an address word in our data naming one, a loader write the model does not check yet), which lean-cc does not emit yet (#859)"
    subsetRefusal .fnAddrPic (toString pos) before after

/-- The compile's refusal of a function's address by code model: in a
PIC compile (`picRefusal`). A non-PIE compile refuses none: its code is
a PIE compile's, and its link decides (`linkNoPieRefusal`). -/
def addrRefusal (pic : Bool) (P : Program) : Option String :=
  picRefusal pic P

end Driver.FnAddr
