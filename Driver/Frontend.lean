/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import Driver.Args
import Driver.FoldedRem
import Driver.BoolInit
import Driver.VolInit
import Driver.CaseRange
import Driver.Overflow
import CFrontend.Frontend
import CFrontend.Check.Checker
import CFrontend.Syntax.Print
import CFrontend.Syntax.Lexer
import VerifiedCCSpec.Frontend.Slice
import VerifiedCC.Compile.Lower

/-!
# C input through `lean-c-frontend`

A `.c` input is preprocessed, parsed and elaborated by `lean-c-frontend`
(`CFrontend.elaborateFile`, with the host `gcc` as its external
preprocessor), and the elaborated program is then checked against the
source domain: the decidable source predicates that `lower` itself
decides (`Compile.sourceCheck`: the first slice, `Slice.check`, its
bounds, `Bounds.check`, its symbol names, `Names.check`, and the facts
`Typed` and `Scoped`; exactly the accepted set of
`Main.TotalIntakeStatement`, `Main.sourceCheck_ok_iff`), so that
`-fsyntax-only` accepts exactly what compilation does not reject. Before that, the
frontend's own checker (`CFrontend.Check.checkWellTyped`, the `WellTyped`
judgement that `lean-cfront` runs on every output) must accept it.

A constant expression whose signed arithmetic overflows (the frontend's
warning `const.overflow`) violates the constraint of C11 6.6p4. The
frontend folds it modulo `2 ^ width`, so the elaborated program, an
`int x = 2147483647 + 1;` holding `intConst (-2147483648)`, no longer
shows the overflow to the semantics (`InitExprsOK`): `lean-cc` rejects
the file instead, with or without `-w`. (A warning inside a system header
is dropped by the frontend; `Driver.Overflow` checks again with no
system headers.) A fold once
did not check that a remainder's quotient is representable (C17
6.5.5p6: `INT_MIN % -1` folded to 0 with no warning); the frontend now
reports it, and `lean-cc` still refuses every `%` that the frontend
folded, not depending on how complete its fold checks are
(`Driver.FoldedRem`, issue #48). The elaborator drops the
warnings of system headers, which user code can pass for, so the
overflow check is made again with no system headers (`Driver.Overflow`,
PR #53). The fold of a pointer
converted to `_Bool` in a static initialiser checks neither its
arithmetic nor its index's overflow, so `lean-cc` checks the static
initialisers of integer objects against an allowlist of tokens
(`Driver.BoolInit`, PR #53).

The preprocessor arguments that reach the frontend are mapped to its
options: `-I`, `-D`, `-U`, `-include` and `-std=`; `-w` suppresses its
warnings; `-pthread` is GCC's `-D_REENTRANT`, before the other macros
(`pthreadFirst`). `-Werror` (and `-Werror=…`, `-pedantic-errors`), which would
make warnings errors, is rejected with C input: the frontend cannot apply
it. So is `-ffreestanding`, which changes the standard macro
`__STDC_HOSTED__` that the frontend predefines as `1`. Any other preprocessor argument (`-isystem`, `-iquote`,
`-idirafter`, `-imacros`, `-Wp,`, `-Xpreprocessor`) is rejected with C
input until the frontend supports it, rather than dropped. So is a `-D`
or `-U` of a macro that the frontend's force-included feature header
defines (`__has_builtin`, `__has_feature`, `__has_extension` and its
`__lean_cfront_has_builtin_…` table, `frontendFeatureMacros`): the header
is read after the command line and would override it. The dependency
options (`-MD`, `-MMD`, `-MF`, ...), `-save-temps` and `-H` are carried
out by the host preprocessor in a step of their own (`Driver/Build.lean`),
the frontend still reading the C source; with `-fsyntax-only`, which
writes nothing, the dependency options and `-save-temps` are refused
(`Driver/Main.lean`).

A `for` clause 1 may declare only objects with storage class `auto` or
`register` (C17 6.8.5p3). The frontend rejects an explicit other storage
class, but it elaborates a function declarator there
(`for (int f(void); 0;)`) to nothing, so the elaborated loop no longer
shows it. `lean-cc` rejects it from the syntax tree, before elaboration
(`forDeclFunctions`, `[stmt.for-decl]`). It does the same for a declarator
whose type may be a function type through a `typedef` name (by name,
whatever its scope) or `typeof`.

The program returned for compilation is the one checked against the slice:
the elaborated unit without the unused definitions with internal linkage of
system headers (`Slice.intake`, `Slice.prune`), which the frontend's
`WellTyped` checker must also accept. Flags that only
change the host compiler's own predefined macros (`-O…`, ...) do not
reach the frontend, whose predefined macros are its own
(`docs/PREPROCESSING.md` of `lean-c-frontend`), except the code model's:
`-fpie`, `-fPIE` and `-fno-pie` select `__pie__`, `__PIE__`, `__pic__`
and `__PIC__` (`pieMacros`), which the frontend leaves undefined.
-/

namespace Driver

open CFrontend

/-- The name of the macro of a `-D` argument (`N`, `N=v` or `N(x)=v`) or
a `-U` argument, as gcc reads it (`macroOperandName`: `-U ' /**/N'`
names `N`, so that the checks of protected macros see the name the
frontend applies; #187's thirteenth review), or the text before any `=`
or `(` when it names none. -/
def macroName (arg : String) : String :=
  let n := macroOperandName arg
  if n.isEmpty then String.ofList (arg.toList.takeWhile fun c => c != '=' && c != '(') else n

/-- The macros that the frontend's force-included header
(`CFrontend.Headers.features`, `__lean_cfront_features.h`) defines or
undefines: `__has_builtin`, `__has_extension`, `__has_feature` and the
`__lean_cfront_has_builtin_…` table. The frontend processes the
command line's `-D` and `-U` before that header, so it would silently
replace a user's definition of any of them; the driver refuses one
instead (Codex review of PR 15, round 1). Read off the header's text, so
that the list follows the frontend. -/
def frontendFeatureMacros : List String :=
  (Headers.features.splitOn "\n").filterMap fun l =>
    let d := if l.startsWith "#define " then some (dropS l 8)
      else if l.startsWith "#undef " then some (dropS l 7) else none
    d.map fun r => String.ofList (r.toList.takeWhile fun c => c != '(' && c != ' ')

/-- The first `-D` or `-U` among the preprocessor arguments `args`
(joined, or separate with its operand) of a macro of `names`, as
written, with the macro's name. The separate operand of another option
is not read as one. -/
def macroArgIn? (names : List String) : List String → Option (String × String)
  | [] => none
  | a :: rest =>
    let hit (shown v : String) : Option (String × String) :=
      if names.contains (macroName v) then some (shown, macroName v) else none
    if a == "-D" || a == "-U" then
      match rest with
      | v :: rest' => (hit s!"{a} {v}" v).orElse fun _ => macroArgIn? names rest'
      | [] => none
    -- Another option's separate operand (`-I '-D N'`, a directory) is
    -- not one (#187's seventeenth review).
    else if cppJoinable.contains a || cppSeparate.contains a then
      match rest with
      | _ :: rest' => macroArgIn? names rest'
      | [] => none
    else if a.startsWith "-D" || a.startsWith "-U" then
      (hit a (dropS a 2)).orElse fun _ => macroArgIn? names rest
    else macroArgIn? names rest

/-- The first `-D` or `-U` of a macro of `frontendFeatureMacros`. -/
def reservedMacroArg? (args : List String) : Option (String × String) :=
  macroArgIn? frontendFeatureMacros args

/-- The macros that say what the verified subset leaves out (Annex F,
and the conditional features of C17 6.10.8.3), which the frontend's
profile and `frontendMacros` set and the host preprocessing pass sets
the same way (`profileCppArgs`), and the standard macros glibc's
`stdc-predef.h` derives from them. A user's `-D` or `-U` of one is
refused: the host's implicit `stdc-predef.h` would derive
`__STDC_IEC_559__` from an overridden `__GCC_IEC_559`, which the
frontend (without that implicit include) would not, so the dependency
file would follow another branch than the compiled program. -/
def profileMacroNames : List String :=
  ["__GCC_IEC_559", "__GCC_IEC_559_COMPLEX", "__STDC_IEC_559__", "__STDC_IEC_559_COMPLEX__",
    "__STDC_IEC_60559_BFP__", "__STDC_IEC_60559_COMPLEX__", "__STDC_NO_VLA__", "__STDC_NO_ATOMICS__",
    "__STDC_NO_COMPLEX__", "__STDC_NO_THREADS__"]

/-- Is `-pthread` among the preprocessor arguments `args` as an option,
not as the operand of one (`-include -pthread` names a file)? -/
def pthreadIn : List String → Bool
  | [] => false
  | a :: rest =>
    if a == "-pthread" then true
    else if a == "-I" || a == "-D" || a == "-U" || a == "-include" then
      match rest with
      | _ :: rest' => pthreadIn rest'
      | [] => false
    else pthreadIn rest

/-- The frontend's options with GCC's preprocessing of `-pthread` when
`pthread` holds: `_REENTRANT` defined (to `1`) before every macro of the
command line (GCC 11's Linux specs: `%{pthread:-D_REENTRANT}` in
`cpp_options`, which come before `%{D*&U*&A*}`). -/
def pthreadFirst (pthread : Bool) (f : CFrontend.Options) : CFrontend.Options :=
  if pthread then { f with macros := #[.define "_REENTRANT"] ++ f.macros } else f

/-- lean-c-frontend's profile for C input. Without Annex F (no
`__STDC_IEC_559__`, and `__GCC_IEC_559` 0): the C semantics is not IEC
60559's (an out-of-range floating-to-integer conversion is undefined, C17
6.3.1.4p1, not unspecified with `FE_INVALID`, F.4), so the program is not
told that it is. Without variable length arrays and atomics, which the
verified slice refuses: the frontend defines `__STDC_NO_VLA__` and
`__STDC_NO_ATOMICS__` (C17 6.10.8.3), so a program can select a
fallback, and refuses a use. Complex types are not rejected by the
profile, since the frontend's `<tgmath.h>` names them in its real
functions' macros too; `frontendMacros` defines `__STDC_NO_COMPLEX__`,
and the slice refuses a use (`slice.type`, `slice.complex`). The host
preprocessing pass predefines the same (`profileCppArgs`). -/
def frontendProfile : CFrontend.Profile := .ofList [.annexF, .vla, .atomics]

/-- The macros the driver defines for the frontend, before the user's:
`__STDC_NO_COMPLEX__` (see `frontendProfile`) and `__STDC_NO_THREADS__`
(C17 6.10.8.3): the slice has no thread-local storage (`slice.global`),
so a program that has a fallback without `<threads.h>`'s facilities
selects it. -/
def frontendMacros : Array CFrontend.MacroOption := #[.define "__STDC_NO_COMPLEX__=1", .define "__STDC_NO_THREADS__=1"]

/-- The refusal of a C99 dialect (`-std=c99`, `gnu99`, `c9x`, …), which
lean-c-frontend takes but lean-cc does not. -/
def c99Msg (s : String) : String :=
  s!"lean-cc: '-std={s}' is not supported with C input: lean-cc takes C11 and C17 and their gnu forms, not C99"

/-- The refusal of a `-U` whose operand names no macro, as gcc refuses
it ("macro names must be identifiers"; an invalid universal character
name, `-U '__PIE__\u00A0'`; #187's fifteenth review). -/
def badUndef (v : String) : String :=
  s!"lean-cc: -U '{v}': macro names must be identifiers (lean-c-frontend would undefine another name than gcc reads)"

/-- The operands of the `flags` options (`-D`, `-U`) in `args`, each with
its option, joined (`-Dx`) or separate (`-D x`), in command-line order. -/
def macroOperandsOf (flags : List String) : List String → List (String × String)
  | a :: v :: rest =>
    if flags.contains a then (a, v) :: macroOperandsOf flags rest
    -- Another option's separate operand (`-I -Ux`, a directory), or a
    -- word forwarded by `-Xpreprocessor`, is not one.
    else if cppJoinable.contains a || cppSeparate.contains a || a == "-Xpreprocessor" then macroOperandsOf flags rest
    else match flags.find? (fun f => a.startsWith f) with
      | some f => (f, dropS a 2) :: macroOperandsOf flags (v :: rest)
      | none => macroOperandsOf flags (v :: rest)
  | [a] => match flags.find? (fun f => a.startsWith f) with
    | some f => [(f, dropS a 2)]
    | none => []
  | [] => []

/-- The operands of the `flag` options (`-D` or `-U`) in `args`. -/
def macroOperands (flag : String) (args : List String) : List String :=
  (macroOperandsOf [flag] args).map (·.2)

/-- The operands of the `-U` options in `args`. -/
def undefOperands : List String → List String := macroOperands "-U"

/-- The first `-D` or `-U` operand, in command-line order, with a newline
or carriage return, with its option, which lean-cc refuses with C input:
gcc's preprocessor reads the operand as lines, so that the rest after the
break is usually a line of its own (though it stays part of a comment
that the break falls in), while lean-c-frontend reads the whole operand,
so that the two can define or undefine different macros, or the same
macro differently (the coordinator, on #187's twenty-fourth review). -/
def lineBreakOperand? (args : List String) : Option (String × String) :=
  (macroOperandsOf ["-D", "-U"] args).find? fun (_, v) => v.contains '\n' || v.contains '\r'

/-- The name a `-U` operand undefines, as gcc reads it (`macroOperandName`:
`-U ' __PIE__'` and `-U '/**/__PIE__'` undefine `__PIE__`); the operand
itself when it names none, which the frontend then refuses as gcc does
(#187's twelfth review). Its universal character names are decoded
(`decodeUcns`), as the frontend's macro table holds the characters:
`-U 'LOCAL\u00E9'` undefines `LOCALé` (#187's fourteenth review). -/
def undefName (v : String) : String :=
  let n := macroOperandName v
  if n.isEmpty then v else String.ofList (decodeUcns n.toList)

/-- The code model's macros, as GCC predefines them (lean-c-frontend
leaves them to the driver): `__pic__`, `__PIC__`, `__pie__` and
`__PIE__`, each `level`, for `-fpie` (1) or `-fPIE` (2); none for
`-fno-pie` (0). Without any of these the level is the host gcc's
compile default (`Options.hostPieLevel`), so
the host preprocessing pass, which gets the user's flags and gcc's own
default, agrees. -/
def pieMacros (level : Nat) : Array CFrontend.MacroOption :=
  if level == 0 then #[] else
    #["__pic__", "__PIC__", "__pie__", "__PIE__"].map fun m => .define s!"{m}={level}"

def frontendOptions (o : Options) : Except String CFrontend.Options := do
  let dialect ← match o.std with
    | none => pure Dialect.default
    | some s => match Dialect.parse? s with
      -- The frontend also takes C99 (since its pin 82abe900); lean-cc
      -- keeps to C11, C17 and C23, as before.
      | some d => if d.std == .c99 then throw (c99Msg s) else pure d
      | none => throw s!"lean-cc: '-std={s}' is not supported with C input by lean-c-frontend (it accepts c11, c17, c23 and their gnu forms)"
  let noWarnings := o.cppFlags.contains "-w"
  -- The frontend has no option making warnings errors; refuse the flags
  -- that would, rather than report success where GCC fails.
  if let some a := o.cppFlags.find? fun a => a == "-Werror" || a.startsWith "-Werror=" || a == "-pedantic-errors"
      || a == "--pedantic-errors" then
    throw s!"lean-cc: '{a}' is not supported with C input yet (lean-c-frontend cannot make warnings errors)"
  -- `-ffreestanding` asks for a freestanding implementation, which
  -- `__STDC_HOSTED__` (C17 6.10.8.1) reports; the frontend's predefined
  -- macros are a hosted implementation's, so the slice would be checked
  -- for another translation unit than the one asked for.
  if o.codegen.freestanding then
    throw (rejectMsg "-ffreestanding" "lean-c-frontend predefines __STDC_HOSTED__ as 1 (a hosted implementation), so C input would be checked as another translation unit than -ffreestanding selects")
  if let some (a, n) := macroArgIn? profileMacroNames o.cppArgs.toList then
    throw s!"lean-cc: '{a}' is not supported with C input: '{n}' says what the verified subset leaves out (Annex F, C17 6.10.8.3), which lean-cc sets itself for both preprocessing passes"
  if let some (f, v) := lineBreakOperand? o.cppArgs.toList then
    throw s!"lean-cc: {f} '{v.replace "\n" "\\n" |>.replace "\r" "\\r"}': a newline or carriage return in a macro operand is not supported with C input (gcc's preprocessor reads the operand as lines and lean-c-frontend does not, so the two can read it differently)"
  if let some v := (undefOperands o.cppArgs.toList).find? (macroOperandName · == "") then
    throw (badUndef v)
  -- An unterminated comment after the name, which gcc refuses (#187's
  -- eighteenth review).
  -- C23's digit separators by the dialect (#187's twenty-seventh review).
  let c23 := match dialect.std with | .c23 => true | _ => false
  if let some v := (undefOperands o.cppArgs.toList).find? (openComment c23) then
    throw s!"lean-cc: -U '{v}': unterminated comment, which gcc refuses"
  -- An invalid universal character name on the line (#187's
  -- twenty-third and twenty-sixth reviews).
  if let some v := (undefOperands o.cppArgs.toList).find? (badUcn c23) then
    throw s!"lean-cc: -U '{v}': a universal character name no identifier may hold (C17 6.4.3p2 forbids it, or Annex D does not list it), which gcc refuses"

  if let some (a, n) := reservedMacroArg? o.cppArgs.toList then
    throw s!"lean-cc: '{a}' is not supported with C input: lean-c-frontend defines '{n}' itself (in its __lean_cfront_features.h, read after the command line), so the option would be overridden"
  let rec go : List String → CFrontend.Options → Except String CFrontend.Options
    | [], f => pure f
    | a :: rest, f =>
      -- `-pthread` is GCC's `-D_REENTRANT` at preprocessing (its Linux
      -- spec, `%{pthread:-D_REENTRANT}`; the link gets it separately),
      -- placed before every `-D` and `-U` of the user's, as GCC's
      -- `cpp_options` come before them: `-pthread -U_REENTRANT` and
      -- `-U_REENTRANT -pthread` both leave it undefined (`pthreadFirst`).
      if a == "-pthread" then go rest f
      else if a == "-I" || a == "-D" || a == "-U" || a == "-include" then
        match rest with
        | v :: rest' =>
          let f := if a == "-I" then { f with includeDirs := f.includeDirs.push v }
            else if a == "-D" then { f with macros := f.macros.push (.define v) }
            else if a == "-U" then { f with macros := f.macros.push (.undef (undefName v)) }
            else { f with preIncludes := f.preIncludes.push v }
          go rest' f
        | [] => throw s!"lean-cc: missing argument to '{a}'"
      else if a.startsWith "-I" then go rest { f with includeDirs := f.includeDirs.push (dropS a 2) }
      else if a.startsWith "-D" then go rest { f with macros := f.macros.push (.define (dropS a 2)) }
      else if a.startsWith "-U" then go rest { f with macros := f.macros.push (.undef (undefName (dropS a 2))) }
      else throw s!"lean-cc: '{a}' is not supported with C input yet (lean-c-frontend does not take it)"
  -- The host preprocessor (`--cpp=external`), not the frontend's built-in
  -- one (its default since lean-c-frontend's milestone 11): the driver's
  -- dependency output, `-save-temps` and the separate-link replay
  -- (`CUnit.replayCppScript`, which runs it in the recorded directory) are
  -- all the host preprocessor's.
  let macros := frontendMacros ++ pieMacros o.pieLevel
  let f ← go o.cppArgs.toList { cpp := .external, dialect, noWarnings, hostCC := "gcc", profile := frontendProfile, macros }
  pure (pthreadFirst (pthreadIn o.cppArgs.toList) f)

/-- The frontend's diagnostics as it prints them, without warnings under
`-w` (and without the notes of a suppressed warning). -/
def shownDiagnostics (noWarnings : Bool) (ds : Array Diagnostic) : Array Diagnostic := Id.run do
  if !noWarnings then return ds
  let mut out := #[]
  let mut inWarning := false
  for d in ds do
    match d.severity with
    | .warning => inWarning := true
    | .note => if !inWarning then out := out.push d
    | .error => inWarning := false; out := out.push d
  return out

/-- The diagnostic of a unit the intake's decision (`Compile.sourceCheck`)
does not accept: every rejection (each `file:line:col: error: message
[id]`) and the summary line, or the internal error, which is a bug of
lean-cc. -/
def intakeMessage (path : String) : VerifiedCC.Compile.CompileError → String
  | .rejected rs =>
    "\n".intercalate (rs.toList.map (·.render) ++
      [s!"lean-cc: {path}: outside the slice ({rs.size} {if rs.size == 1 then "reason" else "reasons"} above)"])
  | .internal pass msg =>
    s!"lean-cc: {path}: internal compiler error in {pass}: {msg} (a bug in lean-cc: this error branch is unreachable for units in the slice, docs/COMPLETENESS.md)"

section ForDecl
open CFrontend.Syntax

/-- What a declarator makes of the identifier it declares, from the
derivation nearest to the name: `0` nothing (the type is the specifiers'),
`1` a pointer or an array, `2` a function. -/
def declKind : Declarator → Nat
  | .mk ptrs d =>
    let k := directKind d
    if k == 0 && !ptrs.isEmpty then 1 else k
where
  directKind : DirectDecl → Nat
    | .name .. | .abstract => 0
    | .paren _ d => declKind d
    | .array _ inner .. => let k := directKind inner; if k == 0 then 1 else k
    | .func _ inner .. => let k := directKind inner; if k == 0 then 2 else k

/-- Whether specifiers with a declarator of kind `0` may give a function
type: a `typedef` name in `funTypedefs`, or `typeof`. -/
def specsMayBeFun (funTypedefs : Std.HashSet String) (specs : Array DeclSpec) : Bool :=
  specs.any fun
    | .type (.typedefName _ n) => funTypedefs.contains n
    | .type (.typeofExpr ..) | .type (.typeofType ..) => true
    | _ => false

/-- Whether an init-declarator of a declaration with `specs` may declare
a function. -/
def mayDeclareFun (funTypedefs : Std.HashSet String) (specs : Array DeclSpec) (d : Declarator) : Bool :=
  match declKind d with
  | 2 => true
  | 0 => specsMayBeFun funTypedefs specs
  | _ => false

/-- The `typedef` names a declaration adds that may name function types. -/
def addFunTypedefs (acc : Std.HashSet String) : Declaration → Std.HashSet String
  | .mk _ specs inits =>
    if !specs.any (fun | .storage _ .typedef => true | _ => false) then acc else
    inits.foldl (init := acc) fun acc i => match i with
      | .mk _ _ d _ _ _ =>
        if mayDeclareFun acc specs d then match declName? d with
          | some n => acc.insert n
          | none => acc
        else acc
  | .staticAssert .. => acc
where
  declName? : Declarator → Option String
    | .mk _ d => directName? d
  directName? : DirectDecl → Option String
    | .name _ n _ => some n
    | .abstract => none
    | .paren _ d => declName? d
    | .array _ inner .. | .func _ inner .. => directName? inner

/-- The `for` clause-1 declarators of the statement that may declare a
function (C17 6.8.5p3), in source order; `typedef`s of block scope are
added to the set as they are met. -/
partial def forDeclStmt (acc : Std.HashSet String × Array Diagnostic) :
    Stmt → Std.HashSet String × Array Diagnostic
  | .labeled _ _ _ s | .case _ _ s | .caseRange _ _ _ s | .default _ s | .withPragma _ _ s
  | .switch _ _ s | .while _ _ s | .doWhile _ s _ => forDeclStmt acc s
  | .compound _ items => items.foldl (init := acc) fun acc i => match i with
    | .decl d => (addFunTypedefs acc.1 d, acc.2)
    | .stmt s => forDeclStmt acc s
  | .if _ _ t e => let acc := forDeclStmt acc t; match e with
    | some e => forDeclStmt acc e
    | none => acc
  | .for _ init _ _ body =>
    let acc := match init with
      | .decl (.mk _ specs inits) => inits.foldl (init := acc) fun acc i => match i with
        | .mk l _ d _ _ _ =>
          if mayDeclareFun acc.1 specs d then
            (acc.1, acc.2.push (Diagnostic.error "stmt.for-decl"
              "a 'for' loop initial declaration may declare only objects with storage class auto or register (C17 6.8.5p3); this declarator may declare a function"
              (some ⟨l.pos, l.pos⟩)))
          else acc
      | _ => acc
    forDeclStmt acc body
  | _ => acc

/-- The diagnostics of every `for` clause-1 declarator of the unit that
may declare a function (C17 6.8.5p3), which elaboration would erase. -/
def forDeclFunctions (tu : TranslationUnit) : Array Diagnostic :=
  (tu.decls.foldl (init := (({} : Std.HashSet String), #[])) fun acc x => match x with
    | .decl d => (addFunTypedefs acc.1 d, acc.2)
    | .func f => forDeclStmt acc f.body
    | _ => acc).2

end ForDecl
/-! ### Alignment specifiers of members

C17 6.2.7p1 makes two structure or union types of two units compatible
only if, where one member is declared with an alignment specifier, the
corresponding member is declared with an equivalent one. The frontend
keeps only a member's effective alignment (`Ast.Member.align`), which the
intake requires to be the member type's own (`Slice.memberOk`), so
`_Alignas(4) int x` and `int x` look alike to the intake and to the link
check (`C.CompMatch`). The driver therefore refuses any alignment
specifier, or `aligned` attribute, written inside the braces of a
structure or union definition, on the syntax tree before it is
elaborated: each declaration is printed (`Syntax.Print.externalDecl`)
and its tokens scanned (`alignedMemberAt`). Declarations from system
headers are scanned too (a file is one by its line markers, which
`#pragma GCC system_header` gives any file): only GCC's `max_align_t`,
exactly as printed, is admitted (`alignedAllowed`). -/

/-- The end of the balanced group of parentheses and brackets from `i`
(of `__attribute__((...))` or `[[...]]`), whether an `aligned`
attribute name (`aligned`, `__aligned__`) is in it, and whether a brace
is: an argument can define a structure or union
(`aligned(_Alignof(struct s { ... }))`), whose members the group would
hide from the scan, so a brace in a group is refused whatever it opens. -/
def alignGroupEnd (toks : Array Syntax.Token) : Nat → Nat → Nat → Bool → Bool → Nat × Bool × Bool
  | 0, i, _, a, br => (i, a, br)
  | fuel + 1, i, depth, a, br =>
    match toks[i]? with
    | none => (i, a, br)
    | some t =>
      match t.kind with
      | .punct .lparen | .punct .lbracket => alignGroupEnd toks fuel (i + 1) (depth + 1) a br
      | .punct .rparen | .punct .rbracket =>
        if depth ≤ 1 then (i + 1, a, br) else alignGroupEnd toks fuel (i + 1) (depth - 1) a br
      | .ident "aligned" | .ident "__aligned__" => alignGroupEnd toks fuel (i + 1) depth true br
      | .punct .lbrace => alignGroupEnd toks fuel (i + 1) depth a true
      | _ => alignGroupEnd toks fuel (i + 1) depth a br

/-- Why `alignedScan` refuses a declaration: an alignment specifier or
`aligned` attribute on a member (`member`), or a brace in an attribute's
arguments (`brace`), refused whatever it opens (issue #91: reported as
such, not as a member's specifier). -/
inductive AlignHit where
  | member
  | brace
  deriving DecidableEq, Repr, BEq

/-- What `alignedScan` reports for the attribute group ending at `j`:
a brace in it (`br`), an `aligned` in it (`a`) inside a body, or the scan
of the rest. -/
@[inline] def alignGroupHit (inBody a br : Bool) (rest : Unit → Option AlignHit) : Option AlignHit :=
  if br then some .brace else if inBody && a then some .member else rest ()

/-- The scan of `alignedMember`: `toks` from `i`, inside the braces that
`stack` marks (`true` for a structure or union body), `pend` 1 after a
`struct` or `union` keyword (and its attributes), 2 after its tag, when
a `{` opens its body. The first refusal, if any. -/
def alignedScan (toks : Array Syntax.Token) : Nat → Nat → List Bool → Nat → Option AlignHit
  | 0, _, _, _ => none
  | fuel + 1, i, stack, pend =>
    match toks[i]? with
    | none => none
    | some t =>
      let inBody := stack.any id
      match t.kind with
      | .kw .alignas => if inBody then some .member else alignedScan toks fuel (i + 1) stack 0
      | .kw .attribute =>
        let (j, a, br) := alignGroupEnd toks (toks.size + 1) (i + 1) 0 false false
        alignGroupHit inBody a br fun _ => alignedScan toks fuel j stack pend
      | .punct .lbracket =>
        match toks[i + 1]? with
        | some { kind := .punct .lbracket, .. } =>
          let (j, a, br) := alignGroupEnd toks (toks.size + 1) i 0 false false
          alignGroupHit inBody a br fun _ => alignedScan toks fuel j stack pend
        | _ => alignedScan toks fuel (i + 1) stack 0
      | .kw .struct | .kw .union => alignedScan toks fuel (i + 1) stack 1
      | .ident _ => alignedScan toks fuel (i + 1) stack (if pend == 1 then 2 else 0)
      | .punct .lbrace => alignedScan toks fuel (i + 1) ((pend != 0) :: stack) 0
      | .punct .rbrace => alignedScan toks fuel (i + 1) stack.tail 0
      | _ => alignedScan toks fuel (i + 1) stack 0

/-- An alignment specifier (`_Alignas`, `alignas`) or an `aligned`
attribute (GNU or standard, `[[gnu::aligned]]`) among the tokens inside
the body of a structure or union, or a brace in an attribute's
arguments: the first. -/
def alignedMember (toks : Array Syntax.Token) : Option AlignHit :=
  alignedScan toks (toks.size + 1) 0 [] 0

/-- The declarations of system headers with member alignment specifiers
that `alignedMemberAt` admits, as printed (`Syntax.Print.externalDecl`):
GCC's `max_align_t` (its `<stddef.h>`, which lean-c-frontend's own
includes). Its structure has no tag and members of reserved names
(C17 7.1.3), so no program's own structure can be compatible with it
(6.2.7p1) unless it declares those reserved names, which is undefined;
every unit that has it takes it from that header. -/
def alignedAllowed : List String :=
  ["typedef struct { long long __max_align_ll __attribute__((__aligned__(__alignof__(long long)))) ; " ++
    "long double __max_align_ld __attribute__((__aligned__(__alignof__(long double)))) ; } max_align_t;"]

/-- The external declarations of a unit that
write an alignment specifier on a member, or a brace in an attribute's
arguments (`alignedMember`), at their positions, with the reason. -/
def alignedMemberAt (sys : String → Bool) (tu : Syntax.TranslationUnit) : Array (SrcPos × AlignHit) :=
  tu.decls.filterMap fun d =>
    let pos? : Option SrcPos := match d with
      | .decl (.mk l _ _) | .decl (.staticAssert l _ _) => some l.pos
      | .func f => some f.loc.pos
      | _ => none
    match pos? with
    | some pos =>
      let text := Syntax.Print.externalDecl d
      let (toks, _) := Syntax.lex Dialect.default pos.file text
      match alignedMember toks with
      | some h => if sys pos.file && alignedAllowed.contains text then none else some (pos, h)
      | none => none
    | none => none

/-- The rejections of `alignedMemberAt`. -/
def alignedMemberRejections (sys : String → Bool) (tu : Syntax.TranslationUnit) :
    Array VerifiedCC.Frontend.Slice.Rejection :=
  (alignedMemberAt sys tu).map fun (pos, h) =>
    { id := "slice.member-align", loc := some pos,
      message := match h with
        | .member => "an alignment specifier or 'aligned' attribute on a member of a structure or union is outside the slice (C17 6.2.7p1 compares them across units, and the frontend keeps only the effective alignment)"
        | .brace => "a brace in the arguments of an attribute is outside the slice (it could define a structure or union whose members' alignment specifiers the driver's scan would not see)" }

/-- Issue #19: the options among the code-generation flags `maps`
(`Codegen.prefixMaps`) that map the file names `__FILE__`,
`__BASE_FILE__`, `__FILE_NAME__` and `__builtin_FILE ()` expand to:
`-fmacro-prefix-map=` and `-ffile-prefix-map=` (`-fdebug-prefix-map`
maps only debug information). The frontend's preprocessor applies none,
so C input under one is refused: whether a map changes a name the unit
expands cannot be told reliably from the preprocessed text (an
expansion need not leave the name in the code, as in `#include
__FILE__`; GCC maps `__FILE_NAME__`'s base name on its own; a `#line`
name is decoded by GCC's rules). -/
def macroPrefixMaps (maps : Array String) : List String :=
  maps.toList.filter fun a => a.startsWith "-fmacro-prefix-map=" || a.startsWith "-ffile-prefix-map="

/-- The environment variables with which GCC's preprocessor writes a
dependency file that no option names. -/
def depEnvVars : List String := ["DEPENDENCIES_OUTPUT", "SUNPRO_DEPENDENCIES"]

/-- The first of `depEnvVars` set in this process's environment, to any
value, the empty one included (issue #65: GCC then tries to open the
dependency file of the empty name), which the frontend's host
preprocessor inherits (its `ExternalCpp.childEnv` does not clear them),
so that it would write (or append to) the dependency file named there,
or fail. -/
def depEnvSet (getEnv : String → IO (Option String) := fun v => IO.getEnv v) : IO (Option String) := do
  for v in depEnvVars do
    if (← getEnv v).isSome then return some v
  return none

/-- Is the preprocessed line `l` a `#pragma` the host GCC may have left
for a `_Pragma` of a `u8`, `u` or `U` string literal (GCC 11 and 14 at
least): it keeps the prefix's tail and the opening quote and drops the
closing one, so `_Pragma(u8"pack(1)")` gives `#pragma 8"pack(1)` and
`_Pragma(u"x")` `#pragma "x` (C17 6.10.9p1 drops the prefix and the
quotes, then tokenizes the rest, comments included). Such a text cannot be
told from a valid one by its tokens (`_Pragma(u"a\" '\"'")` gives the
valid `#pragma "a" '"'`), so every pragma whose text starts with `"` or
`8"` is refused, valid ones too; any other pragma, `#pragma 123` say, is
the frontend's to take or ignore (C17 6.10.6p1). (`L"…"` is destringized
correctly.) -/
def badPragma? (l : String) : Bool :=
  let t := l.trimAsciiStart.toString
  if !t.startsWith "#pragma" then false else
  let r := (t.drop 7).toString
  if !(r.isEmpty || r.front == ' ' || r.front == '\t') then false else
  let r := r.trimAsciiStart.toString
  -- (Any prefix of a string literal, C17 6.4.5: L, u, U and u8 too;
  -- Codex round 14 on PR #213.)
  r.startsWith "\"" || r.startsWith "8\"" || ["L\"", "u\"", "U\"", "u8\""].any (fun p => r.startsWith p)

/-- Why the host preprocessor whose predefined macros under `flag` are
`dm` (its `-dM` output) cannot preprocess C23 for `-std={name}`: its
`__STDC_VERSION__` is below C23's `202311L` or missing; or it implements
`#embed` (`__STDC_EMBED_FOUND__`), whose result macros the pinned
lean-c-frontend's command undefines as the host's own (so `#if
__has_embed(...) == __STDC_EMBED_FOUND__` would take the wrong arm;
Codex round 6 on PR #213); or it does not, and then nothing defines the
result macros C23's `#embed` has, which a name formed by `##` can reach
(Codex rounds 14 and 15 on PR #213): C23 with C input is refused on every
host. -/
def c23DefinesRefusal (name path flag dm : String) : Option String :=
  let defs := (dm.splitOn "\n").filterMap fun l =>
    match l.trimAscii.toString.splitOn " " with
    | "#define" :: n :: v => some (n, " ".intercalate v)
    | _ => none
  match (defs.lookup "__STDC_VERSION__").bind fun v => (v.dropEnd 1).toString.toNat? with
  | some v =>
    if v < 202311 then
      some s!"lean-cc: {path}: '-std={name}' is not supported with C input on this host: its preprocessor gives __STDC_VERSION__ {v}L under '{flag}', below C23's 202311L, so it would not preprocess the unit as C23 (decision 43)"
    else if (defs.lookup "__STDC_EMBED_FOUND__").isSome then
      some s!"lean-cc: {path}: '-std={name}' is not supported with C input on this host: its preprocessor implements #embed (__STDC_EMBED_FOUND__ under '{flag}'), whose result macros lean-c-frontend's preprocessing command removes; not supported"
    else
      some s!"lean-cc: {path}: '-std={name}' is not supported with C input on this host: its preprocessor does not implement #embed (no __STDC_EMBED_FOUND__ under '{flag}'), so nothing defines the result macros of C23's #embed; not supported"
  | none => some s!"lean-cc: {path}: the host preprocessor does not define __STDC_VERSION__ under '{flag}'"

/-- Under a C23 dialect, why the host preprocessor that preprocesses C
input (`cpp := .external`) cannot be used: its `__STDC_VERSION__` for that
`-std=` is below C23's `202311L` (GCC 11's `-std=c2x` gives `202000L`, and
its `#if` does not read `true` as 1), so the unit would be preprocessed as
another language than the one elaborated; or that it cannot be asked.
`none` for other dialects (decision 43: the pinned host gcc). -/
def c23HostRefusal (fo : CFrontend.Options) (path : String) : IO (Option String) := do
  unless fo.dialect.std == .c23 do return none
  -- The flags the frontend tries, in its order (`Dialect.hostStdFlags`:
  -- `-std=c23`, then `-std=c2x`); the first the host takes is the one used.
  for flag in fo.dialect.hostStdFlags do
    let out ← try
        -- Without implicit headers (`stdc-predef.h`) and include-path
        -- variables, which could define `__STDC_VERSION__` themselves.
        IO.Process.output { cmd := fo.hostCC, args := #[flag, "-nostdinc", "-dM", "-E", "-x", "c", "/dev/null"],
                            env := #[("CPATH", none), ("C_INCLUDE_PATH", none), ("CPLUS_INCLUDE_PATH", none), ("OBJC_INCLUDE_PATH", none), ("DEPENDENCIES_OUTPUT", none), ("SUNPRO_DEPENDENCIES", none)] }
      catch e => return some s!"lean-cc: {path}: cannot ask the host preprocessor for its C23 support: {e}"
    if out.exitCode != 0 then continue
    return c23DefinesRefusal fo.dialect.name path flag out.stdout
  return some s!"lean-cc: {path}: '-std={fo.dialect.name}' is not supported with C input on this host: its preprocessor takes none of {fo.dialect.hostStdFlags}"

/-- The name in a line marker's quoted string `cs` (after its opening
quote), with GCC's escapes (`\\`, `\"`, and `\n` for a newline: Codex
round 11 on PR #213) undone; any other escape is kept as written, so
the name it gives is not read and the unit is refused (`frontendSlice`). -/
def markerName (cs : List Char) : String := Id.run do
  let mut out := ""
  let mut esc := false
  for c in cs do
    if esc then
      out := if c == 'n' then out.push '\n' else if c == '\\' || c == '"' then out.push c else (out.push '\\').push c
      esc := false
    else if c == '\\' then esc := true
    else if c == '"' then return out
    else out := out.push c
  return out

/-- The files the line markers of a preprocessed text name as files GCC
opened (`# N "FILE" ...`), once each: the first marker's (the main file)
and those with flag 1 (entering a file; Codex round 9 on PR #213). A
`#line` directive's marker carries no flag 1, and names only a presumed
location (C17 6.10.4), so it is not read; GCC's pseudo-files
(`<built-in>`, `<command-line>`, unflagged) are not either. -/
def markerFiles (text : String) : List String :=
  let marks := (text.splitOn "\n").filterMap fun l =>
    if l.startsWith "# " then
      match l.toList.dropWhile (· != '"') with
      | _ :: rest =>
        let f := markerName rest
        -- The flags after the closing quote of the name, the line's last
        -- `"` (GCC writes one in the name as `\"`).
        some (f, (((l.splitOn "\"").getLast?.getD "").splitOn " ").contains "1")
      | [] => none
    else none
  -- A flagged entry is a file, whatever its name (a real `"<built-in>"`
  -- include; Codex round 10 on PR #213).
  let first := (marks.head?.toList.map (·.1)).filter fun f => f != "<built-in>" && f != "<command-line>"
  ((first ++ (marks.filter (·.2)).map (·.1)).filter (!·.isEmpty)).eraseDups

/-- `src` without its line splices as GCC 11 reads them: a backslash,
or the trigraph `??/` (C17 5.1.1.2p1 phase 1; in every dialect,
conservatively; Codex round 10 on PR #213), then any blanks (a GNU
extension), then a line end: `\n`, `\r\n` or a bare `\r` (Codex round 11). -/
def removeSplices (cs : ByteArray) : ByteArray := Id.run do
  -- (Bytes, not characters: a file is read whole, and a list of
  -- characters per byte would cost several times its size; Codex round 17
  -- on PR #213.)
  let mut out : ByteArray := ByteArray.emptyWithCapacity cs.size
  let mut i := 0
  while i < cs.size do
    let bs := if cs[i]! == 92 then 1
      else if cs[i]! == 63 && i + 2 < cs.size && cs[i + 1]! == 63 && cs[i + 2]! == 47 then 3 else 0
    if bs > 0 then
      let mut j := i + bs
      while j < cs.size && (cs[j]! == 32 || cs[j]! == 9 || cs[j]! == 12 || cs[j]! == 11) do j := j + 1
      if j < cs.size && (cs[j]! == 10 || cs[j]! == 13) then
        i := if cs[j]! == 13 && j + 1 < cs.size && cs[j + 1]! == 10 then j + 2 else j + 1
        continue
    out := out.push cs[i]!
    i := i + 1
  return out

/-- Whether the byte `c` is a hexadecimal digit. -/
def hexByte (c : UInt8) : Bool := (48 ≤ c && c ≤ 57) || (97 ≤ c && c ≤ 102) || (65 ≤ c && c ≤ 70)

/-- The length of the universal character name at `j` in `cs` (C17
6.4.3: `\u` and four hexadecimal digits, `\U` and eight), or 0. -/
def ucnLen (cs : ByteArray) (j : Nat) : Nat :=
  let hex (k : Nat) : Bool := k < cs.size && hexByte cs[k]!
  if j + 1 < cs.size && cs[j]! == 92 then
    if cs[j + 1]! == 117 && (List.range 4).all (hex <| j + 2 + ·) then 6
    else if cs[j + 1]! == 85 && (List.range 8).all (hex <| j + 2 + ·) then 10
    else 0
  else 0

/-- Whether the byte `c` can continue a C identifier: a byte of an extended
character too (any above ASCII; `élifdef` is another name; Codex round 12
on PR #213). -/
def identByte (c : UInt8) : Bool :=
  -- (`$` too, which GCC takes in identifiers: `elifdef$aux` is one name;
  -- Codex round 18 on PR #213.)
  (48 ≤ c && c ≤ 57) || (65 ≤ c && c ≤ 90) || (97 ≤ c && c ≤ 122) || c == 95 || c == 36 || c ≥ 128

/-- A use in the source text `src` of what the host preprocessor does not
take as lean-c-frontend's own did in every dialect lean-cc accepts (Codex
round 8 on PR #213): `#elifdef` and `#elifndef`, which GCC 11 skips
outside C23 (so `#if 0` … `#elifdef D` … `#else` takes the `#else` arm),
and `__has_embed` and `#embed`'s result macros (`__STDC_EMBED_…`), which
lean-c-frontend's command removes. Any occurrence of one of those names
as a whole identifier counts, after line splices are removed: in
comments, skipped lines and strings too, and whatever spells the `#`
(`#/**/elifdef`, `%:elifdef`; Codex round 9), conservatively. -/
def gnuDirectiveUseBytes? (src : ByteArray) : Option String := Id.run do
  -- Without a leading UTF-8 byte order mark, which GCC drops (Codex round
  -- 19 on PR #213).
  let src := if src.size ≥ 3 && src[0]! == 0xEF && src[1]! == 0xBB && src[2]! == 0xBF then src.extract 3 src.size else src
  let cs := removeSplices src
  let pre := "__STDC_EMBED_".toUTF8
  let mut i := 0
  while i < cs.size do
    if identByte cs[i]! && (i == 0 || !identByte cs[i - 1]!) then
      -- The whole identifier, universal character names in it too (C17
      -- 6.4.2.1: `elifdef\u00e9` is another name, `__STDC_EMBED_\u00e9`
      -- still starts with the prefix; Codex rounds 11 and 12), complete
      -- ones only (`elifdef\unrelated` is `elifdef`; Codex round 13).
      let mut j := i
      while j < cs.size && (identByte cs[j]! || ucnLen cs j > 0) do
        j := if identByte cs[j]! then j + 1 else j + ucnLen cs j
      let w := cs.extract i j
      let name : Unit → String := fun _ =>
        (String.fromUTF8? w).getD (String.ofList (w.toList.map fun c => Char.ofNat c.toNat))
      if w == "elifdef".toUTF8 then return some "#elifdef"
      if w == "elifndef".toUTF8 then return some "#elifndef"
      if w == "__has_embed".toUTF8 then return some "__has_embed"
      if w.size ≥ pre.size && w.extract 0 pre.size == pre then return some (name ())
      i := j
    else i := i + 1
  return none

/-- `gnuDirectiveUseBytes?` of a string's UTF-8 bytes. -/
def gnuDirectiveUse? (src : String) : Option String := gnuDirectiveUseBytes? src.toUTF8

/-- Elaborate the C file `path` and check it against the first slice.
Diagnostics go to standard error. The result is the elaborated program
when it is in the slice, and an error otherwise. Refused while a
variable of `depEnvVars` is set (`depEnvSet`): the frontend's host
preprocessor would write the dependency file it names, which nothing
asked for. The driver refuses such a build before any step runs
(`checkDepEnv`, with its own message); this guard covers every other
caller, `--check-image --c-unit` and `--emit-c-unit` among them (PR 21's
eleventh review). `getEnv` reads the environment (the tests give
another). -/
def frontendSlice (fo : CFrontend.Options) (path : String)
    (getEnv : String → IO (Option String) := fun v => IO.getEnv v) (markerDir : String := "")
    (macroMaps : List String := []) (checked? : Option ExternalCpp.CheckedEnv := none) :
    IO (Except String Ast.Program) := do
  if let some m := macroMaps.head? then
    return .error s!"lean-cc: {path}: '{m}' is not supported with C input: lean-c-frontend's preprocessor does not apply it to the names __FILE__ expands to (issue #19)"
  if let some v ← depEnvSet getEnv then
    return .error s!"lean-cc: {path}: the environment variable {v} is set: lean-c-frontend's host preprocessor would write the dependency file it names, which this invocation does not ask for; unset it"
  if let some e ← c23HostRefusal fo path then return .error e
  -- (The invocation's own probe for these options, if it ran one: Codex
  -- round 13 on PR #213.)
  let checked ← match checked? with
    | some c => pure c
    | none => match ← ExternalCpp.probeChecked fo with
      | .error d => return .error s!"lean-cc: {path}: the frontend's preprocessor probe failed: {d.message} [{d.id}]"
      | .ok c => pure c
  -- The frontend always reports its warnings to us (it drops them under
  -- its `noWarnings`); `-w` only hides them from the output.
  -- `elaborateFile`, keeping the files that the preprocessor flags as
  -- system headers, which the intake needs (`Slice.prune`).
  let fo' : CFrontend.Options := { fo with noWarnings := false }
  -- `parseFile`, keeping the preprocessed text for the check of folded
  -- remainders (`FoldedRem.foldedRemsIn`).
  let (pdiags, text?) ← preprocessFile checked fo' path
  if let some text := text? then
    -- The host GCC destringizes `_Pragma(u8"pack(1)")` (also `u"…"`,
    -- `U"…"`) into `#pragma 8"pack(1)` instead of dropping the prefix (C17
    -- 6.10.9p1), and the frontend then ignores a pragma it would have
    -- acted on or refused: such a pragma is refused (`badPragma?`).
    if let some l := (text.splitOn "\n").find? (badPragma? ·) then
      return .error s!"lean-cc: {path}: the host preprocessor gave the pragma '{l.trimAscii}', which starts with a string literal: it may be a _Pragma of a u, U or u8 string literal that the host preprocessor did not destringize as C17 6.10.9p1 requires, which cannot be told from a pragma written so; a pragma starting with a string literal is not supported"
    -- The files the unit read, checked for what the host preprocessor
    -- takes otherwise (`gnuDirectiveUse?`), but the frontend's own headers.
    let own := checked.env.frontendIncludeDir
    -- The main source by its path too (a marker name can hold a newline;
    -- Codex round 10 on PR #213). The frontend's own headers are skipped
    -- by a name under its directory with no `..` in it.
    for f in (path :: markerFiles text).eraseDups do
      unless !own.isEmpty && f.startsWith (own ++ "/") && !((f.splitOn "/").contains "..") do
        -- A relative name is the preprocessor's, which ran in `markerDir`
        -- for a replay (Codex round 9 on PR #213).
        let rf := if markerDir.isEmpty || f.startsWith "/" then f else markerDir ++ "/" ++ f
        -- Not a file to open twice (a FIFO the preprocessor read would
        -- block the scan: Codex round 13 on PR #213).
        if let some m ← (try some <$> (System.FilePath.mk rf).metadata catch _ => pure none) then
          unless m.type == .file do
            return .error s!"lean-cc: {path}: {f}, a file the unit read, is not a regular file, which the check for directives the host preprocessor does not take in every dialect cannot read again; not supported"
        match ← (try some <$> IO.FS.readBinFile rf catch _ => pure none) with
        | some b =>
          -- GCC 11 reads a NUL between a backslash and a line end as
          -- padding of a line splice, which the scan does not follow
          -- (Codex round 15 on PR #213): a NUL byte anywhere is refused.
          if b.data.contains 0 then
            return .error s!"lean-cc: {path}: {f}, a file the unit read, has a NUL byte, which the check for directives the host preprocessor does not take in every dialect does not read as GCC 11 does; not supported"
          if let some w := gnuDirectiveUseBytes? b then
            return .error s!"lean-cc: {path}: {f} uses {w}, which the host preprocessor does not take in every dialect as lean-c-frontend's own preprocessor did (GCC 11 skips #elifdef and #elifndef outside C23, and lean-c-frontend's command removes #embed's result macros); not supported"
        -- A file the unit read that cannot be read here is not passed
        -- over (a marker name with an escape, a header removed since, or a
        -- line marker written in the source naming no file; Codex rounds
        -- 11 to 13 on PR #213).
        | none =>
          unless path == "-" && (f == "-" || f == "<stdin>") do
            return .error s!"lean-cc: {path}: cannot read {f}, a file the unit read, to check it for directives the host preprocessor does not take in every dialect; not supported"
    -- (A name of #embed's result macros formed by `##` is not
    -- refused: C17 has no such macros, so the host's reading of it, an
    -- identifier that is no macro, is C17's; C23 is refused on every host,
    -- `c23DefinesRefusal`. Codex rounds 14 and 15 on PR #213.)
    -- A GNU `case` range the frontend found empty before converting its
    -- endpoints is dropped from the elaborated program (`Driver.CaseRange`,
    -- kim-em/lean-c-frontend#92): every one is refused, before elaboration,
    -- whose diagnostics for the range (a duplicate case, say) it would
    -- otherwise meet first.
    if let some pos := (CaseRange.caseRangesIn fo'.dialect (displayName path) text).head? then
      return .error s!"{pos}: error: a GNU case range (case lo ... hi) is outside the slice: the frontend tests it for emptiness before converting its endpoints to the controlling type, and drops it (kim-em/lean-c-frontend#92) [slice.case-range]\nlean-cc: {path}: outside the slice (1 reason above)"
  let r : FrontendResult := match text? with
    | none => { diagnostics := pdiags, tu := none }
    | some text =>
      let (tu, ds, sys) := Syntax.parseTextFull fo'.dialect (displayName path) text
      { diagnostics := pdiags ++ ds, tu := some tu, systemFiles := sys }
  let (ds, p?) : Array Diagnostic × Option Ast.Program := match r.tu with
    | some tu =>
      if r.diagnostics.any (·.severity == Severity.error) then (r.diagnostics, none) else
      let (p, ds) := Elab.elaborate fo' r.systemFiles tu
      (r.diagnostics ++ ds, some p)
    | none => (r.diagnostics, none)
  for d in shownDiagnostics fo.noWarnings ds do IO.eprintln d.render
  let some p := p? | return .error s!"lean-cc: {path}: rejected by lean-c-frontend"
  if ds.any (·.severity == .error) then return .error s!"lean-cc: {path}: rejected by lean-c-frontend"
  -- C17 6.8.5p3, which elaboration erases for function declarators.
  let fds := match r.tu with
    | some tu => forDeclFunctions tu
    | none => #[]
  if !fds.isEmpty then
    for d in fds do IO.eprintln d.render
    return .error s!"lean-cc: {path}: violates a constraint (C17 6.8.5p3) that the elaborated program no longer shows"
  -- The frontend's independent checker (its `WellTyped` judgement, which
  -- `lean-cfront` runs on every output): a failure is a bug in the
  -- elaborator, so the program is refused rather than trusted.
  if let .error e := Check.checkWellTyped fo.target p then
    let at_ := match e.loc with
      | some l => toString l ++ ": "
      | none => ""
    return .error s!"lean-cc: {path}: {at_}the frontend's checker rejects the elaborated program ({e.msg}); this is a bug in lean-c-frontend"
  if ds.any (·.id == "const.overflow") then
    return .error s!"lean-cc: {path}: a constant expression overflows (C11 6.6p4); the frontend folded it, so it is outside the verified subset"
  -- The elaborator drops the warnings of system headers, and user code
  -- can pass for one (a system macro expanded into it, `#line`, a line
  -- marker in the source), so the overflow check is made again with no
  -- system headers, and an overflow anywhere is refused (`Driver.Overflow`).
  -- Without the system headers' leniency the second pass may stop at an
  -- error before an overflow: then the check fails closed.
  match Overflow.overflowIn fo' (displayName path) (text?.getD "") ds with
  | .overflow d =>
    return .error s!"lean-cc: {path}: a constant expression overflows (C11 6.6p4){(d.range.map fun r => s!" at {r.start}").getD ""}; the frontend folded it, so it is outside the verified subset (checked in system headers too)"
  | .incomplete d =>
    return .error s!"lean-cc: {path}: the check for overflowing constant expressions (C11 6.6p4) could not be completed: the program depends on the leniency the frontend gives system headers, and elaborated without it, it is rejected ({d.render}); outside the verified subset"
  | .clean => pure ()
  -- A remainder the frontend folded is refused, whatever its fold checks
  -- (C17 6.5.5p6; `Driver.FoldedRem`).
  if let some pos := (FoldedRem.foldedRemsIn fo'.dialect (displayName path) (text?.getD "") p).head? then
    return .error s!"lean-cc: {pos}: a '%' (or '%=') that the program does not evaluate at run time is outside the verified subset: lean-cc conservatively refuses every one the frontend folds in a constant expression, rather than depend on how completely its fold checks for undefined behaviour (C17 6.5.5p6), and one in an operand that is never evaluated (as of sizeof), which is discarded"
  -- A pointer converted to `_Bool` in a static initialiser is folded
  -- without checking its arithmetic (`Driver.BoolInit`).
  if let some pos := (BoolInit.boolInitPtrsIn fo'.dialect (displayName path) (text?.getD "") p).head? then
    return .error s!"lean-cc: {pos}: this token of the initialiser of an integer, structure or union object with static storage could convert a pointer to _Bool, which the frontend folds without checking its arithmetic (C17 6.5.6p8) or the overflow of its index, so it could hide undefined behaviour; outside the verified subset (a _Bool's static initialiser may have only integer and character constants and operators, another integer object's no identifier and no _Bool or typeof keyword (_Bool, C23 bool, typeof, typeof_unqual, GNU __typeof__ or __typeof) outside the operand of sizeof or an alignof, a structure or union's none of those keywords and no typedef name of _Bool)"
  -- The unit without the unused definitions of system headers is the one
  -- checked against the slice and the one returned for compilation.
  -- The intake's decision is the one `lower` makes (`Compile.sourceCheck`,
  -- the one function both call, so the two cannot drift apart): exactly
  -- the accepted set of `TotalIntakeStatement`, Intake ∧ Bounds ∧ Names
  -- (`Main.sourceCheck_ok_iff`).
  let q := VerifiedCC.Frontend.Slice.prune r.systemFiles.contains p
  -- A designator in the initialiser of an automatic object with a volatile
  -- part: the frontend emits its steps in layout order, not the list's
  -- (`Driver.VolInit`). Checked of the pruned unit, so that an unused
  -- definition in a system header (a `static inline` helper) cannot refuse
  -- a unit that does not use it.
  if let some pos := (VolInit.volDesignatorsIn fo'.dialect (displayName path) (text?.getD "") q).head? then
    return .error s!"{pos}: error: a designator in the initialiser of an automatic object with a volatile part is outside the slice: the frontend orders the initialisation by the object's layout, not by the initialiser list (C17 6.7.9p19), so its volatile writes could be made out of order [slice.volatile-designator]\nlean-cc: {path}: outside the slice (1 reason above)"
  -- `WellTyped` is a premise of the theorems for the unit compiled: check
  -- it of the pruned unit too (removing unused definitions should keep it).
  if let .error e := Check.checkWellTyped fo.target q then
    return .error s!"lean-cc: {path}: the frontend's checker rejects the unit without its unused header definitions ({e.msg}); this is a bug in lean-cc's intake"
  match VerifiedCC.Compile.sourceCheck q with
  | .ok () =>
    -- Alignment specifiers of members, which the elaborated unit no
    -- longer shows (`alignedMemberAt`).
    let rs := match r.tu with
      | some tu => alignedMemberRejections r.systemFiles.contains tu
      | none => #[]
    if rs.isEmpty then return .ok q else return .error (intakeMessage path (.rejected rs))
  | .error e => return .error (intakeMessage path e)

end Driver
