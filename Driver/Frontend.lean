/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import Driver.Args
import Driver.Refusal
import Driver.FoldedRem
import Driver.BoolInit
import Driver.GnuFold
import Driver.VisAttr
import Driver.VolInit
import Driver.AlignofComma
import Driver.CaseRange
import Driver.PlacementAttr
import Driver.NoreturnAttr
import Driver.Overflow
import LeanCFrontend.Frontend
import LeanCFrontend.Check.Checker
import LeanCFrontend.Syntax.Print
import LeanCFrontend.Syntax.Lexer
import VerifiedCCSpec.Frontend.Slice
import VerifiedCC.Compile.Lower
import VerifiedCC.Target.ImageCheck
import VerifiedCCSpec.C.LinkAttrs

/-!
# C input through `lean-c-frontend`

A `.c` input is preprocessed, parsed and elaborated by `lean-c-frontend`
(`frontendSlice`: with the built-in preprocessor, the frontend's
`InternalCpp.runCore` with a read hook for the `<threads.h>` check
(`withThreadsCheck`), with the host's (`--cpp=external`), `preprocessFile`,
a C99 unit refused before it; then `Syntax.parseTextFull`, then the driver's refusal of a C99 unit that
read the system `<threads.h>` (`threadsHeaderIn`) and its scan of the
preprocessed text for a GNU case range, `[slice.case-range]`, both
before elaboration, then `Elab.elaborate`, after which the driver's other checks run on the
syntax tree and the elaborated program; with its built-in
preprocessor, its default;
the host `gcc` is the frontend's probe of the host compiler, and does the
driver's explicit preprocessing, `-E`, `-M` and `-MM`), and the elaborated program is then checked against the
source domain: the decidable source predicates that `lower` itself
decides (`Compile.sourceCheck`: the first slice, `Slice.check`, its
bounds, `Bounds.check`, its symbol names, `Names.check`, and the facts
`Typed` and `Scoped`; exactly the accepted set of
`Main.TotalIntakeStatement`, `Main.sourceCheck_ok_iff`), so that
`-fsyntax-only` accepts exactly what compilation does not reject. Before that, the
frontend's own checker (`LeanCFrontend.Check.checkWellTyped`, the `WellTyped`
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
is read after the command line and would override it. So is a `-D` of
`_FORTIFY_SOURCE` beside a `-D` of `__OPTIMIZE__`, whatever their values
(`fortifyArg?`), conservatively: with both positive, glibc fortifies the
library calls, whose checks abort some calls C17 defines. The dependency
file (`-MD`, `-MMD`, `-MF`, ...) is written from the files this
preprocessing reads (`Intake.reads`; `Driver/DepFile.lean`, issue #540);
`-save-temps`' `.i` and `-H`'s include tree come from the host
preprocessor, in a side pass of their own (`Driver/Build.lean`), the
frontend still reading the C source; with `-fsyntax-only`, which writes
nothing, the dependency options and `-save-temps` are refused
(`Driver/Main.lean`).

A `for` clause 1 may declare only objects with storage class `auto` or
`register` (C17 6.8.5p3). The frontend rejects an explicit other storage
class, and a clause 1 that declares no object at all
(`for (int f(void); 0;)`, through a `typedef` name or `typeof` too:
`[stmt.for-decl]`, "declares no object"). But it elaborates a function
declarator beside an object (`for (int x = 0, g(void); ...)`) to the
object alone, so the elaborated loop no longer shows it. After an
elaboration without errors, `lean-cc` checks the syntax tree the
frontend kept and rejects every function declarator of a clause 1 in
the statements its walk reaches (`forDeclFunctions`, `[stmt.for-decl]`;
it does not descend into expressions, so a `for` inside a statement
expression is not checked, issue #316): directly, or whose type may be
a function type through a `typedef` name (by name, whatever its scope)
or `typeof`. With the pinned frontend this check decides the mixed
declarations; a clause 1 of functions only never reaches it, the
frontend having rejected it already.

The program returned for compilation is the one checked against the slice:
the elaborated unit without the unused definitions with internal linkage of
system headers (`Slice.intake`, `Slice.prune`), which the frontend's
`WellTyped` checker must also accept. Flags that only
change the host compiler's own predefined macros (`-O…`, ...) do not
reach the frontend, whose predefined macros are its own
(`docs/PREPROCESSING.md` of `lean-c-frontend`), except the code model's:
the code-model flags select `__pie__`, `__PIE__`, `__pic__` and
`__PIC__` (`pieMacros`: all four under PIE, `__pic__` and `__PIC__`
alone under `-fpic` or `-fPIC`), which the frontend leaves undefined.
-/

namespace Driver

open LeanCFrontend

/-- The name of the macro of a `-D` argument (`N`, `N=v` or `N(x)=v`) or
a `-U` argument, as gcc reads it (`macroOperandName`: `-U ' /**/N'`
names `N`, so that the checks of protected macros see the name the
frontend applies; #187's thirteenth review), or the text before any `=`
or `(` when it names none. -/
def macroName (arg : String) : String :=
  let n := macroOperandName arg
  if n.isEmpty then String.ofList (arg.toList.takeWhile fun c => c != '=' && c != '(') else n

/-- The macros that the frontend's force-included header
(`LeanCFrontend.Headers.features`, `__lean_cfront_features.h`) defines or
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
refused when compiling, as the driver reserves these names to keep the
profile's definitions and omissions (`-U__STDC_IEC_559__` too).
Where the host's side pass runs (`-save-temps`' `.i`, `-H`'s list), an
override could also make it follow another branch than the compiled
program: for a source that does not include `stdc-predef.h` itself
(through `<features.h>`, say), the host's implicit include would derive
`__STDC_IEC_559__` from `-D__GCC_IEC_559=2`, which the frontend (without
that implicit include) would not. (The dependency file of compiled C
lists the frontend's own reads, issue #540.) -/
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
def pthreadFirst (pthread : Bool) (f : LeanCFrontend.Options) : LeanCFrontend.Options :=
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
preprocessing pass predefines the same (`profileCppArgs`).

Also refused by the profile, for now:
* `alloca` (lean-c-frontend#365): `__builtin_alloca`, its variants and
  GCC's `alloca` spelling of it, which the compiler does not admit
  until milestone 9 (the semantics has rules for the plain node since
  its 7c-1, none for the aligned variants). With the class selected, the frontend's preprocessor
  gives `__has_builtin` 0 for the three builtins, so a program's
  `#if __has_builtin(__builtin_alloca)` fallback is taken; the slice
  refuses the node too (`slice.builtin`);
* `nestedTagBody` (lean-c-frontend#361, a stopgap of its #347): a tag
  body in the operands of the atomic builtins, which the frontend
  elaborates out of source order (the memory order before the value), and
  a tag body or a named tag reference in `__builtin_va_start`'s operands
  after the first, which C23 discards with their declarations (in C17
  the frontend elaborates the operand, to check C17 7.16.1.4p4's last
  named parameter), so that their scope is not misread (#844);
* `arraySelfInit`, the stopgap's other class, which since
  lean-c-frontend#371 refuses nothing; kept so that it refuses again if
  the frontend ever gives it cases. -/
def frontendProfile : LeanCFrontend.Profile :=
  .ofList [.annexF, .vla, .atomics, .alloca, .nestedTagBody, .arraySelfInit]

/-- The macros the driver defines for the frontend, before the user's:
`__STDC_NO_COMPLEX__` (see `frontendProfile`) and `__STDC_NO_THREADS__`
(C17 6.10.8.3): the slice has no thread-local storage (`slice.global`),
so a program that has a fallback without `<threads.h>`'s facilities
selects it. -/
def frontendMacros : Array LeanCFrontend.MacroOption := #[.define "__STDC_NO_COMPLEX__=1", .define "__STDC_NO_THREADS__=1"]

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

/-- The first `-D` of `_FORTIFY_SOURCE`, as written, where `args` also
has a `-D` of `__OPTIMIZE__`, joined or separate, whatever their values
and order and any `-U`. glibc's `<features.h>` fortifies the library
calls (`__USE_FORTIFY_LEVEL`) only for a `_FORTIFY_SOURCE` and an
`__OPTIMIZE__` above 0, and the frontend predefines no `__OPTIMIZE__`
(docs/DRIVER.md), so the command line is the one route a program may
take there without defining a reserved identifier itself (C17 7.1.3p2).
A fortified call is a call of a checking function (`__printf_chk`),
whose checks abort some calls C17 defines (docs/design/HARDENING.md,
section 3): refused until those checks have exact contracts. -/
def fortifyArg? (args : List String) : Option String :=
  let ds := macroOperandsOf ["-D"] args
  if ds.any (fun (_, v) => macroName v == "__OPTIMIZE__") then
    (ds.find? fun (_, v) => macroName v == "_FORTIFY_SOURCE").map fun (_, v) => s!"-D{v}"
  else none

/-- The first `-D` or `-U` operand, in command-line order, with a newline
or carriage return, with its option, which lean-cc refuses with C input:
gcc's preprocessor reads the operand as lines, so that the rest after the
break is usually a line of its own (though it stays part of a comment
that the break falls in), while lean-c-frontend reads the whole operand,
so that the two can define or undefine different macros, or the same
macro differently (the coordinator, on #187's twenty-fourth review). -/
def lineBreakOperand? (args : List String) : Option (String × String) :=
  (macroOperandsOf ["-D", "-U"] args).find? fun (_, v) => v.contains '\n' || v.contains '\r'

/-- The first `-D` or `-U` operand, in command-line order, with a
delimited (`\u{...}`) or named (`\N{...}`) universal character name
anywhere, in its name or its value, with its option, which lean-cc
refuses with C input. In a GNU dialect lean-c-frontend reads a delimited
one in a macro's name (`-DM\u{e9}=9` defines `Mé`), while lean-cc's own
reading of the operand's name (`macroOperandName`, `undefName`, and the
checks that use them) knows only `\uXXXX` and `\UXXXXXXXX`, so the two
could take different names (a `-U` that leaves the `-D`'s macro
defined); lean-c-frontend refuses a named one in an identifier. -/
def delimitedUcnOperand? (args : List String) : Option (String × String) :=
  (macroOperandsOf ["-D", "-U"] args).find? fun (_, v) =>
    (v.splitOn "\\u{").length > 1 || (v.splitOn "\\N{").length > 1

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
`__PIE__`, each `level`, for `-fpie` (1) or `-fPIE` (2); for `-fpic` (PIC
level `pic` 1) or `-fPIC` (2) without PIE, `__pic__` and `__PIC__` only,
each `pic`; none when the last of the eight code-model flags is one of
the four cancellations (`-fno-pie`, `-fno-PIE`, `-fno-pic`,
`-fno-PIC`: level 0). With no code-model flag the level is
the host gcc's compile default (`Options.hostPieLevel`), so the host
preprocessing pass, which gets the user's flags and gcc's own default,
agrees. -/
def pieMacros (level pic : Nat) : Array LeanCFrontend.MacroOption :=
  if level != 0 then
    #["__pic__", "__PIC__", "__pie__", "__PIE__"].map fun m => .define s!"{m}={level}"
  else if pic != 0 then #["__pic__", "__PIC__"].map fun m => .define s!"{m}={pic}"
  else #[]

/-- The edition of C (`VerifiedCC.C.Std`) the options `o` compile C input
under (`editionOf` of `-std=`), or the refusal of the dialect when it is
none (a C23 mode, `c23Std`; `dialectRefusal`). A dialect forwarded to the preprocessor
(`-Wp,-std=…`, `-Xpreprocessor -std=…`) is refused unless it is a C99 or
C17 mode too: the host's preprocessor of `-E`, `-M` and `-MM` reads it,
and a compile refuses forwarding with C input (`frontendOptions`). Every
path that reads C input asks it (`frontendOptions`, and through it the
separate-link replay, `CUnit.replayOptions`; `planPreprocess`); assembly
with preprocessing does not, and its preprocessor is the host's. -/
def cEdition (o : Options) : Except String VerifiedCC.C.Std := do
  -- The forwarded words as the preprocessor reads them, with their
  -- operands (`parseCppForwarded`): in `-Wp,-MT,-std=c23` the dialect-like
  -- word is `-MT`'s target, not a dialect.
  -- The origin blamed is that of the parsed occurrence, found by its
  -- position among the forwarded words (each `Arg` records the words it
  -- read), not by its text: in `-Wp,-MT,-std=c23 -Xpreprocessor -std=c23`
  -- the first `-std=c23` is `-MT`'s target and the second the dialect.
  let mut i := 0
  for a in (parseCppForwarded o.cppFwd.toList).toOption.getD [] do
    if let some w := a.name? then
      if w.startsWith "-std=" && (editionOf (some (dropS w 5))).isNone then
        let src := match o.cppFwd[i]? with
          | some (w', s) => if w' == w then s else w
          | none => w
        throw ((dialectRefusal (dropS w 5)).replace s!"'-std={dropS w 5}'" s!"'{src}'")
    i := i + (match a with | .opt _ _ ws => ws.length | .operand _ => 1)
  match editionOf o.std with
  | some e => pure e
  | none => throw (dialectRefusal (o.std.getD ""))

def frontendOptions (o : Options) : Except String LeanCFrontend.Options := do
  discard <| cEdition o
  let dialect ← match o.std with
    | none => pure Dialect.default
    | some s => match Dialect.parse? s with
      | some d => pure d
      -- Every dialect with an edition is one the frontend parses.
      | none => throw (dialectRefusal s)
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
  if let some (f, v) := delimitedUcnOperand? o.cppArgs.toList then
    throw s!"lean-cc: {f} '{v.replace "\n" "\\n" |>.replace "\r" "\\r"}': a delimited or named universal character name (\\u\{...} or \\N\{...}) in a macro operand is not supported with C input (lean-c-frontend reads a delimited one in a macro's name, and lean-cc's checks of the operand's name do not, so lean-cc refuses either spelling anywhere in the operand)"
  if let some (a, n) := macroArgIn? profileMacroNames o.cppArgs.toList then
    throw s!"lean-cc: '{a}' is not supported with C input: '{n}' says what the verified subset leaves out (Annex F, C17 6.10.8.3), which lean-cc sets itself for both preprocessing passes"
  if let some (f, v) := lineBreakOperand? o.cppArgs.toList then
    throw s!"lean-cc: {f} '{v.replace "\n" "\\n" |>.replace "\r" "\\r"}': a newline or carriage return in a macro operand is not supported with C input (gcc's preprocessor reads the operand as lines and lean-c-frontend does not, so the two can read it differently)"
  if let some v := (undefOperands o.cppArgs.toList).find? (macroOperandName · == "") then
    throw (badUndef v)
  -- An unterminated comment after the name, which gcc refuses (#187's
  -- eighteenth review).
  -- C23's digit separators by the dialect (#187's twenty-seventh review;
  -- no C23 mode reaches here today, `cEdition`).
  let c23 := match dialect.std with | .c23 => true | _ => false
  if let some v := (undefOperands o.cppArgs.toList).find? (openComment c23) then
    throw s!"lean-cc: -U '{v}': unterminated comment, which gcc refuses"
  -- An invalid universal character name on the line (#187's
  -- twenty-third and twenty-sixth reviews).
  if let some v := (undefOperands o.cppArgs.toList).find? (badUcn c23) then
    throw s!"lean-cc: -U '{v}': a universal character name no identifier may hold (C17 6.4.3p2 forbids it, or Annex D does not list it), which gcc refuses"
  if let some a := fortifyArg? o.cppArgs.toList then
    throw s!"lean-cc: '{a}' with a -D of __OPTIMIZE__ is not supported with C input, whatever their values: the pair can make glibc's <features.h> fortify the library calls, whose checks abort some calls C17 defines (at level 2, a '%n' in a writable format, C17 7.21.6.1p8; docs/design/HARDENING.md), so lean-cc refuses it"

  if let some (a, n) := reservedMacroArg? o.cppArgs.toList then
    throw s!"lean-cc: '{a}' is not supported with C input: lean-c-frontend defines '{n}' itself (in its __lean_cfront_features.h, read after the command line), so the option would be overridden"
  let rec go : List String → LeanCFrontend.Options → Except String LeanCFrontend.Options
    | [], f => pure f
    | a :: rest, f =>
      -- `-pthread` is GCC's `-D_REENTRANT` at preprocessing (its Linux
      -- spec, `%{pthread:-D_REENTRANT}`; the link gets it separately),
      -- placed before every `-D` and `-U` of the user's, as GCC's
      -- `cpp_options` come before them: `-pthread -U_REENTRANT` and
      -- `-U_REENTRANT -pthread` both leave it undefined (`pthreadFirst`).
      if a == "-pthread" then go rest f
      -- `-fcommon` and `-fno-common`, the last given (`parse`).
      else if a == "-fcommon" then go rest { f with fcommon := true }
      else if a == "-fno-common" then go rest { f with fcommon := false }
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
  let macros := frontendMacros ++ pieMacros o.pieLevel o.picLevel
  let f ← go o.cppArgs.toList { dialect, noWarnings, hostCC := "gcc", profile := frontendProfile, macros }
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
open LeanCFrontend.Syntax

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
    | .paren _ _ d => declKind d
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
    | .paren _ _ d => declName? d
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
records a member's alignment requests (`Ast.Member.alignas`,
`Ast.Member.gnuAligned`) apart from its effective alignment
(`Ast.Member.align`), but the intake checks only the effective one
(`Slice.memberOk`) and the link check none of them (`C.CompMatch`,
through `C.memberMatch`), so
`_Alignas(4) int x` and `int x` look alike to the intake and to the link
check. The driver therefore refuses any alignment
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

/-- The rejections of `PlacementAttr.placementAttrsIn`: an attribute
that the frontend discards, of those listed in
`PlacementAttr.placementAttrs` (anywhere) and `PlacementAttr.pointerAttrs`
(after a pointer declarator's `*`, some of them refused conservatively,
where GCC ignores them too). -/
def placementRejections (d : LeanCFrontend.Dialect) (file text : String)
    (prov? : Option LeanCFrontend.InternalCpp.Provenance) : Array VerifiedCC.Frontend.Slice.Rejection :=
  (PlacementAttr.placementAttrsIn d file text prov?).toArray.map fun (pos, n, why) =>
    { id := "slice.placement-attribute", loc := some pos,
      message := s!"the attribute '{n}' is outside the slice: {why}" }

/-- The rejections of `NoreturnAttr.noreturnAttrsIn` and
`NoreturnAttr.builtinRefusals`: a `noreturn` that GCC can ignore (after
a possibly conflicting attribute, in a possible type position, on a
name GCC's built-in declaration gives a conflicting attribute, or on a
function named without a following `(`, whose type a typedef name or
`__typeof__` can give one), which the frontend may keep as a promise (a
`noreturn` in a typedef is refused though no function has it yet). `nr` is the C names and positions of
the unit's functions with the flag. -/
def noreturnRejections (d : LeanCFrontend.Dialect) (file text : String) (nr : List (String × SrcPos))
    (prov? : Option LeanCFrontend.InternalCpp.Provenance) (blockPos : Std.HashSet (String × Nat)) :
    Array VerifiedCC.Frontend.Slice.Rejection :=
  (NoreturnAttr.noreturnAttrsIn d file text (nr.map (·.1)) prov? blockPos ++ NoreturnAttr.builtinRefusals nr).toArray.map
    fun (pos, why) =>
    { id := "slice.noreturn-attribute", loc := some pos,
      message := s!"{why}; outside the slice until the frontend records only the effective promise" }

/-- The rejections of the feature queries on the attributes that
`PlacementAttr` refuses (`PlacementAttr.queryRefused`), once each per
distinct query (the built-in preprocessor caches each query's answer,
`none` included, `Engine.query`, so the host records each distinct query
once): a set refused conservatively, because the built-in
preprocessor answers some of its queries differently from GCC, though
it answers others as GCC does. -/
def queryRejections (qs : Array String) : Array VerifiedCC.Frontend.Slice.Rejection :=
  (qs.filterMap fun q => (NoreturnAttr.queryRefused q).map (q, ·)).map (fun (q, n) =>
    { id := "slice.noreturn-attribute", loc := none,
      message := s!"the preprocessor query {q} is outside the slice: it asks about the attribute '{n}', and the driver refuses every __has_attribute, __has_cpp_attribute or __has_c_attribute query on noreturn, and every scoped (gnu::, __gnu__::) or __has_cpp_attribute query on an attribute that can conflict with it, that lean-c-frontend's preprocessor evaluates, because their answers can differ from GCC's by GCC version and dialect (__has_attribute(noreturn) 1, GCC 14 202311; __has_c_attribute(noreturn) 202311, GCC 11.5 0; __has_attribute(gnu::pure) 0, GCC 1 in GNU17), so a unit could select a noreturn promise or a conflicting attribute that GCC does not see the same way (a plain __has_attribute on a conflicting attribute is answered 1, as GCC does); outside the slice until the frontend records only the effective promise" }) ++
  (qs.filterMap fun q => (PlacementAttr.queryRefused q).map (q, ·)).map fun (q, n) =>
    { id := "slice.placement-attribute", loc := none,
      message := s!"the preprocessor query {q} is outside the slice: it asks about the attribute '{n}', one the driver refuses (a placement attribute anywhere, a symbol attribute after a pointer declarator's '*'), and the driver refuses every __has_attribute, __has_cpp_attribute or __has_c_attribute query on such an attribute, unscoped or under gnu:: or __gnu__::, that lean-c-frontend's preprocessor evaluates except a plain __has_attribute that lean-c-frontend answers 1, because lean-c-frontend's preprocessor answers some of these queries differently from GCC (depending on GCC's version and dialect; it answers __has_attribute(noinit) with 0, GCC 11.5 and 14 with 1), so a unit could select different code from GCC's" }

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

/-- The system `<threads.h>` that a C99 unit reads, if any: the first (by
its spelling) of `files` (each a file whose contents the built-in
preprocessor read while preprocessing the unit's primary input, not
counting the initial load of that input, `readMain`, though a later read
of the same file, by `-include` say, counts; with its identity, `fileIdentity`, taken
just before and just after the read, a second entry when the two differ
(`threadsReadHook`); one that does not resolve stands for itself, by
its spelling) whose identity is among `sysHeaders` (those of `threads.h`
in the host's system include directories, the probed `#include <...>`
search list, probed with `CPATH` and `C_INCLUDE_PATH` cleared, which so
contribute no entries to it, though a directory the probe lists anyway,
`/usr/include` named in `CPATH` too, say, is still one of them:
`threadsSysHeaders`), which lean-cc refuses (decision 70(b);
docs/DRIVER.md, *`<threads.h>` in a C99 unit*): `<threads.h>` is C11's
thread support library (C11 7.26), which C99 does not have, so C99
supplies no ISO contract of its functions (docs/C-SEMANTICS.md,
*Edition-indexed library clauses*). Asked of the file read, however it
was included and spelled (`#include <threads.h>`, a wrapper header,
`-include`, an absolute or relative path, through a symbolic link) and
whatever conditional inclusion then keeps of it; a file whose identity
is that of no probed `threads.h` (a user's own `threads.h`, through
`-I` or beside the source) is not refused, whatever its contents say of
themselves (`#pragma GCC system_header`, `#line`), and one whose
identity is that of a probed one is, wherever it was found. -/
def threadsHeaderIn (d : LeanCFrontend.Dialect) (sysHeaders : List String)
    (files : List (String × String)) : Option String :=
  if d.std != .c99 then none else
  ((files.mergeSort (·.1 ≤ ·.1)).find? fun f => sysHeaders.contains f.2).map (·.1)

/-- The identity of the file `p` names, from this process's working
directory: its canonical absolute path (`IO.FS.realPath`: symbolic links,
`.` and `..` resolved), or `none` if it does not resolve. -/
def fileIdentity (p : String) : IO (Option String) := do
  try return some (← IO.FS.realPath p).toString catch _ => return none

/-- The identities (`fileIdentity`) of `threads.h` in the system include
directories `sysDirs`, for `threadsHeaderIn`; a directory without one
gives none. Taken in a C99 dialect only, before the unit is
preprocessed. -/
def threadsSysHeaders (d : LeanCFrontend.Dialect) (sysDirs : Array String) : IO (List String) := do
  if d.std != .c99 then return []
  sysDirs.toList.filterMapM fun dir =>
    fileIdentity (if dir.endsWith "/" then dir ++ "threads.h" else dir ++ "/threads.h")

/-- The built-in preprocessor's `readFile` (`base`) for the
`<threads.h>` check: when `sysThreads` (the probed headers' identities,
`threadsSysHeaders`) is not empty, each read that returns contents is
pushed to `ids` with the identity (`fileIdentity`) of its path as
observed just before and just after the read, both if they differ (a
path retargeted between the two counts as either file); a read that
returns none is not pushed. -/
def threadsReadHook (sysThreads : List String) (ids : IO.Ref (Array (String × String)))
    (base : String → IO (Option ByteArray)) (p : String) : IO (Option ByteArray) := do
  if sysThreads.isEmpty then return ← base p
  let i0 := (← fileIdentity p).getD p
  let c ← base p
  if c.isSome then
    let i1 := (← fileIdentity p).getD p
    ids.modify fun a => if i0 == i1 then a.push (p, i0) else (a.push (p, i0)).push (p, i1)
  pure c

/-- A preprocessing pass `run`, given the read hook to wrap its
`readFile` with (`threadsReadHook`), checked for `<threads.h>`: the
probed headers' identities (`threadsSysHeaders`) are taken before the
pass, the files read during it, and the result is the pass's with the
system header read, if any (`threadsHeaderIn`). -/
def withThreadsCheck {α : Type} (d : LeanCFrontend.Dialect) (sysDirs : Array String)
    (run : ((String → IO (Option ByteArray)) → String → IO (Option ByteArray)) → IO α) :
    IO (α × Option String) := do
  let sys ← threadsSysHeaders d sysDirs
  let ids ← IO.mkRef (#[] : Array (String × String))
  let a ← run (threadsReadHook sys ids)
  return (a, threadsHeaderIn d sys (← ids.get).toList)

/-- The refusal of a C99 unit that reads the system header `h`
(`threadsHeaderIn`). -/
def threadsRefusal (path h : String) : String :=
  s!"lean-cc: {path}: <threads.h> ({h}) is not supported in a C99 unit: it is the thread support library of C11 (C11 7.26), which C99 does not have; compile with -std=c11 or -std=c17 (or gnu11, gnu17)"

/-- The refusal of a C99 unit preprocessed by the host
(`--cpp=external`, for frontend API callers): the intake has no record
of the files whose contents that pass reads, so whether the unit reads
the system `<threads.h>` (`threadsHeaderIn`) cannot be told. -/
def threadsUnknownRefusal (path : String) : String :=
  s!"lean-cc: {path}: a C99 unit preprocessed by the host preprocessor (--cpp=external) is not supported: the intake has no record of the files that pass reads, so whether the unit reads <threads.h> (C11 7.26, which C99 does not have) cannot be told; use the built-in preprocessor"

/-- The symbols the unit `P` gives an explicit hidden visibility
attribute (`SymbolAttrs.visibility`, on a declaration or a definition). -/
def explicitHidden (P : Ast.Program) : Std.HashSet String :=
  let h := P.globals.foldl (fun h g => if g.attrs.visibility == some .hidden then h.insert g.symbol else h) {}
  P.functions.foldl (fun h f => if f.attrs.visibility == some .hidden then h.insert f.symbol else h) h

/-- The symbols a removed object definition's code refers to in what GCC
emits: the relocations of its flattened initialiser. Not the names of
its typed initialiser, which `Slice.globalRefs` counts so that the
pruning keeps what a kept typed initialiser names (#922): GCC folds a
typed-only name away (`static int *p = a ? 0 : (int *)0;` is eight zero
bytes, with no reference to `a`). -/
def emittedObjRefs (g : Ast.GlobalVar) : List String :=
  if g.status = .declaration then [] else match g.init with
    | some i => i.flat.toList.filterMap fun
      | .addr s _ => some s
      | _ => none
    | none => []

/-- **A hidden reference the pruning removes** (issue #245, rounds 9 and
10 of PR #469): a symbol the elaborated unit `p` declares hidden and does
not define, that a definition the pruning removes (`Slice.prune`, `q` the
pruned unit) refers to. The pruning removes an unused definition of a
system header with internal linkage; GCC at `-O0` may emit it (it does
for a static function that is not inline, and for a static object), and
with it the hidden undefined symbol, which makes the linked definition
hidden, where lean-cc's unit emits none. Refused conservatively, whether
or not the kept definitions refer to the symbol too: a kept reference
can be one emission discards (`(void)&x`). A restriction. -/
def prunedHiddenRef (p q : Ast.Program) : Option String :=
  let hid := explicitHidden p
  if hid.isEmpty then none else
  let defined : Std.HashSet String :=
    let h := q.globals.foldl (fun h g => if g.status != .declaration then h.insert g.symbol else h) {}
    q.functions.foldl (fun h f => if f.body.isSome then h.insert f.symbol else h) h
  let keptFuns : Std.HashSet String := q.functions.foldl (fun h f => if f.body.isSome then h.insert f.symbol else h) {}
  let keptGlobals : Std.HashSet String :=
    q.globals.foldl (fun h g => if g.status != .declaration then h.insert g.symbol else h) {}
  -- The references of the definitions the pruning removed (and of the
  -- other names' bodies removed with their symbol).
  let removed : List String :=
    (p.functions.toList.filter fun f => f.body.isSome && !keptFuns.contains f.symbol).flatMap
        VerifiedCC.Frontend.Slice.funRefs ++
      (p.sharedFunctions.toList.filter fun f => !keptFuns.contains f.symbol).flatMap
        VerifiedCC.Frontend.Slice.funRefs ++
      (p.globals.toList.filter fun g => g.status != .declaration && !keptGlobals.contains g.symbol).flatMap
        emittedObjRefs
  removed.find? fun n => hid.contains n && !defined.contains n

/-- **An external reference of a pruned definition GCC emits** (issue
#245, round 11 of PR #469): a name with external linkage that a
definition the pruning removes (`Slice.prune`, `q` the pruned unit)
refers to, when GCC at `-O0` may emit that definition: a static function
that is not inline (or whose first inline declaration may follow its
definition), a file-scope static object, and every removed definition
these reach through internal references (a `static inline` helper one
calls, a function whose address one holds: round 12 of PR #469). GCC
does not emit an unused `static inline` function no such root reaches
(the driver refuses `-fkeep-inline-functions`, which would make it;
`-fkeep-static-functions` keeps only the roots, counted at every
optimisation level). GCC's code for it can refer to the
name (a call through `R_X86_64_PLT32`, which in a position-independent
executable makes GNU ld localise a hidden definition of it, in this
unit or another), and under a pragma that optimises it, to a name of
GCC's choosing (`printf_unlocked` lowered to `puts_unlocked`); lean-cc's
unit has neither reference, so whether the linked definition is hidden
could depend on code it does not emit. Refused conservatively, whatever
the name's visibility (a restriction). -/
def prunedEmittedRef (p q : Ast.Program) : Option (String ⊕ String) :=
  let keptFuns : Std.HashSet String := q.functions.foldl (fun h f => if f.body.isSome then h.insert f.symbol else h) {}
  let keptGlobals : Std.HashSet String :=
    q.globals.foldl (fun h g => if g.status != .declaration then h.insert g.symbol else h) {}
  -- The unit's names without external linkage, and its literals.
  let internal : Std.HashSet String :=
    let h := p.functions.foldl (fun h f => if f.linkage != .external then h.insert f.symbol else h) {}
    let h := p.globals.foldl (fun h g => if g.linkage != .external then h.insert g.symbol else h) h
    p.strings.foldl (fun h d => h.insert d.symbol) h
  -- Each removed definition's references, with those of the other
  -- names' bodies removed with its symbol (`sharedFunctions`), and
  -- whether GCC at -O0 emits it unreferenced (a root).
  let removedFuns := p.functions.toList.filter fun f => f.body.isSome && !keptFuns.contains f.symbol
  let refsOf (f : Ast.FunctionDecl) : List String :=
    VerifiedCC.Frontend.Slice.funRefs f ++
      (p.sharedFunctions.toList.filter (·.symbol == f.symbol)).flatMap VerifiedCC.Frontend.Slice.funRefs
  let removedGlobals := p.globals.toList.filter fun g => g.status != .declaration && !keptGlobals.contains g.symbol
  -- A block-scope static object (`LinkAttrs.ownedBy`) is emitted with its
  -- function, not on its own (round 14 of PR #469): an edge from the
  -- function, not a root.
  let ownerOf (g : Ast.GlobalVar) : Option String :=
    (removedFuns.find? fun f => VerifiedCC.C.ownedBy p f.symbol g).map (·.symbol)
  let owned : List (String × String) := removedGlobals.filterMap fun g => (ownerOf g).map (·, g.symbol)
  let nodes : List (String × List String) :=
    removedFuns.map (fun f => (f.symbol, refsOf f ++ (owned.filter (·.1 == f.symbol)).map (·.2))) ++
      removedGlobals.map (fun g => (g.symbol, emittedObjRefs g))
  -- Whether GCC saw the function as inline when it read the body: the
  -- frontend's `isInline` merges every declaration's, so a declaration
  -- that is not before the definition (in its file) makes it ambiguous,
  -- counted as a root (GCC emits a body defined before its first inline
  -- declaration: round 14 of PR #469).
  let surelyInline (f : Ast.FunctionDecl) : Bool :=
    f.isInline && match f.declLocs.toList.find? (·.status == .definition) with
      | some d => f.declLocs.all fun e => e.status == .definition ||
          (e.loc.file == d.loc.file && e.loc.offset < d.loc.offset)
      | none => false
  let roots : List String :=
    (removedFuns.filter (!surelyInline ·)).map (·.symbol) ++
      (removedGlobals.filter fun g => (ownerOf g).isNone).map (·.symbol)
  -- What GCC emits: the roots and every removed definition they reach
  -- through internal references (a static inline helper a root calls, a
  -- function whose address a root object holds).
  let emitted := VerifiedCC.Frontend.Slice.reachable nodes roots ++ roots
  let refs := nodes.filter (emitted.contains ·.1) |>.flatMap (·.2)
  -- An emitted body with assembly (`asm` statements' templates, a
  -- shared name's body included): its references are not C references
  -- (`stmtRefs` reads an `asm`'s operands only), so it is refused
  -- whatever it names (round 13 of PR #469: `__asm__("call h")`).
  let asmOf (f : Ast.FunctionDecl) : List String :=
    (match f.body with | some b => VerifiedCC.C.stmtAsms b.body | none => []) ++
      (p.sharedFunctions.toList.filter (·.symbol == f.symbol)).flatMap fun g =>
        match g.body with | some b => VerifiedCC.C.stmtAsms b.body | none => []
  match (removedFuns.filter fun f => emitted.contains f.symbol && (asmOf f).any (· != "")).head? with
  | some f => some (.inr f.name)
  | none => (refs.find? fun n => !internal.contains n).map .inl

/-- **A hidden visibility on a library or reserved name**
(`ImageCheck.libraryName`: the C17 library's functions, `memset`,
`memcpy`, ..., the POSIX and glibc functions GCC calls, and the names
C17 7.1.3 reserves for every use), one GCC may call on its own: the unit `P` gives one
an explicit hidden attribute (a declaration's too; a definition hidden
by `-fvisibility=hidden` is `CUnit.hiddenLibrarySymbol`'s). GCC can lower code to a call of such a name (a loop to
`memset`) and drop a call the source writes, and the undefined symbol
of a call it makes itself is default whatever the declaration's
attribute (GCC 11, measured: round 9 of PR #469), so the object's
visibility would depend on GCC's optimisation. Refused (a restriction). -/
def hiddenCallTarget (P : Ast.Program) : Option String :=
  -- Only symbols with external linkage: GCC ignores the attribute of an
  -- internal one, and C17 7.1.3p1 reserves library names for external
  -- linkage (round 12 of PR #469).
  let internal : Std.HashSet String :=
    let h := P.functions.foldl (fun h f => if f.linkage != .external then h.insert f.symbol else h) {}
    P.globals.foldl (fun h g => if g.linkage != .external then h.insert g.symbol else h) h
  (explicitHidden P).toList.find? fun n => !internal.contains n && VerifiedCC.Target.ImageCheck.libraryName n

/-- The refusal of the unit `p` named `loc` whose pruned unit is `q`
(`Slice.prune`) by `prunedHiddenRef` or `prunedEmittedRef`, if either
finds a reference: the checks of the definitions the pruning removes,
which read the AST only, so the source path (`frontendSliceFull`) and
the frozen intake (`FrozenIntake.intake`, issue #1133) run them alike. -/
def prunedRefRefusal? (loc : String) (p q : Ast.Program) : Option String :=
  if let some n := prunedHiddenRef p q then
    some (subsetRefusal .hiddenSysdef loc s!"an unused definition of a system header refers to {n}, which this unit declares visibility(\"hidden\") and does not define: lean-cc leaves the definition out (Slice.prune), where GCC at -O0 may emit it (it does for a static function that is not inline, or a static object), and with it a hidden undefined symbol that makes the linked definition of {n} hidden, so the visibility could differ from GCC's (issue #245, docs/COMPLETENESS.md); " s!", conservatively: include a header without the definition, or remove its reference to {n} (if the definition is static inline, no declaration of it follows the definition in its file, and no definition GCC emits reaches it, removing the declaration's attribute also works; otherwise the reference is refused too)")
  else match prunedEmittedRef p q with
    | some (.inr fn) =>
      some (subsetRefusal .hiddenSysdef loc s!"an unused definition of a system header that GCC at -O0 emits ({fn}, a static function that is not inline or one an emitted definition reaches) has assembly (an asm statement): lean-cc leaves the definition out (Slice.prune), and the assembly GCC emits for it can refer to a symbol (a call through R_X86_64_PLT32, which in a position-independent executable makes GNU ld localise a hidden definition) or change its binding (.weak), so the linked symbol could differ from GCC's (issue #245, docs/COMPLETENESS.md); " s!", conservatively: remove the assembly, or include a header without the definition, or, if {fn} is reached from an emitted definition, remove that path (if nothing emitted refers to {fn}, declaring it static inline at its definition, with any later declaration of it moved before the definition or removed, also works)")
    | some (.inl n) =>
      some (subsetRefusal .hiddenSysdef loc s!"an unused definition of a system header that GCC at -O0 emits (a static function that is not inline, or a static object) refers to {n}, a name with external linkage: lean-cc leaves the definition out (Slice.prune), and GCC's code for it can call {n} (through R_X86_64_PLT32, which in a position-independent executable makes GNU ld localise a hidden definition of {n}, in this unit or another) or a name of GCC's choosing, so the linked visibility could differ from GCC's (issue #245, docs/COMPLETENESS.md); " ", conservatively: include a header without the definition, or remove the path from the emitted definition (a static function that is not inline, a static object) to the reference, or the reference (a function that is not inline and that nothing emitted refers to can instead be declared static inline, with any later declaration of it moved before the definition or removed)")
    | none => none

/-- The refusal of a unit `path` that defines `n`, a name of
`C.ldAssigned` (issue #984; `ldDefinedName?`, `CUnit.ldAssignedSymbol`). -/
def ldAssignedRefusal (path n : String) : String :=
  s!"lean-cc: {path}: the unit defines the symbol {n}, a name lean-cc reserves because GNU ld may assign it or make it itself (C.ldAssigned: __bss_start, _edata, _end, _DYNAMIC, _GLOBAL_OFFSET_TABLE_, __GNU_EH_FRAME_HDR), so the unit's object may not be the one its references reach, depending on the link (issue #984); give it another name"

/-- A name of `C.ldAssigned` that the unit `P` defines with external
linkage (an external function definition, not an inline-only one, C17
6.7.4p7; an object that is not a declaration): refused by the intake of
a fresh compile (`frontendSliceFull` with `fresh`, before the visibility
and hidden-library checks, whose advice would not resolve it), so
`-fsyntax-only` refuses it too; the replay of a unit record does not run
it. The emitted object is checked again by `CUnit.ldAssignedSymbol`. -/
def ldDefinedName? (P : Ast.Program) : Option String :=
  (P.functions.toList.find? fun f => f.linkage == .external && f.definition == .external &&
      VerifiedCC.C.ldAssigned.contains f.symbol).map (·.symbol) <|>
  (P.globals.toList.find? fun g => g.linkage == .external && g.status != .declaration &&
      VerifiedCC.C.ldAssigned.contains g.symbol).map (·.symbol)

/-- The operators whose file lookups the AST record lists
(`FileLookup`): `__has_include`, `__has_include_next` and `__has_embed`,
as the built-in preprocessor names them in its reports. -/
def fileLookupOps : List String := ["__has_include", "__has_include_next", "__has_embed"]

/-- A lookup the built-in preprocessor made for `__has_include`,
`__has_include_next` or `__has_embed` (`fileLookupOps`; its
`Host.onQuery` report `InternalCpp.FileQuery.find`, made once the
search is complete, whether its answer came from the host or from the
preprocessor's contents cache): the operator `op`, as the preprocessor
names it, the header or resource name `name`, whether it was `quoted`,
the directory `dir` of the including file it looked in first (with its
final `/`; `""` for a quoted name in a main file named without a
directory, `main.c`; none for an angled name, for `__has_include_next`
and for an absolute name), the zero-based entry `start` of the search
list it went on from (which can be the list's length, after the last
entry: then only `dir`, if any, is searched), and the path it `found`:
none when the search found no candidate the host reports as an existing
regular file. Such a lookup asks whether a file exists, and its answer
can select the declarations a unit has (`#if __has_include(<x.h>)`, `#if
__has_embed("d.bin")`), so the AST record lists it (`Intake.lookups`,
issue #1482), found or not. `__has_include` opens nothing.
`__has_embed` makes its own read of a resource it found only when it
supports every parameter (a read, `Intake.reads`), and otherwise answers
0 without that read; its lookup then records the resource, though an
operand (a nested query in `limit(...)`) or another directive may also
have read it. -/
structure FileLookup where
  op : String
  name : String
  quoted : Bool
  dir : Option String
  start : Nat
  found : Option String
  deriving BEq, Hashable, Repr, Inhabited

/-- The lookup of a file query, if it is one of an operator of
`fileLookupOps` (`FileLookup`); `none` for every other query (an
`#include`'s, `#embed`'s, `#pragma GCC dependency`'s, and the
`InternalCpp.FileQuery.embed` report of a resource `__has_embed`
found, whose existence its lookup already gives). -/
def FileLookup.ofQuery? : InternalCpp.FileQuery → Option FileLookup
  | .find op name quoted dir start found =>
    if fileLookupOps.contains op then some { op, name, quoted, dir, start, found } else none
  | .embed .. => none

/-- What the intake of a C file gives (`frontendSliceFull`): the program
the frontend elaborated, the presumed names of the files of its tokens with
`sysFile = true` (whose presumed file is a system header by its include
context; not `sysHeader`, the token's own flag), and the unit without their unused definitions
(`Slice.prune`), the one checked against the slice and compiled. -/
structure Intake where
  elaborated : Ast.Program
  systemFiles : Std.HashSet String
  unit : Ast.Program
  /-- The files whose contents the frontend's built-in preprocessor read
  (headers, `#embed` resources; not the main file, given as text, nor a
  file it only found or asked the name or timestamp of), as it named them; `none` with the host preprocessor
  (`--cpp=external`, for frontend API callers: the record CLI uses the
  built-in one), which does not report them. -/
  reads : Option (List String) := none
  /-- The lookups the built-in preprocessor made for `__has_include`,
  `__has_include_next` and `__has_embed` (`FileLookup`; the body of a
  skipped group makes none, nor does an `#elif` after a taken arm or in a
  skipped outer group, but an `#elif` after untaken arms is evaluated and
  makes its own), each once, in the order of their first report, a found file and
  an absent one alike; `none` with the host preprocessor
  (`--cpp=external`), which does not report them, as for `reads`. -/
  lookups : Option (List FileLookup) := none
  /-- The expansions of `__DATE__` and `__TIME__` the built-in
  preprocessor had (as it spells them, quotes included: `Env.date`,
  `Env.time`), when the translation may have used them: a file it read,
  the main file among them, or a `-D` operand (the whole definition,
  name and value, as bytes) names either macro
  (`namesTranslationTime`), or the preprocessed output holds the text of
  either expansion (`expandsTranslationTime`, which finds a name formed by
  token pasting, and also a literal that only looks like an expansion);
  `none` otherwise, and with the host preprocessor. The unit record keeps them (`UnitRecord.Record.transDate`),
  and a replay expands the two macros with them (`frontendSliceFull`'s
  `transTime`), so that the replay translates as the compile did (C17
  6.10.8.1p1: the date and time of translation). -/
  transTime : Option (String × String) := none

/-- `pat` occurs in `b` (bytewise). -/
def bytesContain (b pat : ByteArray) : Bool := Id.run do
  if pat.size == 0 then return true
  if b.size < pat.size then return false
  for i in [0:b.size - pat.size + 1] do
    let mut ok := true
    for j in [0:pat.size] do
      if b.get! (i + j) != pat.get! j then
        ok := false
        break
    if ok then return true
  return false

/-- The bytes `b` name `__DATE__` or `__TIME__`. A heuristic for whether
a translation uses its date and time, which decides, with the output
scan (`expandsTranslationTime`), whether the unit record keeps them. A
translation that forms either name otherwise (`__DA ## TE__`) is found
by that scan when the expansion's text survives in the output; when
neither finds it, the replay expands its own date and time, and a
changed expansion can make the replay fail or, when it changes the
assembly, the stale-record refusal (the check never trusts a record). -/
def namesTranslationTime (b : ByteArray) : Bool :=
  bytesContain b "__DATE__".toUTF8 || bytesContain b "__TIME__".toUTF8

/-- The preprocessed text `text` holds the text of the expansion `date`
of `__DATE__` or `time` of `__TIME__` (each without its quotes, so that
a stringized expansion, `"\"Dec 22 2026\""`, is found too). It finds an
expansion whose name the sources do not spell (`namesTranslationTime`),
as one formed by token pasting; it can also find a literal that only
looks like one, which records the pair needlessly (a record that keeps
the pair of a unit that does not use it replays the same text). An
expansion that leaves no text (one only `__has_include` reads, say) is
found only by `namesTranslationTime`; if neither finds it, the replay
expands its own date and time, and a changed expansion can make the
replay fail (a changed `#include` operand, say) or, when the assembly
changes, the stale-record refusal. -/
def expandsTranslationTime (text date time : String) : Bool :=
  let inner (q : String) : String := ((q.drop 1).dropRight 1).toString
  let t := text.toUTF8
  (inner date != "" && bytesContain t (inner date).toUTF8) || (inner time != "" && bytesContain t (inner time).toUTF8)

/-- The built-in preprocessor's IO host for the intake (`frontendSliceFull`),
as the frontend's `runEnvIO` builds it: `env.lookup` answers the frontend's
own headers, and its disk guard (`Env.onDiskIO`, lean-c-frontend#243) keeps
every other spelling of their directory (a symbolic link, `./`, `..`) off
the disk. -/
def intakeCppHost (env : Env) : InternalCpp.Host IO.RealWorld :=
  InternalCpp.ioHost env.lookup none (onDisk := env.onDiskIO)

/-- The environment variables whose values key the in-process memo of the
frontend's probe (`probeCheckedMemo`): those the probe reads from the
driver's environment (`CPATH`, `C_INCLUDE_PATH`; `XDG_CACHE_HOME` and
`HOME`, which select its header cache, `Headers.directory`), those the
driver itself changes within a run (`CUnit.withRecordedSearchPaths`'s
`includePathVars` and `CUnit.withRecordedCwd`'s `callerDirVars`, which
adds `TZDIR`), and those through which the host compiler's answers can
change (`PATH`, which finds it; GCC's own variables). The driver changes
no other variable, so every other one has the same value at every probe of
a run. -/
def probeMemoEnvVars : List String :=
  ["PATH", "CPATH", "C_INCLUDE_PATH", "CPLUS_INCLUDE_PATH", "OBJC_INCLUDE_PATH",
   "XDG_CACHE_HOME", "HOME", "TZDIR", "GCC_EXEC_PREFIX", "COMPILER_PATH", "LIBRARY_PATH",
   "DEPENDENCIES_OUTPUT", "SUNPRO_DEPENDENCIES", "SOURCE_DATE_EPOCH", "TMPDIR",
   "LANG", "LANGUAGE", "LC_ALL"]

/-- What the frontend's probe (`ExternalCpp.probe`, `validateTarget`)
depends on in a run: of the options, the host compiler, the target (its
facts, `Target.sameFacts`: its `ccFlags` start every host-compiler run,
and `validateTarget` compares its macros) and the dialect (the `-std=`
flag and the macro names of the `-undef` probe); the working directory,
where the host compiler runs and a relative `PATH` entry is read; and the
values of `probeMemoEnvVars`. Not in the key: the host compiler's files
and the directories it finds (its search list lists only those that
exist), which `probeCheckedMemo` trusts not to change in a run but by the
probe's own write of the header cache, across which it does not reuse a
probe. -/
structure ProbeMemoKey where
  hostCC : String
  target : LeanCFrontend.Target
  dialect : LeanCFrontend.Dialect
  cwd : String
  env : List (Option String)

/-- Whether two probes have the same inputs (`ProbeMemoKey`). -/
def ProbeMemoKey.same (a b : ProbeMemoKey) : Bool :=
  a.cwd == b.cwd && a.hostCC == b.hostCC && a.env == b.env && a.dialect == b.dialect &&
    a.target.sameFacts b.target

/-- The probe's key for the options `fo`, now. -/
def probeMemoKey (fo : LeanCFrontend.Options) : IO ProbeMemoKey := do
  return { hostCC := fo.hostCC, target := fo.target, dialect := fo.dialect,
           cwd := (← IO.currentDir).toString,
           env := ← probeMemoEnvVars.mapM fun v => IO.getEnv v }

/-- The fields of a `ProbeMemoKey` that index `ProbeMemo` (the working
directory, the host compiler and the variables' values): those with a
hash, so that a lookup compares the others (the dialect, the target's
facts, `ProbeMemoKey.same`) only within its bucket. -/
def ProbeMemoKey.index (k : ProbeMemoKey) : String × String × List (Option String) :=
  (k.cwd, k.hostCC, k.env)

/-- Probed and checked environments, each with its key, in buckets by
`ProbeMemoKey.index`. -/
abbrev ProbeMemoMap :=
  Std.HashMap (String × String × List (Option String)) (Array (ProbeMemoKey × ExternalCpp.CheckedEnv))

/-- The environments a run has probed and checked (`probeCheckedMemo`):
made by the owner of a loop of probes (`--check-image`, a checked link's
replays: `CUnit.ReplayScripts`) and passed down, so no state outlives its
run. -/
abbrev ProbeMemo := IO.Ref ProbeMemoMap

/-- An empty `ProbeMemo`. -/
def ProbeMemo.new : IO ProbeMemo := IO.mkRef {}

/-- The environment `m` keeps for the inputs `key` (`ProbeMemoKey.same`). -/
def ProbeMemoMap.find? (m : ProbeMemoMap) (key : ProbeMemoKey) : Option ExternalCpp.CheckedEnv :=
  ((m.getD key.index #[]).find? (·.1.same key)).map (·.2)

/-- `m` keeping `c` for the inputs `key`, in place of what it kept for them. -/
def ProbeMemoMap.keep (m : ProbeMemoMap) (key : ProbeMemoKey) (c : ExternalCpp.CheckedEnv) :
    ProbeMemoMap :=
  m.insert key.index (((m.getD key.index #[]).filter fun e => !e.1.same key).push (key, c))

/-- Whether the frontend's header cache is as the probe's
`Headers.materialise` leaves it, so that the probe's call of it changes
nothing a host compiler could find: the cache's directory and its sibling
for temporary files (`Headers.directory`, `Headers.tmpDirOf`) exist, and
the directory holds the bundled headers alone, each a regular file with
their bytes (`Headers.validate`). -/
def headerCacheReady : IO Bool := do
  match ← LeanCFrontend.Headers.directory with
  | .error _ => return false
  | .ok d =>
    return (← d.isDir) && (← (LeanCFrontend.Headers.tmpDirOf d).isDir) &&
      (← LeanCFrontend.Headers.validate d.toString).isNone

/-- `ExternalCpp.probeChecked fo`, its success reused within a run, in
`memo` (none: no reuse), for the same inputs (`ProbeMemoKey`) while the
frontend's header cache is ready (`headerCacheReady`; a cold or damaged
cache takes one more probe, which makes it ready, before any reuse): a
later call with the same inputs (the units of one `--check-image
--c-unit=`, or a loop of replays whose shared script makes their compiler
the same, `CUnit.ReplayScripts`)
is given the checked environment of the first, without running the host
compiler again (its runs, nine for GCC, five of them with `cc1`, and more
when GCC refuses the dialect's first `-std=` spelling and the frontend
tries another, are most of the processes a small unit's compile starts). The probe's
`Headers.materialise` is the one write of the driver's that is taken to
change what the host compiler finds (it creates the header cache's
directories, and rewrites a bundled header that is missing, not a
regular file or of other bytes; an extra entry it refuses): so a probe is kept only if the cache
was ready before it (`headerCacheReady`), when that write changes nothing,
and a kept probe is given only while the cache is ready; otherwise the
probe runs again (and its write makes the cache ready). Only a successful
probe is kept: a failed one is run again, and fails with its own
diagnostic. On a hit `Headers.materialise` runs as in the probe (it
checks the directory, refusing an entry not its own, and rewrites only
a bundled header that is missing, not a regular file or of other bytes): it must give the directory the kept
environment names, and its failure is the probe's (`cpp.probe`). Without
a key (the working directory cannot be read), the probe runs as without
the memo. What a hit trusts is that the host compiler, the files and
directories it reads and the variables outside `probeMemoEnvVars` do not
change within the run, and that its answers do not depend on the
driver's other writes (its outputs, intermediates and scratch files). -/
def probeCheckedMemo (memo : Option ProbeMemo) (fo : LeanCFrontend.Options) :
    IO (Except LeanCFrontend.Diagnostic ExternalCpp.CheckedEnv) := do
  let some probeMemo := memo | ExternalCpp.probeChecked fo
  let some key ← (try some <$> probeMemoKey fo catch _ => pure none)
    | ExternalCpp.probeChecked fo
  let ready ← headerCacheReady
  if ready then
    if let some c := (← probeMemo.get).find? key then
      match ← LeanCFrontend.Headers.materialise with
      | .error e => return .error (LeanCFrontend.Diagnostic.error "cpp.probe" e)
      | .ok own => if own == c.env.frontendIncludeDir then return .ok c
  match ← ExternalCpp.probeChecked fo with
  | .error d => return .error d
  | .ok c =>
    if ready then
      probeMemo.modify (·.keep key c)
    return .ok c

/-- Elaborate the C file `path` and check it against the first slice.
Diagnostics go to standard error. The result is the intake (`Intake`:
the elaborated program, the system files, the pruned unit and the files
read) when the pruned unit passes, and an error otherwise. Refused while a
variable of `depEnvVars` is set (`depEnvSet`): the frontend's host
preprocessor would write the dependency file it names, which nothing
asked for. The driver refuses such a build before any step runs
(`checkDepEnv`, with its own message); this guard covers every other
caller, `--check-image --c-unit` and `--emit-c-unit` among them (PR 21's
eleventh review). `getEnv` reads the environment (the tests give
another). The result names every stage (`Intake`); `frontendSlice` is its
unit. -/
def frontendSliceFull (fo : LeanCFrontend.Options) (path : String)
    (getEnv : String → IO (Option String) := fun v => IO.getEnv v) (macroMaps : List String := [])
    (fresh : Bool := true) (transTime : Option (String × String) := none)
    (memo : Option ProbeMemo := none) :
    IO (Except String Intake) := do
  -- The intake has no record of the files the host preprocessor reads, so a C99
  -- unit it would preprocess is refused before it runs (decision 70(b),
  -- `threadsUnknownRefusal`): neither the unit's tokens' presumed files
  -- nor GCC's system-header flags tell which files it read.
  if fo.cpp != .internal && fo.dialect.std == .c99 then return .error (threadsUnknownRefusal path)
  if let some m := macroMaps.head? then
    return .error s!"lean-cc: {path}: '{m}' is not supported with C input: lean-c-frontend's preprocessor does not apply it to the names __FILE__ expands to (issue #19)"
  if let some v ← depEnvSet getEnv then
    return .error s!"lean-cc: {path}: the environment variable {v} is set: lean-c-frontend's host preprocessor would write the dependency file it names, which this invocation does not ask for; unset it"
  let checked ← match ← probeCheckedMemo memo fo with
    | .error d => return .error s!"lean-cc: {path}: the frontend's preprocessor probe failed: {d.message} [{d.id}]"
    | .ok c => pure c
  -- The frontend always reports its warnings to us (it drops them under
  -- its `noWarnings`); `-w` only hides them from the output.
  let fo' : LeanCFrontend.Options := { fo with noWarnings := false }
  -- `preprocessFile` (the built-in preprocessor by default), keeping the
  -- preprocessed text for the case-range scan and the check of folded
  -- remainders (`FoldedRem.foldedRemsIn`); parsing it (`parseTextFull`)
  -- gives the system files (`Intake.systemFiles`).
  -- With the built-in preprocessor, as `preprocessFile` runs it, but
  -- recording the files it reads (`Intake.reads`: a later write of the
  -- driver, the AST record, must replace none of them).
  -- Only the files whose contents it reads (`Host.readFile`: headers,
  -- `#embed` resources), noted as the ordinary host reads them, once the
  -- read has given their bytes: a lookup or `__has_include` that only
  -- asks whether a file exists, or its name or timestamp, opens nothing
  -- more and is not one, nor is a read that fails (`lookupsRef` keeps
  -- the lookups of `__has_include`, `__has_include_next` and
  -- `__has_embed`).
  let readsRef ← IO.mkRef (#[] : Array String)
  -- And the lookups of `__has_include`, `__has_include_next` and
  -- `__has_embed` (`Intake.lookups`, issue #1482), whose answer can
  -- select declarations whether or not the file is read: each once
  -- (`FileLookup.ofQuery?`, from `Host.onQuery`), found or not.
  let lookupsRef ← IO.mkRef (#[] : Array FileLookup)
  let lookupSeenRef ← IO.mkRef (∅ : Std.HashSet FileLookup)
  -- Whether a file the built-in preprocessor read names `__DATE__` or
  -- `__TIME__` (`namesTranslationTime`), and the date and time pair it
  -- was configured with (what the two macros would expand to; a name in
  -- a skipped group sets the flag though neither expands).
  let timeNamedRef ← IO.mkRef false
  let pairRef ← IO.mkRef (none : Option (String × String))
  -- The feature queries the preprocessor makes, which `Host.query?`
  -- records (`PlacementAttr.queryRefused`, `NoreturnAttr.queryRefused`),
  -- answering only a plain `__has_attribute` on an attribute that can
  -- conflict with `noreturn` as GCC does (`NoreturnAttr.queryAnswer?`).
  let queriesRef ← IO.mkRef (#[] : Array String)
  -- With the `<threads.h>` check (decision 70(b), `withThreadsCheck`).
  let (pdiags, full?, reads?, lookups?, thr?) ← if fo'.cpp == .internal then
      match checked.mismatch? fo' with
      | some d => pure (#[d], none, none, none, none)
      | none =>
        -- `InternalCpp.run` (as `preprocessFull` calls it, recording the
        -- provenance of the tokens, which the placement-attribute scan uses
        -- for exact columns, `Driver.PlacementAttr`), with the host's
        -- `readFile` noting its path.
        let env ← InternalCpp.envOf checked.env fo'
        -- A replay's date and time are its record's (`transTime`), so
        -- that it translates as the compile did; otherwise the
        -- frontend's (`SOURCE_DATE_EPOCH`, or the local time).
        let env := match transTime with
          | some (date, time) => { env with date, time }
          | none => env
        pairRef.set (some (env.date, env.time))
        -- A `-D` operand naming either macro, anywhere in its bytes, name
        -- or value (`-DBUILT=__DATE__`; `-DAPP__DATE__=1` too).
        if fo'.macros.any (fun | .define a => namesTranslationTime a.toUTF8 | .undef _ => false) then
          timeNamedRef.set true
        -- With the frontend's disk guard (`intakeCppHost`).
        let base := intakeCppHost env
        let main ← InternalCpp.readMain path
        if main.any namesTranslationTime then timeNamedRef.set true
        let ((r, _), thr?) ← withThreadsCheck fo'.dialect checked.env.systemIncludeDirs fun hook => do
          let host : InternalCpp.Host IO.RealWorld :=
            { base with
              readFile := fun p => do
                let b ← hook base.readFile p
                if let some bs := b then
                  readsRef.modify (·.push p)
                  if namesTranslationTime bs then timeNamedRef.set true
                pure b,
              query? := some fun q => do queriesRef.modify (·.push q); pure (NoreturnAttr.queryAnswer? q),
              onQuery := fun q => do
                base.onQuery q
                if let some l := FileLookup.ofQuery? q then
                  unless (← lookupSeenRef.get).contains l do
                    lookupSeenRef.modify (·.insert l)
                    lookupsRef.modify (·.push l) }
          InternalCpp.runCore host (env.config (track := true) (collect := false) {}) env.predefined env.macros
            env.preIncludes path main
        -- An expansion of either macro that the scan of the read bytes
        -- cannot see (a name formed by token pasting, `CAT(__DA,TE__)`)
        -- is found here when its text survives in the output
        -- (`expandsTranslationTime`).
        if r.ok && expandsTranslationTime r.text env.date env.time then timeNamedRef.set true
        pure (r.diagnostics, if r.ok then some (r.text, r.provenance) else none, some (← readsRef.get).toList,
          some (← lookupsRef.get).toList, thr?)
    else
      let (ds, t) ← preprocessFile checked fo' path
      pure (ds, t.map (·, none), none, none, none)
  let text? := full?.map (·.1)
  let r : FrontendResult := match text? with
    | none => { diagnostics := pdiags, tu := none }
    | some text =>
      let (tu, ds, sys) := Syntax.parseTextFull fo'.dialect (displayName path) text
      -- With the provenance of the text (the built-in preprocessor's), the
      -- lexer's and parser's diagnostics as the frontend positions them
      -- with it (`Syntax.parseTextFullWithProvenance`, lean-c-frontend#625):
      -- at the column of their spelling in the file, or of the outermost
      -- macro name for a token produced by macro replacement, and for an
      -- escape in a string literal at the token after its run of string
      -- literals, mostly as GCC 14 reports them (lean-c-frontend#634),
      -- with the expansion chain of the token they are placed at; not at
      -- their column in the preprocessed text. That lexing also reads a
      -- literal's escapes by the rules of its expansion site, where the
      -- text's own reads them by those of its spelling (a system header's
      -- macro used in the program, lean-c-frontend#628), so the unit is
      -- refused when either rejects: the text's own diagnostics are kept
      -- only when they alone reject. The tree keeps the text's positions,
      -- which a scan of the text by the driver compares with its own
      -- lexing of it (`FoldedRem.foldedRemsIn`).
      let ds := match full?.bind (·.2) with
        | none => ds
        | some prov =>
          let ds' := (Syntax.parseTextFullWithProvenance fo'.dialect (displayName path) text (some prov)).2.1
          if ds.any (·.severity == .error) && !ds'.any (·.severity == .error) then ds else ds'
      { diagnostics := pdiags ++ ds, tu := some tu, systemFiles := sys }
  -- `<threads.h>` read by a C99 unit, before elaboration and before the
  -- case-range refusal (decision 70(b)). The diagnostics so far (the
  -- preprocessor's and the parser's) are shown first.
  if let some h := thr? then
    for d in shownDiagnostics fo.noWarnings r.diagnostics do IO.eprintln d.render
    return .error (threadsRefusal path h)
  if let some text := text? then
    -- GNU `case` ranges are a restriction (`Driver.CaseRange`, issue #72;
    -- added for kim-em/lean-c-frontend#92, fixed in the pinned frontend):
    -- every one is refused, before elaboration, whose diagnostics for the
    -- range (a duplicate case, say) it would otherwise meet first.
    if let some pos := (CaseRange.caseRangesIn fo'.dialect (displayName path) text).head? then
      return .error s!"{pos}: error: a GNU case range (case lo ... hi) is outside the slice [slice.case-range]\nlean-cc: {path}: outside the slice (1 reason above)"
  let (ds, p?) : Array Diagnostic × Option Ast.Program := match r.tu with
    | some tu =>
      if r.diagnostics.any (·.severity == Severity.error) then (r.diagnostics, none) else
      let (p, ds) := Elab.elaborate fo' r.systemFiles tu
      (r.diagnostics ++ ds, some p)
    | none => (r.diagnostics, none)
  for d in shownDiagnostics fo.noWarnings ds do IO.eprintln d.render
  let some p := p? | return .error s!"lean-cc: {path}: rejected by lean-c-frontend"
  if ds.any (·.severity == .error) then return .error s!"lean-cc: {path}: rejected by lean-c-frontend"
  -- C17 6.8.5p3, which elaboration erases for function declarators. The
  -- pinned frontend rejects a clause 1 that declares no object itself
  -- ([stmt.for-decl]); a function declarator beside an object
  -- (`for (int x = 0, g(void); ...)`) reaches this check (tests/run.sh,
  -- forfnmix.c; tests/lean/DriverTests.lean, for_decl_functions).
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
    -- A program the intake refuses anyway is refused for the intake's
    -- reasons, which need no trust in the elaboration: the frontend's
    -- checker rejects some forms the slice refuses on its own, as a
    -- call through a pointer to a qualified function type
    -- (`const FT *p; p(1)`, C17 6.7.3p9; fn-ptr F3a's ninth review).
    if let .error (.rejected rs) := VerifiedCC.Compile.sourceCheck (VerifiedCC.Frontend.Slice.prune r.systemFiles.contains p) then
      if !rs.isEmpty then return .error (intakeMessage path (.rejected rs))
    let at_ := match e.loc with
      | some l => toString l ++ ": "
      | none => ""
    return .error s!"lean-cc: {path}: {at_}the frontend's checker rejects the elaborated program ({e.msg}); this is a bug in lean-c-frontend"
  if ds.any (·.id == "const.overflow") then
    return .error (subsetRefusal .overflow path "a constant expression overflows (C11 6.6p4); the frontend folded it, so it is " "")
  -- The elaborator drops the warnings of system headers (the pinned one
  -- keeps `const.overflow`'s, which the check above refuses), and user
  -- code can pass for one (a system macro expanded into it, `#line`, a
  -- line marker in the source), so the overflow check is made again with
  -- no system headers, which does not rely on that exemption, and an
  -- overflow the elaborator finds anywhere is refused (`Driver.Overflow`).
  -- Neither check sees a `#if` or `#elif` condition: the preprocessor
  -- evaluates it and reports its overflow as its own warning,
  -- `cpp.if-overflow`, which this function does not look for.
  -- Without the system headers' leniency the second pass may stop at an
  -- error before an overflow: then the check fails closed.
  match Overflow.overflowIn fo' (displayName path) (text?.getD "") ds with
  | .overflow d =>
    return .error (subsetRefusal .overflow path s!"a constant expression overflows (C11 6.6p4){(d.range.map fun r => s!" at {r.start}").getD ""}; the frontend folded it, so it is " " (checked in system headers too)")
  | .incomplete d =>
    return .error (subsetRefusal .overflowCheck path s!"the check for overflowing constant expressions (C11 6.6p4) could not be completed: the program depends on the leniency the frontend gives system headers, and elaborated without it, it is rejected ({d.render}); " "")
  | .clean => pure ()
  -- A remainder the frontend folded is refused, whatever its fold checks
  -- (C17 6.5.5p6; `Driver.FoldedRem`).
  if let some pos := (FoldedRem.foldedRemsIn fo'.dialect (displayName path) (text?.getD "") p).head? then
    return .error (subsetRefusal .foldedRem (toString pos) "a '%' (or '%=') that the program does not evaluate at run time is " ": lean-cc conservatively refuses every one the frontend folds in a constant expression, rather than depend on how completely its fold checks for undefined behaviour (C17 6.5.5p6), and one in an operand that is never evaluated (as of sizeof), which is discarded")
  -- A pointer converted to `_Bool` in a static initialiser is folded
  -- without checking its arithmetic (`Driver.BoolInit`).
  if let some pos := (BoolInit.boolInitPtrsIn fo'.dialect (displayName path) (text?.getD "") p).head? then
    return .error (subsetRefusal .boolInit (toString pos) "this token of the initialiser of an integer, structure or union object with static or thread storage duration could form a pointer, or could convert a pointer to _Bool, which the frontend folds without checking its arithmetic (C17 6.5.6p8), the overflow of its index or that the names it uses are defined (6.9p5), so it could hide undefined behaviour; " " (a _Bool's static initialiser may have only integer and character constants and operators; another integer object's, outside the operand of sizeof or an alignof as far as a lexical skip finds it, no _Bool or typeof keyword (_Bool, C23 bool, typeof, typeof_unqual, GNU __typeof__ or __typeof), no identifier but an enumeration constant not spelled as a builtin (__builtin_...) or a file-scope typedef name of an integer type other than _Bool or an enumerated type, neither declared by the unit as an object, function, parameter or automatic object of a function definition or other typedef name nor named, from the typedef keyword on, in a block-scope typedef declaration or one that may name _Bool, no declarator name (a prototype's parameter), no ( after a type name, tag or declarator * (a function or parenthesised declarator), no __attribute__, a tag or an offsetof member with no index and no sizeof, alignof, _Generic or nested offsetof in its type name, and no abstract pointer declarator but as a generic association's type, string literal but a whole element or a comma operand, compound literal, statement expression, nullptr, -> or label address (&&); in a unit with a tag defined inside parentheses or brackets, a struct, union or enum keyword or a statement expression inside a _Generic or __builtin_constant_p, a tag defined after an attribute or _Alignas argument naming an identifier, or an enumeration whose constants have its type, no identifier and no offsetof at all, the operands of sizeof and alignof included, as the frontend can bind such a unit's names out of source order and give a defined expression another value; a structure or union's, in summary (the exact rule is in Driver/BoolInit.lean's docstrings): no _Bool or typeof keyword (any spelling above), no identifier spelled as one the typedef scan collects from a typedef declaration with one of them or with a name it collected (member designators and tags too), no compound literal as the whole initialiser or a whole list element, and each array designator's index in its own lists and each surviving initialiser of a member of an integer type other than _Bool as another integer object's)")
  -- GNU `__alignof__` of an expression with a comma (`Driver.AlignofComma`):
  -- the pinned frontend folds some of them to a value other than GCC's
  -- (`__alignof__(*(char *)((int){0}, p))` is 8, GCC's 1; PR #978,
  -- #1417). A temporary guard, broader than the defect, lifted
  -- with the frontend's fix.
  if let some pos := (AlignofComma.alignofCommasIn fo'.dialect (displayName path) (text?.getD "")).head? then
    return .error (subsetRefusal .alignofComma (toString pos) "a GNU __alignof__ whose operand has a comma is " ": the pinned frontend folds the alignment of some comma expressions to a value other than GCC's (__alignof__(*(char *)((int){0}, p)) with long *p is 8, where GCC gives 1); this temporary guard, broader than the defect, is lifted with the frontend's fix")
  -- GNU constants the pinned frontend folds to values other than GCC's
  -- (`Driver.GnuFold`, issue #980), refused until its fixes are
  -- pinned.
  match GnuFold.defectIn fo'.dialect (displayName path) (text?.getD "") p with
  | some (.alignofFunction, pos) =>
    return .error (subsetRefusal .alignofFunction (toString pos) "this __alignof__ of an expression that may designate a function declared with an aligned attribute is " ": the pinned frontend may fold it to a value other than GCC's (it applies an aligned attribute inside a parenthesised declarator, which GCC ignores: with void (__attribute__((aligned(32))) g)(void), __alignof__(g) is 32, where GCC gives 1), and the scan cannot rule that out here (issue #980; refused until lean-c-frontend fixes it)")
  | some (.alignofAssign, pos) =>
    return .error (subsetRefusal .alignofAssign (toString pos) "this __alignof__ of an indirection through what may be a cast of an assignment's result is " ": the pinned frontend may fold it to a value other than GCC's (__alignof__(*(char *)(p += (i = 0))) with long *p is 8, where GCC gives 1), and the scan cannot rule that out here (issue #980; refused until lean-c-frontend fixes it)")
  | none => pure ()
  -- A definition of a name GNU ld assigns or makes (issue #984), on a
  -- fresh compile only (`fresh`), before the visibility and
  -- hidden-library checks, whose advice would not resolve it.
  if fresh then
    if let some n := ldDefinedName? p then return .error (ldAssignedRefusal path n)
  -- Placement attributes the frontend drops (`Driver.PlacementAttr`),
  -- refused with the slice's reasons. Every path below that returns a
  -- unit returns `pa`'s rejections instead when there are any.
  let nr := (p.functions ++ p.sharedFunctions).toList.filter (·.noreturn) |>.map fun f => (f.name, f.loc)
  let pa := placementRejections fo'.dialect (displayName path) (text?.getD "") (full?.bind (·.2)) ++
    queryRejections (← queriesRef.get) ++
    -- `noreturn` promises GCC ignores (`Driver.NoreturnAttr`); an
    -- identifier the unit resolves to a parameter or automatic object is
    -- not the function (`NoreturnAttr.blockObjectPositions`).
    noreturnRejections fo'.dialect (displayName path) (text?.getD "") nr (full?.bind (·.2))
      (NoreturnAttr.blockObjectPositions (p.functions ++ p.sharedFunctions) (nr.map (·.1)))
  -- A visibility the elaborated unit does not show: the frontend keeps
  -- the last one written, GCC the first (`Driver.VisAttr`). Skipped when
  -- `pa` refuses the unit already (a visibility after a pointer
  -- declarator's `*` is refused there, with the slice's reasons).
  if let some pos := if pa.isEmpty then (VisAttr.visAttrsIn fo'.dialect (displayName path) (text?.getD "")).head? else none then
    return .error (subsetRefusal .visibility (toString pos) "this visibility attribute is " ": lean-cc admits, in one unit, one explicit visibility, default or hidden, written any number of times, with an argument of one string, at file scope and only where GCC and the frontend both give it to the declared entity: a GNU __attribute__ outside every parenthesis, not after a *, not on a tag (struct, union or enum, its name or its closing brace, qualifiers looked through) and not in a typedef. Refused besides: one nested in another attribute, one in a block, a specifier holding a pragma the parser keeps (#pragma GCC diagnostic), and an explicit hidden in a unit with a possible assembler label (an __asm__ after a declarator, or, counted conservatively, an asm statement after a parenthesis) (GCC 11 emits the undefined symbol of an asm-named declaration, int x __asm__(\"y\") with the storage-class keyword for external linkage and used, default whatever its attribute; refused for the whole unit, definitions included) (GCC keeps a symbol's first visibility, the frontend its last, and the frontend gives some attributes GCC ignores to the entity, so the elaborated unit could differ from GCC's; issue #245, docs/COMPLETENESS.md). To compile it, write each visibility attribute at the start of a file-scope declaration (__attribute__((visibility(\"hidden\"))) int x;; a block declaration's attribute is refused wherever it is written: move the declaration to file scope), or remove one GCC ignores, and give every visibility attribute of the unit the same value. For definitions, keep LEAN_EXPORT's visibility(\"default\") and hide the other definitions with -fvisibility=hidden instead of visibility(\"hidden\"). A hidden declaration of a symbol defined elsewhere cannot be replaced by the flag (an undefined symbol stays default under -fvisibility=hidden): for this check alone it can move to a unit whose explicit visibility is hidden, but a checked link also needs the symbol's definition hidden in its own checked unit, so give the definition the hidden visibility there, or remove the declaration's attribute. (#pragma GCC visibility is refused by the frontend.)")
  -- The unit without the unused definitions of system headers is the one
  -- checked against the slice and the one returned for compilation.
  -- The intake's decision is the one `lower` makes (`Compile.sourceCheck`,
  -- the one function both call, so the two cannot drift apart): exactly
  -- the accepted set of `TotalIntakeStatement`, Intake ∧ Bounds ∧ Names
  -- (`Main.sourceCheck_ok_iff`).
  let q := VerifiedCC.Frontend.Slice.prune r.systemFiles.contains p
  if let some n := hiddenCallTarget p then
    return .error (subsetRefusal .hiddenLibrary path s!"the visibility(\"hidden\") of {n} is " ": it is a name of the C library (C17 Annex B or Annex K, a POSIX or glibc function, or a name GCC's builtins call) or one C17 7.1.3 reserves for every use (a leading __, or _ and an uppercase letter), a conservative set that contains the names GCC may emit calls of on its own (it can lower a loop to a call of memset or memcpy and discard a call the source writes, and it calls libgcc's helpers), and GCC 11 gives the undefined symbol of such a call default visibility whatever the declaration's attribute, so the object's visibility of such a name could depend on GCC's optimisation (issue #245, docs/COMPLETENESS.md); remove the attribute or replace it with visibility(\"default\") (under -fvisibility=hidden, a definition without an attribute is hidden too: give it visibility(\"default\"))")
  if let some e := prunedRefRefusal? path p q then
    return .error e
  -- A designator in the initialiser of an automatic object with a volatile
  -- part: a restriction (decision 43; `Driver.VolInit`). Checked of the pruned unit's function
  -- bodies, so that a definition the pruning removes (an unused `static
  -- inline` helper of a system header) cannot refuse a unit that does not
  -- use it; one it keeps (`__attribute__((used))`, an explicit section) is
  -- checked, and a shared-name body (`sharedFunctions`) is not scanned.
  if let some pos := (VolInit.volDesignatorsIn fo'.dialect (displayName path) (text?.getD "") q).head? then
    return .error s!"{pos}: error: a designator in the initialiser of an automatic object with a volatile part is outside the slice: the pinned GCC's volatile accesses there can differ in order, width and number [slice.volatile-designator]\nlean-cc: {path}: outside the slice (1 reason above)"
  -- `WellTyped` is a conjunct of `TotalWTStatement`'s acceptance premise
  -- (`compile_no_stuck` takes `Intake`: `sourceCheck` decides
  -- `Intake ∧ Bounds ∧ Names`, and its success supplies the `Intake`
  -- conjunct;
  -- `compile_refines` neither): an independent
  -- validation here, of the pruned unit too (removing unused definitions
  -- should keep it).
  if let .error e := Check.checkWellTyped fo.target q then
    return .error s!"lean-cc: {path}: the frontend's checker rejects the unit without its unused header definitions ({e.msg}); this is a bug in lean-cc's intake"
  match VerifiedCC.Compile.sourceCheck q with
  | .ok () =>
    -- Alignment specifiers of members, which the elaborated unit no
    -- longer shows (`alignedMemberAt`).
    let rs := match r.tu with
      | some tu => alignedMemberRejections r.systemFiles.contains tu
      | none => #[]
    let rs := rs ++ pa
    let transTime ← do if ← timeNamedRef.get then pairRef.get else pure none
    if rs.isEmpty then return .ok { elaborated := p, systemFiles := r.systemFiles, unit := q, reads := reads?, lookups := lookups?, transTime }
    else return .error (intakeMessage path (.rejected rs))
  | .error (.rejected rs) => return .error (intakeMessage path (.rejected (rs ++ pa)))
  | .error e => return .error (intakeMessage path e)

/-- Elaborate the C file `path` and check it against the first slice
(`frontendSliceFull`): the unit compiled, or why there is none. -/
def frontendSlice (fo : LeanCFrontend.Options) (path : String)
    (getEnv : String → IO (Option String) := fun v => IO.getEnv v) (macroMaps : List String := [])
    (fresh : Bool := true) (transTime : Option (String × String) := none)
    (memo : Option ProbeMemo := none) :
    IO (Except String Ast.Program) :=
  return (← frontendSliceFull fo path getEnv macroMaps fresh transTime memo).map (·.unit)

end Driver
