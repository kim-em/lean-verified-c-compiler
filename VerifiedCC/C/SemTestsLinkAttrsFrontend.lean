/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.C.LinkAttrs
import LeanCFrontend.Frontend
import Lean.Elab.Tactic

/-!
# Linkage attributes and inline-only definitions at the frontend boundary

`EXT` in these comments stands for the C storage-class keyword for external
linkage, which may not be spelt in Lean source.

Symbol resolution (`Linked.Resolves`, `VerifiedCCSpec/C/LinkAttrs.lean`)
reads the frontend's elaborated units: the symbol attributes
(`SymbolAttrs`), `GlobalVar.common` and `FunctionDef.inlineOnly`. These
tests run the pinned frontend on C source and check, at the boundary,
the forms resolution relies on and its results on them:

* `frontend_alias_forms`: an alias is a definition without an
  initialiser (an object) or without a body (a function), with
  `aliasOf`; a weak reference is a declaration with `weak`; `common`
  marks a common symbol; C99 `inline` and GNU `inline` with the
  external storage class and `gnu_inline` give `inlineOnly`, and `static inline` does not;
* `frontend_inline_constraints_unchecked`: the frontend does not
  diagnose C17 6.7.4p3 (an inline definition referring to a `static`
  object, or defining a modifiable `static` one, used or not), so the
  semantics refuses it (`Linked.ResolveOK.inlineRefs`, `ownedBy`); a
  reference in a fixed-size `sizeof n` is erased, and not seen;
* `frontend_overridden_init_erased`: an overridden designated
  initialiser keeps no reference (a limitation of `InlineRefsOK`).
* `frontend_section_dead_static`: a dead static's section is not one of
  the unit's (`sectionUses`).
* `frontend_uncalled_inline_static_dead`: so is a block-scope `static`
  of an inline-only definition nothing refers to (`bodyDead`);
* `frontend_dead_string_init`: a string literal's address initialises a
  dead static (`litInit`, `deadInit`);
* `frontend_section_roundf`: a section named after a function GCC's
  lowering calls is refused (`compilerCalls`);
* `frontend_static_roots`: every `static` caller keeps what it calls,
  `static inline` too (the frontend merges `isInline` over the
  declarations), and an inline-only `used` one does not (`rootFn`,
  `liveFns`, `directlyCalled`);
* `frontend_static_caller_section`: an unreferenced ordinary `static`
  caller's callee's sectioned static counts;
* `frontend_alias_target_root`: so does one of a weak alias's `static`
  target, overridden in another unit;
* `frontend_called_pack_static`: so does a call of an inline-only body
  using the pack, which GCC inlines (`liveFns`);
* `frontend_static_inline_uses_kept`: the uses of an unreferenced
  `static inline` body, which resolution keeps, count (`liveUsedSyms`,
  `liveExtRef`);
* `frontend_replaced_inline_statics`: a known imprecision, the statics
  of a replaced GNU `inline` body (a spurious refusal);
* `frontend_pack_static_dead`: a block-scope `static` of an uncalled
  inline-only body using the pack is not emitted (`deadStatic`).
* `frontend_va_arg_pack_variadic`: `__builtin_va_arg_pack` is accepted
  only in a variadic inline-only definition, which resolution then never
  calls (`inlineUsable`); a variadic one without it is called;
* `frontend_weak_override`: a weak definition and a strong one in two
  units resolve to the strong one;
* `frontend_weak_inline`: the frontend records `weak` on an external
  inline definition, which GCC makes strong, so resolution would drop it
  (`Linked.ResolveOK.weakInline` refuses it);
* `frontend_weak_alias`: glibc's `weak_alias (__g, g)`: another unit's
  call of `g` calls `__g`, and `g` is no symbol of its own;
* `frontend_weak_null`: `int *p = ((int *)&w) + 0;` is refused and
  `int *p = &w;` is not (`nullTyped`); `&w ? w : 0` for an undefined weak `w` no longer
  refers to `w`, nor `xs != 0`, `(*&xs) != 0` and `int *p = xs;` for an
  undefined weak array;
* `frontend_weak_static`: a weak block-scope `static` is recorded weak,
  with no linkage (`ResolveOK.weakExt` refuses it);
* `frontend_asm_inline_merge`: an assembler-name declaration of an
  inline-only function's symbol is merged into it (a frontend
  limitation the semantics cannot see);
* `frontend_inline_copy`: a call of a C99 inline function calls the
  internal copy when the choice for its position says so, and the
  external definition otherwise, also with two calls choosing
  differently.

The checks run in the interpreter when the file is elaborated
(`run_tac`), so a failure is an error inside the test.
-/

namespace VerifiedCC.C.SemTestsLinkAttrsFrontend

open Lean Elab Tactic
open LeanCFrontend LeanCFrontend.Ast VerifiedCC.C

/-- Parse and elaborate a C source: its program, or the identifiers of
its error diagnostics. -/
def parse (src : String) : Except (List String) Ast.Program :=
  let opts : LeanCFrontend.Options := {}
  let (tu, ds, sys) := Syntax.parseTextFull opts.dialect "test.c" src
  if ds.any (·.severity == .error) then .error ((ds.filter (·.severity == .error)).map (·.id)).toList else
  let (p, ds) := Elab.elaborate opts sys tu
  if ds.any (·.severity == .error) then .error ((ds.filter (·.severity == .error)).map (·.id)).toList else .ok p

/-- The C storage-class keyword for external linkage (spelt so that
the keyword does not appear in Lean source). -/
def kE : String := "ext" ++ "ern"

def parseOk (src : String) : TacticM Ast.Program :=
  match parse src with
  | .ok p => pure p
  | .error ids => throwError m!"rejected: {ids}"

def check (what : String) (b : Bool) : TacticM Unit :=
  unless b do throwError m!"failed: {what}"

def linked (ps : List Ast.Program) : Linked := { target := Target.x86_64_linux, profile := fun _ => VerifiedCC.C.Profile.base, units := ps }

def glob? (P : Ast.Program) (s : String) : Option GlobalVar := P.globals.toList.find? (·.symbol == s)
def fun? (P : Ast.Program) (s : String) : Option FunctionDecl := P.functions.toList.find? (·.symbol == s)

/-- The globals the body of `f` in unit `u` refers to. -/
def refsIn (L : Linked) (u : Nat) (f : String) : List String :=
  match L.funDefIn u f with
  | some (_, b) => stmtRefs b.body
  | none => []

def noInl : LinkChoice := ⟨fun _ f => f ++ "@inline", fun _ _ => false⟩
def allInl : LinkChoice := ⟨fun _ f => f ++ "@inline", fun _ _ => true⟩

theorem frontend_alias_forms : True := by
  run_tac do
    let p ← parseOk ("int t = 1; " ++ kE ++ " int a __attribute__((alias(\"t\"))); int g(void) { return 0; }
      int h(void) __attribute__((weak, alias(\"g\"))); " ++ kE ++ " int w __attribute__((weak));
      int c __attribute__((common)); inline int i1(void) { return 1; }
      " ++ kE ++ " inline __attribute__((gnu_inline)) int i2(void) { return 2; } static inline int i3(void) { return 3; }
      int u(void) { return i1() + i2() + i3() + w; }")
    check "object alias" ((glob? p "a").any fun g => g.status == .definition && g.init.isNone && g.attrs.aliasOf == some "t")
    check "function alias" ((fun? p "h").any fun f =>
      f.definition == .external && f.body.isNone && f.attrs.aliasOf == some "g" && f.attrs.weak)
    check "weak reference" ((glob? p "w").any fun g => g.status == .declaration && g.attrs.weak)
    check "common" ((glob? p "c").any (·.common))
    check "C99 inline" ((fun? p "i1").any (·.definition == .inlineOnly))
    check "gnu_inline" ((fun? p "i2").any (·.definition == .inlineOnly))
    check "static inline" ((fun? p "i3").any (·.definition == .internal))
  trivial

theorem frontend_inline_constraints_unchecked : True := by
  run_tac do
    let p ← parseOk "static int s; inline int bad(void) { return s; }"
    check "refers to s" (stmtRefs ((fun? p "bad").bind (·.body)).get!.body == ["s"])
    check "s internal" (declLinkage p "s" == some .internal)
    let p ← parseOk "inline int bad2(void) { static int k; return k++; }"
    check "lifted static of no linkage, modifiable"
      (p.globals.toList.any fun g => g.linkage == .none && !constObj g.type)
    -- An unused one is still the inline definition's (`ownedBy`), and
    -- another function's is not.
    let p ← parseOk "int other(void) { static int j; return j; }
      inline int bad3(void) { static int k; return 1; } int later(void) { static int m; return m; }"
    check "unused static owned"
      (p.globals.toList.any fun g => g.linkage == .none && ownedBy p "bad3" g && !constObj g.type)
    check "only its own" ((p.globals.toList.filter fun g => ownedBy p "bad3" g).length == 1)
    -- `sizeof s` is erased by the frontend: the reference is not seen.
    let p ← parseOk "static int s; inline unsigned long bad4(void) { return sizeof s; }"
    check "sizeof reference erased" (stmtRefs ((fun? p "bad4").bind (·.body)).get!.body == [])
    -- A parameter's array bound is not erased (the frontend keeps it,
    -- lean-c-frontend 205c176 and 9e5af26, `Param.outerBound`): `n` is
    -- seen.
    let p ← parseOk "static int n = 2; inline int bad5(int a[static n]) { return a[0]; }"
    check s!"parameter bound kept: {stmtRefs ((fun? p "bad5").bind (·.body)).get!.body}"
      (stmtRefs ((fun? p "bad5").bind (·.body)).get!.body == ["n"])
  trivial

theorem frontend_va_arg_pack_variadic : True := by
  run_tac do
    let p ← parseOk ("int f(int, ...); " ++ kE ++ " inline __attribute__((gnu_inline)) int g(int a, ...)
      { return f(a, __builtin_va_arg_pack()); } int h(void) { return g(1, 2); }")
    check "variadic inline-only" ((fun? p "g").any fun f => f.definition == .inlineOnly && f.type.variadic)
    check "never used" (!inlineUsable p "g")
    -- A variadic inline-only definition without the builtins is used.
    let p ← parseOk "inline int v(int n, ...) { return 1; } int h(void) { return v(1, 2); }"
    check "variadic without pack: usable" ((fun? p "v").any (·.type.variadic) && inlineUsable p "v")
    match parse ("int f(int, ...); " ++ kE ++ " inline __attribute__((gnu_inline)) int g(int a)
      { return f(a, __builtin_va_arg_pack()); }") with
    | .ok _ => throwError "va_arg_pack accepted in a non-variadic function"
    | .error _ => pure ()
  trivial

/-- A dead `static const int k` in section `my_sec` of an uncalled inline-only
body using the pack, beside a modifiable `int c` in `my_sec`: GCC 11 at
`-O0` emits only `c` and links, so `my_sec` holds modifiable data only. -/
theorem frontend_section_dead_static : True := by
  run_tac do
    let p ← parseOk ("int c __attribute__((section(\"my_sec\"))) = 1; int f(int, ...); " ++ kE ++
      " inline __attribute__((gnu_inline)) int g(int a, ...)
      { static const int k __attribute__((section(\"my_sec\"))) = 2; return f(a, __builtin_va_arg_pack_len()) + k; }
      int main(void) { return c; }")
    check "k dead" (p.globals.toList.any fun g => g.name == "k" && deadStatic p g)
    check "sec: modifiable data only" (sectionUses p == [("my_sec", 1)])
  trivial

/-- GCC 11.5 at `-O2` lowers `(float)round((double)x)` for a `float x`
to a call of `roundf`, which the unit never names: a section `roundf`
would capture it, so the name is refused (`compilerCalls`,
`ResolveOK.sectionLib`), though no entity of the unit has it. -/
theorem frontend_section_roundf : True := by
  run_tac do
    let p ← parseOk "double round(double); int x __attribute__((section(\"roundf\"))) = 1;
      float g(float y) { return (float)round((double)y); }"
    check "roundf not named" (!(usedSyms p).contains "roundf" && !p.functions.toList.any (·.symbol == "roundf"))
    check "section roundf refused" ((sectionNames p).any compilerCalls)
  trivial

/-- Every `static` definition counts as emitted (`rootFn`), with what it
calls: the `k` of the inline-only `f` that an unreferenced `static
inline` `g` calls counts, and so does its call as a direct call
(`directlyCalled`). GCC 11.5 emits no unreferenced `static inline`
function, but whether the definition itself was `inline` is lost: with
`static int t(void) { return f(); }` followed by `static inline int
t(void);`, the frontend records `t` inline, and GCC 11.5 at `-O0` emits
`t` and `k`. An inline-only `used` caller is no root: GCC 11.5 at `-O0`
emits nothing for it. -/
theorem frontend_static_roots : True := by
  run_tac do
    let p ← parseOk "inline int f(void) { static const int k = 2; return k; }
      static inline int g(void) { return f(); }"
    check "k live" (p.globals.toList.any fun g => g.name == "k" && !deadStatic p g)
    check "f called" ((linked [p]).directlyCalled LinkEnv.plain 0 p "f")
    let p ← parseOk "inline int f(void) { static const int k = 2; return k; }
      static int t(void) { return f(); } static inline int t(void);"
    check "t recorded inline" ((fun? p "t").any (·.isInline))
    check "k live after an inline redeclaration" (p.globals.toList.any fun g => g.name == "k" && !deadStatic p g)
    let p ← parseOk "inline int f(void) { static const int k = 2; return k; }
      inline __attribute__((used)) int g(void) { return f(); }"
    check "k dead under a used inline-only caller" (p.globals.toList.any fun g => g.name == "k" && deadStatic p g)
    check "f not called" (!(linked [p]).directlyCalled LinkEnv.plain 0 p "f")
  trivial

/-- A weak alias `a` of an unreferenced `static inline` `t`, the only
caller of the `always_inline` inline-only `h`, whose `static const int
k` is in `my_sec` beside a modifiable `int c`; another unit's `a`
overrides the alias. GCC 11.5 at `-O0` emits `t` and `k` before the
linker drops the alias, and refuses the section type conflict: `k`
counts (`rootFn`) and `my_sec` holds both kinds (`sectionKinds`). -/
theorem frontend_alias_target_root : True := by
  run_tac do
    let p ← parseOk "inline __attribute__((always_inline)) int h(void)
      { static const int k __attribute__((section(\"my_sec\"))) = 1; return k; }
      static inline int t(void) { return h(); }
      int a(void) __attribute__((weak, alias(\"t\")));
      int c __attribute__((section(\"my_sec\"))) = 2;"
    let q ← parseOk "int a(void) { return 0; }"
    check "k live" (p.globals.toList.any fun g => g.name == "k" && !deadStatic p g)
    check "my_sec: both kinds" ((sectionUses p).contains ("my_sec", 1) && (sectionUses p).contains ("my_sec", 2))
    check "a overridden" ((linked [p, q]).units.length == 2 && (fun? q "a").any (·.definition == .external))
  trivial

/-- An unreferenced ordinary `static int s(void)` calling the
`always_inline` inline-only `h`, whose `static const int k` is in
`my_sec` beside a modifiable `int g`: GCC 11.5 at `-O0` emits `s` and
`k`, and refuses the section type conflict, so `s` is a root (`rootFn`)
and `my_sec` holds both kinds (`sectionKinds` refuses). -/
theorem frontend_static_caller_section : True := by
  run_tac do
    let p ← parseOk "inline __attribute__((always_inline)) int h(void)
      { static const int k __attribute__((section(\"my_sec\"))) = 1; return k; }
      static int s(void) { return h(); }
      int g __attribute__((section(\"my_sec\"))) = 2;"
    check "k live" (p.globals.toList.any fun g => g.name == "k" && !deadStatic p g)
    check "my_sec: both kinds" ((sectionUses p).contains ("my_sec", 1) && (sectionUses p).contains ("my_sec", 2))
    check "h called" ((linked [p]).directlyCalled LinkEnv.plain 0 p "h")
  trivial

/-- A called inline-only `g` using the pack, whose `static const int k`
is in `my_sec` beside a modifiable `int c`: GCC 11.5 at `-O0` inlines
the call (`always_inline`), emits `k` and refuses the section type
conflict, so `k` counts (`liveFns`), though no call of the model uses
`g` (`inlineUsable`) and resolution makes no copy of it. -/
theorem frontend_called_pack_static : True := by
  run_tac do
    let p ← parseOk ("int c __attribute__((section(\"my_sec\"))) = 1; int f(int, ...); " ++ kE ++
      " inline __attribute__((always_inline, gnu_inline)) int g(int a, ...)
      { static const int k __attribute__((section(\"my_sec\"))) = 2; return f(a, __builtin_va_arg_pack_len()) + k; }
      int main(void) { return g(1, 2); }")
    check "k live" (p.globals.toList.any fun g => g.name == "k" && !deadStatic p g)
    check "my_sec: both kinds" ((sectionUses p).contains ("my_sec", 1) && (sectionUses p).contains ("my_sec", 2))
    check "never used" (!inlineUsable p "g")
    let L' := (linked [p]).resolveWith LinkEnv.plain noInl
    check "no copy of g" (L'.units.all fun Q => Q.functions.size == p.functions.size)
  trivial

/-- An unreferenced `static inline` `h`, the only user of a `missing`
or of an undefined weak `_Thread_local int t`: GCC 11.5 at `-O0` and
`-O2` emits neither `h` nor a reference to them, but resolution keeps
`h`, so `missing` stays a symbol of the link and its use counts
(`liveUsedSyms`, so `weakRefs` asks for a definition). The use of `t`
counts too (`liveExtRef`, so `nullTls` refuses): a spurious refusal,
the conservative direction. -/
theorem frontend_static_inline_uses_kept : True := by
  run_tac do
    let p ← parseOk (kE ++ " int missing(void); static inline int h(void) { return missing(); }
      int main(void) { return 0; }")
    check "missing used" ((liveUsedSyms p).contains "missing")
    check "missing a symbol after resolution"
      (((linked [p]).resolveWith LinkEnv.plain noInl).syms.contains ⟨none, "missing"⟩)
    let p ← parseOk (kE ++ " _Thread_local int t __attribute__((weak));
      static inline int h(void) { return t; } int main(void) { return 0; }")
    check "t live" ((linked [p]).liveExtRef "t")
  trivial

/-- Codex's case: an uncalled C99 `inline int helper(void)` with
`static const int k __attribute__((section("my_sec"))) = 2;`, beside a
modifiable `int c` in `my_sec`: GCC 11.5 at `-O0` emits only `c` and links,
so `k` is dead (`bodyDead`) and `my_sec` holds modifiable data only. -/
theorem frontend_uncalled_inline_static_dead : True := by
  run_tac do
    let p ← parseOk ("int c __attribute__((section(\"my_sec\"))) = 1;
      inline int helper(void) { static const int k __attribute__((section(\"my_sec\"))) = 2; return k; }
      int main(void) { return c; }")
    check "k dead" (p.globals.toList.any fun g => g.name == "k" && deadStatic p g)
    check "sec: modifiable data only" (sectionUses p == [("my_sec", 1)])
  trivial

/-- `static char *const p = "hello";` and `static char (*const q)[6] =
&"hello";` in an uncalled C17 inline definition: the initialisers are
the decay and the address of a string literal, which have no operation
that may be undefined (`litInit`), so `deadInit` accepts them. -/
theorem frontend_dead_string_init : True := by
  run_tac do
    let p ← parseOk ("inline int h(void) { static char *const p = \"hello\"; " ++
      "static char (*const q)[6] = &\"hello\"; return *p + (*q)[0]; } int main(void) { return 0; }")
    check "q dead" (p.globals.toList.any fun g => g.name == "q" && deadStatic p g)
    check "p dead" (p.globals.toList.any fun g => g.name == "p" && deadStatic p g)
    check "p: litInit" (p.globals.toList.all fun g => !deadStatic p g ||
      g.init.all fun i => (staticScalars i.typed).all litInit)
  trivial

/-- A known imprecision (docs/C-SEMANTICS.md, *Known imprecisions*): a
GNU `inline` definition of `f` that a later ordinary definition replaces
loses its body, but its lifted `static const int k` stays, owned by no
function (`bodyAt`), so `k` counts as emitted: a spurious refusal. -/
theorem frontend_replaced_inline_statics : True := by
  run_tac do
    let p ← parseOk (kE ++ " inline __attribute__((gnu_inline)) int f(void)
      { static const int k = 2; return k; } int f(void) { return 1; }")
    check "one f, ordinary" ((p.functions.toList.filter (·.symbol == "f")).all (·.definition == .external))
    check "k kept, no owner" (p.globals.toList.any fun g => g.name == "k" && bodyAt p g.loc.offset == none &&
      !deadStatic p g)
  trivial

/-- A block-scope `static int *const p = &missing;` of an uncalled
inline-only body using `__builtin_va_arg_pack_len` is lifted, but GCC 11
emits neither the body nor `p`, so the link needs no `missing`: `p` is a
`deadStatic`, neither of `liveUsedSyms` and `liveTypedRefs` has
`missing`, and resolution drops `p`. -/
theorem frontend_pack_static_dead : True := by
  run_tac do
    let p ← parseOk (kE ++ " int missing; int f(int, ...); " ++ kE ++
      " inline __attribute__((gnu_inline)) int g(int a, ...)
      { static int *const p = &missing; return f(a, __builtin_va_arg_pack_len()); }
      int main(void) { return 0; }")
    let some pg := p.globals.toList.find? (·.name == "p") | throwError "p not lifted"
    check "p is g's dead static" (deadStatic p pg)
    check "missing used by p" ((usedSyms p ++ typedRefs p).contains "missing")
    check "missing not live" (!(liveUsedSyms p).contains "missing" && !(liveTypedRefs p).contains "missing")
    let L' := (linked [p]).resolveWith LinkEnv.plain noInl
    check "p dropped" (L'.units.all fun Q => Q.globals.toList.all (·.name != "p"))
  trivial

theorem frontend_weak_override : True := by
  run_tac do
    let a ← parseOk "int f(void) __attribute__((weak)); int f(void) { return 1; }"
    let b ← parseOk "int f(void) { return 2; }"
    let L := linked [a, b]
    let L' := L.resolveWith LinkEnv.plain noInl
    check "strong prevails" ((L'.funDefs ⟨none, "f"⟩).map (·.1) == [1])
    let L' := (linked [a]).resolveWith LinkEnv.plain noInl
    check "weak alone" ((L'.funDefs ⟨none, "f"⟩).map (·.1) == [0])
  trivial

theorem frontend_weak_inline : True := by
  run_tac do
    let a ← parseOk (kE ++ " inline __attribute__((weak)) int f(void) { return 1; }")
    let b ← parseOk "int f(void) { return 2; }"
    check "weak inline recorded"
      ((fun? a "f").any fun f => f.definition == .external && f.isInline && f.attrs.weak)
    -- Resolution would drop it for `b`'s `f`; `ResolveOK.weakInline` refuses the pair.
    let L' := (linked [a, b]).resolveWith LinkEnv.plain noInl
    check "would be dropped" ((L'.funDefs ⟨none, "f"⟩).map (·.1) == [1])
    -- `weak` on a separate declaration that is not `inline`: GCC emits a
    -- weak `f`, but the merged entry is the same, so it is refused too.
    let c ← parseOk (kE ++ " int f(void) __attribute__((weak)); inline int f(void) { return 1; }")
    check "separate weak declaration merged"
      ((fun? c "f").any fun f => f.definition == .external && f.isInline && f.attrs.weak)
    -- A weak inline declaration without a body, accepted in a system
    -- header: both flags are kept, and `weakInline` refuses it once used.
    let d ← parseOk ("# 1 \"m.c\"\n# 1 \"/usr/include/h.h\" 1 3 4\n" ++
      "inline __attribute__((weak)) int f(void);\n# 2 \"m.c\" 2\nint g(void) { return f ? f() : 0; }\n")
    check "weak inline declaration"
      ((fun? d "f").any fun f => f.definition == .none && f.isInline && f.attrs.weak)
  trivial

theorem frontend_weak_alias : True := by
  run_tac do
    let a ← parseOk ("int __g(void) { return 1; } " ++ kE ++ " __typeof(__g) g __attribute__((weak, alias(\"__g\")));")
    let b ← parseOk "int g(void); int main(void) { return g(); }"
    let L' := (linked [a, b]).resolveWith LinkEnv.plain noInl
    check "call of g calls __g" (refsIn L' 1 "main" == ["__g"])
    check "g no symbol" (!L'.syms.contains ⟨none, "g"⟩)
    check "one block" (L'.resolve 1 "__g" == L'.resolve 0 "__g" && (L'.resolve 0 "__g").isSome)
    let c ← parseOk "int g(void) { return 3; }"
    let L' := (linked [a, b, c]).resolveWith LinkEnv.plain noInl
    check "overridden alias" (refsIn L' 1 "main" == ["g"] && (L'.funDefs ⟨none, "g"⟩).map (·.1) == [2])
  trivial

theorem frontend_weak_null : True := by
  run_tac do
    let a ← parseOk (kE ++ " int w __attribute__((weak)); int f(void) { return &w ? w : 0; }")
    let L' := (linked [a]).resolveWith ⟨fun s => s == "w", fun _ => false, fun _ => false⟩ noInl
    check "no reference to w" (refsIn L' 0 "f" == [])
    check "w no symbol" (!L'.syms.contains ⟨none, "w"⟩)
    let L' := (linked [a]).resolveWith LinkEnv.plain noInl
    check "defined by the environment" (refsIn L' 0 "f" == ["w", "w"])
    let a ← parseOk (kE ++ " int xs[] __attribute__((weak)); int f(void) { return xs != 0; } int *p = xs;")
    let L' := (linked [a]).resolveWith ⟨fun s => s == "xs", fun _ => false, fun _ => false⟩ noInl
    check "no reference to xs" (refsIn L' 0 "f" == [])
    check "p null" (((L'.units[0]?).bind fun P => (glob? P "p").bind fun g => g.init.map (·.flat.toList)) ==
      some [.zeros 8])
    -- `int *ps[2] = { &w, 0 };`: the null relocation's eight zero bytes
    -- merge with the second element's (`mergeZeros`), so startup reads
    -- both elements as null pointers from one run of 16 zero bytes, and
    -- the typed form no longer refers to `w`.
    let a ← parseOk (kE ++ " int w __attribute__((weak)); int *ps[2] = { &w, 0 };")
    check "ps flat before" ((glob? a "ps").bind (fun g => g.init.map (·.flat.toList)) == some [.addr "w" 0, .zeros 8])
    let L' := (linked [a]).resolveWith ⟨fun s => s == "w", fun _ => false, fun _ => false⟩ noInl
    check "ps: one zero run" (((L'.units[0]?).bind fun P => (glob? P "ps").bind fun g => g.init.map (·.flat.toList)) ==
      some [.zeros 16])
    check "ps typed: no reference to w" (((L'.units[0]?).bind fun P => (glob? P "ps").bind fun g =>
      g.init.map fun i => (staticScalars i.typed).all fun e => exprRefs e == []) == some true)
    let a ← parseOk (kE ++ " int xs[] __attribute__((weak)); int g(void) { return (*&xs) != 0; }")
    let L' := (linked [a]).resolveWith ⟨fun s => s == "xs", fun _ => false, fun _ => false⟩ noInl
    check "*&xs: no reference to xs" (refsIn L' 0 "g" == [])
    -- `((int *)&w) + 0` in a static initialiser: a typed scalar that
    -- refers to the null `w` other than as `&w`, refused (`nullTyped`).
    let a ← parseOk (kE ++ " int w __attribute__((weak)); int *p = ((int *)&w) + 0;")
    let r := (linked [a]).refMap ⟨fun s => s == "w", fun _ => false, fun _ => false⟩ noInl 0 a
    check "cast plus 0: not nullInitOK" ((glob? a "p").any fun g => g.init.any fun i =>
      (staticScalars i.typed).any fun e => (exprRefs e).any r.null && !nullInitOK r e)
    let a ← parseOk (kE ++ " int w __attribute__((weak)); int *p = &w;")
    let r := (linked [a]).refMap ⟨fun s => s == "w", fun _ => false, fun _ => false⟩ noInl 0 a
    check "&w: nullInitOK" ((glob? a "p").any fun g => g.init.any fun i =>
      (staticScalars i.typed).all fun e => nullInitOK r e)
    -- Pointer conversions of `&w` keep the null pointer: allowed.
    let a ← parseOk (kE ++
      " int w __attribute__((weak)); int *p = (int *)&w; void *q = &w; int *r = &*&w; long l = (long)&w;")
    let r := (linked [a]).refMap ⟨fun s => s == "w", fun _ => false, fun _ => false⟩ noInl 0 a
    for v in ["p", "q", "r", "l"] do
      check s!"converted &w ({v}): nullInitOK" ((glob? a v).any fun g => g.init.any fun i =>
        !(staticScalars i.typed).isEmpty && (staticScalars i.typed).all fun e => nullInitOK r e)
    -- `*f` decays to the same null pointer.
    let a ← parseOk (kE ++ " int f(void) __attribute__((weak)); int (*p)(void) = *f;")
    let r := (linked [a]).refMap ⟨fun s => s == "f", fun _ => false, fun _ => false⟩ noInl 0 a
    check "*f decay: nullInitOK" ((glob? a "p").any fun g => g.init.any fun i =>
      !(staticScalars i.typed).isEmpty && (staticScalars i.typed).all fun e => nullInitOK r e)
    -- A weak function's decay is allowed, as `&f` is.
    let a ← parseOk (kE ++ " int f(void) __attribute__((weak)); int (*p)(void) = f;")
    let r := (linked [a]).refMap ⟨fun s => s == "f", fun _ => false, fun _ => false⟩ noInl 0 a
    check "f decay: nullInitOK" ((glob? a "p").any fun g => g.init.any fun i =>
      !(staticScalars i.typed).isEmpty && (staticScalars i.typed).all fun e => nullInitOK r e)
    -- A cast to the same pointer type is `.cast` (`nullAddr`).
    let a ← parseOk (kE ++ " int xs[2] __attribute__((weak)); int h(void) { return (*(int (*)[2])&xs) != 0; }")
    let L' := (linked [a]).resolveWith ⟨fun s => s == "xs", fun _ => false, fun _ => false⟩ noInl
    check "same-type cast: no reference to xs" (refsIn L' 0 "h" == [])
    -- A weak thread-local reference keeps `threadLocal`, which
    -- `ResolveOK.nullTls` refuses to make null.
    let a ← parseOk (kE ++ " _Thread_local int w __attribute__((weak)); int f(void) { return &w != 0; }")
    check "weak tls" ((glob? a "w").any fun g => g.threadLocal && g.attrs.weak)
  trivial

theorem frontend_inline_copy : True := by
  run_tac do
    let a ← parseOk "inline int sq(int x) { return x * x; } int use(void) { return sq(3); }"
    let L' := (linked [a]).resolveWith LinkEnv.plain allInl
    check "copy called" (refsIn L' 0 "use" == ["sq@inline"])
    check "copy internal" ((L'.funDefs ⟨some 0, "sq@inline"⟩).length == 1)
    check "no external definition" (L'.funDefs ⟨none, "sq"⟩).isEmpty
    let L' := (linked [a]).resolveWith LinkEnv.plain noInl
    check "external called" (refsIn L' 0 "use" == ["sq"])
    -- Per call position: the first call uses the copy, the second the
    -- other unit's external definition.
    let a ← parseOk "inline int sq(int x) { return x * x; } int use(void) { return sq(3) + sq(4); }"
    let b ← parseOk "int sq(int x) { return -x; }"
    let mixed : LinkChoice := ⟨fun _ f => f ++ "@inline", fun u p => u == 0 && p.offset < 68⟩
    let L' := (linked [a, b]).resolveWith LinkEnv.plain mixed
    check "first copy, second external" (refsIn L' 0 "use" == ["sq@inline", "sq"])
    check "external in unit 1" ((L'.funDefs ⟨none, "sq"⟩).map (·.1) == [1])
    -- The address `&sq`, called through, is the external definition's:
    -- only the direct call uses the copy.
    let a ← parseOk "inline int sq(int x) { return x * x; } int use(void) { int (*p)(int) = &sq; return sq(3) + p(4); }"
    let L' := (linked [a, b]).resolveWith LinkEnv.plain allInl
    check "address external, call copy" (refsIn L' 0 "use" == ["sq", "sq@inline"])
  trivial

/-- A weak block-scope `static` is accepted and recorded as a weak
object with no linkage; GCC rejects it, and so does the semantics
(`ResolveOK.weakExt`). -/
theorem frontend_weak_static : True := by
  run_tac do
    let a ← parseOk "static int h(void) { static int k __attribute__((weak)) = 1; return k; } int main(void) { return h(); }"
    check "weak, no linkage" (a.globals.toList.any fun g => g.name == "k" && g.linkage == .none && g.attrs.weak)
  trivial

/-- The pinned frontend merges a declaration `int g(void) __asm__("f");`
with a later inline-only definition of `f` into one entry, without `g`
(not even among its `declLocs`), and the call `g()` refers to `f`. GCC
calls the external definition there; the semantics, which sees only the
merged entry, would let the call use the inline copy. This is a known
imprecision (docs/C-SEMANTICS.md, *Known imprecisions*;
kim-em/lean-c-frontend#153); this test records the merge so that a
frontend fix is noticed. -/
theorem frontend_asm_inline_merge : True := by
  run_tac do
    let a ← parseOk "int g(void) __asm__(\"f\");\ninline int f(void) { return 1; }\nint main(void) { return g(); }"
    check "one entry f" ((a.functions.toList.map (·.symbol)) == ["f", "main"])
    check "inline-only, one declaration" ((fun? a "f").any fun f =>
      f.definition == .inlineOnly && f.name == "f" && f.declLocs.size == 1)
    check "g() calls f" (refsIn (linked [a]) 0 "main" == ["f"])
  trivial

/-- The same merge loses `_Noreturn`: after `int other(void)
__asm__("f");`, a declaration `_Noreturn int f(void);` is merged into the
entry for `other`, which keeps the symbol `f` and is not `_Noreturn`.
`ResolveOK.inlineNoreturn` cannot see the lost specifier, so an
inline-only `f` elsewhere would be accepted with a copy that returns.
This is the same known imprecision (*Known imprecisions*;
kim-em/lean-c-frontend#153), unreachable through the intake, which
refuses inline-only definitions; this test records it. -/
theorem frontend_asm_noreturn_merge : True := by
  run_tac do
    let a ← parseOk "int other(void) __asm__(\"f\");\n_Noreturn int f(void);\nint main(void) { return 0; }"
    check "one entry of symbol f, not _Noreturn" ((a.functions.toList.filter (·.symbol == "f")).map
      (fun f => (f.name, f.noreturn)) == [("other", false)])
  trivial

/-- The converse merge erases the inline-only body: with `int g(void)
__asm__("f"); int g(void) { return 2; }` and a later `inline int f(void) { return 1;
}`, the frontend keeps one entry of symbol `f`, `g`'s external
definition, and drops the inline-only body of `f`, so the units are
plain: neither `ResolveOK.inlineAsm` nor the intake's refusal of
inline-only definitions sees the discarded body, which GCC at `-O2` may
still use for `f()`. This is the same known imprecision (*Known
imprecisions*; kim-em/lean-c-frontend#153); this test records it. -/
theorem frontend_asm_inline_body_erased : True := by
  run_tac do
    let a ← parseOk "int g(void) __asm__(\"f\");\nint g(void) { return 2; }\ninline int f(void) { return 1; }\nint main(void) { return f(); }"
    check "one entry of symbol f, g's external definition" ((a.functions.toList.filter (·.symbol == "f")).map
      (fun f => (f.name, f.definition == .external)) == [("g", true)])
    check "plain" ((linked [a]).plain)
  trivial

/-- A quoted assembler name keeps its quotes: the symbol of
`EXT int a __asm__("\"x\"")` is `"x"`, which GNU as reads as `x`, so
`ResolveOK.symSpell` refuses it (`quote_sym_refused`); so does a
trailing space (`__asm__("x ")`, `space_sym_refused`). -/
theorem frontend_asm_quoted : True := by
  run_tac do
    let a ← parseOk ("int t = 3;\n" ++ kE ++ " int a __asm__(\"\\\"x\\\"\") __attribute__((alias(\"t\")));")
    check "symbol keeps the quotes" ((a.globals.toList.find? (·.name == "a")).any fun g => g.symbol == "\"x\"" && !symSpellOK g.symbol)
    let a ← parseOk ("int t = 3;\n" ++ kE ++ " int a __asm__(\"x \") __attribute__((alias(\"t\")));")
    check "symbol keeps the space" ((a.globals.toList.find? (·.name == "a")).any fun g => g.symbol == "x " && !symSpellOK g.symbol)
  trivial

/-- Attributes on block-scope declarations, which GCC ignores (`alias`)
or rejects (`section` on a block-scope `EXT` declaration): the
frontend merges an `alias` into the entity, which has a block-scope
declaration (`blockDecl`), so `ResolveOK.blockAttrs` refuses it; such a
`section` the frontend rejects, as GCC does (`attr.section-not-allowed`,
lean-c-frontend 9a423d8). A block-scope `static` object may have a
section, as in GCC 11, which emits it into that section: the frontend
accepts it. -/
theorem frontend_block_attrs : True := by
  run_tac do
    let a ← parseOk ("int t(void) { return 4; }\nint main(void) { " ++ kE ++
      " int a(void) __attribute__((alias(\"t\"))); return a(); }")
    check "a: alias, block declaration" ((fun? a "a").any fun f =>
      f.attrs.aliasOf == some "t" && blockDecl f.declLocs)
    match parse ("int t = 3;\nint main(void) { " ++ kE ++
      " int t __attribute__((section(\"us\"))); return t; }") with
    | .error ids => check s!"t: section rejected: {ids}" (ids.contains "attr.section-not-allowed")
    | .ok _ => check "t: block-scope section rejected" false
    match parse "int main(void) { static int x __attribute__((section(\"foo\"))); return x; }" with
    | .error ids => check s!"static x: section accepted: {ids}" false
    | .ok _ => pure ()
  trivial

/-- A block-scope `EXT` declaration with `__asm__("a")` and
`section("foo")` (which GCC rejects on such a declaration; a block-scope
`static` object may have one, `frontend_block_attrs`) is rejected by the frontend
(`attr.section-not-allowed`, lean-c-frontend 9a423d8), where it used to
merge the section into `a` and keep no block-scope declaration
(kim-em/lean-c-frontend#153). -/
theorem frontend_asm_block_section_merge : True := by
  run_tac do
    match parse ("int a = 2;\nint main(void) { " ++ kE ++
      " int other __asm__(\"a\") __attribute__((section(\"foo\"))); return other; }") with
    | .error ids => check s!"other: section rejected: {ids}" (ids.contains "attr.section-not-allowed")
    | .ok _ => check "other: block-scope section rejected" false
  trivial

/-- `_Generic`'s controlling expression is erased too: no reference to
the `static` `s` remains in the inline-only `f`, so `InlineRefsOK`
cannot see the 6.7.4p3 violation (*Limitation*). -/
theorem frontend_generic_control_erased : True := by
  run_tac do
    let a ← parseOk "static int s;\ninline int f(void) { return _Generic(s, int: 0); }"
    check "no reference to s" ((fun? a "f").any fun f => f.body.any fun b => stmtRefs b.body == [])
  trivial

/-- An overridden designated initialiser (C17 6.7.9p19 need not evaluate
it): the frontend keeps no reference to `s` in `int a[1] = { [0] = s,
[0] = 1 };`, so `InlineRefsOK` does not see the 6.7.4p3 violation of an
inline definition naming a `static` (*Known imprecisions*). -/
theorem frontend_overridden_init_erased : True := by
  run_tac do
    let a ← parseOk "static int s;\ninline int f(void) { int a[1] = { [0] = s, [0] = 1 }; return a[0]; }"
    check "no reference to s" ((fun? a "f").any fun f => f.body.any fun b => !(stmtRefs b.body).contains "s")
  trivial

/-- A common `c` with a weak alternate name `wc` that only an inline
definition's body refers to: the frontend keeps `c` common and strong,
and `wc` weak in `sharedGlobals` (where GCC, inlining `read_c` into
`use`, emits `.comm c` and `.weak c`), so `ResolveOK.commonWeak` must
look at `sharedGlobals` (`common_weak_shared_refused`). -/
theorem frontend_common_weak_shared : True := by
  run_tac do
    let a ← parseOk ("int c __attribute__((common));\n" ++ kE ++ " int wc __asm__(\"c\") __attribute__((weak));\n" ++
      "inline int read_c(void) { return wc; }\nint use(void) { return read_c(); }")
    check "c common and strong" ((glob? a "c").any fun g => g.common && !g.attrs.weak)
    check "wc weak in sharedGlobals" (a.sharedGlobals.toList.any fun g => g.symbol == "c" && g.attrs.weak)
  trivial

/-- `int c = 7;` with a weak alternate name `wc` whose only reference is
dead (`if (0) return wc;`): the frontend counts it and merges `weak`
onto `c`, but `c`'s own attributes are not weak (`ownAttrs`), where GCC
drops the reference and emits `c` strong; with a common `c` in another
unit, `ResolveOK.commonWeak` refuses the link (`common_weak_merged_refused`). -/
theorem frontend_common_merged_weak : True := by
  run_tac do
    let b ← parseOk ("int c = 7;\n" ++ kE ++ " int wc __asm__(\"c\") __attribute__((weak));\n" ++
      "int read_c(void) {\n  if (0) return wc;\n  return c;\n}")
    check "c weak by merge, not its own" ((glob? b "c").any fun g =>
      g.attrs.weak && g.status != .declaration && !(g.ownAttrs.getD g.attrs).weak)
  trivial

/-- An `asm` template that names a section's bound: the frontend keeps
the template (`asmTemplates`), non-empty, and no
reference to it (`usedSyms`), so only `ResolveOK.asmPlain` refuses it. -/
theorem frontend_asm_bound : True := by
  run_tac do
    let a ← parseOk ("int c __attribute__((section(\"my_sec\"))) = 42;\n" ++
      "int main(void) { int r; __asm__ volatile(\"movl __start_my_sec(%%rip), %0\" : \"=r\"(r)); return r; }")
    check "non-empty template" ((asmTemplates a).any (· != ""))
    check "bound is a bound of the unit" ((boundSyms a).contains "__start_my_sec")
    check "no C reference to it" (!(usedSyms a).contains "__start_my_sec")
  trivial

end VerifiedCC.C.SemTestsLinkAttrsFrontend
