/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.C.Libc.Glibc
import TrackerTheorems.Statements
import VerifiedCC.C.VolChecks
import LeanCFrontend.Check.WellTyped
import TrackerTheorems.Stdio
import TrackerTheorems.Top.StartMem

/-!
# Tests of the stdio world: selection, `LibFits`, the call clauses and `StepClause`

`TrackerTheorems/Common.lean` and `TrackerTheorems/Statements.lean`, on
concrete links (#1260). Fixtures:
* `StdinFits` in a world with `getchar`: refused over a link in which
  a unit uses `stdin` (either unit of two, the second through a helper
  beside the first's `main`), uses `_IO_2_1_stdin_`, defines it,
  defines `stdin`, or has its own `static int stdin;` (internal
  linkage); `WorldFits` refused over the helper's links by `StdinFits`
  alone, its other conjuncts holding; accepted with no
  `stdin` symbol, an unused declaration, or (any link) in a world
  without `getchar`;
* the selectors (`LibFn.contract?`): `printf` and `puts`, when listed,
  with `stdout` reads in a world with `fputs` and without them in one
  without; `fputs` installed with its type rebased into a unit whose
  `struct _IO_FILE` is not glibc's index, at the first unit that hosts
  it (of one or of two that do), and no contract when no unit does;
* `LibFits`, decided: an opaque `FILE` at another index (accepted), and
  refusals: `stdout` defined, unused (no symbol), `const`, `volatile`,
  `restrict`, `_Thread_local`, of another type, and a function named
  `stdout` in another unit beside the accepted object (each one
  condition changed); no `struct _IO_FILE` (no home, its absence
  asserted, and so no compatible declaration either); an incompatible completed
  `struct _IO_FILE` in either link order, in a unit declaring both
  `fputs` and `stdout`, only `stdout`, or only `fputs`;
* `ArgTysAgree`: a stream argument of a unit's own completed `struct
  _IO_FILE *` and a first argument of another type (refused) and of an
  opaque one (accepted), on synthetic call sites (the indirect call
  through a non-prototype pointer, in a world that passes `LibFits`, is
  not constructed);
* `ConvTy` and `PrintfOK`: same-width and signedness mismatches, the
  character pointers `%s` accepts and the volatile one it refuses, the
  `INT_MAX` bound of the rendering exactly at and just above it
  (through a length lemma, with no long list built), and a missing
  conversion argument type;
* the strings' volatility (`StrNonVol`, through the argument
  expressions): the empty string in `union { volatile char v; char s; }
  u`, refused through `(const char *)&u.v` and accepted through
  `(const char *)&u.s` over the same byte (no volatile bit by the bytes
  alone); a volatile terminator judged by the bytes; `puts`'s clause; and
  `printf`'s format and `%s` checks each through its own argument
  expression (`exprs[0]` and `exprs[i + 1]`);
* today's judgement of a volatile array member of a union that a
  non-volatile member overlaps (not volatile; pinned for #1296);
* the call clauses' dispatch: `printf`'s is `PrintfOK`, `fputs`'s asks
  `ArgTysAgree`;
* `StepClause`, at a step's endpoints: memory kept, and `stdout =
  stdout;`'s fragments over integer bytes, accepted in a world with
  `fputs`; a change and its restoring store, each refused there; a step
  changing `stdout`'s byte accepted in a world without `fputs`; in a
  world with `stdout` modelled and no `fputs` (`wM`), a kept step
  accepted and a changing one refused, and `LibFits` asks a glibc
  `stdout` (accepted for `uFile`; refused for a defined one, one of
  another type, and a unit with no `FILE` home); with `getchar` too
  (`wMG`), that link passes both `StdinFits` and `LibFits`;
* `CallsOK`: an external call of `puts`, unlisted, at a reachable state
  breaks it.
-/

namespace VerifiedCC.StdioWorldTests

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.C VerifiedCC.C.Libc TrackerTheorems.Common

def pos : SrcPos := { file := "w.c", line := 1, col := 1, offset := 0 }

def intT : QualType := .mk (.int .int) {} none

/-- `struct tag { int a; }`, complete. -/
def compInt (tag : String) : Composite :=
  { tag := some tag, isUnion := false, members := #[{ name := some "a", type := intT, offset := 0, align := 4 }],
    size := 4, align := 4, complete := true, hasFlexibleArray := false, packed := false }

/-- `struct tag;`, incomplete. -/
def compInc (tag : String) : Composite :=
  { tag := some tag, isUnion := false, members := #[], size := 0, align := 1, complete := false,
    hasFlexibleArray := false, packed := false }

/-- `const char *`. -/
def ccharP : QualType := .mk (.pointer (.mk (.int .char) { const := true } none)) {} none

/-- `FILE *`, `FILE` the unit's composite `c`. -/
def fileP (c : Nat) : QualType := .mk (.pointer (.mk (.composite c) {} (some "FILE"))) {} none

/-- `int fputs(const char *, FILE *)` with `FILE` the composite `c`. -/
def fputsAt (c : Nat) : FunType := .mk intT [ccharP, fileP c] false true

def decl (name : String) (t : FunType) : FunctionDecl :=
  { name := name, symbol := name, type := t, linkage := .external, definition := .none,
    isInline := false, noreturn := false, loc := pos }

/-- `FILE *stdout;`, declared with external linkage and no definition (glibc's object). -/
def stdoutG (c : Nat) : GlobalVar :=
  { name := "stdout", symbol := "stdout", type := fileP c, linkage := .external, status := .declaration,
    threadLocal := false, align := 8, readOnly := false, loc := pos }

def mainTy : FunType := .mk intT [] false true

/-- `int main(void) { stdout; }`: a use of `stdout`, so it is a symbol of the link. -/
def useBody (c : Nat) : FunctionBody :=
  { params := #[], locals := #[], body := .expr (.mk (.var (.global "stdout")) (fileP c) .lvalue default) }
def mainUse (c : Nat) : FunctionDecl := { decl "main" mainTy with definition := .external, body := some (useBody c) }

/-- `int main(void) { }`: no use of `stdout`. -/
def emptyBody : FunctionBody := { params := #[], locals := #[], body := .block #[] #[] }
def mainNoUse : FunctionDecl := { decl "main" mainTy with definition := .external, body := some emptyBody }

def prog (cs : Array Composite) (gs : Array GlobalVar) (fs : Array FunctionDecl) : Ast.Program :=
  { target := "x86_64-linux", composites := cs, enums := #[], globals := gs, functions := fs, strings := #[] }

def link (us : List Ast.Program) : Linked := { target := Target.x86_64_linux, profile := fun _ => Profile.base, units := us }

/-- The unit: `struct Q` at 0, an opaque `struct _IO_FILE` at 1 (glibc's is 6), `fputs`'s prototype,
`stdout` declared and used. -/
def uFile : Ast.Program := prog #[compInt "Q", compInc "_IO_FILE"] #[stdoutG 1] #[decl "fputs" (fputsAt 1), mainUse 1]

/-- A unit with no `struct _IO_FILE` and nothing of stdio. -/
def uNone : Ast.Program := prog #[compInt "Q"] #[] #[]

/-- A unit that completes `struct _IO_FILE` as `struct { int a; }` (entry 0) and declares `fputs` and `stdout`. -/
def uBad : Ast.Program := prog #[compInt "_IO_FILE"] #[stdoutG 0] #[decl "fputs" (fputsAt 0)]

def wF : World := { libc := [.putchar, .fputs] }

/-! ### `stdin` in a world with `getchar` (`StdinFits`) -/

/-- `FILE *stdin;` (or another name of glibc's stdin state), declared, or defined. -/
def stdinG (name : String) (c : Nat) (defined : Bool := false) : GlobalVar :=
  { stdoutG c with name := name, symbol := name, status := if defined then .definition else .declaration }

/-- `int main(void) { stdin; }`: a use of `stdin`, so it is a symbol of the link. -/
def useInBody (c : Nat) : FunctionBody :=
  { params := #[], locals := #[], body := .expr (.mk (.var (.global "stdin")) (fileP c) .lvalue default) }
def mainUseIn (c : Nat) : FunctionDecl := { decl "main" mainTy with definition := .external, body := some (useInBody c) }

/-- `stdin` declared and used; declared and not used; defined. -/
def uIn : Ast.Program := prog #[compInc "_IO_FILE"] #[stdinG "stdin" 0] #[mainUseIn 0]
def uInUnused : Ast.Program := prog #[compInc "_IO_FILE"] #[stdinG "stdin" 0] #[mainNoUse]
def uInDef : Ast.Program := prog #[compInc "_IO_FILE"] #[stdinG "stdin" 0 true] #[]
def uCtlDef : Ast.Program := prog #[compInc "_IO_FILE"] #[stdinG "_IO_2_1_stdin_" 0 true] #[]
def uMain : Ast.Program := prog #[] #[] #[mainNoUse]

/-- `static int stdin;`, a unit's own object of internal linkage (a unit
that does not include `<stdio.h>`), defined. -/
def uInStatic : Ast.Program :=
  prog #[] #[{ stdinG "stdin" 0 true with type := intT, linkage := .internal }] #[]

/-- `int helper(void) { name; }`: a function other than `main` that uses
the object `name`, so that a link of `uMain` and its unit has one `main`. -/
def useNameBody (name : String) (c : Nat) : FunctionBody :=
  { params := #[], locals := #[], body := .expr (.mk (.var (.global name)) (fileP c) .lvalue default) }
def helperUse (name : String) (c : Nat) : FunctionDecl :=
  { decl "helper" mainTy with definition := .external, body := some (useNameBody name c) }

/-- A helper's unit: `stdin`, or glibc's control object `_IO_2_1_stdin_`,
declared and used by the helper. -/
def uHelperIn : Ast.Program := prog #[compInc "_IO_FILE"] #[stdinG "stdin" 0] #[helperUse "stdin" 0]
def uHelperCtl : Ast.Program :=
  prog #[compInc "_IO_FILE"] #[stdinG "_IO_2_1_stdin_" 0] #[helperUse "_IO_2_1_stdin_" 0]

def wG : World := { libc := [.getchar, .printf], stdin := some [0x61] }

-- Accepted: a unit with no `stdin`, an empty file, and a declaration of `stdin` no unit uses.
example : StdinFits (link [uMain]) wG = true := by decide
example : StdinFits (link [uMain]) { wG with stdin := some [] } = true := by decide
example : StdinFits (link [uInUnused]) wG = true := by decide
-- Refused: a unit that uses `stdin`, in either position of a two-unit link, one that defines it,
-- and one that defines glibc's control object.
example : StdinFits (link [uIn]) wG = false := by decide
example : StdinFits (link [uMain, uHelperIn]) wG = false := by decide
example : StdinFits (link [uMain, uHelperCtl]) wG = false := by decide
example : StdinFits (link [uIn, uNone]) wG = false := by decide
example : StdinFits (link [uMain, uInDef]) wG = false := by decide
example : StdinFits (link [uMain, uCtlDef]) wG = false := by decide
-- Refused too, by policy: a unit's own `static int stdin;` (internal linkage).
example : StdinFits (link [uMain, uInStatic]) wG = false := by decide
-- `WorldFits` refuses the link of `main` and the helper that uses
-- `stdin`, or the control object, by `StdinFits` alone: its other
-- conjuncts hold (`LibOK`, `StartupClass`, and `MainFits`, one `main`).
theorem worldFits_helperIn_others (u : Ast.Program) (hu : u = uHelperIn ∨ u = uHelperCtl) :
    LibOK (link [uMain, u]) wG ∧ StartupClass (link [uMain, u]) ∧ MainFits (link [uMain, u]) ∧
      ¬ WorldFits (link [uMain, u]) wG := by
  have hlib : LibOK (link [uMain, u]) wG :=
    ⟨by intro fn h; simp [wG] at h; rcases h with rfl | rfl <;> rfl, fun h => by simp [wG] at h, fun h => by simp [wG] at h⟩
  rcases hu with rfl | rfl
  · exact ⟨hlib, TrackerTheorems.Top.startupClass_of_check (by decide),
      ⟨0, mainNoUse, emptyBody, by decide, rfl, rfl, by decide, rfl, by decide, rfl, rfl, by decide⟩,
      fun h => absurd h.2.1 (by decide)⟩
  · exact ⟨hlib, TrackerTheorems.Top.startupClass_of_check (by decide),
      ⟨0, mainNoUse, emptyBody, by decide, rfl, rfl, by decide, rfl, by decide, rfl, rfl, by decide⟩,
      fun h => absurd h.2.1 (by decide)⟩
-- The same links in a world without `getchar`: nothing asked of them.
example : StdinFits (link [uIn]) {} = true := by decide
example : StdinFits (link [uMain, uInDef]) { libc := [.printf] } = true := by decide

/-! ### The selectors -/

-- `printf` and `puts`, when listed, admit reads of `stdout` exactly in a world with `fputs`.
example (S : C.Linked) (syms : String → Nat) :
    LibFn.printf.contract? { libc := [.printf, .fputs] } S syms = some (Libc.printf (some (syms "stdout"))) := by
  simp [LibFn.contract?, World.so?]
example (S : C.Linked) (syms : String → Nat) :
    LibFn.puts.contract? { libc := [.puts] } S syms = some (Libc.puts none) := by
  simp [LibFn.contract?, World.so?]

-- `fputs`'s type is rebased into the unit's tables: `FILE` is its entry 1.
theorem rebase_uFile : Glibc.lib.rebase (link [uFile]) Glibc.fputsEntry = some (0, fputsAt 1) := by decide
-- The home is the first unit that hosts the type: unit 1 when unit 0 has no `struct _IO_FILE`.
theorem rebase_second : Glibc.lib.rebase (link [uNone, uFile]) Glibc.fputsEntry = some (1, fputsAt 1) := by decide
-- Two units that host it, with `struct _IO_FILE` at 1 and at 0: the first is the home, in
-- either order.
def uFile0 : Ast.Program := prog #[compInc "_IO_FILE"] #[] #[]
theorem rebase_first : Glibc.lib.rebase (link [uFile, uFile0]) Glibc.fputsEntry = some (0, fputsAt 1) := by decide
theorem rebase_first' : Glibc.lib.rebase (link [uFile0, uFile]) Glibc.fputsEntry = some (0, fputsAt 0) := by decide
-- No unit hosts it: no home.
theorem rebase_none : Glibc.lib.rebase (link [uNone]) Glibc.fputsEntry = none := by decide

example (syms : String → Nat) :
    (LibFn.fputs.contract? wF (link [uFile]) syms).map (·.type) = some (some (0, fputsAt 1)) := by
  simp [LibFn.contract?, wF, rebase_uFile]
example (syms : String → Nat) :
    (LibFn.fputs.contract? wF (link [uNone, uFile]) syms).map (·.type) = some (some (1, fputsAt 1)) := by
  simp [LibFn.contract?, wF, rebase_second]
-- With two units that host it, the installed type is the first's, in either order.
example (syms : String → Nat) :
    (LibFn.fputs.contract? wF (link [uFile, uFile0]) syms).map (·.type) = some (some (0, fputsAt 1)) := by
  simp [LibFn.contract?, wF, rebase_first]
example (syms : String → Nat) :
    (LibFn.fputs.contract? wF (link [uFile0, uFile]) syms).map (·.type) = some (some (0, fputsAt 0)) := by
  simp [LibFn.contract?, wF, rebase_first']
-- The installed contract is `Libc.fputs` at `stdout`'s address.
example (syms : String → Nat) :
    LibFn.fputs.contract? wF (link [uFile]) syms = some { Libc.fputs (syms "stdout") with type := some (0, fputsAt 1) } := by
  simp [LibFn.contract?, wF, rebase_uFile]
example (syms : String → Nat) : LibFn.fputs.contract? wF (link [uNone]) syms = none := by
  simp [LibFn.contract?, wF, rebase_none]
-- Unlisted, there is none even where a home exists.
example (syms : String → Nat) : LibFn.fputs.contract? {} (link [uFile]) syms = none := by
  simp [LibFn.contract?]

/-! ### `LibFits` -/

/-- `LibFits` in `wF`, decided. -/
instance (S : C.Linked) : Decidable (LibFits S wF) := by unfold LibFits; infer_instance

-- An opaque `FILE` at an index other than glibc's: accepted.
theorem fits_uFile : LibFits (link [uFile]) wF := by decide
-- With a second unit that has nothing of stdio, still accepted.
example : LibFits (link [uNone, uFile]) wF := by decide
-- A world without `fputs` asks nothing.
example : LibFits (link [uBad]) {} := fun h => absurd h (by decide)

/-- `uFile` with its `stdout` declaration changed by `f`. -/
def uStdout (f : GlobalVar → GlobalVar) : Ast.Program :=
  { uFile with globals := #[f (stdoutG 1)] }

-- Refused, each for one changed condition: `stdout` defined by the unit;
example : ¬ LibFits (link [uStdout fun g => { g with status := .definition }]) wF := by decide
-- declared but unused, so no symbol of the link;
example : ¬ LibFits (link [{ uFile with functions := #[decl "fputs" (fputsAt 1), mainNoUse] }]) wF := by decide
-- `const`, `volatile` or `restrict`;
example : ¬ LibFits (link [uStdout fun g => { g with type := .mk (fileP 1).ty { const := true } none }]) wF := by decide
example : ¬ LibFits (link [uStdout fun g => { g with type := .mk (fileP 1).ty { volatile := true } none }]) wF := by decide
example : ¬ LibFits (link [uStdout fun g => { g with type := .mk (fileP 1).ty { restrict := true } none }]) wF := by
  decide
-- `_Thread_local`;
example : ¬ LibFits (link [uStdout fun g => { g with threadLocal := true }]) wF := by decide
-- of another type (`int *`, and a pointer to another structure);
example : ¬ LibFits (link [uStdout fun g => { g with type := .mk (.pointer intT) {} none }]) wF := by decide
example : ¬ LibFits (link [uStdout fun g => { g with type := fileP 0 }]) wF := by decide
-- no unit hosts `fputs`'s type: the unit's `FILE` is an opaque `struct OTHER` (entry 1), with no
-- `struct _IO_FILE` (`stdout` then has no compatible type either).
def uOther : Ast.Program := { uFile with composites := #[compInt "Q", compInc "OTHER"] }
example : Glibc.lib.rebase (link [uOther]) Glibc.fputsEntry = none := by decide
example : ¬ LibFits (link [uOther]) wF := by decide
-- a function named `stdout`, declared in another unit beside the accepted object.
def uStdoutFn : Ast.Program := prog #[] #[] #[decl "stdout" mainTy]
example : ¬ LibFits (link [uFile, uStdoutFn]) wF := by decide
-- An incompatible completed `struct _IO_FILE`, in either link order.
example : ¬ LibFits (link [uFile, uBad]) wF := by decide
example : ¬ LibFits (link [uBad, uFile]) wF := by decide
-- Only `stdout` there disagreeing (no declaration of `fputs` in that unit), in either order.
def uBadObj : Ast.Program := { uBad with functions := #[] }
example : ¬ LibFits (link [uFile, uBadObj]) wF := by decide
example : ¬ LibFits (link [uBadObj, uFile]) wF := by decide
-- Only `fputs` there disagreeing (no `stdout`), in either order.
def uBadFn : Ast.Program := { uBad with globals := #[] }
example : ¬ LibFits (link [uFile, uBadFn]) wF := by decide
example : ¬ LibFits (link [uBadFn, uFile]) wF := by decide

/-! ### `ArgTysAgree` -/

/-- A call of `fputs` from unit `u` with the argument types `tys`. -/
def callSite (u : Nat) (act : Act) (m : Mem) (tys : List CType) : CallSite :=
  ⟨u, act, "fputs", fputsAt 0, [], tys, [], m, []⟩

/-- `ArgTysAgree` from its decided form at glibc's two parameters. -/
theorem argTysAgree_of {S : C.Linked} {cs : CallSite}
    (h : (Glibc.fputsTy.params.zipIdx.all fun (q, i) => match cs.argTys[i]? with
      | some a => Libc.compatB (S.withLib Libc.Glibc.lib) S.units.length cs.u
          (Libc.Glibc.lib.pairsIn S { sym := "fputs", ty := Glibc.fputsTy, contract := {} } cs.u) q.ty a
      | none => false) = true) : ArgTysAgree S .fputs cs := by
  intro t ht i q hq
  simp only [LibFn.libTy, Option.some.injEq] at ht
  subst ht
  have := List.all_eq_true.1 h (q, i) (by
    rw [List.mem_iff_getElem?]
    exact ⟨i, by simp [List.getElem?_zipIdx, hq]⟩)
  revert this
  dsimp only
  cases cs.argTys[i]? with
  | none => simp
  | some a => exact fun h => ⟨a, rfl, h⟩

-- A call from a unit whose `struct _IO_FILE` (entry 0) is `struct { int a; }`, with its own
-- `struct _IO_FILE *`: refused (C17 6.5.2.2p6, 6.2.7p1).
example (act : Act) (m : Mem) : ¬ ArgTysAgree (link [uFile, uBadFn]) .fputs (callSite 1 act m [ccharP.ty, (fileP 0).ty]) := by
  intro h
  obtain ⟨a, ha, hc⟩ := h _ rfl 1 _ rfl
  simp only [callSite, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at ha
  subst ha
  revert hc; dsimp only [callSite]; decide
-- The same call from the unit with the opaque one: accepted.
example (act : Act) (m : Mem) : ArgTysAgree (link [uFile, uBadFn]) .fputs (callSite 0 act m [ccharP.ty, (fileP 1).ty]) :=
  argTysAgree_of (by dsimp only [callSite]; decide)
-- A missing argument (the call site's types have no second entry): refused.
example (act : Act) (m : Mem) : ¬ ArgTysAgree (link [uFile]) .fputs (callSite 0 act m [ccharP.ty]) := by
  intro h
  obtain ⟨a, ha, -⟩ := h _ rfl 1 _ rfl
  simp [callSite] at ha
-- A first argument of another type (`int *`), with a valid stream: refused.
example (act : Act) (m : Mem) : ¬ ArgTysAgree (link [uFile]) .fputs (callSite 0 act m [.pointer intT, (fileP 1).ty]) := by
  intro h
  obtain ⟨a, ha, hc⟩ := h _ rfl 0 _ rfl
  simp only [callSite, List.getElem?_cons_zero, Option.some.injEq] at ha
  subst ha
  revert hc; dsimp only [callSite]; decide
-- A stream argument of another pointer type (`int *`): refused.
example (act : Act) (m : Mem) : ¬ ArgTysAgree (link [uFile]) .fputs (callSite 0 act m [ccharP.ty, .pointer intT]) := by
  intro h
  obtain ⟨a, ha, hc⟩ := h _ rfl 1 _ rfl
  simp only [callSite, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at ha
  subst ha
  revert hc; dsimp only [callSite]; decide

/-! ### `ConvTy` and `PrintfOK` -/

section Printf
open Libc.Fmt

/-- The bytes of an ASCII string. -/
def bs (s : String) : List (BitVec 8) := s.toList.map (Fmt.b ·)

def charPtr (k : IntKind) (q : Quals := {}) : CType := .pointer (.mk (.int k) q none)

-- Each integer conversion asks its own promoted type: a same-width or a signedness mismatch is refused.
example : ConvTy .ld (.int .long) := rfl
example : ¬ ConvTy .ld (.int .llong) := by simp [ConvTy]
example : ¬ ConvTy .lu (.int .ullong) := by simp [ConvTy]
example : ¬ ConvTy .lu (.int .long) := by simp [ConvTy]
example : ConvTy .u (.int .uint) := rfl
example : ¬ ConvTy .u (.int .int) := by simp [ConvTy]
example : ¬ ConvTy .d (.int .uint) := by simp [ConvTy]
example : ¬ ConvTy .d (.int .long) := by simp [ConvTy]
example : ConvTy .c (.int .int) := rfl
example : ¬ ConvTy .c (.int .char) := by simp [ConvTy]
-- `%s`: a pointer to a character type, `const` or not, but not `volatile`.
example : ConvTy .s (charPtr .char) := ⟨_, _, _, rfl, .inl rfl, rfl⟩
example : ConvTy .s (charPtr .schar) := ⟨_, _, _, rfl, .inr (.inl rfl), rfl⟩
example : ConvTy .s (charPtr .uchar) := ⟨_, _, _, rfl, .inr (.inr rfl), rfl⟩
example : ConvTy .s (charPtr .char { const := true }) := ⟨_, _, _, rfl, .inl rfl, rfl⟩
example : ¬ ConvTy .s (charPtr .char { volatile := true }) := by
  rintro ⟨k, qs, w, h, -, hv⟩; simp [charPtr] at h; obtain ⟨-, rfl, -⟩ := h; cases hv
example : ¬ ConvTy .s (charPtr .int) := by
  rintro ⟨k, qs, w, h, hk, -⟩; simp [charPtr] at h; obtain ⟨rfl, -⟩ := h; simp at hk
example : ¬ ConvTy .s (.int .long) := by rintro ⟨k, qs, w, h, -⟩; cases h

/-- **`PrintfOK` refuses a conversion whose argument has another type**, or none. -/
theorem printfOK_ty_refused {S : C.Linked} {cs : CallSite} {p : Ptr} {vs : List Val} {f : List (BitVec 8)} {b blk o}
    {ps : List Piece} (ha : cs.args = .ptr p :: vs) (hf : StrIn cs.mem p f b blk o) (hp : parse f = some ps) (i : Nat)
    {k : Conv} (hk : (convs ps)[i]? = some k) (ht : ∀ t, cs.argTys[i + 1]? = some t → ¬ ConvTy k t) :
    ¬ PrintfOK S cs := fun h => by
  obtain ⟨t, h1, h2⟩ := ((h p vs ha).2 f b blk o ps hf hp).1 i k hk
  exact ht t h1 h2

-- `printf("%ld", (long long)x)`, `printf("x=%u", (int)x)` and `printf("%d", (unsigned)x)`: refused,
-- whatever the call's memory.
example (S : C.Linked) (cs : CallSite) (p : Ptr) (vs : List Val) (b blk o) (ha : cs.args = .ptr p :: vs)
    (hf : StrIn cs.mem p (bs "%ld") b blk o) (ht : cs.argTys = [charPtr .char { const := true }, .int .llong]) :
    ¬ PrintfOK S cs :=
  printfOK_ty_refused (ps := [.conv none .ld]) ha hf (by decide) 0 (k := .ld) (by decide) (by rw [ht]; simp [ConvTy])
example (S : C.Linked) (cs : CallSite) (p : Ptr) (vs : List Val) (b blk o) (ha : cs.args = .ptr p :: vs)
    (hf : StrIn cs.mem p (bs "x=%u") b blk o) (ht : cs.argTys = [charPtr .char { const := true }, .int .int]) :
    ¬ PrintfOK S cs :=
  printfOK_ty_refused (ps := [.lit (Fmt.b 'x'), .lit (Fmt.b '='), .conv none .u]) ha hf (by decide) 0 (k := .u) (by decide) (by rw [ht]; simp [ConvTy])
example (S : C.Linked) (cs : CallSite) (p : Ptr) (vs : List Val) (b blk o) (ha : cs.args = .ptr p :: vs)
    (hf : StrIn cs.mem p (bs "%d") b blk o) (ht : cs.argTys = [charPtr .char { const := true }, .int .uint]) :
    ¬ PrintfOK S cs :=
  printfOK_ty_refused (ps := [.conv none .d]) ha hf (by decide) 0 (k := .d) (by decide) (by rw [ht]; simp [ConvTy])
-- The second conversion's type is the third argument's: `printf("%d%s", 1, (volatile char *)s)`.
example (S : C.Linked) (cs : CallSite) (p : Ptr) (vs : List Val) (b blk o) (ha : cs.args = .ptr p :: vs)
    (hf : StrIn cs.mem p (bs "%d%s") b blk o)
    (ht : cs.argTys = [charPtr .char { const := true }, .int .int, charPtr .char { volatile := true }]) :
    ¬ PrintfOK S cs :=
  printfOK_ty_refused (ps := [.conv none .d, .conv none .s]) ha hf (by decide) 1 (k := .s) (by decide) (by
    rw [ht]; simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq]
    rintro t rfl ⟨k, qs, w, h, -, hv⟩; simp [charPtr] at h; obtain ⟨-, rfl, -⟩ := h; cases hv)
-- A conversion with no argument (`printf("%d")`): no type, refused.
example (S : C.Linked) (cs : CallSite) (p : Ptr) (b blk o) (ha : cs.args = [.ptr p])
    (hf : StrIn cs.mem p (bs "%d") b blk o) (ht : cs.argTys = [charPtr .char { const := true }]) :
    ¬ PrintfOK S cs :=
  printfOK_ty_refused (ps := [.conv none .d]) ha hf (by decide) 0 (k := .d) (by decide) (by rw [ht]; simp)

/-- **The length of `"%Ns"`'s rendering of an empty string is `N`**, with no list of that length built. -/
theorem render_width_empty (w : Nat) :
    (render [.conv (some w) .s] [.str []]).map List.length = some w := by
  simp [render, body, pad]

/-- **`PrintfOK`'s bound on the rendering** (`INT_MAX`, 2^31 - 1 bytes), for `"%Ns"` and an empty
string at the `%s` argument `q` (the only string there). -/
def BoundOK (m : Mem) (w : Nat) (q : Ptr) : Prop :=
  ∀ as text, ValArgs m (convs [.conv (some w) .s]) [.ptr q] as → render [.conv (some w) .s] as = some text →
    text.length ≤ 2 ^ 31 - 1

theorem boundOK_iff (m : Mem) (w : Nat) (q : Ptr) (hq : ∀ s b blk o, StrIn m q s b blk o → s = [])
    (hq' : ∃ b blk o, StrIn m q [] b blk o) : BoundOK m w q ↔ w ≤ 2 ^ 31 - 1 := by
  constructor
  · intro h
    obtain ⟨b, blk, o, hs⟩ := hq'
    obtain ⟨t, ht⟩ : ∃ t, render [.conv (some w) .s] [.str []] = some t := by simp [render, body, pad]
    have := h [.str []] t ⟨⟨[], b, blk, o, hs, rfl⟩, rfl⟩ ht
    have hl := render_width_empty w
    rw [ht] at hl; simp at hl; omega
  · intro hw as text ha hr
    match as, ha with
    | [a], ⟨⟨s, b, blk, o, hs, has⟩, _⟩ =>
      subst has
      obtain rfl := hq s b blk o hs
      have hl := render_width_empty w
      rw [hr] at hl; simp at hl; omega

-- At exactly `INT_MAX` the bound holds; one byte more and it fails (`printf("%2147483648s", "")`).
example (m : Mem) (q : Ptr) (hq : ∀ s b blk o, StrIn m q s b blk o → s = []) (hq' : ∃ b blk o, StrIn m q [] b blk o) :
    BoundOK m (2 ^ 31 - 1) q := (boundOK_iff m _ q hq hq').2 (Nat.le_refl _)
example (m : Mem) (q : Ptr) (hq : ∀ s b blk o, StrIn m q s b blk o → s = []) (hq' : ∃ b blk o, StrIn m q [] b blk o) :
    ¬ BoundOK m (2 ^ 31) q := fun h => absurd ((boundOK_iff m _ q hq hq').1 h) (by decide)

-- The formats of those widths are in the subset, so `PrintfOK` asks the bound of them.
example : parse (bs "%2147483647s") = some [.conv (some 2147483647) .s] := by decide
example : parse (bs "%2147483648s") = some [.conv (some 2147483648) .s] := by decide

/-- **`PrintfOK` refuses a rendering one byte over `INT_MAX`**: `printf("%2147483648s", s)` with an
empty string at `s`, whatever else holds of the call. -/
example (S : C.Linked) (cs : CallSite) (p q : Ptr) (b blk o) (ha : cs.args = [.ptr p, .ptr q])
    (hf : StrIn cs.mem p (bs "%2147483648s") b blk o) (hq : ∀ s b blk o, StrIn cs.mem q s b blk o → s = [])
    (hq' : ∃ b blk o, StrIn cs.mem q [] b blk o) : ¬ PrintfOK S cs := fun h => by
  have h3 := ((h p [.ptr q] ha).2 _ b blk o [.conv (some 2147483648) .s] hf (by decide)).2.2
  exact absurd ((boundOK_iff cs.mem 2147483648 q hq hq').1 h3) (by decide)

end Printf

/-! ### The call clauses' dispatch -/

-- `printf`'s clause is `PrintfOK`; `fputs`'s asks `ArgTysAgree` and the string's volatility.
example (W : World) (S : C.Linked) (syms : String → Nat) (cs : CallSite) :
    LibFn.printf.callClause W S syms cs ↔ PrintfOK S cs := Iff.rfl
example (W : World) (syms : String → Nat) (act : Act) (m : Mem) :
    ¬ LibFn.fputs.callClause W (link [uFile]) syms (callSite 0 act m [ccharP.ty]) := fun h => by
  obtain ⟨a, ha, -⟩ := h.1 _ rfl 1 _ rfl
  simp [callSite] at ha

/-! ### `StepClause` -/

/-- A memory step that changes nothing keeps `stdout`. -/
theorem stdoutKept_refl (so : Nat) (m : Mem) : StdoutKept so m m := by
  intro b blk h _ blk' h' i _
  rw [h] at h'; cases h'; exact .inl rfl

-- In the world with `fputs`: a step from `.wait` into an `emit` state with the same memory is accepted.
example (S : C.Linked) (syms : String → Nat) (m : Mem) (evs : List Event) (k : Cont) (a : Act) :
    StepClause wF S syms (.wait [] m, []) none (.emit evs (.ret .void k a [] m), []) := by
  intro _ m₁ m₂ h₁ h₂
  simp only [stateMem, Option.some.injEq] at h₁ h₂
  subst h₁ h₂; exact stdoutKept_refl _ _

/-- The startup bytes of a `stdout` holding the address `0x1000` as integers (`C.EnvBytes`). -/
def intWord (i : Nat) : AByte := .int ((bytesOfInt 8 0x1000).getD i 0)

-- `stdout = stdout;` from integer bytes, compared at the endpoints of a step between two expression
-- states (the step itself is not constructed): memory after holds the eight fragments of a pointer
-- to the block at `0x1000`, the same byte values, so `StepClause` accepts it in the world with `fputs`.
example (S : C.Linked) (syms : String → Nat) (e e' : RExpr) (c c' : ExprCont) (k : Cont)
    (a : Act) (stk : List Frame) (m m' : Mem) (blk blk' tgt : Block)
    (hm : ∀ b x, m.blocks b = some x → b = 0 ∧ x = blk) (hm' : m'.blocks 0 = some blk') (ht : m'.blocks 1 = some tgt)
    (hta : tgt.addr = some 0x1000) (hc : ∀ i, blk.contents i = intWord i) (hc' : ∀ i, blk'.contents i = .frag (.blk 1 0 .whole) i) :
    StepClause wF S syms (.expr e c k a stk m, []) none (.expr e' c' k a stk m', []) := by
  intro _ m₁ m₂ h₁ h₂
  simp only [stateMem, Option.some.injEq] at h₁ h₂
  subst h₁ h₂
  intro b x hb _ y hy i _
  obtain ⟨rfl, rfl⟩ := hm b x hb
  rw [hm'] at hy; cases hy
  refine .inr ⟨_, by rw [hc]; rfl, ?_⟩
  rw [hc']
  simp [Mem.intByte, Mem.norm, Mem.fragAddr, ht, hta]

/-- Two memories whose block 0, at `stdout`'s address, differ in byte 3 (integers `x` and `y`). -/
theorem not_kept {so : Nat} {m m' : Mem} {blk blk' : Block} {x y : BitVec 8} (hxy : x ≠ y) (h : m.blocks 0 = some blk)
    (ha : blk.addr = some so) (h' : m'.blocks 0 = some blk') (hc : blk.contents 3 = .int x)
    (hc' : blk'.contents 3 = .int y) : ¬ StdoutKept so m m' := fun hk => by
  rcases hk 0 blk h ha blk' h' 3 (by decide) with h | ⟨v, h, h'⟩
  · rw [hc, hc'] at h; cases h; exact hxy rfl
  · rw [hc] at h; rw [hc'] at h'
    simp only [Mem.intByte, Option.some.injEq] at h h'
    exact hxy (h.trans h'.symm)

-- A change and its restoring store, as two steps (`m₀` to `m₁` and back to `m₂`, which holds
-- `m₀`'s bytes): in the world with `fputs`, each step is refused.
example (S : C.Linked) (syms : String → Nat) (m₀ m₁ m₂ : Mem) (b₀ b₁ b₂ : Block) (h₀ : m₀.blocks 0 = some b₀)
    (h₁ : m₁.blocks 0 = some b₁) (h₂ : m₂.blocks 0 = some b₂) (ha₀ : b₀.addr = some (syms "stdout"))
    (ha₁ : b₁.addr = some (syms "stdout")) (hc₀ : b₀.contents 3 = .int 1) (hc₁ : b₁.contents 3 = .int 2)
    (hc₂ : b₂.contents 3 = .int 1) (k : Cont) (a : Act) :
    ¬ StepClause wF S syms (.wait [] m₀, []) none (.ret .void k a [] m₁, []) ∧
      ¬ StepClause wF S syms (.ret .void k a [] m₁, []) none (.ret .void k a [] m₂, []) :=
  ⟨fun h => not_kept (by decide) h₀ ha₀ h₁ hc₀ hc₁ (h (by decide) m₀ m₁ rfl rfl),
    fun h => not_kept (by decide) h₁ ha₁ h₂ hc₁ hc₂ (h (by decide) m₁ m₂ rfl rfl)⟩

/-- A world whose units read `stdout` without `fputs` (`World.stdoutModelled`). -/
def wM : World := { libc := [.putchar], stdoutModelled := true }

-- With `stdout` modelled and no `fputs`: a step that keeps memory is accepted, …
example (S : C.Linked) (syms : String → Nat) (m : Mem) (evs : List Event) (k : Cont) (a : Act) :
    StepClause wM S syms (.wait [] m, []) none (.emit evs (.ret .void k a [] m), []) := by
  intro _ m₁ m₂ h₁ h₂
  simp only [stateMem, Option.some.injEq] at h₁ h₂
  subst h₁ h₂; exact stdoutKept_refl _ _

-- … and one that changes a byte of `stdout` is refused.
example (S : C.Linked) (syms : String → Nat) (m₀ m₁ : Mem) (b₀ b₁ : Block) (h₀ : m₀.blocks 0 = some b₀)
    (h₁ : m₁.blocks 0 = some b₁) (ha₀ : b₀.addr = some (syms "stdout")) (hc₀ : b₀.contents 3 = .int 1)
    (hc₁ : b₁.contents 3 = .int 2) (k : Cont) (a : Act) :
    ¬ StepClause wM S syms (.wait [] m₀, []) none (.ret .void k a [] m₁, []) :=
  fun h => not_kept (by decide) h₀ ha₀ h₁ hc₀ hc₁ (h (by decide) m₀ m₁ rfl rfl)

/-- `LibFits` in `wM`, decided: with `stdout` modelled and no `fputs`, `stdout` must still be glibc's. -/
instance (S : C.Linked) : Decidable (LibFits S wM) := by unfold LibFits; infer_instance
example : LibFits (link [uFile]) wM := by decide
example : ¬ LibFits (link [uStdout fun g => { g with status := .definition }]) wM := by decide
example : ¬ LibFits (link [uStdout fun g => { g with type := .mk (.pointer intT) {} none }]) wM := by decide
example : ¬ LibFits (link [uOther]) wM := by decide

/-- `wM` with `getchar` and a `stdin`: one link whose unit uses glibc's `stdout`
(`uFile`) passes both `StdinFits` and `LibFits` in it. -/
def wMG : World := { libc := [.putchar, .getchar], stdin := some [], stdoutModelled := true }
instance (S : C.Linked) : Decidable (LibFits S wMG) := by unfold LibFits; infer_instance
example : StdinFits (link [uFile]) wMG = true ∧ LibFits (link [uFile]) wMG := ⟨by decide, by decide⟩

-- A world without `fputs` asks nothing of a step, even one that changes a byte at `stdout`'s address.
example (S : C.Linked) (syms : String → Nat) (m m' : Mem) (blk blk' : Block) (h : m.blocks 0 = some blk)
    (ha : blk.addr = some (syms "stdout")) (h' : m'.blocks 0 = some blk') (hc : blk.contents 3 = .int 1)
    (hc' : blk'.contents 3 = .int 2) (k : Cont) (a : Act) (evs : List Event) :
    StepClause {} S syms (.wait [] m, []) none (.emit evs (.ret .void k a [] m'), []) ∧
      ¬ StdoutKept (syms "stdout") m m' :=
  ⟨fun hf => absurd hf (by decide), fun hk => by
    rcases hk 0 blk h ha blk' h' 3 (by decide) with h | ⟨v, h, h'⟩
    · rw [hc, hc'] at h; cases h
    · rw [hc] at h; rw [hc'] at h'
      simp only [Mem.intByte, Option.some.injEq] at h h'
      subst h; revert h'; decide⟩

/-! ### `CallsOK`: an unlisted function -/

-- The default world lists `putchar` only: no function of it is `puts`.
example : ¬ ∃ fn ∈ ({} : World).libc, fn.name = "puts" := by decide

-- So an external call of `puts` at a reachable state breaks `CallsOK`.
example (S : C.Linked) (syms : String → Nat) (A : Nat → Prop) (c₀ c : State × List Event) (tr : List Event)
    (cs : CallSite) (hr : Sem.Star (C.openLTS S (envOf {} S syms A)) c₀ tr c)
    (hc : ExtCallAt S (envOf {} S syms A) c cs) (hs : cs.sym = "puts") : ¬ CallsOK S {} syms A c₀ := fun h => by
  obtain ⟨fn, hfn, hn, -⟩ := (h tr c hr).1 cs hc
  simp only [List.mem_singleton] at hfn
  subst hfn
  rw [hs] at hn
  exact absurd hn (by decide)

/-! ### The strings' volatility, through the argument expressions -/

section Vol

def charT : QualType := .mk (.int .char) {} none
def vcharT : QualType := .mk (.int .char) { volatile := true } none

/-- `union U { volatile char v; char s; }`. -/
def compU : Composite :=
  { tag := some "U", isUnion := true,
    members := #[{ name := some "v", type := vcharT, offset := 0, align := 1 },
      { name := some "s", type := charT, offset := 0, align := 1 }],
    size := 1, align := 1, complete := true, hasFlexibleArray := false, packed := false }

def uTy : QualType := .mk (.composite 0) {} none

/-- `union U u;` -/
def uG : GlobalVar :=
  { name := "u", symbol := "u", type := uTy, linkage := .external, status := .tentative, threadLocal := false,
    align := 1, readOnly := false, loc := pos }

def LV : Linked := link [prog #[compU] #[uG] #[]]

def actV : Act := { unit := 0, fn := default, body := default, locals := fun _ => none, va := none }

def XV : Ctx := ⟨LV, actV⟩

/-- `u.v` (`i = 0`) or `u.s` (`i = 1`). -/
def memb (i : Nat) : Ast.Expr :=
  .mk (.member (.mk (.var (.global "u")) uTy .lvalue default) 0 i) (if i = 0 then vcharT else charT) .lvalue default

/-- `(const char *)&u.v` or `(const char *)&u.s`. -/
def castM (i : Nat) : Ast.Expr :=
  .mk (.conv .pointerToPointer
      (.mk (.addrOf (memb i)) (.mk (.pointer (if i = 0 then vcharT else charT)) {} none) .rvalue default) false false [])
    ccharP .rvalue default

-- The object each points to is the member it names (`addrObj`, as `RedUB.volCopy` takes it).
example : addrObj (castM 0) = some (memb 0) := rfl
example : addrObj (castM 1) = some (memb 1) := rfl

/-- A block of `n` bytes with the declared type `t` (in `LV`'s unit) and the contents `f`. -/
def blkT (n : Nat) (t : QualType) (f : Nat → AByte) : Block :=
  { size := n, align := 1, contents := f, alive := true, addr := none, exposed := false, born := 0, died := none,
    kind := .object true, owner := .unit,
    ty := .declared { target := Target.x86_64_linux, unit := 0, comps := #[compU], enums := #[], type := t } }

/-- `u`, holding 0: the empty string. -/
def blkU : Block := blkT 1 uTy fun _ => .int 0

/-- `volatile char t = 0;`: an empty string whose terminator is a volatile object. -/
def blkVT : Block := blkT 1 vcharT fun _ => .int 0

/-- The format `"%s"`, in storage of no known type. -/
def fmtBytes (i : Nat) : AByte := if i = 0 then .int (Fmt.b '%') else if i = 1 then .int (Fmt.b 's') else .int 0
def blkFmt : Block := { blkT 3 uTy fmtBytes with ty := .unknown }

/-- Block 0 is `u`, block 1 `t`, block 2 the format. -/
def memV : Mem :=
  { Mem.empty with blocks := fun b => if b = 0 then some blkU else if b = 1 then some blkVT
      else if b = 2 then some blkFmt else none, next := 3 }

theorem strIn_u : StrIn memV (.blk 0 0 .whole) [] 0 blkU 0 := ⟨.inl ⟨_, rfl⟩, rfl, rfl, by decide, fun _ h => absurd h (by simp), rfl⟩
theorem strIn_t : StrIn memV (.blk 1 0 .whole) [] 1 blkVT 0 := ⟨.inl ⟨_, rfl⟩, rfl, rfl, by decide, fun _ h => absurd h (by simp), rfl⟩
theorem strIn_fmt : StrIn memV (.blk 2 0 .whole) [Fmt.b '%', Fmt.b 's'] 2 blkFmt 0 :=
  ⟨.inl ⟨_, rfl⟩, rfl, rfl, by decide, fun i hi => by
    match i, hi with
    | 0, _ => exact ⟨by simp [Fmt.b], rfl⟩
    | 1, _ => exact ⟨by simp [Fmt.b], rfl⟩, rfl⟩

/-- The bytes of the block `blk` by offset, as a view (single-valued). -/
def blkView (m : Mem) (blk : Block) : SharedView where
  blocks _ := True
  byte x v := Mem.intByte m (blk.contents x) = some v
  vaSlot _ _ := False
  vaLive _ := False

/-- **The string at a pointer is unique**: the block and offset are memory's resolution of the
pointer, and the first null byte ends the string. -/
theorem strIn_unique {m : Mem} {p : Ptr} {s t : List (BitVec 8)} {b blk o b' blk' o'}
    (hs : StrIn m p s b blk o) (ht : StrIn m p t b' blk' o') : s = t := by
  obtain ⟨hn, hb, -, -, hsb, hse⟩ := hs
  obtain ⟨hn', hb', -, -, htb, hte⟩ := ht
  have hbo : b = b' ∧ o = o' := by
    rcases hn with ⟨_, hn⟩ | ⟨b₁, i, _, hn, rfl⟩ <;> rcases hn' with ⟨_, hn'⟩ | ⟨b₁', i', _, hn', rfl⟩ <;> rw [hn] at hn' <;>
      simp_all
  obtain ⟨rfl, rfl⟩ := hbo
  rw [hb] at hb'; cases hb'
  exact TrackerTheorems.Stdio.bytesAt_unique_of (V := blkView m blk) (fun _ _ _ hv hw => Option.some.inj (hv.symm.trans hw))
    ⟨hsb, hse⟩ ⟨htb, hte⟩

/-- A string found in a block of `memV` from a pointer to its start: that block, at offset 0. -/
theorem strIn_memV {b₀ : BlockId} {s : List (BitVec 8)} {b blk o} (h : StrIn memV (.blk b₀ 0 .whole) s b blk o) :
    b = b₀ ∧ memV.blocks b₀ = some blk ∧ o = 0 ∧ s.length < blk.size := by
  obtain ⟨⟨_, hn⟩ | ⟨_, _, _, hn, -⟩, hb, -, hl, -⟩ := h
  · simp only [Mem.norm] at hn
    cases hn
    exact ⟨rfl, hb, rfl, by omega⟩
  · simp [Mem.norm] at hn

/-- What `VolTouch` reads of `namedObj` for an expression, at offset 0 of `u`: whether the object is
volatile, whether its type has a layout, the range of its instance there, and its volatile ranges
over its byte. (The types themselves are not compared: `QualType`'s equality does not reduce in the
kernel.) -/
def namedAt0 (e : Ast.Expr) : Option (Bool × Bool × Option (Nat × Option Nat) × List (Nat × Nat)) :=
  (namedObj XV e).map fun x =>
    (x.2.1, hasLayout XV x.1, x.2.2.2 0, volRanges XV.L.target (XV.L.comps XV.act.unit) (XV.L.enums XV.act.unit) 1 x.1)

theorem named_of {e : Ast.Expr} {v hl : Bool} {r : Nat × Option Nat} {vr : List (Nat × Nat)}
    (h' : (namedAt0 e == some (v, hl, some r, vr)) = true) :
    ∃ t pk loc, namedObj XV e = some (t, v, pk, loc) ∧ hasLayout XV t = hl ∧ loc 0 = some r ∧
      volRanges XV.L.target (XV.L.comps XV.act.unit) (XV.L.enums XV.act.unit) 1 t = vr := by
  have h := eq_of_beq h'
  unfold namedAt0 at h
  cases hn : namedObj XV e with
  | none => rw [hn] at h; cases h
  | some x =>
    rw [hn] at h
    obtain ⟨t, v', pk, loc⟩ := x
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, h1, h2, h3⟩ := h
    exact ⟨t, pk, loc, rfl, h1, h2, h3⟩

/-- `u.v` names a volatile object, `u`'s one byte. -/
theorem named_v : (namedAt0 (memb 0) == some (true, true, some (0, some 1), [(0, 1)])) = true := by decide +kernel

/-- `u.s` names a nonvolatile one over the same byte, with no volatile part. -/
theorem named_s : (namedAt0 (memb 1) == some (false, true, some (0, some 1), [])) = true := by decide +kernel

-- The byte itself is no volatile bit (`s` covers it too): by the bytes alone, `u` is not volatile.
example : ¬ blkU.VolBits 0 1 (fun _ => 255) := Block.not_volBits_of_noVolBitsB (by decide +kernel)

/-- **Through `(const char *)&u.v` the empty string's terminator is a volatile object** (C17
6.7.3p7 (N1570's p6), 5.1.2.3p6), judged by designation. -/
theorem volTouch_v : VolTouch XV (some (memb 0)) blkU 0 1 (fun _ => 255) := by
  obtain ⟨t, pk, loc, hn, hl, hloc, -⟩ := named_of named_v
  unfold VolTouch
  simp only [Option.bind_some, hn, hloc, hl]
  split
  · exact .inl ⟨trivial, 0, 0, by decide, by decide, by decide⟩
  · rename_i hc; exact absurd ⟨Nat.le_refl 0, by decide, trivial⟩ hc

theorem not_strNonVol_v : ¬ StrNonVol XV memV (.blk 0 0 .whole) (some (castM 0)) := fun h => h _ _ _ _ strIn_u volTouch_v

/-- **Through `(const char *)&u.s` it is not**, though the byte is the same. -/
theorem strNonVol_s : StrNonVol XV memV (.blk 0 0 .whole) (some (castM 1)) := by
  intro s b blk o hs
  obtain rfl := strIn_unique hs strIn_u
  obtain ⟨rfl, hb, rfl, -⟩ := strIn_memV hs
  cases hb
  change ¬ VolTouch XV (some (memb 1)) blkU 0 1 (fun _ => 255)
  obtain ⟨t, pk, loc, hn, hl, hloc, hvr⟩ := named_of named_s
  unfold VolTouch
  simp only [Option.bind_some, hn, hloc, hl]
  split
  · rintro (⟨h, -⟩ | ⟨r, hr, -⟩)
    · cases h
    · simp only [Option.getD_some, Nat.sub_zero] at hr
      rw [hvr] at hr; cases hr
  · rename_i hc; exact absurd ⟨Nat.le_refl 0, by decide, trivial⟩ hc

-- With no argument expression naming an object, the bytes judge: the terminator of the empty
-- string in `volatile char t` is a volatile object's.
example : ¬ StrNonVol XV memV (.blk 1 0 .whole) none := fun h =>
  h _ _ _ _ strIn_t (Block.volBits_255 0 (Nat.le_refl 0) (by decide) (by decide +kernel))

/-- A synthetic call record of `fn` from unit 0 with the arguments `args` and their expressions
`exprs`: the fields the volatility clauses read (its function and argument types are not `fn`'s). -/
def site (fn : String) (exprs : List Ast.Expr) (args : List Val) : CallSite :=
  ⟨0, actV, fn, fputsAt 0, exprs, [ccharP.ty, ccharP.ty], args, memV, []⟩

-- `puts((const char *)&u.v)` is refused; `puts((const char *)&u.s)` is accepted.
example (W : World) (syms : String → Nat) :
    ¬ LibFn.puts.callClause W LV syms (site "puts" [castM 0] [.ptr (.blk 0 0 .whole)]) :=
  fun h => not_strNonVol_v (h _ _ rfl)
example (W : World) (syms : String → Nat) :
    LibFn.puts.callClause W LV syms (site "puts" [castM 1] [.ptr (.blk 0 0 .whole)]) := by
  intro p rest h
  simp only [site, List.cons.injEq, Val.ptr.injEq] at h
  obtain ⟨rfl, -⟩ := h
  exact strNonVol_s

/-- `"%s"`, the format at block 2, through the expression `f`. -/
def fmtE : Ast.Expr := .mk (.var (.local "f")) ccharP .lvalue default

/-- The format through `(const char *)&u.v`: judged by the bytes, since its three bytes are not in
`u`'s instance (one byte), and its block has no known type. -/
theorem strNonVol_fmt : StrNonVol XV memV (.blk 2 0 .whole) (some (castM 0)) := by
  intro s b blk o hs
  obtain rfl := strIn_unique hs strIn_fmt
  obtain ⟨rfl, hb, rfl, -⟩ := strIn_memV hs
  cases hb
  change ¬ VolTouch XV (some (memb 0)) blkFmt 0 3 (fun _ => 255)
  have hvb : ¬ blkFmt.VolBits 0 3 (fun _ => 255) := by
    rintro ⟨j, k, -, -, -, hv⟩; exact hv
  obtain ⟨t, pk, loc, hn, hl, hloc, -⟩ := named_of named_v
  unfold VolTouch
  simp only [Option.bind_some, hn, hloc, hl]
  split
  · rename_i hc; exact absurd hc.2.1 (by decide)
  · exact hvb

/-- **`printf("%s", s)` with the `%s` string's expression `e`**: the format's expression is the
first, the string's the second. -/
def printfSite (ef es : Ast.Expr) : CallSite := site "printf" [ef, es] [.ptr (.blk 2 0 .whole), .ptr (.blk 0 0 .whole)]

theorem parse_fmt : Libc.Fmt.parse [Fmt.b '%', Fmt.b 's'] = some [.conv none .s] := by decide

-- The `%s` check is through the `%s` argument's own expression: `(const char *)&u.v` there is refused,
theorem printf_s_vol_refused : ¬ PrintfOK LV (printfSite fmtE (castM 0)) := fun h => by
  have := (((h _ _ rfl).2 _ _ _ _ _ strIn_fmt parse_fmt).2.1 0 (.blk 0 0 .whole) rfl rfl)
  exact not_strNonVol_v this

-- and with `(const char *)&u.v` as the format's expression and `(const char *)&u.s` as the
-- string's, the call is accepted (a synthetic pairing: the format's value points to block 2, which
-- `&u.v` does not designate, so the format is judged by its bytes). With the refusal above it pins
-- the `%s` lookup, `exprs[1]`; the format's, `exprs[0]`, is pinned by the empty-format refusal below.
theorem printf_ok_split : PrintfOK LV (printfSite (castM 0) (castM 1)) := by
  intro p vs ha
  simp only [printfSite, site, List.cons.injEq, Val.ptr.injEq] at ha
  obtain ⟨rfl, rfl⟩ := ha
  refine ⟨strNonVol_fmt, fun f b blk o ps hf hp => ?_⟩
  obtain rfl := strIn_unique hf strIn_fmt
  rw [parse_fmt, Option.some.injEq] at hp
  subst hp
  refine ⟨fun i k hk => ?_, fun i q hk hq => ?_, fun as text hv hr => ?_⟩
  · match i, hk with
    | 0, hk =>
      simp only [Libc.Fmt.convs, List.getElem?_cons_zero, Option.some.injEq] at hk
      subst hk
      exact ⟨_, rfl, _, _, _, rfl, .inl rfl, rfl⟩
  · match i, hk, hq with
    | 0, _, hq =>
      simp only [List.getElem?_cons_zero, Option.some.injEq, Val.ptr.injEq] at hq
      subst hq
      exact strNonVol_s
  · match as, hv with
    | [_], ⟨⟨s, b, blk, o, hs, rfl⟩, rfl⟩ =>
      obtain rfl := strIn_unique hs strIn_u
      simp [Libc.Fmt.render, Libc.Fmt.body, Libc.Fmt.pad] at hr
      subst hr; decide

-- The format's own check is through the first expression: `printf((const char *)&u.v)` with the
-- empty format in `u` is refused.
example : ¬ PrintfOK LV (site "printf" [castM 0] [.ptr (.blk 0 0 .whole)]) := fun h =>
  not_strNonVol_v (h _ _ rfl).1

/-! #### A volatile array member of a union (#1296) -/

/-- `union UA { volatile char v[2]; char s[2]; }`. -/
def compUA : Composite :=
  { tag := some "UA", isUnion := true,
    members := #[{ name := some "v", type := .mk (.array vcharT (.fixed 2)) {} none, offset := 0, align := 1 },
      { name := some "s", type := .mk (.array charT (.fixed 2)) {} none, offset := 0, align := 1 }],
    size := 2, align := 1, complete := true, hasFlexibleArray := false, packed := false }

def uaTy : QualType := .mk (.composite 0) {} none

/-- `union UA ua;` -/
def uaG : GlobalVar := { uG with name := "ua", symbol := "ua", type := uaTy }

def XVA : Ctx := ⟨link [prog #[compUA] #[uaG] #[]], actV⟩

/-- `ua.v`. -/
def membA : Ast.Expr :=
  .mk (.member (.mk (.var (.global "ua")) uaTy .lvalue default) 0 0) (.mk (.array vcharT (.fixed 2)) {} none)
    .lvalue default

/-- `(const char *)ua.v`: the array decays to a pointer to its first element. -/
def castA : Ast.Expr :=
  .mk (.conv .pointerToPointer
      (.mk (.conv .arrayDecay membA false false []) (.mk (.pointer vcharT) {} none) .rvalue default) false false [])
    ccharP .rvalue default

-- The object it points to is `ua.v` (`addrObj`).
example : addrObj castA = some membA := rfl

/-- `ua`, holding zeros: the empty string at offset 0. -/
def tyUA : DeclTy := .declared { target := Target.x86_64_linux, unit := 0, comps := #[compUA], enums := #[], type := uaTy }

def blkUA : Block := { blkT 2 uaTy (fun _ => .int 0) with ty := tyUA }

/-- **Pins today's behaviour; see #1296.** The empty string's terminator, read through
`(const char *)ua.v`, is judged not volatile: `namedObj` gives the array member no qualifier of its
own (it is on the elements), its volatile range `[(0, 2)]` needs the block's bits too
(`Block.VolBits`), and `s` covers the bytes, so the union's bytes have none. C17 6.7.3p7
(N1570's p6) arguably makes the access undefined; the semantics is more defined there, a row #1296
adds. -/
theorem volTouch_array_member_today : ¬ VolTouch XVA (some membA) blkUA 0 1 (fun _ => 255) := by
  have hvb : ¬ blkUA.VolBits 0 1 (fun _ => 255) := Block.not_volBits_of_noVolBitsB (by decide +kernel)
  have hn : ((namedObj XVA membA).map fun x =>
      (x.2.1, hasLayout XVA x.1, x.2.2.2 0, volRanges XVA.L.target (XVA.L.comps XVA.act.unit) (XVA.L.enums XVA.act.unit) 2 x.1)) ==
        some (false, true, some (0, some 2), [(0, 2)]) := by decide +kernel
  cases h : namedObj XVA membA with
  | none => rw [h] at hn; cases hn
  | some x =>
    rw [h] at hn
    obtain ⟨t, v, pk, loc⟩ := x
    have hn' := eq_of_beq hn
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hn'
    obtain ⟨rfl, hl, hloc, hvr⟩ := hn'
    unfold VolTouch
    simp only [Option.bind_some, h, hloc, Option.getD_some]
    split
    · rintro (⟨hv, -⟩ | ⟨r, hr, hb⟩)
      · cases hv
      · rw [Nat.sub_zero, hvr] at hr
        simp only [List.mem_singleton] at hr
        subst hr
        exact hvb hb
    · exact hvb

end Vol

end VerifiedCC.StdioWorldTests
