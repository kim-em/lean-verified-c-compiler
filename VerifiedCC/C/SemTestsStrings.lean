/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.C.Step
import LeanCFrontend.Frontend
import Lean.Elab.Tactic
import VerifiedCC.C.InitOrderFacts

/-!
# Regression tests of the C semantics: string literals

Tests of docs/C-SEMANTICS.md, *String literals*; `scripts/mutation_check.py`
checks that they reject their mutations.

* **The frontend's literals**, on C source run through the pinned
  frontend (the checks run in the interpreter when the file is
  elaborated, `run_tac`): `frontend_ptr_init` (`const char *s = "hi";` is
  an address of the anonymous object `.str.0` holding `h i \0`),
  `frontend_local_inits` (the three `InitStep.string` cases of C11
  6.7.9p14: all units, the null dropped, the zero fill),
  `frontend_wide` (the element types of `L`, `u`, `U` and `u8` literals,
  and a concatenation), `frontend_distinct` (each occurrence of a literal
  is its own object), `frontend_too_long` (a literal longer than its
  array is a constraint violation, refused; with `-fpermissive`,
  truncated, `frontend_permissive_truncation`), `frontend_sizeof_string`
  (the literal of `sizeof "abc"` is still an object of the elaborated
  unit, which `Slice.check` refuses and `Slice.prune` removes).
* **Startup**: `str_resolves` and `str_ptr_init` (the address of a literal
  in a static initialiser resolves to its block, after the symbols', so
  the initialiser has bytes), `str_links` (`const char *s = "hi";` links),
  `str_startup_witness` (a startup memory exists), `str_startup_block`
  (in every startup memory the literal's block holds its code units and
  is read-only), `str_exported_shared` (a literal an exported pointer
  points to is shared with the environment), `wide_block`, `char16_block`
  (the widths and alignments of wide literals), `distinct_blocks` (two
  equal literals are two objects, never equal as pointers).
* **Expressions**: `str_lit_designates` (`Red.stringLit`: the literal is
  an lvalue of its block), `str_read` (`"hi"[1]` reads `i`),
  `str_modify_ub` (a store into a literal is undefined, C11 6.4.5p7).
* **Automatic arrays** (`Step.initString`, C11 6.7.9p14): `init_string_full`
  (`char s[4] = "abc"`), `init_string_drop_null` (`char s[3] = "abc"`),
  `init_string_zero_fill` (`char s[5] = "ab"`), `init_string_wide`
  (`wchar_t w[3] = L"ab"`), `init_string_too_long_stuck` (no rule for a
  literal longer than the array), `init_string_volatile_stuck` (no rule
  for a volatile array, a refusal).
-/

namespace VerifiedCC.C.SemTestsStrings

open Lean Elab Tactic
open LeanCFrontend LeanCFrontend.Ast VerifiedCC.C

abbrev T : Target := Target.x86_64_linux

/-! ### The frontend's literals -/

/-- Parse and elaborate a C source: its program, or the identifiers of
its error diagnostics. -/
def parse (src : String) : Except (List String) Ast.Program :=
  let opts : LeanCFrontend.Options := {}
  let (tu, ds, sys) := Syntax.parseTextFull opts.dialect "test.c" src
  if ds.any (·.severity == .error) then .error ((ds.filter (·.severity == .error)).map (·.id)).toList else
  let (p, ds) := Elab.elaborate opts sys tu
  if ds.any (·.severity == .error) then .error ((ds.filter (·.severity == .error)).map (·.id)).toList else .ok p

def parseOk (src : String) : TacticM Ast.Program :=
  match parse src with
  | .ok p => pure p
  | .error ids => throwError m!"rejected: {ids}"

/-- The element kinds and code units of a program's literals. -/
def lits (p : Ast.Program) : List (IntKind × List Nat) := p.strings.toList.map fun d => (d.elem, d.units.toList)

/-- The statements of the block body of `f`. -/
def bodyOf (p : Ast.Program) : List Stmt :=
  match p.functions.toList.find? (·.name == "f") with
  | some { body := some { body := .block _ ss, .. }, .. } => ss.toList
  | _ => []

/-- A typed initialiser that is the literal `.str.s.0`, decayed, converted
to another pointer type. -/
def decayedLit : StaticInit → Bool
  | StaticInit.scalar (Expr.mk (ExprNode.conv ConvKind.pointerToPointer
      (Expr.mk (ExprNode.conv ConvKind.arrayDecay (Expr.mk (ExprNode.stringLit s) _ _ _) _ _ _) _ _ _) _ _ _) _ _ _) =>
    s == ".str.s.0"
  | _ => false

/-- `const char *s = "hi";`: one literal, `.str.s.0`, of `char`, holding
`h i \0`, and the initialiser of `s` is its address (with the typed
initialiser the decayed literal). -/
theorem frontend_ptr_init : True := by
  run_tac do
    let p ← parseOk "const char *s = \"hi\";"
    unless lits p == [(.char, [104, 105, 0])] && p.strings.toList.map (·.symbol) == [".str.s.0"] do
      throwError m!"strings: {repr (lits p)}"
    match p.globals.toList with
    | [g] =>
      unless (g.init.map (·.flat)) == some #[.addr ".str.s.0" 0] do throwError "the flat initialiser"
      unless (g.init.map (decayedLit ·.typed)) == some true do throwError "the typed initialiser"
    | _ => throwError "globals"
  trivial

/-- `char s[] = "abc"; char t[3] = "abc"; char u[5] = "ab";`: one string
step each, with all four units (C11 6.7.9p22: the array has four
elements), with three of four (the null dropped, 6.7.9p14), and with three
of three, the rest zero (6.7.9p21). No literal object is made. -/
theorem frontend_local_inits : True := by
  run_tac do
    let p ← parseOk "void f(void) { char s[] = \"abc\"; char t[3] = \"abc\"; char u[5] = \"ab\"; }"
    unless p.strings.isEmpty do throwError "a literal object"
    unless bodyOf p == [.init "s" #[.string #[] #[97, 98, 99, 0] 4], .init "t" #[.string #[] #[97, 98, 99, 0] 3],
        .init "u" #[.string #[] #[97, 98, 0] 3]] do
      throwError m!"steps: {repr (bodyOf p)}"
  trivial

/-- `u"ab"`, `U"ab"`, `u8"ab"`, `"a" "b"` (C11 6.4.5p5 concatenation),
`L"ab"`: the element types `char16_t` (`unsigned short`), `char32_t`
(`unsigned int`), `char` (C17's `u8`), `char`, and `wchar_t` (`int`). -/
theorem frontend_wide : True := by
  run_tac do
    let p ← parseOk ("const void *a = u\"ab\"; const void *b = U\"ab\"; const void *c = u8\"ab\";" ++
      " const char *d = \"a\" \"b\"; const void *e = L\"ab\";")
    unless lits p == [(.ushort, [97, 98, 0]), (.uint, [97, 98, 0]), (.char, [97, 98, 0]), (.char, [97, 98, 0]),
        (.int, [97, 98, 0])] do
      throwError m!"strings: {repr (lits p)}"
  trivial

/-- `"x" == "x"`: two occurrences, two objects of distinct symbols (the
semantics gives each its own block, `distinct_blocks`). -/
theorem frontend_distinct : True := by
  run_tac do
    let p ← parseOk "int f(void) { return \"x\" == \"x\"; }"
    unless lits p == [(.char, [120, 0]), (.char, [120, 0])] && p.strings[0]!.symbol != p.strings[1]!.symbol do
      throwError m!"strings: {repr (lits p)}"
  trivial

/-- `char s[2] = "abc"`: a constraint violation (C11 6.7.9p2), refused. -/
theorem frontend_too_long : True := by
  run_tac do
    match parse "void f(void) { char s[2] = \"abc\"; }" with
    | .error ids => unless ids == ["init.string-too-long"] do throwError m!"errors: {ids}"
    | .ok _ => throwError "accepted"
  trivial

/-- With `-fpermissive` the frontend warns of `char s[2] = "abc";` and
keeps the first two units, as GCC does: the step has no null, and
`Step.initString` runs it (`init_string_truncated`). -/
theorem frontend_permissive_truncation : True := by
  run_tac do
    let opts : LeanCFrontend.Options := { permissive := true }
    let (tu, ds, sys) := Syntax.parseTextFull opts.dialect "test.c" "void f(void) { char s[2] = \"abc\"; }"
    if ds.any (·.severity == .error) then throwError "parse"
    let (p, ds) := Elab.elaborate opts sys tu
    if ds.any (·.severity == .error) then throwError "rejected"
    unless ds.any (·.id == "init.string-too-long") do throwError "no warning"
    unless bodyOf p == [.init "s" #[.string #[] #[97, 98] 2]] do throwError m!"steps: {repr (bodyOf p)}"
  trivial

/-- `sizeof "abc"` evaluates no literal, but the literal is an object of
the elaborated unit (`Slice.check` refuses it); `Slice.prune` removes
it, as no definition designates it, so the intake accepts the unit. -/
theorem frontend_sizeof_string : True := by
  run_tac do
    let p ← parseOk "int f(void) { return sizeof \"abc\"; }"
    unless lits p == [(.char, [97, 98, 99, 0])] do throwError m!"strings: {repr (lits p)}"
  trivial

/-! ### Startup: `const char *p = "hi";`, as the frontend gives it -/

def cTy : QualType := .mk (.int .char) {} none
def ccTy : QualType := .mk (.int .char) { const := true } none
def cpTy : QualType := .mk (.pointer ccTy) {} none
def arrTy (n : Nat) (e : QualType := cTy) : QualType := .mk (.array e (.fixed n)) {} none

/-- The literal `"hi"`. -/
def sHi : StringData := { symbol := ".str.0", elem := .char, units := #[104, 105, 0] }

/-- The literal as an expression: an lvalue of type `char[3]`. -/
def litE : Ast.Expr := .mk (.stringLit ".str.0") (arrTy 3) .lvalue default

/-- The typed initialiser the frontend gives `p`: the literal, decayed,
converted to `const char *`. -/
def pTyped : StaticInit :=
  .scalar (.mk (.conv .pointerToPointer (.mk (.conv .arrayDecay litE false false []) (.mk (.pointer cTy) {} none)
    .rvalue default) false false []) cpTy .rvalue default)

/-- `const char *p = "hi";`, with linkage `l`. -/
def gP (l : Linkage) : GlobalVar :=
  { name := "p", symbol := "p", type := cpTy, linkage := l, status := .definition, threadLocal := false, align := 8,
    loc := default, init := some { typed := pTyped, flat := #[.addr ".str.0" 0] } }

def unitS (l : Linkage) : Program :=
  { target := "x86_64-linux", composites := #[], enums := #[], strings := #[sHi], globals := #[gP l],
    functions := #[] }

/-- `static const char *p = "hi";` -/
def LS : Linked := { target := T, profile := fun _ => VerifiedCC.C.Profile.base, units := [unitS .internal] }

/-- `const char *p = "hi";` -/
def LX : Linked := { target := T, profile := fun _ => VerifiedCC.C.Profile.base, units := [unitS .external] }

/-- The eight fragments of a pointer to the start of block `b`. -/
def fragsOf (b : BlockId) : List AByte := (List.range 8).map fun i => .frag (.blk b 0 .whole) i

/-- The literal's block follows the one symbol's (`p`, block 0), and its
address in a static initialiser resolves to it (`Linked.resolve` falls
back to `Linked.strBlock`). -/
theorem str_resolves : LS.syms = [⟨some 0, "p"⟩] ∧ LS.strs.length = 1 ∧ LS.strBlock 0 ".str.0" = some 1 ∧
    LS.resolve 0 ".str.0" = some 1 ∧ LS.resolve 0 "q" = none := by
  decide

/-- So `p`'s initialiser has bytes: a whole pointer to the literal. -/
theorem str_ptr_init : initBytes LS 0 (gP .internal) 8 = some (fragsOf 1) ∧
    initBytes LX 0 (gP .external) 8 = some (fragsOf 1) := by
  decide

/-- `const char *p = "hi";` links (the audit's case: before the
literals had blocks, its initialiser had no bytes). -/
theorem str_links : LX.WF := by
  have hs : LX.syms = [⟨none, "p"⟩] := by decide
  have ho : LX.objDecls ⟨none, "p"⟩ = [(0, gP .external)] := rfl
  have hod : LX.objDefs ⟨none, "p"⟩ = [(0, gP .external)] := rfl
  have hf : LX.funDecls ⟨none, "p"⟩ = [] := rfl
  have hfd : LX.funDefs ⟨none, "p"⟩ = [] := rfl
  have hr : ∀ (u : Nat) (P : Program), LX.units[u]? = some P → ∀ g ∈ P.globals.toList, ∀ i, g.init = some i →
      ∀ sym ∈ staticInitRefs i.typed, ∀ g' ∈ P.globals.toList, g'.symbol = sym → g'.threadLocal = false := by
    intro u P hP g _ _ _ _ _ g' hg' _
    rcases u with _ | u <;> simp [LX] at hP
    subst hP; simp [unitS] at hg'; subst hg'; rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hr, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by decide, fun _ _ _ _ => rfl⟩
  · intro P hP; simp only [LX, List.mem_singleton] at hP; subst hP; rfl
  all_goals intro s hs'; rw [hs, List.mem_singleton] at hs'; subst hs'
  all_goals simp only [ho, hod, hf, hfd, List.mem_singleton, List.not_mem_nil, forall_eq, false_implies,
    implies_true, List.length_nil, List.length_singleton]
  all_goals first | decide | trivial | exact ⟨trivial, Linked.compatTy_none (by decide)⟩ |
    (intro i hi sym off hm b s' hr hb _ _
     simp only [gP, Option.some.injEq] at hi; subst hi
     simp only [List.mem_cons, List.not_mem_nil, or_false, DataItem.addr.injEq] at hm
     obtain ⟨rfl, rfl⟩ := hm
     have h1 : LX.resolve 0 ".str.0" = some 1 := by decide
     rw [h1] at hr; cases hr; rw [hs] at hb; cases hb) |
    exact fun _ => rfl | (intro n n' h h'; rw [h] at h'; exact Option.some.inj h') |
    (intro h; exact absurd h (by decide)) |
    (intro n hn; obtain rfl : n = 8 := Option.some.inj (hn.symm.trans rfl); exact ⟨fragsOf 1, by decide, rfl⟩)

/-- `p`'s block: a writable pointer object holding the literal's address. -/
def bP : Block :=
  { size := 8, align := 8, contents := fun i => (fragsOf 1).getD i .undef, alive := true, addr := none,
    exposed := false, born := 0, died := none, shared := false, kind := .object true, owner := .unit, ty := LS.declTy 0 (gP .internal).type }

/-- The literal's block, read-only. -/
def bS : Block :=
  { size := 3, align := 1, contents := fun i => (unitBytes 1 [104, 105, 0]).getD i .undef, alive := true,
    addr := none, exposed := false, born := 0, died := none, shared := false, kind := .object false, owner := .unit, ty := LS.declTy 0 (strTy sHi) }

def mS₀ : Mem := { blocks := fun b => if b = 0 then some bP else if b = 1 then some bS else none, next := 2, clock := 1, retMasks := [], handoffViews := [], vaSlots := fun _ _ => none, ambRep := id, vaLive := fun _ _ => false }

/-- `mS₀` with its own shared view as the one view at a handoff
(`InitMem.handoffViews`, #699). -/
def mS : Mem := { mS₀ with handoffViews := [mS₀.sharedView] }

theorem mS_cases (b : BlockId) (blk : Block) (h : mS.blocks b = some blk) :
    (b = 0 ∧ blk = bP) ∨ (b = 1 ∧ blk = bS) := by
  by_cases h0 : b = 0
  · subst h0; exact .inl ⟨rfl, (Option.some.inj h).symm⟩
  · by_cases h1 : b = 1
    · subst h1; exact .inr ⟨rfl, (Option.some.inj h).symm⟩
    · simp [mS, mS₀, h0, h1] at h

/-- Nothing of `LS` is reachable by the environment: `p` is `static`. -/
theorem mS_unreached (b : BlockId) : ¬ ExportReach LS mS b := by
  intro h
  induction h with
  | sym hs hu hl =>
    rename_i b s
    have : LS.syms = [⟨some 0, "p"⟩] := by decide
    rw [this] at hs
    match b, hs with
    | 0, hs => cases hs; cases hu
  | env hb ho => rcases mS_cases _ _ hb with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> cases ho
  | word _ _ _ _ ih => exact ih

/-- **A startup memory of `static const char *p = "hi";`**: `p` at block
0, the literal at block 1, neither reachable by the environment. -/
theorem str_startup_witness : InitMem LS mS := by
  have hs : LS.syms = [⟨some 0, "p"⟩] := by decide
  have hst : LS.strs = [(0, sHi)] := rfl
  have hd : LS.objDefs ⟨some 0, "p"⟩ = [(0, gP .internal)] := rfl
  refine ⟨by rw [hs, hst]; decide, rfl, fun b s h => ?_, fun i x h => ?_, fun b h₁ h₂ => ?_, fun b h => ?_,
    fun b blk hb ho _ => ?_, fun b blk hb => ?_, fun b blk hb => ?_, fun b blk hb => ?_, fun _ => rfl, fun _ => rfl, rfl, rfl,
    fun _ => rfl, rfl, rfl, ⟨fun b => if b = 0 then 16 else 32, ?_, ?_, by simp [mS, mS₀]⟩, fun _ _ => rfl, fun _ _ => rfl,
    fun b blk hb => by
    revert hb; simp only [mS, mS₀]; intro hb; repeat' split at hb
    all_goals first | (injection hb with hb; subst hb; rfl) | simp at hb,
    fun b blk hb => by
    revert hb; simp only [mS, mS₀]; intro hb; repeat' split at hb
    all_goals first | (injection hb with hb; subst hb; rfl) | simp at hb,
    fun b blk hb => by
    revert hb; simp only [mS, mS₀]; intro hb; repeat' split at hb
    all_goals first | (injection hb with hb; subst hb; exact (Linked.loaderDataOf_nil rfl _).symm) | simp at hb,
    rfl, rfl, fun b blk hb ho _ => by
    revert hb; simp only [mS, mS₀]; intro hb; repeat' split at hb
    all_goals first | (injection hb with hb; subst hb; simp [bP, bS, Block.isObject] at ho) | simp at hb,
    fun b blk hb => by
    first | rfl | (revert hb; simp only [mS, mS₀]; intro hb; repeat' split at hb
                   all_goals first | (injection hb with hb; subst hb; rfl) | simp at hb)⟩
  · rw [hs] at h
    match b, h with
    | 0, h =>
      cases h
      exact ⟨bP, rfl, .objUnit hd rfl (by decide) rfl rfl rfl rfl (fun i => rfl) rfl, rfl, rfl, rfl⟩
    | _ + 1, h => cases h
  · rw [hst] at h
    match i, h with
    | 0, h =>
      cases h
      exact ⟨bS, rfl, ⟨rfl, rfl, fun _ => rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩
    | _ + 1, h => cases h
  · rw [hs, hst] at h₁
    have : mS.next = 2 := rfl
    rw [this] at h₂; simp only [List.length_singleton] at h₁; omega
  · have h' : 2 ≤ b := h
    show (if b = 0 then _ else if b = 1 then _ else none) = none
    have h0 : b ≠ 0 := fun e => by subst e; exact absurd h' (by decide)
    have h1 : b ≠ 1 := fun e => by subst e; exact absurd h' (by decide)
    simp [h0, h1]
  · rcases mS_cases b blk hb with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> cases ho
  · rcases mS_cases b blk hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      exact ⟨fun h => absurd h (by decide), fun h => absurd h (mS_unreached _)⟩
  · rcases mS_cases b blk hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  · rcases mS_cases b blk hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  · intro b blk hb
    rcases mS_cases b blk hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨by decide, by decide, by decide, fun a ha => by cases ha⟩
    · exact ⟨by decide, by decide, by decide, fun a ha => by cases ha⟩
  · intro b b' blk blk' hne hb hb' _ _
    rcases mS_cases b blk hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases mS_cases b' blk' hb' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact absurd rfl hne
    · left; decide
    · right; decide
    · exact absurd rfl hne

/-- **In every startup memory, the literal's block holds its code units,
null included, and is read-only** (C11 6.4.5p6, p7). -/
theorem str_startup_block (m : Mem) (hm : InitMem LS m) :
    ∃ blk, m.blocks 1 = some blk ∧ blk.isWritable = false ∧ blk.size = 3 ∧ blk.align = 1 ∧
      blk.contents 0 = .int 104 ∧ blk.contents 1 = .int 105 ∧ blk.contents 2 = .int 0 ∧ blk.owner = .unit := by
  obtain ⟨blk, hb, hS, -⟩ := hm.strs 0 (0, sHi) rfl
  refine ⟨blk, hb, by simp [Block.isWritable, hS.kind], hS.size, hS.align, ?_, ?_, ?_, hS.owner⟩ <;>
    (rw [hS.contents]; decide)

/-- **An exported pointer to a literal shares it with the environment**:
in every startup memory of `const char *p = "hi";`, the literal's block
is reachable through `p`'s bytes (`ExportReach.word`), so shared,
exposed and revealed. -/
theorem str_exported_shared (m : Mem) (hm : InitMem LX m) :
    ∃ blk, m.blocks 1 = some blk ∧ blk.shared = true ∧ blk.exposed = true ∧ blk.addr.isSome := by
  have hs : LX.syms = [⟨none, "p"⟩] := by decide
  have hd : LX.objDefs ⟨none, "p"⟩ = [(0, gP .external)] := rfl
  obtain ⟨bp, hbp, hip, -⟩ := hm.blocks 0 ⟨none, "p"⟩ (by rw [hs]; rfl)
  obtain ⟨blk, hb, -⟩ := hm.strs 0 (0, sHi) rfl
  have hr : ExportReach LX m 1 := by
    have h0 : ExportReach LX m 0 := .sym (s := ⟨none, "p"⟩) (by rw [hs]; rfl) rfl (Linked.loaderDataOf_nil rfl _)
    cases hip with
    | fnUnit h => cases h
    | fnEnv h => exact absurd rfl h
    | objEnv _ h => cases h
    | objUnit h hn hbs hsz _ _ _ hc =>
      rw [hd] at h; cases h
      obtain rfl : _ = 8 := Option.some.inj (hn.symm.trans rfl)
      have : initBytes LX 0 (gP .external) 8 = some (fragsOf 1) := by decide
      rw [this] at hbs; cases hbs
      refine .word (i := 0) h0 hbp (by rw [hsz]; decide) ?_
      have hg : Mem.getBytes bp 0 8 = fragsOf 1 := by
        simp only [Mem.getBytes, hc]; decide
      rw [hg]
      exact ⟨.blk 1 0 .whole, by decide, .inl ⟨0, _, rfl⟩⟩
  have hsh := ((hm.sharedIff 1 blk hb).2 hr)
  refine ⟨blk, hb, hsh, by rw [hm.exposedShared 1 blk hb, hsh], by rw [hm.revealed 1 blk hb, hsh]⟩

/-- `p` external: shared, exposed and revealed at 16. -/
def bPX : Block := { bP with shared := true, exposed := true, addr := some 16 }

/-- The literal, shared, exposed and revealed at 32. -/
def bSX : Block := { bS with shared := true, exposed := true, addr := some 32 }

def mX₀ : Mem := { blocks := fun b => if b = 0 then some bPX else if b = 1 then some bSX else none, next := 2, clock := 1, retMasks := [], handoffViews := [], vaSlots := fun _ _ => none, ambRep := id, vaLive := fun _ _ => false }

/-- `mX₀` with its own shared view as the one view at a handoff
(`InitMem.handoffViews`, #699). -/
def mX : Mem := { mX₀ with handoffViews := [mX₀.sharedView] }

theorem mX_cases (b : BlockId) (blk : Block) (h : mX.blocks b = some blk) :
    (b = 0 ∧ blk = bPX) ∨ (b = 1 ∧ blk = bSX) := by
  by_cases h0 : b = 0
  · subst h0; exact .inl ⟨rfl, (Option.some.inj h).symm⟩
  · by_cases h1 : b = 1
    · subst h1; exact .inr ⟨rfl, (Option.some.inj h).symm⟩
    · simp [mX, mX₀, h0, h1] at h

/-- Both blocks of `LX` are reachable by the environment: `p` by its
external symbol, the literal through `p`'s bytes. -/
theorem mX_reached (b : BlockId) (hb : b < 2) : ExportReach LX mX b := by
  have h0 : ExportReach LX mX 0 := .sym (s := ⟨none, "p"⟩) (by decide) rfl (Linked.loaderDataOf_nil rfl _)
  match b, hb with
  | 0, _ => exact h0
  | 1, _ =>
    refine .word (i := 0) h0 rfl (by decide) ?_
    have hg : Mem.getBytes bPX 0 8 = fragsOf 1 := by decide
    rw [hg]
    exact ⟨.blk 1 0 .whole, by decide, .inl ⟨0, _, rfl⟩⟩

/-- **A startup memory of `const char *p = "hi";`** (`p` external): the
literal is shared, exposed and revealed, as `str_exported_shared` says
every startup memory has it, so such a memory exists. -/
theorem str_exported_witness : InitMem LX mX := by
  have hs : LX.syms = [⟨none, "p"⟩] := by decide
  have hst : LX.strs = [(0, sHi)] := rfl
  have hd : LX.objDefs ⟨none, "p"⟩ = [(0, gP .external)] := rfl
  refine ⟨by rw [hs, hst]; decide, rfl, fun b s h => ?_, fun i x h => ?_, fun b h₁ h₂ => ?_, fun b h => ?_,
    fun b blk hb ho _ => ?_, fun b blk hb => ?_, fun b blk hb => ?_, fun b blk hb => ?_, fun _ => rfl, fun _ => rfl, rfl, rfl,
    fun _ => rfl, rfl, rfl, ⟨fun b => if b = 0 then 16 else 32, ?_, ?_, by simp [mX, mX₀]⟩, fun _ _ => rfl, fun _ _ => rfl,
    fun b blk hb => by
    revert hb; simp only [mX, mX₀]; intro hb; repeat' split at hb
    all_goals first | (injection hb with hb; subst hb; rfl) | simp at hb,
    fun b blk hb => by
    revert hb; simp only [mX, mX₀]; intro hb; repeat' split at hb
    all_goals first | (injection hb with hb; subst hb; rfl) | simp at hb,
    fun b blk hb => by
    revert hb; simp only [mX, mX₀]; intro hb; repeat' split at hb
    all_goals first | (injection hb with hb; subst hb; exact (Linked.loaderDataOf_nil rfl _).symm) | simp at hb,
    rfl, rfl, fun b blk hb ho _ => by
    revert hb; simp only [mX, mX₀]; intro hb; repeat' split at hb
    all_goals first | (injection hb with hb; subst hb; simp [bPX, bSX, bP, bS, Block.isObject] at ho) | simp at hb,
    fun b blk hb => by
    first | rfl | (revert hb; simp only [mX, mX₀]; intro hb; repeat' split at hb
                   all_goals first | (injection hb with hb; subst hb; rfl) | simp at hb)⟩
  · rw [hs] at h
    match b, h with
    | 0, h =>
      cases h
      exact ⟨bPX, rfl, .objUnit hd rfl (by decide) rfl rfl rfl rfl (fun i => rfl) rfl, rfl, rfl, rfl⟩
    | _ + 1, h => cases h
  · rw [hst] at h
    match i, h with
    | 0, h =>
      cases h
      exact ⟨bSX, rfl, ⟨rfl, rfl, fun _ => rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩
    | _ + 1, h => cases h
  · rw [hs, hst] at h₁
    have : mX.next = 2 := rfl
    rw [this] at h₂; simp only [List.length_singleton] at h₁; omega
  · have h' : 2 ≤ b := h
    show (if b = 0 then _ else if b = 1 then _ else none) = none
    have h0 : b ≠ 0 := fun e => by subst e; exact absurd h' (by decide)
    have h1 : b ≠ 1 := fun e => by subst e; exact absurd h' (by decide)
    simp [h0, h1]
  · rcases mX_cases b blk hb with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> cases ho
  · rcases mX_cases b blk hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      exact ⟨fun _ => mX_reached _ (by decide), fun _ => rfl⟩
  · rcases mX_cases b blk hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  · rcases mX_cases b blk hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  · intro b blk hb
    rcases mX_cases b blk hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨by decide, by decide, by decide, fun a ha => by cases ha; rfl⟩
    · exact ⟨by decide, by decide, by decide, fun a ha => by cases ha; rfl⟩
  · intro b b' blk blk' hne hb hb' _ _
    rcases mX_cases b blk hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases mX_cases b' blk' hb' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact absurd rfl hne
    · left; decide
    · right; decide
    · exact absurd rfl hne

/-- `L"ab"`: three `wchar_t` (`int`) units, 12 bytes, aligned to 4,
little-endian (C11 6.4.5p6: each wide character initialises an element
of `wchar_t`). -/
theorem wide_block (blk : Block) (h : StrBlock T { symbol := ".str.0", elem := .int, units := #[97, 98, 0] } blk) :
    blk.size = 12 ∧ blk.align = 4 ∧ blk.contents 0 = .int 97 ∧ blk.contents 1 = .int 0 ∧
      blk.contents 4 = .int 98 ∧ blk.contents 8 = .int 0 ∧ blk.contents 12 = .undef := by
  refine ⟨h.size, h.align, ?_, ?_, ?_, ?_, ?_⟩ <;> (rw [h.contents]; decide)

/-- `u"\u1234"`: `char16_t` (`unsigned short`) units, 4 bytes, aligned
to 2, each code unit little-endian (both bytes of it). -/
theorem char16_block (blk : Block)
    (h : StrBlock T { symbol := ".str.0", elem := .ushort, units := #[0x1234, 0] } blk) :
    blk.size = 4 ∧ blk.align = 2 ∧ blk.contents 0 = .int 0x34 ∧ blk.contents 1 = .int 0x12 ∧
      blk.contents 2 = .int 0 ∧ blk.contents 3 = .int 0 := by
  refine ⟨h.size, h.align, ?_, ?_, ?_, ?_⟩ <;> (rw [h.contents]; decide)

/-! ### Two equal literals are two objects -/

def sX0 : StringData := { symbol := ".str.0", elem := .char, units := #[120, 0] }
def sX1 : StringData := { symbol := ".str.1", elem := .char, units := #[120, 0] }

def unitD : Program :=
  { target := "x86_64-linux", composites := #[], enums := #[], strings := #[sX0, sX1], globals := #[],
    functions := #[] }

def LD : Linked := { target := T, profile := fun _ => VerifiedCC.C.Profile.base, units := [unitD] }

/-- The literal `"x"`, unrevealed: a `char[2]`, its terminating null an
element (C17 6.4.5p6). -/
def bX : Block :=
  { size := 2, align := 1, contents := fun i => (unitBytes 1 [120, 0]).getD i .undef, alive := true, addr := none,
    exposed := false, born := 0, died := none, shared := false, kind := .object false, owner := .unit,
    ty := LD.declTy 0 (arrTy 2) }

/-- **The type of an ordinary literal**: `"x"` is a `char[2]`, its
terminating null included, of unqualified `char` (C17 6.4.5p6), though
its array is read-only (`StrBlock.kind`, 6.4.5p7). -/
theorem strTy_plain : strTy sX0 = .mk (.array (.mk (.int .char) {} none) (.fixed 2)) {} none := rfl

/-- `__func__` of a function `f` (C17 6.4.2.2p1). -/
def sFuncF : StringData := { symbol := "__func__.0", elem := .char, units := #[102, 0], func := true }

/-- **The type of `__func__`**: `static const char __func__[] = "f";` is a
`const char[2]`, its terminating null included (C17 6.4.2.2p1), where the
ordinary literal of the same characters is a `char[2]` (`strTy_plain`). -/
theorem strTy_func : strTy sFuncF = .mk (.array (.mk (.int .char) { const := true } none) (.fixed 2)) {} none := rfl

def mD : Mem := { blocks := fun b => if b < 2 then some bX else none, next := 2, clock := 1, retMasks := [], handoffViews := [], vaSlots := fun _ _ => none, ambRep := id, vaLive := fun _ _ => false }

/-- **`"x" == "x"` is 0** (the semantics' choice within C11 6.4.5p7, which
leaves it unspecified whether such arrays are distinct): the two
occurrences are two blocks, and two live objects of positive size are
never at one address in any placement (`Mem.PtrEq.unknownNe`), so the
comparison is false. -/
theorem distinct_blocks : LD.strBlock 0 ".str.0" = some 0 ∧ LD.strBlock 0 ".str.1" = some 1 ∧
    mD.PtrEq (.blk 0 0 .whole) (.blk 1 0 .whole) false ∧ ¬ mD.PtrEq (.blk 0 0 .whole) (.blk 1 0 .whole) true := by
  have hl0 : mD.LivePtr (.blk 0 0 .whole) := ⟨bX, rfl, rfl⟩
  have hl1 : mD.LivePtr (.blk 1 0 .whole) := ⟨bX, rfl, rfl⟩
  have hd : ∀ b o₁ o₂ s₁ s₂, ¬ ((.blk 0 0 .whole : Ptr) = .blk b o₁ s₁ ∧ (.blk 1 0 .whole : Ptr) = .blk b o₂ s₂) := by
    intro b o₁ o₂ s₁ s₂ ⟨h₁, h₂⟩; cases h₁; cases h₂
  have hna : ¬ mD.MayAlias (.blk 0 0 .whole) (.blk 1 0 .whole) := by
    rintro ⟨pl, ⟨hc, -⟩, he⟩
    have := hc.2.1 0 1 bX bX (by decide) rfl rfl trivial trivial
    have he' : pl 0 + 0 = pl 1 + 0 := of_decide_eq_true he
    have h2 : pl 0 + 2 ≤ pl 1 ∨ pl 1 + 2 ≤ pl 0 := this
    omega
  have hf : ∀ r, mD.PtrEq (.blk 0 0 .whole) (.blk 1 0 .whole) r → r = false := by
    intro r h
    cases h with
    | known _ _ _ ha => simp [Mem.ptrAddr, mD, bX] at ha
    | unknownNe => rfl
    | unknownMay _ _ _ _ hm => exact absurd hm hna
  exact ⟨by decide, by decide, .unknownNe hl0 hl1 hd (.inl rfl) hna, fun h => absurd (hf _ h) (by decide)⟩

/-! ### Address constants of a literal at startup -/

/-- The literal decayed, as a `char *` rvalue. -/
def decayHi : Ast.Expr := .mk (.conv .arrayDecay litE false false []) (.mk (.pointer cTy) {} none) .rvalue default

/-- `static const char *p = ("hi" + 4) - 4;`: the frontend folds the
relocation to `.str.0 + 0`, within the literal, but `"hi" + 4` is beyond
one past its end. -/
def badTyped : StaticInit :=
  .scalar (.mk (.ptrAdd (.mk (.ptrAdd decayHi (.mk (.intConst 4) (.mk (.int .long) {} none) .rvalue default) 1 false)
    (.mk (.pointer cTy) {} none) .rvalue default) (.mk (.intConst 4) (.mk (.int .long) {} none) .rvalue default) 1 true)
    (.mk (.pointer cTy) {} none) .rvalue default)

def gBad : GlobalVar := { gP .internal with init := some { typed := badTyped, flat := #[.addr ".str.0" 0] } }

def LB : Linked := { target := T, profile := fun _ => VerifiedCC.C.Profile.base, units := [{ unitS .internal with globals := #[gBad] }] }

/-- **Pointer arithmetic on a literal in a static initialiser** (C11
6.6p9, 6.5.6p8): in every startup memory, the flattened address is
within the literal (`InitAddrsOK`), but the typed initialiser reaches
`"hi" + 4`, which has no step (the literal has 3 bytes), so the program is
undefined from startup (`StartupOK` fails). -/
theorem str_static_arith_ub (m : Mem) (hm : InitMem LB m) : InitAddrsOK LB m ∧ ¬ StartupOK LB m := by
  obtain ⟨blk, hb, hS, -⟩ := hm.strs 0 (0, sHi) rfl
  have hsz : blk.size = 3 := hS.size
  have hs : LB.syms = [⟨some 0, "p"⟩] := by decide
  have hd : LB.objDefs ⟨some 0, "p"⟩ = [(0, gBad)] := rfl
  have hres : LB.resolve 0 ".str.0" = some 1 := by decide
  refine ⟨fun s hs' d hd' i hi sym off ho => ?_, fun h => ?_⟩
  · rw [hs] at hs'; simp only [List.mem_singleton] at hs'; subst hs'
    rw [hd] at hd'; simp only [List.mem_singleton] at hd'; subst hd'
    cases hi
    simp [gBad] at ho; obtain ⟨rfl, rfl⟩ := ho
    exact ⟨1, blk, hres, hb, by decide, by omega⟩
  · have hlive : blk.alive = true := by
      obtain ⟨blk', hb', -, ha, -⟩ := hm.strs 0 (0, sHi) rfl
      rw [hb] at hb'; cases hb'; exact ha
    have hobj : blk.isObject = true := by simp [Block.isObject, hS.kind]
    refine h.2 ⟨some 0, "p"⟩ (by rw [hs]; exact List.mem_singleton_self _) (0, gBad)
      (by rw [hd]; exact List.mem_singleton_self _) _ rfl _ (List.mem_singleton_self _) ⟨_, _, _, .hole [], _,
      .step .here (.unfold rfl)
        (.step (.kid (i := 0) rfl .here) (.unfold rfl)
          (.step (.kid (i := 0) rfl (.kid (i := 0) rfl .here)) (.unfold rfl)
            (.step (.kid (i := 0) rfl (.kid (i := 0) rfl (.kid (i := 0) rfl .here))) (.stringLit (by decide))
              (.step (.kid (i := 0) rfl (.kid (i := 0) rfl .here))
                (.arrayDecay rfl (.blk hb hlive hobj (by rw [hsz]; decide) (fun _ _ => by show _ % 1 = 0; exact Nat.mod_one _)))
                (.step (.kid (i := 0) rfl (.kid (i := 1) rfl .here)) .intConst .refl))))),
      .kid (i := 0) rfl .here, .inl ⟨⟨by simp [RExpr.done], trivial⟩, ?_⟩⟩
    rintro ⟨r', m', hr⟩
    cases hr with
    | vmStride hk => simp [vmStride] at hk
    | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
    | ptrAdd _ hp =>
      cases hp with
      | blk hb' _ _ _ _ hle =>
        rw [hb] at hb'; cases hb'
        rw [hsz] at hle; exact absurd hle (by decide)

/-! ### Each unit's literals are its own -/

/-- `static const char *p = "yo";` in a second unit, whose literal has
the same generated symbol `.str.0` as the first unit's `"hi"`. -/
def sYo : StringData := { symbol := ".str.0", elem := .char, units := #[121, 111, 0] }

def L2 : Linked := { target := T, profile := fun _ => VerifiedCC.C.Profile.base, units := [unitS .internal, { unitS .internal with strings := #[sYo] }] }

/-- **A unit's literal symbols are its own** (`Linked.strBlock` compares
the unit): the two `.str.0` are blocks 2 and 3 (after the two `p`), and
each unit's `p` points to its own unit's literal. -/
theorem str_per_unit : L2.syms.length = 2 ∧ L2.resolve 0 ".str.0" = some 2 ∧ L2.resolve 1 ".str.0" = some 3 ∧
    initBytes L2 0 (gP .internal) 8 = some (fragsOf 2) ∧ initBytes L2 1 (gP .internal) 8 = some (fragsOf 3) := by
  decide

/-! ### Expressions -/

/-- **A literal designates its block** (`Red.stringLit`): an lvalue, with
no access. -/
theorem str_lit_designates (m : Mem) : Red (staticCtx LS 0) (.src litE) m (.loc (.blk 1 0 .whole) []) m :=
  .stringLit (by decide)

/-- `"hi"[1]`: the read of `char` at offset 1 of the literal is `i`. -/
theorem str_read : ∃ m', Red (staticCtx LS 0) (.op (.conv .lvalue (.mk (.var (.local "e")) cTy .lvalue default) false false [])
    cTy [.loc (.blk 1 1 .whole) []]) mS (.val (.int 105) [⟨false, 1, 1, 1, false, false, false, .plain⟩]) m' :=
  ⟨_, .load (c := .int 1 true) (al := 1) rfl rfl
    (.ofLoad (.mk (.blk rfl rfl rfl (by decide) (fun _ _ => Nat.mod_one _)) rfl
      (.int (ints := [105]) (.other (fun _ _ h => by cases h) .nil) rfl)) (by simp)) (by simp [WriteClash])⟩

/-- `"hi"[1]` as the frontend gives it: `*("hi" + 1)`, the literal decayed,
read through an lvalue of type `char`. -/
def hiE : Ast.Expr :=
  .mk (.conv .lvalue (.mk (.deref (.mk (.ptrAdd (.mk (.conv .arrayDecay litE false false []) (.mk (.pointer cTy) {} none)
    .rvalue default) (.mk (.intConst 1) (.mk (.int .long) {} none) .rvalue default) 1 false) (.mk (.pointer cTy) {} none)
    .rvalue default) false) cTy .lvalue default) false false []) cTy .rvalue default

/-- **`"hi"[1]` is `'i'`**, from the source expression: the literal
designates its block (`Red.stringLit`), decays to a pointer to its first
element (`Red.arrayDecay`), the pointer moves one element
(`Red.ptrAdd`), and the read gives 105. -/
theorem str_subscript : ∃ fp m', RedStar (staticCtx LS 0) (.src hiE) mS (.val (.int 105) fp) m' := by
  have hnc : NoConflict [[], []] := by
    intro i j f g _ hi _ hc
    obtain ⟨x, hx, -⟩ := hc
    have : f = [] := by rcases i with _ | _ | i <;> simp at hi <;> exact hi
    subst this; cases hx
  have hres : mS.Resolve (mS.norm (.blk 1 0 .whole)) 0 1 1 0 :=
    .blk rfl rfl rfl (by decide) (fun _ _ => Nat.mod_one _)
  refine ⟨_, _, .step .here (.unfold rfl) (.step (.kid (i := 0) rfl .here) (.unfold rfl)
    (.step (.kid (i := 0) rfl (.kid (i := 0) rfl .here)) (.unfold rfl)
    (.step (.kid (i := 0) rfl (.kid (i := 0) rfl (.kid (i := 0) rfl .here))) (.unfold rfl)
    (.step (.kid (i := 0) rfl (.kid (i := 0) rfl (.kid (i := 0) rfl (.kid (i := 0) rfl .here)))) (.stringLit (by decide))
    (.step (.kid (i := 0) rfl (.kid (i := 0) rfl (.kid (i := 0) rfl .here))) (.arrayDecay rfl hres)
    (.step (.kid (i := 0) rfl (.kid (i := 0) rfl (.kid (i := 1) rfl .here))) .intConst
    (.step (.kid (i := 0) rfl (.kid (i := 0) rfl .here))
      (.ptrAdd hnc (.blk (blk := bS) rfl rfl rfl (by decide) (by decide) (by decide)))
    (.step (.kid (i := 0) rfl .here) .deref
    (.step .here (.load (c := .int 1 true) (al := 1) rfl rfl
      (.ofLoad (.mk (.blk rfl rfl rfl (by decide) (fun _ _ => Nat.mod_one _)) rfl
        (.int (ints := [105]) (.other (fun _ _ h => by cases h) .nil) rfl)) (by simp)) (by simp [WriteClash])) .refl)))))))))⟩

/-- `"hi"[0] = 'x'` (an assignment through the literal's element). -/
def assignR : RExpr :=
  .op (.assign (.mk (.var (.local "e")) cTy .lvalue default) (.mk (.intConst 120) cTy .rvalue default)) cTy
    [.loc (.blk 1 0 .whole) [], .val (.int 120) []]

/-- **Modifying a literal is undefined** (C11 6.4.5p7): in every startup
memory, the assignment has no step (its block is read-only, `Mem.Store`),
and it is a redex of the slice, so undefined (`RedWrong`). -/
theorem str_modify_ub (m : Mem) (hm : InitMem LS m) : RedWrong (staticCtx LS 0) assignR m := by
  obtain ⟨blk, hb, hw, -⟩ := str_startup_block m hm
  refine .inl ⟨⟨fun k hk => ?_, rfl, rfl⟩, fun ⟨r', m', h⟩ => ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl <;> rfl
  · -- No step to a value; so none that defers the store (`Red.defer`).
    have H : ∀ r' m', Red (staticCtx LS 0) assignR m r' m' → (∀ st e, r' ≠ .pend st e) → False := by
      intro r' m' h hnp
      cases h with
      | defer => exact hnp _ _ rfl
      | compoundRead _ _ _ hd => simp [RExpr.done] at hd
      | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
      | assign _ _ _ hs =>
        cases hs with
        | mk hr hb' hw' =>
          cases hr with
          | blk hb'' => rw [hb] at hb''; cases hb''; rw [hb'] at hb; cases hb; exact absurd hw'.1 (by simp [hw])
      | assignNullptr _ ht => cases ht
    by_cases hp : ∃ st e, r' = .pend st e
    · cases h with
      | defer _ _ hi => exact H _ _ hi (fun _ _ h => by cases h)
      | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
      | _ => obtain ⟨_, _, hp⟩ := hp; cases hp
    · exact H _ _ h fun st e he => hp ⟨st, e, he⟩

/-! ### Automatic arrays initialised from a literal (`Step.initString`) -/

/-- The automatic object of type `ty` at block 0, indeterminate: its
size, alignment and declared type are its declaration's. -/
def blkL (ty : QualType) : Block :=
  { size := (objSize T (LS.comps 0) (LS.enums 0) ty.ty).getD 0, align := (objAlign T (LS.comps 0) (LS.enums 0) ty.ty).getD 1,
    contents := fun _ => .undef, alive := true, addr := none, exposed := false, born := 0,
    died := none, kind := .object true, owner := .unit, ty := LS.declTy 0 ty }

def mL (ty : QualType) : Mem :=
  { blocks := fun b => if b = 0 then some (blkL ty) else none, next := 1, clock := 1, retMasks := [], handoffViews := [], vaSlots := fun _ _ => none,
    ambRep := id, vaLive := fun _ _ => false }

/-- The state before the string step `st` of the object of type `ty`. -/
def initSt (ty : QualType) (st : InitStep) (k : Cont) (a : Act) : State :=
  .stmt .null (.initRest 0 ty [st] k) a [] (mL ty)

/-- The state after, with `bs` written at offset 0. -/
def afterSt (ty : QualType) (bs : List AByte) (k : Cont) (a : Act) : State :=
  .stmt .null (.initRest 0 ty [] k) a [] ((mL ty).update 0 (Mem.setBytes (blkL ty) 0 bs))

/-- `char s[4] = "abc"` (or `char s[] = "abc"`): all four units, the
terminating null included (C11 6.7.9p14). -/
theorem init_string_full (E : EnvSpec) (log : List Event) (k : Cont) (a : Act) :
    Step LS E log (initSt (arrTy 4) (.string #[] #[97, 98, 99, 0] 4) k a) none
      (afterSt (arrTy 4) [.int 97, .int 98, .int 99, .int 0] k a) := by
  have hb : strInitBytes (unitSize T .char) #[97, 98, 99, 0] 4 4 = [.int 97, .int 98, .int 99, .int 0] := by decide
  unfold afterSt; rw [← hb]
  exact .initString rfl rfl rfl rfl rfl rfl (by decide) rfl rfl (by decide)

/-- `char s[3] = "abc"`: the null is dropped, "if there is room" (C11
6.7.9p14); the byte after the array is not written. -/
theorem init_string_drop_null (E : EnvSpec) (log : List Event) (k : Cont) (a : Act) :
    Step LS E log (initSt (arrTy 3) (.string #[] #[97, 98, 99, 0] 3) k a) none
      (afterSt (arrTy 3) [.int 97, .int 98, .int 99] k a) := by
  have hb : strInitBytes (unitSize T .char) #[97, 98, 99, 0] 3 3 = [.int 97, .int 98, .int 99] := by decide
  unfold afterSt; rw [← hb]
  exact .initString rfl rfl rfl rfl rfl rfl (by decide) rfl rfl (by decide)

/-- `char s[5] = "ab"`: the units, then zeros to the end of the array
(C11 6.7.9p21, 6.7.9p10). -/
theorem init_string_zero_fill (E : EnvSpec) (log : List Event) (k : Cont) (a : Act) :
    Step LS E log (initSt (arrTy 5) (.string #[] #[97, 98, 0] 3) k a) none
      (afterSt (arrTy 5) [.int 97, .int 98, .int 0, .int 0, .int 0] k a) := by
  have hb : strInitBytes (unitSize T .char) #[97, 98, 0] 3 5 = [.int 97, .int 98, .int 0, .int 0, .int 0] := by
    decide
  unfold afterSt; rw [← hb]
  exact .initString rfl rfl rfl rfl rfl rfl (by decide) rfl rfl (by decide)

def wTy : QualType := .mk (.int .int) {} (some "wchar_t")

/-- `wchar_t w[2] = L"\u1234b"` (the null dropped): each unit in four
bytes, little-endian, the high bytes kept. -/
theorem init_string_wide (E : EnvSpec) (log : List Event) (k : Cont) (a : Act) :
    Step LS E log (initSt (arrTy 2 wTy) (.string #[] #[0x1234, 98, 0] 2) k a) none
      (afterSt (arrTy 2 wTy) [.int 0x34, .int 0x12, .int 0, .int 0, .int 98, .int 0, .int 0, .int 0] k a) := by
  have hb : strInitBytes (unitSize T .int) #[0x1234, 98, 0] 2 2 =
      [.int 0x34, .int 0x12, .int 0, .int 0, .int 98, .int 0, .int 0, .int 0] := by decide
  unfold afterSt; rw [← hb]
  exact .initString rfl rfl rfl rfl rfl rfl (by decide) rfl rfl (by decide)

/-- `char s[2] = "abc"` under `-fpermissive`: the frontend's truncated
units `a b`, no null, copied as they are. -/
theorem init_string_truncated (E : EnvSpec) (log : List Event) (k : Cont) (a : Act) :
    Step LS E log (initSt (arrTy 2) (.string #[] #[97, 98] 2) k a) none (afterSt (arrTy 2) [.int 97, .int 98] k a) := by
  have hb : strInitBytes (unitSize T .char) #[97, 98] 2 2 = [.int 97, .int 98] := by decide
  unfold afterSt; rw [← hb]
  exact .initString rfl rfl rfl rfl rfl rfl (by decide) rfl rfl (by decide)

/-- `char s[2] = "abc"` (were the frontend to give it): a constraint
violation (C11 6.7.9p2), with no step. -/
theorem init_string_too_long_stuck (E : EnvSpec) (log : List Event) (k : Cont) (a : Act) (l : Option Event)
    (s : State) : ¬ Step LS E log (initSt (arrTy 2) (.string #[] #[97, 98, 99, 0] 2) k a) l s := by
  intro h
  cases h with
  | initString hsub hty _ _ _ _ hle => cases hsub; cases hty; exact absurd hle (by decide)

def vcTy : QualType := .mk (.int .char) { volatile := true } none

/-- `volatile char s[3] = "ab"`: no rule (a refusal: the writes of a
volatile array would be volatile accesses). -/
theorem init_string_volatile_stuck (E : EnvSpec) (log : List Event) (k : Cont) (a : Act) (l : Option Event)
    (s : State) : ¬ Step LS E log (initSt (arrTy 3 vcTy) (.string #[] #[97, 98, 0] 3) k a) l s := by
  intro h
  cases h with
  | initString hsub _ _ hv => cases hsub; exact absurd hv (by decide)

/-! ### A string member of a structure -/

/-- `struct S { int a; char s[3]; }` (composite 0), `s` at offset 4. -/
def cS : Composite :=
  { tag := some "S", isUnion := false, size := 8, align := 4, complete := true, hasFlexibleArray := false,
    packed := false,
    members := #[{ name := some "a", type := .mk (.int .int) {} none, offset := 0, align := 4 },
      { name := some "s", type := arrTy 3, offset := 4 }] }

def sTy (q : Quals := {}) : QualType := .mk (.composite 0) q none

def LC : Linked := { target := T, profile := fun _ => VerifiedCC.C.Profile.base, units := [{ unitS .internal with composites := #[cS] }] }

/-- An automatic `struct S` at block 0, its first four bytes `1, 0, 0, 0`. -/
def blkC : Block :=
  { size := 8, align := 4, contents := fun i => if i = 0 then .int 1 else if i < 4 then .int 0 else .undef,
    alive := true, addr := none, exposed := false, born := 0, died := none, kind := .object true, owner := .unit,
    ty := LC.declTy 0 (sTy {}) }

def mC : Mem := { blocks := fun b => if b = 0 then some blkC else none, next := 1, clock := 1, retMasks := [], handoffViews := [], vaSlots := fun _ _ => none, ambRep := id, vaLive := fun _ _ => false }

/-- `x.s = "ab"` in `struct S x = { 1, "ab" };`: the units at the member's
offset 4, the member `a` (bytes 0 to 3) unchanged. -/
theorem init_string_member (E : EnvSpec) (log : List Event) (k : Cont) (a : Act) (ha : a.unit = 0) :
    ∃ blk', Step LC E log (.stmt .null (.initRest 0 (sTy) [.string #[.member 0 1] #[97, 98, 0] 3] k) a [] mC) none
      (.stmt .null (.initRest 0 (sTy) [] k) a [] (mC.update 0 blk')) ∧
      (List.range 7).map blk'.contents = [.int 1, .int 0, .int 0, .int 0, .int 97, .int 98, .int 0] := by
  refine ⟨_, .initString (by rw [ha]; rfl) rfl rfl rfl (by rw [ha]; decide) rfl (by decide) rfl rfl
    (by decide), ?_⟩
  decide

/-- A string step of `s` first, then the zero step of `a` (hand-built
steps: an implicit zero after the string, C17 6.7.9p10, p21): the string
step writes `s` and leaves the other step to be taken. -/
theorem init_string_keeps_siblings (E : EnvSpec) (log : List Event) (k : Cont) (a : Act) (ha : a.unit = 0) :
    ∃ m', Step LC E log
      (.stmt .null (.initRest 0 sTy [.string #[.member 0 1] #[97, 98, 0] 3, .zero #[.member 0 0]] k) a [] mC) none
      (.stmt .null (.initRest 0 sTy [.zero #[.member 0 0]] k) a [] m') :=
  ⟨_, .initString (by rw [ha]; rfl) rfl rfl rfl (by rw [ha]; decide) rfl (by decide) rfl rfl
    (by decide)⟩

/-- **A string step is written before a later store** (C17 6.7.9p19,
#175): with the string step of `s` first and a store of `a` after it, as
for `struct S x = {.s = "ab", .a = f()};`, every step from that
state is the string step's, which exists, or the evaluation of the
store's value before it (6.7.9p23 and its footnote: the evaluation order
need not be that of the initialisation; `Step.initEarly`), whose store
then waits for the string step (`Step.initSlotsStep`). (A value that
names the object, as `f(&x)`, the frontend would instead evaluate into a
temporary before every store, `hoistSelfReads`.) -/
theorem init_string_before_store (E : EnvSpec) (log : List Event) (k : Cont) (a : Act) (ha : a.unit = 0)
    (e : Ast.Expr) :
    (∃ m', Step LC E log
      (.stmt .null (.initRest 0 sTy [.string #[.member 0 1] #[97, 98, 0] 3, .store #[.member 0 0] e] k) a [] mC) none
      (.stmt .null (.initRest 0 sTy [.store #[.member 0 0] e] k) a [] m')) ∧
    ∀ l s, Step LC E log
      (.stmt .null (.initRest 0 sTy [.string #[.member 0 1] #[97, 98, 0] 3, .store #[.member 0 0] e] k) a [] mC) l s →
    (∃ m', s = .stmt .null (.initRest 0 sTy [.store #[.member 0 0] e] k) a [] m') ∨
      s = .expr (.src e) (.initHold 0 sTy [.step (.string #[.member 0 1] #[97, 98, 0] 3)] #[.member 0 0] e []) k a [] mC := by
  refine ⟨⟨_, .initString (by rw [ha]; rfl) rfl rfl rfl (by rw [ha]; decide) rfl (by decide) rfl rfl
    (by decide)⟩, fun l s h => ?_⟩
  cases h with
  | initString => exact .inl ⟨_, rfl⟩
  | initEarly heq =>
    rcases InitOrderFacts.split_two heq with ⟨-, h, -⟩ | ⟨rfl, h, rfl⟩
    · cases h
    · cases h
      exact .inr rfl

/-- `volatile struct S x = { 1, "ab" };`: the member `s` has volatile type
(C11 6.5.2.3p3) though its declared type has no qualifier, so the
string step has no rule (`volAbove`). -/
theorem init_string_volatile_member_stuck (E : EnvSpec) (log : List Event) (k : Cont) (a : Act) (ha : a.unit = 0)
    (l : Option Event) (s : State) :
    ¬ Step LC E log
      (.stmt .null (.initRest 0 (sTy { volatile := true }) [.string #[.member 0 1] #[97, 98, 0] 3] k) a [] mC) l s := by
  intro h
  cases h with
  | initString _ _ _ _ hva => rw [ha] at hva; exact absurd hva (by decide)

/-- `struct V { volatile char s[3]; volatile int n; } x = { "ab", 1 };`
(composite 0 of `LV`): the string step of `s` has no rule (its array is
volatile), and the store to `n` comes after it in the list, so it cannot
be made first (C11 6.7.9p19, 5.1.2.3p6): the only step is the evaluation
of `n`'s value (`Step.initEarly`, 6.7.9p23), whose store then waits for the
string step, which has none (`vol_string_held_stuck`). -/
def cV : Composite :=
  { tag := some "V", isUnion := false, size := 8, align := 4, complete := true, hasFlexibleArray := false,
    packed := false,
    members := #[{ name := some "s", type := arrTy 3 vcTy, offset := 0 },
      { name := some "n", type := .mk (.int .int) { volatile := true } none, offset := 4, align := 4 }] }

def LV : Linked := { target := T, profile := fun _ => VerifiedCC.C.Profile.base, units := [{ unitS .internal with composites := #[cV] }] }

def oneV : Ast.Expr := .mk (.intConst 1) (.mk (.int .int) {} none) .rvalue default

theorem vol_string_step_pending (E : EnvSpec) (log : List Event) (k : Cont) (a : Act) (ha : a.unit = 0)
    (l : Option Event) (s : State)
    (h : Step LV E log (.stmt .null (.initRest 0 (.mk (.composite 0) {} none)
      [.string #[.member 0 0] #[97, 98, 0] 3, .store #[.member 0 1] oneV] k) a [] mC) l s) :
    s = .expr (.src oneV) (.initHold 0 (.mk (.composite 0) {} none) [.step (.string #[.member 0 0] #[97, 98, 0] 3)]
      #[.member 0 1] oneV []) k a [] mC := by
  have hs : subobject LV.target (LV.comps a.unit) (LV.enums a.unit) (.mk (.composite 0) {} none)
      (#[.member 0 0] : Array SubobjectStep).toList = some (0, arrTy 3 vcTy) := by rw [ha]; rfl
  cases h with
  | initString hsub _ _ hv => rw [hs] at hsub; cases hsub; exact absurd hv (by decide)
  | initEarly heq =>
    rcases InitOrderFacts.split_two heq with ⟨-, h, -⟩ | ⟨rfl, h, rfl⟩
    · cases h
    · cases h
      rfl

/-- Once `n`'s value is held, the first slot, the string step, is taken
as the only step of `initRest` (`Step.initSlotsStep`), which has none. -/
theorem vol_string_held_stuck (E : EnvSpec) (log : List Event) (k : Cont) (a : Act) (ha : a.unit = 0)
    (l : Option Event) (s : State) (v : Val) (fp : Footprint) :
    ¬ Step LV E log (.stmt .null (.initRest 0 (.mk (.composite 0) {} none) [.string #[.member 0 0] #[97, 98, 0] 3]
      (.initSlots 0 (.mk (.composite 0) {} none) [.held #[.member 0 1] oneV v fp] k)) a [] mC) l s := by
  have hs : subobject LV.target (LV.comps a.unit) (LV.enums a.unit) (.mk (.composite 0) {} none)
      (#[.member 0 0] : Array SubobjectStep).toList = some (0, arrTy 3 vcTy) := by rw [ha]; rfl
  intro h
  cases h with
  | initString hsub _ _ hv => rw [hs] at hsub; cases hsub; exact absurd hv (by decide)

end VerifiedCC.C.SemTestsStrings
