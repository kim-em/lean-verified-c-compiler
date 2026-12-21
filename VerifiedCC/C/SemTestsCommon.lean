/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.C.SemTestsLinkAttrs
import VerifiedCC.C.DeclType

/-!
# Common symbols (GCC's `-fcommon`, C17 J.5.11)

Tests of `Linked.objDefs`'s treatment of common definitions
(`GlobalVar.common`, docs/C-SEMANTICS.md, *Common symbols*):

* `int c;` made common in two units is one object: the first in link
  order is its definition (`common_one_def`, and in either order of two
  that differ only in their source position, `common_one_def_order`),
  both stay its declarations (`common_decls`), the link is well formed
  (`common_wf`), is not `Linked.plain` but resolves, keeping the
  common definitions (`common_plain`, `common_resolves`), and its startup block is the kept definition's,
  zero-filled (`common_block`, here of `_Alignas(16) long c[3];`);
  keeping the other would give the same block
  (VerifiedCC/C/SemTestsCommonAgree.lean);
* without `common`, the same two tentative definitions do not link
  (`tentative_twice_refused`, GCC's `-fno-common`);
* refused: a common definition with another, strong, definition of the
  name (`common_strong_refused`), common definitions of different
  alignments (`common_align_refused`) or volatile bytes
  (`common_vol_refused`), a common definition with an initialiser
  (`common_init_refused`), an environment's storage for a common symbol
  (`common_env_refused`), a common symbol with a non-empty assembler template
  (`common_asm_refused`, `common_shared_asm_refused`,
  `common_goto_asm_refused`), one with a name GNU ld assigns
  (`common_ld_name_refused`, and by `Linked.WF` itself,
  `common_wf_ld_name_refused`), and a weak common symbol
  (`common_weak_refused`) or one with a weak alternate name
  (`common_weak_shared_refused`, and by `Linked.WF` itself,
  `common_wf_weak_alt_refused`), and a definition of a common symbol's
  name that is weak only by another name's `weak`
  (`common_weak_merged_refused`);
* a common definition prevails over a weak one, whose initialiser
  resolution discards (`common_drops_weak`).

This file does not import VerifiedCC/C/ObjDefs.lean, so that a mutation
of `keepFirstCommon` or `Linked.WF.commons` reaches the tests here.
-/

namespace VerifiedCC.C.SemTestsCommon

open LeanCFrontend LeanCFrontend.Ast
open VerifiedCC.C VerifiedCC.C.SemTests VerifiedCC.C.SemTestsR1 VerifiedCC.C.SemTestsLinkAttrs

/-- `int c;`, a common symbol (`-fcommon`, or `__attribute__((common))`). -/
def gc : GlobalVar := { gv "c" .external .tentative with common := true }

/-- Two units, each with `int c;` as a common symbol. -/
def LC2 : Linked := LOf [unitOf #[gc] #[], unitOf #[gc] #[]]

theorem common_decls : LC2.objDecls ⟨none, "c"⟩ = [(0, gc), (1, gc)] := rfl

/-- **One object**: only the first common definition in link order is
the definition. -/
theorem common_one_def : LC2.objDefs ⟨none, "c"⟩ = [(0, gc)] := rfl

theorem common_syms : LC2.syms = [⟨none, "c"⟩] := by decide

/-- The two units link (`Linked.WF`): the program has two external
definitions of `c`, which 6.9p5 does not allow, and links under the
extension J.5.11 describes. -/
theorem common_wf : LC2.WF := by
  have ho := common_decls
  have hod := common_one_def
  have hf : LC2.funDecls ⟨none, "c"⟩ = [] := rfl
  have hfd : LC2.funDefs ⟨none, "c"⟩ = [] := rfl
  have hr : ∀ (u : Nat) (P : Program), LC2.units[u]? = some P → ∀ g ∈ P.globals.toList, ∀ i, g.init = some i →
      ∀ sym ∈ staticInitRefs i.typed, ∀ g' ∈ P.globals.toList, g'.symbol = sym → g'.threadLocal = false := by
    intro u P hP g hg i hi
    rcases u with _ | _ | u <;> simp [LC2, LOf] at hP <;> subst hP <;> simp [unitOf] at hg <;> subst hg <;>
      simp [gc, gv] at hi
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hr, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by decide⟩
  · intro P hP; simp only [LC2, LOf, List.mem_cons, List.not_mem_nil, or_false] at hP
    rcases hP with rfl | rfl <;> rfl
  all_goals intro s hs'; rw [common_syms, List.mem_singleton] at hs'; subst hs'
  all_goals simp only [ho, hod, hf, hfd, List.mem_cons, List.not_mem_nil, forall_eq,
    forall_eq_or_imp, false_implies, implies_true, List.length_nil, List.length_singleton, or_false]
  all_goals first | decide | trivial |
    exact ⟨⟨⟨trivial, Linked.compatTy_none (by decide)⟩, trivial, Linked.compatTy_none (by decide)⟩,
      ⟨trivial, Linked.compatTy_none (by decide)⟩, trivial, Linked.compatTy_none (by decide)⟩ |
    exact ⟨fun _ => (by unfold DeclTypeOK; decide), fun _ => (by unfold DeclTypeOK; decide)⟩ |
    (intro n hn; simp [gc, gv] at hn) |
    (intro n hn; exact ⟨_, rfl, by simp⟩) |
    exact ⟨⟨fun n n' h h' => by injection h.symm.trans h', fun n n' h h' => by injection h.symm.trans h'⟩,
      fun n n' h h' => by injection h.symm.trans h', fun n n' h h' => by injection h.symm.trans h'⟩ |
    ((repeat' (first | apply And.intro | intro _)) <;> first | exact .inl (by decide) | exact absurd ‹VerifiedCC.C.incElemSize _ _ _ = some _› (VerifiedCC.C.incElemSize_ne_some (by decide)) | exact absurd ‹(VerifiedCC.C.incElemSize _ _ _).isSome = true› (VerifiedCC.C.not_incElem (by decide)) | decide)

/-- Common symbols go through resolution (they are not `Linked.plain`,
so its checks apply to them: `ResolveOK.asmPlain`, `ldAssign`,
`envStrong`, `commonWeak`), which leaves them as they are. -/
theorem common_plain : LC2.plain = false := by decide

/-- The units resolve in the plain environment (`ResolveOK`), and the
resolved units keep the first common definition as the definition. -/
theorem common_resolves : LC2.ResolveOK LinkEnv.plain LinkChoice.none ∧
    (LC2.resolveWith LinkEnv.plain LinkChoice.none).objDefs ⟨none, "c"⟩ = [(0, gc)] ∧
    ((LC2.resolveWith LinkEnv.plain LinkChoice.none).objDecls ⟨none, "c"⟩).map
      (fun d => (d.1, d.2.status, d.2.common)) = [(0, .tentative, true), (1, .tentative, true)] := by
  refine ⟨?_, rfl, rfl⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first
    | decide
    | (unfold Linked.LdEnvOK; decide)
    | (intro P hP; simp only [LC2, LOf, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hP
       rcases hP with rfl | rfl <;> decide; done)
    | (intro u P hP; rcases u with _ | _ | u <;> simp [LC2, LOf] at hP <;> subst hP <;> decide; done)
    | exact deadInit_of (by decide)
    | skip
  · intro s ⟨h1, _⟩; cases h1
  · intro u P hP g hg t ht; rcases u with _ | _ | u <;> simp [LC2, LOf] at hP <;> subst hP <;>
      simp [unitOf] at hg <;> subst hg <;> simp [gc, gv] at ht
  · intro u P hP f hf; rcases u with _ | _ | u <;> simp [LC2, LOf] at hP <;> subst hP <;> simp [unitOf] at hf
  · intro s h; cases h
  · intro P hP g hg _ i hi; simp only [LC2, LOf, List.mem_cons, List.mem_singleton, List.not_mem_nil,
      or_false] at hP
    rcases hP with rfl | rfl <;> simp [unitOf] at hg <;> subst hg <;> simp [gc, gv] at hi
  · intro u P' hP' s hs _
    have : ∀ Q ∈ (LC2.resolveWith LinkEnv.plain LinkChoice.none).units, typedRefs Q = [] := by decide
    rw [this P' (List.mem_of_getElem? hP')] at hs; cases hs
  · have key : ∀ x ∈ LC2.syms, x.unit = none → x ∉ (LC2.resolveWith LinkEnv.plain LinkChoice.none).syms →
        LC2.objDecls x = [] ∨ LC2.funDecls x = [] := by decide
    intro s h1 h2; rcases h1 with h1 | h1
    · exact key _ h1 rfl h2
    · rw [funAliasDef_false (L := LC2) (by decide) s] at h1; cases h1
  · have key : ∀ x ∈ LC2.syms, x.unit = none → x ∉ (LC2.resolveWith LinkEnv.plain LinkChoice.none).syms →
        False := by decide
    intro s h1 h2; rcases h1 with h1 | h1
    · exact (key _ h1 rfl h2).elim
    · rw [funAliasDef_false (L := LC2) (by decide) s] at h1; cases h1
  · have key : ∀ x ∈ LC2.syms, x.unit = none →
        x ∈ (LC2.resolveWith LinkEnv.plain LinkChoice.none).syms := by decide
    intro s h1 _ _ _; rcases h1 with h1 | h1
    · exact key _ h1 rfl
    · rw [funAliasDef_false (L := LC2) (by decide) s] at h1; cases h1
  · intro P hP f hf; simp only [LC2, LOf, List.mem_cons, List.mem_singleton, List.not_mem_nil,
      or_false] at hP
    rcases hP with rfl | rfl <;> simp [unitOf] at hf

/-- `int c;` with `_Alignas(16)`, common. -/
def gc16 : GlobalVar := { gc with align := 16 }

def pos7 : SrcPos := { (default : SrcPos) with line := 7 }

/-- `gc` declared at another line: the same object, told apart only by
its position. -/
def gcAt : GlobalVar := { gc with loc := pos7 }

/-- In either order of the two, the first is the one kept. -/
theorem common_one_def_order :
    (LOf [unitOf #[gc] #[], unitOf #[gcAt] #[]]).objDefs ⟨none, "c"⟩ = [(0, gc)] ∧
      (LOf [unitOf #[gcAt] #[], unitOf #[gc] #[]]).objDefs ⟨none, "c"⟩ = [(0, gcAt)] := ⟨rfl, rfl⟩

/-- **Refused**: common definitions of one name and different alignments
(`Linked.WF.commons`; GCC's linker would take the largest). -/
theorem common_align_refused : ¬ (LOf [unitOf #[gc16] #[], unitOf #[gc] #[]]).WF := fun h => by
  have hd : (LOf [unitOf #[gc16] #[], unitOf #[gc] #[]]).objDecls ⟨none, "c"⟩ = [(0, gc16), (1, gc)] := rfl
  obtain ⟨-, -, -, -, n, -, hal⟩ := h.commons ⟨none, "c"⟩ (by decide) (0, gc16) (by rw [hd]; simp) rfl
  exact absurd (hal (1, gc) (by rw [hd]; simp) rfl).1 (by decide)

/-- **Refused**: a common definition and a strong one of the same name, in
another unit (`Linked.WF.oneDef`: two definitions; GCC's linker would let
the strong one prevail). -/
theorem common_strong_refused : ¬ (LOf [unitOf #[gc] #[], unitOf #[gv "c" .external .definition] #[]]).WF :=
  fun h => absurd (h.oneDef ⟨none, "c"⟩ (by decide)) (by decide)

/-- Without `common`, two units with `int c;` do not link (6.9p5; GCC's
default `-fno-common`). -/
theorem tentative_twice_refused :
    ¬ (LOf [unitOf #[gv "c" .external .tentative] #[], unitOf #[gv "c" .external .tentative] #[]]).WF :=
  fun h => absurd (h.oneDef ⟨none, "c"⟩ (by decide)) (by decide)

/-- A common definition with an initialiser (which the frontend never
makes: `common` with one has no effect, as in GCC). -/
def gcInit : GlobalVar := { gc with init := some { flat := #[.zeros 4], typed := .zero } }

/-- **Refused**: a common definition with an initialiser
(`Linked.WF.commons`). -/
theorem common_init_refused : ¬ (LOf [unitOf #[gcInit] #[]]).WF := fun h => by
  have hd : (LOf [unitOf #[gcInit] #[]]).objDecls ⟨none, "c"⟩ = [(0, gcInit)] := rfl
  have := (h.commons ⟨none, "c"⟩ (by decide) (0, gcInit) (by rw [hd]; simp) rfl).2.1
  exact absurd this (by decide)

/-- A common `c` named `_edata` (`int c __asm__("_edata")
__attribute__((common));`). -/
def gcEdata : GlobalVar := { gc with symbol := "_edata" }

/-- **Refused**: a common definition with a symbol GNU ld's script
assigns (`Linked.WF.commons`, `ldAssigned`): ld may give `_edata` the
address of another object, which the semantics would place apart. -/
theorem common_wf_ld_name_refused : ¬ (LOf [unitOf #[gcEdata] #[], unitOf #[gcEdata] #[]]).WF := fun h => by
  have hd : (LOf [unitOf #[gcEdata] #[], unitOf #[gcEdata] #[]]).objDecls ⟨none, "_edata"⟩ =
      [(0, gcEdata), (1, gcEdata)] := rfl
  have := (h.commons ⟨none, "_edata"⟩ (by decide) (0, gcEdata) (by rw [hd]; simp) rfl).2.2.1
  exact absurd this (by decide)

/-- A unit with a common `c` and a weak alternate name `wc` of it
(`sharedGlobals`). -/
def weakAltUnit : Program :=
  { unitOf #[gc] #[] with
    sharedGlobals := #[{ gv "wc" .external .declaration with symbol := "c", attrs := { weak := true } }] }

/-- **Refused**: a common definition with a weak alternate name in its
unit (`Linked.WF.commons`): GCC may emit `.weak c` beside `.comm c`,
which GNU as refuses (`frontend_common_weak_shared`). -/
theorem common_wf_weak_alt_refused : ¬ (LOf [weakAltUnit, unitOf #[gc] #[]]).WF := fun h => by
  have hd : (LOf [weakAltUnit, unitOf #[gc] #[]]).objDecls ⟨none, "c"⟩ = [(0, gc), (1, gc)] := rfl
  have := (h.commons ⟨none, "c"⟩ (by decide) (0, gc) (by rw [hd]; simp) rfl).2.2.2.1 weakAltUnit rfl
    { gv "wc" .external .declaration with symbol := "c", attrs := { weak := true } } (by simp [weakAltUnit]) rfl
  exact absurd this (by decide)

/-- `int c __attribute__((weak)) = 7;` -/
def gWeak7 : GlobalVar :=
  { gv "c" .external .definition with
    attrs := { weak := true }
    init := some { typed := .scalar (ex (.intConst 7)), flat := #[.int 4 7] } }

def LWeak : Linked := LOf [unitOf #[gWeak7] #[], unitOf #[gc] #[]]

/-- A common definition prevails over a weak one (`defsExt` counts it as
strong), as with the ELF linker (GNU ld gives `c` the value 0): the weak
definition is dropped, and resolution makes it a declaration with no
initialiser, so the common one is the only definition. -/
theorem common_drops_weak :
    LWeak.dropped LinkEnv.plain 0 "c" .external { weak := true } = true ∧
      (LWeak.resolveWith LinkEnv.plain LinkChoice.none).objDefs ⟨none, "c"⟩ = [(1, gc)] ∧
      ((LWeak.resolveWith LinkEnv.plain LinkChoice.none).objDecls ⟨none, "c"⟩).map
        (fun d => (d.1, d.2.status, d.2.init.isNone)) = [(0, .declaration, true), (1, .tentative, true)] := by
  exact ⟨by decide, rfl, rfl⟩

/-- `int c = 7;` whose `weak` is another name's (`EXT int wc
__asm__("c") __attribute__((weak));` with a reference the frontend counts
and GCC drops, `if (0) return wc;`): its own attributes are not weak
(`ownAttrs`). -/
def gMerged7 : GlobalVar := { gWeak7 with ownAttrs := some {} }

/-- **Refused**: a common symbol meeting a definition of its name in
another unit that is weak only by another name's `weak`
(`ResolveOK.commonWeak`): GCC may emit it strong, so GNU ld would take
its storage and 7 where resolution keeps the common's 0
(`frontend_common_merged_weak`). The definition with its own `weak`
(`gWeak7`) is dropped as GNU ld drops it (`common_drops_weak`). -/
theorem common_weak_merged_refused :
    ¬ ∃ ch, (LOf [unitOf #[gc] #[], unitOf #[gMerged7] #[]]).ResolveOK LinkEnv.plain ch := by
  rintro ⟨ch, h⟩
  have := (h.commonWeak _ (List.mem_cons_self ..) gc (by simp [unitOf]) rfl).2.2 (unitOf #[gMerged7] #[])
    (by simp [LOf]) gMerged7 (by simp [unitOf]) rfl (by decide) rfl
  exact absurd this (by decide)

/-- **Refused**: the environment's storage for a common symbol of the
units (`LinkEnv.overrides`: say a shared library's definition that
prevails over it), by
`ResolveOK.envStrong`. -/
theorem common_env_refused :
    ¬ ∃ ch, (LOf [unitOf #[gc] #[]]).ResolveOK ⟨fun _ => false, fun s => s == "c", fun _ => false⟩ ch := by
  rintro ⟨ch, h⟩
  exact absurd (h.envStrong "c" rfl) (by decide)

/-- **Refused**: a common symbol in units with a non-empty assembler
template (here another unit's `.comm c,8,32`, with which GNU ld would
make `c` 8 bytes, aligned to 32): the units are not `Linked.plain`, so
`ResolveOK.asmPlain` refuses them. -/
theorem common_asm_refused :
    ¬ ∃ ch, (LOf [unitOf #[gc] #[],
      { unitOf #[] #[] with fileAsms := #[{ template := ".comm c,8,32", loc := default }] }]).ResolveOK
      LinkEnv.plain ch := by
  rintro ⟨ch, h⟩
  exact absurd (h.asmPlain (by decide)) (by decide)

/-- A unit with a common `c` whose only template is in an inline
definition of `sharedFunctions` (another C name's, which GCC may emit
with its template, `.globl c` and `c: .long 7`, though no call reaches
it). -/
def sharedAsmUnit : Program :=
  { unitOf #[gc] #[mainFd mainRet0] with
    sharedFunctions := #[{ mainFd { mainRet0 with
      body := .asm { template := ".globl c\nc: .long 7", volatile := true, clobbers := #[] } #[] #[] } with
        name := "main2", definition := .inlineOnly }] }

/-- A unit with a common `c` whose only template is in the target of a
computed `goto` (`goto *({ __asm__ volatile(".globl c ..."); &&done; });`,
emitted though `main` never runs it). -/
def gotoAsmUnit : Program :=
  unitOf #[gc] #[mainFd { mainRet0 with
    body := .computedGoto (ex (.stmtExpr #[]
      #[.asm { template := ".globl c\nc: .long 7", volatile := true, clobbers := #[] } #[] #[]] none)) }]

/-- **Refused**: a template in a computed `goto`'s target counts
(`asmTemplates`). -/
theorem common_goto_asm_refused : ¬ ∃ ch, (LOf [gotoAsmUnit]).ResolveOK LinkEnv.plain ch := by
  rintro ⟨ch, h⟩
  exact absurd (h.asmPlain (by decide)) (by decide)

/-- **Refused**, without a common symbol: a weak `c` (so the units are not
`Linked.plain`) and a template only in a computed `goto`'s target. Before
`asmTemplates` scanned that target, `ResolveOK.asmPlain` admitted this
link (a deliberate change of this PR, for links with or without common
symbols). -/
theorem goto_asm_weak_refused :
    ¬ ∃ ch, (LOf [{ gotoAsmUnit with globals := #[gWeak7] }]).ResolveOK LinkEnv.plain ch := by
  rintro ⟨ch, h⟩
  exact absurd (h.asmPlain (by decide)) (by decide)

/-- **Refused**: the template of a `sharedFunctions` body counts
(`asmTemplates`), so `ResolveOK.asmPlain` refuses the link. -/
theorem common_shared_asm_refused : ¬ ∃ ch, (LOf [sharedAsmUnit]).ResolveOK LinkEnv.plain ch := by
  rintro ⟨ch, h⟩
  exact absurd (h.asmPlain (by decide)) (by decide)

/-- **Refused**: a common symbol named by an assembler name GNU ld's
script assigns (`int x __asm__("_edata") __attribute__((common));`: ld
would give `_edata` its own address, which another object may share),
by `ResolveOK.ldAssign`. -/
theorem common_ld_name_refused :
    ¬ ∃ ch, (LOf [unitOf #[{ gc with symbol := "_edata" }] #[]]).ResolveOK LinkEnv.plain ch := by
  rintro ⟨ch, h⟩
  have := (h.ldAssign (by decide) _ (List.mem_singleton_self _)).1 { gc with symbol := "_edata" }
    (by simp [unitOf]) (by decide)
  exact absurd this (by decide)

/-- **Refused**: a common symbol that is also weak (only in an AST that
has not passed the frontend's typed check; GNU as refuses `.comm c` with
`.weak c`), by `ResolveOK.commonWeak`. -/
theorem common_weak_refused :
    ¬ ∃ ch, (LOf [unitOf #[{ gc with attrs := { weak := true } }] #[]]).ResolveOK LinkEnv.plain ch := by
  rintro ⟨ch, h⟩
  exact absurd (h.commonWeak _ (List.mem_singleton_self _) { gc with attrs := { weak := true } }
    (by simp [unitOf]) rfl) (by decide)

/-- **Refused**: a common symbol with a weak alternate name in its unit
(`sharedGlobals`; a reference from an inline definition's copy makes
GCC emit `.weak c` beside `.comm c`: `frontend_common_weak_shared`), by
`ResolveOK.commonWeak`. -/
theorem common_weak_shared_refused :
    ¬ ∃ ch, (LOf [{ unitOf #[gc] #[] with
      sharedGlobals := #[{ gv "wc" .external .declaration with symbol := "c", attrs := { weak := true } }] }]).ResolveOK
      LinkEnv.plain ch := by
  rintro ⟨ch, h⟩
  have := (h.commonWeak _ (List.mem_singleton_self _) gc (by simp [unitOf]) rfl).2.1
    { gv "wc" .external .declaration with symbol := "c", attrs := { weak := true } } (by simp) rfl
  exact absurd this (by decide)

/-- `volatile char`. -/
def vcharTy : QualType := .mk (.int .char) { volatile := true } none

/-- `struct F { long n; char tag; volatile char data[]; }` (`flex`) or
the same with `data[1]`: 16 bytes, aligned to 8, either way. -/
def fComp (flex : Bool) : Composite :=
  { tag := some "F", isUnion := false, size := 16, align := 8, complete := true, hasFlexibleArray := flex,
    packed := false,
    members := #[{ name := some "n", type := .mk (.int .long) {} none, offset := 0, align := 8 },
      { name := some "tag", type := .mk (.int .char) {} none, offset := 8, align := 1 },
      { name := some "data", type := .mk (.array vcharTy (if flex then .incomplete else .fixed 1)) {} none,
        offset := 9, align := 1 }] }

/-- `struct F c;`, common. -/
def gF : GlobalVar := { gc with type := .mk (.composite 0) {} none, align := 8 }

/-- `struct F c;` in two units, one with the flexible array member. -/
def LFam : Linked :=
  LOf [{ unitOf #[gF] #[] with composites := #[fComp true] }, { unitOf #[gF] #[] with composites := #[fComp false] }]

/-- **Refused**: common definitions of one size and alignment but
different volatile bytes (`Linked.WF.commons`): the flexible array
member's are bytes 9 to 15 (C17 6.7.2.1p18), `data[1]`'s byte 9 alone,
so the kept definition would decide whether an access of byte 10 is a
volatile one. -/
theorem common_vol_refused : ¬ LFam.WF := fun h => by
  have hd : LFam.objDecls ⟨none, "c"⟩ = [(0, gF), (1, gF)] := rfl
  obtain ⟨-, -, -, -, n, hn, hal⟩ := h.commons ⟨none, "c"⟩ (by decide) (0, gF) (by rw [hd]; simp) rfl
  have h16 : objSize LFam.target (LFam.comps 0) gF.type.ty = some 16 := by decide
  rw [h16] at hn; cases hn
  exact absurd (hal (1, gF) (by rw [hd]; simp) rfl).2 (by decide)

/-- `_Alignas(16) long c[3];`, common: 24 bytes. -/
def gcArr : GlobalVar := { gc with type := .mk (.array (.mk (.int .long) {} none) (.fixed 3)) {} none, align := 16 }

def LArr : Linked := LOf [unitOf #[gcArr] #[], unitOf #[gcArr] #[]]

/-- **The startup block** of two common `_Alignas(16) long c[3];` is the
kept definition's (`InitBlock.objUnit`): 24 bytes, aligned to 16, the
units', zero-filled, of the kept definition's declared type (which has
no volatile bit). -/
theorem common_block {blk : Block} (h : InitBlock LArr ⟨none, "c"⟩ blk) :
    blk.size = 24 ∧ blk.align = 16 ∧ blk.owner = .unit ∧ blk.ty = LArr.declTy 0 gcArr.type ∧
      ∀ i, blk.contents i = (List.replicate 24 (.int 0 : AByte)).getD i .undef := by
  have hd : LArr.objDefs ⟨none, "c"⟩ = [(0, gcArr)] := rfl
  cases h with
  | fnUnit hf => cases hf
  | fnEnv hf => exact absurd rfl hf
  | objEnv _ hn => rw [hd] at hn; cases hn
  | objUnit hu hn hb hs ha _ ho hc hty =>
    rw [hd] at hu; cases hu
    have h24 : objSize LArr.target (LArr.comps 0) gcArr.type.ty = some 24 := by decide
    rw [h24] at hn; cases hn
    have hz : initBytes LArr 0 gcArr 24 = some (List.replicate 24 (.int 0 : AByte)) := by
      simp [initBytes, gcArr, gc, gv]
    rw [hz] at hb; cases hb
    exact ⟨hs, ha, ho, hty, hc⟩

end VerifiedCC.C.SemTestsCommon
