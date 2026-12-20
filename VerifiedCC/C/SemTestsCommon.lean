/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.C.SemTestsLinkAttrs

/-!
# Common symbols (GCC's `-fcommon`, C17 J.5.11)

Tests of `Linked.objDefs`'s treatment of common definitions
(`GlobalVar.common`, docs/C-SEMANTICS.md, *Tentative definitions*):

* `int c;` made common in two units is one object: the first in link
  order is its definition (`common_one_def`), both stay its declarations
  (`common_decls`), the link is well formed (`common_wf`), needs no
  resolution (`common_plain`, `common_resolves`), and keeping the other
  would give the same block (`common_choice_irrelevant`, from
  `Linked.commonDefs_agree`; `common_one_def_swapped`);
* without `common`, the same two tentative definitions do not link
  (`tentative_twice_refused`, GCC's `-fno-common`);
* refused: a common definition with another, strong, definition of the
  name (`common_strong_refused`), common definitions of different
  alignments (`common_align_refused`), a common definition with an
  initialiser (`common_init_refused`);
* a common definition prevails over a weak one (`common_drops_weak`).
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

/-- The two units link (`Linked.WF`): C17 J.5.11's merge, where 6.9p5
alone would make the second definition undefined. -/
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
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hr, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro P hP; simp only [LC2, LOf, List.mem_cons, List.not_mem_nil, or_false] at hP
    rcases hP with rfl | rfl <;> rfl
  all_goals intro s hs'; rw [common_syms, List.mem_singleton] at hs'; subst hs'
  all_goals simp only [ho, hod, hf, hfd, List.mem_cons, List.not_mem_nil, forall_eq,
    forall_eq_or_imp, false_implies, implies_true, List.length_nil, List.length_singleton, or_false]
  all_goals first | decide | trivial |
    exact ⟨⟨⟨trivial, Linked.compatTy_none (by decide)⟩, trivial, Linked.compatTy_none (by decide)⟩,
      ⟨trivial, Linked.compatTy_none (by decide)⟩, trivial, Linked.compatTy_none (by decide)⟩ |
    exact ⟨fun _ => .inl (by decide), fun _ => .inl (by decide)⟩ |
    (intro n hn; simp [gc, gv] at hn) |
    (intro n hn; exact ⟨_, rfl, by simp⟩) |
    exact ⟨⟨fun n n' h h' => by injection h.symm.trans h', fun n n' h h' => by injection h.symm.trans h'⟩,
      fun n n' h h' => by injection h.symm.trans h', fun n n' h h' => by injection h.symm.trans h'⟩

/-- Common symbols need no resolution: the units are `Linked.plain`. -/
theorem common_plain : LC2.plain = true := by decide

/-- Their only resolution, in the plain environment, is themselves. -/
theorem common_resolves : LC2.Resolves LinkEnv.plain LC2 := (resolves_plain common_plain).2 rfl

/-- **The kept definition does not matter**: the two common definitions
have one alignment and give the same initial bytes, zeros, so the block
`objDefs`'s choice makes is the one the other would. -/
theorem common_choice_irrelevant :
    (0, gc).2.align = (1, gc).2.align ∧
      ∀ n, initBytes LC2 0 gc n = some (List.replicate n (.int 0)) ∧
        initBytes LC2 1 gc n = some (List.replicate n (.int 0)) := by
  obtain ⟨-, -, hal, -, hb⟩ := Linked.commonDefs_agree common_wf (by rw [common_syms]; exact List.mem_singleton_self _)
    (d := (0, gc)) (d' := (1, gc)) (by rw [common_decls]; simp) (by rw [common_decls]; simp) rfl rfl
  exact ⟨hal, hb⟩

/-- `int c;` with `_Alignas(16)`, common. -/
def gc16 : GlobalVar := { gc with align := 16 }

/-- With the units in the other order, the first is again the one kept. -/
theorem common_one_def_swapped :
    (LOf [unitOf #[gc16] #[], unitOf #[gc] #[]]).objDefs ⟨none, "c"⟩ = [(0, gc16)] := rfl

/-- **Refused**: common definitions of one name and different alignments
(`Linked.WF.commons`; GCC's linker would take the largest). -/
theorem common_align_refused : ¬ (LOf [unitOf #[gc16] #[], unitOf #[gc] #[]]).WF := fun h => by
  have hd : (LOf [unitOf #[gc16] #[], unitOf #[gc] #[]]).objDecls ⟨none, "c"⟩ = [(0, gc16), (1, gc)] := rfl
  have := (h.commons ⟨none, "c"⟩ (by decide) (0, gc16) (by rw [hd]; simp) rfl).2.2 (1, gc) (by rw [hd]; simp) rfl
  exact absurd this (by decide)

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

/-- A common definition prevails over a weak one (`defsExt` counts it as
strong), as with the ELF linker: the weak definition is dropped. -/
theorem common_drops_weak :
    (LOf [unitOf #[{ gv "c" .external .definition with attrs := { weak := true } }] #[], unitOf #[gc] #[]]).dropped
      LinkEnv.plain 0 "c" .external { weak := true } = true := by decide

end VerifiedCC.C.SemTestsCommon
