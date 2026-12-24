/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Top.StartMem
import VerifiedCC.C.SemTestsLinkAttrs

/-!
# The startup class at its edges

`Common.StartupClass` admits an object the units declare and use but
none defines, the environment's (`env_object_admitted`, its block
`env_object_block`), and refuses one of incomplete type
(`env_incomplete_refused`, and the decision procedure,
`env_incomplete_check`). The environment's block is placed at its
symbol's index (`env_object_index`). At the stride, an environment
object of exactly `startStride` bytes is admitted and one byte more is
refused (`env_at_stride_admitted`, `env_over_stride_refused`, and the
decision procedure, `env_over_stride_check`). With two
declarations of it, a second whose alignment divides the first's is
admitted (`env_two_decls_admitted`, `env_two_decls_same_admitted`) and
one that asks for more is refused
(`env_two_decls_more_aligned_refused`, `env_two_decls_more_aligned_check`). It refuses, each for its own clause: an
exported object whose initialiser holds a pointer to a block
(`exported_pointer_refused`); an object one byte over `startStride`
(`over_stride_refused`), an alignment above it (`over_align_refused`)
and a string literal one byte over it (`over_stride_string_refused`).
An object of exactly `startStride` bytes and an alignment of exactly
`startStride` are admitted (`at_stride_admitted`, `at_align_admitted`).
-/

namespace TrackerTheorems.Top.StartupClassTest

open VerifiedCC VerifiedCC.C LeanCFrontend LeanCFrontend.Ast VerifiedCC.C.SemTests
  VerifiedCC.C.SemTestsLinkAttrs TrackerTheorems.Common

/-- A declaration of `int counter` with external linkage and no
initialiser, used by `main`, defined by no unit. -/
def LEnv : Linked := LOf [unitA]

/-- It is the environment's object (as glibc's `stdout` is), of `int`'s
size: admitted, its startup block the environment's (`envBlock`). -/
theorem env_object_admitted : StartupClass LEnv := startupClass_of_check (by decide)

/-- `counter` is the link's symbol 0, and the startup memory places its block, the environment's
and shared with it at the grid address of that index, there. -/
theorem env_object_index :
    LEnv.syms[0]? = some ⟨none, "counter"⟩ ∧
      (startMem LEnv).blocks 0 = some (symBlock LEnv 0 ⟨none, "counter"⟩) ∧
      (symBlock LEnv 0 ⟨none, "counter"⟩).shared = true ∧ (symBlock LEnv 0 ⟨none, "counter"⟩).exposed = true ∧
      (symBlock LEnv 0 ⟨none, "counter"⟩).addr = some (gridAddr 0) := by
  have h0 : LEnv.syms[0]? = some ⟨none, "counter"⟩ := by decide
  refine ⟨h0, ?_, by decide, by decide, by decide⟩
  show (if 0 < LEnv.syms.length then (LEnv.syms[0]?).map (symBlock LEnv 0)
    else (LEnv.strs[0 - LEnv.syms.length]?).map (strBlk LEnv)) = _
  have hl : 0 < LEnv.syms.length := by decide
  simp only [hl, ↓reduceIte, h0]
  rfl

theorem env_object_block :
    (symBlock LEnv 0 ⟨none, "counter"⟩).owner = .env ∧ (symBlock LEnv 0 ⟨none, "counter"⟩).size = 4 ∧
      (symBlock LEnv 0 ⟨none, "counter"⟩).contents 0 = .int 0 := by
  decide

/-- `static int w; int *p = &w;` -/
def wDef : GlobalVar := gv "w" .internal .definition
def pTy : QualType := .mk (.pointer intTy) default none
def pInit : GlobalInit := { typed := .zero, flat := #[.addr "w" 0] }
def pDef : GlobalVar := { gv "p" .external .definition with type := pTy, align := 8, init := some pInit }
def LPtr : Linked := LOf [unitOf #[wDef, pDef] #[]]

theorem exported_pointer_refused : ¬ StartupClass LPtr := by
  intro h
  have h2 := h.2.1 ⟨none, "p"⟩ (by decide) rfl (0, pDef)
    (by rw [show LPtr.objDefs ⟨none, "p"⟩ = [(0, pDef)] from rfl]; exact List.mem_singleton_self _) 8
  have hall : (initBytes LPtr 0 pDef 8).map (·.all notFrag) = some false := by decide
  cases hb : initBytes LPtr 0 pDef 8 with
  | none => rw [hb] at hall; cases hall
  | some bs =>
    rw [hb] at hall
    simp only [Option.map_some, Option.some.injEq, List.all_eq_false] at hall
    obtain ⟨x, hx, hn⟩ := hall
    cases x with
    | frag p i => exact h2 bs (by decide) hb _ hx p i rfl
    | _ => simp [notFrag] at hn

/-- `static char a[n];` -/
def charTy : QualType := .mk (.int .char) default none
def arrTy (n : Nat) : QualType := .mk (.array charTy (.fixed n)) default none
def arr (n : Nat) : GlobalVar := { gv "a" .internal .tentative with type := arrTy n, align := 1 }
def LArr (n : Nat) : Linked := LOf [unitOf #[arr n] #[]]

theorem over_stride_refused : ¬ StartupClass (LArr (startStride + 1)) := fun h =>
  absurd (h.2.2.1 ⟨some 0, "a"⟩ (by decide) (0, arr (startStride + 1))
    (by rw [show (LArr (startStride + 1)).objDefs ⟨some 0, "a"⟩ = [(0, arr (startStride + 1))] from rfl]
        exact List.mem_singleton_self _) (startStride + 1) (by decide)).1
    (by decide)

theorem at_stride_admitted : StartupClass (LArr startStride) :=
  startupClass_of_check (by decide)

/-- A declaration of `char counter[]` with external linkage, of incomplete type, defined by no unit. -/
def incTy : QualType := .mk (.array charTy .incomplete) default none
def incDecl : GlobalVar := { gv "counter" .external .declaration with type := incTy, align := 1 }
def LInc : Linked := LOf [{ unitA with globals := #[incDecl, gv "s" .internal .tentative] }]

/-- An environment object of no known size is refused. -/
theorem env_incomplete_refused : ¬ StartupClass LInc := fun h => by
  obtain ⟨-, d, hd, n, hn, -⟩ := h.1 ⟨none, "counter"⟩ (by decide) (by decide) (by decide)
  have he : (LInc.objDecls ⟨none, "counter"⟩).head? = some (0, incDecl) := rfl
  rw [he, Option.mem_some_iff] at hd
  subst hd
  have hz : objSize LInc.target (LInc.comps 0) (LInc.enums 0) incDecl.type.ty = none := rfl
  rw [hz] at hn; cases hn

/-- The decision procedure refuses it too. -/
theorem env_incomplete_check : startupCheck LInc = false := by decide

/-- `char counter[n];`, declared with external linkage and no definition: the environment's
object, used by `main`. -/
def envArr (n : Nat) : GlobalVar := { gv "counter" .external .declaration with type := arrTy n, align := 1 }
def LEnvArr (n : Nat) : Linked := LOf [{ unitA with globals := #[envArr n, gv "s" .internal .tentative] }]

/-- An environment object of exactly `startStride` bytes is admitted. -/
theorem env_at_stride_admitted : StartupClass (LEnvArr startStride) := startupClass_of_check (by decide)

/-- One byte more is refused, by the environment-object clause (no unit defines it). -/
theorem env_over_stride_refused : ¬ StartupClass (LEnvArr (startStride + 1)) := fun h => by
  obtain ⟨-, d, hd, n, hn, -, hle, -⟩ := h.1 ⟨none, "counter"⟩ (by decide) (by decide) (by decide)
  have he : ((LEnvArr (startStride + 1)).objDecls ⟨none, "counter"⟩).head? = some (0, envArr (startStride + 1)) := rfl
  rw [he, Option.mem_some_iff] at hd
  subst hd
  have hz : objSize (LEnvArr (startStride + 1)).target ((LEnvArr (startStride + 1)).comps 0) ((LEnvArr (startStride + 1)).enums 0)
      (envArr (startStride + 1)).type.ty = some (startStride + 1) := by decide
  rw [hz] at hn
  cases hn
  exact absurd hle (by decide)

theorem env_over_stride_check : startupCheck (LEnvArr (startStride + 1)) = false := by decide

/-- `int counter;` with the alignment `al`, declared with external linkage and no definition:
`_Alignas(al) int counter;` for an `al` above `int`'s 4 (C17 6.7.5p5), `int`'s own for 4. -/
def envAl (al : Nat) : GlobalVar := { gv "counter" .external .declaration with align := al }

/-- Two declarations of the environment's `counter`: unit 0's (which uses it) with alignment `a`,
first, and unit 1's with alignment `b`. -/
def LTwo (a b : Nat) : Linked :=
  LOf [{ unitA with globals := #[envAl a, gv "s" .internal .tentative] }, unitOf #[envAl b] #[]]

/-- Both declarations count. A later one whose alignment divides the first's is admitted: the
block takes the first's alignment (a `_Alignas(8)` declaration, then a plain one; a definition
aligned to 8 meets both, 6.7.5p8). -/
theorem env_two_decls_admitted : StartupClass (LTwo 8 4) := startupClass_of_check (by decide)
theorem env_two_decls_same_admitted : StartupClass (LTwo 4 4) := startupClass_of_check (by decide)

/-- A complete first declaration followed by one that asks for more alignment (a plain one, then
`_Alignas(8)`) is refused: the block's recorded alignment is the first declaration's (4), and the
second's (8) must divide it. -/
theorem env_two_decls_more_aligned_refused : ¬ StartupClass (LTwo 4 8) := fun h => by
  obtain ⟨-, d, hd, n, -, -, -, -, -, hall⟩ := h.1 ⟨none, "counter"⟩ (by decide) (by decide) (by decide)
  have he : ((LTwo 4 8).objDecls ⟨none, "counter"⟩).head? = some (0, envAl 4) := rfl
  rw [he, Option.mem_some_iff] at hd
  subst hd
  have hds : (LTwo 4 8).objDecls ⟨none, "counter"⟩ = [(0, envAl 4), (1, envAl 8)] := rfl
  have hdv := (hall (1, envAl 8) (by rw [hds]; simp)).2
  exact absurd hdv (by decide)

theorem env_two_decls_more_aligned_check : startupCheck (LTwo 4 8) = false := by decide

/-- `static _Alignas(a) char b;` -/
def aligned (a : Nat) : GlobalVar := { gv "b" .internal .tentative with type := charTy, align := a }
def LAl (a : Nat) : Linked := LOf [unitOf #[aligned a] #[]]

/-- An alignment greater than the stride is refused. -/
theorem over_align_refused : ¬ StartupClass (LAl (2 * startStride)) := fun h =>
  absurd (h.2.2.1 ⟨some 0, "b"⟩ (by decide) (0, aligned (2 * startStride))
    (by rw [show (LAl (2 * startStride)).objDefs ⟨some 0, "b"⟩ = [(0, aligned (2 * startStride))] from rfl]
        exact List.mem_singleton_self _) 1 (by decide)).2 (by decide)

/-- An alignment equal to the stride is admitted. -/
theorem at_align_admitted : StartupClass (LAl startStride) :=
  startupClass_of_check (by decide)

/-- A unit with the string literal `s` of `n` code units of `char`. -/
def strUnit (n : Nat) : Program :=
  { unitOf #[] #[] with strings := #[{ symbol := "s", elem := .char, units := Array.replicate n 0 }] }

/-- A string literal one byte over the stride is refused. -/
theorem over_stride_string_refused : ¬ StartupClass (LOf [strUnit (startStride + 1)]) := by
  intro h
  have := (h.2.2.2.1 (0, { symbol := "s", elem := .char, units := Array.replicate (startStride + 1) 0 })
    (by simp [Linked.strs, LOf, strUnit])).1
  simp only [Array.size_replicate] at this
  revert this; decide

end TrackerTheorems.Top.StartupClassTest
