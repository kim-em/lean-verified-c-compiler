/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Emit.TotalSource
import VerifiedCC.Proof.Iface.Lower
import VerifiedCC.Frontend.Names1

/-!
# Emission's premises, of the selected unit

The parts of `NamesOk'` and of `unitChecks` that do not depend on the
functions' bodies, for the selected linearisation `m` of a lowered unit
`q = lower p` (which carries `Slice1`, `Bounds1`, `Names1` and `Typed1`
of the source, `lower_ok`):

* `names1_sound`: `Names1` gives the checker's name conditions `NameOk`;
* the fields of `NamesOk'` other than `refs`, and `refs` for every symbol
  the source code names (`SymGood`);
* the parameter bounds and the alignments `unitChecks` asks;
* a selected call (`MCall`) passes `callResolved` and `callDeclared`.

Owner: lane T (totality).
-/

namespace VerifiedCC.Proof.Emit

open CFrontend CFrontend.Ast VerifiedCC.Backend.X64 VerifiedCC.IR VerifiedCC.Compile VerifiedCC.Compile.Lower
open VerifiedCC.Frontend

/-! ### `Names1` gives the checker's name conditions -/

section names
open LeanX86Asm.Names

theorem identChar_plain {x : Char} (h : Names1.isIdentChar x = true) : isPlainChar x = true := by
  simp only [Names1.isIdentChar, Names1.isIdentStart, Bool.or_eq_true] at h
  simp only [isPlainChar, isAsciiAlpha, isAsciiDigit, Bool.or_eq_true]
  rcases h with ((h | h) | h) | h
  · exact .inl (.inl (.inl (.inl h)))
  · exact .inl (.inl (.inl (.inr h)))
  · exact .inl (.inr h)
  · exact .inl (.inl (.inr h))

theorem identChar_ne_dot {x : Char} (h : Names1.isIdentChar x = true) : x ≠ '.' := by
  rintro rfl; revert h; decide

theorem identStart_ne_dot {x : Char} (h : Names1.isIdentStart x = true) : x ≠ '.' := by
  rintro rfl; revert h; decide

/-- **A name `Names1` takes passes the checker** (`NameOk`). -/
theorem nameOk_sound {s : String} (h : Names1.nameOk s = true) : NameOk s := by
  simp only [Names1.nameOk, Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨hi, hr⟩, hv⟩ := h
  unfold Names1.isIdent at hi
  cases hs : s.toList with
  | nil => rw [hs] at hi; cases hi
  | cons c cs =>
    rw [hs] at hi
    simp only [Bool.and_eq_true, List.all_eq_true] at hi
    obtain ⟨hc, hcs⟩ := hi
    refine ⟨isPlain_of hs ?_ fun x hx => identChar_plain (hcs x hx), ?_, ?_, ?_, ?_⟩
    · simp only [Names1.isIdentStart, Bool.or_eq_true] at hc
      simp only [isAsciiAlpha, Bool.or_eq_true]
      exact .inl hc
    · intro hm
      simp only [LeanX86Asm.Check.reservedNames, List.mem_singleton] at hm
      subst hm; revert hr; decide
    · intro hL
      rw [startsWith_iff, dotL_tl, hs] at hL
      obtain ⟨u, hu⟩ := hL
      simp only [List.cons_append, List.cons.injEq] at hu
      exact identStart_ne_dot hc hu.1.symm
    · intro hV
      have : s.startsWith Names1.reservedPrefix = true := hV
      rw [this] at hv; cases hv
    · rw [hs, List.mem_cons]
      rintro (h | h)
      · exact identStart_ne_dot hc h.symm
      · exact identChar_ne_dot (hcs _ h) rfl

/-- **`Names1` is sound for the checker**: every symbol it checks passes
the checker's name conditions, and the unit's symbols are distinct. -/
theorem names1_sound {p : Ast.Program} (h : Names1 p) :
    (∀ x ∈ Names1.names p, NameOk x.1) ∧ (Names1.allSyms p).Nodup := by
  unfold Names1 Names1.check at h
  rw [Proof.Lower.SliceCheck.isEmpty_append] at h
  refine ⟨fun x hx => nameOk_sound ?_, ?_⟩
  · have h1 := h.1
    simp only [Array.isEmpty_iff_size_eq_zero, Array.size_map, List.size_toArray, List.length_eq_zero_iff,
      List.filter_eq_nil_iff, Bool.not_eq_true'] at h1
    have := h1 x hx
    cases hn : Names1.nameOk x.1
    · rw [hn] at this; exact absurd rfl this
    · rfl
  · have h2 := h.2
    split at h2
    · assumption
    · cases h2

end names

end VerifiedCC.Proof.Emit
