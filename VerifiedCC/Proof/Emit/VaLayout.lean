/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.IR.Cfg.Flat

/-!
# Where the variadic layout places the trailing arguments

`Cfg.avaLayout`, from the cursors past the named parameters
(`IR.fvaFix` from `(0, vaGpEnd, 0)`), places each trailing argument
where a caller passing every argument the register way puts it: the
`k`-th INTEGER argument of the whole call in the register save area at
`8 k` while `k < 6` and in the overflow area at `8 (k - 6)` after, the
`j`-th SSE one at `48 + 16 j` (at most eight SSE arguments in all,
`maxSse`). `avaLayout_eq` gives the places by counting (`vaPlaces`), and
`fvaFix_eq` the cursors past the named parameters.
-/

namespace VerifiedCC.Proof.Emit

open VerifiedCC.IR VerifiedCC.IR.Cfg

/-- An ABI value of class SSE. -/
def isSseV : C.AbiVal → Bool
  | .sse .. => true
  | _ => false

theorem abiVaClass_eq (v : C.AbiVal) : abiVaClass v = if isSseV v then .sse else .int 1 := by
  cases v <;> rfl

/-- The place of an argument of class SSE (`b`) or INTEGER, with `k`
INTEGER and `j` SSE arguments before it in the call. -/
def vaPlace (k j : Nat) (b : Bool) : C.VaPlace :=
  if b then .reg (48 + 16 * j) else if k < 6 then .reg (8 * k) else .ovf (8 * (k - 6))

/-- The places and bytes of arguments `vs`, after `k` INTEGER and `j` SSE
ones. -/
def vaPlaces : Nat → Nat → List C.AbiVal → List (C.VaPlace × List (BitVec 8))
  | _, _, [] => []
  | k, j, v :: vs =>
    (vaPlace k j (isSseV v), abiVaBytes v) ::
      if isSseV v then vaPlaces k (j + 1) vs else vaPlaces (k + 1) j vs

theorem avaLayout_eq : ∀ (vs : List C.AbiVal) (k j : Nat), j + vs.countP isSseV ≤ 8 →
    avaLayout (8 * min k 6) (48 + 16 * j) (8 * (k - 6)) vs =
      (vaPlaces k j vs, 8 * (k + vs.countP (fun v => !isSseV v) - 6))
  | [], k, j, _ => by simp [avaLayout, vaPlaces]
  | v :: vs, k, j, h => by
    simp only [List.countP_cons] at h
    simp only [avaLayout, vaPlaces, abiVaClass_eq]
    cases hv : isSseV v
    · simp only [hv, Bool.false_eq_true, ite_false, Bool.not_false, List.countP_cons, ite_true] at h ⊢
      have ih := avaLayout_eq vs (k + 1) j (by simpa using h)
      unfold C.vaNext
      by_cases hk : k < 6
      · have e1 : 8 * min k 6 + 8 * 1 ≤ C.vaGpEnd := by unfold C.vaGpEnd; omega
        simp only [e1, ite_true]
        rw [show 8 * min k 6 + 8 * 1 = 8 * min (k + 1) 6 by omega, show 8 * (k - 6) = 8 * (k + 1 - 6) by omega, ih]
        simp [vaPlace, hk]; omega
      · have e1 : ¬ 8 * min k 6 + 8 * 1 ≤ C.vaGpEnd := by unfold C.vaGpEnd; omega
        simp only [e1, ite_false, show (1 : Nat) ≠ 2 by decide]
        rw [show 8 * min k 6 = 8 * min (k + 1) 6 by omega, show 8 * (k - 6) + 8 * 1 = 8 * (k + 1 - 6) by omega, ih]
        simp [vaPlace, hk]; omega
    · simp only [hv, ite_true, List.countP_cons, Bool.not_true, Bool.false_eq_true, ite_false] at h ⊢
      have ih := avaLayout_eq vs k (j + 1) (by omega)
      unfold C.vaNext
      have e1 : 48 + 16 * j + 16 ≤ C.vaFpEnd := by unfold C.vaFpEnd C.vaRegSaveSize; omega
      simp only [e1, ite_true]
      rw [show 48 + 16 * j + 16 = 48 + 16 * (j + 1) by omega, ih]
      simp [vaPlace]

theorem vaPlaces_length : ∀ (k j : Nat) (vs : List C.AbiVal), (vaPlaces k j vs).length = vs.length
  | _, _, [] => rfl
  | k, j, v :: vs => by
    simp only [vaPlaces, List.length_cons]
    split <;> rw [vaPlaces_length]

/-- **The place of the `i`-th argument**: `vaPlace` with the INTEGER and
SSE arguments before it counted. -/
theorem vaPlaces_getElem? : ∀ (k j : Nat) (vs : List C.AbiVal) (i : Nat) (v : C.AbiVal), vs[i]? = some v →
    (vaPlaces k j vs)[i]? = some (vaPlace (k + (vs.take i).countP (fun v => !isSseV v))
      (j + (vs.take i).countP isSseV) (isSseV v), abiVaBytes v)
  | _, _, [], _, _, h => by simp at h
  | k, j, w :: vs, 0, v, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h; subst h
    simp [vaPlaces]
  | k, j, w :: vs, i + 1, v, h => by
    simp only [List.getElem?_cons_succ] at h
    simp only [vaPlaces, List.getElem?_cons_succ, List.take_succ_cons, List.countP_cons]
    cases hw : isSseV w
    · simp only [Bool.false_eq_true, ite_false, Bool.not_false, ite_true]
      rw [vaPlaces_getElem? (k + 1) j vs i v h]
      simp only [Nat.add_assoc, Nat.add_comm 1, Nat.add_zero]
    · simp only [ite_true, Bool.not_true, Bool.false_eq_true, ite_false]
      rw [vaPlaces_getElem? k (j + 1) vs i v h]
      simp only [Nat.add_assoc, Nat.add_comm 1, Nat.add_zero]

/-- The cursors past parameters of types `ts`, after `k` INTEGER and `j`
SSE ones (at most eight SSE ones in all). -/
theorem fvaFix_eq : ∀ (ts : List Sty) (k j : Nat), j + ts.countP Sty.isFlt ≤ 8 →
    fvaFix (8 * min k 6) (48 + 16 * j) (8 * (k - 6)) ts =
      (8 * min (k + ts.countP (fun t => !t.isFlt)) 6, 48 + 16 * (j + ts.countP Sty.isFlt),
        8 * (k + ts.countP (fun t => !t.isFlt) - 6))
  | [], k, j, _ => by simp [fvaFix]
  | t :: ts, k, j, h => by
    simp only [List.countP_cons] at h
    simp only [fvaFix, vaClassOfSty]
    cases ht : t.isFlt
    · simp only [ht, Bool.false_eq_true, ite_false, Bool.not_false, List.countP_cons, ite_true] at h ⊢
      have ih := fvaFix_eq ts (k + 1) j (by simpa using h)
      unfold C.vaNext
      by_cases hk : k < 6
      · have e1 : 8 * min k 6 + 8 * 1 ≤ C.vaGpEnd := by unfold C.vaGpEnd; omega
        simp only [e1, ite_true]
        rw [show 8 * min k 6 + 8 * 1 = 8 * min (k + 1) 6 by omega, show 8 * (k - 6) = 8 * (k + 1 - 6) by omega, ih]
        simp only [Prod.mk.injEq]; omega
      · have e1 : ¬ 8 * min k 6 + 8 * 1 ≤ C.vaGpEnd := by unfold C.vaGpEnd; omega
        simp only [e1, ite_false, show (1 : Nat) ≠ 2 by decide]
        rw [show 8 * min k 6 = 8 * min (k + 1) 6 by omega, show 8 * (k - 6) + 8 * 1 = 8 * (k + 1 - 6) by omega, ih]
        simp only [Prod.mk.injEq]; omega
    · simp only [ht, ite_true, List.countP_cons, Bool.not_true, Bool.false_eq_true, ite_false] at h ⊢
      have ih := fvaFix_eq ts k (j + 1) (by omega)
      unfold C.vaNext
      have e1 : 48 + 16 * j + 16 ≤ C.vaFpEnd := by unfold C.vaFpEnd C.vaRegSaveSize; omega
      simp only [e1, ite_true]
      rw [show 48 + 16 * j + 16 = 48 + 16 * (j + 1) by omega, ih]
      simp only [Prod.mk.injEq]; omega

/-- The cursors past the named parameters, from `(0, vaGpEnd, 0)`. -/
theorem fvaFix_zero (ts : List Sty) (h : ts.countP Sty.isFlt ≤ 8) :
    fvaFix 0 C.vaGpEnd 0 ts = (8 * min (ts.countP (fun t => !t.isFlt)) 6, 48 + 16 * ts.countP Sty.isFlt,
      8 * (ts.countP (fun t => !t.isFlt) - 6)) := by
  have := fvaFix_eq ts 0 0 (by omega)
  simp only [Nat.zero_min, Nat.mul_zero, Nat.add_zero, Nat.zero_sub, Nat.zero_add] at this
  exact this

end VerifiedCC.Proof.Emit
