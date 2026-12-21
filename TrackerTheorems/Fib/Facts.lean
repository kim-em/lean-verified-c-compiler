/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Fib.Body
import TrackerTheorems.Fib.Spec
import TrackerTheorems.Fib.Model
import TrackerTheorems.Logic.FnDecay

/-!
# Facts about `fib`'s definition

Its parameter, its type, its activation and its entry memory, the
x86-64 layout of `int` and `long`, and a bound on the Fibonacci numbers.
-/

namespace TrackerTheorems.Fib

open VerifiedCC VerifiedCC.C VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast

/-- `fib`'s parameter `n`. -/
def fibParam : Param := fibBody.params[0]!

theorem fibBody_params : fibBody.params.toList = [fibParam] := by rfl

theorem fibParam_name : fibParam.var.name = "n" := by rfl
theorem fibParam_type : fibParam.var.type = tInt := by rfl
theorem fibParam_incoming : fibParam.incoming = tInt := by rfl
theorem fibParam_align : fibParam.var.align = 4 := by rfl

theorem fibE_shape' : ∃ (fnT pT : QualType) (l : List SrcPos) (l₁ l₂ : List SrcPos),
    fibE = .mk (.cond
      (.mk (.cmp .lt (.signed 32) (lvN l[0]! l[1]!) (.mk (.intConst 2) tInt .rvalue l[2]!) false) tInt .rvalue l[3]!)
      (.mk (.conv .usualArith (lvN l[4]! l[5]!) false false []) tLong .rvalue l[6]!)
      (.mk (.arith .add (.signed 64) (callFib fnT pT fibDecl.type 1 l₁) (callFib fnT pT fibDecl.type 2 l₂) false)
        tLong .rvalue l[7]!))
      tLong .rvalue l[8]! :=
  ⟨_, _, [_, _, _, _, _, _, _, _, _], [_, _, _, _, _, _, _], [_, _, _, _, _, _, _], rfl⟩

theorem fibDecl_variadic : fibDecl.type.variadic = false := by rfl
theorem fibBody_hasVolParam : hasVolParam fibBody = false := by rfl
theorem fibDecl_noreturn (L : Linked) : ¬ L.NoreturnFn fibDecl := by
  intro h; rcases h with h | ⟨h, -⟩ <;> simp [show fibDecl.noreturn = false by rfl, show fibDecl.linkage = .internal by rfl] at h

/-- `fib`'s activation, its parameter in the block `b`. -/
abbrev actOf (u : Nat) (b : BlockId) : Act := (Act.start u fibDecl fibBody).bind "n" b

/-- The memory at `fib`'s entry from `m`: its parameter allocated and
holding the bytes of `v` (which read back as `v` for `v` an `int`,
`entry_cell`). -/
abbrev entryMem (L : Linked) (u : Nat) (m : Mem) (v : Int) : Mem :=
  storeMem (paramAlloc L (Act.start u fibDecl fibBody) m fibParam 4).1 m.next 4 v

/-! ### The x86-64 layout -/

section
variable {L : Linked} (hT : L.target = Target.x86_64_linux)
include hT

theorem access_int : accessOf L.target tInt = some (.int 4 true, 4) := by rw [hT]; rfl
theorem size_int : C.sizeOf L.target (.int .int) = some 4 := by rw [hT]; rfl
theorem signed_int : L.target.isSigned .int = true := by rw [hT]; rfl
theorem signed_long : L.target.isSigned .long = true := by rw [hT]; rfl
theorem width_int : L.target.intWidth .int = 32 := by rw [hT]; rfl
theorem width_long : L.target.intWidth .long = 64 := by rw [hT]; rfl
theorem volRanges_int (cs : Array Composite) : volRanges L.target cs 4 tInt = [] := by rw [hT]; rfl

theorem convInt_int {x : Int} (h0 : -2 ^ 31 ≤ x) (h1 : x < 2 ^ 31) : convInt L.target .int x = x :=
  convInt_signed (by decide) (signed_int hT) (by rw [width_int hT]; decide) (by rw [width_int hT]; simpa using h0)
    (by rw [width_int hT]; simpa using h1)

theorem convInt_long {x : Int} (h0 : -2 ^ 63 ≤ x) (h1 : x < 2 ^ 63) : convInt L.target .long x = x :=
  convInt_signed (by decide) (signed_long hT) (by rw [width_long hT]; decide) (by rw [width_long hT]; simpa using h0)
    (by rw [width_long hT]; simpa using h1)
end

/-! ### A bound -/

theorem fib_le_pow : ∀ n, fib n ≤ 2 ^ n
  | 0 => by simp [fib]
  | 1 => by simp [fib]
  | n + 2 => by
    have h1 := fib_le_pow (n + 1); have h0 := fib_le_pow n
    simp only [fib, Nat.pow_succ] at *; omega

theorem fib_lt (n : Nat) (hn : n < 63) : (fib n : Int) < 2 ^ 63 := by
  have h := fib_le_pow n
  have : 2 ^ n < 2 ^ 63 := Nat.pow_lt_pow_right (by decide) hn
  have : fib n < 2 ^ 63 := by omega
  exact_mod_cast this

theorem fib_add (n : Nat) (hn : 2 ≤ n) : fib (n - 1) + fib (n - 2) = fib n := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  simp [fib]

theorem fib_small (n : Nat) (hn : n < 2) : fib n = n := by
  match n, hn with
  | 0, _ => rfl
  | 1, _ => rfl

end TrackerTheorems.Fib
