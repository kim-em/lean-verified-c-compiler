/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Fib.PBody
import TrackerTheorems.Fib.Facts
import TrackerTheorems.Env

/-!
# Facts about `print_ulong`'s definition

Its parameter, its activation and its entry memory, the x86-64 layout of
`unsigned long`, and the decimal digits it passes to `putchar` (`digits`,
the characters it attempts, whatever the calls return).
-/

namespace TrackerTheorems.Fib

open VerifiedCC VerifiedCC.C VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast

/-- `print_ulong`'s parameter `v`. -/
def puParam : Param := puBody.params[0]!

theorem puBody_params : puBody.params.toList = [puParam] := by rfl

theorem puParam_name : puParam.var.name = "v" := by rfl
theorem puParam_type : puParam.var.type = tULong := by rfl
theorem puParam_incoming : puParam.incoming = tULong := by rfl
theorem puParam_align : puParam.var.align = 8 := by rfl

theorem puDecl_variadic : puDecl.type.variadic = false := by rfl
theorem puBody_hasVolParam : hasVolParam puBody = false := by rfl
theorem puDecl_noreturn (L : Linked) : ¬ L.NoreturnFn puDecl := by
  intro h; rcases h with h | ⟨h, -⟩ <;> simp [show puDecl.noreturn = false by rfl, show puDecl.linkage = .internal by rfl] at h

/-- `print_ulong`'s activation, its parameter in the block `b`. -/
abbrev puAct (u : Nat) (b : BlockId) : Act := (Act.start u puDecl puBody).bind "v" b

/-- The memory at `print_ulong`'s entry from `m`: its parameter allocated
and holding the bytes of `v` (which read back as `v` for `v` an
`unsigned long`, `pu_cell`). -/
abbrev puEntry (L : Linked) (u : Nat) (m : Mem) (v : Int) : Mem :=
  storeMem (paramAlloc L (Act.start u puDecl puBody) m puParam 8).1 m.next 8 v

/-! ### The x86-64 layout -/

section
variable {L : Linked} {u : Nat} {m : Mem} (hT : L.target = Target.x86_64_linux)
include hT

theorem access_ulong {es : Array LeanCFrontend.Ast.EnumInfo} : accessOf L.target es tULong = some (.int 8 false, 8) := by rw [hT]; rfl
theorem size_ulong {es : Array LeanCFrontend.Ast.EnumInfo} : C.sizeOf L.target es (.int .ulong) = some 8 := by rw [hT]; rfl
theorem signed_ulong : L.target.isSigned .ulong = false := by rw [hT]; rfl
theorem width_ulong : L.target.intWidth .ulong = 64 := by rw [hT]; rfl
theorem scalar_int {es : Array LeanCFrontend.Ast.EnumInfo} : scalarSize L.target es (.int .int) = some 4 := by rw [hT]; rfl

theorem convInt_ulong {x : Int} (h0 : 0 ≤ x) (h1 : x < 2 ^ 64) : convInt L.target .ulong x = x :=
  convInt_unsigned (by decide) (signed_ulong hT) h0 (by rw [width_ulong hT]; exact h1)

omit hT in
theorem pu_cellAt : CellAt (paramAlloc L (Act.start u puDecl puBody) m puParam 8).1 m.next 8 8 := by
  simp only [paramAlloc, puParam_type, puParam_align]
  exact cellAt_alloc (by decide) (by decide) (by decide) (by decide) (tyVolFree_declared rfl rfl) (tyConstFree_declared rfl rfl)

omit hT in
theorem pu_cell {v : Int} (h0 : 0 ≤ v) (h1 : v < 2 ^ 64) :
    cellVal (puEntry L u m v) m.next 8 false 8 = some v := by
  rw [puEntry, cellVal_storeMem' pu_cellAt]
  simp [wrapInt]
  omega

theorem pu_entryVal {es : Array EnumInfo} {v : Int} (h0 : 0 ≤ v) (h1 : v < 2 ^ 64) :
    entryVal L.target es puParam.incoming.ty puParam.var.type.ty (.int v) = .int v := by
  rw [puParam_incoming, puParam_type]
  show Val.int (convInt L.target .ulong v) = _
  rw [convInt_ulong hT h0 h1]

theorem bindParams_pu {v : Int} (h0 : 0 ≤ v) (h1 : v < 2 ^ 64)
    (hpl : ∃ pl, Mem.Consistent (paramAlloc L (Act.start u puDecl puBody) m puParam 8).1 pl) :
    BindParams L (Act.start u puDecl puBody) m puBody.params.toList [.int v] (puAct u m.next) (puEntry L u m v)
      [m.next] := by
  rw [puBody_params]
  have := bindParams_one_exists (by rw [puParam_type]; exact size_ulong hT) (by rw [puParam_type]; exact access_ulong hT)
    (pu_entryVal hT h0 h1) pu_cellAt hpl
  rwa [puParam_name] at this

theorem bindParams_pu_inv {v : Int} {a' : Act} {m'' : Mem} {bs : List BlockId} (h0 : 0 ≤ v)
    (h1 : v < 2 ^ 64) (h : BindParams L (Act.start u puDecl puBody) m puBody.params.toList [.int v] a' m'' bs) :
    bs = [m.next] ∧ a' = puAct u m.next ∧ m'' = puEntry L u m v := by
  rw [puBody_params] at h
  obtain ⟨rfl, rfl, rfl⟩ := bindParams_one h (by rw [puParam_type]; exact size_ulong hT)
    (by rw [puParam_type]; exact access_ulong hT) (pu_entryVal hT h0 h1) pu_cellAt
  exact ⟨rfl, by rw [puParam_name], rfl⟩
end

/-! ### Digits -/

/-- The decimal digits of `v`. -/
def digits (v : Nat) : List Char := (toString v).toList

theorem digits_eq (v : Nat) : digits v = Nat.toDigits 10 v := by
  simp [digits, toString, Nat.toList_repr]

theorem digits_lt {v : Nat} (h : v < 10) : digits v = [v.digitChar] := by
  rw [digits_eq, Nat.toDigits_of_lt_base h]

theorem digits_ge {v : Nat} (h : 10 ≤ v) : digits v = digits (v / 10) ++ [(v % 10).digitChar] := by
  rw [digits_eq, digits_eq, Nat.toDigits_of_base_le (by decide) h]

theorem charArg_digit {d : Nat} (h : d < 10) : Common.charArg d.digitChar = BitVec.ofInt 32 (48 + d) := by
  rw [Common.charArg, Nat.toNat_digitChar_of_lt_ten h]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat, BitVec.toNat_ofInt]
  omega

end TrackerTheorems.Fib
