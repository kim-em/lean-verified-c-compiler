/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Heapsort.PrintBody
import TrackerTheorems.Logic.Params
import TrackerTheorems.Env

/-!
# Facts about `print_uint`'s definition

Its parameter, its activation and its entry memory, and the x86-64
layout of `int`, `unsigned int` and `unsigned long`.
-/

namespace TrackerTheorems.Heapsort

open VerifiedCC VerifiedCC.C VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast

/-- `print_uint`'s parameter `v`. -/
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

/-- `print_uint`'s activation, its parameter in the block `b`. -/
abbrev puAct (u : Nat) (b : BlockId) : Act := (Act.start u puDecl puBody).bind "v" b

/-- The memory at `print_uint`'s entry from `m`: its parameter allocated
and holding the bytes of `v` (which read back as `v` for `v` an
`unsigned long`, `pu_cell`). -/
abbrev puEntry (L : Linked) (u : Nat) (m : Mem) (v : Int) : Mem :=
  storeMem (paramAlloc L (Act.start u puDecl puBody) m puParam 8).1 m.next 8 v

section
variable {L : Linked} (hT : L.target = Target.x86_64_linux)
include hT

theorem access_int {es : Array LeanCFrontend.Ast.EnumInfo} : accessOf L.target es tInt = some (.int 4 true, 4) := by rw [hT]; rfl
theorem size_int {es : Array LeanCFrontend.Ast.EnumInfo} : C.sizeOf L.target es (.int .int) = some 4 := by rw [hT]; rfl
theorem signed_int : L.target.isSigned .int = true := by rw [hT]; rfl
theorem width_int : L.target.intWidth .int = 32 := by rw [hT]; rfl
theorem volRanges_int {es : Array LeanCFrontend.Ast.EnumInfo} (cs : Array Composite) : volRanges L.target cs es 4 tInt = [] := by rw [hT]; rfl
theorem access_uint {es : Array LeanCFrontend.Ast.EnumInfo} : accessOf L.target es tUInt = some (.int 4 false, 4) := by rw [hT]; rfl
theorem size_uint {es : Array LeanCFrontend.Ast.EnumInfo} : C.sizeOf L.target es (.int .uint) = some 4 := by rw [hT]; rfl
theorem signed_uint : L.target.isSigned .uint = false := by rw [hT]; rfl
theorem width_uint : L.target.intWidth .uint = 32 := by rw [hT]; rfl

theorem convInt_int {x : Int} (h0 : -2 ^ 31 ≤ x) (h1 : x < 2 ^ 31) : convInt L.target .int x = x :=
  convInt_signed (by decide) (signed_int hT) (by rw [width_int hT]; decide) (by rw [width_int hT]; simpa using h0)
    (by rw [width_int hT]; simpa using h1)

theorem convInt_uint {x : Int} (h0 : 0 ≤ x) (h1 : x < 2 ^ 32) : convInt L.target .uint x = x :=
  convInt_unsigned (by decide) (signed_uint hT) h0 (by rw [width_uint hT]; exact h1)
end

theorem intTy_tInt : intTy tInt = true := rfl
theorem intTy_tUInt : intTy tUInt = true := rfl
theorem intTy_tULong : intTy tULong = true := rfl

/-! ### The x86-64 layout of `unsigned long` -/

section
variable {L : Linked} {u : Nat} {m : Mem} (hT : L.target = Target.x86_64_linux)
include hT

theorem access_ulong {es : Array LeanCFrontend.Ast.EnumInfo} : accessOf L.target es tULong = some (.int 8 false, 8) := by rw [hT]; rfl
theorem size_ulong {es : Array LeanCFrontend.Ast.EnumInfo} : C.sizeOf L.target es (.int .ulong) = some 8 := by rw [hT]; rfl
theorem signed_ulong : L.target.isSigned .ulong = false := by rw [hT]; rfl
theorem width_ulong : L.target.intWidth .ulong = 64 := by rw [hT]; rfl
theorem volRanges_ulong {es : Array LeanCFrontend.Ast.EnumInfo} (cs : Array Composite) : volRanges L.target cs es 8 tULong = [] := by rw [hT]; rfl
theorem scalar_int {es : Array LeanCFrontend.Ast.EnumInfo} : scalarSize L.target es (.int .int) = some 4 := by rw [hT]; rfl

theorem convInt_ulong {x : Int} (h0 : 0 ≤ x) (h1 : x < 2 ^ 64) : convInt L.target .ulong x = x :=
  convInt_unsigned (by decide) (signed_ulong hT) h0 (by rw [width_ulong hT]; exact h1)

theorem pu_cellAt : CellAt (paramAlloc L (Act.start u puDecl puBody) m puParam 8).1 m.next 8 8 := by
  simp only [paramAlloc, puParam_type, puParam_align, volRanges_ulong hT]
  exact cellAt_alloc (by decide) (by decide) (by decide) (by decide) (tyVolFree_declared rfl rfl) (tyConstFree_declared rfl rfl)

theorem pu_cell {v : Int} (h0 : 0 ≤ v) (h1 : v < 2 ^ 64) :
    cellVal (puEntry L u m v) m.next 8 false 8 = some v := by
  rw [puEntry, cellVal_storeMem' (pu_cellAt hT)]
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
    (pu_entryVal hT h0 h1) (pu_cellAt hT) hpl
  rwa [puParam_name] at this

theorem bindParams_pu_inv {v : Int} {a' : Act} {m'' : Mem} {bs : List BlockId} (h0 : 0 ≤ v)
    (h1 : v < 2 ^ 64) (h : BindParams L (Act.start u puDecl puBody) m puBody.params.toList [.int v] a' m'' bs) :
    bs = [m.next] ∧ a' = puAct u m.next ∧ m'' = puEntry L u m v := by
  rw [puBody_params] at h
  obtain ⟨rfl, rfl, rfl⟩ := bindParams_one h (by rw [puParam_type]; exact size_ulong hT)
    (by rw [puParam_type]; exact access_ulong hT) (pu_entryVal hT h0 h1) (pu_cellAt hT)
  exact ⟨rfl, by rw [puParam_name], rfl⟩
end

end TrackerTheorems.Heapsort
