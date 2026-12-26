/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Cells.MainBody
import TrackerTheorems.Cells.Sum
import VerifiedCCLogic.Arrays

/-!
# Facts of `main`'s body

`main`'s local `i`, its block `b` in the activation `mA u b`. The values
of `main`'s pure expressions from `i`'s cell (`pv_*`), and the
locations and pointers of its member accesses to the pool (`loc_*`,
`ptrVal_*`): `pool + e` and `&pool[e]` are `16 * e` bytes into the
pool's block (its cells are 16 bytes, C17 6.5.2.1p2, 6.5.6p8), within it
or one past its end for `0 ≤ e ≤ 64`; a cell, read or selected, needs
`0 ≤ e < 64` (6.5.3.2p3, 6.5.6p8), as the member lemmas ask, and
`loc_cellE` computes only the model's location: at `e = 64` it is the
offset 1024, where C has no object `pool[64]` (`&pool[64]` is still
valid, evaluated as `pool + 64` without applying the implied
indirection, 6.5.3.2p3, but an access or member selection through it
is not, 6.5.6p8, 6.5.2.3p3).
The decay of `pool` checks its extent, 1024 bytes at the alignment 8 of
`struct cell`, against the block (`decayExtent_pool`), which takes the
unit to be `program` (`L.prog u = program`).
-/

namespace TrackerTheorems.Cells

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast

/-! ### The local and the activation -/

/-- `main`'s local `i`. -/
def mLV : LocalVar := ((Act.start 0 mainDecl mainBody).localVar "i").get!

/-- `main`'s activation, `i` in the block `b`. -/
abbrev mA (u : Nat) (b : BlockId) : Act := bindFrom (Act.start u mainDecl mainBody) ["i"] b

/-- Its context. -/
abbrev mX (L : Linked) (u : Nat) (b : BlockId) : Ctx := ⟨L, mA u b⟩

section
variable {L : Linked} {u : Nat} {b : BlockId}

theorem mLV_eq (u : Nat) : (Act.start u mainDecl mainBody).localVar "i" = some mLV := by rfl

theorem mA_localVar (u : Nat) (b : BlockId) : (mA u b).localVar "i" = some mLV := by rfl

theorem mLV_type : mLV.type = tI := by rfl

theorem mLV_int (hT : L.target = Target.x86_64_linux) : IntVar L.target mLV 4 true := by
  rw [hT]; exact IntVar.x86 rfl rfl (by simp [x86Ints])

theorem mA_i (u : Nat) (b : BlockId) : (mA u b).locals "i" = some b :=
  bindFrom_locals (xs := ["i"]) b 0 (by decide) (by decide)

theorem mA_unit (u : Nat) (b : BlockId) : (mA u b).unit = u := rfl

theorem mA_fn (u : Nat) (b : BlockId) : (mA u b).fn = mainDecl := rfl

theorem declVol_mA : declVol (mX L u b) (.local "i") = false := by rfl

theorem refBlock_global_m {s : String} {b' : BlockId} (h : L.resolve u s = some b') :
    refBlock (mX L u b) (.global s none) = some b' := h

/-- The blocks `main`'s variables name: its local's and the globals'. -/
theorem refBlock_mA {x : VarRef} {b' : BlockId} (h : refBlock (mX L u b) x = some b') :
    b' = b ∨ ∃ s, L.resolve u s = some b' := by
  match x with
  | .local y =>
    simp only [refBlock] at h
    by_cases hi : y = "i"
    · subst hi; rw [mA_i] at h; cases h; exact .inl rfl
    rw [bindFrom_locals_not _ (by simp [hi])] at h
    simp [Act.start] at h
  | .global s none => exact .inr ⟨s, h⟩
  | .global _ (some _) => simp [refBlock] at h
end

/-! ### Values of `i` -/

section
variable {L : Linked} {u : Nat} {b : BlockId} {M : Mem} (hT : L.target = Target.x86_64_linux)
include hT

theorem pv_rdI {x : Int} (hc : cellVal M b 4 true 4 = some x) (l₁ l₂ : SrcPos) :
    pureVal (mX L u b) M (rdI l₁ l₂) = some x := by
  simp only [pureVal]
  rw [readVal_eq rfl declVol_mA (show refBlock (mX L u b) (.local "i") = some b from mA_i u b) (access_tI' hT), hc]

omit hT in
/-- `N - 1`. -/
theorem pv_n1E (l : List SrcPos) : pureVal (mX L u b) M (n1E l) = some 63 := by
  simp (config := { decide := true }) [pureVal, intTy, arithIntOf, intArith, Ast.Expr.ty, QualType.ty,
    QualType.quals]

variable {x : Int} (hc : cellVal M b 4 true 4 = some x)
include hc

/-- `i < N - 1`. -/
theorem pv_cond1 (l ln : List SrcPos) :
    pureVal (mX L u b) M (cond1 l ln) = some (if x < 63 then 1 else 0) := by
  rw [pureVal, pv_rdI hT hc, pv_n1E]
  simp (config := { decide := true }) [cmpNum, cmpIsInt, intTy, Ast.Expr.ty, QualType.ty, QualType.quals]

/-- `i < N`. -/
theorem pv_cond2 (l : List SrcPos) : pureVal (mX L u b) M (cond2 l) = some (if x < 64 then 1 else 0) := by
  rw [pureVal, pv_rdI hT hc]
  simp (config := { decide := true }) [cmpNum, cmpIsInt, intTy, Ast.Expr.ty, QualType.ty, QualType.quals, pureVal]

/-- `i + 1`, for `0 ≤ i < 63`. -/
theorem pv_i1E (h0 : 0 ≤ x) (h1 : x < 63) (l : List SrcPos) : pureVal (mX L u b) M (i1E l) = some (x + 1) := by
  rw [pureVal, pv_rdI hT hc]
  simp (config := { decide := true }) only [pureVal, intTy, arithIntOf, Ast.Expr.ty, QualType.ty, QualType.quals,
    ↓reduceIte]
  exact intArith_add_signed ⟨by omega, by omega⟩
end

/-! ### The pool's cells -/

section
variable {L : Linked} {u : Nat} {b bp : BlockId} {M : Mem} (hT : L.target = Target.x86_64_linux)
  (hpr : L.prog u = program) (hc : L.comps u = program.composites)
  (hr : refBlock (mX L u b) (.global "pool" none) = some bp) (hp : PoolBlock bp M)

include hT hpr in
/-- The extent the decay of `pool` checks: no bytes, at the
alignment 8 of `struct cell`. -/
theorem decayExtent_pool (l : SrcPos) :
    decayExtent L (mA u b) M (.mk (.var (.global "pool" none)) tArr .lvalue l) = (0, 8) := by
  rw [decayExtent_arrayVar rfl]
  simp only [mA_unit, hpr, hT]
  rfl

include hT hpr hr hp in
/-- **`pool`**, decayed: the start of its block. -/
theorem ptrVal_poolE (l₁ l₂ : SrcPos) : ptrVal (mX L u b) M (poolE l₁ l₂) = some (.blk bp 0 .whole) := by
  obtain ⟨blk, hb, hok⟩ := hp
  refine ptrVal_decay rfl hr hb ?_
  show DecayOK blk (decayExtent L (mA u b) M _).1 (decayExtent L (mA u b) M _).2
  rw [decayExtent_pool hT hpr]
  exact ⟨hok.alive, hok.isObject, by rw [hok.size]; decide, .inl (by rw [hok.align]; decide)⟩

variable {e : Expr} {j : Nat} (he : pureVal (mX L u b) M e = some (j : Int))
include hT hpr hr hp he

/-- **`pool + e`**, for `0 ≤ e ≤ 64`: `16 * e` bytes into the pool's block. -/
theorem ptrVal_poolAdd (hj : j ≤ 64) (l : List SrcPos) :
    ptrVal (mX L u b) M (.mk (.ptrAdd (poolE l[0]! l[1]!) e 16 false) tPC .rvalue l[2]!) =
      some (.blk bp (16 * j) .whole) := by
  have hp' := hp
  obtain ⟨blk, hb, hok⟩ := hp'
  have := ptrVal_ptrAdd (sz := 16) (pt := tPC) (cat := .rvalue) (l := l[2]!) (ptrVal_poolE hT hpr hr hp l[0]! l[1]!)
    he hb hok.alive hok.isObject (by omega) (by omega) (by rw [hok.size]; omega)
  rw [this]; congr 2; omega

/-- **`pool[e]`'s model location**, for `0 ≤ e ≤ 64`: `16 * e` bytes
into the block, an access through it still to be checked (a cell, and
an object C designates, only for `0 ≤ e < 64`; at `e = 64` the location
is one past the pool, which designates no cell and cannot be used for an
evaluated access or member selection, C17 6.5.3.2p3, 6.5.6p8). -/
theorem loc_cellE (hj : j ≤ 64) (l : List SrcPos) : locVal (mX L u b) M (cellE e l) = some (.blk bp (16 * j) .whole) := by
  rw [cellE, locVal_deref, ptrVal_poolAdd hT hpr hr hp he hj]

/-- **`&pool[e]`**, for `0 ≤ e ≤ 64`. -/
theorem ptrVal_addrE (hj : j ≤ 64) (l : List SrcPos) : ptrVal (mX L u b) M (addrE e l) = some (.blk bp (16 * j) .whole) := by
  rw [addrE, ptrVal_addrOf, loc_cellE hT hpr hr hp he hj]

include hc

/-- **`pool[e].is_link`'s location**, for `0 ≤ e < 64`. -/
theorem loc_isLinkE (hj : j < 64) (l : List SrcPos) :
    locVal (mX L u b) M (isLinkE e l) = some (.blk bp (16 * j) .whole) := by
  rw [locVal_member, loc_cellE hT hpr hr hp he (by omega)]
  exact memberPtr_isLink (a := mA u b) hc hp hj

theorem loc_vE (hj : j < 64) (l : List SrcPos) : locVal (mX L u b) M (vE e l) = some (.blk bp (16 * j + 8) .whole) := by
  rw [vE, locVal_member, loc_cellE hT hpr hr hp he (by omega)]
  exact memberPtr_v (a := mA u b) hc hp hj

/-- **`pool[e].v.next`'s location**, for `0 ≤ e < 64`. -/
theorem loc_nextE (hj : j < 64) (l : List SrcPos) :
    locVal (mX L u b) M (nextE e l) = some (.blk bp (16 * j + 8) .whole) := by
  rw [locVal_member, loc_vE hT hpr hc hr hp he hj]
  exact memberPtr_next (a := mA u b) hc hp hj

/-- **`pool[e].v.num`'s location**, for `0 ≤ e < 64`. -/
theorem loc_numE (hj : j < 64) (l : List SrcPos) :
    locVal (mX L u b) M (numE e l) = some (.blk bp (16 * j + 8) .whole) := by
  rw [locVal_member, loc_vE hT hpr hc hr hp he hj]
  exact memberPtr_num (a := mA u b) hc hp hj
end

section
variable {L : Linked} {u : Nat} {b : BlockId} (hu : L.units[u]? = some program)
include hu

theorem volFree_isLinkE (l₁ l₂ : SrcPos) (l : List SrcPos) :
    volFree (mX L u b) (isLinkE (rdI l₁ l₂) l) = true := by
  simp only [volFree, namedObj, ptrObj, constOff, pendAcc, mA_unit, hu, Linked.comps, subscriptObj, constVal]
  rfl

theorem volFree_nextE (l₁ l₂ : SrcPos) (l : List SrcPos) : volFree (mX L u b) (nextE (rdI l₁ l₂) l) = true := by
  simp only [volFree, namedObj, ptrObj, constOff, pendAcc, mA_unit, hu, Linked.comps, subscriptObj, constVal]
  rfl

theorem volFree_isLinkE63 (ln l : List SrcPos) : volFree (mX L u b) (isLinkE (n1E ln) l) = true := by
  simp only [volFree, namedObj, ptrObj, constOff, pendAcc, mA_unit, hu, Linked.comps, subscriptObj, constVal]
  rfl

theorem volFree_numE63 (ln l : List SrcPos) : volFree (mX L u b) (numE (n1E ln) l) = true := by
  simp only [volFree, namedObj, ptrObj, constOff, pendAcc, mA_unit, hu, Linked.comps, subscriptObj, constVal]
  rfl
end

end TrackerTheorems.Cells
