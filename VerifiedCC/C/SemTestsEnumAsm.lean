/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.C.SemTestsEnumAccess
import VerifiedCC.C.SemTestsAsm
import VerifiedCC.C.SemTestsVolRMW

/-!
# `asm` operands and volatile read-modify-write of enumerated lvalues (docs/design/ENUMS.md, E2a)

Test depth deferred to E2a from E1b's review: `asm` memory operands
(`m`, `=m`, `+m`) of an aligned enumerated lvalue, each with its
compatible type's size and alignment from the unit's enum table; an
invalid lvalue (an incomplete enum, the wrong table, a dead object);
and a register-output control (an enumerated register output stays
refused: `asmOutType` has no enumerated case, although E2a gives the
type an access). Also `v++` and `--v` of a `volatile enum U v` as a
read-modify-write (`VolRMW.incDec` through `intKindIn`, `VolAbi.enum`).

The memory is `SemTestsAsm.mem` (`x`, block 0 at 16, and `y`, block 1
at 32, four bytes each) or `SemTestsVolatile.mem 8 seven` (`v` at
offset 4, address 20, holding 7); the unit is `SemTestsEnumConv.unitE`,
whose entry 0, `enum U`, is compatible with `unsigned int`.

* memory operands: `asm_enum_mem_out_ok`, `asm_enum_mem_out_enter` (`=m`),
  `asm_enum_mem_rw_enter` (`+m`), `asm_enum_mem_in_enter` (`m`);
* invalid lvalues: `asm_incomplete_enum_mem_refused`,
  `asm_enum_mem_other_table_refused`, `asm_enum_dead_mem_out_ub`;
* the register-output control: `asm_enum_reg_out_refused`,
  `asm_enum_reg_out_is_reg`;
* `VolRMW`: `vol_enum_postinc_events`, `vol_enum_predec_events`,
  `vol_incomplete_enum_no_rmw`.
-/

namespace VerifiedCC.C.SemTestsEnumAsm

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.C VerifiedCC.Sem
open VerifiedCC.C.SemTestsEnumConv (unitE LE)
open VerifiedCC.C.SemTestsEnumAccess (act0 qe eTy veTy uintTy decodeU7)
open VerifiedCC.C.SemTestsAsm (cM cR oR oM iM mkInfo outInfo memOutInfo mem_placed resolveX resolveY
  nc_reads disj_nil share_none outsDisj_le1)

abbrev T : Target := Target.x86_64_linux

/-- An lvalue of type `t` (`SemTestsAsm.lv`). -/
abbrev lv (t : QualType) : Ast.Expr := SemTestsAsm.lv t

/-- `asm ("" : "+m"(x))`. -/
def rwMemInfo : AsmInfo := mkInfo #[{ mode := .readWrite, constraint := cM }] #[]
/-- `asm ("" :: "m"(y))`. -/
def inMemInfo : AsmInfo := mkInfo #[] #[iM]

/-! ### Memory operands -/

/-- **An enumerated memory output is in the operand check's domain**:
`asm ("" : "=m"(x))` for `enum U x` has the size (4) and alignment of
`unsigned int` in the unit's table. -/
theorem asm_enum_mem_out_ok :
    AsmItemsOK T #[] unitE.enums (asmItems memOutInfo #[lv eTy] #[] [.loc (.blk 0 0 .whole) []]) := by
  intro it hit
  simp [asmItems, memOutInfo, mkInfo, oM] at hit
  subst hit
  exact ⟨fun h => absurd h (by vdecide), fun ⟨h, _⟩ => absurd h (by vdecide), fun _ => ⟨⟨4, rfl, by decide⟩, rfl⟩⟩

/-- **`asm ("" : "=m"(x))` for `enum U x` starts**: the block receives
`x`'s address (16) and a writable region of its four bytes, whose old
value is dead (a write-only output). -/
theorem asm_enum_mem_out_enter (log : List Event) (k : Cont) :
    ∃ m', Step LE .any log (.expr (.loc (.blk 0 0 .whole) []) (.asmOp memOutInfo #[lv eTy] #[] [none] 0) k act0 []
        SemTestsAsm.mem) (some (.asm memOutInfo [some (.mk 64 16)]))
      (.wait [.asm memOutInfo [some (.mk 64 16)] [] [⟨0, 0, 4, true, true⟩] [] k act0] m') :=
  ⟨_, .asmEnter (rs := [.loc (.blk 0 0 .whole) []]) (xs := [[]]) (ws := []) rfl rfl asm_enum_mem_out_ok .refl
    (mem_placed _ _)
    (.outMem (p := .blk 0 0 .whole) (fp := []) (n := 4) (al := 4) (b := 0) (off := 0) (base := 16) rfl rfl rfl rfl rfl
      resolveX rfl (by writable_bytes) (.mk (.known rfl rfl rfl) rfl) .nil)
    (nc_reads (by simp [asmFootprints, asmItems, memOutInfo, mkInfo, RExpr.touched])) disj_nil
    (share_none (by simp [asmMemory, memOutInfo, mkInfo])) trivial⟩

/-- **And `asm ("" : "+m"(x))`**: the region is writable and its value
live (a read-write output, `dead` false). -/
theorem asm_enum_mem_rw_enter (log : List Event) (k : Cont) :
    ∃ m', Step LE .any log (.expr (.loc (.blk 0 0 .whole) []) (.asmOp rwMemInfo #[lv eTy] #[] [none] 0) k act0 []
        SemTestsAsm.mem) (some (.asm rwMemInfo [some (.mk 64 16)]))
      (.wait [.asm rwMemInfo [some (.mk 64 16)] [] [⟨0, 0, 4, true, false⟩] [] k act0] m') :=
  ⟨_, .asmEnter (rs := [.loc (.blk 0 0 .whole) []]) (xs := [[]]) (ws := []) rfl rfl
    (fun it hit => by
      simp [asmItems, rwMemInfo, mkInfo] at hit; subst hit
      exact ⟨fun h => absurd h (by vdecide), fun ⟨h, _⟩ => absurd h (by vdecide), fun _ => ⟨⟨4, rfl, by decide⟩, rfl⟩⟩)
    .refl (mem_placed _ _)
    (.outMem (p := .blk 0 0 .whole) (fp := []) (n := 4) (al := 4) (b := 0) (off := 0) (base := 16) rfl rfl rfl rfl rfl
      resolveX rfl (by writable_bytes) (.mk (.known rfl rfl rfl) rfl) .nil)
    (nc_reads (by simp [asmFootprints, asmItems, rwMemInfo, mkInfo, RExpr.touched])) disj_nil
    (share_none (by simp [asmMemory, rwMemInfo, mkInfo])) trivial⟩

/-- **And `asm ("" :: "m"(y))` for `enum U y`**: `y`'s address (32) and
a read-only region of its four bytes. -/
theorem asm_enum_mem_in_enter (log : List Event) (k : Cont) :
    ∃ m', Step LE .any log (.expr (.loc (.blk 1 0 .whole) []) (.asmOp inMemInfo #[] #[lv eTy] [none] 0) k act0 []
        SemTestsAsm.mem) (some (.asm inMemInfo [some (.mk 64 32)]))
      (.wait [.asm inMemInfo [some (.mk 64 32)] [] [⟨1, 0, 4, false, false⟩] [] k act0] m') :=
  ⟨_, .asmEnter (rs := [.loc (.blk 1 0 .whole) []]) (xs := [[]]) (ws := []) rfl rfl
    (fun it hit => by
      simp [asmItems, inMemInfo, mkInfo] at hit; subst hit
      exact ⟨fun h => by simp [AsmItem.regOut] at h, fun ⟨_, h⟩ => by simp at h, fun _ => ⟨⟨4, rfl, by decide⟩, rfl⟩⟩)
    .refl (mem_placed _ _)
    (.inMem (p := .blk 1 0 .whole) (fp := []) (n := 4) (al := 4) (b := 1) (off := 0) (base := 32) rfl rfl rfl rfl resolveY
      (.mk (.known rfl rfl rfl) rfl) .nil)
    (nc_reads (by simp [asmFootprints, asmItems, inMemInfo, mkInfo, RExpr.touched])) disj_nil
    (share_none (by simp [asmMemory, inMemInfo, mkInfo])) trivial⟩

/-! ### Invalid lvalues -/

/-- **An incomplete enumerated memory operand is refused**: `enum F` has
no size (`objSize`), so the block has no meaning (stuck). -/
theorem asm_incomplete_enum_mem_refused :
    ¬ AsmItemsOK T #[] unitE.enums (asmItems memOutInfo #[lv (qe 3)] #[] [.loc (.blk 0 0 .whole) []]) := by
  intro h
  have := (h _ (List.mem_singleton_self _)).2.2 ⟨by vdecide, .inl rfl⟩
  obtain ⟨⟨n, hn, -⟩, -⟩ := this
  cases hn

/-- **The check reads the unit's table**: with another table (here the
empty one, which has no entry 0), `enum U`'s memory operand has no size
and is refused. -/
theorem asm_enum_mem_other_table_refused :
    ¬ AsmItemsOK T #[] #[] (asmItems memOutInfo #[lv eTy] #[] [.loc (.blk 0 0 .whole) []]) := by
  intro h
  have := (h _ (List.mem_singleton_self _)).2.2 ⟨by vdecide, .inl rfl⟩
  obtain ⟨⟨n, hn, -⟩, -⟩ := this
  cases hn

/-- **An enumerated memory output whose object is dead** (C11 6.2.4p2,
6.3.2.1p1: the lvalue designates no object) is undefined when the
block would start. -/
theorem asm_enum_dead_mem_out_ub (log : List Event) (k : Cont) (stk : List Frame) :
    Step LE .any log (.expr (.loc (.blk 0 0 .whole) []) (.asmOp memOutInfo #[lv eTy] #[] [none] 0) k act0 stk
      (SemTestsAsm.mem false)) none .wrong := by
  refine .asmUB (rs := [.loc (.blk 0 0 .whole) []]) rfl rfl asm_enum_mem_out_ok .refl (mem_placed _ _)
    (outsDisj_le1 (by decide)) ?_
  rintro ⟨m₁, args, vals, regs, ds, xs, ws, roots, m₂, ha, -⟩
  cases ha with
  | outW h => exact absurd h (by vdecide)
  | outRW h => exact absurd h (by vdecide)
  | outMem _ _ hres _ _ hr =>
    simp only [RExpr.loc.injEq] at hres; obtain ⟨rfl, rfl⟩ := hres
    cases hr with
    | blk hb hal => simp only [SemTestsAsm.mem, ↓reduceIte, Option.some.injEq] at hb; subst hb; simp [SemTestsAsm.blkAt] at hal
  | inVal h => exact absurd h (by decide)
  | inMem h => exact absurd h (by decide)

/-! ### The register-output control -/

/-- `asm ("" : "=r"(x))` for `enum U x` is a register output: a scalar
type of the unit's table, with a register constraint. -/
theorem asm_enum_reg_out_is_reg :
    ∀ it ∈ asmItems outInfo #[lv eTy] #[] [.loc (.blk 0 0 .whole) []], it.regOut T unitE.enums = true ∧
      (accessOf T unitE.enums it.ty).isSome = true := by
  intro it hit
  simp [asmItems, outInfo, mkInfo, oR] at hit
  subst hit
  exact ⟨rfl, rfl⟩

/-- **An enumerated register output stays refused**: E2a gives `enum U`
an access (`asm_enum_reg_out_is_reg`), but a register output's type must
be one the block's value is read back at (`asmOutType`), which has no
enumerated case, so the block has no meaning (stuck), as before E2a. -/
theorem asm_enum_reg_out_refused :
    ¬ AsmItemsOK T #[] unitE.enums (asmItems outInfo #[lv eTy] #[] [.loc (.blk 0 0 .whole) []]) := by
  intro h
  have := (h _ (List.mem_singleton_self _)).1 (by vdecide)
  exact absurd this.2.2 (by decide)

/-! ### `v++` and `--v` of a `volatile enum U v`

`SemTestsVolatile.mem 8 seven`: `v` at offset 4 of block 0 (revealed at
16), holding 7. -/

section

open VerifiedCC.C.SemTestsVolatile (seven resolve4 reveal16)
open VerifiedCC.C.SemTestsVolRMW (noClash_nil)

variable {P : LeanCFrontend.Ast.Program}

def incN (pre inc : Bool) (t : QualType := veTy) : ExprNode := .incDec pre inc (SemTestsVolatile.lv t) (.unsigned 32) uintTy false

def vinc (pre inc : Bool) (t : QualType := veTy) : RExpr := .op (incN pre inc t) (qe 0) [.loc (.blk 0 4 .whole) []]

def rd : Touch := ⟨false, 0, 4, 4, false, false, false, .plain⟩
def wr : Touch := ⟨true, 0, 4, 4, false, false, false, .plain⟩

/-- **`v++` of a volatile enumerated `v` is a read-modify-write at its
compatible type**: it reads 7 and writes 8, both 32-bit events at
address 20 (`VolAbi.enum`), and its value is the value read
(6.5.2.4p2). Before E2a `enum U` had no access and `VolRMW.incDec` asked
`.int`, so there was no step. -/
theorem vol_enum_postinc_events :
    ∃ m', VolRMW T unitE.enums P (vinc false true) (SemTestsVolatile.mem 8 seven)
      [.vol false 20 (.mk 32 7), .vol true 20 (.mk 32 8)] (.val (.int 7) [rd, wr]) m' :=
  ⟨_, .incDec (pre := false) (inc := true) (r := 8) (c := .int 4 false) (al := 4) (b := 0) (off := 4) (base := 16)
    (kl := .uint) (kc := .uint) rfl rfl rfl rfl
    rfl (.ofLoad (.mk (resolve4 (Nat.le_refl _)) rfl decodeU7) (by simp)) (reveal16 (off := 4)) (.enum rfl (.int rfl)) rfl
    (.mk (resolve4 (Nat.le_refl _)) rfl (by writable_bytes) rfl) (noClash_nil _) (.enum rfl (.int rfl))⟩

/-- **`--v`** reads 7 and writes 6, and its value is the new value
(6.5.3.1p2). -/
theorem vol_enum_predec_events :
    ∃ m', VolRMW T unitE.enums P (vinc true false) (SemTestsVolatile.mem 8 seven)
      [.vol false 20 (.mk 32 7), .vol true 20 (.mk 32 6)] (.val (.int 6) [rd, wr]) m' :=
  ⟨_, .incDec (pre := true) (inc := false) (r := 6) (c := .int 4 false) (al := 4) (b := 0) (off := 4) (base := 16)
    (kl := .uint) (kc := .uint) rfl rfl rfl rfl
    rfl (.ofLoad (.mk (resolve4 (Nat.le_refl _)) rfl decodeU7) (by simp)) (reveal16 (off := 4)) (.enum rfl (.int rfl)) rfl
    (.mk (resolve4 (Nat.le_refl _)) rfl (by writable_bytes) rfl) (noClash_nil _) (.enum rfl (.int rfl))⟩

/-- **A volatile incomplete enumerated `v` has none**: `enum F` has no
access. -/
theorem vol_incomplete_enum_no_rmw (evs : List Event) (r' : RExpr) (m' : Mem) :
    ¬ VolRMW T unitE.enums P (vinc false true (qe 3 { volatile := true })) (SemTestsVolatile.mem 8 seven) evs r' m' := by
  intro h
  cases h with
  | incDec _ hacc => cases hacc

end

end VerifiedCC.C.SemTestsEnumAsm
