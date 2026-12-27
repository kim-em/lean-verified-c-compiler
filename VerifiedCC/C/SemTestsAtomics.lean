/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.C.WritableTactics
import VerifiedCC.C.SemTestsR3
import VerifiedCC.C.SemTestsOverflow
import VerifiedCC.C.SemTestsVolatile
import VerifiedCC.C.SemTestsFloat
import VerifiedCC.C.SemTestsFltCompound
import VerifiedCC.C.SemTestsCompoundCall
import VerifiedCC.C.SemTestsSmallGaps
import VerifiedCC.C.SemTestsVarargs
import VerifiedCC.C.SemTestsStructAbi
import VerifiedCC.C.SemTestsExtDef
import VerifiedCC.C.SemTestsCompat
import VerifiedCC.C.SemTestsCompLit

/-!
# Regression tests of the C semantics: atomics

Definitions-only tests, like the earlier `SemTests*.lean` (whose fixtures
they reuse), of the atomic operations under the sequential semantics
(`AtomicStep`, `Step.atomic`, `Step.atomicUB`; docs/C-SEMANTICS.md,
*Atomics*). `scripts/mutation_check.py` checks that they reject their
mutations. The frontend's side (which C gives which node) is in
`SemTestsAtomicsFrontend.lean`.

* types: `atomic_types` (sizes, alignments and chunks of the atomic
  integer, pointer and floating types; a size field that is not the
  base's, `long double` and the atomic structure types are outside),
  `atomic_ldbl64` (`_Atomic long double` on the binary64 target),
  `atomic_ldbl64_rmw` (its binary64 read-modify-write),
  `atomic_compat` (compatible bases, one size), `atomic_incomplete_compat`
  (an incomplete atomic structure with its completion, across units), `atomic_access`
  (lock-free; `atomicAccessNV` not volatile);
* loads: `load_reads` (the value, the label, the operand settled),
  `load_order_ub` (`release` and `acq_rel`), `load_dead_ub`,
  `load_misaligned_ub`;
* stores: `store_writes` (the value written, `void` for the functions and
  the stored value for an assignment), `store_order_ub` (`consume`,
  `acquire`, `acq_rel`), `store_readonly_ub`, `store_conflict_ub`;
* exchange: `exchange_swaps`;
* read-modify-write: `rmw_add_new`, `rmw_fetch_old`,
  `rmw_signed_overflow_ub` (compound assignment, 6.5p5),
  `rmw_fetch_wraps` (the fetch builtins compute unsigned), `rmw_nand`,
  `rmw_indet_ub`, `rmw_ptr_scaled`, `rmw_ptr_oob_ub`, `rmw_ptr_address`
  (the fetch builtins on a pointer: from a null pointer, no undefined
  behaviour), `rmw_double_add`, `rmw_bool_double`, `rmw_float_in`
  (conversions of the slice only);
* compare-exchange: `cas_success`, `cas_release_acquire`, `cas_failure` (the read, then the
  write-back, in one step), `cas_mismatch_no_store`, `cas_ptr_same`, `cas_strong_no_spurious`, `cas_weak_spurious`, `cas_weak_writable_no_ub`,
  `cas_order_ub`, `cas_indet_ub`, `cas_readonly_ub` (even a failing one),
  `cas_writeback_provenance` (with write-back, `*expected` gets the
  object's provenance), `cas_writeback_readonly_ub` (a successful
  write-back into a read-only `*expected`),
  `cas_float_bits`, `cas_float_nan_success`, `cas_float_zero_failure` (a floating
  compare-exchange stepped: by bit pattern, not `==`);
* fences: `fences_noop`;
* the states: `step_atomic` (`Step.atomic`, silent), `step_atomicUB`,
  `atomic_placement_ub` (a placement-dependent `_Bool` read,
  `Mem.RevealMore`), `atomic_vol_load`, `atomic_vol_store`,
  `step_atomicVol` (the volatile event, recorded), `step_atomicVolUB`, `kids_atomic` (`kidsOf` unfolds the atomic
  nodes), `call_atomic_param` (a call of a function with an `_Atomic int`
  parameter is defined), `call_atomic_ldbl64_param` (an `_Atomic long
  double` one between the units, on the binary64 target),
  `call_va_atomic_param`, `call_va_atomic_long_double_out`,
  `call_va_atomic_not_out` (a variadic definition with an atomic named
  parameter), `atomic_enum_ret_read` (an atomic enumerated result read as its base),
  `ext_atomic_struct_ret` (an atomic structure result read as its base),
  `atomic_flag_decl_not_ok` (an `atomic_flag` declaration
  does not link), `ext_def_incomplete_atomic` (an atomic incomplete
  result or parameter makes a definition not complete), `knr_atomic_bool_bind`, `knr_atomic_float_bind`
  (a K&R atomic parameter converted on entry), `atomic_comma_before_call_ok`,
  `atomicVol_comma_before_call` (sequenced as a call's return),
  `noreturn_atomic_ext_ret_ub`, `atomic_dbl_zero_event`, `stuck_outside` (volatile read-modify-writes, exchanges and
  compare-exchanges, non-lock-free objects, `intPtrAdd`: not
  `AtomicRedex`).
-/

namespace VerifiedCC.C.SemTestsAtomics

variable {P : LeanCFrontend.Ast.Program}

open LeanCFrontend LeanCFrontend.Ast
open VerifiedCC.C.SemTests VerifiedCC.C.SemTestsR1 VerifiedCC.C.SemTestsOverflow

/-! ### Fixtures -/

def aIntTy : QualType := .mk (.atomic (.int .int) 4 4) {} none
def aPtrTy : QualType := .mk (.atomic (.pointer intTy) 8 8) {} none
def caIntTy : QualType := .mk (.atomic (.int .int) 4 4) { const := true } none
def vaIntTy : QualType := .mk (.atomic (.int .int) 4 4) { volatile := true } none

/-- An lvalue of type `t` (only its type matters to the rules). -/
def lv (t : QualType) : Ast.Expr := .mk (.var (.local "x")) t .lvalue default

def vE : Ast.Expr := ex (.intConst 0)

/-- `int`, `const int` unless `w`. -/
def intQ (w : Bool) : DeclTy := fixTy (fxQ .int { const := !w })
/-- `_Atomic int`, `const _Atomic int` unless `w`. -/
def aIntQ (w : Bool) : DeclTy := fixTy (.mk (.atomic (.int .int) 4 4) { const := !w } none)

/-- An object of four bytes holding `v` (an `int`'s bytes), writable
unless `w` is false, of declared type `ty` (by default `int`, `const
int` unless `w`). -/
def cell (v : Int) (w : Bool := true) (ty : DeclTy := intQ w) : Block :=
  { blk0 ty 4 4 (.object w) .unit none false with
    contents := fun i => if i < 4 then .int ((bytesOfInt 4 v).getD i 0) else .undef }

/-- The atomic object's cell: an `_Atomic int` (`const` unless `w`). -/
abbrev acell (v : Int) (w : Bool := true) : Block := cell v w (aIntQ w)

/-- The atomic object `x` (an `_Atomic int`) holding an indeterminate
value. -/
def indetCell : Block := blk0 (aIntQ true) 4 4 (.object true) .unit none false .undef

/-- The same, `register`-like (`Block.regLike`): a read of it picks
nothing (`Mem.PickAt` asks for an object that is not), so it reads the
indeterminate value. -/
def indetRCell : Block := { indetCell with regLike := true }

/-- The `_Atomic(int *)` object `q`, holding a pointer to block 3 at
offset `o`. -/
def ptrCell (o : Nat) : Block :=
  { blk0 (fixTy aPtrTy) 8 8 (.object true) .unit none false with
    contents := fun i => if i < 8 then .frag (.blk 3 o .whole) i else .undef }

/-- Block 3: an array of four `int`. -/
def arrBlk : Block := blk0 (fxInts 4) 16 4 (.object true) .unit none false

/-- Block 0 the atomic object `x`, an `_Atomic int` holding `x` (or
`b0`); block 1 an `int e` holding `e` (or `b1`); block 2 an
`_Atomic(int *)` holding `&a[o]`; block 3 the array `a`; block 4 a
read-only `int` 5; block 5 a pointer object holding a null pointer. -/
def aMem (x e : Int) (o : Nat := 0) (b0 : Option Block := none) (b1 : Option Block := none) : Mem :=
  { blocks := fun b =>
      if b = 0 then some (b0.getD (acell x)) else if b = 1 then some (b1.getD (cell e))
      else if b = 2 then some (ptrCell o) else if b = 3 then some arrBlk
      else if b = 4 then some (cell 5 false)
      else if b = 5 then some { blk0 (fixTy (fxPtr intTy)) 8 8 (.object true) .unit none false with
        contents := fun i => if i < 8 then .int 0 else .undef }
      else none,
    next := 6, clock := 1, retMasks := [], handoffViews := [], vaSlots := fun _ _ => none, ambRep := id, vaLive := fun _ _ => false }

/-- **An atomic access hits no volatile bit of a memory none of whose
blocks has a volatile part** (`AtomicAcc.VolHit`): it discharges
`Step.atomic`'s hit premise (an access through a volatile lvalue is
still `Step.atomicVol`'s, `AtomicVolRedex`). -/
theorem noHit_of_volFree {m : Mem} (h : ∀ b blk, m.blocks b = some blk → blk.volFree = true) (acc : AtomicAcc) :
    ¬ acc.VolHit m := by
  cases acc <;> first
    | exact fun ⟨_, hb, hv⟩ => Block.not_volBits_of_volFree (h _ _ hb) _ _ _ hv
    | exact id

theorem aMem_volFree (x e : Int) (o : Nat) : ∀ b blk, (aMem x e o).blocks b = some blk → blk.volFree = true := by
  intro b blk hb
  simp only [aMem, Option.getD] at hb
  repeat' split at hb
  all_goals first | (cases hb; rfl) | cases hb

theorem aMem_noHit (x e : Int) (o : Nat) (acc : AtomicAcc) : ¬ acc.VolHit (aMem x e o) :=
  noHit_of_volFree (aMem_volFree x e o) acc

theorem al4 {m : Mem} {b : BlockId} {blk : Block} (hb : m.blocks b = some blk) (h : blk.align = 4) :
    Mem.Aligned m (.blk b 0 .whole) 4 :=
  aligned_of _ _ _ 0 4 hb (by rw [h]; exact Nat.dvd_refl _) (Nat.dvd_zero 4)

theorem al8 {m : Mem} {b : BlockId} {blk : Block} (hb : m.blocks b = some blk) (h : blk.align = 8) :
    Mem.Aligned m (.blk b 0 .whole) 8 :=
  aligned_of _ _ _ 0 8 hb (by rw [h]; exact Nat.dvd_refl _) (Nat.dvd_zero 8)

/-- The load of `x` (block 0) in `aMem x _`. -/
theorem loadX (x e : Int) (o : Nat) :
    (aMem x e o).Load (.int 4 true) 4 (.blk 0 0 .whole) 0 0 (aMem x e o) (.int (intOfBytes true (bytesOfInt 4 x))) :=
  .mk (.blk rfl rfl rfl (by simp [cell, blk0, Chunk.size]) (al4 rfl rfl)) rfl (.int (exposeInts _ (bytesOfInt 4 x)) rfl)

/-- The same read as an ordinary read reads it (`Mem.LoadV`, as `Mem.ALoad`
does): the bytes are determinate, so nothing is picked. -/
theorem loadVX (x e : Int) (o : Nat) :
    (aMem x e o).LoadV (.int 4 true) 4 (.blk 0 0 .whole) 0 0 (aMem x e o) (.int (intOfBytes true (bytesOfInt 4 x))) :=
  .ofLoad (loadX x e o) (by simp)

/-- A read (`Mem.LoadV`) of bytes some `Load` of which gives a determinate
value picks nothing: it is that `Load`. -/
theorem loadV_det {m m' m₀ : Mem} {c : Chunk} {al bq oq b off : Nat} {v v₀ : Val}
    (h : m.LoadV c al (.blk bq oq .whole) b off m' v) (h₀ : m.Load c al (.blk bq oq .whole) bq oq m₀ v₀)
    (hv : v₀ ≠ .undef := by simp) (hm : ∀ bs, v₀ ≠ .mixed bs := by simp) : m.Load c al (.blk bq oq .whole) b off m' v := by
  obtain ⟨_, _, h1⟩ := h.toLoad
  obtain ⟨hb1, ho1⟩ : b = bq ∧ off = oq := by cases h1 with | mk hr _ _ => cases hr; exact ⟨rfl, rfl⟩
  subst hb1; subst ho1
  rcases Mem.loadV_cases h with ⟨h, -⟩ | ⟨s, m₁, blk, y, rfl, hl, hb, hr, hu, rfl, rfl⟩ |
      ⟨m₁, v₁, xs, mP, hc, hl₁, hx, hpk, hl⟩
  · exact h
  · exfalso
    cases h₀ with
    | mk _ hb' hd =>
      rw [hb] at hb'; cases hb'
      have hg : Mem.getBytes blk off (Chunk.int 1 s).size = [.undef] := by simp [Mem.getBytes, Chunk.size, hu]
      rw [hg] at hd
      cases hd with
      | int _ hi => simp [Mem.intBytes, Mem.intByte] at hi
      | indet => exact hv (by simp [Chunk.isByte, Chunk.size])
  · exfalso
    cases hpk with
    | mk hb _ _ hex =>
      obtain ⟨i, hi, hu⟩ := hex
      obtain ⟨bs, rfl⟩ := Mem.load_undef_mixed h₀ hc hb (by omega) hu
      exact hm bs rfl

/-- A read (`Mem.LoadV`) of a `register`-like object picks nothing: it is
a `Load`. -/
theorem loadV_regLike {m m' : Mem} {c : Chunk} {al bq oq b off : Nat} {v : Val} {blk : Block}
    (h : m.LoadV c al (.blk bq oq .whole) b off m' v) (hb : m.blocks bq = some blk) (hr : blk.regLike = true) :
    m.Load c al (.blk bq oq .whole) b off m' v := by
  obtain ⟨_, _, h1⟩ := h.toLoad
  obtain ⟨rfl, rfl⟩ : b = bq ∧ off = oq := by cases h1 with | mk hr _ _ => cases hr; exact ⟨rfl, rfl⟩
  rcases Mem.loadV_cases h with ⟨h, -⟩ | ⟨s, m₁, blk', y, rfl, hl, hb', hr', -⟩ | ⟨m₁, v₁, xs, mP, -, -, -, hpk, -⟩
  · exact h
  · rw [hb] at hb'; cases hb'; rw [hr] at hr'; cases hr'
  · cases hpk with
    | mk hb' _ hr' _ => rw [hb] at hb'; cases hb'; rw [hr] at hr'; cases hr'

/-- Once more addresses of `aMem` are revealed, none of the bytes of the
cell `x` (block 0) is indeterminate, so none is picked. -/
theorem aMem_noPick {x e : Int} {o : Nat} {m₀ m₁ : Mem} {xs : List (BitVec 8)}
    (hm : Mem.RevealMore (aMem x e o) m₀) (hx : xs.length ≤ 4) : ¬ Mem.PickAt m₀ 0 0 xs m₁ := by
  intro hp
  cases hp with
  | mk hb _ _ hex =>
    obtain ⟨i, hi, hu⟩ := hex
    obtain ⟨blk', hb', he⟩ := Mem.RevealMore.fields hm (b := 0) (blk := acell x) rfl
    rw [hb] at hb'; cases hb'
    have hc := congrArg Block.contents he
    have : (acell x).contents (0 + i) = .undef := by rw [← hc]; exact hu
    simp only [cell] at this
    split at this
    · cases this
    · omega

/-- The load of `e` (block 1). -/
theorem loadE (x e : Int) (o : Nat) (m : Mem) {ty : DeclTy} (hm : m.blocks 1 = some (cell e true ty)) :
    m.Load (.int 4 true) 4 (.blk 1 0 .whole) 1 0 m (.int (intOfBytes true (bytesOfInt 4 e))) :=
  .mk (.blk hm rfl rfl (by simp [cell, blk0, Chunk.size]) (al4 hm rfl)) hm (.int (exposeInts _ (bytesOfInt 4 e)) rfl)

theorem int5 : intOfBytes true (bytesOfInt 4 5) = 5 := by decide

theorem int7 : intOfBytes true (bytesOfInt 4 7) = 7 := by decide

/-- The memory after storing the `int` `v` to block `b` (an `int` cell). -/
def stored (m : Mem) (b : BlockId) (blk : Block) (v : Int) : Mem :=
  m.update b (Mem.setBytes blk 0 ((bytesOfInt 4 v).map .int))

/-- A cell after a store of `v` is the cell of `v`. -/
theorem setBytes_cell (x v : Int) (w : Bool) {ty : DeclTy} :
    Mem.setBytes (cell x w ty) 0 ((bytesOfInt 4 v).map .int) = cell v w ty := by
  have hl : (bytesOfInt 4 v).length = 4 := by simp [bytesOfInt]
  simp only [Mem.setBytes, cell, blk0]
  congr 1
  funext j
  by_cases hj : j < 4
  · simp [hj, hl, List.getD_eq_getElem?_getD]
  · simp [hj, hl]

/-- Storing `v` into the cell at block `b` of `m`. -/
theorem storeCell {m : Mem} {b : BlockId} {x : Int} {ty : DeclTy} (hb : m.blocks b = some (cell x true ty)) (v : Int)
    (hc : (cell x true ty).constFree = true := by decide +kernel) :
    m.Store (.int 4 true) 4 (.blk b 0 .whole) (.int v) b 0 (stored m b (cell x true ty) v) :=
  .mk (.blk hb rfl rfl (by simp [cell, blk0, Chunk.size]) (al4 hb rfl)) hb
    (Block.writableBytes_of_constFree rfl hc _ _) rfl

/-- Reading the cell at block `b` of `m`. -/
theorem loadCell {m : Mem} {b : BlockId} {x : Int} {ty : DeclTy} (hb : m.blocks b = some (cell x true ty)) :
    m.Load (.int 4 true) 4 (.blk b 0 .whole) b 0 m (.int (intOfBytes true (bytesOfInt 4 x))) :=
  .mk (.blk hb rfl rfl (by simp [cell, blk0, Chunk.size]) (al4 hb rfl)) hb (.int (exposeInts _ (bytesOfInt 4 x)) rfl)

theorem stored_blocks {m : Mem} {b : BlockId} {x : Int} {ty : DeclTy} (v : Int) :
    (stored m b (cell x true ty) v).blocks b = some (cell v true ty) := by
  simp [stored, Mem.update, setBytes_cell]

theorem acc_aInt : atomicAccessOf T #[] aIntTy = some (.int 4 true, 4) := rfl
theorem accNV_aInt : atomicAccessNV T #[] aIntTy = some (.int 4 true, 4) := rfl


/-! ### Types -/

/-- The atomic integer and pointer types have their base's chunk, and
the frontend's size and alignment; a size field that is not the base's,
and the atomic version of a structure, have none. -/
theorem atomic_types :
    sizeOf T #[] aIntTy.ty = some 4 ∧ alignOf T #[] aIntTy.ty = some 4 ∧ chunkOf T #[] aIntTy.ty = some (.int 4 true) ∧
    sizeOf T #[] (.atomic (.int .ulong) 8 8) = some 8 ∧ chunkOf T #[] (.atomic (.int .ulong) 8 8) = some (.int 8 false) ∧
    chunkOf T #[] (.atomic (.int .bool) 1 1) = some .bool ∧
    sizeOf T #[] aPtrTy.ty = some 8 ∧ chunkOf T #[] aPtrTy.ty = some .ptr ∧
    chunkOf T #[] (.atomic (.pointer (.mk (.function (.mk intTy [] false true)) {} none)) 8 8) = some .fnPtr ∧
    -- `_Atomic char` aligned to 1, `_Atomic short` to 2 (the frontend's fields).
    alignOf T #[] (.atomic (.int .char) 1 1) = some 1 ∧ alignOf T #[] (.atomic (.int .short) 2 2) = some 2 ∧
    alignOf T #[] (.atomic (.int .int) 4 8) = some 8 ∧
    -- A size that is not the base's: outside.
    sizeOf T #[] (.atomic (.int .int) 8 8) = none ∧ chunkOf T #[] (.atomic (.int .int) 8 8) = none ∧
    chunkOf T #[] (.atomic (.pointer intTy) 4 4) = none ∧
    -- `_Atomic float` and `_Atomic double`: their base's chunk; `_Atomic long double`: outside.
    sizeOf T #[] (.atomic (.float .double) 8 8) = some 8 ∧ chunkOf T #[] (.atomic (.float .double) 8 8) = some (.flt .f64) ∧
    chunkOf T #[] (.atomic (.float .float) 4 4) = some (.flt .f32) ∧
    sizeOf T #[] (.atomic (.float .longDouble) 16 16) = none ∧ chunkOf T #[] (.atomic (.float .longDouble) 16 16) = none ∧
    -- Atomic structures: outside.
    sizeOf T #[] (.atomic (.composite 0) 8 8) = none ∧ chunkOf T #[] (.atomic (.composite 0) 8 8) = none := by
  decide

/-- On `x86_64_linux_ldbl64`, where `long double` has the format of a
`double`, an 8-byte `_Atomic long double` has a lock-free binary64
access, as the non-atomic type does there, and, like `long double`, no
ABI value: `noAbiTy` sees through `_Atomic`, on both targets. -/
theorem atomic_ldbl64 :
    atomicAccessOf Target.x86_64_linux_ldbl64 #[] (.mk (.atomic (.float .longDouble) 8 8) {} none) = some (.flt .f64, 8) ∧
    noAbiTy Target.x86_64_linux_ldbl64 (.atomic (.float .longDouble) 8 8) = true ∧
    noAbiTy T (.atomic (.float .longDouble) 16 16) = true ∧ noAbiTy T (.atomic (.float .double) 8 8) = false := by
  decide

/-- On `x86_64_linux_ldbl64`, `x += 1.0L` on an `_Atomic long double`
(the frontend's node: the `double` arithmetic kind, a `long double`
computation type) is a binary64 read-modify-write: covered
(`AtomicRMWOpIn`) and computing `2^24 + 1` from `2^24`, exactly as for
`_Atomic double`; the node is covered on the object's non-atomic type
(`AtomicNodeIn`). On the baseline target, whose `long double` is x87,
it is outside. -/
theorem atomic_ldbl64_rmw (m : Mem) :
    AtomicNodeIn Target.x86_64_linux_ldbl64 #[] (.atomicRMW (.arith .add .double SemTestsFloat.ldQT .usualArith .assign false)
      (lv (.mk (.atomic (.float .longDouble) 8 8) {} none)) vE false .seqCst) ∧
    ¬ AtomicRMWOpIn T #[] (.float .longDouble) (.arith .add .double SemTestsFloat.ldQT .usualArith .assign false) ∧
    AtomicRMWNew Target.x86_64_linux_ldbl64 default (.float .longDouble)
      (.arith .add .double SemTestsFloat.ldQT .usualArith .assign false) m
      (.f64 SemTestsFloat.two24d) (.f64 SemTestsFloat.one64) m (.f64 SemTestsFloat.two24p1d) := by
  have href : IEEEFloat.C.BinOp.ref .binary64 .add SemTestsFloat.two24d SemTestsFloat.one64 = SemTestsFloat.two24p1d :=
    BitVec.eq_of_toNat_eq (by decide +kernel)
  have hcv : ∀ a, IEEEFloat.C.ConvertPermitted IEEEFloat.Format.binary64 IEEEFloat.Format.binary64 a a := by
    intro a; simp only [IEEEFloat.C.ConvertPermitted, IEEEFloat.C.ConvertPermittedBy, ↓reduceDIte]
  refine ⟨⟨rfl, .inr ⟨rfl, rfl, ⟨.longDouble, _, rfl, rfl, rfl⟩, .inr (.inr (.inr (.inl ⟨.inl rfl, rfl, rfl⟩))),
    .inr (.inr (.inr (.inl ⟨.inr (.inl rfl), rfl, rfl⟩)))⟩⟩, ?_, ?_⟩
  · rintro (h | ⟨-, -, ⟨_, _, hct, hf, -⟩, -⟩)
    · cases h
    · cases hct
      rw [show fltFmt T .longDouble = none from rfl] at hf; cases hf
  exact .farith rfl (.fltToFlt (.inl rfl) rfl rfl rfl rfl (.f64f64 (hcv _)))
    (.f64 rfl ((SemTestsFloat.permitted_det (by decide +kernel) (by decide) (by rw [href]; decide +kernel)).2 href.symm))
    (.fltToFlt (.inr (.inl rfl)) rfl rfl rfl rfl (.f64f64 (hcv _)))

/-- A return from an external `_Noreturn _Atomic int stop(void)` (the
pending call's result type `_Atomic int`), which its contract allows,
is undefined after its event (C11 6.7.4p8), as for `int`
(`SemTestsSmallGaps.noreturn_ext_ret_ub`): the ABI value is decoded as
the non-atomic type (`rt.ty.nonAtomic`). -/
theorem noreturn_atomic_ext_ret_ub (log : List Event) (m : Mem) (hbr : ¬ RetBreach log m) :
    Step SemTestsSmallGaps.LStop EnvSpec.any log
      (.wait [.pending "stop" [] [] aIntTy (.hole []) .discard .stop actA] m) (some (.extRet (some (.mk 32 0)) []))
      .wrong :=
  .extRetNoreturnUB trivial .nil (OfAbiRet.val (OfAbi.int (n := 4) (v := 0) (by decide) rfl rfl)) (by decide +kernel) hbr

/-- An implicit zero of a `volatile _Atomic double` element
(`Step.initZeroVol`: the scalar size's bits, all zero) is the same event
as an explicit `0.0` (`VolAbi` of the non-atomic type: the bit pattern,
not an SSE value; `Step.initStoreVol`). -/
theorem atomic_dbl_zero_event {es : Array LeanCFrontend.Ast.EnumInfo} (m : Mem) :
    (scalarSize T #[] (.atomic (.float .double) 8 8)).map (8 * ·) = some 64 ∧
      VolAbi T es m (CType.atomic (.float .double) 8 8).nonAtomic (.f64 0) m (.mk 64 0) :=
  ⟨rfl, .f64 rfl⟩

/-- Atomic types are compatible when their bases are (C17 6.2.7p1) and
their sizes agree (a model requirement), whatever their alignments, or, for a structure or
union, when one is incomplete in its unit (size 0); never with their
bases. -/
theorem atomic_compat :
    tyCompat (.atomic (.int .int) 4 4) (.atomic (.int .int) 4 4) = true ∧
    tyCompat (.atomic (.int .int) 4 4) (.atomic (.int .int) 4 8) = true ∧
    tyCompat (.atomic (.int .int) 4 4) (.atomic (.int .uint) 4 4) = false ∧
    tyCompat (.atomic (.int .int) 4 4) (.atomic (.int .int) 8 8) = false ∧
    tyCompat (.atomic (.int .int) 4 4) (.int .int) = false ∧
    tyCompatIn (fun _ _ => true) ⟨fun _ _ => true, fun _ => none, fun _ => none⟩ (.atomic (.int .int) 4 4) (.atomic (.int .int) 4 4) = true ∧
    tyCompatIn (fun _ _ => true) ⟨fun _ _ => true, fun _ => none, fun _ => none⟩ (.atomic (.int .int) 4 4) (.atomic (.int .int) 8 8) = false ∧
    -- `struct S; _Atomic(struct S) *p;` in one unit (size 0, incomplete)
    -- and `struct S { int a; }; _Atomic(struct S) *p;` in another (the
    -- two structures related by `R`): compatible. Only a structure or
    -- union base has an incomplete size; an integer's 0 matches nothing.
    tyCompatIn (fun a b => a == 0 && b == 1) ⟨fun _ _ => false, fun _ => none, fun _ => none⟩ (.atomic (.composite 0) 0 1) (.atomic (.composite 1) 4 4) = true ∧
    tyCompatIn (fun a b => a == 0 && b == 1) ⟨fun _ _ => false, fun _ => none, fun _ => none⟩ (.atomic (.composite 1) 4 4) (.atomic (.composite 0) 0 1) = false ∧
    tyCompatIn (fun _ _ => true) ⟨fun _ _ => true, fun _ => none, fun _ => none⟩ (.atomic (.int .int) 0 1) (.atomic (.int .int) 4 4) = false := by
  decide

/-- `struct S;` (incomplete) in unit 0 and `struct S { int x; };` in
unit 1. -/
def sInc : Composite := { SemTestsCompat.sX with tag := some "S", members := #[], size := 0, align := 1, complete := false }
def sCom : Composite := { SemTestsCompat.sX with tag := some "S" }
def LSI : Linked :=
  { target := T, profile := fun _ => VerifiedCC.C.Profile.base, units := [{ SemTestsCompat.P with composites := #[sInc] }, { SemTestsCompat.P with composites := #[sCom] }] }

/-- Across the two units, `_Atomic(struct S) *` with the frontend's size
0 for the incomplete structure is compatible with the completed one's
(size 4; 6.2.7p1, 6.2.5p27: the size condition only compares complete
types), and not with a pointer to the non-atomic `struct S`. -/
theorem atomic_incomplete_compat :
    LSI.CompatTy 0 1 (.pointer (.mk (.atomic (.composite 0) 0 1) {} none)) (.pointer (.mk (.atomic (.composite 0) 4 4) {} none)) ∧
      ¬ LSI.CompatTy 0 1 (.pointer (.mk (.atomic (.composite 0) 0 1) {} none)) (.pointer (.mk (.composite 0) {} none)) := by
  refine ⟨⟨fun a b => a == 0 && b == 0, fun a b h => ?_, fun h => absurd h (by decide), by decide⟩, ?_⟩
  · simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨sInc, sCom, rfl, rfl, rfl, rfl, fun h => absurd h (by decide)⟩
  · rintro ⟨R, -, -, h⟩
    simp only [tyCompatIn, qtCompatIn] at h
    exact absurd h (by decide)

/-- The object's access: lock-free (1, 2, 4 or 8 bytes, aligned to its
size), volatile or not; `atomicAccessNV` refuses volatile. An `__int128`
(16 bytes) and a misaligned `long` are not lock-free. -/
theorem atomic_access :
    atomicAccessOf T #[] vaIntTy = some (.int 4 true, 4) ∧ atomicAccessNV T #[] vaIntTy = none ∧
    atomicAccessOf T #[] intTy = some (.int 4 true, 4) ∧ atomicAccessOf T #[] aPtrTy = some (.ptr, 8) ∧
    atomicAccessOf T #[] (.mk (.int .int128) {} none) = none ∧
    atomicAccessOf T #[] (.mk (.atomic (.int .long) 8 4) {} none) = none ∧
    atomicAccessOf T #[] (.mk (.atomic (.composite 0) 8 8) {} none) = none := by
  decide

/-! ### Loads -/

def loadR (o : MemOrder) (fp : Footprint := []) (t : QualType := aIntTy) : RExpr :=
  .op (.atomicLoad (lv t) o false) intTy [.loc (.blk 0 0 .whole) fp]

/-- An atomic load reads the object's value, with its label; the
operand's accesses are settled, the load is not in the footprint. Every
load order is allowed, `consume` labelled `acquire`. -/
theorem load_reads :
    AtomicStep ctxA (loadR .seqCst [⟨true, 3, 0, 4, false, false, false, .plain⟩]) (aMem 5 0)
      (.access .seqCst 0 0 4 (some (.int 5)) none) (.val (.int 5) [⟨true, 3, 0, 4, true, true, false, .plain⟩]) (aMem 5 0) ∧
    AtomicStep ctxA (loadR .relaxed) (aMem 5 0) (.access .relaxed 0 0 4 (some (.int 5)) none) (.val (.int 5) []) (aMem 5 0) ∧
    AtomicStep ctxA (loadR .acquire) (aMem 5 0) (.access .acquire 0 0 4 (some (.int 5)) none) (.val (.int 5) []) (aMem 5 0) ∧
    AtomicStep ctxA (loadR .consume) (aMem 5 0) (.access .acquire 0 0 4 (some (.int 5)) none) (.val (.int 5) []) (aMem 5 0) :=
  ⟨.load rfl acc_aInt (int5 ▸ loadVX 5 0 0), .load rfl acc_aInt (int5 ▸ loadVX 5 0 0),
   .load rfl acc_aInt (int5 ▸ loadVX 5 0 0), .load rfl acc_aInt (int5 ▸ loadVX 5 0 0)⟩

/-- A load with order `release` or `acq_rel` has no step (C11 7.17.7.2p2),
and is undefined (`AtomicRedex`). -/
theorem load_order_ub :
    (¬ ∃ acc r m', AtomicStep ctxA (loadR .release) (aMem 5 0) acc r m') ∧
    (¬ ∃ acc r m', AtomicStep ctxA (loadR .acqRel) (aMem 5 0) acc r m') ∧
    AtomicRedex T #[] (loadR .release) := by
  refine ⟨?_, ?_, ⟨by simp [loadR, RExpr.done], show (atomicAccessOf T #[] aIntTy).isSome = true from rfl⟩⟩ <;>
    rintro ⟨_, _, _, h⟩ <;> cases h with | load ho => exact absurd ho (by decide)

/-- A load of a dead object has no step (6.2.4p2). -/
theorem load_dead_ub :
    ¬ ∃ acc r m', AtomicStep ctxA (loadR .seqCst) (aMem 5 0 0 (some { acell 5 with alive := false })) acc r m' := by
  rintro ⟨_, _, _, h⟩
  cases h with
  | load _ _ hl =>
    obtain ⟨_, _, hl⟩ := hl.toLoad
    cases hl with
    | mk hr => cases hr with | blk hb ha => simp [aMem] at hb; subst hb; cases ha

/-- An in-bounds atomic `int` load at offset 1 of a live 8-byte object
aligned to 4 (`SemTests.intObj`) is misaligned in a placement, so it
has no step (6.3.2.3p7; `Mem.ALoad` resolves the address with the
access's alignment), and it is an atomic redex: undefined
(`Step.atomicUB`). -/
theorem load_misaligned_ub :
    (¬ ∃ acc r m', AtomicStep ctxA (.op (.atomicLoad (lv aIntTy) .seqCst false) intTy [.loc (.blk 0 1 .whole) []]) intObj
      acc r m') ∧
      AtomicRedex T #[] (.op (.atomicLoad (lv aIntTy) .seqCst false) intTy [.loc (.blk 0 1 .whole) []]) := by
  refine ⟨?_, ⟨by simp [RExpr.done], show (atomicAccessOf T #[] aIntTy).isSome = true from rfl⟩⟩
  rintro ⟨_, _, _, h⟩
  cases h with
  | load _ hacc hl =>
    rw [show atomicAccessOf ctxA.L.target (ctxA.L.enums ctxA.act.unit) (lv aIntTy).ty = some (.int 4 true, 4) from rfl] at hacc
    cases hacc
    obtain ⟨_, _, hl⟩ := hl.toLoad
    cases hl with
    | mk hr => exact misaligned_int_ub _ _ hr

/-! ### Stores -/

def storeR (o : MemOrder) (v : Int) (f₁ f₂ : Footprint := []) (ty : QualType := voidTy) (t : QualType := aIntTy) :
    RExpr :=
  .op (.atomicStore (lv t) vE o false) ty [.loc (.blk 0 0 .whole) f₁, .val (.int v) f₂]

/-- An atomic store writes the value; its value is `void` for the
functions and the stored value for an assignment (6.5.16p3), and the
operands' accesses are settled. -/
theorem store_writes :
    AtomicStep ctxA (storeR .release 7) (aMem 5 0) (.access .release 0 0 4 none (some (.int 7)))
      (.val .void []) (stored (aMem 5 0) 0 (acell 5) 7) ∧
    AtomicStep ctxA (storeR .seqCst 7 [] [⟨false, 3, 0, 4, false, false, false, .plain⟩] intTy) (aMem 5 0)
      (.access .seqCst 0 0 4 none (some (.int 7))) (.val (.int 7) [⟨false, 3, 0, 4, true, true, false, .plain⟩]) (stored (aMem 5 0) 0 (acell 5) 7) ∧
    (stored (aMem 5 0) 0 (acell 5) 7).blocks 0 = some (acell 7) :=
  ⟨.store rfl acc_aInt (noConflict_nil_right _) (storeCell rfl 7),
   .store rfl acc_aInt (by rintro (_ | _ | i) (_ | _ | j) a b hne hi hj ⟨x, hx, y, hy, -⟩ <;> simp_all)
     (storeCell rfl 7), stored_blocks 7⟩

/-- A store with order `consume`, `acquire` or `acq_rel` has no step (C11
7.17.7.1p2). -/
theorem store_order_ub :
    (¬ ∃ acc r m', AtomicStep ctxA (storeR .consume 7) (aMem 5 0) acc r m') ∧
    (¬ ∃ acc r m', AtomicStep ctxA (storeR .acquire 7) (aMem 5 0) acc r m') ∧
    (¬ ∃ acc r m', AtomicStep ctxA (storeR .acqRel 7) (aMem 5 0) acc r m') := by
  refine ⟨?_, ?_, ?_⟩ <;> rintro ⟨_, _, _, h⟩ <;> cases h with | store ho => exact absurd ho (by decide)

/-- A store to an object defined `const` has no step (6.7.3p6). -/
theorem store_readonly_ub :
    ¬ ∃ acc r m', AtomicStep ctxA (storeR .seqCst 7 [] [] voidTy caIntTy) (aMem 5 0 0 (some (acell 5 false))) acc r m' := by
  rintro ⟨_, _, _, h⟩
  cases h with
  | store _ _ _ hs =>
    cases hs with
    | mk hr hb hw => cases hr with | blk hb' => simp [aMem] at hb; subst hb; exact absurd hw.1 (by decide)

/-- The operands are unsequenced: a write to the object in one and an
access to it in the other is undefined (6.5p2), as for a call's
arguments. -/
theorem store_conflict_ub :
    ¬ ∃ acc r m', AtomicStep ctxA (storeR .seqCst 7 [⟨true, 1, 0, 4, false, false, false, .plain⟩] [⟨false, 1, 0, 4, false, false, false, .plain⟩]) (aMem 5 0) acc r m' := by
  rintro ⟨_, _, _, h⟩
  cases h with
  | store _ _ hnc =>
    exact hnc 0 1 _ _ (by decide) rfl rfl ⟨_, List.mem_singleton_self _, _, List.mem_singleton_self _,
      ⟨rfl, rfl, rfl, .inl ⟨rfl, rfl, Iff.rfl⟩⟩, .inl rfl⟩

/-! ### Exchange -/

/-- An exchange stores the operand and yields the old value, in one step
with one label carrying both. -/
theorem exchange_swaps :
    AtomicStep ctxA (.op (.atomicExchange (lv aIntTy) vE .acqRel false) intTy [.loc (.blk 0 0 .whole) [], .val (.int 7) []])
      (aMem 5 0) (.access .acqRel 0 0 4 (some (.int 5)) (some (.int 7))) (.val (.int 5) [])
      (stored (aMem 5 0) 0 (acell 5) 7) := by
  have h := AtomicStep.exchange (X := ctxA) (obj := lv aIntTy) (val := vE) (o := .acqRel) (ty := intTy) (v := .int 7) (f₁ := [])
    accNV_aInt (noConflict_nil_right _) ⟨loadVX 5 0 0, storeCell rfl 7⟩
  rw [int5] at h; exact h

/-! ### Read-modify-write -/

/-- `x += y` on an `_Atomic int`: computed in `int` (6.5.16.2p3). -/
def addOp : AtomicRMWOp := .arith .add (.signed 32) intTy .usualArith .assign false
/-- `atomic_fetch_add` on an `int`: computed in `unsigned int`, wrapping. -/
def fetchAddOp : AtomicRMWOp := .arith .add (.unsigned 32) uintTy .cast .assign false

def rmwR (op : AtomicRMWOp) (old : Bool) (y : Int) (t : QualType := aIntTy) (o : MemOrder := .seqCst) : RExpr :=
  .op (.atomicRMW op (lv t) vE old o) intTy [.loc (.blk 0 0 .whole) [], .val (.int y) []]

theorem conv_int {m : Mem} {k : ConvKind} (hk : k = .intPromotion ∨ k = .usualArith ∨ k = .defaultArgPromotion ∨
    k = .assign ∨ k = .cast) (k₁ k₂ : IntKind) (v : Int) :
    Conv T P m k (.int k₁) (.int k₂) (.int v) m (.int (convInt T k₂ v)) :=
  .int hk rfl rfl

/-- `x += 2` with `x` 5: the new value 7 is stored and is the value; the
label reads 5 and writes 7. -/
theorem rmw_add_new :
    AtomicStep ctxA (rmwR addOp false 2) (aMem 5 0) (.access .seqCst 0 0 4 (some (.int 5)) (some (.int 7)))
      (.val (.int 7) []) (stored (aMem 5 0) 0 (acell 5) 7) := by
  have h := AtomicStep.rmw (X := ctxA) (op := addOp) (obj := lv aIntTy) (val := vE) (old := false) (o := .seqCst)
    (ty := intTy) (f₁ := []) (y := .int 2) (z := .int 7) accNV_aInt (noConflict_nil_right _)
    (.arith (conv_int (.inr (.inl rfl)) .int .int _) rfl (by rw [int5]; rfl) (conv_int (.inr (.inr (.inr (.inl rfl)))) .int .int 7))
    ⟨loadVX 5 0 0, storeCell rfl 7⟩
  rw [int5] at h; exact h

/-- `x++` (postfix, `fetchOld`): the old value is the value. -/
theorem rmw_fetch_old :
    AtomicStep ctxA (rmwR addOp true 1) (aMem 5 0) (.access .seqCst 0 0 4 (some (.int 5)) (some (.int 6)))
      (.val (.int 5) []) (stored (aMem 5 0) 0 (acell 5) 6) := by
  have h := AtomicStep.rmw (X := ctxA) (op := addOp) (obj := lv aIntTy) (val := vE) (old := true) (o := .seqCst)
    (ty := intTy) (f₁ := []) (y := .int 1) (z := .int 6) accNV_aInt (noConflict_nil_right _)
    (.arith (conv_int (.inr (.inl rfl)) .int .int _) rfl (by rw [int5]; rfl) (conv_int (.inr (.inr (.inr (.inl rfl)))) .int .int 6))
    ⟨loadVX 5 0 0, storeCell rfl 6⟩
  rw [int5] at h; exact h

/-- `i += atomic_fetch_add(&x, i = 1)`, schematically: the atomic
operation is sequenced as a call (6.5.2.2p10), so its operand's write
of `i` is settled as a call's (`Footprint.settleCall`), and the compound
assignment's implicit read of `i` does not conflict with it
(`CompoundNoConflict`), as for `SemTestsCompoundCall.builtin_call_compound_ok`. -/
theorem atomic_call_compound_ok :
    (∃ acc m', AtomicStep ctxA (.op (.atomicRMW addOp (lv aIntTy) vE true .seqCst) intTy
      [.loc (.blk 0 0 .whole) [], .val (.int 1) SemTestsCompoundCall.wrFp]) (aMem 3 0) acc
      (.val (.int 3) SemTestsCompoundCall.wrFpCall) m') ∧
    ∃ fp m', Red ctxA (SemTestsCompoundCall.compR 3 SemTestsCompoundCall.wrFpCall) (SemTestsCompoundCall.memI 7)
      (.val (.int 10) fp) m' := by
  have int3 : intOfBytes true (bytesOfInt 4 3) = 3 := by decide
  refine ⟨?_, ?_⟩
  · have h := AtomicStep.rmw (X := ctxA) (op := addOp) (obj := lv aIntTy) (val := vE) (old := true) (o := .seqCst)
      (ty := intTy) (f₁ := []) (f₂ := SemTestsCompoundCall.wrFp) (y := .int 1) (z := .int 4) accNV_aInt
      (SemTestsCompoundCall.noConflict_nil_left _)
      (.arith (conv_int (.inr (.inl rfl)) .int .int _) rfl (by rw [int3]; rfl)
        (conv_int (.inr (.inr (.inr (.inl rfl)))) .int .int 4))
      ⟨loadVX 3 0 0, storeCell rfl 4⟩
    rw [int3] at h; exact ⟨_, _, h⟩
  · obtain ⟨fp, m', h, -⟩ := (SemTestsCompoundCall.builtin_call_compound_ok (SemTestsCompoundCall.memI 7)
      (SemTestsCompoundCall.memI 7) (.val (.int 3) SemTestsCompoundCall.wrFpCall)).2
    exact ⟨fp, m', h⟩

/-- `i += (i = 1, atomic_load(&x))`, schematically (`i` at block 0, the
`_Atomic int x` at block 1 holding 5): the comma orders the write of `i`
before the atomic operation, which is sequenced as a call (6.5.2.2p10),
so its result settles the comma's first operand as a call's return does
(`PlugRet`, the marker of `wrFpCall`), and the comma's value keeps it
(`Red.valR`); the compound assignment's read of `i` then does not
conflict with the write, as for an ordinary call
(`SemTestsCompoundCall.comma_before_call_compound_ok`). -/
theorem atomic_comma_before_call_ok (E : EnvSpec) (log : List Event) (m : Mem) :
    Step L2 E log (.expr (SemTestsCompoundCall.compE (.seqd SemTestsCompoundCall.commaNode intTy
        SemTestsCompoundCall.wrFpSeq (.op (.atomicLoad (lv aIntTy) .seqCst false) intTy [.loc (.blk 1 0 .whole) []])))
        .discard .stop actA [] (aMem 3 5)) none
      (.expr (SemTestsCompoundCall.compE (.seqd SemTestsCompoundCall.commaNode intTy SemTestsCompoundCall.wrFpCall
        (.val (.int 5) []))) .discard .stop actA [] (aMem 3 5)) ∧
    Red ctxA (.seqd SemTestsCompoundCall.commaNode intTy SemTestsCompoundCall.wrFpCall (.val (.int 5) [])) m
      (.val (.int 5) SemTestsCompoundCall.wrFpCall) m :=
  ⟨.atomic (SemTestsVolatile.noConflict_le1 _ (by decide)) (.kid (i := 1) rfl (.seqd .here)) (fun h => by cases h)
    (.load rfl acc_aInt (.ofLoad (int5 ▸ loadE 3 5 0 (aMem 3 5) rfl) (by simp))) rfl (aMem_noHit _ _ _ _), .valR (.inr ⟨_, _, rfl⟩) (.inr ⟨fun h => (by cases h), rfl⟩)⟩

theorem intMax : intOfBytes true (bytesOfInt 4 2147483647) = 2147483647 := by decide

/-- `x += 1` on an `_Atomic int` holding `INT_MAX` overflows (6.5p5,
6.5.16.2p3): no step, undefined. -/
theorem rmw_signed_overflow_ub :
    (¬ ∃ acc r m', AtomicStep ctxA (rmwR addOp false 1) (aMem 2147483647 0) acc r m') ∧
      AtomicRedex T #[] (rmwR addOp false 1) := by
  refine ⟨?_, ⟨by simp [RExpr.done], ⟨rfl, by simp [AtomicRMWOpIn, addOp, arithIntOf]⟩⟩⟩
  have hbytes : ∀ m : Mem, Mem.intBytes m (Mem.getBytes (acell 2147483647) 0 (Chunk.int 4 true).size) = some (bytesOfInt 4 2147483647) :=
    fun _ => rfl
  rintro ⟨_, _, _, h⟩
  cases h with
  | rmw hacc _ hn hm =>
    rw [show atomicAccessNV ctxA.L.target (ctxA.L.enums ctxA.act.unit) (lv aIntTy).ty = some (.int 4 true, 4) from rfl] at hacc
    cases hacc
    obtain ⟨hl, -⟩ := hm
    replace hl := loadV_det hl (loadX 2147483647 0 0)
    cases hl with
    | mk hr hb hd =>
      cases hr with
      | blk hb₀ =>
        simp [aMem] at hb; subst hb
        cases hd with
        | int he hi =>
          rw [hbytes] at hi; cases hi
          cases hn with
          | arith hc₁ hk har _ =>
            cases hc₁ with
            | toBoolEnum hk hs hd => first | cases hd | (rcases hs with h | h <;> cases h) | (rcases hk with h | h <;> cases h)
            | int _ _ hdst =>
              cases hdst
              simp [arithIntOf] at hk; obtain ⟨rfl, rfl⟩ := hk
              rw [intMax] at har
              have : intArith .add true 32 (convInt ctxA.L.target .int 2147483647) 1 = none := by decide
              rw [this] at har; cases har
            | intToFlt _ _ _ hd => cases hd
            | fltToInt _ hs => cases hs
            | fltToFlt _ hs => cases hs
            | wideToFlt _ _ _ hd => cases hd
            | fltToWide _ hs => cases hs
            | intToCplx _ _ _ h | wideToCplx _ _ _ h | fltToCplx _ h | cplxToCplx _ h | cplxToFlt _ h | cplxToInt _ h | cplxToWide _ h => cases h
          | farith hk => cases hk
        | indet _ _ _ hi => rw [hbytes] at hi; cases hi

/-- `atomic_fetch_add(&i, 1)` on an `int` holding `INT_MAX` computes in
`unsigned int` (the frontend's `fetchAddOp`) and wraps to `INT_MIN`
(7.17.7.5p3: no undefined results). -/
theorem rmw_fetch_wraps :
    AtomicStep ctxA (rmwR fetchAddOp true 1 intTy) (aMem 2147483647 0)
      (.access .seqCst 0 0 4 (some (.int 2147483647)) (some (.int (-2147483648))))
      (.val (.int 2147483647) []) (stored (aMem 2147483647 0) 0 (acell 2147483647) (-2147483648)) := by
  have h := AtomicStep.rmw (X := ctxA) (op := fetchAddOp) (obj := lv intTy) (val := vE) (old := true) (o := .seqCst)
    (ty := intTy) (f₁ := []) (y := .int 1) (z := .int (convInt T .int 2147483648)) rfl (noConflict_nil_right _)
    (.arith (conv_int (.inr (.inr (.inr (.inr rfl)))) .int .uint _) rfl (by rw [intMax]; rfl)
      (conv_int (.inr (.inr (.inr (.inl rfl)))) .uint .int 2147483648))
    ⟨loadVX 2147483647 0 0, storeCell (m := aMem 2147483647 0) (b := 0) (x := 2147483647) rfl _⟩
  rw [intMax, show convInt T .int 2147483648 = -2147483648 from by decide] at h; exact h

/-- GCC's nand: `~(x & y)`, with `x` 5 and `y` 3: `~1`, so -2. -/
theorem rmw_nand :
    AtomicStep ctxA (rmwR (.nand (.unsigned 32) uintTy .cast .assign) true 3 intTy) (aMem 5 0)
      (.access .seqCst 0 0 4 (some (.int 5)) (some (.int (-2)))) (.val (.int 5) [])
      (stored (aMem 5 0) 0 (acell 5) (-2)) := by
  have h := AtomicStep.rmw (X := ctxA) (op := .nand (.unsigned 32) uintTy .cast .assign) (obj := lv intTy) (val := vE)
    (old := true) (o := .seqCst) (ty := intTy) (f₁ := []) (y := .int 3) rfl (noConflict_nil_right _)
    (.nand (conv_int (.inr (.inr (.inr (.inr rfl)))) .int .uint _) rfl (by rw [int5]; rfl) rfl
      (conv_int (.inr (.inr (.inr (.inl rfl)))) .uint .int _))
    ⟨loadVX 5 0 0, storeCell (m := aMem 5 0) (b := 0) (x := 5) rfl _⟩
  rw [int5] at h; exact h

/-- `x += 1` on a `register`-like `_Atomic int` holding an indeterminate
value: no step (the read picks nothing, `indetRCell`, and the conversion
of the old value has no result). Of an object that is not `register`-like
the read picks (`SemTestsAtomicPick`). -/
theorem rmw_indet_ub :
    ¬ ∃ acc r m', AtomicStep ctxA (rmwR addOp false 1) (aMem 5 0 0 (some indetRCell)) acc r m' := by
  have hn : ∀ m : Mem, m.intBytes (Mem.getBytes indetRCell 0 (Chunk.int 4 true).size) = none := fun _ => rfl
  rintro ⟨_, _, _, h⟩
  cases h with
  | rmw hacc _ hn' hm =>
    rw [show atomicAccessNV ctxA.L.target (ctxA.L.enums ctxA.act.unit) (lv aIntTy).ty = some (.int 4 true, 4) from rfl] at hacc
    cases hacc
    obtain ⟨hl, -⟩ := hm
    replace hl := loadV_regLike hl rfl rfl
    cases hl with
    | mk hr hb hd =>
      cases hr with
      | blk hb₀ =>
        simp [aMem] at hb; subst hb
        cases hd with
        | int _ hi => rw [hn] at hi; cases hi
        | indet =>
          cases hn' with
          | arith hc => cases hc with
            | toBoolEnum hk hs hd => first | cases hd | (rcases hs with h | h <;> cases h) | (rcases hk with h | h <;> cases h)
            | fltToInt _ hs => cases hs | fltToFlt _ hs => cases hs | fltToWide _ hs => cases hs | fltToCplx _ h => cases h | cplxToCplx _ h => cases h | cplxToFlt _ h => cases h | cplxToInt _ h => cases h | cplxToWide _ h => cases h
          | farith hk => cases hk

/-- An `_Atomic(int *)` object `q` (block 2) holding `&a[o]`. -/
def rmwP (sub : Bool) (sz : Nat) (address : Bool) (n : Int) : RExpr :=
  .op (.atomicRMW (.ptrAdd sz sub address) (lv aPtrTy) vE false .seqCst) ptrTy [.loc (.blk 2 0 .whole) [], .val (.int n) []]

theorem accNV_aPtr : atomicAccessNV T #[] aPtrTy = some (.ptr, 8) := rfl

theorem wholePtr_cell (o : Nat) : Mem.wholePtr (Mem.getBytes (ptrCell o) 0 Chunk.ptr.size) = some (.blk 3 o .whole) := by
  simp [Mem.wholePtr, Mem.getBytes, ptrCell, blk0, Chunk.size, List.range, List.range.loop]

/-- `q += 1` on an `_Atomic(int *)`: scaled by the element size
(6.5.16.2p3, 6.5.6p8). -/
theorem rmw_ptr_scaled :
    ∃ m', AtomicStep ctxA (rmwP false 4 false 1) (aMem 5 0)
      (.access .seqCst 2 0 8 (some (.ptr (.blk 3 0 .whole))) (some (.ptr (.blk 3 4 .whole)))) (.val (.ptr (.blk 3 4 .whole)) []) m' :=
  ⟨_, .rmw (X := ctxA) (op := .ptrAdd 4 false false) (obj := lv aPtrTy) (old := false) (y := .int 1)
    (f₁ := []) accNV_aPtr (noConflict_nil_right _)
    (.ptrAdd (.blk rfl rfl rfl (by decide) (by decide) (by decide)))
    ⟨.ofLoad (.mk (.blk rfl rfl rfl (by decide) (al8 rfl rfl)) rfl (.ptrWhole (wholePtr_cell 0))) (by simp),
     .mk (.blk rfl rfl rfl (by decide) (al8 rfl rfl)) rfl (by writable_bytes) rfl⟩⟩

/-- `q -= 1` with `q` at the start of `a`: out of the array, no step
(6.5.6p8). -/
theorem rmw_ptr_oob_ub :
    ¬ ∃ acc r m', AtomicStep ctxA (rmwP true 4 false 1) (aMem 5 0) acc r m' := by
  rintro ⟨_, _, _, h⟩
  cases h with
  | rmw hacc _ hn hm =>
    rw [show atomicAccessNV ctxA.L.target (ctxA.L.enums ctxA.act.unit) (lv aPtrTy).ty = some (.ptr, 8) from rfl] at hacc
    cases hacc
    obtain ⟨hl, -⟩ := hm
    replace hl := loadV_det hl (.mk (.blk rfl rfl rfl (by decide) (al8 rfl rfl)) rfl (.ptrWhole (wholePtr_cell 0)))
    cases hl with
    | mk hr hb hd =>
      cases hr with
      | blk hb₀ =>
        simp [aMem] at hb; subst hb
        cases hd with
        | ptrWhole hw =>
          rw [wholePtr_cell] at hw; cases hw
          cases hn with
          | ptrAdd ha => cases ha with | blk _ _ _ _ hlo => exact absurd hlo (by decide)
        | ptrInts hw => rw [wholePtr_cell] at hw; cases hw
        | ptrIndet hw => rw [wholePtr_cell] at hw; cases hw
        | indet hc => exact absurd rfl hc

/-- The fetch builtins on a pointer compute on the address, unscaled for
GCC's (`sz` 1), with no undefined behaviour: from a null pointer, the
address 1 (7.17.7.5p3). -/
theorem rmw_ptr_address :
    AtomicRMWNew T P (.pointer intTy) (.ptrAdd 1 false true) (aMem 5 0) (.ptr (.addr 0)) (.int 1)
      (aMem 5 0).bumpAmb (.ptr (.addr 1)) :=
  .ptrAddr (.ptrToInt rfl (by decide) trivial .addr (by decide))
    (.intToPtr rfl (fun _ h => by cases h) (.none (by
      rintro b blk a ⟨hb, -, -, -, ha, -⟩
      simp only [aMem] at hb
      repeat' split at hb
      all_goals (cases hb <;> cases ha))))

/-! ### Compare-exchange -/

/-- `atomic_compare_exchange_*(&x, &e, d)`: `x` at block 0, `e` (an
`int`) at block 1. -/
def casR (weak : Bool) (so fo : MemOrder) (d : Int) : RExpr :=
  .op (.atomicCompareExchange (lv aIntTy) (lv intTy) vE weak so fo false false) intTy
    [.loc (.blk 0 0 .whole) [], .loc (.blk 1 0 .whole) [], .val (.int d) []]

theorem acc_int : accessOf T #[] intTy = some (.int 4 true, 4) := rfl

theorem same_int (m : Mem) (a : Int) : AtomicSame m (.int a) (.int a) m true := by
  simpa using (AtomicSame.int (m := m) (a := a) (b := a))

/-- Different integers are not the same: the comparison is by value. -/
theorem same_int_ne (m : Mem) {a b : Int} (h : a ≠ b) : AtomicSame m (.int a) (.int b) m false := by
  simpa [h] using (AtomicSame.int (m := m) (a := a) (b := b))

theorem getBytes_cell (x : Int) (w : Bool) {ty : DeclTy} :
    Mem.getBytes (cell x w ty) 0 (Chunk.int 4 true).size = (bytesOfInt 4 x).map .int := by
  have hl : (bytesOfInt 4 x).length = 4 := by simp [bytesOfInt]
  match h : bytesOfInt 4 x, hl with
  | [a, b, c, d], _ => simp [Mem.getBytes, cell, blk0, h, Chunk.size, List.range, List.range.loop]

theorem intBytes_ints (m : Mem) : ∀ l : List (BitVec 8), m.intBytes (l.map .int) = some l
  | [] => rfl
  | a :: l => by
    have ih := intBytes_ints m l
    simp only [Mem.intBytes, List.map_cons, List.mapM_cons, Mem.intByte] at ih ⊢
    rw [ih]; rfl

theorem exposeInts_eq {m m' : Mem} : ∀ {l : List (BitVec 8)}, Mem.ExposeFrags m (l.map .int) m' → m' = m
  | [], h => by cases h; rfl
  | _ :: _, h => by
    cases h with
    | other _ h => exact exposeInts_eq h

/-- Every load of an `int` cell reads its value, and changes nothing. -/
theorem load_cell_val {m : Mem} {b b' : BlockId} {x : Int} {w : Bool} {ty : DeclTy} {al off : Nat} {m' : Mem} {v : Val}
    (hb : m.blocks b = some (cell x w ty)) (h : m.Load (.int 4 true) al (.blk b 0 .whole) b' off m' v) :
    v = .int (intOfBytes true (bytesOfInt 4 x)) ∧ m' = m ∧ b' = b ∧ off = 0 := by
  cases h with
  | mk hr hb' hd =>
    cases hr with
    | blk hb₀ =>
      rw [hb] at hb'; cases hb'
      rw [getBytes_cell] at hd
      cases hd with
      | int he hi =>
        rw [intBytes_ints] at hi; cases hi; exact ⟨rfl, exposeInts_eq he, rfl, rfl⟩
      | indet _ _ _ hi => rw [intBytes_ints] at hi; cases hi

/-- Every read (`Mem.LoadV`, as `Mem.ALoad`) of an `int` cell reads its
value, and changes nothing: its bytes are determinate, so nothing is
picked. -/
theorem loadV_cell_val {m : Mem} {b b' : BlockId} {x : Int} {w : Bool} {ty : DeclTy} {al off : Nat} {m' : Mem} {v : Val}
    (hb : m.blocks b = some (cell x w ty)) (h : m.LoadV (.int 4 true) al (.blk b 0 .whole) b' off m' v) :
    v = .int (intOfBytes true (bytesOfInt 4 x)) ∧ m' = m ∧ b' = b ∧ off = 0 := by
  obtain ⟨_, _, h0⟩ := h.toLoad
  obtain ⟨hv0, -, rfl, rfl⟩ := load_cell_val hb h0
  exact load_cell_val hb (loadV_det h h0 (by rw [hv0]; simp) (by rw [hv0]; simp))

/-- A failed compare-exchange's copy of the cell at block 0 into the cell
at block 1. -/
theorem writeBackCell {m : Mem} {x y : Int} {ty₀ ty₁ : DeclTy} (hb0 : m.blocks 0 = some (cell x true ty₀))
    (hb1 : m.blocks 1 = some (cell y true ty₁)) (hc : (cell y true ty₁).constFree = true := by decide +kernel) :
    m.CasWriteBack 0 0 (Chunk.int 4 true).size 1 0 (stored m 1 (cell y true ty₁) x) :=
  ⟨_, _, hb0, hb1, Block.writableBytes_of_constFree rfl hc _ _, by rw [stored, getBytes_cell]⟩

/-- A compare-exchange that finds the expected value stores the desired
one and yields 1, in one access labelled with the success order, after
the read of `e` (block 1), which the label has too. -/
theorem cas_success :
    AtomicStep ctxA (casR false .acqRel .acquire 7) (aMem 5 5)
      (.casOk .acqRel 0 0 4 (.int 5) (.int 7) 1 0 (.int 5)) (.val (.int 1) []) (stored (aMem 5 5) 0 (acell 5) 7) := by
  have h := AtomicStep.casOk (X := ctxA) (obj := lv aIntTy) (ex := lv intTy) (des := vE) (weak := false)
    (so := .acqRel) (fo := .acquire) (ty := intTy) (f₁ := []) (d := .int 7)
    rfl accNV_aInt rfl acc_int (noConflict_first []) (loadE 5 5 0 (aMem 5 5) rfl) (same_int _ _)
    ⟨loadVX 5 5 0, storeCell (m := aMem 5 5) (b := 0) (x := 5) rfl 7⟩
  rw [int5] at h; exact h

/-- `release` on success with `acquire` on failure is allowed (GCC's
policy, which ranks the two together; 7.17.7.4p2 forbids only a
`release` or `acq_rel` failure order): the compare-exchange steps, its
label carrying the success order (`frontend_cas_fences` has the node). -/
theorem cas_release_acquire :
    casOrdersOk .release .acquire = true ∧
    AtomicStep ctxA (casR false .release .acquire 7) (aMem 5 5)
      (.casOk .release 0 0 4 (.int 5) (.int 7) 1 0 (.int 5)) (.val (.int 1) []) (stored (aMem 5 5) 0 (acell 5) 7) := by
  refine ⟨rfl, ?_⟩
  have h := AtomicStep.casOk (X := ctxA) (obj := lv aIntTy) (ex := lv intTy) (des := vE) (weak := false)
    (so := .release) (fo := .acquire) (ty := intTy) (f₁ := []) (d := .int 7)
    rfl accNV_aInt rfl acc_int (noConflict_first []) (loadE 5 5 0 (aMem 5 5) rfl) (same_int _ _)
    ⟨loadVX 5 5 0, storeCell (m := aMem 5 5) (b := 0) (x := 5) rfl 7⟩
  rw [int5] at h; exact h

/-- A compare-exchange that finds another value: in one step, the atomic
read with the failure order, then the ordinary store of the value read
into `e`, and the value 0; `x` is unchanged. The label has both
accesses. -/
theorem cas_failure :
    AtomicStep ctxA (casR false .seqCst .relaxed 7) (aMem 5 3)
      (.casFail .relaxed 0 0 4 (.int 5) 1 0 (.int 3)) (.val (.int 0) []) (stored (aMem 5 3) 1 (cell 3) 5) ∧
    (stored (aMem 5 3) 1 (cell 3) 5).blocks 0 = some (acell 5) ∧
    (stored (aMem 5 3) 1 (cell 3) 5).blocks 1 = some (cell 5) := by
  refine ⟨?_, rfl, stored_blocks 5⟩
  have h := AtomicStep.casFail (X := ctxA) (obj := lv aIntTy) (ex := lv intTy) (des := vE) (weak := false) (wb := false)
    (so := .seqCst) (fo := .relaxed) (ty := intTy) (f₁ := []) (d := .int 7)
    rfl accNV_aInt rfl acc_int (noConflict_first []) (loadVX 5 3 0) ⟨_, rfl, (by writable_bytes)⟩ (loadE 5 3 0 (aMem 5 3) rfl)
    (same_int_ne _ (by decide)) (.inl rfl) (fun h => by cases h) (writeBackCell rfl rfl)
  rw [int5] at h; exact h

/-- `__sync_val_compare_and_swap(&x, e, d)`'s node: a strong `seq_cst`
compare-exchange with write-back (lean-c-frontend 88eb88a, #163), whose
result the frontend reads from `e` (block 1). -/
def casRW (d : Int) : RExpr :=
  .op (.atomicCompareExchange (lv aIntTy) (lv intTy) vE false .seqCst .seqCst false true) intTy
    [.loc (.blk 0 0 .whole) [], .loc (.blk 1 0 .whole) [], .val (.int d) []]

/-- **A compare-exchange with write-back that succeeds** (`casOkWB`):
`x` (block 0) holds 5, as `e` (block 1) does; `e` gets the bytes of `x`'s
old value 5, then `x` gets 7, and the value is 1. So `e` holds the old
value, which `__sync_val_compare_and_swap` returns. -/
theorem cas_writeback_success :
    AtomicStep ctxA (casRW 7) (aMem 5 5)
      (.casOk .seqCst 0 0 4 (.int 5) (.int 7) 1 0 (.int 5)) (.val (.int 1) [])
        (stored (stored (aMem 5 5) 1 (cell 5) 5) 0 (acell 5) 7) ∧
    (stored (stored (aMem 5 5) 1 (cell 5) 5) 0 (acell 5) 7).blocks 0 = some (acell 7) ∧
    (stored (stored (aMem 5 5) 1 (cell 5) 5) 0 (acell 5) 7).blocks 1 = some (cell 5) := by
  refine ⟨?_, stored_blocks 7, by simp [stored, Mem.update, setBytes_cell]⟩
  have h := AtomicStep.casOkWB (X := ctxA) (obj := lv aIntTy) (ex := lv intTy) (des := vE) (weak := false)
    (so := .seqCst) (fo := .seqCst) (ty := intTy) (f₁ := []) (d := .int 7)
    rfl accNV_aInt rfl acc_int (noConflict_first []) (loadE 5 5 0 (aMem 5 5) rfl) (same_int _ _)
    (writeBackCell rfl rfl)
    ⟨loadVX 5 5 0, storeCell (m := stored (aMem 5 5) 1 (cell 5) 5) (b := 0) (x := 5) (by simp [stored, Mem.update]; rfl) 7⟩
  rw [int5] at h; exact h

/-- **A compare-exchange with write-back that fails** (`casFail`, as
without write-back): `x` holds 5, `e` 3; `e` gets 5, `x` is unchanged,
and the value is 0, so `e` holds the old value either way. -/
theorem cas_writeback_failure :
    AtomicStep ctxA (casRW 7) (aMem 5 3)
      (.casFail .seqCst 0 0 4 (.int 5) 1 0 (.int 3)) (.val (.int 0) []) (stored (aMem 5 3) 1 (cell 3) 5) ∧
    (stored (aMem 5 3) 1 (cell 3) 5).blocks 0 = some (acell 5) ∧
    (stored (aMem 5 3) 1 (cell 3) 5).blocks 1 = some (cell 5) := by
  refine ⟨?_, rfl, stored_blocks 5⟩
  have h := AtomicStep.casFail (X := ctxA) (obj := lv aIntTy) (ex := lv intTy) (des := vE) (weak := false) (wb := true)
    (so := .seqCst) (fo := .seqCst) (ty := intTy) (f₁ := []) (d := .int 7)
    rfl accNV_aInt rfl acc_int (noConflict_first []) (loadVX 5 3 0) ⟨_, rfl, (by writable_bytes)⟩ (loadE 5 3 0 (aMem 5 3) rfl)
    (same_int_ne _ (by decide)) (.inl rfl) (fun h => by cases h) (writeBackCell rfl rfl)
  rw [int5] at h; exact h

/-- A strong compare-exchange that finds the expected value does not
fail (7.17.7.4p5: only the weak ones fail spuriously). -/
theorem cas_strong_no_spurious :
    ¬ ∃ acc m', AtomicStep ctxA (casR false .seqCst .seqCst 7) (aMem 5 5) acc (.val (.int 0) []) m' := by
  rintro ⟨_, _, h⟩
  cases h with
  | casFail _ hacc _ hex _ hl _ he hs hw =>
    rw [show atomicAccessNV ctxA.L.target (ctxA.L.enums ctxA.act.unit) (lv aIntTy).ty = some (.int 4 true, 4) from rfl] at hacc
    rw [show accessOf ctxA.L.target (ctxA.L.enums ctxA.act.unit) (lv intTy).ty = some (.int 4 true, 4) from rfl] at hex
    cases hacc; cases hex
    obtain ⟨rfl, rfl, -, -⟩ := loadV_cell_val (m := aMem 5 5) (b := 0) rfl hl
    obtain ⟨rfl, rfl, -, -⟩ := load_cell_val (m := aMem 5 5) (b := 1) rfl he
    cases hs
    simp at hw

/-- A compare-exchange that finds another value stores nothing: it has
no successful step. -/
theorem cas_mismatch_no_store :
    ¬ ∃ acc m', AtomicStep ctxA (casR false .seqCst .seqCst 7) (aMem 5 3) acc (.val (.int 1) []) m' := by
  rintro ⟨_, _, h⟩
  cases h with
  | casOk _ hacc _ hex _ he hs hm =>
    rw [show atomicAccessNV ctxA.L.target (ctxA.L.enums ctxA.act.unit) (lv aIntTy).ty = some (.int 4 true, 4) from rfl] at hacc
    rw [show accessOf ctxA.L.target (ctxA.L.enums ctxA.act.unit) (lv intTy).ty = some (.int 4 true, 4) from rfl] at hex
    cases hacc; cases hex
    obtain ⟨hl, -⟩ := hm
    obtain ⟨rfl, rfl, -, -⟩ := loadV_cell_val (m := aMem 5 3) (b := 0) rfl hl
    obtain ⟨rfl, rfl, -, -⟩ := load_cell_val (m := aMem 5 3) (b := 1) rfl he
    cases hs

/-- Pointers are compared as `==` compares them (`Mem.PtrEq`): `&a[0]`
and `&a[0]` are the same, `&a[0]` and `&a[1]` are not. -/
theorem cas_ptr_same :
    (∃ m', AtomicSame (aMem 5 0) (.ptr (.blk 3 0 .whole)) (.ptr (.blk 3 0 .whole)) m' true) ∧
    (∃ m', AtomicSame (aMem 5 0) (.ptr (.blk 3 0 .whole)) (.ptr (.blk 3 4 .whole)) m' false) :=
  ⟨⟨_, .ptr (.sameBlock ⟨_, rfl, rfl⟩)⟩, ⟨_, .ptr (.sameBlock ⟨_, rfl, rfl⟩)⟩⟩

/-- A pointer object holding a pointer to block `b` at offset `o`, of
declared type `ty` (by default `int *`). -/
def ptrCellTo (b : BlockId) (o : Nat) (ty : DeclTy := fixTy (fxPtr intTy)) : Block :=
  { blk0 ty 8 8 (.object true) .unit none false with
    contents := fun i => if i < 8 then .frag (.blk b o .whole) i else .undef }

theorem wholePtr_cellTo (b : BlockId) (o : Nat) {ty : DeclTy} :
    Mem.wholePtr (Mem.getBytes (ptrCellTo b o ty) 0 Chunk.ptr.size) = some (.blk b o .whole) := by
  simp [Mem.wholePtr, Mem.getBytes, ptrCellTo, blk0, Chunk.size, List.range, List.range.loop]

/-- Block 0 `_Atomic(int *) x = a + 4`, one past the end of `int a[4]`
(block 3, at 0x100); block 1 `int *e = &y`, with `int y` (block 4) at
0x110, just after `a`. -/
def pMem : Mem :=
  { blocks := fun b =>
      if b = 0 then some (ptrCellTo 3 16 (fixTy aPtrTy)) else if b = 1 then some (ptrCellTo 4 0)
      else if b = 3 then some { arrBlk with addr := some 0x100, exposed := true }
      else if b = 4 then some (blk0 fxInt 4 4 (.object true) .unit (some 0x110) true)
      else none,
    next := 5, clock := 1, retMasks := [], handoffViews := [], vaSlots := fun _ _ => none, ambRep := id, vaLive := fun _ _ => false }

/-- `atomic_compare_exchange_strong(&x, &e, a)` in `pMem`: `x` and `e`
have the same address and different provenance, so they compare the same
(`Mem.PtrEq.known`) and the exchange succeeds; the label records both
values read, the object's `a + 4` and `*expected`'s `&y`. -/
theorem cas_ptr_provenance :
    ∃ m', AtomicStep ctxA (.op (.atomicCompareExchange (lv aPtrTy) (lv ptrTy) vE false .seqCst .seqCst false false) intTy
        [.loc (.blk 0 0 .whole) [], .loc (.blk 1 0 .whole) [], .val (.ptr (.blk 3 0 .whole)) []]) pMem
      (.casOk .seqCst 0 0 8 (.ptr (.blk 3 16 .whole)) (.ptr (.blk 3 0 .whole)) 1 0 (.ptr (.blk 4 0 .whole))) (.val (.int 1) []) m' :=
  ⟨_, AtomicStep.casOk (X := ctxA) (obj := lv aPtrTy) (ex := lv ptrTy) (des := vE) (weak := false) (so := .seqCst)
    (fo := .seqCst) (ty := intTy) (f₁ := []) (f₂ := []) (f₃ := []) (d := .ptr (.blk 3 0 .whole)) (m := pMem) (m₁ := pMem)
    (m₂ := pMem) (v := .ptr (.blk 3 16 .whole)) (e := .ptr (.blk 4 0 .whole)) rfl accNV_aPtr rfl rfl (noConflict_first [])
    (.mk (.blk rfl rfl rfl (by decide) (al8 rfl rfl)) rfl (.ptrWhole (wholePtr_cellTo 4 0)))
    (.ptr (p := .blk 3 16 .whole) (q := .blk 4 0 .whole)
      (show pMem.PtrEq (.blk 3 16 .whole) (.blk 4 0 .whole) true from
        .known (a₁ := 0x110) (a₂ := 0x110) ⟨_, rfl, rfl⟩ ⟨_, rfl, rfl⟩ (fun _ _ _ _ _ h => by cases h.1; cases h.2) rfl rfl))
    ⟨.ofLoad (.mk (.blk rfl rfl rfl (by decide) (al8 rfl rfl)) rfl (.ptrWhole (wholePtr_cellTo 3 16))) (by simp),
     .mk (.blk rfl rfl rfl (by decide) (al8 rfl rfl)) rfl (by writable_bytes) rfl⟩⟩

/-- **With write-back, `*expected` gets the object's provenance**
(`casOkWB`): `__sync_val_compare_and_swap(&x, e, a)` in `pMem`, where `x`
(`a + 4`) and `e` (`&y`) have the same address and different provenance,
succeeds, and before `a` is stored, `x`'s bytes are copied into `e`: `e`
then holds `a + 4`, the old value with `x`'s provenance, not `&y` (which
`casOk` leaves), so the value `__sync_val_compare_and_swap` returns
points into `a`. -/
theorem cas_writeback_provenance :
    ∃ m', AtomicStep ctxA (.op (.atomicCompareExchange (lv aPtrTy) (lv ptrTy) vE false .seqCst .seqCst false true) intTy
        [.loc (.blk 0 0 .whole) [], .loc (.blk 1 0 .whole) [], .val (.ptr (.blk 3 0 .whole)) []]) pMem
      (.casOk .seqCst 0 0 8 (.ptr (.blk 3 16 .whole)) (.ptr (.blk 3 0 .whole)) 1 0 (.ptr (.blk 4 0 .whole))) (.val (.int 1) []) m' ∧
      ∃ blk, m'.blocks 1 = some blk ∧ Mem.getBytes blk 0 8 = Mem.getBytes (ptrCellTo 3 16) 0 8 := by
  refine ⟨_, AtomicStep.casOkWB (X := ctxA) (obj := lv aPtrTy) (ex := lv ptrTy) (des := vE) (weak := false) (so := .seqCst)
    (fo := .seqCst) (ty := intTy) (f₁ := []) (f₂ := []) (f₃ := []) (d := .ptr (.blk 3 0 .whole)) (m := pMem) (m₁ := pMem)
    (m₂ := pMem) (v := .ptr (.blk 3 16 .whole)) (e := .ptr (.blk 4 0 .whole)) rfl accNV_aPtr rfl rfl (noConflict_first [])
    (.mk (.blk rfl rfl rfl (by decide) (al8 rfl rfl)) rfl (.ptrWhole (wholePtr_cellTo 4 0)))
    (.ptr (p := .blk 3 16 .whole) (q := .blk 4 0 .whole)
      (show pMem.PtrEq (.blk 3 16 .whole) (.blk 4 0 .whole) true from
        .known (a₁ := 0x110) (a₂ := 0x110) ⟨_, rfl, rfl⟩ ⟨_, rfl, rfl⟩ (fun _ _ _ _ _ h => by cases h.1; cases h.2) rfl rfl))
    ⟨ptrCellTo 3 16 (fixTy aPtrTy), ptrCellTo 4 0, rfl, rfl, (by writable_bytes), rfl⟩
    ⟨.ofLoad (.mk (.blk rfl rfl rfl (by decide) (al8 rfl rfl)) rfl (.ptrWhole (wholePtr_cellTo 3 16))) (by simp),
     .mk (.blk rfl rfl rfl (by decide) (al8 rfl rfl)) rfl (by writable_bytes) rfl⟩, _, rfl, ?_⟩
  decide

/-- Block 0 `_Atomic(int *) x` whose bytes are the integer 0x200 (an
address stored through an integer, designating no exposed object); block
1 `int *e = a`; block 3 the array `a`, exposed at 0x100. -/
def iX : Block :=
  { blk0 (fixTy aPtrTy) 8 8 (.object true) .unit none false with
    contents := fun i => if i < 8 then .int ((bytesOfInt 8 0x200).getD i 0) else .undef }

def iMem : Mem :=
  { blocks := fun b =>
      if b = 0 then some iX
      else if b = 1 then some (ptrCellTo 3 0)
      else if b = 3 then some { arrBlk with addr := some 0x100, exposed := true }
      else none,
    next := 4, clock := 1, retMasks := [], handoffViews := [], vaSlots := fun _ _ => none, ambRep := id, vaLive := fun _ _ => false }

theorem revealInts (m : Mem) : ∀ l : List (BitVec 8), Mem.RevealFrags m (l.map .int) m
  | [] => .nil
  | _ :: l => .other (fun _ _ h => by cases h) (revealInts m l)

/-- `atomic_compare_exchange_strong(&x, &e, a)` in `iMem` fails (0x200 is
not `a`'s address), and the write-back copies `x`'s bytes into `e`: the
integer bytes, not the pointer `x` was read as (an address with no
provenance, `Mem.Decode.ptrInts`) re-encoded as pointer fragments
(7.17.7.4p4: `memcpy`). Read back once an object at 0x200 is exposed, they
would designate it, as `x`'s bytes would. -/
theorem cas_ptr_writeback_bytes :
    ∃ v m', AtomicStep ctxA (.op (.atomicCompareExchange (lv aPtrTy) (lv ptrTy) vE false .seqCst .seqCst false false) intTy
        [.loc (.blk 0 0 .whole) [], .loc (.blk 1 0 .whole) [], .val (.ptr (.blk 3 0 .whole)) []]) iMem
      (.casFail .seqCst 0 0 8 v 1 0 (.ptr (.blk 3 0 .whole))) (.val (.int 0) []) m' ∧
      ∃ blk, m'.blocks 1 = some blk ∧ Mem.getBytes blk 0 8 = (bytesOfInt 8 0x200).map .int := by
  have hbs : Mem.getBytes iX 0 Chunk.ptr.size = (bytesOfInt 8 0x200).map .int := by decide
  have hnc : ∀ b blk a, ¬ Mem.Cand iMem (BitVec.ofNat 64 (natOfBytes (bytesOfInt 8 0x200))).toNat b blk a := by
    intro b blk a ⟨hb, _, _, _, ha, h1, h2⟩
    simp only [iMem] at hb
    split at hb
    · cases hb; simp [iX, blk0] at ha
    · split at hb
      · cases hb; simp [ptrCellTo, blk0] at ha
      · split at hb
        · cases hb; simp [arrBlk, blk0] at ha h2; subst ha; revert h2; decide
        · cases hb
  have hw : Mem.wholePtr (Mem.getBytes iX 0 Chunk.ptr.size) = none := by rw [hbs]; decide
  have hsz : (casChunk Chunk.ptr).size = Chunk.ptr.size := rfl
  refine ⟨_, _, AtomicStep.casFail (X := ctxA) (f₁ := []) (f₂ := []) (f₃ := []) (c := .ptr) (al := 8) (al' := 8)
    rfl accNV_aPtr rfl rfl (noConflict_first [])
    (.ofLoad (.mk (.blk rfl rfl rfl (by decide) (al8 rfl rfl)) rfl
      (.ptrInts (m' := iMem) hw (by rw [hsz, hbs]; exact revealInts _ _) (by rw [hsz, hbs]; exact intBytes_ints _ _)
        (.none hnc))) (by simp))
    ⟨_, rfl, (by writable_bytes)⟩ (.mk (.blk rfl rfl rfl (by decide) (al8 rfl rfl)) rfl (.ptrWhole (wholePtr_cellTo 3 0)))
    (.ptr (.known (a₁ := 0x200) (a₂ := 0x100) trivial ⟨_, rfl, rfl⟩ (fun _ _ _ _ _ h => by cases h.1) (by decide) rfl))
    (.inl rfl) (fun h => by cases h) ⟨iX, ptrCellTo 3 0, rfl, rfl, (by writable_bytes), rfl⟩, _, rfl, ?_⟩
  rw [← hbs]; decide

/-- A weak one may fail even so (7.17.7.4p5). -/
theorem cas_weak_spurious :
    AtomicStep ctxA (casR true .seqCst .seqCst 7) (aMem 5 5)
      (.casFail .seqCst 0 0 4 (.int 5) 1 0 (.int 5)) (.val (.int 0) []) (stored (aMem 5 5) 1 (cell 5) 5) := by
  have h := AtomicStep.casFail (X := ctxA) (obj := lv aIntTy) (ex := lv intTy) (des := vE) (weak := true) (wb := false)
    (so := .seqCst) (fo := .seqCst) (ty := intTy) (f₁ := []) (d := .int 7)
    rfl accNV_aInt rfl acc_int (noConflict_first []) (loadVX 5 5 0) ⟨_, rfl, (by writable_bytes)⟩ (loadE 5 5 0 (aMem 5 5) rfl)
    (same_int _ _) (.inr rfl) (fun h => by cases h) (writeBackCell rfl rfl)
  rw [int5] at h; exact h

/-- No block of `aMem` has a volatile bit, so no access to one touches
a volatile bit (`AtomicUBSome.volExpected`). -/
theorem aMem_noTouch {x e : Int} {t : QualType} {b : BlockId} {blk : Block} {off n : Nat}
    (hb : (aMem x e).blocks b = some blk) : ¬ VolTouch ctxA (some (lv t)) blk off n (fun _ => 255) := by
  have hv : blk.volFree = true := by
    simp only [aMem] at hb; split at hb <;> (try split at hb) <;> (try split at hb) <;> (try split at hb) <;>
      (try split at hb) <;> (try split at hb) <;> cases hb <;> rfl
  intro h
  have hn : (some (lv t)).bind (namedObj ctxA) = none := rfl
  unfold VolTouch at h; rw [hn] at h
  exact Block.not_volBits_of_volFree hv _ _ _ h

/-- With `*expected` writable, that weak exchange's failure is no
undefined behaviour: the write-back has a result, so
`AtomicUBSome.casFailBack` does not apply (the converse of
`cas_weak_readonly_ub`). -/
theorem cas_weak_writable_no_ub : ¬ AtomicUBSome ctxA (casR true .seqCst .seqCst 7) (aMem 5 5) := by
  intro h
  cases h with
  | casFailBack _ hacc _ hex _ hl _ he hs _ hnw =>
    rw [show atomicAccessNV ctxA.L.target (ctxA.L.enums ctxA.act.unit) (lv aIntTy).ty = some (.int 4 true, 4) from rfl] at hacc
    rw [show accessOf ctxA.L.target (ctxA.L.enums ctxA.act.unit) (lv intTy).ty = some (.int 4 true, 4) from rfl] at hex
    cases hacc; cases hex
    obtain ⟨rfl, rfl, rfl, rfl⟩ := loadV_cell_val (m := aMem 5 5) (b := 0) rfl hl
    obtain ⟨rfl, rfl, rfl, rfl⟩ := load_cell_val (m := aMem 5 5) (b := 1) rfl he
    cases hs
    exact hnw ⟨_, writeBackCell rfl rfl⟩
  | volExpected _ _ _ _ hb hv => exact aMem_noTouch hb hv
  | pickedCas hp =>
    obtain ⟨_, _, _, _, _, xs, hacc, -, hsz, hm, hres, hpk⟩ := hp
    rw [show atomicAccessNV ctxA.L.target (ctxA.L.enums ctxA.act.unit) (lv aIntTy).ty = some (.int 4 true, 4) from rfl] at hacc
    cases hacc; cases hres
    exact aMem_noPick hm (by simp [Chunk.size] at hsz; omega) hpk

/-- The failure order may not be `release` or `acq_rel`, nor stronger
than the success order (7.17.7.4p2): no step, succeeding or failing. -/
theorem cas_order_ub :
    (¬ ∃ acc r m', AtomicStep ctxA (casR false .seqCst .release 7) (aMem 5 5) acc r m') ∧
    (¬ ∃ acc r m', AtomicStep ctxA (casR false .seqCst .acqRel 7) (aMem 5 3) acc r m') ∧
    (¬ ∃ acc r m', AtomicStep ctxA (casR false .relaxed .acquire 7) (aMem 5 5) acc r m') ∧
    (¬ ∃ acc r m', AtomicStep ctxA (casR true .release .seqCst 7) (aMem 5 3) acc r m') ∧
    AtomicRedex T #[] (casR false .seqCst .release 7) := by
  refine ⟨?_, ?_, ?_, ?_, ⟨by simp [RExpr.done], ⟨_, _, _, rfl, rfl, rfl⟩⟩⟩ <;>
    rintro ⟨_, _, _, h⟩ <;> cases h with
    | casOk ho => exact absurd ho (by decide)
    | casFail ho => exact absurd ho (by decide)

/-- A compare-exchange that reads an indeterminate value of a
`register`-like object (which picks nothing, `indetRCell`) has no step. -/
theorem cas_indet_ub :
    ¬ ∃ acc r m', AtomicStep ctxA (casR false .seqCst .seqCst 7) (aMem 5 5 0 (some indetRCell)) acc r m' := by
  have hn : ∀ m : Mem, m.intBytes (Mem.getBytes indetRCell 0 (casChunk (Chunk.int 4 true)).size) = none := fun _ => rfl
  rintro ⟨_, _, _, h⟩
  cases h with
  | casOk _ hacc _ _ _ _ hs hm =>
    rw [show atomicAccessNV ctxA.L.target (ctxA.L.enums ctxA.act.unit) (lv aIntTy).ty = some (.int 4 true, 4) from rfl] at hacc
    cases hacc
    obtain ⟨hl, -⟩ := hm
    replace hl := loadV_regLike hl rfl rfl
    cases hl with
    | mk hr hb hd =>
      cases hr with
      | blk hb₀ =>
        simp [aMem] at hb; subst hb
        cases hd with
        | int _ hi => rw [hn] at hi; cases hi
        | indet => cases hs
  | casFail _ hacc _ _ _ hl _ _ hs =>
    rw [show atomicAccessNV ctxA.L.target (ctxA.L.enums ctxA.act.unit) (lv aIntTy).ty = some (.int 4 true, 4) from rfl] at hacc
    cases hacc
    replace hl := loadV_regLike hl rfl rfl
    cases hl with
    | mk hr hb hd =>
      cases hr with
      | blk hb₀ =>
        simp [aMem] at hb; subst hb
        cases hd with
        | int _ hi => rw [hn] at hi; cases hi
        | indet => cases hs

/-- On an object defined `const`, a compare-exchange is undefined, even
one that would fail (7.17.7.4p3, 6.7.3p6). -/
theorem cas_readonly_ub :
    ¬ ∃ acc r m', AtomicStep ctxA (casR false .seqCst .seqCst 7) (aMem 5 3 0 (some (acell 5 false))) acc r m' := by
  rintro ⟨_, _, _, h⟩
  cases h with
  | casOk _ hacc _ hex _ he hs hm =>
    rw [show atomicAccessNV ctxA.L.target (ctxA.L.enums ctxA.act.unit) (lv aIntTy).ty = some (.int 4 true, 4) from rfl] at hacc
    rw [show accessOf ctxA.L.target (ctxA.L.enums ctxA.act.unit) (lv intTy).ty = some (.int 4 true, 4) from rfl] at hex
    cases hacc; cases hex
    obtain ⟨hl, -⟩ := hm
    obtain ⟨rfl, rfl, -, -⟩ := loadV_cell_val (m := aMem 5 3 0 (some (acell 5 false))) (b := 0) rfl hl
    obtain ⟨rfl, rfl, -, -⟩ := load_cell_val (m := aMem 5 3 0 (some (acell 5 false))) (b := 1) rfl he
    cases hs
  | casFail _ hacc _ _ _ hl hw =>
    rw [show atomicAccessNV ctxA.L.target (ctxA.L.enums ctxA.act.unit) (lv aIntTy).ty = some (.int 4 true, 4) from rfl] at hacc
    cases hacc
    obtain ⟨-, -, rfl, -⟩ := loadV_cell_val (m := aMem 5 3 0 (some (acell 5 false))) (b := 0) rfl hl
    obtain ⟨_, hb, hw⟩ := hw
    simp [aMem] at hb; subst hb; exact absurd hw.1 (by decide)

/-- `_Atomic _Bool x` (block 0) holding 0, and `_Bool e` (block 1) whose
byte is 2, written through an `unsigned char *`: the compare-exchange
compares the bytes (7.17.7.4p3, NOTE p4), not `_Bool` values (byte 2 has
none, 6.2.6.1p5), so it fails and copies the byte 0 into `e`
(`casChunk`). -/
def bMem : Mem :=
  { blocks := fun b =>
      if b = 0 then some (blk0 (fixTy (.mk (.atomic (.int .bool) 1 1) {} none)) 1 1 (.object true) .unit none false (.int 0))
      else if b = 1 then some (blk0 (fixTy (fxQ .bool)) 1 1 (.object true) .unit none false (.int 2))
      else none,
    next := 2, clock := 1, retMasks := [], handoffViews := [], vaSlots := fun _ _ => none, ambRep := id, vaLive := fun _ _ => false }

theorem al1 {m : Mem} {b : BlockId} : Mem.Aligned m (.blk b 0 .whole) 1 := by
  simp [Mem.Aligned, Nat.mod_one]

theorem cas_bool_bytes :
    ∃ m', AtomicStep ctxA (.op (.atomicCompareExchange (lv (.mk (.atomic (.int .bool) 1 1) {} none)) (lv SemTestsVolatile.boolTy) vE false .seqCst
        .seqCst false false) intTy [.loc (.blk 0 0 .whole) [], .loc (.blk 1 0 .whole) [], .val (.int 1) []]) bMem
      (.casFail .seqCst 0 0 1 (.int 0) 1 0 (.int 2)) (.val (.int 0) []) m' :=
  ⟨_, AtomicStep.casFail (X := ctxA) (f₁ := []) (f₂ := []) (f₃ := []) (c := .bool) (al := 1) (al' := 1)
    (m₁ := bMem) (m₂ := bMem) (m₃ := bMem) (v := .int 0) (e := .int 2) rfl rfl rfl rfl (noConflict_first [])
    (.ofLoad (.mk (.blk rfl rfl rfl (by decide) al1) rfl (.int (ints := [0]) (exposeInts _ [0]) rfl)) (by simp)) ⟨_, rfl, (by writable_bytes)⟩
    (.mk (.blk rfl rfl rfl (by decide) al1) rfl (.int (ints := [2]) (exposeInts _ [2]) rfl))
    (same_int_ne _ (by decide)) (.inl rfl) (fun h => by cases h) ⟨_, _, rfl, rfl, (by writable_bytes), rfl⟩⟩

/-- A weak compare-exchange whose `*expected` is read-only (block 4, an
`int` 5 defined `const`) and holds the object's value: it may succeed
(`casOk` writes only the object), but it may also fail spuriously
(7.17.7.4p5), and that failure's store into `*expected` is undefined
(6.7.3p6), so the operation is undefined (`AtomicUBSome.casFailBack`). -/
def casRO : RExpr :=
  .op (.atomicCompareExchange (lv aIntTy) (lv intTy) vE true .seqCst .seqCst false false) intTy
    [.loc (.blk 0 0 .whole) [], .loc (.blk 4 0 .whole) [], .val (.int 7) []]

theorem cas_weak_readonly_ub :
    (∃ acc r' m', AtomicStep ctxA casRO (aMem 5 0) acc r' m') ∧ AtomicUBSome ctxA casRO (aMem 5 0) := by
  have hx := loadVX 5 0 0
  have he := loadE 5 0 0 (aMem 5 0) rfl
  rw [int5] at hx
  have h4 : (aMem 5 0).Load (.int 4 true) 4 (.blk 4 0 .whole) 4 0 (aMem 5 0) (.int 5) := by
    have : (aMem 5 0).Load (.int 4 true) 4 (.blk 4 0 .whole) 4 0 (aMem 5 0) (.int (intOfBytes true (bytesOfInt 4 5))) :=
      .mk (.blk rfl rfl rfl (by simp [cell, blk0, Chunk.size]) (al4 rfl rfl)) rfl (.int (exposeInts _ (bytesOfInt 4 5)) rfl)
    rw [int5] at this; exact this
  refine ⟨⟨_, _, _, AtomicStep.casOk (X := ctxA) (f₁ := []) (f₂ := []) (f₃ := []) (d := .int 7) rfl accNV_aInt
    rfl acc_int (noConflict_first []) h4 (same_int _ _) ⟨hx, storeCell rfl 7⟩⟩, ?_⟩
  exact .casFailBack (f₁ := []) (f₂ := []) (f₃ := []) rfl accNV_aInt rfl acc_int (noConflict_first []) hx
    ⟨_, rfl, (by writable_bytes)⟩ h4 (same_int _ _) (.inr rfl) (fun ⟨_, _, _, _, hb, hw, _⟩ => by
      simp [aMem] at hb; subst hb; exact absurd hw.1 (by decide))

/-- A hand-built `writeBack = true` compare-exchange node (the shape of
`__sync_val_compare_and_swap(&x, e, 7)`'s, though the frontend's
`*expected` is a writable compound literal of its own, `e` being passed
by value) with `*expected` read-only (block 4, an `int` 5 defined
`const`) and holding the object's value: a strong exchange whose
comparison is equal selects success (7.17.7.4p5), and its success's
copy into `*expected` is undefined (6.7.3p6, `AtomicUBSome.casOkWBBack`;
`casFailBack` does not apply: a strong exchange that finds the value does
not fail). -/
def casRWRO : RExpr :=
  .op (.atomicCompareExchange (lv aIntTy) (lv intTy) vE false .seqCst .seqCst false true) intTy
    [.loc (.blk 0 0 .whole) [], .loc (.blk 4 0 .whole) [], .val (.int 7) []]

theorem cas_writeback_readonly_ub : AtomicUBSome ctxA casRWRO (aMem 5 0) := by
  have hx := loadX 5 0 0
  rw [int5] at hx
  have h4 : (aMem 5 0).Load (.int 4 true) 4 (.blk 4 0 .whole) 4 0 (aMem 5 0) (.int 5) := by
    have : (aMem 5 0).Load (.int 4 true) 4 (.blk 4 0 .whole) 4 0 (aMem 5 0) (.int (intOfBytes true (bytesOfInt 4 5))) :=
      .mk (.blk rfl rfl rfl (by simp [cell, blk0, Chunk.size]) (al4 rfl rfl)) rfl (.int (exposeInts _ (bytesOfInt 4 5)) rfl)
    rw [int5] at this; exact this
  exact .casOkWBBack (f₁ := []) (f₂ := []) (f₃ := []) rfl accNV_aInt rfl acc_int (noConflict_first []) (Mem.LoadV.ofLoad hx (by simp)) h4
    (same_int _ _) (fun ⟨_, _, _, _, hb, hw, _⟩ => by simp [aMem] at hb; subst hb; exact absurd hw.1 (by decide))

/-- `desired` the missing value of a call that reached the `}` of a
non-`void` function (`.void`): using it is undefined (6.9.1p12), also
when the exchange fails and does not store it, so there is no step. -/
theorem cas_void_desired_ub :
    ¬ ∃ acc r m', AtomicStep ctxA (.op (.atomicCompareExchange (lv aIntTy) (lv intTy) vE false .seqCst .seqCst false false) intTy
      [.loc (.blk 0 0 .whole) [], .loc (.blk 1 0 .whole) [], .val .void []]) (aMem 5 3) acc r m' := by
  rintro ⟨_, _, _, h⟩
  cases h with
  | casOk _ hacc _ hex _ he hs hm =>
    rw [show atomicAccessNV ctxA.L.target (ctxA.L.enums ctxA.act.unit) (lv aIntTy).ty = some (.int 4 true, 4) from rfl] at hacc
    rw [show accessOf ctxA.L.target (ctxA.L.enums ctxA.act.unit) (lv intTy).ty = some (.int 4 true, 4) from rfl] at hex
    cases hacc; cases hex
    obtain ⟨hl, -⟩ := hm
    obtain ⟨rfl, rfl, -, -⟩ := loadV_cell_val (m := aMem 5 3) (b := 0) rfl hl
    obtain ⟨rfl, rfl, -, -⟩ := load_cell_val (m := aMem 5 3) (b := 1) rfl he
    cases hs
  | casFail _ _ _ _ _ _ _ _ _ _ hv => exact hv rfl

/-- *Model choice:* an indeterminate `desired` is not checked: a failing
value-form compare-exchange (`buffer = false`) with an indeterminate
`desired` steps (docs/C-SEMANTICS.md, *Compare-exchange*). -/
theorem cas_indet_desired :
    AtomicStep ctxA (.op (.atomicCompareExchange (lv aIntTy) (lv intTy) vE false .seqCst .seqCst false false) intTy
      [.loc (.blk 0 0 .whole) [], .loc (.blk 1 0 .whole) [], .val .undef []]) (aMem 5 3)
      (.casFail .seqCst 0 0 4 (.int 5) 1 0 (.int 3)) (.val (.int 0) []) (stored (aMem 5 3) 1 (cell 3) 5) := by
  have h := AtomicStep.casFail (X := ctxA) (obj := lv aIntTy) (ex := lv intTy) (des := vE) (weak := false) (wb := false)
    (so := .seqCst) (fo := .seqCst) (ty := intTy) (f₁ := []) (d := .undef)
    rfl accNV_aInt rfl acc_int (noConflict_first []) (loadVX 5 3 0) ⟨_, rfl, (by writable_bytes)⟩ (loadE 5 3 0 (aMem 5 3) rfl)
    (same_int_ne _ (by decide)) (.inl rfl) (fun h => by cases h) (writeBackCell rfl rfl)
  rw [int5, show intOfBytes true (bytesOfInt 4 3) = 3 by decide] at h; exact h

/-! ### Fences -/

/-- The fences change nothing, with every order; a `consume` fence is
labelled `acquire` (7.17.4.1p2). -/
theorem fences_noop :
    AtomicStep ctxA (.op (.atomicFence .seqCst) voidTy []) (aMem 5 0) (.fence .seqCst) (.val .void []) (aMem 5 0) ∧
    AtomicStep ctxA (.op (.atomicSignalFence .acquire) voidTy []) (aMem 5 0) (.signalFence .acquire) (.val .void [])
      (aMem 5 0) ∧
    AtomicStep ctxA (.op (.atomicFence .consume) voidTy []) (aMem 5 0) (.fence .acquire) (.val .void []) (aMem 5 0) ∧
    AtomicStep ctxA (.op (.atomicSignalFence .consume) voidTy []) (aMem 5 0) (.signalFence .acquire) (.val .void [])
      (aMem 5 0) ∧
    AtomicRedex T #[] (.op (.atomicFence .relaxed) voidTy []) :=
  ⟨.fence, .signalFence, .fence, .signalFence, ⟨by simp [RExpr.done], trivial⟩⟩

/-! ### Floating read-modify-write and compare-exchange -/

def aDblTy : QualType := .mk (.atomic (.float .double) 8 8) {} none

/-- `d += 1.0` on an `_Atomic double` holding `2^24`: `2^24 + 1`, exact
(6.5.16.2p3, F.3). -/
theorem rmw_double_add (m : Mem) :
    AtomicRMWNew T P (.float .double) (.arith .add .double SemTestsFloat.dblQT .usualArith .assign false) m
      (.f64 SemTestsFloat.two24d) (.f64 SemTestsFloat.one64) m (.f64 SemTestsFloat.two24p1d) := by
  have href : IEEEFloat.C.BinOp.ref .binary64 .add SemTestsFloat.two24d SemTestsFloat.one64 = SemTestsFloat.two24p1d :=
    BitVec.eq_of_toNat_eq (by decide +kernel)
  have hcv : ∀ a, IEEEFloat.C.ConvertPermitted IEEEFloat.Format.binary64 IEEEFloat.Format.binary64 a a := by
    intro a; simp only [IEEEFloat.C.ConvertPermitted, IEEEFloat.C.ConvertPermittedBy, ↓reduceDIte]
  exact .farith rfl (.fltToFlt (.inl rfl) rfl rfl rfl rfl (.f64f64 (hcv _)))
    (.f64 rfl ((SemTestsFloat.permitted_det (by decide +kernel) (by decide) (by rw [href]; decide +kernel)).2 href.symm))
    (.fltToFlt (.inr (.inl rfl)) rfl rfl rfl rfl (.f64f64 (hcv _)))

/-- `x += 0.5` on an `_Atomic _Bool` holding 0 (the frontend's node:
`double` computation, `.usualArith` to it and `.assign` back): `0.5`
converted to `_Bool` is 1, the comparison with zero (6.3.1.2), not a
truncation. -/
def half64 : BitVec 64 := 0x3FE0000000000000

theorem rmw_bool_double (m : Mem) :
    AtomicRMWNew T P (.int .bool) (.arith .add .double SemTestsFloat.dblQT .usualArith .assign false) m
      (.int 0) (.f64 half64) m (.int 1) := by
  have h0 : intToFlt T .bool .f64 0 = .f64 SemTestsFloat.zero64 := by decide +kernel
  have href : IEEEFloat.C.BinOp.ref .binary64 .add SemTestsFloat.zero64 half64 = half64 :=
    BitVec.eq_of_toNat_eq (by decide +kernel)
  exact .farith rfl (.intToFlt (.inl rfl) rfl (by decide) rfl rfl h0)
    (.f64 rfl ((SemTestsFloat.permitted_det (by decide +kernel) (by decide) (by rw [href]; decide +kernel)).2 href.symm))
    (.toBool (t := true) (show fltTruth (.f64 half64) = some true by decide +kernel))

/-- A floating read-modify-write is in the semantics; one under
`FENV_ACCESS`, or a floating `%`-like operation, is not. The conversions
are those of the slice (`FltCompoundInSlice`): `x += 1.0` on an
`_Atomic __int128 x` (lock-free on a target with 16-byte atomics) is
covered, as the 128-bit integer types convert to and from `double`
(`IsWideInt`), while a node whose conversion to the computation type
the slice has not (here a `pointerToInt`) is not: stuck, not undefined
(`Step.atomicUB` needs `AtomicNodeIn`). -/
theorem rmw_float_in :
    AtomicRMWOpIn T #[] (.float .double) (.arith .add .double SemTestsFloat.dblQT .usualArith .assign false) ∧
    ¬ AtomicRMWOpIn T #[] (.float .double) (.arith .add .double SemTestsFloat.dblQT .usualArith .assign true) ∧
    ¬ AtomicRMWOpIn T #[] (.float .double) (.arith .rem .double SemTestsFloat.dblQT .usualArith .assign false) ∧
    ¬ AtomicRMWOpIn T #[] (.float .double) (.arith .add .longDouble SemTestsFloat.dblQT .usualArith .assign false) ∧
    AtomicRMWOpIn T #[] (.int .int128) (.arith .add .double SemTestsFloat.dblQT .usualArith .assign false) ∧
    ¬ AtomicRMWOpIn T #[] (.float .double) (.arith .add .double SemTestsFloat.dblQT .pointerToInt .assign false) := by
  refine ⟨.inr ⟨rfl, rfl, ⟨.double, _, rfl, rfl, rfl⟩, .inr (.inr (.inr (.inl ⟨.inl rfl, rfl, rfl⟩))),
    .inr (.inr (.inr (.inl ⟨.inr (.inl rfl), rfl, rfl⟩)))⟩, ?_, ?_, ?_,
    .inr ⟨rfl, rfl, ⟨.double, _, rfl, rfl, rfl⟩,
      .inr (.inr (.inr (.inr (.inl ⟨.inl rfl, (by decide : 64 < T.intWidth .int128), rfl⟩)))),
      .inr (.inr (.inr (.inr (.inr (.inl ⟨.inl rfl, rfl, (by decide : 64 < T.intWidth .int128)⟩)))))⟩, ?_⟩
  rotate_right
  · rintro (h | ⟨-, -, -, ⟨⟨_, h⟩, -⟩, -⟩)
    · cases h
    · cases h
  all_goals simp [AtomicRMWOpIn, FltCompoundInSlice, arithIntOf, arithFltOf, fltBinOp, fltFmt]

/-- `x += s` on an `_Atomic int x`, with `s` a signalling NaN. -/
def snanR : RExpr :=
  .op (.atomicRMW (.arith .add .double SemTestsFloat.dblQT .usualArith .assign false) (lv aIntTy) vE false .seqCst)
    intTy [.loc (.blk 0 0 .whole) [], .val (.f64 SemTestsFltCompound.snan64') []]

/-- `_Atomic int x = 0; x += s` with `s` a signalling NaN: the sum may be
`0.0`, and the read-modify-write storing 0 exists, but it may also be a
quiet NaN, which has no `int` value, so the operation is undefined
(`AtomicUBSome.farithBack`, `Step.atomicUBSome`), as for the non-atomic
operator (`SemTestsFltCompound.fcompound_snan_ub`). -/
theorem rmw_snan_ub (E : EnvSpec) (log : List Event) (k : Cont) :
    (∃ acc r' m', AtomicStep ctxA snanR (aMem 0 0) acc r' m') ∧
    Step L2 E log (.expr snanR .discard k actA [] (aMem 0 0)) none .wrong := by
  have int0 : intOfBytes true (bytesOfInt 4 0) = 0 := by decide
  have hl := loadVX 0 0 0
  rw [int0] at hl
  refine ⟨⟨_, _, _, .rmw (z := .int 0) accNV_aInt (noConflict_nil_right _)
    (.farith (a := .f64 0) (z := .f64 0) rfl (.intToFlt (.inl rfl) rfl (by decide) rfl rfl (by decide +kernel))
      (.f64 rfl (by decide +kernel))
      (.fltToInt (.inl rfl) rfl rfl rfl (by decide) (by decide) (by decide +kernel)))
    ⟨hl, storeCell rfl 0⟩⟩, ?_⟩
  exact .atomicUBSome (r' := .hole []) (e' := .hole []) .here
    (.farithBack (a := .f64 0) (z := .f64 SemTestsFltCompound.qnan64')
      ⟨rfl, ⟨.double, .f64, rfl, rfl, rfl⟩, SemTestsFltCompound.conv_int_dbl, SemTestsFltCompound.conv_dbl_int⟩
      accNV_aInt (noConflict_nil_right _) hl (.intToFlt (.inl rfl) rfl (by decide) rfl rfl (by decide +kernel)) rfl
      (.f64 rfl (by decide +kernel)) (fun ⟨m₃, z', hc⟩ => SemTestsFltCompound.qnan_no_int _ _ _ hc)) rfl

/-- `x += 1.0` on an `_Atomic int x` holding 0: every permitted sum
(only `1.0`) converts back, so the operation is not `AtomicUBSome`. -/
theorem rmw_one_no_ubsome :
    ¬ AtomicUBSome ctxA (.op (.atomicRMW (.arith .add .double SemTestsFloat.dblQT .usualArith .assign false)
      (lv aIntTy) vE false .seqCst) intTy [.loc (.blk 0 0 .whole) [], .val (.f64 SemTestsFloat.one64) []]) (aMem 0 0) := by
  intro h
  cases h with
  | farithBack _ hacc _ hl hc ha hf hnb =>
    rw [show atomicAccessNV ctxA.L.target (ctxA.L.enums ctxA.act.unit) (lv aIntTy).ty = some (.int 4 true, 4) from rfl] at hacc
    cases hacc
    obtain ⟨hv, hm, -, -⟩ := loadV_cell_val (m := aMem 0 0) (b := 0) rfl hl
    subst hv hm
    cases ha
    cases hc with
    | toBoolEnum hk hs hd => first | cases hd | (rcases hs with h | h <;> cases h) | (rcases hk with h | h <;> cases h)
    | intToFlt _ hs _ hd hff hr =>
      cases hs; cases hd; cases hff; subst hr
      cases hf with
      | f64 hop hp =>
        cases hop
        have href : IEEEFloat.C.BinOp.ref .binary64 .add (0 : BitVec 64) SemTestsFloat.one64 = SemTestsFloat.one64 :=
          BitVec.eq_of_toNat_eq (by decide +kernel)
        revert hp
        generalize hz : (if ctxA.L.target.isSigned IntKind.int = true then
          (X86Float.C.Double.ofInt64 (.ofBitVec (BitVec.ofInt 64 (intOfBytes true (bytesOfInt 4 0))))).toBits
          else (X86Float.C.Double.ofUInt64 (.ofBitVec (BitVec.ofInt 64 (intOfBytes true (bytesOfInt 4 0))))).toBits) = a0
        obtain rfl : a0 = (0 : BitVec 64) := hz ▸ by decide +kernel
        intro hp
        rw [SemTestsFloat.permitted_det (by decide +kernel) (by decide) (by rw [href]; decide +kernel), href] at hp
        subst hp
        exact hnb ⟨_, .int 1, .fltToInt (.inl rfl) rfl rfl rfl (by decide) (by decide) (by decide +kernel)⟩
    | int _ _ hd => cases hd
    | fltToInt _ hs => cases hs
    | fltToFlt _ hs => cases hs
    | wideToFlt _ hs hw => cases hs; exact absurd hw (by decide)
    | fltToWide _ hs => cases hs
    | intToCplx _ _ _ h | wideToCplx _ _ _ h | fltToCplx _ h | cplxToCplx _ h | cplxToFlt _ h | cplxToInt _ h | cplxToWide _ h => cases h
  | pickedRMW hp =>
    obtain ⟨_, _, _, _, _, xs, hacc, -, hsz, hm, hres, hpk⟩ := hp
    rw [show atomicAccessNV ctxA.L.target (ctxA.L.enums ctxA.act.unit) (lv aIntTy).ty = some (.int 4 true, 4) from rfl] at hacc
    cases hacc; cases hres
    exact aMem_noPick hm (by simp [Chunk.size] at hsz; omega) hpk

/-- The comparison of a compare-exchange on a floating object is by bit
pattern (7.17.7.4p4's `memcmp`): `-0.0` is not `+0.0`, and a NaN is
itself. -/
theorem cas_float_bits (m : Mem) :
    AtomicSame m (.f64 SemTestsFloat.zero64) (.f64 SemTestsFloat.negZero64) m false ∧
    AtomicSame m (.f64 0x7FF8000000000000) (.f64 0x7FF8000000000000) m true ∧
    AtomicSame m (.f32 0x7FC00000) (.f32 0x7FC00000) m true :=
  ⟨by
    have h := AtomicSame.f64 (m := m) (a := SemTestsFloat.zero64) (b := SemTestsFloat.negZero64)
    rwa [show decide (SemTestsFloat.zero64 = SemTestsFloat.negZero64) = false from by decide] at h,
   by simpa using (AtomicSame.f64 (m := m) (a := 0x7FF8000000000000) (b := 0x7FF8000000000000)),
   by simpa using (AtomicSame.f32 (m := m) (a := 0x7FC00000) (b := 0x7FC00000))⟩

def aFltTy : QualType := .mk (.atomic (.float .float) 4 4) {} none

/-- The `_Atomic float` `x` and the `float` `e`, as cells of their bits. -/
abbrev afcell (v : Int) : Block := cell v true (fixTy aFltTy)
abbrev fcell (v : Int) : Block := cell v true (fixTy SemTestsFloat.fltQT)
/-- `aMem` with `x` an `_Atomic float` and `e` a `float`. -/
abbrev fMem (x e : Int) : Mem := aMem x e 0 (some (afcell x)) (some (fcell e))

/-- `atomic_compare_exchange_*(&x, &e, d)` on an `_Atomic float` `x` at
block 0 with a `float` `e` at block 1, `d` given by its bits. -/
def casFR (d : BitVec 32) : RExpr :=
  .op (.atomicCompareExchange (lv aFltTy) (lv SemTestsFloat.fltQT) vE false .seqCst .seqCst false false) intTy
    [.loc (.blk 0 0 .whole) [], .loc (.blk 1 0 .whole) [], .val (.f32 d) []]

/-- A `float` cell holding the bits `x`, read as a `float`. -/
theorem loadFCell {m : Mem} {b : BlockId} {x : Int} {ty : DeclTy} (hb : m.blocks b = some (cell x true ty)) :
    m.Load (.flt .f32) 4 (.blk b 0 .whole) b 0 m (fltOfBytes .f32 (bytesOfInt 4 x)) :=
  .mk (.blk hb rfl rfl (by simp [cell, blk0, Chunk.size, FFmt.bytes]) (al4 hb rfl)) hb
    (.flt (exposeInts _ (bytesOfInt 4 x)) (by rw [show (Chunk.flt .f32).size = (Chunk.int 4 true).size from rfl, getBytes_cell]; exact intBytes_ints _ _))

/-- A store of the `float` with bits `v` into a cell. -/
theorem storeFCell {m : Mem} {b : BlockId} {x : Int} {ty : DeclTy} (hb : m.blocks b = some (cell x true ty)) (v : BitVec 32)
    (hc : (cell x true ty).constFree = true := by decide +kernel) :
    m.Store (.flt .f32) 4 (.blk b 0 .whole) (.f32 v) b 0 (stored m b (cell x true ty) v.toNat) :=
  .mk (.blk hb rfl rfl (by simp [cell, blk0, Chunk.size, FFmt.bytes]) (al4 hb rfl)) hb
    (Block.writableBytes_of_constFree rfl hc _ _) rfl

/-- The quiet NaN `0x7FC00000` and `-0.0f` as the contents of a
cell, read back as `float`s. -/
theorem fnan_bits : fltOfBytes .f32 (bytesOfInt 4 0x7FC00000) = .f32 0x7FC00000 := by decide
theorem fneg0_bits : fltOfBytes .f32 (bytesOfInt 4 0x80000000) = .f32 0x80000000 := by decide
theorem fpos0_bits : fltOfBytes .f32 (bytesOfInt 4 0) = .f32 0 := by decide

/-- A compare-exchange on an `_Atomic float` holding a NaN, with the same
NaN expected, succeeds (7.17.7.4p4: by bit pattern, where `==` would
fail): it stores the desired bits (`1.0f`) and yields 1. -/
theorem cas_float_nan_success :
    AtomicStep ctxA (casFR 0x3F800000) (fMem 0x7FC00000 0x7FC00000)
      (.casOk (labelOrder .seqCst) 0 0 4 (.f32 0x7FC00000) (.f32 0x3F800000) 1 0 (.f32 0x7FC00000)) (.val (.int 1) [])
      (stored (fMem 0x7FC00000 0x7FC00000) 0 (afcell 0x7FC00000) 0x3F800000) := by
  have hs := AtomicSame.f32 (m := fMem 0x7FC00000 0x7FC00000) (a := 0x7FC00000) (b := 0x7FC00000)
  simp only [decide_true] at hs
  have hl := loadFCell (m := fMem 0x7FC00000 0x7FC00000) (b := 0) (x := 0x7FC00000) rfl
  have he := loadFCell (m := fMem 0x7FC00000 0x7FC00000) (b := 1) (x := 0x7FC00000) rfl
  rw [fnan_bits] at hl he
  exact AtomicStep.casOk (X := ctxA) (obj := lv aFltTy) (ex := lv SemTestsFloat.fltQT) (des := vE) (weak := false)
    (so := .seqCst) (fo := .seqCst) (ty := intTy) (f₁ := []) (d := .f32 0x3F800000)
    rfl rfl rfl rfl (noConflict_first []) he hs ⟨.ofLoad hl (by simp), storeFCell (m := fMem 0x7FC00000 0x7FC00000) (b := 0) rfl _⟩

/-- A compare-exchange on an `_Atomic float` holding `-0.0f`, with `+0.0f`
expected, fails (where `==` would succeed): it yields 0 and copies the
object's bytes, `-0.0f`'s, into `e`; `x` is unchanged. -/
theorem cas_float_zero_failure :
    AtomicStep ctxA (casFR 0x3F800000) (fMem 0x80000000 0)
      (.casFail (labelOrder .seqCst) 0 0 4 (.f32 0x80000000) 1 0 (.f32 0)) (.val (.int 0) [])
      (stored (fMem 0x80000000 0) 1 (fcell 0) 0x80000000) ∧
    (stored (fMem 0x80000000 0) 1 (fcell 0) 0x80000000).blocks 0 = some (afcell 0x80000000) ∧
    (stored (fMem 0x80000000 0) 1 (fcell 0) 0x80000000).blocks 1 = some (fcell 0x80000000) := by
  refine ⟨?_, rfl, stored_blocks _⟩
  have hs := AtomicSame.f32 (m := fMem 0x80000000 0) (a := 0x80000000) (b := 0)
  rw [show decide ((0x80000000 : BitVec 32) = 0) = false from by decide] at hs
  have hl := loadFCell (m := fMem 0x80000000 0) (b := 0) (x := 0x80000000) rfl
  have he := loadFCell (m := fMem 0x80000000 0) (b := 1) (x := 0) rfl
  rw [fneg0_bits] at hl; rw [fpos0_bits] at he
  exact AtomicStep.casFail (X := ctxA) (obj := lv aFltTy) (ex := lv SemTestsFloat.fltQT) (des := vE) (weak := false)
    (so := .seqCst) (fo := .seqCst) (ty := intTy) (f₁ := []) (d := .f32 0x3F800000)
    rfl rfl rfl rfl (noConflict_first []) (.ofLoad hl (by simp)) ⟨_, rfl, (by writable_bytes)⟩ he hs (.inl rfl) (fun h => by cases h)
    (writeBackCell rfl rfl)

/-! ### The states -/

/-- `Step.atomic`: an atomic load is a silent step. -/
theorem step_atomic (E : EnvSpec) (log : List Event) (k : Cont) :
    Step L2 E log (.expr (loadR .seqCst) .discard k actA [] (aMem 5 0)) none
      (.expr (.val (.int 5) []) .discard k actA [] (aMem 5 0)) ∧
    Step L2 E log (.expr (storeR .seqCst 7) .discard k actA [] (aMem 5 0)) none
      (.expr (.val .void []) .discard k actA [] (stored (aMem 5 0) 0 (acell 5) 7)) :=
  ⟨.atomic (SemTestsVolatile.noConflict_le1 _ (by decide)) .here (fun h => by cases h)
    (.load rfl acc_aInt (int5 ▸ loadVX 5 0 0)) rfl (aMem_noHit _ _ _ _),
   .atomic (SemTestsVolatile.noConflict_le1 _ (by decide)) .here (fun h => by cases h)
    (.store rfl acc_aInt (noConflict_nil_right _) (storeCell rfl 7)) rfl (aMem_noHit _ _ _ _)⟩

/-- `Step.atomicUB`: a load with order `release` is undefined. -/
theorem step_atomicUB (E : EnvSpec) (log : List Event) (k : Cont) :
    Step L2 E log (.expr (loadR .release) .discard k actA [] (aMem 5 0)) none .wrong :=
  .atomicUB (r' := .hole []) (e' := .hole []) .here load_order_ub.2.2 (fun h => by cases h) .refl load_order_ub.1 rfl

/-! #### A placement-dependent atomic read

`_Atomic _Bool b` (block 0 of `SemTestsVolatile.bmem` with that type and
no volatile byte, at 16) holds the
low byte of a pointer to block 1, whose address is not revealed: reading
it is defined for some placements and not for others (a `_Bool` byte
other than 0 and 1, 6.2.6.1p5), so it is undefined (`Step.atomicUB` with
`Mem.RevealMore`), as the non-atomic and the volatile reads are. -/

def aBoolTy : QualType := .mk (.atomic (.int .bool) 1 1) {} none

def abload : RExpr := .op (.atomicLoad (lv aBoolTy) .seqCst false) SemTestsVolatile.boolTy [.loc (.blk 0 0 .whole) []]

theorem abload_no_step : ¬ ∃ acc r' m', AtomicStep ctxA abload (SemTestsVolatile.bmemAt 0x1002 (fixTy aBoolTy)) acc r' m' := by
  rintro ⟨acc, r', m', h⟩
  cases h with
  | load _ hacc hl =>
    rw [show atomicAccessOf ctxA.L.target (ctxA.L.enums ctxA.act.unit) (lv aBoolTy).ty = some (.bool, 1) from rfl] at hacc
    cases hacc
    replace hl := hl.load_of_nonPick rfl
    cases hl with
    | mk hr hb hd =>
      cases hr
      simp only [SemTestsVolatile.bmemAt, SemTestsVolatile.bmem, Mem.update] at hb
      simp at hb; subst hb
      change Mem.Decode (SemTestsVolatile.bmemAt 0x1002 (fixTy aBoolTy)) .bool [.frag (.blk 1 0 .whole) 0] _ _ at hd
      generalize hk : Chunk.bool = c at hd
      cases hd with
      | bool he hi hv =>
        rw [SemTestsVolatile.bmem_byte _ _ he] at hi
        cases hi
        exact absurd hv (by decide)
      | flt => cases hk
      | indet _ _ he hi => rw [SemTestsVolatile.bmem_byte _ _ he] at hi; cases hi
      | ptrWhole | ptrInts | ptrIndet | int | fnWhole | fnInts | fnIndet | cplx => cases hk

theorem atomic_placement_ub (E : EnvSpec) (log : List Event) (k : Cont) :
    Step L2 E log (.expr abload .discard k actA [] (SemTestsVolatile.bmem (fixTy aBoolTy))) none .wrong :=
  .atomicUB (r' := .hole []) (e' := .hole []) .here ⟨by simp [RExpr.done], rfl⟩ (fun h => by cases h)
    (.step (SemTestsVolatile.bmem_reveal 0x1002 (by decide) (by decide)) .refl) abload_no_step rfl

/-- `volatile _Atomic _Bool`, and a `seq_cst` load of it at block 0. -/
def avBoolTy : QualType := .mk (.atomic (.int .bool) 1 1) { volatile := true } none

def avbload : RExpr := .op (.atomicLoad (lv avBoolTy) .seqCst false) SemTestsVolatile.boolTy [.loc (.blk 0 0 .whole) []]

theorem avbload_no_step :
    ¬ ∃ ev r' m', AtomicVolStep L2 actA avbload (SemTestsVolatile.bmemAt 0x1002 (fixTy avBoolTy)) ev r' m' := by
  rintro ⟨ev, r', m', h⟩
  cases h with
  | hitLoad _ _ he => cases he with | load hv => exact absurd hv (by decide)
  | load _ hs _ _ =>
    cases hs with
    | load _ hacc hl =>
      rw [show atomicAccessOf L2.target (L2.enums actA.unit) (lv avBoolTy).ty = some (.bool, 1) from rfl] at hacc
      cases hacc
      replace hl := hl.load_of_nonPick rfl
      cases hl with
      | mk hr hb hd =>
        cases hr
        simp only [SemTestsVolatile.bmemAt, SemTestsVolatile.bmem, Mem.update] at hb
        simp at hb; subst hb
        change Mem.Decode (SemTestsVolatile.bmemAt 0x1002 (fixTy avBoolTy)) .bool [.frag (.blk 1 0 .whole) 0] _ _ at hd
        generalize hk : Chunk.bool = c at hd
        cases hd with
        | bool he hi hv =>
          rw [SemTestsVolatile.bmem_byte _ _ he] at hi
          cases hi
          exact absurd hv (by decide)
        | flt => cases hk
        | indet _ _ he hi => rw [SemTestsVolatile.bmem_byte _ _ he] at hi; cases hi
        | ptrWhole | ptrInts | ptrIndet | int | fnWhole | fnInts | fnIndet | cplx => cases hk

/-- **A volatile atomic load may be undefined in another placement**
(`Step.atomicVolUB`, with `Mem.RevealMore`): the `volatile _Atomic
_Bool` holds a byte of a pointer to block 1, so its value depends on
where block 1 is; placed at `0x1002`, the byte is 2, no `_Bool` value
(6.2.6.1p5), so the `seq_cst` load, valid in its order, is undefined. -/
theorem atomic_vol_placement_ub (E : EnvSpec) (log : List Event) (k : Cont) :
    Step L2 E log (.expr avbload .discard k actA [] (SemTestsVolatile.bmem (fixTy avBoolTy))) none .wrong :=
  .atomicVolUB (r' := .hole []) (e' := .hole []) .here ⟨by simp [RExpr.done], rfl⟩ rfl
    (.step (SemTestsVolatile.bmem_reveal 0x1002 (by decide) (by decide)) .refl) avbload_no_step rfl

/-! #### Volatile atomic loads and stores -/

/-- The volatile tests' 8-byte object as `volatile _Atomic int[2]`, the
atomic `va` at offset 4. -/
def vaI2 : DeclTy := fixTy (fxArr vaIntTy 2)

def vaload (o : MemOrder) : RExpr := .op (.atomicLoad (lv vaIntTy) o false) intTy [.loc (.blk 0 4 .whole) []]

/-- A volatile atomic load is one step making the atomic access and the
volatile event (`AtomicVolStep`, `Step.atomicVol`). -/
theorem atomic_vol_load :
    AtomicVolStep SemTestsVolatile.L actA (vaload .seqCst) (SemTestsVolatile.mem 8 SemTestsVolatile.seven vaI2)
      (.vol false 20 (.mk 32 7)) (.val (.int 7) []) (SemTestsVolatile.mem 8 SemTestsVolatile.seven vaI2) :=
  .load rfl (.load rfl rfl (.ofLoad (.mk (SemTestsVolatile.resolve4 (Nat.le_refl _)) rfl SemTestsVolatile.decode7) (by simp)))
    (.known rfl rfl rfl) (.int rfl)

/-- A volatile atomic store: the atomic access and the volatile write
event, with the stored value, in one step, after which the object holds
the value. -/
theorem atomic_vol_store :
    ∃ m', AtomicVolStep SemTestsVolatile.L actA
      (.op (.atomicStore (lv vaIntTy) vE .seqCst false) voidTy [.loc (.blk 0 4 .whole) [], .val (.int 5) []])
      (SemTestsVolatile.mem 8 SemTestsVolatile.seven vaI2) (.vol true 20 (.mk 32 5)) (.val .void []) m' ∧
      ∀ blk', m'.blocks 0 = some blk' → Mem.getBytes blk' 4 4 = [.int 5, .int 0, .int 0, .int 0] := by
  refine ⟨_, .store (b := 0) (off := 4) (base := 16) rfl
    (.store (f₁ := []) (f₂ := []) (c := .int 4 true) (al := 4) rfl rfl (noConflict_nil_right _)
      (.mk (SemTestsVolatile.resolve4 (Nat.le_refl _)) rfl (by writable_bytes) rfl))
    (.known rfl rfl rfl) (.int rfl), ?_⟩
  intro blk' h
  simp only [Mem.update, Mem.commit, ↓reduceIte, Option.some.injEq] at h
  subst h
  decide

/-! #### Volatile atomic exchange: `__atomic_test_and_set` through `void *`

The frontend gives `__atomic_test_and_set(p, o)` as an exchange of the
byte at `p` with 1, as an `unsigned char` that is `volatile` when `*p` is,
and also when `p` is a `void *` (lean-c-frontend#177: GCC's builtin takes
a `volatile void *`; `SemTestsAtomicsFrontend.frontend_test_and_set_void`).
Both exchange nodes step, with the outcome main gives the non-volatile one (the old
byte, 7 here, and the byte set to 1): the plain one silently
(`AtomicStep.exchange`), the volatile one with one read-modify-write event,
the old and the new byte at the object's address (`AtomicVolStep.exchange`,
`Event.volRMW`; C17 7.17.7.3: one indivisible access). -/

def ucTy (vol : Bool) : QualType := .mk (.int .uchar) { volatile := vol } none
/-- `x`'s block: eight plain `unsigned char`s, `x` the one at 4 (plain in
both cases: the volatile one reaches it through `void *`). -/
def tasTy : DeclTy := SemTests.fixTy (SemTests.fxArr (SemTests.fxQ .uchar) 8)
def tasR (vol : Bool) : RExpr :=
  .op (.atomicExchange (lv (ucTy vol)) vE .relaxed false) (ucTy false) [.loc (.blk 0 4 .whole) [], .val (.int 1) []]

theorem tas_resolve : (SemTestsVolatile.mem 8 SemTestsVolatile.seven tasTy).Resolve (.blk 0 4 .whole) 1 1 0 4 :=
  .blk rfl rfl rfl (by simp [SemTestsVolatile.blk]) (SemTestsVolatile.aligned0 rfl rfl (by decide))

theorem tas_decode :
    Mem.Decode ((SemTestsVolatile.mem 8 SemTestsVolatile.seven tasTy).commit (.blk 0 4 .whole) true) (.int 1 false)
      (Mem.getBytes (SemTestsVolatile.blk 8 SemTestsVolatile.seven tasTy) 4 1) (SemTestsVolatile.mem 8 SemTestsVolatile.seven tasTy)
      (.int 7) :=
  .int (SemTestsVolatile.exposeInts _ [7]) rfl

theorem tas_atomicStep (vol : Bool) :
    ∃ m', AtomicStep ⟨SemTestsVolatile.L, actA⟩ (tasR vol) (SemTestsVolatile.mem 8 SemTestsVolatile.seven tasTy)
      (.access .relaxed 0 4 1 (some (.int 7)) (some (.int 1))) (.val (.int 7) []) m' ∧
      ∀ blk', m'.blocks 0 = some blk' → Mem.getBytes blk' 4 1 = [.int 1] := by
  refine ⟨_, .exchange (c := .int 1 false) (al := 1) (f₁ := []) (f₂ := []) (by cases vol <;> rfl)
    (noConflict_nil_right _) ⟨.ofLoad (.mk tas_resolve rfl tas_decode) (by simp), .mk tas_resolve rfl (by writable_bytes) rfl⟩, ?_⟩
  intro blk' h
  simp only [Mem.update, Mem.commit, ↓reduceIte, Option.some.injEq] at h
  subst h
  decide

/-- `__atomic_test_and_set(&x, 0)` on a plain `unsigned char x`: the
exchange node's silent step (`Step.atomic`) to the old byte, which sets
the byte. -/
theorem tas_plain_steps (E : EnvSpec) (log : List Event) (k : Cont) :
    ∃ m', Step SemTestsVolatile.L E log (.expr (tasR false) .discard k actA [] (SemTestsVolatile.mem 8 SemTestsVolatile.seven tasTy))
      none (.expr (.val (.int 7) []) .discard k actA [] m') ∧
      ∀ blk', m'.blocks 0 = some blk' → Mem.getBytes blk' 4 1 = [.int 1] := by
  obtain ⟨m', h, hb⟩ := tas_atomicStep false
  exact ⟨m', .atomic (SemTestsVolatile.noConflict_le1 _ (by decide)) .here (fun h => by cases h) h rfl
    (noHit_of_volFree (fun b blk hb => by
      simp only [SemTestsVolatile.mem] at hb
      split at hb
      · cases hb; rfl
      · cases hb) _), hb⟩

/-- The volatile form is an `AtomicVolRedex`: it has no silent step. It
is an `AtomicRedex` too, so with no step it is undefined
(`Step.atomicVolUB`). -/
theorem tas_vol_redex : AtomicVolRedex (tasR true) ∧ AtomicRedex SemTestsVolatile.L.target #[] (tasR true) :=
  ⟨rfl, by simp [AtomicRedex, tasR, RExpr.done], by simp [AtomicRedex, AtomicNodeIn, tasR]; rfl⟩

/-- `__atomic_test_and_set((void *)&x, 0)`: the volatile exchange, one
step with one event, the byte 7 read and 1 written at address 20 (the
block's 16 plus 4), to the old byte, which sets the byte. -/
theorem tas_void_steps (E : EnvSpec) (log : List Event) (k : Cont) :
    ∃ m', Step SemTestsVolatile.L E log (.expr (tasR true) .discard k actA [] (SemTestsVolatile.mem 8 SemTestsVolatile.seven tasTy))
      (some (.volRMW 20 (.mk 8 7) (.mk 8 1))) (.expr (.val (.int 7) []) .discard k actA [] m') ∧
      ∀ blk', m'.blocks 0 = some blk' → Mem.getBytes blk' 4 1 = [.int 1] := by
  refine ⟨_, .atomicVol (SemTestsVolatile.noConflict_le1 _ (by decide)) .here
    (.exchange (b := 0) (off := 4) (base := 16) rfl
      (.exchange (c := .int 1 false) (al := 1) (f₁ := []) (f₂ := []) rfl
        (noConflict_nil_right _) ⟨.ofLoad (.mk tas_resolve rfl tas_decode) (by simp), .mk tas_resolve rfl (by writable_bytes) rfl⟩)
      (.known rfl rfl rfl) (.int rfl) (.int rfl)) rfl, ?_⟩
  intro blk' h
  simp only [Mem.update, Mem.commit, ↓reduceIte, Option.some.injEq] at h
  subst h
  decide

/-- **A volatile exchange is not a silent step** either (the negative of
`tas_void_steps`): `Step.atomic` asks an operation that is not volatile
(`AtomicVolRedex` covers the exchange), so `__atomic_test_and_set((void
*)&x, 0)` has no step to a value without its event. -/
theorem tas_vol_not_silent (E : EnvSpec) (log : List Event) (k : Cont) (e' : RExpr) (m' : Mem) :
    ¬ Step SemTestsVolatile.L E log (.expr (tasR true) .discard k actA [] (SemTestsVolatile.mem 8 SemTestsVolatile.seven tasTy))
      none (.expr e' .discard k actA [] m') := by
  intro h
  -- `Step.alloca` changes the continuation, which `cases` cannot unify
  -- with the target's `k` without a fresh name for it.
  obtain ⟨k', hk', h⟩ : ∃ k', k' = k ∧ Step SemTestsVolatile.L E log (.expr (tasR true) .discard k actA [] (SemTestsVolatile.mem 8 SemTestsVolatile.seven tasTy))
      none (.expr e' .discard k' actA [] m') := ⟨k, rfl, h⟩
  cases h with
  | alloca _ _ _ hp _ =>
    cases hp with
    | kid hk hp' =>
      rcases List.mem_iff_getElem?.2 ⟨_, hk⟩ with _ | ⟨_, _ | ⟨_, hm⟩⟩
      all_goals first | (cases hm; done) | (cases hp'; done)
  | atomic _ hp hnv ha =>
    cases hp with
    | here => exact hnv rfl
    | kid hk hp' =>
      rcases List.mem_iff_getElem?.2 ⟨_, hk⟩ with _ | ⟨_, _ | ⟨_, h⟩⟩
      · cases hp'; cases ha
      · cases hp'; cases ha
      · cases h
  | exprStep _ hp hr =>
    unfold PlugRed at hp
    split at hp
    all_goals
      cases hp with
      | here => cases hr <;> simp_all [storeLhs, liftThrough, compoundLhs]
      | kid hk hp' =>
        rcases List.mem_iff_getElem?.2 ⟨_, hk⟩ with _ | ⟨_, _ | ⟨_, h⟩⟩
        · cases hp'; cases hr
        · cases hp'; cases hr
        · cases h
  | call _ hc => cases hc

/-- **A volatile atomic load is not a silent step:** `Step.atomic` asks
an operation that is not a volatile load or store (`AtomicVolRedex`), so
the load has no step to its value without its event. Its bytes are
plain (`tasTy`, no volatile bit, so no `AtomicAcc.VolHit`): the
qualification alone rules the silent step out. -/
theorem atomic_vol_not_silent (E : EnvSpec) (log : List Event) (k : Cont) (e' : RExpr) (m' : Mem) :
    ¬ Step SemTestsVolatile.L E log (.expr (vaload .seqCst) .discard k actA [] (SemTestsVolatile.mem 8 SemTestsVolatile.seven tasTy))
      none (.expr e' .discard k actA [] m') := by
  intro h
  -- `Step.alloca` changes the continuation, which `cases` cannot unify
  -- with the target's `k` without a fresh name for it.
  obtain ⟨k', hk', h⟩ : ∃ k', k' = k ∧ Step SemTestsVolatile.L E log (.expr (vaload .seqCst) .discard k actA [] (SemTestsVolatile.mem 8 SemTestsVolatile.seven tasTy))
      none (.expr e' .discard k' actA [] m') := ⟨k, rfl, h⟩
  cases h with
  | alloca _ _ _ hp _ =>
    cases hp with
    | kid hk hp' =>
      rcases List.mem_iff_getElem?.2 ⟨_, hk⟩ with _ | ⟨_, hm⟩
      all_goals first | (cases hm; done) | (cases hp'; done)
  | atomic _ hp hnv ha =>
    cases hp with
    | here => exact hnv rfl
    | kid hk hp' =>
      rcases List.mem_iff_getElem?.2 ⟨_, hk⟩ with _ | ⟨_, h⟩
      · cases hp'; cases ha
      · cases h
  | exprStep _ hp hr =>
    unfold PlugRed at hp
    split at hp
    all_goals
      cases hp with
      | here => cases hr <;> simp_all [storeLhs, liftThrough]
      | kid hk hp' =>
        rcases List.mem_iff_getElem?.2 ⟨_, hk⟩ with _ | ⟨_, h⟩
        · cases hp'; cases hr
        · cases h
  | call _ hc => cases hc

def vastore : RExpr := .op (.atomicStore (lv vaIntTy) vE .seqCst false) voidTy [.loc (.blk 0 4 .whole) [], .val (.int 5) []]

/-- **Nor is a volatile atomic store:** it has no step to its value
without its write event, on plain bytes too (`tasTy`). -/
theorem atomic_vol_store_not_silent (E : EnvSpec) (log : List Event) (k : Cont) (e' : RExpr) (m' : Mem) :
    ¬ Step SemTestsVolatile.L E log (.expr vastore .discard k actA [] (SemTestsVolatile.mem 8 SemTestsVolatile.seven tasTy))
      none (.expr e' .discard k actA [] m') := by
  intro h
  -- `Step.alloca` changes the continuation, which `cases` cannot unify
  -- with the target's `k` without a fresh name for it.
  obtain ⟨k', hk', h⟩ : ∃ k', k' = k ∧ Step SemTestsVolatile.L E log (.expr vastore .discard k actA [] (SemTestsVolatile.mem 8 SemTestsVolatile.seven tasTy))
      none (.expr e' .discard k' actA [] m') := ⟨k, rfl, h⟩
  cases h with
  | alloca _ _ _ hp _ =>
    cases hp with
    | kid hk hp' =>
      rcases List.mem_iff_getElem?.2 ⟨_, hk⟩ with _ | ⟨_, _ | ⟨_, hm⟩⟩
      all_goals first | (cases hm; done) | (cases hp'; done)
  | atomic _ hp hnv ha =>
    cases hp with
    | here => exact hnv rfl
    | kid hk hp' =>
      rcases List.mem_iff_getElem?.2 ⟨_, hk⟩ with _ | ⟨_, _ | ⟨_, h⟩⟩
      · cases hp'; cases ha
      · cases hp'; cases ha
      · cases h
  | exprStep _ hp hr =>
    unfold PlugRed at hp
    split at hp
    all_goals
      cases hp with
      | here => cases hr <;> simp_all [storeLhs, liftThrough, compoundLhs]
      | kid hk hp' =>
        rcases List.mem_iff_getElem?.2 ⟨_, hk⟩ with _ | ⟨_, _ | ⟨_, h⟩⟩
        · cases hp'; cases hr
        · cases hp'; cases hr
        · cases h
  | call _ hc => cases hc

/-- `Step.atomicVol` makes the event and records it for the nearest
pending frame (`recordEv`: an external call or an `asm` block; here an
external call), as `Step.vol` does. -/
theorem step_atomicVol (E : EnvSpec) (log : List Event) (k : Cont) (f : String) (args : List AbiVal)
    (rt : QualType) (e : RExpr) (c : ExprCont) (k' : Cont) (a' : Act) :
    Step SemTestsVolatile.L E log
      (.expr (vaload .seqCst) .discard k actA [.pending f args [] rt e c k' a'] (SemTestsVolatile.mem 8 SemTestsVolatile.seven vaI2))
      (some (.vol false 20 (.mk 32 7)))
      (.expr (.val (.int 7) []) .discard k actA [.pending f args [.vol false 20 (.mk 32 7)] rt e c k' a']
        (SemTestsVolatile.mem 8 SemTestsVolatile.seven vaI2)) :=
  .atomicVol (SemTestsVolatile.noConflict_le1 _ (by decide)) .here atomic_vol_load rfl

/-- The same through a comma for a volatile atomic load (`Step.atomicVol`,
`PlugRet`): `i += (i = 1, vx)` with `vx` a `volatile _Atomic int`,
schematically; the result settles the comma's first operand as a call's
return does. -/
theorem atomicVol_comma_before_call (E : EnvSpec) (log : List Event) (k : Cont) :
    Step SemTestsVolatile.L E log
      (.expr (SemTestsCompoundCall.compE (.seqd SemTestsCompoundCall.commaNode intTy SemTestsCompoundCall.wrFpSeq
        (vaload .seqCst))) .discard k actA [] (SemTestsVolatile.mem 8 SemTestsVolatile.seven vaI2))
      (some (.vol false 20 (.mk 32 7)))
      (.expr (SemTestsCompoundCall.compE (.seqd SemTestsCompoundCall.commaNode intTy SemTestsCompoundCall.wrFpCall
        (.val (.int 7) []))) .discard k actA (recordEv [] (.vol false 20 (.mk 32 7)))
        (SemTestsVolatile.mem 8 SemTestsVolatile.seven vaI2)) :=
  .atomicVol (SemTestsVolatile.noConflict_le1 _ (by decide)) (.kid (i := 1) rfl (.seqd .here)) atomic_vol_load rfl

/-- A volatile atomic load with order `release` is undefined
(`Step.atomicVolUB`); the non-volatile rule does not apply to it. -/
theorem step_atomicVolUB (E : EnvSpec) (log : List Event) (k : Cont) :
    Step SemTestsVolatile.L E log
      (.expr (vaload .release) .discard k actA [] (SemTestsVolatile.mem 8 SemTestsVolatile.seven vaI2)) none .wrong :=
  .atomicVolUB (r' := .hole []) (e' := .hole []) .here ⟨by simp [RExpr.done], rfl⟩ rfl .refl
    (by
      rintro ⟨_, _, _, h⟩
      cases h with
      | load _ ha => cases ha with | load ho => exact absurd ho (by decide)
      | hitLoad _ _ he => cases he with | load hv => exact absurd hv (by decide)) rfl

/-- **`volatile _Atomic int v = 7;` writes 7**, a volatile write with its
event, the value as an `int` (`Step.initVol` takes the ABI value of the
unqualified type; the initialisation is not an atomic operation,
7.17.2.1p3), and the object holds 7. -/
theorem atomic_vol_init (E : EnvSpec) (log : List Event) (a : Act) (k : Cont) :
    ∃ m', Step SemTestsVolatile.L E log (.expr (.val (.int 7) []) (.init 0 4 vaIntTy) k a [] (SemTestsVolatile.mem))
        (some (.vol true 20 (.mk 32 7))) (.stmt .null k a [] m') ∧
      ∀ blk', m'.blocks 0 = some blk' → Mem.getBytes blk' 4 4 = [.int 7, .int 0, .int 0, .int 0] := by
  refine ⟨_, .initVol (c := .int 4 true) (al := 4) (base := 16) rfl rfl
    (.mk (SemTestsVolatile.resolve4 (Nat.le_refl _)) rfl rfl) (.known rfl rfl rfl) (.int rfl), ?_⟩
  intro blk' h
  simp only [Mem.update, Mem.commit, ↓reduceIte, Option.some.injEq] at h
  subst h
  decide

/-! ### A parameter of atomic type

`int g(_Atomic int x) { ... }` called as `g(1)`: the argument has type
`int` (the frontend converts it as if by assignment to the unqualified
parameter type, 6.5.2.2p7), the function type and the parameter object
`_Atomic int`, as the frontend gives them
(`SemTestsAtomicsFrontend.frontend_atomic_param`); the call is defined,
and binds `x` to 1. -/

def gTy : FunType := .mk intTy [aIntTy] false true

def gBody : FunctionBody :=
  { params := #[⟨{ name := "x", type := aIntTy, align := 4, loc := default }, aIntTy, false, none⟩], locals := #[],
    body := .ret none }

def gMainBody : FunctionBody := { params := #[], locals := #[], body := .ret none }

def unitG : Program where
  target := "x86_64-linux"
  composites := #[]
  enums := #[]
  strings := #[]
  globals := #[]
  functions := #[{ fd "g" .external .external (some gBody) with type := gTy },
    fd "main" .external .external (some gMainBody)]

/-- **No atomic operation while a read-modify-write is in progress**
(`Step.atomic`, `RExpr.rmwOpen`; docs/C-SEMANTICS.md, *Deferred stores
and early reads*): in `x++ + atomic_load(&a)` with `x++`'s store pending,
the load, sequenced like a call, does not run between the increment's
read and its store; the store is made first (`Red.pendFire`), so no step
gives the load's value with the store still pending. -/
theorem atomic_rmw_blocked (E : EnvSpec) (log : List Event) (k : Cont) (st : PendStore) (hst : st.rmw = true)
    (v w : Val) (fp fp' : Footprint) (m' : Mem) :
    ¬ Step L2 E log (.expr (.op plusNode intTy [.pend st (.val v fp), loadR .seqCst]) .discard k actA [] (aMem 5 0))
      none (.expr (.op plusNode intTy [.pend st (.val v fp), .val w fp']) .discard k actA [] m') := by
  intro h
  obtain ⟨k', e'', hk', he'', h⟩ : ∃ k' e'', k' = k ∧ e'' = .op plusNode intTy [.pend st (.val v fp), .val w fp'] ∧
      Step L2 E log
      (.expr (.op plusNode intTy [.pend st (.val v fp), loadR .seqCst]) .discard k actA [] (aMem 5 0))
      none (.expr e'' .discard k' actA [] m') := ⟨k, _, rfl, rfl, h⟩
  cases h with
  | alloca _ _ _ hp _ =>
    cases hp with
    | kid hk hp' =>
      rcases List.mem_iff_getElem?.2 ⟨_, hk⟩ with _ | ⟨_, hm⟩
      all_goals first
        | (cases hm; done) | (simp [loadR] at hm; done) | (cases hp'; done)
        | (cases hp' with | pend hq => (cases hq; done))
        | (have hm' : _ ∈ [loadR .seqCst] := hm
           simp only [List.mem_singleton, loadR] at hm'
           cases hm'
           cases hp' with
           | kid hk2 hp2 =>
             rcases List.mem_iff_getElem?.2 ⟨_, hk2⟩ with h2
             simp at h2; subst h2; cases hp2)
  | atomic _ _ _ _ hr => simp [RExpr.rmwOpen, rmwOpenList, hst] at hr
  | call _ hc => cases hc
  | exprStep _ hp hr =>
    subst he''
    unfold PlugRed at hp
    split at hp
    all_goals
      generalize ht : RExpr.op plusNode intTy [.pend st (.val v fp), .val w fp'] = t at hp
      cases hp with
      | here => cases hr <;> simp_all [liftThrough, plusNode]
      | @kid _ _ _ i _ _ _ _ hk hp' =>
        rcases i with _ | _ | i <;> simp at hk <;> subst hk
        · cases hp' with
          | here => cases hr <;> simp_all
          | pend hp'' => cases hp'' with | here => cases hr
        · cases hp' with
          | here => cases hr <;> simp_all [liftThrough]
          | @kid _ _ _ j _ _ _ _ hk' hp'' =>
            rcases j with _ | j <;> simp at hk' <;> subst hk' <;> cases hp'' <;> cases hr

/-- The same for a volatile atomic load (`Step.atomicVol`): with `x++`'s
store pending, no step makes the load's event and gives its value. -/
theorem atomic_vol_rmw_blocked (E : EnvSpec) (log : List Event) (k : Cont) (st : PendStore) (hst : st.rmw = true)
    (v w : Val) (fp fp' : Footprint) (ev : Event) (stk : List Frame) (m' : Mem) :
    ¬ Step SemTestsVolatile.L E log
      (.expr (.op plusNode intTy [.pend st (.val v fp), vaload .seqCst]) .discard k actA []
        (SemTestsVolatile.mem 8 SemTestsVolatile.seven vaI2))
      (some ev) (.expr (.op plusNode intTy [.pend st (.val v fp), .val w fp']) .discard k actA stk m') := by
  intro h
  cases h with
  | atomicVol _ _ _ hr => simp [RExpr.rmwOpen, rmwOpenList, hst] at hr
  | call _ hc => cases hc
  | vol _ hp hv =>
    generalize ht : RExpr.op plusNode intTy [.pend st (.val v fp), .val w fp'] = t at hp
    cases hp with
    | here => cases hv
    | @kid _ _ _ i _ _ _ _ hk hp' =>
      rcases i with _ | _ | i <;> simp at hk <;> subst hk
      · cases hp' with
        | here => cases hv
        | pend hp'' => cases hp'' with | here => cases hv
      · cases hp' with
        | here => cases hv
        | @kid _ _ _ j _ _ _ _ hk' hp'' =>
          rcases j with _ | j <;> simp at hk' <;> subst hk' <;> cases hp'' <;> cases hv

/-- **A plain assignment's store may straddle an atomic operation**
(ruling of 2026-12-17, as for a call: `Step.atomic`, docs/C-SEMANTICS.md,
*Deferred stores and early reads*): in `(x = 1) + atomic_load(&a)` with
the assignment's store pending, the load runs, the store kept pending
in the expression. -/
theorem atomic_straddle (E : EnvSpec) (log : List Event) (k : Cont) (st : PendStore) (hst : st.rmw = false)
    (v : Val) :
    Step L2 E log (.expr (.op plusNode intTy [.pend st (.val v []), loadR .relaxed]) .discard k actA [] (aMem 5 0))
      none (.expr (.op plusNode intTy [.pend st (.val v []), .val (.int 5) []]) .discard k actA [] (aMem 5 0)) := by
  refine .atomic ?_ (.kid (i := 1) rfl .here) (fun h => by cases h) load_reads.2.1
    (by simp [RExpr.rmwOpen, rmwOpenList, hst, heldRead, loadR]) (aMem_noHit _ _ _ _)
  rintro ⟨n', ty', kids', r', e', hp, i, j, ki, kj, hij, hi, hj, hc⟩
  cases hp with
  | here =>
    rcases i with _ | _ | i <;> rcases j with _ | _ | j <;> simp [unseqKids, vmStride, plusNode, callNodeI] at hi hj <;> subst hi hj <;>
      first | exact hij rfl | (obtain ⟨x, hx, y, hy, -⟩ := hc; simp [RExpr.touched, touchedList, loadR] at hx hy)
  | @kid _ _ _ i' _ _ _ _ hk hp' =>
    rcases i' with _ | _ | i' <;> simp at hk <;> subst hk
    · cases hp' with | pend hp'' => cases hp''
    · cases hp' with
      | here => rcases i with _ | _ | i <;> rcases j with _ | _ | j <;> simp [unseqKids, vmStride, plusNode, callNodeI] at hi hj hij
      | @kid _ _ _ i'' _ _ _ _ hk' hp'' =>
        rcases i'' with _ | _ | i'' <;> simp at hk' <;> subst hk' <;> cases hp''

/-- The positions of `x++ + op(..)`, `x++`'s store pending and `op`'s
operands evaluated. -/
theorem plug_pend_pair {st : PendStore} {v : Val} {n : ExprNode} {ty : QualType} {kids : List RExpr}
    {r r' e' : RExpr} (hk : ∀ k ∈ kids, (∃ w fp, k = .val w fp) ∨ ∃ p fp, k = .loc p fp)
    (h : Plug (.op plusNode intTy [.pend st (.val v []), .op n ty kids]) r r' e') :
    r = .op plusNode intTy [.pend st (.val v []), .op n ty kids] ∨ r = .pend st (.val v []) ∨
      r = .op n ty kids ∨ (∃ w fp, r = .val w fp) ∨ ∃ p fp, r = .loc p fp := by
  cases h with
  | here => exact .inl rfl
  | @kid _ _ _ i _ _ _ _ hi hp =>
    rcases i with _ | _ | i <;> simp at hi <;> subst hi
    · cases hp with
      | here => exact .inr (.inl rfl)
      | pend hp' => cases hp' with | here => exact .inr (.inr (.inr (.inl ⟨_, _, rfl⟩)))
    · cases hp with
      | here => exact .inr (.inr (.inl rfl))
      | kid hj hp' =>
        rcases hk _ (List.mem_of_getElem? hj) with ⟨w, fp, rfl⟩ | ⟨p, fp, rfl⟩ <;> cases hp'
        · exact .inr (.inr (.inr (.inl ⟨_, _, rfl⟩)))
        · exact .inr (.inr (.inr (.inr ⟨_, _, rfl⟩)))

/-- Revealing addresses keeps a live block live. -/
theorem reveal_alive {m m₁ : Mem} (h : Mem.RevealMore m m₁) {b : BlockId} {blk : Block} (hb : m.blocks b = some blk)
    (ha : blk.alive = true) : ∃ blk', m₁.blocks b = some blk' ∧ blk'.alive = true := by
  induction h generalizing blk with
  | refl => exact ⟨_, hb, ha⟩
  | @step m₀ m₁' m₂' b' a' hr _ ih =>
    cases hr with
    | known => exact ih hb ha
    | fresh hb₀ =>
      by_cases hbb : b = b'
      · subst hbb; rw [hb] at hb₀; cases hb₀
        exact ih (blk := { blk with addr := some a' }) (by simp [Mem.update]) ha
      · exact ih (by simp [Mem.update, hbb, hb]) ha
  | dead hr _ ih =>
    cases hr with
    | @fresh b' _ _ _ a' hb₀ =>
      by_cases hbb : b = b'
      · subst hbb; rw [hb] at hb₀; cases hb₀
        exact ih (blk := { blk with addr := some a' }) (by simp [Mem.update]) ha
      · exact ih (by simp [Mem.update, hbb, hb]) ha
    | _ => exact ih hb ha

/-- From `x++ + op(..)` with `x++`'s store pending (to a live object) and
`op`'s operands evaluated, when `op` itself is no undefined redex of the
expression rules and its operands do not conflict, a read-modify-write is
in progress (`RExpr.rmwOpen`) and no rule but those that wait for it (a
call's or an atomic operation's) makes a step to `.wrong`: each
conjunct refutes the premises of one. The step to `.wrong` taken as
argument only fixes the configuration; the tests using this case on it
themselves, so that a mutant of the waiting premise fails in the test of
its rule. -/
theorem pend_pair_other {L : Linked} {E : EnvSpec} {log : List Event} {k : Cont} {a : Act}
    {stk : List Frame} {m : Mem} {st : PendStore} {v : Val} {n : ExprNode} {ty : QualType} {kids : List RExpr}
    (_ : Step L E log (.expr (.op plusNode intTy [.pend st (.val v []), .op n ty kids]) .discard k a stk m) none .wrong)
    (hst : st.rmw = true) (hk : ∀ k ∈ kids, (∃ w fp, k = .val w fp) ∨ ∃ p fp, k = .loc p fp)
    (halive : ∀ m₁, Mem.RevealMore m m₁ → ∃ blk, m₁.blocks st.blk = some blk ∧ blk.alive = true)
    (hns : ¬ RedInSlice L.target (L.enums a.unit) (.op n ty kids))
    (hvol : ¬ VolRedex L.target (L.enums a.unit) (.op n ty kids)) (hagg : ¬ AggNodeIn L.target (L.comps a.unit) (L.enums a.unit) n ty kids)
    (hub : ∀ m, ¬ RedUB ⟨L, a⟩ (.op n ty kids) m) (hkc : ¬ KidsConflict (unseqKids n kids)) :
    let e₀ := RExpr.op plusNode intTy [.pend st (.val v []), .op n ty kids]
    e₀.rmwOpen = true ∧
    (∀ {r r' e'}, Plug e₀ r r' e' → RedInSlice L.target (L.enums a.unit) r → (¬ ∃ r'' m', Red ⟨L, a⟩ r m r'' m') → False) ∧
    (∀ {r r' e'}, Plug e₀ r r' e' → RedUB ⟨L, a⟩ r m → False) ∧
    (∀ {n' ty' kids' r' e'}, Plug e₀ (.op n' ty' kids') r' e' → KidsConflict (unseqKids n' kids') → False) ∧
    (∀ {n' ty' kids' r' e'}, Plug e₀ (.op n' ty' kids') r' e' → (∀ k ∈ kids', k.done.isSome) →
      AggNodeIn L.target (L.comps a.unit) (L.enums a.unit) n' ty' kids' → False) ∧
    (∀ {xs body w ty cat loc e'}, Plug e₀ (.src (.mk (.stmtExpr xs body w) ty cat loc)) (.hole []) e' → False) ∧
    (∀ {r r' e'}, Plug e₀ r r' e' → VolRedex L.target (L.enums a.unit) r → False) := by
  intro e₀
  refine ⟨by simp [e₀, RExpr.rmwOpen, rmwOpenList, heldRead, hst], ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro r r' e' hp hin hno
    rcases plug_pend_pair hk hp with rfl | rfl | rfl | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
    · simp [RedInSlice, RExpr.done] at hin
    · obtain ⟨_, hb, ha⟩ := halive m .refl; exact hno ⟨_, _, .pendFire hb ha⟩
    · exact hns hin
    · exact hin
    · exact hin
  · intro r r' e' hp hu
    rcases plug_pend_pair hk hp with rfl | rfl | rfl | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
    · cases hu
      all_goals first
        | (obtain ⟨_, _, _, _, ht, ha, -⟩ := ‹RedReadsPick _ _ _ _ _ _ _›; (cases ht <;> cases ha); done)
        | (cases ‹BFRedex _ _ _›; done)
        | simp_all [RedInSlice, RExpr.done, NullptrRedex, accessed, bfAccessed, vaAccessed, compoundLhs]
    · cases hu
      all_goals first
        | (obtain ⟨_, _, _, _, ht, ha, -⟩ := ‹RedReadsPick _ _ _ _ _ _ _›; (cases ht <;> cases ha); done)
        | (have hrev := ‹Mem.RevealMore _ _›; have hno := ‹¬ ∃ _ _, Red _ (.pend _ _) _ _ _›
           obtain ⟨_, hb, ha⟩ := halive _ hrev
           exact hno ⟨_, _, .pendFire hb ha⟩)
        | (cases ‹BFRedex _ _ _›; done)
        | simp_all [NullptrRedex, accessed, bfAccessed, vaAccessed, compoundLhs, RExpr.done]
    · exact hub _ hu
    · cases hu
      all_goals first
        | (cases ‹BFRedex _ _ _›; done)
        | simp_all [RedInSlice, NullptrRedex, accessed, bfAccessed, vaAccessed, compoundLhs, RExpr.done]
    · cases hu
      all_goals first
        | (cases ‹BFRedex _ _ _›; done)
        | simp_all [RedInSlice, NullptrRedex, accessed, bfAccessed, vaAccessed, compoundLhs, RExpr.done]
  · intro n' ty' kids' r' e' hp hc
    rcases plug_pend_pair hk hp with h | h | h | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h
    · obtain ⟨i, j, ki, kj, hij, hi, hj, hc⟩ := hc
      rcases i with _ | _ | i <;> rcases j with _ | _ | j <;> simp [unseqKids, vmStride, plusNode, callNodeI] at hi hj hij <;> subst hi hj <;>
        simp [RExpr.touched, Conflict] at hc
    · exact hkc hc
  · intro n' ty' kids' r' e' hp hd hag
    rcases plug_pend_pair hk hp with h | h | h | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h
    · simp [RExpr.done] at hd
    · exact hagg hag
  · intro xs body w ty cat loc e' hp
    rcases plug_pend_pair hk hp with h | h | h | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h
  · intro r r' e' hp hv
    rcases plug_pend_pair hk hp with rfl | rfl | rfl | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
    · simp [VolRedex, plusNode] at hv
    · simp [VolRedex] at hv
    · exact hvol hv
    · simp [VolRedex] at hv
    · simp [VolRedex] at hv

/-- `x`'s pending increment, to block 0. -/
def stInc : PendStore := ⟨0, 0, [.int 1, .int 0, .int 0, .int 0], true⟩

theorem aMem_alive (m₁ : Mem) (h : Mem.RevealMore (aMem 5 0) m₁) :
    ∃ blk, m₁.blocks stInc.blk = some blk ∧ blk.alive = true :=
  reveal_alive h (b := 0) rfl rfl

/-- **No undefined behaviour of an atomic operation is judged while a
read-modify-write is in progress** (`Step.atomicUB`, `RExpr.rmwOpen`): in
`x++ + atomic_load_explicit(&a, memory_order_release)`, with `x++`'s
store pending, the load, which has no step (`load_order_ub`), does not
make the expression undefined until the store is made; nothing else
does either. -/
theorem atomic_ub_rmw_blocked (E : EnvSpec) (log : List Event) (k : Cont) (v : Val) :
    ¬ Step L2 E log (.expr (.op plusNode intTy [.pend stInc (.val v []), loadR .release]) .discard k actA []
      (aMem 5 0)) none .wrong :=
  by
  intro h
  obtain ⟨hrw, h1, h2, h3, h4, h5, h6⟩ := pend_pair_other h rfl (by simp) aMem_alive
    (by simp [RedInSlice, NodeInSlice, RExpr.done]) (by simp [VolRedex]) (by simp [AggNodeIn])
    (fun _ h => by cases h <;> first | (cases ‹BFRedex _ _ _›; done) | simp_all [RedInSlice, NodeInSlice, NullptrRedex, accessed, bfAccessed, vaAccessed, compoundLhs, RExpr.done])
    (fun ⟨i, j, _, _, hij, hi, hj, _⟩ => by rcases i with _ | i <;> rcases j with _ | j <;> simp [unseqKids, vmStride, plusNode, callNodeI] at hi hj hij)
  cases h
  case call | callUB | callPreUB | callPreCompUB | atomicUB | atomicVolUB | atomicHitUB | atomicUBSome | allocaUB =>
    exact absurd (hrw.symm.trans ‹RExpr.rmwOpen _ = false›) (by decide)
  case exprConflictUB hc =>
    obtain ⟨_, _, _, _, _, hp, hc⟩ := hc
    exact h3 hp hc
  all_goals try (case alloca hp _ =>
    obtain ⟨_, hp⟩ := plugRet_plug hp
    rcases plug_pend_pair (by simp) hp with h | h | h | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h)
  all_goals first
    | exact h1 ‹_› ‹_› ‹_›
    | exact h2 ‹_› ‹_›
    | exact h3 ‹_› ‹_›
    | exact h4 ‹_› ‹_› ‹_›
    | exact h5 ‹_›
    | exact h6 ‹_› ‹_›

/-- **Nor of a call** (`Step.callUB`): in `x++ + f(40, 2)` with `f` no
function (a pointer to no block), with `x++`'s store pending, the call,
which cannot be made, does not make the expression undefined until the
store is made. -/
theorem call_ub_rmw_blocked (E : EnvSpec) (log : List Event) (k : Cont) (v : Val) :
    ¬ Step L2 E log (.expr (.op plusNode intTy [.pend stInc (.val v []),
        .op callNodeI intTy [.val (.ptr (.blk 9 0 .whole)) [], .val (.int 40) [], .val (.int 2) []]]) .discard k actA []
      (aMem 5 0)) none .wrong :=
  by
  intro h
  obtain ⟨hrw, h1, h2, h3, h4, h5, h6⟩ := pend_pair_other h rfl (by simp) aMem_alive
    (by simp [RedInSlice, NodeInSlice, RExpr.done, callNodeI]) (by simp [VolRedex, callNodeI])
    (by simp [AggNodeIn, callNodeI])
    (fun _ h => by
      cases h <;> first | (cases ‹BFRedex _ _ _›; done) | simp_all [RedInSlice, NodeInSlice, NullptrRedex, callNodeI, accessed, bfAccessed, vaAccessed, compoundLhs, RExpr.done])
    (fun ⟨i, j, _, _, hij, hi, hj, hc⟩ => by
      rcases i with _ | _ | _ | i <;> rcases j with _ | _ | _ | j <;> simp [unseqKids, vmStride, plusNode, callNodeI] at hi hj hij <;> subst hi hj <;>
        simp [RExpr.touched, Conflict] at hc)
  cases h
  case call | callUB | callPreUB | callPreCompUB | atomicUB | atomicVolUB | atomicHitUB | atomicUBSome | allocaUB =>
    exact absurd (hrw.symm.trans ‹RExpr.rmwOpen _ = false›) (by decide)
  case exprConflictUB hc =>
    obtain ⟨_, _, _, _, _, hp, hc⟩ := hc
    exact h3 hp hc
  all_goals try (case alloca hp _ =>
    obtain ⟨_, hp⟩ := plugRet_plug hp
    rcases plug_pend_pair (by simp) hp with h | h | h | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h)
  all_goals first
    | exact h1 ‹_› ‹_› ‹_›
    | exact h2 ‹_› ‹_›
    | exact h3 ‹_› ‹_›
    | exact h4 ‹_› ‹_› ‹_›
    | exact h5 ‹_›
    | exact h6 ‹_› ‹_›

/-- **Nor of a volatile atomic access** (`Step.atomicVolUB`): `x++ +
atomic_load_explicit(&va, memory_order_release)` on a `volatile _Atomic
int`, with `x++`'s store pending. -/
theorem atomic_vol_ub_rmw_blocked (E : EnvSpec) (log : List Event) (k : Cont) (v : Val) :
    ¬ Step SemTestsVolatile.L E log (.expr (.op plusNode intTy [.pend stInc (.val v []), vaload .release]) .discard k
      actA [] (SemTestsVolatile.mem 8 SemTestsVolatile.seven vaI2)) none .wrong :=
  by
  intro h
  obtain ⟨hrw, h1, h2, h3, h4, h5, h6⟩ := pend_pair_other h rfl (by simp) (fun _ h => reveal_alive h (b := 0) rfl rfl)
    (by simp [RedInSlice, NodeInSlice, RExpr.done]) (by simp [VolRedex]) (by simp [AggNodeIn])
    (fun _ h => by
      cases h <;> first | (cases ‹BFRedex _ _ _›; done) | simp_all [RedInSlice, NodeInSlice, NullptrRedex, accessed, bfAccessed, vaAccessed, compoundLhs, RExpr.done])
    (fun ⟨i, j, _, _, hij, hi, hj, _⟩ => by rcases i with _ | i <;> rcases j with _ | j <;> simp [unseqKids, vmStride, plusNode, callNodeI] at hi hj hij)
  cases h
  case call | callUB | callPreUB | callPreCompUB | atomicUB | atomicVolUB | atomicHitUB | atomicUBSome | allocaUB =>
    exact absurd (hrw.symm.trans ‹RExpr.rmwOpen _ = false›) (by decide)
  case exprConflictUB hc =>
    obtain ⟨_, _, _, _, _, hp, hc⟩ := hc
    exact h3 hp hc
  all_goals try (case alloca hp _ =>
    obtain ⟨_, hp⟩ := plugRet_plug hp
    rcases plug_pend_pair (by simp) hp with h | h | h | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h)
  all_goals first
    | exact h1 ‹_› ‹_› ‹_›
    | exact h2 ‹_› ‹_›
    | exact h3 ‹_› ‹_›
    | exact h4 ‹_› ‹_› ‹_›
    | exact h5 ‹_›
    | exact h6 ‹_› ‹_›

/-- **Nor of a floating atomic read-modify-write that may be undefined**
(`Step.atomicUBSome`): `x++ + (a += s)` with `s` a signalling NaN
(`rmw_snan_ub`), with `x++`'s store pending. -/
theorem atomic_ub_some_rmw_blocked (E : EnvSpec) (log : List Event) (k : Cont) (v : Val) :
    ¬ Step L2 E log (.expr (.op plusNode intTy [.pend stInc (.val v []), snanR]) .discard k actA []
      (aMem 5 0)) none .wrong :=
  by
  intro h
  obtain ⟨hrw, h1, h2, h3, h4, h5, h6⟩ := pend_pair_other h rfl (by simp) aMem_alive
    (by simp [RedInSlice, NodeInSlice, RExpr.done]) (by simp [VolRedex]) (by simp [AggNodeIn])
    (fun _ h => by
      cases h <;> first | (cases ‹BFRedex _ _ _›; done) | simp_all [RedInSlice, NodeInSlice, NullptrRedex, accessed, bfAccessed, vaAccessed, compoundLhs, RExpr.done])
    (fun ⟨i, j, _, _, hij, hi, hj, hc⟩ => by
      rcases i with _ | _ | i <;> rcases j with _ | _ | j <;> simp [unseqKids, vmStride, plusNode, callNodeI] at hi hj hij <;> subst hi hj <;>
        simp [RExpr.touched, Conflict] at hc)
  cases h
  case call | callUB | callPreUB | callPreCompUB | atomicUB | atomicVolUB | atomicHitUB | atomicUBSome | allocaUB =>
    exact absurd (hrw.symm.trans ‹RExpr.rmwOpen _ = false›) (by decide)
  case exprConflictUB hc =>
    obtain ⟨_, _, _, _, _, hp, hc⟩ := hc
    exact h3 hp hc
  all_goals try (case alloca hp _ =>
    obtain ⟨_, hp⟩ := plugRet_plug hp
    rcases plug_pend_pair (by simp) hp with h | h | h | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h)
  all_goals first
    | exact h1 ‹_› ‹_› ‹_›
    | exact h2 ‹_› ‹_›
    | exact h3 ‹_› ‹_›
    | exact h4 ‹_› ‹_› ‹_›
    | exact h5 ‹_›
    | exact h6 ‹_› ‹_›

/-- A synthetic statement expression of type `int` declaring `char
big[1UL << 47]` (see `SemTestsCompLit.stmt_expr_alloc_ub`). -/
def bigSE : Ast.Expr := .mk (.stmtExpr #["big"] #[] none) intTy .rvalue default

/-- **Nor of a statement expression whose objects cannot be placed**:
see `Step.stmtExprUB`. -/
theorem stmt_expr_ub_rmw_blocked (E : EnvSpec) (log : List Event) (k : Cont) (v : Val) (m : Mem)
    (hm : ∃ blk, m.blocks 0 = some blk ∧ blk.alive = true) :
    ¬ Step SemTestsCompLit.LS E log (.expr (.op plusNode intTy [.pend stInc (.val v []), .src bigSE]) .discard k
      SemTestsCompLit.actBig [] m) none .wrong := by
  have hrw : (RExpr.op plusNode intTy [.pend stInc (.val v []), .src bigSE]).rmwOpen = true := by
    simp [RExpr.rmwOpen, rmwOpenList, heldRead, stInc]
  have hpos : ∀ {r r' e'}, Plug (.op plusNode intTy [.pend stInc (.val v []), .src bigSE]) r r' e' →
      r = .op plusNode intTy [.pend stInc (.val v []), .src bigSE] ∨ r = .pend stInc (.val v []) ∨
        r = .val v [] ∨ r = .src bigSE := by
    intro r r' e' hp
    cases hp with
    | here => exact .inl rfl
    | @kid _ _ _ i _ _ _ _ hi hp =>
      rcases i with _ | _ | i <;> simp at hi <;> subst hi
      · cases hp with
        | here => exact .inr (.inl rfl)
        | pend hp' => cases hp' with | here => exact .inr (.inr (.inl rfl))
      · cases hp with | here => exact .inr (.inr (.inr rfl))
  have halive : ∀ m₁, Mem.RevealMore m m₁ → ∃ blk, m₁.blocks stInc.blk = some blk ∧ blk.alive = true :=
    fun _ h => let ⟨_, hb, ha⟩ := hm; reveal_alive h hb ha
  intro h
  cases h
  case call | callUB | callPreUB | callPreCompUB | atomicUB | atomicVolUB | atomicHitUB | atomicUBSome | stmtExprUB =>
    exact absurd (hrw.symm.trans ‹RExpr.rmwOpen _ = false›) (by decide)
  case exprUB =>
    have hp := ‹Plug _ _ _ _›; have hin := ‹RedInSlice _ _ _›; have hno := ‹¬ ∃ _ _, Red _ _ _ _ _›
    rcases hpos hp with rfl | rfl | rfl | rfl
    · simp [RedInSlice, RExpr.done] at hin
    · obtain ⟨_, hb, ha⟩ := halive m .refl; exact hno ⟨_, _, .pendFire hb ha⟩
    · exact hin
    · exact hin
  case exprUBSome =>
    have hp := ‹Plug _ _ _ _›; have hu := ‹RedUB _ _ _›
    rcases hpos hp with rfl | rfl | rfl | rfl
    · cases hu
      all_goals first
        | (obtain ⟨_, _, _, _, ht, ha, -⟩ := ‹RedReadsPick _ _ _ _ _ _ _›; (cases ht <;> cases ha); done)
        | (cases ‹BFRedex _ _ _›; done)
        | simp_all [RedInSlice, RExpr.done, NullptrRedex, accessed, bfAccessed, vaAccessed, compoundLhs]
    · cases hu
      all_goals first
        | (obtain ⟨_, _, _, _, ht, ha, -⟩ := ‹RedReadsPick _ _ _ _ _ _ _›; (cases ht <;> cases ha); done)
        | (have hrev := ‹Mem.RevealMore _ _›; have hno := ‹¬ ∃ _ _, Red _ (.pend _ _) _ _ _›
           obtain ⟨_, hb, ha⟩ := halive _ hrev
           exact hno ⟨_, _, .pendFire hb ha⟩)
        | (cases ‹BFRedex _ _ _›; done)
        | simp_all [NullptrRedex, accessed, bfAccessed, vaAccessed, compoundLhs, RExpr.done]
    · cases hu <;> first | (cases ‹BFRedex _ _ _›; done) | simp_all [RedInSlice, NullptrRedex, accessed, bfAccessed, vaAccessed, compoundLhs, RExpr.done]
    · cases hu <;> first | (cases ‹BFRedex _ _ _›; done) | simp_all [RedInSlice, NullptrRedex, accessed, bfAccessed, vaAccessed, compoundLhs, RExpr.done]
  case allocaUB =>
    rcases hpos ‹Plug _ _ _ _› with h | h | h | h <;> cases h
  case exprConflictUB hc =>
    obtain ⟨_, _, _, _, _, hp, hc⟩ := hc
    rcases hpos hp with h | h | h | h <;> cases h
    obtain ⟨i, j, ki, kj, hij, hi, hj, hc⟩ := hc
    rcases i with _ | _ | i <;> rcases j with _ | _ | j <;> simp [unseqKids, vmStride, plusNode, callNodeI] at hi hj hij <;> subst hi hj <;>
      simp [RExpr.touched, Conflict] at hc
  case exprAggUB =>
    have hp := ‹Plug _ _ _ _›; have hd := ‹∀ k ∈ _, RExpr.done k |>.isSome›
    rcases hpos hp with h | h | h | h <;> cases h
    simp [RExpr.done] at hd
  case volUB =>
    have hp := ‹Plug _ _ _ _›; have hv := ‹VolRedex _ _ _›
    rcases hpos hp with rfl | rfl | rfl | rfl <;> simp [VolRedex, plusNode] at hv

def LG : Linked := { target := T, profile := fun _ => VerifiedCC.C.Profile.base, units := [unitG] }

def actG : Act := Act.start 0 (fd "main" .external .external (some gMainBody)) gMainBody

def gFn : Block := blk0 .untyped 1 1 (.function (some 0) "g") .unit none false

def mG : Mem := { blocks := fun b => if b = 2 then some gFn else none, next := 5, clock := 1, retMasks := [], handoffViews := [], vaSlots := fun _ _ => none, ambRep := id, vaLive := fun _ _ => false }

theorem mG_small : Small mG := by
  refine ⟨fun b blk hb => ?_, rfl⟩
  simp only [mG] at hb
  split at hb
  · cases hb; subst_vars; exact ⟨by decide, by decide, by decide, rfl⟩
  · cases hb

def callG : ExprNode := .call (ex (.var (.global "g"))) #[ex (.intConst 1)] gTy false

theorem call_atomic_param (E : EnvSpec) (log : List Event) (c : ExprCont) (k : Cont) (stk : List Frame) :
    ∃ a' m' bs, Step LG E log (.expr (.op callG intTy [.val (.ptr (.blk 2 0 .whole)) [], .val (.int 1) []]) c k actG stk mG)
      none (.stmt gBody.body (.endBlock bs .stop) a' (.internal (.hole []) c k actG :: stk) m') ∧
      a'.locals "x" = some 5 ∧ bs = [5] := by
  have h₁ := small_alloc mG 4 4 (LG.declTy 0 aIntTy) mG_small (by decide) (by decide) (by decide)
  have hs₁ : Mem.Initialise (mG.alloc 4 4 (LG.declTy 0 aIntTy) (.object true) .unit false).1 (.int 4 true) 4 (.blk 5 0 .whole) (.int 1) 5 0
      ((mG.alloc 4 4 (LG.declTy 0 aIntTy) (.object true) .unit false).1.update 5 (Mem.setBytes (parBlk 1 (LG.declTy 0 aIntTy)) 0 ((bytesOfInt 4 1).map .int))) :=
    .mk (.blk rfl rfl rfl (by decide) (aligned_of _ _ _ 0 4 rfl (Nat.dvd_refl 4) (Nat.dvd_zero 4))) rfl rfl
  refine ⟨_, _, _, .call (by first | exact noExprConflict_vals _ _ _ (by simp) | trivial)
    (.internal (p := .blk 2 0 .whole) (b := 2) (u := 0) (sym := "g") .here rfl (noConflict_empty [[], []] (by simp)) rfl rfl
      rfl rfl rfl rfl (Linked.compatTy_none (by decide))
      (.cons (.inl (Linked.compatTy_none rfl)) .nil) (by simp [Passable, Val.Indet]) rfl rfl
      (.cons (v := .int 1) rfl rfl ⟨_, small_consistent _ h₁⟩ hs₁ .nil)) rfl,
    rfl, rfl⟩

def aLdTy : QualType := .mk (.atomic (.float .longDouble) 8 8) {} none

def ldFTy : FunType := .mk intTy [aLdTy] false true

def ldBody : FunctionBody :=
  { params := #[⟨{ name := "x", type := aLdTy, align := 8, loc := default }, aLdTy, false, none⟩], locals := #[],
    body := .ret none }

def unitLd : Program :=
  { unitG with functions := #[{ fd "h" .external .external (some ldBody) with type := ldFTy },
    fd "main" .external .external (some gMainBody)] }

def LLd : Linked := { target := Target.x86_64_linux_ldbl64, profile := fun _ => VerifiedCC.C.Profile.base, units := [unitLd] }

def mLd : Mem := { mG with blocks := fun b => if b = 2 then some (blk0 .untyped 1 1 (.function (some 0) "h") .unit none false) else none }

theorem mLd_small : Small mLd := by
  refine ⟨fun b blk hb => ?_, rfl⟩
  simp only [mLd] at hb
  split at hb
  · cases hb; subst_vars; exact ⟨by decide, by decide, by decide, rfl⟩
  · cases hb

def callLd : ExprNode := .call (ex (.var (.global "h"))) #[.mk (.intConst 0) SemTestsFloat.ldQT .rvalue default] ldFTy false

/-- **An `_Atomic long double` parameter on `x86_64_linux_ldbl64`,
between units:** `int h(_Atomic long double x)` called as `h(0.0L)` is
entered, binding `x` to the binary64 value, which no ABI conversion
touches (`CallStep.internal`). Only a call or return across the
environment boundary passes an ABI value, so only those are outside
the domain (`noAbiTy`, `atomic_ldbl64`). -/
theorem call_atomic_ldbl64_param (E : EnvSpec) (log : List Event) (c : ExprCont) (k : Cont) (stk : List Frame) :
    ∃ a' m' bs, Step LLd E log (.expr (.op callLd intTy [.val (.ptr (.blk 2 0 .whole)) [], .val (.f64 0) []]) c k actG stk mLd)
      none (.stmt ldBody.body (.endBlock bs .stop) a' (.internal (.hole []) c k actG :: stk) m') ∧
      a'.locals "x" = some 5 ∧ bs = [5] := by
  have h₁ := small_alloc mLd 8 8 (LLd.declTy 0 aLdTy) mLd_small (by decide) (by decide) (by decide)
  refine ⟨_, _, _, .call (by first | exact noExprConflict_vals _ _ _ (by simp) | trivial)
    (.internal (p := .blk 2 0 .whole) (b := 2) (u := 0) (sym := "h") .here rfl (noConflict_empty [[], []] (by simp)) rfl rfl
      rfl rfl rfl rfl (Linked.compatTy_none (by decide))
      (.cons (.inl (Linked.compatTy_none rfl)) .nil) (by simp [Passable, Val.Indet]) rfl rfl
      (.cons (v := .f64 0) rfl rfl ⟨_, small_consistent _ h₁⟩
        (.mk (.blk rfl rfl rfl (by decide) (aligned_of _ _ _ 0 8 rfl (Nat.dvd_refl 8) (Nat.dvd_zero 8))) rfl rfl) .nil)) rfl,
    rfl, rfl⟩

/-- A program on the default target, and an enum table whose entry 0
is `enum E { A }`, of compatible type `unsigned int`. -/
def LT0 : Linked := { target := T, profile := fun _ => VerifiedCC.C.Profile.base, units := [] }

def esU : Array EnumInfo :=
  #[{ tag := some "E", compatible := .uint, fixedUnderlying := false, enumerators := #[("A", 0)], complete := true }]

/-- **An `_Atomic enum E` result of the environment is read as an
`enum E` one** (`OfAbiRet` of `CType.nonAtomic`, then `OfAbi.enum`: as
its compatible type, docs/C-SEMANTICS.md, *Enumerated types at the
boundary*): the call is not outside the domain (`noAbiTy` is `false`),
and 32 bits are its value, so a return from an external `_Atomic enum E
get(void)` is not the environment's violation. -/
theorem atomic_enum_ret_read (m : Mem) :
    noAbiTy T (.atomic (.enum 0) 4 4) = false ∧
      OfAbiRet LT0 #[] esU m (CType.atomic (.enum 0) 4 4).nonAtomic (some (.mk 32 7)) m (.int 7) :=
  ⟨rfl, .val (.enum rfl rfl (OfAbi.int (n := 4) (v := 7) (by decide) rfl rfl))⟩

/-- **An `_Atomic struct S` result of the environment is read as a
`struct S` one** (`OfAbiRet` of `CType.nonAtomic`, the structure ABI):
4 bytes for unit 1's 4-byte structure of `SemTestsStructAbi.L2u` are
its value, so a return from an external `_Atomic(struct S) get(void)` is
not the environment's violation. -/
theorem ext_atomic_struct_ret (m : Mem) :
    OfAbiRet SemTestsStructAbi.L2u (SemTestsStructAbi.L2u.comps 1) (SemTestsStructAbi.L2u.enums 1) m
      (CType.atomic (.composite 0) 4 4).nonAtomic
      (some (.agg (List.replicate 4 0))) m (.agg ((List.replicate 4 0).map .int)) :=
  .val (.agg rfl)

/-- The `atomic_flag` of GCC's `<stdatomic.h>` (`_Atomic struct { _Bool
__val; }`) has no size, so a program that uses an `atomic_flag` object,
even one the environment defines (an external declaration), does not
link (`Linked.WF.objTypes`: `DeclTypeOK`). -/
theorem atomic_flag_decl_not_ok (cs : Array Composite) (es : Array EnumInfo) : ¬ DeclTypeOK T cs es (.atomic (.composite 0) 1 1) := by
  intro h
  simp [DeclTypeOK, objSize, scalarSize, atomicScalarOk] at h

/-- A callback into `int g(_Atomic int x)` (its block, 3, shared at 64):
the environment passes a 32-bit `int` (`Step.callIn` reads it as the
unqualified parameter type) and `x` is bound to it, which is not the
environment's violation; an `int` argument the environment did not pass
(`AbiVal.unread false 32`) has the parameter's shape and is its
violation (`EnvViolation`); a 64-bit argument does not have the shape
(`CallInShape`, of the non-atomic type), so passing it is impossible,
not even a violation. -/
def gShared : Block := blk0 .untyped 1 1 (.function (some 0) "g") .unit (some 64) true

def mGs : Mem := { blocks := fun b => if b = 3 then some gShared else none, next := 5, clock := 1, retMasks := [], handoffViews := [], vaSlots := fun _ _ => none, ambRep := id, vaLive := fun _ _ => false }

/-- `SemTestsR1.Small`, but a block may be revealed at the placement
`small_consistent` uses (`16 * (b + 1)`). -/
def SmallAt (m : Mem) : Prop :=
  (∀ b blk, m.blocks b = some blk → b < 8 ∧ blk.size ≤ 16 ∧ blk.align ∣ 16 ∧
    (blk.addr = none ∨ blk.addr = some (16 * (b + 1)))) ∧ m.constraints = []

theorem smallAt_consistent (m : Mem) (h : SmallAt m) : Mem.Consistent m (fun b => 16 * (b + 1)) := by
  refine ⟨fun b blk hb => ?_, fun b b' blk blk' hne hb hb' _ _ => ?_, by simp [h.2]⟩
  · obtain ⟨h₁, h₂, h₃, h₄⟩ := h.1 b blk hb
    have hb8 : (b : Nat) < 8 := h₁
    refine Block.placed_of_le (Nat.mod_eq_zero_of_dvd (Nat.dvd_trans h₃ (Nat.dvd_mul_right 16 _)))
      ((fun x : Nat => show 0 < 16 * (x + 1) by omega) b)
      ((fun x s : Nat => fun (_ : x < 8) (_ : s ≤ 16) => show 16 * (x + 1) + s ≤ Mem.addrBound from
        Nat.le_trans (by omega : 16 * (x + 1) + s ≤ 144) (by decide)) b _ hb8 h₂) ?_
    · intro a ha; rcases h₄ with h₄ | h₄ <;> rw [h₄] at ha <;> cases ha; rfl
  · obtain ⟨-, h₂, -⟩ := h.1 b blk hb
    obtain ⟨-, h₂', -⟩ := h.1 b' blk' hb'
    have key : ∀ x y s s' : Nat, x ≠ y → s ≤ 16 → s' ≤ 16 →
        16 * (x + 1) + s ≤ 16 * (y + 1) ∨ 16 * (y + 1) + s' ≤ 16 * (x + 1) := by
      intros; omega
    exact key b b' _ _ hne h₂ h₂'

theorem callIn_atomic_param (log : List Event) :
    (∃ a' m' bs, Step LG {} log (.wait [] mGs) (some (.callIn 64 [.mk 32 1] [] 0 0))
      (.stmt gBody.body (.endBlock bs .stop) a' [] m') ∧ a'.locals "x" = some 5) ∧
    ¬ EnvViolation LG {} log [] mGs (.callIn 64 [.mk 32 1] [] 0 0) ∧
    EnvViolation LG {} log [] mGs (.callIn 64 [.unread false 32] [] 0 0) ∧
    ¬ EnvViolation LG {} log [] mGs (.callIn 64 [.mk 64 1] [] 0 0) := by
  have ht : CallInTarget LG mGs 64 0 { fd "g" .external .external (some gBody) with type := gTy } gBody :=
    ⟨3, _, "g", rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have h₁ : SmallAt (mGs.alloc 4 4 (LG.declTy 0 aIntTy) (.object true) .unit false).1 := by
    refine ⟨fun b blk hb => ?_, rfl⟩
    simp only [Mem.alloc, Mem.update, mGs] at hb
    by_cases h5 : b = 5
    · subst h5; simp only [↓reduceIte, Option.some.injEq] at hb; subst hb
      exact ⟨by decide, by decide, by decide, .inl rfl⟩
    · by_cases h3 : b = 3
      · subst h3; simp only [h5, ↓reduceIte, Option.some.injEq] at hb; subst hb
        exact ⟨by decide, by decide, by decide, .inr rfl⟩
      · simp [h5, h3] at hb
  have hs₁ : Mem.Initialise (mGs.alloc 4 4 (LG.declTy 0 aIntTy) (.object true) .unit false).1 (.int 4 true) 4 (.blk 5 0 .whole) (.int 1) 5 0
      ((mGs.alloc 4 4 (LG.declTy 0 aIntTy) (.object true) .unit false).1.update 5 (Mem.setBytes (parBlk 1 (LG.declTy 0 aIntTy)) 0 ((bytesOfInt 4 1).map .int))) :=
    .mk (.blk rfl rfl rfl (by decide) (aligned_of _ _ _ 0 4 rfl (Nat.dvd_refl 4) (Nat.dvd_zero 4))) rfl rfl
  have hg : ∀ u d body, CallInTarget LG mGs 64 u d body → u = 0 ∧ body = gBody := by
    rintro u d body ⟨b, blk, f, hb, -, -, -, hk, hd, -⟩
    simp only [mGs] at hb
    split at hb
    · cases hb; cases hk; cases hd; exact ⟨rfl, rfl⟩
    · cases hb
  refine ⟨⟨_, _, _, .callIn trivial ht (by decide) .nil
    (.scalar rfl (.cons (.int (k := .int) (n := 4) (by decide) rfl rfl) .nil)) rfl
    (.cons (v := .int 1) rfl rfl ⟨_, smallAt_consistent _ h₁⟩ hs₁ .nil) (Mem.not_envMeets_zero _ _), rfl⟩, ?_, ?_, ?_⟩
  · rintro (⟨-, hbad⟩ | ⟨m₁, hops, -, hnc | hnt | ⟨u', d', body', ⟨b, blk, f, hb, -, -, -, hk, hd, -⟩, hnr⟩ | hm⟩)
    · cases hbad
    · exact hnc trivial
    · cases hops; exact hnt ⟨_, _, _, ht⟩
    · cases hops
      simp only [mGs] at hb
      split at hb
      · cases hb; cases hk; cases hd
        exact hnr ⟨_, _, _, .scalar rfl (.cons (.int (k := .int) (n := 4) (v := 1) (by decide) rfl rfl) .nil)⟩
      · cases hb
    · exact Mem.not_envMeets_zero _ _ hm
  · refine .inr ⟨_, .nil, .inr ⟨0, _, _, ht, by decide, rfl⟩, .inr (.inr (.inl ⟨0, _, _, ht, ?_⟩))⟩
    rintro ⟨_, _, _, ⟨-, hl⟩ | ⟨hm⟩⟩
    rotate_left; · exact absurd hm (by decide)
    cases hl with
    | cons h _ => cases h
  · intro hv
    have hsh : CallInShape LG mGs 64 [.mk 64 1] := by
      rcases hv with ⟨hsh, -⟩ | ⟨m₁, hops, hsh, -⟩
      · exact hsh
      · cases hops; exact hsh
    rcases hsh with hn | ⟨u', d', body', h', -, hsh⟩
    · exact hn ⟨_, _, _, ht⟩
    · obtain ⟨rfl, rfl⟩ := hg u' d' body' h'
      simp only [inShapes] at hsh
      split at hsh <;> cases hsh

/-- `int g(volatile _Atomic int x)`, as `gBody`. -/
def gvTy : FunType := .mk intTy [vaIntTy] false true

def gvBody : FunctionBody :=
  { params := #[⟨{ name := "x", type := vaIntTy, align := 4, loc := default }, vaIntTy, false, none⟩], locals := #[],
    body := .ret none }

def unitGv : Program := { unitG with
  functions := #[{ fd "g" .external .external (some gvBody) with type := gvTy },
    fd "main" .external .external (some gMainBody)] }

def LGv : Linked := { target := T, profile := fun _ => VerifiedCC.C.Profile.base, units := [unitGv] }

/-- A callback into `int g(volatile _Atomic int x)` with a 32-bit `int`
argument: `Step.callInVol` reads it as the unqualified base type
(`CType.nonAtomic`), binds `x` to it, and goes on to the entry write of
the volatile parameter (`volEntry`), before the body. -/
theorem callInVol_atomic_param (log : List Event) :
    ∃ a' m' bs, Step LGv {} log (.wait [] mGs) (some (.callIn 64 [.mk 32 1] [] 0 0))
      (.stmt (volEntry gvBody) (.endBlock bs .stop) a' [] m') ∧ a'.locals "x" = some 5 := by
  have ht : CallInTarget LGv mGs 64 0 { fd "g" .external .external (some gvBody) with type := gvTy } gvBody :=
    ⟨3, _, "g", rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have h₁ : SmallAt (mGs.alloc 4 4 (LGv.declTy 0 vaIntTy) (.object true) .unit false).1 := by
    refine ⟨fun b blk hb => ?_, rfl⟩
    simp only [Mem.alloc, Mem.update, mGs] at hb
    by_cases h5 : b = 5
    · subst h5; simp only [↓reduceIte, Option.some.injEq] at hb; subst hb
      exact ⟨by decide, by decide, by decide, .inl rfl⟩
    · by_cases h3 : b = 3
      · subst h3; simp only [h5, ↓reduceIte, Option.some.injEq] at hb; subst hb
        exact ⟨by decide, by decide, by decide, .inr rfl⟩
      · simp [h5, h3] at hb
  have hs₁ : Mem.Initialise (mGs.alloc 4 4 (LGv.declTy 0 vaIntTy) (.object true) .unit false).1 (.int 4 true) 4 (.blk 5 0 .whole) (.int 1) 5 0
      ((mGs.alloc 4 4 (LGv.declTy 0 vaIntTy) (.object true) .unit false).1.update 5 (Mem.setBytes (parBlk 1 (LGv.declTy 0 vaIntTy)) 0 ((bytesOfInt 4 1).map .int))) :=
    .mk (.blk rfl rfl rfl (by decide) (aligned_of _ _ _ 0 4 rfl (Nat.dvd_refl 4) (Nat.dvd_zero 4))) rfl rfl
  exact ⟨_, _, _, .callInVol trivial ht (by decide) .nil
    (.scalar rfl (.cons (.int (k := .int) (n := 4) (by decide) rfl rfl) .nil)) rfl
    (.cons (v := .int 1) rfl rfl ⟨_, smallAt_consistent _ h₁⟩ hs₁ .nil) (Mem.not_envMeets_zero _ _), rfl⟩

/-- `mGs` with a live announced buffer at `0x7f00` (block 4). -/
def gsBuf : Block :=
  { size := 16, align := 1, contents := fun _ => .undef, alive := true, addr := some 0x7f00, exposed := true,
    born := 0, died := none, shared := true, owner := .envHeap, kind := .object true, ty := .unknown }

def mGsBuf : Mem := { mGs with blocks := fun b => if b = 4 then some gsBuf else mGs.blocks b }

theorem mGsBuf_meets : mGsBuf.EnvMeets 0x7000 0x8000 :=
  ⟨4, _, _, rfl, rfl, rfl, rfl, by decide, by decide, by decide, by decide⟩

/-- **The same callback, its stack `[0x7000, 0x8000)` meeting the
buffer, does not reach the volatile parameter's entry write** (#645 PR
C2a: `Step.callInVol` takes the overlap's negation). -/
theorem callInVol_overlap_no_entry (log : List Event) (k : Cont) (a' : Act) (stk : List Frame) (m' : Mem) :
    ¬ Step LGv {} log (.wait [] mGsBuf) (some (.callIn 64 [.mk 32 1] [] 0x7000 0x8000))
      (.stmt (volEntry gvBody) k a' stk m') := by
  intro h
  generalize hs : State.stmt (volEntry gvBody) k a' stk m' = s at h
  cases h
  all_goals first
    | (cases hs; done)
    | (rename_i hops hbr _; cases hops; exact hbr mGsBuf_meets)

/-- A function without a prototype is compatible with one whose
parameter types are unchanged by the default argument promotions
(6.7.6.3p15). An atomic parameter promotes as its base does, as GCC has
it: `int g();` and `int g(_Atomic short)` are not compatible, `int g();`
and `int g(_Atomic int)` are. -/
theorem atomic_promo :
    promoChanges (.atomic (.int .short) 2 2) = true ∧ promoChanges aIntTy.ty = false ∧
    tyCompat (.function (.mk intTy [] false false))
      (.function (.mk intTy [.mk (.atomic (.int .short) 2 2) {} none] false true)) = false ∧
    tyCompat (.function (.mk intTy [] false false)) (.function gTy) = true := by
  decide

/-- The type check of a call to the environment (`ExtTypeOK`) matches an
argument against the unqualified parameter type too: a call through
`int h(_Atomic int)` with an `int` argument is well typed (6.5.2.2p7). -/
def hTy : FunType := .mk intTy [aIntTy] false true

theorem ext_atomic_param : ExtTypeOK LG 0 0 hTy [.int .int] [.int 1] hTy false :=
  ⟨Linked.compatBy_none (by decide), fun _ => .cons (.inl (Linked.compatBy_none (by decide))) .nil⟩

/-- A result of atomic type is passed as its base type: an external
`_Atomic int g(void)` whose call is pending (the frame keeps the
declared `_Atomic int`) returns a 32-bit `int` (`Step.extRet`, through
`OfAbiRet` of `CType.nonAtomic`). -/
theorem ext_atomic_ret (log : List Event) (c : ExprCont) (k : Cont) (a : Act) (m : Mem) (hbr : ¬ RetBreach log m) :
    Step LG {} log (.wait [.pending "g" [] [] aIntTy (.hole []) c k a] m) (some (.extRet (some (.mk 32 7)) []))
      (.expr (.val (.int 7) []) c k { a with outDest := none } [] (m.endEnvWrite a.outDest).popView) :=
  .extRet trivial .nil (by
    unfold ExtRetVal
    rw [if_neg (by rw [show retInMem LG.target (LG.comps a.unit) (LG.enums a.unit) aIntTy.ty = false from rfl]; decide)]
    exact .val (.int (k := .int) (n := 4) (by decide) rfl rfl)) .here hbr

/-- ... and so is a result returned to the environment: a function
`_Atomic int k(void)` returns 7 as a 32-bit `int` (`Step.retOut`,
through `ToAbiRet` of `CType.nonAtomic`). -/
def actK : Act :=
  Act.start 0 { fd "k" .external .external (some gMainBody) with type := .mk aIntTy [] false true } gMainBody

theorem retOut_atomic (log : List Event) :
    Step LG {} log (.ret (.int 7) .stop actK [] Mem.empty) (some (.retOut (some (.mk 32 7)) (fun _ => none))) (.wait [] Mem.empty.recordRet) :=
  .retOut (fun _ _ _ _ _ h => by cases h) rfl (.val (.int rfl))
    (.done fun _ _ _ hb => by simp [Cont.scopes, Mem.freeAll, Mem.empty] at hb)
    (.done fun _ ⟨_, _, _, _, _, ⟨hb, _⟩, _⟩ => by simp [Cont.scopes, Mem.freeAll, Mem.empty] at hb)
    fun _ _ _ _ ⟨hb, _⟩ => by simp [Mem.freeAll, Mem.empty] at hb

/-- An atomic floating type is floating (`isFltTy`), and an `_Atomic
double` argument is read as a `double` one is, from an SSE value
(`CType.nonAtomic` at the ABI sites). -/
theorem atomic_flt_ty (m : Mem) (x : BitVec 64) :
    isFltTy (.atomic (.float .double) 8 8) = true ∧ isFltTy aIntTy.ty = false ∧
      OfAbi T #[] #[] m (CType.atomic (.float .double) 8 8).nonAtomic (.sse 64 x) m (.f64 x) :=
  ⟨rfl, rfl, .f64 rfl⟩

/-! ### Operands, and what is outside -/

/-- `kidsOf` unfolds the atomic nodes into their operands: the object
(and `expected`) as lvalues, the values. -/
theorem kids_atomic (o : MemOrder) (op : AtomicRMWOp) (old weak : Bool) :
    kidsOf (.atomicLoad (lv aIntTy) o false) = some [lv aIntTy] ∧
    kidsOf (.atomicStore (lv aIntTy) vE o false) = some [lv aIntTy, vE] ∧
    kidsOf (.atomicExchange (lv aIntTy) vE o false) = some [lv aIntTy, vE] ∧
    kidsOf (.atomicRMW op (lv aIntTy) vE old o) = some [lv aIntTy, vE] ∧
    kidsOf (.atomicCompareExchange (lv aIntTy) (lv intTy) vE weak o o false false) = some [lv aIntTy, lv intTy, vE] ∧
    kidsOf (.atomicFence o) = some [] ∧ kidsOf (.atomicSignalFence o) = some [] :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- GCC's buffer forms (`buffer` set; the approved coverage loss,
docs/C-SEMANTICS.md, *Atomic operations*) are outside the semantics: no
operand unfolding (`kidsOf`) and no atomic redex (`AtomicNodeIn`), so
stuck, not undefined; the intake refuses every atomic operation
(`slice.atomic`, `SemTestsAtomicsFrontend.frontend_buffer_forms`). -/
theorem buffer_forms_outside (o : MemOrder) (weak wb : Bool) :
    kidsOf (.atomicLoad (lv aIntTy) o true) = none ∧ kidsOf (.atomicStore (lv aIntTy) vE o true) = none ∧
    kidsOf (.atomicExchange (lv aIntTy) vE o true) = none ∧
    kidsOf (.atomicCompareExchange (lv aIntTy) (lv intTy) vE weak o o true wb) = none ∧
    ¬ AtomicNodeIn T #[] (.atomicLoad (lv aIntTy) o true) ∧ ¬ AtomicNodeIn T #[] (.atomicStore (lv aIntTy) vE o true) ∧
    ¬ AtomicNodeIn T #[] (.atomicExchange (lv aIntTy) vE o true) ∧
    ¬ AtomicNodeIn T #[] (.atomicCompareExchange (lv aIntTy) (lv intTy) vE weak o o true wb) := by
  refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩ <;> simp [AtomicNodeIn]

/-- Outside the semantics (not `AtomicRedex`, so stuck, not undefined):
a read-modify-write or compare-exchange on a volatile object (a volatile
exchange has a step, `tas_void_steps`); an
object that is not lock-free (a misaligned `long`, an `__int128`); GCC's
`x += p` on an atomic integer. -/
theorem stuck_outside :
    ¬ AtomicRedex T #[] (rmwR addOp false 1 vaIntTy) ∧
    ¬ AtomicRedex T #[] (.op (.atomicCompareExchange (lv vaIntTy) (lv intTy) vE false .seqCst .seqCst false false) intTy
        [.loc (.blk 0 0 .whole) [], .loc (.blk 1 0 .whole) [], .val (.int 1) []]) ∧
    ¬ AtomicRedex T #[] (.op (.atomicCompareExchange (lv aIntTy) (lv (.mk (.int .int) { volatile := true } none)) vE
        false .seqCst .seqCst false false) intTy [.loc (.blk 0 0 .whole) [], .loc (.blk 1 0 .whole) [], .val (.int 1) []]) ∧
    ¬ AtomicRedex T #[] (loadR .seqCst [] (.mk (.atomic (.int .long) 8 4) {} none)) ∧
    ¬ AtomicRedex T #[] (loadR .seqCst [] (.mk (.atomic (.int .int128) 16 16) {} none)) ∧
    ¬ AtomicRedex T #[] (rmwR (.intPtrAdd 4 .pointerToInt) false 1) ∧
    -- Operands not evaluated yet: not a redex.
    ¬ AtomicRedex T #[] (.op (.atomicLoad (lv aIntTy) .seqCst false) intTy [.src (lv aIntTy)]) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  rotate_left 6
  · rintro ⟨h, -⟩; simp [RExpr.done] at h
  all_goals rintro ⟨-, h⟩
  · exact absurd h.1 (by decide)
  · obtain ⟨_, _, _, h, -⟩ := h; cases h
  · obtain ⟨_, _, _, -, h, -⟩ := h; cases h
  · unfold AtomicNodeIn at h; exact absurd h (by decide)
  · unfold AtomicNodeIn at h; exact absurd h (by decide)
  · exact h.2

/-! ### K&R atomic parameters -/

/-- `b` of `int f(b) _Atomic _Bool b; ...`: declared `_Atomic _Bool`,
passed the promoted `int` (6.5.2.2p6). -/
def pKnrABool : Param := { var := { name := "b", type := aBoolTy, align := 1, loc := default }, incoming := intTy }

/-- **A K&R `_Atomic _Bool` parameter holds its argument converted**
(C17 6.9.1p10, 6.5.16.1p2, 6.3.1.2): `f(2)` for `int f(b) _Atomic _Bool
b; ...` binds `b` (block 0) to the byte 1, which a `_Bool` load reads
as 1; the unconverted 2 a `_Bool` object cannot hold. -/
theorem knr_atomic_bool_bind (u : Nat) (d : FunctionDecl) (body : FunctionBody) :
    ∃ a₁ m₁, BindParams SemTestsVolatile.L (Act.start u d body) Mem.empty [pKnrABool] [.int 2] a₁ m₁ [0] ∧
      ∀ bk, m₁.blocks 0 = some bk → Mem.getBytes bk 0 1 = [.int 1] := by
  refine ⟨_, _, .cons rfl rfl ⟨SemTestsVolatile.pl2, ?c1⟩ (.mk (.blk rfl rfl rfl (by vdecide) ?al1) rfl rfl) .nil,
    fun bk h => by injection h with h; subst h; rfl⟩
  case al1 => intro pl hc; exact (hc.1.1 0 _ rfl).1
  refine SemTestsVolatile.consistent2 (fun b bk h => ?_) (by vdecide) rfl
  by_cases h0 : b = 0
  · subst h0; cases h; exact ⟨by vdecide, by vdecide, by vdecide, by vdecide, by vdecide, fun a ha => by cases ha⟩
  · simp [Mem.alloc, Mem.empty, Mem.update, h0] at h

/-- `b` as the frontend records it (lean-c-frontend#143,
`SemTestsAtomicsFrontend.frontend_knr_atomic_incoming`): its incoming
type is `_Atomic int`, the base promoted and `_Atomic` kept. -/
def pKnrABoolA : Param := { var := { name := "b", type := aBoolTy, align := 1, loc := default }, incoming := aIntTy }

/-- **Also with the frontend's `_Atomic int` incoming type**, `f(2)`
binds `b` to the byte 1 (`entryVal` converts from an atomic integer
incoming type too). -/
theorem knr_atomic_bool_bind_atomic_incoming (u : Nat) (d : FunctionDecl) (body : FunctionBody) :
    ∃ a₁ m₁, BindParams SemTestsVolatile.L (Act.start u d body) Mem.empty [pKnrABoolA] [.int 2] a₁ m₁ [0] ∧
      ∀ bk, m₁.blocks 0 = some bk → Mem.getBytes bk 0 1 = [.int 1] := by
  refine ⟨_, _, .cons rfl rfl ⟨SemTestsVolatile.pl2, ?c1⟩ (.mk (.blk rfl rfl rfl (by vdecide) ?al1) rfl rfl) .nil,
    fun bk h => by injection h with h; subst h; rfl⟩
  case al1 => intro pl hc; exact (hc.1.1 0 _ rfl).1
  refine SemTestsVolatile.consistent2 (fun b bk h => ?_) (by vdecide) rfl
  by_cases h0 : b = 0
  · subst h0; cases h; exact ⟨by vdecide, by vdecide, by vdecide, by vdecide, by vdecide, fun a ha => by cases ha⟩
  · simp [Mem.alloc, Mem.empty, Mem.update, h0] at h

/-- `x` of `int g(x) _Atomic float x; ...`: passed a `double`. -/
def pKnrAFlt : Param :=
  { var := { name := "x", type := aFltTy, align := 4, loc := default }, incoming := SemTestsVolatile.dblTy }

/-- **A K&R `_Atomic float` parameter is bound to its rounded argument**
(`BindParams.consFlt`, 6.5.16.1p2: the conversion is to the non-atomic
type), as a `float` one is (`SemTestsVolatile.knr_float_bind_of`). -/
theorem knr_atomic_float_bind (u : Nat) (d : FunctionDecl) (body : FunctionBody) (a : BitVec 64) (r : BitVec 32)
    (hr : X86Float.C.Double.ToFloatPermitted (.ofBits a) (.ofBits r)) :
    ∃ a₁ m₁, BindParams SemTestsVolatile.L (Act.start u d body) Mem.empty [pKnrAFlt] [.f64 a] a₁ m₁ [0] ∧
      ∀ bk, m₁.blocks 0 = some bk → Mem.getBytes bk 0 4 = (bytesOfInt 4 r.toNat).map .int := by
  refine ⟨_, _, .consFlt (fk₁ := .double) (fk₂ := .float) (v' := .f32 r) rfl rfl ⟨SemTestsVolatile.pl2, ?c1⟩ rfl rfl
    (by vdecide) rfl rfl (.f64f32 hr) (.mk (.blk rfl rfl rfl (by vdecide) ?al1) rfl rfl) .nil,
    fun bk h => by injection h with h; subst h; rfl⟩
  case al1 => intro pl hc; exact (hc.1.1 0 _ rfl).1
  refine SemTestsVolatile.consistent2 (fun b bk h => ?_) (by vdecide) rfl
  by_cases h0 : b = 0
  · subst h0; cases h; exact ⟨by vdecide, by vdecide, by vdecide, by vdecide, by vdecide, fun a ha => by cases ha⟩
  · simp [Mem.alloc, Mem.empty, Mem.update, h0] at h

/-! ### Variadic definitions with an atomic named parameter -/

/-- `int f(_Atomic int n, ...)`, as `SemTestsVarargs.fdV` with `n` atomic. -/
def paramAN : Param := ⟨{ name := "n", type := aIntTy, align := 4, loc := default }, aIntTy, false, none⟩
def fVA : FunType := .mk intTy [aIntTy] true true
def bodyVA : FunctionBody := { params := #[paramAN], locals := #[], body := .ret none }
def fdVA : FunctionDecl := { SemTestsVarargs.fdV with type := fVA, body := some bodyVA }
def unitAV : Program := { SemTestsVarargs.unitV with functions := #[fdVA] }
def LAV : Linked := { target := T, profile := fun _ => VerifiedCC.C.Profile.base, units := [unitAV] }
def callAF (a : Ast.Expr) : ExprNode :=
  .call (SemTestsVarargs.exI (.var (.global "f"))) #[SemTestsVarargs.exI (.intConst 1), a] fVA false

def mAN : Mem :=
  ((SemTestsVarargs.mF.alloc 4 4 (LAV.declTy 0 aIntTy) (.object true) .unit false).1.commit (.blk 1 0 .whole) true).update 1
    (Mem.setBytes { SemTestsVarargs.nBlk with kind := .object true, ty := LAV.declTy 0 aIntTy } 0 ((bytesOfInt 4 (convInt T .int 1)).map .int))

def mAE : Mem := ((mAN.alloc vaRegSaveSize 16 .untyped (.object true) .unit false).1.alloc 1 16 .untyped (.object true) .unit false).1.vaInstall 2 3 SemTestsVarargs.layF

/-- **A variadic call enters a definition with an atomic named
parameter** (`CallStep.internalVa`): `f(1, 5)` for `int f(_Atomic int
n, ...)` binds `n` to 1 and lays out 5 at offset 8 of the register save
area, as for an `int n` (`SemTestsVarargs.call_va_enters`): the named
parameters are matched (`ArgsOK`) and laid out (`vaFixed`) as their
unqualified types (`CType.nonAtomic`). -/
theorem call_va_atomic_param (E : EnvSpec) (log : List Event) (c : ExprCont) (k : Cont) (stk : List Frame) :
    ∃ s k' a' stk', CallStep LAV E log (.op (callAF (SemTestsVarargs.exI (.intConst 5))) intTy
        [.val (.ptr (.blk 0 0 .whole)) [], .val (.int 1) [], .val (.int 5) []]) c k SemTestsVarargs.actNo stk
        SemTestsVarargs.mF none (.stmt s k' a' stk' mAE) ∧
      a'.va = some ⟨2, 3, 8, vaGpEnd, 0⟩ := by
  have hout : ∀ (m : Mem), m = (SemTestsVarargs.mF.alloc 4 4 (LAV.declTy 0 aIntTy) (.object true) .unit false).1 ∨
      m = ((mAN.alloc vaRegSaveSize 16 .untyped (.object true) .unit false).1.alloc 1 16 .untyped (.object true) .unit false).1 → ∀ b, 4 ≤ b → m.blocks b = none := by
    rintro m (rfl | rfl) b hb <;>
    · have h₀ : b ≠ 0 := (fun x : Nat => fun (_ : 4 ≤ x) => show x ≠ 0 by omega) b hb
      have h₁ : b ≠ 1 := (fun x : Nat => fun (_ : 4 ≤ x) => show x ≠ 1 by omega) b hb
      have h₂ : b ≠ 2 := (fun x : Nat => fun (_ : 4 ≤ x) => show x ≠ 2 by omega) b hb
      have h₃ : b ≠ 3 := (fun x : Nat => fun (_ : 4 ≤ x) => show x ≠ 3 by omega) b hb
      simp [Mem.alloc, Mem.update, mAN, SemTestsVarargs.mF, Mem.commit, h₀, h₁, h₂, h₃]
  refine ⟨_, _, _, _, .internalVa (p := .blk 0 0 .whole) (b := 0) (u := 0) (sym := "f") (d := fdVA) (body := bodyVA)
    (gp := 8) (o := 0) (lay := SemTestsVarargs.layF) (osz := 0) (m' := mAN)
    .here rfl (SemTestsVarargs.noConflict_nil3) rfl rfl rfl rfl rfl rfl (fun _ h => nomatch h)
    (Linked.compatTy_none (by decide))
    (.cons (.inl (Linked.compatTy_none rfl)) (.extra rfl)) (by simp [Passable, Val.Indet])
    (.cons (v := .int 1) rfl rfl
      ⟨_, SemTestsVarargs.consistent_fin _ 4 (by decide) rfl (hout _ (.inl rfl)) (by decide)⟩
      (.mk (.blk rfl rfl rfl (by decide) (SemTestsVarargs.aligned_of rfl (by decide) (by decide))) rfl rfl) .nil)
    rfl rfl ⟨_, SemTestsVarargs.consistent_fin _ 4 (by decide) rfl (hout _ (.inr rfl)) (by decide)⟩ rfl, rfl⟩

theorem bind_aN : ∃ a' bs, BindParams LAV (Act.start 0 fdVA bodyVA) SemTestsVarargs.mF bodyVA.params.toList [.int 1] a' mAN bs := by
  have hout : ∀ b, 4 ≤ b → (SemTestsVarargs.mF.alloc 4 4 (LAV.declTy 0 aIntTy) (.object true) .unit false).1.blocks b = none := by
    intro b hb
    have h₀ : b ≠ 0 := (fun x : Nat => fun (_ : 4 ≤ x) => show x ≠ 0 by omega) b hb
    have h₁ : b ≠ 1 := (fun x : Nat => fun (_ : 4 ≤ x) => show x ≠ 1 by omega) b hb
    simp [Mem.alloc, Mem.update, SemTestsVarargs.mF, h₀, h₁]
  exact ⟨_, _, .cons (v := .int 1) rfl rfl ⟨_, SemTestsVarargs.consistent_fin _ 4 (by decide) rfl hout (by decide)⟩
      (.mk (.blk rfl rfl rfl (by decide) (SemTestsVarargs.aligned_of rfl (by decide) (by decide))) rfl rfl) .nil⟩

/-- **A variadic call to a definition with an atomic named parameter
and a `long double` argument is outside the domain** (`VaCallOut`), as
for an `int n` (`SemTestsVarargs.call_va_long_double_out`): the named
parameters are matched as their unqualified types (`CType.nonAtomic`). -/
theorem call_va_atomic_long_double_out :
    VaCallOut LAV 0 SemTestsVarargs.mF
      #[SemTestsVarargs.exI (.intConst 1), .mk (.intConst 0) SemTestsVarargs.ldblTy .rvalue default] fVA
      [.val (.ptr (.blk 0 0 .whole)) [], .val (.int 1) [], .val (.f64 0x4000000000000000) []] :=
  ⟨_, _, _, _, _, _, 0, "f", fdVA, bodyVA, rfl, SemTestsVarargs.noConflict_nil3, rfl, rfl, rfl,
    by simp [Passable, Val.Indet], rfl, rfl, rfl, Linked.compatTy_none (by decide),
    .cons (.inl (Linked.compatTy_none rfl)) (.extra rfl),
    let ⟨a', bs, h⟩ := bind_aN; ⟨a', mAN, bs, h⟩,
    .inr (.inr (.inl (by decide)))⟩

/-- **A variadic call to a definition with an atomic named parameter
and laid-out arguments is not outside the domain** (`VaCallOut`):
`f(1, 5)` for `int f(_Atomic int n, ...)` enters `f`
(`call_va_atomic_param`); the named parameter's registers are those of
its unqualified type (`vaFixed` of `CType.nonAtomic`), so the variadic
`int` has a layout. -/
theorem call_va_atomic_not_out :
    ¬ VaCallOut LAV 0 SemTestsVarargs.mF #[SemTestsVarargs.exI (.intConst 1), SemTestsVarargs.exI (.intConst 5)] fVA
      [.val (.ptr (.blk 0 0 .whole)) [], .val (.int 1) [], .val (.int 5) []] := by
  rintro ⟨_, vs, _, _, _, _, _, _, d, body, hk, -, hn, hb, -, -, hkd, hd, -, -, -, -, hor⟩
  cases hk
  simp [SemTestsVarargs.mF, Mem.norm] at hn hb
  obtain ⟨rfl, rfl⟩ := hb
  simp [SemTestsVarargs.fBlk] at hkd
  obtain ⟨rfl, rfl⟩ := hkd
  have hf : LAV.funDefIn 0 "f" = some (fdVA, bodyVA) := rfl
  rw [hf] at hd
  cases hd
  rcases hor with ⟨c, hc⟩ | hl | ht | hv
  · cases hc
  · cases hl
  · revert ht; decide
  · exact hv rfl

/-- `_Atomic(struct S) f(int n, ...)`, as `SemTestsVarargs.fS` with an
atomic structure result (its size and alignment 4, as GCC gives an
atomic version of a 4-byte structure). -/
def fSA : FunType := .mk (.mk (.atomic (.composite 0) 4 4) {} none) [intTy] true true
def fdSA : FunctionDecl := { SemTestsVarargs.fdV with type := fSA }
def LVSA : Linked :=
  { target := T, profile := fun _ => VerifiedCC.C.Profile.base, units := [{ SemTestsVarargs.unitV with composites := #[SemTestsVarargs.compS (.enum 0)], functions := #[fdSA] }] }

theorem compat_fSA : LVSA.CompatTy 0 0 (.function fSA) (.function fSA) :=
  ⟨fun a b => a == 0 && b == 0, fun a b h => ⟨SemTestsVarargs.compS (.enum 0), SemTestsVarargs.compS (.enum 0), by
      simp only [Bool.and_eq_true, beq_iff_eq] at h; obtain ⟨rfl, rfl⟩ := h; rfl, by
      simp only [Bool.and_eq_true, beq_iff_eq] at h; obtain ⟨rfl, rfl⟩ := h; rfl, by
      simp only [Bool.and_eq_true, beq_iff_eq] at h; obtain ⟨rfl, rfl⟩ := h
      exact ⟨rfl, rfl, fun _ => ⟨rfl, rfl, by show _ ∧ _; decide⟩⟩⟩,
    fun _ a b h => by simp only [Bool.and_eq_true, beq_iff_eq] at h; omega, by decide⟩

theorem bind_nSA : ∃ a' m' bs, BindParams LVSA (Act.start 0 fdSA SemTestsVarargs.bodyV) SemTestsVarargs.mF
    SemTestsVarargs.bodyV.params.toList [.int 1] a' m' bs := by
  have hout : ∀ b, 4 ≤ b → (SemTestsVarargs.mF.alloc 4 4 (LVSA.declTy 0 intTy) (.object true) .unit false).1.blocks b = none := by
    intro b hb
    have h₀ : b ≠ 0 := (fun x : Nat => fun (_ : 4 ≤ x) => show x ≠ 0 by omega) b hb
    have h₁ : b ≠ 1 := (fun x : Nat => fun (_ : 4 ≤ x) => show x ≠ 1 by omega) b hb
    simp [Mem.alloc, Mem.update, SemTestsVarargs.mF, h₀, h₁]
  exact ⟨_, _, _, .cons (v := .int 1) rfl rfl ⟨_, SemTestsVarargs.consistent_fin _ 4 (by decide) rfl hout (by decide)⟩
      (.mk (.blk rfl rfl rfl (by decide) (SemTestsVarargs.aligned_of rfl (by decide) (by decide))) rfl rfl) .nil⟩

/-- **A variadic definition returning an atomic structure is outside the
domain** (`VaCallOut`), as one returning the structure
(`SemTestsVarargs.call_va_struct_ret_out`): the psABI may pass the
result through a hidden pointer in `%rdi`, which the layout does not
model, and the result type is read through `_Atomic`
(`CType.nonAtomic`), so `CallStep.internalVa` does not enter it either
(`SemTestsVarargs.call_va_no_struct_ret`). -/
theorem call_va_atomic_struct_ret_out :
    VaCallOut LVSA 0 SemTestsVarargs.mF #[SemTestsVarargs.exI (.intConst 1), SemTestsVarargs.exI (.intConst 5)] fSA
      [.val (.ptr (.blk 0 0 .whole)) [], .val (.int 1) [], .val (.int 5) []] :=
  ⟨_, _, _, _, _, _, 0, "f", fdSA, SemTestsVarargs.bodyV, rfl, SemTestsVarargs.noConflict_nil3, rfl, rfl, rfl,
    by simp [Passable, Val.Indet], rfl, rfl, rfl, compat_fSA, .cons (.inl (Linked.compatTy_none rfl)) (.extra rfl),
    bind_nSA, .inl ⟨0, rfl⟩⟩

/-- The unit that only declares `struct fwd`, with no declaration of `f`,
so that completeness alone decides the result half. -/
def LIA : Linked := { target := T, profile := fun _ => VerifiedCC.C.Profile.base, units := [{ SemTestsExtDef.unitI with functions := #[] }] }

/-- **An atomic by-value parameter or result of the environment's
definition is complete in its home's table** (C17 6.7.6.3p4, 6.9.1p3;
6.2.5p27: the atomic version of an incomplete type is incomplete):
`int f(_Atomic(struct fwd))` and `_Atomic(struct fwd) f(void)`, with
home the unit that only declares `struct fwd`, are no definitions, as
`SemTestsExtDef.ext_def_incomplete_param` and `ext_def_incomplete_ret`
without `_Atomic` (`byValComplete` reads through `_Atomic`). -/
theorem ext_def_incomplete_atomic (knr : Bool) :
    ¬ ExtDefOK SemTestsExtDef.LI EnvSpec.any "f" 0 (.mk intTy [.mk (.atomic (.composite 0) 0 0) {} none] false true) knr ∧
      ¬ ExtDefOK LIA EnvSpec.any "f" 0 (.mk (.mk (.atomic (.composite 0) 0 0) {} none) [] false true) knr :=
  ⟨fun ⟨_, _, hc, _⟩ => absurd hc (by decide), fun ⟨_, _, hc, _⟩ => absurd hc (by decide)⟩

/-- In the same unit, with no declaration of `f`, an `_Atomic int` result
is a definition: the result half above fails on completeness alone. -/
theorem ext_def_atomic_int_ret (knr : Bool) :
    ExtDefOK LIA EnvSpec.any "f" 0 (.mk (.mk (.atomic (.int .int) 4 4) {} none) [] false true) knr :=
  ⟨by decide, rfl, by decide, fun _ _ h => (by cases h), fun d hd => (by rw [show LIA.funDecls ⟨none, "f"⟩ = [] from rfl] at hd; cases hd)⟩

end VerifiedCC.C.SemTestsAtomics
