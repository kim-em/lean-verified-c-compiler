/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.C.WritableTactics
import VerifiedCC.C.SemTestsR1
import VerifiedCC.C.SemTestsJump
import VerifiedCC.C.SemTestsVolatile
import VerifiedCC.C.SemTestsEvalOrder
import VerifiedCC.C.SemTestsMemcpy
import VerifiedCC.C.VolChecks
import VerifiedCC.C.SemTestsEvalOrderSteps

/-!
# Regression tests of the C semantics: variable length arrays and `alloca`

Definitions-only tests of the semantics of variably modified types and
`__builtin_alloca` (docs/C-SEMANTICS.md, *Variable length arrays and
`alloca`*); `scripts/mutation_check.py` checks that they reject their
mutations. `SemTestsVlaFrontend.lean` checks the AST the frontend gives
for them.

* bounds (C17 6.7.6.2p5): the size expression is evaluated at the
  declaration (`vla_bound_eval`), a positive size is stored in the bound
  (`vla_bound_stores`), and a size of 0, a negative one, one `size_t`
  cannot hold or an indeterminate one is undefined (`vla_bound_zero_ub`,
  `vla_bound_neg_ub`, `vla_bound_too_large_ub`, `vla_bound_indet_ub`),
  with no store (`vla_bound_zero_no_store`, `vla_bound_too_large_no_store`);
* allocation (6.2.4p7): a new block of the computed size, indeterminate,
  aligned to at least 16 (System V ABI), bound to the array
  (`vla_alloc_block`, `vla_alloc_align`, `vla_alloc_align_big`); the
  continuation is unchanged, so a jump that stays in the scope keeps it
  (`vla_alloc_keeps_cont`); a `const` element type, at any depth, gives a
  read-only block (`vla_alloc_const_readonly`, `vla_alloc_const_2d`), a
  store into which through a cast pointer is undefined
  (`vla_const_cast_store_ub`); one
  that no placement holds is undefined (`vla_alloc_unplaceable_ub`), as
  is one whose `size_t` size is not its exact size or exceeds
  `PTRDIFF_MAX` (`vla_size_exact`, `vla_alloc_wrapped_ub`,
  `vla_alloc_wrapped_no_alloc`, `vla_alloc_long_double_wrapped_ub`,
  `vla_alloc_too_large_ub`); one whose element nothing sizes is stuck
  (`vla_alloc_unknown_stuck`); one of 0 bytes is defined, a block of one
  byte (`vla_size_empty`, `vla_alloc_empty_ok`);
* deallocation: the end of the block frees the arrays (`vla_free_ends`); a
  jump out of their scope makes them blocks the jump leaves
  (`vla_exit_cont`), so `break` frees them (`vla_exit_break_frees`), `continue` frees only the body's (`vla_exit_continue_frees`), and
  `return` frees them only after its value (`vla_exit_return_scopes`,
  `vla_return_reads_then_frees`); a
  `goto` back before the declaration frees the array, and the declaration
  reached again allocates a new one (`vla_goto_back_fresh`), evaluating
  the bound and the size again (`vla_goto_back_reevaluates`); the
  declarations of other variably modified objects do nothing
  (`vm_decl_noop`);
* expressions: `sizeof` evaluates its run-time size (`vla_sizeof_unfolds`,
  `vla_sizeof_value`, `vla_sizeof_saved_bound`); pointer arithmetic on a pointer to a variable
  length array is scaled by the run-time element size
  (`vm_ptr_add_scaled`, `vm_ptr_sub_scaled`), defined one past the end
  (`vm_ptr_add_one_past`), undefined outside the object
  (`vm_ptr_add_oob_ub`) and for conflicting operands
  (`vm_ptr_add_conflict_ub`), with its two operands unfolded and the
  element size started after them (`vm_ptr_add_unfolds`,
  `vm_ptr_add_stride_after_operand`); pointer subtraction divides by it
  (`vm_ptr_diff_value`; C17 6.5.6p10's example composed, `vla_std_example`), undefined when it does not divide
  (`vm_ptr_diff_inexact_ub`); these nodes are in the slice of
  `Step.exprUB` (`vm_nodes_inSlice`); a VLA type name in an expression
  (`vlaBoundExpr`) evaluates its size first (`vla_bound_expr_kids`),
  stores a positive one in its bound (`vla_bound_expr_stores`; not
  positive, no step, `vla_bound_expr_zero_no_step`; not positive, past
  `SIZE_MAX` or indeterminate, undefined, `vla_bound_expr_bad_ub`), then gives `rest`'s
  value (`vla_bound_expr_value`), the
  size unsequenced with the node's siblings, interleaving with them
  (`vla_bound_expr_interleave`, `vla_bound_expr_unseq_ub`); a designator of VLA rows one past the
  object does not decay (`vla_rows_extent`, `fixed_rows_extent`, `vla_outer_rows_extent`,
  `vla_ld_rows_extent`, `vla_enum_rows_extent`, `vla_rows_one_past_no_step`); a
  VLA designator asks its exact size from the saved bounds
  (`vla_decay_exact_extent`, `vla_decay_short_no_step`), at least one
  byte (`vla_decay_zero_size_one_byte`); a conversion to a pointer to a VLA checks
  the innermost element's alignment (`vm_ptr_align`,
  `vm_ptr_conv_misaligned_ub`); a discarded `sizeof *p`, whose operand
  the pinned frontend evaluates (lean-c-frontend #219), gives the size
  when `p` is read successfully and its row lies whole and aligned in a
  live block (`vla_sizeof_deref_live`; from the load of `p`, with the
  read's footprint carried to the value, `vla_sizeof_deref_from_load`),
  as for a `p` one past an inner array, a control
  (`vla_sizeof_deref_inner_one_past`), and reaches
  `.wrong` for a null, dangling or whole-allocation one-past `p` and for
  a row over shorter live backing (`vla_sizeof_deref_null_ub`,
  `vla_sizeof_deref_dangling_ub`, `vla_sizeof_deref_one_past_ub`,
  `vla_sizeof_deref_short_ub`), while the erased null designator
  `sizeof *(0 ? p : 0)` gives the size (`vla_sizeof_null_cond_elided`);
* compatibility (6.7.6.2p6): a variable or unspecified length is
  compatible with any length, so a call of a function with a variably
  modified parameter is not undefined (`vla_len_compat`), and constant
  lengths still differ (`fixed_len_incompat`);
* `__builtin_alloca`: a new block of `n` bytes aligned to 16, freed only
  when the function returns (`alloca_allocates`, `alloca_survives_break`,
  `alloca_freed_on_return`); a size of 0 gives a non-null pointer to a
  block of its own of one byte (`alloca_zero_unique`); for when it is
  undefined see `Step.allocaUB` (`alloca_huge_ub`, `alloca_fits_exactly`,
  `alloca_indet_ub`, issue #309); its operand's accesses are settled
  (`alloca_settles`); it survives leaving the scope of a VLA declared
  before it (`alloca_after_vla_exit`); it is the frontend's own node,
  `Builtin.alloca none none`, and neither an embedder builtin nor an
  aligned form (`alloca_boundary`); its operand is evaluated
  (`alloca_unfolds`, `alloca_return8_steps`);
* `alloca` in the expression order, as a call: a ready one gives up a
  held read (`alloca_ready`, `alloca_held_read_drop`), an unreached one
  forbids an early read (`alloca_arm_early_read`), and it waits for a
  read-modify-write's pending store (`alloca_waits_rmw`,
  `alloca_ub_after_rmw`) and settles its operand's
  (`alloca_operand_rmw_settled`);
* those `alloca` tests as steps of whole expressions from their source
  forms (`Silent`), the frontend's where it gives them
  (`alloca_return8_frontend`, `alloca_arm_frontend`): `return
  __builtin_alloca(8) != 0;` returns 1 (`alloca_return8_steps`); in
  `n++ + (__builtin_alloca(1) != 0)` the store of `n++` is made before
  the allocation (`alloca_waits_rmw`) and before an unplaceable one is
  undefined (`alloca_ub_after_rmw`); `n = (__builtin_alloca(n++) != 0)`
  stores 1 (`alloca_operand_rmw_settled`); both arms of
  `u.i += (u.s = 1, flag ? (__builtin_alloca(1) != 0) : 2147483647)`
  (`alloca_arm_early_read`);
* a call waits for a VLA pointer update's deferred store
  (`vm_rmw_call_waits`); a builtin between the update's read and its
  deferred store (`vm_rmw_builtin_steps`, a known imprecision shared with
  `i++`); `RExpr.earlyOk` of a held VLA compound with its element size
  unstarted (`vm_compound_held_early_stride`).
-/

namespace VerifiedCC.C.SemTestsVla

variable {P : LeanCFrontend.Ast.Program}

open LeanCFrontend LeanCFrontend.Ast
open VerifiedCC.C.SemTests VerifiedCC.C.SemTestsR1 VerifiedCC.C.SemTestsJump

variable (log : List Event)

/-! ### Fixtures -/

def ulongTy : QualType := .mk (.int .ulong) {} none
def bnd : String := "__vla_bound.0"
/-- `int[__vla_bound.0]`, and its `const int` version. -/
def vlaTy : QualType := .mk (.array intTy (.variable bnd)) {} none
def cvlaTy : QualType := .mk (.array (.mk (.int .int) { const := true } none) (.variable bnd)) {} none

def lvBnd : LocalVar := { name := bnd, type := ulongTy, align := 8, loc := default }
def lvA : LocalVar := { name := "a", type := vlaTy, align := 4, loc := default }
def lvC : LocalVar := { name := "c", type := cvlaTy, align := 4, loc := default }
/-- `volatile int v[n]`. -/
def vvlaTy : QualType := .mk (.array (.mk (.int .int) { volatile := true } none) (.variable bnd)) {} none
def lvV : LocalVar := { name := "v", type := vvlaTy, align := 4, loc := default }
/-- `volatile int y[n][n][0]`: no bytes, and a row of no static size. -/
def vzTy : QualType :=
  .mk (.array (.mk (.array (.mk (.array (.mk (.int .int) { volatile := true } none) (.fixed 0)) {} none)
    (.variable bnd)) {} none) (.variable bnd)) {} none
def lvY : LocalVar := { name := "y", type := vzTy, align := 4, loc := default }
/-- `char w[n][1UL << 32]`, `char g[n]` and `int z[n][0]`. -/
def wTy : QualType := .mk (.array (.mk (.array charQT (.fixed (2 ^ 32))) {} none) (.variable bnd)) {} none
def gTy : QualType := .mk (.array charQT (.variable bnd)) {} none
def zTy : QualType := .mk (.array (.mk (.array intTy (.fixed 0)) {} none) (.variable bnd)) {} none
def lvW : LocalVar := { name := "w", type := wTy, align := 1, loc := default }
def lvG : LocalVar := { name := "g", type := gTy, align := 1, loc := default }
def lvZ : LocalVar := { name := "z", type := zTy, align := 4, loc := default }
/-- `long double l[n]`, whose values the slice does not have but whose
layout the frontend gives (16 bytes), and `struct ? u[n]` of a structure
the unit's table does not have, which nothing sizes. -/
def ldTy : QualType := .mk (.array (.mk (.float .longDouble) {} none) (.variable bnd)) {} none
def uTy : QualType := .mk (.array (.mk (.composite 99) {} none) (.variable bnd)) {} none
def lvL : LocalVar := { name := "l", type := ldTy, align := 16, loc := default }
def lvU : LocalVar := { name := "u", type := uTy, align := 1, loc := default }

def vb : FunctionBody :=
  { params := #[], locals := #[lvBnd, lvA, lvC, lvW, lvG, lvZ, lvL, lvU, lvV, lvY], body := .block #[bnd] #[] }

/-- A unit elaborated with the embedder builtins `bs`. -/
def unitV (bs : Array BuiltinDecl) : Program := { unitU with builtins := bs }

/-- The linked program of the unit. -/
def LV : Linked := { target := T, profile := fun _ => VerifiedCC.C.Profile.base, units := [unitV #[]] }

/-- The type `Step.vlaAllocV` gives the block of `lv`, allocated in the
activation `a` at the memory `m`: `lv`'s type with its lengths
instantiated (`vlaTy`). -/
def vTy (L : Linked) (a : Act) (m : Mem) (lv : LocalVar) : DeclTy :=
  L.declTy a.unit (VerifiedCC.C.vlaTy a m lv.type)

/-- The activation: the bound in block 0, `a` in block 1 once allocated. -/
def actV : Act := { unit := 0, fn := mainFd vb, body := vb, locals := fun v => if v = bnd then some 0 else none, va := none }
def actA : Act := actV.bind "a" 1

/-- The bound's block, 8 bytes. -/
def m00 : Mem := (Mem.empty.alloc 8 8 (LV.declTy 0 lvBnd.type) (.object true) .unit false).1
/-- The bound's block holding 3 (`int a[3]` below). -/
def m0 : Mem :=
  match m00.blocks 0 with
  | some blk => (m00.commit (.blk 0 0 .whole) true).update 0 (Mem.setBytes blk 0 ((bytesOfInt 8 3).map .int))
  | none => m00

/-- The memory with the bound and `a`, 12 bytes (`int a[3]`). -/
def m1 : Mem := (m0.alloc 12 16 (vTy LV actV m0 lvA) (.object true) .unit false).1

/-- `a`'s block's declared type is `int[3]`, the bound's value at the
declaration (C17 6.7.6.2p5), not the variable length. -/
theorem m1_ty : vTy LV actV m0 lvA = LV.declTy 0 (.mk (.array intTy (.fixed 3)) {} none) := by
  rfl

/-- `Red.load` of a designator with an empty footprint, which no pending
write clashes with. -/
theorem loadE {X : Ctx} {e : Ast.Expr} {cst fe : Bool} {ty : QualType} {p : C.Ptr} {m : Mem} {c : Chunk}
    {al : Nat} {b : BlockId} {off : Nat} {m' : Mem} {v : Val} (h₁ : e.ty.quals.volatile = false)
    (h₂ : accessOf X.L.target (X.L.enums X.act.unit) e.ty = some (c, al)) (h₃ : m.LoadV c al p b off m' v) :
    Red X (.op (.conv .lvalue e cst fe []) ty [.loc p []]) m (.val v ([] ++ [⟨false, b, off, c.size, false, false, MemberRepr m b off e, touchKindAt m b off c e⟩])) m' :=
  .load h₁ h₂ h₃ (by simp [WriteClash])

/-- Every block is small, of an alignment dividing `2 ^ 20`, numbered
below `2 ^ 20`, and of no revealed address. -/
def Spread (m : Mem) : Prop :=
  ∀ b blk, m.blocks b = some blk → blk.size ≤ 1048576 ∧ blk.align ∣ 1048576 ∧ b < 1048576 ∧ blk.addr = none

theorem spread_alloc {ty : DeclTy} (m : Mem) (size al : Nat) (kind : BlockKind) (h : Spread m) (hs : size ≤ 1048576)
    (ha : al ∣ 1048576) (hn : m.next < 1048576) : Spread (m.alloc size al ty kind .unit false).1 := by
  intro b blk hb
  simp only [Mem.alloc, Mem.update] at hb
  split at hb
  · cases hb; subst ‹b = _›; exact ⟨hs, ha, hn, rfl⟩
  · exact h b blk hb

/-- Placing block `b` at `2 ^ 20 (b + 1)` is consistent with a memory of
such blocks that has observed nothing. -/
theorem consistent_spread (m : Mem) (hc : m.constraints = []) (h : Spread m) :
    Mem.Consistent m (fun b => 1048576 * (b + 1)) := by
  refine ⟨fun b blk hb => ?_, fun b b' blk blk' hne hb hb' _ _ => ?_, by simp [hc]⟩ <;> dsimp only
  · obtain ⟨h₁, h₂, h₃, h₄⟩ := h b blk hb
    refine Block.placed_of_le (Nat.mod_eq_zero_of_dvd (Nat.dvd_trans h₂ (Nat.dvd_mul_right _ _))) (by omega) ?_ (by simp [h₄])
    exact Nat.le_trans (Nat.add_le_add (Nat.mul_le_mul_left 1048576 (h₃ : b + 1 ≤ 1048576)) h₁) (by decide)
  · obtain ⟨h₁, -, -, -⟩ := h b blk hb
    obtain ⟨h₁', -, -, -⟩ := h b' blk' hb'
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · left; omega
    · right; omega

/-- `consistent_spread`'s placement (see `Mem.placement_of_bounded`). -/
theorem placement_spread (m : Mem) (hc : m.constraints = []) (h : Spread m) :
    Mem.Placement m (fun b => 1048576 * (b + 1)) :=
  Mem.placement_of_bounded (consistent_spread m hc h) fun b blk hb => by
    obtain ⟨h₁, -, h₃, -⟩ := h b blk hb
    have h3 : b + 1 ≤ 1048576 := h₃
    exact Nat.le_trans (Nat.add_le_add (Nat.mul_le_mul_left 1048576 h3) h₁) (by decide)

theorem spread_set (m : Mem) (b : BlockId) (blk : Block) (bs : List AByte) (h : Spread m)
    (hb : m.blocks b = some blk) : Spread ((m.commit (.blk b 0 .whole) true).update b (Mem.setBytes blk 0 bs)) := by
  intro b' blk' hb'
  simp only [Mem.commit, Mem.update] at hb'
  split at hb'
  · cases hb'; subst ‹b' = _›; obtain ⟨h₁, h₂, h₃, h₄⟩ := h _ _ hb; exact ⟨h₁, h₂, h₃, h₄⟩
  · exact h b' blk' hb'

theorem spread_m00 : Spread m00 :=
  spread_alloc _ _ _ _ (fun _ _ h => by cases h) (by decide) (by decide) (by decide)

theorem spread_m0 : Spread m0 := spread_set m00 0 _ _ spread_m00 rfl

theorem placeable {ty : DeclTy} (m : Mem) (size al : Nat) (kind : BlockKind) (hc : m.constraints = []) (h : Spread m)
    (hs : size ≤ 1048576) (ha : al ∣ 1048576) (hn : m.next < 1048576) :
    ∃ pl, Mem.Consistent (m.alloc size al ty kind .unit false).1 pl :=
  ⟨_, consistent_spread _ hc (spread_alloc m size al kind h hs ha hn)⟩

theorem m1_consistent : ∃ pl, Mem.Consistent m1 pl :=
  placeable m0 12 16 _ rfl spread_m0 (by decide) (by decide) (by decide)

/-! ### Bounds -/

/-- The size expression of a declarator is evaluated where it is reached,
for the bound's block. -/
theorem vla_bound_eval (E : EnvSpec) (e : Ast.Expr) (k : Cont) (stk : List Frame) (m : Mem) :
    Step LV E log (.stmt (.vlaBound bnd e) k actV stk m) none (.expr (.src e) (.vlaBound 0 ulongTy) k actV stk m) :=
  .vlaBoundS (lv := lvBnd) rfl rfl

/-- The memory after storing the bound `v`. -/
def stored (v : Int) : Mem :=
  match m0.blocks 0 with
  | some blk => (m0.commit (.blk 0 0 .whole) true).update 0 (Mem.setBytes blk 0 ((bytesOfInt 8 v).map .int))
  | none => m0

theorem bound_init (v : Int) : m0.Initialise (.int 8 false) 8 (.blk 0 0 .whole) (.int v) 0 0 (stored v) :=
  .mk (.blk rfl rfl rfl (by decide) (aligned_of _ _ _ _ _ rfl (Nat.dvd_refl _) (Nat.dvd_zero _))) rfl rfl

/-- A positive size, 3, is stored in the bound. -/
theorem vla_bound_stores (E : EnvSpec) (k : Cont) (stk : List Frame) :
    Step LV E log (.expr (.val (.int 3) []) (.vlaBound 0 ulongTy) k actV stk m0) none (.stmt .null k actV stk (stored 3)) :=
  .vlaBoundV (by decide) rfl (by decide) rfl (bound_init 3)

/-- A size that `size_t` cannot hold, `2 ^ 64` (only a 128-bit size
expression has one), is undefined (lean-c-frontend `docs/AST.md`,
*Variably modified types*; its interpreter agrees), and is not stored. -/
theorem vla_bound_too_large_ub (E : EnvSpec) (fp : Footprint) (k : Cont) (stk : List Frame) (m : Mem) :
    Step LV E log (.expr (.val (.int (2 ^ 64)) fp) (.vlaBound 0 ulongTy) k actV stk m) none .wrong :=
  .vlaBoundUB rfl fun n h => by cases h; decide

theorem bound_big_out (kb : IntKind) (h : ulongTy.ty = .int kb) : ¬ InRange LV.target kb (2 ^ 64) := by
  cases h; decide

theorem vla_bound_too_large_no_store (E : EnvSpec) (fp : Footprint) (k : Cont) (stk : List Frame) (m : Mem)
    (s : State) (h : Step LV E log (.expr (.val (.int (2 ^ 64)) fp) (.vlaBound 0 ulongTy) k actV stk m) none s) :
    s = .wrong := by
  cases h
  case vlaBoundV => exact absurd ‹InRange _ _ _› (bound_big_out _ ‹ulongTy.ty = CType.int _›)
  all_goals first | rfl | skip
  case exprStep hp hr => cases hp.val; cases hr
  case call hc => cases hc <;> exact absurd (plug_val ‹Plug _ _ _ _›) (by simp)
  case trap => cases plug_val ‹Plug _ _ _ _›
  case alloca => first | (cases plugRet_val ‹PlugRet _ _ _ _›) | (cases plug_val ‹Plug _ _ _ _›)
  case atomic => cases ‹PlugRet _ _ _ _›; cases ‹AtomicStep _ _ _ _ _ _›
  case stmtExprS => cases plug_val ‹Plug _ _ _ _›
  case volRMW => cases plug_val ‹Plug2 _ _ _ _ _ _›.plug; cases ‹VolRMW _ _ _ _ _ _ _ _›
  case volRMWReadConflictUB => cases plug_val ‹Plug2 _ _ _ _ _ _›.plug; cases ‹VolRMW _ _ _ _ _ _ _ _›
  case volRMWUB => cases plug_val ‹Plug _ _ _ _›; exfalso; assumption

/-- A size of 0 is undefined (C17 6.7.6.2p5). -/
theorem vla_bound_zero_ub (E : EnvSpec) (fp : Footprint) (k : Cont) (stk : List Frame) (m : Mem) :
    Step LV E log (.expr (.val (.int 0) fp) (.vlaBound 0 ulongTy) k actV stk m) none .wrong :=
  .vlaBoundUB rfl fun n h => by cases h; decide

/-- A negative size is undefined (C17 6.7.6.2p5). -/
theorem vla_bound_neg_ub (E : EnvSpec) (fp : Footprint) (k : Cont) (stk : List Frame) (m : Mem) :
    Step LV E log (.expr (.val (.int (-1)) fp) (.vlaBound 0 ulongTy) k actV stk m) none .wrong :=
  .vlaBoundUB rfl fun n h => by cases h; decide

/-- An indeterminate size is undefined. -/
theorem vla_bound_indet_ub (E : EnvSpec) (fp : Footprint) (k : Cont) (stk : List Frame) (m : Mem) :
    Step LV E log (.expr (.val .undef fp) (.vlaBound 0 ulongTy) k actV stk m) none .wrong :=
  .vlaBoundUB rfl fun n h => by cases h

/-- A size of 0 stores nothing: its only step is to undefined behaviour. -/
theorem vla_bound_zero_no_store (E : EnvSpec) (fp : Footprint) (k : Cont) (stk : List Frame) (m : Mem) (s : State)
    (h : Step LV E log (.expr (.val (.int 0) fp) (.vlaBound 0 ulongTy) k actV stk m) none s) : s = .wrong := by
  cases h
  case vlaBoundV h₀ _ _ _ _ => exact absurd h₀ (by decide)
  all_goals first | rfl | skip
  case exprStep hp hr => cases hp.val; cases hr
  case call hc => cases hc <;> exact absurd (plug_val ‹Plug _ _ _ _›) (by simp)
  case trap => cases plug_val ‹Plug _ _ _ _›
  case alloca => first | (cases plugRet_val ‹PlugRet _ _ _ _›) | (cases plug_val ‹Plug _ _ _ _›)
  case atomic => cases ‹PlugRet _ _ _ _›; cases ‹AtomicStep _ _ _ _ _ _›
  case stmtExprS => cases plug_val ‹Plug _ _ _ _›
  case volRMW => cases plug_val ‹Plug2 _ _ _ _ _ _›.plug; cases ‹VolRMW _ _ _ _ _ _ _ _›
  case volRMWReadConflictUB => cases plug_val ‹Plug2 _ _ _ _ _ _›.plug; cases ‹VolRMW _ _ _ _ _ _ _ _›
  case volRMWUB => cases plug_val ‹Plug _ _ _ _›; exfalso; assumption

/-! ### Exact sizes -/

theorem sizeOk_of {L : Linked} {a : Act} {m : Mem} {t : CType} {s : Int} {P : Program} {e : Nat}
    (hP : L.units[a.unit]? = some P) (h : vlaExact L.target P a m t = some e) (hs : s = e)
    (hm : s ≤ L.target.intMax .long) : VlaSizeOk L a m t s := ⟨P, e, hP, h, hs, hm⟩

theorem sizeKnown_of {L : Linked} {a : Act} {m : Mem} {t : CType} {P : Program} {e : Nat}
    (hP : L.units[a.unit]? = some P) (h : vlaExact L.target P a m t = some e) : VlaSizeKnown L a m t :=
  ⟨P, e, hP, h⟩

theorem not_sizeOk {L : Linked} {a : Act} {m : Mem} {t : CType} {s : Int} {P : Program} {e : Nat}
    (hP : L.units[a.unit]? = some P) (h : vlaExact L.target P a m t = some e)
    (hne : ¬ (s = e ∧ s ≤ L.target.intMax .long)) : ¬ VlaSizeOk L a m t s := by
  rintro ⟨P', e', hP', he', hs, hm⟩
  rw [hP] at hP'; cases hP'
  rw [h] at he'; cases he'
  exact hne ⟨hs, hm⟩

/-- With the bound holding 3, `int a[n]` is exactly 12 bytes, read from
the bound without an access (`boundVal`): a computed size of 12 is
accepted, one of 8 is not. -/
theorem vla_size_exact :
    vlaExact T (unitV #[]) actV (stored 3) vlaTy.ty = some 12 ∧ VlaSizeOk LV actV (stored 3) vlaTy.ty 12 ∧
      ¬ VlaSizeOk LV actV (stored 3) vlaTy.ty 8 :=
  ⟨rfl, ⟨_, _, rfl, rfl, rfl, by decide⟩, by
    rintro ⟨P, e, hP, he, hs, -⟩
    cases hP; cases he
    exact absurd hs (by decide)⟩

/-- `char w[n][1UL << 32]` with `n = 1UL << 32`: the exact size is `2 ^ 64`, which
the `size_t` size expression wraps to 0. The allocation is undefined
(the frontend's `docs/AST.md`, and its interpreter, which checks the
exact product), not a block of one byte. -/
theorem vla_alloc_wrapped_ub (E : EnvSpec) (fp : Footprint) (k : Cont) (stk : List Frame) :
    Step LV E log (.expr (.val (.int 0) fp) (.vlaAlloc "w" 1) k actV stk (stored (2 ^ 32))) none .wrong := by
  refine .vlaAllocUB (lv := lvW) rfl (sizeKnown_of rfl rfl) ?_
  rintro ⟨s, hs, hok, -⟩
  cases hs
  exact not_sizeOk (e := 2 ^ 64) rfl rfl (by decide) hok

/-- The wrapped size allocates nothing: the only step of
`vla_alloc_wrapped_ub` is to undefined behaviour. -/
theorem vla_alloc_wrapped_no_alloc (E : EnvSpec) (fp : Footprint) (k : Cont) (stk : List Frame) (s : State)
    (h : Step LV E log (.expr (.val (.int 0) fp) (.vlaAlloc "w" 1) k actV stk (stored (2 ^ 32))) none s) :
    s = .wrong := by
  cases h
  case vlaAllocV =>
    have hok := ‹VlaSizeOk _ _ _ _ _›
    have hlv := ‹Act.localVar _ _ = some _›
    cases hlv
    exact absurd hok (not_sizeOk (e := 2 ^ 64) rfl rfl (by decide))
  all_goals first | rfl | skip
  case exprStep hp hr => cases hp.val; cases hr
  case call hc => cases hc <;> exact absurd (plug_val ‹Plug _ _ _ _›) (by simp)
  case trap => cases plug_val ‹Plug _ _ _ _›
  case alloca => first | (cases plugRet_val ‹PlugRet _ _ _ _›) | (cases plug_val ‹Plug _ _ _ _›)
  case atomic => cases ‹PlugRet _ _ _ _›; cases ‹AtomicStep _ _ _ _ _ _›
  case stmtExprS => cases plug_val ‹Plug _ _ _ _›
  case volRMW => cases plug_val ‹Plug2 _ _ _ _ _ _›.plug; cases ‹VolRMW _ _ _ _ _ _ _ _›
  case volRMWReadConflictUB => cases plug_val ‹Plug2 _ _ _ _ _ _›.plug; cases ‹VolRMW _ _ _ _ _ _ _ _›
  case volRMWUB => cases plug_val ‹Plug _ _ _ _›; exfalso; assumption

/-- `long double l[n]` with `n = 2^60`: the exact size, `2^64`, comes from
the frontend's layout of `long double` (`sizeOfTy`), so the wrapped size
0 is undefined here too, as in the frontend's interpreter. -/
theorem vla_alloc_long_double_wrapped_ub (E : EnvSpec) (fp : Footprint) (k : Cont) (stk : List Frame) :
    Step LV E log (.expr (.val (.int 0) fp) (.vlaAlloc "l" 16) k actV stk (stored (2 ^ 60))) none .wrong := by
  refine .vlaAllocUB (lv := lvL) rfl (sizeKnown_of rfl rfl) ?_
  rintro ⟨s, hs, hok, -⟩
  cases hs
  exact not_sizeOk (e := 2 ^ 64) rfl rfl (by decide) hok

/-- An element type that nothing sizes (a structure outside the unit's
table): the allocation has no step, neither a block nor undefined
behaviour; it is outside the slice. -/
theorem vla_alloc_unknown_stuck (E : EnvSpec) (fp : Footprint) (k : Cont) (stk : List Frame) (s : State) :
    ¬ Step LV E log (.expr (.val (.int 0) fp) (.vlaAlloc "u" 1) k actV stk m0) none s := by
  intro h
  have hn : ∀ P e, LV.units[actV.unit]? = some P → vlaExact LV.target P actV m0 uTy.ty = some e → False := by
    intro P e hP he; cases hP; cases he
  cases h
  case exprConflictUB hx => obtain ⟨_, _, _, _, _, hp, -⟩ := hx; cases hp
  case vlaAllocV =>
    have hlv := ‹Act.localVar _ _ = some _›
    cases hlv
    obtain ⟨P, e, hP, he, -⟩ := ‹VlaSizeOk _ _ _ _ _›
    exact hn P e hP he
  case vlaAllocUB =>
    have hlv := ‹Act.localVar _ _ = some _›
    cases hlv
    obtain ⟨P, e, hP, he⟩ := ‹VlaSizeKnown _ _ _ _›
    exact hn P e hP he
  case exprStep hp hr => cases hp.val; cases hr
  case exprUB => cases plug_val ‹Plug _ _ _ _›; have hr := ‹RedInSlice _ _ _›; simp [RedInSlice] at hr
  case exprUBSome hr => cases plug_val ‹Plug _ _ _ _›; cases hr with
    | placed _ hr _ => simp [RedInSlice] at hr
    | picked _ _ _ hr _ => simp [RedInSlice] at hr
    | nullptrAccess h _ _ => exact h.elim
    | bitField _ hr _ => cases hr
    | volObj ha => simp [accessed] at ha
    | volBitField ha => simp [bfAccessed] at ha
    | volVa ha => simp [vaAccessed] at ha
    | volAgg ha => simp [accessed] at ha
  all_goals first | (cases plug_val ‹Plug _ _ _ _›) | (cases plugRet_val ‹PlugRet _ _ _ _›) | skip
  case call hc => cases hc <;> exact absurd (plug_val ‹Plug _ _ _ _›) (by simp)
  case condUB hc' _ => rcases hc' with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, _, _, h⟩ <;> cases h
  case volRMW => cases plug_val ‹Plug2 _ _ _ _ _ _›.plug; cases ‹VolRMW _ _ _ _ _ _ _ _›
  case volRMWReadConflictUB => cases plug_val ‹Plug2 _ _ _ _ _ _›.plug; cases ‹VolRMW _ _ _ _ _ _ _ _›
  case volUB => exact absurd ‹VolRedex _ _ _› id
  case volRMWUB => exfalso; assumption
  case atomic => cases ‹AtomicStep _ _ _ _ _ _›
  case atomicUB => exact absurd ‹AtomicRedex _ _ _› id
  case atomicVolUB | atomicHitUB => exact absurd ‹AtomicRedex _ _ _› id
  case atomicUBSome => cases ‹AtomicUBSome _ _ _›

/-- `char g[n]` with `n = 2^63`: its size, `2^63` bytes, is computed
exactly but exceeds `PTRDIFF_MAX` (a difference of pointers across it
could not be represented, C17 6.5.6p9): undefined. -/
theorem vla_alloc_too_large_ub (E : EnvSpec) (fp : Footprint) (k : Cont) (stk : List Frame) :
    Step LV E log (.expr (.val (.int (2 ^ 63)) fp) (.vlaAlloc "g" 1) k actV stk (stored (2 ^ 63))) none .wrong := by
  refine .vlaAllocUB (lv := lvG) rfl (sizeKnown_of rfl rfl) ?_
  rintro ⟨s, hs, ⟨P, e, hP, he, -, hm⟩, -⟩
  cases hs; cases hP; cases he
  exact absurd hm (by decide)

/-- `int z[n][0]`: rows of no size give an exact size of 0, which the
allocation accepts (`vla_alloc_empty_ok`). -/
theorem vla_size_empty : VlaSizeOk LV actV m0 zTy.ty 0 := sizeOk_of rfl rfl rfl (by decide)

/-! ### Allocation -/

/-- The declaration of `a` evaluates its size. -/
theorem vla_alloc_eval (E : EnvSpec) (e : Ast.Expr) (k : Cont) (stk : List Frame) (m : Mem) :
    Step LV E log (.stmt (.vlaAlloc "a" e 4) k actV stk m) none (.expr (.src e) (.vlaAlloc "a" 4) k actV stk m) :=
  .vlaAllocS

/-- `int a[3]`: 12 bytes, a new block (1), bound to `a`, with the
continuation unchanged. -/
theorem vla_alloc_block (E : EnvSpec) (fp : Footprint) (k : Cont) (stk : List Frame) :
    Step LV E log (.expr (.val (.int 12) fp) (.vlaAlloc "a" 4) k actV stk m0) none (.stmt .null k actA stk m1) :=
  .vlaAllocV (lv := lvA) rfl (sizeOk_of rfl rfl rfl (by decide)) m1_consistent

/-- The new block: alive, of 12 bytes, indeterminate, writable, and
aligned to 16 (the element's 4, raised by the System V ABI). -/
theorem vla_alloc_align : ∃ blk, m1.blocks 1 = some blk ∧ blk.alive = true ∧ blk.size = 12 ∧ blk.align = 16 ∧
    (∀ i, blk.contents i = .undef) ∧ blk.isWritable = true ∧ actA.locals "a" = some 1 :=
  ⟨_, rfl, rfl, rfl, rfl, fun _ => rfl, rfl, rfl⟩

/-- A larger alignment than 16 is kept. -/
theorem vla_alloc_align_big : vlaAlign 32 = 32 ∧ vlaAlign 4 = 16 := by decide

/-- The step of `vla_alloc_block` is the only one, and keeps the
continuation: no block of it is added, so a `goto` that stays in the
array's scope does not free it (`gotoLeave` frees only the
continuation's blocks). In particular the placeable allocation has no
undefined step (`vlaAllocUB` needs that no placement holds it). -/
theorem vla_alloc_keeps_cont (E : EnvSpec) (fp : Footprint) (k : Cont) (stk : List Frame) (s : State)
    (h : Step LV E log (.expr (.val (.int 12) fp) (.vlaAlloc "a" 4) k actV stk m0) none s) :
    ∃ a' m', s = .stmt .null k a' stk m' := by
  cases h
  case vlaAllocV => exact ⟨_, _, rfl⟩
  case vlaAllocUB hlv _ hn =>
    cases hlv
    exact absurd ⟨12, rfl, sizeOk_of rfl rfl rfl (by decide), m1_consistent⟩ hn
  case exprStep hp hr => cases hp.val; cases hr
  case call hc => cases hc <;> exact absurd (plug_val ‹Plug _ _ _ _›) (by simp)
  case trap => cases plug_val ‹Plug _ _ _ _›
  case alloca => first | (cases plugRet_val ‹PlugRet _ _ _ _›) | (cases plug_val ‹Plug _ _ _ _›)
  case atomic => cases ‹PlugRet _ _ _ _›; cases ‹AtomicStep _ _ _ _ _ _›
  case stmtExprS => cases plug_val ‹Plug _ _ _ _›
  case volRMW => cases plug_val ‹Plug2 _ _ _ _ _ _›.plug; cases ‹VolRMW _ _ _ _ _ _ _ _›
  case volRMWReadConflictUB => cases plug_val ‹Plug2 _ _ _ _ _ _›.plug; cases ‹VolRMW _ _ _ _ _ _ _ _›
  case volRMWUB => cases plug_val ‹Plug _ _ _ _›; exfalso; assumption
  case exprUBSome hp hu =>
    cases plug_val hp
    cases hu <;> exfalso <;> first
      | (rename_i a _ _ _; cases a; done) | (rename_i a _ _; cases a; done) | (rename_i _ a _; cases a; done)
      | (rename_i a _; cases a; done) | (rename_i a; cases a; done) | (rename_i _ _ a _; cases a; done)
      | (rename_i _ a _ _; cases a; done)
      | (simp [accessed, bfAccessed, vaAccessed, compoundLhs] at *; done)
  case atomicUBSome hp hu _ =>
    cases plug_val hp
    cases hu <;> exfalso <;> first
      | (rename_i a _ _ _; cases a; done) | (rename_i a _ _; cases a; done) | (rename_i _ a _; cases a; done)
      | (rename_i a _; cases a; done) | (rename_i a; cases a; done) | (rename_i _ _ a _; cases a; done)
      | (rename_i _ a _ _; cases a; done)
      | (simp [accessed, bfAccessed, vaAccessed, compoundLhs] at *; done)
  case exprConflictUB hc =>
    obtain ⟨_, _, _, _, _, hp, -⟩ := hc
    cases plug_val hp
  all_goals first
    | (exfalso; exact absurd (plug_val ‹Plug _ _ _ _›) (by simp); done)
    | (exfalso; cases plug_val ‹Plug _ _ _ _›; done)
    | (exfalso; cases plugRet_val ‹PlugRet _ _ _ _›; done)
    | (exfalso; cases ‹PlugRet _ _ _ _›; done)
    | (exfalso; cases plug_val ‹Plug2 _ _ _ _ _ _›.plug; done)
    | (exfalso; rename_i h0 _; rcases h0 with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, _, _, h⟩ <;> cases h; done)
    | (exfalso; cases plug_val ‹Plug _ _ _ _›
       first | cases ‹RedUB _ _ _› | cases ‹VolRedex _ _ _› | cases ‹AtomicRedex _ _ _› | cases ‹RedInSlice _ _ _›
       done)
    | skip

/-- `const int c[n]` is allocated read-only (C17 6.7.3p6): writable
storage, every bit of whose 12 bytes is `const` by its declared type
(`Block.ConstAt`), so no store may modify any of them. -/
theorem vla_alloc_const_readonly (E : EnvSpec) (fp : Footprint) (k : Cont) (stk : List Frame) :
    Step LV E log (.expr (.val (.int 12) fp) (.vlaAlloc "c" 4) k actV stk m0) none
      (.stmt .null k (actV.bind "c" 1) stk (m0.alloc 12 16 (vTy LV actV m0 lvC) (.object true) .unit false).1) ∧
      ∃ blk, (m0.alloc 12 16 (vTy LV actV m0 lvC) (.object true) .unit false).1.blocks 1 = some blk ∧
        ∀ j k, j < 12 → k < 8 → blk.ConstAt j k :=
  ⟨.vlaAllocV (lv := lvC) rfl (sizeOk_of rfl rfl rfl (by decide)) (placeable m0 12 16 _ rfl spread_m0 (by decide) (by decide) (by decide)),
    _, rfl, fun j k hj hk => ⟨hj, VerifiedCC.C.constAt_array1 (m := 3) (e := .mk (.int .int) { const := true } none)
      (qa := {}) (w := none) (by decide +kernel) (by intro c h; cases h) (by intro e l h; cases h) (sz := 4)
      (by decide +kernel) rfl (by omega) hk⟩⟩

/-- `volatile int v[n]` is allocated with its bits volatile (by the
declared type the allocation gives it, of the computed length, as for
any automatic object), every bit of its three elements' 12 bytes, so an
access through a non-volatile lvalue of it is undefined
(`RedUB.volObj`). -/
theorem vla_alloc_volatile_bits (E : EnvSpec) (fp : Footprint) (k : Cont) (stk : List Frame) :
    Step LV E log (.expr (.val (.int 12) fp) (.vlaAlloc "v" 4) k actV stk m0) none
      (.stmt .null k (actV.bind "v" 1) stk (m0.alloc 12 16 (vTy LV actV m0 lvV) (.object true) .unit false).1) ∧
      ∃ blk, (m0.alloc 12 16 (vTy LV actV m0 lvV) (.object true) .unit false).1.blocks 1 = some blk ∧
        ∀ j k, j < 12 → k < 8 → blk.VolatileAt j k :=
  ⟨.vlaAllocV (lv := lvV) rfl (sizeOk_of rfl rfl rfl (by decide))
    (placeable m0 12 16 _ rfl spread_m0 (by decide) (by decide) (by decide)), _, rfl,
    Block.volatileAt_all (by decide +kernel)⟩

/-- `const int c2[2][n]`: the frontend puts `const` on the innermost
element type, two dimensions down (C17 6.7.3p9). -/
def cvla2Ty : QualType :=
  .mk (.array (.mk (.array (.mk (.int .int) { const := true } none) (.variable bnd)) {} none) (.fixed 2)) {} none
def lvC2 : LocalVar := { name := "c2", type := cvla2Ty, align := 4, loc := default }
def vbC2 : FunctionBody := { vb with locals := vb.locals.push lvC2 }
def actC2 : Act := { actV with fn := mainFd vbC2, body := vbC2 }

/-- **`const int c2[2][n]` is allocated `const` at every bit**, with the
bound holding 3: writable storage of 24 bytes, every bit of both rows
`const` by the declared type the allocation gives it (`vlaTy`, which
keeps the element's qualifiers when it fixes the inner length), the
second row (bytes 12 to 23) included. -/
theorem vla_alloc_const_2d (E : EnvSpec) (fp : Footprint) (k : Cont) (stk : List Frame) :
    Step LV E log (.expr (.val (.int 24) fp) (.vlaAlloc "c2" 4) k actC2 stk m0) none
      (.stmt .null k (actC2.bind "c2" 1) stk (m0.alloc 24 16 (vTy LV actC2 m0 lvC2) (.object true) .unit false).1) ∧
      ∃ blk, (m0.alloc 24 16 (vTy LV actC2 m0 lvC2) (.object true) .unit false).1.blocks 1 = some blk ∧
        ∀ j k, j < 24 → k < 8 → blk.ConstAt j k :=
  ⟨.vlaAllocV (lv := lvC2) rfl (sizeOk_of rfl rfl rfl (by decide)) (placeable m0 24 16 _ rfl spread_m0 (by decide) (by decide) (by decide)),
    _, rfl, fun j k hj hk => ⟨hj, VerifiedCC.C.constAt_array2 (m := 2) (m' := 3)
      (r := .mk (.array (.mk (.int .int) { const := true } none) (.fixed 3)) {} none)
      (e := .mk (.int .int) { const := true } none) (qa := {}) (w := none) (qr := {}) (w' := none)
      (by decide +kernel) rfl (by intro c h; cases h) (by intro e l h; cases h) (sz := 4)
      (by decide +kernel) (by decide +kernel) rfl (by omega) hk⟩⟩

/-- The memory after `const int c[n]`'s allocation, the bound holding 3
(`vla_alloc_const_readonly`): `c`'s block is block 1. -/
def mCV : Mem := (m0.alloc 12 16 (vTy LV actV m0 lvC) (.object true) .unit false).1

/-- `*(int *)c = 1`, its operands evaluated: the cast removes `const`
from the pointer, so the lvalue is an `int` (not `const`), designating
byte 0 of `c`'s block. -/
def castStoreCV : RExpr :=
  .op (.assign (.mk (.var (.local "p")) (.mk (.int .int) {} none) .lvalue default)
    (.mk (.intConst 1) (.mk (.int .int) {} none) .rvalue default)) (.mk (.int .int) {} none)
    [.loc (.blk 1 0 .whole) [], .val (.int 1) []]

/-- **A store through a cast pointer into a `const` VLA is undefined**
(C17 6.7.3p6): `*(int *)c = 1` for `const int c[n]` has no step, though
its lvalue is not `const`, since `Mem.Store` checks the block's declared
type (`Block.ConstAt`, `vla_alloc_const_readonly`), not the lvalue's;
the redex is of the slice, so the step is `Step.exprUB`'s, to `.wrong`.
The IR's typed dynamic slot rejects the corresponding store to its
first element too (`Compile.LineariseTests.lin_const_vla`, a `const
int[2]` there). -/
theorem vla_const_cast_store_ub (E : EnvSpec) (c : ExprCont) (k : Cont) (stk : List Frame) :
    Step LV E log (.expr castStoreCV c k actV stk mCV) none .wrong := by
  obtain ⟨-, blk, hb, hc⟩ := vla_alloc_const_readonly log E [] k stk
  refine .exprUB (r' := .hole []) (e' := .hole []) .here
    ⟨fun k hk => ?_, rfl, rfl⟩ fun ⟨r', m', h⟩ => ?_
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl <;> rfl
  · -- No step to a value; so none that defers the store (`Red.defer`).
    have H : ∀ r' m', Red ⟨LV, actV⟩ castStoreCV mCV r' m' → (∀ st e, r' ≠ .pend st e) → False := by
      intro r' m' h hnp
      cases h with
      | defer => exact hnp _ _ rfl
      | compoundRead _ _ _ hd => simp [RExpr.done] at hd
      | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
      | assign _ hacc _ hs =>
        change accessOf LV.target #[] (.mk (.int .int) {} none) = _ at hacc
        have e : accessOf LV.target #[] (.mk (.int .int) {} none) = some (.int 4 true, 4) := rfl
        rw [e] at hacc; cases hacc
        cases hs with
        | mk hr hb' hw' =>
          cases hr with
          | blk hb'' =>
            change mCV.blocks 1 = some blk at hb; rw [hb] at hb'; cases hb'
            exact Block.not_writableBytes_of_constAt (j := 0) (k := 0) (Nat.zero_le _) (by decide)
              (by decide) (hc 0 0 (by decide) (by decide)) hw'
      | assignNullptr _ ht => cases ht
    by_cases hp : ∃ st e, r' = .pend st e
    · cases h with
      | defer _ _ hi => exact H _ _ hi (fun _ _ h => by cases h)
      | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
      | _ => obtain ⟨_, _, hp⟩ := hp; cases hp
    · exact H _ _ h fun st e he => hp ⟨st, e, he⟩

/-- An object of at least `2 ^ 47` bytes cannot be placed (the allocation
cause of `vla_alloc_unplaceable_ub` and `alloca_huge_ub`; see
`Block.Fits`). -/
theorem huge_unplaceable {ty : DeclTy} (m : Mem) (n al : Nat) (k : BlockKind) (hn : 2 ^ 47 ≤ n) :
    ¬ ∃ pl, Mem.Consistent (m.alloc n al ty k .unit false).1 pl := by
  rintro ⟨pl, hc⟩
  have := hc.1 m.next
  simp [Mem.alloc, Mem.update, Mem.addrBound, Block.Fits] at this
  omega

/-- `int a[n]` with the saved bound `1UL << 45` (`2 ^ 47` bytes) is
undefined (see `Step.vlaAllocUB` and `Block.Fits`). -/
theorem vla_alloc_unplaceable_ub (E : EnvSpec) (fp : Footprint) (k : Cont) (stk : List Frame) :
    Step LV E log (.expr (.val (.int (2 ^ 47)) fp) (.vlaAlloc "a" 4) k actV stk (stored (2 ^ 45))) none .wrong := by
  refine .vlaAllocUB (lv := lvA) rfl (sizeKnown_of rfl rfl) ?_
  rintro ⟨s, hs, -, h⟩
  cases hs
  exact huge_unplaceable _ _ _ _ (by simp [vlaBytes]) h

/-- An array of 0 bytes (of elements of no size, a GNU extension,
`vla_size_empty`) is defined: a block of its own of one byte
(`vlaBytes`), so its address is its own. -/
theorem vla_alloc_empty_ok (E : EnvSpec) (fp : Footprint) (k : Cont) (stk : List Frame) :
    Step LV E log (.expr (.val (.int 0) fp) (.vlaAlloc "z" 4) k actV stk m0) none
      (.stmt .null k (actV.bind "z" 1) stk (m0.alloc 1 16 (vTy LV actV m0 lvZ) (.object true) .unit false).1) :=
  .vlaAllocV (lv := lvZ) rfl (sizeOk_of rfl rfl rfl (by decide)) (placeable m0 1 16 _ rfl spread_m0 (by decide) (by decide) (by decide))

/-- **The extra byte of a volatile array of no bytes is not volatile**
(`vlaBytes`, `volRanges` of the exact size): `volatile int y[n][n][0]`
gets a block of one byte none of whose bits is volatile (`Leaf.tail`
keeps only `const`), though its rows have no static size. -/
theorem vla_alloc_empty_volatile_none (E : EnvSpec) (fp : Footprint) (k : Cont) (stk : List Frame) :
    Step LV E log (.expr (.val (.int 0) fp) (.vlaAlloc "y" 4) k actV stk m0) none
      (.stmt .null k (actV.bind "y" 1) stk (m0.alloc 1 16 (vTy LV actV m0 lvY) (.object true) .unit false).1) ∧
      ∃ blk, (m0.alloc 1 16 (vTy LV actV m0 lvY) (.object true) .unit false).1.blocks 1 = some blk ∧
        ∀ k, ¬ blk.VolatileAt 0 k :=
  ⟨.vlaAllocV (lv := lvY) rfl (sizeOk_of rfl rfl rfl (by decide)) (placeable m0 1 16 _ rfl spread_m0 (by decide) (by decide) (by decide)),
    _, rfl, Block.not_volatileAt_byte (by decide +kernel)⟩

/-! ### Lengths behind a pointer: `int (*p[m])[n]`

`m` is 3 (the bound in block 0) and `n` is 5 (a second bound, in block
1). The block of `p` is 24 bytes, three pointers, and its declared type
has both lengths fixed: `int (*[3])[5]` (`vlaTy`, `snapLens`), not the
row's variable length behind the pointer. -/

def bnd2 : String := "__vla_bound.1"
def lvBnd2 : LocalVar := { name := bnd2, type := ulongTy, align := 8, loc := default }
/-- `int (*p[m])[n]`. -/
def pvTy : QualType :=
  .mk (.array (.mk (.pointer (.mk (.array intTy (.variable bnd2)) {} none)) {} none) (.variable bnd)) {} none
def lvP : LocalVar := { name := "p", type := pvTy, align := 8, loc := default }

def vbP : FunctionBody := { params := #[], locals := #[lvBnd, lvBnd2, lvP], body := .block #[bnd, bnd2] #[] }

/-- The activation: `m` in block 0, `n` in block 1. -/
def actP : Act :=
  { unit := 0, fn := mainFd vbP, body := vbP, va := none,
    locals := fun v => if v = bnd then some 0 else if v = bnd2 then some 1 else none }

/-- `m0` with the second bound's block, 8 bytes, holding 5. -/
def mP00 : Mem := (m0.alloc 8 8 (LV.declTy 0 lvBnd2.type) (.object true) .unit false).1
def mP : Mem :=
  match mP00.blocks 1 with
  | some blk => (mP00.commit (.blk 1 0 .whole) true).update 1 (Mem.setBytes blk 0 ((bytesOfInt 8 5).map .int))
  | none => mP00

/-- The type the allocation gives `p`'s block: both lengths fixed. -/
theorem pv_ty : vTy LV actP mP lvP =
    LV.declTy 0 (.mk (.array (.mk (.pointer (.mk (.array intTy (.fixed 5)) {} none)) {} none) (.fixed 3)) {} none) := by
  rfl

theorem spread_mP : Spread mP :=
  spread_set mP00 1 _ _ (spread_alloc _ _ _ _ spread_m0 (by decide) (by decide) (by decide)) rfl

/-- **The allocation of `p`**: 24 bytes (the outer length 3 of 8-byte
pointers), of the declared type `int (*[3])[5]` (`pv_ty`). -/
theorem vla_alloc_ptr_rows (E : EnvSpec) (fp : Footprint) (k : Cont) (stk : List Frame) :
    Step LV E log (.expr (.val (.int 24) fp) (.vlaAlloc "p" 8) k actP stk mP) none
      (.stmt .null k (actP.bind "p" 2) stk (mP.alloc 24 16 (vTy LV actP mP lvP) (.object true) .unit false).1) ∧
      ∃ blk, (mP.alloc 24 16 (vTy LV actP mP lvP) (.object true) .unit false).1.blocks 2 = some blk ∧
        blk.size = 24 ∧
        blk.ty = LV.declTy 0 (.mk (.array (.mk (.pointer (.mk (.array intTy (.fixed 5)) {} none)) {} none) (.fixed 3)) {} none) :=
  ⟨.vlaAllocV (lv := lvP) rfl (sizeOk_of rfl rfl rfl (by decide))
    (placeable mP 24 16 _ rfl spread_mP (by decide) (by decide) (by decide)), _, rfl, rfl, pv_ty⟩

/-! ### Deallocation -/

/-- The end of the block frees `a` (C17 6.2.4p7). -/
theorem vla_free_ends (E : EnvSpec) (k : Cont) (stk : List Frame) :
    Step LV E log (.stmt (.vlaFree #["a"]) k actA stk m1) none (.stmt .null k actA stk (m1.freeAll [1])) ∧
      ∃ blk, (m1.freeAll [1]).blocks 1 = some blk ∧ blk.alive = false :=
  ⟨.vlaFreeS rfl, _, rfl, rfl⟩

/-- A jump out of `a`'s scope makes its block one the jump leaves. -/
theorem vla_exit_cont (E : EnvSpec) (j : Stmt) (k : Cont) (stk : List Frame) :
    Step LV E log (.stmt (.vlaExit #["a"] j) k actA stk m1) none (.stmt j (.endBlock [1] k) actA stk m1) :=
  .vlaExitS rfl fun b hb => by
    simp only [List.mem_singleton] at hb; subst hb; exact ⟨_, rfl, rfl, rfl⟩

/-- `continue` in `for (int a[n]; c; st) { int b[n]; ... continue; }`
(`frontend_vla_continue`): it frees `b` (block 2), whose scope it
leaves, and continues at the loop, which runs the step `st` next, with
`a` (block 1, the first clause's) still alive (6.8.6.2p2, 6.2.4p7). `b`'s
block is the 12 bytes of its saved length 3 of `int`. -/
theorem vla_exit_continue_frees (E : EnvSpec) (c st : Option Ast.Expr) (body : Stmt) (i : ForInit) (k : Cont)
    (stk : List Frame) :
    Step LV E log (.stmt .continue (.endBlock [2] (.seq [] (.loopFor c st body i (.endBlock [1] k)))) actA stk
        (m1.alloc 12 16 (vTy LV actA m1 lvA) (.object true) .unit false).1) none
      (.stmt .null (.loopFor c st body i (.endBlock [1] k)) actA stk ((m1.alloc 12 16 (vTy LV actA m1 lvA) (.object true) .unit false).1.freeAll [2])) ∧
      ((m1.alloc 12 16 (vTy LV actA m1 lvA) (.object true) .unit false).1.freeAll [2]).aliveB 2 = false ∧ ((m1.alloc 12 16 (vTy LV actA m1 lvA) (.object true) .unit false).1.freeAll [2]).aliveB 1 = true :=
  ⟨.continueS rfl, by decide, by decide⟩

/-- `break` out of `a`'s scope, in a loop, frees it. -/
theorem vla_exit_break_frees (E : EnvSpec) (c : Ast.Expr) (body : Stmt) (k : Cont) (stk : List Frame) :
    Step LV E log (.stmt .break (.endBlock [1] (.seq [] (.loopWhile c body k))) actA stk m1) none
      (.stmt .null k actA stk (m1.freeAll [1])) :=
  .breakS rfl

/-- `return e` out of `a`'s scope frees it with the function's other
objects, after the value is computed and checked (`retInternal`): `a`
is among the blocks the return frees, and still alive while `e` is
evaluated. -/
theorem vla_exit_return_scopes (E : EnvSpec) (e : Ast.Expr) (stk : List Frame) :
    Step LV E log (.stmt (.ret (some e)) (.endBlock [1] (.endBlock [0] .stop)) actA stk m1) none
      (.expr (.src e) .ret (.endBlock [1] (.endBlock [0] .stop)) actA stk m1) ∧
      (Cont.endBlock [1] (.endBlock [0] .stop)).scopes = [1, 0] ∧ m1.aliveB 1 = true :=
  ⟨.retSome, rfl, rfl⟩

/-- `return a[0];` out of `a`'s scope, in a function called from `e`, as
the frontend gives it (`.vlaExit #["a"] (.ret (some a[0]))`,
`frontend_vla_stmts`): the wrapper adds `a`'s block (1) to the blocks
the return leaves (`vlaExitS`), the read of `a[0]` (7) is made while `a`
is alive, the value is returned, and only then is `a` freed, with the
function's other objects (`retV`, `retInternal`). The caller's hole has
its own footprint `fp`, from its designator and arguments, which the
callee's read does not join. -/
def blkA7 : Block :=
  { size := 12, align := 16, contents := fun i => if i = 0 then .int 7 else .int 0, alive := true, addr := none,
    exposed := false, born := 1, died := none, kind := .object true, owner := .unit, ty := (LV.declTy 0 (.mk (.array intTy (.fixed 3)) {} none)) }
def mR : Mem := { blocks := fun b => if b = 1 then some blkA7 else none, next := 2, clock := 2, retMasks := [], handoffViews := [], vaSlots := fun _ _ => none, ambRep := id, vaLive := fun _ _ => false }
def aElem : Ast.Expr := .mk (.var (.local "a")) intTy .lvalue default
def aRead : Ast.Expr := .mk (.conv .lvalue aElem false false []) intTy .rvalue default
def kBody : Cont := .endBlock [0] .stop
def kRet : Cont := .endBlock [1] kBody
def tA : Touch := ⟨false, 1, 0, 4, false, false, false, .plain⟩

theorem vla_return_reads_then_frees (E : EnvSpec) (e e' : RExpr) (c : ExprCont) (k' : Cont) (a' : Act)
    (stk : List Frame) (fp : Footprint) (hp : PlugRet e (.hole fp) (.val (.int 7) fp.settleCall) e') :
    Step LV E log (.stmt (.vlaExit #["a"] (.ret (some aRead))) kBody actA (.internal e c k' a' :: stk) mR) none
      (.stmt (.ret (some aRead)) kRet actA (.internal e c k' a' :: stk) mR) ∧
    Step LV E log (.stmt (.ret (some aRead)) kRet actA (.internal e c k' a' :: stk) mR) none
      (.expr (.src aRead) .ret kRet actA (.internal e c k' a' :: stk) mR) ∧
    Step LV E log (.expr (.src aRead) .ret kRet actA (.internal e c k' a' :: stk) mR) none
      (.expr (.op (.conv .lvalue aElem false false []) intTy [.src aElem]) .ret kRet actA (.internal e c k' a' :: stk) mR) ∧
    Step LV E log (.expr (.op (.conv .lvalue aElem false false []) intTy [.src aElem]) .ret kRet actA
        (.internal e c k' a' :: stk) mR) none
      (.expr (.op (.conv .lvalue aElem false false []) intTy [.loc (.blk 1 0 .whole) []]) .ret kRet actA
        (.internal e c k' a' :: stk) mR) ∧
    Step LV E log (.expr (.op (.conv .lvalue aElem false false []) intTy [.loc (.blk 1 0 .whole) []]) .ret kRet actA
        (.internal e c k' a' :: stk) mR) none
      (.expr (.val (.int 7) [tA]) .ret kRet actA (.internal e c k' a' :: stk) mR) ∧
    Step LV E log (.expr (.val (.int 7) [tA]) .ret kRet actA (.internal e c k' a' :: stk) mR) none
      (.ret (.int 7) kRet actA (.internal e c k' a' :: stk) mR) ∧
    Step LV E log (.ret (.int 7) kRet actA (.internal e c k' a' :: stk) mR) none
      (.expr e' c k' a' stk (mR.freeAll [1, 0])) ∧
    mR.aliveB 1 = true ∧ (mR.freeAll [1, 0]).aliveB 1 = false :=
  ⟨.vlaExitS rfl fun b hb => by
      simp only [List.mem_singleton] at hb; subst hb; exact ⟨_, rfl, rfl, rfl⟩,
    .retSome,
    .exprStep (SemTestsVolatile.noConflict_le1 _ (by decide)) (.of_plug (by rfl) .here)
      (.unfold (n := .conv .lvalue aElem false false []) (ty := intTy) (cat := .rvalue) (loc := default)
        (es := [aElem]) rfl),
    .exprStep (SemTestsVolatile.noConflict_le1 _ (by decide)) (.of_plug (by rfl) (.kid (i := 0) rfl .here))
      (.localVar rfl),
    .exprStep (SemTestsVolatile.noConflict_le1 _ (by decide)) (.of_plug (by rfl) .here)
      (loadE (c := .int 4 true) (al := 4) (b := 1) (off := 0) rfl rfl
        (.ofLoad (.mk (.blk rfl rfl rfl (by decide) (aligned_of _ _ _ _ _ rfl (by decide) (Nat.dvd_zero _))) rfl
          (.int (ints := [7, 0, 0, 0]) (SemTestsVolatile.exposeInts _ [7, 0, 0, 0]) rfl)) (by simp))),
    .retV (fun h => by cases h),
    .retInternal rfl (by simp [Passable, Val.Indet]) hp, rfl, rfl⟩

/-- `{ l: ; int a[n]; ... goto l; }`: the function body, with `a`'s
declaration after the label and the `goto` wrapped in a `vlaExit` of
`a` (as the frontend gives it, `frontend_vla_goto_back`). -/
def sizeV : Ast.Expr := .mk (.intConst 12) ulongTy .rvalue default
def gb : FunctionBody :=
  { params := #[], locals := #[lvBnd, lvA],
    body := .block #[bnd] #[.label "l" .null, .vlaBound bnd sizeV, .vlaAlloc "a" sizeV 4,
      .vlaExit #["a"] (.goto "l"), .vlaFree #["a"]] }
def actG : Act := { unit := 0, fn := mainFd gb, body := gb, locals := fun v => if v = bnd then some 0 else none, va := none }

theorem spread_free (m : Mem) (b : BlockId) (blk : Block) (h : Spread m) (hb : m.blocks b = some blk) :
    Spread (m.free b blk) := by
  intro b' blk' hb'
  simp only [Mem.free, Mem.update] at hb'
  split at hb'
  · cases hb'; subst ‹b' = _›; obtain ⟨h₁, h₂, h₃, h₄⟩ := h _ _ hb; exact ⟨h₁, h₂, h₃, h₄⟩
  · exact h b' blk' hb'

/-- The `goto` back to `l`, before the declaration, leaves `a`'s scope:
`a`'s block (1) is freed and the bound's block (0) kept. Reaching the
declaration again allocates a new block (2) for `a`, of the size
computed again, and `a` designates it. -/
theorem vla_goto_back_fresh (E : EnvSpec) (stk : List Frame) (k' : Cont) :
    (∃ k₁, Step LV E log (.stmt (.goto "l") (.endBlock [1] (.seq [.vlaFree #["a"]] (.endBlock [0] (.endBlock [] .stop))))
        (actG.bind "a" 1) stk m1) none (.stmt (.goto "l") k₁ (actG.bind "a" 1) stk (m1.freeAll [1])) ∧
        k₁.scopes = [0]) ∧
      (m1.freeAll [1]).aliveB 1 = false ∧
      Step LV E log (.expr (.val (.int 12) []) (.vlaAlloc "a" 4) k' (actG.bind "a" 1) stk (m1.freeAll [1])) none
        (.stmt .null k' ((actG.bind "a" 1).bind "a" 2) stk ((m1.freeAll [1]).alloc 12 16 (vTy LV (actG.bind "a" 1) (m1.freeAll [1]) lvA) (.object true) .unit false).1) ∧
      ((actG.bind "a" 1).bind "a" 2).locals "a" = some 2 := by
  refine ⟨⟨.seq [.vlaBound bnd sizeV, .vlaAlloc "a" sizeV 4, .vlaExit #["a"] (.goto "l"), .vlaFree #["a"]]
      (.endBlock [0] (.endBlock [] .stop)), .gotoLeave (fs := [.block [bnd], .seq [.vlaBound bnd sizeV,
        .vlaAlloc "a" sizeV 4, .vlaExit #["a"] (.goto "l"), .vlaFree #["a"]]]) (rest := []) rfl rfl
      ⟨1, by decide, by decide⟩, rfl⟩, rfl, ?_, rfl⟩
  have hs : Spread (m1.freeAll [1]) :=
    spread_free _ _ _ (spread_alloc _ _ _ _ spread_m0 (by decide) (by decide) (by decide)) rfl
  exact .vlaAllocV (lv := lvA) rfl (sizeOk_of rfl rfl rfl (by decide)) (placeable _ 12 16 _ rfl hs (by decide) (by decide) (by decide))

/-- The memory after the `goto` back, and after the bound is stored
again, with the value `v`. -/
def mGoto : Mem := m1.freeAll [1]
def mGotoB (v : Int) : Mem :=
  match mGoto.blocks 0 with
  | some blk => (mGoto.commit (.blk 0 0 .whole) true).update 0 (Mem.setBytes blk 0 ((bytesOfInt 8 v).map .int))
  | none => mGoto

/-- The rest of the body after the bound's declaration. -/
def kAfterBound : Cont :=
  .seq [.vlaAlloc "a" sizeV 4, .vlaExit #["a"] (.goto "l"), .vlaFree #["a"]] (.endBlock [0] (.endBlock [] .stop))
def kAfterLabel : Cont :=
  .seq [.vlaBound bnd sizeV, .vlaAlloc "a" sizeV 4, .vlaExit #["a"] (.goto "l"), .vlaFree #["a"]]
    (.endBlock [0] (.endBlock [] .stop))

/-- The rules that re-run a VLA's declarations after the `goto` back of
`vla_goto_back_fresh`, each as its own step (not one execution: the size
expression here is the literal `sizeV`, and the values it would give, 2
for the bound and 8 for the size, are supplied): the `goto` reaches the
label, then the bound's declaration, whose size expression is started
again (not skipped); a value of 2 is stored in the bound; and `a`'s
declaration starts its size expression again, and with a size of 8
allocates a new block (2) of 8 bytes, not the old one's 12. One
connected execution from the label, reading `n` and the bound, is
`vla_goto_back_reads_bound`. -/
theorem vla_goto_back_reevaluates (E : EnvSpec) (stk : List Frame) :
    Step LV E log (.stmt (.goto "l") kAfterLabel (actG.bind "a" 1) stk mGoto) none
        (.stmt (.label "l" .null) kAfterLabel (actG.bind "a" 1) stk mGoto) ∧
      Step LV E log (.stmt (.label "l" .null) kAfterLabel (actG.bind "a" 1) stk mGoto) none
        (.stmt .null kAfterLabel (actG.bind "a" 1) stk mGoto) ∧
      Step LV E log (.stmt .null kAfterLabel (actG.bind "a" 1) stk mGoto) none
        (.stmt (.vlaBound bnd sizeV) kAfterBound (actG.bind "a" 1) stk mGoto) ∧
      Step LV E log (.stmt (.vlaBound bnd sizeV) kAfterBound (actG.bind "a" 1) stk mGoto) none
        (.expr (.src sizeV) (.vlaBound 0 ulongTy) kAfterBound (actG.bind "a" 1) stk mGoto) ∧
      Step LV E log (.expr (.val (.int 2) []) (.vlaBound 0 ulongTy) kAfterBound (actG.bind "a" 1) stk mGoto) none
        (.stmt .null kAfterBound (actG.bind "a" 1) stk (mGotoB 2)) ∧
      Step LV E log (.stmt (.vlaAlloc "a" sizeV 4) (.seq [.vlaExit #["a"] (.goto "l"), .vlaFree #["a"]]
          (.endBlock [0] (.endBlock [] .stop))) (actG.bind "a" 1) stk (mGotoB 2)) none
        (.expr (.src sizeV) (.vlaAlloc "a" 4) (.seq [.vlaExit #["a"] (.goto "l"), .vlaFree #["a"]]
          (.endBlock [0] (.endBlock [] .stop))) (actG.bind "a" 1) stk (mGotoB 2)) ∧
      Step LV E log (.expr (.val (.int 8) []) (.vlaAlloc "a" 4) (.seq [.vlaExit #["a"] (.goto "l"), .vlaFree #["a"]]
          (.endBlock [0] (.endBlock [] .stop))) (actG.bind "a" 1) stk (mGotoB 2)) none
        (.stmt .null (.seq [.vlaExit #["a"] (.goto "l"), .vlaFree #["a"]]
          (.endBlock [0] (.endBlock [] .stop))) ((actG.bind "a" 1).bind "a" 2) stk ((mGotoB 2).alloc 8 16 (vTy LV (actG.bind "a" 1) (mGotoB 2) lvA) (.object true) .unit false).1) ∧
      (∃ blk, ((mGotoB 2).alloc 8 16 (vTy LV (actG.bind "a" 1) (mGotoB 2) lvA) (.object true) .unit false).1.blocks 2 = some blk ∧ blk.size = 8 ∧ blk.alive = true) := by
  have hs : Spread mGoto :=
    spread_free _ _ _ (spread_alloc _ _ _ _ spread_m0 (by decide) (by decide) (by decide)) rfl
  have hsb : Spread (mGotoB 2) := spread_set _ _ _ _ hs rfl
  refine ⟨.gotoS (fs := [.block [bnd], .seq [.vlaBound bnd sizeV, .vlaAlloc "a" sizeV 4,
      .vlaExit #["a"] (.goto "l"), .vlaFree #["a"]]]) (rest := []) rfl rfl (fun b hb => hb) .nil,
    .labelS, .nullSeq, .vlaBoundS (lv := lvBnd) rfl rfl,
    .vlaBoundV (kb := .ulong) (by decide) rfl (by decide) rfl (by
      have : convInt LV.target .ulong 2 = 2 := by decide
      rw [this]
      exact .mk (.blk rfl rfl rfl (by decide) (aligned_of _ _ _ _ _ rfl (Nat.dvd_refl _) (Nat.dvd_zero _))) rfl rfl),
    .vlaAllocS,
    .vlaAllocV (lv := lvA) rfl (sizeOk_of rfl rfl rfl (by decide)) (placeable _ 8 16 _ rfl hsb (by decide) (by decide) (by decide)),
    _, rfl, rfl, rfl⟩

/-! #### The bound read again, in one execution

`{ l: ; int a[n]; ... n = 2; goto l; }` (`vla_goto_back_reads_bound`),
from the `goto` back on, after `a`'s old block was freed: the
bound's size expression reads `n` (now 2), the bound stores it, and `a`'s
size expression reads the bound (`__vla_bound.0 * 4`), so the new array
has 8 bytes. -/

def lvN : LocalVar := { name := "n", type := intTy, align := 4, loc := default }
def nE : Ast.Expr := .mk (.conv .lvalue (.mk (.var (.local "n")) intTy .lvalue default) false false []) intTy .rvalue default
def cB : Ast.Expr :=
  .mk (.conv .lvalue (.mk (.var (.local bnd)) ulongTy .lvalue default) false false []) ulongTy .rvalue default
def fourE : Ast.Expr := .mk (.intConst 4) ulongTy .rvalue default
def szE : Ast.Expr := .mk (.arith .mul (.unsigned 64) cB fourE false) ulongTy .rvalue default
def gn : FunctionBody :=
  { params := #[], locals := #[lvN, lvBnd, lvA],
    body := .block #["n", bnd] #[.label "l" .null, .vlaBound bnd nE, .vlaAlloc "a" szE 4,
      .vlaExit #["a"] (.goto "l"), .vlaFree #["a"]] }
/-- The activation after the `goto` back: `n` in block 0, the bound in 1;
`a`'s old block is dead. -/
def actN : Act :=
  { unit := 0, fn := mainFd gn, body := gn,
    locals := fun v => if v = "n" then some 0 else if v = bnd then some 1 else none, va := none }

def blkN : Block :=
  { size := 4, align := 4, contents := fun i => if i = 0 then .int 2 else .int 0, alive := true, addr := none,
    exposed := false, born := 0, died := none, kind := .object true, owner := .unit, ty := (LV.declTy 0 intTy) }
def blkB : Block :=
  { size := 8, align := 8, contents := fun _ => .undef, alive := true, addr := none, exposed := false, born := 1,
    died := none, kind := .object true, owner := .unit, ty := (LV.declTy 0 ulongTy) }
/-- `n` holds 2; the bound is not set yet on this pass. -/
def mN : Mem := { blocks := fun b => if b = 0 then some blkN else if b = 1 then some blkB else none, next := 2, clock := 2, retMasks := [], handoffViews := [], vaSlots := fun _ _ => none, ambRep := id, vaLive := fun _ _ => false }
/-- The bound after the store of 2. -/
def mNB : Mem := (mN.commit (.blk 1 0 .whole) true).update 1 (Mem.setBytes blkB 0 ((bytesOfInt 8 2).map .int))

def kA : Cont := .seq [.vlaExit #["a"] (.goto "l"), .vlaFree #["a"]] (.endBlock [0, 1] (.endBlock [] .stop))
def kB : Cont := .seq [.vlaAlloc "a" szE 4, .vlaExit #["a"] (.goto "l"), .vlaFree #["a"]] (.endBlock [0, 1] (.endBlock [] .stop))

theorem spread_mN : Spread mN := by
  intro b blk hb
  simp only [mN] at hb
  split at hb
  · cases hb; subst ‹b = 0›; exact ⟨by decide, by decide, by decide, rfl⟩
  · split at hb
    · cases hb; subst ‹b = 1›; exact ⟨by decide, by decide, by decide, rfl⟩
    · cases hb

theorem noConflict_right_nil (f : Footprint) : NoConflict [f, []] := by
  intro i j a b hij hi hj ⟨x, hx, y, hy, _⟩
  rcases i with _ | _ | i <;> rcases j with _ | _ | j <;> simp_all

def kL : Cont := .seq [.vlaBound bnd nE, .vlaAlloc "a" szE 4, .vlaExit #["a"] (.goto "l"), .vlaFree #["a"]]
  (.endBlock [0, 1] (.endBlock [] .stop))

theorem vla_goto_back_reads_bound (E : EnvSpec) (stk : List Frame) :
    -- the `goto` back, now inside the bound's and `n`'s block, to the label
    Step LV E log (.stmt (.goto "l") kL actN stk mN) none (.stmt (.label "l" .null) kL actN stk mN) ∧
    Step LV E log (.stmt (.label "l" .null) kL actN stk mN) none (.stmt .null kL actN stk mN) ∧
    Step LV E log (.stmt .null kL actN stk mN) none (.stmt (.vlaBound bnd nE) kB actN stk mN) ∧
    -- the bound's declaration: `n` is read (2) and stored in the bound
    Step LV E log (.stmt (.vlaBound bnd nE) kB actN stk mN) none (.expr (.src nE) (.vlaBound 1 ulongTy) kB actN stk mN) ∧
    Step LV E log (.expr (.src nE) (.vlaBound 1 ulongTy) kB actN stk mN) none
      (.expr (.op (.conv .lvalue (.mk (.var (.local "n")) intTy .lvalue default) false false []) intTy
        [.src (.mk (.var (.local "n")) intTy .lvalue default)]) (.vlaBound 1 ulongTy) kB actN stk mN) ∧
    Step LV E log (.expr (.op (.conv .lvalue (.mk (.var (.local "n")) intTy .lvalue default) false false []) intTy
        [.src (.mk (.var (.local "n")) intTy .lvalue default)]) (.vlaBound 1 ulongTy) kB actN stk mN) none
      (.expr (.op (.conv .lvalue (.mk (.var (.local "n")) intTy .lvalue default) false false []) intTy
        [.loc (.blk 0 0 .whole) []]) (.vlaBound 1 ulongTy) kB actN stk mN) ∧
    Step LV E log (.expr (.op (.conv .lvalue (.mk (.var (.local "n")) intTy .lvalue default) false false []) intTy
        [.loc (.blk 0 0 .whole) []]) (.vlaBound 1 ulongTy) kB actN stk mN) none
      (.expr (.val (.int 2) [⟨false, 0, 0, 4, false, false, false, .plain⟩]) (.vlaBound 1 ulongTy) kB actN stk mN) ∧
    Step LV E log (.expr (.val (.int 2) [⟨false, 0, 0, 4, false, false, false, .plain⟩]) (.vlaBound 1 ulongTy) kB actN stk mN) none
      (.stmt .null kB actN stk mNB) ∧
    Step LV E log (.stmt .null kB actN stk mNB) none (.stmt (.vlaAlloc "a" szE 4) kA actN stk mNB) ∧
    -- `a`'s declaration: the size reads the bound (2) and is 8
    Step LV E log (.stmt (.vlaAlloc "a" szE 4) kA actN stk mNB) none (.expr (.src szE) (.vlaAlloc "a" 4) kA actN stk mNB) ∧
    Step LV E log (.expr (.src szE) (.vlaAlloc "a" 4) kA actN stk mNB) none
      (.expr (.op (.arith .mul (.unsigned 64) cB fourE false) ulongTy [.src cB, .src fourE]) (.vlaAlloc "a" 4) kA actN stk mNB) ∧
    Step LV E log (.expr (.op (.arith .mul (.unsigned 64) cB fourE false) ulongTy [.src cB, .src fourE]) (.vlaAlloc "a" 4) kA actN stk mNB) none
      (.expr (.op (.arith .mul (.unsigned 64) cB fourE false) ulongTy
        [.op (.conv .lvalue (.mk (.var (.local bnd)) ulongTy .lvalue default) false false []) ulongTy
          [.src (.mk (.var (.local bnd)) ulongTy .lvalue default)], .src fourE]) (.vlaAlloc "a" 4) kA actN stk mNB) ∧
    Step LV E log (.expr (.op (.arith .mul (.unsigned 64) cB fourE false) ulongTy
        [.op (.conv .lvalue (.mk (.var (.local bnd)) ulongTy .lvalue default) false false []) ulongTy
          [.src (.mk (.var (.local bnd)) ulongTy .lvalue default)], .src fourE]) (.vlaAlloc "a" 4) kA actN stk mNB) none
      (.expr (.op (.arith .mul (.unsigned 64) cB fourE false) ulongTy
        [.op (.conv .lvalue (.mk (.var (.local bnd)) ulongTy .lvalue default) false false []) ulongTy
          [.loc (.blk 1 0 .whole) []], .src fourE]) (.vlaAlloc "a" 4) kA actN stk mNB) ∧
    Step LV E log (.expr (.op (.arith .mul (.unsigned 64) cB fourE false) ulongTy
        [.op (.conv .lvalue (.mk (.var (.local bnd)) ulongTy .lvalue default) false false []) ulongTy
          [.loc (.blk 1 0 .whole) []], .src fourE]) (.vlaAlloc "a" 4) kA actN stk mNB) none
      (.expr (.op (.arith .mul (.unsigned 64) cB fourE false) ulongTy
        [.val (.int 2) [⟨false, 1, 0, 8, false, false, false, .plain⟩], .src fourE]) (.vlaAlloc "a" 4) kA actN stk mNB) ∧
    Step LV E log (.expr (.op (.arith .mul (.unsigned 64) cB fourE false) ulongTy
        [.val (.int 2) [⟨false, 1, 0, 8, false, false, false, .plain⟩], .src fourE]) (.vlaAlloc "a" 4) kA actN stk mNB) none
      (.expr (.op (.arith .mul (.unsigned 64) cB fourE false) ulongTy
        [.val (.int 2) [⟨false, 1, 0, 8, false, false, false, .plain⟩], .val (.int 4) []]) (.vlaAlloc "a" 4) kA actN stk mNB) ∧
    Step LV E log (.expr (.op (.arith .mul (.unsigned 64) cB fourE false) ulongTy
        [.val (.int 2) [⟨false, 1, 0, 8, false, false, false, .plain⟩], .val (.int 4) []]) (.vlaAlloc "a" 4) kA actN stk mNB) none
      (.expr (.val (.int 8) [⟨false, 1, 0, 8, false, false, false, .plain⟩]) (.vlaAlloc "a" 4) kA actN stk mNB) ∧
    Step LV E log (.expr (.val (.int 8) [⟨false, 1, 0, 8, false, false, false, .plain⟩]) (.vlaAlloc "a" 4) kA actN stk mNB) none
      (.stmt .null kA (actN.bind "a" 2) stk (mNB.alloc 8 16 (vTy LV actN mNB lvA) (.object true) .unit false).1) ∧
    (∃ blk, (mNB.alloc 8 16 (vTy LV actN mNB lvA) (.object true) .unit false).1.blocks 2 = some blk ∧ blk.size = 8 ∧ blk.alive = true) := by
  have hsb : Spread mNB := spread_set _ _ _ _ spread_mN rfl
  refine ⟨.gotoS (fs := [.block ["n", bnd], .seq [.vlaBound bnd nE, .vlaAlloc "a" szE 4,
      .vlaExit #["a"] (.goto "l"), .vlaFree #["a"]]]) (rest := []) rfl rfl (fun b hb => hb) .nil,
    .labelS, .nullSeq, .vlaBoundS (lv := lvBnd) rfl rfl,
    .exprStep (SemTestsVolatile.noConflict_le1 _ (by decide)) (.of_plug (by rfl) .here) (.unfold (n := .conv .lvalue (.mk (.var (.local "n")) intTy .lvalue default) false false []) (ty := intTy)
      (cat := .rvalue) (loc := default) (es := [.mk (.var (.local "n")) intTy .lvalue default]) rfl),
    .exprStep (SemTestsVolatile.noConflict_le1 _ (by decide)) (.of_plug (by rfl) (.kid (i := 0) rfl .here)) (.localVar rfl),
    .exprStep (SemTestsVolatile.noConflict_le1 _ (by decide)) (.of_plug (by rfl) .here)
      (loadE (c := .int 4 true) (al := 4) (b := 0) (off := 0) rfl rfl
        (.ofLoad (.mk (.blk rfl rfl rfl (by decide) (aligned_of _ _ _ _ _ rfl (Nat.dvd_refl _) (Nat.dvd_zero _))) rfl
          (.int (ints := [2, 0, 0, 0]) (SemTestsVolatile.exposeInts _ [2, 0, 0, 0]) rfl)) (by simp))),
    .vlaBoundV (kb := .ulong) (by decide) rfl (by decide) rfl (by
      have : convInt LV.target .ulong 2 = 2 := by decide
      rw [this]
      exact .mk (.blk rfl rfl rfl (by decide) (aligned_of _ _ _ _ _ rfl (Nat.dvd_refl _) (Nat.dvd_zero _))) rfl rfl),
    .nullSeq, .vlaAllocS,
    .exprStep (SemTestsVolatile.noConflict_le1 _ (by decide)) (.of_plug (by rfl) .here) (.unfold (n := .arith .mul (.unsigned 64) cB fourE false) (ty := ulongTy) (cat := .rvalue) (loc := default) (es := [cB, fourE]) rfl),
    .exprStep (SemTestsVolatile.noConflict_le1 _ (by decide)) (.of_plug (by rfl) (.kid (i := 0) rfl .here)) (.unfold (n := .conv .lvalue (.mk (.var (.local bnd)) ulongTy .lvalue default) false false []) (ty := ulongTy)
      (cat := .rvalue) (loc := default) (es := [.mk (.var (.local bnd)) ulongTy .lvalue default]) rfl),
    .exprStep (SemTestsVolatile.noConflict_le1 _ (by decide)) (.of_plug (by rfl) (.kid (i := 0) rfl (.kid (i := 0) rfl .here))) (.localVar rfl),
    .exprStep (SemTestsVolatile.noConflict_le1 _ (by decide)) (.of_plug (by rfl) (.kid (i := 0) rfl .here))
      (loadE (c := .int 8 false) (al := 8) (b := 1) (off := 0) rfl rfl
        (.ofLoad (.mk (.blk rfl rfl rfl (by decide) (aligned_of _ _ _ _ _ rfl (Nat.dvd_refl _) (Nat.dvd_zero _))) rfl
          (.int (ints := [2, 0, 0, 0, 0, 0, 0, 0]) (SemTestsVolatile.exposeInts _ [2, 0, 0, 0, 0, 0, 0, 0]) rfl)) (by simp))),
    .exprStep (SemTestsVolatile.noConflict_le1 _ (by decide)) (.of_plug (by rfl) (.kid (i := 1) rfl .here)) .intConst,
    .exprStep (SemTestsVolatile.noConflict_le1 _ (by decide)) (.of_plug (by rfl) .here) (.arith rfl (noConflict_right_nil _) rfl),
    .vlaAllocV (lv := lvA) rfl (sizeOk_of rfl rfl rfl (by decide)) (placeable _ 8 16 _ rfl hsb (by decide) (by decide) (by decide)),
    _, rfl, rfl, rfl⟩

/-- The declarations of other variably modified objects do nothing. -/
theorem vm_decl_noop (E : EnvSpec) (k : Cont) (stk : List Frame) (m : Mem) (t : QualType) :
    Step LV E log (.stmt (.vmDecl "p") k actV stk m) none (.stmt .null k actV stk m) ∧
      Step LV E log (.stmt (.vmStatic "g" t) k actV stk m) none (.stmt .null k actV stk m) :=
  ⟨.vmDeclS, .vmStaticS⟩

/-! ### Expressions -/

def ctxV : Ctx := ⟨LV, actA⟩
def sizeE : Ast.Expr := .mk (.intConst 12) ulongTy .rvalue default
def ptrE : Ast.Expr := .mk (.intConst 0) (.mk (.pointer intTy) {} none) .rvalue default
def idxE : Ast.Expr := .mk (.intConst 2) intTy .rvalue default

/-- `sizeof a` evaluates its size expression. -/
theorem vla_sizeof_unfolds (m : Mem) :
    Red ctxV (.src (.mk (.vlaSizeof vlaTy sizeE) ulongTy .rvalue default)) m
      (.op (.vlaSizeof vlaTy sizeE) ulongTy [.src sizeE]) m :=
  .vmUnfold (es := [sizeE]) rfl

/-- Its value is the size, with the size's accesses. -/
theorem vla_sizeof_value (m : Mem) (fp : Footprint) :
    Red ctxV (.op (.vlaSizeof vlaTy sizeE) ulongTy [.val (.int 12) fp]) m (.val (.int 12) fp) m :=
  .vlaSizeof

/-! #### `sizeof` reads the saved bound

`int a[n];` with `n == 3`, then `n = 1;`, then `sizeof a`
(`vla_sizeof_saved_bound`): the size expression `__vla_bound.0 * 4`
reads the bound, which still holds 3, not `n`, which holds 1, so the
value is 12 (6.7.6.2p5, 6.5.3.4p2). -/

def blkN1 : Block :=
  { size := 4, align := 4, contents := fun i => if i = 0 then .int 1 else .int 0, alive := true, addr := none,
    exposed := false, born := 0, died := none, kind := .object true, owner := .unit, ty := (LV.declTy 0 intTy) }
def blkB3 : Block :=
  { size := 8, align := 8, contents := fun i => if i = 0 then .int 3 else .int 0, alive := true, addr := none,
    exposed := false, born := 1, died := none, kind := .object true, owner := .unit, ty := (LV.declTy 0 ulongTy) }
/-- `n` holds 1; the bound holds 3. -/
def mS : Mem := { blocks := fun b => if b = 0 then some blkN1 else if b = 1 then some blkB3 else none, next := 2, clock := 2, retMasks := [], handoffViews := [], vaSlots := fun _ _ => none, ambRep := id, vaLive := fun _ _ => false }

def soE : Ast.Expr := .mk (.vlaSizeof vlaTy szE) ulongTy .rvalue default
def soOp (k : RExpr) : RExpr := .op (.vlaSizeof vlaTy szE) ulongTy [k]
def mulOp (a b : RExpr) : RExpr := .op (.arith .mul (.unsigned 64) cB fourE false) ulongTy [a, b]
def bOp (k : RExpr) : RExpr :=
  .op (.conv .lvalue (.mk (.var (.local bnd)) ulongTy .lvalue default) false false []) ulongTy [k]

theorem vla_sizeof_saved_bound (E : EnvSpec) (k : Cont) (stk : List Frame) :
    Step LV E log (.expr (.src soE) .discard k actN stk mS) none (.expr (soOp (.src szE)) .discard k actN stk mS) ∧
    Step LV E log (.expr (soOp (.src szE)) .discard k actN stk mS) none
      (.expr (soOp (mulOp (.src cB) (.src fourE))) .discard k actN stk mS) ∧
    Step LV E log (.expr (soOp (mulOp (.src cB) (.src fourE))) .discard k actN stk mS) none
      (.expr (soOp (mulOp (bOp (.src (.mk (.var (.local bnd)) ulongTy .lvalue default))) (.src fourE))) .discard k actN stk mS) ∧
    Step LV E log (.expr (soOp (mulOp (bOp (.src (.mk (.var (.local bnd)) ulongTy .lvalue default))) (.src fourE))) .discard k actN stk mS) none
      (.expr (soOp (mulOp (bOp (.loc (.blk 1 0 .whole) [])) (.src fourE))) .discard k actN stk mS) ∧
    Step LV E log (.expr (soOp (mulOp (bOp (.loc (.blk 1 0 .whole) [])) (.src fourE))) .discard k actN stk mS) none
      (.expr (soOp (mulOp (.val (.int 3) [⟨false, 1, 0, 8, false, false, false, .plain⟩]) (.src fourE))) .discard k actN stk mS) ∧
    Step LV E log (.expr (soOp (mulOp (.val (.int 3) [⟨false, 1, 0, 8, false, false, false, .plain⟩]) (.src fourE))) .discard k actN stk mS) none
      (.expr (soOp (mulOp (.val (.int 3) [⟨false, 1, 0, 8, false, false, false, .plain⟩]) (.val (.int 4) []))) .discard k actN stk mS) ∧
    Step LV E log (.expr (soOp (mulOp (.val (.int 3) [⟨false, 1, 0, 8, false, false, false, .plain⟩]) (.val (.int 4) []))) .discard k actN stk mS) none
      (.expr (soOp (.val (.int 12) [⟨false, 1, 0, 8, false, false, false, .plain⟩])) .discard k actN stk mS) ∧
    Step LV E log (.expr (soOp (.val (.int 12) [⟨false, 1, 0, 8, false, false, false, .plain⟩])) .discard k actN stk mS) none
      (.expr (.val (.int 12) [⟨false, 1, 0, 8, false, false, false, .plain⟩]) .discard k actN stk mS) :=
  ⟨.exprStep (SemTestsVolatile.noConflict_le1 _ (by decide)) (.of_plug (by rfl) .here) (.vmUnfold (es := [szE]) rfl),
    .exprStep (SemTestsVolatile.noConflict_le1 _ (by decide)) (.of_plug (by rfl) (.kid (i := 0) rfl .here))
      (.unfold (n := .arith .mul (.unsigned 64) cB fourE false) (ty := ulongTy) (cat := .rvalue) (loc := default)
        (es := [cB, fourE]) rfl),
    .exprStep (SemTestsVolatile.noConflict_le1 _ (by decide)) (.of_plug (by rfl) (.kid (i := 0) rfl (.kid (i := 0) rfl .here)))
      (.unfold (n := .conv .lvalue (.mk (.var (.local bnd)) ulongTy .lvalue default) false false []) (ty := ulongTy)
        (cat := .rvalue) (loc := default) (es := [.mk (.var (.local bnd)) ulongTy .lvalue default]) rfl),
    .exprStep (SemTestsVolatile.noConflict_le1 _ (by decide))
      (.of_plug (by rfl) (.kid (i := 0) rfl (.kid (i := 0) rfl (.kid (i := 0) rfl .here)))) (.localVar rfl),
    .exprStep (SemTestsVolatile.noConflict_le1 _ (by decide)) (.of_plug (by rfl) (.kid (i := 0) rfl (.kid (i := 0) rfl .here)))
      (loadE (c := .int 8 false) (al := 8) (b := 1) (off := 0) rfl rfl
        (.ofLoad (.mk (.blk rfl rfl rfl (by decide) (aligned_of _ _ _ _ _ rfl (Nat.dvd_refl _) (Nat.dvd_zero _))) rfl
          (.int (ints := [3, 0, 0, 0, 0, 0, 0, 0]) (SemTestsVolatile.exposeInts _ [3, 0, 0, 0, 0, 0, 0, 0]) rfl)) (by simp))),
    .exprStep (SemTestsVolatile.noConflict_le1 _ (by decide)) (.of_plug (by rfl) (.kid (i := 0) rfl (.kid (i := 1) rfl .here))) .intConst,
    .exprStep (SemTestsVolatile.noConflict_le1 _ (by decide)) (.of_plug (by rfl) (.kid (i := 0) rfl .here))
      (.arith rfl (noConflict_right_nil _) rfl),
    .exprStep (SemTestsVolatile.noConflict_le1 _ (by decide)) (.of_plug (by rfl) .here) .vlaSizeof⟩

/-- `p + i` on a pointer to `int[n]` unfolds to the pointer and the
index, unsequenced; once both are values, the element size is started
(`Red.vmStride`), so it reads the bounds after the operands have run. -/
theorem vm_ptr_add_unfolds (m : Mem) (v₁ v₂ : Val) (f₁ f₂ : Footprint) :
    Red ctxV (.src (.mk (.vmPtrAdd ptrE idxE sizeE false) intTy .rvalue default)) m
      (.op (.vmPtrAdd ptrE idxE sizeE false) intTy [.src ptrE, .src idxE]) m ∧
    Red ctxV (.op (.vmPtrAdd ptrE idxE sizeE false) intTy [.val v₁ f₁, .val v₂ f₂]) m
      (.op (.vmPtrAdd ptrE idxE sizeE false) intTy [.val v₁ f₁, .val v₂ f₂, .src sizeE]) m :=
  ⟨.vmUnfold (es := [ptrE, idxE]) rfl, .vmStride rfl⟩

/-- **A pending store of an operand stays pending past pointer arithmetic
on a pointer to a variable length array** (`Red.pendLift`,
`liftThrough`), as past `ptrAdd`: in `(*(p + (g = 1)))[0] + probe()`,
the store of `g = 1` need not precede the element size, the addition,
nor the read of the element (C17 6.5.16p3), so `probe()` may run after
the read and still see the old `g`. Once lifted, the element size is
started under the pending store (`Red.vmStride`). The same holds for
`vmPtrDiff`. -/
theorem vm_ptr_add_lifts_pend (m : Mem) (st : PendStore) (v₁ v₂ : Val) (f₁ f₂ : Footprint) :
    Red ctxV (.op (.vmPtrAdd ptrE idxE sizeE false) intTy [.val v₁ f₁, .pend st (.val v₂ f₂)]) m
      (.pend st (.op (.vmPtrAdd ptrE idxE sizeE false) intTy [.val v₁ f₁, .val v₂ f₂])) m ∧
    Red ctxV (.op (.vmPtrAdd ptrE idxE sizeE false) intTy [.val v₁ f₁, .val v₂ f₂]) m
      (.op (.vmPtrAdd ptrE idxE sizeE false) intTy [.val v₁ f₁, .val v₂ f₂, .src sizeE]) m ∧
    Red ctxV (.op (.vmPtrDiff ptrE idxE sizeE) intTy [.pend st (.val v₁ f₁), .val v₂ f₂]) m
      (.pend st (.op (.vmPtrDiff ptrE idxE sizeE) intTy [.val v₁ f₁, .val v₂ f₂])) m :=
  ⟨.pendLift (i := 1) rfl rfl, .vmStride rfl, .pendLift (i := 0) rfl rfl⟩

/-- `(g.i = 2, sizeof a)`, `a` a variable length array, unevaluated
(the shape of `SemTestsEvalOrder.rhsE`). -/
def rhsVla : Ast.Expr :=
  SemTestsCharMember.rv (.comma (SemTestsCharMember.rv (.assign SemTestsEvalOrder.gI
    (SemTestsCharMember.rv (.intConst 2) intTy)) intTy) (.mk (.vlaSizeof vlaTy sizeE) ulongTy .rvalue default)) intTy

/-- An element size with a builtin left in it (not one the frontend
gives, which reads only saved bounds): the early-read check does not
pass it, before the size is started. -/
def builtinSz : Ast.Expr := .mk (.builtin (.popcount 32) ⟨[sizeE]⟩ "" false) ulongTy .rvalue default

/-- **A compound assignment may read early past a call-free node of a
variable length array** (`Red.compoundRead`, `RExpr.earlyOk`): in
`g.c += (g.i = 2, sizeof a > 0)` the read of `g.c` may come before the
store of `g.i = 2`, so `g.c` gives 1, as in
`SemTestsEvalOrder.order_compound_early` (C17 6.5.16.2p3 only orders it
after the left operand and any call in the right one). The early-read
check passes the VLA nodes as written (`vlaSizeof`, and `vmPtrAdd` with
its element size) and once unfolded, before and after the element size
is started, and an element size with a builtin left fails it. -/
theorem compound_early_past_vla :
    Red SemTestsStructs.X (.op SemTestsEvalOrder.cN SemTestsStructs.charTy [.loc (.blk 0 0 .whole) [], .src rhsVla])
      (SemTestsCharMember.uMem 0)
      (.op SemTestsEvalOrder.cN SemTestsStructs.charTy [.loc (.blk 0 0 .whole) [], .src rhsVla,
        .val (.agg SemTestsEvalOrder.heldB) []]) (SemTestsCharMember.uMem 0) ∧
    RExpr.earlyOk true (.op (.vlaSizeof vlaTy sizeE) ulongTy [.src sizeE]) = true ∧
    exprEarlyOk true (.mk (.vmPtrAdd ptrE idxE sizeE false) intTy .rvalue default) = true ∧
    RExpr.earlyOk true (.op (.vmPtrAdd ptrE idxE sizeE false) intTy [.src ptrE, .src idxE]) = true ∧
    RExpr.earlyOk true (.op (.vmPtrDiff ptrE idxE sizeE) intTy [.val (.int 0) [], .val (.int 0) [], .src sizeE]) = true ∧
    exprEarlyOk true (.mk (.vmPtrAdd ptrE idxE builtinSz false) intTy .rvalue default) = false ∧
    RExpr.earlyOk true (.op (.vmPtrAdd ptrE idxE builtinSz false) intTy [.val (.int 0) [], .val (.int 0) []]) = false :=
  ⟨.compoundRead rfl rfl rfl rfl rfl (by rintro (⟨_, _, _, _, _, _, _, _, hp, _⟩ | ⟨_, _, _, _, _, _, _, _, _, hp, _⟩) <;> cases hp)
      (.ofLoad (SemTestsCharMember.uMem_low_byte 0 0 (by decide) (by decide)) (by simp)) rfl rfl rfl,
    rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **A held VLA compound checks its unstarted element size** (the
held branch of `RExpr.earlyOk`'s element-size check): `p += i` on a
pointer to a VLA, with `p`'s bytes held (`heldRead`, the read made early)
and its element size not yet started, is early-ok only if the element
size is: one with a builtin left fails, one of a constant passes. -/
theorem vm_compound_held_early_stride :
    RExpr.earlyOk true (.op (.vmPtrCompoundAssign ptrE idxE builtinSz false) intTy
      [.loc (.blk 0 0 .whole) [], .val (.int 1) [], .val (.agg SemTestsEvalOrder.heldB) []]) = false ∧
    RExpr.earlyOk true (.op (.vmPtrCompoundAssign ptrE idxE sizeE false) intTy
      [.loc (.blk 0 0 .whole) [], .val (.int 1) [], .val (.agg SemTestsEvalOrder.heldB) []]) = true :=
  ⟨rfl, rfl⟩

/-- `int[4][3]`. -/
def rows43Ty : QualType := .mk (.array (.mk (.array intTy (.fixed 3)) {} none) (.fixed 4)) {} none

/-- A block of 48 bytes (four rows of `int[3]`), of that type. -/
def mRows : Mem := (Mem.empty.alloc 48 16 (LV.declTy 0 rows43Ty) (.object true) .unit false).1

/-- `p + 2` with rows of 12 bytes is at offset 24, `p - 1` from offset
36 at 24. -/
theorem vm_ptr_add_scaled :
    Red ctxV (.op (.vmPtrAdd ptrE ptrE sizeE false) intTy [.val (.ptr (.blk 0 0 .whole)) [], .val (.int 2) [], .val (.int 12) []])
      mRows (.val (.ptr (.blk 0 24 .whole)) []) mRows :=
  .vmPtrAdd (noConflict_empty _ (by simp)) (by exact .blk rfl rfl rfl (by decide) (by decide) (by decide))

theorem vm_ptr_sub_scaled :
    Red ctxV (.op (.vmPtrAdd ptrE ptrE sizeE true) intTy [.val (.ptr (.blk 0 36 .whole)) [], .val (.int 1) [], .val (.int 12) []])
      mRows (.val (.ptr (.blk 0 24 .whole)) []) mRows :=
  .vmPtrAdd (noConflict_empty _ (by simp)) (by exact .blk rfl rfl rfl (by decide) (by decide) (by decide))

/-- `p + 4` with rows of 12 bytes is one past the end of the 48-byte
object: defined (C17 6.5.6p8); only its decay or an access through it is
not (`vla_rows_one_past_no_step`). -/
theorem vm_ptr_add_one_past :
    Red ctxV (.op (.vmPtrAdd ptrE ptrE sizeE false) intTy [.val (.ptr (.blk 0 0 .whole)) [], .val (.int 4) [], .val (.int 12) []])
      mRows (.val (.ptr (.blk 0 48 .whole)) []) mRows :=
  .vmPtrAdd (noConflict_empty _ (by simp)) (by exact .blk rfl rfl rfl (by decide) (by decide) (by decide))

/-- `p + 5` with rows of 12 bytes is 60 bytes into an object of 48: in the
slice, with no step, so undefined (C17 6.5.6p8). -/
theorem vm_ptr_add_oob_ub :
    RedInSlice T #[] (.op (.vmPtrAdd ptrE ptrE sizeE false) intTy
        [.val (.ptr (.blk 0 0 .whole)) [], .val (.int 5) [], .val (.int 12) []]) ∧
      ¬ ∃ r m', Red ctxV (.op (.vmPtrAdd ptrE ptrE sizeE false) intTy
        [.val (.ptr (.blk 0 0 .whole)) [], .val (.int 5) [], .val (.int 12) []]) mRows r m' := by
  refine ⟨⟨by simp [RExpr.done], trivial⟩, ?_⟩
  rintro ⟨r, m', h⟩
  cases h with
  | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
  | vmPtrAdd _ hp => cases hp with | blk hb _ _ _ _ h => cases hb; exact absurd h (by decide)

/-- A write to `i` in two operands of `p + i` (`p[i++][i++]`-like): the
operands conflict (C17 6.5p2), so the redex has no step and the
expression is undefined as soon as both are made. -/
def wI : Footprint := [{ write := true, blk := 1, off := 0, size := 4, byCall := false, repr := false, kind := .plain }]

theorem vm_ptr_add_conflict_ub (E : EnvSpec) (c : ExprCont) (k : Cont) (stk : List Frame) (m : Mem) :
    (¬ ∃ r m', Red ctxV (.op (.vmPtrAdd ptrE ptrE sizeE false) intTy
        [.val (.ptr (.blk 0 0 .whole)) wI, .val (.int 1) wI, .val (.int 12) []]) m r m') ∧
      Step LV E log (.expr (.op (.vmPtrAdd ptrE ptrE sizeE false) intTy
        [.val (.ptr (.blk 0 0 .whole)) wI, .val (.int 1) wI, .val (.int 12) []]) c k actA stk m) none .wrong := by
  have hc : Conflict wI wI := ⟨_, List.mem_singleton_self _, _, List.mem_singleton_self _,
    by unfold Touch.Same; decide, .inl rfl⟩
  refine ⟨?_, .exprConflictUB ⟨_, _, _, .hole [], _, .here, 0, 1, _, _, by decide, rfl, rfl, hc⟩⟩
  rintro ⟨r, m', h⟩
  cases h with
  | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
  | vmPtrAdd hn _ => exact hn 0 1 _ _ (by decide) rfl rfl hc

def longTy : QualType := .mk (.int .long) {} none

/-- `((int (*)[n])a)[1]`: the pointer operand saves a fresh bound (a write
of block 1, settled, as the frontend's synthesised statement expression
does) that the element size then reads. The stride is sequenced after
the operands, so the write and the read do not conflict, and the sum is
computed. -/
def wBound : Footprint := [{ write := true, blk := 1, off := 0, size := 8, settled := true, byCall := false, repr := false, kind := .plain }]
def rBound : Footprint := [{ write := false, blk := 1, off := 0, size := 8, byCall := false, repr := false, kind := .plain }]

theorem vm_ptr_add_stride_after_operand :
    Red ctxV (.op (.vmPtrAdd ptrE ptrE sizeE false) intTy [.val (.ptr (.blk 0 0 .whole)) wBound, .val (.int 1) [],
        .val (.int 12) rBound]) mRows (.val (.ptr (.blk 0 12 .whole)) (wBound ++ [] ++ rBound)) mRows ∧
      Red ctxV (.op (.vmPtrDiff ptrE ptrE sizeE) (.mk (.int .long) {} none) [.val (.ptr (.blk 0 12 .whole)) wBound, .val (.ptr (.blk 0 0 .whole)) [],
        .val (.int 12) rBound]) mRows (.val (.int 1) (wBound ++ [] ++ rBound)) mRows :=
  ⟨.vmPtrAdd (noConflict_right_nil _) (by exact .blk rfl rfl rfl (by decide) (by decide) (by decide)),
   .vmPtrDiff (o₁ := 12) (o₂ := 0) (noConflict_right_nil _) (.blk ⟨_, rfl, rfl, rfl⟩) (by decide)
     (by decide) rfl (by decide) (fun _ _ ha hb => by cases ha; cases hb; trivial)⟩

/-- The same at the level of `Step`: the stride's read of the bound that
the pointer operand wrote is not an unsequenced conflict
(`ExprConflict` leaves the stride out, `unseqKids`), so the expression
steps by `Red.vmPtrAdd`, not to `.wrong`. -/
def eStride : RExpr := .op (.vmPtrAdd ptrE ptrE sizeE false) intTy
  [.val (.ptr (.blk 0 0 .whole)) wBound, .val (.int 1) [], .val (.int 12) rBound]

theorem vm_ptr_add_stride_no_conflict : ¬ ExprConflict eStride := by
  rintro ⟨n, ty, kids, r', e', hp, hc⟩
  cases hp with
  | here =>
    obtain ⟨i, j, ki, kj, hij, hi, hj, x, hx, y, hy, -⟩ := hc
    simp only [unseqKids, vmStride, Option.isSome_some, if_true, List.take] at hi hj
    rcases i with _ | _ | i <;> rcases j with _ | _ | j <;> simp at hi hj <;> subst hi hj <;>
      simp_all [RExpr.touched]
  | kid hk hp' =>
    rename_i i _ _
    rcases i with _ | _ | _ | i <;> simp at hk <;> subst hk <;> cases hp'

theorem vm_ptr_add_stride_step (E : EnvSpec) (c : ExprCont) (k : Cont) (stk : List Frame) :
    Step LV E log (.expr eStride c k actA stk mRows) none
      (.expr (.val (.ptr (.blk 0 12 .whole)) (wBound ++ [] ++ rBound)) c k actA stk mRows) :=
  .exprStep vm_ptr_add_stride_no_conflict (.of_plug (by rfl) .here) vm_ptr_add_stride_after_operand.1

/-- `&rows[3] - &rows[1]` with rows of 12 bytes is 2. -/
theorem vm_ptr_diff_value :
    Red ctxV (.op (.vmPtrDiff ptrE ptrE sizeE) longTy [.val (.ptr (.blk 0 36 .whole)) [], .val (.ptr (.blk 0 12 .whole)) [],
      .val (.int 12) []]) mRows (.val (.int 2) []) mRows :=
  .vmPtrDiff (o₁ := 36) (o₂ := 12) (noConflict_empty _ (by simp)) (.blk ⟨_, rfl, rfl, rfl⟩) (by decide)
    (by decide) rfl (by decide)
    (fun _ _ ha hb => by cases ha; cases hb; trivial)

/-- C17 6.5.6p10's example, composed on `int a[4][n]` with `n = 3`
(block 1, rows of 12 bytes, the bound saved in block 0: `mRowsB`, the
memory of `vla_std_example_row`, which computes the store's address), on operands of `p`'s type `int (*)[n]`
(`rowPE`), with the element size evaluated (12) and the store's
address computed from `p`'s new value (12, plus 2 `int`s): `p = a; p +=
1;` advances `p` one row (`vmPtrAdd`), `(*p)[2] = 99;` stores 99 at `a[1][2]` (offset 20), and
`n = p - a;` gives 1 (`vmPtrDiff`), in the memory after the store, where
`a[1][2]` reads 99. -/
def a12E : Ast.Expr := .mk (.intConst 0) intTy .lvalue default
/-- An operand of `p`'s type `int (*)[n]`. -/
def rowPE : Ast.Expr := .mk (.intConst 0) (.mk (.pointer vlaTy) {} none) .rvalue default
/-- The memory of the example: the bound `n` saved (block 0 holding
3), and `a` in block 1, 48 bytes. -/
def mRowsB : Mem := (m0.alloc 48 16 (LV.declTy 0 rows43Ty) (.object true) .unit false).1
def mEx : Mem := match mRowsB.blocks 1 with
  | some blk => (mRowsB.commit (.blk 1 20 .whole) true).update 1 (Mem.setBytes blk 20 ((bytesOfInt 4 99).map .int))
  | none => mRowsB

theorem vla_std_example :
    Red ctxV (.op (.vmPtrAdd rowPE ptrE sizeE false) intTy [.val (.ptr (.blk 1 0 .whole)) [], .val (.int 1) [], .val (.int 12) []])
        mRowsB (.val (.ptr (.blk 1 12 .whole)) []) mRowsB ∧
      Red ctxV (.op (.assign a12E idxE) intTy [.loc (.blk 1 20 .whole) [], .val (.int 99) []]) mRowsB
        (.val (.int 99) ([] ++ [] ++ [⟨true, 1, 20, 4, false, false, lvRepr a12E, touchKind (.int 4 true) a12E⟩])) mEx ∧
      Red ctxV (.op (.vmPtrDiff rowPE rowPE sizeE) longTy [.val (.ptr (.blk 1 12 .whole)) [], .val (.ptr (.blk 1 0 .whole)) [],
        .val (.int 12) []]) mEx (.val (.int 1) []) mEx ∧
      Red ctxV (.op (.conv .lvalue a12E false false []) intTy [.loc (.blk 1 20 .whole) []]) mEx
        (.val (.int 99) ([] ++ [⟨false, 1, 20, 4, false, false, lvRepr a12E, touchKind (.int 4 true) a12E⟩])) mEx :=
  ⟨.vmPtrAdd (noConflict_empty _ (by simp)) (by exact .blk rfl rfl rfl (by decide) (by decide) (by decide)),
   .assign (f₁ := []) (f₂ := []) (c := .int 4 true) (al := 4) rfl rfl (noConflict_empty _ (by simp))
     (.mk (.blk rfl rfl rfl (by decide) (aligned_of _ _ _ _ _ rfl (by decide) (by decide))) rfl (by writable_bytes) rfl)
     (by simp [WriteClash]),
   .vmPtrDiff (o₁ := 12) (o₂ := 0) (noConflict_empty _ (by simp)) (.blk ⟨_, rfl, rfl, rfl⟩) (by decide)
     (by decide) rfl (by decide)
     (fun _ _ ha hb => by cases ha; cases hb; exact ⟨fun x y hx hy => Option.some.inj (hx.symm.trans hy), trivial⟩),
   loadE (c := .int 4 true) (al := 4) (b := 1) (off := 20) rfl rfl
     (.ofLoad (.mk (.blk rfl rfl rfl (by decide) (aligned_of _ _ _ _ _ rfl (by decide) (by decide))) rfl
       (.int (ints := [99, 0, 0, 0]) (SemTestsVolatile.exposeInts _ [99, 0, 0, 0]) rfl)) (by simp))⟩

/-- The address of `(*p)[2]` in that example, from `p`'s new value, in
the same memory (`mRowsB`): `*p` for `p`
at `a[1]` (offset 12) designates the row there, which decays at its
exact size from the saved bound (12 bytes, `vlaExact`) to a pointer to
its first element at offset 12, and `+ 2` (element size 4) gives offset
20, `a[1][2]`, where the store above writes. -/
def starP : Ast.Expr := .mk (.deref rowPE false) vlaTy .lvalue default
def elemPE : Ast.Expr := .mk (.conv .arrayDecay starP false false []) (.mk (.pointer intTy) {} none) .rvalue default

theorem vla_std_example_row :
    Red ctxV (.op (.deref rowPE false) vlaTy [.val (.ptr (.blk 1 12 .whole)) []]) mRowsB (.loc (.blk 1 12 .whole) []) mRowsB ∧
      decayExtent ctxV.L ctxV.act mRowsB starP = (12, 4) ∧
      Red ctxV (.op (.conv .arrayDecay starP false false []) (.mk (.pointer intTy) {} none) [.loc (.blk 1 12 .whole) []])
        mRowsB (.val (.ptr (.blk 1 12 .whole)) []) mRowsB ∧
      Red ctxV (.op (.ptrAdd elemPE idxE 4 false) (.mk (.pointer intTy) {} none)
          [.val (.ptr (.blk 1 12 .whole)) [], .val (.int 2) []]) mRowsB
        (.val (.ptr (.blk 1 20 .whole)) []) (mRowsB.commitAdd (.blk 1 12 .whole) ((if false then -2 else 2) * 4)) :=
  ⟨.deref, rfl,
   .arrayDecay (n := 12) (al := 4) rfl
     (.blk rfl rfl rfl (by decide) (aligned_of _ _ _ _ _ rfl (by decide) (by decide))),
   .ptrAdd (noConflict_empty _ (by simp)) (.blk rfl rfl rfl (by decide) (by decide) (by decide))⟩

/-- The example's writeback of `p += 1`: `p` (an object of type `int
(*)[n]`, block 2, after `a` in `mRowsB`) holds `a` (offset 0 of block 1);
`p + 1` is `a + 1` (offset 12, `vmPtrAdd`), the assignment stores it in
`p`, a reload of `p` reads it back whole (`Decode.ptrWhole`), and `p -
a` on the reloaded value gives 1 (`vmPtrDiff`), in the memory after the
store and the reload. -/
def pLE : Ast.Expr := .mk (.var (.local "p")) (.mk (.pointer vlaTy) {} none) .lvalue default
def pTy : QualType := .mk (.pointer vlaTy) {} none
def mRowsP : Mem := (mRowsB.alloc 8 8 (LV.declTy 0 pTy) (.object true) .unit false).1

theorem vla_std_example_writeback :
    ∃ m₁ m₂ fs, Red ctxV (.op (.vmPtrAdd rowPE ptrE sizeE false) pTy
          [.val (.ptr (.blk 1 0 .whole)) [], .val (.int 1) [], .val (.int 12) []]) mRowsP
        (.val (.ptr (.blk 1 12 .whole)) []) mRowsP ∧
      Red ctxV (.op (.assign pLE rowPE) pTy [.loc (.blk 2 0 .whole) [], .val (.ptr (.blk 1 12 .whole)) []]) mRowsP
        (.val (.ptr (.blk 1 12 .whole)) ([] ++ [] ++ [⟨true, 2, 0, 8, false, false, lvRepr pLE, touchKind .ptr pLE⟩])) m₁ ∧
      Red ctxV (.op (.conv .lvalue pLE false false []) pTy [.loc (.blk 2 0 .whole) []]) m₁ (.val (.ptr (.blk 1 12 .whole)) fs) m₂ ∧
      Red ctxV (.op (.vmPtrDiff rowPE rowPE sizeE) longTy [.val (.ptr (.blk 1 12 .whole)) [], .val (.ptr (.blk 1 0 .whole)) [],
        .val (.int 12) []]) m₂ (.val (.int 1) []) m₂ :=
  ⟨_, _, _,
   .vmPtrAdd (noConflict_empty _ (by simp)) (by exact .blk rfl rfl rfl (by decide) (by decide) (by decide)),
   .assign (f₁ := []) (f₂ := []) (c := .ptr) (al := 8) rfl rfl (noConflict_empty _ (by simp))
     (.mk (.blk rfl rfl rfl (by decide) (aligned_of _ _ _ _ _ rfl (by decide) (by decide))) rfl (by writable_bytes) rfl)
     (by simp [WriteClash]),
   loadE (c := .ptr) (al := 8) (b := 2) (off := 0) rfl rfl
     (.ofLoad (.mk (.blk rfl rfl rfl (by decide) (aligned_of _ _ _ _ _ rfl (by decide) (by decide))) rfl
       (.ptrWhole rfl)) (by simp)),
   .vmPtrDiff (o₁ := 12) (o₂ := 0) (noConflict_empty _ (by simp)) (.blk ⟨_, rfl, rfl, rfl⟩) (by decide)
     (by decide) rfl (by decide)
     (fun _ _ ha hb => by cases ha; cases hb; exact ⟨fun x y hx hy => Option.some.inj (hx.symm.trans hy), trivial⟩)⟩

/-- `&a[0] - &a[2]` with rows of 12 bytes (`int a[4][n]`, `n = 3`, the
four-row `mRows`) is
-2: the left operand minus the right, in rows (C17 6.5.6p9;
`frontend_vm_ptr_diff`). -/
theorem vm_ptr_diff_negative :
    Red ctxV (.op (.vmPtrDiff ptrE ptrE sizeE) longTy [.val (.ptr (.blk 0 0 .whole)) [], .val (.ptr (.blk 0 24 .whole)) [],
      .val (.int 12) []]) mRows (.val (.int (-2)) []) mRows :=
  .vmPtrDiff (o₁ := 0) (o₂ := 24) (noConflict_empty _ (by simp)) (.blk ⟨_, rfl, rfl, rfl⟩) (by decide)
    (by decide) rfl (by decide)
    (fun _ _ ha hb => by cases ha; cases hb; trivial)

/-- `p - a` for `Row *p` (`typedef int Row[n]`, `n = 2`, 8 bytes) and
`int (*a)[3]` (12 bytes), equal pointers into block 1: the pointee types'
evaluated sizes differ, so there is no step (C17 6.5.6p3, 6.7.6.2p6). -/
def ptrRowE : Ast.Expr := .mk (.intConst 0) (.mk (.pointer vlaTy) {} none) .rvalue default
def ptrI3E : Ast.Expr := .mk (.intConst 0) (.mk (.pointer (.mk (.array intTy (.fixed 3)) {} none)) {} none) .rvalue default
def mDiff : Mem := ((stored 2).alloc 12 16 (LV.declTy 0 (.mk (.array intTy (.fixed 3)) {} none)) (.object true) .unit false).1

theorem vm_ptr_diff_bounds_mismatch_ub :
    ¬ ∃ r m', Red ctxV (.op (.vmPtrDiff ptrRowE ptrI3E sizeE) longTy [.val (.ptr (.blk 1 0 .whole)) [],
        .val (.ptr (.blk 1 0 .whole)) [], .val (.int 8) []]) mDiff r m' := by
  rintro ⟨r, m', h⟩
  cases h with
  | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
  | vmPtrDiff _ _ _ _ _ _ hs => exact absurd ((hs _ _ rfl rfl).1 2 3 rfl rfl) (by decide)

/-- The rule on its own: `p - &a` for `int (*p)[n][4]` with `n = 3` and
`int a[2][6]`: both pointee types are 48 bytes, but their outer lengths
(3 and 2) differ, so there is no step (C17 6.7.6.2p6), even at the same
address. The frontend refuses this pair already (4 and 6 differ as
written); `vm_ptr_diff_same_size_shape_ub` has a pair it accepts. -/
def ptrN4E : Ast.Expr :=
  .mk (.intConst 0) (.mk (.pointer (.mk (.array (.mk (.array intTy (.fixed 4)) {} none) (.variable bnd)) {} none)) {} none)
    .rvalue default
def ptr26E : Ast.Expr :=
  .mk (.intConst 0) (.mk (.pointer (.mk (.array (.mk (.array intTy (.fixed 6)) {} none) (.fixed 2)) {} none)) {} none)
    .rvalue default
/-- `int[2][6]` and `int[3][4]`, both 48 bytes. -/
def a26Ty : QualType := .mk (.array (.mk (.array intTy (.fixed 6)) {} none) (.fixed 2)) {} none
def a34Ty : QualType := .mk (.array (.mk (.array intTy (.fixed 4)) {} none) (.fixed 3)) {} none
/-- The bound `n` holding 3 (block 0) and a 48-byte `a` of type `t` (block 1). -/
def mDiffOf (t : QualType) : Mem := ((stored 3).alloc 48 16 (LV.declTy 0 t) (.object true) .unit false).1
def mDiff3 : Mem := mDiffOf a26Ty

theorem vm_ptr_diff_shape_mismatch_ub :
    ¬ ∃ r m', Red ctxV (.op (.vmPtrDiff ptrN4E ptr26E sizeE) longTy [.val (.ptr (.blk 1 0 .whole)) [],
        .val (.ptr (.blk 1 0 .whole)) [], .val (.int 48) []]) mDiff3 r m' := by
  rintro ⟨r, m', h⟩
  cases h with
  | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
  | vmPtrDiff _ _ _ _ _ _ hs => exact absurd ((hs _ _ rfl rfl).1 3 2 rfl rfl) (by decide)

/-- Two more bounds, `m` (block 2) and `k` (block 3), both holding 4,
after the 48-byte object `a` (block 1, of type `t`), with `n` (block 0)
holding 3. -/
def setBound (m : Mem) (b : BlockId) (v : Int) : Mem :=
  match m.blocks b with
  | some blk => (m.commit (.blk b 0 .whole) true).update b (Mem.setBytes blk 0 ((bytesOfInt 8 v).map .int))
  | none => m
def mDOf (t : QualType) : Mem :=
  setBound (setBound (((mDiffOf t).alloc 8 8 (LV.declTy 0 ulongTy) (.object true) .unit false).1.alloc 8 8 (LV.declTy 0 ulongTy) (.object true) .unit false).1 2 4) 3 4
/-- With `int a[2][6]`, and with `int a[3][4]` (rows of 16 bytes). -/
def mD : Mem := mDOf a26Ty
def mD4 : Mem := mDOf a34Ty
def actD : Act := (actA.bind "m" 2).bind "k" 3
def ctxD : Ctx := ⟨LV, actD⟩

/-- `p - &a` for `int (*p)[n][m]` with `n = 3`, `m = 4`, and `int
a[2][6]` (which the frontend accepts, the types being compatible as
written): both pointee types are 48 bytes, but the outer lengths (3 and
2) differ, so there is no step (C17 6.7.6.2p6). -/
def ptrNME : Ast.Expr :=
  .mk (.intConst 0) (.mk (.pointer (.mk (.array (.mk (.array intTy (.variable "m")) {} none) (.variable bnd)) {} none)) {} none)
    .rvalue default

theorem vm_ptr_diff_same_size_shape_ub :
    ¬ ∃ r m', Red ctxD (.op (.vmPtrDiff ptrNME ptr26E sizeE) longTy [.val (.ptr (.blk 1 0 .whole)) [],
        .val (.ptr (.blk 1 0 .whole)) [], .val (.int 48) []]) mD r m' := by
  rintro ⟨r, m', h⟩
  cases h with
  | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
  | vmPtrDiff _ _ _ _ _ _ hs => exact absurd ((hs _ _ rfl rfl).1 3 2 rfl rfl) (by decide)

/-- `q - p` for `int (*q)[m]` and `int (*p)[k]`, distinct saved bounds
that both hold 4, 32 bytes apart in `int a[3][4]` (`mD4`): the shapes
agree, and the difference is 2 rows of 16 bytes. -/
def ptrME : Ast.Expr := .mk (.intConst 0) (.mk (.pointer (.mk (.array intTy (.variable "m")) {} none)) {} none) .rvalue default
def ptrKE : Ast.Expr := .mk (.intConst 0) (.mk (.pointer (.mk (.array intTy (.variable "k")) {} none)) {} none) .rvalue default

theorem vm_ptr_diff_equal_bounds :
    Red ctxD (.op (.vmPtrDiff ptrME ptrKE sizeE) longTy [.val (.ptr (.blk 1 32 .whole)) [], .val (.ptr (.blk 1 0 .whole)) [],
      .val (.int 16) []]) mD4 (.val (.int 2) []) mD4 :=
  .vmPtrDiff (o₁ := 32) (o₂ := 0) (noConflict_empty _ (by simp)) (.blk ⟨_, rfl, rfl, rfl⟩) (by decide)
    (by decide) rfl (by decide)
    (fun _ _ ha hb => by
      cases ha; cases hb
      refine ⟨fun x y hx hy => ?_, trivial⟩
      have h1 : lenVal ctxD.act mD4 (.variable "m") = some 4 := rfl
      have h2 : lenVal ctxD.act mD4 (.variable "k") = some 4 := rfl
      rw [h1] at hx; rw [h2] at hy; cases hx; cases hy; rfl)

/-- The lengths are compared at every depth: `int[2][n]` with `n = 3`
and `int[2][4]` agree on the outer length and differ on the inner. -/
theorem vla_shape_inner_mismatch :
    ¬ SameShape actA mDiff3 (.array (.mk (.array intTy (.variable bnd)) {} none) (.fixed 2))
      (.array (.mk (.array intTy (.fixed 4)) {} none) (.fixed 2)) :=
  fun h => absurd (h.2.1 3 4 rfl rfl) (by decide)

/-- The shape check goes on behind pointers: arrays of two pointers to
rows of `n == 3` and of 4 `int`s do not have the same shape. -/
theorem vla_shape_pointer_mismatch :
    ¬ SameShape actA mDiff3
      (.array (.mk (.pointer (.mk (.array intTy (.variable bnd)) {} none)) {} none) (.fixed 2))
      (.array (.mk (.pointer (.mk (.array intTy (.fixed 4)) {} none)) {} none) (.fixed 2)) :=
  fun h => absurd (h.2.1 3 4 rfl rfl) (by decide)

/-- And behind atomic types and function return types: arrays of two
`_Atomic` pointers to rows of `n == 3` and of 4 `int`s, and arrays of two
pointers to functions returning pointers to such rows, differ. -/
theorem vla_shape_atomic_function_mismatch :
    ¬ SameShape actA mDiff3
      (.array (.mk (.atomic (.pointer (.mk (.array intTy (.variable bnd)) {} none)) 8 8) {} none) (.fixed 2))
      (.array (.mk (.atomic (.pointer (.mk (.array intTy (.fixed 4)) {} none)) 8 8) {} none) (.fixed 2)) ∧
    ¬ SameShape actA mDiff3
      (.array (.mk (.pointer (.mk (.function (.mk (.mk (.pointer (.mk (.array intTy (.variable bnd)) {} none)) {} none) [] false true)) {} none)) {} none) (.fixed 2))
      (.array (.mk (.pointer (.mk (.function (.mk (.mk (.pointer (.mk (.array intTy (.fixed 4)) {} none)) {} none) [] false true)) {} none)) {} none) (.fixed 2)) :=
  ⟨fun h => absurd (h.2.1 3 4 rfl rfl) (by decide), fun h => absurd (h.2.1 3 4 rfl rfl) (by decide)⟩

/-- `va_arg(ap, P)` for `typedef int (*P)[n]` with `n = 2` (`mDiff`): an
argument `&row` passed as `int (*)[3]` does not agree (C17 7.16.1.1p2,
6.7.6.2p6), one passed as `int (*)[2]` does, and so does one whose type
has a `[*]` or the caller's variable length, unknown here
(`Red.vaArgReg`, `Red.vaArgOvf`). -/
theorem va_shape_vla :
    ¬ VaShape actA mDiff (.pointer vlaTy) (.pointer (.mk (.array intTy (.fixed 3)) {} none)) ∧
      VaShape actA mDiff (.pointer vlaTy) (.pointer (.mk (.array intTy (.fixed 2)) {} none)) ∧
      VaShape actA mDiff (.pointer vlaTy) (.pointer (.mk (.array intTy .unspecified) {} none)) ∧
      VaShape actA mDiff (.pointer vlaTy) (.pointer (.mk (.array intTy (.variable "m")) {} none)) :=
  ⟨fun h => absurd (h.1 2 3 rfl rfl) (by decide),
    ⟨fun x y hx hy => by
      have h1 : lenVal actA mDiff (.variable bnd) = some 2 := rfl
      rw [h1] at hx; cases hx; cases hy; rfl, trivial⟩,
    ⟨fun _ _ _ hy => (by cases hy), trivial⟩, ⟨fun _ _ _ hy => (by cases hy), trivial⟩⟩

/-- A variadic call records the argument's type with the caller's
evaluated lengths (`snapLens`, `CallStep.internalVa`): `&a` for `int
a[n]` with the bound holding 3 is recorded as `int (*)[3]`, which a
callee's `va_arg(ap, int (*)[k])` with `k == 2` does not agree with
(`va_shape_vla`); a length whose bound the caller does not know stays
variable. -/
theorem vla_snap_lens :
    snapLens actA mDiff3 (.pointer vlaTy) = .pointer (.mk (.array intTy (.fixed 3)) {} none) ∧
      snapLens actA mDiff3 (.pointer (.mk (.array intTy (.variable "m")) {} none)) =
        .pointer (.mk (.array intTy (.variable "m")) {} none) ∧
      snapLens actA mDiff3 (.pointer (.mk (.function (.mk (.mk (.pointer vlaTy) {} none) [] false true)) {} none)) =
        .pointer (.mk (.function (.mk (.mk (.pointer (.mk (.array intTy (.fixed 3)) {} none)) {} none) [] false true)) {} none) ∧
      snapLens actA mDiff3 (.pointer (.mk (.atomic (.pointer vlaTy) 8 8) {} none)) =
        .pointer (.mk (.atomic (.pointer (.mk (.array intTy (.fixed 3)) {} none)) 8 8) {} none) :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- `CallStep.internalVa` records the variadic arguments' types with the
caller's evaluated lengths (`snapLens`): the rule's layout premise is
stated here with it, so a rule that recorded the types as written would
not typecheck against this restatement (`vla_snap_lens` gives the
recorded type, `int (*)[3]` for `&a` with `int a[m]`, `m == 3`). -/
theorem internalVa_records_snapped (L : Linked) (E : EnvSpec) (log : List Event) {e c k a stk m fn args fty gen ty kids e' p vs fps b blk u sym d body a' m' bs gp fo o lay osz}
    (h0 : Plug e (.op (.call fn args fty gen) ty kids) (.hole fps.flatten) e') (h1 : valsOf kids = some (.ptr p :: vs, fps)) (h2 : NoConflict fps) (h3 : m.norm p = .blk b 0 .whole) (h4 : m.blocks b = some blk) (h5 : blk.alive) (h6 : blk.kind = .function (some u) sym) (h7 : L.funDefIn u sym = some (d, body)) (h8 : d.type.variadic = true) (h9 : (∀ c, d.type.ret.ty.nonAtomic ≠ .composite c)) (h10 : L.CompatTy u a.unit (.function d.type) (.function fty)) (h11 : ArgsOK L.target (L.CompatTy a.unit u) (!fty.prototyped && body.knr) d.type.variadic (args.toList.map (·.ty.ty))
        (body.params.toList.map (·.incoming.ty.nonAtomic)) vs) (h12 : (∀ v ∈ vs, Passable m v)) (h13 : BindParams L (Act.start u d body) m body.params.toList (vs.take body.params.size) a' m' bs) (h14 : vaFixed L.target 0 vaGpEnd 0 (body.params.toList.map (vaTy (L.enums u) ·.incoming.ty.nonAtomic)) = some (gp, fo, o)) (h15 : vaLayout L.target gp fo o
        (vaArgsOf a.unit ((args.toList.map (snapLens a m ·.ty.ty)).drop body.params.size)
          (vs.drop body.params.size)) =
        some (lay, osz)) (h16 : (∃ pl, Mem.Consistent ((m'.alloc vaRegSaveSize 16 .untyped (.object true) .unit false).1.alloc (max osz 1) 16 .untyped (.object true) .unit false).1 pl)) (h17 : L.target.vaList = .sysvX86_64) :
    CallStep L E log e c k a stk m none
        (.stmt (if hasVolParam body then volEntry body else body.body)
          (.endBlock (bs ++ [(m'.alloc vaRegSaveSize 16 .untyped (.object true) .unit false).2, ((m'.alloc vaRegSaveSize 16 .untyped (.object true) .unit false).1.alloc (max osz 1) 16 .untyped (.object true) .unit false).2]) .stop)
          { a' with va := some ⟨(m'.alloc vaRegSaveSize 16 .untyped (.object true) .unit false).2, ((m'.alloc vaRegSaveSize 16 .untyped (.object true) .unit false).1.alloc (max osz 1) 16 .untyped (.object true) .unit false).2, gp,
              fo, o⟩ }
          (.internal e' c k a :: stk)
          (((m'.alloc vaRegSaveSize 16 .untyped (.object true) .unit false).1.alloc (max osz 1) 16 .untyped (.object true) .unit false).1.vaInstall (m'.alloc vaRegSaveSize 16 .untyped (.object true) .unit false).2
            ((m'.alloc vaRegSaveSize 16 .untyped (.object true) .unit false).1.alloc (max osz 1) 16 .untyped (.object true) .unit false).2 lay)) :=
  .internalVa h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17

/-- The subtraction of a VLA pointer starts by evaluating its two
pointer operands, in that order of kids (`Red.vmUnfold`, `vmKids`), and
then its run-time stride (`Red.vmStride`). -/
theorem vm_ptr_diff_unfolds (ty : QualType) (cat : ValueCat) (loc : SrcPos) (m : Mem) (v₁ v₂ : Val)
    (f₁ f₂ : Footprint) :
    Red ctxV (.src (.mk (.vmPtrDiff ptrRowE ptrI3E sizeE) ty cat loc)) m
      (.op (.vmPtrDiff ptrRowE ptrI3E sizeE) ty [.src ptrRowE, .src ptrI3E]) m ∧
    Red ctxV (.op (.vmPtrDiff ptrRowE ptrI3E sizeE) ty [.val v₁ f₁, .val v₂ f₂]) m
      (.op (.vmPtrDiff ptrRowE ptrI3E sizeE) ty [.val v₁ f₁, .val v₂ f₂, .src sizeE]) m :=
  ⟨.vmUnfold (es := [ptrRowE, ptrI3E]) rfl, .vmStride rfl⟩

/-- Pointers 6 bytes apart do not point into elements of the same array
of rows of 12 bytes: undefined (C17 6.5.6p9). -/
theorem vm_ptr_diff_inexact_ub :
    RedInSlice T #[] (.op (.vmPtrDiff ptrE ptrE sizeE) longTy [.val (.ptr (.blk 0 18 .whole)) [], .val (.ptr (.blk 0 12 .whole)) [],
        .val (.int 12) []]) ∧
      ¬ ∃ r m', Red ctxV (.op (.vmPtrDiff ptrE ptrE sizeE) longTy [.val (.ptr (.blk 0 18 .whole)) [],
        .val (.ptr (.blk 0 12 .whole)) [], .val (.int 12) []]) mRows r m' := by
  refine ⟨⟨by simp [RExpr.done], trivial⟩, ?_⟩
  rintro ⟨r, m', h⟩
  cases h with
  | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
  | vmPtrDiff _ hs _ hd => cases hs; exact absurd hd (by decide)

/-- Equal pointers with a stride of 0 (rows of no size, a GNU extension)
have no difference: undefined (C17 6.5.6p9 divides by the size). -/
theorem vm_ptr_diff_zero_stride_ub :
    ¬ ∃ r m', Red ctxV (.op (.vmPtrDiff ptrE ptrE sizeE) longTy [.val (.ptr (.blk 0 12 .whole)) [],
        .val (.ptr (.blk 0 12 .whole)) [], .val (.int 0) []]) mRows r m' := by
  rintro ⟨r, m', h⟩
  cases h with
  | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
  | vmPtrDiff _ _ hz => exact absurd hz (by decide)

/-- The three nodes, with their operands evaluated, are redexes of the
slice: one with no step is undefined (`Step.exprUB`), not stuck. -/
theorem vm_nodes_inSlice (fp : Footprint) (v : Val) (p q : C.Ptr) (n sz : Int) (sub : Bool) (ty : QualType) :
    RedInSlice T #[] (.op (.vlaSizeof vlaTy sizeE) ty [.val v fp]) ∧
      RedInSlice T #[] (.op (.vmPtrAdd ptrE ptrE sizeE sub) ty [.val (.ptr p) fp, .val (.int n) fp, .val (.int sz) fp]) ∧
      RedInSlice T #[] (.op (.vmPtrDiff ptrE ptrE sizeE) ty [.val (.ptr p) fp, .val (.ptr q) fp, .val (.int sz) fp]) :=
  ⟨⟨by simp [RExpr.done], trivial⟩, ⟨by simp [RExpr.done], trivial⟩, ⟨by simp [RExpr.done], trivial⟩⟩

/-- An `alloca` inside a statement expression (`({ p = __builtin_alloca(8);
0; })`) adds its block to the function's outermost frame, through the
statement expression's frame: the statement expression's end frees only
its own objects (block 5), and the `alloca` block (7) lives until the
function returns (`Cont.addBase`). -/
theorem alloca_in_stmt_expr_base (c : ExprCont) :
    (Cont.stmtExpr [5] none [] (.hole []) c (.endBlock [0] .stop)).addBase 7 =
      .stmtExpr [5] none [] (.hole []) c (.endBlock [0, 7] .stop) := rfl

/-! #### A VLA type name in an expression: `vlaBoundExpr`

The frontend gives `sizeof(int[n])`, a cast to `int (*)[n]` and the
other type names of a variable length array in an expression as
`vlaBoundExpr bound size rest` (`frontend_vla_typename`): `size` is
evaluated first (`kidsOf`), its positive value is stored in the bound
(`Red.vlaBoundL`), and `rest`, sequenced after it as the right operand
of a comma is, gives the value (`Red.vlaBoundR`; `rest` is an rvalue,
lean-c-frontend `VlaBoundExprOK`). -/

/-- `sizeof` of the type (its size here a constant, `sizeE`). -/
def restE : Ast.Expr := .mk (.vlaSizeof vlaTy sizeE) ulongTy .rvalue default
def vbN : ExprNode := .vlaBoundExpr bnd sizeV restE

/-- The size is the one operand evaluated before the node; `rest` comes
after the store (C17 6.5.3.4p2: the operand of VLA type is evaluated,
with its size expression, 6.7.6.2p5). -/
theorem vla_bound_expr_kids : kidsOf vbN = some [sizeV] := rfl

/-- A positive size, 3, is stored in the bound, and `rest` is evaluated
next, after the size's accesses (settled, as a comma's left operand's):
the bound's block holds 3 (`stored`). -/
theorem vla_bound_expr_stores (fp : Footprint) :
    Red ctxV (.op vbN ulongTy [.val (.int 3) fp]) m0 (.seqd vbN ulongTy fp.settle (.src restE)) (stored 3) :=
  .vlaBoundL (lv := lvBnd) rfl rfl (by decide) rfl (by decide) rfl (bound_init 3)

/-- A size that is not positive has no step: undefined (C17 6.7.6.2p5;
`NodeInSlice`), as at a declarator (`vla_bound_zero_ub`). -/
theorem vla_bound_expr_zero_no_step (fp : Footprint) (m : Mem) :
    ¬ ∃ r m', Red ctxV (.op vbN ulongTy [.val (.int 0) fp]) m r m' := by
  rintro ⟨r, m', h⟩
  cases h with
  | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
  | vlaBoundL _ _ hn => exact absurd hn (by decide)

/-- **A size that is not positive, not representable in `size_t`, or
indeterminate is undefined**: 0 and -1 by C17 6.7.6.2p5 (a positive
value; `Red.vlaBoundL`'s `0 < n`); 2^64, positive, by the model's
restriction that the bound be representable in its `size_t` object
(`InRange`); an indeterminate value by the model's asking an integer
value. Each has no step, and the node is a redex of the slice
(`NodeInSlice`), so the step is `Step.exprUB`'s, to `.wrong`, not stuck. -/
theorem vla_bound_expr_bad_ub (E : EnvSpec) (c : ExprCont) (k : Cont) (stk : List Frame) (fp : Footprint)
    (v : Val) (hv : v = .int 0 ∨ v = .int (-1) ∨ v = .int (2 ^ 64) ∨ v = .undef) :
    Step LV E log (.expr (.op vbN ulongTy [.val v fp]) c k actA stk m0) none .wrong := by
  refine .exprUB (r' := .hole []) (e' := .hole []) .here ⟨by simp [RExpr.done], trivial⟩ ?_
  rintro ⟨r, m', h⟩
  rcases hv with rfl | rfl | rfl | rfl
  · cases h with
    | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
    | vlaBoundL _ _ hn => exact absurd hn (by decide)
  · cases h with
    | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
    | vlaBoundL _ _ hn => exact absurd hn (by decide)
  · cases h with
    | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
    | vlaBoundL h₁ h₂ hn hk hr =>
      have e : some _ = some lvBnd := h₂.symm.trans rfl
      cases e
      cases hk
      exact absurd hr (by decide)
  · cases h with
    | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)

/-- The value of `rest` is the node's, with the accesses of the size and
of `rest`. -/
theorem vla_bound_expr_value (fp fp' : Footprint) (m : Mem) :
    Red ctxV (.seqd vbN ulongTy fp (.val (.int 12) fp')) m (.val (.int 12) (fp ++ fp' ++ [])) m :=
  .vlaBoundR (.inr ⟨fun h => (by cases h), rfl⟩)

/-- `sizeof(int[i++]) + i` (C17 6.5p2: the increment, in the size
expression, and the read of `i`, the other operand, are unsequenced):
the size's write stays in the node's footprint, settled for `rest` only,
so it conflicts with the read of `i` (`ExprConflict`), and the
expression is undefined (`Step.exprConflictUB`). -/
def rI : Footprint := [{ write := false, blk := 1, off := 0, size := 4, byCall := false, repr := false, kind := .plain }]

theorem vla_bound_expr_unseq_ub (E : EnvSpec) (c : ExprCont) (k : Cont) (stk : List Frame) (m : Mem) :
    Step LV E log (.expr (.op (.arith .add (.unsigned 64) restE sizeE false) ulongTy
        [.val (.int 12) (wI.settle ++ [] ++ []), .val (.int 0) rI]) c k actA stk m) none .wrong := by
  have hc : Conflict (wI.settle ++ [] ++ []) rI := by
    simp only [Conflict, wI, rI, Footprint.settle, List.map, List.append_nil]; unfold Touch.Same; decide
  exact .exprConflictUB ⟨_, _, _, .hole [], _, .here, 0, 1, _, _, by decide, rfl, rfl, hc⟩

/-- `sizeof(int[i++]) + s`, in three cases (C17 5.1.2.3p3, 6.5p3: the
operands are unsequenced, so they interleave), not one connected trace:
with the size evaluated, its write of `i` in its footprint, the node
stores the bound (`Red.vlaBoundL`) and goes on to `rest`; a sibling that
reads nothing (here a constant) steps meanwhile, beside the node's `rest`
(`Plug` into a `seqd`'s sibling); and a sibling whose value has read `i`
(its footprint given) conflicts with the size's write, kept settled for
`rest` only (6.5p2), undefined (`Step.exprConflictUB`). -/
theorem vla_bound_expr_interleave (E : EnvSpec) (c : ExprCont) (k : Cont) (stk : List Frame) :
    Step LV E log (.expr (.op (.arith .add (.unsigned 64) restE sizeE false) ulongTy
        [.op vbN ulongTy [.val (.int 3) wI], .src sizeE]) c k actA stk m0) none
      (.expr (.op (.arith .add (.unsigned 64) restE sizeE false) ulongTy
        [.seqd vbN ulongTy wI.settle (.src restE), .src sizeE]) c k actA stk (stored 3)) ∧
    Step LV E log (.expr (.op (.arith .add (.unsigned 64) restE sizeE false) ulongTy
        [.seqd vbN ulongTy wI.settle (.src restE), .src sizeE]) c k actA stk (stored 3)) none
      (.expr (.op (.arith .add (.unsigned 64) restE sizeE false) ulongTy
        [.seqd vbN ulongTy wI.settle (.src restE), .val (.int 12) []]) c k actA stk (stored 3)) ∧
    Step LV E log (.expr (.op (.arith .add (.unsigned 64) restE sizeE false) ulongTy
        [.seqd vbN ulongTy wI.settle (.src restE), .val (.int 0) rI]) c k actA stk (stored 3)) none .wrong := by
  have hnc : ∀ (s : RExpr), s.touched = [] → ¬ ExprConflict (.op (.arith .add (.unsigned 64) restE sizeE false) ulongTy
      [.seqd vbN ulongTy wI.settle (.src restE), s]) := fun s hs =>
    SemTestsCompoundCall.noConflict_le1 _ (by simp [RExpr.touched, touchedList, hs, wI, Footprint.settle])
  refine ⟨.exprStep (SemTestsCompoundCall.noConflict_le1 _ (by simp [RExpr.touched, touchedList, wI]))
      (PlugRed.of_plug rfl (.kid (i := 0) rfl .here))
      (.vlaBoundL (lv := lvBnd) rfl rfl (by decide) rfl (by decide) rfl (bound_init 3)),
    .exprStep (hnc _ rfl) (PlugRed.of_plug rfl (.kid (i := 1) rfl .here)) .intConst, ?_⟩
  have hc : Conflict (wI.settle) rI := by
    simp only [Conflict, wI, rI, Footprint.settle, List.map]; unfold Touch.Same; decide
  exact .exprConflictUB ⟨_, _, _, .hole [], _, .here, 0, 1, _, _, by decide, rfl, rfl,
    by simpa [RExpr.touched, touchedList] using hc⟩

/-- `int[2][n]`, a row type of `int a[1][2][n]`. -/
def rowsTy : QualType := .mk (.array (.mk (.array intTy (.variable bnd)) {} none) (.fixed 2)) {} none

/-- `sizeof a[1]` for `int a[1][2][n]` (`a[1]` one past the whole
object, 24 bytes for `n = 3`): the decay of the designator, which the
frontend evaluates for the `sizeof`, asks its exact 24 bytes when the
saved bound is there (`decayExtent`, `vlaExact`; `vla_decay_ok`), and
one byte, aligned as `int`, as the fallback without one (`arrayExtent`,
this theorem). Either way one past the end has no step and is undefined
(C17 6.5.6p8, 6.5.3.4p2; `vla_rows_one_past_no_step`, on the fallback
fixture, which has no saved bound). -/
theorem vla_rows_extent : arrayExtent T default rowsTy.ty = (1, 4) := rfl

/-- Fixed rows reached through a VLA, `int a[n][2][3]`: the row type
`int[2][3]` is 24 bytes at the alignment of `int`, and `long
double[2][2]` 64 bytes at the frontend's alignment 16 (`arrayExtent`),
the sizes of one row that a decay of `a` asks when no bound is saved
(`decayExtent`; the analogous case of `int[n][2]` is
`vla_outer_rows_extent`). A decay of the row `a[i]`
itself, of no run-time length, asks no bytes, only the alignment, so a
misaligned one does not decay (6.5.3.2p4). -/
theorem fixed_rows_extent :
    arrayExtent T default (.array (.mk (.array intTy (.fixed 3)) {} none) (.fixed 2)) = (24, 4) ∧
      arrayExtent T default (.array (.mk (.array (.mk (.float .longDouble) {} none) (.fixed 2)) {} none) (.fixed 2))
        = (64, 16) := ⟨rfl, rfl⟩

/-- A variable outer length over fixed rows, `int a[n][2]`: one row of 8
bytes is the fallback a decay of `a` asks when no bound is saved, at
the alignment of `int` (a decay of the row `a[i]`, an `int[2]`, asks no
bytes, only that alignment, so a misaligned one does not decay,
6.5.3.2p4). -/
theorem vla_outer_rows_extent :
    arrayExtent T default (.array (.mk (.array intTy (.fixed 2)) {} none) (.variable bnd)) = (8, 4) := rfl

/-- Rows of `long double[2]`, `long double a[n][2]`: the slice has no
`long double` values, but the rows have the frontend's layout, 32 bytes
at alignment 16, the fallback a decay of `a` asks when no bound is
saved, so such a designator one past the object does not decay
(6.5.6p8); a decay of a row itself, of no run-time length, asks no
bytes. -/
theorem vla_ld_rows_extent :
    arrayExtent T default (.array (.mk (.array (.mk (.float .longDouble) {} none) (.fixed 2)) {} none) (.variable bnd))
      = (32, 16) := rfl

theorem vla_rows_one_past_no_step (fp : Footprint) (ty : QualType) (r : RExpr) (m' : Mem) :
    ¬ Red ctxV (.op (.conv .arrayDecay (.mk (.intConst 0) rowsTy .lvalue default) false false []) ty
        [.loc (.blk 0 48 .whole) fp]) mRows r m' := by
  intro h
  cases h with
  | defer hs => cases hs
  | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
  | arrayDecay he hr =>
    have he' : ((1 : Nat), (4 : Nat)) = _ := he
    cases he'
    cases hr with | blk hb _ _ hle _ => cases hb; exact absurd hle (by decide)

/-- `enum E { X }; enum E a[n][2];`: the slice has no enumerated values,
but the unit's enumeration table gives the rows the layout of `E`'s
compatible type (`unsigned int`), 8 bytes at alignment 4. -/
def enumE : EnumInfo where
  tag := some "E"
  compatible := .uint
  fixedUnderlying := false
  enumerators := #[("X", 0)]
  complete := true

def unitE : Program := { unitV #[] with enums := #[enumE] }

theorem vla_enum_rows_extent :
    arrayExtent T unitE (.array (.mk (.array (.mk (.enum 0) {} none) (.fixed 2)) {} none) (.variable bnd))
      = (8, 4) := rfl

/-- `int a[2]` (block 1, 8 bytes, with the bound holding 2) and `Row *p =
(Row *)(a + 1)` for `typedef int Row[n]`: the decay of `*p` asks the
whole `Row`, 8 bytes from the saved bound (`decayExtent`), and only 4
are left, so it has no step (6.3.2.1p1), though one `int` would fit. -/
def mAp : Mem := ((stored 2).alloc 8 16 (LV.declTy 0 (.mk (.array intTy (.fixed 2)) {} none)) (.object true) .unit false).1

/-- A designator of type `q` that is no member. -/
def dz (q : QualType) : Ast.Expr := .mk (.intConst 0) q .lvalue default

theorem vla_decay_exact_extent : decayExtent LV actA mAp (dz vlaTy) = (8, 4) := rfl

/-- The same `Row` designator at offset 0 of the 8-byte block 1 decays,
to a pointer to its first element at the array's address (6.3.2.1p3). -/
theorem vla_decay_ok (fp : Footprint) (ty : QualType) :
    Red ctxV (.op (.conv .arrayDecay (.mk (.intConst 0) vlaTy .lvalue default) false false []) ty
        [.loc (.blk 1 0 .whole) fp]) mAp (.val (.ptr (.blk 1 0 .whole)) fp) mAp :=
  .arrayDecay (n := 8) (al := 4) rfl
    (.blk rfl rfl rfl (by decide) (aligned_of _ _ _ _ _ rfl (by decide) (Nat.dvd_zero _)))

theorem vla_decay_short_no_step (fp : Footprint) (ty : QualType) (r : RExpr) (m' : Mem) :
    ¬ Red ctxV (.op (.conv .arrayDecay (.mk (.intConst 0) vlaTy .lvalue default) false false []) ty
        [.loc (.blk 1 4 .whole) fp]) mAp r m' := by
  intro h
  cases h with
  | defer hs => cases hs
  | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
  | arrayDecay he hr =>
    have he' : ((8 : Nat), (4 : Nat)) = _ := he
    cases he'
    cases hr with | blk hb _ _ hle _ => cases hb; exact absurd hle (by decide)

/-- `typedef char Row[n][0];` with `n = 3`: its exact size is 0, but a
decay asks one byte, so a designator one past the end of an object does
not decay (6.5.6p8). -/
def rTy : CType := .array (.mk (.array charQT (.fixed 0)) {} none) (.variable bnd)

theorem vla_decay_zero_size_one_byte : decayExtent LV actA mAp (dz (.mk rTy {} none)) = (1, 1) := rfl

/-- `Row (*p)[]` for `typedef int Row[n]` with `n = 2`: the decay of `*p`
asks one whole row, 8 bytes from the saved bound, although the outer
length is incomplete (C17 6.3.2.1p1, 6.2.5p20), as does `Row[*]`. -/
theorem vla_decay_incomplete_rows :
    decayExtent LV actA mAp (dz (.mk (.array vlaTy .incomplete) {} none)) = (8, 4) ∧
      decayExtent LV actA mAp (dz (.mk (.array vlaTy .unspecified) {} none)) = (8, 4) := ⟨rfl, rfl⟩

/-- `int[][0]` (a GNU extension): its rows have size 0, but `arrayExtent`
gives one byte, so where a decay asks it (the fallback for a type with a
run-time length, `int[n][0]` with no saved bound, `decayExtent`) a
designator one past the end of an object does not decay. A decay of
`int[][0]` itself, of no run-time length, asks no bytes. -/
theorem incomplete_zero_rows_extent :
    arrayExtent T default (.array (.mk (.array intTy (.fixed 0)) {} none) .incomplete) = (1, 4) ∧
      decayExtent LV actA mAp (dz (.mk (.array (.mk (.array intTy (.fixed 0)) {} none) .incomplete) {} none))
        = (0, 4) := ⟨rfl, rfl⟩

/-- `int data[][3]`, the flexible array member of a structure (block 0),
asks no size at its decay (C17 6.7.2.1p18: it behaves as if it had one
element even when no row fits), and nor does `*p` of the same type for
`int (*p)[][3]`, which may designate the member too: a decay of an array
type with no run-time length asks no bytes (`decayExtent`, #783). -/
def flexTy : QualType := .mk (.array (.mk (.array intTy (.fixed 3)) {} none) .incomplete) {} none

theorem flex_member_decay_extent :
    decayExtent LV actA mAp (.mk (.member (dz (.mk (.composite 0) {} none)) 0 2) flexTy .lvalue default) = (0, 4) ∧
      decayExtent LV actA mAp (dz flexTy) = (0, 4) := ⟨rfl, rfl⟩

/-- `*(&s.data)` for the flexible array member `s.data` designates the
member (C17 6.5.3.2p3), and asks no size either, and nor do `*&*&s.data`
and `*q` for any other pointer `q` of that type. -/
def flexM : Ast.Expr := .mk (.member (dz (.mk (.composite 0) {} none)) 0 2) flexTy .lvalue default
def flexPtrTy : QualType := .mk (.pointer flexTy) {} none
def derefAddrOf (x : Ast.Expr) : Ast.Expr :=
  .mk (.deref (.mk (.addrOf x) flexPtrTy .rvalue default) false) flexTy .lvalue default

theorem flex_member_decay_deref_addr :
    decayExtent LV actA mAp (derefAddrOf flexM) = (0, 4) ∧
      decayExtent LV actA mAp (derefAddrOf (derefAddrOf flexM)) = (0, 4) ∧
      decayExtent LV actA mAp (.mk (.deref (dz flexPtrTy) false) flexTy .lvalue default) = (0, 4) :=
  ⟨rfl, rfl, rfl⟩

/-- `*((void)0, &s.data)` designates the flexible member too (the address
as a comma expression's value), and so does `*((void)0, ((void)0,
&s.data))`: their decays ask no size, nor does `*((void)0, q)` for a
pointer `q` of that type. -/
def commaFlex (p : Ast.Expr) : Ast.Expr :=
  .mk (.deref (.mk (.comma (.mk (.intConst 0) (.mk .void {} none) .rvalue default) p) flexPtrTy .rvalue default)
    false) flexTy .lvalue default

theorem flex_member_decay_comma_addr :
    decayExtent LV actA mAp (commaFlex (.mk (.addrOf flexM) flexPtrTy .rvalue default)) = (0, 4) ∧
      decayExtent LV actA mAp (commaFlex (.mk (.comma (.mk (.intConst 0) (.mk .void {} none) .rvalue default)
        (.mk (.addrOf flexM) flexPtrTy .rvalue default)) flexPtrTy .rvalue default)) = (0, 4) ∧
      decayExtent LV actA mAp (commaFlex (dz flexPtrTy)) = (0, 4) := ⟨rfl, rfl, rfl⟩

/-- `*(flag ? &s.data : &s.data)` designates the flexible member as well
(C17 6.5.15p4 gives the address, 6.5.3.2p3 forms it and p4 the
designator), and its decay asks no size. -/
def condFlex : Ast.Expr :=
  .mk (.deref (.mk (.cond (dz intTy) (.mk (.addrOf flexM) flexPtrTy .rvalue default)
    (.mk (.addrOf flexM) flexPtrTy .rvalue default)) flexPtrTy .rvalue default) false) flexTy .lvalue default

theorem flex_member_decay_cond_addr : decayExtent LV actA mAp condFlex = (0, 4) := rfl

/-- A pointer to a VLA type, or to an array with VLA rows, asks the
alignment of the innermost element at a conversion (6.3.2.3p7), which
needs no run-time length (`rowAlign`), in the frontend's layout for
`long double` (16). -/
theorem vm_ptr_align : ptrAlign T default vlaTy = 4 ∧ ptrAlign T default rowsTy = 4 ∧ ptrAlign T default ldTy = 16 ∧
    ptrAlign T default (.mk (.array (.mk ldTy.ty {} none) (.fixed 2)) {} none) = 16 := ⟨rfl, rfl, rfl, rfl⟩

/-- `typedef int Elem[8] __attribute__((aligned(32))); typedef Elem
Row[n];` (a GCC extension): the frontend keeps the alignment on `Elem`
(`Quals.align`), and a conversion to `Row *` asks it, as does a decay of
a `Row` designator (with the bound holding 2: 64 bytes at alignment 32);
an `aligned` typedef of the VLA type itself asks its own, as does one of
a fixed array type (`typedef int A[4] __attribute__((aligned(32)))`,
`*p` for `A *p`). -/
def elemA : QualType := .mk (.array intTy (.fixed 8)) { align := 32 } none
def alRowTy : QualType := .mk (.array elemA (.variable bnd)) {} none

theorem vm_ptr_align_typedef :
    ptrAlign T default alRowTy = 32 ∧ ptrAlign T default (.mk vlaTy.ty { align := 32 } none) = 32 ∧
      arrayExtent T default alRowTy.ty = (32, 32) ∧
      arrayExtent T default (.array (.mk (.array elemA (.fixed 2)) {} none) (.variable bnd)) = (64, 32) ∧
      decayExtent LV actA mAp (dz alRowTy) = (64, 32) ∧
      decayExtent LV actA mAp (dz (.mk vlaTy.ty { align := 32 } none)) = (8, 32) ∧
      decayExtent LV actA mAp (dz (.mk (.array intTy (.fixed 4)) { align := 32 } none)) = (0, 32) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **Packed members are refused** (docs/C-SEMANTICS.md, *Variable
length arrays and `alloca`*, packed members): a member's decay asks its
type's natural alignment, whatever the structure's layout. With `struct
__attribute__((packed)) P { char c; int a[1]; R r[1]; }` for `typedef
char R[32] __attribute__((aligned(32)))`, GCC places `a` at offset 1
(alignment 1) and `r` at 5, but `s.a` asks `int`'s 4 and `s.r` asks
`R`'s kept 32, and the row `s.r[0]` (`*` of the member's decay) asks 32
too: these decays are undefined here, where GCC reads them, a refusal
of packed layouts, not a model of them; the intake refuses packed
structures (`slice.type`) and VLAs. -/
def rowR : QualType := .mk (.array charQT (.fixed 32)) { align := 32 } none
def rowsR : QualType := .mk (.array rowR (.fixed 1)) {} none
def packedComp : Composite :=
  { tag := none, isUnion := false, size := 37, align := 1, complete := true,
    hasFlexibleArray := false, packed := true,
    members := #[{ name := some "c", type := charQT, offset := 0, align := 1 },
      { name := some "a", type := .mk (.array intTy (.fixed 1)) {} none, offset := 1, align := 1 },
      { name := some "r", type := rowsR, offset := 5, align := 1 }] }
def LVp : Linked := { target := T, profile := fun _ => VerifiedCC.C.Profile.base, units := [{ unitV #[] with composites := #[packedComp] }] }
def rowPtrR : QualType := .mk (.pointer rowR) {} none
def sR : Ast.Expr := .mk (.member (dz (.mk (.composite 0) {} none)) 0 2) rowsR .lvalue default
def sR0 : Ast.Expr :=
  .mk (.deref (.mk (.conv .arrayDecay sR false false []) rowPtrR .rvalue default) true) rowR .lvalue default

theorem packed_member_decay_natural :
    decayExtent LVp actA mAp (.mk (.member (dz (.mk (.composite 0) {} none)) 0 1)
      (.mk (.array intTy (.fixed 1)) {} none) .lvalue default) = (0, 4) ∧
    decayExtent LVp actA mAp sR = (0, 32) ∧
    decayExtent LVp actA mAp sR0 = (0, 32) := ⟨rfl, rfl, rfl⟩

/-- `(Row *)(b + 1)` for `typedef int Row[n]` and a character pointer `b`
to an object aligned to 16 is undefined at the conversion (6.3.2.3p7). -/
theorem vm_ptr_conv_misaligned_ub (m' : Mem) (v : Val) :
    ¬ Conv T default mRows .pointerToPointer (.pointer charQT) (.pointer vlaTy) (.ptr (.blk 0 1 .whole)) m' v := by
  intro h
  cases h with
  | toBoolEnum hk hs hd => first | cases hd | (rcases hs with h | h <;> cases h) | (rcases hk with h | h <;> cases h)
  | ptrToPtr hdst hal =>
    cases hdst
    rcases hal with hv | hv | hal
    · cases hv
    · exact absurd hv (by decide)
    have := hal _ (placement_spread _ rfl
      (spread_alloc _ 48 16 _ (fun _ _ h => by cases h) (by decide) (by decide) (by decide)))
    exact absurd this (by decide)
  | fltToInt _ hsrc => cases hsrc
  | fltToFlt _ hsrc => cases hsrc
  | fltToWide _ hsrc => cases hsrc
  | fltToCplx _ hsrc | cplxToCplx _ hsrc | cplxToFlt _ hsrc | cplxToInt _ hsrc | cplxToWide _ hsrc => cases hsrc

/-! ### A discarded `sizeof *p`: the evaluated operand (lean-c-frontend #219)

Since lean-c-frontend #219's fix (in the effective pin since #749,
cd0ea7c50), the frontend evaluates the operand of `sizeof *p` for a
named pointer `p` to a variable length array (C17 6.5.3.4p2): the
statement `sizeof *p;` is `(void)(*p decayed), vlaSizeof`
(`SemTestsVlaFrontend.frontend_sizeof_deref_evaluates`). Its evaluation
has two stages after the read of `p`: `Red.deref` turns `p`'s value into
a runtime location (any pointer value, a null one included, gives one),
and `Red.arrayDecay` then asks `Mem.Resolve` for the row's exact extent
from the saved bound (`decayExtent`) at that location, which succeeds
only where the location designates a live object with the whole row,
aligned, inside it.

`vla_sizeof_deref_from_load` runs the whole statement from the load of
`p`, carrying the read's footprint through the comma to the value. The
other fixtures start at `Red.deref`, with `p`'s value `q` and a
footprint `fp` of at most one access (the read's), with the bound
holding 3 (`m0`) and the size expression of the `int` row a constant
(`sizeE`, 12; `vla_sizeof_saved_bound` reads the bound):

* `p` read successfully, holding the address of a live 12-byte `int a[n]`
  (`n = 3`), whose row lies whole and aligned in the block: the
  statement gives the size and completes (`vla_sizeof_deref_live`);
* a null `p`, a dangling `p`, or one past the whole allocation
  (`vla_sizeof_deref_null_ub`, `vla_sizeof_deref_dangling_ub`,
  `vla_sizeof_deref_one_past_ub`): the decay has no step at the
  location, and since array decay is in `NodeInSlice`, `Step.exprUB`
  takes the statement to `.wrong` (C17 6.5.3.2p4, 6.5.6p8; C17 requires
  no result of those executions);
* a pointer one past an inner array, `int a[2][2][n]; int (*p)[n] =
  a[0] + 2;`, whose row lies whole and aligned inside the block: under
  today's block-based rule the decay resolves and the statement
  completes (`vla_sizeof_deref_inner_one_past`), a control, although C17
  6.5.6p8 forbids the evaluated indirection (6.5.3.4p2);
* a three-byte row over live two-byte backing, `char a[2]; char
  (*p)[n] = (void *)&a;` with `n = 3` (docs/design/VLA.md section 3.4;
  the size expression the saved bound times 1): the decay asks the whole
  three bytes, so the statement reaches `.wrong`
  (`vla_sizeof_deref_short_ub`), where, on the reading of
  docs/C-SEMANTICS.md `c17-1084-2`, C17 computes the size from the type
  (6.3.2.1p3, 6.5.3.4p2);
* the null designator `sizeof *(0 ? p : 0)`, which the frontend still
  erases to a bare `vlaSizeof`
  (`SemTestsVlaFrontend.frontend_sizeof_null_cond_elided`), gives the
  size (`vla_sizeof_null_cond_elided`, on the constant-size fixture):
  more defined than C17, which evaluates the operand (6.5.3.4p2) and
  makes the null dereference undefined (6.5.3.2p4). -/

def voidQT : QualType := .mk .void {} none
def ptrTo (t : QualType) : QualType := .mk (.pointer t) {} none

/-- The object `p`, of type `rt *`. -/
def pVar (rt : QualType) : Ast.Expr := .mk (.var (.local "p")) (ptrTo rt) .lvalue default
/-- The read of `p`. -/
def pRd (rt : QualType) : Ast.Expr := .mk (.conv .lvalue (pVar rt) false false []) (ptrTo rt) .rvalue default
/-- `*p`, of the row type `rt`. -/
def sdStar (rt : QualType) : Ast.Expr := .mk (.deref (pRd rt) false) rt .lvalue default
/-- The decay of `*p`, to a pointer to its element `el`. -/
def decN (rt : QualType) : ExprNode := .conv .arrayDecay (sdStar rt) false false []
def decE (rt el : QualType) : Ast.Expr := .mk (decN rt) (ptrTo el) .rvalue default
def voidN (rt el : QualType) : ExprNode := .conv .toVoid (decE rt el) false false []
def voidE (rt el : QualType) : Ast.Expr := .mk (voidN rt el) voidQT .rvalue default
def szOf (rt : QualType) (sz : Ast.Expr) : Ast.Expr := .mk (.vlaSizeof rt sz) ulongTy .rvalue default
/-- `sizeof *p` as the pinned frontend lowers it. -/
def commaN (rt el : QualType) (sz : Ast.Expr) : ExprNode := .comma (voidE rt el) (szOf rt sz)

/-- The statement's expression at the load of `p`, at `p`'s location `l`. -/
def atLoad (rt el : QualType) (sz : Ast.Expr) (l : C.Ptr) : RExpr :=
  .op (commaN rt el sz) ulongTy [.op (voidN rt el) voidQT [.op (decN rt) (ptrTo el)
    [.op (.deref (pRd rt) false) rt [.op (.conv .lvalue (pVar rt) false false []) (ptrTo rt) [.loc l []]]]]]
/-- At `Red.deref`: `p`'s value `q`, with the read's footprint `fp`. -/
def atDeref (rt el : QualType) (sz : Ast.Expr) (q : C.Ptr) (fp : Footprint) : RExpr :=
  .op (commaN rt el sz) ulongTy [.op (voidN rt el) voidQT [.op (decN rt) (ptrTo el)
    [.op (.deref (pRd rt) false) rt [.val (.ptr q) fp]]]]
/-- At `Red.arrayDecay`: the runtime location `q` that `Red.deref` gave. -/
def atDecay (rt el : QualType) (sz : Ast.Expr) (q : C.Ptr) (fp : Footprint) : RExpr :=
  .op (commaN rt el sz) ulongTy [.op (voidN rt el) voidQT [.op (decN rt) (ptrTo el) [.loc q fp]]]
/-- After a decay that resolved. -/
def atDecayed (rt el : QualType) (sz : Ast.Expr) (q : C.Ptr) (fp : Footprint) : RExpr :=
  .op (commaN rt el sz) ulongTy [.op (voidN rt el) voidQT [.val (.ptr q) fp]]

/-- `Red.deref` turns any pointer value into a runtime location: the
check is the decay's. -/
theorem sizeof_deref_step (E : EnvSpec) (k : Cont) (stk : List Frame) (m : Mem) (rt el : QualType)
    (sz : Ast.Expr) (q : C.Ptr) (fp : Footprint) (hfp : fp.length ≤ 1) :
    Step LV E log (.expr (atDeref rt el sz q fp) .discard k actA stk m) none
      (.expr (atDecay rt el sz q fp) .discard k actA stk m) :=
  .exprStep (SemTestsVolatile.noConflict_le1 _ (by simpa [atDeref, RExpr.touched, touchedList] using hfp))
    (.of_plug rfl (.kid (i := 0) rfl (.kid (i := 0) rfl (.kid (i := 0) rfl .here)))) .deref

/-- After a decay that resolves, the rest of the statement: the decayed
pointer is discarded (`Conv.toVoid`), the comma's right operand gives the
size (12), with the footprint of `p`'s read settled before it, and the
statement completes (`Step.discardV`). -/
def TailOk (E : EnvSpec) (k : Cont) (stk : List Frame) (m : Mem) (q : C.Ptr) (fp : Footprint) : Prop :=
    Step LV E log (.expr (atDecayed vlaTy intTy sizeE q fp) .discard k actA stk m) none
      (.expr (.op (commaN vlaTy intTy sizeE) ulongTy [.val .void fp]) .discard k actA stk m) ∧
    Step LV E log (.expr (.op (commaN vlaTy intTy sizeE) ulongTy [.val .void fp]) .discard k actA stk m) none
      (.expr (.seqd (commaN vlaTy intTy sizeE) ulongTy fp.settle (.src (szOf vlaTy sizeE))) .discard k actA stk m) ∧
    Step LV E log (.expr (.seqd (commaN vlaTy intTy sizeE) ulongTy fp.settle (.src (szOf vlaTy sizeE))) .discard
        k actA stk m) none (.expr (.seqd (commaN vlaTy intTy sizeE) ulongTy fp.settle
        (.op (.vlaSizeof vlaTy sizeE) ulongTy [.src sizeE])) .discard k actA stk m) ∧
    Step LV E log (.expr (.seqd (commaN vlaTy intTy sizeE) ulongTy fp.settle
        (.op (.vlaSizeof vlaTy sizeE) ulongTy [.src sizeE])) .discard k actA stk m) none
      (.expr (.seqd (commaN vlaTy intTy sizeE) ulongTy fp.settle
        (.op (.vlaSizeof vlaTy sizeE) ulongTy [.val (.int 12) []])) .discard k actA stk m) ∧
    Step LV E log (.expr (.seqd (commaN vlaTy intTy sizeE) ulongTy fp.settle
        (.op (.vlaSizeof vlaTy sizeE) ulongTy [.val (.int 12) []])) .discard k actA stk m) none
      (.expr (.seqd (commaN vlaTy intTy sizeE) ulongTy fp.settle (.val (.int 12) [])) .discard k actA stk m) ∧
    Step LV E log (.expr (.seqd (commaN vlaTy intTy sizeE) ulongTy fp.settle (.val (.int 12) [])) .discard
        k actA stk m) none (.expr (.val (.int 12) (fp.settle ++ [] ++ [])) .discard k actA stk m) ∧
    Step LV E log (.expr (.val (.int 12) (fp.settle ++ [] ++ [])) .discard k actA stk m) none
      (.stmt .null k actA stk m)

theorem sizeof_deref_tail (E : EnvSpec) (k : Cont) (stk : List Frame) (m : Mem) (q : C.Ptr)
    (fp : Footprint) (hfp : fp.length ≤ 1) : TailOk log E k stk m q fp :=
  ⟨.exprStep (SemTestsVolatile.noConflict_le1 _ (by simpa [atDecayed, RExpr.touched, touchedList] using hfp))
      (.of_plug rfl (.kid (i := 0) rfl .here)) (.conv .toVoid),
    .exprStep (SemTestsVolatile.noConflict_le1 _ (by simpa [RExpr.touched, touchedList] using hfp))
      (.of_plug rfl .here) (.commaL (fp := fp) rfl),
    .exprStep (SemTestsVolatile.noConflict_le1 _ (by simpa [RExpr.touched, Footprint.settle] using hfp))
      (.of_plug rfl (.seqd .here)) (.vmUnfold (es := [sizeE]) rfl),
    .exprStep (SemTestsVolatile.noConflict_le1 _ (by simpa [RExpr.touched, touchedList, Footprint.settle] using hfp))
      (.of_plug rfl (.seqd (.kid (i := 0) rfl .here))) .intConst,
    .exprStep (SemTestsVolatile.noConflict_le1 _ (by simpa [RExpr.touched, touchedList, Footprint.settle] using hfp))
      (.of_plug rfl (.seqd .here)) .vlaSizeof,
    .exprStep (SemTestsVolatile.noConflict_le1 _ (by simpa [RExpr.touched, Footprint.settle] using hfp))
      (.of_plug rfl .here) (.valR (.inr ⟨_, _, rfl⟩) (.inr ⟨fun h => (by cases h), rfl⟩)),
    .discardV⟩

/-- **A live `p`**: `int a[n]; int (*p)[n] = &a; sizeof *p;` with `n =
3` (`m1`, `a` in block 1, 12 bytes): `p` read successfully (`fp`), the
location of `*p` is `a`'s, whose 12 bytes lie whole and aligned in the
live block (`decayExtent`, `vlaExact`), so `*p` decays and the statement
completes with the size 12 (`sizeof_deref_tail`). -/
theorem vla_sizeof_deref_live (E : EnvSpec) (k : Cont) (stk : List Frame) (fp : Footprint) (hfp : fp.length ≤ 1) :
    Step LV E log (.expr (atDeref vlaTy intTy sizeE (.blk 1 0 .whole) fp) .discard k actA stk m1) none
      (.expr (atDecay vlaTy intTy sizeE (.blk 1 0 .whole) fp) .discard k actA stk m1) ∧
    Step LV E log (.expr (atDecay vlaTy intTy sizeE (.blk 1 0 .whole) fp) .discard k actA stk m1) none
      (.expr (atDecayed vlaTy intTy sizeE (.blk 1 0 .whole) fp) .discard k actA stk m1) ∧
    TailOk log E k stk m1 (.blk 1 0 .whole) fp :=
  ⟨(sizeof_deref_step (hfp := hfp) ..), .exprStep
    (SemTestsVolatile.noConflict_le1 _ (by simpa [atDecay, RExpr.touched, touchedList] using hfp))
    (.of_plug rfl (.kid (i := 0) rfl (.kid (i := 0) rfl .here)))
    (.arrayDecay (n := 12) (al := 4) rfl
      (.blk rfl rfl rfl (by decide) (aligned_of _ _ _ _ _ rfl (by decide) (Nat.dvd_zero _)))),
    (sizeof_deref_tail (hfp := hfp) ..)⟩

/-- `m1` with `p` (block 2, 8 bytes, of type `int (*)[n]`). -/
def mPv : Mem := (m1.alloc 8 8 (LV.declTy 0 (ptrTo vlaTy)) (.object true) .unit false).1
/-- The footprint of the read of `p`. -/
def rdP : Footprint := [] ++ [⟨false, 2, 0, 8, false, false, lvRepr (pVar vlaTy), touchKind .ptr (pVar vlaTy)⟩]

/-- **The statement from the load of `p`**: after `p = &a;` (the store
into block 2, memory `m₁`), the read of `p` (`Decode.ptrWhole`) gives
`a`'s address with the read's footprint `rdP`; `*p` designates the
location there, it decays, and the read's footprint is carried through
the decay and the `(void)` conversion to the comma, settled before the
size, and into the statement's value (`TailOk` at `rdP`). -/
theorem vla_sizeof_deref_from_load (E : EnvSpec) (k : Cont) (stk : List Frame) :
    ∃ m₁ m₂, Red ctxV (.op (.assign (pVar vlaTy) (pRd vlaTy)) (ptrTo vlaTy)
          [.loc (.blk 2 0 .whole) [], .val (.ptr (.blk 1 0 .whole)) []]) mPv
        (.val (.ptr (.blk 1 0 .whole)) ([] ++ [] ++ [⟨true, 2, 0, 8, false, false, lvRepr (pVar vlaTy),
          touchKind .ptr (pVar vlaTy)⟩])) m₁ ∧
      Step LV E log (.expr (atLoad vlaTy intTy sizeE (.blk 2 0 .whole)) .discard k actA stk m₁) none
        (.expr (atDeref vlaTy intTy sizeE (.blk 1 0 .whole) rdP) .discard k actA stk m₂) ∧
      Step LV E log (.expr (atDeref vlaTy intTy sizeE (.blk 1 0 .whole) rdP) .discard k actA stk m₂) none
        (.expr (atDecay vlaTy intTy sizeE (.blk 1 0 .whole) rdP) .discard k actA stk m₂) ∧
      Step LV E log (.expr (atDecay vlaTy intTy sizeE (.blk 1 0 .whole) rdP) .discard k actA stk m₂) none
        (.expr (atDecayed vlaTy intTy sizeE (.blk 1 0 .whole) rdP) .discard k actA stk m₂) ∧
      TailOk log E k stk m₂ (.blk 1 0 .whole) rdP :=
  ⟨_, _,
   .assign (f₁ := []) (f₂ := []) (c := .ptr) (al := 8) rfl rfl (noConflict_empty _ (by simp))
     (.mk (.blk rfl rfl rfl (by decide) (aligned_of _ _ _ _ _ rfl (by decide) (by decide))) rfl (by writable_bytes) rfl)
     (by simp [WriteClash]),
   .exprStep (SemTestsVolatile.noConflict_le1 _ (by simp [atLoad, RExpr.touched, touchedList]))
     (.of_plug rfl (.kid (i := 0) rfl (.kid (i := 0) rfl (.kid (i := 0) rfl (.kid (i := 0) rfl .here)))))
     (loadE (c := .ptr) (al := 8) (b := 2) (off := 0) rfl rfl
       (.ofLoad (.mk (.blk rfl rfl rfl (by decide) (aligned_of _ _ _ _ _ rfl (by decide) (by decide))) rfl
         (.ptrWhole rfl)) (by simp))),
   (sizeof_deref_step (hfp := by simp [rdP]) ..),
   .exprStep (SemTestsVolatile.noConflict_le1 _ (by simp [atDecay, rdP, RExpr.touched, touchedList]))
     (.of_plug rfl (.kid (i := 0) rfl (.kid (i := 0) rfl .here)))
     (.arrayDecay (n := 12) (al := 4) rfl
       (.blk rfl rfl rfl (by decide) (aligned_of _ _ _ _ _ rfl (by decide) (Nat.dvd_zero _)))),
   (sizeof_deref_tail (hfp := by simp [rdP]) ..)⟩

/-- The decay of `*p` at the location `q` in `m` with no step reaches
`.wrong`: `Step.exprUB`, the decay being a redex of the slice
(`NodeInSlice`). -/
theorem sizeof_decay_ub (E : EnvSpec) (k : Cont) (stk : List Frame) (m : Mem) (rt el : QualType) (sz : Ast.Expr)
    (q : C.Ptr) (fp : Footprint) (h : ¬ ∃ r m', Red ctxV (.op (decN rt) (ptrTo el) [.loc q fp]) m r m') :
    Step LV E log (.expr (atDecay rt el sz q fp) .discard k actA stk m) none .wrong :=
  .exprUB (r' := .hole []) (.kid (i := 0) rfl (.kid (i := 0) rfl .here))
    ⟨by simp [RExpr.done], trivial⟩ h

/-- **A null `p`** (`int (*p)[n] = 0; sizeof *p;`): `Red.deref` gives
the runtime location of the null pointer, which designates no object
(`sizeof_deref_step`), and its decay has no step, since `Mem.Resolve`
has no rule for a pointer of empty provenance: the statement reaches
`.wrong` (C17 6.5.3.4p2, 6.5.3.2p4). Before #219's fix the frontend read
no non-volatile `p` and this statement gave the size. -/
theorem vla_sizeof_deref_null_ub (E : EnvSpec) (k : Cont) (stk : List Frame) (fp : Footprint)
    (hfp : fp.length ≤ 1) :
    Step LV E log (.expr (atDeref vlaTy intTy sizeE (.addr 0) fp) .discard k actA stk m1) none
      (.expr (atDecay vlaTy intTy sizeE (.addr 0) fp) .discard k actA stk m1) ∧
    Step LV E log (.expr (atDecay vlaTy intTy sizeE (.addr 0) fp) .discard k actA stk m1) none .wrong := by
  refine ⟨(sizeof_deref_step (hfp := hfp) ..), sizeof_decay_ub log E k stk _ _ _ _ _ _ ?_⟩
  rintro ⟨r, m', h⟩
  cases h with
  | defer hs => cases hs
  | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
  | arrayDecay _ hr => cases hr

/-- `{ int a[n]; p = &a; } sizeof *p;`: `a`'s block 1 is dead. -/
def m1Dead : Mem := m1.freeAll [1]

/-- **A dangling `p`**, its pointer value read successfully: the decay
has no step, `a`'s block being dead (C17 6.2.4p2, 6.5.3.2p4), and the
statement reaches `.wrong`. -/
theorem vla_sizeof_deref_dangling_ub (E : EnvSpec) (k : Cont) (stk : List Frame) (fp : Footprint)
    (hfp : fp.length ≤ 1) :
    Step LV E log (.expr (atDeref vlaTy intTy sizeE (.blk 1 0 .whole) fp) .discard k actA stk m1Dead) none
      (.expr (atDecay vlaTy intTy sizeE (.blk 1 0 .whole) fp) .discard k actA stk m1Dead) ∧
    Step LV E log (.expr (atDecay vlaTy intTy sizeE (.blk 1 0 .whole) fp) .discard k actA stk m1Dead) none .wrong := by
  refine ⟨(sizeof_deref_step (hfp := hfp) ..), sizeof_decay_ub log E k stk _ _ _ _ _ _ ?_⟩
  rintro ⟨r, m', h⟩
  cases h with
  | defer hs => cases hs
  | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
  | arrayDecay _ hr =>
    cases hr with | blk hb ha _ _ _ => cases hb; exact absurd ha (by decide)

/-- **`p` one past the whole allocation** (`int (*p)[n] = &a + 1;`, at
offset 12 of the 12-byte `a`): the decay asks 12 bytes there and has no
step (C17 6.5.6p8), so the statement reaches `.wrong`. -/
theorem vla_sizeof_deref_one_past_ub (E : EnvSpec) (k : Cont) (stk : List Frame) (fp : Footprint)
    (hfp : fp.length ≤ 1) :
    Step LV E log (.expr (atDeref vlaTy intTy sizeE (.blk 1 12 .whole) fp) .discard k actA stk m1) none
      (.expr (atDecay vlaTy intTy sizeE (.blk 1 12 .whole) fp) .discard k actA stk m1) ∧
    Step LV E log (.expr (atDecay vlaTy intTy sizeE (.blk 1 12 .whole) fp) .discard k actA stk m1) none .wrong := by
  refine ⟨(sizeof_deref_step (hfp := hfp) ..), sizeof_decay_ub log E k stk _ _ _ _ _ _ ?_⟩
  rintro ⟨r, m', h⟩
  cases h with
  | defer hs => cases hs
  | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
  | arrayDecay he hr =>
    have he' : ((12 : Nat), (4 : Nat)) = _ := he
    cases he'
    cases hr with | blk hb _ _ hle _ => cases hb; exact absurd hle (by decide)

/-- `int a[2][2][n]` with `n = 3`: block 1, 48 bytes. -/
def mInner : Mem :=
  (m0.alloc 48 16 (LV.declTy 0 (.mk (.array (.mk (.array (.mk (.array intTy (.fixed 3)) {} none) (.fixed 2)) {} none)
    (.fixed 2)) {} none)) (.object true) .unit false).1

/-- **The control: `p` one past an inner array**, `int (*p)[n] = a[0] +
2;`, at offset 24 of the 48-byte block: the row `*p` would designate,
bytes 24 to 36, lies whole and aligned inside the block, so under
today's block-based rule (`Mem.Resolve` checks the block, not the inner
array `a[0]`) the decay resolves and the statement completes with the
size (`sizeof_deref_tail`), although C17 6.5.6p8 forbids the evaluated
indirection (6.5.3.4p2). -/
theorem vla_sizeof_deref_inner_one_past (E : EnvSpec) (k : Cont) (stk : List Frame) (fp : Footprint)
    (hfp : fp.length ≤ 1) :
    Step LV E log (.expr (atDeref vlaTy intTy sizeE (.blk 1 24 .whole) fp) .discard k actA stk mInner) none
      (.expr (atDecay vlaTy intTy sizeE (.blk 1 24 .whole) fp) .discard k actA stk mInner) ∧
    Step LV E log (.expr (atDecay vlaTy intTy sizeE (.blk 1 24 .whole) fp) .discard k actA stk mInner) none
      (.expr (atDecayed vlaTy intTy sizeE (.blk 1 24 .whole) fp) .discard k actA stk mInner) ∧
    TailOk log E k stk mInner (.blk 1 24 .whole) fp :=
  ⟨(sizeof_deref_step (hfp := hfp) ..), .exprStep
    (SemTestsVolatile.noConflict_le1 _ (by simpa [atDecay, RExpr.touched, touchedList] using hfp))
    (.of_plug rfl (.kid (i := 0) rfl (.kid (i := 0) rfl .here)))
    (.arrayDecay (n := 12) (al := 4) rfl
      (.blk rfl rfl rfl (by decide) (aligned_of _ _ _ _ _ rfl (by decide) (by decide)))),
    (sizeof_deref_tail (hfp := hfp) ..)⟩

/-- `char a[2]`: block 1, 2 bytes. -/
def mShort : Mem := (m0.alloc 2 1 (LV.declTy 0 (.mk (.array charQT (.fixed 2)) {} none)) (.object true) .unit false).1
/-- The size of `char[n]` as the frontend gives it: the saved bound times 1. -/
def szCharE : Ast.Expr :=
  .mk (.arith .mul (.unsigned 64) cB (.mk (.intConst 1) ulongTy .rvalue default) false) ulongTy .rvalue default

/-- **The live short-backing case** (docs/design/VLA.md section 3.4):
`char a[2]; char (*p)[n] = (void *)&a; sizeof *p;` with `n = 3`. `a` is
live, but the decay of `*p` asks the row's whole three bytes from the
saved bound (`decayExtent`), which the two-byte block does not have, so
the decay has no step and the statement reaches `.wrong`, before the
size (`szCharE`) is evaluated. On the reading of docs/C-SEMANTICS.md
`c17-1084-2`, C17 computes the size from the type here (6.3.2.1p3,
6.5.3.4p2). -/
theorem vla_sizeof_deref_short_ub (E : EnvSpec) (k : Cont) (stk : List Frame) (fp : Footprint)
    (hfp : fp.length ≤ 1) :
    Step LV E log (.expr (atDeref gTy charQT szCharE (.blk 1 0 .whole) fp) .discard k actA stk mShort) none
      (.expr (atDecay gTy charQT szCharE (.blk 1 0 .whole) fp) .discard k actA stk mShort) ∧
    Step LV E log (.expr (atDecay gTy charQT szCharE (.blk 1 0 .whole) fp) .discard k actA stk mShort) none .wrong := by
  refine ⟨(sizeof_deref_step (hfp := hfp) ..), sizeof_decay_ub log E k stk _ _ _ _ _ _ ?_⟩
  rintro ⟨r, m', h⟩
  cases h with
  | defer hs => cases hs
  | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
  | arrayDecay he hr =>
    have he' : ((3 : Nat), (1 : Nat)) = _ := he
    cases he'
    cases hr with | blk hb _ _ hle _ => cases hb; exact absurd hle (by decide)

/-- **The retained, more defined elision**: `sizeof *(0 ? p : 0);` is a
bare `vlaSizeof` with no decay and no read of `p`
(`SemTestsVlaFrontend.frontend_sizeof_null_cond_elided`), so it gives the
size and the statement completes, where C17 6.5.3.4p2 evaluates the null
designator and 6.5.3.2p4 makes it undefined. With the constant size
fixture (`sizeE`) this holds in any memory; the pinned AST's size reads
the saved bound, so with `p` a parameter whose bound is set on entry the
statement gives that bound times 4. -/
theorem vla_sizeof_null_cond_elided (E : EnvSpec) (k : Cont) (stk : List Frame) (m : Mem) :
    Step LV E log (.expr (.src (szOf vlaTy sizeE)) .discard k actA stk m) none
      (.expr (.op (.vlaSizeof vlaTy sizeE) ulongTy [.src sizeE]) .discard k actA stk m) ∧
    Step LV E log (.expr (.op (.vlaSizeof vlaTy sizeE) ulongTy [.src sizeE]) .discard k actA stk m) none
      (.expr (.op (.vlaSizeof vlaTy sizeE) ulongTy [.val (.int 12) []]) .discard k actA stk m) ∧
    Step LV E log (.expr (.op (.vlaSizeof vlaTy sizeE) ulongTy [.val (.int 12) []]) .discard k actA stk m) none
      (.expr (.val (.int 12) []) .discard k actA stk m) ∧
    Step LV E log (.expr (.val (.int 12) []) .discard k actA stk m) none (.stmt .null k actA stk m) :=
  ⟨.exprStep (SemTestsVolatile.noConflict_le1 _ (by decide)) (.of_plug rfl .here) (.vmUnfold (es := [sizeE]) rfl),
    .exprStep (SemTestsVolatile.noConflict_le1 _ (by decide)) (.of_plug rfl (.kid (i := 0) rfl .here)) .intConst,
    .exprStep (SemTestsVolatile.noConflict_le1 _ (by decide)) (.of_plug rfl .here) .vlaSizeof,
    .discardV⟩

/-! ### Compatibility -/

def arrTy (n : ArrayLen) : CType := .array intTy n

/-- A variable length (`int[n]`) or an unspecified one (`int[*]`, of a
prototype's parameter) is compatible with any length (C17 6.7.6.2p6),
with or without the composite types' relation. -/
theorem vla_len_compat (R : Nat → Nat → Bool) (E : EnumCmp) :
    tyCompat (arrTy (.variable bnd)) (arrTy (.fixed 3)) = true ∧
      tyCompat (arrTy .unspecified) (arrTy (.variable bnd)) = true ∧
      tyCompat (arrTy (.fixed 3)) (arrTy .unspecified) = true ∧
      tyCompatIn R E (arrTy (.variable bnd)) (arrTy (.fixed 3)) = true ∧
      tyCompatIn R E (arrTy (.fixed 3)) (arrTy .unspecified) = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [arrTy, tyCompat, tyCompatIn, qtCompat, qtCompatIn, intTy, arrayLenCompat]

/-- A variable length (`int[n]`) and an unspecified one (`int[*]`), at any
depth, make an array type variably modified (`runtimeArray`, through
`lenRuntime`); a constant length does not. (The checked branch of a
pointer conversion asks `rowAlign` at any length, `vm_ptr_align_typedef`;
one from `void *` asks none.) -/
theorem vla_runtime_array :
    runtimeArray (arrTy (.variable bnd)) = true ∧
      runtimeArray (.array (.mk (arrTy .unspecified) {} none) (.fixed 2)) = true ∧
      runtimeArray (arrTy (.fixed 3)) = false := by
  refine ⟨?_, ?_, ?_⟩ <;> rfl

/-- The arguments of `sum(n, b)` (`frontend_vm_param`) against the
definition's incoming parameter types, as `CallStep.internal` checks
them (`ArgsOK`): `b` is converted to the prototype's `int (*)[*]`, and
the parameter is `int (*)[__vla_bound.0]`, with the callee's bound. -/
theorem vla_param_args_ok (b : BlockId) :
    ArgsOK T (fun x q => tyCompat x q = true) false false
      [.int .int, .pointer (.mk (.array intTy .unspecified) {} none)]
      [.int .int, .pointer (.mk (.array intTy (.variable "__vla_bound.0")) {} none)]
      [.int 2, .ptr (.blk b 0 .whole)] :=
  .cons (.inl rfl) (.cons (.inl rfl) .nil)

/-- Two constant lengths that differ are still incompatible. -/
theorem fixed_len_incompat (R : Nat → Nat → Bool) (E : EnumCmp) :
    tyCompat (arrTy (.fixed 2)) (arrTy (.fixed 3)) = false ∧
      tyCompatIn R E (arrTy (.fixed 2)) (arrTy (.fixed 3)) = false := by
  refine ⟨rfl, rfl⟩

/-! ### `__builtin_alloca` -/

def voidPtrTy : QualType := .mk (.pointer (.mk .void {} none)) {} none

/-- `__builtin_alloca` (lean-c-frontend#365's node, `IsAlloca`). -/
def allocaN (args : Array Ast.Expr) : ExprNode := .builtin (.alloca none none) args "__builtin_alloca" false

/-- `__builtin_alloca(n)` with its operand evaluated. -/
def allocE (n : Int) (fp : Footprint) : RExpr :=
  .op (allocaN #[sizeE]) voidPtrTy [.val (.int n) fp]

theorem isAlloca : IsAlloca (.alloca none none) := rfl

theorem allocE_noConflict (n : Int) (fp : Footprint) (h : fp.length ≤ 1) : ¬ ExprConflict (allocE n fp) :=
  SemTestsVolatile.noConflict_le1 _ (by simpa [allocE, RExpr.touched, touchedList] using h)

/-- `__builtin_alloca(16)`: a new block (2) of 16 bytes, aligned to 16,
whose lifetime ends when the function returns: it is added to the
function's outermost block, not to the innermost (C17 does not have
`alloca`; GCC's manual: the space is freed when the function returns). -/
theorem alloca_allocates (E : EnvSpec) (stk : List Frame) (fp : Footprint) (h : fp.length ≤ 1) :
    Step LV E log (.expr (allocE 16 fp) .discard (.endBlock [1] (.endBlock [0] .stop)) actA stk m1) none
      (.expr (.val (.ptr (.blk 2 0 .whole)) fp.settleCall) .discard (.endBlock [1] (.endBlock [0, 2] .stop)) actA stk
        (m1.alloc 16 16 .untyped (.object true) .unit false).1) ∧
      ∃ blk, (m1.alloc 16 16 .untyped (.object true) .unit false).1.blocks 2 = some blk ∧ blk.alive = true ∧ blk.size = 16 ∧ blk.align = 16 ∧
        blk.isWritable = true :=
  ⟨.alloca (allocE_noConflict 16 fp h) isAlloca rfl .here
    (placeable m1 16 16 _ rfl (spread_alloc _ _ _ _ spread_m0 (by decide) (by decide) (by decide))
      (by decide) (by decide) (by decide)), _, rfl, rfl, rfl, rfl, rfl⟩

/-- The pointer's footprint is the operand's, settled by the call: the
call is a sequence point (C17 6.5.2.2p10), and a compound assignment
whose right operand calls `alloca` does not conflict with the operand's
settled accesses (`CompoundNoConflict`). -/
theorem alloca_settles : Footprint.settleCall wI =
    [{ write := true, blk := 1, off := 0, size := 4, settled := true, byCall := true, repr := false, kind := .plain }] :=
  rfl

/-- `(x = 3, __builtin_alloca(1))`: the comma's first operand, evaluated
before the call, is settled by it when the allocation returns
(`PlugRet`, C17 6.5.17p2, 6.5.2.2p10), so an enclosing `x += …` reads
3 without a conflict (`CompoundNoConflict`). -/
def commaA : ExprNode := .comma sizeE sizeE

theorem alloca_settles_comma (E : EnvSpec) (stk : List Frame) :
    Step LV E log (.expr (.seqd commaA voidPtrTy wI (allocE 1 [])) .discard (.endBlock [0] .stop) actA stk m1) none
      (.expr (.seqd commaA voidPtrTy wI.settleCall (.val (.ptr (.blk 2 0 .whole)) [])) .discard
        (.endBlock [0, 2] .stop) actA stk (m1.alloc 1 16 .untyped (.object true) .unit false).1) :=
  .alloca (SemTestsVolatile.noConflict_le1 _ (by simp [wI, RExpr.touched, touchedList])) isAlloca rfl
    (.seqd .here)
    (placeable m1 1 16 _ rfl (spread_alloc _ _ _ _ spread_m0 (by decide) (by decide) (by decide))
      (by decide) (by decide) (by decide))

/-- `break` out of the loop the allocation was in frees the loop body's
objects (block 1) but not the allocated block (2), which stays among the
function's outermost block's. -/
theorem alloca_survives_break (E : EnvSpec) (c : Ast.Expr) (body : Stmt) (stk : List Frame) (m : Mem) :
    Cont.addBase 2 (.endBlock [1] (.seq [] (.loopWhile c body (.endBlock [0] .stop)))) =
        .endBlock [1] (.seq [] (.loopWhile c body (.endBlock [0, 2] .stop))) ∧
      Step LV E log (.stmt .break (.endBlock [1] (.seq [] (.loopWhile c body (.endBlock [0, 2] .stop)))) actA stk m)
        none (.stmt .null (.endBlock [0, 2] .stop) actA stk (m.freeAll [1])) :=
  ⟨rfl, .breakS rfl⟩

/-- A return frees it, with the function's other objects (`retInternal`
frees the continuation's scopes). -/
theorem alloca_freed_on_return (E : EnvSpec) (e : RExpr) (fp : Footprint) (e' : RExpr) (c : ExprCont)
    (k' : Cont) (a' : Act) (stk : List Frame) (hp : PlugRet e (.hole fp) (.val (.int 0) fp.settleCall) e') :
    Step LV E log (.ret (.int 0) (.endBlock [0, 2] .stop) actA (.internal e c k' a' :: stk) (m1.alloc 16 16 .untyped (.object true) .unit false).1) none
        (.expr e' c k' a' stk ((m1.alloc 16 16 .untyped (.object true) .unit false).1.freeAll [0, 2])) ∧
      ((m1.alloc 16 16 .untyped (.object true) .unit false).1.freeAll [0, 2]).aliveB 2 = false :=
  ⟨.retInternal rfl (by simp [Passable, Val.Indet]) hp, rfl⟩

/-- `while (c) { int a[n]; p = alloca(16); break; }`: the `alloca` after
`a`'s declaration (block 1) adds its block (2) to the function's outermost
block; the `break`, wrapped in a `vlaExit` of `a`, frees `a` and not the
`alloca` storage, which stays alive in the function's scopes until the
return (as `docs/PROFILE.md`, *`alloca`*, proposes). -/
def kLoop (c : Ast.Expr) (body : Stmt) (base : List BlockId) : Cont :=
  .seq [.vlaExit #["a"] .break] (.loopWhile c body (.endBlock [0] (.endBlock base .stop)))

theorem alloca_after_vla_exit (E : EnvSpec) (c : Ast.Expr) (body : Stmt) (stk : List Frame) (fp : Footprint)
    (h : fp.length ≤ 1) :
    Step LV E log (.expr (allocE 16 fp) .discard (kLoop c body []) actA stk m1) none
        (.expr (.val (.ptr (.blk 2 0 .whole)) fp.settleCall) .discard (kLoop c body [2]) actA stk (m1.alloc 16 16 .untyped (.object true) .unit false).1) ∧
      Step LV E log (.stmt (.vlaExit #["a"] .break) (.loopWhile c body (.endBlock [0] (.endBlock [2] .stop))) actA stk
          (m1.alloc 16 16 .untyped (.object true) .unit false).1) none
        (.stmt .break (.endBlock [1] (.loopWhile c body (.endBlock [0] (.endBlock [2] .stop)))) actA stk
          (m1.alloc 16 16 .untyped (.object true) .unit false).1) ∧
      Step LV E log (.stmt .break (.endBlock [1] (.loopWhile c body (.endBlock [0] (.endBlock [2] .stop)))) actA stk
          (m1.alloc 16 16 .untyped (.object true) .unit false).1) none
        (.stmt .null (.endBlock [0] (.endBlock [2] .stop)) actA stk ((m1.alloc 16 16 .untyped (.object true) .unit false).1.freeAll [1])) ∧
      ((m1.alloc 16 16 .untyped (.object true) .unit false).1.freeAll [1]).aliveB 1 = false ∧ ((m1.alloc 16 16 .untyped (.object true) .unit false).1.freeAll [1]).aliveB 2 = true ∧
      (Cont.endBlock [0] (.endBlock [2] .stop)).scopes = [0, 2] :=
  ⟨.alloca (allocE_noConflict 16 fp h) isAlloca rfl .here
      (placeable m1 16 16 _ rfl (spread_alloc _ _ _ _ spread_m0 (by decide) (by decide) (by decide))
        (by decide) (by decide) (by decide)),
    .vlaExitS rfl (fun b hb => by simp only [List.mem_singleton] at hb; subst hb; exact ⟨_, rfl, rfl, rfl⟩),
    .breakS rfl, rfl, rfl, rfl⟩

/-- `__builtin_alloca(0)` is defined, and gives a pointer to a block of
its own (2) of one byte (`vlaBytes`): not null, of its own provenance,
and at a base no other live object of positive size has (a block of no
bytes may share it, and an adjacent object's one-past address may equal
it; docs/C-SEMANTICS.md, *`alloca(0)`*). -/
theorem alloca_zero_unique (E : EnvSpec) (stk : List Frame) (fp : Footprint) (h : fp.length ≤ 1) :
    Step LV E log (.expr (allocE 0 fp) .discard (.endBlock [0] .stop) actA stk m1) none
      (.expr (.val (.ptr (.blk 2 0 .whole)) fp.settleCall) .discard (.endBlock [0, 2] .stop) actA stk (m1.alloc 1 16 .untyped (.object true) .unit false).1) ∧
      (m1.alloc 1 16 .untyped (.object true) .unit false).1.ptrTruth (.blk 2 0 .whole) = some true ∧ (m1.alloc 1 16 .untyped (.object true) .unit false).1.blockSize 2 = 1 :=
  ⟨.alloca (allocE_noConflict 0 fp h) isAlloca rfl .here
    (placeable m1 1 16 _ rfl (spread_alloc _ _ _ _ spread_m0 (by decide) (by decide) (by decide))
      (by decide) (by decide) (by decide)), rfl, rfl⟩

/-- An allocation that no placement can hold (`2 ^ 47` bytes) is
undefined, as a variable length array (`vla_alloc_unplaceable_ub`): the
C side has no other bound on the stack. -/
theorem alloca_huge_ub (E : EnvSpec) (fp : Footprint) (c : ExprCont) (k : Cont) (stk : List Frame) (m : Mem) :
    Step LV E log (.expr (allocE (2 ^ 47) fp) c k actA stk m) none .wrong := by
  refine .allocaUB isAlloca (.here (r' := .hole [])) (by simp [RExpr.done]) ?_ rfl
  rintro ⟨n, fp', hk, h⟩
  cases hk
  exact huge_unplaceable _ _ _ _ (by simp [vlaBytes]) h

/-- The placement for `alloca_fits_exactly`: the new block (2) at 16, the
bound's block and `a` above the bound, apart. -/
def plExact (b : BlockId) : Nat := if b = 2 then 16 else 2 ^ 47 + 1048576 * (b + 1)

theorem alloca_exact_consistent : Mem.Consistent (m1.alloc (2 ^ 47 - 16) 16 .untyped (.object true) .unit false).1 plExact := by
  have hs : Spread m1 := spread_alloc _ _ _ _ spread_m0 (by decide) (by decide) (by decide)
  have hn : m1.next = 2 := rfl
  have hd : (1048576 : Nat) ∣ 2 ^ 47 := ⟨2 ^ 27, by decide⟩
  refine ⟨fun b blk hb => ?_, fun b b' blk blk' hne hb hb' _ _ => ?_, fun c hc => ?_⟩
  · simp only [Mem.alloc, Mem.update, hn] at hb
    by_cases h2 : b = 2
    · rw [ite_eq_left h2] at hb; cases hb; subst h2
      simp [plExact, Block.Fits, Mem.addrBound]
    · rw [ite_eq_right h2] at hb
      obtain ⟨h₁, h₂, h₃, h₄⟩ := hs b blk hb
      have ha : 0 < blk.align := Nat.pos_of_ne_zero fun h => by simp [h] at h₂
      have hle := Nat.le_of_dvd (by decide) h₂
      simp only [plExact, ite_eq_right h2]
      refine ⟨Nat.mod_eq_zero_of_dvd (Nat.dvd_add (Nat.dvd_trans h₂ hd) (Nat.dvd_trans h₂ (Nat.dvd_mul_right _ _))),
        by omega, ⟨ha, by simp only [Mem.addrBound]; omega, by simp [h₄]⟩, by simp [h₄]⟩
  · simp only [Mem.alloc, Mem.update, hn] at hb hb'
    simp only [plExact]
    by_cases h2 : b = 2 <;> by_cases h2' : b' = 2
    · exact absurd (h2.trans h2'.symm) hne
    · rw [ite_eq_left h2] at hb ⊢; rw [ite_eq_right h2'] at hb' ⊢; cases hb; left; simp only; omega
    · rw [ite_eq_right h2] at hb ⊢; rw [ite_eq_left h2'] at hb' ⊢; cases hb'; right; simp only; omega
    · rw [ite_eq_right h2] at hb ⊢; rw [ite_eq_right h2'] at hb' ⊢
      have := (hs b blk hb).1; have := (hs b' blk' hb').1
      have := Nat.lt_or_gt_of_ne hne
      omega
  · exact absurd hc (by simp [Mem.alloc, Mem.update, show m1.constraints = [] from rfl])

/-- **The bound is exact at alignment 16** (see `Step.alloca`,
`Step.allocaUB` and `SemTestsPlacement.fits_exact`; issue #309). -/
theorem alloca_fits_exactly (E : EnvSpec) (fp : Footprint) (c : ExprCont) (k : Cont) (stk : List Frame) (m : Mem)
    (h : fp.length ≤ 1) :
    Step LV E log (.expr (allocE (2 ^ 47 - 16) fp) .discard k actA stk m1) none
        (.expr (.val (.ptr (.blk 2 0 .whole)) fp.settleCall) .discard (k.addBase 2) actA stk
          (m1.alloc (vlaBytes (2 ^ 47 - 16)) allocaAlign .untyped (.object true) .unit false).1) ∧
      Step LV E log (.expr (allocE (2 ^ 47 - 15) fp) c k actA stk m) none .wrong := by
  refine ⟨?_, ?_⟩
  · have hv : vlaBytes (2 ^ 47 - 16) = 2 ^ 47 - 16 := by unfold vlaBytes; omega
    have hc : ∃ pl, Mem.Consistent (m1.alloc (vlaBytes (2 ^ 47 - 16)) allocaAlign .untyped (.object true) .unit false).1 pl :=
      ⟨plExact, by rw [hv]; exact alloca_exact_consistent⟩
    exact .alloca (allocE_noConflict _ fp h) isAlloca rfl .here hc
  refine .allocaUB isAlloca (.here (r' := .hole [])) (by simp [RExpr.done]) ?_ rfl
  rintro ⟨n, fp', hk, pl, hc⟩
  cases hk
  have hv : vlaBytes (2 ^ 47 - 15) = 2 ^ 47 - 15 := by unfold vlaBytes; omega
  rw [hv] at hc
  have := (hc.1 m.next _ (by simp only [Mem.alloc, Mem.update, ↓reduceIte]; rfl)).2.2.1.2.1
  simp only [allocaAlign, Mem.addrBound] at this
  omega

/-- An indeterminate size is undefined. -/
theorem alloca_indet_ub (E : EnvSpec) (fp : Footprint) (c : ExprCont) (k : Cont) (stk : List Frame) (m : Mem) :
    Step LV E log (.expr (.op (allocaN #[sizeE]) voidPtrTy [.val .undef fp]) c k actA stk m)
      none .wrong :=
  .allocaUB isAlloca (.here (r' := .hole [])) (by simp [RExpr.done]) (by rintro ⟨n, fp', hk, -⟩; cases hk) rfl

theorem allocE_plug {n : Int} {fp : Footprint} {r r' e' : RExpr} (h : Plug (allocE n fp) r r' e') :
    r = allocE n fp ∨ r = .val (.int n) fp := by
  cases h with
  | here => exact .inl rfl
  | kid hi hp =>
    have := List.mem_of_getElem? hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    subst this; cases hp; exact .inr rfl

/-- **A placeable `alloca` is not also undefined**: `__builtin_alloca(16)`,
which a placement holds (`alloca_allocates`), has no step to
`.wrong` (`Step.allocaUB` asks no placement), so the allocation is its
only outcome. -/
theorem alloca_placeable_not_ub (E : EnvSpec) (fp : Footprint) (k : Cont) (stk : List Frame) :
    ¬ Step LV E log (.expr (allocE 16 fp) .discard k actA stk m1) none .wrong := by
  intro h
  cases h
  case allocaUB =>
    have hn := ‹¬ ∃ _ _, _›
    cases ‹Plug _ _ _ _› with
    | here =>
      exact hn ⟨16, fp, rfl, placeable m1 16 16 _ rfl (spread_alloc _ _ _ _ spread_m0 (by decide) (by decide)
        (by decide)) (by decide) (by decide) (by decide)⟩
    | kid hi hp =>
      have := List.mem_of_getElem? hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at this
      subst this; cases hp
  case exprConflictUB hc =>
    obtain ⟨_, _, _, _, _, hp, i, j, _, _, hij, hi, hj, -⟩ := hc
    cases hp with
    | here =>
      simp only [unseqKids, vmStride] at hi hj
      match i, j, hi, hj with
      | 0, 0, _, _ => exact hij rfl
    | kid hi' hp =>
      have := List.mem_of_getElem? hi'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at this
      subst this; cases hp
  case call hc => cases hc <;> rcases allocE_plug ‹Plug _ _ _ _› with h | h <;> cases h
  case callUB hp _ _ _ _ _ => rcases allocE_plug hp with h | h <;> cases h
  case callPreUB => rcases allocE_plug ‹Plug _ _ _ _› with h | h <;> cases h
  case callPreCompUB => rcases allocE_plug ‹Plug _ _ _ _› with h | h <;> cases h
  case stmtExprUB hp _ _ _ => rcases allocE_plug hp with h | h <;> cases h
  case exprAggUB hp hagg _ _ =>
    rcases allocE_plug hp with h | h <;> cases h
    simp [AggNodeIn, allocaN] at hagg
  all_goals
    rcases allocE_plug ‹Plug _ _ _ _› with rfl | rfl
  all_goals first
    | (cases ‹RedUB _ _ _› <;> first
        | (simp_all [RedInSlice, NodeInSlice, bitWidthOk, allocE, allocaN, accessed, bfAccessed, vaAccessed, compoundLhs]; done)
        | (cases ‹NullptrRedex _›; done)
        | (simp [BFRedex, allocE, allocaN] at *; done)
        | (cases ‹BFRedex _ _ _›; done))
    | (cases ‹AtomicUBSome _ _ _›; done)
    | (cases ‹VolRedex _ _ _›; done)
    | (simp [AtomicRedex, AtomicNodeIn, allocE, allocaN] at *; done)
    | (simp_all [RedInSlice, NodeInSlice, bitWidthOk, allocE, allocaN, accessed, bfAccessed, vaAccessed, compoundLhs]; done)

/-- A call of `__builtin_alloca` (`IsAlloca`) evaluates its operand,
whatever the unit's embedder builtins. -/
theorem alloca_unfolds (ty : QualType) (cat : ValueCat) (loc : SrcPos) (m : Mem) :
    Red ctxV (.src (.mk (allocaN #[sizeE]) ty cat loc)) m
      (.op (allocaN #[sizeE]) ty [.src sizeE]) m :=
  .allocaUnfold isAlloca

/-- The operand `8` of `int f(void) { return __builtin_alloca(8) != 0; }`
as the frontend gives it (`SemTestsVlaFrontend.frontend_alloca_return8`):
the `int` constant converted to `unsigned long` as by assignment. -/
def eightE : Ast.Expr := .mk (.conv .assign (.mk (.intConst 8) intTy .rvalue default) false false []) ulongTy .rvalue default

/-- **The constructor boundary**: the rules are for the plain node only.
An embedder builtin named `__builtin_alloca` (the route before
lean-c-frontend#365, whatever the unit declares) and the aligned forms
`__builtin_alloca_with_align` and `__builtin_alloca_with_align_and_max`
are not `IsAlloca`, and the embedder node's source form does not
unfold (for the aligned forms, `SemTestsBuiltins2.alloca_node_stuck`). -/
theorem alloca_boundary (X : Ctx) (ty : QualType) (cat : ValueCat) (loc : SrcPos) (m m' : Mem) (r : RExpr) :
    ¬ IsAlloca .embedder ∧ (∀ a, ¬ IsAlloca (.alloca (some a) none)) ∧ (∀ a mx, ¬ IsAlloca (.alloca (some a) (some mx))) ∧
      ¬ Red X (.src (.mk (.builtin .embedder #[sizeE] "__builtin_alloca" false) ty cat loc)) m r m' := by
  refine ⟨nofun, fun _ => nofun, fun _ _ => nofun, fun h => ?_⟩
  cases h with
  | unfold hk => cases hk
  | vmUnfold hk => cases hk
  | allocaUnfold hb => cases hb

/-! ### A builtin between a VLA pointer update's read and its store -/

/-- `int (*q)[n]` (block 0, holding a pointer to block 2), `int (*p)[n]`
(block 1, zeros) and the 16-byte row array they point into (block 2,
`int a[4][n]` with `n` 1, so `p++` from `a` gives `a + 1` at 4):
`SemTestsMemcpy.mcMem`'s copy, with pointer objects. -/
def pqBlk (bytes : Nat → AByte) : Block := { SemTestsMemcpy.obj16 bytes (ty := SemTests.fixTy pTy) with size := 8 }
def mPQ : Mem :=
  { blocks := fun b =>
      if b = 0 then some (pqBlk SemTestsMemcpy.srcBytes)
      else if b = 1 then some (pqBlk (fun _ => .int 0))
      else if b = 2 then some (SemTestsMemcpy.obj16 (fun _ => .int 0) (ty := SemTests.fixTy (SemTests.fxArr (SemTests.fxArr (SemTests.fxQ .int) 1) 4)))
      else none,
    next := 3, clock := 3, retMasks := [], handoffViews := [], vaSlots := fun _ _ => none, ambRep := id, vaLive := fun _ _ => false }

/-- The store of `p++`, pending, for `p` (block 1 of `mPQ`): the bytes of
a pointer to block 2 at 4. -/
def stP : PendStore := ⟨1, 0, (List.range 8).map (.frag (.blk 2 4 .whole)), true⟩

/-- **A builtin may run between a VLA pointer update's read and its
deferred store** (docs/C-SEMANTICS.md, Known imprecisions, *Callee-like
builtins and deferred read-modify-write stores*), as for `i++`
(`SemTestsEvalOrder.rmw_builtin_steps`): `p++` on a pointer to a VLA is a
read-modify-write whose store may be deferred (`rmwNode`, `storeLhs`), and
with it pending, `__builtin_memcpy(&p, &q, 8)` steps
(`Step.exprStep`, which `RExpr.rmwOpen` does not hold back) and the
store, made after it, leaves `p` as the increment made it, the copy
lost: the outcome `p == a + 1` of `(p++, 0) + (__builtin_memcpy(&p, &q,
sizeof p), 0)`, which the call model excludes. `stP` stands for the
store `Red.defer` gives `p++` (`SemTestsVolRMW.vm_ptr_inc_defers` derives
one, a read-modify-write's, from `Red.vmPtrIncDec`), and the commas are
left out: the right operand here is the builtin's own value. The intake
refuses VLAs (`slice.vla`). -/
theorem vm_rmw_builtin_steps (E : EnvSpec) (log : List Event) (c : ExprCont) (k : Cont) (stk : List Frame)
    (l e : Ast.Expr) :
    rmwNode (.vmPtrIncDec false true l e) = true ∧ storeLhs (.vmPtrIncDec false true l e) = some l ∧
    RExpr.rmwOpen (.op SemTests.plusNode intTy [.pend stP (.val (.int 0) []), SemTestsMemcpy.mcR (.blk 1 0 .whole) (.blk 0 0 .whole) 8])
      = true ∧
    ∃ m₁ m₂ blk,
      Step SemTests.L2 E log (.expr (.op SemTests.plusNode intTy
          [.pend stP (.val (.int 0) []), SemTestsMemcpy.mcR (.blk 1 0 .whole) (.blk 0 0 .whole) 8])
        c k SemTests.actA stk mPQ) none
        (.expr (.op SemTests.plusNode intTy [.pend stP (.val (.int 0) []), .val (.ptr (.blk 1 0 .whole)) []])
          c k SemTests.actA stk m₁) ∧
      Step SemTests.L2 E log (.expr (.op SemTests.plusNode intTy [.pend stP (.val (.int 0) []), .val (.ptr (.blk 1 0 .whole)) []])
          c k SemTests.actA stk m₁) none
        (.expr (.op SemTests.plusNode intTy [.val (.int 0) [], .val (.ptr (.blk 1 0 .whole)) []]) c k SemTests.actA stk m₂) ∧
      m₂.blocks 1 = some blk ∧ Mem.getBytes blk 0 8 = stP.bytes := by
  have h₁ : Red SemTests.ctxA (SemTestsMemcpy.mcR (.blk 1 0 .whole) (.blk 0 0 .whole) 8) mPQ
      (.val (.ptr (.blk 1 0 .whole)) []) (SemTestsMemcpy.copied mPQ 0 0 8) :=
    .memcpy SemTestsMemcpy.noConflict_nil3 (by decide) (.blk rfl rfl rfl (by decide) (SemTestsMemcpy.aligned_one _ _))
      (.blk rfl rfl rfl (by decide) (SemTestsMemcpy.aligned_one _ _)) rfl (by writable_bytes) rfl (.inl (by decide))
  have h₂ : Red SemTests.ctxA (.pend stP (.val (.int 0) [])) (SemTestsMemcpy.copied mPQ 0 0 8)
      (.val (.int 0) []) _ :=
    .pendFire (blk := Mem.setBytes (pqBlk (fun _ => .int 0)) 0 (Mem.getBytes (pqBlk SemTestsMemcpy.srcBytes) 0 8)) rfl rfl
  refine ⟨rfl, rfl, rfl, _, _, _,
    .exprStep (SemTestsCompoundCall.noConflict_le1 _ (by decide)) ?_ h₁,
    .exprStep (SemTestsCompoundCall.noConflict_le1 _ (by decide)) (PlugRed.of_plug rfl (.kid (i := 0) rfl .here)) h₂,
    rfl, ?_⟩
  · simp only [PlugRed, SemTestsMemcpy.mcR, RExpr.isBuiltin]
    exact .kid (i := 1) rfl .here
  · simp [Mem.getBytes, Mem.setBytes, stP]
    intro a ha; simp [ha, List.getElem?_range]

/-- **A call waits for a VLA pointer update's deferred store** (C17
6.5.2.4p2, 6.5.2.2p10): in `(p++, 0) + (put(&p), 0)`, before the
comma's sequence point (the fixture leaves the commas out: the store
fires before `Red.commaL`, 6.5.17p2), `p++`'s store pending is a
read-modify-write in progress (`RExpr.rmwOpen`; `stP.rmw`, as
`SemTestsVolRMW.vm_ptr_inc_defers` derives it), so `Step.call` does not
apply though the call is ready; the store is made first, after which
nothing is open and the call may start. So `put`'s store of `a + 2`
comes after the increment, or the increment's read after `put` (the
call made before the update starts): `a + 2` or `a + 3`, never `a + 1`
(`SemTestsVlaFrontend.frontend_vm_ptr_rmw`). -/
theorem vm_rmw_call_waits (E : EnvSpec) (log : List Event) (c : ExprCont) (k : Cont) (stk : List Frame) :
    CallReadyIn SemTestsEvalOrder.readyAdd ∧
    RExpr.rmwOpen (.op SemTests.plusNode intTy [.pend stP (.val (.int 0) []), SemTestsEvalOrder.readyAdd]) = true ∧
    RExpr.rmwOpen (.op SemTests.plusNode intTy [.val (.int 0) [], SemTestsEvalOrder.readyAdd]) = false ∧
    ∃ m₁, Step SemTests.L2 E log (.expr (.op SemTests.plusNode intTy
          [.pend stP (.val (.int 0) []), SemTestsEvalOrder.readyAdd]) c k SemTests.actA stk mPQ) none
        (.expr (.op SemTests.plusNode intTy [.val (.int 0) [], SemTestsEvalOrder.readyAdd]) c k SemTests.actA stk m₁) :=
  ⟨SemTestsEvalOrder.readyAdd_ready, by simp [RExpr.rmwOpen, rmwOpenList, heldRead, stP],
    by simp [RExpr.rmwOpen, rmwOpenList, heldRead, SemTestsEvalOrder.readyAdd], _,
    .exprStep (SemTestsCompoundCall.noConflict_le1 _ (by decide)) (PlugRed.of_plug rfl (.kid (i := 0) rfl .here))
      (.pendFire rfl rfl)⟩

/-! ### Dynamic allocations: `hasDynAlloc`, the predicate of the stack-clash gate

`hasDynAlloc` (`C/Vla.lean`) finds a `vlaAlloc` and a recognised
`__builtin_alloca` call (`IsAlloca`) at any depth of any function of
the unit, and nothing in a unit without one. -/

/-- A function whose body is `s`. -/
def dynFn (s : Stmt) : FunctionDecl := { (default : FunctionDecl) with body := some { params := #[], locals := #[], body := s } }

/-- A unit with the embedder builtins `bs`, the functions `fs` and the
other identifiers' functions `shared`. -/
def dynUnit (bs : Array BuiltinDecl) (fs : Array FunctionDecl) (shared : Array FunctionDecl := #[]) : Program :=
  { unitU with builtins := bs, functions := fs, sharedFunctions := shared }

/-- `__builtin_alloca(12)`. -/
def allocaCallE : Ast.Expr := .mk (allocaN #[sizeE]) voidPtrTy .rvalue default

/-- A synthetic `vlaAlloc` of `sizeE` bytes (as for `int a[n]`) in a
statement expression of type `int`, `({ int a[n]; 2; })`. -/
def vlaStmtExprE : Ast.Expr := .mk (.stmtExpr #[] #[.vlaAlloc "a" sizeE 4] (some idxE)) intTy .rvalue default

/-- `*(char *)__builtin_alloca(12)`-like: an lvalue whose operand is the
allocation (an `asm` output must be an lvalue). -/
def allocaLvalE : Ast.Expr := .mk (.deref allocaCallE false) intTy .lvalue default

/-- A unit with no dynamic allocation has none; the static unit of
these tests (`unitV`) neither. -/
theorem dyn_static_unit :
    hasDynAlloc (unitV #[]) = false ∧
      hasDynAlloc (dynUnit #[] #[dynFn (.while idxE (.block #[] #[.expr idxE, .ret (some idxE)]))]) = false := by
  decide

/-- A `vlaAlloc` nested in a loop's block, after another statement. -/
theorem dyn_vla_nested :
    hasDynAlloc (dynUnit #[] #[dynFn (.while idxE (.block #[] #[.expr idxE, .vlaAlloc "a" sizeE 4]))]) = true := by
  decide

/-- A `vlaAlloc` in a statement expression, in a `return`'s value. -/
theorem dyn_vla_stmtExpr :
    hasDynAlloc (dynUnit #[] #[dynFn (.ret (some (.mk (.comma idxE vlaStmtExprE) intTy .rvalue default)))]) = true := by
  decide

/-- A `vlaAlloc` in the second function of the unit, and in an inline
definition (`inlineOnly`, C17 6.7.4p7) of `sharedFunctions`. -/
theorem dyn_vla_other_function :
    hasDynAlloc (dynUnit #[] #[dynFn .null, dynFn (.label "l" (.vlaAlloc "a" sizeE 4))]) = true ∧
      hasDynAlloc (dynUnit #[] #[dynFn .null]
        #[{ dynFn (.vlaAlloc "a" sizeE 4) with definition := .inlineOnly, isInline := true }]) = true := by
  decide

/-- A `__builtin_alloca` call in a declaration's initialiser, nested in a
comma, and in a bound expression, in a conditional's operand. -/
theorem dyn_alloca_nested :
    hasDynAlloc (dynUnit #[] #[dynFn (.block #[] #[.init "p" #[.store #[] (.mk (.comma idxE allocaCallE) voidPtrTy .rvalue default)]])]) = true ∧
      hasDynAlloc (dynUnit #[] #[dynFn (.vlaBound "n"
        (.mk (.cond idxE sizeE (.mk (.comma allocaCallE sizeE) ulongTy .rvalue default)) ulongTy .rvalue default))]) = true := by
  decide

/-- An embedder's declaration of `__builtin_alloca`, `void
*__builtin_alloca(unsigned long)` (the route before lean-c-frontend#365). -/
def legacyDecl : BuiltinDecl :=
  { name := "__builtin_alloca", params := #[.typed (.int .ulong)], result := .typed (.pointer .void {}) }

/-- The allocation is lean-c-frontend#365's plain node (`IsAlloca`),
whatever the unit's embedder builtins: with none and with an embedder
declaration of the name. An embedder builtin node of that name, which a
unit elaborated with that declaration has, is no allocation, nor are the
aligned forms, which have no rule. -/
theorem dyn_alloca_node :
    hasDynAlloc (dynUnit #[] #[dynFn (.expr allocaCallE)]) = true ∧
      hasDynAlloc (dynUnit #[legacyDecl] #[dynFn (.expr allocaCallE)]) = true ∧
      hasDynAlloc (dynUnit #[legacyDecl] #[dynFn (.expr (.mk (.builtin .embedder #[sizeE] "__builtin_alloca" false)
        voidPtrTy .rvalue default))]) = false ∧
      hasDynAlloc (dynUnit #[] #[dynFn (.expr (.mk (.builtin (.alloca (some 128) none) #[sizeE]
        "__builtin_alloca_with_align" false) voidPtrTy .rvalue default))]) = false ∧
      hasDynAlloc (dynUnit #[] #[dynFn (.expr (.mk (.builtin (.alloca (some 128) (some 64)) #[sizeE]
        "__builtin_alloca_with_align_and_max" false) voidPtrTy .rvalue default))]) = false := by
  decide

/-- Each of the other places an allocation can be is a route of its own:
a compound literal's initialiser, a statement expression's result, an
`asm` output and an `asm` input, a bound in a type name
(`vlaBoundExpr`), and a nested static initialiser of `globals` and of
`sharedGlobals`. -/
theorem dyn_alloca_other_routes :
    hasDynAlloc (dynUnit #[] #[dynFn (.expr (.mk (.compoundLit "cl" #[.store #[] allocaCallE]) voidPtrTy .lvalue default))]) = true ∧
      hasDynAlloc (dynUnit #[] #[dynFn (.expr (.mk (.stmtExpr #[] #[] (some allocaCallE)) voidPtrTy .rvalue default))]) = true ∧
      hasDynAlloc (dynUnit #[] #[dynFn (.asm default #[allocaLvalE] #[])]) = true ∧
      hasDynAlloc (dynUnit #[] #[dynFn (.asm default #[] #[idxE, allocaCallE])]) = true ∧
      hasDynAlloc (dynUnit #[] #[dynFn (.expr (.mk (.vlaBoundExpr "n" allocaCallE idxE) intTy .rvalue default))]) = true ∧
      hasDynAlloc { dynUnit #[] #[] with
        globals := #[{ (default : GlobalVar) with init := some { typed := .struct #[.zero, .array #[.scalar allocaCallE]], flat := #[] } }] } = true ∧
      hasDynAlloc { dynUnit #[] #[] with
        sharedGlobals := #[{ (default : GlobalVar) with init := some { typed := .union 0 (.scalar allocaCallE), flat := #[] } }] } = true ∧
      hasDynAlloc { dynUnit #[] #[] with
        globals := #[{ (default : GlobalVar) with init := some { typed := .struct #[.zero, .array #[.scalar idxE]], flat := #[] } }] } = false := by
  decide

/-- An expression statement of `e`. -/
def dynE (e : Ast.Expr) : Bool := hasDynAlloc (dynUnit #[] #[dynFn (.expr e)])

/-- The statement `s`. -/
def dynS (s : Stmt) : Bool := hasDynAlloc (dynUnit #[] #[dynFn s])

/-- Each route below, with `x` in that child only and every other
operand static: a call's callee and an argument after the first, a
non-`alloca` builtin's argument, a conditional's middle operand, a bound
expression's second operand, each operand and the stride of each
variably modified pointer operation, the third operand of a
compare-exchange. -/
def routeEs (x : Ast.Expr) : List Ast.Expr :=
  [.mk (.call x #[] default false) intTy .rvalue default,
   .mk (.call idxE #[idxE, x] default false) intTy .rvalue default,
   .mk (.builtin .embedder #[x] "__builtin_other" false) intTy .rvalue default,
   .mk (.cond idxE x idxE) voidPtrTy .rvalue default,
   .mk (.vlaBoundExpr "n" sizeE x) intTy .rvalue default,
   .mk (.vmPtrAdd x idxE idxE false) voidPtrTy .rvalue default,
   .mk (.vmPtrAdd idxE x idxE false) voidPtrTy .rvalue default,
   .mk (.vmPtrAdd idxE idxE x false) voidPtrTy .rvalue default,
   .mk (.vmPtrDiff x idxE idxE) intTy .rvalue default,
   .mk (.vmPtrDiff idxE x idxE) intTy .rvalue default,
   .mk (.vmPtrDiff idxE idxE x) intTy .rvalue default,
   .mk (.vmPtrIncDec true true x idxE) voidPtrTy .rvalue default,
   .mk (.vmPtrIncDec true true idxE x) voidPtrTy .rvalue default,
   .mk (.vmPtrCompoundAssign x idxE idxE false) voidPtrTy .rvalue default,
   .mk (.vmPtrCompoundAssign idxE x idxE false) voidPtrTy .rvalue default,
   .mk (.vmPtrCompoundAssign idxE idxE x false) voidPtrTy .rvalue default,
   .mk (.atomicCompareExchange idxE idxE x false .seqCst .seqCst false false) intTy .rvalue default]

/-- The statements `if` (its else branch), `do` (its condition), `for`
(its step), `switch` through `default` and through `case`, a computed
`goto` and a `vlaExit`'s jump, with `x` in that child only. -/
def routeSs (x : Ast.Expr) : List Stmt :=
  [.ite idxE .null (.expr x), .doWhile .null x, .for none (some x) .null .none,
   .switch idxE (.block #[] #[.case 1 1 .null, .default (.expr x)]),
   .switch idxE (.case 1 1 (.expr x)), .computedGoto x, .vlaExit #["a"] (.ret (some x))]

/-- Every route of `routeEs` and `routeSs` finds the allocation in its
child, and the same route with that child static (`idxE`) has none, so
a route that is dropped, or one that always answers yes, fails here. -/
theorem dyn_routes_isolated :
    (routeEs allocaCallE).all dynE = true ∧ (routeEs idxE).all (!dynE ·) = true ∧
      (routeSs allocaCallE).all dynS = true ∧ (routeSs idxE).all (!dynS ·) = true ∧
      dynS (.switch idxE (.case 1 1 (.vlaAlloc "a" sizeE 4))) = true := by
  decide

/-- The node kind matters, not the name: `__builtin_alloca` named by a
variable, or by a builtin of another kind, is no allocation. -/
theorem dyn_name_not_node :
    dynE (.mk (.var (.global "__builtin_alloca")) voidPtrTy .lvalue default) = false ∧
      dynE (.mk (.builtin .vaEnd #[idxE] "__builtin_alloca" false) (.mk .void {} none) .rvalue default) = false := by
  decide


/-! ### `__builtin_alloca` is sequenced as a call

`Step.alloca` and `Step.allocaUB` wait, as `Step.call` does, while a
read-modify-write has made its read and not its store (`RExpr.rmwOpen`;
C17 6.5.2.4p2, 6.5.16.2p3); a ready `alloca` gives a compound
assignment's held read up (`CallReadyIn`, `Red.compoundDrop`; C17
6.5.16.2p3, 6.5.2.2p10); and an `alloca` not yet reached, in an arm of
`?:` that may not be taken (C17 6.5.15p4), allows an early read as a
call does (`nodeEarlyOk`, `RExpr.earlyOk`). -/

/-- A ready `__builtin_alloca(1)` is a call ready (`CallReadyIn`). -/
theorem alloca_ready : CallReadyIn (allocE 1 []) :=
  .inr ⟨_, _, _, _, _, _, .hole [], .hole [], isAlloca, .here, by simp [allocE, RExpr.done]⟩

/-- **A ready `alloca` gives the held read up** (`g.c += __builtin_alloca(1) != 0`,
the comparison left out): with `alloca` ready, the compound's held read
of `g.c` is given up (`Red.compoundDrop`), and none is made while it is
ready (`Red.compoundRead` asks `¬ CallReadyIn`); while it is held, the
expression has a read-modify-write open (`RExpr.rmwOpen`), so the
allocation does not start (`Step.alloca`). The read comes after the
call (C17 6.5.16.2p3, 6.5.2.2p10). -/
theorem alloca_held_read_drop (m m' : Mem) (x : Val) :
    Red SemTestsStructs.X (.op SemTestsEvalOrder.cN SemTestsStructs.charTy
        [.loc (.blk 0 0 .whole) [], allocE 1 [], .val (.agg SemTestsEvalOrder.heldB) []]) m
      (.op SemTestsEvalOrder.cN SemTestsStructs.charTy [.loc (.blk 0 0 .whole) [], allocE 1 []]) m ∧
    RExpr.rmwOpen (.op SemTestsEvalOrder.cN SemTestsStructs.charTy
        [.loc (.blk 0 0 .whole) [], allocE 1 [], .val (.agg SemTestsEvalOrder.heldB) []]) = true ∧
    ¬ Red SemTestsStructs.X (.op SemTestsEvalOrder.cN SemTestsStructs.charTy [.loc (.blk 0 0 .whole) [], allocE 1 []]) m
      (.op SemTestsEvalOrder.cN SemTestsStructs.charTy [.loc (.blk 0 0 .whole) [], allocE 1 [], .val x []]) m' := by
  refine ⟨.compoundDrop rfl alloca_ready, rfl, fun h => ?_⟩
  cases h with
  | compoundRead _ _ _ _ _ hnr => exact hnr alloca_ready

/-- `1`, `__builtin_alloca`'s operand, converted to `size_t`. -/
def oneUE : Ast.Expr := .mk (.conv .assign (.mk (.intConst 1) intTy .rvalue default) false false []) ulongTy .rvalue default

/-! ### `__builtin_alloca` in an expression, step by step

In a function whose `int n` is block 0 (`mInt`), the `alloca` rules
compose as steps of a whole expression from its source form. -/

section Steps

open VerifiedCC.C.SemTestsEvalOrderSteps (ncB nc_of)
open VerifiedCC.C.SemTestsCharMember (rv)

/-! ### The function and its memory -/

/-- The activation: `n` is block 0. -/
def aN : Act := { actV with locals := fun v => if v = "n" then some 0 else none }

def XN : Ctx := ⟨LV, aN⟩

/-- `int n;` holding `v`. -/
def nBlk (v : Int) : Block :=
  Mem.setBytes (blk0 (LV.declTy 0 intTy) 4 4 (.object true) .unit none false) 0 ((bytesOfInt 4 v).map .int)
def mInt (v : Int) : Mem := mem1 (nBlk v)

theorem spread_mInt (v : Int) : Spread (mInt v) := by
  intro b blk hb
  simp only [mInt, mem1] at hb
  split at hb
  · cases hb; subst ‹b = 0›; refine ⟨?_, ?_, by decide, rfl⟩ <;> simp [nBlk, Mem.setBytes, blk0]
  · cases hb

/-- The silent steps of `Step` from `s` to `t`. -/
inductive Silent (L : Linked) (E : EnvSpec) (log : List Event) : State → State → Prop
  | refl {s} : Silent L E log s s
  | step {s s' t} : Step L E log s none s' → Silent L E log s' t → Silent L E log s t

/-- A `Step.exprStep`, its `¬ ExprConflict` decided by `ncB`. -/
theorem Silent.red {L E log e r r' e' c k a stk m m' t} (hnc : ncB e = true) (hp : Plug e r r' e')
    (hb : r.isBuiltin = false) (hr : Red ⟨L, a⟩ r m r' m') (h : Silent L E log (.expr e' c k a stk m') t) :
    Silent L E log (.expr e c k a stk m) t :=
  .step (.exprStep (nc_of hnc) (PlugRed.of_plug hb hp) hr) h

theorem Silent.trans {L E log s t u} (h₁ : Silent L E log s t) (h₂ : Silent L E log t u) : Silent L E log s u := by
  induction h₁ with
  | refl => exact h₂
  | step h _ ih => exact .step h (ih h₂)

/-! ### The expressions -/

/-- `n`. -/
def nV : Ast.Expr := .mk (.var (.local "n")) intTy .lvalue default
/-- `n++`. -/
def incN : ExprNode := .incDec false true nV (.signed 32) intTy false
/-- `0`, a null pointer constant converted to `void *`. -/
def nullE : Ast.Expr := rv (.conv .nullToPointer (rv (.intConst 0) intTy) false false []) voidPtrTy
/-- `e != 0` for a `void *` `e`. -/
def neNull (e : Ast.Expr) : ExprNode := .cmp .ne .pointer e nullE false

/-- `n`'s read and write. -/
def rN : Touch := ⟨false, 0, 0, 4, false, false, false, .plain⟩
def wN : Touch := ⟨true, 0, 0, 4, false, false, false, .plain⟩

theorem resolveN {m : Mem} {blk : Block} (hb : m.blocks 0 = some blk) (hl : blk.alive = true)
    (ho : blk.isObject = true) (hs : blk.size = 4) (ha : blk.align = 4) :
    m.Resolve (.blk 0 0 .whole) 4 4 0 0 :=
  .blk hb hl ho (by simp [hs]) (SemTestsCompoundCall.aligned_of _ _ _ 0 4 hb (by simp [ha]) (by decide))

/-- `n++` with `n` holding `v`: the old value, `n` holding `v + 1`. -/
def incMem (v : Int) : Mem := ((mInt v).commit (.blk 0 0 .whole) true).update 0 (Mem.setBytes (nBlk v) 0 ((bytesOfInt 4 (v + 1)).map .int))

/-- **`n++`** with `n` 1 (`Red.incDec`): its value 1, `n` 2. -/
theorem n_inc : Red XN (.op incN intTy [.loc (.blk 0 0 .whole) []]) (mInt 1) (.val (.int 1) [rN, wN]) (incMem 1) :=
  .incDec (c := .int 4 true) (al := 4) (kl := .int) (kc := .int) (r := 2) (x := 1) rfl rfl rfl rfl rfl
    (.ofLoad (.mk (blk := nBlk 1) (resolveN rfl rfl rfl rfl rfl) rfl
      (SemTestsEvalOrder.decode_ints [1, 0, 0, 0] (by decide))) (by simp))
    (by decide) (.mk (resolveN rfl rfl rfl rfl rfl) rfl (by writable_bytes) rfl)
    (by simp [WriteClash])

/-! ### `n = (__builtin_alloca(n++) != 0)` -/

/-- `__builtin_alloca(n++)`, its operand converted to `size_t`. -/
def incOpnd : Ast.Expr := rv (.conv .assign (rv incN intTy) false false []) ulongTy
def allocInc : Ast.Expr := rv (allocaN #[incOpnd]) voidPtrTy
/-- `n = (__builtin_alloca(n++) != 0)`. -/
def assignN : ExprNode := .assign nV (rv (neNull allocInc) intTy)
def assignE : Ast.Expr := rv assignN intTy

/-! ### Shared steps -/

theorem n_loc (m : Mem) : Red XN (.src nV) m (.loc (.blk 0 0 .whole) []) m := .localVar rfl

/-- A conversion of an `int` to `size_t`, as by assignment, of a value
that is one. -/
theorem to_ulong {X : Ctx} (e : Ast.Expr) (he : e.ty = intTy) (v : Int) (hc : convInt X.L.target .ulong v = v)
    (fp : Footprint) (m : Mem) :
    Red X (.op (.conv .assign e false false []) ulongTy [.val (.int v) fp]) m (.val (.int v) fp) m := by
  have := Red.conv (X := X) (k := .assign) (e := e) (cst := false) (fe := false) (rp := []) (ty := ulongTy) (fp := fp) (m := m)
    (Conv.int (k₁ := .int) (k₂ := .ulong) (v := v) (.inr (.inr (.inr (.inl rfl)))) (by rw [he]; rfl) rfl)
  rw [hc] at this; exact this

/-- An allocated block's pointer is not null: no placement puts a block
at address 0 (`Mem.Consistent`). -/
theorem not_mayAlias_null (m : Mem) (b : BlockId) (blk : Block) (hb : m.blocks b = some blk) :
    ¬ Mem.MayAlias m (.blk b 0 .whole) (.addr 0) := by
  rintro ⟨pl, ⟨hc, -⟩, h⟩
  have := (hc.1 b blk hb).2.1
  simp [Mem.locOf] at h
  omega

theorem noConflict_nil_right (g : Footprint) : NoConflict [g, []] := by
  rintro i j f f' hij hf hf' ⟨x, hx, y, hy, -⟩
  match i, j, hf, hf' with
  | 1, _, hf, _ => cases hf; cases hx
  | _, 1, _, hf' => cases hf'; cases hy
  | 0, 0, _, _ => exact hij rfl
  | _ + 2, _, hf, _ => cases hf
  | _, _ + 2, _, hf' => cases hf'

/-- **The allocation is not null** (`Red.ptrEq`, `Mem.PtrEq.unknownNe`):
the comparison gives 1, recording that the block is not at 0. -/
theorem ne_null {X : Ctx} (m : Mem) (b : BlockId) (blk : Block) (hb : m.blocks b = some blk) (ha : blk.alive = true)
    (hn : blk.addr = none) (a : Ast.Expr) (f : Footprint) :
    Red X (.op (neNull a) intTy [.val (.ptr (.blk b 0 .whole)) f, .val (.ptr (.addr 0)) []]) m
      (.val (.int 1) (f ++ [])) (m.observe (.blk b 0 .whole) (.addr 0) false) :=
  .ptrEq (r := false) (.inr rfl) (noConflict_nil_right f)
    (.unknownNe ⟨blk, hb, ha⟩ trivial (fun _ _ _ _ _ h => by cases h.2) (.inl (by simp [Mem.ptrAddr, Mem.norm, hb, ha, hn]))
      (not_mayAlias_null m b blk hb))

/-- `nullE`, from its source: the constant 0 converted to a null pointer. -/
def nullConvN : ExprNode := .conv .nullToPointer (rv (.intConst 0) intTy) false false []

/-! ### `n = (__builtin_alloca(n++) != 0)`, run -/

def mI : Mem := incMem 1
def mA : Mem := (mI.alloc (vlaBytes 1) allocaAlign .untyped (.object true) .unit false).1
def mO : Mem := mA.observe (.blk 1 0 .whole) (.addr 0) false
def nTwo : Block := Mem.setBytes (nBlk 1) 0 ((bytesOfInt 4 2).map .int)
def mF : Mem := (mO.commit (.blk 0 0 .whole) true).update 0 (Mem.setBytes nTwo 0 ((bytesOfInt 4 1).map .int))

theorem spread_mI : Spread mI := spread_set (mInt 1) 0 (nBlk 1) _ (spread_mInt 1) rfl

theorem placeable_mA : ∃ pl, Mem.Consistent mA pl :=
  placeable mI 1 16 _ rfl spread_mI (by decide) (by decide) (by decide)

theorem n_assign (f : Footprint) (hw : ¬ WriteClash ([] ++ f) wN) :
    Red XN (.op assignN intTy [.loc (.blk 0 0 .whole) [], .val (.int 1) f]) mO (.val (.int 1) ([] ++ f ++ [wN])) mF :=
  .assign (c := .int 4 true) (al := 4) rfl rfl (SemTestsCompoundCall.noConflict_nil_left _)
    (.mk (blk := nTwo) (resolveN rfl rfl rfl rfl rfl) rfl (by writable_bytes) rfl) hw

/-- The footprint of the assignment's value: the increment's read and
write, settled by the call, and the store. -/
def fpA : Footprint := Footprint.settleCall [rN, wN] ++ [wN]

/-- The steps of `assign_alloca_inc`. -/
theorem assign_alloca_inc_run (E : EnvSpec) (log : List Event) (stk : List Frame) (t : State)
    (h : Silent LV E log (.expr (.val (.int 1) fpA) .discard (.endBlock [0, 1] .stop) aN stk mF) t) :
    Silent LV E log (.expr (.src assignE) .discard (.endBlock [0] .stop) aN stk (mInt 1)) t := by
  -- `n = _`, `n`, `_ != 0`, `__builtin_alloca(_)`, the conversion, `n++`, `n`.
  refine Silent.red (by decide) .here rfl (.unfold rfl) ?_
  refine Silent.red (by decide) (.kid (i := 0) rfl .here) rfl (n_loc _) ?_
  refine Silent.red (by decide) (.kid (i := 1) rfl .here) rfl (.unfold rfl) ?_
  refine Silent.red (by decide) (.kid (i := 1) rfl <| .kid (i := 0) rfl .here) rfl (.allocaUnfold isAlloca) ?_
  refine Silent.red (by decide) (.kid (i := 1) rfl <| .kid (i := 0) rfl <| .kid (i := 0) rfl .here) rfl (.unfold rfl) ?_
  refine Silent.red (by decide) (.kid (i := 1) rfl <| .kid (i := 0) rfl <| .kid (i := 0) rfl <| .kid (i := 0) rfl .here)
    rfl (.unfold rfl) ?_
  refine Silent.red (by decide) (.kid (i := 1) rfl <| .kid (i := 0) rfl <| .kid (i := 0) rfl <| .kid (i := 0) rfl <|
    .kid (i := 0) rfl .here) rfl (n_loc _) ?_
  -- `n++` reads 1 and stores 2; its value converted to `size_t`.
  refine Silent.red (by decide) (.kid (i := 1) rfl <| .kid (i := 0) rfl <| .kid (i := 0) rfl <| .kid (i := 0) rfl .here)
    rfl n_inc ?_
  refine Silent.red (by decide) (.kid (i := 1) rfl <| .kid (i := 0) rfl <| .kid (i := 0) rfl .here)
    rfl (to_ulong _ rfl 1 (by decide) _ _) ?_
  -- The allocation: block 1, the operand's accesses settled.
  refine .step (.alloca (nc_of (by decide)) isAlloca rfl (.kid (i := 1) rfl <| .kid (i := 0) rfl .here) placeable_mA) ?_
  -- The null pointer constant, and the comparison.
  refine Silent.red (by decide) (.kid (i := 1) rfl <| .kid (i := 1) rfl .here) rfl (.unfold rfl) ?_
  refine Silent.red (by decide) (.kid (i := 1) rfl <| .kid (i := 1) rfl <| .kid (i := 0) rfl .here) rfl .intConst ?_
  refine Silent.red (by decide) (.kid (i := 1) rfl <| .kid (i := 1) rfl .here) rfl (.conv .nullInt) ?_
  refine Silent.red (by decide) (.kid (i := 1) rfl .here) rfl (ne_null mA 1 _ rfl rfl rfl _ _) ?_
  -- The store of 1 into `n`.
  refine Silent.red (by decide) .here rfl (n_assign _ (by unfold WriteClash Footprint.settleCall; decide)) ?_
  exact h

/-- **`n = (__builtin_alloca(n++) != 0)` stores 1**, from its source
expression, with `n` 1: `n++` reads 1 and stores 2 (`Red.incDec`), its
value converted to `size_t` is `alloca`'s operand, the allocation (block
1) settles the increment's accesses (`Step.alloca`, C17 6.5.2.2p10), the
pointer is not null (`ne_null`), and the assignment stores the
comparison's 1 into `n` (`Red.assign`): its store does not clash with
the settled write of `n++` (C17 6.5p2, 6.5.16p3, `WriteClash`), which an
unsettled one would (`alloca_operand_rmw_settled`). The block left at
the end is 1: the allocation's, added to the function's outermost
block. -/
theorem assign_alloca_inc (E : EnvSpec) (log : List Event) (stk : List Frame) :
    (∃ fp, Silent LV E log (.expr (.src assignE) .discard (.endBlock [0] .stop) aN stk (mInt 1))
        (.expr (.val (.int 1) fp) .discard (.endBlock [0, 1] .stop) aN stk mF)) ∧
      ∃ blk, mF.blocks 0 = some blk ∧ Mem.getBytes blk 0 4 = (bytesOfInt 4 1).map .int :=
  ⟨⟨_, assign_alloca_inc_run E log stk _ .refl⟩, _, rfl, by decide⟩

/-- **`n = (__builtin_alloca(n++) != 0)` has no clash**: the store to `n`
does not clash with `n++`'s write once the call has settled it
(`Footprint.settleCall`, C17 6.5.2.2p10: a sequence point before the
call), where it would with the write unsettled (`WriteClash`, 6.5p2);
and the expression, run from its source with `n` 1, stores 1
(`assign_alloca_inc`). -/
theorem alloca_operand_rmw_settled (E : EnvSpec) (log : List Event) (stk : List Frame) :
    ¬ WriteClash (Footprint.settleCall [rN, wN]) wN ∧ WriteClash [rN, wN] wN ∧
      (∃ fp, Silent LV E log (.expr (.src assignE) .discard (.endBlock [0] .stop) aN stk (mInt 1))
        (.expr (.val (.int 1) fp) .discard (.endBlock [0, 1] .stop) aN stk mF)) ∧
      ∃ blk, mF.blocks 0 = some blk ∧ Mem.getBytes blk 0 4 = (bytesOfInt 4 1).map .int :=
  ⟨by unfold WriteClash Footprint.settleCall; decide, by unfold WriteClash; decide, assign_alloca_inc E log stk⟩

/-! ### `n++ + (__builtin_alloca(1) != 0)` -/

theorem spread_update (m : Mem) (b : BlockId) (blk : Block) (h : Spread m) (hb : b < 1048576)
    (hs : blk.size ≤ 1048576) (ha : blk.align ∣ 1048576) (hn : blk.addr = none) : Spread (m.update b blk) := by
  intro b' blk' hb'
  simp only [Mem.update] at hb'
  split at hb'
  · cases hb'; subst ‹b' = b›; exact ⟨hs, ha, hb, hn⟩
  · exact h b' blk' hb'

/-- `n` holding 1, after `n++` from 0. -/
def nOne : Block := Mem.setBytes (nBlk 0) 0 ((bytesOfInt 4 1).map .int)
/-- `n++`'s store deferred: `n`'s old bytes back, the new ones pending
(`Red.defer`). -/
def nBack : Block := Mem.setBytes nOne 0 (Mem.getBytes (nBlk 0) 0 4)
def mDef : Mem := (incMem 0).update 0 nBack
def stN : PendStore := ⟨0, 0, Mem.getBytes nOne 0 4, true⟩
/-- The store made (`Red.pendFire`). -/
def mSet : Mem := mDef.update 0 (Mem.setBytes nBack 0 stN.bytes)

/-- **`n++`** with `n` 0: its value 0, `n` 1. -/
theorem n_inc0 : Red XN (.op incN intTy [.loc (.blk 0 0 .whole) []]) (mInt 0) (.val (.int 0) [rN, wN]) (incMem 0) :=
  .incDec (c := .int 4 true) (al := 4) (kl := .int) (kc := .int) (r := 1) (x := 0) rfl rfl rfl rfl rfl
    (.ofLoad (.mk (blk := nBlk 0) (resolveN rfl rfl rfl rfl rfl) rfl
      (SemTestsEvalOrder.decode_ints [0, 0, 0, 0] (by decide))) (by simp))
    (by decide) (.mk (resolveN rfl rfl rfl rfl rfl) rfl (by writable_bytes) rfl)
    (by simp [WriteClash])

/-- **`n++` reads 0 and its store is deferred** (`Red.defer`): a
read-modify-write's (`PendStore.rmw`). -/
theorem n_defer : Red XN (.op incN intTy [.loc (.blk 0 0 .whole) []]) (mInt 0) (.pend stN (.val (.int 0) [rN, wN])) mDef :=
  .defer rfl (fun _ h => by cases h) n_inc0 rfl rfl rfl rfl rfl

/-- `__builtin_alloca(1)`, and `n++ + (__builtin_alloca(1) != 0)`. -/
def alloc1 : Ast.Expr := rv (allocaN #[oneUE]) voidPtrTy
def plusN : ExprNode := .arith .add (.signed 32) (rv incN intTy) (rv (neNull alloc1) intTy) false
def plusE : Ast.Expr := rv plusN intTy

/-- The state with `n++`'s store pending and `alloca`'s operand `s`
evaluated, and the same once the store is made. -/
def sPend (s : Int) : RExpr :=
  .op plusN intTy [.pend stN (.val (.int 0) [rN, wN]),
    .op (neNull alloc1) intTy [.op (allocaN #[oneUE]) voidPtrTy [.val (.int s) []], .src nullE]]
def sFired (s : Int) : RExpr :=
  .op plusN intTy [.val (.int 0) [rN, wN],
    .op (neNull alloc1) intTy [.op (allocaN #[oneUE]) voidPtrTy [.val (.int s) []], .src nullE]]

/-- From the source to `sPend 1`: `n++` reads 0 and defers its store
(`n_defer`), and `alloca`'s operand, `1` converted to `size_t`, is
evaluated: the call is ready. -/
theorem plus_to_pend (E : EnvSpec) (log : List Event) (k : Cont) (stk : List Frame) (t : State)
    (h : Silent LV E log (.expr (sPend 1) .discard k aN stk mDef) t) :
    Silent LV E log (.expr (.src plusE) .discard k aN stk (mInt 0)) t := by
  refine Silent.red (by decide) .here rfl (.unfold rfl) ?_
  refine Silent.red (by decide) (.kid (i := 0) rfl .here) rfl (.unfold rfl) ?_
  refine Silent.red (by decide) (.kid (i := 0) rfl <| .kid (i := 0) rfl .here) rfl (n_loc _) ?_
  refine Silent.red (by decide) (.kid (i := 0) rfl .here) rfl n_defer ?_
  refine Silent.red (by decide) (.kid (i := 1) rfl .here) rfl (.unfold rfl) ?_
  refine Silent.red (by decide) (.kid (i := 1) rfl <| .kid (i := 0) rfl .here) rfl (.allocaUnfold isAlloca) ?_
  refine Silent.red (by decide) (.kid (i := 1) rfl <| .kid (i := 0) rfl <| .kid (i := 0) rfl .here) rfl (.unfold rfl) ?_
  refine Silent.red (by decide) (.kid (i := 1) rfl <| .kid (i := 0) rfl <| .kid (i := 0) rfl <| .kid (i := 0) rfl .here)
    rfl .intConst ?_
  refine Silent.red (by decide) (.kid (i := 1) rfl <| .kid (i := 0) rfl <| .kid (i := 0) rfl .here)
    rfl (to_ulong _ rfl 1 (by decide) _ _) ?_
  exact h

theorem nBack_live : mDef.blocks 0 = some nBack := rfl

theorem pend_fire (E : EnvSpec) (log : List Event) (k : Cont) (stk : List Frame) (s : Int)
    (hnc : ncB (sPend s) = true) :
    Step LV E log (.expr (sPend s) .discard k aN stk mDef) none (.expr (sFired s) .discard k aN stk mSet) :=
  .exprStep (nc_of hnc) (PlugRed.of_plug rfl (.kid (i := 0) rfl .here)) (.pendFire nBack_live rfl)

theorem spread_mSet : Spread mSet := by
  refine spread_update _ _ _ (spread_update _ _ _ (spread_set (mInt 0) 0 (nBlk 0) _ (spread_mInt 0) rfl)
    (by decide) ?_ ?_ rfl) (by decide) ?_ ?_ rfl <;> simp [nBack, nOne, nBlk, Mem.setBytes, blk0]

theorem placeable_mSet : ∃ pl, Mem.Consistent (mSet.alloc (vlaBytes 1) allocaAlign .untyped (.object true) .unit false).1 pl :=
  placeable mSet 1 16 _ rfl spread_mSet (by decide) (by decide) (by decide)

/-- **`n++ + (__builtin_alloca(1) != 0)`: the store of `n++` is made
before the allocation**, from the source expression with `n` 0 (C17
6.5.2.4p2: with respect to the indeterminately sequenced call, `n++` is
a single evaluation; 6.5.2.2p10). `n++` reads 0 and defers its store,
and `alloca`'s operand is evaluated (`plus_to_pend`): the call is ready
with the read-modify-write open (`RExpr.rmwOpen`), and no step from
there allocates (none adds a block to the function's outermost block:
`Step.alloca` asks `rmwOpen = false`). The store is made
(`Red.pendFire`: `n` holds 1), and then the allocation steps (block 1). -/
theorem alloca_waits_rmw (E : EnvSpec) (log : List Event) (stk : List Frame) :
    Silent LV E log (.expr (.src plusE) .discard (.endBlock [0] .stop) aN stk (mInt 0))
        (.expr (sPend 1) .discard (.endBlock [0] .stop) aN stk mDef) ∧
      RExpr.rmwOpen (sPend 1) = true ∧
      (∀ l e' b m', ¬ Step LV E log (.expr (sPend 1) .discard (.endBlock [0] .stop) aN stk mDef) l
        (.expr e' .discard (.endBlock [0, b] .stop) aN stk m')) ∧
      Step LV E log (.expr (sPend 1) .discard (.endBlock [0] .stop) aN stk mDef) none
        (.expr (sFired 1) .discard (.endBlock [0] .stop) aN stk mSet) ∧
      (∃ blk, mSet.blocks 0 = some blk ∧ Mem.getBytes blk 0 4 = (bytesOfInt 4 1).map .int) ∧
      Step LV E log (.expr (sFired 1) .discard (.endBlock [0] .stop) aN stk mSet) none
        (.expr (.op plusN intTy [.val (.int 0) [rN, wN],
            .op (neNull alloc1) intTy [.val (.ptr (.blk 1 0 .whole)) [], .src nullE]]) .discard
          (.endBlock [0, 1] .stop) aN stk (mSet.alloc (vlaBytes 1) allocaAlign .untyped (.object true) .unit false).1) := by
  refine ⟨plus_to_pend E log _ stk _ .refl, rfl, fun l e' b m' h => ?_, pend_fire E log _ stk 1 (by decide), ⟨_, rfl, by decide⟩,
    .alloca (nc_of (by decide)) isAlloca rfl (.kid (i := 1) rfl <| .kid (i := 0) rfl .here) placeable_mSet⟩
  cases h
  all_goals exact absurd ‹RExpr.rmwOpen _ = false› (by decide)

/-! ### The undefined allocation waits for the store too -/

theorem mem_one {α} {i : Nat} {k x : α} (h : [x][i]? = some k) : k = x := by
  have := List.mem_of_getElem? h; simpa using this

theorem mem_two {α} {i : Nat} {k x y : α} (h : [x, y][i]? = some k) : k = x ∨ k = y := by
  have := List.mem_of_getElem? h; simpa using this

/-- Revealing addresses keeps a live block live. -/
theorem alive_revealMore {m m₁ : Mem} (h : Mem.RevealMore m m₁) {b : BlockId} {blk : Block}
    (hb : m.blocks b = some blk) (ha : blk.alive = true) : ∃ blk', m₁.blocks b = some blk' ∧ blk'.alive = true := by
  induction h generalizing blk with
  | refl => exact ⟨_, hb, ha⟩
  | @step _ _ _ b' a' hr _ ih =>
    cases hr with
    | known => exact ih hb ha
    | fresh hb' _ _ _ =>
      by_cases hbb : b = b'
      · subst hbb; cases hb.symm.trans hb'
        exact ih (blk := { blk with addr := some a' }) (by simp [Mem.update]) ha
      · exact ih (by simp [Mem.update, hbb, hb]) ha
  | dead hr _ ih =>
    cases hr with
    | known => exact ih hb ha
    | @fresh b' _ _ _ _ hb' hd _ _ =>
      by_cases hbb : b = b'
      · subst hbb; cases hb.symm.trans hb'; simp [ha] at hd
      · exact ih (by simp [Mem.update, hbb, hb]) ha
    | none => exact ih hb ha
    | other => exact ih hb ha

/-- The positions of `sPend s`. -/
theorem sPend_plug {s : Int} {r r' e' : RExpr} (h : Plug (sPend s) r r' e') :
    r = sPend s ∨ r = .pend stN (.val (.int 0) [rN, wN]) ∨ r = .val (.int 0) [rN, wN] ∨
      r = .op (neNull alloc1) intTy [.op (allocaN #[oneUE]) voidPtrTy [.val (.int s) []], .src nullE] ∨
      r = .op (allocaN #[oneUE]) voidPtrTy [.val (.int s) []] ∨ r = .val (.int s) [] ∨ r = .src nullE := by
  cases h with
  | here => exact .inl rfl
  | kid hi hp =>
    rcases mem_two hi with rfl | rfl
    · cases hp with
      | here => exact .inr (.inl rfl)
      | pend hp => cases hp; exact .inr (.inr (.inl rfl))
    · cases hp with
      | here => exact .inr (.inr (.inr (.inl rfl)))
      | kid hi hp =>
        rcases mem_two hi with rfl | rfl
        · cases hp with
          | here => exact .inr (.inr (.inr (.inr (.inl rfl))))
          | kid hi hp => cases mem_one hi; cases hp; exact .inr (.inr (.inr (.inr (.inr (.inl rfl)))))
        · cases hp; exact .inr (.inr (.inr (.inr (.inr (.inr rfl)))))

/-- **With the store pending, an unplaceable `alloca` is not undefined
yet**: `sPend (2 ^ 47)`, otherwise `alloca_waits_rmw`'s state, has no
step to `.wrong`: `Step.allocaUB` asks `rmwOpen = false` (C17 6.5.2.4p2:
the update of `n++` is before the call), and no other rule applies. -/
theorem pend_huge_not_ub (E : EnvSpec) (log : List Event) (k : Cont) (stk : List Frame) :
    ¬ Step LV E log (.expr (sPend (2 ^ 47)) .discard k aN stk mDef) none .wrong := by
  intro h
  cases h
  case allocaUB => exact absurd ‹RExpr.rmwOpen _ = false› (by decide)
  case exprConflictUB hc => exact nc_of (by decide) hc
  case call hc => cases hc <;> rcases sPend_plug ‹Plug _ _ _ _› with h | h | h | h | h | h | h <;> cases h
  all_goals
    rcases sPend_plug ‹Plug _ _ _ _› with h | h | h | h | h | h | h <;> cases h
  case exprUB.inr.inl.refl => exact ‹¬ ∃ _ _, _› ⟨_, _, Red.pendFire nBack_live rfl⟩
  case exprUBSome.inr.inl.refl =>
    cases ‹RedUB _ _ _›
    case placed =>
      obtain ⟨_, hb', ha'⟩ := alive_revealMore ‹Mem.RevealMore _ _› nBack_live rfl
      exact ‹¬ ∃ _ _, _› ⟨_, _, Red.pendFire hb' ha'⟩
    all_goals first
      | (simp_all [RedReadsPick, readTarget, accessed, bfAccessed, vaAccessed]; done)
      | (cases ‹NullptrRedex _›; done)
      | (cases ‹BFRedex _ _ _›; done)
  all_goals first
    | (cases ‹RedUB _ _ _› <;> first
        | (simp_all [RedInSlice, NodeInSlice, bitWidthOk, sPend, neNull, plusN, allocaN, accessed, bfAccessed, vaAccessed, compoundLhs, RExpr.done]; done)
        | (cases ‹NullptrRedex _›; done)
        | (simp [BFRedex, sPend, plusN, neNull, allocaN] at *; done)
        | (cases ‹BFRedex _ _ _›; done))
    | (cases ‹AtomicUBSome _ _ _›; done)
    | (cases ‹VolRedex _ _ _›; done)
    | (simp [AtomicRedex, AtomicNodeIn, sPend, plusN, neNull, allocaN] at *; done)
    | (simp_all [RedInSlice, NodeInSlice, bitWidthOk, sPend, plusN, neNull, allocaN, accessed, bfAccessed, vaAccessed, compoundLhs, AggNodeIn, RExpr.done]; done)

/-- **Once the store is made, it is undefined** (`Step.allocaUB`, no
placement holds `2 ^ 47` bytes): `sPend (2 ^ 47)` makes the store
(`Red.pendFire`), and `sFired (2 ^ 47)` goes `.wrong`. -/
theorem fired_huge_ub (E : EnvSpec) (log : List Event) (k : Cont) (stk : List Frame) :
    Step LV E log (.expr (sPend (2 ^ 47)) .discard k aN stk mDef) none (.expr (sFired (2 ^ 47)) .discard k aN stk mSet) ∧
      Step LV E log (.expr (sFired (2 ^ 47)) .discard k aN stk mSet) none .wrong := by
  refine ⟨pend_fire E log k stk _ (by decide), .allocaUB isAlloca (.kid (i := 1) rfl <| .kid (i := 0) rfl (.here (r' := .hole [])))
    (by simp [RExpr.done]) ?_ rfl⟩
  rintro ⟨n, fp', hk, h⟩
  cases hk
  exact huge_unplaceable _ _ _ _ (by simp [vlaBytes]) h

/-- **An unplaceable `alloca` is undefined only once the pending store is
made**: in `n++ + (__builtin_alloca(2 ^ 47) != 0)`'s state with `n++`'s
store pending and the call ready (`sPend (2 ^ 47)`), no step goes
`.wrong` (`pend_huge_not_ub`: `Step.allocaUB` asks `rmwOpen = false`);
the store is made, and then the same operand is undefined
(`fired_huge_ub`). -/
theorem alloca_ub_after_rmw (E : EnvSpec) (log : List Event) (k : Cont) (stk : List Frame) :
    RExpr.rmwOpen (sPend (2 ^ 47)) = true ∧
      ¬ Step LV E log (.expr (sPend (2 ^ 47)) .discard k aN stk mDef) none .wrong ∧
      Step LV E log (.expr (sPend (2 ^ 47)) .discard k aN stk mDef) none (.expr (sFired (2 ^ 47)) .discard k aN stk mSet) ∧
      Step LV E log (.expr (sFired (2 ^ 47)) .discard k aN stk mSet) none .wrong :=
  ⟨rfl, pend_huge_not_ub E log k stk, fired_huge_ub E log k stk⟩

/-! #### `return __builtin_alloca(8) != 0;` -/

/-- `__builtin_alloca(8) != 0`, the frontend's expression of
`int f(void) { return __builtin_alloca(8) != 0; }`, source positions
aside (`alloca_return8_frontend`). -/
def ret8E : Ast.Expr := rv (neNull (rv (allocaN #[eightE]) voidPtrTy)) intTy

/-- The memory with `n` (block 0) and the allocation (block 1). -/
def mRet : Mem := ((mInt 1).alloc (vlaBytes 8) allocaAlign .untyped (.object true) .unit false).1

theorem placeable_mRet : ∃ pl, Mem.Consistent mRet pl :=
  placeable (mInt 1) 8 16 _ rfl (spread_mInt 1) (by decide) (by decide) (by decide)

/-- **`return __builtin_alloca(8) != 0;` returns 1**, from the return
statement with the frontend's expression (`alloca_return8_frontend`):
the node unfolds to its operand (`Red.allocaUnfold`), the `int` constant
8 is converted to `size_t` as by assignment (C17 6.5.2.2p7), the call
allocates a new block (1) of 8 bytes at 16, added to the function's
outermost block (`Step.alloca`), its pointer compares unequal to the
null pointer (`Red.ptrEq`, C17 6.5.9p3, p6), and the function returns
the comparison's 1 (`Step.retV`, C17 6.8.6.4p3). -/
theorem alloca_return8_steps (E : EnvSpec) (log : List Event) (stk : List Frame) :
    Silent LV E log (.stmt (.ret (some ret8E)) (.endBlock [0] .stop) aN stk (mInt 1))
      (.ret (.int 1) (.endBlock [0, 1] .stop) aN stk (mRet.observe (.blk 1 0 .whole) (.addr 0) false)) := by
  refine .step .retSome ?_
  refine Silent.red (by decide) .here rfl (.unfold rfl) ?_
  refine Silent.red (by decide) (.kid (i := 0) rfl .here) rfl (.allocaUnfold isAlloca) ?_
  refine Silent.red (by decide) (.kid (i := 0) rfl <| .kid (i := 0) rfl .here) rfl (.unfold rfl) ?_
  refine Silent.red (by decide) (.kid (i := 0) rfl <| .kid (i := 0) rfl <| .kid (i := 0) rfl .here) rfl .intConst ?_
  refine Silent.red (by decide) (.kid (i := 0) rfl <| .kid (i := 0) rfl .here) rfl (to_ulong _ rfl 8 (by decide) _ _) ?_
  refine .step (.alloca (nc_of (by decide)) isAlloca rfl (.kid (i := 0) rfl .here) placeable_mRet) ?_
  refine Silent.red (by decide) (.kid (i := 1) rfl .here) rfl (.unfold rfl) ?_
  refine Silent.red (by decide) (.kid (i := 1) rfl <| .kid (i := 0) rfl .here) rfl .intConst ?_
  refine Silent.red (by decide) (.kid (i := 1) rfl .here) rfl (.conv .nullInt) ?_
  refine Silent.red (by decide) .here rfl (ne_null mRet 1 _ rfl rfl rfl _ _) ?_
  exact .step (.retV (fun h => by cases h)) .refl

/-! #### `u.i += (u.s = 1, flag ? (__builtin_alloca(1) != 0) : 2147483647)` -/

def shortTy : QualType := .mk (.int .short) {} none

/-- `union u { int i; short s; }`, entry 1 of the unit's table (entry 0
is the frontend's `__va_list_tag`, which `ptComp` stands in for, unused;
`alloca_arm_frontend`). -/
def usComp : Composite :=
  { tag := some "u", isUnion := true,
    members := #[{ name := some "i", type := intTy, offset := 0, align := 4 },
      { name := some "s", type := shortTy, offset := 0, align := 2 }],
    size := 4, align := 4, complete := true, hasFlexibleArray := false, packed := false }

def usTy : QualType := .mk (.composite 1) {} none

/-- `u`, `u.i` and `u.s`. -/
def uV : Ast.Expr := .mk (.var (.local "u")) usTy .lvalue default
def uI : Ast.Expr := .mk (.member uV 1 0) intTy .lvalue default
def uS : Ast.Expr := .mk (.member uV 1 1) shortTy .lvalue default
/-- `u.s = 1`. -/
def oneS : Ast.Expr := rv (.conv .assign (rv (.intConst 1) intTy) false false []) shortTy
def asgS : Ast.Expr := rv (.assign uS oneS) shortTy
/-- `flag ? (__builtin_alloca(1) != 0) : 2147483647`, `flag` the `int` constant `f`. -/
def armE (f : Int) : Ast.Expr :=
  rv (.cond (rv (.intConst f) intTy) (rv (neNull alloc1) intTy) (rv (.intConst 2147483647) intTy)) intTy
/-- `(u.s = 1, flag ? (__builtin_alloca(1) != 0) : 2147483647)`. -/
def rhsU (f : Int) : Ast.Expr := rv (.comma asgS (armE f)) intTy
/-- `u.i += (u.s = 1, flag ? (__builtin_alloca(1) != 0) : 2147483647)`. -/
def cU (f : Int) : ExprNode := .compoundAssign .add (.signed 32) uI (rhsU f) intTy .usualArith .assign false
def cE (f : Int) : Ast.Expr := rv (cU f) intTy

/-- The unit with `usComp`, and a function whose `union u u` is block 0. -/
def LS : Linked := { LV with units := [{ unitV #[] with composites := #[SemTestsStructs.ptComp, usComp] }] }
def aU : Act := { actV with locals := fun v => if v = "u" then some 0 else none }
def XU : Ctx := ⟨LS, aU⟩

/-- `union u u;` holding `v` in `u.i`, and holding 0. -/
def uBlkI (v : Int) : Block :=
  Mem.setBytes (blk0 (LS.declTy 0 usTy) 4 4 (.object true) .unit none false) 0 ((bytesOfInt 4 v).map .int)
def uM : Mem := mem1 (uBlkI 0)

theorem resolveU {m : Mem} {blk : Block} {sz al : Nat} (hb : m.blocks 0 = some blk) (hl : blk.alive = true)
    (ho : blk.isObject = true) (hs : blk.size = 4) (ha : blk.align = 4) (hsz : sz ≤ 4) (hal : al ∣ 4) :
    m.Resolve (.blk 0 0 .whole) sz al 0 0 :=
  .blk hb hl ho (by simp [hs]; omega) (SemTestsCompoundCall.aligned_of _ _ _ 0 al hb (by simp [ha]; exact hal) (by simp))

theorem u_loc (m : Mem) : Red XU (.src uV) m (.loc (.blk 0 0 .whole) []) m := .localVar rfl

/-- The `int` constant 1 converted to `short` as by assignment. -/
theorem to_short (e : Ast.Expr) (he : e.ty = intTy) (fp : Footprint) (m : Mem) :
    Red XU (.op (.conv .assign e false false []) shortTy [.val (.int 1) fp]) m (.val (.int 1) fp) m :=
  Red.conv (Conv.int (k₁ := .int) (k₂ := .short) (v := 1) (.inr (.inr (.inr (.inl rfl)))) (by rw [he]; rfl) rfl)

/-- `u` after `u.s = 1`. -/
def mU : Mem := uM.update 0 (Mem.setBytes (uBlkI 0) 0 ((bytesOfInt 2 1).map .int))

theorem spread_uM : Spread uM := by
  intro b blk hb
  simp only [uM, mem1] at hb
  split at hb
  · cases hb; subst ‹b = 0›; refine ⟨?_, ?_, by decide, rfl⟩ <;> simp [uBlkI, Mem.setBytes, blk0]
  · cases hb

theorem placeable_mU : ∃ pl, Mem.Consistent (mU.alloc (vlaBytes 1) allocaAlign .untyped (.object true) .unit false).1 pl :=
  placeable mU 1 16 _ rfl (spread_update _ _ _ spread_uM (by decide) (by simp [uBlkI, Mem.setBytes, blk0])
    (by simp [uBlkI, Mem.setBytes, blk0]) rfl) (by decide) (by decide) (by decide)


/-- **flag 0: the held zero survives the comma's store**, and the
result is `INT_MAX` (`2147483647`): the compound steps on the bytes it
read before `u.s = 1` (`Red.compoundHeld`): `0 + 2147483647`, stored
into `u.i`, not `.wrong` (C17 6.7.2.1p16, 6.5p2, 6.5.16p3, 6.5.16.2p3:
the read of `u.i` is unsequenced with the right operand's store). -/
theorem arm_flag0 (E : EnvSpec) (log : List Event) (stk : List Frame) :
    ∃ fp m, Silent LS E log (.expr (.src (cE 0)) .discard (.endBlock [0] .stop) aU stk uM)
      (.expr (.val (.int 2147483647) fp) .discard (.endBlock [0] .stop) aU stk m) ∧
      ∃ blk, m.blocks 0 = some blk ∧ Mem.getBytes blk 0 4 = (bytesOfInt 4 2147483647).map .int := by
  refine ⟨?fp, ?m, ?run, ?mem⟩
  case run =>
    -- Before an arm is chosen: `u.i` designates block 0 and the compound reads it early,
    -- 0 (`Red.compoundRead`; the untaken `alloca` allows it); `u.s = 1` stores, the comma
    -- settles it, and the condition `flag` is evaluated (`Red.condL`).
    refine Silent.red (by decide) .here rfl (.unfold rfl) ?_
    refine Silent.red (by decide) (.kid (i := 0) rfl .here) rfl (.unfold rfl) ?_
    refine Silent.red (by decide) (.kid (i := 0) rfl <| .kid (i := 0) rfl .here) rfl (u_loc _) ?_
    refine Silent.red (by decide) (.kid (i := 0) rfl .here) rfl
      (.member (mb := { name := some "i", type := intTy, offset := 0, align := 4 }) (sz := 4) rfl rfl
        (.blk (off := 0) rfl rfl rfl (by decide) (by decide) (by decide)) (by decide)
        (.blk (k := 0) (off := 0) rfl rfl rfl (by decide) (by decide) (by decide))) ?_
    refine Silent.red (by decide) .here rfl
      (.compoundRead rfl rfl rfl rfl rfl
        (by rintro (⟨_, _, _, _, _, _, _, _, hp, _⟩ | ⟨_, _, _, _, _, _, _, _, _, hp, _⟩) <;> cases hp)
        (.ofLoad (.mk (blk := uBlkI 0) (resolveU rfl rfl rfl rfl rfl (by decide) (by decide)) rfl
          (SemTestsEvalOrder.decode_ints [0, 0, 0, 0] (by decide))) (by simp)) rfl rfl rfl) ?_
    -- `u.s = 1`
    refine Silent.red (by decide) (.kid (i := 1) rfl .here) rfl (.unfold rfl) ?_
    refine Silent.red (by decide) (.kid (i := 1) rfl <| .kid (i := 0) rfl .here) rfl (.unfold rfl) ?_
    refine Silent.red (by decide) (.kid (i := 1) rfl <| .kid (i := 0) rfl <| .kid (i := 0) rfl .here) rfl (.unfold rfl) ?_
    refine Silent.red (by decide) (.kid (i := 1) rfl <| .kid (i := 0) rfl <| .kid (i := 0) rfl <| .kid (i := 0) rfl .here)
      rfl (u_loc _) ?_
    refine Silent.red (by decide) (.kid (i := 1) rfl <| .kid (i := 0) rfl <| .kid (i := 0) rfl .here) rfl
      (.member (mb := { name := some "s", type := shortTy, offset := 0, align := 2 }) (sz := 4) rfl rfl
        (.blk (off := 0) rfl rfl rfl (by decide) (by decide) (by decide)) (by decide)
        (.blk (k := 0) (off := 0) rfl rfl rfl (by decide) (by decide) (by decide))) ?_
    refine Silent.red (by decide) (.kid (i := 1) rfl <| .kid (i := 0) rfl <| .kid (i := 1) rfl .here) rfl (.unfold rfl) ?_
    refine Silent.red (by decide) (.kid (i := 1) rfl <| .kid (i := 0) rfl <| .kid (i := 1) rfl <| .kid (i := 0) rfl .here)
      rfl .intConst ?_
    refine Silent.red (by decide) (.kid (i := 1) rfl <| .kid (i := 0) rfl <| .kid (i := 1) rfl .here) rfl
      (to_short _ rfl _ _) ?_
    refine Silent.red (by decide) (.kid (i := 1) rfl <| .kid (i := 0) rfl .here) rfl
      (.assign (c := .int 2 true) (al := 2) rfl rfl (SemTestsCompoundCall.noConflict_nil_left _)
        (.mk (blk := uBlkI 0) (resolveU rfl rfl rfl rfl rfl (by decide) (by decide)) rfl (by writable_bytes) rfl) (by simp [WriteClash])) ?_
    -- the comma, the condition
    refine Silent.red (by decide) (.kid (i := 1) rfl .here) rfl (.commaL rfl) ?_
    refine Silent.red (by decide) (.kid (i := 1) rfl <| .seqd .here) rfl (.unfold rfl) ?_
    refine Silent.red (by decide) (.kid (i := 1) rfl <| .seqd <| .kid (i := 0) rfl .here) rfl .intConst ?_
    refine Silent.red (by decide) (.kid (i := 1) rfl <| .seqd .here) rfl (.condL rfl) ?_
    -- `2147483647`, the arm taken
    refine Silent.red (by decide) (.kid (i := 1) rfl <| .seqd <| .seqd .here) rfl .intConst ?_
    refine Silent.red (by decide) (.kid (i := 1) rfl <| .seqd .here) rfl
      (.valR (.inl ⟨_, _, _, rfl⟩) (.inr ⟨fun h => (by cases h), rfl⟩)) ?_
    refine Silent.red (by decide) (.kid (i := 1) rfl .here) rfl
      (.valR (.inr ⟨_, _, rfl⟩) (.inr ⟨fun h => (by cases h), rfl⟩)) ?_
    refine Silent.red (by decide) .here rfl
      (.compoundHeld rfl rfl (resolveU rfl rfl rfl rfl rfl (by decide) (by decide)) rfl
        (.compound (c := .int 4 true) (al := 4) (s := true) (w := 32) rfl rfl
          ⟨SemTestsCompoundCall.noConflict_nil_left _, by unfold Conflict Touch.Same; decide⟩
          (.ofLoad (.mk (resolveU rfl rfl rfl rfl rfl (by decide) (by decide)) rfl
            (SemTestsEvalOrder.decode_ints [0, 0, 0, 0] (by decide))) (by simp))
          (.int (k₂ := .int) (.inr (.inl rfl)) rfl rfl) rfl rfl (.int (k₂ := .int) (.inr (.inr (.inr (.inl rfl)))) rfl rfl)
          (.mk (resolveU rfl rfl rfl rfl rfl (by decide) (by decide)) rfl (by writable_bytes) rfl)
          (by unfold WriteClash Touch.Same; decide))) ?_
    exact .refl
  case mem => exact ⟨_, rfl, by decide⟩


/-- **flag 1: the held read is given up before the allocation**, and the
compound uses the updated value: once `__builtin_alloca(1)`'s operand is
evaluated, the call is ready (`CallReadyIn`) and the held read of `u.i`
is dropped (`Red.compoundDrop`) before the allocation (block 1,
`Step.alloca`), the comparison gives 1, and the compound then reads
`u.i`, 1 (`u.s = 1`'s byte), and stores 2 (C17 6.5.16.2p3, 6.5.2.2p10:
the read is sequenced after the call). -/
theorem arm_flag1 (E : EnvSpec) (log : List Event) (stk : List Frame) :
    ∃ fp m, Silent LS E log (.expr (.src (cE 1)) .discard (.endBlock [0] .stop) aU stk uM)
      (.expr (.val (.int 2) fp) .discard (.endBlock [0, 1] .stop) aU stk m) ∧
      ∃ blk, m.blocks 0 = some blk ∧ Mem.getBytes blk 0 4 = (bytesOfInt 4 2).map .int := by
  refine ⟨?fp, ?m, ?run, ?mem⟩
  case run =>
    -- Before an arm is chosen: `u.i` designates block 0 and the compound reads it early,
    -- 0 (`Red.compoundRead`; the untaken `alloca` allows it); `u.s = 1` stores, the comma
    -- settles it, and the condition `flag` is evaluated (`Red.condL`).
    refine Silent.red (by decide) .here rfl (.unfold rfl) ?_
    refine Silent.red (by decide) (.kid (i := 0) rfl .here) rfl (.unfold rfl) ?_
    refine Silent.red (by decide) (.kid (i := 0) rfl <| .kid (i := 0) rfl .here) rfl (u_loc _) ?_
    refine Silent.red (by decide) (.kid (i := 0) rfl .here) rfl
      (.member (mb := { name := some "i", type := intTy, offset := 0, align := 4 }) (sz := 4) rfl rfl
        (.blk (off := 0) rfl rfl rfl (by decide) (by decide) (by decide)) (by decide)
        (.blk (k := 0) (off := 0) rfl rfl rfl (by decide) (by decide) (by decide))) ?_
    refine Silent.red (by decide) .here rfl
      (.compoundRead rfl rfl rfl rfl rfl
        (by rintro (⟨_, _, _, _, _, _, _, _, hp, _⟩ | ⟨_, _, _, _, _, _, _, _, _, hp, _⟩) <;> cases hp)
        (.ofLoad (.mk (blk := uBlkI 0) (resolveU rfl rfl rfl rfl rfl (by decide) (by decide)) rfl
          (SemTestsEvalOrder.decode_ints [0, 0, 0, 0] (by decide))) (by simp)) rfl rfl rfl) ?_
    -- `u.s = 1`
    refine Silent.red (by decide) (.kid (i := 1) rfl .here) rfl (.unfold rfl) ?_
    refine Silent.red (by decide) (.kid (i := 1) rfl <| .kid (i := 0) rfl .here) rfl (.unfold rfl) ?_
    refine Silent.red (by decide) (.kid (i := 1) rfl <| .kid (i := 0) rfl <| .kid (i := 0) rfl .here) rfl (.unfold rfl) ?_
    refine Silent.red (by decide) (.kid (i := 1) rfl <| .kid (i := 0) rfl <| .kid (i := 0) rfl <| .kid (i := 0) rfl .here)
      rfl (u_loc _) ?_
    refine Silent.red (by decide) (.kid (i := 1) rfl <| .kid (i := 0) rfl <| .kid (i := 0) rfl .here) rfl
      (.member (mb := { name := some "s", type := shortTy, offset := 0, align := 2 }) (sz := 4) rfl rfl
        (.blk (off := 0) rfl rfl rfl (by decide) (by decide) (by decide)) (by decide)
        (.blk (k := 0) (off := 0) rfl rfl rfl (by decide) (by decide) (by decide))) ?_
    refine Silent.red (by decide) (.kid (i := 1) rfl <| .kid (i := 0) rfl <| .kid (i := 1) rfl .here) rfl (.unfold rfl) ?_
    refine Silent.red (by decide) (.kid (i := 1) rfl <| .kid (i := 0) rfl <| .kid (i := 1) rfl <| .kid (i := 0) rfl .here)
      rfl .intConst ?_
    refine Silent.red (by decide) (.kid (i := 1) rfl <| .kid (i := 0) rfl <| .kid (i := 1) rfl .here) rfl
      (to_short _ rfl _ _) ?_
    refine Silent.red (by decide) (.kid (i := 1) rfl <| .kid (i := 0) rfl .here) rfl
      (.assign (c := .int 2 true) (al := 2) rfl rfl (SemTestsCompoundCall.noConflict_nil_left _)
        (.mk (blk := uBlkI 0) (resolveU rfl rfl rfl rfl rfl (by decide) (by decide)) rfl (by writable_bytes) rfl) (by simp [WriteClash])) ?_
    -- the comma, the condition
    refine Silent.red (by decide) (.kid (i := 1) rfl .here) rfl (.commaL rfl) ?_
    refine Silent.red (by decide) (.kid (i := 1) rfl <| .seqd .here) rfl (.unfold rfl) ?_
    refine Silent.red (by decide) (.kid (i := 1) rfl <| .seqd <| .kid (i := 0) rfl .here) rfl .intConst ?_
    refine Silent.red (by decide) (.kid (i := 1) rfl <| .seqd .here) rfl (.condL rfl) ?_
    -- `__builtin_alloca(1) != 0`, the arm taken
    refine Silent.red (by decide) (.kid (i := 1) rfl <| .seqd <| .seqd .here) rfl (.unfold rfl) ?_
    refine Silent.red (by decide) (.kid (i := 1) rfl <| .seqd <| .seqd <| .kid (i := 0) rfl .here) rfl
      (.allocaUnfold isAlloca) ?_
    refine Silent.red (by decide) (.kid (i := 1) rfl <| .seqd <| .seqd <| .kid (i := 0) rfl <| .kid (i := 0) rfl .here) rfl
      (.unfold rfl) ?_
    refine Silent.red (by decide)
      (.kid (i := 1) rfl <| .seqd <| .seqd <| .kid (i := 0) rfl <| .kid (i := 0) rfl <| .kid (i := 0) rfl .here) rfl
      .intConst ?_
    refine Silent.red (by decide) (.kid (i := 1) rfl <| .seqd <| .seqd <| .kid (i := 0) rfl <| .kid (i := 0) rfl .here) rfl
      (to_ulong _ rfl 1 (by decide) _ _) ?_
    -- the call is ready: the held read is given up, then the allocation
    refine Silent.red (by decide) .here rfl
      (.compoundDrop rfl (.inr ⟨_, _, _, _, _, _, .hole [], _, isAlloca, .seqd <| .seqd <| .kid (i := 0) rfl .here,
        by simp [RExpr.done]⟩)) ?_
    refine .step (.alloca (nc_of (by decide)) isAlloca rfl (.kid (i := 1) rfl <| .seqd <| .seqd <| .kid (i := 0) rfl .here)
      placeable_mU) ?_
    refine Silent.red (by decide) (.kid (i := 1) rfl <| .seqd <| .seqd <| .kid (i := 1) rfl .here) rfl (.unfold rfl) ?_
    refine Silent.red (by decide) (.kid (i := 1) rfl <| .seqd <| .seqd <| .kid (i := 1) rfl <| .kid (i := 0) rfl .here) rfl
      .intConst ?_
    refine Silent.red (by decide) (.kid (i := 1) rfl <| .seqd <| .seqd <| .kid (i := 1) rfl .here) rfl (.conv .nullInt) ?_
    refine Silent.red (by decide) (.kid (i := 1) rfl <| .seqd <| .seqd .here) rfl (ne_null _ 1 _ rfl rfl rfl _ _) ?_
    refine Silent.red (by decide) (.kid (i := 1) rfl <| .seqd .here) rfl
      (.valR (.inl ⟨_, _, _, rfl⟩) (.inr ⟨fun h => (by cases h), rfl⟩)) ?_
    refine Silent.red (by decide) (.kid (i := 1) rfl .here) rfl
      (.valR (.inr ⟨_, _, rfl⟩) (.inr ⟨fun h => (by cases h), rfl⟩)) ?_
    -- the compound reads `u.i`, 1, after the call
    refine Silent.red (by decide) .here rfl
      (.compound (c := .int 4 true) (al := 4) (s := true) (w := 32) rfl rfl
        ⟨SemTestsCompoundCall.noConflict_nil_left _, by unfold Conflict Touch.Same Footprint.settleCall Footprint.settle; decide⟩
        (.ofLoad (.mk (resolveU rfl rfl rfl rfl rfl (by decide) (by decide)) rfl
          (SemTestsEvalOrder.decode_ints [1, 0, 0, 0] (by decide))) (by simp))
        (.int (k₂ := .int) (.inr (.inl rfl)) rfl rfl) rfl rfl (.int (k₂ := .int) (.inr (.inr (.inr (.inl rfl)))) rfl rfl)
        (.mk (resolveU rfl rfl rfl rfl rfl (by decide) (by decide)) rfl (by writable_bytes) rfl)
        (by unfold WriteClash Touch.Same; decide)) ?_
    exact .refl
  case mem => exact ⟨_, rfl, by decide⟩

/-- **An `alloca` in an arm allows the early read** (`nodeEarlyOk`, its
source form, and `RExpr.earlyOk`, its unfolded one), and both arms of
`u.i += (u.s = 1, flag ? (__builtin_alloca(1) != 0) : 2147483647)`, the
frontend's expression (`alloca_arm_frontend`), run from the source with
`u` zero: with `flag` 0 the early read stands and the result is
`INT_MAX` (`arm_flag0`); with `flag` 1 it is given up before the
allocation and the result is 2 (`arm_flag1`). With no call allowed
(`earlyOk false`), the `alloca` counts as one: an early read that fails
is undefined only with no call left (`RedUB.earlyRead`). -/
theorem alloca_arm_early_read (E : EnvSpec) (log : List Event) (stk : List Frame) :
    RExpr.earlyOk true (.src (rhsU 0)) = true ∧ RExpr.earlyOk false (.src (rhsU 0)) = false ∧
      RExpr.earlyOk true (.op (allocaN #[oneUE]) voidPtrTy [.src oneUE]) = true ∧
      RExpr.earlyOk false (.op (allocaN #[oneUE]) voidPtrTy [.src oneUE]) = false ∧
      (∃ fp m, Silent LS E log (.expr (.src (cE 0)) .discard (.endBlock [0] .stop) aU stk uM)
        (.expr (.val (.int 2147483647) fp) .discard (.endBlock [0] .stop) aU stk m) ∧
        ∃ blk, m.blocks 0 = some blk ∧ Mem.getBytes blk 0 4 = (bytesOfInt 4 2147483647).map .int) ∧
      ∃ fp m, Silent LS E log (.expr (.src (cE 1)) .discard (.endBlock [0] .stop) aU stk uM)
        (.expr (.val (.int 2) fp) .discard (.endBlock [0, 1] .stop) aU stk m) ∧
        ∃ blk, m.blocks 0 = some blk ∧ Mem.getBytes blk 0 4 = (bytesOfInt 4 2).map .int :=
  ⟨rfl, rfl, rfl, rfl, arm_flag0 E log stk, arm_flag1 E log stk⟩

end Steps

section Frontend
open Lean Elab Tactic VerifiedCC.C.SemTestsSmallGapsFrontend

/-- `e` with its source positions dropped, for the nodes of the fixtures. -/
partial def noLocV : Ast.Expr → Ast.Expr
  | .mk n ty cat _ => .mk (match n with
    | .conv k e a b r => .conv k (noLocV e) a b r
    | .cmp o k a b f => .cmp o k (noLocV a) (noLocV b) f
    | .builtin b args nm fe => .builtin b (args.map noLocV) nm fe
    | .comma a b => .comma (noLocV a) (noLocV b)
    | .cond c t e => .cond (noLocV c) (noLocV t) (noLocV e)
    | .assign l r => .assign (noLocV l) (noLocV r)
    | .compoundAssign o k l r ct tc fc fe => .compoundAssign o k (noLocV l) (noLocV r) ct tc fc fe
    | .member e c i => .member (noLocV e) c i
    | n => n) ty cat default

/-- **`ret8E` is the frontend's expression** of `int f(void) { return
__builtin_alloca(8) != 0; }`, source positions aside. -/
theorem alloca_return8_frontend : True := by
  run_tac
    expectOk ((stmtsOf "" "int f(void) { return __builtin_alloca(8) != 0; }").map fun ss => ss.findSome? fun
      | .ret (some e) => some (noLocV e == ret8E)
      | _ => none) (some true)
  trivial

/-- The source of `cE f`, `u` zero-initialised. -/
def armSrc (f : Int) : String :=
  s!"union u \{ int i; short s; }; int f(void) \{ union u u = \{0}; return u.i += (u.s = 1, {f} ? (__builtin_alloca(1) != 0) : 2147483647); }"

/-- **`cE f` is the frontend's expression**, source positions aside, for
`flag` 0 and 1, and `usComp` its union (members, size, alignment). -/
theorem alloca_arm_frontend : True := by
  run_tac do
    for f in [0, 1] do
      expectOk ((stmtsOf "" (armSrc f)).map fun ss => ss.findSome? fun
        | .ret (some e) => some (noLocV e == cE f)
        | _ => none) (some true)
      let .ok p := parse "" (armSrc f) | throwError "rejected"
      let some c := p.composites[1]? | throwError "no composite 1"
      let layout (c : Composite) := (c.isUnion, c.members, c.size, c.align, c.complete, c.hasFlexibleArray, c.packed)
      unless layout c == layout usComp do throwError "composite 1 is not usComp"
  trivial

end Frontend

end VerifiedCC.C.SemTestsVla
