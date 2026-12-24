/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.C.Closed

/-!
# Regression tests of the C semantics, independent of any proof

These tests import only the definitions (`VerifiedCC/C/`), like
`Spike/SemTests.lean` for the spike. `scripts/mutation-check.sh` checks
that each rejects its mutation (docs/design/MUTATIONS.md, *Milestone 3, C
semantics*):

* integers: `signed_add_overflow_ub`, `unsigned_add_wraps`,
  `int_min_div_ub`, `shift_width_ub`, `shr_negative_arith`,
  `conv_signed_wraps` (`intArith`, `convInt`);
* unsequenced accesses (C11 6.5p2): `unseq_write_read_ub`,
  `unseq_reads_step` (`Conflict`), `assign_clash_ub` (`WriteClash`);
* accesses: `misaligned_int_ub`, `byte_access_unaligned_ok`
  (`Mem.Aligned`), `store_readonly_ub` (`Mem.Store`), `bool_two_ub`
  (`Mem.Decode.bool`), `ptrToInt_out_of_range_ub` (`Conv.ptrToInt`),
  `relcmp_distinct_ub` (`Mem.SameObj`), `branch_mixed_ub` (`truth`);
* the environment: `env_alloc_shared` (`Mem.EnvOps.alloc`),
  `env_free_unit_rejected` (`Mem.EnvOps.free`), `contract_rejects_ret`
  (`Step.extRet`), `callIn_unshared_rejected` (`CallInTarget`);
* arrays: `table_layout` (`sizeOf`, `subobject`);
* linking: `resolve_global_shared`, `resolve_static_distinct`
  (`Linked.resolve`, `symOf`), `add_block_internal` (`InitBlock`),
  `call_add_silent` (a call to a function another unit defines makes no
  event).
-/

namespace VerifiedCC.C

/-- A redex other than a builtin's fills its position by `Plug`. -/
theorem PlugRed.of_plug {e r r' e' : RExpr} (hb : r.isBuiltin = false) (h : Plug e r r' e') : PlugRed e r r' e' := by
  rw [PlugRed, if_neg (by simp [hb])]; exact h

/-- A `Plug` position, its result forgotten: `plugRet_plug`'s shape, for a
proof that takes either (the `vla-alloca-plugret` mutant gives
`Step.alloca` a `Plug` premise). -/
theorem plug_ex {e r r' e' : RExpr} (h : Plug e r r' e') : ∃ e₁, Plug e r r' e₁ := ⟨_, h⟩

/-- A `PlugRet` position is a `Plug` one. -/
theorem plugRet_plug {e r r' e' : RExpr} (h : PlugRet e r r' e') : ∃ e₁, Plug e r r' e₁ := by
  induction h with
  | here => exact ⟨_, .here⟩
  | kid hk _ ih => obtain ⟨_, h⟩ := ih; exact ⟨_, .kid hk h⟩
  | seqd _ ih => obtain ⟨_, h⟩ := ih; exact ⟨_, .seqd h⟩
  | pend _ ih => obtain ⟨_, h⟩ := ih; exact ⟨_, .pend h⟩

/-- A redex whose operands are evaluated, none with a pending store, and
with at most two operands (no held read, `Red.compoundHeld`), has no
step if it has none but `Red.defer`'s (docs/C-SEMANTICS.md, *Deferred
stores and early reads*): that rule steps only where another steps to a
value. -/
theorem noStep_of_imm {X : Ctx} {n : LeanCFrontend.Ast.ExprNode} {ty : LeanCFrontend.Ast.QualType} {kids : List RExpr} {m : Mem}
    (hk : ∀ k ∈ kids, k.done.isSome) (hl : kids.length ≤ 2)
    (h : ∀ r' m', Red X (.op n ty kids) m r' m' → (∀ st e, r' ≠ .pend st e) → False) :
    ∀ r' m', ¬ Red X (.op n ty kids) m r' m' := by
  intro r' m' hr
  by_cases hp : ∃ st e, r' = .pend st e
  · cases hr with
    | defer _ _ hi => exact h _ _ hi (fun _ _ h => by cases h)
    | pendLift _ hi => simpa [RExpr.done] using hk _ (List.mem_of_getElem? hi)
    | compoundHeld => simp at hl
    | _ => obtain ⟨_, _, hp⟩ := hp; first | cases hp | (split at hp <;> cases hp)
  · exact h _ _ hr fun st e he => hp ⟨st, e, he⟩

/-- `noStep_of_imm`'s converse form: a step of such a redex gives one to
no pending store. -/
theorem nonPend_of_imm {X : Ctx} {n : LeanCFrontend.Ast.ExprNode} {ty : LeanCFrontend.Ast.QualType} {kids : List RExpr}
    {m : Mem} {r' : RExpr} {m' : Mem} (hk : ∀ k ∈ kids, k.done.isSome) (hl : kids.length ≤ 2)
    (h : Red X (.op n ty kids) m r' m') :
    ∃ r'' m'', Red X (.op n ty kids) m r'' m'' ∧ ∀ st e, r'' ≠ .pend st e :=
  Classical.byContradiction fun hne => noStep_of_imm hk hl (fun _ _ h' hnp => hne ⟨_, _, h', hnp⟩) _ _ h

/-- A `PlugRed` position is a `Plug` one. -/
theorem PlugRed.plug {e r r' e' : RExpr} (h : PlugRed e r r' e') : ∃ e₁, Plug e r r' e₁ := by
  unfold PlugRed at h
  split at h <;> first | exact plugRet_plug h | exact ⟨_, h⟩

/-- A value has no redex but itself. -/
theorem PlugRed.val {v fp r r' e'} (h : PlugRed (.val v fp) r r' e') : r = .val v fp := by
  unfold PlugRed at h
  split at h <;> (cases h; rfl)

end VerifiedCC.C

namespace VerifiedCC.C.SemTests

variable {P : LeanCFrontend.Ast.Program}

open LeanCFrontend LeanCFrontend.Ast

abbrev T : Target := Target.x86_64_linux

-- The trace before a step: the tests hold after any.
variable (log : List Event)

def intTy : QualType := .mk (.int .int) {} none
def addTy : FunType := .mk intTy [intTy, intTy] false true

/-- An expression node of type `int`. -/
def ex (n : ExprNode) : Ast.Expr := .mk n intTy .rvalue default

/-! ### Integers -/

/-- `INT_MAX + 1` overflows (C11 6.5p5). -/
theorem signed_add_overflow_ub : intArith .add true 32 2147483647 1 = none := by decide

/-- `UINT_MAX + 1u` is `0` (C11 6.2.5p9). -/
theorem unsigned_add_wraps : intArith .add false 32 4294967295 1 = some 0 := by decide

/-- `INT_MIN / -1` and `INT_MIN % -1` are undefined (C11 6.5.5p6). -/
theorem int_min_div_ub : intArith .div true 32 (-2147483648) (-1) = none ∧
    intArith .rem true 32 (-2147483648) (-1) = none ∧ intArith .div true 32 (-7) 2 = some (-3) := by decide

/-- A shift by the width is undefined (C11 6.5.7p3); by one less, it is
defined. -/
theorem shift_width_ub : intArith .shl false 32 1 32 = none ∧ intArith .shl false 32 1 31 = some 2147483648 := by
  decide

/-- `-8 >> 1` is `-4`: the implementation-defined shift is arithmetic. -/
theorem shr_negative_arith : intArith .shr true 32 (-8) 1 = some (-4) := by decide

/-- `(signed char)200` is `-56` (C11 6.3.1.3p3, the profile's choice);
`(_Bool)5` is `1` (6.3.1.2). -/
theorem conv_signed_wraps : convInt T .schar 200 = -56 ∧ convInt T .bool 5 = 1 ∧ convInt T .uchar (-1) = 255 := by
  decide

/-! ### Byte swaps and bit counts (GCC's builtins) -/

/-- `__builtin_clz(0)` and `__builtin_ctzl(0)` are undefined (GCC's
manual); `bitBuiltin` has no value for them. -/
theorem clz_ctz_zero_ub : bitBuiltin (.clz 32) 0 = none ∧ bitBuiltin (.ctz 64) 0 = none := by decide

/-- The counts of a nonzero operand, at its width. -/
theorem bit_counts : bitBuiltin (.clz 32) 1 = some 31 ∧ bitBuiltin (.clz 64) 0x0102030405060708 = some 7 ∧
    bitBuiltin (.ctz 32) 8 = some 3 ∧ bitBuiltin (.popcount 32) 0x12345678 = some 13 ∧
    bitBuiltin (.popcount 64) (-1) = some 64 ∧ bitBuiltin (.popcount 32) 0 = some 0 := by decide

/-- A byte swap reverses the bytes at its width. -/
theorem byte_swaps : bitBuiltin (.bswap 32) 0x12345678 = some 0x78563412 ∧ bitBuiltin (.bswap 16) 0x1234 = some 0x3412 ∧
    bitBuiltin (.bswap 64) 0x0102030405060708 = some 0x0807060504030201 := by decide

/-- Other widths are outside this slice's fixed-width set (`bitWidthOk`):
a 16-bit `clz` or an 8-bit byte swap (which GCC has only in its
type-generic builtins, for example `__builtin_clzg`), and
`__builtin_bswap128` (of `unsigned __int128`, left out as `__int128`
is). -/
theorem bit_widths : bitBuiltin (.clz 16) 1 = none ∧ bitBuiltin (.bswap 8) 1 = none ∧
    bitBuiltin (.bswap 128) 1 = none ∧ bitBuiltin .unreachable 0 = none := by decide

/-- `__builtin_popcount(7)` steps to `3` (with the operand's accesses
settled: `SemTestsR1.builtin_return_settles`). -/
theorem popcount_step (X : Ctx) (args : Array Ast.Expr) (ty : QualType) (fp : Footprint) (m : Mem) :
    ∃ fp', Red X (.op (.builtin (.popcount 32) args "" false) ty [.val (.int 7) fp]) m (.val (.int 3) fp') m :=
  ⟨_, .builtin (by decide)⟩

/-- `sizeof` and `_Alignof` of a type are the constants the frontend
computed (here `sizeof(long)` and `_Alignof(long)`, 8), and the operand
is not evaluated. -/
theorem sizeof_alignof_value (X : Ctx) (ty : QualType) (cat : ValueCat) (loc : SrcPos) (m : Mem) (e : Bool) :
    Red X (.src (.mk (.sizeofType (.mk (.int .long) {} none) 8 e) ty cat loc)) m (.val (.int 8) []) m ∧
      Red X (.src (.mk (.alignofType (.mk (.int .long) {} none) 8 e) ty cat loc)) m (.val (.int 8) []) m :=
  ⟨.sizeofType, .alignofType⟩

/-- `__builtin_clz(0)` has no step: in the slice (`NodeInSlice`), it is
undefined. -/
theorem clz_zero_no_step (X : Ctx) (args : Array Ast.Expr) (ty : QualType) (fp : Footprint) (m m' : Mem) (r : RExpr) :
    ¬ Red X (.op (.builtin (.clz 32) args "" false) ty [.val (.int 0) fp]) m r m' := by
  intro h
  cases h with
  | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
  | builtin h => rw [show bitBuiltin (.clz 32) 0 = none by decide] at h; cases h

/-- A builtin of the slice with no value for its operand is undefined: the
redex is in the slice (`RedInSlice`) and has no step (`Step.exprUB`). -/
theorem bit_none_ub {b : Builtin} {a : Int} (X : Ctx) (args : Array Ast.Expr) (ty : QualType) (fp : Footprint)
    (m : Mem) (hs : NodeInSlice T #[] (.builtin b args "" false) ty) (hb : bitBuiltin b a = none) :
    RedInSlice T #[] (.op (.builtin b args "" false) ty [.val (.int a) fp]) ∧
      ¬ ∃ r m', Red X (.op (.builtin b args "" false) ty [.val (.int a) fp]) m r m' := by
  refine ⟨⟨by simp [RExpr.done], hs⟩, ?_⟩
  rintro ⟨r, m', h⟩
  cases h with
  | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
  | builtin h => rw [hb] at h; cases h

/-- `__builtin_clzll(0)` (64 bits) is undefined. -/
theorem clz64_zero_ub (X : Ctx) (args : Array Ast.Expr) (ty : QualType) (fp : Footprint) (m : Mem) :
    RedInSlice T #[] (.op (.builtin (.clz 64) args "" false) ty [.val (.int 0) fp]) ∧
      ¬ ∃ r m', Red X (.op (.builtin (.clz 64) args "" false) ty [.val (.int 0) fp]) m r m' :=
  bit_none_ub X args ty fp m rfl (by decide)

/-- `__builtin_ctz(0)` (32 bits) is undefined. -/
theorem ctz32_zero_ub (X : Ctx) (args : Array Ast.Expr) (ty : QualType) (fp : Footprint) (m : Mem) :
    RedInSlice T #[] (.op (.builtin (.ctz 32) args "" false) ty [.val (.int 0) fp]) ∧
      ¬ ∃ r m', Red X (.op (.builtin (.ctz 32) args "" false) ty [.val (.int 0) fp]) m r m' :=
  bit_none_ub X args ty fp m rfl (by decide)

/-- `__builtin_ctz(1ULL << 32)`: the operand is converted to `unsigned
int` (the parameter type GCC gives `__builtin_ctz`), which makes it
zero, so the call is undefined although `1ULL << 32` is not zero. At
32 bits `bitBuiltin` reads only the low 32 bits, so the unconverted
value is undefined too. -/
theorem ctz32_high_ub (X : Ctx) (args : Array Ast.Expr) (ty : QualType) (fp : Footprint) (m : Mem) :
    convInt T .uint (2 ^ 32) = 0 ∧ bitBuiltin (.ctz 64) (2 ^ 32) = some 32 ∧
      (RedInSlice T #[] (.op (.builtin (.ctz 32) args "" false) ty [.val (.int (2 ^ 32)) fp]) ∧
        ¬ ∃ r m', Red X (.op (.builtin (.ctz 32) args "" false) ty [.val (.int (2 ^ 32)) fp]) m r m') :=
  ⟨by decide, by decide, bit_none_ub X args ty fp m rfl (by decide)⟩

/-- `__builtin_unreachable()` has no step: reaching it is undefined. -/
theorem unreachable_no_step (X : Ctx) (args : Array Ast.Expr) (ty : QualType) (m m' : Mem) (r : RExpr) :
    ¬ Red X (.op (.builtin .unreachable args "" false) ty []) m r m' := by
  intro h
  cases h with
  | pendLift _ hi => cases hi

theorem unreachable_inSlice (args : Array Ast.Expr) (ty : QualType) :
    RedInSlice T #[] (.op (.builtin .unreachable args "" false) ty []) := ⟨by simp, trivial⟩

/-- A builtin without a semantics (here `__builtin_va_arg_pack`) does not
evaluate its operands: it has no `Red` step at all, so an execution that
reaches it is stuck, even if an operand would be undefined. The builtins
with a semantics unfold to their operands. -/
theorem unsupported_builtin_stuck (X : Ctx) (args : Array Ast.Expr) (ty : QualType) (cat : ValueCat)
    (loc : SrcPos) (m m' : Mem) (r : RExpr) :
    kidsOf (.builtin .vaArgPack args "" false) = none ∧
      kidsOf (.builtin (.popcount 32) args "" false) = some args.toList ∧
      ¬ Red X (.src (.mk (.builtin .vaArgPack args "" false) ty cat loc)) m r m' := by
  refine ⟨rfl, rfl, ?_⟩
  intro h
  cases h with
  | unfold hk => cases hk
  | vmUnfold hk => cases hk
  | allocaUnfold hb => simp [IsAlloca] at hb

/-- A byte swap or bit count at a width outside this slice's set
(`bitWidthOk`; here a 128-bit byte swap, which the frontend never gives)
is stuck, not undefined: `kidsOf` does not unfold it, and with an
evaluated operand it is not a redex of the slice (`RedInSlice`), so
`Step.exprUB` does not apply. -/
theorem bswap128_stuck (X : Ctx) (args : Array Ast.Expr) (ty : QualType) (cat : ValueCat)
    (loc : SrcPos) (fp : Footprint) (m m' : Mem) (r : RExpr) :
    kidsOf (.builtin (.bswap 128) args "" false) = none ∧
      ¬ RedInSlice T #[] (.op (.builtin (.bswap 128) args "" false) ty [.val (.int 1) fp]) ∧
      ¬ Red X (.src (.mk (.builtin (.bswap 128) args "" false) ty cat loc)) m r m' := by
  refine ⟨rfl, fun h => by simp [RedInSlice, NodeInSlice, bitWidthOk] at h, ?_⟩
  intro h
  cases h with
  | unfold hk => cases hk
  | vmUnfold hk => cases hk
  | allocaUnfold hb => simp [IsAlloca] at hb

/-- A bit count at a width outside the slice's set (`.clz 16`) is stuck
too: `kidsOf` does not unfold it, and with an evaluated operand it is not
a redex of the slice. -/
theorem clz16_stuck (X : Ctx) (args : Array Ast.Expr) (ty : QualType) (cat : ValueCat)
    (loc : SrcPos) (fp : Footprint) (m m' : Mem) (r : RExpr) :
    kidsOf (.builtin (.clz 16) args "" false) = none ∧
      ¬ RedInSlice T #[] (.op (.builtin (.clz 16) args "" false) ty [.val (.int 1) fp]) ∧
      ¬ Red X (.src (.mk (.builtin (.clz 16) args "" false) ty cat loc)) m r m' := by
  refine ⟨rfl, fun h => by simp [RedInSlice, NodeInSlice, bitWidthOk] at h, ?_⟩
  intro h
  cases h with
  | unfold hk => cases hk
  | vmUnfold hk => cases hk
  | allocaUnfold hb => simp [IsAlloca] at hb

/-! ### Arrays (`int table[4]`, as in the shared two-unit fixture) -/

def tableTy : QualType := .mk (.array intTy (.fixed 4)) {} none

/-- `int table[4]` has 16 bytes, alignment 4; `table[2]` is at offset
8; there is no `table[4]` to initialise. -/
theorem table_layout : sizeOf T #[] tableTy.ty = some 16 ∧ alignOf T #[] tableTy.ty = some 4 ∧
    subobject T #[] #[] tableTy [.element 2] = some (8, intTy) ∧ subobject T #[] #[] tableTy [.element 4] = none :=
  ⟨rfl, rfl, rfl, rfl⟩

/-! ### Linking: two units. The first declares `int counter` without defining
it and declares `int add(int, int)`, and uses both in its `main`; the
second defines `int counter = 40; int add(int a, int b) { ... }`. Each has
its own `static int s;` -/

def gv (n : String) (l : Linkage) (st : DefStatus) : GlobalVar :=
  { name := n, symbol := n, type := intTy, linkage := l, status := st, threadLocal := false, align := 4,
    loc := default }

def fd (n : String) (l : Linkage) (d : FunctionDef) (b : Option FunctionBody) : FunctionDecl :=
  { name := n, symbol := n, type := addTy, linkage := l, definition := d, isInline := false, noreturn := false,
    body := b, loc := default }

def param (x : String) : Param := ⟨{ name := x, type := intTy, align := 4, loc := default }, intTy, false, none⟩

def addBody : FunctionBody := { params := #[param "a", param "b"], locals := #[], body := .ret none }

def callNode : ExprNode := .call (ex (.var (.global "add"))) #[ex (.intConst 40), ex (.intConst 2)] addTy false

/-- `counter; add(40, 2);` -/
def mainBody : FunctionBody :=
  { params := #[], locals := #[], body := .block #[] #[.expr (ex (.var (.global "counter"))), .expr (ex callNode)] }

def unitA : Program where
  target := "x86_64-linux"
  composites := #[]
  enums := #[]
  strings := #[]
  globals := #[gv "counter" .external .declaration, gv "s" .internal .tentative]
  functions := #[fd "add" .external .none none, fd "main" .external .external (some mainBody)]

def unitB : Program where
  target := "x86_64-linux"
  composites := #[]
  enums := #[]
  strings := #[]
  globals := #[gv "counter" .external .definition, gv "s" .internal .tentative]
  functions := #[fd "add" .external .external (some addBody)]

def L2 : Linked := { target := T, profile := fun _ => VerifiedCC.C.Profile.base, units := [unitA, unitB] }

/-- The symbols: `counter` and `add` once each, the two `s` apart. -/
theorem L2_syms : L2.syms = [⟨none, "counter"⟩, ⟨some 0, "s"⟩, ⟨none, "add"⟩, ⟨none, "main"⟩, ⟨some 1, "s"⟩] := by
  decide

/-- Both units' `counter` is one block (C11 6.2.2p2). -/
theorem resolve_global_shared : L2.resolve 0 "counter" = some 0 ∧ L2.resolve 1 "counter" = some 0 := by decide

/-- Each unit's `static int s` is its own block (C11 6.2.2p3). -/
theorem resolve_static_distinct : L2.resolve 0 "s" = some 1 ∧ L2.resolve 1 "s" = some 4 := by decide

/-- In every startup memory, the block of `add` is the function defined
by unit 1, not a function of the environment. -/
theorem add_block_internal (m : Mem) (hm : InitMem L2 m) :
    ∃ blk, m.blocks 2 = some blk ∧ blk.kind = .function (some 1) "add" := by
  obtain ⟨blk, hb, hi, -⟩ := hm.blocks 2 ⟨none, "add"⟩ (by decide)
  refine ⟨blk, hb, ?_⟩
  cases hi with
  | fnUnit hd hk =>
    have : L2.funDefs ⟨none, "add"⟩ = [(1, fd "add" .external .external (some addBody), addBody)] := rfl
    rw [this] at hd; cases hd; exact hk
  | fnEnv _ hd => exact absurd hd (by decide)
  | objUnit hd => have : L2.objDefs ⟨none, "add"⟩ = [] := rfl; rw [this] at hd; cases hd
  | objEnv hd => have : L2.objDecls ⟨none, "add"⟩ = [] := rfl; rw [this] at hd; cases hd

/-- Linking makes the call internal: every step of unit 0's call
`add(40, 2)`, its operands evaluated, is silent (no `extCall`). -/
theorem call_add_silent (m : Mem) (hm : InitMem L2 m) (E : EnvSpec) (a : Act) (c : ExprCont) (k : Cont)
    (stk : List Frame) (l : Option Event) (s' : State) :
    Step L2 E log (.expr (.op callNode intTy [.val (.ptr (.blk 2 0 .whole)) [], .val (.int 40) [], .val (.int 2) []])
      c k a stk m) l s' → l = none := by
  intro h
  obtain ⟨blk, hb, hk⟩ := add_block_internal m hm
  cases h
  case call hc =>
    cases hc with
    | internal => rfl
    | internalVol => rfl
    | internalMem => rfl
    | internalMemVol => rfl
    | internalVa => rfl
    | placeRefused => rfl
    | placeMemRefused => rfl
    | external hp hv _ hn hb' _ hk' | externalMem hp hv _ hn hb' _ hk' =>
      cases hp with
      | here =>
        simp only [valsOf, Option.map, Option.some.injEq, Prod.mk.injEq, List.cons.injEq, Val.ptr.injEq] at hv
        obtain ⟨⟨rfl, -⟩, -⟩ := hv
        simp only [Mem.norm, VerifiedCC.C.Ptr.blk.injEq] at hn
        obtain ⟨rfl, -⟩ := hn
        rw [hb] at hb'; cases hb'; rw [hk] at hk'; cases hk'
      | kid hi hp' =>
        rename_i i _ _
        match i, hi with
        | 0, hi | 1, hi | 2, hi => cases hi; cases hp'
  case vol _ hp hv =>
    cases hp with
    | here => cases hv
    | kid hi hp' =>
      rename_i i _ _
      match i, hi with
      | 0, hi | 1, hi | 2, hi => cases hi; cases hp' <;> cases hv
  case asmEnter => simp_all [RExpr.done]
  case atomicVol =>
    have hv := ‹AtomicVolStep _ _ _ _ _ _ _›
    cases ‹PlugRet _ _ _ _› with
    | here => cases hv
    | kid hi hp' =>
      rename_i i _ _
      match i, hi with
      | 0, hi | 1, hi | 2, hi => cases hi; cases hp' <;> cases hv
  all_goals rfl

/-! ### Memories for the access tests -/

/-- The declared type `t` of a hand-built object of unit 0 on x86-64,
for a type that needs no composite or enum table (`Linked.declTy`'s
shape). -/
def fixTy (t : QualType) : DeclTy :=
  .declared { target := .x86_64_linux, unit := 0, comps := #[], enums := #[], type := t }

/-- The integer type of kind `k`, with qualifiers `q`. -/
def fxQ (k : IntKind) (q : Quals := {}) : QualType := .mk (.int k) q none
/-- `t[n]`. -/
def fxArr (t : QualType) (n : Nat) : QualType := .mk (.array t (.fixed n)) {} none
/-- `t *`. -/
def fxPtr (t : QualType) : QualType := .mk (.pointer t) {} none

/-- The declared types the access tests' objects use most. -/
def fxInt : DeclTy := fixTy (fxQ .int)
def fxCInt : DeclTy := fixTy (fxQ .int { const := true })
def fxChar : DeclTy := fixTy (fxQ .char)
def fxLong : DeclTy := fixTy (fxQ .long)
/-- `int[n]`. -/
def fxInts (n : Nat) : DeclTy := fixTy (fxArr (fxQ .int) n)
/-- `char[n]`, for an object that is a run of bytes. -/
def fxBytes (n : Nat) : DeclTy := fixTy (fxArr (fxQ .char) n)

/-- A live block 0 at `addr` (if revealed), of declared type `ty`, `size`
bytes and alignment `align`, holding `byte`. -/
def blk0 (ty : DeclTy) (size align : Nat) (kind : BlockKind) (owner : Owner) (addr : Option Nat) (shared : Bool)
    (byte : AByte := .int 0) : Block :=
  { size, align, contents := fun _ => byte, alive := true, addr, exposed := shared, born := 0, died := none,
    shared, kind, owner, ty }

def mem1 (blk : Block) : Mem := { blocks := fun b => if b = 0 then some blk else none, next := 1, clock := 1, retMasks := [], handoffViews := [], vaSlots := fun _ _ => none, ambRep := id, vaLive := fun _ _ => false }

/-- A placement of a one-block memory at `a`. -/
theorem consistent_one (blk : Block) (a : Nat) (h₁ : a % blk.align = 0) (h₂ : 0 < a) (h₃ : a + blk.size ≤ Mem.addrBound)
    (h₄ : ∀ x, blk.addr = some x → a = x) : Mem.Consistent (mem1 blk) (fun _ => a) := by
  refine ⟨fun b blk' hb => ?_, fun b b' blk₁ blk₂ hne hb hb' _ _ => ?_, fun c hc => by simp [mem1] at hc⟩
  · by_cases h : b = 0
    · subst h; simp only [mem1, ↓reduceIte, Option.some.injEq] at hb; subst hb; exact ⟨h₁, h₂, Block.fits_of_le h₁ h₂ h₃ h₄, h₄⟩
    · simp [mem1, h] at hb
  · by_cases h : b = 0
    · by_cases h' : b' = 0
      · exact absurd (h.trans h'.symm) hne
      · simp [mem1, h'] at hb'
    · simp [mem1, h] at hb

/-- The placement of `consistent_one` (see `Mem.placement_of_bounded`). -/
theorem placement_one (blk : Block) (a : Nat) (h₁ : a % blk.align = 0) (h₂ : 0 < a) (h₃ : a + blk.size ≤ Mem.addrBound)
    (h₄ : ∀ x, blk.addr = some x → a = x) : Mem.Placement (mem1 blk) (fun _ => a) :=
  Mem.placement_of_bounded (consistent_one blk a h₁ h₂ h₃ h₄) fun b blk' hb => by
    by_cases h : b = 0
    · subst h; simp only [mem1, ↓reduceIte, Option.some.injEq] at hb; subst hb; exact h₃
    · simp [mem1, h] at hb

/-- An unrevealed 8-byte `int` pair object, aligned to 4. -/
def intObj : Mem := mem1 (blk0 (fxInts 2) 8 4 (.object true) .unit none false)

/-- An `int` access at offset 1 is misaligned in a placement (the block
at 8), so it is undefined (C11 6.3.2.3p7). -/
theorem misaligned_int_ub (b off : Nat) : ¬ Mem.Resolve intObj (.blk 0 1 .whole) 4 4 b off := by
  intro h
  cases h with
  | blk _ _ _ _ hal =>
    have := hal (fun _ => 8) (placement_one _ 8 (by decide) (by decide) (by decide) (by simp [blk0]))
    simp [Mem.locOf] at this

/-- A byte access at offset 1 is aligned in every placement. -/
theorem byte_access_unaligned_ok : Mem.Resolve intObj (.blk 0 1 .whole) 1 1 0 1 :=
  .blk (blk := blk0 (fxInts 2) 8 4 (.object true) .unit none false) rfl rfl rfl (by decide) (fun _ _ => Nat.mod_one _)

/-- Storing to read-only storage (an object of kind `object false`, as
the environment's read-only storage or a string literal's block is) is
undefined (C11 6.7.3p6, 6.4.5p7). -/
theorem store_readonly_ub (b off : Nat) (m' : Mem) :
    ¬ Mem.Store (mem1 (blk0 fxCInt 4 4 (.object false) .unit none false)) (.int 4 true) 4 (.blk 0 0 .whole) (.int 1) b off m' := by
  intro h
  cases h with
  | mk hr hb hw _ =>
    cases hr with
    | blk hb' =>
      simp only [mem1, ↓reduceIte, Option.some.injEq] at hb; subst hb
      simp [blk0, Block.WritableBytes, Block.WritableAt, Block.isWritable] at hw

/-- A `_Bool` holding 2 cannot be read (C11 6.2.6.1p5); one holding 1 can. -/
theorem bool_two_ub (m m' : Mem) (v : Val) : ¬ Mem.Decode m .bool [.int 2] m' v ∧
    Mem.Decode m .bool [.int 1] m (.int 1) := by
  refine ⟨fun h => ?_, .bool (v := 1) (.other (by intro p i h; cases h) .nil) rfl (by decide)⟩
  cases h with
  | bool _ hb hle => simp [Mem.intBytes, Mem.intByte] at hb; subst hb; simp at hle
  | indet _ _ _ hb => simp [Mem.intBytes, Mem.intByte] at hb

/-- An `int` object revealed at `2 ^ 32`. -/
def highObj : Mem := mem1 (blk0 fxInt 4 4 (.object true) .unit (some 4294967296) true)

/-- Converting a pointer whose address does not fit `int` to `int` is
undefined (C11 6.3.2.3p6): no conversion. -/
theorem ptrToInt_out_of_range_ub (m' : Mem) (v : Val) :
    ¬ Conv T P highObj .pointerToInt (.pointer intTy) (.int .int) (.ptr (.blk 0 0 .whole)) m' v := by
  intro h
  cases h with
  | fltToWide hk => rcases hk with h | h <;> cases h
  | ptrToBool hdst => cases hdst
  | ptrToInt hdst _ _ hp hr =>
    cases hdst
    cases hp with
    | blk hb _ he =>
      cases he with
      | mk hrev _ =>
        cases hrev with
        | known hb' _ ha =>
          simp only [highObj, mem1, ↓reduceIte, Option.some.injEq] at hb'; subst hb'
          simp only [blk0, Option.some.injEq] at ha; subst ha
          exact absurd hr (by decide)
        | fresh hb' _ ha =>
          simp only [highObj, mem1, ↓reduceIte, Option.some.injEq] at hb'; subst hb'
          simp [blk0] at ha
  | fltToInt _ hsrc => cases hsrc
  | fltToFlt _ hsrc => cases hsrc
  | _ => first | contradiction | simp_all [cplxArithOf, cmpCplxOf, fltFmt]

/-- Two live objects, 0 and 1. -/
def twoObjs : Mem :=
  { blocks := fun b => if b ≤ 1 then some (blk0 fxInt 4 4 (.object true) .unit none false) else none, next := 2, clock := 2, retMasks := [], handoffViews := [], vaSlots := fun _ _ => none, ambRep := id, vaLive := fun _ _ => false }

/-- `&x < &y` for distinct objects is undefined (C11 6.5.8p5); within
one object it is defined. -/
theorem relcmp_distinct_ub : (¬ ∃ m' b o₁ o₂, Mem.SameObj twoObjs (.blk 0 0 .whole) (.blk 1 0 .whole) m' b o₁ o₂) ∧
    Mem.SameObj twoObjs (.blk 0 0 .whole) (.blk 0 4 .whole) twoObjs 0 0 4 := by
  refine ⟨(fun ⟨m', b, o₁, o₂, h⟩ => by cases h), .blk ⟨_, rfl, rfl, rfl⟩⟩

/-- Branching on a partly indeterminate value is undefined; on an integer
it is not. -/
theorem branch_mixed_ub (m : Mem) : truth m (.mixed [.undef, .int 1, .int 0, .int 0]) = none ∧
    truth m .undef = none ∧ truth m (.int 2) = some true := by
  simp [truth]

/-! ### Unsequenced accesses (C11 6.5p2) -/

def actA : Act := Act.start 0 (fd "main" .external .external none) addBody

def ctxA : Ctx := ⟨L2, actA⟩

def plusNode : ExprNode := .arith .add (.signed 32) (ex (.intConst 0)) (ex (.intConst 0)) false

/-- `(i = 1) + i`: a write and a read of the same `int`, unsequenced:
no step, and the redex is in the slice, so it is undefined. -/
theorem unseq_write_read_ub (m : Mem) :
    RedInSlice T #[] (.op plusNode intTy [.val (.int 1) [⟨true, 0, 0, 4, false, false, false, .plain⟩], .val (.int 2) [⟨false, 0, 0, 4, false, false, false, .plain⟩]]) ∧
    ¬ ∃ r' m', Red ctxA (.op plusNode intTy [.val (.int 1) [⟨true, 0, 0, 4, false, false, false, .plain⟩], .val (.int 2) [⟨false, 0, 0, 4, false, false, false, .plain⟩]])
      m r' m' := by
  refine ⟨⟨by simp [RExpr.done], by simp [NodeInSlice, plusNode, arithIntOf]⟩, ?_⟩
  rintro ⟨r', m', h⟩
  cases h with
  | vmStride hk => simp [vmStride, plusNode] at hk
  | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
  | arith _ hnc _ =>
    exact hnc 0 1 _ _ (by decide) rfl rfl (by unfold Conflict Touch.Same; decide)
  | farith hk => simp [arithFltOf] at hk
  | _ => first | contradiction | simp_all [cplxArithOf, cmpCplxOf, fltFmt]

/-- `i + i`: two reads do not conflict, and the sum is computed. -/
theorem unseq_reads_step (m : Mem) :
    Red ctxA (.op plusNode intTy [.val (.int 1) [⟨false, 0, 0, 4, false, false, false, .plain⟩], .val (.int 2) [⟨false, 0, 0, 4, false, false, false, .plain⟩]]) m
      (.val (.int 3) [⟨false, 0, 0, 4, false, false, false, .plain⟩, ⟨false, 0, 0, 4, false, false, false, .plain⟩]) m := by
  refine .arith rfl ?_ (by decide)
  rintro i j f g - hf hg ⟨x, hx, y, hy, -, hw⟩
  have hf' := List.mem_of_getElem? hf
  have hg' := List.mem_of_getElem? hg
  simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at hf' hg'
  subst hf' hg'
  simp only [List.mem_singleton] at hx hy
  subst hx hy
  simp at hw

def assignNode : ExprNode := .assign (ex (.var (.local "i"))) (ex (.intConst 0))

/-- `i = i++` (C11 6.5p2, 6.5.16p3): the store of the assignment and
the side effect of `i++` on `i` are unsequenced, so there is no step. -/
theorem assign_clash_ub (m' : Mem) (r' : RExpr) :
    ¬ Red ctxA (.op assignNode intTy [.loc (.blk 0 0 .whole) [], .val (.int 5) [⟨false, 0, 0, 4, false, false, false, .plain⟩, ⟨true, 0, 0, 4, false, false, false, .plain⟩]])
      intObj r' m' := by
  -- No step to a value; so none that defers the store (`Red.defer`).
  suffices H : ∀ r' m', Red ctxA (.op assignNode intTy [.loc (.blk 0 0 .whole) [], .val (.int 5)
      [⟨false, 0, 0, 4, false, false, false, .plain⟩, ⟨true, 0, 0, 4, false, false, false, .plain⟩]]) intObj r' m' →
      (∀ st e, r' ≠ .pend st e) → False by
    intro h
    by_cases hp : ∃ st e, r' = .pend st e
    · cases h with
      | defer _ _ hi => exact H _ _ hi (fun _ _ h => by cases h)
      | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
      | _ => obtain ⟨_, _, hp⟩ := hp; cases hp
    · exact H _ _ h fun st e he => hp ⟨st, e, he⟩
  intro r' m' h hnp
  cases h with
  | defer => exact hnp _ _ rfl
  | compoundRead _ _ _ hd => simp [RExpr.done] at hd
  | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
  | assignNullptr _ ht => cases ht
  | assign _ hacc _ hs hcl =>
    have : accessOf ctxA.L.target (ctxA.L.enums ctxA.act.unit) (ex (.var (.local "i"))).ty = some (.int 4 true, 4) := rfl
    rw [this] at hacc; cases hacc
    cases hs with
    | mk hr _ _ _ =>
      cases hr with
      | blk =>
        exact hcl (by unfold WriteClash Touch.Same; decide)

/-! ### Signed left shift (c17-137) -/

def shlNode : ExprNode := .arith .shl (.signed 32) (ex (.intConst (-1))) (ex (.intConst 1)) false

/-- `(-1) << 1` at `int`, its operands evaluated: a value step to -2
(`Red.arith`; GCC's two's complement, c17-137, undefined in C17
6.5.7p4), and the redex is not undefined (no `RedWrong`). -/
theorem shl_negative_step (m : Mem) :
    Red ctxA (.op shlNode intTy [.val (.int (-1)) [], .val (.int 1) []]) m (.val (.int (-2)) []) m ∧
      ¬ RedWrong ctxA (.op shlNode intTy [.val (.int (-1)) [], .val (.int 1) []]) m := by
  have hs' : ∀ m, Red ctxA (.op shlNode intTy [.val (.int (-1)) [], .val (.int 1) []]) m (.val (.int (-2)) []) m := by
    intro m
    refine .arith rfl ?_ (by decide)
    rintro i j f g - hf - ⟨x, hx, -⟩
    have hf' := List.mem_of_getElem? hf
    simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at hf'
    subst hf'; simp at hx
  refine ⟨hs' m, ?_⟩
  rintro (⟨-, h⟩ | h)
  · exact h ⟨_, _, hs' m⟩
  · cases h with
    | placed _ _ hn => exact hn ⟨_, _, hs' _⟩
    | picked _ _ _ _ hn => exact hn ⟨_, _, hs' _⟩
    | bitField _ hb _ => cases hb
    | volBitField _ _ _ _ _ hb => cases hb
    | _ => simp_all [shlNode, RedInSlice, NodeInSlice, accessed, NullptrRedex, vmStride, vaAccessed, bfAccessed]

/-! ### The environment -/

/-- An allocation by the environment creates a shared, exposed object it
owns, at the address it gives. -/
theorem env_alloc_shared (m' : Mem) (h : Mem.EnvOps EnvSpec.any.imageArea Mem.empty [.alloc 16 8] m') :
    ∃ blk, m'.blocks 0 = some blk ∧ blk.shared ∧ blk.exposed ∧ blk.owner = .envHeap ∧ blk.addr = some 16 := by
  cases h with
  | alloc _ _ hb _ _ hn =>
    cases hn
    simp only [Mem.alloc, Mem.update, Mem.empty, ↓reduceIte, Option.some.injEq] at hb ⊢
    subst hb
    exact ⟨_, rfl, rfl, rfl, rfl, rfl⟩

/-- A unit object, shared, at 16. -/
def sharedUnitObj : Mem := mem1 (blk0 fxInt 4 4 (.object true) .unit (some 16) true)

/-- The environment may not free the units' objects: no `EnvOps`, and a
contract violation. -/
theorem env_free_unit_rejected : (¬ ∃ m', Mem.EnvOps EnvSpec.any.imageArea sharedUnitObj [.free 16] m') ∧
    Mem.EnvBadOps EnvSpec.any.imageArea sharedUnitObj [.free 16] := by
  refine ⟨fun ⟨m', h⟩ => ?_, .freeBad fun b blk hb _ ho => ?_⟩
  · cases h with
    | free hb _ ho _ _ =>
      simp only [sharedUnitObj, mem1] at hb
      split at hb
      · cases hb; cases ho
      · cases hb
  · by_cases h0 : b = 0
    · subst h0; simp only [sharedUnitObj, mem1, ↓reduceIte, Option.some.injEq] at hb; subst hb; cases ho
    · simp [sharedUnitObj, mem1, h0] at hb

/-- The contract of `f`: it returns 0, touching nothing. -/
def retZeroSpec : EnvSpec :=
  { contract := fun f => if f = "f" then { allowed := fun _ _ _ _ _ _ ev => ev = .extRet (some (.mk 32 0)) [] }
      else Contract.any }

/-- A response the contract does not allow is a contract violation, and
nothing else. -/
theorem contract_rejects_ret (e : RExpr) (c : ExprCont) (k : Cont) (a : Act) (m : Mem) (s' : State) :
    Step L2 retZeroSpec log (.wait [.pending "f" [] [] intTy e c k a] m) (some (.extRet (some (.mk 32 1)) [])) s' →
      s' = .envWrong := by
  intro h
  cases h with
  | extRet hal | extRetNoreturnUB hal => simp [retZeroSpec] at hal
  | envBad => rfl
  | asmBad h => simp [AsmViolation] at h
  | envPlaceUB _ hc => simp [ContractOK, retZeroSpec] at hc

/-- The startup-like memory of `L2` with `add`'s block not shared. -/
def addUnshared : Mem :=
  { blocks := fun b => if b = 2 then some (blk0 .untyped 1 1 (.function (some 1) "add") .unit none false) else none,
    next := 5, clock := 1, retMasks := [], handoffViews := [], vaSlots := fun _ _ => none, ambRep := id, vaLive := fun _ _ => false }

/-- The environment can call only functions shared with it. -/
theorem callIn_unshared_rejected (fa u : Nat) (d : FunctionDecl) (body : FunctionBody) :
    ¬ CallInTarget L2 addUnshared fa u d body := by
  rintro ⟨b, blk, -, hb, -, hsh, -⟩
  by_cases h2 : b = 2
  · subst h2; simp only [addUnshared, ↓reduceIte, Option.some.injEq] at hb; subst hb; cases hsh
  · simp [addUnshared, h2] at hb

end VerifiedCC.C.SemTests
