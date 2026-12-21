/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.C.SemTests
import VerifiedCC.C.InitOrderFacts

/-!
# Regression tests of the C semantics: the first review of PR 10

Definitions-only tests, like `SemTests.lean` (whose fixtures they reuse),
one or more per finding of the review; `scripts/mutation-check.sh` checks
that each rejects its mutation (docs/design/MUTATIONS.md, *PR 10 review 1,
C semantics*):

* sequence points (C11 6.5p2, 6.5.17p2, 6.5.2.2p10): `seq_point_settles`,
  `assign_after_seq_ok`, `seq_sibling_conflict_ub`, `call_return_settles`
  (`Touch.settled`, `WriteClash`); a builtin settles as a call does,
  `builtin_return_settles`, `assign_builtin_ok`;
* `++`/`--` with a side effect in the operand (`a[a[0]++]++`):
  `incdec_clash_ub`, `ptr_incdec_clash_ub`;
* type compatibility (C11 6.2.7): `compat_semantic` (`qtCompat`,
  `funCompat`), `call_add_enters` (an internal call through a typedef
  spelling of the definition's type enters the callee with its
  parameters bound and an internal frame);
* unused declarations: `unused_decl_ignored` (`unitSyms`);
* linking at open startup: `openInit_requires_WF`;
* external calls: `ext_call_type_ub` (`ExtCallOK`);
* function pointers from the environment: `abi_fun_ptr_roundtrip`
  (`OfAbi.funPtr`);
* bounds: `static_addr_out_of_bounds_ub` (`InitAddrsOK`),
  `ptradd_input_bound` (`Mem.PtrAdd`), `char_view_whole_array` (the
  character view of an array element reaches the whole array);
* pointer conversions: `ptr_conv_misaligned_ub` (`Conv.ptrToPtr`);
* falling off a non-`void` function: `fallthrough_unused_ok`
  (`Step.nullStop`);
* dangling pointers as arguments: `dangling_arg_ub` (`Passable`);
* initialiser lists: `init_list_order`, `init_first_runs` (`Step.initStore`);
* the environment's static storage at startup: `env_static_startup`
  (`InitMem`);
* returning from `main`: `main_return_calls_exit` (`CStep.mainRet`),
  `exit_never_returns` (`CStep.step`).
-/

namespace VerifiedCC.C.SemTestsR1

variable {P : LeanCFrontend.Ast.Program}

open LeanCFrontend LeanCFrontend.Ast
open VerifiedCC.C.SemTests

-- The trace before a step: the tests hold after any.
variable (log : List Event)

/-! ### Helpers -/

/-- Operands that touched nothing never conflict. -/
theorem noConflict_empty (fs : List Footprint) (h : ∀ f ∈ fs, f = []) : NoConflict fs := by
  rintro i j f g - hf - ⟨x, hx, -⟩
  rw [h f (List.mem_of_getElem? hf)] at hx
  cases hx

/-- An operand that touched nothing conflicts with no other. -/
theorem noConflict_nil_left (g : Footprint) : NoConflict [[], g] := by
  rintro i j f f' hij hf hf' ⟨x, hx, y, hy, -⟩
  match i, j, hf, hf' with
  | 0, _, hf, _ => cases hf; cases hx
  | _, 0, _, hf' => cases hf'; cases hy
  | 1, 1, _, _ => exact hij rfl
  | _ + 2, _, hf, _ => cases hf
  | _, _ + 2, _, hf' => cases hf'

/-- A node whose operands are all values that touched nothing has no
conflict at any evaluable position. -/
theorem noExprConflict_vals (n : ExprNode) (ty : QualType) (kids : List RExpr)
    (h : ∀ k ∈ kids, ∃ v, k = .val v []) : ¬ ExprConflict (.op n ty kids) := by
  rintro ⟨n', ty', kids', r', e', hp, i, j, ki, kj, -, hi, -, hc⟩
  cases hp with
  | here =>
    obtain ⟨v, rfl⟩ := h ki (List.mem_of_getElem? (unseqKids_getElem? hi))
    first | exact hc.elim | (obtain ⟨x, hx, -⟩ := hc; simp [RExpr.touched] at hx)
  | kid hk hp' => obtain ⟨v, rfl⟩ := h _ (List.mem_of_getElem? hk); cases hp'

/-- A pointer into a block, at an offset that the access alignment
divides, when that alignment divides the block's, is aligned in every
consistent placement. -/
theorem aligned_of (m : Mem) (b : BlockId) (blk : Block) (off al : Nat) (hb : m.blocks b = some blk)
    (h₁ : al ∣ blk.align) (h₂ : al ∣ off) : Mem.Aligned m (.blk b off) al := by
  intro pl hc
  have h := (hc.1.1 b blk hb).1
  simp only [Mem.locOf]
  exact Nat.mod_eq_zero_of_dvd (Nat.dvd_add (Nat.dvd_trans h₁ (Nat.dvd_of_mod_eq_zero h)) h₂)

/-! ### Sequence points -/

def commaNode : ExprNode := .comma (ex (.intConst 0)) (ex (.intConst 0))

/-- `(i++, i)`: the comma's sequence point (C11 6.5.17p2) settles the
accesses of its first operand. -/
theorem seq_point_settles (m m' : Mem) (r : RExpr) :
    Red ctxA (.op commaNode intTy [.val (.int 0) [⟨false, 0, 0, 4, false, false, false, .plain⟩, ⟨true, 0, 0, 4, false, false, false, .plain⟩]]) m r m' →
      r = .seqd commaNode intTy [⟨false, 0, 0, 4, true, false, false, .plain⟩, ⟨true, 0, 0, 4, true, false, false, .plain⟩] (.src (ex (.intConst 0))) := by
  intro h
  cases h with
  | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
  | commaL hk => cases hk; rfl

/-- `i = (i++, i)` is defined (C11 6.5.17p2, 6.5.16p3): the increment is
settled before the right operand's value, so the store does not clash
with it. -/
theorem assign_after_seq_ok : ∃ r' m', Red ctxA (.op assignNode intTy [.loc (.blk 0 0) [],
    .val (.int 1) [⟨false, 0, 0, 4, true, false, false, .plain⟩, ⟨true, 0, 0, 4, true, false, false, .plain⟩, ⟨false, 0, 0, 4, false, false, false, .plain⟩]]) intObj r' m' := by
  refine ⟨_, _, .assign rfl rfl (noConflict_nil_left _) (.mk (.blk rfl rfl rfl (by decide)
    (aligned_of _ _ _ 0 4 rfl (Nat.dvd_refl 4) (Nat.dvd_zero 4))) rfl rfl rfl) ?_⟩
  unfold WriteClash Touch.Same
  decide

/-- `(i++, 0) + i` is undefined (C11 6.5p2): the comma's sequence point
orders the increment only within the comma, not with the other operand
of `+`. -/
theorem seq_sibling_conflict_ub (m : Mem) :
    ¬ ∃ r' m', Red ctxA (.op plusNode intTy [.val (.int 0) [⟨false, 0, 0, 4, true, false, false, .plain⟩, ⟨true, 0, 0, 4, true, false, false, .plain⟩],
      .val (.int 2) [⟨false, 0, 0, 4, false, false, false, .plain⟩]]) m r' m' := by
  rintro ⟨r', m', h⟩
  cases h with
  | vmStride hk => simp [vmStride, plusNode] at hk
  | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
  | arith _ hnc _ =>
    exact hnc 0 1 _ _ (by decide) rfl rfl (by unfold Conflict Touch.Same; decide)
  | farith hk => simp [arithFltOf] at hk
  | _ => first | contradiction | simp_all [cplxArithOf, cmpCplxOf, fltFmt]

/-- `i = f(i++)`: returning from the call settles the accesses of its
operands (the sequence point before the call, C11 6.5.2.2p10), so the
store of the assignment no longer clashes with the increment. -/
theorem call_return_settles (E : EnvSpec) :
    Step L2 E log (.ret (.int 3) .stop actA
        [.internal (.op assignNode intTy [.loc (.blk 0 0) [], .hole [⟨false, 0, 0, 4, false, false, false, .plain⟩, ⟨true, 0, 0, 4, false, false, false, .plain⟩]])
          .discard .stop actA] intObj) none
      (.expr (.op assignNode intTy [.loc (.blk 0 0) [], .val (.int 3) [⟨false, 0, 0, 4, true, true, false, .plain⟩, ⟨true, 0, 0, 4, true, true, false, .plain⟩]])
        .discard .stop actA [] intObj) :=
  .retInternal (by simp [Passable, Val.Indet]) (.kid (i := 1) rfl .here)

/-! ### Builtins with a side effect in the operand -/

def popNode : ExprNode := .builtin (.popcount 32) ⟨[ex (.var (.local "i"))]⟩ "" false

/-- `__builtin_popcount(i++)` with `i` at 7: the builtin returns 3 like a
call (C17 6.5.2.2p10), settling the read and write of the increment. -/
theorem builtin_return_settles (m m' : Mem) (r : RExpr) :
    Red ctxA (.op popNode intTy [.val (.int 7) [⟨false, 0, 0, 4, false, false, false, .plain⟩, ⟨true, 0, 0, 4, false, false, false, .plain⟩]]) m r m' →
      r = .val (.int 3) [⟨false, 0, 0, 4, true, true, false, .plain⟩, ⟨true, 0, 0, 4, true, true, false, .plain⟩] := by
  intro h
  cases h with
  | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
  | builtin hb => rw [show bitBuiltin (.popcount 32) 7 = some 3 by decide] at hb; cases hb; rfl

/-- `i = __builtin_popcount(i++)` with `i` at 7 is defined, and stores 3:
the increment is settled when the builtin returns, so the store does not
clash with it (GCC gives 3). -/
theorem assign_builtin_ok : ∃ r' m', Red ctxA (.op assignNode intTy [.loc (.blk 0 0) [],
    .val (.int 3) [⟨false, 0, 0, 4, true, true, false, .plain⟩, ⟨true, 0, 0, 4, true, true, false, .plain⟩]]) intObj r' m' := by
  refine ⟨_, _, .assign rfl rfl (noConflict_nil_left _) (.mk (.blk rfl rfl rfl (by decide)
    (aligned_of _ _ _ 0 4 rfl (Nat.dvd_refl 4) (Nat.dvd_zero 4))) rfl rfl rfl) ?_⟩
  unfold WriteClash Touch.Same
  decide

/-! ### `++` and `--` with a side effect in the operand -/

def incNode : ExprNode := .incDec false true (ex (.var (.local "i"))) (.signed 32) intTy false

/-- `a[a[0]++]++` (C11 6.5p2, 6.5.2.4p2): the outer update of `a[0]` is
unsequenced with the inner one, in its operand. -/
theorem incdec_clash_ub (m' : Mem) (r' : RExpr) :
    ¬ Red ctxA (.op incNode intTy [.loc (.blk 0 0) [⟨false, 0, 0, 4, false, false, false, .plain⟩, ⟨true, 0, 0, 4, false, false, false, .plain⟩]]) intObj r' m' := by
  refine VerifiedCC.C.noStep_of_imm (by simp [RExpr.done]) (by simp) (fun r' m' h hnp => ?_) _ _
  cases h with
  | defer => exact hnp _ _ rfl
  | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
  | incDec _ hacc _ _ _ hl _ _ hcl =>
    have : accessOf ctxA.L.target (ex (.var (.local "i"))).ty = some (.int 4 true, 4) := rfl
    rw [this] at hacc; cases hacc
    obtain ⟨_, _, hl⟩ := hl.toLoad
    cases hl with
    | mk hr _ _ =>
      cases hr with
      | blk => exact hcl (by unfold WriteClash Touch.Same; decide)
  | fincDec _ _ hf => simp [arithFltOf] at hf

def ptrTy : QualType := .mk (.pointer intTy) {} none

def ptrIncNode : ExprNode := .ptrIncDec false true (.mk (.var (.local "p")) ptrTy .lvalue default) 4

/-- The same for a pointer: `*p[p[0]++ - q]++`-like updates of one
pointer object in the operand and by the operator. -/
theorem ptr_incdec_clash_ub (m' : Mem) (r' : RExpr) :
    ¬ Red ctxA (.op ptrIncNode ptrTy [.loc (.blk 0 0) [⟨false, 0, 0, 8, false, false, false, .plain⟩, ⟨true, 0, 0, 8, false, false, false, .plain⟩]]) intObj
      r' m' := by
  refine VerifiedCC.C.noStep_of_imm (by simp [RExpr.done]) (by simp) (fun r' m' h hnp => ?_) _ _
  cases h with
  | defer => exact hnp _ _ rfl
  | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
  | ptrIncDec _ _ hl _ _ hcl =>
    cases hl with
    | mk hr _ _ =>
      cases hr with
      | blk => exact hcl (by unfold WriteClash Touch.Same; decide)

/-! ### Type compatibility (C11 6.2.7) -/

/-- `int`, written through `typedef int I`. -/
def intI : QualType := .mk (.int .int) {} (some "I")

/-- `I f(I, I)`. -/
def addTyI : FunType := .mk intI [intI, intI] false true

def constInt : QualType := .mk (.int .int) { const := true } none

/-- Compatibility ignores typedef spellings, keeps qualifiers (6.7.3p10),
completes arrays (6.7.6.2p6), and tells integer types apart. -/
theorem compat_semantic : funCompat addTy addTyI = true ∧ qtCompat constInt intTy = false ∧
    tyCompat (.array intTy .incomplete) (.array intTy (.fixed 4)) = true ∧ tyCompat (.int .int) (.int .uint) = false ∧
    funCompat (.mk intTy [] false false) addTy = true ∧
    funCompat (.mk intTy [] false false) (.mk intTy [.mk (.int .short) {} none] false true) = false := by
  decide

/-! ### Unused declarations: a declaration (no definition) of `double unused`, and
`int main(void) { return 0; }` -/

def mainTy : FunType := .mk intTy [] false true

def mainRet0 : FunctionBody := { params := #[], locals := #[], body := .ret (some (ex (.intConst 0))) }

def mainFd (b : FunctionBody) : FunctionDecl := { fd "main" .external .external (some b) with type := mainTy }

def unitU : Program where
  target := "x86_64-linux"
  composites := #[]
  enums := #[]
  strings := #[]
  globals := #[{ gv "unused" .external .declaration with type := .mk (.float .double) {} none, align := 8 }]
  functions := #[mainFd mainRet0]

def LU : Linked := { target := T, profile := fun _ => VerifiedCC.C.Profile.base, units := [unitU] }

/-- The unused declaration is not a symbol of the program (as in the
intake), so the units link. -/
theorem unused_decl_ignored : LU.syms = [⟨none, "main"⟩] ∧ LU.WF := by
  have hs : LU.syms = [⟨none, "main"⟩] := by decide
  have ho : LU.objDecls ⟨none, "main"⟩ = [] := rfl
  have hod : LU.objDefs ⟨none, "main"⟩ = [] := rfl
  have hf : LU.funDecls ⟨none, "main"⟩ = [(0, mainFd mainRet0)] := rfl
  have hfd : LU.funDefs ⟨none, "main"⟩ = [(0, mainFd mainRet0, mainRet0)] := rfl
  have hr : ∀ (u : Nat) (P : Program), LU.units[u]? = some P → ∀ g ∈ P.globals.toList, ∀ i, g.init = some i →
      ∀ sym ∈ staticInitRefs i.typed, ∀ g' ∈ P.globals.toList, g'.symbol = sym → g'.threadLocal = false := by
    intro u P hP g hg i hi
    rcases u with _ | u <;> simp [LU] at hP
    subst hP; simp [unitU] at hg; subst hg; simp [gv] at hi
  refine ⟨hs, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hr, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by decide⟩⟩
  · intro P hP; simp only [LU, List.mem_singleton] at hP; subst hP; rfl
  all_goals intro s hs'; rw [hs, List.mem_singleton] at hs'; subst hs'
  all_goals simp only [ho, hod, hf, hfd, List.mem_singleton, List.not_mem_nil, forall_eq, false_implies,
    implies_true, List.length_nil, List.length_singleton]
  all_goals first | decide | trivial | exact Linked.compatTy_none (by decide) | (intro h; exact absurd h (by decide))

/-! ### Linking at open startup: a declaration (no definition) of `int x`, and
`unsigned x = 0;` -/

def unitX1 : Program where
  target := "x86_64-linux"
  composites := #[]
  enums := #[]
  strings := #[]
  globals := #[gv "x" .external .declaration]
  functions := #[mainFd { mainRet0 with body := .expr (ex (.var (.global "x"))) }]

def gx2 : GlobalVar := { gv "x" .external .definition with type := .mk (.int .uint) {} none }

def unitX2 : Program where
  target := "x86_64-linux"
  composites := #[]
  enums := #[]
  strings := #[]
  globals := #[gx2]
  functions := #[]

def LX : Linked := { target := T, profile := fun _ => VerifiedCC.C.Profile.base, units := [unitX1, unitX2] }

/-- The declarations' types are incompatible (C11 6.2.7p2), so the units
do not link and the open semantics has no initial state. -/
theorem openInit_requires_WF (s : State × List Event) : ¬ openInit LX s := by
  rintro ⟨hwf, -⟩
  have hd : LX.objDecls ⟨none, "x"⟩ = [(0, gv "x" .external .declaration), (1, gx2)] := rfl
  have := hwf.sameObjType ⟨none, "x"⟩ (by decide) (0, gv "x" .external .declaration) (by rw [hd]; simp)
    (1, gx2) (by rw [hd]; simp)
  obtain ⟨R, -, -, h⟩ := this.2
  change tyCompatIn R _ (.int .int) (.int .uint) = true at h
  simp only [tyCompatIn] at h
  exact absurd h (by decide)

/-! ### External calls: `int f(int);` defined by the environment, called through `int (*)(void)` -/

def fTy : FunType := .mk intTy [intTy] false true

def voidFty : FunType := .mk intTy [] false true

def callF : ExprNode := .call (ex (.var (.global "f"))) #[] voidFty false

def unitF : Program where
  target := "x86_64-linux"
  composites := #[]
  enums := #[]
  strings := #[]
  globals := #[]
  functions := #[{ fd "f" .external .none none with type := fTy },
    mainFd { mainRet0 with body := .expr (ex callF) }]

def LF : Linked := { target := T, profile := fun _ => VerifiedCC.C.Profile.base, units := [unitF] }

/-- The environment's `f`, at 16. -/
def fMem : Mem := mem1 (blk0 .untyped 1 1 (.function none "f") .env (some 16) true)

/-- The call's type is not compatible with the declared one (C11
6.5.2.2p9): no call, internal or external, is made. -/
theorem ext_call_type_ub (E : EnvSpec) (c : ExprCont) (k : Cont) (a : Act) (stk : List Frame) (l : Option Event)
    (s' : State) : ¬ CallStep LF E log (.op callF intTy [.val (.ptr (.blk 0 0)) []]) c k a stk fMem l s' := by
  intro h
  cases h with
  | internal hp _ _ _ hb _ hk | internalVol hp _ _ _ hb _ hk | internalVa hp _ _ _ hb _ hk =>
    cases hp with
    | here =>
      simp only [fMem, mem1] at hb
      split at hb
      · cases hb; cases hk
      · cases hb
    | kid hi hp' =>
      rename_i i _ _
      match i, hi with
      | 0, hi => cases hi; cases hp'
  | external hp hv _ hn hb _ hk hdecl =>
    cases hp with
    | here =>
      simp only [valsOf, Option.map, Option.some.injEq, Prod.mk.injEq, List.cons.injEq, Val.ptr.injEq] at hv
      obtain ⟨⟨rfl, rfl⟩, -⟩ := hv
      simp only [Mem.norm, VerifiedCC.Spike.Ptr.blk.injEq] at hn
      obtain ⟨rfl, -⟩ := hn
      simp only [fMem, mem1, ↓reduceIte, Option.some.injEq] at hb
      subst hb
      cases hk
      have hd : LF.funDecls ⟨none, "f"⟩ = [(0, { fd "f" .external .none none with type := fTy })] := rfl
      obtain ⟨⟨-, hpr, -, -, hdecl⟩, -, hcall⟩ := hdecl
      have h₁ := hdecl _ (by rw [hd]; exact List.mem_singleton_self _)
      have h₂ := hcall.1
      try replace h₂ := h₂.1
      revert hpr h₁ h₂
      cases ‹FunType› with
      | mk r ps v pr =>
      intro hpr h₁ h₂
      cases hpr
      obtain ⟨R₁, -, -, h₁⟩ := h₁
      obtain ⟨R₂, -, -, h₂⟩ := h₂
      simp only [tyCompatIn, fTy, voidFty, funCompatIn, Bool.and_eq_true, ↓reduceIte, Bool.and_true] at h₁ h₂
      cases ps with
      | nil => simp [paramsCompatIn] at h₁
      | cons _ _ => simp [paramsCompatIn] at h₂
    | kid hi hp' =>
      rename_i i _ _
      match i, hi with
      | 0, hi => cases hi; cases hp'

/-! ### Function pointers from the environment -/

def fnQT : QualType := .mk (.function (.mk intTy [] false true)) {} none

/-- A function `g` of the units, exposed at 4096. -/
def fnMem : Mem := mem1 (blk0 .untyped 1 1 (.function (some 0) "g") .unit (some 4096) true)

/-- The environment gives back the address of an exposed function, as a
function pointer: it designates that function. -/
theorem abi_fun_ptr_roundtrip : OfAbi T #[] #[] fnMem (.pointer fnQT) (.mk 64 4096) fnMem (.ptr (.blk 0 0)) := by
  refine .funPtr rfl (.one ⟨_, rfl, rfl, rfl, rfl, rfl⟩ fun b' ⟨blk', hb, _⟩ => ?_)
  by_cases h : b' = 0
  · exact h
  · simp [fnMem, mem1, h] at hb

/-! ### Bounds of static address initialisers: `int x; int *p = &x + 2;` -/

def pInit : GlobalInit := { typed := .zero, flat := #[.addr "x" 8] }

def gP : GlobalVar := { gv "p" .external .definition with type := ptrTy, align := 8, init := some pInit }

def unitP : Program where
  target := "x86_64-linux"
  composites := #[]
  enums := #[]
  strings := #[]
  globals := #[gv "x" .external .tentative, gP]
  functions := #[]

def LP : Linked := { target := T, profile := fun _ => VerifiedCC.C.Profile.base, units := [unitP] }

/-- `&x + 2` is not within `x` (C11 6.5.6p8): in every startup memory
the address check fails, so the program is undefined from startup. -/
theorem static_addr_out_of_bounds_ub (m : Mem) (hm : InitMem LP m) : ¬ InitAddrsOK LP m := by
  intro h
  have hd : LP.objDefs ⟨none, "p"⟩ = [(0, gP)] := rfl
  obtain ⟨b, blk, hr, hb, -, hle⟩ :=
    h ⟨none, "p"⟩ (by decide) (0, gP) (by rw [hd]; exact List.mem_singleton_self _) pInit rfl "x" 8 (by simp [pInit])
  have : LP.resolve 0 "x" = some 0 := by decide
  rw [this] at hr; cases hr
  obtain ⟨blk', hb', hi, -⟩ := hm.blocks 0 ⟨none, "x"⟩ (by decide)
  rw [hb] at hb'; cases hb'
  cases hi with
  | fnUnit hd' => cases hd'
  | fnEnv hd' => exact absurd rfl hd'
  | objUnit hd' hn _ hs =>
    have : LP.objDefs ⟨none, "x"⟩ = [(0, gv "x" .external .tentative)] := rfl
    rw [this] at hd'; cases hd'; cases hn; rw [hs] at hle; exact absurd hle (by decide)
  | objEnv _ hd' => cases hd'

/-- Pointer arithmetic needs its operand within the object too (C11
6.5.6p8): `p - 8` from 12 bytes into an 8-byte object is undefined, even
though the result would be inside. -/
theorem ptradd_input_bound (p : Ptr) : ¬ Mem.PtrAdd intObj (.blk 0 12) (-8) p := by
  intro h
  cases h with
  | blk hb _ _ hoff =>
    simp only [intObj, mem1, ↓reduceIte, Option.some.injEq] at hb; subst hb
    simp [blk0] at hoff

/-- A character pointer to the first element of `int a[2]` reaches every
byte of the array (C11 6.2.6.1p4, 6.3.2.3p7, 6.5.6p8, 7.24.1p1;
docs/C-SEMANTICS.md, *Pointer operations*): `(unsigned char *)&a[0] + 5`
is defined. -/
theorem char_view_whole_array : Mem.PtrAdd intObj (.blk 0 0) 5 (.blk 0 5) :=
  .blk (blk := blk0 (fxInts 2) 8 4 (.object true) .unit none false) rfl rfl rfl (by decide) (by decide) (by decide)

/-! ### Alignment at pointer conversions -/

def charQT : QualType := .mk (.int .char) {} none

/-- `(int *)((char *)&x + 1)` is undefined at the conversion (C11
6.3.2.3p7), even if the result is never used. -/
theorem ptr_conv_misaligned_ub (m' : Mem) (v : Val) :
    ¬ Conv T P intObj .pointerToPointer (.pointer charQT) (.pointer intTy) (.ptr (.blk 0 1)) m' v := by
  intro h
  cases h with
  | fltToWide hk => rcases hk with h | h <;> cases h
  | ptrToPtr hdst hal =>
    cases hdst
    rcases hal with hv | hv | hal
    · cases hv
    · exact absurd hv (by decide)
    have := hal (fun _ => 8) (placement_one _ 8 (by decide) (by decide) (by decide) (by simp [blk0]))
    simp only [ptrAlign, rowAlign, objAlign, scalarAlign, intTy, QualType.ty, QualType.quals, Option.orElse, Option.getD] at this
    exact absurd this (by decide)
  | fltToInt _ hsrc => cases hsrc
  | fltToFlt _ hsrc => cases hsrc
  | _ => first | contradiction | simp_all [cplxArithOf, cmpCplxOf, fltFmt]

/-- `unsigned char buf[8]; (int *)buf`, the direct spelling the intake
admits since #755 PR 2 (C-SEMANTICS `c17-129`): `buf`'s block has
recorded alignment 1 and no revealed address, so a permitted placement
puts it at an odd address, and the conversion has no step, where C17
defines it in the placements that align `buf` (6.3.2.3p7). -/
def charArrObj : Mem := mem1 (blk0 (fxBytes 8) 8 1 (.object true) .unit none false)

def ucharQT : QualType := .mk (.int .uchar) {} none

theorem direct_narrow_unrevealed_ub (m' : Mem) (v : Val) :
    ¬ Conv T P charArrObj .pointerToPointer (.pointer ucharQT) (.pointer intTy) (.ptr (.blk 0 0)) m' v := by
  intro h
  cases h with
  | fltToWide hk => rcases hk with h | h <;> cases h
  | ptrToPtr hdst hal =>
    cases hdst
    rcases hal with hv | hv | hal
    · cases hv
    · exact absurd hv (by decide)
    have := hal (fun _ => 9) (placement_one _ 9 (by decide) (by decide) (by decide) (by simp [blk0]))
    simp only [ptrAlign, rowAlign, objAlign, scalarAlign, intTy, QualType.ty, QualType.quals, Option.orElse, Option.getD] at this
    exact absurd this (by decide)
  | fltToInt _ hsrc => cases hsrc
  | fltToFlt _ hsrc => cases hsrc
  | _ => first | contradiction | simp_all [cplxArithOf, cmpCplxOf, fltFmt]

/-- The other half of the mixed case: a placement at 8, aligned for
`int`, is permitted too, so the loss is of an execution C17 defines
(6.3.2.3p7), not of a value misaligned in every placement. -/
theorem charArrObj_aligned_placement : Mem.Placement charArrObj (fun _ => 8) ∧
    Mem.locOf (fun _ => 8) (charArrObj.norm (.blk 0 0)) % ptrAlign T P intTy = 0 := by
  refine ⟨placement_one _ 8 (by decide) (by decide) (by decide) (by simp [blk0]), ?_⟩
  simp only [ptrAlign, rowAlign, objAlign, scalarAlign, intTy, QualType.ty, QualType.quals, Option.orElse,
    Option.getD]
  decide

/-- `unsigned char buf[8]; unsigned char *b = buf; (struct S *)b` for a
`struct S` of the unit of alignment 4 (`struct S { int x; }`), the
spelling the intake admits since #755 PR 3 (`Slice.checkCompCast`
refused it; C-SEMANTICS `c17-129`; tests/lean/VoidPtrTests
`voidptr_outside`, where the bare decay `(struct S *)buf` stays
`slice.conv`): as `direct_narrow_unrevealed_ub`, a permitted placement puts
`buf` at an odd address and the conversion has no step, where C17
defines it in the placements that align `buf` (6.3.2.3p7; the placement
at 8 of `charArrObj_aligned_placement` aligns it for 4 too). -/
theorem direct_struct_unrevealed_ub {c : CompositeId} (hc : compAlign P.composites c = some 4)
    (m' : Mem) (v : Val) :
    ¬ Conv T P charArrObj .pointerToPointer (.pointer ucharQT) (.pointer (.mk (.composite c) {} none))
      (.ptr (.blk 0 0)) m' v := by
  intro h
  cases h with
  | fltToWide hk => rcases hk with h | h <;> cases h
  | ptrToPtr hdst hal =>
    cases hdst
    rcases hal with hv | hv | hal
    · cases hv
    · exact absurd hv (by simp [addsQuals, ucharQT, QualType.ty, CType.same])
    have := hal (fun _ => 9) (placement_one _ 9 (by decide) (by decide) (by decide) (by simp [blk0]))
    simp only [ptrAlign, rowAlign, objAlign, hc, QualType.ty, QualType.quals, Option.orElse, Option.getD] at this
    exact absurd this (by decide)
  | fltToInt _ hsrc => cases hsrc
  | fltToFlt _ hsrc => cases hsrc
  | _ => first | contradiction | simp_all [cplxArithOf, cmpCplxOf, fltFmt]

/-! ### Falling off the end of a non-`void` function -/

/-- `int f(void) { }` called as `f();` (C11 6.9.1p12): reaching the `}`
returns no value, and the caller discards it, so the call is defined. -/
theorem fallthrough_unused_ok (E : EnvSpec) (k : Cont) (m : Mem) :
    Step L2 E log (.stmt .null .stop actA [.internal (.hole []) .discard k actA] m) none
      (.ret .void .stop actA [.internal (.hole []) .discard k actA] m) ∧
    Step L2 E log (.ret .void .stop actA [.internal (.hole []) .discard k actA] m) none
      (.expr (.val .void []) .discard k actA [] m) ∧
    Step L2 E log (.expr (.val .void []) .discard k actA [] m) none (.stmt .null k actA [] m) :=
  ⟨.nullStop, .retInternal (by simp [Passable, Val.Indet]) .here, .discardV⟩

/-! ### Dangling pointers as arguments -/

/-- A dead `int` object (block 0) and the function `add` of unit 1
(block 2). -/
def dangMem : Mem :=
  { blocks := fun b => if b = 0 then some { blk0 fxInt 4 4 (.object true) .unit none false with alive := false, died := some 1 }
      else if b = 2 then some (blk0 .untyped 1 1 (.function (some 1) "add") .unit none false) else none,
    next := 3, clock := 2, retMasks := [], handoffViews := [], vaSlots := fun _ _ => none, ambRep := id, vaLive := fun _ _ => false }

def callP : ExprNode := .call (ex (.var (.global "add"))) #[ex (.intConst 0), ex (.intConst 0)] addTy false

/-- After `{ int x; p = &x; }`, `add(p, 1)` passes an indeterminate pointer
(C11 6.2.4p2): undefined, as at the environment boundary, even though
`add` ignores its argument. -/
theorem dangling_arg_ub (E : EnvSpec) (c : ExprCont) (k : Cont) (a : Act) (stk : List Frame) (l : Option Event)
    (s' : State) :
    ¬ CallStep L2 E log (.op callP intTy [.val (.ptr (.blk 2 0)) [], .val (.ptr (.blk 0 0)) [], .val (.int 1) []]) c k a
      stk dangMem l s' := by
  intro h
  cases h with
  | internal hp hv _ _ _ _ _ _ _ _ _ hpass | internalVol hp hv _ _ _ _ _ _ _ _ _ hpass
  | internalVa hp hv _ _ _ _ _ _ _ _ _ _ hpass =>
    cases hp with
    | here =>
      simp only [valsOf, Option.map, Option.some.injEq, Prod.mk.injEq, List.cons.injEq] at hv
      obtain ⟨⟨-, rfl⟩, -⟩ := hv
      obtain ⟨blk, hb, hal⟩ := hpass _ (List.mem_cons_self ..)
      simp [dangMem] at hb
      subst hb
      cases hal
    | kid hi hp' =>
      rename_i i _ _
      match i, hi with
      | 0, hi | 1, hi | 2, hi => cases hi; cases hp'
  | external hp hv _ hn hb _ hk =>
    cases hp with
    | here =>
      simp only [valsOf, Option.map, Option.some.injEq, Prod.mk.injEq, List.cons.injEq, Val.ptr.injEq] at hv
      obtain ⟨⟨rfl, -⟩, -⟩ := hv
      simp only [Mem.norm, VerifiedCC.Spike.Ptr.blk.injEq] at hn
      obtain ⟨rfl, -⟩ := hn
      simp [dangMem] at hb
      subst hb
      cases hk
    | kid hi hp' =>
      rename_i i _ _
      match i, hi with
      | 0, hi | 1, hi | 2, hi => cases hi; cases hp'

/-! ### Initialiser lists: `int a[2] = { i++, i++ };` -/

def st0 : InitStep := .store #[.element 0] (ex (.intConst 0))

def e1 : Ast.Expr := ex (.intConst 1)

def st1 : InitStep := .store #[.element 1] e1

/-- The initialisation occurs in initialiser list order (C11 6.7.9p19),
and 6.7.9p23 leaves the evaluations of the values indeterminately
sequenced: from the two steps, the first initialiser is evaluated just
before its store (`Step.initStore`), or either one is evaluated and held,
its store to wait for its turn (`Step.initEarly`). No other step is
taken. -/
theorem init_list_order (E : EnvSpec) (b : BlockId) (k : Cont) (a : Act) (stk : List Frame) (m : Mem)
    (l : Option Event) (s : State) (h : Step L2 E log (.stmt .null (.initRest b tableTy [st0, st1] k) a stk m) l s) :
    s = .expr (.src (ex (.intConst 0))) (.init b 0 intTy) (.initRest b tableTy [st1] k) a stk m ∨
      s = .expr (.src (ex (.intConst 0))) (.initHold b tableTy [] #[.element 0] (ex (.intConst 0)) [.step st1])
        k a stk m ∨
      s = .expr (.src e1) (.initHold b tableTy [.step st0] #[.element 1] e1 []) k a stk m := by
  unfold st0 at h
  cases h with
  | initStoreBF hsub => simp [bfSubobject, tableTy] at hsub
  | initStore hsub =>
    cases hsub.symm.trans (rfl : subobject L2.target (L2.comps a.unit) tableTy [.element 0] = some (0, intTy))
    exact .inl rfl
  | initEarly heq =>
    rcases InitOrderFacts.split_two heq with ⟨rfl, h, rfl⟩ | ⟨rfl, h, rfl⟩
    · cases h; exact .inr (.inl rfl)
    · unfold st1 at h; cases h; exact .inr (.inr rfl)

/-- The second initialiser is evaluated first: an execution C17 6.7.9p23
allows (`int a[2] = { f(), g() }` may call `g` first). -/
theorem init_second_first (E : EnvSpec) (b : BlockId) (k : Cont) (a : Act) (stk : List Frame) (m : Mem) :
    Step L2 E log (.stmt .null (.initRest b tableTy [st0, st1] k) a stk m) none
      (.expr (.src e1) (.initHold b tableTy [.step st0] #[.element 1] e1 []) k a stk m) :=
  .initEarly (pre := [st0]) (post := []) rfl (.inl ⟨4, intTy, rfl⟩)
    (by rintro ⟨i, p, t, ty₁, cat₁, loc₁, rhs, ty, cat, loc, hi, -⟩; rcases i with _ | _ | i <;> simp [st0, st1, e1, ex] at hi) (by decide)

/-- **The first value may be held too** (issue #688), so that a later
value can still be evaluated before the first write: in `int a[2] =
{seed(a), probe()}`, C17 allows `seed`, `probe`, then the two writes. -/
theorem init_first_held (E : EnvSpec) (b : BlockId) (k : Cont) (a : Act) (stk : List Frame) (m : Mem) :
    Step L2 E log (.stmt .null (.initRest b tableTy [st0, st1] k) a stk m) none
      (.expr (.src (ex (.intConst 0))) (.initHold b tableTy [] #[.element 0] (ex (.intConst 0)) [.step st1])
        k a stk m) :=
  .initEarly (pre := []) (post := [st1]) rfl (.inl ⟨0, intTy, rfl⟩)
    (by rintro ⟨i, p, t, ty₁, cat₁, loc₁, rhs, ty, cat, loc, hi, -⟩; rcases i with _ | _ | i <;> simp [st0, st1, e1, ex] at hi) (by decide)

/-- **A held write waits for the sibling's evaluation** (issue #812): at
the start of the second value's evaluation, the first one held, no step
starts the held value's write (nor does any later expression step: the
held write is a statement rule, `Step.initSlotsHeld`), so it comes after
the whole second evaluation, never between two of its sequence points,
which C17 6.7.9p23 also allows (a fidelity gap, not a loss of definedness:
docs/C-SEMANTICS.md, *The order of an initialiser's writes*). When #812
lands, this test is to be inverted. -/
theorem init_held_write_waits (E : EnvSpec) (b : BlockId) (k k' : Cont) (a a' : Act) (stk stk' : List Frame)
    (m m' : Mem) (e : Ast.Expr) (v₀ : Val) (fp₀ : Footprint) (l : Option Event) :
    ¬ Step L2 E log (.expr (.src e) (.initHold b tableTy [.held #[.element 0] (ex (.intConst 0)) v₀ fp₀]
      #[.element 1] e1 []) k a stk m) l (.expr (.val v₀ fp₀) (.init b 0 intTy) k' a' stk' m') := by
  intro h
  generalize hs : State.expr (.val v₀ fp₀) (.init b 0 intTy) k' a' stk' m' = s' at h
  cases h with
  | call _ hc _ => subst hs; cases hc
  | _ => cases hs

/-- **Then the second value, before the first write**: with the first
value held, a step starts evaluating the second (`Step.initSlotsEarly`);
the writes are later, in list order (`Step.initSlotsHeld`). -/
theorem init_second_after_held (E : EnvSpec) (b : BlockId) (k : Cont) (a : Act) (stk : List Frame) (m : Mem)
    (v : Val) (fp : Footprint) :
    Step L2 E log (.stmt .null (.initSlots b tableTy [.held #[.element 0] (ex (.intConst 0)) v fp, .step st1] k)
        a stk m) none
      (.expr (.src e1) (.initHold b tableTy [.held #[.element 0] (ex (.intConst 0)) v fp] #[.element 1] e1 [])
        k a stk m) :=
  .initSlotsEarly (pre := [.held #[.element 0] (ex (.intConst 0)) v fp]) (post := []) rfl
    (.inl ⟨4, intTy, rfl⟩)
    (by
      rintro ⟨i, p, t, ty₁, cat₁, loc₁, rhs, ty, cat, loc, hi, -⟩
      rcases i with _ | i <;> simp [InitSlot.pendingSteps, st1, e1, ex] at hi) (fun h => absurd h (by decide))

/-- Its value is then held, and the first store still comes first: from
the held state the first step is taken (`Step.initSlotsStep`), its
initialiser then evaluated and stored before the held value's store
(`Step.initSlotsHeld`), or the first value is evaluated and held too
(`Step.initSlotsEarly`). The held value is not written first. -/
theorem init_held_waits (E : EnvSpec) (b : BlockId) (k : Cont) (a : Act) (stk : List Frame) (m : Mem)
    (v : Val) (fp : Footprint) (l : Option Event) (s : State)
    (h : Step L2 E log (.stmt .null (.initSlots b tableTy [.step st0, .held #[.element 1] e1 v fp] k) a stk m) l s) :
    s = .stmt .null (.initRest b tableTy [st0] (.initSlots b tableTy [.held #[.element 1] e1 v fp] k)) a stk m ∨
      s = .expr (.src (ex (.intConst 0))) (.initHold b tableTy [] #[.element 0] (ex (.intConst 0))
        [.held #[.element 1] e1 v fp]) k a stk m := by
  cases h with
  | initSlotsStep => exact .inl rfl
  | initSlotsEarly heq =>
    rcases InitOrderFacts.split_two heq with ⟨rfl, h, rfl⟩ | ⟨-, h, -⟩
    · unfold st0 at h; cases h; exact .inr rfl
    · cases h

/-- **The first slot's value may be evaluated early too**
(`Step.initSlotsEarly`), ahead of an already held later value: a step
starts its evaluation, its write to wait for it to be held. -/
theorem init_slots_head_held (E : EnvSpec) (b : BlockId) (k : Cont) (a : Act) (stk : List Frame) (m : Mem)
    (v : Val) (fp : Footprint) :
    Step L2 E log (.stmt .null (.initSlots b tableTy [.step st0, .held #[.element 1] e1 v fp] k) a stk m) none
      (.expr (.src (ex (.intConst 0))) (.initHold b tableTy [] #[.element 0] (ex (.intConst 0))
        [.held #[.element 1] e1 v fp]) k a stk m) :=
  .initSlotsEarly (pre := []) (post := [.held #[.element 1] e1 v fp]) rfl
    (.inl ⟨0, intTy, rfl⟩)
    (by
      rintro ⟨i, p, t, ty₁, cat₁, loc₁, rhs, ty, cat, loc, hi, -⟩
      rcases i with _ | i <;> simp [InitSlot.pendingSteps, st0, ex] at hi) (by decide)

/-- And it is taken. -/
theorem init_first_runs (E : EnvSpec) (b : BlockId) (k : Cont) (a : Act) (stk : List Frame) (m : Mem) :
    Step L2 E log (.stmt .null (.initRest b tableTy [st0, st1] k) a stk m) none
      (.expr (.src (ex (.intConst 0))) (.init b 0 intTy) (.initRest b tableTy [st1] k) a stk m) :=
  .initStore rfl (fun _ h => nomatch h)

/-- A store before a zero step (`int t[2] = {0}`'s shape): the zero
step does not overtake it (its place after the store is the frontend's,
[c17-57]; C17 6.7.9p10, p21 give its value); the store's initialiser is
evaluated, just before its store or held for it. -/
theorem init_store_before_zero (E : EnvSpec) (b : BlockId) (k : Cont) (a : Act) (stk : List Frame) (m : Mem)
    (l : Option Event) (s : State)
    (h : Step L2 E log (.stmt .null (.initRest b tableTy [st0, .zero #[.element 1]] k) a stk m) l s) :
    s = .expr (.src (ex (.intConst 0))) (.init b 0 intTy) (.initRest b tableTy [.zero #[.element 1]] k) a stk m ∨
      s = .expr (.src (ex (.intConst 0))) (.initHold b tableTy [] #[.element 0] (ex (.intConst 0))
        [.step (.zero #[.element 1])]) k a stk m := by
  unfold st0 at h
  cases h with
  | initStoreBF hsub => simp [bfSubobject, tableTy] at hsub
  | initStore hsub =>
    cases hsub.symm.trans (rfl : subobject L2.target (L2.comps a.unit) tableTy [.element 0] = some (0, intTy))
    exact .inl rfl
  | initEarly heq =>
    rcases InitOrderFacts.split_two heq with ⟨rfl, h, rfl⟩ | ⟨-, h, -⟩
    · cases h; exact .inr rfl
    · cases h

/-! The order of the values' evaluations (C17 6.7.9p23, issue #688):
any store's value may be evaluated before the steps ahead of it, and is
then held until its store's turn; a value with the implicit conversion
as if by assignment (`convAtWrite`) only as the head step's
(`init_conv_waits`). -/

def e2 : Ast.Expr := ex (.intConst 2)

def st2 : InitStep := .store #[.element 2] e2

/-- **Any later value, not only the next one's**: `a[2]`'s initialiser is
evaluated first, `a[0]`'s and `a[1]`'s steps still ahead. -/
theorem init_third_first (E : EnvSpec) (b : BlockId) (k : Cont) (a : Act) (stk : List Frame) (m : Mem) :
    Step L2 E log (.stmt .null (.initRest b tableTy [st0, st1, st2] k) a stk m) none
      (.expr (.src e2) (.initHold b tableTy [.step st0, .step st1] #[.element 2] e2 []) k a stk m) :=
  .initEarly (pre := [st0, st1]) (post := []) rfl (.inl ⟨8, intTy, rfl⟩)
    (by rintro ⟨i, p, t, ty₁, cat₁, loc₁, rhs, ty, cat, loc, hi, -⟩
        rcases i with _ | _ | _ | i <;> simp [st0, st1, st2, e1, e2, ex] at hi) (by decide)

/-- **The value is held** in its store's slot (`Step.initHoldV`). -/
theorem init_hold_keeps (E : EnvSpec) (b : BlockId) (k : Cont) (a : Act) (stk : List Frame) (m : Mem)
    (v : Val) (fp : Footprint) :
    Step L2 E log (.expr (.val v fp) (.initHold b tableTy [.step st0] #[.element 1] e1 []) k a stk m) none
      (.stmt .null (.initSlots b tableTy [.step st0, .held #[.element 1] e1 v fp] k) a stk m) :=
  .initHoldV

/-- **Once a value is held, any later pending value** with no implicit
conversion may be evaluated too (`Step.initSlotsEarly`), past the held
one (a converted one waits, `init_slots_conv_waits`). -/
theorem init_slots_early (E : EnvSpec) (b : BlockId) (k : Cont) (a : Act) (stk : List Frame) (m : Mem)
    (v : Val) (fp : Footprint) :
    Step L2 E log (.stmt .null (.initSlots b tableTy [.step st0, .held #[.element 1] e1 v fp, .step st2] k) a stk m) none
      (.expr (.src e2) (.initHold b tableTy [.step st0, .held #[.element 1] e1 v fp] #[.element 2] e2 []) k a stk m) :=
  .initSlotsEarly (pre := [.step st0, .held #[.element 1] e1 v fp]) (post := []) rfl
    (.inl ⟨8, intTy, rfl⟩)
    (by
      rintro ⟨i, p, t, ty₁, cat₁, loc₁, rhs, ty, cat, loc, hi, -⟩
      rcases i with _ | _ | i <;> simp [InitSlot.pendingSteps, st0, st2, e2, ex] at hi) (fun h => absurd h (by decide))

/-- **A held value at the head is stored** into its subobject, as by
`Step.initStore` once evaluated (`Step.initSlotsHeld`). -/
theorem init_held_store (E : EnvSpec) (b : BlockId) (k : Cont) (a : Act) (stk : List Frame) (m : Mem)
    (v : Val) (fp : Footprint) :
    Step L2 E log (.stmt .null (.initSlots b tableTy [.held #[.element 1] e1 v fp] k) a stk m) none
      (.expr (.val v fp) (.init b 4 intTy) (.initSlots b tableTy [] k) a stk m) :=
  .initSlotsHeld rfl (fun _ h => nomatch h)

/-- **No slot left**: the initialisation is done (`Step.initSlotsNil`). -/
theorem init_slots_done (E : EnvSpec) (b : BlockId) (k : Cont) (a : Act) (stk : List Frame) (m : Mem) :
    Step L2 E log (.stmt .null (.initSlots b tableTy [] k) a stk m) none (.stmt .null k a stk m) :=
  .initSlotsNil

def st9 : InitStep := .store #[.element 9] e1

/-- **Only a value whose store has a destination is evaluated early**
(`InitStoreOK`): `a[9]` of `int a[4]` names no subobject, so from
`{0, [9] = 1}`'s steps only the first store's value is evaluated. -/
theorem init_early_needs_rule (E : EnvSpec) (b : BlockId) (k : Cont) (a : Act) (stk : List Frame) (m : Mem)
    (l : Option Event) (s : State) (h : Step L2 E log (.stmt .null (.initRest b tableTy [st0, st9] k) a stk m) l s) :
    s = .expr (.src (ex (.intConst 0))) (.init b 0 intTy) (.initRest b tableTy [st9] k) a stk m ∨
      s = .expr (.src (ex (.intConst 0))) (.initHold b tableTy [] #[.element 0] (ex (.intConst 0)) [.step st9])
        k a stk m := by
  unfold st0 at h
  cases h with
  | initStoreBF hsub => simp [bfSubobject, tableTy] at hsub
  | initStore hsub =>
    cases hsub.symm.trans (rfl : subobject L2.target (L2.comps a.unit) tableTy [.element 0] = some (0, intTy))
    exact .inl rfl
  | initEarly heq hok =>
    rcases InitOrderFacts.split_two heq with ⟨rfl, h, rfl⟩ | ⟨rfl, h, rfl⟩
    · cases h; exact .inr rfl
    unfold st9 at h
    cases h
    have h9 : subobject L2.target (L2.comps a.unit) tableTy [.element 9] = none := rfl
    have b9 : bfSubobject L2.target (L2.comps a.unit) tableTy [.element 9] = none := rfl
    rcases hok with ⟨off, sty, hsub⟩ | ⟨off, bf, hbf⟩
    · cases hsub.symm.trans h9
    · cases hbf.symm.trans b9

/-- A value with the frontend's implicit conversion as if by assignment
(6.7.9p11, 6.5.16.1p2) to `int`, of `x`. -/
def cv (x : Ast.Expr) : Ast.Expr := .mk (.conv .assign x false false []) intTy .rvalue default

/-- The store of `cv x` to `a[1]`. -/
def stc (x : Ast.Expr) : InitStep := .store #[.element 1] (cv x)

/-- **A converted value behind an earlier pending write waits**
(`convAtWrite`): in `long a[2] = { (exit(0), 0), mark() };` the
conversion of `mark()`'s value belongs to `a[1]`'s initialisation, after
`exit(0)` in every C17 order, so if `mark` returns without a value (its
use undefined, 6.9.1p12) the program still exits. From the steps of
`{0, x}`, with `x` of another arithmetic type (its implicit conversion,
6.7.9p11), the first step takes the first store (written at once or
held), never the second. -/
theorem init_conv_waits (E : EnvSpec) (b : BlockId) (k : Cont) (a : Act) (stk : List Frame) (m : Mem)
    (x : Ast.Expr) (l : Option Event) (s : State)
    (h : Step L2 E log (.stmt .null (.initRest b tableTy [st0, stc x] k) a stk m) l s) :
    s = .expr (.src (ex (.intConst 0))) (.init b 0 intTy) (.initRest b tableTy [stc x] k) a stk m ∨
      s = .expr (.src (ex (.intConst 0))) (.initHold b tableTy [] #[.element 0] (ex (.intConst 0)) [.step (stc x)])
        k a stk m := by
  unfold st0 at h
  cases h with
  | initStoreBF hsub => simp [bfSubobject, tableTy] at hsub
  | initStore hsub =>
    cases hsub.symm.trans (rfl : subobject L2.target (L2.comps a.unit) tableTy [.element 0] = some (0, intTy))
    exact .inl rfl
  | initEarly heq _ _ hc =>
    rcases InitOrderFacts.split_two heq with ⟨rfl, h, rfl⟩ | ⟨rfl, h, rfl⟩
    · cases h; exact .inr rfl
    unfold stc at h
    cases h
    exact nomatch hc rfl

/-- The double constant `1e30`, out of `int`'s range. -/
def big : Ast.Expr := .mk (.floatConst (.binary64 0x46293E5939A08CEA)) (.mk (.float .double) {} none) .rvalue default

/-- **Nor a floating value converted to an integer type**: in `int a[2]
= { (exit(0), 0), 1e30 };` the conversion of `1e30` is undefined
(6.3.1.4p1) but belongs to `a[1]`'s initialisation (6.7.9p11), after
`exit(0)`. C17 may evaluate the constant first and never convert it; the
model, whose conversion is the value's outermost node, does not evaluate
the second value first at all. -/
theorem init_conv_float_waits (E : EnvSpec) (b : BlockId) (k : Cont) (a : Act) (stk : List Frame) (m : Mem)
    (l : Option Event) (s : State)
    (h : Step L2 E log (.stmt .null (.initRest b tableTy [st0, stc big] k) a stk m) l s) :
    s = .expr (.src (ex (.intConst 0))) (.init b 0 intTy) (.initRest b tableTy [stc big] k) a stk m ∨
      s = .expr (.src (ex (.intConst 0))) (.initHold b tableTy [] #[.element 0] (ex (.intConst 0)) [.step (stc big)])
        k a stk m :=
  init_conv_waits (E := E) (b := b) (k := k) (a := a) (stk := stk) (m := m) (x := big) (l := l) (s := s) (h := h)

/-- **A converted value at the head is still evaluated early**: it is
the head step, so its write may follow at once and its
conversion is where the C17 order that writes it at once makes it;
holding it lets the later values be evaluated before its write. -/
theorem init_conv_head_held (E : EnvSpec) (b : BlockId) (k : Cont) (a : Act) (stk : List Frame) (m : Mem)
    (x : Ast.Expr) :
    Step L2 E log (.stmt .null (.initRest b tableTy [.store #[.element 0] (cv x), st1] k) a stk m) none
      (.expr (.src (cv x)) (.initHold b tableTy [] #[.element 0] (cv x) [.step st1]) k a stk m) :=
  .initEarly (pre := []) (post := [st1]) rfl (.inl ⟨0, intTy, rfl⟩)
    (by
      rintro ⟨i, p, t, ty₁, cat₁, loc₁, rhs, ty, cat, loc, hi, -⟩
      rcases i with _ | _ | i <;> simp [st1, e1, cv, ex] at hi) (fun _ => rfl)

/-- **Among the slots too** (`Step.initSlotsEarly`): with the first value
held but not written, the converted second value is not evaluated; it
waits for the first write (`Step.initSlotsHeld`). -/
theorem init_slots_conv_waits (E : EnvSpec) (b : BlockId) (k : Cont) (a : Act) (stk : List Frame) (m : Mem)
    (x : Ast.Expr) (v : Val) (fp : Footprint) :
    ¬ Step L2 E log (.stmt .null (.initSlots b tableTy [.held #[.element 0] (ex (.intConst 0)) v fp, .step (stc x)] k)
        a stk m) none
      (.expr (.src (cv x)) (.initHold b tableTy [.held #[.element 0] (ex (.intConst 0)) v fp] #[.element 1] (cv x) [])
        k a stk m) := by
  intro h
  cases h with
  | initSlotsEarly _ _ _ hc => exact nomatch hc rfl

/-- **Behind an implicit zero step too**: in `int a[2] = {[1] = x}`, with
`x` of another arithmetic type, the zero step of `a[0]` comes first, so
the converted value is not evaluated before it (`convAtWrite`: the head
step is the zero's). -/
theorem init_conv_waits_zero (E : EnvSpec) (b : BlockId) (k : Cont) (a : Act) (stk : List Frame) (m : Mem)
    (x : Ast.Expr) :
    ¬ Step L2 E log (.stmt .null (.initRest b tableTy [.zero #[.element 0], stc x] k) a stk m) none
      (.expr (.src (cv x)) (.initHold b tableTy [.step (.zero #[.element 0])] #[.element 1] (cv x) []) k a stk m) := by
  intro h
  generalize hs : State.expr (.src (cv x)) _ k a stk m = s at h
  cases h with
  | initEarly heq _ _ hc =>
    rcases InitOrderFacts.split_two heq with ⟨-, h, -⟩ | ⟨rfl, h, -⟩
    · cases h
    · unfold stc at h; cases h; exact nomatch hc rfl
  | _ => cases hs

/-- `int *`, and the array `int *a[2]`. -/
def intPtrTy : QualType := .mk (.pointer intTy) {} none
def ptrTableTy : QualType := .mk (.array intPtrTy (.fixed 2)) {} none

/-- An explicit conversion, `(int *)n`, written as a cast. -/
def castE (x : Ast.Expr) : Ast.Expr := .mk (.conv .intToPointer x true false []) intPtrTy .rvalue default

/-- **An explicit cast is the value's own** (6.5.4, not the
initialisation's conversion): in `int *a[2] = {0, (int *)n}` (the first value's
conversion left out) the second
value, a cast, is still evaluated early, behind the first pending write
(`convAtWrite` is false for a conversion from a cast). -/
theorem init_cast_early (E : EnvSpec) (b : BlockId) (k : Cont) (a : Act) (stk : List Frame) (m : Mem)
    (x : Ast.Expr) :
    Step L2 E log (.stmt .null (.initRest b ptrTableTy [st0, .store #[.element 1] (castE x)] k) a stk m) none
      (.expr (.src (castE x)) (.initHold b ptrTableTy [.step st0] #[.element 1] (castE x) []) k a stk m) :=
  .initEarly (pre := [st0]) (post := []) rfl (.inl ⟨8, intPtrTy, rfl⟩)
    (by
      rintro ⟨i, p, t, ty₁, cat₁, loc₁, rhs, ty, cat, loc, hi, -⟩
      rcases i with _ | _ | i <;> simp [st0, castE, ex] at hi) (by simp [convAtWrite, castE])

/-! ### Returning from `main` -/

/-- Returning 0 from `main` is the call `exit(0)` (C11 5.1.2.2.3): the
environment then has control during `exit`, so `atexit` handlers can
run and call back, and the process has not terminated yet. -/
theorem main_return_calls_exit (E : EnvSpec) (hpre : (E.contract "exit").pre (L2.profile actA.unit).std (Event.eraseLog (Mem.empty.histView log)) [Mem.empty.argView (.int 0)] Mem.empty.sharedView)
    (sp : Nat) :
    CStep L2 E (.run (.ret (.int 0) .stop actA [] Mem.empty) log) (some (.extCall "exit" [.mk 32 0] sp))
      (.run (.wait [exitFrame (.mk 32 0) actA] { Mem.empty with handoffViews := Mem.empty.sharedView :: Mem.empty.sharedView :: Mem.empty.handoffViews.tail }) (log ++ [.extCall "exit" [.mk 32 0] sp])) ∧
    ¬ (closedLTS L2 E).final (.run (.wait [exitFrame (.mk 32 0) actA] { Mem.empty with handoffViews := Mem.empty.sharedView :: Mem.empty.sharedView :: Mem.empty.handoffViews.tail }) log) :=
  ⟨.mainRet (.retOut (s := fun _ => none) (fun _ _ _ _ _ h => by cases h) rfl (.val (.int rfl))
    (.done fun _ _ _ hb => by simp [Cont.scopes, Mem.freeAll, Mem.empty] at hb)
    fun _ _ _ _ ⟨hb, _⟩ => by simp [Mem.empty] at hb) (by first | exact hpre | trivial),
    fun h => h⟩

/-- `exit` never returns to its caller (C11 7.22.4.4p6), whatever its
contract says. -/
theorem exit_never_returns (E : EnvSpec) (r : AbiVal) (a : Act) (m : Mem) (v : Option AbiVal) (ops : List EnvOp)
    (s' : CState) : ¬ CStep L2 E (.run (.wait [exitFrame r a] m) log) (some (.extRet v ops)) s' := by
  intro h
  cases h with
  | step _ _ _ hx => exact hx _ _ _ _ _ _ _ _ _ _ _ rfl rfl

/-! ### Internal calls enter the callee -/

/-- Memories whose blocks fit the placement of block `b` at `16 (b + 1)`,
with no recorded comparison. -/
def Small (m : Mem) : Prop :=
  (∀ b blk, m.blocks b = some blk → b < 8 ∧ blk.size ≤ 16 ∧ blk.align ∣ 16 ∧ blk.addr = none) ∧
    m.constraints = []

theorem small_consistent (m : Mem) (h : Small m) : Mem.Consistent m (fun b => 16 * (b + 1)) := by
  refine ⟨fun b blk hb => ?_, fun b b' blk blk' hne hb hb' _ _ => ?_, by simp [h.2]⟩
  · obtain ⟨h₁, h₂, h₃, h₄⟩ := h.1 b blk hb
    have hb8 : (b : Nat) < 8 := h₁
    have h0 := Nat.mod_eq_zero_of_dvd (Nat.dvd_trans h₃ (Nat.dvd_mul_right 16 (b + 1)))
    have hpos := (fun x : Nat => show 0 < 16 * (x + 1) by omega) b
    have hle := (fun x s : Nat => fun (_ : x < 8) (_ : s ≤ 16) => show 16 * (x + 1) + s ≤ Mem.addrBound from Nat.le_trans (by omega : 16 * (x + 1) + s ≤ 144) (by decide)) b _ hb8 h₂
    exact ⟨h0, hpos, Block.fits_of_le h0 hpos hle (by simp [h₄]), by simp [h₄]⟩
  · obtain ⟨-, h₂, -⟩ := h.1 b blk hb
    obtain ⟨-, h₂', -⟩ := h.1 b' blk' hb'
    have key : ∀ x y s s' : Nat, x ≠ y → s ≤ 16 → s' ≤ 16 →
        16 * (x + 1) + s ≤ 16 * (y + 1) ∨ 16 * (y + 1) + s' ≤ 16 * (x + 1) := by
      intros; omega
    exact key b b' _ _ hne h₂ h₂'

theorem small_alloc (m : Mem) (n al : Nat) (ty : DeclTy) (h : Small m) (hn : m.next < 8) (h₁ : n ≤ 16) (h₂ : al ∣ 16) :
    Small (m.alloc n al ty [] (.object true) .unit false).1 := by
  refine ⟨fun b blk hb => ?_, h.2⟩
  simp only [Mem.alloc, Mem.update] at hb
  split at hb
  · cases hb; subst_vars; exact ⟨hn, h₁, h₂, rfl⟩
  · exact h.1 b blk hb

theorem commit_blocks (m : Mem) (p : Ptr) (s : Bool) :
    (m.commit p s).blocks = m.blocks ∧ (m.commit p s).constraints = m.constraints := by
  unfold Mem.commit
  split
  · split <;> exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩

theorem small_store (m : Mem) (c : Chunk) (al : Nat) (p : Ptr) (v : Val) (b off : Nat) (m' : Mem) (h : Small m)
    (hs : m.Initialise c al p v b off m') : Small m' := by
  cases hs with
  | mk _ hb _ =>
    refine ⟨fun b' blk' hb' => ?_, (commit_blocks m p true).2.trans h.2⟩
    simp only [Mem.update] at hb'
    split at hb'
    · cases hb'; subst_vars; have := h.1 _ _ hb; exact this
    · rw [(commit_blocks m p true).1] at hb'; exact h.1 b' blk' hb'

/-- The function `add` of unit 1, as block 2. -/
def addFn : Block := blk0 .untyped 1 1 (.function (some 1) "add") .unit none false

def mC : Mem := { blocks := fun b => if b = 2 then some addFn else none, next := 5, clock := 1, retMasks := [], handoffViews := [], vaSlots := fun _ _ => none, ambRep := id, vaLive := fun _ _ => false }

theorem mC_small : Small mC := by
  refine ⟨fun b blk hb => ?_, rfl⟩
  simp only [mC] at hb
  split at hb
  · cases hb; subst_vars; exact ⟨by decide, by decide, by decide, rfl⟩
  · cases hb

/-- The block of a parameter, fresh at clock `t`. -/
def parBlk (t : Nat) (ty : DeclTy) : Block :=
  { size := 4, align := 4, contents := fun _ => .undef, alive := true, addr := none, exposed := false, born := t,
    died := none, volatile := [], kind := .object true, owner := .unit, ty }

/-- After allocating and assigning `a`. -/
def m1 : Mem := (mC.alloc 4 4 (L2.declTy 1 (param "a").var.type) [] (.object true) .unit false).1.update 5 (Mem.setBytes (parBlk 1 (L2.declTy 1 (param "a").var.type)) 0 ((bytesOfInt 4 (convInt T .int 40)).map .int))

/-- After allocating and assigning `b`. -/
def m2 : Mem := (m1.alloc 4 4 (L2.declTy 1 (param "b").var.type) [] (.object true) .unit false).1.update 6 (Mem.setBytes (parBlk 2 (L2.declTy 1 (param "b").var.type)) 0 ((bytesOfInt 4 (convInt T .int 2)).map .int))

/-- `add(40, 2)` written through the typedef `I f(I, I)` that spells the
definition's type differently (C11 6.2.7: the same type). -/
def callNodeI : ExprNode := .call (ex (.var (.global "add"))) #[ex (.intConst 40), ex (.intConst 2)] addTyI false

/-- The positive half of `call_add_silent`: unit 0's call of `add`,
which unit 1 defines, steps silently into unit 1's body, with the
parameters `a` and `b` allocated (blocks 5 and 6) and bound, and the
caller suspended in an internal frame. -/
theorem call_add_enters (E : EnvSpec) (c : ExprCont) (k : Cont) (stk : List Frame) :
    ∃ a' m' bs, Step L2 E log (.expr (.op callNodeI intTy [.val (.ptr (.blk 2 0)) [], .val (.int 40) [], .val (.int 2) []])
        c k actA stk mC) none (.stmt addBody.body (.endBlock bs .stop) a' (.internal (.hole []) c k actA :: stk) m') ∧
      a'.unit = 1 ∧ a'.fn = fd "add" .external .external (some addBody) ∧ a'.locals "a" = some 5 ∧
      a'.locals "b" = some 6 ∧ bs = [5, 6] := by
  have h₁ := small_alloc mC 4 4 (L2.declTy 1 (param "a").var.type) mC_small (by decide) (by decide) (by decide)
  have hs₁ : Mem.Initialise (mC.alloc 4 4 (L2.declTy 1 (param "a").var.type) [] (.object true) .unit false).1 (.int 4 true) 4 (.blk 5 0) (.int (convInt T .int 40)) 5 0 m1 :=
    .mk (.blk rfl rfl rfl (by decide) (aligned_of _ _ _ 0 4 rfl (Nat.dvd_refl 4) (Nat.dvd_zero 4))) rfl rfl
  have h₂ := small_alloc m1 4 4 (L2.declTy 1 (param "b").var.type) (small_store _ _ _ _ _ _ _ _ h₁ hs₁) (by decide) (by decide) (by decide)
  have hs₂ : Mem.Initialise (m1.alloc 4 4 (L2.declTy 1 (param "b").var.type) [] (.object true) .unit false).1 (.int 4 true) 4 (.blk 6 0) (.int (convInt T .int 2)) 6 0 m2 :=
    .mk (.blk rfl rfl rfl (by decide) (aligned_of _ _ _ 0 4 rfl (Nat.dvd_refl 4) (Nat.dvd_zero 4))) rfl rfl
  refine ⟨_, _, _, .call (by first | exact noExprConflict_vals _ _ _ (by simp) | trivial) (.internal (p := .blk 2 0) (b := 2) (u := 1) (sym := "add") .here rfl (noConflict_empty [[], [], []] (by simp)) rfl rfl rfl rfl rfl rfl
    (Linked.compatTy_none (by decide))
    (.cons (.inl (Linked.compatTy_none rfl)) (.cons (.inl (Linked.compatTy_none rfl)) .nil)) (by simp [Passable, Val.Indet]) rfl
    (.cons (v := .int 40) rfl rfl ⟨_, small_consistent _ h₁⟩ hs₁
      (.cons (v := .int 2) rfl rfl ⟨_, small_consistent _ h₂⟩ hs₂ .nil))) rfl,
    rfl, rfl, rfl, rfl, rfl⟩

/-! ### The environment's static storage at startup

A declaration (no definition) of `int *p`, and `int main(void) { p; ... }`,
where the foreign component
defines `p` to point to its private static `int x`. -/

def gEP : GlobalVar := { gv "p" .external .declaration with type := ptrTy, align := 8 }

def unitE : Program where
  target := "x86_64-linux"
  composites := #[]
  enums := #[]
  strings := #[]
  globals := #[gEP]
  functions := #[mainFd { mainRet0 with body := .expr (ex (.var (.global "p"))) }]

def LE : Linked := { target := T, profile := fun _ => VerifiedCC.C.Profile.base, units := [unitE] }

/-- `p`, the environment's, at 8192, holding the address 4096. -/
def bp : Block :=
  { size := 8, align := 8, contents := fun i => .int ((bytesOfInt 8 4096).getD i 0), alive := true,
    addr := some 8192, exposed := true, born := 0, died := none, volatile := [], shared := true, kind := .object true, owner := .env, ty := LE.declTy 0 gEP.type }

/-- `main`, at 12288. -/
def bm : Block :=
  { size := 1, align := 1, contents := fun _ => .undef, alive := true, addr := some 12288, exposed := true, born := 0,
    died := none, volatile := [], shared := true, kind := .function (some 0) "main", owner := .unit, ty := .untyped }

/-- The foreign component's private `x`, at 4096: no symbol of the units. -/
def bx : Block :=
  { size := 4, align := 4, contents := fun _ => .int 7, alive := true, addr := some 4096, exposed := true, born := 0,
    died := none, volatile := [], shared := true, kind := .object true, owner := .env, ty := .unknown }

def mE₀ : Mem :=
  { blocks := fun b => match b with
      | 0 => some bp
      | 1 => some bm
      | 2 => some bx
      | _ => none,
    next := 3, clock := 1, retMasks := [], handoffViews := [], vaSlots := fun _ _ => none, ambRep := id, vaLive := fun _ _ => false }

/-- `mE₀` with its own shared view as the one view at a handoff
(`InitMem.handoffViews`, #699). -/
def mE : Mem := { mE₀ with handoffViews := [mE₀.sharedView] }

theorem mE_cases (b : BlockId) (blk : Block) (h : mE.blocks b = some blk) :
    (b = 0 ∧ blk = bp) ∨ (b = 1 ∧ blk = bm) ∨ (b = 2 ∧ blk = bx) := by
  match b, h with
  | 0, h => exact .inl ⟨rfl, (Option.some.inj h).symm⟩
  | 1, h => exact .inr (.inl ⟨rfl, (Option.some.inj h).symm⟩)
  | 2, h => exact .inr (.inr ⟨rfl, (Option.some.inj h).symm⟩)
  | _ + 3, h => cases h

def plE : BlockId → Nat
  | 0 => 8192
  | 1 => 12288
  | 2 => 4096
  | _ => 0

/-- A startup memory of `LE` holds, besides the blocks of `p` and `main`,
the environment's `x` (block 2), exposed at the address `p` holds, so a
load of `*p` finds it. -/
theorem env_static_startup : InitMem LE mE := by
  have hs : LE.syms = [⟨none, "p"⟩, ⟨none, "main"⟩] := by decide
  have hd : LE.objDecls ⟨none, "p"⟩ = [(0, gEP)] := rfl
  have hst : LE.strs = [] := rfl
  refine ⟨by rw [hs, hst]; decide, rfl, fun b s h => ?_, fun i x h => by simp [hst] at h, fun b h₁ h₂ => ?_, fun b h => ?_, fun b blk hb _ _ => ?_,
    fun b blk hb => ?_, fun b blk hb => ?_, fun b blk hb => ?_, fun _ => rfl, fun _ => rfl, rfl, rfl, fun _ => rfl, rfl, rfl,
    ⟨plE, ?_, ?_, by simp [mE, mE₀]⟩, fun _ _ => rfl, fun _ _ => rfl,
    fun b blk hb => by
    revert hb; simp only [mE, mE₀]; intro hb; repeat' split at hb
    all_goals first | (injection hb with hb; subst hb; rfl) | simp at hb,
    fun b blk hb => by
    revert hb; simp only [mE, mE₀]; intro hb; repeat' split at hb
    all_goals first | (injection hb with hb; subst hb; rfl) | simp at hb⟩
  · rw [hs] at h
    match b, h with
    | 0, h =>
      cases h
      refine ⟨bp, rfl, .objEnv (u := 0) (g := gEP) (by rw [hd]; exact List.mem_singleton_self _) rfl ?_
        (fun d hd' e n he _ => by rw [hd, List.mem_singleton] at hd'; subst hd'; cases he) rfl
        (fun d hd' => by rw [hd, List.mem_singleton] at hd'; subst hd'; exact Nat.dvd_refl _) rfl rfl
        (by decide) (by rw [hd]; rfl) ⟨_, by rw [hd]; exact List.mem_singleton_self _, rfl, .inl (by decide)⟩, rfl, rfl, rfl⟩
      intro d hd' n hn
      rw [hd, List.mem_singleton] at hd'
      subst hd'
      injection hn
    | 1, h => cases h; exact ⟨bm, rfl, .fnUnit rfl rfl rfl rfl rfl rfl rfl, rfl, rfl, rfl⟩
    | _ + 2, h => cases h
  · rw [hs, hst] at h₁
    match b, h₁, h₂ with
    | 2, _, _ => exact ⟨bx, rfl, rfl, rfl, rfl, rfl, rfl, by decide, rfl, rfl⟩
    | _ + 3, _, h₂ => exact absurd h₂ (by simp [mE, mE₀])
  · match b, h with
    | _ + 3, _ => rfl
  · intro i _
    rcases mE_cases b blk hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact .inl ⟨_, rfl⟩
    · cases ‹bm.isObject = true›
    · exact .inl ⟨_, rfl⟩
  · rcases mE_cases b blk hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨fun _ => .sym (s := ⟨none, "p"⟩) (by rw [hs]; rfl) rfl, fun _ => rfl⟩
    · exact ⟨fun _ => .sym (s := ⟨none, "main"⟩) (by rw [hs]; rfl) rfl, fun _ => rfl⟩
    · exact ⟨fun _ => .env (blk := bx) rfl rfl, fun _ => rfl⟩
  · rcases mE_cases b blk hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  · rcases mE_cases b blk hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  · intro b blk hb
    rcases mE_cases b blk hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      exact ⟨by decide, by decide, by decide, fun a ha => by cases ha; rfl⟩
  · intro b b' blk blk' hne hb hb' _ _
    rcases mE_cases b blk hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases mE_cases b' blk' hb' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      first | exact absurd rfl hne | decide

/-- The environment's private static storage has a positive size (C17
6.2.6.1p2): `mE` with the block of `x` empty is no startup memory. -/
def mE0 : Mem := { mE with blocks := fun b => if b = 2 then some { bx with size := 0 } else mE.blocks b }

theorem env_static_zero_size : ¬ InitMem LE mE0 := by
  intro h
  have hs : LE.syms.length = 2 := by decide
  obtain ⟨blk, hb, hst⟩ := h.envStatic 2 (by rw [hs]; exact Nat.le_refl 2) (by decide)
  simp only [mE0, ↓reduceIte] at hb
  cases hb
  exact absurd hst.2.2.2.2.2.1 (by decide)

/-! ### `__builtin_trap()` (milestone 4)

GCC's manual (*Other Builtins*): `__builtin_trap()` makes the program
terminate abnormally. With nothing else left to evaluate it steps to
`trapped` (`Step.trap`), the open and closed semantics' trap, which is
not final: a run reaching it behaves as `Beh.trap` after its trace. -/

theorem trap_steps (L : Linked) (E : EnvSpec) (ty : QualType) (c : ExprCont) (k : Cont) (a : Act)
    (stk : List Frame) (m : Mem) :
    Step L E log (.expr (.op (.builtin .trap ⟨[]⟩ "" false) ty []) c k a stk m) none .trapped :=
  .trap (r' := .hole []) (noExprConflict_vals _ _ _ (by simp)) .here

/-- `__builtin_trap()` as written unfolds, with no operands, to the redex
`Step.trap` takes (`builtinKids`): it is not stuck like a builtin without
a semantics. -/
theorem trap_unfolds (X : Ctx) (ty : QualType) (cat : ValueCat) (loc : SrcPos) (m : Mem) :
    Red X (.src (.mk (.builtin .trap ⟨[]⟩ "" false) ty cat loc)) m (.op (.builtin .trap ⟨[]⟩ "" false) ty []) m :=
  .unfold (es := []) rfl

theorem trapped_traps (L : Linked) (E : EnvSpec) :
    (openLTS L E).trap (.trapped, log) ∧ ¬ (openLTS L E).final (.trapped, log) ∧
      (closedLTS L E).trap (.run .trapped log) ∧ ¬ (closedLTS L E).final (.run .trapped log) :=
  ⟨trivial, fun h => h, trivial, fun h => h⟩

/-! #### What a target trap is permitted by (`Beh.Improves`)

A target trap is permitted by a source trap after the same trace, or by
source UB or `envBad` after a prefix of its trace, and by nothing else.
These pin the definitions; no mutation of `Beh.Improves` or
`Beh.HasPrefix` that would break them leaves the refinement proofs of
`Sem/Behaviour.lean` intact (`a target trap permitted like a fault`, or
`every trace a prefix of a trap's`, both fail there first). -/

open VerifiedCC.Sem in
theorem target_trap_improves :
    (Beh.trap [1, 2] : Beh Nat).Improves (.trap [1, 2]) ∧
      (Beh.trap [1, 2] : Beh Nat).Improves (.ub [1]) ∧
      (Beh.trap [1, 2] : Beh Nat).Improves (.envBad [1, 2]) := by
  refine ⟨.inl rfl, .inr (.inl ⟨[1], .inl rfl, by simp [Beh.HasPrefix]⟩),
    .inr (.inl ⟨[1, 2], .inr rfl, by simp [Beh.HasPrefix]⟩)⟩

open VerifiedCC.Sem in
/-- A target trap does not refine normal termination, a source trap
after another trace (longer, shorter or different), a fault, or UB or
`envBad` after a trace that is not a prefix of the trap's. -/
theorem target_trap_not_improves :
    ¬ (Beh.trap [1] : Beh Nat).Improves (.term [1]) ∧
      ¬ (Beh.trap [1] : Beh Nat).Improves (.trap [2]) ∧
      ¬ (Beh.trap [1] : Beh Nat).Improves (.trap []) ∧
      ¬ (Beh.trap [1] : Beh Nat).Improves (.trap [1, 2]) ∧
      ¬ (Beh.trap [1] : Beh Nat).Improves (.fault [1]) ∧
      ¬ (Beh.trap [1] : Beh Nat).Improves (.ub [2]) ∧
      ¬ (Beh.trap [1] : Beh Nat).Improves (.envBad [1, 2]) := by
  simp [Beh.Improves, Beh.HasPrefix]

end VerifiedCC.C.SemTestsR1
