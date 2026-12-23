/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.C.SemTestsR2
import VerifiedCC.C.WritableTactics

/-!
# Regression tests of the C semantics: the third review of PR 10

Definitions-only tests, like `SemTests.lean`, `SemTestsR1.lean` and
`SemTestsR2.lean` (whose fixtures they reuse), one or more per finding of
the review; `scripts/mutation-check.sh` checks that each rejects its
mutation (docs/design/MUTATIONS.md, *PR 10 review 3, C semantics*):

* the environment's state across calls: `exit_sees_atexit`
  (`ContractOK`, `Contract.allowed`), `open_step_logs`
  (`openLTS`), `closed_step_logs` (`CStep.step`);
* placements in the target's address space: `long_ptrToInt_defined`
  (`Mem.addrBound`, `RedUB.ptrToIntRange`);
* unsequenced conflicts before later calls (C11 6.5p2):
  `conflict_before_calls_ub` (`Step.exprConflictUB`, `KidsConflict`);
* observable operations before a call diverges: `output_then_diverge`
  (`Step.envStep`), `envStep_contract_checked` (`EnvViolation`);
* old-style external definitions (6.5.2.2p6): `ext_knr_arg_exception`
  (`ExtTypeOK`, `Contract.knr`);
* empty old-style definitions against prototypes (6.7.6.3p15):
  `empty_oldstyle_proto_unlinkable` (`Linked.WF.knrProto`);
* one-past designators of incomplete arrays (6.5.6p8, 6.7.2.1p18):
  `one_past_incomplete_decay_ok`, `past_one_past_incomplete_decay_ub`
  (`decayExtent`);
* `const` automatic objects (6.7.3p6): `const_local_readonly`,
  `const_param_readonly` (`Block.ConstAt` of the declared type), `const_local_init_ok`
  (`Step.initV`, `Mem.Initialise`);
* the type of `main` at closing (5.1.2.2.1): `ptr_main_not_booted`,
  `va_main_not_booted`
  (`MainDef`);
* placements are not angelic (TS 6010): `compound_placement_ub`
  (`RedUB.placed`, `Mem.RevealMore`).
-/

namespace VerifiedCC.C.SemTestsR3

open LeanCFrontend LeanCFrontend.Ast
open VerifiedCC.C.SemTests VerifiedCC.C.SemTestsR1 VerifiedCC.C.SemTestsR2

-- The trace before a step: the tests hold after any.
variable (log : List Event)

/-! ### The environment's state across calls: `atexit(h); return 0;` -/

/-- The handler `h`, a function pointer at 4096. -/
def hPtr : AbiVal := .mk 64 4096

/-- `atexit` registered `h` earlier in the execution. -/
def logReg : List Event := [.extCall "atexit" [hPtr] 0x7f08, .extRet (some (.mk 32 0)) []]

/-- `exit` calls the handlers that `atexit` registered before it
terminates (C11 7.22.4.4p2): it may terminate at once only if none was
registered. -/
def atexitSpec : EnvSpec :=
  { contract := fun f => if f = "exit" then
      { allowed := fun _ log _ hist _ _ ev => ev = .exit 0 [] ∧ (.extCall "atexit" [hPtr] 0 ∈ log → hist ≠ []) }
    else Contract.any }

/-- The contract of `exit` sees the registration made by an earlier,
completed call: after it, `exit` may not terminate without calling the
handler; without it, it may. -/
theorem exit_sees_atexit (r : AbiVal) (a : Act) (m : Mem) :
    Step L2 atexitSpec [] (.wait [exitFrame r a] m) (some (.exit 0 [])) .halted ∧
      ¬ Step L2 atexitSpec logReg (.wait [exitFrame r a] m) (some (.exit 0 [])) .halted := by
  refine ⟨.exit ⟨rfl, by simp [Mem.histView, histViewOf]⟩ .nil, fun h => ?_⟩
  cases h with
  | exit hok => exact hok.2 (by simp [logReg, Mem.histView, histViewOf]) rfl

/-- Each step of the open semantics extends the trace with its event. -/
theorem open_step_logs (L : Linked) (E : EnvSpec) (c c' : State × List Event) (ev : Event)
    (h : (openLTS L E).step c (some ev) c') : c'.2 = c.2 ++ [ev] := h.2

/-- Each step of the closed semantics extends the trace with its event. -/
theorem closed_step_logs (L : Linked) (E : EnvSpec) (s s' : State) (log' : List Event) (ev : Event)
    (h : CStep L E (.run s log) (some ev) (.run s' log')) : log' = log ++ [ev] := by
  cases h with
  | step => rfl
  | mainRet => rfl

/-! ### Placements in the target's address space: `(long)&x` -/

def longTy : QualType := .mk (.int .long) {} none

def toLongNode : ExprNode := .conv .pointerToInt (.mk (.intConst 0) ptrTy .rvalue default) false false []

/-- See `Mem.PtrToInt` and `InRange T .long` (so `RedUB.ptrToIntRange`
never applies to `(long)&x` here). -/
theorem long_ptrToInt_defined (m' : Mem) (a : BitVec 64) (hp : intObj.PtrToInt (.blk 0 0 .whole) m' a) :
    InRange T .long a.toNat := by
  cases hp with
  | blk hb _ he =>
    cases he with
    | mk hr _ =>
      cases hr with
      | known hb' _ ha => simp [intObj, mem1, blk0] at hb'; subst hb'; cases ha
      | fresh hb' _ _ hv =>
        simp [intObj, mem1, blk0] at hb'; subst hb'
        obtain ⟨-, -, hbound, -⟩ := hv
        have h47 : Mem.addrBound = 140737488355328 := by decide
        rw [h47] at hbound
        have hmax : T.intMax .long = 9223372036854775807 := by decide
        have hmin : T.intMin .long = -9223372036854775808 := by decide
        unfold InRange; rw [hmax, hmin]
        simp only [Nat.add_zero, BitVec.toNat_ofNat]
        omega

/-! ### Unsequenced conflicts before later calls: `(i++, add(40, 2)) + (i++, add(40, 2))` -/

/-- The settled write of `i` that `i++` made in a comma's first operand. -/
def wI : Touch := ⟨true, 0, 0, 4, true, false, false, .plain⟩

def callE : Ast.Expr := ex callNode

/-- Both increments have been made, neither call: the conflict (C11 6.5p2)
is undefined already, before either call's event. -/
theorem conflict_before_calls_ub (E : EnvSpec) (c : ExprCont) (k : Cont) (stk : List Frame) (m : Mem) :
    Step L2 E log (.expr (.op plusNode intTy [.seqd commaNode intTy [wI] (.src callE),
      .seqd commaNode intTy [wI] (.src callE)]) c k actA stk m) none .wrong :=
  .exprConflictUB ⟨_, _, _, .hole [], _, .here, 0, 1, _, _, by decide, rfl, rfl,
    ⟨wI, by simp [RExpr.touched], wI, by simp [RExpr.touched], by unfold Touch.Same; decide, .inl rfl⟩⟩

/-! ### Observable operations before a call diverges -/

/-- `spin` writes `A` to standard output, then computes for ever. -/
def spinSpec : EnvSpec :=
  { contract := fun f => if f = "spin" then
      { allowed := fun _ _ _ hist _ _ ev => hist = [] ∧ ev = .envStep [.output 1 65],
        diverge := fun _ _ _ hist => hist = [.envStep [.output 1 65]] } else Contract.any }

def spinFrame (hist : List Event) (k : Cont) : Frame := .pending "spin" [] hist voidTy (.hole []) .discard k actA

/-- The environment writes the byte, an event, with the call still
pending; then it may diverge silently. -/
theorem output_then_diverge (k : Cont) (m : Mem) :
    Step L2 spinSpec log (.wait [spinFrame [] k] m) (some (.envStep [.output 1 65])) (.wait [spinFrame [.envStep [.output 1 65]] k] m) ∧
      Step L2 spinSpec (log ++ [.envStep [.output 1 65]]) (.wait [spinFrame [.envStep [.output 1 65]] k] m) none
        (.wait [spinFrame [.envStep [.output 1 65]] k] m) :=
  ⟨.envStep (by simp [spinSpec]) (.output .nil), .envIdle⟩

/-- An `envStep` the contract does not allow (`putchar` must return) is
a contract violation. -/
theorem envStep_contract_checked (k : Cont) (m : Mem) :
    Step L2 putcharSpec log (.wait [putcharFrame k] m) (some (.envStep [.output 1 65])) .envWrong :=
  .envBad (.inr ⟨m, .output .nil, .inr (by simp [ContractOK, putcharFrame, putcharSpec])⟩)

/-! ### Old-style external definitions: `int f();` called as `f(1u)` -/

def uintTy : QualType := .mk (.int .uint) {} none

/-- `int f();` -/
def noProtoTy : FunType := .mk intTy [] false false

def unitNP : Program where
  target := "x86_64-linux"
  composites := #[]
  enums := #[]
  strings := #[]
  globals := #[]
  functions := #[{ fd "f" .external .none none with type := noProtoTy }]

def LNP : Linked := { target := T, profile := fun _ => VerifiedCC.C.Profile.base, units := [unitNP] }

/-- The environment defines `int f(x) int x; { return x; }`. -/
def knrSpec : EnvSpec :=
  { contract := fun f => if f = "f" then { type := some (0, .mk intTy [intTy] false true), knr := true }
    else Contract.any }

/-- `1u` for the `int` parameter of the old-style definition, through a
type without a prototype: both types represent 1 (C11 6.5.2.2p6), so the
call matches. -/
theorem ext_knr_arg_exception :
    ExtCallOK LNP knrSpec Mem.empty 0 "f" noProtoTy [uintTy.ty] [.int 1] 0 (.mk intTy [intTy] false true) true := by
  refine ⟨⟨by decide, rfl, by decide, fun h' t' ht => ?_, fun d hd => ?_⟩, by first | trivial | (intro d hd; simp [Mem.empty] at hd), ?_,
    fun _ => ?_⟩
  rotate_left 2
  · exact Linked.compatTy_none (by decide)
  · exact .cons (.inr ⟨rfl, .inl ⟨.int, .uint, 1, .inr ⟨rfl, rfl⟩, rfl, rfl, by decide, by decide⟩⟩) .nil
  · simp [knrSpec] at ht; exact ⟨ht.1, ht.2, by simp [knrSpec]⟩
  · have : LNP.funDecls ⟨none, "f"⟩ = [(0, { fd "f" .external .none none with type := noProtoTy })] := rfl
    rw [this, List.mem_singleton] at hd; subst hd; exact Linked.compatTy_none (by decide)

/-! ### Empty old-style definitions: `int f(int);` and `int f() { return 0; }` -/

/-- As the frontend elaborates `int f() { return 0; }`: no prototype, no
parameters, `knr = false`. -/
def emptyBody : FunctionBody := { params := #[], locals := #[], knr := false, body := .ret (some (ex (.intConst 0))) }

def emptyF : FunctionDecl := { fd "f" .external .external (some emptyBody) with type := noProtoTy }

def unitED : Program where
  target := "x86_64-linux"
  composites := #[]
  enums := #[]
  strings := #[]
  globals := #[]
  functions := #[emptyF]

def LED : Linked := { target := T, profile := fun _ => VerifiedCC.C.Profile.base, units := [unitKP, unitED] }

/-- The definition has no parameters, the prototype one (C11
6.7.6.3p15): the units do not link, though `funCompat` accepts the
types. -/
theorem empty_oldstyle_proto_unlinkable : funCompat protoF.type emptyF.type = true ∧ ¬ LED.WF := by
  refine ⟨by decide, fun hwf => ?_⟩
  have hdef : LED.funDefs ⟨none, "f"⟩ = [(1, emptyF, emptyBody)] := rfl
  have hdecl : LED.funDecls ⟨none, "f"⟩ = [(0, protoF), (1, emptyF)] := rfl
  have := hwf.knrProto ⟨none, "f"⟩ (by decide) _ (by rw [hdef]; exact List.mem_singleton_self _) (.inr rfl)
    (0, protoF) (by rw [hdecl]; simp) rfl
  obtain ⟨R, -, -, h⟩ := this.2.1
  revert h
  simp only [protoF, emptyBody, intTy]
  intro h; exact absurd h (by rw [Bool.not_eq_true]; rfl)

/-! ### One-past designators of incomplete arrays: `int (*p)[] = &a + 1; *p` -/

def incArrTy : QualType := .mk (.array intTy .incomplete) {} none

def derefInc : Ast.Expr := .mk (.deref (ex (.intConst 0)) false) incArrTy .lvalue default

def decayInc : ExprNode := .conv .arrayDecay derefInc false false []

/-- `*p` designates one past the end of `a` (block 0, 8 bytes), and
decays: the decay of an array type with no run-time length asks no
bytes (`decayExtent`), since an empty flexible array member's as-if
element may be there (C17 6.7.2.1p18), so the designator need only be
in its object or one past its end, aligned. More defined than C17
6.5.6p8 for `int (*p)[] = &a + 1` (docs/C-SEMANTICS.md, `c17-160`). -/
theorem one_past_incomplete_decay_ok :
    Red ctxA (.op decayInc ptrTy [.loc (.blk 0 8 .whole) []]) intObj (.val (.ptr (.blk 0 8 .whole)) []) intObj :=
  .arrayDecay rfl (.blk rfl rfl rfl (by decide) (aligned_of _ _ _ 8 4 rfl (by decide) (by decide)))

/-- 12 bytes into `a`'s 8-byte block, 4 bytes beyond one past its end,
it still has no step: the designator is outside its object. -/
theorem past_one_past_incomplete_decay_ub (m' : Mem) (r' : RExpr) :
    ¬ Red ctxA (.op decayInc ptrTy [.loc (.blk 0 12 .whole) []]) intObj r' m' := by
  refine VerifiedCC.C.noStep_of_imm (by simp [RExpr.done]) (by simp) (fun r' m' h hnp => ?_) _ _
  cases h with
  | defer => exact hnp _ _ rfl
  | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
  | arrayDecay hext hr =>
    have : decayExtent ctxA.L ctxA.act intObj derefInc = (0, 4) := rfl
    rw [this] at hext; cases hext
    cases hr with
    | blk hb _ _ hle => simp [intObj, mem1] at hb; subst hb; exact absurd hle (by decide)

/-! ### `const` automatic objects: `const int x = 1; *(int *)&x = 2;` -/

def constX : LocalVar := { name := "x", type := constInt, align := 4, loc := default }

def constBody : FunctionBody := { params := #[], locals := #[constX], body := .null }

def constAct : Act := Act.start 0 (fd "main" .external .external none) constBody

/-- The bits of a block of declared type `const int` (of any unit of
`L2`) are `const`, each bit of its bytes among the `int`'s 4. -/
theorem constInt_constAt {blk : Block} {u : Nat} (hty : blk.ty = L2.declTy u constInt) {j k : Nat}
    (hjb : j < blk.size) (hj : j < 4) (hk : k < 8) : blk.ConstAt j k :=
  Block.constAt_scalar hty (by intro c h; cases h) (by intro e l h; cases h) (s := 4) rfl rfl hj hjb hk

/-- The block of `const int x` is read-only by its declared type
(`Block.ConstAt`; its kind is `object true`): a store of any positive
size to it through any lvalue, as `*(int *)&x = 2`, is undefined (C11
6.7.3p6). -/
theorem const_local_readonly (m : Mem) (a' : Act) (m' : Mem) (bs : List BlockId)
    (h : AllocLocals L2 constAct m ["x"] a' m' bs) :
    ∃ b, bs = [b] ∧ ∀ c al v b' off m'', 0 < c.size → ¬ m'.Store c al (.blk b 0 .whole) v b' off m'' := by
  cases h with
  | cons hlv _ _ hrest =>
    cases hrest
    have : constAct.localVar "x" = some constX := rfl
    rw [this] at hlv; cases hlv
    refine ⟨_, rfl, fun c al v b' off m'' hc hs => ?_⟩
    cases hs with
    | mk hr hb hw =>
      cases hr with
      | blk hb₁ _ _ hle =>
        simp only [Mem.alloc, Mem.update, ↓reduceIte, Option.some.injEq] at hb hb₁
        subst hb; subst hb₁
        exact Block.not_writableBytes_of_constAt (j := 0) (k := 0) (Nat.zero_le _) (by omega) (by decide)
          (constInt_constAt rfl (by omega) (by decide) (by decide)) hw

def constParam : Param := ⟨constX, intTy, false, none⟩

/-- The same for a `const int x` parameter, after its argument is
assigned on entry (C11 6.9.1p10). -/
theorem const_param_readonly (m : Mem) (a a' : Act) (m' : Mem) (bs : List BlockId)
    (h : BindParams L2 a m [constParam] [.int 1] a' m' bs) :
    ∃ b, bs = [b] ∧ ∀ c al v b' off m'', 0 < c.size → ¬ m'.Store c al (.blk b 0 .whole) v b' off m'' := by
  cases h with
  | consFlt _ _ _ _ hty => cases hty
  | cons _ _ _ hi hrest =>
    cases hrest
    refine ⟨_, rfl, fun c al v b' off m'' hc hs => ?_⟩
    cases hi with
    | mk hr₀ hb₀ _ =>
      cases hr₀
      cases hs with
      | mk hr hb hw =>
        cases hr with
        | blk hb₁ _ _ hle =>
          simp only [Mem.alloc, Mem.update, Mem.commit, ↓reduceIte, Option.some.injEq] at hb hb₀ hb₁
          subst hb₀; subst hb; subst hb₁
          exact Block.not_writableBytes_of_constAt (j := 0) (k := 0) (Nat.zero_le _) (by omega) (by decide)
            (constInt_constAt rfl (by omega) (by decide) (by decide)) hw

/-- `const int x` (block 0), initialised with 1: the initialisation is no
modification, so it is defined. -/
theorem const_local_init_ok (E : EnvSpec) (k : Cont) (stk : List Frame) :
    ∃ m', Step L2 E log (.expr (.val (.int 1) []) (.init 0 0 constInt) k actA stk
      (mem1 (blk0 fxCInt 4 4 (.object false) .unit none false))) none (.stmt .null k actA stk m') :=
  ⟨_, .initV rfl rfl (.mk (.blk rfl rfl rfl (by decide) (aligned_of _ _ _ 0 4 rfl (Nat.dvd_refl 4) (Nat.dvd_zero 4)))
    rfl rfl)⟩

/-! ### The type of `main` at closing: `int *main(void)` -/

def ptrMain : FunctionDecl := { fd "main" .external .external (some mainRet0) with type := .mk ptrTy [] false true }

def unitPM : Program where
  target := "x86_64-linux"
  composites := #[]
  enums := #[]
  strings := #[]
  globals := #[]
  functions := #[ptrMain]

def LPM : Linked := { target := T, profile := fun _ => VerifiedCC.C.Profile.base, units := [unitPM] }

/-- A `main` returning a pointer is not the hosted `int main(void)` (C11
5.1.2.2.1): the runtime does not boot it, so its return is never an
`exit` with a 64-bit status. -/
theorem ptr_main_not_booted (m : Mem) (u : Nat) (d : FunctionDecl) (body : FunctionBody) : ¬ MainDef LPM m u d body := by
  rintro ⟨-, -, -, -, -, hdef, -, hret, -⟩
  match u, hdef with
  | 0, hdef =>
    simp only [Linked.funDefIn, LPM, unitPM] at hdef
    cases hdef
    cases hret

/-! ### The type of `main` at closing: a variadic `main`

A synthetic declaration isolating `MainDef`'s variadic conjunct: no named
parameters (which C17 6.7.6p1 needs before an ellipsis, so no source has
it), returning `int`, marked variadic. -/

def vaMain : FunctionDecl := { fd "main" .external .external (some mainRet0) with type := .mk intTy [] true true }

def unitVM : Program := { unitPM with functions := #[vaMain] }

def LVM : Linked := { target := T, profile := fun _ => VerifiedCC.C.Profile.base, units := [unitVM] }

/-- A variadic `main` is not one of the hosted forms (C17 5.1.2.2.1p1):
the runtime does not boot it (`MainDef`'s `variadic = false`), so the
intake refuses it (`Slice.checkFunction`, varargs-defs PR 1a;
tests/intake/reject/variadic-main.c) rather than admit a program with no
behaviour. -/
theorem va_main_not_booted (m : Mem) (u : Nat) (d : FunctionDecl) (body : FunctionBody) : ¬ MainDef LVM m u d body := by
  rintro ⟨-, -, -, -, -, hdef, -, -, hva⟩
  match u, hdef with
  | 0, hdef =>
    simp only [Linked.funDefIn, LVM, unitVM, unitPM] at hdef
    cases hdef
    cases hva

/-! ### Placements are not angelic: `x += 4` on an `int` holding a pointer's low byte -/

/-- `int x` (block 0): its low byte is the low byte of a pointer to the
`int` block 1, its other bytes `ff ff 7f`. -/
def fragBlk : Block :=
  { blk0 fxInt 4 4 (.object true) .unit none false with
    contents := fun i => if i = 0 then .frag (.blk 1 0 .whole) 0 else if i = 3 then .int 0x7F else .int 0xFF }

def tgtBlk : Block := blk0 fxInt 4 4 (.object true) .unit none false

def fragMem : Mem :=
  { blocks := fun b => if b = 0 then some fragBlk else if b = 1 then some tgtBlk else none, next := 2, clock := 1, retMasks := [], handoffViews := [], vaSlots := fun _ _ => none, ambRep := id, vaLive := fun _ _ => false }

/-- Block 1 placed at `0x7ffffffc`. -/
def fragMem₁ : Mem := fragMem.update 1 { tgtBlk with addr := some 0x7FFFFFFC }

theorem fragMem_consistent : Mem.Consistent fragMem (fun b => if b = 1 then 0x7FFFFFFC else 16) := by
  refine ⟨fun b blk hb => ?_, fun b b' blk blk' hne hb hb' _ _ => ?_, fun c hc => by simp [fragMem] at hc⟩
  · by_cases h0 : b = 0
    · subst h0; simp [fragMem] at hb; subst hb; simp [fragBlk, blk0]; decide
    · by_cases h1 : b = 1
      · subst h1; simp [fragMem] at hb; subst hb; simp [tgtBlk, blk0]; decide
      · simp [fragMem, h0, h1] at hb
  · have hb₀ : b = 0 ∨ b = 1 := by
      by_cases h0 : b = 0
      · exact .inl h0
      · by_cases h1 : b = 1
        · exact .inr h1
        · simp [fragMem, h0, h1] at hb
    have hb₁ : b' = 0 ∨ b' = 1 := by
      by_cases h0 : b' = 0
      · exact .inl h0
      · by_cases h1 : b' = 1
        · exact .inr h1
        · simp [fragMem, h0, h1] at hb'
    rcases hb₀ with rfl | rfl <;> rcases hb₁ with rfl | rfl
    · exact absurd rfl hne
    · simp [fragMem] at hb hb'; subst hb; subst hb'; simp [fragBlk, tgtBlk, blk0]
    · simp [fragMem] at hb hb'; subst hb; subst hb'; simp [fragBlk, tgtBlk, blk0]
    · exact absurd rfl hne

/-- `fragMem_consistent`'s placement (see `Mem.placement_of_bounded`). -/
theorem fragMem_placement : Mem.Placement fragMem (fun b => if b = 1 then 0x7FFFFFFC else 16) :=
  Mem.placement_of_bounded fragMem_consistent fun b blk hb => by
    by_cases h0 : b = 0
    · subst h0; simp [fragMem] at hb; subst hb; simp [fragBlk, blk0, Mem.addrBound]
    · by_cases h1 : b = 1
      · subst h1; simp [fragMem] at hb; subst hb; simp [tgtBlk, blk0, Mem.addrBound]
      · simp [fragMem, h0, h1] at hb

/-- After the read of `x` exposes block 1. -/
def fragMem₂ : Mem := fragMem₁.update 1 { tgtBlk with addr := some 0x7FFFFFFC, exposed := true }

theorem frag_bytes : Mem.getBytes fragBlk 0 4 = [.frag (.blk 1 0 .whole) 0, .int 0xFF, .int 0xFF, .int 0x7F] := rfl

/-- Reading the bytes of `x` as integers exposes block 1, and nothing else. -/
theorem frag_expose (m₁ : Mem) (h : Mem.ExposeFrags fragMem₁ (Mem.getBytes fragBlk 0 4) m₁) : m₁ = fragMem₂ := by
  rw [frag_bytes] at h
  cases h with
  | fragDead hd _ => exact absurd ⟨_, rfl, rfl⟩ hd
  | other hne _ => exact absurd rfl (hne _ _)
  | fragLive _ hp hr =>
    cases hp with
    | blk hb _ he =>
      cases he with
      | mk hrev hb' =>
        cases hrev with
        | fresh hb₁ _ ha => simp [fragMem₁, Mem.update] at hb₁; subst hb₁; cases ha
        | known hb₁ _ _ =>
          simp [fragMem₁, Mem.update] at hb₁ hb'; subst hb₁; subst hb'
          cases hr with
          | other _ hr => cases hr with
            | other _ hr => cases hr with
              | other _ hr => cases hr; rfl

/-- The read of `x` by `x += 4` exposes block 1, and its value is
`0x7fffff00` plus the low byte of block 1's address. In the executions
that place block 1 at `0x7ffffffc` the sum overflows (C11 6.5p5), so the
step is undefined, although other placements give it a result: the
placement is the implementation's choice, not angelic (`RedUB.placed`). -/
theorem compound_placement_ub :
    RedUB ctxA (.op compNode intTy [.loc (.blk 0 0 .whole) [], .val (.int 4) []]) fragMem := by
  refine .placed (.step (b := 1) (a := 0x7FFFFFFC) (.fresh (blk := tgtBlk) (by simp [fragMem]) rfl rfl
    ⟨by decide, by decide, by decide, fun b' blk' a' hne hb _ _ => ?_, _, fragMem_placement, rfl⟩) .refl)
    ⟨by simp [RExpr.done], rfl, rfl, .inl ⟨rfl, ⟨_, rfl⟩, _, rfl⟩⟩ ?_
  · by_cases h0 : b' = 0
    · subst h0; simp [fragMem] at hb; subst hb; simp [fragBlk, blk0] at *
    · simp [fragMem, h0, hne] at hb
  · rintro ⟨_, _, h₀⟩
    refine VerifiedCC.C.noStep_of_imm (by simp [RExpr.done]) (by simp) (fun r' m' h hnp => ?_) _ _ h₀
    cases h with
    | defer => exact hnp _ _ rfl
    | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
    | compoundRead _ _ _ hd => simp [RExpr.done] at hd
    | compound _ hacc _ hl hc₁ hk har =>
      have : accessOf ctxA.L.target (ctxA.L.enums ctxA.act.unit) lx.ty = some (.int 4 true, 4) := rfl
      rw [this] at hacc; cases hacc
      cases hl with
      | wide _ hl₁ _ hp _ =>
        cases hl₁ with
        | mk hr _ _ =>
          cases hr
          cases hp with
          | mk hb _ _ hex =>
            obtain ⟨i, -, hu⟩ := hex
            simp only [Mem.update] at hb
            simp [fragMem] at hb; subst hb
            simp only [fragBlk] at hu
            split at hu; · cases hu
            split at hu <;> cases hu
      | other _ hl =>
      cases hl with
      | mk hr hb hd =>
        cases hr with
        | blk hb₀ =>
          simp only [Mem.update] at hb hb₀
          simp [fragMem] at hb; subst hb
          change Mem.Decode fragMem₁ _ (Mem.getBytes fragBlk 0 4) _ _ at hd
          cases hd with
          | int he hi =>
            rw [frag_expose _ he] at hi
            have : Mem.intBytes fragMem₂ (Mem.getBytes fragBlk 0 4) = some [0xFC, 0xFF, 0xFF, 0x7F] := by
              rw [frag_bytes]; rfl
            rw [this] at hi; cases hi
            cases hc₁ with
            | int _ _ hdst =>
              cases hdst
              simp [arithIntOf] at hk; obtain ⟨rfl, rfl⟩ := hk
              have hov : intArith .add true 32 (convInt ctxA.L.target .int (intOfBytes true [252, 255, 255, 127])) 4 =
                  none := by decide
              rw [hov] at har; cases har
            | intToFlt _ _ _ hdst => cases hdst
            | fltToInt _ hsrc => cases hsrc
            | fltToFlt _ hsrc => cases hsrc
            | wideToFlt _ _ _ hdst => cases hdst
            | fltToWide _ hsrc => cases hsrc
            | _ => contradiction
          | indet _ _ he hi =>
            rw [frag_expose _ he] at hi
            rw [frag_bytes] at hi; exact absurd hi (by decide)
    | fcompound _ _ _ _ _ _ ha => cases ha

end VerifiedCC.C.SemTestsR3
