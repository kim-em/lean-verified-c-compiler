/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.IR.Lc.Sem

/-!
# Regression tests of the `Lc` semantics, independent of any proof

These tests import only the definitions (`IR/Expr/Sem.lean`,
`IR/Instr/Sem.lean`, `IR/Lc.lean`, `IR/Lc/Sem.lean`), like
`C/SemTests.lean` for the C semantics. `scripts/mutation-check.sh`
checks that each rejects its mutation (docs/design/MUTATIONS.md,
*Milestone 3, lane A*):

* expressions: `lc_add_overflow_ub`, `lc_unsigned_wraps`,
  `lc_const_signedness`, `lc_conv_wraps`, `lc_indet_operand_ub`,
  `lc_shift_count_type` (`Expr.eval`, `constVal`, `convTo`);
* instructions: `lc_ptrAdd_scaled` (`InstrStep.ptrAdd`),
  `lc_store_load` (`InstrStep.store`, `InstrStep.load`),
  `lc_init_const` (`InstrStep.init`, `InstrStep.store`), `lc_init_not_slot` (`InstrStep.init`), `lc_slot_readonly` (`AllocSlots`),
  `lc_ptrToInt_high_placement_ub`, `lc_ptrToInt_placed` (`InstrStep.ptrToInt`);
* control: `lc_exit_frees` (`Cont.exitOut`), `lc_scopes_order`
  (`Cont.scopes`), `lc_fall_off_void` (`Step.skipStop`), `lc_idle_needs_contract`
  (`Step.envIdle`), `lc_idle_forbidden_envBad` (no finite violation);
* the environment's calls: `lc_callIn_by_address` (`CallInTarget`),
  `lc_ext_pre_blind` (`CallStep.external`, `Mem.envView`);
* symbols: `lc_resolve` (`symOfRef`, `syms`, `resolve`);
* well-formedness: `lc_ok_exit_depth`, `lc_ok_slot_once`,
  `lc_ok_accepts` (`Stmt.check`, `Func.check`).
-/

namespace VerifiedCC.IR.Lc.SemTests

open VerifiedCC.IR VerifiedCC.C VerifiedCC.IR.Lc
open CFrontend

abbrev T : Target := Target.x86_64_linux

/-- A context with no symbols or slots. -/
def ctx : Cfg.Ctx := { sym := fun _ => none, slot := fun _ => none }

/-- No temporary assigned. -/
abbrev ρ₀ : Cfg.Temps := Cfg.Temps.init

def ci (v : Int) : Expr .cint := .const (BitVec.ofInt 32 v)

/-! ### Expressions -/

/-- `INT_MAX + 1` at `int` has no value (C11 6.5p5); `INT_MAX + 0` is
`INT_MAX`. -/
theorem lc_add_overflow_ub : (Expr.bin .add (ci 2147483647) (ci 1)).eval ctx ρ₀ = none ∧
    (Expr.bin .add (ci 2147483647) (ci 0)).eval ctx ρ₀ = some (.int 2147483647) := by decide

/-- `UINT_MAX + 1u` is `0` (C11 6.2.5p9). -/
theorem lc_unsigned_wraps :
    (Expr.bin (s := false) (w := .b32) .add (.const (BitVec.ofNat 32 4294967295)) (.const 1)).eval
      ctx ρ₀ = some (.int 0) := by decide

/-- The constant with all bits set is `-1` at `int` and `UINT_MAX` at
`unsigned int`. -/
theorem lc_const_signedness :
    (Expr.const (s := true) (w := .b32) (BitVec.allOnes 32)).eval ctx ρ₀ = some (.int (-1)) ∧
    (Expr.const (s := false) (w := .b32) (BitVec.allOnes 32)).eval ctx ρ₀ = some (.int 4294967295) := by
  decide

/-- `(signed char)200` is `-56`, `(unsigned char)-1` is `255` (C11
6.3.1.3; the profile's reduction modulo `2^N`). -/
theorem lc_conv_wraps :
    (Expr.conv (w' := .b8) (s' := true) (ci 200)).eval ctx ρ₀ = some (.int (-56)) ∧
    (Expr.conv (w' := .b8) (s' := false) (ci (-1))).eval ctx ρ₀ = some (.int 255) := by decide

/-- An operator on an indeterminate temporary has no value, but reading
the temporary does (copying is defined). -/
theorem lc_indet_operand_ub :
    (Expr.bin .add (.temp ⟨0⟩) (ci 1)).eval ctx ρ₀ = none ∧
    (Expr.temp (t := .cint) ⟨0⟩).eval ctx ρ₀ = some .undef ∧
    (Expr.bin .add (.temp ⟨0⟩) (ci 1)).eval ctx (ρ₀.set ⟨.cint, ⟨0⟩⟩ (.int 41)) = some (.int 42) := by decide

/-- A shift's count has its own type: `1 << 31u` is undefined at `int`
(6.5.7p4), `1u << 31` is `2^31`; a count of 32 is undefined (6.5.7p3). -/
theorem lc_shift_count_type :
    (Expr.shift .shl (ci 1) (Expr.const (s := false) (w := .b32) 31)).eval ctx ρ₀ = none ∧
    (Expr.shift (s := false) (w := .b32) .shl (.const 1) (ci 31)).eval ctx ρ₀ = some (.int 2147483648) ∧
    (Expr.shift (s := false) (w := .b32) .shl (.const 1) (ci 32)).eval ctx ρ₀ = none := by decide

/-! ### Instructions -/

/-- A live, unrevealed 16-byte object (an `int[4]`), block 0, aligned to
4. -/
def arr : Block :=
  { size := 16, align := 4, contents := fun _ => .undef, alive := true, addr := none, exposed := false,
    born := 0, died := none }

def memArr : Mem := { blocks := fun b => if b = 0 then some arr else none, next := 1, clock := 1, vaSlots := fun _ _ => none, vaLive := fun _ _ => false }

/-- Slot 0 is block 0. -/
def ctxArr : Cfg.Ctx := { sym := fun _ => none, slot := fun s => if s = 0 then some 0 else none }

/-- Temporary 1 holds `&a[1]`. -/
abbrev ρ₁ : Cfg.Temps := ρ₀.set ⟨.ptr, ⟨1⟩⟩ (.ptr (.blk 0 4))

def off (v : Int) : Expr .offset := .const (BitVec.ofInt 64 v)

/-- `&a[0] + 2` on `int a[4]` is `a + 8` (C11 6.5.6p8: scaled by the
element size). -/
theorem lc_ptrAdd_scaled :
    InstrStep ctxArr ρ₀ (.ptrAdd ⟨1⟩ (.slot 0) (off 2) 4) memArr (ρ₀.set ⟨.ptr, ⟨1⟩⟩ (.ptr (.blk 0 8))) memArr := by
  have h := InstrStep.ptrAdd (X := ctxArr) (ρ := ρ₀) (x := ⟨1⟩) (p := .slot 0) (k := off 2) (scale := 4)
    (m := memArr) (q := .blk 0 0) (n := 2) (q' := .blk 0 8) (by decide) (by decide)
    (.blk (blk := arr) (by simp [memArr]) rfl rfl (by decide) (by decide) (by decide))
  exact h

/-- Every consistent placement puts block 0 of `memArr` at a multiple of
4. -/
theorem memArr_aligned (o : Nat) (h : 4 ∣ o) : Mem.Aligned memArr (.blk 0 o) 4 := by
  intro pl hc
  have := (hc.1 0 arr (by simp [memArr])).1
  simp only [arr] at this
  simp only [Mem.locOf]
  omega

/-- `memArr` after storing `int 7` at `a[1]`. -/
def memArr' : Mem := memArr.update 0 (Mem.setBytes arr 4 ((bytesOfInt 4 7).map .int))

/-- `*t1 = 7` with `t1 = &a[1]` stores the four bytes of 7 at offset 4
(`Mem.Store`), and `t2 = *t1` then reads `7` back (`Mem.Load`). -/
theorem lc_store_load :
    InstrStep ctxArr ρ₁ (.store (.temp (t := .ptr) ⟨1⟩) (ci 7) 4) memArr ρ₁ memArr' ∧
    ∃ v, InstrStep ctxArr ρ₁ (.load (t := .cint) ⟨2⟩ (.temp ⟨1⟩) 4) memArr' (ρ₁.set ⟨.cint, ⟨2⟩⟩ v) memArr' ∧ v = .int 7 := by
  refine ⟨.store (q := .blk 0 4) (v := .int 7) (by decide) (by decide)
    (.mk (blk := arr) (.blk (blk := arr) (by simp [memArr]) rfl rfl (by decide) (memArr_aligned 4 (by decide)))
      (by simp [memArr]) rfl rfl), ?_⟩
  have hb : memArr'.blocks 0 = some (Mem.setBytes arr 4 ((bytesOfInt 4 7).map .int)) := by
    simp [memArr', Mem.update]
  have hal : Mem.Aligned memArr' (.blk 0 4) 4 := by
    intro pl hc
    have := (hc.1 0 _ hb).1
    simp only [Mem.setBytes, arr] at this
    simp only [Mem.locOf]
    omega
  refine ⟨_, .load (q := .blk 0 4) (by decide) (.mk (.blk hb rfl rfl (by decide) hal) hb (.int (ints := [7, 0, 0, 0]) ?_ ?_)), ?_⟩
  · exact .other (fun _ _ h => by cases h) (.other (fun _ _ h => by cases h)
      (.other (fun _ _ h => by cases h) (.other (fun _ _ h => by cases h) .nil)))
  · rfl
  · decide

/-- A read-only (`const`) `int[4]`, block 0. -/
def arrRO : Block := { arr with kind := .object false }

def memRO : Mem := { blocks := fun b => if b = 0 then some arrRO else none, next := 1, clock := 1, vaSlots := fun _ _ => none, vaLive := fun _ _ => false }

/-- The initialisation of a `const` object writes it (`InstrStep.init`,
`Mem.Initialise`, as the C semantics' `Step.initV`), but a store into it
has no step (`InstrStep.store`, `Mem.Store`: modifying a `const` object
is undefined, C11 6.7.3p6). -/
theorem lc_init_const :
    InstrStep ctxArr ρ₁ (.init (.temp (t := .ptr) ⟨1⟩) (ci 7) 4) memRO ρ₁
      (memRO.update 0 (Mem.setBytes arrRO 4 ((bytesOfInt 4 7).map .int))) ∧
    ¬ ∃ ρ' m', InstrStep ctxArr ρ₁ (.store (.temp (t := .ptr) ⟨1⟩) (ci 7) 4) memRO ρ' m' := by
  have hal : Mem.Aligned memRO (.blk 0 4) 4 := by
    intro pl hc
    have := (hc.1 0 arrRO (by simp [memRO])).1
    simp only [arrRO, arr] at this
    simp only [Mem.locOf]
    omega
  refine ⟨.init (q := .blk 0 4) (v := .int 7) (by decide) (by decide)
    (.mk (blk := arrRO) (.blk (blk := arrRO) (by simp [memRO]) rfl rfl (by decide) hal) (by simp [memRO]) rfl)
    (s := 0) rfl, ?_⟩
  rintro ⟨ρ', m', h⟩
  cases h with
  | store hp _ hs =>
    simp only [Expr.eval, ρ₁, Cfg.Temps.set] at hp
    cases hp
    cases hs with
    | mk hr hb hw _ =>
      have : memRO.norm (.blk 0 4) = .blk 0 4 := rfl
      rw [this] at hr
      cases hr with
      | blk hb' =>
        simp only [memRO, ite_true, Option.some.injEq] at hb' hb
        subst hb'
        subst hb
        simp [arrRO, Block.isWritable] at hw

/-- An initialisation of an object that is not the current instance of
one of the activation's slots has no step (`InstrStep.init`: the
compiled `init` is a plain store, sound only in the stack), even where
the same `Mem.Initialise` succeeds with the object as a slot
(`lc_init_const`). -/
theorem lc_init_not_slot :
    ¬ ∃ ρ' m', InstrStep ctx ρ₁ (.init (.temp (t := .ptr) ⟨1⟩) (ci 7) 4) memRO ρ' m' := by
  rintro ⟨ρ', m', h⟩
  cases h with
  | init _ _ _ hs => simp [ctx] at hs

/-- A slot declared read-only (`SlotDecl.writable`, from a `const`
object) is allocated as a read-only object, as the C semantics'
`localKind` allocates it. -/
theorem lc_slot_readonly {σ' : Slots} {m' : Mem} {bs : List BlockId}
    (h : AllocSlots [⟨0, 4, 4, false⟩] (fun _ => none) memArr [0] σ' m' bs) :
    ∃ b blk, bs = [b] ∧ m'.blocks b = some blk ∧ blk.kind = .object false := by
  cases h with
  | cons hd _ h =>
    cases h with
    | nil =>
      simp only [slotDecl, List.find?, beq_self_eq_true, Option.some.injEq] at hd
      subst hd
      exact ⟨_, _, rfl, rfl, rfl⟩

/-! ### Control -/

/-- Scope `[2]` inside a `block` inside scope `[1]` inside a `loop` inside
scope `[0]`. -/
def kNest : Cont := .scope [2] (.block (.scope [1] (.loop .skip (.scope [0] .stop))))

/-- `exit 0` frees the innermost scope and leaves the `block`; `exit 1`
also frees scope `[1]` and leaves the `loop`; `exit 2` leaves nothing
that encloses it. -/
theorem lc_exit_frees : kNest.exitOut 0 = some ([2], .scope [1] (.loop .skip (.scope [0] .stop))) ∧
    kNest.exitOut 1 = some ([2, 1], .scope [0] .stop) ∧ kNest.exitOut 2 = none := ⟨rfl, rfl, rfl⟩

/-- A return frees every open scope, innermost first. -/
theorem lc_scopes_order : kNest.scopes = [2, 1, 0] := rfl

def fnInt : Func :=
  { name := ⟨"f", false⟩, sig := ⟨[], some .cint⟩, slots := [], params := [], body := .skip }

def fnVoid : Func := { fnInt with sig := ⟨[], none⟩ }

/-- Falling off the end of a function returns no value (`.void`), also
from a non-`void` one (C11 6.9.1p12, the C semantics' `nullStop`); the
call is defined, and so is discarding its result in a caller (only a use
of the value is undefined). -/
theorem lc_fall_off_void (E : EnvSpec) (m : Mem) (k : Cont) (a : Act) :
    Step [] E [] (.stmt .skip .stop (Act.start 0 fnInt) [] m) none (.ret .void .stop (Act.start 0 fnInt) [] m) ∧
    Step [] E [] (.stmt .skip .stop (Act.start 0 fnVoid) [] m) none (.ret .void .stop (Act.start 0 fnVoid) [] m) ∧
    Step [] E [] (.ret .void .stop (Act.start 0 fnInt) [.internal none k a] m) none (.stmt .skip k a [] m) :=
  ⟨.skipStop, .skipStop, .retInternal (by simp [Val.Indet])⟩

/-! ### Symbols: two units, each with an external `x` and its own static `s` -/

def u0 : Lc.Unit where
  target := "x86_64-linux"
  syms := [⟨"x", false⟩, ⟨"s", true⟩]
  globals := []
  decls := []
  funcs := []

def u1 : Lc.Unit where
  target := "x86_64-linux"
  syms := [⟨"s", true⟩, ⟨"x", false⟩]
  globals := []
  decls := []
  funcs := []

/-- `x` is one block for both units (C11 6.2.2p2); each `static s` is
its unit's own (6.2.2p3); the order is the C semantics' (`C.Linked.syms`). -/
theorem lc_resolve : syms [u0, u1] = [⟨none, "x"⟩, ⟨some 0, "s"⟩, ⟨some 1, "s"⟩] ∧
    resolve [u0, u1] 0 ⟨"x", false⟩ = some 0 ∧ resolve [u0, u1] 1 ⟨"x", false⟩ = some 0 ∧
    resolve [u0, u1] 0 ⟨"s", true⟩ = some 1 ∧ resolve [u0, u1] 1 ⟨"s", true⟩ = some 2 := by decide

/-! ### Well-formedness -/

/-- `exit n` must leave only enclosing constructs. -/
theorem lc_ok_exit_depth : Stmt.check none 0 (.loop (.exit 0)) = true ∧
    Stmt.check none 0 (.loop (.exit 1)) = false ∧ Stmt.check none 0 (.block (.loop (.exit 1))) = true := by decide

def slot0 : SlotDecl := ⟨0, 4, 4, true⟩

def fnScope (params : List (SlotId × Sty)) : Func :=
  { name := ⟨"g", false⟩, sig := ⟨params.map (·.2), none⟩, slots := [slot0], params,
    body := .scope [0] (.ret none) }

/-- A slot is bound once: not by both the parameters and a scope. -/
theorem lc_ok_slot_once : (fnScope []).check = true ∧ (fnScope [(0, .cint)]).check = false := by decide

/-- A call must agree with its signature, a return with the result
type. -/
theorem lc_ok_accepts :
    Stmt.check none 0 (.instr (.call none (.direct ⟨"h", false⟩) ⟨[.cint], none⟩ [⟨.cint, ci 1⟩])) = true ∧
    Stmt.check none 0 (.instr (.call none (.direct ⟨"h", false⟩) ⟨[.ptr], none⟩ [⟨.cint, ci 1⟩])) = false ∧
    Stmt.check (some .cint) 0 (.ret none) = false := by decide

/-! ### The environment's silent step -/

/-- An environment whose contracts allow no silent divergence. -/
def noIdle : EnvSpec := { contract := fun _ => { diverge := fun _ _ _ => False } }

/-- During an external call, the environment computes silently whatever
the call's contract says (`C.Contract.diverge` is the environment's
obligation, as the C semantics' `envIdle`: a forbidden divergence is a
silent divergence, which permits only a silently diverging target). -/
theorem lc_idle_needs_contract (m : Mem) (a : Act) :
    Step [] noIdle [] (.wait [.pending "f" [] [] none none .stop a] m) none
      (.wait [.pending "f" [] [] none none .stop a] m) ∧
    Step [] EnvSpec.any [] (.wait [.pending "f" [] [] none none .stop a] m) none
      (.wait [.pending "f" [] [] none none .stop a] m) :=
  ⟨.envIdle, .envIdle⟩

/-! ### The environment's operations during a call, and the trace -/

/-- An environment whose contracts allow no response. -/
def noResp : EnvSpec := { contract := fun _ => { allowed := fun _ _ _ _ => False } }

/-- During an external call, the environment makes operations and keeps
control, the call still pending, only if the call's contract allows it
(`C.Step.envStep`; otherwise the step is a violation, `envBad`); the
operations are recorded in the call's history. -/
theorem lc_envStep_needs_contract (m : Mem) (a : Act) :
    ¬ Step [] noResp [] (.wait [.pending "f" [] [] none none .stop a] m) (some (.envStep []))
      (.wait [.pending "f" [] [.envStep []] none none .stop a] m) ∧
    Step [] EnvSpec.any [] (.wait [.pending "f" [] [] none none .stop a] m) (some (.envStep []))
      (.wait [.pending "f" [] [.envStep []] none none .stop a] m) :=
  ⟨fun h => by cases h with | envStep h _ => exact h, .envStep trivial .nil⟩

/-- An environment whose contracts allow a response only as the first
event of the execution. -/
def firstOnly : EnvSpec := { contract := fun _ => { allowed := fun log _ _ _ => log = [] } }

/-- The contracts see the trace of the whole execution (`C.Contract.allowed`
takes it): an external call may return when nothing has happened, not
after an earlier event. -/
theorem lc_contract_sees_log (m : Mem) (a : Act) :
    Step [] firstOnly [] (.wait [.pending "f" [] [] none none .stop a] m) (some (.extRet none []))
      (.stmt .skip .stop a [] m) ∧
    ¬ Step [] firstOnly [.envStep []] (.wait [.pending "f" [] [] none none .stop a] m)
      (some (.extRet none [])) (.stmt .skip .stop a [] m) :=
  ⟨.extRet rfl .nil .void, fun h => by cases h with | extRet h _ _ => cases h⟩

/-! ### Pointer-to-integer conversion -/

/-- A live 4-byte object, block 0, aligned to 4, at `addr` if revealed. -/
def obj (addr : Option Nat) : Block :=
  { size := 4, align := 4, contents := fun _ => .undef, alive := true, addr, exposed := false,
    born := 0, died := none }

def memObj (addr : Option Nat) : Mem := { blocks := fun b => if b = 0 then some (obj addr) else none, next := 1, clock := 1, vaSlots := fun _ _ => none, vaLive := fun _ _ => false }

/-- Temporary 1 holds a pointer to block 0. -/
abbrev ρp : Cfg.Temps := ρ₀.set ⟨.ptr, ⟨1⟩⟩ (.ptr (.blk 0 0))

theorem memObj_consistent (a : Nat) (h₁ : a % 4 = 0) (h₂ : 0 < a) (h₃ : a + 4 ≤ Mem.addrBound) :
    Mem.Consistent (memObj none) (fun _ => a) := by
  refine ⟨fun b blk' hb => ?_, fun b b' blk₁ blk₂ hne hb hb' _ _ => ?_, fun c hc => by simp [memObj] at hc⟩
  · by_cases h : b = 0
    · subst h; simp only [memObj, ↓reduceIte, Option.some.injEq] at hb; subst hb
      exact ⟨h₁, h₂, h₃, by simp [obj]⟩
    · simp [memObj, h] at hb
  · by_cases h : b = 0
    · by_cases h' : b' = 0
      · exact absurd (h.trans h'.symm) hne
      · simp [memObj, h'] at hb'
    · simp [memObj, h] at hb

/-- `(int)p` for `p` pointing to an object not yet placed is undefined:
the placement at `2 ^ 32` is consistent and gives an address `int`
cannot represent (C11 6.3.2.3p6), though a placement at 8 would fit (as
the C semantics' `RedUB.ptrToIntRange`). -/
theorem lc_ptrToInt_high_placement_ub :
    ¬ ∃ ρ' m', InstrStep ctx ρp (.ptrToInt (⟨2⟩ : Temp .cint) (.temp ⟨1⟩)) (memObj none) ρ' m' := by
  rintro ⟨_, _, h⟩
  cases h with
  | ptrToInt hev _ _ hall =>
    have h1 : Expr.eval ctx ρp (Expr.temp (⟨1⟩ : Temp .ptr)) = some (.ptr (.blk 0 0)) := by decide
    rw [h1] at hev; cases hev
    have hp := hall _ _ (.blk (b := 0) (off := 0) (a := 4294967296) rfl (by decide)
      (.mk (.fresh rfl rfl rfl ⟨by decide, by decide, by decide,
        fun b' _ _ hne hb _ _ => by simp [memObj, hne] at hb,
        ⟨_, memObj_consistent 4294967296 (by decide) (by decide) (by decide), rfl⟩⟩) rfl))
    exact absurd hp (by decide)

/-- `(int)p` for `p` pointing to an object placed at 8 converts to 8. -/
theorem lc_ptrToInt_placed :
    ∃ m', InstrStep ctx ρp (.ptrToInt (⟨2⟩ : Temp .cint) (.temp ⟨1⟩)) (memObj (some 8))
      (ρp.set ⟨_, (⟨2⟩ : Temp .cint)⟩ (.int 8)) m' := by
  refine ⟨_, .ptrToInt (pv := .blk 0 0) (a := BitVec.ofNat 64 (8 + 0)) (by decide) (by simp [Mem.LivePtr, Mem.norm, Mem.isAlive, memObj, obj])
    (.blk rfl (by decide) (.mk (.known rfl rfl rfl) rfl)) ?_⟩
  intro m'' a' h
  cases h with
  | blk hb _ he =>
    cases he with
    | mk hr _ =>
      cases hr with
      | known hb' _ ha => simp [memObj, obj] at hb'; subst hb'; simp at ha; subst ha; decide
      | fresh hb' _ ha => simp [memObj, obj] at hb'; subst hb'; simp at ha

/-! ### After the C semantics' fourth review -/

/-- Silent divergence the call's contract forbids is no finite contract
violation: no silent step reaches `envWrong` (PR 21's second review: it
would excuse a return the environment then makes). -/
theorem lc_idle_forbidden_envBad (m : Mem) (a : Act) :
    ¬ Step [] noIdle [] (.wait [.pending "f" [] [] none none .stop a] m) none .envWrong :=
  fun h => by cases h

/-- A function `f` with no parameters that returns. -/
def fnF : Func := { name := ⟨"f", false⟩, sig := ⟨[], none⟩, slots := [], params := [], body := .ret none }

def unitF : Lc.Unit := { target := "x86_64-linux", syms := [⟨"f", false⟩], globals := [], decls := [], funcs := [fnF] }

/-- `f`'s function block, shared, revealed at address 100. -/
def blkF : Block :=
  { size := 1, align := 1, contents := fun _ => .undef, alive := true, addr := some 100, exposed := true,
    born := 0, died := none, shared := true, kind := .function (some 0) "f" }

def memF : Mem := { blocks := fun b => if b = 0 then some blkF else none, next := 1, clock := 1, vaSlots := fun _ _ => none, vaLive := fun _ _ => false }

/-- The environment calls a function by its address (`C.CallInTarget`):
a call-in at 100 runs `f`, one at 200 runs nothing. -/
theorem lc_callIn_by_address :
    CallInTarget [unitF] memF 100 0 fnF ∧ ¬ ∃ u fn, CallInTarget [unitF] memF 200 u fn := by
  refine ⟨⟨0, _, "f", rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_⟩
  rintro ⟨u, fn, b, blk, f, hb, -, -, ha, -⟩
  by_cases h : b = 0
  · subst h; simp only [memF, ↓reduceIte, Option.some.injEq] at hb; subst hb; simp [blkF] at ha
  · simp [memF, h] at hb


/-- A precondition that would read the bookkeeping of the C semantics'
external definitions (`Mem.extDefs`): it holds only once one is bound. -/
def lcBoundSpec : EnvSpec := { contract := fun _ => { pre := fun _ _ m => m.extDefs "f" ≠ none } }

/-- Contracts see the memory without that bookkeeping (`Mem.envView`), as
in C (`C.CallStep.external`): `lcBoundSpec`'s precondition never holds,
whatever the memory, so no call to the environment is made. -/
theorem lc_ext_pre_blind (us : List Lc.Unit) (log : List Event) (a : Act) (k : Cont) (stk : List Frame) (m : Mem)
    (i : Instr) (abis : List AbiVal) (s' : State) :
    ¬ CallStep us lcBoundSpec log a k stk m i (some (.extCall "f" abis)) s' := by
  intro h
  cases h with
  | external _ _ _ _ hpre => exact hpre rfl

/-- A unit declaring `void h(void)`. -/
def unitDeclH : Lc.Unit :=
  { target := "x86_64-linux", syms := [⟨"h", false⟩], globals := [], decls := [⟨⟨"h", false⟩, ⟨[], none⟩⟩], funcs := [] }

/-- **An external call agrees with the declarations** (`ExtSigOK`, lane
E6): a call of `h` with another signature than its declaration's is no
step (it is undefined, `callUB`), as in C (C17 6.2.7p2, 6.5.2.2p9). -/
theorem lc_ext_sig_mismatch (E : EnvSpec) (log : List Event) (a : Act) (k : Cont) (stk : List Frame) (m : Mem)
    (dst : Option ATemp) (f : Callee) (sig : Sig) (args : List AExpr) (abis : List AbiVal) (s' : State)
    (hs : sig ≠ ⟨[], none⟩) :
    ¬ CallStep [unitDeclH] E log a k stk m (.call dst f sig args) (some (.extCall "h" abis)) s' := by
  intro h
  cases h with
  | external _ _ _ hx => exact hs (hx _ (List.mem_map_of_mem (List.mem_singleton_self unitDeclH)) _ (List.mem_singleton_self _) rfl).symm

/-! ### `trap` (milestone 4, `__builtin_trap()`) -/

/-- `trap` steps to `trapped`, the LTS's trap, which is not final. -/
theorem lc_trap {us : List Lc.Unit} {E : EnvSpec} {lg : List Event} {k : Cont} {a : Act} {stk : List Frame}
    {m : Mem} :
    (Lc.lts us E).step (.stmt .trap k a stk m, lg) none (.trapped, lg) ∧ (Lc.lts us E).trap (.trapped, lg) ∧
      ¬ (Lc.lts us E).final (.trapped, lg) :=
  ⟨⟨.trap, by simp⟩, trivial, fun h => h⟩

end VerifiedCC.IR.Lc.SemTests
