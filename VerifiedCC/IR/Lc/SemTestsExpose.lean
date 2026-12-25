/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.IR.Lc.SemTests
import VerifiedCC.Compile.Pipeline
import VerifiedCC.Backend.X64.Select

/-!
# Tests of the exposure instruction

`Instr.exposeFrags p n` exposes the pointer fragments among the `n`
bytes at `p` (`C.Mem.ExposeFrags`), as `C.Step.retOutMem` exposes the
bytes of a structure result it stored (Quake Q5 PR C1b). These tests pin
its step on fragment-free bytes: the 16 bytes of a live object from
offset 0 step and the step changes no byte nor temporary; a range past
the object's end, or a dead object, has no successful `InstrStep`
(`expose_past_end`, `expose_dead`), and the outer Lc step goes to
`.wrong`. A fragment that cannot
be exposed (of a dead block with no address and no room for one) makes
the exposure fail (`Cfg.ExposeFails`), and the instruction refuses
(`expose_refused`), and does not go wrong (`expose_refused_not_wrong`);
the range past the end is an operand failure, undefined
(`expose_past_end_ub`). These operand failures are undefined too and
do not refuse (`bad_wrong`): the range past the end over that
fragment (`memF_past_end`: the range is checked first), a dead or
function block carrying it, an unbound slot, an indeterminate
temporary, a raw null pointer, a missing block. No byte one past the
end steps (`expose_zero_end`); none at the offset after it is undefined
(`expose_zero_past_end_wrong`). In Cfg, at any instruction rules an
exposure that continues does not refuse (`cfg_op_not_refused`); at the
test rules `RAll` and at the shared rules the failed exposure's only
step is the refusal (`rAll_memF`, `cfg_memF_refused`), and the range
past the end goes wrong (`cfg_past_end_wrong`, and over `memF`,
`cfg_memF_past_end_wrong`); `RAll` admits a valid exposure
(`rAll_memArr_continues`). A live fragment past its block's end also
makes the exposure fail, and it refuses in Lc and Cfg
(`lc_live_refused`, `cfg_live_refused`). A successful exposure of a
live, unplaced pointee reveals its address and exposes it, in Lc and
Cfg (`lc_expose_records`, `cfg_expose_records`). They also show, on a
unit without dynamic forms, that the -O0 and -O1 passes and the prune
leave the instruction in place, between the slot's allocation and its
release, and that selection gives it no code.
-/

namespace VerifiedCC.IR.Lc.SemTestsExpose

open VerifiedCC.IR VerifiedCC.C VerifiedCC.IR.Lc VerifiedCC.IR.Lc.SemTests

/-- The 16 bytes of `int a[4]` (`arr`, every byte indeterminate) are
exposed: no fragment among them, so the memory is unchanged. -/
theorem expose_arr : InstrStep ctxArr ρ₀ (.exposeFrags (.slot 0) 16) memArr ρ₀ memArr :=
  .exposeFrags (pp := .blk 0 0 .whole) (b := 0) (off := 0) (blk := arr) rfl rfl rfl rfl rfl (by decide)
    (by
      show Mem.ExposeFrags memArr (Mem.getBytes arr 0 16) memArr
      simp only [Mem.getBytes, arr]
      repeat (first | exact .nil | refine .other (fun _ _ h => nomatch h) ?_))

/-- Every exposure step of the 16 bytes leaves the temporaries as they
were (it defines no temporary). -/
theorem expose_temps {ρ' : Cfg.Temps} {m' : Mem}
    (h : InstrStep ctxArr ρ₀ (.exposeFrags (.slot 0) 16) memArr ρ' m') : ρ' = ρ₀ := by
  cases h; rfl

/-- A range past the end of the object has no step. -/
theorem expose_past_end {ρ' : Cfg.Temps} {m' : Mem} :
    ¬ InstrStep ctxArr ρ₀ (.exposeFrags (.slot 0) 17) memArr ρ' m' := by
  intro h
  cases h with
  | exposeFrags hp hn hb _ _ hsz _ =>
    simp only [Expr.eval, ctxArr, ↓reduceIte, Option.map_some, Option.some.injEq, Val.ptr.injEq] at hp
    subst hp
    simp only [Mem.norm] at hn
    cases hn
    simp only [memArr, ↓reduceIte, Option.some.injEq] at hb
    subst hb
    simp [arr] at hsz

/-- A dead object has no step. -/
theorem expose_dead {ρ' : Cfg.Temps} {m' : Mem} :
    ¬ InstrStep ctxArr ρ₀ (.exposeFrags (.slot 0) 4)
      { memArr with blocks := fun b => if b = 0 then some { arr with alive := false } else none } ρ' m' := by
  intro h
  cases h with
  | exposeFrags hp hn hb hal _ _ _ =>
    simp only [Expr.eval, ctxArr, ↓reduceIte, Option.map_some, Option.some.injEq, Val.ptr.injEq] at hp
    subst hp
    simp only [Mem.norm] at hn
    cases hn
    simp only [↓reduceIte, Option.some.injEq] at hb
    subst hb
    simp at hal

/-! ### A failed exposure refuses; a bad operand is undefined -/

/-- `gone`: block 1, dead, with no address, and as large as the address
space, so that no address can be revealed for it (`Mem.DeadAddr` asks
`0 < a` and `a + size ≤ Mem.addrBound`). -/
def gone : Block := { arr with size := Mem.addrBound, alive := false, died := some 1 }

/-- `arr` with its first byte fragment 0 of a pointer to `gone`. -/
def arrF : Block := { arr with contents := fun j => if j = 0 then .frag (.blk 1 0 .whole) 0 else .undef }

/-- `arrF` at block 0 and `gone` at block 1. -/
def memF : Mem := { memArr with blocks := fun b => if b = 0 then some arrF else if b = 1 then some gone else none, next := 2 }

/-- The fragment in `arrF`'s first byte cannot be exposed: its block is
dead and no address can be revealed for it. -/
theorem memF_no_expose : ¬ ∃ m', Mem.ExposeFrags memF (Mem.getBytes arrF 0 1) m' := by
  rintro ⟨m', h⟩
  change Mem.ExposeFrags memF [.frag (.blk 1 0 .whole) 0] m' at h
  cases h with
  | fragLive hl _ _ => simp [Mem.LivePtr, Mem.norm, Mem.isAlive, memF, gone, arr] at hl
  | fragDead _ hd _ =>
    change Mem.RevealDead memF (.blk 1 0 .whole) _ at hd
    cases hd with
    | known hb _ ha => simp only [memF, Nat.one_ne_zero, ↓reduceIte, Option.some.injEq] at hb; subst hb; simp [gone, arr] at ha
    | fresh hb _ _ hv =>
      simp only [memF, Nat.one_ne_zero, ↓reduceIte, Option.some.injEq] at hb; subst hb
      obtain ⟨-, hpos, hle, -⟩ := hv
      simp only [gone] at hle; omega
    | none hb => simp [memF] at hb
    | other hne => exact absurd rfl (hne _ _ _)
  | other hne _ => exact absurd rfl (hne _ _)

/-- **The exposure of `arrF`'s first byte fails** (`Cfg.ExposeFails`): the
operand is a range of a live object, but its fragment cannot be exposed. -/
theorem expose_fails : Cfg.ExposeFails (fun e => e.eval ctxArr ρ₀) memF (.exposeFrags (.slot 0) 1) :=
  ⟨.blk 0 0 .whole, 0, 0, .whole, arrF, rfl, rfl, rfl, rfl, rfl, by decide, memF_no_expose⟩

/-- A range past the end of the object is an operand failure, not a
failed exposure. -/
theorem expose_past_end_not_fails : ¬ Cfg.ExposeFails (fun e => e.eval ctxArr ρ₀) memArr (.exposeFrags (.slot 0) 17) := by
  rintro ⟨pp, b, off, sub, blk, hp, hn, hb, -, -, hsz, -⟩
  simp only [Expr.eval, ctxArr, ↓reduceIte, Option.map_some, Option.some.injEq, Val.ptr.injEq] at hp
  subst hp
  simp only [Mem.norm] at hn
  cases hn
  simp only [memArr, ↓reduceIte, Option.some.injEq] at hb
  subst hb
  simp [arr] at hsz

/-- An activation whose slot 0 is block 0, with the temporaries `ρ₀`. -/
def aArr : Act := { Act.start 0 fnInt [] with slots := ctxArr.slot, temps := ρ₀ }

theorem aArr_ctx : aArr.ctx [] = ctxArr := by
  simp only [Act.ctx, aArr, Act.start, ctxArr, Cfg.Ctx.mk.injEq, and_true]
  funext g
  have h0 : C.dedup ([] : List C.Sym) = [] := rfl
  simp [resolve, syms, h0]

/-- **A failed exposure refuses** (`Step.exposeRefused`). -/
theorem expose_refused (E : EnvSpec) (log : List Event) (k : Cont) (stk : List Frame) :
    Step [] E log (.stmt (.instr (.exposeFrags (.slot 0) 1)) k aArr stk memF) none .refused :=
  .exposeRefused (by rw [aArr_ctx]; exact expose_fails)

/-- It is not undefined: no step goes wrong. -/
theorem expose_refused_not_wrong {E : EnvSpec} {log : List Event} {k : Cont} {stk : List Frame} :
    ¬ Step [] E log (.stmt (.instr (.exposeFrags (.slot 0) 1)) k aArr stk memF) none .wrong := by
  intro h
  cases h with
  | instrUB _ _ _ _ hnf => exact hnf (by rw [aArr_ctx]; exact expose_fails)
  | call hc => cases hc
  | callUB hc => cases hc
  | volUB hv => cases hv
  | vaArgPlacedUB hva => cases hva

/-- **An operand failure is undefined** (`Step.instrUB`): the range past
the object's end. -/
theorem expose_past_end_ub (E : EnvSpec) (log : List Event) (k : Cont) (stk : List Frame) :
    Step [] E log (.stmt (.instr (.exposeFrags (.slot 0) 17)) k aArr stk memArr) none .wrong :=
  .instrUB rfl rfl (by rw [aArr_ctx]; exact fun ⟨_, _, h⟩ => expose_past_end h) (noAtomVolStep rfl)
    (by rw [aArr_ctx]; exact expose_past_end_not_fails)

/-! ### Which failures refuse

Only a failed exposure of a valid operand refuses. Every other failure
of the operand is undefined, and none of them refuses: a range past
the end (also over `memF`'s unexposable fragment), a dead or function
block carrying that fragment, an unbound slot, an indeterminate
temporary, a raw null pointer, and a missing block. -/

/-- The operand of `.exposeFrags p n` is no range of a live object, as
`InstrStep.exposeFrags` asks. -/
def BadOperand (eval : {t : Sty} → Expr t → Option Val) (m : Mem) (p : Expr .ptr) (n : Nat) : Prop :=
  ¬ ∃ pp b off sub blk, eval p = some (.ptr pp) ∧ m.norm pp = .blk b off sub ∧
      m.blocks b = some blk ∧ blk.alive = true ∧ blk.isObject = true ∧ off + n ≤ blk.size

variable {E : EnvSpec} {log : List Event} {k : Cont} {stk : List Frame}

/-- A bad operand goes wrong, and does not refuse. -/
theorem bad_wrong {E : EnvSpec} {log : List Event} {k : Cont} {stk : List Frame} {a : Act} {m : Mem}
    {p : Expr .ptr} {n : Nat} (hbad : BadOperand (fun e => e.eval (a.ctx []) a.temps) m p n) :
    Step [] E log (.stmt (.instr (.exposeFrags p n)) k a stk m) none .wrong ∧
      ¬ Step [] E log (.stmt (.instr (.exposeFrags p n)) k a stk m) none .refused := by
  refine ⟨.instrUB rfl rfl ?_ (noAtomVolStep rfl) ?_, fun h => ?_⟩
  · rintro ⟨_, _, h⟩
    cases h with
    | exposeFrags hp hn hb ha ho hs _ => exact hbad ⟨_, _, _, _, _, hp, hn, hb, ha, ho, hs⟩
  · rintro ⟨pp, b, off, sub, blk, hp, hn, hb, ha, ho, hs, -⟩
    exact hbad ⟨pp, b, off, sub, blk, hp, hn, hb, ha, ho, hs⟩
  · cases h with
    | exposeRefused hf =>
      obtain ⟨pp, b, off, sub, blk, hp, hn, hb, ha, ho, hs, -⟩ := hf
      exact hbad ⟨pp, b, off, sub, blk, hp, hn, hb, ha, ho, hs⟩
    | call hc => cases hc

/-- The 17 bytes from `arrF`'s start, past its end, though its first
byte cannot be exposed: undefined, not refused. The range is checked
before the exposure. -/
theorem memF_past_end :
    Step [] E log (.stmt (.instr (.exposeFrags (.slot 0) 17)) k aArr stk memF) none .wrong ∧
      ¬ Step [] E log (.stmt (.instr (.exposeFrags (.slot 0) 17)) k aArr stk memF) none .refused := by
  refine bad_wrong ?_
  rw [aArr_ctx]
  rintro ⟨pp, b, off, sub, blk, hp, hn, hb, -, -, hsz⟩
  simp only [Expr.eval, ctxArr, ↓reduceIte, Option.map_some, Option.some.injEq, Val.ptr.injEq] at hp
  subst hp; simp only [Mem.norm] at hn; cases hn
  simp only [memF, ↓reduceIte, Option.some.injEq] at hb; subst hb
  simp [arrF, arr] at hsz

/-- `memF` with block 0 (`arrF`, its fragment included) replaced by `blk0`. -/
def memF0 (blk0 : Block) : Mem := { memF with blocks := fun b => if b = 0 then some blk0 else if b = 1 then some gone else none }

/-- A bad operand over `memF0 blk0` at slot 0, if `blk0` is dead or no object. -/
theorem slot0_bad {blk0 : Block} (h : blk0.alive = false ∨ blk0.isObject = false) (n : Nat) :
    BadOperand (fun e => e.eval (aArr.ctx []) aArr.temps) (memF0 blk0) (.slot 0) n := by
  rw [aArr_ctx]
  rintro ⟨pp, b, off, sub, blk, hp, hn, hb, hal, hob, -⟩
  simp only [Expr.eval, ctxArr, ↓reduceIte, Option.map_some, Option.some.injEq, Val.ptr.injEq] at hp
  subst hp; simp only [Mem.norm] at hn; cases hn
  simp only [memF0, ↓reduceIte, Option.some.injEq] at hb; subst hb
  rcases h with h | h <;> simp [h] at hal hob

/-- A dead block carrying `arrF`'s fragment goes wrong, not refused. -/
theorem dead_frag_wrong :
    Step [] E log (.stmt (.instr (.exposeFrags (.slot 0) 1)) k aArr stk (memF0 { arrF with alive := false })) none .wrong ∧
      ¬ Step [] E log (.stmt (.instr (.exposeFrags (.slot 0) 1)) k aArr stk (memF0 { arrF with alive := false })) none
        .refused :=
  bad_wrong (slot0_bad (.inl rfl) 1)

/-- So does a function block carrying it. -/
theorem fun_frag_wrong :
    Step [] E log (.stmt (.instr (.exposeFrags (.slot 0) 1)) k aArr stk (memF0 { arrF with kind := .function none "f" }))
        none .wrong ∧
      ¬ Step [] E log (.stmt (.instr (.exposeFrags (.slot 0) 1)) k aArr stk
        (memF0 { arrF with kind := .function none "f" })) none .refused :=
  bad_wrong (slot0_bad (.inr rfl) 1)

/-- An unbound slot (slot 1) goes wrong, not refused. -/
theorem unbound_slot_wrong :
    Step [] E log (.stmt (.instr (.exposeFrags (.slot 1) 1)) k aArr stk memF) none .wrong ∧
      ¬ Step [] E log (.stmt (.instr (.exposeFrags (.slot 1) 1)) k aArr stk memF) none .refused := by
  refine bad_wrong ?_
  rw [aArr_ctx]
  rintro ⟨pp, b, off, sub, blk, hp, -⟩
  simp [Expr.eval, ctxArr] at hp

/-- An indeterminate temporary goes wrong, not refused. -/
theorem indet_temp_wrong :
    Step [] E log (.stmt (.instr (.exposeFrags (.temp ⟨0⟩) 1)) k aArr stk memF) none .wrong ∧
      ¬ Step [] E log (.stmt (.instr (.exposeFrags (.temp ⟨0⟩) 1)) k aArr stk memF) none .refused := by
  refine bad_wrong ?_
  rw [aArr_ctx]
  rintro ⟨pp, b, off, sub, blk, hp, -⟩
  simp [Expr.eval, aArr, ρ₀, Cfg.Temps.init] at hp

/-- A raw null pointer goes wrong, not refused. -/
theorem null_wrong :
    Step [] E log (.stmt (.instr (.exposeFrags .null 1)) k aArr stk memF) none .wrong ∧
      ¬ Step [] E log (.stmt (.instr (.exposeFrags .null 1)) k aArr stk memF) none .refused := by
  refine bad_wrong ?_
  rintro ⟨pp, b, off, sub, blk, hp, hn, -⟩
  simp only [Expr.eval, Option.some.injEq, Val.ptr.injEq] at hp
  subst hp; simp [Mem.norm] at hn

/-- `memF` without block 0, which slot 0 still names. -/
def memNo0 : Mem := { memF with blocks := fun b => if b = 1 then some gone else none }

/-- A missing block goes wrong, not refused. -/
theorem missing_block_wrong :
    Step [] E log (.stmt (.instr (.exposeFrags (.slot 0) 1)) k aArr stk memNo0) none .wrong ∧
      ¬ Step [] E log (.stmt (.instr (.exposeFrags (.slot 0) 1)) k aArr stk memNo0) none .refused := by
  refine bad_wrong ?_
  rw [aArr_ctx]
  rintro ⟨pp, b, off, sub, blk, hp, hn, hb, -⟩
  simp only [Expr.eval, ctxArr, ↓reduceIte, Option.map_some, Option.some.injEq, Val.ptr.injEq] at hp
  subst hp; simp only [Mem.norm] at hn; cases hn
  simp [memNo0] at hb

/-! ### Zero bytes at the end -/

/-- The temporaries with `t1 = p`. -/
abbrev ρp (q : Ptr) : Cfg.Temps := ρ₀.set ⟨.ptr, ⟨1⟩⟩ (.ptr q)

/-- No byte at offset 16 of the 16-byte `arr`, one past its end, is
exposed: the step changes nothing. -/
theorem expose_zero_end :
    InstrStep ctxArr (ρp (.blk 0 16 .whole)) (.exposeFrags (.temp ⟨1⟩) 0) memArr (ρp (.blk 0 16 .whole)) memArr :=
  .exposeFrags (pp := .blk 0 16 .whole) (b := 0) (off := 16) (blk := arr) (by decide) rfl rfl rfl rfl (by decide)
    (by show Mem.ExposeFrags memArr [] memArr; exact .nil)

/-- At offset 17, past one-past-the-end, the zero-length exposure goes
wrong, and does not refuse. -/
theorem expose_zero_past_end_wrong :
    Step [] E log (.stmt (.instr (.exposeFrags (.temp ⟨1⟩) 0)) k { aArr with temps := ρp (.blk 0 17 .whole) } stk memArr)
        none .wrong ∧
      ¬ Step [] E log (.stmt (.instr (.exposeFrags (.temp ⟨1⟩) 0)) k { aArr with temps := ρp (.blk 0 17 .whole) } stk
        memArr) none .refused := by
  refine bad_wrong ?_
  rintro ⟨pp, b, off, sub, blk, hp, hn, hb, -, -, hsz⟩
  have e : (Expr.temp (t := .ptr) ⟨1⟩).eval (({ aArr with temps := ρp (.blk 0 17 .whole) } : Act).ctx [])
      (ρp (.blk 0 17 .whole)) = some (.ptr (.blk 0 17 .whole)) := by
    simp [Expr.eval, Cfg.Temps.set]
  simp only [e, Option.some.injEq, Val.ptr.injEq] at hp
  subst hp; simp only [Mem.norm] at hn; cases hn
  simp only [memArr, ↓reduceIte, Option.some.injEq] at hb; subst hb
  simp [arr] at hsz

/-! ### Cfg: refusal excludes success -/

/-- **For any instruction rules**, an exposure that steps to its
continuation does not also refuse: a successful `exec` has the premises
of success (`InstrSem.exec_expose`), which a failed exposure lacks. -/
theorem cfg_op_not_refused (R : Cfg.InstrSem) {gs : List Cfg.Unit} {E : EnvSpec} {log : List Event}
    {p : Expr .ptr} {n : Nat} {body : List Cfg.Inst} {term : Cfg.Term} {a a' : Cfg.Act} {stk : List Cfg.Frame}
    {m m' : Mem} (hop : Cfg.Step R gs E log (.run (.op (.exposeFrags p n) :: body) term a stk m) none
      (.run body term a' stk m')) :
    ¬ Cfg.Step R gs E log (.run (.op (.exposeFrags p n) :: body) term a stk m) none .refused := by
  intro hr
  cases hr with
  | exposeRefused hf =>
    cases hop with
    | op _ _ hx => exact R.exec_not_exposeFails hx hf

/-- Slot 0 of a Cfg activation is block 0. -/
def actF : Cfg.Act := Cfg.SemTests.act Cfg.SemTests.twoWay Cfg.Temps.init ctxArr.slot

/-- The Cfg state exposing `arrF`'s first byte. -/
def runF (n : Nat) (m : Mem) : Cfg.State := .run [.op (.exposeFrags (.slot 0) n)] (.ret none) actF [] m

/-- At the test rules `RAll` (a no-op for every instruction with a
step's premises), the exposure of `memF` refuses, and its only silent
step is the refusal: no no-op continuation. -/
theorem rAll_memF (E : EnvSpec) (log : List Event) :
    Cfg.Step Cfg.SemTests.RAll [] E log (runF 1 memF) none .refused ∧
      ∀ l s', Cfg.Step Cfg.SemTests.RAll [] E log (runF 1 memF) l s' → s' = .refused := by
  have hf : Cfg.ExposeFails (Cfg.SemTests.RAll.eval (actF.ctx []) actF.temps) memF (.exposeFrags (.slot 0) 1) :=
    ⟨.blk 0 0 .whole, 0, 0, .whole, arrF, rfl, rfl, rfl, rfl, rfl, by decide, memF_no_expose⟩
  refine ⟨.exposeRefused hf, fun l s' h => ?_⟩
  cases h with
  | op _ _ hx => exact absurd hf (Cfg.SemTests.RAll.exec_not_exposeFails hx)
  | opUB _ _ _ _ hnf => exact absurd hf hnf
  | exposeRefused => rfl
  | vol hv => cases hv
  | atomVol ha => cases ha
  | volUB hv => cases hv
  | vaArgPlacedUB hva => cases hva

/-- **At the shared rules** (`Cfg.lts`'s `instrSem`), the exposure of
`memF` refuses, and every step it has is the refusal: no continuation
and no `.wrong`. -/
theorem cfg_memF_refused (E : EnvSpec) (log : List Event) :
    Cfg.Step instrSem [] E log (runF 1 memF) none .refused ∧
      ∀ l s', Cfg.Step instrSem [] E log (runF 1 memF) l s' → s' = .refused := by
  have hf : Cfg.ExposeFails (instrSem.eval (actF.ctx []) actF.temps) memF (.exposeFrags (.slot 0) 1) :=
    ⟨.blk 0 0 .whole, 0, 0, .whole, arrF, rfl, rfl, rfl, rfl, rfl, by decide, memF_no_expose⟩
  refine ⟨.exposeRefused hf, fun l s' h => ?_⟩
  cases h with
  | op _ _ hx => exact absurd hf (instrSem.exec_not_exposeFails hx)
  | opUB _ _ _ _ hnf => exact absurd hf hnf
  | exposeRefused => rfl
  | vol hv => cases hv
  | atomVol ha => cases ha
  | volUB hv => cases hv
  | vaArgPlacedUB hva => cases hva

/-- At the shared rules, the range past the end goes wrong, and does not
refuse. -/
theorem cfg_past_end_wrong (E : EnvSpec) (log : List Event) :
    Cfg.Step instrSem [] E log (runF 17 memArr) none .wrong ∧
      ¬ Cfg.Step instrSem [] E log (runF 17 memArr) none .refused := by
  have hnf : ¬ Cfg.ExposeFails (instrSem.eval (actF.ctx []) actF.temps) memArr (.exposeFrags (.slot 0) 17) :=
    expose_past_end_not_fails
  refine ⟨.opUB rfl rfl (fun ⟨_, _, h⟩ => expose_past_end h) (noAtomVol rfl) hnf, fun h => ?_⟩
  cases h with
  | exposeRefused hf => exact hnf hf

/-- At `RAll` an exposure with a step's premises continues, the memory
and temporaries unchanged: the gate admits a valid exposure. -/
theorem rAll_memArr_continues (E : EnvSpec) (log : List Event) :
    Cfg.Step Cfg.SemTests.RAll [] E log (runF 1 memArr) none (.run [] (.ret none) actF [] memArr) :=
  .op (ρ' := actF.temps) rfl rfl ⟨rfl, rfl, .blk 0 0 .whole, 0, 0, .whole, arr, rfl, rfl, rfl, rfl, rfl, by decide, memArr,
    by
      show Mem.ExposeFrags memArr (Mem.getBytes arr 0 1) memArr
      simp only [Mem.getBytes, arr]
      repeat (first | exact .nil | refine .other (fun _ _ h => nomatch h) ?_)⟩

/-- At the shared rules, the range past the end over `memF`'s
unexposable fragment goes wrong, and does not refuse: the range is
checked first. -/
theorem cfg_memF_past_end_wrong (E : EnvSpec) (log : List Event) :
    Cfg.Step instrSem [] E log (runF 17 memF) none .wrong ∧
      ¬ Cfg.Step instrSem [] E log (runF 17 memF) none .refused := by
  have hbad : ∀ pp b off sub blk, (Expr.slot 0).eval (actF.ctx []) actF.temps = some (.ptr pp) →
      memF.norm pp = .blk b off sub → memF.blocks b = some blk → off + 17 ≤ blk.size → False := by
    intro pp b off sub blk hp hn hb hsz
    simp only [Expr.eval, actF, Cfg.SemTests.act, Cfg.Act.ctx, ctxArr, ↓reduceIte, Option.map_some,
      Option.some.injEq, Val.ptr.injEq] at hp
    subst hp; simp only [Mem.norm] at hn; cases hn
    simp only [memF, ↓reduceIte, Option.some.injEq] at hb; subst hb
    simp [arrF, arr] at hsz
  have hnf : ¬ Cfg.ExposeFails (instrSem.eval (actF.ctx []) actF.temps) memF (.exposeFrags (.slot 0) 17) :=
    fun ⟨pp, b, off, sub, blk, hp, hn, hb, _, _, hsz, _⟩ => hbad pp b off sub blk hp hn hb hsz
  refine ⟨.opUB rfl rfl (fun ⟨_, _, h⟩ => ?_) (noAtomVol rfl) hnf, fun h => ?_⟩
  · cases h with
    | exposeFrags hp hn hb _ _ hsz _ => exact hbad _ _ _ _ _ hp hn hb hsz
  · cases h with
    | exposeRefused hf => exact hnf hf

/-! ### A live fragment past its block's end refuses

`arrL`'s first byte is fragment 0 of a pointer 5 bytes into the live
1-byte `tiny`: a valid range whose exposure fails for a live fragment,
since `PtrToInt` checks the offset, at any placement. -/

/-- `tiny`: a live 1-byte object. -/
def tiny : Block := { arr with size := 1, align := 1 }

/-- `arr` with its first byte fragment 0 of a pointer past `tiny`'s end. -/
def arrL : Block := { arr with contents := fun j => if j = 0 then .frag (.blk 1 5 .whole) 0 else .undef }

/-- `arrL` at block 0 and `tiny` at block 1. -/
def memL : Mem := { memArr with blocks := fun b => if b = 0 then some arrL else if b = 1 then some tiny else none, next := 2 }

theorem memL_no_expose : ¬ ∃ m', Mem.ExposeFrags memL (Mem.getBytes arrL 0 1) m' := by
  rintro ⟨m', h⟩
  change Mem.ExposeFrags memL [.frag (.blk 1 5 .whole) 0] m' at h
  cases h with
  | fragLive _ hp _ =>
    change memL.PtrToInt (.blk 1 5 .whole) _ _ at hp
    cases hp with
    | blk hb hoff _ =>
      simp only [memL, Nat.one_ne_zero, ↓reduceIte, Option.some.injEq] at hb; subst hb
      simp [tiny, arr] at hoff
  | fragDead hnl _ _ => exact hnl (by simp [Mem.LivePtr, Mem.norm, Mem.isAlive, memL, tiny, arr])
  | other hne _ => exact absurd rfl (hne _ _)

theorem expose_fails_live : Cfg.ExposeFails (fun e => e.eval ctxArr ρ₀) memL (.exposeFrags (.slot 0) 1) :=
  ⟨.blk 0 0 .whole, 0, 0, .whole, arrL, rfl, rfl, rfl, rfl, rfl, by decide, memL_no_expose⟩

/-- In Lc it refuses, and does not go wrong. -/
theorem lc_live_refused :
    Step [] E log (.stmt (.instr (.exposeFrags (.slot 0) 1)) k aArr stk memL) none .refused ∧
      ¬ Step [] E log (.stmt (.instr (.exposeFrags (.slot 0) 1)) k aArr stk memL) none .wrong := by
  refine ⟨.exposeRefused (by rw [aArr_ctx]; exact expose_fails_live), fun h => ?_⟩
  cases h with
  | instrUB _ _ _ _ hnf => exact hnf (by rw [aArr_ctx]; exact expose_fails_live)
  | call hc => cases hc
  | callUB hc => cases hc
  | volUB hv => cases hv
  | vaArgPlacedUB hva => cases hva

/-- At the shared rules of Cfg, the refusal is its only step. -/
theorem cfg_live_refused (E : EnvSpec) (log : List Event) :
    Cfg.Step instrSem [] E log (runF 1 memL) none .refused ∧
      ∀ l s', Cfg.Step instrSem [] E log (runF 1 memL) l s' → s' = .refused := by
  have hf : Cfg.ExposeFails (instrSem.eval (actF.ctx []) actF.temps) memL (.exposeFrags (.slot 0) 1) :=
    ⟨.blk 0 0 .whole, 0, 0, .whole, arrL, rfl, rfl, rfl, rfl, rfl, by decide, memL_no_expose⟩
  refine ⟨.exposeRefused hf, fun l s' h => ?_⟩
  cases h with
  | op _ _ hx => exact absurd hf (instrSem.exec_not_exposeFails hx)
  | opUB _ _ _ _ hnf => exact absurd hf hnf
  | exposeRefused => rfl
  | vol hv => cases hv
  | atomVol ha => cases ha
  | volUB hv => cases hv
  | vaArgPlacedUB hva => cases hva

/-! ### A successful exposure records an address

`arrP`'s first byte is fragment 0 of a pointer to the live, unexposed
`tgt`, which has no address yet but can be placed. The exposure reveals
an address for `tgt` (here 8192) and sets its `exposed` flag; no byte and
no temporary changes. -/

/-- `tgt`: a live 4-byte object, with no address, not exposed. -/
def tgt : Block := { arr with size := 4, align := 4 }

/-- `arr` with its first byte fragment 0 of a pointer to `tgt`. -/
def arrP : Block := { arr with contents := fun j => if j = 0 then .frag (.blk 1 0 .whole) 0 else .undef }

/-- `arrP` at block 0 and `tgt` at block 1. -/
def memP : Mem := { memArr with blocks := fun b => if b = 0 then some arrP else if b = 1 then some tgt else none, next := 2 }

/-- `memP` after the exposure: `tgt` at 8192, exposed. -/
def memP' : Mem :=
  (memP.update 1 { tgt with addr := some 8192 }).update 1 { tgt with addr := some 8192, exposed := true }

/-- The placement `arrP` at 4096 and `tgt` at 8192 counts. -/
theorem memP_placement : Mem.Placement memP (fun b => if b = 0 then 4096 else 8192) := by
  refine Mem.placement_of_bounded ⟨?_, ?_, by simp [memP, memArr]⟩ ?_
  · intro b blk h
    rcases b with _ | _ | b <;> simp [memP] at h <;> subst h <;>
      simp [arrP, tgt, arr, Block.Fits, Mem.addrBound]
  · intro b b' blk blk' hne h h' _ _
    rcases b with _ | _ | b <;> rcases b' with _ | _ | b' <;> simp [memP] at h h' hne <;> subst h <;> subst h' <;>
      simp [arrP, tgt, arr]
  · intro b blk h
    rcases b with _ | _ | b <;> simp [memP] at h <;> subst h <;> simp [arrP, tgt, arr, Mem.addrBound]

theorem expose_tgt : Mem.ExposeFrags memP (Mem.getBytes arrP 0 1) memP' := by
  change Mem.ExposeFrags memP [.frag (.blk 1 0 .whole) 0] memP'
  refine .fragLive (m₁ := memP') (v := BitVec.ofNat 64 (8192 + 0)) (by simp [Mem.LivePtr, Mem.norm, Mem.isAlive, memP, tgt, arr]) ?_ .nil
  change memP.PtrToInt (.blk 1 0 .whole) memP' _
  have hb : memP.blocks 1 = some tgt := rfl
  refine .blk (blk := tgt) hb (Nat.zero_le _)
    (.mk (m' := memP.update 1 { tgt with addr := some 8192 }) (blk := { tgt with addr := some 8192 })
      (.fresh (blk := tgt) (a := 8192) hb rfl rfl ?_) (by simp [Mem.update]))
  refine ⟨by decide, by decide, by simp [tgt, arr, Mem.addrBound], ?_, _, memP_placement, rfl⟩
  intro b' blk' a' hne h ha
  rcases b' with _ | _ | b' <;> simp [memP] at h hne <;> subst h <;> simp [arrP, arr] at ha

/-- In Lc the exposure continues, with `tgt` placed and exposed, the
other block and the temporaries as they were. -/
theorem lc_expose_records (E : EnvSpec) (log : List Event) (k : Cont) (stk : List Frame) :
    Step [] E log (.stmt (.instr (.exposeFrags (.slot 0) 1)) k aArr stk memP) none (.stmt .skip k aArr stk memP') ∧
      memP'.blocks 1 = some { tgt with addr := some 8192, exposed := true } ∧ memP'.blocks 0 = some arrP := by
  refine ⟨.instr (ρ' := aArr.temps) ?_, by simp [memP', Mem.update], by simp [memP', Mem.update, memP]⟩
  rw [aArr_ctx]
  exact .exposeFrags (pp := .blk 0 0 .whole) (b := 0) (off := 0) (blk := arrP) rfl rfl rfl rfl rfl (by decide) expose_tgt

/-- So does Cfg at the shared rules. -/
theorem cfg_expose_records (E : EnvSpec) (log : List Event) :
    Cfg.Step instrSem [] E log (runF 1 memP) none (.run [] (.ret none) actF [] memP') :=
  .op (ρ' := actF.temps) rfl rfl
    (.exposeFrags (pp := .blk 0 0 .whole) (b := 0) (off := 0) (blk := arrP) rfl rfl rfl rfl rfl (by decide) expose_tgt)

/-! ### The middle end keeps it -/

/-- A unit of one function `t` with slot 0 of 8 bytes: it exposes the
slot's bytes, then returns. -/
def exposeUnit : Cfg.Unit :=
  let f : Cfg.Func :=
    { name := { name := "t" }, sig := { params := [], ret := none }, slots := [{ id := 0, size := 8, align := 8 }],
      params := [], entry := 0,
      blocks := [(0, ⟨[], [.alloc [0], .op (.exposeFrags (.slot 0) 8), .free [0]], .ret none []⟩)] }
  { target := "", globals := [], decls := [], funcs := [f] }

/-- The exposures of a unit's blocks, in order. -/
def exposures (g : Cfg.Unit) : List Nat :=
  g.funcs.flatMap fun f => f.blocks.flatMap fun lb => lb.2.body.filterMap fun
    | .op (.exposeFrags _ n) => some n
    | _ => none

/-- The body of the unit's only block. -/
def bodyOf (g : Cfg.Unit) : Option (List Cfg.Inst) :=
  match g.funcs with
  | [f] => match f.blocks with
    | [(_, b)] => some b.body
    | _ => none
  | _ => none

/-- The middle end's output at level `o`: its passes, then the prune. -/
def midAt (o : Compile.OptLevel) : Cfg.Unit :=
  Cfg.prune (Compile.Opt.runPasses (Compile.Opt.passesAt Compile.Opt.schedule o) exposeUnit).1

-- The -O0 and -O1 passes and the prune keep the exposure, its operand
-- and length, in its place between the slot's allocation and its
-- release.
#guard exposures (midAt .O0) == [8]
#guard exposures (midAt .O1) == [8]
#guard match bodyOf (midAt .O0) with
  | some [.alloc [0], .op (.exposeFrags (.slot 0) 8), .free [0]] => true
  | _ => false
#guard match bodyOf (midAt .O1) with
  | some [.alloc [0], .op (.exposeFrags (.slot 0) 8), .free [0]] => true
  | _ => false

/-- Selection gives the exposure no code and uses no scratch index, in any
function (`va`: its variadic offsets, if any). -/
theorem sel_expose (opt : List Backend.X64.Rules.Rule) (va : Backend.X64.Select.VaOffs) (k : Nat) :
    Backend.X64.Select.selInstr opt va (.exposeFrags (.slot 0) 8) k = ([], k) := rfl

end VerifiedCC.IR.Lc.SemTestsExpose
