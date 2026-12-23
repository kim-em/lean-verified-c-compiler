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
the object's end, or a dead object, has no step. A fragment that cannot
be exposed (of a dead block with no address and no room for one) makes
the exposure fail (`Cfg.ExposeFails`), and the instruction refuses
(`expose_refused`), and does not go wrong (`expose_refused_not_wrong`);
the range past the end is an operand failure, undefined
(`expose_past_end_ub`). They also show, on a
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
def aArr : Act := { Act.start 0 fnInt with slots := ctxArr.slot, temps := ρ₀ }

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
  | instrUB _ _ _ hnf => exact hnf (by rw [aArr_ctx]; exact expose_fails)
  | call hc => cases hc
  | callUB hc => cases hc
  | volUB hv => cases hv

/-- **An operand failure is undefined** (`Step.instrUB`): the range past
the object's end. -/
theorem expose_past_end_ub (E : EnvSpec) (log : List Event) (k : Cont) (stk : List Frame) :
    Step [] E log (.stmt (.instr (.exposeFrags (.slot 0) 17)) k aArr stk memArr) none .wrong :=
  .instrUB rfl rfl (by rw [aArr_ctx]; exact fun ⟨_, _, h⟩ => expose_past_end h)
    (by rw [aArr_ctx]; exact expose_past_end_not_fails)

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
