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
the object's end, or a dead object, has no step. They also show, on a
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
