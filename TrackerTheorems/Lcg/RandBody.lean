/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Lcg.PrintFacts
import TrackerTheorems.Logic.Frame

/-!
# The parts of `rand_seeded`'s definition

The definition of `rand_seeded` in the frozen AST (`program`),

    static int rand_seeded(int reseed, unsigned seed) {
      static unsigned long next = 1;
      if (reseed)
        next = seed;
      next = next * 1103515245UL + 12345UL;
      return (int)((next / 65536UL) % 32768UL);
    }

and its parts, named, with their shapes, proved by evaluation
(`randBody_body`). The block-scope static is the unit's object of
symbol `next.rand_seeded.0` (`Start.lean`), which the body names as a global
(`.global "next.rand_seeded.0" none`); the block declares no automatic object. The
`UL` constants are `unsigned long` constants (C17 6.4.4.1p5), `seed` is
converted to `unsigned long` by the assignment (6.5.16.1p2), and the
result to `int` by the cast (6.3.1.3p1: in range, so unchanged).
-/

namespace TrackerTheorems.Lcg

open VerifiedCC VerifiedCC.C VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast

/-- `rand_seeded`'s declaration. -/
def rDecl : FunctionDecl := (program.functions.toList.find? (·.symbol == "rand_seeded")).get!

/-- `rand_seeded`'s body. -/
def rBody : FunctionBody := rDecl.body.get!

/-- `rand_seeded`'s type, `int (int, unsigned)`, with a prototype. -/
abbrev rFty : FunType := .mk tInt [tInt, tUInt] false true

theorem rDecl_body : rDecl.body = some rBody := by rfl
theorem rDecl_type : rDecl.type = rFty := by rfl
theorem rDecl_variadic : rDecl.type.variadic = false := by rfl
theorem rBody_hasVolParam : hasVolParam rBody = false := by rfl
theorem rDecl_noreturn (L : Linked) : ¬ L.NoreturnFn rDecl := by
  intro h
  rcases h with h | ⟨h, -⟩ <;>
    simp [show rDecl.noreturn = false by rfl, show rDecl.linkage = .internal by rfl] at h

theorem rBody_names : rBody.params.toList.map (·.var.name) = ["reseed", "seed"] := by rfl

theorem rBody_incoming : rBody.params.toList.map (·.incoming.ty.nonAtomic) = [.int .int, .int .uint] := by rfl

/-- `rand_seeded`'s parameters: an `int` and an `unsigned int`. -/
theorem rBody_params : ∃ p₁ p₂, rBody.params.toList = [p₁, p₂] ∧ IntParam Target.x86_64_linux p₁ 4 true ∧
    IntParam Target.x86_64_linux p₂ 4 false :=
  ⟨_, _, rfl, IntParam.x86 rfl rfl rfl (by simp [x86Ints]), IntParam.x86 rfl rfl rfl (by simp [x86Ints])⟩

/-- `rand_seeded`'s activation, its parameters `reseed` and `seed` in the
blocks `b` and `b + 1`. -/
abbrev rAct (u : Nat) (b : BlockId) : Act := bindFrom (Act.start u rDecl rBody) ["reseed", "seed"] b

/-- The memory at `rand_seeded`'s entry from the caller's `m`, for the
arguments `r` and `s`: two cells, at `m.next` and `m.next + 1`. -/
abbrev rEntry (L : Linked) (u : Nat) (m : Mem) (r s : Int) : Mem :=
  pushArgs (L.declTy u) m rBody.params.toList [.int r, .int s]

/-! ### The body -/

/-- `next`, an lvalue. -/
abbrev lvNext (l : SrcPos) : Expr := .mk (.var (.global "next.rand_seeded.0" none)) tULong .lvalue l

/-- The rvalue of `next`. -/
abbrev rdNext (l₁ l₂ : SrcPos) : Expr := .mk (.conv .lvalue (lvNext l₁) false false []) tULong .rvalue l₂

/-- The `unsigned long` constant `k`. -/
abbrev cUL (k : Int) (l : SrcPos) : Expr := .mk (.intConst k) tULong .rvalue l

/-- `if (reseed) next = seed;`. -/
abbrev reseedS (l : List SrcPos) : Stmt :=
  .ite (.mk (.conv .lvalue (.mk (.var (.local "reseed")) tInt .lvalue l[0]!) false false []) tInt .rvalue l[1]!)
    (.expr (.mk (.assign (lvNext l[2]!)
      (.mk (.conv .assign (.mk (.conv .lvalue (.mk (.var (.local "seed")) tUInt .lvalue l[3]!) false false []) tUInt
        .rvalue l[4]!) false false []) tULong .rvalue l[5]!)) tULong .rvalue l[6]!)) .null

/-- `next * 1103515245UL + 12345UL`. -/
abbrev stepE (l : List SrcPos) : Expr :=
  .mk (.arith .add (.unsigned 64)
    (.mk (.arith .mul (.unsigned 64) (rdNext l[0]! l[1]!) (cUL 1103515245 l[2]!) false) tULong .rvalue l[3]!)
    (cUL 12345 l[4]!) false) tULong .rvalue l[5]!

/-- `next = next * 1103515245UL + 12345UL;`. -/
abbrev stepS (l ls : List SrcPos) : Stmt := .expr (.mk (.assign (lvNext l[0]!) (stepE ls)) tULong .rvalue l[1]!)

/-- `(int)((next / 65536UL) % 32768UL)`. -/
abbrev valE (l : List SrcPos) : Expr :=
  .mk (.conv .cast (.mk (.arith .rem (.unsigned 64)
    (.mk (.arith .div (.unsigned 64) (rdNext l[0]! l[1]!) (cUL 65536 l[2]!) false) tULong .rvalue l[3]!)
    (cUL 32768 l[4]!) false) tULong .rvalue l[5]!) true false []) tInt .rvalue l[6]!

/-- **`rand_seeded`'s body**: the three statements, in a block with no
declarations. -/
theorem rBody_body : ∃ (l₁ l₂ ls l₃ : List SrcPos),
    rBody.body = .block #[] #[reseedS l₁, stepS l₂ ls, .ret (some (valE l₃))] :=
  ⟨[_, _, _, _, _, _, _], [_, _], [_, _, _, _, _, _], [_, _, _, _, _, _, _], rfl⟩

end TrackerTheorems.Lcg
