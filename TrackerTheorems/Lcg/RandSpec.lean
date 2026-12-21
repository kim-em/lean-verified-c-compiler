/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Lcg.RandBody
import TrackerTheorems.Lcg.Output

/-!
# `rand_seeded`'s specification, as `main`'s proof uses it

The statement of what `main`'s proof assumes of `rand_seeded`
(`RandSpec`), not its proof: from its entry for a call
`rand_seeded(r, s)`, `r` an `int` and `s` an `unsigned int`, its
parameters in fresh cells at the caller's `m.next` and `m.next + 1` (in
the activation `rAct`), the caller's memory sound (`MemOK`), and the
block `bn` of `next` holding the state `x` (`NextCell`: a cell of 8
bytes, aligned to 8, private), every execution returns `value (step x')`
(`Output.lean`), silently, for `x' = seedOf r s x` (`s` if `r ≠ 0`, `x`
otherwise), the continuation given the activation the call returns in
(of which it may use `.fn = rDecl`) and, once the scopes are freed, a
memory that keeps the caller's with `step x'` stored into `next`
(`Keeps (storeMem m bn 8 (step x'))`), and sound.
-/

namespace TrackerTheorems.Lcg

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast

/-- The state `rand_seeded(r, s)` steps from, when `next` holds `x`:
the seed after a reseed (`r ≠ 0`), the old state otherwise. -/
def seedOf (r : Int) (s x : Nat) : Nat := if r = 0 then x else s

theorem seedOf_lt {r : Int} {s x : Nat} (hs : s < 2 ^ 64) (hx : x < 2 ^ 64) : seedOf r s x < 2 ^ 64 := by
  unfold seedOf; split <;> assumption

/-- **What the proof of `rand_seeded` assumes of the link**: unit `u`
is `program` and defines `rand_seeded`, whose block is `br`, with its
type and parameter types compatible with themselves (what a call of it
checks), and `next.rand_seeded.0` resolves to `bn`. -/
structure RandLink (L : Linked) (u br bn : Nat) : Prop where
  target : L.target = Target.x86_64_linux
  defn : L.funDefIn u "rand_seeded" = some (rDecl, rBody)
  compat : L.CompatTy u u (.function rDecl.type) (.function rFty)
  argCompat₁ : L.CompatTy u u (.int .int) (.int .int)
  argCompat₂ : L.CompatTy u u (.int .uint) (.int .uint)
  resolve : L.resolve u "rand_seeded" = some br
  resolveNext : L.resolve u "next.rand_seeded.0" = some bn
  unit : L.units[u]? = some program

/-- `rand_seeded`'s block, live, in `m`. -/
abbrev RandBlock (u : Nat) (br : BlockId) (m : Mem) : Prop :=
  ∃ blk, m.blocks br = some blk ∧ blk.alive = true ∧ blk.kind = .function (some u) "rand_seeded"

/-- **`next`'s block `bn` holds the state `x`**: a cell of 8 bytes,
aligned to 8, read as an `unsigned long` (`cellVal`), in a block not
shared (so the unit's stores to it are its own). -/
def NextCell (bn : BlockId) (m : Mem) (x : Nat) : Prop :=
  cellVal m bn 8 false 8 = some (x : Int) ∧ ∃ blk, m.blocks bn = some blk ∧ blk.shared = false

theorem NextCell.of_blocks {bn : BlockId} {m m' : Mem} {x : Nat} (h : NextCell bn m x)
    (e : m'.blocks bn = m.blocks bn) : NextCell bn m' x := by
  obtain ⟨hc, blk, hb, hs⟩ := h
  exact ⟨by simp only [cellVal, e]; exact hc, blk, e.trans hb, hs⟩

/-- **`rand_seeded(r, s)` returns the next value** (module
documentation): for the link and environment `L`, `E`, from
`rand_seeded`'s entry, its parameters bound on the caller's sound `m`
(`rEntry`) to `r` and `s` (in their types' ranges), `next`'s block `bn`
holding `x < 2 ^ 64` (`NextCell`), a silent segment (`Exec`) to its
return of `value (step x')`, `x' = seedOf r s x`, the continuation
receiving the activation this call returns in (of which it may use
`a'.fn = rDecl`) and the continuation `k` (the body's blocks, whose
scopes `k.scopes` die at the return), and, once the scopes are freed
(`m₂.freeAll k.scopes`), `m` with `step x'` stored into `next` kept
(`Keeps`) and the memory sound, from which the continuation goes on. -/
def RandSpec (L : Linked) (E : EnvSpec) (u bn : Nat) : Prop :=
  ∀ {Q : State → Prop} (r : Int) (s x : Nat), -2 ^ 31 ≤ r → r < 2 ^ 31 → s < 2 ^ 32 → x < 2 ^ 64 →
    ∀ (m : Mem) (log : List Event) (stk : List Frame), MemOK m → NextCell bn m x →
    (∀ (k : Cont) m₂ (a' : Act), a'.fn = rDecl →
      Keeps (storeMem m bn 8 (step (seedOf r s x))) (m₂.freeAll k.scopes) → MemOK (m₂.freeAll k.scopes) →
      Exec L E log Q (.ret (.int (value (step (seedOf r s x)))) k a' stk m₂)) →
    Exec L E log Q (.stmt rBody.body (.endBlock (List.range' m.next 2) .stop) (rAct u m.next) stk (rEntry L u m r s))

/-- **`rand_seeded`'s specification at every link**: it holds of every
link with `RandLink`, in every environment. `randSpecOK` (`Rand.lean`)
proves it. -/
abbrev RandSpecOK : Prop := ∀ {L : Linked} {E : EnvSpec} {u br bn : Nat}, RandLink L u br bn → RandSpec L E u bn

end TrackerTheorems.Lcg
