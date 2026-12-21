/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Heapsort.SiftBody
import TrackerTheorems.Heapsort.HeapMem
import TrackerTheorems.Logic.Params
import TrackerTheorems.Logic.Frame

/-!
# `sift`'s specification, as `main`'s proof uses it

`sift(i, n)`, for `i < n ≤ 5000`, sifts the record at `i` down in the
heap of the first `n` records of `heap` (`siftL`, `Output.lean`): from
`sift`'s entry, its parameters bound by the generic integer frame (two
`int` cells at the caller's `m.next`, `siftEntry`, in the activation
`siftAct`), with `heap`'s block `bh` holding the records `a`
(`HeapHolds`), each of whose keys and serials is an `unsigned` (`Fits`),
every execution returns no value, silently, the continuation given the
activation the call returns in (of which it may use `.fn = siftDecl`)
and, once the frame's scopes are freed, a memory that keeps the
caller's with the heap holding `siftL a i n` but for its placement
constraints (`KeepsP (heapSet m bh (siftL a i n))`: the evaluation of
the condition `c + 1 < n && ...`, by the generic rule for conditions,
may record constraints on the placement of live blocks, `Observed`),
and sound.

What the proof may assume: of the link, `SiftLink` (unit `u` defines
`sift`, `heap` resolves to `bh`); of the caller's memory, `MemOK`.
-/

namespace TrackerTheorems.Heapsort

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast

/-! ### The definition -/

theorem siftDecl_type : siftDecl.type = siftFty := by rfl
theorem siftDecl_variadic : siftDecl.type.variadic = false := by rfl
theorem siftBody_hasVolParam : hasVolParam siftBody = false := by rfl
theorem siftDecl_noreturn (L : Linked) : ¬ L.NoreturnFn siftDecl := by
  intro h
  rcases h with h | ⟨h, -⟩ <;>
    simp [show siftDecl.noreturn = false by rfl, show siftDecl.linkage = .internal by rfl] at h

theorem siftBody_names : siftBody.params.toList.map (·.var.name) = ["i", "n"] := by rfl

theorem siftBody_incoming : siftBody.params.toList.map (·.incoming.ty.nonAtomic) = [.int .int, .int .int] := by rfl

/-- `sift`'s parameters: two `int`s. -/
theorem siftBody_params : ∃ p₁ p₂, siftBody.params.toList = [p₁, p₂] ∧ IntParam Target.x86_64_linux p₁ 4 true ∧
    IntParam Target.x86_64_linux p₂ 4 true :=
  ⟨_, _, rfl, IntParam.x86 rfl rfl rfl (by simp [x86Ints]), IntParam.x86 rfl rfl rfl (by simp [x86Ints])⟩

/-- `sift`'s activation, its parameters `i` and `n` in the blocks `b` and
`b + 1`. -/
abbrev siftAct (u : Nat) (b : BlockId) : Act := bindFrom (Act.start u siftDecl siftBody) ["i", "n"] b

/-- The memory at `sift`'s entry from the caller's `m`, for the
arguments `i` and `n`: two cells, at `m.next` and `m.next + 1`. -/
abbrev siftEntry (L : Linked) (u : Nat) (m : Mem) (i n : Int) : Mem :=
  pushArgs (L.declTy u) m siftBody.params.toList [.int i, .int n]

/-! ### What the proof assumes -/

/-- **What the proof of `sift` assumes of the link**: unit `u` is
`program` and defines `sift`, whose block is `bs`, with its type and
parameter types compatible with themselves (what a call of it checks),
and `heap` resolves to `bh`. -/
structure SiftLink (L : Linked) (u bs bh : Nat) : Prop where
  target : L.target = Target.x86_64_linux
  unit : L.units[u]? = some program
  comps : L.comps u = program.composites
  defn : L.funDefIn u "sift" = some (siftDecl, siftBody)
  compat : L.CompatTy u u (.function siftDecl.type) (.function siftFty)
  argCompat : L.CompatTy u u (.int .int) (.int .int)
  resolve : L.resolve u "sift" = some bs
  resolveHeap : L.resolve u "heap" = some bh

/-- `sift`'s block, live, in `m`. -/
abbrev SiftBlock (u : Nat) (bs : BlockId) (m : Mem) : Prop :=
  ∃ blk, m.blocks bs = some blk ∧ blk.alive = true ∧ blk.kind = .function (some u) "sift"

/-- **Every key and serial of the first 5000 records of `a` is an
`unsigned`** (below `2 ^ 32`). -/
def Fits (a : Arr) : Prop := ∀ j, j < 5000 → (a j).1 < 2 ^ 32 ∧ (a j).2 < 2 ^ 32

/-! ### The specification -/

/-- **`sift(i, n)` sifts the record at `i` down** (module documentation):
for the link and environment `L`, `E`, from `sift`'s entry, its
parameters bound on the caller's sound `m` (`siftEntry`) to `i < n ≤
5000`, the heap `bh` holding `a` (`HeapHolds`, `Fits`), a silent segment
(`Exec`: `sift` makes no event) to its return of no value, the
continuation receiving the activation this call returns in (of which it
may use `a'.fn = siftDecl`) and the continuation `k` (the body's blocks,
whose scopes `k.scopes` die at the return), and, once the scopes are
freed (`m₂.freeAll k.scopes`), `m` with the heap holding `siftL a i n`
kept but for placement constraints (`KeepsP (heapSet m bh (siftL a i
n))`) and the memory sound, from which the continuation goes on. -/
def SiftSpec (L : Linked) (E : EnvSpec) (u bh : Nat) : Prop :=
  ∀ {Q : State → Prop} (a : Arr) (i n : Nat), i < n → n ≤ 5000 → Fits a →
    ∀ (m : Mem) (log : List Event) (stk : List Frame), MemOK m → HeapHolds bh m a →
    (∀ (k : Cont) m₂ (a' : Act), a'.fn = siftDecl →
      KeepsP (heapSet m bh (siftL a i n)) (m₂.freeAll k.scopes) → MemOK (m₂.freeAll k.scopes) →
      Exec L E log Q (.ret .void k a' stk m₂)) →
    Exec L E log Q
      (.stmt siftBody.body (.endBlock (List.range' m.next 2) .stop) (siftAct u m.next) stk (siftEntry L u m i n))

/-- **`sift`'s specification at every link**: it holds of every link with
`SiftLink`, in every environment. `siftSpecOK` (`Sift.lean`) proves it. -/
abbrev SiftSpecOK : Prop := ∀ {L : Linked} {E : EnvSpec} {u bs bh : Nat}, SiftLink L u bs bh → SiftSpec L E u bh

end TrackerTheorems.Heapsort
