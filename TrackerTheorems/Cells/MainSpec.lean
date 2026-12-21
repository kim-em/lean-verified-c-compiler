/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Cells.MainBody
import TrackerTheorems.Cells.Output

/-!
# `main`'s specification

The statement of what `main` does (`MainSpec`), not its proof: from its
entry, every execution makes the calls of `putchar` for `output` and
reaches its `return 0`, or the environment, in control during a call of
`putchar`, idles there for ever or breaks its contract. It is stated as
ptrdiff's `main_spec` is, for any link and environment with what the
proofs assume of them (`MainLink`: `SumLink` for `sum_chain`, `PlLink`
for `print_long` and `putchar`, the unit is `program`, `pool`'s block
`bpool`, and the globals below `N`), from any entry memory that is
sound (`MemOK`), with any fixed definition of `putchar` one the calls
agree with (`ExtInv`), `N ≤ m₀.next`, and the blocks of `print_long`,
`putchar`, `sum_chain` and `pool` (`PlBlocks`, `SumBlock`, `PoolBlock`:
the pool's contents are not assumed, since `main` writes every byte it
reads), and with a continuation that accepts the activation the run
returns in, whenever its `.fn` is `mainDecl` (the entry activation is
fixed by the run, not chosen by the caller), given the calls made and
the memory sound once the return frees `main`'s scopes
(`MemOK (m.freeAll k.scopes)`). `MainSpecOK`, the hypothesis `Theorem.lean`
takes, is that it holds given the specifications of `print_long` and
`sum_chain` (`PrintSpec`, `SumSpec`).
-/

namespace TrackerTheorems.Cells

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic TrackerTheorems.Run
  TrackerTheorems.Common LeanCFrontend LeanCFrontend.Ast

/-- **What the proof of `main` assumes of the link and the
environment**: `sum_chain`'s (`SumLink`), `print_long`'s and
`putchar`'s (`PlLink`), the unit is `program`, `pool` resolves to
`bpool`, and the globals' blocks are below `N`. -/
structure MainLink (L : Linked) (E : EnvSpec) (u bpool bs bp bc N : Nat) : Prop where
  sum : SumLink L u bs
  pl : PlLink L E u bp bc
  unit : L.units[u]? = some program
  resolvePool : L.resolve u "pool" = some bpool
  globals : ∀ s b, L.resolve u s = some b → b < N

/-- **`main` makes the calls of `putchar` for `output`** (module
documentation): from its entry in `m₀` (sound, with any definition of
`putchar` already fixed one the calls agree with, the blocks of `print_long`,
`putchar`, `sum_chain` and `pool` live, and the next block id past the
globals'), with the traces of those calls in progress allowed (`P`) and
every state waiting in a call of `putchar` allowed (`W`), a derivation
of `Reach` from its entry to its `return 0`, the calls made
(`Writes output`), each having returned as the contract allows, given
a continuation that goes on from every such return whose activation's
`.fn` is `mainDecl` (the activation is the one this run reaches; the
continuation must accept it), given the memory sound once the return
frees the scopes of its continuation (`MemOK (m.freeAll k.scopes)`). -/
def MainSpec (L : Linked) (E : EnvSpec) (u bpool bs bp bc N : Nat) : Prop :=
  ∀ {P : List Event → Prop} {W Q : State × List Event → Prop}, (∀ c, PutW c → W c) →
    ∀ (log₀ : List Event) (m₀ : Mem), MemOK m₀ → ExtInv L E u pcFty m₀ → PlBlocks u bp bc m₀ →
      SumBlock u bs m₀ → PoolBlock bpool m₀ → N ≤ m₀.next →
      (∀ p, WritesPre output p → P (log₀ ++ p)) →
      (∀ evs m k (a : Act), Writes output evs → a.fn = mainDecl → a.resDest = none → MemOK (m.freeAll k.scopes) →
        Reach (openLTS L E) (fun c => P c.2) W Q (.ret (.int 0) k a [] m, log₀ ++ evs)) →
      Reach (openLTS L E) (fun c => P c.2) W Q
        (.stmt mainBody.body (.endBlock [] .stop) (Act.start u mainDecl mainBody) [] m₀, log₀)

/-- **The statement `main`'s proof proves**: `MainSpec` holds of every
link and environment with `MainLink`, given `print_long`'s and
`sum_chain`'s specifications there. -/
abbrev MainSpecOK : Prop :=
  ∀ {L : Linked} {E : EnvSpec} {u bpool bs bp bc N : Nat}, MainLink L E u bpool bs bp bc N →
    PrintSpec L E u bp bc → SumSpec L E u bpool → MainSpec L E u bpool bs bp bc N

end TrackerTheorems.Cells
