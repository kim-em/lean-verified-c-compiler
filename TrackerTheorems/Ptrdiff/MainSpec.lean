/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Ptrdiff.MainBody
import TrackerTheorems.Ptrdiff.FindSpec

/-!
# `main`'s specification

The statement of what `main` does (`MainSpec`), not its proof: from its
entry, every execution makes the calls of `putchar` for `output` and
reaches its `return 0`, or the environment, in control during a call of
`putchar`, idles there for ever or breaks its contract. It is stated as
rgb's `main_spec` is, for any link and environment with what the proofs
assume of them (`MainLink`: `FdLink` for `find`, `PlLink` for
`print_long` and `putchar`, `table`'s block `bt`, and the globals below
`N`), from any entry memory with the blocks of `print_long`, `putchar`,
`find` and `table` (`PlBlocks`, `FindBlock`, `TableBlock`), and in its
continuation any activation of `main`. `MainSpecOK`, the hypothesis
`Theorem.lean` takes, is that it holds given the specifications of
`print_long` and `find` (`PrintSpec`, `FindSpec`).
-/

namespace TrackerTheorems.Ptrdiff

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic TrackerTheorems.Run
  TrackerTheorems.Common LeanCFrontend LeanCFrontend.Ast

/-- **What the proof of `main` assumes of the link and the
environment**: `find`'s (`FdLink`), `print_long`'s and `putchar`'s
(`PlLink`), `table` resolves to `bt`, and the globals' blocks are below
`N`. -/
structure MainLink (L : Linked) (E : EnvSpec) (u bt bf bp bc N : Nat) : Prop where
  fd : FdLink L u bf
  pl : PlLink L E u bp bc
  resolveTable : L.resolve u "table" = some bt
  globals : ∀ s b, L.resolve u s = some b → b < N

/-- **`main` makes the calls of `putchar` for `output`** (module
documentation): from its entry in `m₀` (sound, with no definition of
`putchar` fixed but one the calls may fix, the blocks of `print_long`,
`putchar`, `find` and `table` live, `table`'s holding the table, and
the next block id past the globals'), with the traces of those calls in
progress allowed (`P`) and every state waiting in a call of `putchar`
allowed (`W`), a derivation of `Reach` from its entry to its
`return 0`, in any activation of `main`, the calls made
(`Writes output`), each having returned as the contract allows, from
which the continuation goes on. -/
def MainSpec (L : Linked) (E : EnvSpec) (u bt bf bp bc N : Nat) : Prop :=
  ∀ {P : List Event → Prop} {W Q : State × List Event → Prop}, (∀ c, PutW c → W c) →
    ∀ (log₀ : List Event) (m₀ : Mem), MemOK m₀ → ExtInv L E u pcFty m₀ → PlBlocks u bp bc m₀ →
      FindBlock u bf m₀ → TableBlock bt m₀ → N ≤ m₀.next →
      (∀ p, WritesPre output p → P (log₀ ++ p)) →
      (∀ evs m k (a : Act), Writes output evs → a.fn = mainDecl → a.resDest = none → MemOK (m.freeAll k.scopes) →
        Reach (openLTS L E) (fun c => P c.2) W Q (.ret (.int 0) k a [] m, log₀ ++ evs)) →
      Reach (openLTS L E) (fun c => P c.2) W Q
        (.stmt mainBody.body (.endBlock [] .stop) (Act.start u mainDecl mainBody) [] m₀, log₀)

/-- **The statement `main`'s proof proves**: `MainSpec` holds of every
link and environment with `MainLink`, given `print_long`'s and `find`'s
specifications there. -/
abbrev MainSpecOK : Prop :=
  ∀ {L : Linked} {E : EnvSpec} {u bt bf bp bc N : Nat}, MainLink L E u bt bf bp bc N → PrintSpec L E u bp bc →
    FindSpec L E u bt → MainSpec L E u bt bf bp bc N

end TrackerTheorems.Ptrdiff
