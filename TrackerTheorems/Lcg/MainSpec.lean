/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Lcg.MainInv

/-!
# `main`'s specification

`MainSpec`: from its entry, in a memory that is sound, with no
definition of `putchar` fixed but one the calls may fix, the blocks of
`print_uint`, `putchar` and `rand_seeded` live and `next`'s block
holding 1 (`NextCell`), every execution of `main`'s body makes the
calls of `putchar` for `output` (each answered as the contract allows)
and reaches its `return 0`, the continuation going on from there with
any activation of `main` and a memory sound once its scopes end
(`MemOK (m.freeAll k.scopes)`), or the environment, in control during a
call of `putchar`, idles there for ever or breaks its contract.
`MainSpecOK`, the hypothesis `Theorem.lean` takes, is that it holds
given `rand_seeded`'s specification (`RandSpec`).
-/

namespace TrackerTheorems.Lcg

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic TrackerTheorems.Run
  TrackerTheorems.Common LeanCFrontend LeanCFrontend.Ast

/-- **What the proof of `main` assumes of the link and the
environment**: `print_uint`'s and `putchar`'s (`PLink`), `rand_seeded`'s
and `next`'s (`RandLink`), and `next`'s block not a function's. -/
structure MainLink (L : Linked) (E : EnvSpec) (u bp bc br bn : Nat) : Prop where
  pl : PLink L E u bp bc
  rand : RandLink L u br bn
  dis : bn ≠ bp ∧ bn ≠ bc ∧ bn ≠ br

/-- **`main`'s specification** (module documentation). -/
def MainSpec (L : Linked) (E : EnvSpec) (u bp bc br bn : Nat) : Prop :=
  ∀ {P : List Event → Prop} {W Q : State × List Event → Prop}, (∀ c, PutW c → W c) →
    ∀ (log₀ : List Event) (m₀ : Mem), MemOK m₀ → ExtInv L E u pcFty m₀ → PBlocks u bp bc m₀ →
      RandBlock u br m₀ → NextCell bn m₀ 1 →
      (∀ p, WritesPre output p → P (log₀ ++ p)) →
      (∀ evs m k (a : Act), Writes output evs → a.fn = mainDecl → a.resDest = none → MemOK (m.freeAll k.scopes) →
        Reach (openLTS L E) (fun c => P c.2) W Q (.ret (.int 0) k a [] m, log₀ ++ evs)) →
      Reach (openLTS L E) (fun c => P c.2) W Q
        (.stmt mainBody.body (.endBlock [] .stop) (Act.start u mainDecl mainBody) [] m₀, log₀)

/-- **The statement `main`'s proof proves**: `MainSpec` holds of every
link and environment with `MainLink`, given `rand_seeded`'s
specification there. -/
abbrev MainSpecOK : Prop :=
  ∀ {L : Linked} {E : EnvSpec} {u bp bc br bn : Nat}, MainLink L E u bp bc br bn → RandSpec L E u bn →
    MainSpec L E u bp bc br bn

end TrackerTheorems.Lcg
