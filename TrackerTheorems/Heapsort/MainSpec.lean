/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Heapsort.SiftSpec
import TrackerTheorems.Heapsort.Print
import TrackerTheorems.Heapsort.Text

/-!
# `main`'s specification

`MainSpec`: from its entry, in a memory that is sound, with no
definition of `putchar` fixed but one the calls may fix (`ExtInv`), the
blocks of `print_uint`, `putchar` (`PBlocks`) and `sift` (`SiftBlock`)
live and `heap`'s block holding 5000 records of zeros (`HeapHolds bh m₀
zeroA`, as the static's startup bytes are: C17 6.7.9p10), every
execution of `main`'s body makes the calls of `putchar` for `output`
(each answered as the contract allows) and reaches its `return 0`, the
continuation going on from there with any activation of `main` and a
memory sound once its scopes end (`MemOK (m.freeAll k.scopes)`), or the
environment, in control during a call of `putchar`, idles there for ever
or breaks its contract. `MainSpecOK`, the hypothesis `Theorem.lean`
takes, is that it holds given `sift`'s specification (`SiftSpec`).
-/

namespace TrackerTheorems.Heapsort

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic TrackerTheorems.Run
  TrackerTheorems.Common LeanCFrontend LeanCFrontend.Ast

/-- `main`'s declaration. -/
def mainDecl : FunctionDecl := (program.functions.toList.find? (·.symbol == "main")).get!

/-- `main`'s body. -/
def mainBody : FunctionBody := mainDecl.body.get!

theorem mainDecl_body : mainDecl.body = some mainBody := by rfl

theorem mainBody_params : mainBody.params.toList = [] := by rfl

theorem mainBody_vol : hasVolParam mainBody = false := by rfl

/-- The records of a zeroed heap. -/
def zeroA : Arr := fun _ => (0, 0)

/-- **What the proof of `main` assumes of the link and the
environment**: `print_uint`'s and `putchar`'s (`PLink`), `sift`'s and
`heap`'s (`SiftLink`), and `heap`'s block not a function's. -/
structure MainLink (L : Linked) (E : EnvSpec) (u bp bc bs bh : Nat) : Prop where
  pl : PLink L E u bp bc
  sift : SiftLink L u bs bh
  dis : bh ≠ bp ∧ bh ≠ bc ∧ bh ≠ bs

/-- **`main`'s specification** (module documentation). -/
def MainSpec (L : Linked) (E : EnvSpec) (u bp bc bs bh : Nat) : Prop :=
  ∀ {P : List Event → Prop} {W Q : State × List Event → Prop}, (∀ c, PutW c → W c) →
    ∀ (log₀ : List Event) (m₀ : Mem), MemOK m₀ → ExtInv L E u pcFty m₀ → PBlocks u bp bc m₀ →
      SiftBlock u bs m₀ → HeapHolds bh m₀ zeroA →
      (∀ p, WritesPre output p → P (log₀ ++ p)) →
      (∀ evs m k (a : Act), Writes output evs → a.fn = mainDecl → a.resDest = none → MemOK (m.freeAll k.scopes) →
        Reach (openLTS L E) (fun c => P c.2) W Q (.ret (.int 0) k a [] m, log₀ ++ evs)) →
      Reach (openLTS L E) (fun c => P c.2) W Q
        (.stmt mainBody.body (.endBlock [] .stop) (Act.start u mainDecl mainBody) [] m₀, log₀)

/-- **The statement `main`'s proof proves**: `MainSpec` holds of every
link and environment with `MainLink`, given `sift`'s specification
there. -/
abbrev MainSpecOK : Prop :=
  ∀ {L : Linked} {E : EnvSpec} {u bp bc bs bh : Nat}, MainLink L E u bp bc bs bh → SiftSpec L E u bh →
    MainSpec L E u bp bc bs bh

end TrackerTheorems.Heapsort
