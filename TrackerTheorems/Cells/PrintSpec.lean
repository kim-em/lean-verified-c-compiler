/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Cells.Program
import TrackerTheorems.Cells.Output
import TrackerTheorems.Decimal
import TrackerTheorems.Logic.PutcharCall
import TrackerTheorems.Logic.Keeps
import TrackerTheorems.Logic.Frame
import TrackerTheorems.Writes

/-!
# `print_long`'s specification, as `main`'s proof uses it

`print_long(v)` passes the decimal text of the non-negative `long` `v`
to `putchar`:

    static void print_long(long v) {
      if (v >= 10)
        print_long(v / 10);
      putchar('0' + (int)(v % 10));
    }

This file states what `main`'s proof assumes of it (`PrintSpec`), not
its proof: from `print_long`'s entry for a call with a `long` argument
`n`, a natural number below `2 ^ 63` (`main` passes the sums of the
chains, at most 63042), its parameter bound by the generic integer frame
(`bindParams_args`: one cell at the caller's `m.next`, `plEntry`, in the
activation `plAct`), every execution makes the calls of `putchar` for
`decimal n` (`Common.Writes`, each answered as the contract allows) and
returns no value, the caller's memory kept but for the external
definitions (`KeepsE`, which sets the whole external-definition map
aside), with any fixed `putchar` definition one the calls agree with
(`ExtInv`), or the environment, in control
during a call of `putchar`, idles there for ever or breaks its contract.
It is stated in the open semantics (`Reach`), as ptrdiff's `PrintSpec`
is.

What the proof may assume: of the link, `PlLink` (unit `u` defines
`print_long`, whose block is `bp`; `putchar` resolves to `bc`, with its
contract); of the caller's memory before the parameter is pushed,
`MemOK`, any definition of `putchar` already fixed one the calls agree
with (`ExtInv`), and the live blocks of `print_long` and `putchar`
(`PlBlocks`).
-/

namespace TrackerTheorems.Cells

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic TrackerTheorems.Run
  TrackerTheorems.Common LeanCFrontend LeanCFrontend.Ast

/-! ### The definition -/

/-- `int`. -/
abbrev tI : QualType := .mk (.int .int) {} none
/-- `long`. -/
abbrev tL : QualType := .mk (.int .long) {} none
/-- `void`. -/
abbrev tVoid : QualType := .mk .void {} none

/-- `print_long`'s type, `void (long)`, with a prototype. -/
abbrev plFty : FunType := .mk tVoid [tL] false true

/-- `putchar`'s type, `int (int)`, with a prototype. -/
abbrev pcFty : FunType := .mk tI [tI] false true

/-- `print_long`'s declaration. -/
def plDecl : FunctionDecl := (program.functions.toList.find? (·.symbol == "print_long")).get!

/-- `print_long`'s body. -/
def plBody : FunctionBody := plDecl.body.get!

theorem plDecl_body : plDecl.body = some plBody := by rfl
theorem plDecl_type : plDecl.type = plFty := by rfl
theorem plDecl_variadic : plDecl.type.variadic = false := by rfl
theorem plBody_hasVolParam : hasVolParam plBody = false := by rfl
theorem plDecl_noreturn (L : Linked) : ¬ L.NoreturnFn plDecl := by
  intro h
  rcases h with h | ⟨h, -⟩ <;>
    simp [show plDecl.noreturn = false by rfl, show plDecl.linkage = .internal by rfl] at h

/-- `print_long`'s parameter `v`. -/
def plParam : Param := plBody.params[0]!

theorem plBody_params : plBody.params.toList = [plParam] := by rfl

theorem plBody_names : plBody.params.toList.map (·.var.name) = ["v"] := by rfl

theorem plBody_incoming : plBody.params.toList.map (·.incoming.ty.nonAtomic) = [.int .long] := by rfl

/-- **`print_long`'s parameter is a `long`**, of 8 bytes, signed. -/
theorem plParam_int {L : Linked} (hT : L.target = Target.x86_64_linux) : IntParam L.target plParam 8 true := by
  rw [hT]; exact IntParam.x86 rfl rfl rfl (by simp [x86Ints])

/-- `print_long`'s activation, its parameter `v` in the block `b`. -/
abbrev plAct (u : Nat) (b : BlockId) : Act := bindFrom (Act.start u plDecl plBody) ["v"] b

/-- The memory at `print_long`'s entry from the caller's `m`: one
`long` cell, at `m.next`, holding `v`. -/
abbrev plEntry (L : Linked) (u : Nat) (m : Mem) (v : Int) : Mem :=
  pushArgs (L.declTy u) m plBody.params.toList [.int v]

/-! ### What the proof assumes -/

/-- **What the proof of `print_long` assumes of the link and the
environment**: unit `u` defines `print_long`, whose block is `bp`;
`putchar` resolves to `bc`, with its contract, and some definition of
`putchar` agrees with the calls. That the blocks are live is
`PlBlocks`'s. -/
structure PlLink (L : Linked) (E : EnvSpec) (u bp bc : Nat) : Prop where
  target : L.target = Target.x86_64_linux
  defn : L.funDefIn u "print_long" = some (plDecl, plBody)
  compat : L.CompatTy u u (.function plDecl.type) (.function plFty)
  argCompat : L.CompatTy u u (.int .long) (.int .long)
  resolve : L.resolve u "print_long" = some bp
  resolvePc : L.resolve u "putchar" = some bc
  contract : E.contract "putchar" = Libc.putchar
  noret : ¬ ∃ d ∈ L.funDecls ⟨none, "putchar"⟩, d.2.noreturn = true
  d₀ : ∃ d, PutDef L E u pcFty d
  /-- Every contract's precondition holds (`Step.callPreUB` never applies). -/
  pre : E.PreTrue

/-- **The blocks `print_long` uses**, alive: its own and `putchar`'s. -/
def PlBlocks (u bp bc : Nat) (m : Mem) : Prop :=
  (∃ blk, m.blocks bp = some blk ∧ blk.alive = true ∧ blk.kind = .function (some u) "print_long") ∧
    ∃ blk, m.blocks bc = some blk ∧ blk.alive = true ∧ blk.kind = .function none "putchar"

theorem PlBlocks.keeps {u bp bc : Nat} {m m₂ : Mem} (h : PlBlocks u bp bc m) (hk : KeepsE m m₂)
    (hf : VerifiedCC.Logic.Mem.Fresh m) : PlBlocks u bp bc m₂ := by
  obtain ⟨⟨blk, hb, ha, hk'⟩, blk', hb', ha', hk''⟩ := h
  exact ⟨⟨blk, hk.blocks_of hf hb, ha, hk'⟩, blk', hk.blocks_of hf hb', ha', hk''⟩

/-! ### The specification -/

/-- **`print_long(n)` makes the calls of `putchar` for `decimal n`**
(module documentation): for the link and environment `L`, `E` with
`print_long`'s block `bp` and `putchar`'s `bc` in unit `u`, from
`print_long`'s entry for a call with the `long` argument
`0 ≤ n < 2 ^ 63` (`n` a `Nat`)
from the caller's memory `m` (sound, `MemOK`; with any definition of
`putchar` already fixed one the calls agree with, `ExtInv`; with the blocks
`PlBlocks`), with the traces of those calls in progress allowed (`P`)
and every state waiting in a call of `putchar` allowed (`W`), a
derivation of `Reach` to its return of no value, the continuation given
the activation this call returns in (of which it may use only
`a'.fn = plDecl`), the calls made (`Writes (decimal n)`,
each having returned as the contract allows) and `m` kept but for the
definitions (`KeepsE`, which sets the whole external-definition map
aside: no other external binding is promised kept), the memory sound and
`ExtInv`, from which the continuation goes on; the states waiting in a
call (where the environment may idle, or break its contract) are its
allowed waits. -/
def PrintSpec (L : Linked) (E : EnvSpec) (u bp bc : Nat) : Prop :=
  ∀ {P : List Event → Prop} {W Q : State × List Event → Prop}, (∀ c, PutW c → W c) →
    ∀ (n : Nat), n < 2 ^ 63 → ∀ (m : Mem) (log : List Event) (stk : List Frame),
      MemOK m → ExtInv L E u pcFty m → PlBlocks u bp bc m →
      (∀ p, WritesPre (decimal n) p → P (log ++ p)) →
      (∀ evs m₂ (a' : Act), Writes (decimal n) evs → a'.fn = plDecl → KeepsE m m₂ → MemOK m₂ →
        ExtInv L E u pcFty m₂ → Reach (openLTS L E) (fun c => P c.2) W Q (.ret .void .stop a' stk m₂, log ++ evs)) →
      Reach (openLTS L E) (fun c => P c.2) W Q
        (.stmt plBody.body (.endBlock (List.range' m.next 1) .stop) (plAct u m.next) stk (plEntry L u m n), log)

/-- **`print_long`'s specification at every link**: it holds of every
link and environment with `PlLink`, the quantified claim `printSpecOK`
(`Print.lean`) proves; `main`'s proof takes its specialization, a
`PrintSpec` at one link. -/
abbrev PrintSpecOK : Prop := ∀ {L : Linked} {E : EnvSpec} {u bp bc : Nat}, PlLink L E u bp bc → PrintSpec L E u bp bc

end TrackerTheorems.Cells
