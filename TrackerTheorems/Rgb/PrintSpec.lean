/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Rgb.Start
import TrackerTheorems.Rgb.Output
import TrackerTheorems.Rgb.BlendBody
import TrackerTheorems.Logic.PutcharCall
import TrackerTheorems.Logic.Keeps
import TrackerTheorems.Writes

/-!
# `print_rgb`'s specification, as `main`'s proof uses it

`print_rgb(v)` prints `#` and the six hexadecimal digits of the low 24
bits of `v`, each read from the table `hex`:

    static void print_rgb(unsigned v) {
      int i;
      putchar('#');
      for (i = 20; i >= 0; i -= 4)
        putchar(hex[(v >> i) & 15u]);
    }

This file states what `main`'s proof assumes of it (`PrintSpec`), not
its proof: from `print_rgb`'s entry for a call with an `unsigned`
argument `v` (its parameter bound by the generic integer frame,
`bindParams_args`: one cell at the caller's `m.next`, `prEntry`, in the
activation `prAct`), every execution makes the calls of `putchar` for
`rgbText v` (`Common.Writes`, each answered as the contract allows) and
returns no value, the caller's memory kept but for the definitions the
first external call binds (`KeepsE`), or the environment, in control
during a call of `putchar`, idles there for ever or breaks its
contract. It is stated in the open semantics (`Reach`), as Hanoi's
`pu_spec` is.

What the proof may assume: of the link, `PrLink` (unit `u` is the
program and defines `print_rgb`, whose block is `bp`; `putchar` resolves
to `bc`, with its contract; `hex` resolves to `bh`); of the entry
memory, `MemOK`, no definition of `putchar` fixed but one the calls may
fix (`ExtInv`), and the live blocks of `print_rgb` and `putchar`, and `hex`'s read-only
block holding `hexBytes`, the code units of `"0123456789abcdef"` and
its terminating null (`PrBlocks`).
-/

namespace TrackerTheorems.Rgb

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic TrackerTheorems.Run
  TrackerTheorems.Common LeanCFrontend LeanCFrontend.Ast

/-! ### The definition -/

/-- `print_rgb`'s declaration. -/
def prDecl : FunctionDecl := (program.functions.toList.find? (·.symbol == "print_rgb")).get!

/-- `print_rgb`'s body. -/
def prBody : FunctionBody := prDecl.body.get!

theorem prDecl_body : prDecl.body = some prBody := by rfl

/-- `void`. -/
abbrev tVoid : QualType := .mk .void {} none

/-- `print_rgb`'s type, `void (unsigned)`, with a prototype. -/
abbrev prFty : FunType := .mk tVoid [tU] false true

/-- `putchar`'s type, `int (int)`, with a prototype. -/
abbrev pcFty : FunType := .mk tI [tI] false true

theorem prDecl_type : prDecl.type = prFty := by rfl
theorem prDecl_variadic : prDecl.type.variadic = false := by rfl
theorem prBody_hasVolParam : hasVolParam prBody = false := by rfl
theorem prDecl_noreturn (L : Linked) : ¬ L.NoreturnFn prDecl := by
  intro h
  rcases h with h | ⟨h, -⟩ <;>
    simp [show prDecl.noreturn = false by rfl, show prDecl.linkage = .internal by rfl] at h

/-- `print_rgb`'s parameter `v`. -/
def prParam : Param := prBody.params[0]!

theorem prBody_params : prBody.params.toList = [prParam] := by rfl

theorem prBody_names : prBody.params.toList.map (·.var.name) = ["v"] := by rfl

theorem prBody_incoming : prBody.params.toList.map (·.incoming.ty.nonAtomic) = [.int .uint] := by rfl

/-- **`print_rgb`'s parameter is an `unsigned`**, of 4 bytes. -/
theorem prParam_int {L : Linked} (hT : L.target = Target.x86_64_linux) : IntParam L.target prParam 4 false := by
  rw [hT]; exact IntParam.x86 rfl rfl rfl (by simp [x86Ints])

/-- `print_rgb`'s activation, its parameter `v` in the block `b`. -/
abbrev prAct (u : Nat) (b : BlockId) : Act := bindFrom (Act.start u prDecl prBody) ["v"] b

/-- The memory at `print_rgb`'s entry from the caller's `m`: one
`unsigned` cell, at `m.next`, holding `v`. -/
abbrev prEntry (L : Linked) (u : Nat) (m : Mem) (v : Nat) : Mem :=
  pushArgs (L.declTy u) m prBody.params.toList [.int (v : Int)]

/-! ### What the proof assumes -/

/-- **What the proof of `print_rgb` assumes of the link and the
environment**: unit `u` is the program (so its declaration of `hex`,
which the read `hex[k]` consults for `volatile`, is the source's), and
defines `print_rgb`, whose block is `bp`; `putchar` resolves to `bc`,
with its contract, and some definition of `putchar` agrees with the
calls; `hex` resolves to `bh`. That the blocks are live is
`PrBlocks`'s. -/
structure PrLink (L : Linked) (E : EnvSpec) (u bp bc bh : Nat) : Prop where
  target : L.target = Target.x86_64_linux
  unit : L.units[u]? = some program
  defn : L.funDefIn u "print_rgb" = some (prDecl, prBody)
  compat : L.CompatTy u u (.function prDecl.type) (.function prFty)
  argCompat : L.CompatTy u u (.int .uint) (.int .uint)
  resolve : L.resolve u "print_rgb" = some bp
  resolvePc : L.resolve u "putchar" = some bc
  resolveHex : L.resolve u "hex" = some bh
  contract : E.contract "putchar" = Libc.putchar
  noret : ¬ ∃ d ∈ L.funDecls ⟨none, "putchar"⟩, d.2.noreturn = true
  d₀ : ∃ d, PutDef L E u pcFty d
  /-- Every contract's precondition holds (`Step.callPreUB` never applies). -/
  pre : E.PreTrue

/-- **`hex`'s block**: the unit's live object of 17 bytes (`const` by
its declared type), aligned to 16, with no volatile bytes, private,
holding `hexBytes` (as at startup, `init_hex`). -/
def HexBlock (bh : BlockId) (m : Mem) : Prop :=
  ∃ blk, m.blocks bh = some blk ∧ InitObj (staticDef "hex") 17 hexBytes blk ∧
    Mem.getBytes blk 0 17 = hexBytes ∧ blk.kind = .object true ∧ blk.align = 16 ∧ blk.shared = false

/-- **The blocks `print_rgb` uses**, alive: its own, `putchar`'s, and
`hex`'s. -/
def PrBlocks (u bp bc bh : Nat) (m : Mem) : Prop :=
  (∃ blk, m.blocks bp = some blk ∧ blk.alive = true ∧ blk.kind = .function (some u) "print_rgb") ∧
    (∃ blk, m.blocks bc = some blk ∧ blk.alive = true ∧ blk.kind = .function none "putchar") ∧ HexBlock bh m

theorem PrBlocks.keeps {u bp bc bh : Nat} {m m₂ : Mem} (h : PrBlocks u bp bc bh m) (hk : KeepsE m m₂)
    (hf : VerifiedCC.Logic.Mem.Fresh m) : PrBlocks u bp bc bh m₂ := by
  obtain ⟨⟨blk, hb, ha, hk'⟩, ⟨blk', hb', ha', hk''⟩, blk'', hb'', hrest⟩ := h
  exact ⟨⟨blk, hk.blocks_of hf hb, ha, hk'⟩, ⟨blk', hk.blocks_of hf hb', ha', hk''⟩,
    blk'', hk.blocks_of hf hb'', hrest⟩

/-! ### The specification -/

/-- **`print_rgb(v)` makes the calls of `putchar` for `rgbText v`**
(module documentation): for the link and environment `L`, `E` with
`print_rgb`'s block `bp`, `putchar`'s `bc` and `hex`'s `bh` in unit `u`,
from `print_rgb`'s entry for a call with an `unsigned` argument
`v < 2 ^ 32` from the caller's memory `m` (sound, `MemOK`; with no
definition of `putchar` fixed but one the calls may fix, `ExtInv`; with
the blocks `PrBlocks`), with the traces of those calls in progress
allowed (`P`) and every state waiting in a call of `putchar` allowed
(`W`), a derivation of `Reach` to its return of no value, in any
activation of `print_rgb` (`a'.fn = prDecl`), the calls made
(`Writes (rgbText v)`, each having returned as the contract allows) and
`m` kept but for the definitions an external call binds (`KeepsE`), the
memory sound and `ExtInv`, from which the continuation goes on; the
states waiting in a call (where the environment may idle, or break its
contract) are its allowed waits. -/
def PrintSpec (L : Linked) (E : EnvSpec) (u bp bc bh : Nat) : Prop :=
  ∀ {P : List Event → Prop} {W Q : State × List Event → Prop}, (∀ c, PutW c → W c) →
    ∀ (v : Nat), v < 2 ^ 32 → ∀ (m : Mem) (log : List Event) (stk : List Frame),
      MemOK m → ExtInv L E u pcFty m → PrBlocks u bp bc bh m →
      (∀ p, WritesPre (rgbText v) p → P (log ++ p)) →
      (∀ evs m₂ (a' : Act), Writes (rgbText v) evs → a'.fn = prDecl → KeepsE m m₂ → MemOK m₂ →
        ExtInv L E u pcFty m₂ → Reach (openLTS L E) (fun c => P c.2) W Q (.ret .void .stop a' stk m₂, log ++ evs)) →
      Reach (openLTS L E) (fun c => P c.2) W Q
        (.stmt prBody.body (.endBlock (List.range' m.next 1) .stop) (prAct u m.next) stk (prEntry L u m v), log)

/-- **The hypothesis `main`'s proof takes**: `print_rgb`'s specification
holds of every link and environment with `PrLink`. -/
abbrev PrintSpecOK : Prop := ∀ {L : Linked} {E : EnvSpec} {u bp bc bh : Nat}, PrLink L E u bp bc bh → PrintSpec L E u bp bc bh

end TrackerTheorems.Rgb
