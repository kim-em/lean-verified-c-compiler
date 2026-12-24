/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Select.OptSound

/-!
# The optional rules

docs/design/SSA.md 6.3, PR 6c. The rules the tiler tries before the
baseline (`Select.pick` at an expression, `Select.ipick` at a
straight-line instruction). It scans the whole list in order for the
rules that match and accept (`Select.candidates`,
`Select.icandidates`), then takes the largest, the first in list order
among equals, and the baseline if none matched. Each matches one instruction (the `ptrAdd`
rules and `set64`) or one expression tree (the swap rules), never across
instructions.

* `ptrAddImm`: `x := p + c * scale` with a literal constant offset `c`
  (an `Expr.const` operand of the IR `ptrAdd`, as lowering gives for a
  member's address and for `++`/`--` on a pointer; C's `p + k` puts `k`
  in a temporary first) is one 64-bit `Mx` `add` of the immediate
  `c * scale` (the baseline puts `c` in a register and multiplies by the
  scale: three instructions). Emission loads the immediate into a
  register (`SCtx.ldOp`), so the x86 code still moves it; what goes is
  the `imul` and the constant's own virtual registers.
* `ptrAddLea`: `x := p + n * scale` with a scale of 1, 2, 4 or 8 is one
  `lea` with `n` as the scaled index (the baseline: `imul` and `add`).
  Its side condition (`leaScale`) is the scale. A constant offset takes
  `ptrAddImm`, first in the list, of the same size.
* `binSwap`: `c op b` at an integer type, for a commutative `op` (`+`,
  `*`, `&`, `|`, `^`) and a literal constant `c` (`Expr.const`), is `b op c`, with `c` as the immediate (the baseline puts
  `c` in a register first).
* `cmpSwap`: the integer comparison `c op b` for a literal constant `c` is `b op' c`, with `op'` the
  mirrored comparison (`cmpMirror`) and `c` as the immediate.
* `set64` (docs/design/OPT.md, B1): `x := e` at a 32-bit integer type
  (either signedness), with `e`'s value in a register (a temporary, a
  same-width conversion of one, or a computed value), is one 64-bit
  `mov` of that register (`copy64Code`; the baseline: a 32-bit `mov`,
  which emission makes a zero-extension, `movl %eax, %eax`). When
  colouring gives `x` and the register one colour it is a self-move,
  which destruction drops. Its side condition (`setRegSide`) leaves to
  the baseline an `e` whose tile is an immediate (`regTiled`), which
  the baseline moves in one `Mx` instruction. Proved at 32 bits: the upper
  half is the source register's, and `x`'s value depends only on its
  register's low 32 bits (`Select.RegsOn`), though the machine may move
  all 64. `char` and `short` are left to the baseline (the scope of
  OPT.md's B1); emission extends 8- and 16-bit call arguments by their
  type at the call (`Frame.argExt`) in either case.

Their proofs are in `Proof/Select/OptSound.lean`; `Select.correct_with`
covers any list of rules at either compare-and-branch mode, so `select`
(`selectWith Rules.opt true`), the pipeline's selection at every level but
`-O0` (`selectFor`: `rulesFor` and `cmpBrFor`), is correct with these.

Owner: lane D.
-/

namespace VerifiedCC.Backend.X64.Rules

open VerifiedCC.IR VerifiedCC.Bridge VerifiedCC.Backend.X64.Mx Select

def ptrAddImmRule : Rule where
  name := "ptrAddImm"
  pat := .ptrAdd .reg (.const .b64 true)
  side := none
  code := ptrAddImmCode
  sound := ptrAddImm_sound
  code_ne_nil := fun _ _ _ _ _ => by simp [ptrAddImmCode]
  refs_ok := refs_none fun _ _ _ _ => ⟨rfl, rfl⟩
  scratch_ssa := ptrAddImmCode_ssa

def ptrAddLeaRule : Rule where
  name := "ptrAddLea"
  pat := .ptrAdd .reg .reg
  side := some leaScale
  code := ptrAddLeaCode
  sound := ptrAddLea_sound
  code_ne_nil := fun _ _ _ _ _ => by simp [ptrAddLeaCode]
  refs_ok := refs_none fun _ _ _ _ => ⟨rfl, rfl⟩
  scratch_ssa := ptrAddLeaCode_ssa

def binSwapRule (w : Bits) (s : Bool) (op : IntBin) (alu : Alu) (h : commAlu op = some alu) : Rule where
  name := "binSwap"
  pat := .bin w s op (.const w s) .reg
  side := none
  code := aluSwapCode alu w
  sound := aluSwap_sound w s op alu h
  code_ne_nil := fun h => nomatch h
  refs_ok := refs_shaped fun _ _ _ _ h => ⟨by simp [slotsOf, aluSwapCode, sx, Instr.slots, opnd_slots h],
    by simp [symsOf, aluSwapCode, sx, Instr.refSyms, opnd_refSyms h]⟩
  scratch_ssa := aluSwapCode_ssa w s op alu

def cmpSwapRule (w : Bits) (s : Bool) (op : Cmp) : Rule where
  name := "cmpSwap"
  pat := .cmp w s op (.const w s) .reg
  side := none
  code := cmpSwapCode w (cmpCond s (cmpMirror op))
  sound := cmpSwap_sound w s op
  code_ne_nil := fun h => nomatch h
  refs_ok := refs_shaped fun _ _ _ _ h => ⟨by simp [slotsOf, cmpSwapCode, sx, Instr.slots, opnd_slots h],
    by simp [symsOf, cmpSwapCode, sx, Instr.refSyms, opnd_refSyms h]⟩
  scratch_ssa := cmpSwapCode_ssa w s op _

def set64Rule (s : Bool) : Rule where
  name := "set64"
  pat := .set (.int .b32 s) .reg
  side := some setRegSide
  code := copy64Code
  sound := set64_sound s
  code_ne_nil := fun _ _ _ _ _ => by simp [copy64Code]
  refs_ok := refs_none fun _ _ _ _ => ⟨rfl, rfl⟩
  scratch_ssa := copy64Code_ssa s

/-- The commutative-operator rules at an integer type. -/
def binSwapRules (w : Bits) (s : Bool) : List Rule :=
  [binSwapRule w s .add .add rfl, binSwapRule w s .mul .imul rfl, binSwapRule w s .and .and rfl,
    binSwapRule w s .or .or rfl, binSwapRule w s .xor .xor rfl]

/-- The optional rules, in the order the tiler breaks ties in. -/
def opt : List Rule :=
  [ptrAddImmRule, ptrAddLeaRule] ++ ints.flatMap (fun p => binSwapRules p.1 p.2) ++
    ints.flatMap (fun p => Cmp.all.map (cmpSwapRule p.1 p.2)) ++
    [set64Rule false, set64Rule true]

end VerifiedCC.Backend.X64.Rules
