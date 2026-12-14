/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import Kraken.X64.PrintIntel
import VerifiedCC.Backend.X64.Frame

/-! Unit tests of the integer slice's narrow ABI (issue #48) and of
`_Bool` (milestone 4). Each theorem is the named test of a mutation of
`scripts/mutation_check.py` (docs/design/MUTATIONS.md). This module
imports no proof, so that a mutant the proofs would also reject is still
killed by its named test. -/

namespace VerifiedCC.BoolTests

open VerifiedCC.Backend.X64

open Lean Elab Tactic in
def expectEq {α : Type} [BEq α] [Repr α] (a b : α) : TacticM Unit :=
  unless a == b do throwError m!"got {repr a}, want {repr b}"

/-- The code extending an outgoing argument of width `w` and signedness
`s` in `R` (`argExt`), printed. -/
def extOf (w : IR.Bits) (s : Bool) (R : Reg64) : List String :=
  (argExt ⟨w, s, default⟩ R).map toString

/-- Narrow call arguments are extended to 32 bits by their type (sign for
a signed type, zero for an unsigned one), as GCC and Clang callees may
expect (docs/PROFILE.md, *Integers*; tests/abi/narrow/ext.S checks it
against foreign callees); 32- and 64-bit arguments are passed as they
are. -/
theorem arg_ext_32 : True := by
  run_tac expectEq (extOf .b8 true .rdi) ["movsx edi, dil"]
  run_tac expectEq (extOf .b8 false .rsi) ["movzx esi, sil"]
  run_tac expectEq (extOf .b16 true .rdx) ["movsx edx, dx"]
  run_tac expectEq (extOf .b16 false .rcx) ["movzx ecx, cx"]
  run_tac expectEq (extOf .b32 true .r8) []
  run_tac expectEq (extOf .b64 false .r9) []
  trivial

end VerifiedCC.BoolTests
