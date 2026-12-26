/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Backend.X64.Mx.Lang

/-!
# `Mx` as a machine language: its terminators' edges and its copies

docs/design/AARCH64.md, R5-i. `Term.setEdges` replaces a `jmp`'s one
edge and a `br`'s two in place, and leaves a terminator unchanged for a
list of another length (a branch given one edge, or three, is not
changed by repeating or dropping edges); a return and a trap have no
edges to replace. A terminator is a jump only when it is a `jmp`
(`Term.jmpOf`), and the coalescing hint is only the 64-bit register
copy, not a narrower move or a move from memory or a constant.
-/

namespace VerifiedCC.Backend.X64.Mx.LangTests

open VerifiedCC.Backend.X64.Mx

def r (n : Nat) : VReg := ⟨n⟩
def e (l : Nat) (as : List VReg) : Edge := ⟨l, as⟩
def br₀ : Term := .br .b64 .e (r 1) (.reg (r 2)) (e 1 [r 3]) (e 2 [])

#guard br₀.setEdges [e 5 [], e 6 [r 4]] == .br .b64 .e (r 1) (.reg (r 2)) (e 5 []) (e 6 [r 4])
#guard br₀.setEdges [e 5 []] == br₀
#guard br₀.setEdges [e 5 [], e 6 [], e 7 []] == br₀
#guard (Term.jmp (e 1 [r 3])).setEdges [e 4 []] == .jmp (e 4 [])
#guard (Term.jmp (e 1 [r 3])).setEdges [] == .jmp (e 1 [r 3])
#guard (Term.jmp (e 1 [r 3])).setEdges [e 4 [], e 5 []] == .jmp (e 1 [r 3])
#guard (Term.ret none).setEdges [e 4 []] == .ret none
#guard Term.trap.setEdges [] == .trap
#guard (Term.ret (some (.b32, r 1))).setEdges [] == .ret (some (.b32, r 1))
#guard Term.trap.setEdges [e 4 []] == .trap
#guard br₀.opUses == [r 1, r 2]
#guard (br₀.setEdges [e 5 [], e 6 [r 4]]).uses == [r 1, r 2, r 4]

#guard (Term.jmp (e 1 [])).jmpOf == some (e 1 [])
#guard br₀.jmpOf == none
#guard (Term.ret none).jmpOf == none
#guard Term.trap.jmpOf == none

#guard (Instr.mov .b64 (r 1) (.reg (r 2))).copy == some (r 1, r 2)
#guard (Instr.mov .b32 (r 1) (.reg (r 2))).copy == none
#guard (Instr.mov .b64 (r 1) (.imm 5)).copy == none
#guard (Instr.mov .b64 (r 1) (.mem ⟨.reg (r 2), none, 0⟩)).copy == none
#guard (Instr.movx .zero .b32 (r 1) (.reg (r 2))).copy == none

end VerifiedCC.Backend.X64.Mx.LangTests
