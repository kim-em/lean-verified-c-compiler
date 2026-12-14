/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.IR.Cfg.Sem
import VerifiedCC.IR.Instr.Sem

/-!
# The semantics of `Cfg` over block memory, at the shared instruction rules

`Cfg.ltsWith` (`IR/Cfg/Sem.lean`; a state and the trace so far) at lane A's instruction rules
(`IR.instrSem`, `IR/Instr/Sem.lean`), which `Lc`'s semantics uses too:
the semantics that linearisation (`Linearise.correct`) and the memory
bridge are stated against (docs/design/COMPILER-ARCH.md, *Linearisation*).

Owner: lane B.
-/

namespace VerifiedCC.IR.Cfg

/-- **The open semantics of `Cfg` units over block memory**, in an
environment specified by `E`. -/
def lts (gs : List Unit) (E : C.EnvSpec) : Sem.LTS (State × List C.Event) C.Event := ltsWith instrSem gs E

end VerifiedCC.IR.Cfg
