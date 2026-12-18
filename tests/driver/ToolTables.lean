/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import Driver.ToolArgs

/-! Print the assembler and linker tables of `Driver/ToolArgs.lean`, one
entry per line (`TOOL NAME ARITY WRITES FORWARD`; an option writes a
file when it sets a destination, `Spec.slot`), for
`tests/driver/tooltables.sh`, which runs each through gcc. Run with
`lake env lean --run tests/driver/ToolTables.lean`. -/

open Driver

def arityName : Arity → String
  | .flag => "flag" | .sep => "sep" | .sepOrJoined => "sepOrJoined" | .joined => "joined"
  | .eq => "eq" | .sepOrEq => "sepOrEq" | .flagOrEq => "flagOrEq"

def main : IO Unit := do
  for (tool, t) in [("as", asTable), ("ld", ldTable)] do
    for s in t do
      IO.println s!"{tool} {s.name} {arityName s.arity} {!s.slot.isEmpty} {s.forward}"
