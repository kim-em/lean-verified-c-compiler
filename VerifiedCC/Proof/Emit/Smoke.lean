/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Emit.Tests

/-!
Writes the emission test unit's assembly (`<dir>/unit1.s`) and the
model's instruction offsets in `.text` (`<dir>/unit1.offsets`, one
hexadecimal offset per line), for `tests/emit/smoke.sh` (which runs `Smoke.run` from a generated `main`).
-/

namespace VerifiedCC.Proof.Emit.Smoke

open VerifiedCC.Proof.Emit.Tests VerifiedCC.Backend.X64

def offsets : List Nat :=
  match emitted1.sections.find? (·.kind == .text) with
  | none => []
  | some s =>
    let (_, acc) := s.dirs.foldl (fun (pos, acc) d =>
      match d.directive with
      | .instr _ => (pos + d.size, acc ++ [pos])
      | _ => (pos + d.size, acc)) (0, [])
    acc

def run (args : List String) : IO Unit := do
  let dir := args.headD "."
  IO.FS.writeFile s!"{dir}/unit1.s" emitted1.asm.print
  IO.FS.writeFile s!"{dir}/unit1.offsets"
    (String.join (offsets.map fun n => String.ofList (Nat.toDigits 16 n) ++ "\n"))

end VerifiedCC.Proof.Emit.Smoke
