/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Emit.Tests
import VerifiedCC.Backend.X64.Prepare

/-!
Writes the emission test unit's assembly (`<dir>/unit1.s`) and the
model's instruction offsets in `.text` (`<dir>/unit1.offsets`, one
hexadecimal offset per line), for `tests/emit/smoke.sh` (which runs `Smoke.run` from a generated `main`);
and the same for the unit after register allocation and SSA destruction
(`unit1a.s`, `unit1a.offsets`: `prepare unit1`, as `compileUnit` emits
it, in which registers whose lives do not overlap share a colour and so
a spill slot), which the smoke test
runs against the same expected output.
-/

namespace VerifiedCC.Proof.Emit.Smoke

open VerifiedCC.Proof.Emit.Tests VerifiedCC.Backend.X64

/-- `unit1` after register allocation and SSA destruction. -/
def emitted1a := emitUnit opts1 (prepare unit1) spillAll

/-- The allocation shares registers in `unit1` (so the run exercises
shared spill slots), and the allocated, destructed unit passes `Mx.Unit.check`. -/
def regCount (f : Mx.Func) : Nat := (f.vregs.map (·.id)).eraseDups.length

#guard (prepare unit1).check
-- The public emitter (its assembly checker and `unitChecks`) accepts it.
#guard (emit opts1 (prepare unit1) spillAll).toOption.isSome
#guard ((prepare unit1).funcs.map regCount).sum < (unit1.funcs.map regCount).sum

def offsetsOf (e : Emitted) : List Nat :=
  match e.sections.find? (·.kind == .text) with
  | none => []
  | some s =>
    let (_, acc) := s.dirs.foldl (fun (pos, acc) d =>
      match d.directive with
      | .instr _ => (pos + d.size, acc ++ [pos])
      | _ => (pos + d.size, acc)) (0, [])
    acc

def offsets : List Nat := offsetsOf emitted1

def run (args : List String) : IO Unit := do
  let dir := args.headD "."
  IO.FS.writeFile s!"{dir}/unit1.s" emitted1.asm.print
  IO.FS.writeFile s!"{dir}/unit1.offsets"
    (String.join (offsets.map fun n => String.ofList (Nat.toDigits 16 n) ++ "\n"))
  IO.FS.writeFile s!"{dir}/unit1a.s" emitted1a.asm.print
  IO.FS.writeFile s!"{dir}/unit1a.offsets"
    (String.join ((offsetsOf emitted1a).map fun n => String.ofList (Nat.toDigits 16 n) ++ "\n"))

end VerifiedCC.Proof.Emit.Smoke
