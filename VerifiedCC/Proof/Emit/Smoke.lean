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
(`unit1a.s`, `unit1a.offsets`: `prepare unit1` placed by `place`, as
`compileUnit` emits it: registers whose lives do not overlap share a
colour, the six heaviest colours of each function are in callee-saved
registers and the rest in spill slots, so the run exercises both kinds
of home), which the smoke test runs against the same expected output;
the original unit placed by `place` without allocation or destruction
(`unit1p.s`, `unit1p.offsets`: edges that carry arguments between
register homes), run against it too; and the unit with explicit register assignments (`regs.s`,
`regs.offsets`: `Tests.regsUnit` under `Tests.regsAl`), which it runs
from a foreign caller.
-/

namespace VerifiedCC.Proof.Emit.Smoke

open VerifiedCC.Proof.Emit.Tests VerifiedCC.Backend.X64

/-- `unit1` after register allocation and SSA destruction, placed. -/
def emitted1a := emitUnit opts1 (prepare unit1) place

/-- `unit1` itself placed by `place` (no allocation, no destruction), so
its edges still carry arguments, now between register homes. -/
def emitted1p := emitUnit opts1 unit1 place

#guard (emit opts1 unit1 place).toOption.isSome
-- Some edge argument of `unit1` has a register home under `place`.
#guard unit1.funcs.any fun f => f.blocks.any fun lb => lb.2.term.edges.any fun e =>
  e.args.any fun r => match (place f).loc r with | .reg _ => true | .spill _ => false

/-- The allocation shares registers in `unit1` (so the run exercises
shared homes), and the allocated, destructed unit passes `Mx.Unit.check`. -/
def regCount (f : Mx.Func) : Nat := (f.vregs.map (·.id)).eraseDups.length

#guard (prepare unit1).check
-- Allocation and destruction keep `volx`'s volatile accesses, in order,
-- of their widths (emission's code for one equals a `mov`'s or a
-- `store`'s, so the run alone would not show their loss).
def volShape : Mx.Instr → Option (Bool × IR.Bits)
  | .vload w _ _ => some (false, w)
  | .vstore w _ _ => some (true, w)
  | _ => none
def volShapes (u : Mx.Unit) : List (Bool × IR.Bits) :=
  (u.funcs.find? (·.name == volx.name)).toList.flatMap fun f =>
    f.blocks.flatMap fun lb => lb.2.body.filterMap volShape
#guard volShapes (prepare unit1) == [(false, .b16), (true, .b8), (false, .b64), (true, .b16), (false, .b32)]
#guard volShapes (prepare unit1) == volShapes unit1
-- The public emitter (its assembly checker and `unitChecks`) accepts it.
#guard (emit opts1 (prepare unit1) place).toOption.isSome
#guard ((prepare unit1).funcs.map regCount).sum < (unit1.funcs.map regCount).sum
-- Under `place` the allocated unit has homes of both kinds.
#guard (prepare unit1).funcs.any fun f => f.vregs.any fun r =>
  match (place f).loc r with | .reg _ => true | .spill _ => false
#guard (prepare unit1).funcs.any fun f => f.vregs.any fun r =>
  match (place f).loc r with | .reg _ => false | .spill _ => true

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
  IO.FS.writeFile s!"{dir}/unit1p.s" emitted1p.asm.print
  IO.FS.writeFile s!"{dir}/unit1p.offsets"
    (String.join ((offsetsOf emitted1p).map fun n => String.ofList (Nat.toDigits 16 n) ++ "\n"))
  IO.FS.writeFile s!"{dir}/regs.s" emittedRegs.asm.print
  IO.FS.writeFile s!"{dir}/regs.offsets"
    (String.join ((offsetsOf emittedRegs).map fun n => String.ofList (Nat.toDigits 16 n) ++ "\n"))

end VerifiedCC.Proof.Emit.Smoke
