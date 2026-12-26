/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Backend.X64.Alloc

/-!
# What the instructions and terminators of `Mx` read and write

docs/design/SSA.md, sections 5.2 and 7: what each instruction reads
(`Instr.uses`) and writes (`Instr.defs`), what each terminator may read
(`Term.uses`: its operands and the arguments of all its edges, though a
branch reads only the edge it takes, so that liveness, which does not
know which, keeps them all), and the register copies the allocator may
coalesce (`copy`). Liveness (`Mx/Live.lean`) and the
machine-language instance (`Mx/Lang.lean`) read them.

Every write in `Mx` defines all 64 bits of its destination (`Regs.setW`
zero-extends, `movx` and `lea` write all of them, `setcc` writes a 32-bit
result zero-extended), so a definition kills its register: there is no
partial-register liveness.
-/

namespace VerifiedCC.Backend.X64.Mx

open VerifiedCC.IR

/-- The registers an instruction reads. -/
def Instr.uses : Instr → List VReg
  | .mov _ _ s | .movx _ _ _ s => s.vregs
  | .store _ a s => a.vregs ++ s.vregs
  | .lea _ a => a.vregs
  | .alu _ _ _ a b | .shift _ _ _ a b | .setcc _ _ _ a b => a :: b.vregs
  | .neg _ _ a | .not _ _ a => [a]
  | .div _ _ _ _ a b => [a, b]
  | .fbin _ _ _ a b | .fsetcc _ _ _ a b => [a, b]
  | .fneg _ _ a | .fcvt _ _ _ a | .itof _ _ _ _ a | .ftoi _ _ _ _ a | .ftest _ _ a => [a]
  | .call _ args _ => args.map (·.reg)
  | .callInd f args _ => f :: args.map (·.reg)
  | .vload _ _ a => a.vregs
  | .vstore _ a s => a.vregs ++ s.vregs
  | .aload _ _ a => a.vregs
  | .astore _ _ a s | .axchg _ _ a s | .axadd _ _ _ a s | .alock _ _ a s | .aloop _ _ _ a s => a.vregs ++ [s]
  | .afence => []
  | .dynAlloc _ _ n | .alloca _ n => [n]
  | .release mk => [mk]

/-- The registers an instruction writes. -/
def Instr.defs : Instr → List VReg
  | .mov _ d _ | .movx _ _ d _ | .lea d _ | .alu _ _ d _ _ | .neg _ d _ | .not _ d _
  | .shift _ _ d _ _ | .setcc _ _ d _ _ => [d]
  | .fbin _ _ d _ _ | .fneg _ d _ | .fcvt _ _ d _ | .itof _ _ _ d _ | .ftoi _ _ _ d _
  | .fsetcc _ _ d _ _ | .ftest _ d _ => [d]
  | .store .. => []
  | .div _ _ q r _ _ => q.toList ++ r.toList
  | .call _ _ ret | .callInd _ _ ret => (ret.bind (·.2.2)).toList
  | .vload _ d _ => [d]
  | .vstore .. => []
  | .aload _ d _ | .axchg _ d _ _ | .axadd _ _ d _ _ | .aloop _ _ d _ _ => [d]
  | .astore .. | .alock .. | .afence => []
  | .dynAlloc d mk _ => [mk, d]
  | .alloca d _ => [d]
  | .release _ => []

/-- A full-width register copy `d := s`: afterwards `d` and `s` hold the
same value, so they need not differ (Chaitin's copy rule). -/
def Instr.copy : Instr → Option (VReg × VReg)
  | .mov .b64 d (.reg s) => some (d, s)
  | _ => none

/-- The registers a terminator may read: its operands and the
arguments of each of its edges (a branch reads only those of the edge
it takes). -/
def Term.uses : Term → List VReg
  | .jmp e => e.args
  | .br _ _ a b t f => a :: b.vregs ++ t.args ++ f.args
  | .ret v => (v.map (·.2)).toList
  | .trap => []

/-- Registers hash by identifier (for the solver's and `dedup`'s hash sets). -/
instance : Hashable VReg := ⟨fun v => hash v.id⟩

end VerifiedCC.Backend.X64.Mx
