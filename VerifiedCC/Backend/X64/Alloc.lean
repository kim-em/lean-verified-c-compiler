/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Backend.X64.Mx
import VerifiedCCSpec.Target.X64.Kraken

/-!
# Register assignment

Milestone-3 skeleton (`docs/design/COMPILER-ARCH.md`, *Register
assignment*). An assignment gives every virtual register of a function a
location. Emission is proved for every assignment satisfying
`Assignment.Valid`, so the allocator can be replaced without touching
emission's proof.

`Assignment.Valid a f`:
* distinct virtual registers of `f` have distinct locations (the
  allocator shares locations by renaming registers to colours first,
  `Backend/X64/Regalloc.lean`, so the assignment of the renamed function
  stays injective: docs/design/SSA.md, S5);
* a register location is one of the callee-saved registers `rbx`, `rbp`,
  `r12`–`r15` (`allocatable`): emission's sequences use the caller-saved
  registers as scratch and for the System V arguments and result, so none
  of those is ever assigned; the prologue saves, and every return
  restores, each callee-saved register the assignment uses.

`spillAll` gives every virtual register its own spill slot, and is valid
for every function (`spillAll_valid`); the tests use it. The compiler
places the colours with `place` (`Backend/X64/Place.lean`, valid for
every function: `place_valid`).

Owner: lane E.
-/

namespace VerifiedCC.Backend.X64

/-- A location: a general-purpose register the allocator may use, or a
spill slot of the frame (numbered; emission lays them out). -/
inductive Loc where
  | reg (r : Reg64)
  | spill (k : Nat)
  deriving DecidableEq, Repr

structure Assignment where
  loc : Mx.VReg → Loc

/-- The registers an assignment may use: the callee-saved ones. Every
other general-purpose register is emission's (scratch, arguments,
result, `rsp`). -/
def allocatable : List Reg64 := [.rbx, .rbp, .r12, .r13, .r14, .r15]

namespace Mx

/-- The virtual registers of an address. -/
def Addr.vregs (a : Addr) : List VReg :=
  (match a.base with | .reg r => [r] | _ => []) ++ (match a.index with | some (r, _) => [r] | none => [])

def Opnd.vregs : Opnd → List VReg
  | .reg r => [r]
  | .imm _ => []
  | .mem a => a.vregs

def Instr.vregs : Instr → List VReg
  | .mov _ d s | .movx _ _ d s => d :: s.vregs
  | .store _ a s => a.vregs ++ s.vregs
  | .lea d a => d :: a.vregs
  | .alu _ _ d a b | .shift _ _ d a b | .setcc _ _ d a b => d :: a :: b.vregs
  | .neg _ d a | .not _ d a => [d, a]
  | .div _ _ q r a b => q.toList ++ r.toList ++ [a, b]
  | .fbin _ _ d a b | .fsetcc _ _ d a b => [d, a, b]
  | .fneg _ d a | .fcvt _ _ d a | .itof _ _ _ d a | .ftoi _ _ _ d a | .ftest _ d a => [d, a]
  | .call _ args ret => args.map (·.reg) ++ (ret.bind (·.2.2)).toList
  | .callInd f args ret => f :: args.map (·.reg) ++ (ret.bind (·.2.2)).toList
  | .vload _ d a => d :: a.vregs
  | .vstore _ a s => a.vregs ++ s.vregs
  | .aload _ d a => d :: a.vregs
  | .astore _ _ a s | .alock _ _ a s => a.vregs ++ [s]
  | .axchg _ d a s | .axadd _ _ d a s | .aloop _ _ d a s => d :: a.vregs ++ [s]
  | .afence => []
  | .dynAlloc d mk n => [d, mk, n]
  | .alloca d n => [d, n]
  | .release mk => [mk]

def Edge.vregs (e : Edge) : List VReg := e.args

def Term.vregs : Term → List VReg
  | .jmp e => e.vregs
  | .br _ _ a b t f => a :: b.vregs ++ t.vregs ++ f.vregs
  | .ret v => (v.map (·.2)).toList
  | .trap => []

def Block.vregs (b : Block) : List VReg :=
  b.params ++ b.body.flatMap Instr.vregs ++ b.term.vregs

/-- Every virtual register a function mentions. -/
def Func.vregs (f : Func) : List VReg :=
  f.params.map (·.2) ++ f.blocks.flatMap (·.2.vregs)

end Mx

/-- An assignment emission's proof accepts for `f` (see the module
docstring). -/
structure Assignment.Valid (a : Assignment) (f : Mx.Func) : Prop where
  inj : ∀ v ∈ f.vregs, ∀ w ∈ f.vregs, a.loc v = a.loc w → v = w
  regs : ∀ v ∈ f.vregs, ∀ r, a.loc v = .reg r → r ∈ allocatable

/-- One spill slot per virtual register. -/
def spillAll (_f : Mx.Func) : Assignment := ⟨fun v => .spill v.id⟩

theorem spillAll_valid (f : Mx.Func) : (spillAll f).Valid f where
  inj v _ w _ h := by
    cases v; cases w
    simp only [spillAll, Loc.spill.injEq] at h
    rw [h]
  regs _ _ _ h := by simp [spillAll] at h

end VerifiedCC.Backend.X64
