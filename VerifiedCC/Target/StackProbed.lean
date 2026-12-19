/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.Target.X64.Machine
import VerifiedCCSpec.Target.X64.Open

/-!
# Probed stack growth: a sufficient criterion (milestone 11, S1a)

PLAN.md, *Hardening options*: under `-fstack-clash-protection` "the
probes provably never skip the guard page the stack premise assumes".
The stack premise has two parts (docs/TRUST.md, *The finite stack*):
`Open.Boundary.guard` says the guard below the stack, `[guardLo,
stackLo)`, is at least `Open.guardMin` (4096) bytes wide, and
`X64.Loaded.guard` says it is unmapped in the loaded image.

`StackProbed ds` is a syntactic criterion over the directives `ds` of a
code section (docs/design/HARDENING.md, section 3): the only
instructions in it that may write `%rsp` are

* a **probed step**: `sub rsp, k` (64-bit operation and address sizes, an
  immediate `k` with `0 ≤ k ≤ guardMin`), immediately followed, as the
  next directive (so with no label or other directive between), by the
  probe `cmp [rsp], imm`, whose only data-memory access is a read at
  `%rsp`;
* `add rsp, k` with an immediate `k ≥ 0`, which only raises `%rsp`: from
  an incoming `%rsp ≤ top ≤ 2^47` (the loaded stack's top), a
  nonnegative `Int64` immediate cannot wrap, though the result may
  exceed `top`;
* a direct `call` or a `call` through a register, and `ret`, at the
  64-bit sizes.

None may carry a `lock` prefix (or, for `call`, `notrack`). "The 64-bit
sizes" are the address size and, for `sub`, `add`, `call` and `ret`, the
operation size; the probe may have any operand width (emission's reads a
byte).

It is not trusted: the guarantee itself is a statement over the
target semantics (`Open.StackFrontier`, `VerifiedCCSpec/Target/X64/StackFrontier.lean`,
and its statement about the compiler, `Main.StackFrontierStatement`).
`Proof/Emit/RegWrites.lean` (S1b1) proves that the register classifier
`Instr.regWrites` agrees with Kraken's semantics, and
`Proof/Emit/StackFrontier.lean` (S1b2) that this criterion implies the
guarantee (`frontier_of_probed`).
`Proof/Emit/StackClash.lean` proves it of every code section `emit`
produces from a placement that keeps values out of `%rsp`
(`emit_stackProbed`), and so of every code section of every object
`compileObj` produces (`compileObj_stackProbed`, through `place`).

`Instr.regWrites` lists every constructor of Kraken's `Operation` and
`AvxOperation`, so that a new Kraken operation must be classified here.
-/

namespace VerifiedCC.Target.X64

open VerifiedCC.Target.Open (guardMin)

/-- The 64-bit register a register operand is part of (`%ah`–`%dh` are
parts of `%rax`–`%rdx`). -/
def Reg.reg64 {w : Width} : Reg w → Reg64
  | .low r _ => r
  | .ah => .rax | .bh => .rbx | .ch => .rcx | .dh => .rdx

/-- The register an operand writes, if it is a register. -/
def RegOrMem.regDst {w : Width} : RegOrMem w → List Reg64
  | .reg r => [(Reg.reg64 r)]
  | .mem _ => []

/-- The general-purpose registers an operation may write: its register
destination, and the registers it writes implicitly (Kraken's
`Operation.interp`). -/
def Operation.regWrites {w : Width} : Operation w → List Reg64
  | .mov d _ | .movsx d _ | .movzx d _ | .setcc _ d => RegOrMem.regDst d
  | .push _ => [.rsp]
  | .pop d => .rsp :: RegOrMem.regDst d
  | .leave => [.rsp, .rbp]
  | .cmovcc _ r _ | .lea r _ | .adcx r _ | .adox r _ | .bswap r
  | .tzcnt r _ | .lzcnt r _ | .bsf r _ | .bsr r _ | .popcnt r _
  | .rorx r _ _ | .shlx r _ _ | .shrx r _ _ | .sarx r _ _ => [(Reg.reg64 r)]
  | .cbw => [.rax]
  | .cwd => [.rdx]
  | .movs rep => if rep then [.rsi, .rdi, .rcx] else [.rsi, .rdi]
  | .stos rep => if rep then [.rdi, .rcx] else [.rdi]
  | .add d _ | .adc d _ | .sub d _ | .sbb d _ | .and d _ | .or d _ | .xor d _
  | .inc d | .dec d | .neg d | .not d
  | .shl d _ | .shr d _ | .sar d _ | .rol d _ | .ror d _ | .rcl d _ | .rcr d _
  | .shld d _ _ | .shrd d _ _ | .bts d _ | .btr d _ | .btc d _ => RegOrMem.regDst d
  | .cmp _ _ | .test _ _ | .bt _ _ => []
  | .mul _ | .imul1 _ | .div _ | .idiv _ => if w = .W8 then [.rax] else [.rax, .rdx]
  | .mulx hi lo _ => [(Reg.reg64 hi), (Reg.reg64 lo)]
  | .imul d s _ => match d with | some d => RegOrMem.regDst d | none => RegOrMem.regDst s
  | .xchg d s | .xadd d s => (Reg.reg64 s) :: RegOrMem.regDst d
  | .cmpxchg d _ => .rax :: RegOrMem.regDst d
  | .cmpxchg16b _ => [.rax, .rdx]
  | .cld | .std | .jcc _ _ | .jrcxz _ | .jmp _ _ | .ud2 | .hlt | .endbr64
  | .nop _ | .nopalign _ _ | .prefetch _ _ | .mfence => []
  | .call _ _ | .ret => [.rsp]

/-- The general-purpose registers an AVX operation may write: only the
moves out of a vector register to a general-purpose one and the
truncating conversions to an integer write one; the others write vector
registers, memory and (the comparisons) the status flags. -/
def AvxOperation.regWrites {w : AvxWidth} : AvxOperation w → List Reg64
  | .movOut _ d _ | .vmovOut _ d _ => RegOrMem.regDst d
  | .cvttss2si _ r _ | .cvttsd2si _ r _ => [(Reg.reg64 r)]
  | .movups .. | .vmovups .. | .movaps .. | .vmovaps .. | .movapd .. | .vmovdqa .. | .subps ..
  | .addps .. | .andps .. | .andpd .. | .andnps .. | .andnpd .. | .orps .. | .orpd ..
  | .xorps .. | .xorpd .. | .movdqu .. | .movdqa .. | .paddd .. | .pand .. | .pandn ..
  | .por .. | .pxor .. | .pshufb .. | .pshufd .. | .palignr .. | .pblendw .. | .movIn ..
  | .movq .. | .movss .. | .movsd .. | .addss .. | .addsd .. | .subss .. | .subsd ..
  | .mulss .. | .mulsd .. | .divss .. | .divsd .. | .sqrtss .. | .sqrtsd .. | .minss ..
  | .minsd .. | .maxss .. | .maxsd .. | .cvtss2sd .. | .cvtsd2ss .. | .ucomiss .. | .ucomisd ..
  | .comiss .. | .comisd .. | .cvtsi2ss .. | .cvtsi2sd .. | .vmovdqu .. | .vmovIn ..
  | .vmovq .. | .vzeroupper .. | .sha256rnds2 .. | .sha256msg1 .. | .sha256msg2 ..
  | .vmovdqu32 .. | .vmovdqa32 .. | .vpaddd .. | .vprord .. | .vpsrld .. | .vpternlogd ..
  | .vpshufb .. | .vshufps .. | .vpermi2q .. | .vpermi2d .. | .vinserti64x4 ..
  | .vfmadd132ss .. | .vfmadd132sd .. | .vfmadd213ss .. | .vfmadd213sd ..
  | .vfmadd231ss .. | .vfmadd231sd .. | .vfmsub132ss .. | .vfmsub132sd ..
  | .vfmsub213ss .. | .vfmsub213sd .. | .vfmsub231ss .. | .vfmsub231sd ..
  | .vfnmadd132ss .. | .vfnmadd132sd .. | .vfnmadd213ss .. | .vfnmadd213sd ..
  | .vfnmadd231ss .. | .vfnmadd231sd .. | .vfnmsub132ss .. | .vfnmsub132sd ..
  | .vfnmsub213ss .. | .vfnmsub213sd .. | .vfnmsub231ss .. | .vfnmsub231sd .. => []

/-- The general-purpose registers an instruction may write. -/
def Instr.regWrites : Instr → List Reg64
  | .regular _ _ op _ => Operation.regWrites op
  | .avx _ _ op => AvxOperation.regWrites op

/-- The top of the stack, `[rsp]`: base `%rsp`, no index, displacement 0,
no segment. -/
def rspTop : AddrExpr := { base := some (.reg .rsp), idx := none, disp := .int64 0 }

/-- A step that grows the stack: `sub rsp, k` at the 64-bit operation
and address sizes, without a `lock` prefix, with an immediate
`0 ≤ k ≤ guardMin`. -/
def GrowStep : Instr → Prop
  | .regular .W64 .W64 (.sub (.reg (.low .rsp .W64)) (.imm (.int64 k))) false =>
      0 ≤ k.toInt ∧ k.toInt ≤ guardMin
  | _ => False

/-- A probe: `cmp [rsp], imm` at the 64-bit address size, of any operand
width, without a `lock` prefix. Its only memory access is a read at
`%rsp` itself, it writes no general-purpose register, and once fetched
from the placed, runnable image it cannot fault before that access, so
when the step before it left `%rsp` in the guard it faults on the guard
(S1b2). This exact form is the one the criterion selects (it is the one
emission uses); other instructions, such as a load of `[rsp]`, would
also do, but are not admitted. -/
def Probe : Instr → Prop
  | .regular .W64 _ (.cmp (.mem a) (.imm _)) false => a = rspTop
  | _ => False

/-- An instruction that writes `%rsp` without growing the stack past an
access: `add rsp, k` with an immediate `k ≥ 0` at the 64-bit sizes (which
only raises `%rsp`: from an incoming `%rsp ≤ top ≤ 2^47` it cannot wrap,
though the result may exceed `top`), and
a direct `call` or a `call` through a register, and `ret`, at the 64-bit
sizes, none with a `lock` or `notrack` prefix. Such a `call` makes no
data-memory access before it pushes its return address at `%rsp - 8`, so that
push is the access that faults on the guard if it reaches it (S1b2); a
`call` through memory could fault on its operand first and is excluded. -/
def RspSafe : Instr → Prop
  | .regular .W64 .W64 (.add (.reg (.low .rsp .W64)) (.imm (.int64 k))) false => 0 ≤ k.toInt
  | .regular .W64 .W64 (.call (.rel _) false) false => True
  | .regular .W64 .W64 (.call (.reg _) false) false => True
  | .regular .W64 .W64 .ret false => True
  | _ => False

/-- **Probed stack growth** of the directives of a code section: every
instruction that may write `%rsp` (`Instr.regWrites`) is `RspSafe`, or a
`GrowStep` whose next directive is a `Probe`. -/
def StackProbed (ds : List Directive) : Prop :=
  ∀ (n : Nat) (i : Instr), ds[n]? = some (.instr i) → Reg64.rsp ∈ Instr.regWrites i →
    RspSafe i ∨ (GrowStep i ∧ ∃ p, ds[n + 1]? = some (.instr p) ∧ Probe p)


/-- Membership of a register (`Reg64` derives `BEq` without `LawfulBEq`). -/
instance Reg64.decMem (r : Reg64) (l : List Reg64) : Decidable (r ∈ l) :=
  decidable_of_iff (∃ x ∈ l, x = r) (by simp)

instance : DecidablePred GrowStep := fun i => by unfold GrowStep; split <;> infer_instance

instance : DecidablePred RspSafe := fun i => by unfold RspSafe; split <;> infer_instance

instance : DecidablePred Probe := fun i => by unfold Probe; split <;> infer_instance

end VerifiedCC.Target.X64
