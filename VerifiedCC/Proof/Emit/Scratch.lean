/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Emit.SeqMov

/-!
# No home is a scratch register

Emission's sequences use `rax`, `rcx`, `rdx`, `r10` and `r11` as scratch
and address the frame through `rsp`. A valid assignment puts every
virtual register of the function in an allocatable register (`rbx`,
`rbp`, `r12`–`r15`) or a spill slot, so no home of the function is one of
them: the `HomeOut`/`IndexOut`/`AddrOut`/`OpOut` hypotheses of the
sequence lemmas hold for every virtual register, address and operand of
the function, for any list of scratch registers.
-/

namespace VerifiedCC.Proof.Emit

open VerifiedCC.IR VerifiedCC.Target VerifiedCC.Target.X64 VerifiedCC.Backend.X64

/-- The registers emission's sequences use: the scratch registers and
`rsp`. -/
def scratch : List Reg64 := [.rax, .rcx, .rdx, .r10, .r11, .rsp]

/-- The scratch registers proper (not `rsp`): what a sequence may write
before it reads a home. -/
def scratchRegs : List Reg64 := [.rax, .rcx, .rdx, .r10, .r11]

theorem mem_scratch_of_regs {r : Reg64} (h : r ∈ scratchRegs) : r ∈ scratch := by
  simp only [scratchRegs, scratch, List.mem_cons, List.not_mem_nil, or_false] at h ⊢
  rcases h with rfl | rfl | rfl | rfl | rfl <;> simp

theorem rsp_not_mem {rs : List Reg64} (hrs : ∀ r ∈ rs, r ∈ scratchRegs) : Reg64.rsp ∉ rs :=
  fun hm => by have := hrs _ hm; simp [scratchRegs] at this

theorem allocatable_not_scratch {r : Reg64} (h : r ∈ allocatable) : r ∉ scratch := by
  simp only [allocatable, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [scratch]

/-- The homes of the virtual registers `vs` are no scratch register. -/
def HomesSafe (a : Assignment) (vs : List Mx.VReg) : Prop :=
  ∀ v ∈ vs, ∀ r, a.loc v = .reg r → r ∉ scratch

/-- **The allocator invariant**: a valid assignment of `f` puts no
virtual register of `f` in a scratch register or `rsp`. -/
theorem Assignment.Valid.homesSafe {a : Assignment} {f : Mx.Func} (h : a.Valid f) :
    HomesSafe a f.vregs :=
  fun v hv r hr => allocatable_not_scratch (h.regs v hv r hr)

theorem HomesSafe.mono {a : Assignment} {vs ws : List Mx.VReg} (h : HomesSafe a vs)
    (hs : ∀ v ∈ ws, v ∈ vs) : HomesSafe a ws :=
  fun v hv => h v (hs v hv)

theorem HomesSafe.homeOut {c : FCtx} {vs : List Mx.VReg} (h : HomesSafe c.a vs) {v : Mx.VReg}
    (hv : v ∈ vs) {rs : List Reg64} (hrs : ∀ r ∈ rs, r ∈ scratchRegs) : HomeOut c v rs := by
  unfold HomeOut
  split
  · next S hS => exact fun hm => h v hv S hS (mem_scratch_of_regs (hrs S hm))
  · exact rsp_not_mem hrs

theorem HomesSafe.indexOut {c : SCtx} {vs : List Mx.VReg} (h : HomesSafe c.a vs)
    {ix : Option (Mx.VReg × Mx.Scale)} (hv : ∀ p ∈ ix, p.1 ∈ vs) {rs : List Reg64}
    (hrs : ∀ r ∈ rs, r ∈ scratchRegs) : IndexOut c ix rs := by
  cases ix with
  | none => trivial
  | some p =>
    obtain ⟨v, s⟩ := p
    exact h.homeOut (c := c.toFCtx) (hv _ rfl) hrs

theorem HomesSafe.addrOut {c : SCtx} {vs : List Mx.VReg} (h : HomesSafe c.a vs)
    {a : Mx.Addr} (hv : ∀ v ∈ a.vregs, v ∈ vs) {rs : List Reg64}
    (hrs : ∀ r ∈ rs, r ∈ scratchRegs) : AddrOut c a rs := by
  obtain ⟨base, index, disp⟩ := a
  refine ⟨?_, h.indexOut (fun p hp => hv _ ?_) hrs⟩
  · cases base with
    | reg v => exact h.homeOut (c := c.toFCtx) (hv v (by simp [Mx.Addr.vregs])) hrs
    | slot _ | regSave | inArgs => exact rsp_not_mem hrs
    | sym _ => trivial
  · cases index with
    | none => cases hp
    | some q => cases hp; cases base <;> simp [Mx.Addr.vregs]

theorem HomesSafe.opOut {c : SCtx} {vs : List Mx.VReg} (h : HomesSafe c.a vs)
    {o : Mx.Opnd} (hv : ∀ v ∈ o.vregs, v ∈ vs) {rs : List Reg64}
    (hrs : ∀ r ∈ rs, r ∈ scratchRegs) : OpOut c o rs := by
  cases o with
  | reg v => exact h.homeOut (c := c.toFCtx) (hv v (by simp [Mx.Opnd.vregs])) hrs
  | imm _ => trivial
  | mem a => exact h.addrOut (fun v hm => hv v (by simpa [Mx.Opnd.vregs] using hm)) hrs

end VerifiedCC.Proof.Emit
