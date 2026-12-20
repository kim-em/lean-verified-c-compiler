/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Emit.FrameGolden

/-!
# An unprotected frame is byte-identical to today's (milestone 11, P2a)

Each `#guard` compares a unit's printed assembly with a golden copy
taken from `main` before the canary slot existed (at 93eff4f7): a
change to an unprotected function's frame that shows in the printed
instructions or directives (its size, the offsets the code addresses,
the prologue or epilogue) fails the comparison. The goldens are the
printer's output, verbatim. The flat semantics' projection of the frame
(`frameOf`, the unprotected frame's size and slot offsets) is not
printed, so it is checked directly, on `slotsFn`.

A protected frame can differ (`slotsFn`'s slots and `regsOuter`'s saves
move below the canary; `bigFn`'s padding absorbs it), so emission built
on it can print differently; its layout is checked at the end.
-/

namespace VerifiedCC.Proof.Emit.FrameGoldenTests

open VerifiedCC.IR VerifiedCC.Compile VerifiedCC.Backend.X64 VerifiedCC.Proof.Emit.Tests
  VerifiedCC.Proof.Emit.FrameGolden

/-- The golden of the emission tests' `unit1` (`spillAll`): slots, a call of an internal function, calls out.
`volx` (volatile accesses) and its datum `vcount` were added after the golden was taken: the other lines are unchanged.
Each of `volx`'s accesses has its label (`volLabel`) just before its access instruction. -/
def golden_unit1 : String := r#"	.globl add3
	.type add3, @function
	.type u1.twice, @function
	.globl sumto
	.type sumto, @function
	.globl ops
	.type ops, @function
	.globl volx
	.type volx, @function
	.type u1.counter, @object
	.globl table
	.type table, @object
	.globl zeros
	.type zeros, @object
	.type u1.vcount, @object
	.globl ext_check
	.globl ext_small
	.section .text,"ax",@progbits
__vcc_text.Lvu1:
add3:
	.cfi_startproc
	subq $40, %rsp
	.cfi_def_cfa_offset 48
	cmpb $0, (%rsp)
	movq %rdi, %rax
	movl %eax, %eax
	movq %rax, 32(%rsp)
	movq %rsi, %rax
	movl %eax, %eax
	movq %rax, 24(%rsp)
	movq %rdx, %rax
	movl %eax, %eax
	movq %rax, 16(%rsp)
	lea .Lvu1_0_0(%rip), %r11
	jmp *%r11
.Lvu1_0_0:
	movq 16(%rsp), %rcx
	movq 24(%rsp), %rax
	imull %ecx, %eax
	movq %rax, 8(%rsp)
	movq 8(%rsp), %rcx
	movq 32(%rsp), %rax
	addl %ecx, %eax
	movq %rax, (%rsp)
	movq (%rsp), %rax
	.cfi_remember_state
	addq $40, %rsp
	.cfi_def_cfa_offset 8
	ret
	.cfi_restore_state
.Lvu1_0_end:
	.cfi_endproc
u1.twice:
	.cfi_startproc
	subq $24, %rsp
	.cfi_def_cfa_offset 32
	cmpb $0, (%rsp)
	movq %rdi, %rax
	movl %eax, %eax
	movq %rax, 16(%rsp)
	lea .Lvu1_1_0(%rip), %r11
	jmp *%r11
.Lvu1_1_0:
	movq 16(%rsp), %rcx
	movq 16(%rsp), %rax
	addl %ecx, %eax
	movq %rax, 8(%rsp)
	movq 8(%rsp), %rax
	.cfi_remember_state
	addq $24, %rsp
	.cfi_def_cfa_offset 8
	ret
	.cfi_restore_state
.Lvu1_1_end:
	.cfi_endproc
sumto:
	.cfi_startproc
	subq $120, %rsp
	.cfi_def_cfa_offset 128
	cmpb $0, (%rsp)
	movq %rdi, %rax
	movl %eax, %eax
	movq %rax, 104(%rsp)
	lea .Lvu1_2_0(%rip), %r11
	jmp *%r11
.Lvu1_2_0:
	movq $0, %rax
	movl %eax, %eax
	movq %rax, 96(%rsp)
	movq $0, %rax
	movl %eax, %eax
	movq %rax, 88(%rsp)
	movq 96(%rsp), %rax
	movq %rax, 8(%rsp)
	movq 88(%rsp), %rax
	movq %rax, (%rsp)
	movq 8(%rsp), %rax
	movq %rax, 80(%rsp)
	movq (%rsp), %rax
	movq %rax, 72(%rsp)
	lea .Lvu1_2_1(%rip), %r11
	jmp *%r11
.Lvu1_2_1:
	lea .Lvu1_2_2(%rip), %r11
	lea .Lvu1_2_t3(%rip), %r10
	movq 104(%rsp), %rcx
	movq 80(%rsp), %rax
	cmpl %ecx, %eax
	cmovge %r10, %r11
	jmp *%r11
.Lvu1_2_2:
	movq 80(%rsp), %rdi
	xorl %eax, %eax
	call u1.twice
	movl %eax, %eax
	movq %rax, 64(%rsp)
	movq 64(%rsp), %rcx
	movq 72(%rsp), %rax
	addl %ecx, %eax
	movq %rax, 56(%rsp)
	movq $1, %rcx
	movq 80(%rsp), %rax
	addl %ecx, %eax
	movq %rax, 48(%rsp)
	movq 48(%rsp), %rax
	movq %rax, 8(%rsp)
	movq 56(%rsp), %rax
	movq %rax, (%rsp)
	movq 8(%rsp), %rax
	movq %rax, 80(%rsp)
	movq (%rsp), %rax
	movq %rax, 72(%rsp)
	lea .Lvu1_2_1(%rip), %r11
	jmp *%r11
.Lvu1_2_3:
	movq 40(%rsp), %rax
	lea 116(%rsp), %rcx
	movl %eax, (%rcx)
	lea 116(%rsp), %rcx
	movl (%rcx), %eax
	movl %eax, %eax
	movq %rax, 32(%rsp)
	lea u1.counter(%rip), %rcx
	movl (%rcx), %eax
	movl %eax, %eax
	movq %rax, 24(%rsp)
	movq 24(%rsp), %rcx
	movq 32(%rsp), %rax
	addl %ecx, %eax
	movq %rax, 16(%rsp)
	movq 16(%rsp), %rax
	.cfi_remember_state
	addq $120, %rsp
	.cfi_def_cfa_offset 8
	ret
	.cfi_restore_state
.Lvu1_2_t3:
	movq 72(%rsp), %rax
	movq %rax, 8(%rsp)
	movq 8(%rsp), %rax
	movq %rax, 40(%rsp)
	lea .Lvu1_2_3(%rip), %r11
	jmp *%r11
.Lvu1_2_end:
	.cfi_endproc
ops:
	.cfi_startproc
	subq $232, %rsp
	.cfi_def_cfa_offset 240
	cmpb $0, (%rsp)
	movq %rdi, %rax
	movq %rax, 224(%rsp)
	movq %rsi, %rax
	movq %rax, 216(%rsp)
	lea .Lvu1_3_0(%rip), %r11
	jmp *%r11
.Lvu1_3_0:
	movq 224(%rsp), %rax
	movq 216(%rsp), %rcx
	cltd
	idivl %ecx
	movq %rax, 208(%rsp)
	movq %rdx, 200(%rsp)
	movq 224(%rsp), %rax
	movq 216(%rsp), %rcx
	movzx %al, %eax
	movzx %cl, %ecx
	xorl %edx, %edx
	divl %ecx
	movzx %al, %eax
	movzx %dl, %edx
	movq %rax, 192(%rsp)
	movq $17, %rcx
	movq 224(%rsp), %rax
	sarw %cl, %ax
	movzx %ax, %eax
	movq %rax, 184(%rsp)
	movq 216(%rsp), %rcx
	movq 224(%rsp), %rax
	shlq %cl, %rax
	movq %rax, 176(%rsp)
	movq 216(%rsp), %rcx
	movq 224(%rsp), %rax
	cmpq %rcx, %rax
	setb %al
	movzx %al, %eax
	movq %rax, 168(%rsp)
	movq 224(%rsp), %rax
	movsx %al, %rax
	movq %rax, 160(%rsp)
	movq 224(%rsp), %rax
	negw %ax
	movzx %ax, %eax
	movq %rax, 152(%rsp)
	movq 224(%rsp), %rax
	notq %rax
	movq %rax, 144(%rsp)
	movq 224(%rsp), %rcx
	movq 216(%rsp), %rdx
	lea (%rcx,%rdx,8), %rcx
	movq $5000000000, %rdx
	addq %rdx, %rcx
	movq %rcx, 136(%rsp)
	movq 208(%rsp), %rdi
	movq 200(%rsp), %rsi
	movq 192(%rsp), %rdx
	movq 184(%rsp), %rcx
	movq 176(%rsp), %r8
	movq 168(%rsp), %r9
	xorl %eax, %eax
	call ext_check
	movq 160(%rsp), %rdi
	movq 152(%rsp), %rsi
	movq 144(%rsp), %rdx
	movq 136(%rsp), %rcx
	movq 224(%rsp), %r8
	movq 216(%rsp), %r9
	xorl %eax, %eax
	call ext_check
	movq 224(%rsp), %rdi
	movsx %dil, %edi
	movq 224(%rsp), %rsi
	movzx %si, %esi
	movq 224(%rsp), %rdx
	movsx %dx, %edx
	movq 224(%rsp), %rcx
	movzx %cl, %ecx
	xorl %eax, %eax
	call ext_small
	movq 208(%rsp), %rax
	.cfi_remember_state
	addq $232, %rsp
	.cfi_def_cfa_offset 8
	ret
	.cfi_restore_state
.Lvu1_3_end:
	.cfi_endproc
volx:
	.cfi_startproc
	subq $56, %rsp
	.cfi_def_cfa_offset 64
	cmpb $0, (%rsp)
	movq %rdi, %rax
	movq %rax, 48(%rsp)
	lea .Lvu1_4_0(%rip), %r11
	jmp *%r11
.Lvu1_4_0:
	movq 48(%rsp), %rcx
	lea 2(%rcx), %rcx
.Lvu1_4_v0v0:
	movzwl (%rcx), %eax
	movzx %ax, %eax
	movq %rax, 40(%rsp)
	movq 40(%rsp), %rax
	movq 48(%rsp), %rcx
.Lvu1_4_v0v1:
	movb %al, (%rcx)
	movq 48(%rsp), %rcx
.Lvu1_4_v0v2:
	movq (%rcx), %rax
	movq %rax, 32(%rsp)
	movq 48(%rsp), %rcx
	lea 4(%rcx), %rcx
	movzwl (%rcx), %eax
	movq 48(%rsp), %rcx
	lea 5(%rcx), %rcx
.Lvu1_4_v0v3:
	movw %ax, (%rcx)
	lea u1.vcount(%rip), %rcx
.Lvu1_4_v0v4:
	movl (%rcx), %eax
	movl %eax, %eax
	movq %rax, 24(%rsp)
	movq 24(%rsp), %rcx
	movq 32(%rsp), %rax
	addq %rcx, %rax
	movq %rax, 16(%rsp)
	movq 40(%rsp), %rcx
	movq 16(%rsp), %rax
	addq %rcx, %rax
	movq %rax, 8(%rsp)
	movq 8(%rsp), %rax
	.cfi_remember_state
	addq $56, %rsp
	.cfi_def_cfa_offset 8
	ret
	.cfi_restore_state
.Lvu1_4_end:
	.cfi_endproc
	.section .data,"aw",@progbits
__vcc_data.Lvu1:
	.p2align 2,0
u1.counter:
	.byte 0x07, 0x00, 0x00, 0x00
	.p2align 3,0
table:
	.quad u1.counter+0
	.quad sumto+0
	.ascii "\210wfUD3\"\021"
	.p2align 2,0
u1.vcount:
	.byte 0xef, 0xcd, 0xab, 0x89
	.section .bss,"aw",@nobits
__vcc_bss.Lvu1:
	.p2align 4
zeros:
	.zero 64
	.size add3, .Lvu1_0_end-add3
	.size u1.twice, .Lvu1_1_end-u1.twice
	.size sumto, .Lvu1_2_end-sumto
	.size ops, .Lvu1_3_end-ops
	.size volx, .Lvu1_4_end-volx
	.size u1.counter, 4
	.size table, 24
	.size zeros, 64
	.size u1.vcount, 4
	.size __vcc_text.Lvu1, 0
	.size __vcc_data.Lvu1, 0
	.size __vcc_bss.Lvu1, 0
	.section .note.GNU-stack,"",@progbits
"#

#guard printed opts1 unit1 spillAll == golden_unit1

/- `unit1`'s table of volatile accesses, as the emitted object has it
(`Obj.vols`): `volx`'s five accesses, in code order, each at the label
the golden shows just before its access instruction, with its kind and
width. -/
#guard (match emit opts1 unit1 spillAll with | .ok obj => obj.vols | .error _ => []) ==
  [(".Lvu1_4_v0v0", ⟨false, 2⟩), (".Lvu1_4_v0v1", ⟨true, 1⟩), (".Lvu1_4_v0v2", ⟨false, 8⟩),
    (".Lvu1_4_v0v3", ⟨true, 2⟩), (".Lvu1_4_v0v4", ⟨false, 4⟩)]

/-- Volatile accesses between ordinary instructions and in later blocks
(labelled 7, then 3, so code order is not label order): an entry's label
numbers the access's position in its block, ordinary instructions
included, under its block's label, and the table is in code order. -/
def volMix : Mx.Func where
  name := { name := "volmix" }
  sig := { params := [.int .b64 true], ret := some (.int .b64 true) }
  slots := []
  params := [(.b64, Tests.v 0)]
  entry := 0
  blocks := [
    (0, { params := [], body := [.alu .add .b64 (Tests.v 1) (Tests.v 0) (.imm 1),
            .vload .b32 (Tests.v 2) { base := .reg (Tests.v 0) },
            .alu .add .b64 (Tests.v 3) (Tests.v 2) (.reg (Tests.v 1)),
            .vstore .b16 { base := .reg (Tests.v 0), disp := 2 } (.reg (Tests.v 3))],
          term := .jmp { target := 7, args := [] } }),
    (7, { params := [], body := [.vload .b8 (Tests.v 4) { base := .reg (Tests.v 0) }],
          term := .jmp { target := 3, args := [] } }),
    (3, { params := [], body := [.vload .b16 (Tests.v 5) { base := .reg (Tests.v 0) }],
          term := .ret (some (.b64, Tests.v 5)) })]

/-- A second function with an eight-byte and a four-byte volatile store,
so the table's order across functions is pinned too. -/
def volMix2 : Mx.Func where
  name := { name := "volmix2" }
  sig := { params := [.int .b64 true], ret := none }
  slots := []
  params := [(.b64, Tests.v 0)]
  entry := 0
  blocks := [
    (0, { params := [], body := [.vstore .b64 { base := .reg (Tests.v 0) } (.reg (Tests.v 0)),
            .vstore .b32 { base := .reg (Tests.v 0), disp := 8 } (.imm 7)],
          term := .ret none })]

def volMixUnit : Mx.Unit := { unit1 with globals := [], decls := [], funcs := [volMix, volMix2] }

#guard (match emit opts1 volMixUnit spillAll with | .ok obj => obj.vols | .error _ => []) ==
  [(".Lvu1_0_v0v1", ⟨false, 4⟩), (".Lvu1_0_v0v3", ⟨true, 2⟩), (".Lvu1_0_v7v0", ⟨false, 1⟩),
    (".Lvu1_0_v3v0", ⟨false, 2⟩), (".Lvu1_1_v0v0", ⟨true, 8⟩), (".Lvu1_1_v0v1", ⟨true, 4⟩)]

/- Each label is just before its access instruction in the printed code. -/
#guard [".Lvu1_0_v0v1:\n\tmovl (%rcx), %eax", ".Lvu1_0_v0v3:\n\tmovw %ax, (%rcx)",
    ".Lvu1_0_v7v0:\n\tmovzbl (%rcx), %eax", ".Lvu1_0_v3v0:\n\tmovzwl (%rcx), %eax"].all fun t =>
  ((printed opts1 volMixUnit spillAll).splitOn t).length == 2

/-- The golden of `regsUnit` under `regsAl`: callee-saved registers saved and restored. -/
def golden_regs : String := r#"	.globl regsInner
	.type regsInner, @function
	.globl regsOuter
	.type regsOuter, @function
	.globl regsSix
	.type regsSix, @function
	.globl regsViaCb
	.type regsViaCb, @function
	.globl regsSwap
	.type regsSwap, @function
	.globl regs_cb
	.section .text,"ax",@progbits
__vcc_text.Lvregs:
regsInner:
	.cfi_startproc
	subq $24, %rsp
	.cfi_def_cfa_offset 32
	cmpb $0, (%rsp)
	movq %rbx, 16(%rsp)
	.cfi_offset 3, -16
	movq %r12, 8(%rsp)
	.cfi_offset 12, -24
	movq %rdi, %rax
	movq %rax, (%rsp)
	lea .Lvregs_0_0(%rip), %r11
	jmp *%r11
.Lvregs_0_0:
	movq $3, %rcx
	movq (%rsp), %rax
	imulq %rcx, %rax
	movq %rax, %rbx
	movq $1, %rcx
	movq %rbx, %rax
	addq %rcx, %rax
	movq %rax, %r12
	movq %r12, %rax
	.cfi_remember_state
	movq 16(%rsp), %rbx
	.cfi_restore 3
	movq 8(%rsp), %r12
	.cfi_restore 12
	addq $24, %rsp
	.cfi_def_cfa_offset 8
	ret
	.cfi_restore_state
.Lvregs_0_end:
	.cfi_endproc
regsOuter:
	.cfi_startproc
	subq $168, %rsp
	.cfi_def_cfa_offset 176
	cmpb $0, (%rsp)
	movq %rbx, 160(%rsp)
	.cfi_offset 3, -16
	movq %r12, 152(%rsp)
	.cfi_offset 12, -24
	movq %r13, 144(%rsp)
	.cfi_offset 13, -32
	movq %rdi, %rax
	movq %rax, %r13
	lea .Lvregs_1_0(%rip), %r11
	jmp *%r11
.Lvregs_1_0:
	movq $1000, %rcx
	movq %r13, %rax
	addq %rcx, %rax
	movq %rax, %rbx
	movq %r13, %rdi
	xorl %eax, %eax
	call regsInner
	movq %rax, 136(%rsp)
	movq 136(%rsp), %rcx
	movq %rbx, %rax
	addq %rcx, %rax
	movq %rax, %r12
	movq %r12, %rax
	.cfi_remember_state
	movq 160(%rsp), %rbx
	.cfi_restore 3
	movq 152(%rsp), %r12
	.cfi_restore 12
	movq 144(%rsp), %r13
	.cfi_restore 13
	addq $168, %rsp
	.cfi_def_cfa_offset 8
	ret
	.cfi_restore_state
.Lvregs_1_end:
	.cfi_endproc
regsSix:
	.cfi_startproc
	subq $152, %rsp
	.cfi_def_cfa_offset 160
	cmpb $0, (%rsp)
	movq %rbx, 144(%rsp)
	.cfi_offset 3, -16
	movq %rbp, 136(%rsp)
	.cfi_offset 6, -24
	movq %r12, 128(%rsp)
	.cfi_offset 12, -32
	movq %r13, 120(%rsp)
	.cfi_offset 13, -40
	movq %r14, 112(%rsp)
	.cfi_offset 14, -48
	movq %r15, 104(%rsp)
	.cfi_offset 15, -56
	movq %rdi, %rax
	movq %rax, 96(%rsp)
	lea .Lvregs_2_0(%rip), %r11
	jmp *%r11
.Lvregs_2_0:
	movq $1, %rcx
	movq 96(%rsp), %rax
	addq %rcx, %rax
	movq %rax, %rbx
	movq $2, %rcx
	movq 96(%rsp), %rax
	addq %rcx, %rax
	movq %rax, %rbp
	movq $3, %rcx
	movq 96(%rsp), %rax
	addq %rcx, %rax
	movq %rax, %r12
	movq $4, %rcx
	movq 96(%rsp), %rax
	addq %rcx, %rax
	movq %rax, %r13
	movq $5, %rcx
	movq 96(%rsp), %rax
	addq %rcx, %rax
	movq %rax, %r14
	movq $6, %rcx
	movq 96(%rsp), %rax
	addq %rcx, %rax
	movq %rax, %r15
	movq %rbp, %rcx
	movq %rbx, %rax
	addq %rcx, %rax
	movq %rax, 40(%rsp)
	movq %r12, %rcx
	movq 40(%rsp), %rax
	addq %rcx, %rax
	movq %rax, 32(%rsp)
	movq %r13, %rcx
	movq 32(%rsp), %rax
	addq %rcx, %rax
	movq %rax, 24(%rsp)
	movq %r14, %rcx
	movq 24(%rsp), %rax
	addq %rcx, %rax
	movq %rax, 16(%rsp)
	movq %r15, %rcx
	movq 16(%rsp), %rax
	addq %rcx, %rax
	movq %rax, 8(%rsp)
	movq 8(%rsp), %rax
	.cfi_remember_state
	movq 144(%rsp), %rbx
	.cfi_restore 3
	movq 136(%rsp), %rbp
	.cfi_restore 6
	movq 128(%rsp), %r12
	.cfi_restore 12
	movq 120(%rsp), %r13
	.cfi_restore 13
	movq 112(%rsp), %r14
	.cfi_restore 14
	movq 104(%rsp), %r15
	.cfi_restore 15
	addq $152, %rsp
	.cfi_def_cfa_offset 8
	ret
	.cfi_restore_state
.Lvregs_2_end:
	.cfi_endproc
regsViaCb:
	.cfi_startproc
	subq $168, %rsp
	.cfi_def_cfa_offset 176
	cmpb $0, (%rsp)
	movq %rbx, 160(%rsp)
	.cfi_offset 3, -16
	movq %r12, 152(%rsp)
	.cfi_offset 12, -24
	movq %r13, 144(%rsp)
	.cfi_offset 13, -32
	movq %rdi, %rax
	movq %rax, %r13
	lea .Lvregs_3_0(%rip), %r11
	jmp *%r11
.Lvregs_3_0:
	movq $1000, %rcx
	movq %r13, %rax
	addq %rcx, %rax
	movq %rax, %rbx
	movq %r13, %rdi
	xorl %eax, %eax
	call regs_cb
	movq %rax, 136(%rsp)
	movq 136(%rsp), %rcx
	movq %rbx, %rax
	addq %rcx, %rax
	movq %rax, %r12
	movq %r12, %rax
	.cfi_remember_state
	movq 160(%rsp), %rbx
	.cfi_restore 3
	movq 152(%rsp), %r12
	.cfi_restore 12
	movq 144(%rsp), %r13
	.cfi_restore 13
	addq $168, %rsp
	.cfi_def_cfa_offset 8
	ret
	.cfi_restore_state
.Lvregs_3_end:
	.cfi_endproc
regsSwap:
	.cfi_startproc
	subq $120, %rsp
	.cfi_def_cfa_offset 128
	cmpb $0, (%rsp)
	movq %rbx, 112(%rsp)
	.cfi_offset 3, -16
	movq %rdi, %rax
	movq %rax, 104(%rsp)
	movq %rsi, %rax
	movq %rax, 96(%rsp)
	movq %rdx, %rax
	movq %rax, 32(%rsp)
	lea .Lvregs_4_0(%rip), %r11
	jmp *%r11
.Lvregs_4_0:
	movq 104(%rsp), %rax
	movq %rax, 16(%rsp)
	movq 96(%rsp), %rax
	movq %rax, 8(%rsp)
	movq 32(%rsp), %rax
	movq %rax, (%rsp)
	movq 16(%rsp), %rax
	movq %rax, %rbx
	movq 8(%rsp), %rax
	movq %rax, 80(%rsp)
	movq (%rsp), %rax
	movq %rax, 72(%rsp)
	lea .Lvregs_4_1(%rip), %r11
	jmp *%r11
.Lvregs_4_1:
	movq $1, %rcx
	movq 72(%rsp), %rax
	subq %rcx, %rax
	movq %rax, 64(%rsp)
	lea .Lvregs_4_t2(%rip), %r11
	lea .Lvregs_4_t3(%rip), %r10
	movq $0, %rcx
	movq 72(%rsp), %rax
	cmpq %rcx, %rax
	cmovne %r10, %r11
	jmp *%r11
.Lvregs_4_2:
	movq $1000, %rcx
	movq 56(%rsp), %rax
	imulq %rcx, %rax
	movq %rax, 40(%rsp)
	movq 48(%rsp), %rcx
	movq 40(%rsp), %rax
	addq %rcx, %rax
	movq %rax, 24(%rsp)
	movq 24(%rsp), %rax
	.cfi_remember_state
	movq 112(%rsp), %rbx
	.cfi_restore 3
	addq $120, %rsp
	.cfi_def_cfa_offset 8
	ret
	.cfi_restore_state
.Lvregs_4_t2:
	movq %rbx, %rax
	movq %rax, 16(%rsp)
	movq 80(%rsp), %rax
	movq %rax, 8(%rsp)
	movq 16(%rsp), %rax
	movq %rax, 56(%rsp)
	movq 8(%rsp), %rax
	movq %rax, 48(%rsp)
	lea .Lvregs_4_2(%rip), %r11
	jmp *%r11
.Lvregs_4_t3:
	movq 80(%rsp), %rax
	movq %rax, 16(%rsp)
	movq %rbx, %rax
	movq %rax, 8(%rsp)
	movq 64(%rsp), %rax
	movq %rax, (%rsp)
	movq 16(%rsp), %rax
	movq %rax, %rbx
	movq 8(%rsp), %rax
	movq %rax, 80(%rsp)
	movq (%rsp), %rax
	movq %rax, 72(%rsp)
	lea .Lvregs_4_1(%rip), %r11
	jmp *%r11
.Lvregs_4_end:
	.cfi_endproc
	.size regsInner, .Lvregs_0_end-regsInner
	.size regsOuter, .Lvregs_1_end-regsOuter
	.size regsSix, .Lvregs_2_end-regsSix
	.size regsViaCb, .Lvregs_3_end-regsViaCb
	.size regsSwap, .Lvregs_4_end-regsSwap
	.size __vcc_text.Lvregs, 0
	.section .note.GNU-stack,"",@progbits
"#

#guard printed regsOpts regsUnit regsAl == golden_regs

/-- The golden of `mixUnit`: stack arguments in the outgoing area and SSE arguments. -/
def golden_mix : String := r#"	.globl f
	.type f, @function
	.section .text,"ax",@progbits
__vcc_text.Lvu1:
f:
	.cfi_startproc
	subq $216, %rsp
	.cfi_def_cfa_offset 224
	cmpb $0, (%rsp)
	movq %rdi, %rax
	movl %eax, %eax
	movq %rax, 208(%rsp)
	movq %rsi, %rax
	movl %eax, %eax
	movq %rax, 200(%rsp)
	movq %rdx, %rax
	movl %eax, %eax
	movq %rax, 192(%rsp)
	movq %rcx, %rax
	movl %eax, %eax
	movq %rax, 184(%rsp)
	movq %r8, %rax
	movl %eax, %eax
	movq %rax, 176(%rsp)
	movq %r9, %rax
	movl %eax, %eax
	movq %rax, 168(%rsp)
	movq %xmm0, %rax
	movq %rax, 160(%rsp)
	movq %xmm1, %rax
	movq %rax, 144(%rsp)
	lea 224(%rsp), %rcx
	movl (%rcx), %eax
	movq %rax, 152(%rsp)
	lea 232(%rsp), %rcx
	movl (%rcx), %eax
	movq %rax, 136(%rsp)
	lea .Lvu1_0_0(%rip), %r11
	jmp *%r11
.Lvu1_0_0:
	movq 152(%rsp), %rax
	movq %rax, (%rsp)
	movq 136(%rsp), %rax
	movq %rax, 8(%rsp)
	movq 208(%rsp), %rdi
	movq 200(%rsp), %rsi
	movq 192(%rsp), %rdx
	movq 184(%rsp), %rcx
	movq 176(%rsp), %r8
	movq 168(%rsp), %r9
	movq 208(%rsp), %r10
	movq 160(%rsp), %rax
	movq %rax, %xmm0
	movq 144(%rsp), %rax
	movq %rax, %xmm1
	movq $2, %rax
	call *%r10
	movq %xmm0, %rax
	movl %eax, %eax
	movq %rax, 128(%rsp)
	movq 208(%rsp), %r10
	xorl %eax, %eax
	call *%r10
	movq 128(%rsp), %rax
	movq %rax, %xmm0
	.cfi_remember_state
	addq $216, %rsp
	.cfi_def_cfa_offset 8
	ret
	.cfi_restore_state
.Lvu1_0_end:
	.cfi_endproc
	.size f, .Lvu1_0_end-f
	.size __vcc_text.Lvu1, 0
	.section .note.GNU-stack,"",@progbits
"#

#guard printed opts1 mixUnit spillAll == golden_mix

/-- The golden of `unit3`: an indirect call. -/
def golden_unit3 : String := r#"	.globl h
	.type h, @function
	.section .text,"ax",@progbits
__vcc_text.Lvu1:
h:
	.cfi_startproc
	subq $152, %rsp
	.cfi_def_cfa_offset 160
	cmpb $0, (%rsp)
	movq %rdi, %rax
	movq %rax, 144(%rsp)
	movq %rsi, %rax
	movq %rax, 136(%rsp)
	lea .Lvu1_0_0(%rip), %r11
	jmp *%r11
.Lvu1_0_0:
	movq 136(%rsp), %rdi
	movq 136(%rsp), %rsi
	movq 144(%rsp), %r10
	xorl %eax, %eax
	call *%r10
	movzx %ax, %eax
	movq %rax, 128(%rsp)
	.cfi_remember_state
	addq $152, %rsp
	.cfi_def_cfa_offset 8
	ret
	.cfi_restore_state
.Lvu1_0_end:
	.cfi_endproc
	.size h, .Lvu1_0_end-h
	.size __vcc_text.Lvu1, 0
	.section .note.GNU-stack,"",@progbits
"#

#guard printed opts1 unit3 spillAll == golden_unit3

/-- The golden of `manyParams 8`: parameters past the sixth read from the caller's frame. -/
def golden_many : String := r#"	.globl many
	.type many, @function
	.section .text,"ax",@progbits
__vcc_text.Lvu1:
many:
	.cfi_startproc
	subq $72, %rsp
	.cfi_def_cfa_offset 80
	cmpb $0, (%rsp)
	movq %rdi, %rax
	movl %eax, %eax
	movq %rax, 64(%rsp)
	movq %rsi, %rax
	movl %eax, %eax
	movq %rax, 56(%rsp)
	movq %rdx, %rax
	movl %eax, %eax
	movq %rax, 48(%rsp)
	movq %rcx, %rax
	movl %eax, %eax
	movq %rax, 40(%rsp)
	movq %r8, %rax
	movl %eax, %eax
	movq %rax, 32(%rsp)
	movq %r9, %rax
	movl %eax, %eax
	movq %rax, 24(%rsp)
	lea 80(%rsp), %rcx
	movl (%rcx), %eax
	movq %rax, 16(%rsp)
	lea 88(%rsp), %rcx
	movl (%rcx), %eax
	movq %rax, 8(%rsp)
	lea .Lvu1_0_0(%rip), %r11
	jmp *%r11
.Lvu1_0_0:
	movq 64(%rsp), %rax
	.cfi_remember_state
	addq $72, %rsp
	.cfi_def_cfa_offset 8
	ret
	.cfi_restore_state
.Lvu1_0_end:
	.cfi_endproc
	.size many, .Lvu1_0_end-many
	.size __vcc_text.Lvu1, 0
	.section .note.GNU-stack,"",@progbits
"#

#guard printed opts1 (manyParams 8) spillAll == golden_many

/-- The golden of `frameUnit`: slots of every alignment, a frame of three probed steps, and the smallest frame. -/
def golden_frame : String := r#"	.globl slots
	.type slots, @function
	.globl big
	.type big, @function
	.globl leaf
	.type leaf, @function
	.section .text,"ax",@progbits
__vcc_text.Lvu1:
slots:
	.cfi_startproc
	subq $136, %rsp
	.cfi_def_cfa_offset 144
	cmpb $0, (%rsp)
	movq %rdi, %rax
	movl %eax, %eax
	movq %rax, 56(%rsp)
	lea .Lvu1_0_0(%rip), %r11
	jmp *%r11
.Lvu1_0_0:
	movq 56(%rsp), %rax
	lea 135(%rsp), %rcx
	movb %al, (%rcx)
	movq 56(%rsp), %rax
	lea 130(%rsp), %rcx
	movl %eax, (%rcx)
	movq 56(%rsp), %rax
	lea 112(%rsp), %rcx
	movq %rax, (%rcx)
	movq 56(%rsp), %rax
	lea 96(%rsp), %rcx
	movl %eax, (%rcx)
	movq 56(%rsp), %rax
	lea 88(%rsp), %rcx
	movl %eax, (%rcx)
	movq 56(%rsp), %rax
	lea 64(%rsp), %rcx
	movb %al, (%rcx)
	lea 135(%rsp), %rcx
	movzbl (%rcx), %eax
	movzx %al, %eax
	movq %rax, 48(%rsp)
	lea 130(%rsp), %rcx
	movl (%rcx), %eax
	movl %eax, %eax
	movq %rax, 40(%rsp)
	lea 112(%rsp), %rcx
	movq (%rcx), %rax
	movq %rax, 32(%rsp)
	lea 96(%rsp), %rcx
	movl (%rcx), %eax
	movl %eax, %eax
	movq %rax, 24(%rsp)
	lea 88(%rsp), %rcx
	movl (%rcx), %eax
	movl %eax, %eax
	movq %rax, 16(%rsp)
	lea 64(%rsp), %rcx
	movzbl (%rcx), %eax
	movzx %al, %eax
	movq %rax, 8(%rsp)
	movq 16(%rsp), %rax
	.cfi_remember_state
	addq $136, %rsp
	.cfi_def_cfa_offset 8
	ret
	.cfi_restore_state
.Lvu1_0_end:
	.cfi_endproc
big:
	.cfi_startproc
	subq $4096, %rsp
	.cfi_def_cfa_offset 4104
	cmpb $0, (%rsp)
	subq $4096, %rsp
	.cfi_def_cfa_offset 8200
	cmpb $0, (%rsp)
	subq $1832, %rsp
	.cfi_def_cfa_offset 10032
	cmpb $0, (%rsp)
	movq %rdi, %rax
	movl %eax, %eax
	movq %rax, 8(%rsp)
	lea .Lvu1_1_0(%rip), %r11
	jmp *%r11
.Lvu1_1_0:
	movq 8(%rsp), %rax
	lea 16(%rsp), %rcx
	movl %eax, (%rcx)
	lea 16(%rsp), %rcx
	movl (%rcx), %eax
	movl %eax, %eax
	movq %rax, (%rsp)
	movq (%rsp), %rax
	.cfi_remember_state
	addq $10024, %rsp
	.cfi_def_cfa_offset 8
	ret
	.cfi_restore_state
.Lvu1_1_end:
	.cfi_endproc
leaf:
	.cfi_startproc
	subq $8, %rsp
	.cfi_def_cfa_offset 16
	cmpb $0, (%rsp)
	lea .Lvu1_2_0(%rip), %r11
	jmp *%r11
.Lvu1_2_0:
	.cfi_remember_state
	addq $8, %rsp
	.cfi_def_cfa_offset 8
	ret
	.cfi_restore_state
.Lvu1_2_end:
	.cfi_endproc
	.size slots, .Lvu1_0_end-slots
	.size big, .Lvu1_1_end-big
	.size leaf, .Lvu1_2_end-leaf
	.size __vcc_text.Lvu1, 0
	.section .note.GNU-stack,"",@progbits
"#

#guard printed opts1 frameUnit spillAll == golden_frame


/-! ## The protected frame (`Frame.ofFunc f a true`)

Its canary is at offset 16, `[B - 16, B - 8)`, and every slot, save,
spill and edge entry lies below it; the unprotected frame of the same
function is the one above, unchanged. -/

/-- Every declared slot `s` of `f` is laid out in `fr`, at an offset `o`
with `16 + s.size ≤ o`, below the canary, and `o` at most the save
area's start, `fr.spillBase - 8 · #saves`, so before the saves, spills
and edge buffer. -/
def slotsBelowCanary (f : Mx.Func) (fr : Frame) : Bool :=
  f.slots.all fun s => match fr.slots.lookup s.id with
    | some o => decide (16 + s.size ≤ o ∧ o ≤ fr.spillBase - 8 * fr.saves.length)
    | none => false

/-- The rest of a protected frame below the canary: the canary at 16; the
saves exactly the registers `a` uses, each 8 bytes inside the save area
`[saveBase, spillBase)`, at offsets 16 or more; as many spills as `a`
needs, after them; the edge buffer; and the outgoing area at the bottom,
inside the frame, whose size is a multiple of 16. -/
def restBelowCanary (f : Mx.Func) (a : Assignment) (fr : Frame) : Bool :=
  fr.canary == some 16 && 16 ≤ fr.size &&
  fr.saves.map (·.1) == usedSaved f a &&
  fr.saves.all (fun (_, o) => 16 + 8 ≤ o && 8 + fr.spillBase - 8 * (usedSaved f a).length ≤ o && o ≤ fr.spillBase) &&
  (fr.saves.map (·.2)).Nodup && fr.size % 16 == 0 &&
  16 ≤ fr.spillBase && fr.spills == spillCount f a &&
  fr.spillBase + 8 * fr.spills ≤ fr.edgeBase &&
  fr.edgeBase + 8 * edgeCount f + outAreaOf f ≤ fr.size

-- The flat semantics' projection of the unprotected frame: its size and
-- slot offsets.
#guard (frameOf slotsFn (spillAll slotsFn)).size = 144
#guard [0, 5, 1, 2, 3, 4].map (frameOf slotsFn (spillAll slotsFn)).slotOff =
  [some 9, some 14, some 32, some 48, some 56, some 80]

-- `slotsFn`: unprotected, the 2-aligned slot at 14 (1 would give 13, 4
-- 16), the 8-aligned one at 32 (4 would give 28), the 4-aligned one at 56
-- (2 would give 54) and the 32-requested one at 80 (32 unclamped would
-- give 96); protected, everything moves down, the 16-aligned slot from 48
-- to 64 (8 would give 56), and the size from 144 to 160. (A larger
-- alignment than declared does not always show: 16 for the 8-aligned slot
-- would also give 32.)
#guard (Frame.ofFunc slotsFn (spillAll slotsFn)).slots = [(0, 9), (5, 14), (1, 32), (2, 48), (3, 56), (4, 80)]
#guard (Frame.ofFunc slotsFn (spillAll slotsFn) true).slots = [(0, 17), (5, 22), (1, 40), (2, 64), (3, 72), (4, 96)]
#guard (Frame.ofFunc slotsFn (spillAll slotsFn) true).size = 160
#guard (Frame.ofFunc slotsFn (spillAll slotsFn)).canary = none
#guard slotsBelowCanary slotsFn (Frame.ofFunc slotsFn (spillAll slotsFn) true)
#guard !slotsBelowCanary slotsFn (Frame.ofFunc slotsFn (spillAll slotsFn))
#guard slotsBelowCanary bigFn (Frame.ofFunc bigFn (spillAll bigFn) true)
#guard (Frame.ofFunc bigFn (spillAll bigFn) true).canary = some 16
#guard slotsBelowCanary sumto (Frame.ofFunc sumto (spillAll sumto) true)

-- The rest of the frame, on every function of the units above, protected.
#guard (unit1.funcs ++ frameUnit.funcs ++ mixUnit.funcs ++ unit3.funcs ++ (manyParams 8).funcs).all fun f =>
  slotsBelowCanary f (Frame.ofFunc f (spillAll f) true) &&
    restBelowCanary f (spillAll f) (Frame.ofFunc f (spillAll f) true)
#guard regsUnit.funcs.all fun f =>
  slotsBelowCanary f (Frame.ofFunc f (regsAl f) true) && restBelowCanary f (regsAl f) (Frame.ofFunc f (regsAl f) true)
-- `regsInner` saves registers too.
#guard !(Frame.ofFunc regsInner (regsAl regsInner) true).saves.isEmpty
-- `ops` calls out, so its frame has the outgoing area.
#guard outAreaOf ops = 128

-- `sumto`'s spills and edge entries, protected: spill 0 at `rsp + 112`
-- and spill 11 at `rsp + 24`; edge entry 0 at `[rsp + 16, rsp + 24)` and
-- entry 1 at `[rsp + 8, rsp + 16)`; `[rsp, rsp + 8)` is padding (the size
-- rounded to 16).
#guard (Frame.ofFunc sumto (spillAll sumto) true).spillOff 0 = 112
#guard (Frame.ofFunc sumto (spillAll sumto) true).spillOff 11 = 24
#guard (Frame.ofFunc sumto (spillAll sumto) true).edgeOff 0 = 16
#guard (Frame.ofFunc sumto (spillAll sumto) true).edgeOff 1 = 8

-- With no slots, the saves move down past the canary: `regsOuter`'s three
-- saves at offsets 16, 24, 32 become 24, 32, 40 (the first occupying
-- `[16, 24)`, below the canary's `[8, 16)`); the size stays 176.
#guard ((Frame.ofFunc regsOuter (regsAl regsOuter)).saves.map (·.2)) = [16, 24, 32]
#guard ((Frame.ofFunc regsOuter (regsAl regsOuter) true).saves.map (·.2)) = [24, 32, 40]
#guard (Frame.ofFunc regsOuter (regsAl regsOuter) true).size = 176

-- The smallest frame, exactly filled: `leafFn`'s protected frame is 16
-- bytes, the return address and the canary, which sits at `rsp + 0`.
#guard (Frame.ofFunc leafFn (spillAll leafFn) true).size = 16
#guard (Frame.ofFunc leafFn (spillAll leafFn) true).rspOff 16 = 0
#guard (Frame.ofFunc leafFn (spillAll leafFn)).size = 16

/-- The declared type of a fixture's slot of `n` bytes: `char`, `int`,
`long`, or else `char[n]` (`SlotDecl.type`, which only the slots'
blocks of the IR semantics read). -/
private def slotTy : Nat → LeanCFrontend.Ast.QualType
  | 1 => .mk (.int .char) {} none
  | 4 => .mk (.int .int) {} none
  | 8 => .mk (.int .long) {} none
  | n => .mk (.array (.mk (.int .char) {} none) (.fixed n)) {} none

-- The canary's displacement from `rsp` at the signed 32-bit boundary
-- (layout only; P2b1 addresses it): with a 16-aligned slot of
-- `2 ^ 31 - 16` bytes it is `2 ^ 31 - 16`, which fits, and with one of
-- `2 ^ 31` bytes it is `2 ^ 31`, which does not.
def hugeFn (n : Nat) : Mx.Func :=
  { leafFn with name := { name := "huge" }, slots := [{ id := 0, size := n, align := 16, volatile := [], type := slotTy n }] }
#guard (fun fr => fr.canary.map fr.rspOff) (Frame.ofFunc (hugeFn (2 ^ 31 - 16)) (spillAll (hugeFn (2 ^ 31 - 16))) true)
  = some (2 ^ 31 - 16)
#guard (fun fr => fr.canary.map fr.rspOff) (Frame.ofFunc (hugeFn (2 ^ 31)) (spillAll (hugeFn (2 ^ 31))) true)
  = some (2 ^ 31)

-- No unprotected frame has a canary.
#guard (unit1.funcs ++ frameUnit.funcs ++ mixUnit.funcs ++ unit3.funcs ++ (manyParams 8).funcs).all fun f =>
  (Frame.ofFunc f (spillAll f)).canary.isNone
#guard regsUnit.funcs.all fun f => (Frame.ofFunc f (regsAl f)).canary.isNone
#guard (Frame.ofFunc (hugeFn (2 ^ 31)) (spillAll (hugeFn (2 ^ 31))) true).size = 2 ^ 31 + 16

end VerifiedCC.Proof.Emit.FrameGoldenTests
