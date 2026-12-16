# Copyright (c) 2026 Lean FRO, LLC.
# Released under the Apache License 2.0; see LICENSE and NOTICE.
#
# A foreign caller of regsOuter (VerifiedCC/Proof/Emit/Tests.lean) for
# tests/emit/smoke.sh: C cannot choose what its callee-saved registers
# hold, so this caller puts a sentinel in each of rbx, r12 and r13 (the
# registers regsOuter and regsInner use), calls regsOuter(x) and stores
# what the three hold after the return in out[0..2].
#
#   long regs_call(long x, long *out);
#
# regs_call6 does the same for all six allocatable registers (rbx, rbp,
# r12 to r15, every one of which regsSix uses), storing them in out[0..5].
#
#   long regs_call6(long x, long *out);
#
# regs_cb is a foreign callee of regsViaCb (compiled code holding a value
# in rbx across the call): it puts its own value in rbx, calls back into
# regsInner(x), and returns that result, or -1 if its rbx value did not
# survive the callback; it restores the caller's rbx before returning.
#
#   long regs_cb(long x);
	.text
	.globl	regs_call
	.type	regs_call, @function
regs_call:
	pushq	%rbx
	pushq	%r12
	pushq	%r13
	pushq	%rsi
	subq	$8, %rsp
	movabsq	$0x5eed00005eed0001, %rbx
	movabsq	$0x5eed00005eed0002, %r12
	movabsq	$0x5eed00005eed0003, %r13
	call	regsOuter
	addq	$8, %rsp
	popq	%rsi
	movq	%rbx, 0(%rsi)
	movq	%r12, 8(%rsi)
	movq	%r13, 16(%rsi)
	popq	%r13
	popq	%r12
	popq	%rbx
	ret
	.size	regs_call, .-regs_call
	.globl	regs_call6
	.type	regs_call6, @function
regs_call6:
	pushq	%rbx
	pushq	%rbp
	pushq	%r12
	pushq	%r13
	pushq	%r14
	pushq	%r15
	pushq	%rsi
	movabsq	$0x5eed00005eed0011, %rbx
	movabsq	$0x5eed00005eed0012, %rbp
	movabsq	$0x5eed00005eed0013, %r12
	movabsq	$0x5eed00005eed0014, %r13
	movabsq	$0x5eed00005eed0015, %r14
	movabsq	$0x5eed00005eed0016, %r15
	call	regsSix
	popq	%rsi
	movq	%rbx, 0(%rsi)
	movq	%rbp, 8(%rsi)
	movq	%r12, 16(%rsi)
	movq	%r13, 24(%rsi)
	movq	%r14, 32(%rsi)
	movq	%r15, 40(%rsi)
	popq	%r15
	popq	%r14
	popq	%r13
	popq	%r12
	popq	%rbp
	popq	%rbx
	ret
	.size	regs_call6, .-regs_call6
	.globl	regs_cb
	.type	regs_cb, @function
regs_cb:
	pushq	%rbx
	movabsq	$0x5eed00005eed0021, %rbx
	call	regsInner
	movabsq	$0x5eed00005eed0021, %rcx
	cmpq	%rcx, %rbx
	je	1f
	movq	$-1, %rax
1:
	popq	%rbx
	ret
	.size	regs_cb, .-regs_cb
	.section	.note.GNU-stack,"",@progbits
