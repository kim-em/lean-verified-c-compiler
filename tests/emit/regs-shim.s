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
	.section	.note.GNU-stack,"",@progbits
