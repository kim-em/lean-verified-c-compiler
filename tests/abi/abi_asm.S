/* Copyright (c) 2026 Lean FRO, LLC.
   Released under the Apache License 2.0; see LICENSE and NOTICE.

   tests/abi/abi_asm.S: hand-written helpers of the ABI tests, so that
   what they check does not depend on any compiler's choices (System V
   AMD64 psABI: callee-saved %rbx, %rbp, %r12-%r15; %rsp 16-byte aligned
   at every call; the upper 32 bits of an int in a 64-bit register or
   stack slot are unspecified).

   long abi_probe_call(void *fn, const long *regs, const long *stack, long n)
     Calls fn with %rdi..%r9 = regs[0..5] and n stack arguments
     stack[0..n-1], with %rsp 16-byte aligned at the call, and with
     sentinels in every callee-saved register. Afterwards it checks the
     sentinels and %rsp, increments abi_probe_bad if any differs, and
     returns fn's %rax. Not reentrant (fn must not call it).
   void abi_align(int site)
     Increments abi_align_bad, and records site in abi_align_site,
     unless %rsp + 8 is 16-byte aligned on entry (i.e. unless %rsp was
     aligned at the call).
   int abi_clobber(int v)
     Increments abi_clobber_misaligned unless %rsp was 16-byte aligned at
     the call, reports its entry and v to the driver (abi_clobber_entered,
     in abi_rt.c), then returns v in %eax with garbage in the upper half of
     %rax, and garbage in every other caller-saved general register. */

	.text

	.globl	abi_probe_call
	.type	abi_probe_call, @function
abi_probe_call:
	movq	%rbx, probe_save+0(%rip)
	movq	%rbp, probe_save+8(%rip)
	movq	%r12, probe_save+16(%rip)
	movq	%r13, probe_save+24(%rip)
	movq	%r14, probe_save+32(%rip)
	movq	%r15, probe_save+40(%rip)
	movq	%rsp, probe_save+48(%rip)
	movq	%rdi, %r11
	movq	%rsi, %r10
	/* On entry %rsp = 8 (mod 16). After n pushes and the call's push it
	   must be 0 (mod 16) before the call, so pad by 8 when n is even. */
	testq	$1, %rcx
	jnz	1f
	subq	$8, %rsp
1:	testq	%rcx, %rcx
	jz	2f
	pushq	-8(%rdx,%rcx,8)
	decq	%rcx
	jmp	1b
2:	movq	%rsp, probe_save+56(%rip)
	movq	0(%r10), %rdi
	movq	8(%r10), %rsi
	movq	16(%r10), %rdx
	movq	24(%r10), %rcx
	movq	32(%r10), %r8
	movq	40(%r10), %r9
	movabsq	$0x1111111111111111, %rbx
	movabsq	$0x2222222222222222, %rbp
	movabsq	$0x3333333333333333, %r12
	movabsq	$0x4444444444444444, %r13
	movabsq	$0x5555555555555555, %r14
	movabsq	$0x6666666666666666, %r15
	xorl	%eax, %eax
	call	*%r11
	movabsq	$0x1111111111111111, %r11
	cmpq	%r11, %rbx
	jne	3f
	movabsq	$0x2222222222222222, %r11
	cmpq	%r11, %rbp
	jne	3f
	movabsq	$0x3333333333333333, %r11
	cmpq	%r11, %r12
	jne	3f
	movabsq	$0x4444444444444444, %r11
	cmpq	%r11, %r13
	jne	3f
	movabsq	$0x5555555555555555, %r11
	cmpq	%r11, %r14
	jne	3f
	movabsq	$0x6666666666666666, %r11
	cmpq	%r11, %r15
	jne	3f
	cmpq	probe_save+56(%rip), %rsp
	je	4f
3:	incl	abi_probe_bad(%rip)
4:	movq	probe_save+48(%rip), %rsp
	movq	probe_save+0(%rip), %rbx
	movq	probe_save+8(%rip), %rbp
	movq	probe_save+16(%rip), %r12
	movq	probe_save+24(%rip), %r13
	movq	probe_save+32(%rip), %r14
	movq	probe_save+40(%rip), %r15
	ret
	.size	abi_probe_call, .-abi_probe_call

	.globl	abi_align
	.type	abi_align, @function
abi_align:
	movq	%rsp, %rax
	andq	$15, %rax
	cmpq	$8, %rax
	je	1f
	incl	abi_align_bad(%rip)
	movl	%edi, abi_align_site(%rip)
1:	ret
	.size	abi_align, .-abi_align

	.globl	abi_clobber
	.type	abi_clobber, @function
abi_clobber:
	/* The caller must call with %rsp aligned, so %rsp = 8 (mod 16) on
	   entry; checked before anything moves it. */
	movq	%rsp, %rax
	andq	$15, %rax
	cmpq	$8, %rax
	je	1f
	incl	abi_clobber_misaligned(%rip)
1:	/* The push aligns %rsp for the call. */
	pushq	%rdi
	call	abi_clobber_entered@PLT
	popq	%rdi
	movl	%edi, %eax
	movabsq	$0xbad0000100000000, %rdx
	orq	%rdx, %rax
	movabsq	$0x0123456789abcdef, %rcx
	movq	%rcx, %rdx
	movq	%rcx, %rsi
	movq	%rcx, %rdi
	movq	%rcx, %r8
	movq	%rcx, %r9
	movq	%rcx, %r10
	movq	%rcx, %r11
	ret
	.size	abi_clobber, .-abi_clobber

	.local	probe_save
	.comm	probe_save, 64, 8

	.section	.note.GNU-stack,"",@progbits
