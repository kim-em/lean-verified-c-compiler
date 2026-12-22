# A foreign definition of inc-main.c's `extern int a[];`: three ints,
# 12 bytes, in .data (issue #1207's PR 2: admitted, Open.declsFit (f)).
	.data
	.p2align 2
	.globl a
	.type a, @object
	.size a, 12
a:
	.long 1, 2, 7
	.section .note.GNU-stack,"",@progbits
