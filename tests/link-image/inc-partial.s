# A foreign definition of inc-main.c's `extern int a[];` of 6 bytes: no
# whole number of ints (Open.declsFit (f) refuses it).
	.data
	.p2align 2
	.globl a
	.type a, @object
	.size a, 6
a:
	.long 1
	.short 2
	.zero 6
	.section .note.GNU-stack,"",@progbits
