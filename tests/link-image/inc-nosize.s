# A foreign definition of inc-main.c's `extern int a[];` with no .size, as
# a hand-written definition can have: its symbol's size is 0, which gives
# the array no extent (Open.declsFit (f) refuses it).
	.data
	.p2align 2
	.globl a
	.type a, @object
a:
	.long 1, 2, 7
	.section .note.GNU-stack,"",@progbits
