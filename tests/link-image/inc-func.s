# A foreign definition of inc-main.c's `extern int a[];` as a function
# (Open.declsFit (f) refuses a function's symbol).
	.text
	.globl a
	.type a, @function
a:
	ret
	.size a, .-a
	.section .note.GNU-stack,"",@progbits
