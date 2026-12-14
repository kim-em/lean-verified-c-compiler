# A foreign definition of y smaller than the compiled rw-main.c's
# declaration `extern int y;` (4 bytes): one byte, with padding after it
# (PR 21's second review: Open.objsFit).
	.data
	.globl y
	.type y, @object
	.size y, 1
y:
	.byte 5
	.zero 7
	.section .note.GNU-stack,"",@progbits
