# A foreign definition of y, four bytes as the compiled rw-main.c
# declares, but at an odd address: misaligned for an int (PR 21's second
# review: Open.declsFit).
	.data
	.p2align 2
	.byte 0
	.globl y
	.type y, @object
	.size y, 4
y:
	.long 5
	.section .note.GNU-stack,"",@progbits
