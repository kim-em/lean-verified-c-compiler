# A foreign read-only definition of the object `y` (`const int y = 5;`),
# for the units roMain and rwMain, which declare it.
	.section .rodata
	.globl y
	.type y, @object
	.size y, 4
	.p2align 2
y:
	.long 5
	.section .note.GNU-stack,"",@progbits
