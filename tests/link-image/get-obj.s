# A foreign `get` that get-main.c calls as `int get(void)`, defined in
# .text as an object (STT_OBJECT): the bytes of `movl $7, %eax; ret`.
# A function's declaration does not fit an object's definition
# (C17 6.2.7p2), so the image check refuses it, though its bytes would
# run (#558's first review).
	.section .text
	.globl get
	.type get, @object
	.size get, 6
get:
	.byte 0xb8, 0x07, 0x00, 0x00, 0x00, 0xc3
	.section .note.GNU-stack,"",@progbits
