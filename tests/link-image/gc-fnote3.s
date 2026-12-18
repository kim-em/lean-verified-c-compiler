# --gc-sections fixture (issue #244; original work, Apache-2.0): a
# foreign object whose note section's name is the unit records' section
# name and a trailing space, which GNU ld's map prints on a line of its
# own.
	.section ".note.vcc.unit ","",@note
	.long 4, 4, 1
	.asciz "XYZ"
	.long 0
	.section .note.GNU-stack,"",@progbits
