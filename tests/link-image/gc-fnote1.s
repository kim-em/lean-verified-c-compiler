# --gc-sections fixture (issue #244; original work, Apache-2.0): a
# foreign object whose note section only resembles the unit records'
# section by name.
	.section ".note.vcc.unit backup","",@note
	.long 4, 4, 1
	.asciz "XYZ"
	.long 0
	.section .note.GNU-stack,"",@progbits
