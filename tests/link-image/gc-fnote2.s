# --gc-sections fixture (issue #244; original work, Apache-2.0): a
# foreign object with a section named as the unit records', holding a
# note of another owner.
	.section .note.vcc.unit,"",@note
	.long 4, 4, 1
	.asciz "XYZ"
	.long 0
	.section .note.GNU-stack,"",@progbits
