# One foreign byte of .data, linked before a unit's .data piece so that
# a piece printed without an alignment directive lies at an odd address
# (tests/link-image.sh, the alignedData unit; PR 21's first review).
	.data
	.globl oddb
oddb:
	.byte 1
	.section .note.GNU-stack,"",@progbits
