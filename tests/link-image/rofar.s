# A second read-only section, `.farro`, which the test places far above
# `.rodata` so that the read-only data range spans a gap between two
# read-only segments (tests/link-image.sh; PR 18's third review).
	.section .farro,"a"
	.globl rofar
	.type rofar, @object
rofar:
	.byte 1
	.size rofar, 1
	.section .note.GNU-stack,"",@progbits
