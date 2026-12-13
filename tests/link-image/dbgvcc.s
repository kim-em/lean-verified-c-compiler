# A foreign debug section, whose one relocation (R_X86_64_16, not one
# the static model supports in code) the test places at main's address
# (--section-start=.debug_vcc=<main>): it patches no loaded byte, so it is
# not a relocation of our code (PR 18's fifth review).
	.section .debug_vcc,"",@progbits
	.word main - 0x400000
