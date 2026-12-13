# A strong data object `wfn`, which preempts the weak function `wfn` the
# `weakCall` unit calls: the call would reach non-executable memory
# (tests/link-image.sh; PR 18's fourth review).
	.data
	.globl wfn
	.type wfn, @object
	.size wfn, 8
wfn:
	.quad 0
	.section .note.GNU-stack,"",@progbits
