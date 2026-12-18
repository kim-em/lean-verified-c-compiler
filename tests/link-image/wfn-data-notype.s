# A strong untyped label `wfn` in .data (STT_NOTYPE), which preempts the
# weak function `wfn` the `weakCall` unit calls. With a contract it is
# taken as a function, an assembly label of no type, and the boundary
# refuses its address, which is not in an executable section (#558's
# first review: wfn-data.s, an STT_OBJECT, stays an object).
	.data
	.globl wfn
wfn:
	.quad 0
	.section .note.GNU-stack,"",@progbits
