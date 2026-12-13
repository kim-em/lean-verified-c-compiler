# Strong foreign definitions of `wfn` and `walias`, which the weak ones of
# the `weakCall` unit lose to (tests/link-image.sh; PR 18's third review).
	.text
	.globl wfn
wfn:
	movl $1, %eax
	ret
	.globl walias
walias:
	ret
	.section .note.GNU-stack,"",@progbits
