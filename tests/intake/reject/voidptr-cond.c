/* Outside the slice (original work, Apache-2.0): a character view of a
   pointer chosen by a conditional whose arms point to a member and to
   another member's representation. The semantics classifies the access
   before the arm is chosen, so it would flag it for either choice (C17
   6.5.15p4 evaluates only one): refused until subobject provenance
   (ledger decision 52).
   expect: slice.expr */
union u { unsigned i; char c; };
union u g;
int f(int k) { return ((g.i = 2) != 0) + *(char *)(k ? (void *)&g.c : (void *)&g.i); }
