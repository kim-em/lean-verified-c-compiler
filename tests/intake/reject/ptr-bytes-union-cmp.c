/* Outside the slice (original work, Apache-2.0; decision 72): a
   relational comparison of pointers read through unions of a pointer
   and an integer, whose only union accesses are the comparison's
   operands, so the refusal is pinned at the relational witness
   (ptr-bytes-union.c has the full program; restriction 3).
   expect: slice.ptr-bytes */
union P { int *p; unsigned long n; };
int f(union P *y, union P *z) { return y->p < z->p; }
