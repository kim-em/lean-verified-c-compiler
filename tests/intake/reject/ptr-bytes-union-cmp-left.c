/* Outside the slice (original work, Apache-2.0; decision 72): a
   relational comparison whose only union access is its left operand,
   a pointer read through a union of a pointer and an integer, so the
   refusal is pinned at that operand (ptr-bytes-union-cmp-right.c, the
   right operand; ptr-bytes-union-cmp.c, both; restriction 3).
   expect: slice.ptr-bytes */
union P { int *p; unsigned long n; };
int f(union P *y, int *q) { return y->p < q; }
