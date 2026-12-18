/* Outside the slice (original work, Apache-2.0): a pointer read through
   a union from an integer's bytes. The semantics gives it the
   provenance of an integer-to-pointer conversion, which is ambiguous
   when the address is both one past a and the start of b; since #440
   PR 2 a relational comparison of two such reloads, distinct ambiguities
   with the same candidates, is defined as TS 6010's user disambiguation
   defines it (docs/C-SEMANTICS.md, Restrictions, 3). The slice still
   refuses a member access to a union of two or more members that holds
   a pointer.
   expect: slice.ptr-bytes */
int a[1], b[1];
union P { int *p; unsigned long n; };
int main(void) {
  union P x = {0}, y = {0}, z = {0};
  x.p = a + 1;
  y.n = x.n;
  z.n = x.n;
  return y.p < z.p;
}
