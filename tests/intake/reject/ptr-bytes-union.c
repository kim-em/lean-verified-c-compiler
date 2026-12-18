/* Outside the slice (original work, Apache-2.0): a pointer read through
   a union from an integer's bytes. The semantics gives it the
   provenance of an integer-to-pointer conversion, which is ambiguous
   when the address is both one past a and the start of b, and a
   relational comparison of two different unresolved ambiguous pointers
   is undefined there (docs/C-SEMANTICS.md, Restrictions, 3), where
   TS 6010's user disambiguation defines it (decision 72). The slice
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
