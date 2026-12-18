/* Outside the slice (original work, Apache-2.0): a pointer made by
   __builtin_memcpy from an integer's bytes, which gives it the
   provenance of an integer-to-pointer conversion, as through a union
   (ptr-bytes-union.c; docs/C-SEMANTICS.md, Restrictions, 3; decision
   72). The slice refuses a copy to or from an object holding a pointer
   other than between objects of the same type (up to qualifiers, the
   same slice type) in a multiple of its size, and a copy through a
   member's address that extends past the member, within a structure or
   union holding a pointer (the whole-object reading of
   7.24.2.1p2; that range rule is tested by the &s.tag guards of
   tests/lean/StructsTests.lean, d72_ptr_bytes_range). This fixture
   checks the pointee-type rule only (8 bytes of a long into an int *);
   ptr-bytes-union.c has a relational witness.
   expect: slice.ptr-bytes */
int a;
long n = 5;
int main(void) {
  int *q;
  __builtin_memcpy(&q, &n, 8);
  return q == &a;
}
