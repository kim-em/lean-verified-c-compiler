/* Outside the slice: a copy, through a pointer, of a union whose
   ordinary member shares bytes with another member's volatile flexible
   array member (original work, Apache-2.0). The C semantics judges such
   a copy by the bytes, so `v = *p` with `p = &u` is undefined there,
   stricter than C17 6.7.2.1p18, which leaves the flexible array member
   out of the copy (docs/C-SEMANTICS.md; union_ptr_copy_flex_bytes); the
   slice keeps flexible array members and volatile members out
   (Slice.memberOk).
   expect: slice.type */
struct sf { _Alignas(4) char a; char b; volatile unsigned char tail[]; };
union uf { struct sf s; unsigned i; };
unsigned f(void) {
  union uf u = {0};
  union uf *p = &u;
  union uf v = *p;
  return v.i;
}
