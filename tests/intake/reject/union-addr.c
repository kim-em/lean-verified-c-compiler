/* Outside the slice (original work, Apache-2.0): the address of a
   union's byte member reached through a pointer, kept in a pointer. The
   member's lvalue (hp->x.b[0]) does not name its object from a declared
   one by its syntax (C.rootedLv: below a load of hp), so the block it
   designates may be allocated storage, which has no declared layout:
   there the semantics classifies an access through q by its lvalue's
   syntax, and takes a character access as an access to the
   representation of whatever object holds the byte (C.lvRepr), so
   hp->x.i = (*q = 1) would be undefined, where C17 defines it: q
   designates the member b[0], an object distinct from i (6.2.5p20),
   and 6.5p2 makes undefined only a side effect on a scalar object
   unsequenced with another side effect on it or a value computation
   using its value (docs/C-SEMANTICS.md, Known imprecisions, "A byte
   member reached through a pointer"; decision 72). The address of a
   member of a declared union (&g.b[0]) is admitted: see
   accept/union-addr-rooted.c.
   expect: slice.union-addr */
union u { unsigned i; unsigned char b[4]; };
struct h { union u x; } hv, *hp = &hv;
int main(void) {
  unsigned char *q = &hp->x.b[0];
  *q = 1;
  return hv.x.i == 1 ? 0 : 1;
}
