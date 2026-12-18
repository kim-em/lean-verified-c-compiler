/* In the slice since #440 PR 3 (original work, Apache-2.0): views of
   pointer storage that slice.ptr-bytes refused until then. A union of
   two or more members holding a pointer is accessed through its members,
   and __builtin_memcpy copies to and from pointer-bearing objects of
   other types, and past a member of a structure holding a pointer. The
   copies are representation copies (C17 7.24.2.1p2, 6.2.6.1p4); the
   copy past a member uses the project's complete-object bound, and the
   provenance results follow the model's TS 6010 reading: a pointer
   copied as its bytes, in order, keeps its provenance, and a pointer
   read from an integer's bytes takes the provenance of the exposed
   object at that address, here its only candidate (reading the pointer member's bytes as an
   integer exposes the object, so the reload finds it). */
int putchar(int c);

union P { int *p; unsigned long n; };
struct S { unsigned long tag; int *p; };

int main(void) {
  int a = 7, b = 11;
  /* A union: a pointer stored, its bytes read as an integer (which
     exposes a), copied to another union as an integer, and read back as
     a pointer. */
  union P x = {0}, y = {0};
  x.p = &a;
  y.n = x.n;
  if (*y.p != 7) return 1;
  *y.p = 8;
  if (a != 8) return 2;
  putchar('u');
  /* A pointer copied into an unsigned long and back, as bytes: its
     fragments in order, so it keeps its provenance. */
  int *q = &b, *r = 0;
  unsigned long n = 0;
  __builtin_memcpy(&n, &q, sizeof n);
  __builtin_memcpy(&r, &n, sizeof r);
  if (r != &b || *r != 11) return 3;
  putchar('m');
  /* A copy through a member's address past the member, in a structure
     holding a pointer: the whole object is copied (the bound is the
     complete object), and the copied pointer is usable. */
  struct S s = { 5, &a }, t = { 0, 0 };
  __builtin_memcpy(&t.tag, &s.tag, sizeof s);
  if (t.tag != 5 || t.p != &a || *t.p != 8) return 4;
  putchar('s');
  /* A copy through a cast to another type below the conversion to
     void *: the bytes of a pointer, through char *, onto a pointer. */
  int *w = 0;
  __builtin_memcpy((char *)&w, (char *)&q, sizeof w);
  if (w != &b || *w != 11) return 5;
  putchar('c');
  /* Intact pointers read through union members, compared relationally
     (6.5.8p5: elements of one array). The ambiguous-pointer comparison
     the guard was for needs a fixed adjacent placement, and is pinned in
     VerifiedCC/C/SemTestsPtrBytes.lean (the operands and Mem.SameObj)
     and VerifiedCC/C/SemTestsPtrBytesRed.lean (boundary_rel and
     boundary_rel_reads, the comparison's step). */
  int arr[2] = {0, 0};
  union P lo = {0}, hi = {0};
  lo.p = &arr[0];
  hi.p = &arr[1];
  if (!(lo.p < hi.p) || hi.p <= lo.p) return 6;
  putchar('r');
  putchar('\n');
  return 0;
}
