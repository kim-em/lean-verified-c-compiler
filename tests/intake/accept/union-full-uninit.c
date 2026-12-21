/* In the slice: automatic objects declared without an initialiser that
   hold a union every member of which covers all of it (a single integer,
   pointer, float or double of the union's size, at offset 0): a union of
   two pointers inside a structure, as glibc's struct sigaction holds its
   handlers, filled member by member; a union of unsigned and float read
   through the member not stored; an array of unions of long and pointer
   filled through a pointer; one-byte and two-byte unions of character
   and short types; and a union declared after a goto's or a switch's
   dispatch, stored after the jump. The exact condition is
   Slice.unionFull. Each store here writes every byte of the union, so
   the set of bytes C17 6.2.6.1p7 leaves unspecified (those outside the
   member stored) is empty (original work, Apache-2.0). */
int putchar(int c);

union handler { int *plain; long *info; };
struct act { union handler h; unsigned long mask[4]; int flags; void *restorer; };
union bits { unsigned u; float f; };
union word { long l; char *p; };
union small { unsigned char c; signed char s; char p; };
union half { short s; unsigned short t; };

static void hex(unsigned long v) {
  for (int i = 60; i >= 0; i -= 4) {
    unsigned d = (unsigned)(v >> i) & 15u;
    putchar(d < 10 ? '0' + d : 'a' + (d - 10));
  }
  putchar('\n');
}

static int target = 7;

static void fill(union word *w, int n) {
  for (int i = 0; i < n; i++) w[i].l = 0x1000L * (i + 1);
}

static unsigned jump(int c) {
  if (c) goto l;
  union bits v;
l:
  v.u = 0x11u + (unsigned)c;
  return v.u;
}

static unsigned pick(int c) {
  switch (c) {
    union bits v;
  case 1:
    v.u = 0x21u;
    return v.u;
  case 2:
    v.f = 2.0f;
    return v.u;
  }
  return 0;
}

int main(void) {
  struct act a;
  a.h.plain = &target;
  for (int i = 0; i < 4; i++) a.mask[i] = 0;
  a.flags = 4;
  a.restorer = 0;
  hex((unsigned long)(*(int *)a.h.info == 7));
  hex((unsigned long)a.flags + a.mask[3]);

  union bits b;
  b.f = 1.0f;
  hex(b.u);
  b.u = 0x40490fdbu;
  hex((unsigned long)(b.f == 3.14159274f));

  union word w[3];
  fill(w, 3);
  hex((unsigned long)w[0].l);
  hex((unsigned long)w[1].l);
  hex((unsigned long)w[2].l);
  w[1].p = (char *)&target;
  hex((unsigned long)(*(int *)w[1].p));

  union small c;
  c.s = -2;
  hex((unsigned long)c.c);
  c.p = 'A';
  hex((unsigned long)c.c);
  union half h;
  h.s = -3;
  hex((unsigned long)h.t);

  hex((unsigned long)jump(0));
  hex((unsigned long)jump(1));
  hex((unsigned long)pick(1));
  hex((unsigned long)pick(2));
  hex((unsigned long)pick(3));
  return 0;
}
