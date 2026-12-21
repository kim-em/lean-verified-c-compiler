/* In the slice: automatic objects declared without an initialiser that
   hold a union every member of which covers all of it (a single integer,
   pointer, float or double of the union's size, at offset 0): a union of
   two pointers inside a structure, as glibc's struct sigaction holds its
   handlers, filled member by member; a union of unsigned and float read
   through the member not stored; and an array of unions of long and
   pointer filled through a pointer. Each store writes every byte of the
   union, so no byte is left indeterminate by C17 6.2.6.1p7 (original
   work, Apache-2.0). */
int putchar(int c);

union handler { int *plain; long *info; };
struct act { union handler h; unsigned long mask[4]; int flags; void *restorer; };
union bits { unsigned u; float f; };
union word { long l; char *p; };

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
  hex((unsigned long)(b.f > 3.0f && b.f < 3.5f));

  union word w[3];
  fill(w, 3);
  hex((unsigned long)(w[0].l + w[1].l + w[2].l));
  w[1].p = (char *)&target;
  hex((unsigned long)(*(int *)w[1].p));
  return 0;
}
