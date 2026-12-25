/* Two units sharing a GNU enumeration with a constant outside `int`
   (docs/design/ENUMS.md E3b; with enum-wide-b.c, original work,
   Apache-2.0): a call between the link's own units passes and returns
   one, and a global of the other unit holds one. Nothing depends on the
   type of a constant that fits `int`, so GCC 11 and 14 agree. Exits 0
   after printing 1099511627777 2199023255552. */
int putchar(int c);

enum big { ONE = 1, HUGE = 1UL << 40 };

enum big bump(enum big b);
extern enum big shared;

static void put_u(unsigned long v) {
  char buf[20];
  int i = 0;
  do { buf[i++] = (char)('0' + v % 10); v /= 10; } while (v != 0);
  while (i > 0) putchar(buf[--i]);
}

int main(void) {
  put_u(bump(HUGE));
  putchar(' ');
  put_u(shared + HUGE);
  putchar('\n');
  return 0;
}
