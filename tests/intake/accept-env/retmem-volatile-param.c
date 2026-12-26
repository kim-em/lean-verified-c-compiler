/* Foreign component of accept/retmem-volatile-param.c (original work,
   Apache-2.0): calls the unit's definition, whose structure result is
   returned in memory, with its volatile parameter, and checks every field
   of the result, one letter per check (y or n). */
int putchar(int c);
struct S { long a, b, c; };
struct S f(long x);

static int bad;
static void check(int ok) { putchar(ok ? 'y' : 'n'); bad += !ok; }

int main(void) {
  struct S s = f(7);
  check(s.a == 7); check(s.b == 8); check(s.c == 9);
  putchar('\n');
  return bad;
}
