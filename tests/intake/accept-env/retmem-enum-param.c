/* Foreign component of accept/retmem-enum-param.c (original work,
   Apache-2.0): calls the unit's definition, whose structure result is
   returned in memory, with an enumerated parameter and 20 long ones, and
   checks every field of the result, one letter per check (y or n). */
int putchar(int c);
enum E { E0, E1, E2 };
struct S { long a, b, c; };
struct S f(enum E e, long a0, long a1, long a2, long a3, long a4, long a5, long a6, long a7, long a8, long a9,
           long a10, long a11, long a12, long a13, long a14, long a15, long a16, long a17, long a18, long a19);

static int bad;
static void check(int ok) { putchar(ok ? 'y' : 'n'); bad += !ok; }

int main(void) {
  struct S s = f(E2, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20);
  check(s.a == 2); check(s.b == 20); check(s.c == 5004);
  putchar('\n');
  return bad;
}
