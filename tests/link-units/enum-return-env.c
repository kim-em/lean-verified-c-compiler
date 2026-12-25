/* Foreign component of tests/link-units/enum-return.c (original work, Apache-2.0):
   defines the external function, returning A and then B, and calls the
   unit's f. */
int putchar(int c);
enum e { A, B };
static int n;
enum e get(void) { return n++ ? B : A; }
int f(void);

int main(void) {
  putchar('0' + f());
  putchar('0' + n);
  putchar('\n');
  return 0;
}
