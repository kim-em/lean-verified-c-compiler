/* Foreign component of accept/enum-param.c (original work, Apache-2.0):
   calls the unit's definition with each enumeration constant. */
int putchar(int c);
enum e { A, B, C = 9 };
int cb(enum e x);

int main(void) {
  putchar('0' + cb(A)); putchar('0' + cb(B)); putchar('0' + cb(C));
  putchar('\n');
  return 0;
}
