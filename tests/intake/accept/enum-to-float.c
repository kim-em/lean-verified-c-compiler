/* In the slice since docs/design/ENUMS.md E3-ii (formerly
   tests/intake/reject/enum-to-float.c): a parameter of enumerated type
   converted to a floating type, and a result of enumerated type converted
   from one (truncating toward zero, C17 6.3.1.4p1), the conversions being
   in the slice since E3-i (tests/intake/accept/enums-objects.c). Prints
   with putchar only (original work, Apache-2.0). */
int putchar(int c);

enum e { A, B, C = 5 };

double f(enum e x) { return x; }
enum e g(double d) { return (enum e)d; }

int main(void) {
  putchar('0' + (int)f(C));
  putchar('0' + (int)(f(B) + 2.5));
  putchar('0' + g(1.75));
  putchar('0' + g(f(C) + 0.5));
  putchar('\n');
  return 0;
}
