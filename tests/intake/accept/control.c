/* In the first slice: int arithmetic, if/else, while, logical and
   conditional operators, compound assignment, ++/--, the comma operator,
   casts to void and to int (original work, Apache-2.0). */
static int fib(int n) {
  int a = 0, b = 1;
  while (n > 0) {
    int t = a + b;
    a = b;
    b = t;
    n--;
  }
  return a;
}

int main(void) {
  int s = 0, i = 0;
  while (i < 10) {
    if (i % 2 == 0 && !(i == 4) || i == 9) s += i; else s -= 1;
    s = s << 1 >> 1;
    s ^= ~i & 3 | 4;
    i = (s, i + 1);
  }
  (void)fib(3);
  return (int)(fib(10) == 55 ? s * 0 : 1) - -0;
}
