/* In the slice: `int main() { ... }`, an external definition without a
   prototype, equivalent to `int main(void)` (C17 5.1.2.2.1p1, 6.9.1p7;
   original work, Apache-2.0). */
int putchar(int c);

int main() {
  putchar('o');
  putchar('k');
  putchar('\n');
  return 0;
}
