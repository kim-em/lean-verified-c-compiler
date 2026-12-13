/* Two-translation-unit fixture, unit A (original work, Apache-2.0).
   Exercises: integers, initialised and zero-initialised globals,
   internal linkage, recursion, calls across units, and an external call
   (putchar from the C library, or tests/freestanding/putchar.c in a
   freestanding link). Compiled by lean-cc through the verified pipeline
   (tests/run.sh). */
int putchar(int c);
extern int counter;
int bump(int x);

int table[4] = {10, 20, 30, 40};
int total;

static void print_int(int n) {
  if (n < 0) {
    putchar(45);
    n = 0 - n;
  }
  if (n >= 10) {
    print_int(n / 10);
  }
  putchar(48 + n % 10);
}

int main(void) {
  int i = 0;
  while (i < 4) {
    total = total + bump(table[i]);
    i = i + 1;
  }
  print_int(total);
  putchar(10);
  print_int(counter);
  putchar(10);
  print_int(-7 / 2);
  putchar(10);
  return counter % 256;
}
