/* Copyright (c) 2026 Lean FRO, LLC.
   Released under the Apache License 2.0; see LICENSE and NOTICE. */
/* Union-order fixture, unit A. The two units declare `union U` with its
   members in different orders, the unnamed one included: compatible types
   (C17 6.2.7p1, which pairs the members of unions by name, not by
   position). This unit stores to members and unit B reads them through
   its declaration. Compiled by lean-cc through the verified pipeline
   (tests/run.sh). */
int putchar(int c);

union U {
  int i;
  struct { short lo; short hi; } s;
  struct { long y; };
};

int read_i(union U *p);
int read_hi(union U *p);
long read_y(union U *p);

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
  union U a = {0};
  union U b = {0};
  union U c = {0};
  a.i = 1234;
  b.s.hi = 56;
  c.y = 78;
  print_int(read_i(&a));
  putchar(10);
  print_int(read_hi(&b));
  putchar(10);
  print_int((int)read_y(&c));
  putchar(10);
  return 3;
}
