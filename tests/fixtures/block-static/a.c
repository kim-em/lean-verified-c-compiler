/* Copyright (c) 2026 Lean FRO, LLC.
   Released under the Apache License 2.0; see LICENSE and NOTICE. */
/* Block-static fixture, unit A. Both units have a block-scope static
   `next` in a function of the same name `step` (internal linkage), and
   the frontend names both `next.0`: two objects (C17 6.2.2p6, 6.2.4p3),
   labelled with their units' tags (`tag.next.0`), so that the linked
   image keeps them apart, in code and in each unit's data relocation
   `static int *p = &next;` (`p.1`). Compiled by lean-cc through the verified
   pipeline (tests/run.sh). */
int putchar(int c);
int step_b(void);

static void print_int(int n) {
  if (n >= 10) print_int(n / 10);
  putchar('0' + n % 10);
}

static int step(void) {
  static int next = 10;
  static int *p = &next;
  return (*p)++;
}

int main(void) {
  int i;
  for (i = 0; i < 3; i++) {
    print_int(step());
    putchar(' ');
    print_int(step_b());
    putchar('\n');
  }
  return step() - 13;
}
