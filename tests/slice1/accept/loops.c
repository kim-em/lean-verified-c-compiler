/* In the slice: do, for, break and continue (C17 6.8.5, 6.8.6.2,
   6.8.6.3), with blocks left by break and continue and loops nested
   (original work, Apache-2.0). */
static int sum_odd(int n) {
  int s = 0;
  for (int i = 0; i < n; i++) {
    if (i % 2 == 0) continue;
    s += i;
  }
  return s;
}

static int first_over(int limit) {
  int i = 0;
  for (;;) {
    int sq = i * i;
    if (sq > limit) break;
    i++;
  }
  return i;
}

static int digits(unsigned n) {
  int d = 0;
  do {
    d++;
    n /= 10;
  } while (n != 0);
  return d;
}

/* continue in a do loop goes to the condition, whose side effect runs
   on every continue: n counts the evaluations of the condition. */
static int do_continue(void) {
  int i = 0, n = 0, s = 0;
  do {
    i++;
    if (i % 2) continue;
    s += i;
  } while (++n < 6);
  return s * 10 + n;
}

/* No condition, but a step: continue runs the step (so 4 is skipped),
   break skips it (so i stays 6). */
static int for_step_only(void) {
  int s = 0, i;
  for (i = 0; ; ++i) {
    if (i == 3) { i++; continue; }
    if (i == 6) break;
    s += i;
  }
  return s * 10 + i;
}

static int nested(void) {
  int c = 0;
  for (int i = 0; i < 5; i++) {
    int j = 0;
    while (1) {
      if (j == i) break;
      if ((i + j) % 3 == 0) { j++; continue; }
      c += i * j;
      j++;
    }
    do {
      int k = c;
      if (k > 30) break;
      c++;
    } while (c % 4 != 0);
  }
  return c;
}

int main(void) {
  int r = sum_odd(10) + first_over(50) * 100 + digits(0) + digits(12345) * 10;
  int x = 0;
  for (x = 3; x; x--) ;
  do x += 2; while (0);
  if (do_continue() != 126 || for_step_only() != 86) return 1;
  return (r + nested() + x) % 256;
}
