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
  return (r + nested() + x) % 256;
}
