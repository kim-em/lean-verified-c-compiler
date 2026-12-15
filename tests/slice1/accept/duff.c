/* In the slice: a switch that jumps directly into a loop body (Duff's
   device, C17 6.8.4.2 and 6.8.6.1's example of a jump into a block). The
   jump skips the loop's first test, or its for clause 1, but the loop
   then runs on as if its body had been entered in order: the do-while's
   test, the while's test, the for's step and test (PR #69, Codex round 1;
   original work, Apache-2.0). */
static int duff(int *to, int *from, int count) {
  int i = 0;
  int n = (count + 7) / 8;
  switch (count % 8) {
  case 0: do { to[i] = from[i]; i++;
  case 7:      to[i] = from[i]; i++;
  case 6:      to[i] = from[i]; i++;
  case 5:      to[i] = from[i]; i++;
  case 4:      to[i] = from[i]; i++;
  case 3:      to[i] = from[i]; i++;
  case 2:      to[i] = from[i]; i++;
  case 1:      to[i] = from[i]; i++;
          } while (--n > 0);
  }
  return i;
}

/* Into a while body: the test runs after the body, not before it. */
static int into_while(int n) {
  int c = 0;
  switch (n) {
  case 0:
    while (c < 5) {
      c += 10;
  case 1:
      c++;
    }
  }
  return c;
}

/* Into a for body: clause 1 is skipped, the step and the test run. */
static int into_for(int n) {
  int s = 0;
  int i = 100;
  switch (n) {
  case 0:
    for (i = 0; i < 3; i++) {
      s += 10;
  case 1:
      s += i;
    }
  }
  return s * 1000 + i;
}

int main(void) {
  int from[20] = {0};
  int to[20] = {0};
  for (int k = 0; k < 20; k++) from[k] = 3 * k + 1;
  for (int count = 1; count <= 20; count++) {
    for (int k = 0; k < 20; k++) to[k] = -1;
    if (duff(to, from, count) != count) return 1;
    for (int k = 0; k < 20; k++)
      if (to[k] != (k < count ? 3 * k + 1 : -1)) return 2;
  }
  if (into_while(0) != 11 || into_while(1) != 12) return 3;
  if (into_for(0) != 33003 || into_for(1) != 100101) return 4;
  return 42;
}
