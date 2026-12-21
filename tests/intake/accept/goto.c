/* In the slice: labels and goto (C17 6.8.6.1): forward and backward
   jumps, out of blocks and loops, into blocks (entering the scope of an
   object without an initialiser, which is then indeterminate until it is
   assigned), into a loop body and into a switch body, a label on a
   label, a jump back that keeps the objects of the blocks around it, and
   one to a label past declarations without an initialiser, which it
   does not reach again (original work, Apache-2.0). */

/* A loop made of a backward goto: x keeps its value across the jump. */
static int count(int n) {
  int x = 0;
again:
  x++;
  if (x < n) goto again;
  return x;
}

/* Back to a label past the declarations of c and len, which have no
   initialiser: the jump does not reach them again (C17 6.8p3), so they
   keep their values (a tokenizer's skip-whitespace loop). */
static int skip(const char *s) {
  int c;
  int len;
  len = 0;
skipwhite:
  c = *s;
  if (c == ' ') {
    s++;
    len++;
    goto skipwhite;
  }
  return len * 10 + (c == 'x');
}

/* Out of nested loops. */
static int find(int target) {
  int r = -1;
  for (int i = 0; i < 10; i++) {
    for (int j = 0; j < 10; j++) {
      if (i * 10 + j == target) {
        r = i * 100 + j;
        goto done;
      }
    }
  }
done:
  return r;
}

/* Into a block, past a declaration without an initialiser. */
static int into_block(int n) {
  int r = 0;
  if (n) goto in;
  r = 100;
  {
    int y;
  in:
    y = n + 1;
    r += y;
  }
  return r;
}

/* Into a loop body: the loop runs on after the jump. */
static int into_loop(int n) {
  int s = 0;
  int i = 5;
  if (n) goto body;
  for (i = 0; i < 3; i++) {
    s += 10;
  body:
    s += i;
  }
  return s * 100 + i;
}

/* Into a switch body, and out of it. */
static int into_switch(int n) {
  int r = 0;
  if (n > 5) goto mid;
  switch (n) {
  case 1:
    r = 1;
  mid:
    r += 20;
    break;
  default:
    r = 300;
    goto out;
  }
  r += 4000;
out:
  return r;
}

/* Two labels on one statement, and a forward jump over code. */
static int labels(int n) {
  int r = 1;
  if (n == 1) goto a;
  if (n == 2) goto b;
  r = 50;
a:
b:
  r += 2;
  return r;
}

int main(void) {
  if (count(5) != 5 || count(0) != 1) return 1;
  if (find(37) != 307 || find(100) != -1) return 2;
  if (into_block(0) != 101 || into_block(4) != 5) return 3;
  if (into_loop(0) != 3303 || into_loop(1) != 506) return 4;
  if (into_switch(1) != 4021 || into_switch(7) != 4020 || into_switch(3) != 300) return 5;
  if (labels(1) != 3 || labels(2) != 3 || labels(0) != 52) return 6;
  if (skip("   x") != 31 || skip("y") != 0) return 7;
  return 42;
}
