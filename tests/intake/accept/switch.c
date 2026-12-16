/* In the slice: switch, case and default (C17 6.8.4.2), with fall
   through, default first or last or absent, several labels on one
   statement, nested
   switches, break and continue inside a switch, blocks entered by the
   jump to a label, and controlling expressions of several integer
   types (original work, Apache-2.0). */
static int classify(int n) {
  int r = 0;
  switch (n) {
  case 0:
    r = 10;
    break;
  case 1:
  case 2:
    r = 20;
  case 3:
    r += 3;
    break;
  case 4:
  case 5:
  case 6:
    r = 40 + n;
    break;
  default:
    r = -1;
  }
  return r;
}

/* The default label first: a match later in the body still wins. */
static int default_first(int n) {
  switch (n) {
  default:
    return 7;
  case 5:
    return 5;
  }
}

/* No match and no default: none of the body runs. */
static int no_match(int n) {
  int r = 1;
  switch (n) {
  case 1:
    r = 2;
  }
  return r;
}

/* An object declared in the body without an initialiser, before the
   labels: the jump enters its scope, and the code after the label
   assigns it. */
static int decl_before(int n) {
  switch (n) {
    int t;
  case 1:
    t = 4;
    return t * 2;
  default:
    t = 3;
    return t;
  }
}

/* The jump enters a block to a label inside it; the block's own
   initialised object is declared after the label. */
static int into_block(int n) {
  int s = 0;
  switch (n) {
  case 0: {
  case 1:;
    int k = n + 1;
    s = k * 10;
    break;
  }
  case 2:
    s = 99;
  }
  return s;
}

/* break leaves the switch, not the loop; continue goes to the loop. */
static int in_loop(void) {
  int s = 0;
  for (int i = 0; i < 8; i++) {
    switch (i % 4) {
    case 0:
      continue;
    case 1:
      s += 1;
      break;
    case 2:
      s += 10;
    default:
      s += 100;
    }
    s += 1000;
  }
  return s;
}

/* A loop inside a switch: break leaves the loop only. */
static int loop_in(int n) {
  int c = 0;
  switch (n) {
  case 3:
    while (1) {
      c++;
      if (c == n) break;
    }
    c += 50;
    break;
  default:
    c = -5;
  }
  return c;
}

/* Nested switches: the inner labels are the inner switch's. */
static int nested(int a, int b) {
  switch (a) {
  case 1:
    switch (b) {
    case 1:
      return 11;
    case 2:
      break;
    default:
      return 19;
    }
    return 12;
  case 2:
    return 20;
  }
  return 0;
}

/* Controlling expressions of other types: promoted, and the case values
   converted to the promoted type. */
static int types(unsigned char c, long l, unsigned u, short h) {
  int r = 0;
  switch (c) {
  case 255: r += 1; break;
  case 0: r += 2; break;
  }
  switch (l) {
  case -3000000000L: r += 10; break;
  case 3000000000L: r += 20; break;
  }
  switch (u) {
  case 4294967295u: r += 100; break;
  case 0: r += 200; break;
  }
  switch (h) {
  case -1: r += 1000; break;
  default: r += 2000;
  }
  return r;
}

/* Nested switches of different controlling types (C17 6.8.4.2p5): each
   case value is converted to its own switch's promoted type, so the inner
   `case -1` is UINT_MAX and is checked against the inner switch only. */
static int mixed(int i, unsigned u) {
  switch (i) {
  case -1:
    switch (u) {
    case -1: return 10;
    default: return 11;
    }
  default: return 12;
  }
}

/* A switch whose body is a single statement. */
static int single(int n) {
  switch (n)
  case 7:
    return 1;
  return 0;
}

int main(void) {
  int r = 0;
  for (int i = -1; i < 8; i++) r = r * 3 + classify(i);
  if (classify(2) != 23 || classify(1) != 23 || classify(3) != 3 || classify(5) != 45) return 1;
  if (default_first(5) != 5 || default_first(6) != 7) return 2;
  if (no_match(0) != 1 || no_match(1) != 2) return 3;
  if (decl_before(1) != 8 || decl_before(9) != 3) return 4;
  if (into_block(0) != 10 || into_block(1) != 20 || into_block(2) != 99 || into_block(3) != 0) return 5;
  if (in_loop() != 6422) return 6;
  if (loop_in(3) != 53 || loop_in(1) != -5) return 7;
  if (nested(1, 1) != 11 || nested(1, 2) != 12 || nested(1, 3) != 19 || nested(2, 0) != 20 || nested(3, 0) != 0) return 8;
  if (types(255, -3000000000L, 4294967295u, -1) != 1111) return 9;
  if (types(0, 3000000000L, 0, 5) != 2222) return 10;
  if (single(7) != 1 || single(6) != 0) return 11;
  if (mixed(-1, ~0u) != 10 || mixed(-1, 0u) != 11 || mixed(0, ~0u) != 12) return 12;
  return (r % 200) + 12;
}
