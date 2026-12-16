/* Original work, Apache-2.0. A compound assignment whose right operand
   writes the left operand before a sequence point that precedes a call
   (C17 6.5.17p2, 6.5.13p4, 6.5.14p4, 6.5.15p4, 6.5.2.2p10, 6.5.16.2p3):
   the sequence point orders the write before the call, and the compound
   assignment, a single evaluation with respect to the call whose store
   needs its value, comes after it. So each is defined, and reads the
   left operand's new value. ext_four is defined in
   accept-env/compound-seq-call.c, so one call returns from the
   environment. */
int ext_four(void);
static int four(void) { return 4; }
int main(void) {
  int x = 1;
  x += (x = 3, four());
  if (x != 7) return 1;
  x = 1;
  x += (x = 3) && four();
  if (x != 4) return 2;
  x = 1;
  x += (x = 0) || four();
  if (x != 1) return 3;
  x = 1;
  x += (x = 3) ? four() : 0;
  if (x != 7) return 4;
  x = 1;
  x += ((x = 3, four()), 1);
  if (x != 4) return 5;
  x = 1;
  x += (x = 3, ext_four());
  if (x != 7) return 6;
  int a[2] = {1, 2};
  int *p = a;
  p += (p = a + 1, four() - 4);
  if (*p != 2) return 7;
  return 42;
}
