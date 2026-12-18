/* The compiled frames an unwinder passes through (tests/run.sh, unwind
   area): main (gcc, tests/unwind/bt.c) -> top -> f -> g -> h -> bt, with
   top, f, g and h compiled by lean-cc. top and g return early, and top's
   call of f is after that epilogue in address order, so the row at the
   call is the body's restored one (.cfi_remember_state /
   .cfi_restore_state). */
int bt(void);
int h(int x) { int r = bt(); return r + x; }
int g(int x) {
  int a[8];
  if (x < 0) return 0;
  for (int i = 0; i < 8; i++) a[i] = i * x;
  return h(a[x % 8]) + a[1];
}
int f(int x) { return g(x) * 2 + 1; }
int top(int x) { if (x < 0) return -1; return f(x) > 0 ? 0 : 1; }
