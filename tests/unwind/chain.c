/* The compiled frames an unwinder passes through (tests/run.sh, unwind
   area): main -> f -> g -> h -> bt, with h, g and f compiled by lean-cc.
   g has an early return, so its body's code after that epilogue needs
   the restored rows (.cfi_remember_state / .cfi_restore_state). */
int bt(void);
int h(int x) { int r = bt(); return r + x; }
int g(int x) {
  int a[8];
  if (x < 0) return 0;
  for (int i = 0; i < 8; i++) a[i] = i * x;
  return h(a[x % 8]) + a[1];
}
int f(int x) { return g(x) * 2 + 1; }
int main(void) { return f(1) > 0 ? 0 : 1; }
