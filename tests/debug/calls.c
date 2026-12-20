/* The compiled frames of the debug area's gdb tests (tests/debug/run.sh):
   main (main.c) -> f -> g -> h, each call on its own line, so that a
   backtrace names a line per frame. The line numbers are run.sh's. */
int sink;
int h(int x) {
  sink = x;
  return x + 1;
}
int g(int x) {
  int y = h(x * 2);
  return y + 3;
}
int f(int x) {
  int z = g(x + 5);
  return z * 7;
}
