/* main for tests/debug/calls.c (tests/debug/run.sh). */
int f(int);
int main(void) {
  int r = f(1);
  return r == 112 ? 0 : 1;
}
