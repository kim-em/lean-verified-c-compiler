/* In the slice since milestone 4 (original work, Apache-2.0):
   __builtin_trap, on a path not taken and then on one taken, so that the
   program ends by the trap (SIGILL, exit status 132 under the shell), as
   gcc's does. */
static int checked(int x) {
  if (x > 9) __builtin_trap();
  return x;
}
int main(void) {
  int s = 0;
  for (int i = 0; i < 5; i++) s += checked(i);
  if (s != 10) return 1;
  for (int i = 0; i < 12; i++) s += checked(i);
  return s;
}
