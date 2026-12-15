/* In the slice since milestone 4 (original work, Apache-2.0):
   __builtin_trap, on a path not taken and then on one taken. mark (in
   accept-env/trap.c) writes each character unbuffered, so the output,
   "0123456789:T", shows where the program traps: in checked(10), after
   the eleventh mark of the second loop. The program then ends abnormally:
   lean-cc's by SIGILL (its ud2), gcc's by some signal (GCC guarantees
   only abnormal termination); tests/run.sh checks both from the wait
   status. */
void mark(int c);
static int checked(int x) {
  if (x > 9) {
    mark('T');
    __builtin_trap();
  }
  return x;
}
int main(void) {
  int s = 0;
  for (int i = 0; i < 5; i++) s += checked(i);
  if (s != 10) return 1;
  for (int i = 0; i < 12; i++) {
    mark(48 + i);
    s += checked(i);
  }
  return s;
}
