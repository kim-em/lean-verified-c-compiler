/* In the slice since #1679 (original work, Apache-2.0): `main` as
   a K&R definition with a volatile `argc` (C17 5.1.2.2.1p1, 6.9.1p10:
   received as an int and stored at entry by a volatile write). Linked
   with the C library only (tests/run.sh, accept-libc). C17 5.1.2.2.1p2
   guarantees only a nonnegative argc and argv[argc] null; the harness
   runs it on Linux with no arguments, so argc is 1 (the program
   name).
   calls (one name per call site): printf */
#include <stdio.h>

int main(argc, argv)
  volatile int argc;
  char **argv;
{
  printf("%d\n", argc);
  return argv[argc] != 0;
}
