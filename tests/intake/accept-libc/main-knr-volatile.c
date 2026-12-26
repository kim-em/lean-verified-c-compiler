/* In the slice since #1679 (original work, Apache-2.0): `main` as
   a K&R definition with a volatile `argc` (C17 5.1.2.2.1p1; received as
   an int and converted on entry, 6.9.1p10, the store a volatile access
   under the volatile-access profile, 6.7.3p8). Linked
   with the C library only (tests/run.sh, accept-libc). C17 5.1.2.2.1p2
   permits argc == 0 and requires argv[argc] to be null; the harness
   runs it on Linux with no arguments, which supplies the program name,
   so argc is 1.
   calls (one name per call site): printf */
#include <stdio.h>

int main(argc, argv)
  volatile int argc;
  char **argv;
{
  printf("%d\n", argc);
  return argv[argc] != 0;
}
