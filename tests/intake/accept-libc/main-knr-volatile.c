/* In the slice since K&R option B (original work, Apache-2.0): `main` as
   a K&R definition with a volatile `argc` (C17 5.1.2.2.1p1, 6.9.1p10:
   received as an int and stored at entry by a volatile write). Linked
   with the C library only (tests/run.sh, accept-libc). Run with no
   arguments: argc is 1 (5.1.2.2.1p2).
   calls (one name per call site): printf */
#include <stdio.h>

int main(argc, argv)
  volatile int argc;
  char **argv;
{
  printf("%d\n", argc);
  return argv[argc] != 0;
}
