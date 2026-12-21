/* In the slice (original work, Apache-2.0): `main` as a K&R definition
   with `argc` and `argv`, equivalent to `int main(int argc, char *argv[])`
   (C17 5.1.2.2.1p1, p2, 6.9.1p6). Linked with the C library only
   (tests/run.sh, accept-libc): a freestanding link's `main` takes no
   arguments (docs/DRIVER.md). Run with no arguments: argc is 1, argv[0]
   is the program's name and argv[argc] a null pointer (5.1.2.2.1p2).
   calls (one name per call site): printf puts */
#include <stdio.h>

int main(argc, argv)
  int argc;
  char **argv;
{
  printf("%d\n", argc);
  puts(argv[0] != 0 ? "named" : "unnamed");
  return argv[argc] != 0;
}
