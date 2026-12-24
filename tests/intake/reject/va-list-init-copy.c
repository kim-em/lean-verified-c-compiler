/* Outside the slice (original work, Apache-2.0): va_copy from a va_list
   its declaration's initialiser wrote, which va_start never initialised
   (C17 7.16.1.2p2), and va_arg on the copy, whose bytes are the
   initialiser's.
   expect: slice.va-list-init */
#include <stdarg.h>
int main(int argc, char **argv) {
  va_list src = {{0, 48, 0, argv[0]}};
  va_list ap;
  va_copy(ap, src);
  int r = va_arg(ap, int);
  va_end(ap);
  return r & 1;
}
