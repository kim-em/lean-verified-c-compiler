/* Outside the slice (original work, Apache-2.0): a va_list written by its
   declaration's initialiser, whose reg_save_area names an argument string
   the environment owns. Only va_start and va_copy make a list fit for
   va_arg (C17 7.16.1.1p2), so this va_arg is undefined; the semantics,
   which reads the list by its bytes and an environment's area without a
   record (VaEnvArea), would define it whenever the selected load succeeds
   (argc > 0, and the string long enough for it) (decision 72).
   expect: slice.va-list-init */
#include <stdarg.h>
int main(int argc, char **argv) {
  va_list ap = {{0, 48, 0, argv[0]}};
  int r = va_arg(ap, int);
  return r & 1;
}
