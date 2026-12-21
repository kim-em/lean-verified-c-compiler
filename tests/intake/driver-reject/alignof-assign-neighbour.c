/* Refused (original work, Apache-2.0); issues #980 and #899,
   lean-c-frontend#462. The closest neighbour of alignof-assign.c that the
   pinned frontend folds as GCC does, which differs from it only in its
   NEIGHBOUR branch (see there): __alignof__(*(char *)p) and
   __alignof__(*(p = q)), both 8 in GCC 11 and 14 and in the pinned
   frontend. The driver refuses them for their cast and their assignment
   (driver.alignof-expr, which refuses every expression operand that may
   convert a pointer until the lcf#462 fix). This file moves back to
   accept when the lcf#462 fix is pinned.
   expect: driver.alignof-expr */
#define NEIGHBOUR 1
#include "alignof-assign.c"
