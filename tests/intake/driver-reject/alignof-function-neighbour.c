/* Refused (original work, Apache-2.0); issues #980 and #899,
   lean-c-frontend#462. The closest neighbour of alignof-function.c that
   the pinned frontend folds as GCC does, which differs from it only in
   its NEIGHBOUR branch (see there): __alignof__(&g) (8),
   __alignof__(*(char *)g) (1) and __alignof__(f) (1). The driver refuses
   it for the cast (driver.alignof-expr, which refuses every expression
   operand with a cast until the lcf#462 fix); the queries without one
   are accept/alignof-function-cast-free.c. This file moves back to
   accept when the lcf#462 fix is pinned.
   expect: driver.alignof-expr */
#define NEIGHBOUR 1
#include "alignof-function.c"
