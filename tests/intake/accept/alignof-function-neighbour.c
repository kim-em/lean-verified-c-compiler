/* Original work, Apache-2.0; issue #980. The closest neighbour of
   driver-reject/alignof-function.c that the pinned frontend folds as GCC
   does, which differs from it only in its NEIGHBOUR branch (see there):
   __alignof__(&g) (8), __alignof__(*(char *)g) (1) and __alignof__(f)
   (1), as GCC 11 and 14 and the pinned frontend give them. */
#define NEIGHBOUR 1
#include "../driver-reject/alignof-function.c"
