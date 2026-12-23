/* Original work, Apache-2.0; issues #980 and #1135. The closest
   neighbour of driver-reject/alignof-assign-effect.c that the pinned
   frontend folds as GCC does, which differs from it only in its
   NEIGHBOUR branch (see there): __alignof__(*(char *)p) and
   __alignof__(*(p += (i = 0))), both 8 in GCC 11 and 14 and in the
   pinned frontend. */
#define NEIGHBOUR 1
#include "../driver-reject/alignof-assign-effect.c"
