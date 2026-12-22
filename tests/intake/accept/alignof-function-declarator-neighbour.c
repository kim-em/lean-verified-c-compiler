/* Original work, Apache-2.0; issues #980 and #1417. The closest neighbour
   of driver-reject/alignof-function-declarator.c that the pinned frontend
   folds as GCC does, which differs from it only in its NEIGHBOUR branch
   (see there): aligned(1) in the parenthesised declarator, so
   __alignof__(g) is 1 and __alignof__(*g) + __alignof__(*&g) is 2 in GCC
   11 and 14 and in the pinned frontend. */
#define NEIGHBOUR 1
#include "../driver-reject/alignof-function-declarator.c"
