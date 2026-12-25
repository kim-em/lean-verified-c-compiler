/* The other unit of enum-wide-a.c (docs/design/ENUMS.md E3b; original
   work, Apache-2.0). */
enum big { ONE = 1, HUGE = 1UL << 40 };

enum big shared = 1UL << 40; /* no identifier: Driver/BoolInit.lean, `scopeHazard` */

enum big bump(enum big b) { return b + ONE; }
