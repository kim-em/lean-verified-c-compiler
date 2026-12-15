/* Outside the first slice (original work, Apache-2.0): a bit count in a
   case label, which lean-c-frontend does not fold to a constant (see
   builtin-static.c).
   expect: const.not-constant (frontend) */
int f(unsigned x) { switch (x) { case __builtin_popcount(3u): return 1; } return 0; }
