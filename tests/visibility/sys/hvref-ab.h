/* As hvref-a.h, the assembly in a static inline helper that an emitted
   function calls (round 13 of PR #469). */
static inline void dead(void) { __asm__("call h"); }
static void root(void) { dead(); }
