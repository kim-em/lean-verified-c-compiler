/* Outside the slice (original work, Apache-2.0): glibc's <alloca.h> makes
   `alloca` a macro for `__builtin_alloca`, which the frontend elaborates
   as its Builtin.alloca node (lean-c-frontend#365). The semantics has no
   rule for that node until milestone 9, and the driver's frontend profile
   refuses it during elaboration (class alloca), before the slice check,
   which refuses it too (slice.builtin). The #error makes the test fail
   if the header does not define the macro, so that the refusal is the
   macro's, not that of the header's declaration of alloca.
   expect: profile.alloca (frontend) */
#include <alloca.h>
#ifndef alloca
#error "<alloca.h> does not define alloca as a macro"
#endif
int main(void) {
    char *p = alloca(4);
    p[0] = 1;
    return p[0];
}
