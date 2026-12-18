/* The unit of the visibility fixture (issue #245), compiled with
   -fvisibility=hidden as Lake compiles: `api` keeps the default
   visibility, as Lean's LEAN_EXPORT gives it (the unit's only explicit
   visibility, as in Lean's generated C: lean-cc admits one per unit,
   Driver.VisAttr), `helper` is declared plainly and defined hidden by
   lib.c, `counter`, `tail`, `inner`, `outer` and `main` are hidden by
   the flag, and `twice` is internal. `foreign_call` is a gcc object's
   (foreign.c), which calls the hidden `helper` in the same image. */
#define LEAN_EXPORT __attribute__((visibility("default")))
int helper(int x);
LEAN_EXPORT int api(int x);
int foreign_call(void);
int counter = 3;
static int twice(int x) { return 2 * x; }
LEAN_EXPORT int api(int x) { return helper(x) + twice(counter); }
/* Calls in tail position of hidden functions, defined in another unit
   (`helper`) and in this one (`inner`, in the same section): GNU as
   would resolve, and could shorten, a direct `jmp` to a hidden global
   of the same section, so the compiler must not emit one (checked on
   the assembly, and by the image check's comparison of the C units'
   modelled bytes at -O0 and -O2; foreign.o is opaque to it). */
int tail(int x) { return helper(x); }
int inner(int x) { return x - 1; }
int outer(int x) { return inner(x + 1); }
/* 8 + 3 + 1 + 11 */
int main(void) { return api(1) + tail(2) + outer(1) + foreign_call(); }
