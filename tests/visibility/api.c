/* The unit of the visibility fixture (issue #245), compiled with
   -fvisibility=hidden as Lake compiles: `api` keeps the default
   visibility, as Lean's LEAN_EXPORT gives it, `helper` is declared hidden and defined by
   lib.c, `counter`, `tail`, `inner`, `outer` and `main` are hidden by
   the flag, and `twice` and `twice2` are internal (`twice2` with a
   visibility attribute, which GCC ignores on an internal symbol).
   `foreign_call` is a gcc object's (foreign.c), which calls the hidden
   `helper` in the same image. */
#define LEAN_EXPORT __attribute__((visibility("default")))
__attribute__((visibility("hidden"))) int helper(int x);
LEAN_EXPORT int api(int x);
int foreign_call(void);
int counter = 3;
static int twice(int x) { return 2 * x; }
static __attribute__((visibility("hidden"))) int twice2(int x) { return x + x; }
LEAN_EXPORT int api(int x) { return helper(x) + twice(counter) - twice2(0); }
/* Calls in tail position of hidden functions, defined in another unit
   (`helper`) and in this one (`inner`, in the same section): GNU as
   would resolve, and could shorten, a direct `jmp` to a hidden global
   of the same section, so the compiler must not emit one (checked on
   the assembly, and by the image check's byte comparison at -O0 and
   -O2). */
int tail(int x) { return helper(x); }
int inner(int x) { return x - 1; }
int outer(int x) { return inner(x + 1); }
/* 8 + 3 + 1 + 11 */
int main(void) { return api(1) + tail(2) + outer(1) + foreign_call(); }
