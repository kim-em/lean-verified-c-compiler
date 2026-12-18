/* The unit of the visibility fixture (issue #245), compiled with
   -fvisibility=hidden as Lake compiles: `api` is exported as Lean's
   LEAN_EXPORT exports, `helper` is declared hidden and defined by
   lib.c, `counter`, `tail` and `main` are hidden by the flag, and
   `twice` is internal. `foreign_call` is a gcc object's (foreign.c),
   which calls the hidden `helper` in the same image. */
#define LEAN_EXPORT __attribute__((visibility("default")))
__attribute__((visibility("hidden"))) int helper(int x);
LEAN_EXPORT int api(int x);
int foreign_call(void);
int counter = 3;
static int twice(int x) { return 2 * x; }
LEAN_EXPORT int api(int x) { return helper(x) + twice(counter); }
/* A call in tail position of a hidden function: GNU as would resolve,
   and could shorten, a direct `jmp` to a hidden global of the same
   section, so the compiler must not emit one (checked by the image
   check's byte comparison, and on the assembly). */
int tail(int x) { return helper(x); }
int main(void) { return api(1) + tail(2) + foreign_call(); }
