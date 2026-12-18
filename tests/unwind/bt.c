/* A backtrace by the system unwinder (libgcc's _Unwind_Backtrace), from
   bt's caller to main, each frame named by the nearest preceding function
   entry of chain.c's (no symbol table needed). Compiled by gcc. */
#include <stdint.h>
#include <stdio.h>
#include <unwind.h>
int f(int), g(int), h(int), main(void);
int bt(void);
static const struct { const char *name; uintptr_t at; } fns[] = {
  {"bt", (uintptr_t)bt}, {"f", (uintptr_t)f}, {"g", (uintptr_t)g}, {"h", (uintptr_t)h}, {"main", (uintptr_t)main}};
static int frames;
static _Unwind_Reason_Code step(struct _Unwind_Context *ctx, void *arg) {
  (void)arg;
  uintptr_t pc = _Unwind_GetIP(ctx) - 1;
  const char *name = "?";
  uintptr_t best = 0;
  for (unsigned i = 0; i < sizeof fns / sizeof fns[0]; i++)
    if (fns[i].at <= pc && fns[i].at >= best) { best = fns[i].at; name = fns[i].name; }
  if (frames++ > 0) printf("%s\n", name);
  return name[0] == 'm' ? _URC_END_OF_STACK : _URC_NO_REASON;
}
int bt(void) { frames = 0; _Unwind_Backtrace(step, 0); return frames; }
