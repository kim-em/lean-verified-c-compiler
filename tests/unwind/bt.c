/* A backtrace by the system unwinder (libgcc's _Unwind_Backtrace), from
   bt's caller to main, each frame named by the nearest function entry at
   or below its return address, among chain.c's functions and this file's
   (no symbol table needed). At most 16 frames, so a bad row cannot loop.
   main (gcc) calls chain.c's top (lean-cc), whose call of f comes after an
   epilogue in address order (tests/run.sh checks the layout), so the
   unwinder needs the restored rows there. Compiled by gcc. */
#include <stdint.h>
#include <stdio.h>
#include <unwind.h>
int f(int), g(int), h(int), top(int);
int bt(void);
int main(void);
static _Unwind_Reason_Code step(struct _Unwind_Context *, void *);
static const struct { const char *name; uintptr_t at; } fns[] = {
  {"bt", (uintptr_t)bt}, {"step", (uintptr_t)step}, {"f", (uintptr_t)f}, {"g", (uintptr_t)g},
  {"h", (uintptr_t)h}, {"top", (uintptr_t)top}, {"main", (uintptr_t)main}};
static int frames;
static _Unwind_Reason_Code step(struct _Unwind_Context *ctx, void *arg) {
  (void)arg;
  uintptr_t ip = _Unwind_GetIP(ctx);
  const char *name = "?";
  uintptr_t best = 0;
  if (ip != 0)
    for (unsigned i = 0; i < sizeof fns / sizeof fns[0]; i++)
      if (fns[i].at <= ip - 1 && fns[i].at >= best) { best = fns[i].at; name = fns[i].name; }
  if (frames++ > 0) printf("%s\n", name);
  if (frames > 16) return _URC_END_OF_STACK;
  return name[0] == 'm' ? _URC_END_OF_STACK : _URC_NO_REASON;
}
int bt(void) { frames = 0; _Unwind_Backtrace(step, 0); return frames; }
int main(void) { return top(1) == 0 ? 0 : 1; }
