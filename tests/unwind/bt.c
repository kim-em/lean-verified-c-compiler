/* A backtrace by the system unwinder (libgcc's _Unwind_Backtrace), from
   bt's caller to main, each frame named by the start of the region (the
   FDE) its unwinder entry describes, which must be exactly one of
   chain.c's functions or main, else "?" (no symbol table needed). Each
   name is written unbuffered, so a run that crashes mid-walk shows how far
   it got; at most 16 frames, so a bad row cannot loop. main (gcc) calls
   chain.c's top (lean-cc), whose call of f comes after an epilogue in
   address order (tests/run.sh checks the layout), so the unwinder needs
   the restored rows there. Compiled by gcc. main first makes the process
   not dumpable, so that a control run that dies by a signal mid-walk
   starts no core-dump helper (docs/TESTING.md, *Deliberate crashes and
   the core-dump helper*). */
#include <stdint.h>
#include <stdio.h>
#include <sys/prctl.h>
#include <unwind.h>
int f(int), g(int), h(int), top(int);
int main(void);
static const struct { const char *name; uintptr_t at; } fns[] = {
  {"f", (uintptr_t)f}, {"g", (uintptr_t)g}, {"h", (uintptr_t)h}, {"top", (uintptr_t)top},
  {"main", (uintptr_t)main}};
static int frames;
static _Unwind_Reason_Code step(struct _Unwind_Context *ctx, void *arg) {
  (void)arg;
  uintptr_t start = _Unwind_GetRegionStart(ctx);
  const char *name = "?";
  for (unsigned i = 0; i < sizeof fns / sizeof fns[0]; i++)
    if (start != 0 && fns[i].at == start) name = fns[i].name;
  if (frames++ > 0) printf("%s\n", name);
  if (frames > 16) return _URC_END_OF_STACK;
  return name[0] == 'm' ? _URC_END_OF_STACK : _URC_NO_REASON;
}
int bt(void) { frames = 0; _Unwind_Backtrace(step, 0); return frames; }
int main(void) {
  prctl(PR_SET_DUMPABLE, 0UL, 0UL, 0UL, 0UL);
  setvbuf(stdout, 0, _IONBF, 0);
  return top(1) == 0 ? 0 : 1;
}
