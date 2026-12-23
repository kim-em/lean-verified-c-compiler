/* Outside the slice since #1404 (original work, Apache-2.0; decision
   72, docs/C-SEMANTICS.md c17-1356-1): a call through `void (*)()`
   passing the address of a function pointer object
   (Slice.checkIndirectRigid). fn-ptr F3e admitted it, and
   tests/intake/accept/fnptr-unproto.c called `settick` this way until
   #1404. The argument's type carries a nested function type that the
   callee's type does not show.
   expect: slice.call */
static int hits;
static void tick(void) { hits = hits + 1; }
static void settick(void (**pp)(void)) { *pp = tick; }
int main(void) {
  void (*st)() = settick;
  void (*got)(void) = 0;
  st(&got);
  got();
  return hits - 1;
}
