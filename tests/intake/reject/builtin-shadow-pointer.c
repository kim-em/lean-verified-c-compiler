/* Outside the slice (original work, Apache-2.0); issue #752,
   lean-c-frontend#477, its first reproducer. A local function pointer
   named like a builtin hides it: GCC 14 calls noop and returns 0, as the
   pinned frontend now elaborates it (it took the call as the trap
   builtin before #477). The slice refuses the function pointer object
   until function pointers are in it (#752).
   expect: slice.type */
static void noop(void) {}
int main(void) {
  void (*__builtin_trap)(void) = noop;
  __builtin_trap();
  return 0;
}
