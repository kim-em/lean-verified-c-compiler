/* Outside the slice since #1404 (original work, Apache-2.0; decision
   72, docs/C-SEMANTICS.md c17-1356-1): a call through a pointer to a
   function taking a pointer to an array (Slice.checkIndirectRigid). The
   check is by type alone: this pointer only ever holds the unit's `mid`,
   but a pointer of its type may hold an environment function's address,
   whose definition may leave the array's size open (`int (*)[]`, C17
   6.7.6.2p6).
   expect: slice.call */
static int mid(int (*a)[3]) { return a[1][1]; }
int main(void) {
  int m[2][3];
  m[1][1] = 4;
  int (*mp)(int (*)[3]) = mid;
  return mp(m) - 4;
}
