/* Outside the first slice (original work, Apache-2.0). A designated
   initialiser of an automatic volatile array. The pinned lean-c-frontend
   emits the initialisation steps in list order (since lean-c-frontend
   63fa194; before, in layout order, issue #79), so the semantics writes
   a[1] and then a[0], two 4-byte volatile writes, as C17 6.7.9p19 orders
   them. GCC 11.5 at -O0 makes one 8-byte store of the whole array
   instead, so its volatile accesses differ from the semantics' in
   number and width; what a volatile access is, is implementation-defined
   (C17 6.7.3p8, N2176; N1570's 6.7.3p7). The source path refuses a
   designator in such an initialiser (Driver/VolInit.lean, issues #79
   and #123).
   expect: slice.volatile-designator */
int main(void) {
  volatile int a[2] = { [1] = 2, [0] = 1 };
  return a[0] + a[1] - 3;
}
