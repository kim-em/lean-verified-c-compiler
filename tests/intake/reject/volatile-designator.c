/* Outside the first slice (original work, Apache-2.0). A designated
   initialiser of an automatic volatile array. The semantics writes a[1]
   and then a[0], two 4-byte volatile writes in list order (C17
   6.7.9p19); GCC 11.5 at -O0 makes one 8-byte store of the whole array,
   and what a volatile access is, is implementation-defined (C17
   6.7.3p8, N1570's 6.7.3p7). The source path refuses a designator in
   such an initialiser (Driver/VolInit.lean, issues #79 and #123).
   expect: slice.volatile-designator */
int main(void) {
  volatile int a[2] = { [1] = 2, [0] = 1 };
  return a[0] + a[1] - 3;
}
