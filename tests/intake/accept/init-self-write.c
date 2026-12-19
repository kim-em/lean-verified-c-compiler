/* In the first slice (original work, Apache-2.0). A later initialiser
   writes an element an earlier one stored: C17 6.5.17p2 sequences the
   write of 9 before the comma's value 2, and 6.7.9p19 initialises a[0]
   before a[1], so a[0] ends as 9 and f returns 9, as gcc 11 -O0 does
   (the program exits 0). Accepted (Slice.selfReadAt?: a write to a
   stored element). */
int f(void) {
  int a[2] = {1, (a[0] = 9, 2)};
  return a[0];
}
int main(void) { return f() - 9; }
