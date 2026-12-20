/* Outside the slice (original work, Apache-2.0): an initialiser that
   writes into the object being initialised, around string members
   designated out of layout order (C17 6.7.9p19, p23): refused by
   Slice.checkInitOrder, first for a value naming a structure
   (Slice.compSelfUseAt?), and its write is to string members no .store
   step stores (Slice.selfReadAt?) and beside string steps besides (the
   layout-descent test looks only at .store steps, and the list has
   one).
   expect: slice.init-order */
struct S { char a[2]; int i; char b[2]; };
int main(void) {
  struct S x = { .b = "B", .a = "A", .i = (x.a[0] = 'X', x.b[0] = 'Y', 0) };
  return x.a[0] + x.b[0];
}
