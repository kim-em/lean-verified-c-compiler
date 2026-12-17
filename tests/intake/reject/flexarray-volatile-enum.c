/* Outside the slice: a flexible array member of volatile enumerated
   elements (original work, Apache-2.0). The C semantics gives it every
   byte to the end of the structure as volatile; the slice keeps flexible
   array members and volatile and enumerated members out (Slice.compOk),
   so no accepted program reaches those bytes.
   expect: slice.member */
enum e { A };
struct f { double d; char c; volatile enum e a[]; };
char g(struct f *p) { return p->c; }
