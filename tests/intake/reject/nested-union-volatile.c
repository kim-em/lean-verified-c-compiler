/* Outside the slice: nested subscripts, neither index a constant, into
   a union with a volatile member (original work, Apache-2.0). The C
   semantics judges s[i].a[j].i by the bytes (they may be s[0].a[2]'s,
   out of s[0].a), which it would find volatile; the slice keeps every
   volatile member out (Slice.memberOk), so no accepted program reaches it.
   expect: slice.type */
union uv { volatile int v; int i; };
struct ss { union uv a[1]; int pad; };
int f(int i, int j) { struct ss s[2] = {0}; s[i].a[j].i = 1; return 0; }
