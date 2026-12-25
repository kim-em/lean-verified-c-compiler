/* Outside the slice: a global whose structure holds an array of a union
   whose members are both volatile, so its bytes have a volatile bit
   (every leaf covering them is volatile, C17 6.7.2.1p16), though neither
   the structure nor the array is (original work, Apache-2.0). The slice
   checks the structures and unions an object holds, at every depth
   (Slice.checkComps, compOk, memberOk), so the nested volatile members
   are refused, as Main.vols_cover requires: the interface lists no
   volatile range for an object whose own type has no volatile part.
   expect: slice.type */
union uv { volatile int v; volatile int i; };
struct ss { union uv a[2]; int pad; };
struct ss g;
int f(void) { return g.pad; }
