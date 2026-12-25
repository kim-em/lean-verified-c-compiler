/* Outside the slice: a global whose structure holds an array of a union
   with a volatile member (original work, Apache-2.0). The slice checks
   the structures and unions an object holds, at every depth
   (Slice.checkComps, compOk, memberOk), so the nested volatile member is
   refused, as Main.vols_cover requires.
   expect: slice.type */
union uv { volatile int v; int i; };
struct ss { union uv a[2]; int pad; };
struct ss g;
int f(void) { return g.pad; }
