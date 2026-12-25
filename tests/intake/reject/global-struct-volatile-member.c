/* Outside the slice: a global structure with a volatile member, though
   only its other member is read (original work, Apache-2.0). The flat
   machine's volatile bytes are the static objects' the interface lists
   (Open.volsOf, C.hasVolatile), and C.hasVolatile does not look into
   members; the slice refuses the volatile members of the structures and
   unions an object of the unit has (Slice.checkComps, compOk, memberOk),
   so no accepted program has a static object with a volatile bit the
   interface does not list (Main.vols_cover).
   expect: slice.type */
struct s { volatile int v; int x; };
struct s g;
int f(void) { return g.x; }
