/* Outside the slice: an enumerated member reached through a pointer
   member, which the link check would compare across units by index
   only (original work, Apache-2.0).
   expect: slice1.type */
enum left { L };
struct inner { enum left k; };
struct outer { struct inner *p; };
struct outer g;
int f(void) { return g.p != 0; }
