/* Outside the first slice (original work, Apache-2.0).
   expect: slice1.type */
struct p { int x; }; int f(struct p *q) { return q->x; }
