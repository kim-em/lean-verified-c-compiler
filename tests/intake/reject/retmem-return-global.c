/* Outside the slice (original work, Apache-2.0): a return of a structure returned in memory
   other than return x; of a local (Slice.retMemOperand, #1359; Quake Q5 PR 4).
   expect: slice.type */
struct S { long a, b, c; };
struct S g;
struct S f(void) { return g; }
