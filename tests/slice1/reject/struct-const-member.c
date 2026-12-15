/* Outside the slice: a structure with a const member, which a store
   through a pointer could change (original work, Apache-2.0).
   expect: slice1.type */
struct cm { const int k; int v; };
struct cm gc = { 5, 6 };
