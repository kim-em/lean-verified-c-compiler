/* Outside the slice (original work, Apache-2.0): two members of a union
   with the same bytes, one written, unsequenced. The semantics takes two
   accesses to the same bytes with the same size for accesses to one
   scalar object (Touch.Same), so (g.i = 1) + g.u is undefined there,
   where the members are distinct objects in C17 (6.2.5p20) and 6.5p2
   does not make it undefined (docs/C-SEMANTICS.md, Known imprecisions,
   "Union members of the same size at the same offset"; decision 72).
   The slice refuses a full expression whose member accesses to unions
   select at least two distinct (composite, member index) pairs, with a write, other than at its root,
   through a union member.
   expect: slice.union-unseq */
union U { int i; unsigned u; } g;
int main(void) { return (g.i = 1) + g.u - 1; }
