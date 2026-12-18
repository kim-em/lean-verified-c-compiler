/* Outside the slice: a packed structure with an array member, whose
   decay the semantics checks for alignment (original work, Apache-2.0;
   decision 72). GNU packed gives the offset-one layout, and on the
   pinned GNU target the decay forms the pointer (GCC warns that it may
   be unaligned); the program forms and compares it, with no int load
   through it.
   expect: slice.type */
struct __attribute__((packed)) S { char c; int a[2]; } s = {1, {2, 3}};
int main(void) { int *p = s.a; return p == 0; }
