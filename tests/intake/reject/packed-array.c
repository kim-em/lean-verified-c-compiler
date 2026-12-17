/* Outside the slice: a packed structure with an array member, whose
   decay the semantics checks for alignment, where GNU C defines the
   access (original work, Apache-2.0; decision 72).
   expect: slice.type */
struct __attribute__((packed)) S { char c; int a[2]; } s = {1, {2, 3}};
int main(void) { int *p = s.a; return p[1]; }
