/* Outside the slice (original work, Apache-2.0); issue #1107.
   An object of incomplete array type that the unit uses: the semantics
   has no such object (C.DeclTypeOK), since nothing would bound the size
   of the environment's block of an `a` no declaration completes. The
   intake refuses the declaration (slice.type) and its decay (slice.conv).
   expect: slice.type */
extern int a[];
int f(void) { return a[1]; }
int main(void) { return f(); }
