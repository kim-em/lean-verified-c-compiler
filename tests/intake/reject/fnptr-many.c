/* Outside the slice (original work, Apache-2.0): a call through a
   pointer to a function with seven parameters. The slice's own bound on
   a call's arguments is 22 (Slice.maxCallArgs); Bounds caps every call's
   function type at six parameters, and binds. The pointer is only
   declared, so the call is the one node Bounds refuses.
   expect: bounds.params */
typedef int (*F7)(int, int, int, int, int, int, int);
extern F7 p;
int main(void) { return p(0, 0, 0, 0, 0, 0, 0); }
