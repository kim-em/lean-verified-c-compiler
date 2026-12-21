/* Outside the slice until fn-ptr F3b (original work, Apache-2.0): an
   automatic structure initialised with a pointer to a function in its
   member (Slice.checkInitStep); a null member (`{0}`) is admitted
   (tests/intake/accept/fnptr-member-held.c).
   expect: slice.init */
struct ops { int (*f)(int); int k; };
static int inc(int x) { return x + 1; }
int main(void) { struct ops o = { inc, 0 }; return o.k; }
