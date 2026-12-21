/* Outside the slice until fn-ptr F3b (original work, Apache-2.0): a read
   of a structure member of type pointer to a function. The structure is
   in the slice, and its object, of static storage, null-initialised.
   expect: slice.member */
struct ops { int (*f)(int); };
static struct ops o;
int main(void) { return o.f != 0; }
