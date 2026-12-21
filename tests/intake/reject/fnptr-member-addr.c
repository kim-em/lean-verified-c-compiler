/* Outside the slice until fn-ptr F3b (original work, Apache-2.0): the
   address of a structure member of type pointer to a function (`&o.f`).
   expect: slice.member */
typedef int (*F)(int);
struct ops { F f; };
static struct ops o;
int main(void) { F *p = &o.f; return p == 0; }
