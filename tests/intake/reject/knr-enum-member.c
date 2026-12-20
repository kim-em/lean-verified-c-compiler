/* Outside the slice (original work, Apache-2.0): a static K&R definition whose only mention of 'struct S' is its parameter's type, a pointer to a structure with an enumerated member (defined C17, 6.5.2.2p6 and 6.7.6.3p15; refused, as for the prototype form 'static int f(struct S *p)': no structure or union reachable from the type of a function the unit defines has such a member, Slice.checkLinkReach, from the type it is entered at, Slice.defType).
   expect: slice.type */
enum E { E0 };
struct S { enum E e; };
static int f(p) struct S *p; { return p == 0; }
int main(void) { return !f((struct S *)0); }
