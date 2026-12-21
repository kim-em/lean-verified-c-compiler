/* Outside the slice until fn-ptr F3b-ii (original work, Apache-2.0): a
   pointer to a function taking a pointer to a structure, which a call
   through a converted pointer could confuse with another entry of the
   unit's table (decision-72 case 2, the planned slice.fnptr-twin).
   expect: slice.type */
struct s { int a; };
static int get(struct s *p) { return p->a; }
int main(void) { struct s v = {0}; int (*f)(struct s *) = get; return f(&v); }
