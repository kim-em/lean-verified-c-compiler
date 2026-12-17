/* Outside the slice: a volatile structure with an initialiser, whose
   members' stores and zeroing the semantics makes ordinary writes with
   no volatile event (issue #289; original work, Apache-2.0; decision 72).
   expect: slice.type */
struct S { int a; int b; };
int main(void) { volatile struct S s = {1}; return s.a; }
