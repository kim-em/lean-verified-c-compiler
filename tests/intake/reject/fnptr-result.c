/* Outside the slice until fn-ptr F3b (original work, Apache-2.0): a
   function returning a pointer to a function (its result type, alone:
   it takes no parameter of one).
   expect: slice.type */
typedef int (*F)(int);
F make(void) { return 0; }
int main(void) { return make() != 0; }
