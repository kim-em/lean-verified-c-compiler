/* Outside the slice (original work, Apache-2.0): a call through a
   pointer to a function type without a prototype whose argument is a
   pointer to a function (fn-ptr F3e: pointers to object types or to
   void only).
   expect: slice.call */
static void h(void) {}
static void f(void (*g)(void)) { g(); }
int main(void) { void (*p)() = f; p(h); return 0; }
