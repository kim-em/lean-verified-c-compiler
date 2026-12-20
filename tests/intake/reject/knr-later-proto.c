/* Outside the slice (original work, Apache-2.0): a call through a declaration without a prototype of a function whose definition gives it one (C17 6.5.2.2p6: defined, the argument matching the prototype; refused, the slice keeping calls without a prototype to definitions without one).
   expect: slice.call */
static int f();
static int g(void) { return f(1); }
static int f(int x) { return x; }
int main(void) { return g() != 1; }
