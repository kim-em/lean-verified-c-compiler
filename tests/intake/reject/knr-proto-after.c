/* Outside the slice (original work, Apache-2.0): a static K&R definition followed by a prototype of the function (C17 6.2.7p3, 6.7.6.3p15: the composite type has the prototype; defined, a slice restriction, as knr-proto.c with the prototype first).
   expect: slice.function */
static int f(a) int a; { return a; }
static int f(int);
int main(void) { return f(1) != 1; }
