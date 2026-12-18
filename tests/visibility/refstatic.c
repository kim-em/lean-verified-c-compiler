/* Reads the declared foo, which no unit defines (#245). */
extern int foo;
int main(void) { return foo; }
