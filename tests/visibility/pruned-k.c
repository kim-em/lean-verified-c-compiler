/* The control: <hvref-k.h> has no unused definition, main reads x, and
   lean-cc's object has gcc's hidden undefined x. */
#include <hvref-k.h>
int main(void) { return x; }
