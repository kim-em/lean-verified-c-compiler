/* The control: main reads x too, so the reference survives the
   pruning and lean-cc's object has gcc's hidden undefined x. */
#include <hvref-f.h>
int main(void) { return x; }
