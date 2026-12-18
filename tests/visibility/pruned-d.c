/* As pruned-f.c, with a use of x that emission discards in main (round
   10 of PR #469): still refused. */
#include <hvref-f.h>
int main(void) { (void)&x; return 0; }
