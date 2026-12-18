/* Includes <hvref-c.h> as a system header (C_INCLUDE_PATH=sys, as run.sh
   compiles it), and defines the hidden h, which main does not call (round
   11 of PR #469). */
#include <hvref-c.h>
int h(void) { return 23; }
int main(void) { return 0; }
