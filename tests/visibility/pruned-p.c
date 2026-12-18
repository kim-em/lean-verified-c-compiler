/* Includes <hvref-p.h> as a system header (C_INCLUDE_PATH=sys), and
   defines h, compiled with -fvisibility=hidden (round 11 of PR #469). */
#include <hvref-p.h>
int h(void) { return 23; }
int main(void) { return 0; }
