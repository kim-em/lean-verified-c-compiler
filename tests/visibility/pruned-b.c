/* Includes <hvref-b.h> as a system header (C_INCLUDE_PATH=sys), and
   defines h, compiled with -fvisibility=hidden; main does not call h
   (round 12 of PR #469). */
#include <hvref-b.h>
int h(void) { return 23; }
int main(void) { return 0; }
