/* The control: includes <hvref-i.h> as a system header
   (C_INCLUDE_PATH=sys), whose static inline helper gcc -O0 does not
   emit, and defines h, compiled with -fvisibility=hidden (round 11 of
   PR #469). */
#include <hvref-i.h>
int h(void) { return 23; }
int main(void) { return 0; }
