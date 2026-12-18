/* Includes <hvref-u.h> as a system header (C_INCLUDE_PATH=sys), and
   defines a hidden puts_unlocked (round 11 of PR #469). */
#include <hvref-u.h>
__attribute__((visibility("hidden"))) int puts_unlocked(const char *p) { return *p; }
int main(void) { return 23; }
