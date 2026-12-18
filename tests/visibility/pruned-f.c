/* Includes <hvref-f.h> as a system header (C_INCLUDE_PATH=sys, as run.sh compiles it): lean-cc
   prunes its unused definition, gcc -O0 keeps it (issue #245). */
#include <hvref-f.h>
int main(void) { return 0; }
