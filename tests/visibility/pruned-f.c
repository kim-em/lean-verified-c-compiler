/* Includes <hvref-f.h> as a system header (-isystem sys): lean-cc
   prunes its unused definition, gcc -O0 keeps it (issue #245). */
#include <hvref-f.h>
int main(void) { return 0; }
