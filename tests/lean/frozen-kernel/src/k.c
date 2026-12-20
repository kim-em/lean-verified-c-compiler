#include <sh.h>
#include "local.h"
int f(void) { return used(1) + local(); }
