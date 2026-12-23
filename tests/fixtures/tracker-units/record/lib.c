/* A stand-in fetched record's unit (original work, Apache-2.0). */
#include "lib.h"

#ifndef SCALE
#error "the row's defines give SCALE"
#endif
int lib_scale(int x) { return x * SCALE; }
