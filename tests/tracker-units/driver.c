/* tests/tracker_test.py's row of several units (theorem-ast.py,
   theoremrows.units_recipe): the driver of this repository (original
   work, Apache-2.0). It includes lib.h, which the test copies with lib.c
   into a stand-in record of a scratch bench cache (a fetched header),
   cfg.h from the row's repo_incs and a system header, and is compiled
   with the row's defines. A row that defines HDR includes that header
   too (C17 6.10.2p4): the test's way of reading a file the row may not. */
#include <stddef.h>
#include "lib.h"
#include "cfg.h"
#ifdef HDR
#include HDR
#endif

int main(void) { return lib_scale(BASE) - BASE * SCALE + (int)sizeof(size_t) - (int)sizeof(size_t); }
