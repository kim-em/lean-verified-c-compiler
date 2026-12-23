/* tests/tracker_test.py's row of several units (theorem-ast.py,
   theoremrows.units_recipe): the driver of this repository (original
   work, Apache-2.0). It includes lib.h, which the test copies with lib.c
   into a stand-in record of a scratch bench cache (a fetched header), and
   cfg.h from the row's repo_incs, and is compiled with the row's defines. */
#include "lib.h"
#include "cfg.h"

int main(void) { return lib_scale(BASE) - BASE * SCALE; }
