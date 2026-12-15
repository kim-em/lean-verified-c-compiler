/* PR 21's third review: an unused static prototype needs no definition
   (C17 6.9p3) and takes no part in the program (Lower.unit keeps a
   body-less declaration only when C.usedSyms has it), so the slice
   accepts the unit. */
static int unused(void);
int main(void) { return 0; }
