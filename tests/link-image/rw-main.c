/* The source the unit rwMain stands for: y is declared without const, so
   the unit may store to it (C17 6.7.3p6) and a foreign .rodata definition
   of y must not link (LinkError.readOnlyObject). gcc links it all the
   same, which is what the check refuses. The verified pipeline compiles
   it too (lean-cc --emit-c-unit, Compile/LinkPipelineTests.lean). */
extern int y;
int main(void) { return y; }
