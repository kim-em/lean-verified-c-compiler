/* A strong definition of g, against common-b.c's common one: the C link
   (C.Linked.WF.oneDef) refuses the pair. */
int g = 3;
int bump(void) { g += 2; return g; }
