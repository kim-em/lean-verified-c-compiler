char x[16];
/* -1 unless the caller's x is this array's base. */
int probe(int *ours) { if ((void *)ours != (void *)x) return -1; x[4] = 7; return x[4]; }
