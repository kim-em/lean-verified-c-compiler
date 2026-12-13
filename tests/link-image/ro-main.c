/* The source the unit roMain stands for: a declaration of a const object
   is read-only in the lowered unit (Lower.global), so the unit has no
   writable entry for y, and a foreign .rodata definition of y links. */
extern const int y;
int main(void) { return y; }
