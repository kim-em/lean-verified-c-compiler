/* In the slice (original work, Apache-2.0). The zero-offset integer
   round trip of an address in a static initialiser: the pinned frontend
   folds it to &x (since lean-c-frontend#357; before, init.not-constant),
   as GCC does, which emits a relocation to x (C17 6.3.2.3p5-6, 6.6p10). */
static int x = 7;
static int *p = (int *)(long)&x;
int main(void) { return *p; }
