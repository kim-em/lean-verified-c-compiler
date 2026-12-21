/* A const common definition: written to .bss, writable, as GCC's .comm
   would be, not to .rodata (a common may be merged with another). */
const int k __attribute__((common));
int main(void) { return k; }
