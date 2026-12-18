/* A byte-fill routine under the assembler name memset; hidden under
   -fvisibility=hidden (round 9 of PR #469). A PIE whose other unit
   gcc -O2 compiles calls it through R_X86_64_PLT32, and GNU ld makes it
   local, so lean-cc's image check refuses a hidden memset. */
void *runtime_fill(void *p, int c, unsigned long n) __asm__("memset");
void *runtime_fill(void *p, int c, unsigned long n) {
    unsigned char *q = p;
    for (unsigned long i = 0; i < n; ++i) q[i] = (unsigned char)c;
    return p;
}
