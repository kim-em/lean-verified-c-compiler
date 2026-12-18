/* A hidden declaration of memset whose only call is discarded, and a
   loop gcc -O2 lowers to a call of memset (round 9 of PR #469): gcc
   emits memset GLOBAL DEFAULT UND, so lean-cc refuses the attribute. */
#pragma GCC optimize ("O2")
__attribute__((visibility("hidden")))
extern void *memset(void *, int, unsigned long);

void wipe(char *p, unsigned long n) {
    if (0) memset(p, 0, n);
    for (unsigned long i = 0; i < n; ++i) p[i] = 0;
}
