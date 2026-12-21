/* Original work, Apache-2.0; issue #752, lean-c-frontend#477, its second
   reproducer. A static definition named like a builtin, in a system
   header, hides the builtin: GCC 14 calls the definition, which copies
   nothing, and returns 0, as the pinned frontend now does (it took the
   call as the memcpy builtin, returning 1, before #477). */
# 1 "vendor.h" 1 3
static void *__builtin_memcpy(void *d, const void *s, unsigned long n) { (void)s; (void)n; return d; }
# 10 "builtin-shadow-sysheader.c" 2
int main(void) { char a = 1, b = 0; __builtin_memcpy(&b, &a, 1); return b; }
