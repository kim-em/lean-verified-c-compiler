/* A loop gcc -O2 lowers to a call of memset; main wipes two bytes. */
__attribute__((visibility("default"))) void wipe(char *p, unsigned long n) {
    for (unsigned long i = 0; i < n; ++i) p[i] = 0;
}
int main(void) {
    char a[2] = { 1, 2 };
    wipe(a, 2);
    return a[0] + a[1];
}
