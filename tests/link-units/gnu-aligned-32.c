extern int a[4] __attribute__((aligned(32)));
int main(void) { return a[0]; }
