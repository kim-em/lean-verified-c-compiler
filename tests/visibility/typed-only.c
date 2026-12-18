extern int t __attribute__((visibility("hidden")));
_Bool b = &t;
int main(void) { return b; }
