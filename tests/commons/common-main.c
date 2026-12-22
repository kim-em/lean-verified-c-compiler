int x __attribute__((common));
int set(void);
int get(void);
int main(void) { set(); return get() - 9; }
