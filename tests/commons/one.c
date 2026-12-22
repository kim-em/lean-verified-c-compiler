int x __attribute__((common));
int y __attribute__((common));
int main(void) { x = 3; y = 7; return x == 3 && y == 7 ? 0 : 1; }
