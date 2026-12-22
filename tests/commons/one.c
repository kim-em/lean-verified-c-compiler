int x __attribute__((common));
int y __attribute__((common));
int main(void) {
  if (x != 0 || y != 0) return 1;
  x = 3; y = 7;
  return x == 3 && y == 7 ? 0 : 2;
}
