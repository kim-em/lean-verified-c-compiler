int x __attribute__((common));
int probe(int *ours);
int main(void) {
  unsigned char *p = (unsigned char *)&x;
  if (p[0] != 0 || p[3] != 0) return 1;
  x = 0x01020304;
  if (probe(&x) != 7) return 2;
  return x == 0x01020304 && p[0] == 4 && p[3] == 1 ? 0 : 3;
}
