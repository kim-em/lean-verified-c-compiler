int x __attribute__((common));
int set(void);
int get(void);
int main(void) {
  if (x != 0) return 1;
  set();
  if (x != 9) return 2;
  x = 11;
  return get() != 11;
}
