/* In the first slice: pointers to int and to pointers, pointer
   arithmetic and comparison, the address of locals and globals, null
   pointers (original work, Apache-2.0). */
int g;
int *gp = &g;
int **gpp = &gp;

int deref2(int **pp) { return **pp; }

int main(void) {
  int x = 1;
  int *p = &x;
  int *q = 0;
  *p = *p + 1;
  **gpp = 3;
  if (p != q && gp == &g) {
    p = p + 1;
    p = p - 1;
    ++p;
    p--;
    p += 1;
    p -= 1;
  }
  return deref2(&p) + g - 5;
}
