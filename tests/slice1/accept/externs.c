/* In the first slice: calls to external functions, globals with external
   and internal linkage, tentative definitions, a function returning void,
   an unused declaration of a type outside the slice (original work,
   Apache-2.0). */
int putchar(int c);
extern int shared;
double unused(double);
int count;
static int hidden = 7;
int table[4] = {1, 2, 3, 4};

void emit(int c) { putchar(c); count++; }

int main(void) {
  int local[3] = {0};
  int i = 0;
  while (i < 4) { local[i % 3] = table[i] + hidden; i++; }
  emit(48 + local[0] % 10);
  emit(10);
  return count + shared - 2;
}
