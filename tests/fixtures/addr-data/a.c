/* Address-data fixture, unit A (original work, Apache-2.0).
   Exercises initialisers that hold addresses (docs/design/CODE-MODELS.md,
   section 1: address words, relocated by the loader in a PIE): tables of
   pointers, pointers into arrays, and pointers to the
   other unit's objects; and an external call (putchar).
   Compiled by lean-cc through the verified pipeline (tests/run.sh), and
   linked both as a PIE and not. */
int putchar(int c);
extern int counter;
extern int *counter_ref;
int bump(int x);

static char word0[3] = {72, 105, 0};
static char word1[4] = {79, 75, 33, 0};
static char *words[2] = {word0, word1};
int table[4] = {1, 2, 3, 4};
int *slots[3] = {&table[0], &table[2], &counter};
int *cursor = &table[1];

static void print_str(char *s) {
  while (*s != 0) {
    putchar(*s);
    s = s + 1;
  }
  putchar(10);
}

static void print_int(int n) {
  if (n < 0) {
    putchar(45);
    n = 0 - n;
  }
  if (n >= 10) {
    print_int(n / 10);
  }
  putchar(48 + n % 10);
}

int main(void) {
  int i = 0;
  print_str(words[0]);
  print_str(words[1]);
  while (i < 3) {
    print_int(bump(*slots[i]));
    putchar(10);
    i = i + 1;
  }
  *cursor = 7;
  print_int(table[1] + *counter_ref);
  putchar(10);
  return (counter + *slots[2]) % 256;
}
