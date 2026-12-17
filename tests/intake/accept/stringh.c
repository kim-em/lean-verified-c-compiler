/* In the slice (original work, Apache-2.0): glibc's <string.h>
   declarations with const and restrict parameters (strlen, strcpy,
   strcmp, strncmp, strchr), called with char arrays and pointers to
   const char (the qualifiers slice of milestone 4). The foreign component
   defines the functions, so that the unit also links freestanding. */
#include <string.h>

static int count(const char *s, char c) {
  int n = 0;
  for (const char *p = strchr(s, c); p != 0; p = strchr(p + 1, c)) n++;
  return n;
}

int main(void) {
  char a[8];
  char b[8];
  a[0] = 'a'; a[1] = 'b'; a[2] = 'a'; a[3] = 0;
  strcpy(b, a);
  const char *cb = b;
  int r = (int)strlen(cb) + (strcmp(a, b) == 0) + (strncmp(a, b, 2) == 0);
  r += count(a, 'a') + (strchr(cb, 'z') == 0);
  return r - 8;
}
