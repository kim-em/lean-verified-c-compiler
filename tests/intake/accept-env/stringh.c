/* Foreign component of accept/stringh.c (original work, Apache-2.0): the
   <string.h> functions it calls, with glibc's prototypes, written without
   the C library so that the unit also links freestanding. */
typedef unsigned long size_t;
size_t strlen(const char *s) {
  size_t n = 0;
  while (s[n]) n++;
  return n;
}
char *strcpy(char *restrict d, const char *restrict s) {
  size_t i = 0;
  do d[i] = s[i]; while (s[i++]);
  return d;
}
int strncmp(const char *a, const char *b, size_t n) {
  for (size_t i = 0; i < n; i++) {
    if (a[i] != b[i]) return (unsigned char)a[i] - (unsigned char)b[i];
    if (!a[i]) return 0;
  }
  return 0;
}
int strcmp(const char *a, const char *b) { return strncmp(a, b, (size_t)-1); }
char *strchr(const char *s, int c) {
  for (;; s++) {
    if (*s == (char)c) return (char *)s;
    if (!*s) return 0;
  }
}
