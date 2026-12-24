/* With twin-packed-get.c (#1404; original work, Apache-2.0). */
int printf(const char *, ...);
typedef struct __attribute__((packed)) { char c; int i; } B;
int (*get_f(void))(void);
int main(void) {
  int r = ((int (*)(B *))get_f())(0);
  printf("%d\n", r);
  return 0;
}
