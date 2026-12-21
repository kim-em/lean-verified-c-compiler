/* With twin-flex-get.c (fn-ptr F3b-ii; original work, Apache-2.0). */
int printf(const char *, ...);
typedef struct { int n; char d[8]; } B;
int (*get_f(void))(void);
int main(void) {
  int r = ((int (*)(B *))get_f())(0);
  printf("%d\n", r);
  return 0;
}
