/* See mixa.c: compiled without -fvisibility=hidden. */
extern int a_obj;
int b_obj = 2;
int main(void) { return a_obj + b_obj; }
