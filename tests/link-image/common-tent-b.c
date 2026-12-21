/* The second tentative definition of g (see common-tent-a.c). */
int g;
int bump(void);
int main(void) { g = 3; return bump() == 5 && g == 5 ? 0 : 1; }
