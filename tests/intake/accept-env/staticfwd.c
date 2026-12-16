/* Foreign component of accept/staticfwd.c (original work, Apache-2.0):
   a main calling the unit's f. */
int f(void);
int main(void) { return f() + 3; }
