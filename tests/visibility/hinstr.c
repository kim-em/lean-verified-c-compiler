/* A hidden object declaration the unit refers to only from its code
   (issue #245): the undefined symbol is hidden, as gcc makes it; hdef.c
   would define `hx`, so the checked link with it runs (7). */
__attribute__((visibility("hidden"))) extern int hx;
int main(void) { return hx; }
