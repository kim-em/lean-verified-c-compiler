/* A hidden object declaration that the unit refers to only by an
   address in a static initialiser (issue #245): the undefined symbol is
   hidden, as gcc makes it, and a lean-cc unit must define `hx`
   (C.Linked.WF.visDef; hdef.c). */
__attribute__((visibility("hidden"))) extern int hx;
int *p = &hx;
int main(void) { return *p; }
