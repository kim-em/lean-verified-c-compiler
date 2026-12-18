/* A hidden reference to a symbol no lean-cc unit defines (gcc's
   foreign.c defines `foreign_call`): refused, C.Linked.WF.visDef. */
__attribute__((visibility("hidden"))) int foreign_call(void);
int helper(int x) { return x; }
int main(void) { return foreign_call(); }
