/* In the slice since the lean-c-frontend f8a2f9da bump (original work,
   Apache-2.0): in a void function, returning a void expression, a GNU
   extension (lean-c-frontend#231), which a gnu* dialect elaborates to the
   two statements g(); return;. C17 6.8.6.4p1 makes it a constraint
   violation: under -std=c17 lean-c-frontend refuses it
   (stmt.return-value), which tests/run.sh checks on this file. The accept
   loop also runs it against gcc's build: a lowering that dropped g()
   would leave n at 0 and exit 255, not 0. */
static int n;
void g(void) { n = n + 1; }
void f(void) { return g(); }
int main(void) { f(); return n - 1; }
