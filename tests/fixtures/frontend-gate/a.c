/* Integration fixture proposed in lean-c-frontend's docs/INTERFACE.md,
   unit A (original work, Apache-2.0). Hand-built AST in
   VerifiedCC/Skeleton/Fixture.lean. */
extern int counter;
int add(int, int);
int main(void) { return add(counter, 2) == 42 ? 0 : 1; }
