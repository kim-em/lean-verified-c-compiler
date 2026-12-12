/* Integration fixture proposed by lean-x86-64-asm (issue #2), unit A
   (original work, Apache-2.0). Hand-built AST in
   VerifiedCC/Skeleton/Fixture.lean. */
int g = 42;
int f(int);
int main(void) { return f(g) - 43; }
