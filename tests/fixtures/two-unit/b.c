/* Two-translation-unit fixture, unit B (original work, Apache-2.0).
   The hand-built AST in VerifiedCC/Skeleton/Fixture.lean must stay in
   step with this file. */
int counter = 5;
static int scale = 3;

int bump(int x) {
  counter = counter + x * scale;
  return counter;
}
