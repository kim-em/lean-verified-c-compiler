/* Two-translation-unit fixture, unit B (original work, Apache-2.0).
   Compiled by lean-cc through the verified pipeline (tests/run.sh). */
int counter = 5;
static int scale = 3;

int bump(int x) {
  counter = counter + x * scale;
  return counter;
}
