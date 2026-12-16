/* Address-data fixture, unit B (original work, Apache-2.0).
   Compiled by lean-cc through the verified pipeline (tests/run.sh). */
int counter = 5;
int *counter_ref = &counter;

int bump(int x) {
  counter = counter + x;
  return counter;
}
