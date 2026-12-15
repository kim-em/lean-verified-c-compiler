/* In the slice: case labels of one switch in both arms of an if/else
   (C17 6.8.4.2p4: the jump goes to the label wherever it is in the
   body). A jump into either arm skips the if's condition, whose call
   has a side effect, and an arm reached by the jump continues after the
   if, not into the other arm. The lowering numbers the labels of the
   else arm after those of the then arm, two of them here (original work, Apache-2.0). */
static int calls;

static int bump(void) {
  calls++;
  return calls;
}

static int dispatch(int n) {
  int r = 0;
  switch (n) {
  case 0:
    if (bump() > 100) {
    case 1:
      r += 10;
    case 4:
      r += 4000;
    } else {
    case 2:
      r += 20;
    case 3:
      r += 300;
    }
    r += 1;
    break;
  default:
    r = -1;
  }
  return r;
}

int main(void) {
  calls = 0;
  if (dispatch(1) != 4011 || calls != 0) return 1;
  if (dispatch(4) != 4001 || calls != 0) return 6;
  if (dispatch(2) != 321 || calls != 0) return 2;
  if (dispatch(3) != 301 || calls != 0) return 3;
  if (dispatch(0) != 321 || calls != 1) return 4;
  if (dispatch(7) != -1 || calls != 1) return 5;
  return 42;
}
