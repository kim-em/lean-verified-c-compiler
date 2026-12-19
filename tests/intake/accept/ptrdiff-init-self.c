/* In the slice (original work, Apache-2.0): a pointer subtraction naming
   the array being initialised, as a later initialiser. It reads nothing
   (`ExprNode.readsNothing`): an address computation, which lean-c-frontend
   evaluates in place, at its own step, since its decision 56
   (lean-c-frontend#318), giving 1 in every order C17 6.7.9p23 allows
   (6.5.6p9). Before decision 56 the frontend evaluated it before the
   object's stores and the intake refused it (#710). */
long f(void) {
  long z[2] = {0, z + 1 - z};
  return z[1];
}
int main(void) { return (int)f() - 1; }
