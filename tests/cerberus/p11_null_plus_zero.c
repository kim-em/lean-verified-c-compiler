// spike-verdict: every
// spike-cite: Examples.null_add_zero_ub, Examples.null_add_zero_no_result
/* Null pointer plus zero. Spike: UB (null_add_zero_ub; C11 6.5.6p8). */
int main(void) {
  char *p = 0;
  char *q = p + 0;
  return q == 0;
}
