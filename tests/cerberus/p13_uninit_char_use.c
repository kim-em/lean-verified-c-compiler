// spike-verdict: every
// spike-cite: Step.condUB (evalInt of an indeterminate value is none)
/* Branching on an uninitialised byte read through unsigned char.
   Spike: UB (any use of an indeterminate value other than copying). */
int main(void) {
  unsigned char buf[1];
  unsigned char *p = buf;
  if (p[0] == 0)
    return 1;
  return 2;
}
