// spike-verdict: every
// spike-cite: Mem.Decode (word read of undef bytes: Val.mixed); MemOpUndefined.assign/ret (evalExpr binop of mixed is none)
/* Arithmetic on an uninitialised long read from memory.
   Spike: UB (word read of undef bytes yields Val.mixed; only stores). */
int main(void) {
  long buf[1];
  long *p = buf;
  return (int)(p[0] + 1);
}
