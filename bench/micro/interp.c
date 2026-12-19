/* Copyright (c) 2026 Lean FRO, LLC.
   Released under the Apache License 2.0; see LICENSE and NOTICE.
   Micro suite (docs/design/OPT.md, section 4.1): original work. */
int putchar(int c);

void print_ulong(unsigned long v) {
  char buf[24];
  int n = 0;
  do { buf[n] = (char)('0' + (int)(v % 10)); n = n + 1; v = v / 10; } while (v != 0);
  while (n > 0) { n = n - 1; putchar(buf[n]); }
  putchar('\n');
}

/* A switch dispatch loop: a small stack machine counting down a loop. */
enum { PUSH, ADD, SUB, DUP, SWAP, JNZ, POP, HALT, ACC };
int code[32];
long stack[16];

long run(long iters) {
  int pc = 0, sp = 0;
  long acc = 0;
  stack[sp] = iters; sp = sp + 1;
  for (;;) {
    int op = code[pc];
    pc = pc + 1;
    switch (op) {
    case PUSH: stack[sp] = code[pc]; sp = sp + 1; pc = pc + 1; break;
    case ADD: sp = sp - 1; stack[sp - 1] = stack[sp - 1] + stack[sp]; break;
    case SUB: sp = sp - 1; stack[sp - 1] = stack[sp - 1] - stack[sp]; break;
    case DUP: stack[sp] = stack[sp - 1]; sp = sp + 1; break;
    case SWAP: { long t = stack[sp - 1]; stack[sp - 1] = stack[sp - 2]; stack[sp - 2] = t; break; }
    case JNZ: sp = sp - 1; if (stack[sp] != 0) pc = code[pc]; else pc = pc + 1; break;
    case POP: sp = sp - 1; break;
    case ACC: acc = acc + stack[sp - 1] % 7; break;
    default: return acc;
    }
  }
}

int main(void) {
  int p = 0;
  /* loop: ACC; PUSH 1; SUB; DUP; JNZ loop; HALT */
  code[p] = ACC; p = p + 1;
  code[p] = PUSH; p = p + 1; code[p] = 1; p = p + 1;
  code[p] = SUB; p = p + 1;
  code[p] = DUP; p = p + 1;
  code[p] = JNZ; p = p + 1; code[p] = 0; p = p + 1;
  code[p] = HALT;
  print_ulong((unsigned long)run(20000000));
  return 0;
}
