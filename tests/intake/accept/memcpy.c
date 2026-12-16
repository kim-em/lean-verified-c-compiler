/* In the slice since milestone 4 (original work, Apache-2.0):
   __builtin_memcpy(d, s, n) with a constant size n from 0 to 4096 (an
   integer literal, possibly cast, or sizeof), whose value is discarded:
   the n bytes at s are copied to d, as bytes, so a pointer copied this way
   keeps its provenance. A copy of 0 bytes changes nothing, and a pointer
   just past an object is a valid argument for it. */
int putchar(int c);

/* Pointer operands computed by calls, each counting its calls. */
static int ndst, nsrc;
static unsigned char cbuf[8], cdst[8];
static unsigned char *dst_of(void) { ndst++; return cdst + 2; }
static unsigned char *src_of(void) { nsrc++; return cbuf + 1; }

struct pt { int x; long y; char c; };

int main(void) {
  int a = 7, b = 0;
  __builtin_memcpy(&b, &a, sizeof a);
  if (b != 7) return 1;
  /* A literal size: one 8-byte piece, then five 1-byte pieces. */
  unsigned char src[20], dst[20];
  for (int i = 0; i < 20; i++) { src[i] = (unsigned char)(i * 7 + 1); dst[i] = 0; }
  __builtin_memcpy(dst, src, 13);
  for (int i = 0; i < 13; i++) if (dst[i] != src[i]) return 2;
  for (int i = 13; i < 20; i++) if (dst[i] != 0) return 3;
  /* Within an array, at odd offsets, the ranges disjoint. */
  __builtin_memcpy(dst + 11, dst + 1, 9);
  for (int i = 0; i < 9; i++) if (dst[11 + i] != src[1 + i]) return 4;
  /* Fewer than 8 bytes, and exactly 8. */
  __builtin_memcpy(dst, src + 12, 3);
  if (dst[0] != src[12] || dst[2] != src[14] || dst[3] != src[3]) return 5;
  for (int i = 4; i < 12; i++) dst[i] = 0xEE;
  __builtin_memcpy(dst + 4, src + 4, 8UL);
  for (int i = 4; i < 12; i++) if (dst[i] != src[i]) return 11;
  if (dst[3] != src[3] || dst[12] != src[2]) return 12;
  /* 0 bytes: nothing changes, and a pointer just past the end is valid. */
  __builtin_memcpy(dst + 20, src, 0);
  __builtin_memcpy(dst, src + 20, 0);
  if (dst[0] != src[12]) return 6;
  /* A structure. */
  struct pt p = { 1, 2, 3 }, q = { 0, 0, 0 };
  __builtin_memcpy(&q, &p, sizeof p);
  if (q.x != 1 || q.y != 2 || q.c != 3) return 7;
  /* A pointer copied as bytes keeps its provenance. */
  int *ip = &a, *jp = 0;
  __builtin_memcpy(&jp, &ip, sizeof ip);
  *jp = 9;
  if (a != 9) return 8;
  /* The largest size the slice admits. */
  long big[512], big2[512];
  for (int i = 0; i < 512; i++) { big[i] = i * 3 - 700; big2[i] = 0; }
  __builtin_memcpy(big2, big, 4096);
  for (int i = 0; i < 512; i++) if (big2[i] != i * 3 - 700) return 9;
  /* The operands are evaluated once each. */
  int k = 0;
  int arr[4] = { 1, 2, 3, 4 };
  __builtin_memcpy(&arr[k++], &arr[3], sizeof arr[0]);
  if (k != 1 || arr[0] != 4 || arr[1] != 2) return 10;
  /* Both pointers come from calls: each is called once, and the first
     pointer stays live across the call that computes the second. */
  for (int i = 0; i < 8; i++) cbuf[i] = (unsigned char)(0x30 + i);
  __builtin_memcpy(dst_of(), src_of(), 5);
  if (ndst != 1 || nsrc != 1) return 17;
  if (cdst[0] != 0 || cdst[1] != 0 || cdst[7] != 0) return 18;
  for (int i = 0; i < 5; i++) if (cdst[2 + i] != cbuf[1 + i]) return 19;
  /* The operand of sizeof is not evaluated (C17 6.5.3.4p2). */
  __builtin_memcpy(cdst, cbuf, sizeof *src_of());
  if (nsrc != 1 || cdst[0] != cbuf[0]) return 20;
  /* A copy in the first clause of a for runs before the first test of
     the condition, which is false only if it has. */
  int fa = 1, fb = 0, fn = 0;
  for (__builtin_memcpy(&fb, &fa, sizeof fa); fb == 0;) { fn++; break; }
  if (fn != 0 || fb != 1) return 21;
  /* A copy of 0 bytes still evaluates its operands, once each. */
  int z = 0, w = 0;
  __builtin_memcpy(&dst[z++], &src[w++], 0);
  if (z != 1 || w != 1 || dst[0] != src[12]) return 13;
  /* Its value discarded by a cast to void, a comma and a for clause. */
  (void)__builtin_memcpy(&arr[1], &arr[2], sizeof arr[1]);
  if (arr[1] != 3) return 14;
  int m = (__builtin_memcpy(&arr[2], &arr[3], (unsigned long)4), arr[2]);
  if (m != 4) return 15;
  for (int i = 0; i < 2; i++, (void)0) __builtin_memcpy(&arr[i], &arr[i + 1], sizeof arr[0]);
  for (int i = 0; i < 1; __builtin_memcpy(&arr[3], &arr[0], sizeof arr[0])) i++;
  if (arr[0] != 3 || arr[1] != 4 || arr[3] != 3) return 16;
  putchar('0' + b);
  putchar('0' + a);
  putchar('\n');
  return 0;
}
