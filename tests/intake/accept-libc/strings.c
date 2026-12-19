/* In the slice since string-literal expressions (original work,
   Apache-2.0), linked with the C library only (tests/run.sh,
   accept-libc): string literals as expressions (C17 6.4.5), each an array
   of static storage duration converted to a pointer to its first element
   (6.3.2.1p3): passed to the C library's puts (C17 7.21.7.9) directly and
   through a const char *, indexed, walked to its terminating null, wide
   and UTF-16 and UTF-32 literals read through their element types, and a
   literal's size taken (sizeof, 6.5.3.4p4, no conversion).
   calls (one name per call site): puts puts puts puts */
#include <stdio.h>
#include <uchar.h>
#include <wchar.h>

static int len(const char *s) {
  int n = 0;
  while (s[n] != 0) n++;
  return n;
}

static const char *pick(int i) {
  if (i) return "picked one";
  return "picked zero";
}

int main(void) {
  puts("hello, world");
  const char *p = "pointer";
  puts(p);
  puts(pick(0));
  puts(pick(1));
  int bad = 0;
  if (len("abcde") != 5) bad = bad + 1;
  if ("xyz"[2] != 'z') bad = bad + 2;
  if (sizeof("four") != 5) bad = bad + 4;
  const char16_t *u = u"uv";
  if (u[1] != 'v' || u[2] != 0) bad = bad + 8;
  const char32_t *w = U"\U0001F600";
  if (w[0] != 0x1F600) bad = bad + 16;
  const wchar_t *l = L"lw";
  if (l[0] != 'l') bad = bad + 32;
  return bad;
}
