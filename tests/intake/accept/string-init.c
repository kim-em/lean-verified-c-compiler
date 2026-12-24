/* In the slice since milestone 4 (original work, Apache-2.0): arrays
   initialised from string literals (C17 6.7.9p14, p15). An automatic
   array is written from the literal's code units, the terminating null
   included if there is room, and the elements left over are zero
   (6.7.9p21); a static array holds the same bytes from startup. The
   literal of `sizeof "abc"` is never evaluated. Wide and UTF-16/32
   literals initialise arrays of their element types. The checksums are
   reduced modulo a prime after each step, so the previous remainder is
   below 1000003 and `t * 31 + c` fits an int: no signed arithmetic
   overflows. Before ext_poke writes b, b is dumped; at the end every
   element of the string-initialised arrays outside the loop is printed (six copied bytes of grw's rows) (the hexadecimal helpers dc, du, ds, dw and di), so each copied unit and each zero-filled element is compared
   with gcc's; the loop's arrays, rewritten on each pass, are checked
   element by element in place on each pass. */
int putchar(int c);
int ext_sum(char *s, int n);
int ext_ok(unsigned char *s);
void ext_poke(char *s);
/* A later designator overriding an element of a string-initialised array
   (C17 6.7.9p19): the frontend expands the literal into element
   initialisers. */
struct S4 { char a[4]; };
struct S4 gso = { .a = "ab", .a[2] = 'x' };
/* sizeof of a literal at file scope: for its literal object see
   Slice.prune. */
int gsz = sizeof "abc" + sizeof u"\U0001F600";
char gsa[sizeof "ab"] = "ab";
/* A wide member at a nonzero offset, with a zero-filled tail. */
struct WM { int n; unsigned short w[4]; };

char g[] = "global";
static char gs[10] = "st";
unsigned char gu[4] = "\xff\x80";
static char ls[] = "file static";
/* const arrays (the qualifiers slice): at file scope in .rodata. */
const char gc[] = "constant";
static const unsigned short gcw[3] = u"\x4321";
/* Static arrays of wider elements: each code unit at its width. */
static unsigned short gw[4] = u"\x1234\xabcd";
unsigned int gW[3] = U"\x10ffff";

struct rec { int n; char name[6]; unsigned char tag[3]; };
/* Brace elision through a nested structure (6.7.9p20). */
struct nest { struct { char a[3]; } inner; int n; };
struct nest gn = { "x", 4 };
/* A static member at a nonzero offset, between two other fields. */
struct srec { int x; char s[6]; short y; };
static struct srec gsr = { 7, "abc", -3 };
/* Rows of a static member: each row from its literal at the row stride,
   the nulls in place. Indexing the rows is outside the slice, so the
   bytes are read through a copy of the whole object. */
struct rows { int k; char a[2][3]; short z; };
static struct rows grw = { 9, { "ab", "c" }, -2 };
/* Static wide members that fit their literals only without the null
   (6.7.9p15), each followed by a nonzero member the null would hit. */
struct wfit { unsigned short u[2]; short k; unsigned int w[1]; int z; };
static struct wfit gwf = { u"\U0001F600", 5, U"\x10ffff", -9 };
/* A 32-bit code unit with its top byte set: the escape's bit pattern
   0xffffffff, read as the target's wchar_t, a 32-bit two's complement
   int, is -1 (6.4.4.4p9, 6.4.5p4; 6.2.6.2p2 allows other
   representations). */
static int gL[1] = L"\xffffffff";
union ustr { int n; char s[6]; };
/* A union's later member, designated (6.7.9p7): its bytes from the
   literal, the rest of the member zero. */
static union ustr gus = { .s = "ab" };

static int sum(char *p, int n) {
  int s = 0;
  for (int i = 0; i < n; i++) s = (s * 31 + p[i]) % 1000003;
  return s;
}

static void puts_n(char *p) { while (*p) putchar(*p++); putchar('\n'); }

/* One value, in hexadecimal, then a space (the dump helpers below end
   each array's line). */
static void hex(unsigned int v) {
  unsigned int d = 1;
  while (v / d >= 16) d *= 16;
  for (; d; d /= 16) {
    int x = v / d % 16;
    putchar(x < 10 ? '0' + x : 'a' + x - 10);
  }
  putchar(' ');
}
static void dc(const char *p, int n) { for (int i = 0; i < n; i++) hex((unsigned char)p[i]); putchar('\n'); }
static void du(const unsigned char *p, int n) { for (int i = 0; i < n; i++) hex(p[i]); putchar('\n'); }
static void ds(const unsigned short *p, int n) { for (int i = 0; i < n; i++) hex(p[i]); putchar('\n'); }
static void dw(const unsigned int *p, int n) { for (int i = 0; i < n; i++) hex(p[i]); putchar('\n'); }
static void di(const int *p, int n) { for (int i = 0; i < n; i++) hex((unsigned int)p[i]); putchar('\n'); }

int main(void) {
  char a[] = "ok";
  if (sizeof a != 3 || a[0] != 'o' || a[1] != 'k' || a[2] != 0) return 1;
  char b[8] = "hi";
  for (int i = 2; i < 8; i++) if (b[i] != 0) return 2;
  char c[3] = "abc";
  if (c[2] != 'c') return 3;
  if (sizeof "abc" != 4) return 4;
  /* sizeof of wide and UTF-8 literals: the code units and the null, each of the
     element's size (6.4.5p6, 6.5.3.4p4): a surrogate pair is two UTF-16
     units, U+00E9 two UTF-8 units. */
  if (sizeof L"ab" != 12 || sizeof u"\U0001F600" != 6 || sizeof U"ab" != 12 || sizeof u8"\u00e9" != 3) return 36;
  /* Pieces of 8, 4, 2 and 1 bytes: 23 bytes with the null. */
  char d[] = "the quick brown fox ju";
  if (sizeof d != 23 || d[21] != 'u' || d[22] != 0) return 5;
  puts_n(d);
  /* A long copy: 220 bytes with the null, 27 pieces of 8 bytes and one of
     4, an address temporary per piece at a nonzero offset; every byte checked, the last ones too. */
  char lc[] = "0123456789abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ"
              "0123456789abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ"
              "0123456789abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ"
              "0123456789abcdefghijklmnopqrstuvw";
  if (sizeof lc != 220) return 22;
  for (int i = 0; i < 219; i++) {
    int j = i % 62;
    int want = j < 10 ? '0' + j : j < 36 ? 'a' + (j - 10) : 'A' + (j - 36);
    if (lc[i] != want) return 22;
  }
  if (lc[219] != 0 || ext_sum(lc, 219) != sum(lc, 219)) return 22;
  /* A long zero fill, as a loop. */
  char buf[300] = "x";
  for (int i = 1; i < 300; i++) if (buf[i] != 0) return 6;
  unsigned char hi[] = "\xff\x80\x7f";
  if (hi[0] != 255 || hi[1] != 128 || hi[2] != 127 || hi[3] != 0) return 7;
  signed char sc[] = "\xff";
  if (sizeof sc != 2 || sc[0] != -1) return 8;
  int w[4] = L"ab";
  if (w[0] != 'a' || w[1] != 'b' || w[2] != 0 || w[3] != 0) return 9;
  unsigned short u16[] = u"\x1234z";
  if (sizeof u16 != 6 || u16[0] != 0x1234 || u16[1] != 'z' || u16[2] != 0) return 10;
  /* A supplementary character is a surrogate pair in UTF-16: two units,
     an exact fit, so only the null is dropped. */
  unsigned short sp[2] = u"\U0001F600";
  if (sp[0] != 0xd83d || sp[1] != 0xde00) return 26;
  unsigned int u32[2] = U"\x10ffff";
  if (u32[0] != 0x10ffff || u32[1] != 0) return 11;
  /* A braced UTF-8 literal (6.7.9p14), two code units for U+00E9, the
     bytes after an interior null kept. */
  unsigned char u8s[] = {u8"\u00e9\0z"};
  if (sizeof u8s != 5 || u8s[0] != 0xc3 || u8s[1] != 0xa9 || u8s[2] != 0 || u8s[3] != 'z' || u8s[4] != 0) return 18;
  char mid[6] = "a\0b";
  if (mid[0] != 'a' || mid[1] != 0 || mid[2] != 'b' || mid[3] != 0 || mid[5] != 0) return 19;
  struct rec r = { 3, "abc", "xy" };
  if (r.n != 3 || r.name[2] != 'c' || r.name[3] != 0 || r.name[5] != 0 || r.tag[1] != 'y') return 12;
  /* Each pass's arrays are new objects (6.2.4p6), checked after their
     initialisation; the storage is dirtied after the checks, so storage
     reused by the next pass exposes a missed copy or zero-fill store. */
  int t = 0;
  for (int k = 0; k < 3; k++) {
    char e[6] = "pq";
    if (e[0] != 'p' || e[1] != 'q') return 39;
    t += e[0] + e[1];
    for (int j = 2; j < 6; j++) if (e[j] != 0) return 13;
    for (int j = 0; j < 6; j++) e[j] = 'z';
    /* Wide: after the copy and its null, the zero loop over two 2-byte
       and two 4-byte elements; and the one-element tails, one store of a
       whole 2-byte and 4-byte zero element. */
    unsigned short ew[5] = u"\x1234\x5678";
    unsigned int eW[4] = U"\x10ffff";
    unsigned short e1[3] = u"x";
    unsigned int e2[3] = U"x";
    if (e1[0] != 'x' || e1[1] != 0 || e1[2] != 0 || e2[0] != 'x' || e2[1] != 0 || e2[2] != 0) return 44;
    for (int j = 0; j < 3; j++) { e1[j] = 0xffff; e2[j] = 0xffffffffu; }
    if (ew[0] != 0x1234 || ew[1] != 0x5678) return 24;
    for (int j = 2; j < 5; j++) if (ew[j] != 0) return 24;
    if (eW[0] != 0x10ffff || eW[1] != 0 || eW[2] != 0 || eW[3] != 0) return 25;
    for (int j = 0; j < 5; j++) ew[j] = 0xffff;
    for (int j = 0; j < 4; j++) eW[j] = 0xffffffffu;
  }
  if (t != 3 * ('p' + 'q')) return 13;
  /* Statics, and arrays passed to a function compiled by gcc. */
  if (sizeof g != 7 || sizeof ls != 12) return 45;
  puts_n(g); puts_n(gs); puts_n(ls);
  if (gu[0] != 255 || gu[2] != 0) return 14;
  if (gw[0] != 0x1234 || gw[1] != 0xabcd || gw[2] != 0 || gw[3] != 0) return 20;
  if (gW[0] != 0x10ffff || gW[1] != 0 || gW[2] != 0) return 21;
  /* String members of an automatic array of structures: the element
     stride and each member's offset and zero fill. */
  struct rec ra[2] = { { 1, "abcde", "pq" }, { 2, "f", "" } };
  if (ra[0].n != 1 || ra[0].name[4] != 'e' || ra[0].name[5] != 0 || ra[0].tag[1] != 'q' || ra[0].tag[2] != 0) return 28;
  if (ra[1].n != 2 || ra[1].name[0] != 'f' || ra[1].name[1] != 0 || ra[1].name[5] != 0) return 28;
  if (ra[1].tag[0] != 0 || ra[1].tag[1] != 0 || ra[1].tag[2] != 0) return 28;
  struct nest ln = { "yz", 5 };
  if (ln.inner.a[0] != 'y' || ln.inner.a[1] != 'z' || ln.inner.a[2] != 0 || ln.n != 5) return 27;
  if (gn.inner.a[0] != 'x' || gn.inner.a[1] != 0 || gn.inner.a[2] != 0 || gn.n != 4) return 27;
  const char lcs[6] = "con";
  /* An automatic const array, its bound from the literal. */
  const char lci[] = "ok";
  if (sizeof lci != 3 || lci[0] != 'o' || lci[1] != 'k' || lci[2] != 0) return 37;
  if (sizeof gc != 9 || gc[7] != 't' || gc[8] != 0 || gcw[0] != 0x4321 || gcw[1] != 0 || gcw[2] != 0) return 29;
  if (lcs[2] != 'n' || lcs[3] != 0 || lcs[5] != 0) return 29;
  if (gsr.x != 7 || gsr.s[0] != 'a' || gsr.s[2] != 'c' || gsr.s[3] != 0 || gsr.s[5] != 0 || gsr.y != -3) return 23;
  char rb[sizeof grw];
  __builtin_memcpy(rb, &grw, sizeof grw);
  if (sizeof grw != 12 || rb[4] != 'a' || rb[5] != 'b' || rb[6] != 0 || rb[7] != 'c' || rb[8] != 0 || rb[9] != 0) return 30;
  if (grw.k != 9 || grw.z != -2) return 30;
  /* A member at offset 1 of an 8-byte-aligned structure (the `long`):
     its 8-byte piece goes to an unaligned address, so the stores may not
     assume the store width's alignment. */
  struct oddm { char c; char s[12]; long l; } om = { 7, "abcdefghijk" };
  if (om.c != 7 || om.s[11] != 0) return 32;
  for (int i = 0; i < 11; i++) if (om.s[i] != 'a' + i) return 32;
  if (gwf.u[0] != 0xD83D || gwf.u[1] != 0xDE00 || gwf.k != 5 || gwf.w[0] != 0x10ffff || gwf.z != -9) return 33;
  int lw[2] = L"\xffffffff";
  unsigned int lU[3] = U"\xff000001\x80000000";
  if (gL[0] != -1 || lw[0] != -1 || lw[1] != 0 || lU[0] != 0xff000001u || lU[1] != 0x80000000u || lU[2] != 0) return 34;
  /* An ordinary token takes the prefix of an adjacent u token (6.4.5p5):
     four UTF-16 units, an exact fit, no null between or after them. */
  unsigned short cs[4] = "A" u"\U0001F600" "B";
  if (cs[0] != 0x41 || cs[1] != 0xD83D || cs[2] != 0xDE00 || cs[3] != 0x42) return 35;
  union ustr lus = { .s = "xyz" };
  if (gus.s[0] != 'a' || gus.s[1] != 'b' || gus.s[2] != 0 || gus.s[5] != 0) return 31;
  if (lus.s[0] != 'x' || lus.s[2] != 'z' || lus.s[3] != 0 || lus.s[4] != 0 || lus.s[5] != 0) return 31;
  if (ext_sum(a, 2) != sum(a, 2)) return 15;
  if (ext_sum(d, 22) != sum(d, 22)) return 16;
  if (!ext_ok(hi)) return 17;
  /* Writes through the escaped pointer, by gcc's code: a copied byte and
     a zero-filled one (6.5.2.2p4 and its footnote; the call's full
     expression is sequenced before the reads, 6.8p4). */
  if (b[0] != 'h' || b[1] != 'i') return 40;
  dc(b, 8);
  struct S4 so = { .a = "ab", .a[2] = 'x' };
  if (so.a[0] != 'a' || so.a[1] != 'b' || so.a[2] != 'x' || so.a[3] != 0) return 41;
  if (gso.a[0] != 'a' || gso.a[1] != 'b' || gso.a[2] != 'x' || gso.a[3] != 0) return 41;
  if (gsz != 10 || sizeof gsa != 3 || gsa[0] != 'a' || gsa[1] != 'b' || gsa[2] != 0) return 42;
  struct WM wm = { 7, u"\x1234" };
  if (wm.n != 7 || wm.w[0] != 0x1234 || wm.w[1] != 0 || wm.w[2] != 0 || wm.w[3] != 0) return 43;
  ext_poke(b);
  if (b[0] != 'Q' || b[1] != 'i' || b[7] != 'R') return 38;
  puts_n(r.name);
  dc(so.a, 4); dc(gso.a, 4); dc(gsa, 3); ds(wm.w, 4);
  dc(a, 3); dc(b, 8); dc(c, 3); dc(d, 23); dc(lc, 220); dc(buf, 300); du(hi, 4); dc(mid, 6);
  hex((unsigned char)sc[0]); hex((unsigned char)sc[1]); putchar('\n');
  di(w, 4); ds(u16, 3); ds(sp, 2); dw(u32, 2); du(u8s, 5);
  dc(r.name, 6); du(r.tag, 3); dc(ra[0].name, 6); du(ra[0].tag, 3); dc(ra[1].name, 6); du(ra[1].tag, 3);
  dc(ln.inner.a, 3); dc(gn.inner.a, 3); dc(lcs, 6); dc(lci, 3); dc(gc, 9); ds(gcw, 3);
  dc(g, 7); dc(gs, 10); du(gu, 4); dc(ls, 12); ds(gw, 4); dw(gW, 3);
  dc(gsr.s, 6); dc(rb + 4, 6); dc(om.s, 12); ds(gwf.u, 2); dw(gwf.w, 1); di(gL, 1); di(lw, 2); dw(lU, 3);
  ds(cs, 4);
  /* The union members element by element, as dc prints them (taking a
     union member's address through a pointer is refused,
     slice.union-addr). */
  for (int i = 0; i < 6; i++) hex((unsigned char)gus.s[i]);
  putchar('\n');
  for (int i = 0; i < 6; i++) hex((unsigned char)lus.s[i]);
  putchar('\n');
  return 0;
}
