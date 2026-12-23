/* In the slice (original work, Apache-2.0): accesses through a
   type-changing pointer conversion written inline that are read in
   place, the slice.pun read lift (Slice.checkCondArms, the rd flag;
   docs/C-SEMANTICS.md, *Accesses read in place*):
   - a byte of a member array element, as membyte.c spells it,
     ((const unsigned char *)&r->words[i])[k];
   - a byte of an array of structures, as quake's common.c spells it
     ((byte *)info)[i], here from the whole array, ((byte *)&info)[i], so
     that the offsets stay within the object the view starts from (C17
     6.3.2.3p7; docs/C-SEMANTICS.md c17-5);
   - a member array element of a structure reached through a converted
     byte offset, as quake's sv_move.c,
     ((edict_t *)((byte *)sv.edicts + e))->v.origin[2], with an int, here
     with sv.edicts a pointer to the whole array for the same reason;
   - a byte member through a conversion of a call's result, as sqlite's
     ((MemPage *)sqlite3PagerGetExtra(p))->isInit;
   - a byte of a pointer object read after its pointee's lifetime ends
     (c17-144), only compared;
   - a byte read beside an unsequenced store to a declared scalar.
   Each value is printed in full, and the program's output compared with
   gcc's. */
int putchar(int c);

typedef unsigned char byte;

struct record { unsigned words[4]; unsigned tag; };
static struct record rec = { { 0x01020304u, 0x05060708u, 0x090a0b0cu, 0x0d0e0f10u }, 7 };

static unsigned byte_sum(const struct record *r) {
  unsigned s = 0; int i, k;
  for (i = 0; i < 4; i++)
    for (k = 0; k < 4; k++)
      s = s * 33u + ((const unsigned char *)&r->words[i])[k];
  return s;
}

typedef struct { char name[4]; int pos; } entry;

static unsigned crc_bytes(void) {
  entry info[2] = { { "ab", 258 }, { "cd", 772 } };
  unsigned s = 0; int i;
  for (i = 0; i < (int)sizeof info; i++)
    s = s * 31u + ((byte *)&info)[i];
  return s;
}

typedef struct { int origin[3]; int enemy; } entvars;
typedef struct edict_s { int free; entvars v; } edict;
static edict edicts[3] = { { 0, { { 1, 2, 3 }, 0 } }, { 0, { { 4, 5, 6 }, 0 } }, { 0, { { 7, 8, 9 }, 0 } } };
struct server { edict (*edicts)[3]; };
static struct server sv = { &edicts };

static int origin2(int off) {
  return ((edict *)((byte *)sv.edicts + off))->v.origin[2];
}

typedef struct MemPage { unsigned char isInit; int x; } MemPage;
static MemPage page = { 1, 5 };
static void *extra(void *p) { (void)p; return &page; }

static int is_init(void) {
  return ((MemPage *)extra(0))->isInit != 0;
}

static int *dangling;
static int dead_byte(void) {
  { int x = 3; dangling = &x; }
  return ((unsigned char *)&dangling)[0] <= 255;
}

struct S { unsigned char c; int n; };
static struct S s = { 9, 1 };
static int plain_write(void) {
  int y = 0;
  return ((struct S *)(unsigned long)&s)->c + (y = 4) + (s.n = 2);
}

static void dec(unsigned long x) {
  if (x >= 10) dec(x / 10);
  putchar('0' + (int)(x % 10));
}

static void digit(unsigned long x) { dec(x); putchar(' '); }

int main(void) {
  digit(byte_sum(&rec));
  digit(crc_bytes());
  digit((unsigned long)origin2((int)sizeof(edict)));
  digit((unsigned long)origin2(2 * (int)sizeof(edict)));
  digit((unsigned long)is_init());
  digit((unsigned long)dead_byte());
  digit((unsigned long)plain_write());
  digit((unsigned long)s.n);
  putchar('\n');
  return 0;
}
