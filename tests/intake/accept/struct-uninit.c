/* In the slice: automatic structures and arrays of structures declared
   without an initialiser, every member read stored first: filled through
   a pointer by another function (a hash context, as WjCryptLib's), by
   member assignments, element by element, a structure declared in a loop
   body (reached again on each iteration), one whose declaration a goto
   jumps past (C17 6.8p3), and a structure holding a
   union only through a pointer (original work, Apache-2.0). */
int putchar(int c);

struct ctx { unsigned long len; unsigned st[4]; unsigned char buf[8]; unsigned n; };
struct pt { char c; int x; long y; };
union u { unsigned i; unsigned char b[4]; };
struct ref { union u *p; int k; };

static void ctx_init(struct ctx *c) {
  c->len = 0;
  c->n = 0;
  for (int i = 0; i < 4; i++) c->st[i] = 0x01234567u * (unsigned)(i + 1);
}

static void ctx_add(struct ctx *c, unsigned char b) {
  c->buf[c->n % 8] = b;
  c->n++;
  c->len += b;
  c->st[b & 3] = (c->st[b & 3] << 5 | c->st[b & 3] >> 27) ^ b;
}

static unsigned ctx_done(struct ctx *c) {
  unsigned h = (unsigned)c->len;
  for (int i = 0; i < 4; i++) h = h * 31u + c->st[i];
  return h ^ c->n;
}

static void hex(unsigned v) {
  for (int i = 28; i >= 0; i -= 4) {
    unsigned d = (v >> i) & 15u;
    putchar(d < 10 ? '0' + d : 'a' + (d - 10));
  }
  putchar('\n');
}

static void set_ref(struct ref *r, union u *p) { r->p = p; r->k = 3; }

int main(void) {
  struct ctx c;
  ctx_init(&c);
  for (int i = 0; i < 20; i++) ctx_add(&c, (unsigned char)(i * 7 + 1));
  hex(ctx_done(&c));

  struct pt p;
  p.c = 'a';
  p.x = 2;
  p.y = 40;
  hex((unsigned)(p.c + p.x + p.y));

  struct pt a[3];
  for (int i = 0; i < 3; i++) {
    a[i].c = (char)('0' + i);
    a[i].x = i * 10;
    a[i].y = -i;
  }
  hex((unsigned)(a[0].c + a[1].x + a[2].y + a[2].c));

  unsigned t = 0;
  for (int i = 0; i < 3; i++) {
    struct pt q;
    q.c = (char)i;
    q.x = i + 1;
    q.y = 2 * i;
    t += (unsigned)(q.c + q.x * q.y);
  }
  hex(t);

  {
    goto fill;
    struct pt w;
  fill:
    w.c = 'w';
    w.x = 5;
    w.y = 6;
    hex((unsigned)(w.c + w.x + w.y));
  }

  union u v = { 0x11223344u };
  struct ref r;
  set_ref(&r, &v);
  hex(r.p->i + (unsigned)r.k);
  return 0;
}
