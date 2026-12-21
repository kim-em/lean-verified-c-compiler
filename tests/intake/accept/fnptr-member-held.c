/* In the slice (original work, Apache-2.0): structures and unions with
   members holding pointers to functions, none of them read, assigned,
   called through or addressed, as main admitted before fn-ptr F3a
   (zlib's z_stream inside its gz_state, nauty's struct sigaction):
   objects of them, zero-initialised and with null members, other members
   read through a pointer, also through a nested structure member
   (`state->strm.avail_in`), a union of two function pointers declared
   and passed, and a whole structure copied (`*p = *q`). Their accesses
   and initialisation to a function stay fn-ptr F3b's
   (tests/intake/reject/fnptr-member*.c). */
typedef void *(*alloc_func)(void *opaque, unsigned items, unsigned size);
typedef void (*free_func)(void *opaque, void *address);
/* No padding byte, so that a whole structure may be assigned. */
struct strm {
  const unsigned char *next_in;
  alloc_func zalloc;
  free_func zfree;
  void *opaque;
  unsigned avail_in;
  unsigned avail_out;
};
struct state {
  int mode;
  int how;
  struct strm strm;
  long pos;
};
union handler {
  void (*plain)(int);
  void (*info)(int, void *, void *);
};
struct act {
  union handler h;
  unsigned long mask[2];
  int flags;
};

static struct state g_state;
static struct state g_init = { 2, 0, { 0, 0, (free_func)0, 0, 5u, 0u }, 40L };

/* Members initialised to a cast null pointer through an element, then a
   member (an element-then-member path), at static and automatic
   storage. */
static struct strm g_arr[2] = { [1] = { .zfree = (free_func)0, .avail_in = 3u } };

static void touch(union handler *h) { (void)h; }

static int read_mode(const struct state *s) { return s->mode; }

int main(void) {
  struct state local = {0};
  struct state *p = &local;
  struct act a;
  int r = 0;
  touch(&a.h);
  p->mode = 1;
  p->strm.avail_in = 7u;
  p->pos = 3L;
  g_state = *p;
  if (g_state.strm.avail_in != 7u) r |= 1;
  if (read_mode(&g_state) != 1) r |= 2;
  if (g_init.strm.avail_in != 5u || g_init.pos != 40L || read_mode(&g_init) != 2) r |= 4;
  *p = g_init;
  if (p->strm.avail_in != 5u) r |= 8;
  {
    struct state *q = &g_state;
    *p = *q;
    if (p->strm.avail_in != 7u || p->mode != 1) r |= 32;
  }
  {
    struct strm arr[2] = { [1] = { .zalloc = (alloc_func)0, .zfree = (free_func)0, .avail_in = 6u } };
    if (arr[1].avail_in + g_arr[1].avail_in != 9u || arr[0].avail_in != 0u) r |= 64;
  }
  a.flags = 9;
  return r + (a.flags == 9 ? 0 : 16);
}
