/* In the slice (original work, Apache-2.0): structures and unions with
   members holding pointers to functions, as main admitted them before
   fn-ptr F3a (zlib's z_stream inside its gz_state, nauty's struct
   sigaction): objects of them, zero-initialised and with members
   initialised by the direct conversion of a null pointer constant
   (`(free_func)0`, `(long)0`, `(void *)0`, `1 - 1`), other members read
   through a pointer, also through a nested structure member
   (`state->strm.avail_in`), a union of two function pointers declared
   and its address passed, and a whole structure copied (`*p = *q`).
   Under F3a (C17 6.7.2.1p15), the `cbh` block stores into, loads and
   calls through a function pointer member by a first-member conversion,
   an object pointer, with no member-selection node. Selecting such a
   member, and storing another value of a type holding a function
   pointer into a member or its subobject, are admitted since fn-ptr
   F3b-i for a member type of the slice (accept/fnptr-member-access.c),
   and refused for one outside it, such as a pointer to a variadic
   function (tests/intake/reject/fnptr-member*.c). */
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

/* A member written and read through a first-member conversion (C17
   6.7.2.1p15), with no member access, and the structure copied whole
   between: the copy carries the function pointer's bytes. */
typedef int (*cbf)(int);
struct cbh { cbf cb; long k; };
/* Null pointer constants other than a literal `0`, at static and
   automatic storage, observed through a first-member conversion. */
static struct cbh g_cz = { (long)0, 1L }, g_cv = { (void *)0, 2L };
static int twice(int x) { return 2 * x; }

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
  {
    struct cbh c1 = {0}, c2;
    if (*(cbf *)&c1 != 0) r |= 128;
    *(cbf *)&c1 = twice;
    c1.k = 4L;
    c2 = c1;
    if ((*(cbf *)&c2)(21) != 42 || c2.k != 4L) r |= 256;
  }
  {
    struct cbh c3 = { 1 - 1, 5L };
    if (*(cbf *)&g_cz != 0 || *(cbf *)&g_cv != 0 || *(cbf *)&c3 != 0 || g_cz.k + g_cv.k + c3.k != 8L) r |= 512;
  }
  a.flags = 9;
  return (r != 0) + (a.flags == 9 ? 0 : 2);
}
