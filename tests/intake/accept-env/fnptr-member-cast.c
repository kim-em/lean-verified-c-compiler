/* Foreign component of accept/fnptr-member-cast.c (original work,
   Apache-2.0): the structure and union objects the unit reaches through
   object pointers, so that its accesses land in real aggregates
   (C17 6.7.2.1p15, p16). Their function-pointer members start null; the
   unit stores its own functions into them and calls them. */
typedef int (*F)(int);
struct S { F cb; };
union U { F cb; long n; };
struct T { long tag; F cb; };

static struct S s_obj;
static union U u_obj;
static struct T t_obj = { 7, 0 };

struct S *get_s(void) { return &s_obj; }
union U *get_u(void) { return &u_obj; }
struct T *get_t(void) { return &t_obj; }
/* Whether the members hold a pointer now, read as members, and the
   tag next to t_obj's, which the unit's store must leave alone. */
int set_s(void) { return s_obj.cb != 0; }
int set_t(void) { return t_obj.cb != 0; }
long tag_t(void) { return t_obj.tag; }
/* A pointer foreign code supplies: the address of a function the unit
   defines, which the unit loads and calls at its own type (C17
   6.5.2.2p9). */
int unit_twice(int x);
F held = unit_twice;
/* The same, written by a foreign call after startup. */
F late;
void set_late(void) { late = unit_twice; }
/* A call through the union's member, as stored by the unit. */
int call_u(int x) { return u_obj.cb(x); }
