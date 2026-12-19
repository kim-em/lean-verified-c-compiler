/* In the slice since literal addresses in static initialisers (original
   work, Apache-2.0): a string literal in the initialiser of an object of
   static storage duration is an address constant (C17 6.6p9), the
   address of the literal's array object (6.4.5p6), which the semantics
   resolves by the literal's symbol `.str.N` (`C.Linked.resolve`,
   `Linked.strBlock`) and the compiler emits as a relocation against the
   unit's read-only object `tag..str.N` (`Emit.refLabel`): a pointer, an
   array of pointers with a null, an offset into a literal, and a
   structure member. */
int putchar(int c);

static void print(const char *s) {
  while (*s) { putchar(*s); s++; }
}

const char *s = "hi\n";
static const char *words[] = {"one\n", "two\n", 0};
const char *tail = "xyz\n" + 1;
struct entry { const char *name; int n; };
static const struct entry table[2] = {{"a\n", 1}, {"bc\n", 2}};

int main(void) {
  print(s);
  for (const char *const *w = words; *w; w++) print(*w);
  print(tail);
  for (int i = 0; i < 2; i++) print(table[i].name);
  if (s[0] != 'h' || tail[0] != 'y') return 1;
  return table[1].name[1] - 'c';
}
