/* In the slice since literal addresses in static initialisers (original
   work, Apache-2.0). A string literal that initialises a pointer of
   static storage duration is converted to a pointer to the first
   element of its array object (C17 6.4.5p6, 6.3.2.1p3), an address
   constant (6.6p9). Such an address constant, for a complete object
   type, plus an integer constant expression is also a constant
   expression a static initialiser may be (6.6p7), within the array or
   one past it (6.5.6p8). (A literal initialising a char array, 6.7.9p14,
   gives no address.) The semantics resolves the address by the
   literal's symbol `.str.N` (`C.Linked.resolve`, `Linked.strBlock`), and
   the compiler emits it as a relocation against the unit's read-only
   object `tag..str.N` (`Emit.refLabel`). Covered: a pointer, an array of
   pointers with a null, an offset into a literal, one past its end, an
   offset scaled by a wide literal's code unit (2 and 4 bytes), and a
   structure member. */
int putchar(int c);

static void print(const char *s) {
  while (*s) { putchar(*s); s++; }
}

const char *s = "hi\n";
static const char *words[] = {"one\n", "two\n", 0};
const char *tail = "xyz\n" + 1;
const char *past = "xy" + 3;
const unsigned short *wide = u"AB" + 1;
const unsigned *wide4 = U"AB" + 1;
struct entry { const char *name; int n; };
static const struct entry table[2] = {{"a\n", 1}, {"bc\n", 2}};

int main(void) {
  print(s);
  if (words[2] != 0) return 3;
  for (int i = 0; i < 2; i++) print(words[i]);
  print(tail);
  for (int i = 0; i < 2; i++) print(table[i].name);
  if (s[0] != 'h' || tail[0] != 'y') return 1;
  if (past[-2] != 'y' || wide[0] != 'B' || wide[1] != 0) return 2;
  if (wide4[0] != 'B' || wide4[1] != 0) return 4;
  return table[1].name[1] - 'c';
}
