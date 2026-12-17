/* Outside the slice: the unit with `char data[]` of a two-unit program
   whose other unit declares the same structure with `char data[1]`:
   `struct S { char tag; char data[1]; }; struct S s;
    struct S *get(void) { return &s; }`.
   C17 6.2.7p1 and 6.7.6.2p6 make the two types compatible, of sizes 1
   and 2, which the semantics' layout requirement (`CompMatch`) does not
   relate, so the pair would not link, nor would a `va_arg(ap, struct S *)`
   of a `struct S *` passed from one to the other be defined
   (docs/C-SEMANTICS.md, Known imprecisions). The intake refuses this
   unit, so lean-cc never compiles such a pair (original work,
   Apache-2.0).
   expect: slice.member */
struct S { char tag; char data[]; };
struct S *get(void);
int main(void) { return get()->tag; }
