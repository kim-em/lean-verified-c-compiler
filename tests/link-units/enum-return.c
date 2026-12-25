/* Refused by the link check since docs/design/ENUMS.md E3-ii round 3
   (Driver.CLinkCheck.enumOutOK; formerly tests/intake/accept/enum-return.c):
   calls of an external function whose result has an enumerated type, one
   whose value is discarded and one whose value is compared. The intake
   takes the unit; the link check refuses the declaration of get at line 12,
   which no C unit of the link defines: the environment's definition is
   read in one unit's tables, and another unit's enumerated type (GCC's
   packed attribute) may be compatible with types the semantics does not
   relate. The function and main are in its foreign component,
   enum-return-env.c; GCC's build prints 42 (original work, Apache-2.0). */
enum e { A, B };
enum e get(void);
int f(void) { get(); return get() == B ? 4 : 2; }
