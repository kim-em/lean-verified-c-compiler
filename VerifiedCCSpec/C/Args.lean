/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.C.Mem
import CFrontend.Ast.Program

/-!
# The program's arguments: `int main(int argc, char *argv[])`

C17 5.1.2.2.1: in a hosted environment, `main` may be defined with two
parameters, `int argc` and `char *argv[]` (or equivalent). The host
environment supplies the arguments: `argc` is nonnegative, `argv[0]` to
`argv[argc - 1]` point to strings, `argv[argc]` is a null pointer, and the
parameters and the strings they point to are modifiable by the program
and keep their last-stored values between program startup and program
termination (5.1.2.2.1p2).

The arguments are part of the closed program's start state
(`CState.start`, `closedInit`): a list of strings, each its bytes without
the terminating null character (`ProgArgs`), any list the host can supply
(`ProgArgs.OK`). At startup the environment places them in memory
(`ArgsMem`): one object per string, holding its bytes and the null
character (`argStrBytes`), then the array `argv` of `argc + 1` pointers to
them, the last null (`argvBytes`). Every one is a writable object of the
environment's storage (`Mem.allocArg`), alive for the rest of the
execution (5.1.2.2.1p2: their values persist until termination), shared
with the environment and at an address it chose. A `main` with the two
parameters receives `argc` and a pointer to the array's first element
(`Closed.lean`, `mainArgs`).

docs/C-SEMANTICS.md, *The program's arguments*.
-/

namespace VerifiedCC.C

open CFrontend CFrontend.Ast

/-- The arguments of the program, `argv[0]` first: each string as its
bytes, without the terminating null character. `argc` is the length of
the list. -/
abbrev ProgArgs := List (List (BitVec 8))

/-- Arguments the host environment can supply (C17 5.1.2.2.1p2): `argc`
is representable in `int` (32 bits on the target), as the value of the
parameter `int argc` (nonnegative, being a length), and no string
contains a null character (a string ends at its first null character,
7.1.1p1). `argc = 0` is allowed, as the standard allows it (Linux since
5.18 passes at least an empty `argv[0]`, a subset). Any string may be
`argv[0]` (the program name, or the empty string if it is not
available: the standard puts no other requirement on it). -/
def ProgArgs.OK (args : ProgArgs) : Prop := args.length < 2 ^ 31 ∧ ∀ s ∈ args, ∀ c ∈ s, c ≠ 0

/-- A new block of the environment's storage, which it hands to the
program at startup, at the address `a` it chose: a live, writable object
of `size` bytes and alignment `align` holding `contents`, owned by the
environment (static storage, never freed, `Owner.env`), shared with it
and exposed (the environment placed it and knows its address), with no
volatile bytes (the arguments are not volatile objects, C17
5.1.2.2.1p2). Every field is given explicitly. -/
def Mem.allocArg (m : Mem) (size align : Nat) (contents : Nat → AByte) (a : Nat) : Mem × BlockId :=
  let blk : Block := { size, align, contents, alive := true, addr := some a, exposed := true, born := m.clock,
                       died := none, volatile := [], shared := true, kind := .object true, owner := .env }
  ({ (m.update m.next blk) with next := m.next + 1, clock := m.clock + 1 }, m.next)

/-- The bytes of the object holding the argument string `s`: its
characters, then the terminating null character (at index `s.length`,
the last byte of the object). -/
def argStrBytes (s : List (BitVec 8)) (i : Nat) : AByte := .int (s.getD i 0)

/-- The bytes of the array `argv` for the strings' blocks `bs`: element
`j` is a pointer to the first character of string `j`, stored whole (its
eight fragments, as a store of the pointer writes them, `Mem.encode`), and
element `argc` the null pointer (5.1.2.2.1p2: `argv[argc]` is a null
pointer). -/
def argvBytes (bs : List BlockId) (i : Nat) : AByte :=
  .frag ((bs.map fun b => (.blk b 0 : Ptr)).getD (i / 8) (.addr 0)) (i % 8)

/-- The objects of the argument strings `args`, allocated in order from
`m`, each at an address the environment chooses: `m'` and their blocks. -/
inductive ArgStrs : Mem → ProgArgs → Mem → List BlockId → Prop
  | nil {m} : ArgStrs m [] m []
  | cons {m s ss a m' bs} : ArgStrs (m.allocArg (s.length + 1) 1 (argStrBytes s) a).1 ss m' bs →
      ArgStrs m (s :: ss) m' ((m.allocArg (s.length + 1) 1 (argStrBytes s) a).2 :: bs)

/-- **The memory at program startup with the arguments `args` in place**:
`m` (the startup memory, `InitMem`), then the objects of the strings
(`ArgStrs`) and the array `argv`, of `argc + 1` pointers of eight bytes,
aligned for them (`char *`), whose block is `argv`. The addresses are the
environment's choice, any for which the memory has a consistent placement
(`Mem.Consistent`: nonzero, aligned, disjoint, and consistent with every
recorded comparison) that is bounded if `m` had a bounded one
(`Mem.KeepsBound`, issue #309: the arguments never push an unrevealed
static above the bound). Each
string is an object of its own, so reading past its null character is
undefined although the host may store the strings contiguously (a model
choice: the standard says nothing of their layout, so a program cannot
rely on any). -/
inductive ArgsMem (m : Mem) (args : ProgArgs) : Mem → BlockId → Prop
  | mk {m₁ bs a} : ArgStrs m args m₁ bs →
      (∃ pl, Mem.Consistent (m₁.allocArg (8 * (args.length + 1)) 8 (argvBytes bs) a).1 pl) →
      m.KeepsBound (m₁.allocArg (8 * (args.length + 1)) 8 (argvBytes bs) a).1 →
      ArgsMem m args (m₁.allocArg (8 * (args.length + 1)) 8 (argvBytes bs) a).1
        (m₁.allocArg (8 * (args.length + 1)) 8 (argvBytes bs) a).2

/-- **The parameters of `int main(int argc, char *argv[])`** (C17
5.1.2.2.1p1), as the frontend gives them: two, the first of type `int`
and the second of type `char **` (the adjusted type of `char *argv[]`,
6.7.6.3p7), with any names. "Or equivalent" (footnote 10): a typedef name
for either type (the type is the same, whatever name it was written
with), and qualifiers of the parameters themselves (`const int argc`,
`volatile int argc`, `char **const argv`, `char **restrict argv`: the
function's type is the same, 6.7.6.3p15; a `volatile` parameter is
initialised by a volatile write at startup, `CStep.boot`), but not
qualified or aligned pointee types (`const char **argv` is another type).
A K&R definition `int main(argc, argv) int argc; char **argv; { ... }`
has these parameters, unpromoted. -/
def ArgvParams (ps : Array Param) : Prop :=
  ∃ pc pv q q', ps = #[pc, pv] ∧ pc.var.type.ty = .int .int ∧ pv.var.type.ty = .pointer q ∧
    q.ty = .pointer q' ∧ q.quals = {} ∧ q'.ty = .int .char ∧ q'.quals = {}

end VerifiedCC.C
