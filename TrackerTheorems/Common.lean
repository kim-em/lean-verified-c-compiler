/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.C.Libc
import VerifiedCCSpec.C.Libc.Glibc
import VerifiedCCSpec.C.Step
import VerifiedCCSpec.C.AbiDomain
import VerifiedCCSpec.C.LinkAttrs
import VerifiedCCSpec.Sem.Behaviour
import TrackerTheorems.Text
import TrackerTheorems.Exposes

/-!
# The world and the written text of the sample theorems

A sample theorem is stated in the environment of a **world** (`World`,
docs/design/TRACKER-THEOREMS.md, section 3.1): the library functions
given contracts (`World.libc`), the bytes `stdin` holds, and how the
program is started. `envOf W S syms A` is that environment for the linked
program `S`: each function of `W.libc` gets its contract
(`LibFn.contract?`), every other external function is unconstrained
(`Contract.any`), the top-level caller is the world's (for `.main`,
`Libc.hostedTopAt` with `main`'s address, `syms "main"`, under
`Libc.noEntryAlloc` when `Exposes S`, and under `Libc.noEntryWrite`
when the world selects the plain hosted start-up, `Startup.plain`), and the image
area is `A`. `syms` gives the addresses of the symbols the world's
contracts recognise (`World.names`), and the statements tie it to the
program (`SymsAt`). `WorldFits` says the world fits the program.

This revision installs the output functions `putchar`, `printf`,
`puts` and `fputs` (`VerifiedCCSpec/C/Libc.lean`,
`VerifiedCCSpec/C/Libc/Stdio.lean`), the memory management functions
`malloc` and `free` (`VerifiedCCSpec/C/Libc/Alloc.lean`; `free` only
with `malloc`), and `getchar` reading the world's `stdin`
(`Libc.getcharFrom`), for a program started at `int main(void)`:
`WorldFits` refuses every other library function, a `stdin` in a world
without `getchar` and a world with `getchar` and no `stdin`, `getchar`
beside `fputs`, and (having no other start) every other start. In a
world with
`fputs` the units read the object `stdout`, so `"stdout"` is one of the
world's names, the other output functions admit reads of it, and the
top-level caller writes none of its bytes (`Libc.hostedTopS`; section
4.2); a world with `stdoutModelled` treats `stdout` so too, for units
that read it without calling `fputs`. The library functions are all named (`LibFn`) so that rows and
the checker can name them; the other contracts, and the starts that call
`main(argc, argv)` or one exported function, come with their own
revisions (the design note's section 12).

The fact a sample theorem states is about the **written text**
(section 5): the bytes the responses of the output functions' calls
wrote to `stdout` (`written`), up to and including the first response
that reports an error (`OutFailed`). `Says W P` holds of a behaviour
whose written text has the property `P` (`Text.Piece`, for example), or,
where the run was cut short (the environment stopped, broke its
contract, or idled in a call), whose written text is a prefix of one that
has it. The proofs show more, the full description `Outcome W out`, and
derive the fact from it. `Says` and `Outcome` are meant with `Behaves`:
alone, a list of events that no execution has can satisfy them.

In the open semantics the environment has control at the top level and
during each external call, and it may stop there (`.wait []` is final),
idle for ever during a call (`Step.envIdle`; a contract's `diverge` is
not checked by the semantics), or break its contract (`Beh.envBad`).
-/

namespace TrackerTheorems.Common

open VerifiedCC VerifiedCC.C VerifiedCC.Sem

export TrackerTheorems.Text (Piece Word Bytes)

/-! ### The world -/

/-- The library functions a world may give contracts (section 4). -/
inductive LibFn where
  | putchar | printf | puts | fputs | getchar | malloc | calloc | free | memcpy | memset | strlen | exit
  deriving DecidableEq, Repr

/-- The C name of a library function. -/
def LibFn.name : LibFn → String
  | .putchar => "putchar" | .printf => "printf" | .puts => "puts" | .fputs => "fputs"
  | .getchar => "getchar" | .malloc => "malloc" | .calloc => "calloc" | .free => "free"
  | .memcpy => "memcpy" | .memset => "memset" | .strlen => "strlen" | .exit => "exit"

/-- Every library function, in `LibFn`'s order. -/
def LibFn.all : List LibFn :=
  [.putchar, .printf, .puts, .fputs, .getchar, .malloc, .calloc, .free, .memcpy, .memset, .strlen, .exit]

/-- The library function named `f`, if there is one. -/
def LibFn.ofName? (f : String) : Option LibFn := LibFn.all.find? (·.name == f)

/-- The output functions: those whose responses write to `stdout`
(section 5). -/
def LibFn.isOut : LibFn → Bool
  | .putchar | .printf | .puts | .fputs => true
  | _ => false

/-- The library functions with a contract in this revision
(`LibFn.contract?`): the output functions (`isOut`), `malloc`, `free`
and `getchar`. -/
def LibFn.hasContract : LibFn → Bool
  | .malloc | .free | .getchar => true
  | fn => fn.isOut

/-- How the program is started (section 3.1). This revision has one
start; `main(argc, argv)` with fixed arguments (section 6) and one call
of an exported function (section 8) come with their contracts. -/
inductive Start where
  /-- `int main(void)`, called with no arguments (`Libc.hostedTopAt`). -/
  | main
  deriving DecidableEq, Repr

/-- **The hosted start-up a world assumes**: what the code that calls
`main` may do to the program's memory first (section 3.1). Any world
selects one (`World.startup`). -/
inductive Startup where
  /-- **The general hosted start-up** (the default): it adds no restriction
  on stores to the world's caller, so the call in of `main` may store to
  any byte that caller admits (`Libc.hostedTop`'s `Mem.EnvOps.write`, such
  as a byte of an object with external linkage; `Libc.hostedTopS`, in a
  world with `stdout` modelled, still writes none of `stdout`'s), and such
  an object holds, when `main` starts, whatever the start-up stored. -/
  | general
  /-- **The plain hosted start-up** (`Libc.noEntryWrite`): the start-up
  code that calls `main` stores nothing to memory first. Its call in has
  no `EnvOp.write` and no `EnvOp.loaderWrite`, by the environment's code or
  by the dynamic loader. So every object of the program holds, when `main`
  starts, the initial value its initialiser gives it. The loader's
  relocations are not such stores: they make the start-up bytes
  (`C.InitBlock`), and are not operations of the call in.

  *Premise on the environment, not a fact of C17.* C17 has every object of
  static storage duration initialised before program startup (5.1.2p1). It
  says nothing of code that the implementation or the user's environment
  runs between that initialisation and the call of `main`: a foreign
  constructor, an `.init_array` entry, a preloaded library. This profile
  assumes that the supported start-up runs no such code that writes the
  program's memory. Not even a store of the value a byte already holds is
  allowed. A start-up that does write is outside the world's contract, and
  the guarantee ends there: the contract rejects the call in
  (`EnvViolation`, as for any caller). It is an assumption about the
  hosted start-up, not a fact proved of glibc or of the toolchain's
  start-up code. -/
  | plain
  deriving DecidableEq, Repr

/-- **What the environment of a sample theorem is fixed to.** -/
structure World where
  /-- The library functions given contracts; every other external
  function has `Contract.any`. -/
  libc : List LibFn := [.putchar]
  /-- The bytes `stdin` holds, if the row has a `stdin` file (`some []`
  is an empty file, `none` no file): the input `getchar` reads
  (`Libc.getcharFrom`), present exactly when `getchar` is listed
  (`StdinFits`). -/
  stdin : Option (List (BitVec 8)) := none
  /-- How the program is started. -/
  start : Start := .main
  /-- **The units read glibc's object `stdout` without calling `fputs`**
  (a library that stores `stdout` as a fallback stream, nauty.c:393): as
  in a world with `fputs`, `stdout` is one of the world's names
  (`World.names`), `putchar` gets the contract that admits reads of it
  (`Libc.putcharS`), `printf` and `puts` admit them too (`World.so?`),
  the top-level caller writes none of its bytes (`Libc.hostedTopS`), every
  step of the program keeps them (`StepClause`), and `stdout` must be
  glibc's (`LibFits`). Unlike `fputs`, it may stand beside `getchar`
  (`StdinFits`): `getchar`'s contract has `stdin` fully buffered, whose
  refill reads neither `stdout` nor its stream (`Libc.getcharFrom`). -/
  stdoutModelled : Bool := false
  /-- **The hosted start-up the world assumes** (`Startup`): the general
  one (the default), whose call in of `main` may store to the program's
  objects, or the plain one (`Startup.plain`), whose call in stores
  nothing, a premise on the environment that its docstring states. -/
  startup : Startup := .general

/-- The symbol names the world's contracts need addresses of: `"main"`
for the hosted start, and `"stdout"` in a world with `fputs` or with
`stdout` modelled (`World.stdoutModelled`). -/
def World.names (W : World) : List String :=
  (match W.start with
  | .main => ["main"]) ++ if LibFn.fputs ∈ W.libc ∨ W.stdoutModelled = true then ["stdout"] else []

/-- The address of `stdout` when the world's units read it (a world
with `fputs`, or with `stdout` modelled), for the contracts that then
admit reads of it. -/
def World.so? (W : World) (syms : String → Nat) : Option Nat :=
  if LibFn.fputs ∈ W.libc ∨ W.stdoutModelled = true then some (syms "stdout") else none

/-- **The contract of the library function `fn` in the world `W`**, for
the linked program `S` and the symbol addresses `syms`, if `W` gives it
one, when `W.libc` lists it (section 3.1):
* `putchar`: `Libc.putcharS` at `stdout`'s address in a world with
  `fputs` or with `stdout` modelled, `Libc.putchar` otherwise;
* `printf` and `puts`: `Libc.printf` and `Libc.puts`, admitting reads of
  `stdout` in a world with `fputs` or with `stdout` modelled (`World.so?`);
* `fputs`: `Libc.fputs` at `stdout`'s address, with its type rebased
  into its home unit's tables (`Glibc.fputsEntry`, `Library.rebase`),
  or none if no unit hosts the type (`WorldFits` refuses that world);
* `malloc` and `free`: `Libc.malloc` and `Libc.free`, in every world
  that lists them (they read neither `stdout` nor any byte of the units'
  memory);
* `getchar`: `Libc.getcharFrom` of the bytes of the world's `stdin`
  (`[]` when it has none, a world `WorldFits` refuses).
The other functions have none in this revision (`WorldFits` refuses a
world that lists them). The types of `putchar`, `printf`, `puts`,
`malloc`, `free` and `getchar` name no unit-local composite or
enumeration, so their home unit is unit 0, as the contracts fix it;
`fputs`'s names `FILE`, a structure
type, so it takes the type of its home unit in `S`, which is why `S` is
a parameter. -/
def LibFn.contract? (fn : LibFn) (W : World) (S : C.Linked) (syms : String → Nat) : Option Contract :=
  if fn ∈ W.libc then
    match fn with
    | .putchar => some (if LibFn.fputs ∈ W.libc ∨ W.stdoutModelled = true then Libc.putcharS (syms "stdout")
        else Libc.putchar)
    | .printf => some (Libc.printf (W.so? syms))
    | .puts => some (Libc.puts (W.so? syms))
    | .fputs => (Libc.Glibc.lib.rebase S Libc.Glibc.fputsEntry).map fun ht =>
        { Libc.fputs (syms "stdout") with type := some ht }
    | .malloc => some Libc.malloc
    | .free => some Libc.free
    | .getchar => some (Libc.getcharFrom (W.stdin.getD []))
    | _ => none
  else none

/-- **The environment of the world `W`**, for the linked program `S`,
with `syms` the addresses of `W.names` and the image area `A`: each
function of `W.libc` has its contract, every other external function
`Contract.any`, and the top-level caller is the world's start: for
`.main`, `Libc.hostedTopAt` at `main`'s address, or in a world with
`fputs` or with `stdout` modelled `Libc.hostedTopS`, which also writes no
byte of `stdout`; for a program that may expose a block (`Exposes`), that
caller with no allocation in its call in (`Libc.noEntryAlloc`; section
3.5); and in a world of the plain hosted start-up (`Startup.plain`),
that caller with no store in its call in (`Libc.noEntryWrite`). -/
def envOf (W : World) (S : C.Linked) (syms : String → Nat) (A : Nat → Prop) : EnvSpec where
  contract f := ((LibFn.ofName? f).bind (·.contract? W S syms)).getD Contract.any
  topLevel :=
    match W.start with
    | .main =>
      let T := if LibFn.fputs ∈ W.libc ∨ W.stdoutModelled = true then Libc.hostedTopS (syms "main") (syms "stdout")
        else Libc.hostedTopAt (syms "main")
      let T := if Exposes S then Libc.noEntryAlloc T else T
      match W.startup with
      | .general => T
      | .plain => Libc.noEntryWrite T
  imageArea := A

/-- **`main` is defined as the hosted start `.main` calls it**: exactly
one unit `u` defines a function of symbol `main` with external linkage
(a unit's internal function of assembler name `main` is not the start,
C17 6.2.2p3), not variadic, inside the ABI relation's domain
(`DefCovered`), with no parameters and an `int` result (`int main(void)`
or `int main()`, C17 5.1.2.2.1p1; a qualifier on the result is dropped,
6.7.6.3p5), and `main` is a symbol of the link; and no unit declares
`main` `inline` or `_Noreturn` (6.7.4p4) or gives the symbol `main` to an
external function of another C name (`int entry(void) __asm__("main")`;
an internal one is allowed): `Linked.noInlineMain`, the closed
semantics' own condition for a start. -/
def MainFits (S : C.Linked) : Prop :=
  ∃ u d body, (List.range S.units.length).filter
      (fun u => (S.funDefIn u "main").any (·.1.linkage == .external)) = [u] ∧
    S.funDefIn u "main" = some (d, body) ∧ d.linkage = .external ∧ (⟨none, "main"⟩ : Sym) ∈ S.syms ∧
    d.type.variadic = false ∧ DefCovered S.target (S.comps u) (S.enums u) d.type body = true ∧
    d.type.ret.ty.nonAtomic = .int .int ∧ body.params.toList = [] ∧ S.noInlineMain = true

/-- The stride of the startup layout `StartupClass` admits: every static
object fits in it and is aligned to it. -/
def startStride : Nat := 2 ^ 20

/-- **The links whose startup the sample theorems construct**
(`Realizable`'s witness): those the generic startup memory of
`TrackerTheorems/Top/StartMem.lean` covers. An object the units declare
and no unit defines (the environment's, as glibc's `stdout`: C17 6.9p5
lets its definition be outside the units; `C.InitBlock.objEnv`) has
external linkage, and its first declaration a complete type
(`typedSize`) whose size is positive and the size of every declaration
that has one, with an alignment every declaration's divides (the
environment's block takes that size and alignment, and holds zero
bytes); every pointer fragment in the initial bytes (`initBytes`) of an
object with external linkage is of a pointer with no subobject
(`PtrSub.whole`), at offset 0, to the block of a symbol with external
linkage that no unit declares as an object: a function, the units' or the
environment's, as the address constant a function designator converts to
gives (C17 6.3.2.1p4, 6.6p9). With no loader data object listed
(`Linked.loaderObjs = []`, as the startup witness asks), the environment
reaches that block at startup anyway (`ExportReach.sym`), so it reaches
no other block through one; a fragment of the address of an object, a
string literal or a function with internal linkage, or at another offset,
is refused (a null pointer or an integer converted to a pointer is integer
bytes, C17 6.3.2.3p3, p5, and is not constrained); every static object, string
literals included, is at most `startStride` bytes with an alignment dividing it; and there are fewer
than `2 ^ 26` of them (so the layout is below `Mem.addrBound`). A row
outside it is refused by `WorldFits`, not left to fail its proof. -/
def StartupClass (S : C.Linked) : Prop :=
  (∀ s ∈ S.syms, S.objDecls s ≠ [] → S.objDefs s = [] → s.unit = none ∧
    ∃ d ∈ (S.objDecls s).head?, ∃ n, objSize S.target (S.comps d.1) (S.enums d.1) d.2.type.ty = some n ∧ 0 < n ∧
      n ≤ startStride ∧ startStride % d.2.align = 0 ∧ (typedSize S.target (S.comps d.1) (S.enums d.1) d.2.type.ty).isSome ∧
      ∀ d' ∈ S.objDecls s, (∀ n', objSize S.target (S.comps d'.1) (S.enums d'.1) d'.2.type.ty = some n' → n' = n) ∧
        d'.2.align ∣ d.2.align) ∧
  (∀ s ∈ S.syms, s.unit = none → ∀ d ∈ S.objDefs s, ∀ n bs,
    objSize S.target (S.comps d.1) (S.enums d.1) d.2.type.ty = some n → initBytes S d.1 d.2 n = some bs →
      ∀ x ∈ bs, ∀ p i, x = .frag p i → ∃ b s', p = .blk b 0 .whole ∧ S.syms[b]? = some s' ∧
        s'.unit = none ∧ S.objDecls s' = []) ∧
  (∀ s ∈ S.syms, ∀ d ∈ S.objDefs s, ∀ n, objSize S.target (S.comps d.1) (S.enums d.1) d.2.type.ty = some n →
    n ≤ startStride ∧ startStride % d.2.align = 0) ∧
  (∀ x ∈ S.strs, x.2.units.size * unitSize S.target x.2.elem ≤ startStride ∧
    startStride % (S.target.intLayout x.2.elem).align = 0) ∧
  S.syms.length + S.strs.length < 2 ^ 26

/-- **The world's `fputs` and `stdout` are glibc's for the program**
(section 3.1): in a world with `fputs`, or with `stdout` modelled
(`World.stdoutModelled`, whose units read `stdout`, so that the same
checks of `stdout` and of the declarations of `fputs` any unit makes
apply), `fputs`'s type has a home
(`Library.rebase`), and every unit's declaration of `fputs`, and of the
object `stdout`, is compatible with glibc's type across the library's
and the unit's tables (`Library.declsAgree`; for `stdout`, `FILE *`): a
unit whose `FILE` is another structure type, or which completes
`struct _IO_FILE` with other members, is refused, in either link
order. `stdout` is glibc's object (glibc's `<stdio.h>` declares `FILE
*stdout;` with external linkage and no definition; C17 7.21.1p3): a symbol of the link (a unit uses
it, so it has a block at startup, as `World.names` needs), which the
units declare as an object,
with no qualifier and not `_Thread_local` (C17 6.2.7p2, 6.7.3p10,
6.7.1p3: glibc's declaration has neither), and neither define it nor
declare a function of that name, so its block is the environment's
(`StartupClass`). The compatibility checks relate the units' tags to
the library's by their file-scope entries (`Library.pairsIn`), so a
declaration whose `struct _IO_FILE` is a tag of block scope, compatible
across units (C17 6.2.7p1), is refused: a restriction of the class of
programs, not of what the theorem says of one in it. `LibFits` checks
nothing else: the types of the other listed functions (`putchar`,
`printf`, `puts`, `malloc`, `free`) name no structure type, and their
declarations are checked at each call of them, where `ExtDefOK` asks
every unit's declaration of the function to be compatible with the
installed type; a declaration of a function no call reaches is not
checked. -/
def LibFits (S : C.Linked) (W : World) : Prop :=
  LibFn.fputs ∈ W.libc ∨ W.stdoutModelled = true →
    (Libc.Glibc.lib.rebase S Libc.Glibc.fputsEntry).isSome ∧
    Libc.Glibc.lib.declsAgree S Libc.Glibc.fputsEntry = true ∧
    (⟨none, "stdout"⟩ : Sym) ∈ S.syms ∧ S.objDecls ⟨none, "stdout"⟩ ≠ [] ∧ S.funDecls ⟨none, "stdout"⟩ = [] ∧ S.objDefs ⟨none, "stdout"⟩ = [] ∧
    ∀ d ∈ S.objDecls ⟨none, "stdout"⟩, d.2.type.quals.cvr = {} ∧ d.2.threadLocal = false ∧
      Libc.compatB (S.withLib Libc.Glibc.lib) S.units.length d.1 (Libc.Glibc.lib.pairsIn S Libc.Glibc.fputsEntry d.1)
        Libc.Glibc.stdoutTy d.2.type.ty = true

/-- **The world's library functions have contracts** in this revision:
each is an output function (`putchar`, `printf`, `puts`, `fputs`),
`malloc`, `free` or `getchar` (`LibFn.hasContract`); in a world with
`fputs`, `fputs` and `stdout` fit glibc's (`LibFits`), and the
declarations of the other functions are checked at each call by
`ExtDefOK` against the type installed in their contracts (for `getchar`,
`Libc.getcharTy`; C17 6.2.7p2); and a world with `free` has `malloc`
too: `Libc.free` accepts only blocks of `malloc`'s responses
(`Libc.mallocLive`), and only `Libc.malloc` fixes those responses (one
allocation for a non-null result, none for `malloc(0)`'s null, with the
return). -/
def LibOK (S : C.Linked) (W : World) : Prop :=
  (∀ fn ∈ W.libc, fn.hasContract = true) ∧ (LibFn.free ∈ W.libc → LibFn.malloc ∈ W.libc) ∧ LibFits S W

/-- The default world, `putchar` alone, has contracts for every link. -/
theorem libOK_putchar (S : C.Linked) : LibOK S {} :=
  ⟨by intro fn h; simp at h; subst h; rfl, fun h => by simp at h, fun h => by simp at h⟩

/-- **The world's `stdin` is `getchar`'s** (sections 3.1 and 4.6): the
world has a `stdin` exactly when it lists `getchar`, which reads it
(`Libc.getcharFrom`; `some []` is an empty file); it does not list
`getchar` beside `fputs` (in a world with `fputs` the units read
`stdout`, whose reads the other stdio contracts admit and `getchar`'s,
one input operation or none at the end of the file, does not: a
restriction this revision keeps, though `getchar`'s refill, `stdin`
being fully buffered, reads `stdout` in neither world; a world with
`stdout` modelled, `World.stdoutModelled`, may list `getchar`); and in a
world with `getchar` no symbol of the link `S` (`Linked.syms`: one a
unit defines, or declares and uses) has the name `stdin` or
`_IO_2_1_stdin_`, of external or of internal linkage. This is a check
of spellings: it keeps glibc's pointer object `stdin` and the stream's
control object out of the link's symbols, so that neither is a block of
the startup memory. A symbol of internal linkage with either name
denotes the unit's own object, not the library's (C17 6.2.2p2-3), and
is refused too, a restriction of the class of programs. The check does
not show that the library's state `getchar` reads is not modeled memory,
whose reads its contract does not admit: the environment can model
memory no name of the link shows, such as storage it announces, and
that it does not model that state is a premise of `Libc.getcharFrom`
(*Foreign code, and the library's own state*). A world without
`getchar` asks nothing of `S`. -/
def StdinFits (S : C.Linked) (W : World) : Bool :=
  W.stdin.isSome == W.libc.contains .getchar && !(W.libc.contains .getchar && W.libc.contains .fputs) &&
    (!W.libc.contains .getchar || S.syms.all fun s => s.name != "stdin" && s.name != "_IO_2_1_stdin_")

/-- **The world fits the program** (section 3.2): every library function
it lists has a contract in this revision (`LibOK`: each is one of the
output functions `putchar`, `printf`, `puts` and `fputs`, `malloc`,
`free` or `getchar`, `free` only with `malloc`; with `fputs`, `fputs`
and `stdout` fit glibc's, `LibFits`, and the other functions'
declarations are checked at each call by `ExtDefOK`), it has a `stdin`
exactly when it lists `getchar`, not `getchar` with `fputs`, and with
`getchar` no symbol of the link is named `stdin` or `_IO_2_1_stdin_`
(`StdinFits`), its start fits the
program (`MainFits` for `.main`), and the link is one whose startup the
theorems construct (`StartupClass`). A world that does not fit fails
the theorem: `WorldFits` is a conjunct of the C theorem. -/
def WorldFits (S : C.Linked) (W : World) : Prop :=
  LibOK S W ∧ StdinFits S W = true ∧ StartupClass S ∧
    match W.start with
    | .main => MainFits S

/-- **Each name the world needs has its block at `syms s`** in the
startup memory of `c₀`, whenever `c₀` has one (at a `.wrong` start it
holds vacuously). -/
def SymsAt (S : C.Linked) (W : World) (c₀ : C.State × List C.Event) (syms : String → Nat) : Prop :=
  ∀ m, c₀.1 = .wait [] m → ∀ s ∈ W.names, ∃ b blk, S.syms[b]? = some ⟨none, s⟩ ∧
    m.blocks b = some blk ∧ blk.addr = some (syms s)

/-! ### The written text -/

/-- The bytes the operations `ops` write to `stdout` (`EnvOp.output 1`),
as characters. -/
def outBytes (ops : List EnvOp) : List Char :=
  ops.filterMap fun
    | .output 1 v => some (Char.ofNat v.toNat)
    | _ => none

/-- A result that reports an output function's error: a negative `int`.
That is the convention of the output functions this file names: `EOF`
for `putchar` (C17 7.21.7.3p3, through 7.21.7.8p2), `puts` (7.21.7.9p3)
and `fputs` (7.21.7.4p3), a negative value for `printf` (7.21.6.1p14,
through 7.21.6.3p3). A later output function checks its own convention
before it is added to `LibFn.isOut`. -/
def reportsError : Option AbiVal → Bool
  | some (.mk 32 r) => r.msb
  | _ => false

/-- Whether the name `f` is an output function's. -/
def isOutName (f : String) : Bool := ((LibFn.ofName? f).map LibFn.isOut).getD false

/-- The scan behind `written` and `OutFailed`: with `pend` the names of
the pending external calls, innermost first, the bytes the responses to
output-function calls write, each response paired with its own pending
call (an `envStep` or the `extRet` of the innermost one), in order, up
to and including the first `extRet` of an output function that reports
an error; and whether the scan stopped there. A call in by the
environment (`callIn`) and its return (`retOut`) leave the pending
calls as they are, and the events of a call made inside it are paired
with that call. -/
def scan : List String → List Event → List Char × Bool
  | _, [] => ([], false)
  | pend, .extCall f _ _ :: tr => scan (f :: pend) tr
  | f :: pend, .envStep ops :: tr =>
    let r := scan (f :: pend) tr
    ((if isOutName f then outBytes ops else []) ++ r.1, r.2)
  | f :: pend, .extRet v ops :: tr =>
    if isOutName f then
      if reportsError v then (outBytes ops, true)
      else let r := scan pend tr; (outBytes ops ++ r.1, r.2)
    else scan pend tr
  | pend, _ :: tr => scan pend tr

/-- **The bytes written to `stdout`** in the trace `tr` (`scan`). -/
def written (tr : List Event) : List Char := (scan [] tr).1

/-- **The trace has an output-function response that reports an
error** (`scan`). -/
def OutFailed (tr : List Event) : Prop := (scan [] tr).2 = true

/-- **`tr` ends inside a pending call of a function of `W.libc`**: its
last unanswered event is that call's `extCall`, followed only by that
call's `envStep`s. -/
def Pending (W : World) (tr : List Event) : Prop :=
  ∃ p f args sp steps, tr = p ++ .extCall f args sp :: steps ∧ (∃ fn ∈ W.libc, fn.name = f) ∧
    ∀ e ∈ steps, ∃ ops, e = .envStep ops

/-- **A behaviour whose written text has the property `P`** (read with
`Behaves`):
* `Beh.term`: the environment stopped while in control (at the top
  level: before calling the program in, with an empty trace, or after it
  returned), or the modeled behaviour reached the final state `.halted`;
  unless the trace is empty, the written text has the property, or, if
  an output call failed, is a prefix of a text of bytes that has it;
* `Beh.envBad`: the environment's last event `e` broke its contract, and
  the text written before it is a prefix of a text of bytes with the
  property (`e`'s own operations are not counted);
* `Beh.diverge`: the trace ends inside a pending call of a function of
  `W.libc` (the environment idles for ever in it), and the written text
  is a prefix of a text of bytes with the property.

Nothing else: no undefined behaviour, no stuck state, no trap, no
infinite trace, and no divergence of the program's own. -/
def Says (W : World) (P : List Char → Prop) : Beh Event → Prop
  | .term tr => tr = [] ∨ (¬ OutFailed tr ∧ P (written tr)) ∨
      (OutFailed tr ∧ ∃ T, P T ∧ Bytes T ∧ written tr <+: T)
  | .envBad tr => ∃ p e T, tr = p ++ [e] ∧ P T ∧ Bytes T ∧ written p <+: T
  | .diverge tr => Pending W tr ∧ ∃ T, P T ∧ Bytes T ∧ written tr <+: T
  | _ => False

/-! ### The full description -/

/-- A response to an output call meant to write `piece`: it wrote the
piece and reported no error, or reported an error having written a
prefix of it. -/
def OutResp (piece : List Char) (v : Option AbiVal) (ops : List EnvOp) : Prop :=
  (reportsError v = false ∧ outBytes ops = piece) ∨ (reportsError v = true ∧ outBytes ops <+: piece)

/-- **An open segment of a run** (section 5), after the history `h`:
`tr` is the events of a sequence of calls of functions of `W.libc`,
each answered, and each output call writes its piece of `outs`, whole
or as a prefix with an error (`OutResp`, of the operations of all its
responses in order). It summarises the trace only: that a response
complied with its contract is proved at each call. In this revision
every call is of an output function, answered by its partial responses
(`envStep`s, the operations `steps`, while it is pending) and then its
`extRet`. -/
inductive Seg (W : World) : List Event → List (List Char) → List Event → Prop
  | nil {h} : Seg W h [] []
  | out {h fn args sp} {steps : List (List EnvOp)} {v ops piece outs tr} : fn ∈ W.libc → fn.isOut = true →
      OutResp piece v (steps.flatten ++ ops) →
      Seg W (h ++ .extCall fn.name args sp :: steps.map .envStep ++ [.extRet v ops]) outs tr →
      Seg W h (piece :: outs) (.extCall fn.name args sp :: steps.map .envStep ++ .extRet v ops :: tr)

/-- **The run of a program meant to write `out`**: the startup calls it
in with no arguments (at `main`'s address, which `envOf`'s caller
fixes), it makes a sequence of calls whose pieces are `out` (`Seg`),
returns 0, and the environment responds with `.exit 0` (the modeled
response, not a promise that the process then ended). -/
def Run (W : World) (out : String) (tr : List Event) : Prop :=
  ∃ fa ops lo top outs evs sn ops', Seg W [.callIn fa [] ops lo top] outs evs ∧ outs.flatten = out.toList ∧
    tr = .callIn fa [] ops lo top :: evs ++ [.retOut (some (.mk 32 0)) sn, .exit 0 ops']

/-- **The run up to the return**: as `Run`, without the `.exit`
response. -/
def Returned (W : World) (out : String) (tr : List Event) : Prop :=
  ∃ fa ops lo top outs evs sn, Seg W [.callIn fa [] ops lo top] outs evs ∧ outs.flatten = out.toList ∧
    tr = .callIn fa [] ops lo top :: evs ++ [.retOut (some (.mk 32 0)) sn]

/-- A prefix of the run. -/
def RunPrefix (W : World) (out : String) (tr : List Event) : Prop := ∃ full, Run W out full ∧ tr <+: full

/-- **The outcome of a behaviour of a program meant to write `out`**
(read with `Behaves`):
* the run, ending with the `.exit 0` response (`Beh.term`);
* the environment stopping while it has control (`Beh.term` at
  `.wait []`): before it calls the program in, or once it has returned;
* after a prefix of the run, the environment breaking its contract with
  its next event (`Beh.envBad`, whose trace ends with that event);
* after a prefix of the run that ends inside a pending call of a
  function of `W.libc`, the environment idling for ever in that call
  (`Beh.diverge`).

Nothing else: no undefined behaviour, no stuck state, no trap, no
infinite trace, and no divergence of the program's own. -/
def Outcome (W : World) (out : String) : Beh Event → Prop
  | .term tr => Run W out tr ∨ tr = [] ∨ Returned W out tr
  | .envBad tr => ∃ p e, tr = p ++ [e] ∧ RunPrefix W out p
  | .diverge tr => Pending W tr ∧ RunPrefix W out tr
  | _ => False

end TrackerTheorems.Common
