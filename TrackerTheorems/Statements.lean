/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Common
import Main.Theorems

/-!
# The statements of the sample theorems, for any program

`CSpecOf units W P` and `MachineSpecOf units W P`: the C theorem and
the machine-code corollary of the program whose translation units are
`units`, in the world `W` (`Common.World`), stating that every behaviour
has the property `P` (docs/design/TRACKER-THEOREMS.md, section 3.3). A
sample theorem's `P` is one fact about what the program writes,
`Common.Says W` of a property of its written text, such as a line's
value. Each program's statements (`CSpec`, `MachineSpec` in
`TrackerTheorems/*/Spec.lean`) are these applied to its units, its
world and its fact, which `scripts/tracker/theorem-proofs.py` checks: so
these definitions, `Common`, `Text`, `Exposes` and the contracts are what
a reader of any sample theorem trusts, with the fact the page shows. For
a program that may expose a block (`Exposes`), the C theorem's universal
conjuncts range over the waiting startups that leave room for it
(`Headroom`, section 3.5) and over every `.wrong` one, which the
condition does not exclude.

Beside safety and the fact, the C theorem states that the link is well
formed, that the world fits the program (`WorldFits`), that the fact is
not vacuous (`Realizable`: some execution makes the world's entry and
returns, with no failed output call), and the conditions on the library
calls that the contracts cannot see (`CallsOK`).

`CallsOK` and `Realizable` are conjuncts the theorems state, never
premises: each row proves them, `CallsOK` from its derivation's trace
invariant (the C theorem `c_spec`, with `c_run` in
`TrackerTheorems/<Row>/Theorem.lean`, and for the machine-code
corollary's witness `machine_spec`, with `machine_run`), and
`Realizable` from the startup memory of `TrackerTheorems/Top/StartMem.lean`
and a returning execution of the same derivation. Neither can be
discharged vacuously by a reader: a statement with a false `CallsOK` or
`Realizable` is false, and the row's proof does not build.
-/

namespace TrackerTheorems.Common

open VerifiedCC VerifiedCC.C VerifiedCC.Sem VerifiedCC.Main VerifiedCC.Target LeanCFrontend

/-- **Options for the units `units`**: one record per unit, each of the
C17 profile (lean-cc's, `-std=gnu17`), with pairwise distinct unit tags
(local labels are qualified by them, docs/design/LINKING.md). -/
def UnitOpts (os : List Compile.Opts) (units : List Ast.Program) : Prop :=
  os.length = units.length ∧ (∀ o ∈ os, o.profile = C.Profile.ofStd .c17) ∧ (os.map (·.unitTag)).Nodup

/-- The linked program of the units `units` compiled with the options
`os`. -/
abbrev linkOf (units : List Ast.Program) (os : List Compile.Opts) : C.Linked :=
  srcOf Target.x86_64_linux (os.zip units)

/-! ### The library calls -/

/-- **An external call, at the state that makes it**: the call's unit
`u` and activation `act`, the external function's name `sym`, the
call's function type `fty`, the argument expressions `exprs`, their
types (converted to the parameter types, or promoted for a call without
a prototype and for the arguments past a prototype's `...`, C17
6.5.2.2p6, p7), the argument values with
their provenance, the units' memory in which the call's precondition is judged (after the
arguments' exposure, `Mem.ExposeClosure`, and the resolution of the
shared bytes' fragments, `Mem.RevealShared`: the memory whose shared
view the contract's precondition judges; for a result returned in
memory, before the temporary for it is allocated and shared, which the
call then hands to the library) and the trace before the call. -/
structure CallSite where
  u : Nat
  act : Act
  sym : String
  fty : Ast.FunType
  exprs : List Ast.Expr
  argTys : List Ast.CType
  args : List Val
  mem : Mem
  log : List Event

/-- **The state `c` makes the external call `cs`**: `CallStep.external`'s
step from it (`mk`), or `CallStep.externalMem`'s for a result returned in
memory (`mem`), with all of that rule's premises
(`VerifiedCCSpec/C/Step.lean`), and the step's own (`Step.call`). The
call's memory is the one its precondition is judged in (`m₃`), before
`mem`'s temporary for the result. -/
inductive ExtCallAt (L : Linked) (E : EnvSpec) : State × List Event → CallSite → Prop
  | mk {e c k a stk m fn args fty gen ty kids e' p vs fps b sb blk sym h t knr m₁ abis m₂ m₃ log} :
      ¬ ExprConflict e → e.rmwOpen = false →
      Plug e (.op (.call fn args fty gen) ty kids) (.hole fps.flatten) e' →
      valsOf kids = some (.ptr p :: vs, fps) → NoConflict fps →
      m.norm p = .blk b 0 sb → m.blocks b = some blk → blk.alive → blk.kind = .function none sym →
      ExtCallOK L E m a.unit sym fty (args.toList.map (·.ty.ty)) vs h t knr → noAbiTy L.target fty.ret.ty = false →
      ¬ VarAggs t.params.length (args.toList.map (·.ty.ty)) →
      (E.contract sym).pre (L.profile a.unit).std (Event.eraseLog (m₃.histView log))
        (m₃.argViewsAt L.target (L.comps a.unit) (L.enums a.unit) (args.toList.map (·.ty.ty)) vs) m₃.sharedView →
      ToAbiList L.target (L.comps a.unit) (L.enums a.unit) m ((args.toList.map (·.ty.ty)).zip vs) m₁ abis →
      abis.length = vs.length → m₁.ExposeClosure vs m₂ → m₂.RevealShared m₃ →
      retInMem L.target (L.comps a.unit) (L.enums a.unit) fty.ret.ty = false →
      ExtCallAt L E (.expr e c k a stk m, log) ⟨a.unit, a, sym, fty, args.toList, args.toList.map (·.ty.ty), vs, m₃, log⟩
  | mem {e c k a stk m fn args fty gen ty kids e' p vs fps b sb blk sym h t knr m₁ abis m₂ m₃ n al m₃' bt m₄ r₀ m₅ log} :
      ¬ ExprConflict e → e.rmwOpen = false →
      Plug e (.op (.call fn args fty gen) ty kids) (.hole fps.flatten) e' →
      valsOf kids = some (.ptr p :: vs, fps) → NoConflict fps →
      m.norm p = .blk b 0 sb → m.blocks b = some blk → blk.alive → blk.kind = .function none sym →
      ExtCallOK L E m a.unit sym fty (args.toList.map (·.ty.ty)) vs h t knr → noAbiTy L.target fty.ret.ty = false →
      ¬ VarAggs t.params.length (args.toList.map (·.ty.ty)) →
      (E.contract sym).pre (L.profile a.unit).std (Event.eraseLog (m₃.histView log))
        (m₃.argViewsAt L.target (L.comps a.unit) (L.enums a.unit) (args.toList.map (·.ty.ty)) vs) m₃.sharedView →
      ToAbiList L.target (L.comps a.unit) (L.enums a.unit) m ((args.toList.map (·.ty.ty)).zip vs) m₁ abis →
      abis.length = vs.length → m₁.ExposeClosure vs m₂ → m₂.RevealShared m₃ →
      retInMem L.target (L.comps a.unit) (L.enums a.unit) fty.ret.ty = true →
      objSize L.target (L.comps a.unit) (L.enums a.unit) fty.ret.ty = some n → objAlign L.target (L.comps a.unit) (L.enums a.unit) fty.ret.ty = some al →
      m₃.alloc n al .untyped (.object true) .unit false = (m₃', bt) →
      ToAbi L.target (L.comps a.unit) (L.enums a.unit) m₃' (.pointer fty.ret) (.ptr (.blk bt 0 .whole)) m₄ r₀ →
      m₄.ExposeClosure [.ptr (.blk bt 0 .whole)] m₅ →
      ExtCallAt L E (.expr e c k a stk m, log) ⟨a.unit, a, sym, fty, args.toList, args.toList.map (·.ty.ty), vs, m₃, log⟩

/-! ### What the contracts cannot see (section 4.10) -/

/-- **The string `s` and its terminator at the pointer `p` in the units'
memory `m`**, in the block `b` (`blk`) from the offset `o`: `p`, as
memory resolves it (`Mem.norm`; an ambiguous pointer at the start of its
second candidate), points into the live block `b`, which holds the
bytes of `s`, each non-zero, and then a 0 byte, from `o` on, inside the
block (the semantics' block bound, section 4.1, rule 4). -/
def StrIn (m : Mem) (p : Ptr) (s : List (BitVec 8)) (b : BlockId) (blk : Block) (o : Nat) : Prop :=
  ((∃ sb, m.norm p = .blk b o sb) ∨ ∃ b₁ i sb, m.norm p = .amb b₁ b i sb ∧ o = 0) ∧ m.blocks b = some blk ∧ blk.alive = true ∧
    o + s.length < blk.size ∧ (∀ i (h : i < s.length), s[i] ≠ 0 ∧ Mem.intByte m (blk.contents (o + i)) = some s[i]) ∧
    Mem.intByte m (blk.contents (o + s.length)) = some 0

/-- **The string a stdio call reads at `p`, passed as the argument
expression `e`, is no volatile object**: the read of the bytes a string
found there occupies, its terminator included (an empty string's call
still reads the null byte), touches no object defined `volatile`, judged
as the builtins judge their operands (`VolTouch` of the object the
argument expression points to, `addrObj`, as `RedUB.volCopy` does for
`__builtin_memcpy`): by designation where the expression names an
object that has a layout and holds the whole read, terminator included,
and by the bytes of the range otherwise (`Block.VolBits`). An array
named whole carries no volatility of its own (`namedObj`), unless an
object containing it is volatile, so a named volatile array counts only
where its volatile ranges hold bits the block's declared type makes
volatile: `(const char *)s.v` of `struct { volatile char v[2]; char t;
} s` is volatile, but `(const char *)u.v` of `union { volatile char
v[2]; char s[2]; } u` is not, since `s` covers its bytes (more defined
than C17, docs/C-SEMANTICS.md, c17-1296-1). An object the
source semantics represents with no volatile ranges (an `EnvOp.alloc`
block, an `EnvStatic` object with no linked symbol) is not volatile
here, as for the builtins (docs/C-SEMANTICS.md, c17-60). -/
def StrNonVol (X : Ctx) (m : Mem) (p : Ptr) (e : Option Ast.Expr) : Prop :=
  ∀ s b blk o, StrIn m p s b blk o → ¬ VolTouch X (e.bind addrObj) blk o (s.length + 1) (fun _ => 255)

/-- **The promoted type of the argument of the conversion `k`** is the
conversion's (C17 7.21.6.1p8-9): `int` for `%d` and `%c`, `unsigned
int` for `%u`, `long` for `%ld`, `unsigned long` for `%lu`, and for `%s`
a pointer to a character type (`char`, `signed char` or `unsigned
char`) that is not `volatile`-qualified, a condition of the sample
theorems where it points at a non-volatile array (section 4.10). The
latitude of 7.16.1.1p2 is `va_arg`'s, not `printf`'s, so
`printf("%u", (int)7)` fails. -/
def ConvTy : Libc.Fmt.Conv → Ast.CType → Prop
  | .d, t => t = .int .int
  | .c, t => t = .int .int
  | .u, t => t = .int .uint
  | .ld, t => t = .int .long
  | .lu, t => t = .int .ulong
  | .s, t => ∃ k qs w, t = .pointer (.mk (.int k) qs w) ∧ (k = .char ∨ k = .schar ∨ k = .uchar) ∧ qs.volatile = false

/-- The width at which a conversion reads an integer argument. -/
def convWidth : Libc.Fmt.Conv → Nat
  | .ld | .lu => 64
  | _ => 32

/-- **The conversions' arguments, from the units' values** `vs` (after
the format): an integer's value at the conversion's width, and for `%s`
the string at the pointer (`StrIn`); values beyond the conversions are
ignored. -/
def ValArgs (m : Mem) : List Libc.Fmt.Conv → List Val → List Libc.Fmt.Arg → Prop
  | [], _, as => as = []
  | .s :: cs, .ptr p :: vs, a :: as => (∃ s b blk o, StrIn m p s b blk o ∧ a = .str s) ∧ ValArgs m cs vs as
  | k :: cs, .int v :: vs, a :: as => k ≠ .s ∧ a = .int (.mk (convWidth k) (BitVec.ofInt _ v)) ∧ ValArgs m cs vs as
  | _, _, _ => False

/-- **A `printf` call meets what its contract cannot see** (section
4.10), for each format string found at its first argument and in the
subset: the format is no volatile object (`StrNonVol`, judged through
the first argument expression), each
conversion's argument has the conversion's promoted type (`ConvTy`), each
`%s` string is no volatile object (through its own argument
expression), and the rendering of the arguments
at those types is at most `INT_MAX` bytes (stricter than C17, whose J.2
makes undefined only a call that transmits more; section 4.3). -/
def PrintfOK (S : C.Linked) (cs : CallSite) : Prop :=
  ∀ p vs, cs.args = .ptr p :: vs → StrNonVol ⟨S, cs.act⟩ cs.mem p cs.exprs[0]? ∧
    ∀ f b blk o ps, StrIn cs.mem p f b blk o → Libc.Fmt.parse f = some ps →
      (∀ (i : Nat) k, (Libc.Fmt.convs ps)[i]? = some k → ∃ t, cs.argTys[i + 1]? = some t ∧ ConvTy k t) ∧
      (∀ (i : Nat) q, (Libc.Fmt.convs ps)[i]? = some Libc.Fmt.Conv.s → vs[i]? = some (Val.ptr q) →
        StrNonVol ⟨S, cs.act⟩ cs.mem q cs.exprs[i + 1]?) ∧
      ∀ as text, ValArgs cs.mem (Libc.Fmt.convs ps) vs as → Libc.Fmt.render ps as = some text →
        text.length ≤ 2 ^ 31 - 1

/-- glibc's type of the library function `fn`, in the library's table,
for the functions this revision gives contracts. -/
def LibFn.libTy : LibFn → Option Ast.FunType
  | .putchar => some Libc.putcharTy
  | .printf => some Libc.printfTy
  | .puts => some Libc.putsTy
  | .fputs => some Libc.Glibc.fputsTy
  | .getchar => some Libc.getcharTy
  | _ => none

/-- **The call's argument types agree with the library's own
definition** (section 4.10): each parameter of glibc's type
(`LibFn.libTy`, in the library's table) has an argument whose type, as
the call converted or promoted it, is compatible with it across the
library's and the calling unit's tables (C17 6.5.2.2p6, 6.2.7p1). For
a call through a prototype this is the prototype's agreement; for one
through a declaration without one it is the promoted types': a unit
that completes `struct _IO_FILE` with other members and calls
`int fputs();` (a declaration with no prototype) with its own `struct _IO_FILE *` fails, though
its declaration is compatible with glibc's and the installed home type
accepts the argument. It is asked of `fputs` only: the other output
functions' types name no structure type, so their installed type is the
library's own, against which the semantics already checks each call
(`ExtCallOK`). -/
def ArgTysAgree (S : C.Linked) (fn : LibFn) (cs : CallSite) : Prop :=
  ∀ t, fn.libTy = some t → ∀ (i : Nat) (q : Ast.QualType), t.params[i]? = some q → ∃ a, cs.argTys[i]? = some a ∧
    Libc.compatB (S.withLib Libc.Glibc.lib) S.units.length cs.u
      (Libc.Glibc.lib.pairsIn S { sym := fn.name, ty := t, contract := {} } cs.u) q.ty a = true

/-- **The conditions on a call of the library function `fn` that its
contract cannot see** (section 4.10): for `printf`, `PrintfOK`; for
`puts`, that the string is no volatile object (`StrNonVol`); for
`fputs`, that too, and its argument types against the library's
definition (`ArgTysAgree`). `putchar`'s argument is a value its
contract checks, and `getchar` has none. -/
def LibFn.callClause (fn : LibFn) (_W : World) (S : C.Linked) (_syms : String → Nat) (cs : CallSite) : Prop :=
  match fn with
  | .printf => PrintfOK S cs
  | .puts => ∀ p rest, cs.args = .ptr p :: rest → StrNonVol ⟨S, cs.act⟩ cs.mem p cs.exprs[0]?
  | .fputs => ArgTysAgree S .fputs cs ∧ ∀ p rest, cs.args = .ptr p :: rest → StrNonVol ⟨S, cs.act⟩ cs.mem p cs.exprs[0]?
  | _ => True

/-- **The memory of a state**, for `StepClause`: every constructor of
`C.State` is matched. The four that carry memory (`stmt`, `expr`, `ret`,
`wait`) give it, and `emit` gives its state's. The other five carry none,
and no step leaves them: `wrong` (undefined behaviour), `envWrong` (the
environment broke its contract), `halted` (the process ended, at `exit`
or `abort`), `trapped` (`__builtin_trap()`) and `refused` (the units
refuse to go on for want of a placement, a fault) are final in the open
semantics. A step into one of them ends the execution, so the memory it
leaves is never seen again, by the units or by the library: no later
call reads `stdout`. A store in the step itself is not observable
either: a step to `wrong`, `trapped` or `refused` has no defined effect, and the
steps to `halted` are the environment's `.exit` and `.abort` responses,
whose operations no stdio contract or `Libc.hostedTopS` lets write
`stdout`. -/
def stateMem : State → Option Mem
  | .stmt _ _ _ _ m => some m
  | .expr _ _ _ _ _ m => some m
  | .ret _ _ _ _ m => some m
  | .wait _ m => some m
  | .emit _ s => stateMem s
  | .wrong => none
  | .envWrong => none
  | .halted => none
  | .trapped => none
  | .refused => none

/-- **The step from `m` to `m'` keeps `stdout`** at `so`: each block of
`m` at that address keeps each of its first eight bytes (`stdout`'s, a
`FILE *`), either as the same abstract byte (provenance and pointer
fragments included) or as the same byte value, defined in both memories
(`Mem.intByte`: the byte the library reads at that address). The second
admits `stdout = stdout;` when `stdout` holds integer bytes (as the
environment may start it, `C.EnvBytes`): the load gives a pointer of
that address and the store writes its fragments, the same value
(C17 6.5.16.1p2) in another representation. -/
def StdoutKept (so : Nat) (m m' : Mem) : Prop :=
  ∀ b blk, m.blocks b = some blk → blk.addr = some so → ∀ blk', m'.blocks b = some blk' →
    ∀ i, i < 8 → blk'.contents i = blk.contents i ∨
      ∃ v, Mem.intByte m (blk.contents i) = some v ∧ Mem.intByte m' (blk'.contents i) = some v

/-- **The condition on each step that the contracts cannot see**
(section 4.10): in a world with `fputs`, or with `stdout` modelled
(`World.stdoutModelled`, whose contracts are the same `stdout`-reading
ones), the step leaves the bytes of
`stdout` as they were (`StdoutKept`, between the memories of the states
before and after it). It compares memory, not the step's stores: a
store and a later restoring store change the state in between, so they
are excluded, and a single step that stores the value already there
(`stdout = stdout;`) leaves `stdout`'s value as it was (its abstract
bytes, or, from integer bytes, the same byte values as fragments), which
the library cannot observe; that step is accepted (a deviation from the design
note's wording, recorded in section 4.10). The environment's own
responses are bound by their contracts too (no stdio contract writes
memory, and `Libc.hostedTopS` writes no byte of `stdout`). -/
def StepClause (W : World) (_S : C.Linked) (syms : String → Nat) (c : State × List Event) (_l : Option Event)
    (c' : State × List Event) : Prop :=
  LibFn.fputs ∈ W.libc ∨ W.stdoutModelled = true → ∀ m m', stateMem c.1 = some m → stateMem c'.1 = some m' →
    StdoutKept (syms "stdout") m m'

/-- **The library calls of every execution from `c₀` are the world's**
(section 4.10): at every state an execution reaches, every external call
it makes (`ExtCallAt`, its result in registers or returned in memory) is
to a function of `W.libc` (so, in a world `LibOK` admits, `Contract.any`
is never reached), meeting
that function's `callClause`; and every step from it meets
`StepClause`. -/
def CallsOK (S : C.Linked) (W : World) (syms : String → Nat) (A : Nat → Prop) (c₀ : State × List Event) : Prop :=
  ∀ tr c, Star (C.openLTS S (envOf W S syms A)) c₀ tr c →
    (∀ cs, ExtCallAt S (envOf W S syms A) c cs → ∃ fn ∈ W.libc, fn.name = cs.sym ∧ fn.callClause W S syms cs) ∧
    ∀ l c', (C.openLTS S (envOf W S syms A)).step c l c' → StepClause W S syms c l c'

/-- The trace of an execution that made the world's entry and is back
at its return: for the hosted start, it ends with the return of `main`'s
call. -/
def Returns (W : World) (tr : List Event) : Prop :=
  match W.start with
  | .main => ∃ pre v sn, tr = pre ++ [.retOut v sn]

/-- **The startup memory `m` leaves address space for the exposures**
(section 3.5): some placement of all its blocks that is consistent
(`Mem.Consistent`, its recorded comparisons included) and below the
address-space bound (`Mem.Bounded`) leaves a window of `startStride`
bytes, aligned to `startStride`, at a positive address and ending at or
below `Mem.addrBound`, that meets none of its blocks. It is a witness
about the startup only. A block the units allocate later (an automatic
object of `main`) has no address until a step reveals it (an exposure,
`Mem.Reveal.fresh`, among others), and the window is room where such a
block, if its size, alignment and recorded comparisons allow, can be
placed then; that the steps before keep enough room (an environment's
allocation keeps some bounded placement when there was one,
`Mem.KeepsBound`, not necessarily the window) is each row's proof
obligation. A real
startup has such a placement: the modelled blocks (the program's
objects, functions and string literals, and the library objects it
uses) sit at their load addresses below `2 ^ 47`, and those of a link of
the startup class number fewer than `2 ^ 26`, each of at most
`startStride` bytes, which leave a free window by counting. For the
corollary's initial states the machine image's own layout gives it
(`Top.imageStart_headroom`). -/
def Headroom (m : Mem) : Prop :=
  ∃ pl a, Mem.Consistent m pl ∧ Mem.Bounded m pl ∧ 0 < a ∧ a % startStride = 0 ∧ a + startStride ≤ Mem.addrBound ∧
    ∀ b blk, m.blocks b = some blk → pl b + blk.size ≤ a ∨ a + startStride ≤ pl b

/-- **The initial state `c₀` leaves address space for the exposures**:
its startup memory, if it has one, has `Headroom` (at a `.wrong` start it
holds vacuously, as `SymsAt` does). -/
def StartHeadroom (c₀ : State × List Event) : Prop :=
  ∀ m, c₀.1 = .wait [] m → Headroom m

/-- **The fact is not vacuous** (section 3.3): for some image area,
startup and symbol addresses fitting it (and, for a program that may
expose a block, `Exposes`, a startup that leaves room for its exposures,
`StartHeadroom`, as the universal conjuncts ask), some execution makes
the world's entry and returns to the top level (`Returns`, with the
environment in control and nothing pending), with no failed output call
(`OutFailed`). -/
def Realizable (S : C.Linked) (W : World) : Prop :=
  ∃ (A : Nat → Prop) (c₀ : State × List Event) (syms : String → Nat) (tr : List Event) (c : State × List Event),
    C.openInit S c₀ ∧ SymsAt S W c₀ syms ∧ (Exposes S = true → StartHeadroom c₀) ∧
      Star (C.openLTS S (envOf W S syms A)) c₀ tr c ∧
      (∃ m, c.1 = .wait [] m) ∧ Returns W tr ∧ ¬ OutFailed tr

/-! ### The statements -/

/-- **The C theorem's statement.** For options `os` of the units
(`UnitOpts`): the link is well formed, the world fits it, the fact is
not vacuous (`Realizable`), and for every image area `A`, from every
initial state of the open semantics with the world's symbols at `syms`
(`SymsAt`) and, for a program that may expose a block (`Exposes`), with
room for its exposures (`StartHeadroom`, section 3.5, which a `.wrong`
start meets vacuously), no execution has
undefined behaviour, the library calls are the world's (`CallsOK`), and
every behaviour has the property `P`. -/
def CSpecOf (units : List Ast.Program) (W : World) (P : Beh C.Event → Prop) : Prop :=
  ∀ (os : List Compile.Opts), UnitOpts os units →
    (linkOf units os).WF ∧ WorldFits (linkOf units os) W ∧ Realizable (linkOf units os) W ∧
      ∀ (A : Nat → Prop) (c₀ : C.State × List C.Event) (syms : String → Nat),
        C.openInit (linkOf units os) c₀ → SymsAt (linkOf units os) W c₀ syms →
          (Exposes (linkOf units os) = true → StartHeadroom c₀) →
          Safe (C.openLTS (linkOf units os) (envOf W (linkOf units os) syms A)) c₀ ∧
            CallsOK (linkOf units os) W syms A c₀ ∧
            ∀ b, Behaves (C.openLTS (linkOf units os) (envOf W (linkOf units os) syms A)) c₀ b → P b

/-- **The machine-code corollary's statement.** For options `os` of the
units, every link profile `prof` (an executable, or another the linker
supports, `Link.Profile`), every link `L` of the units' compiled objects
(`Main.LinkedFrom` with `Compile.compileObj`) with that profile loaded at
`s₀`, and every image area `A` that covers the image's footprint, in the
world's environment with the link's symbol addresses (`Open.addrNat`):
some initial state `c₀` of the linked source (`Main.srcAt`, resolved
from the units and the foreign components' contributions; `LinkedFrom`
places the common allocations at `commons`; for units with no common
definition the source is `linkOf units os`, `Main.srcAt_eq_srcOf`) matches the
loaded image (`Main.ImageStart`), the library calls of its executions
are the world's (`CallsOK`), and every behaviour of the machine is
matched, through the boundary relation (`Main.abiRel`), by a source
behaviour from `c₀` with the property `P`: the machine's behaviour is
that source behaviour, or the source behaviour is the environment's
contract violation (`Beh.envBad`) after a trace that the machine's
behaviour extends, or the machine's behaviour is a stack-exhaustion
fault after a trace chopped to a prefix of the source behaviour's. -/
def MachineSpecOf (units : List Ast.Program) (W : World) (P : Beh C.Event → Prop) : Prop :=
  ∀ (os : List Compile.Opts) (prof : Link.Profile) (bases : List (List Nat)) (commons : List (Label × Nat))
    (foreign : List Link.Component) (envRet : Label) (L : Link.Linked) (st : Link.Linked.Stack) (s₀ : MachineState)
    (A : Nat → Prop),
    UnitOpts os units →
    LinkedFrom Compile.compileObj (os.zip units) bases commons foreign envRet L prof →
    let S := srcAt Target.x86_64_linux (os.zip units) foreign
    let F := Open.ifaceOf S ((os.zip units).map (·.1.unitTag))
    Open.LinkLoaded L st F s₀ prof →
    (∀ x, Open.footprint L st F x → A x) →
    ∃ c₀, ImageStart (os.zip units) S L s₀ c₀ ∧
      CallsOK S W (fun s => (Open.addrNat L s).getD 0) A c₀ ∧
      ∀ bt, Behaves (Open.lts (Open.image L st F)) (Open.init s₀) bt →
        ∃ bs, Behaves (C.openLTS S (envOf W S (fun s => (Open.addrNat L s).getD 0) A)) c₀ bs ∧ P bs ∧
          (bt.SameBy (abiRel F L st) bs ∨
            (∃ tr, bs = .envBad tr ∧ bt.HasPrefixBy (abiRel F L st) tr) ∨
            ∃ tt tr, bt = .fault tt ∧ Chop (abiRel F L st) tt tr ∧ bs.HasPrefix tr)

end TrackerTheorems.Common
