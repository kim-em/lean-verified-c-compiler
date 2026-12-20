# The choice oracle: C17's freedom and lvcc's choices

Status: **design; specifies the work for decisions 72(d) and 72(e) (the
choice oracle and placement pinning) and 70(b) (the per-unit edition).
This PR changes no code: the changes are staged in the PRs of section 10.
Section 6's change to `VerifiedCCSpec/Correctness.lean` is a change of
statement text. It is a draft here, and goes to Kim for review with PR 4.**

This note is at design level. Mechanisms, the rules each field touches,
and test fixtures are the implementing PRs' (section 11 lists what is
deferred, and to which PR).

## 1. The problem

C17 leaves some behaviour unspecified (3.4.4: "two or more possibilities
… and imposes no further requirements on which is chosen in any
instance"). The
C semantics (docs/C-SEMANTICS.md) handles that freedom in one of two
ways:

* it keeps the freedom as nondeterminism, as for the evaluation orders of
  #229 (`Red.defer`, `Red.compoundRead`); or
* it fixes one possibility, usually GCC's, as for the volatile
  read-modify-write order (decision 26).

Where it fixes one, the choice is recorded in prose and in a rule's
premises, or committed by elaboration (section 3). It has no name, so a reader cannot tell lvcc's choices from
C17's requirements. A later widening to C17's full behaviour set would
also have to find the choices first.

Decision 72(b) gives each choice a name. The one semantics is
parametrised by a choice record σ:

* `Allowed stdOf σ` says that σ stays within the freedom that each
  unit's edition allows (soundness), and that, from every σ-reachable state, σ has a `Live` step wherever
  the semantics with every outcome permitted has one, and a start
  wherever it has one (whole-step and startup liveness, section 4); `Allowed std σ` is the single-edition shorthand;
* lvcc implements the semantics at one record, `σ_gcc`;
* the runs of sound records, one record per run, are meant to be C17's
  behaviour set, within the modelled domain, relative to C-conforming
  library contracts, and over the runs in which the environment keeps
  them (section 9). That is the goal of the completed
  S_std. Today some allowed outcomes have no rules yet, and S_std also
  needs the C17 undefined behaviour that lvcc defines.

Decision 72(d) adopts this now and keeps the theorems at σ_gcc. Their
widening to the runs of sound records (section 9) is a later
milestone.

## 2. What σ is, and what it is not

σ covers **unspecified behaviour** only: the choices C17 leaves to every
execution, with no documentation required. The other kinds of freedom
already have a home and stay there.

| Freedom | C17 | Where it lives |
|---|---|---|
| unspecified behaviour | 3.4.4 | **σ** (`C.Choice`) |
| implementation-defined behaviour: sizes, layouts, representation formats and encodings, the integer–pointer mapping | 3.4.1 | the C-level `Target` the frontend elaborates for, and the ABI facts it records |
| dialect decisions of the profile: contraction (6.5p8) and loop termination (6.8.5p6) are C17 latitude; effective types (6.5p7) and signed overflow (6.5p5) are relaxations of undefined behaviour that GCC makes selectable by flags; ignoring `restrict` (6.7.3.1) is lvcc's own dialect decision, which no GCC flag selects; and now the edition | 6.5p8, 6.8.5p6; dialect: 6.5p5, 6.5p7, 6.7.3.1 | the per-unit `C.Profile` (decision 51; `Profile.std` added by decision 70(b)) |
| undefined behaviour | 3.4.3 | the rules (`RedUB`, `Step.*UB`), each citing its clause; edition-gated UB reads `std` (section 4) |
| the environment's results (library calls, the top-level caller) | 7, 5.1.2.2 | `C.EnvSpec` and its contracts; σ filters only the placement-dependent witnesses of a response (section 4) |
| TS 6010's ambiguous provenance | TS 6010 | `Mem.ambChoice`, read through `Mem.choiceOf` (the choice of the identifier's representative, `Mem.ambRep`; `Mem.link` joins identifiers that must pick alike): TS 6010 resolves it by the first use that tells the candidates apart, not by the implementation |

The table holds two rules:

* σ never decides whether something is undefined;
* undefined behaviour never depends on σ, except through the outcome σ
  chose (an access that is misaligned under the chosen placement is
  undefined) and, for a test that quantifies over placements, through
  the placements σ permits (the antitonic exception below).

**Where σ is read.** σ is read only at witness selection: a runtime or
startup rule that takes a transition, or admits an initial state,
carries the premise `σ.f p o` for each choice it makes (`Step`, `CStep`,
and the startup predicates of section 6). Apart from the one
exception below, σ never appears in a premise that an
undefined-behaviour rule negates, and structural relations (`Red`,
`Plug`, `PlugRed`, `CallStep`, `AllocLocals`, `BindParams`, the contract
and operation-validity checks) stay σ-free. `Step.exprUB` makes
a covered redex (`RedInSlice`) undefined when no `Red` rule applies to it, so `Red` says which
operations are defined, and σ restricts only which transition is taken.
That includes undefined-behaviour transitions and the events they make
first: in `v++ + w`, a σ that reads `w` first must also keep an
overflowing volatile `v++` from reading `v` and going wrong before `w`
is read. An oracle that rejects every transition at some nonterminal state
therefore makes the source stuck (`LTS.Stuck`), not undefined, and `Allowed`'s liveness excludes
that wherever `Choice.top` has a `Live` step there (section 4).

The exception is a definedness test that quantifies over placements,
wherever it sits. `Mem.Aligned` asks for alignment in every consistent
placement; inside `Red` (through `Conv.ptrToPtr`), `RedUB.placed` and
startup's `StaticExprUB`, it ranges over the placements σ permits, in
its positive uses and under the negations of `Step.exprUB` and
`StartupOK` alike. So `(int *)a` for an unrevealed `static char a[8]`
reduces, and is not undefined, under a policy that aligns `a`. It reads σ
only antitonically: restricting σ makes it hold more often, so a
restriction never adds undefined behaviour through a negation. At
σ_gcc, which permits every placement, it is today's test, on both paths.
Ordinary outcome filters never enter a negated check. Both facts are PR 4
lemmas.

**A fused step selects first, then checks.** Where one step both makes a
choice and computes with its outcome (a compound assignment's read and
its arithmetic, a volatile read-modify-write, an atomic operation), the
choice is selected before its consequences are checked: the step, and
its undefined-behaviour counterpart, take the selected outcome (the
byte a read observes, say) as a positive, σ-permitted witness, and the
negated `Red` premise is evaluated at that outcome. A σ-free relation
never ranges over an alternative outcome σ excludes, so an excluded
outcome's success cannot defeat the failure of the permitted one: with
a stable read of `1`, `a[0] += INT_MAX` keeps its `wrong` successor, and
for a volatile object the read event comes first. The unstable read
alternative of section 9 enters this way. Any future test that reads σ needs the same antitonicity lemma,
or it cannot read σ at all.

**Places where the semantics is more defined than C17** are not σ fields
either. An example is 6.3.2.1p2's uninitialised automatic objects whose
address is never taken. Defining what C17 leaves undefined only restricts
the compiler, and S(σ) refines C17 there for every σ. The widening's
S_std states those cases as undefined (section 9). Until then they stay
where they are recorded today: docs/C-SEMANTICS.md, *More defined than
C17*.

## 3. The choice record σ (`C.Choice`)

Each field is a choice point where C17 allows several outcomes. For
every field the docstring cites the clause whose freedom it resolves,
names every outcome that clause allows, names the rules that consult it,
and says what σ_gcc picks. The fields come from a survey of today's
semantics: every place docs/C-SEMANTICS.md calls a choice unspecified or
a model choice within C17's freedom. Clause numbers are C17's (N2176);
where docs/C-SEMANTICS.md uses N1570 numbering, it lists the exceptions.

| Field | C17 freedom | Outcomes C17 allows | σ_gcc |
|---|---|---|---|
| `order.interleave` | 6.5p2, p3, 5.1.2.3p3; 6.5.2.2p10 | any interleaving of unsequenced operands' steps, except that a called function's body runs as a whole, before or after each of the caller's other evaluations | all of them |
| `order.store` | 6.5.16p3, 6.5.2.4p2, 6.5.3.1p2, 5.1.2.3p3 | a side effect made at once or deferred, up to the evaluations it is sequenced before; a simple assignment's store may follow an indeterminately sequenced sibling call; a read-modify-write is a single evaluation with respect to such a call (6.5.2.4p2, 6.5.16.2p3), so the call never comes between its read and its store | **partly fixed**: a scalar non-volatile store may be deferred (#229); aggregate, simple volatile and provenance-resolving stores are made at once |
| `order.compoundRead` | 6.5.16.2p3, 6.5.2.2p10 | a compound assignment's read of its left operand at any point after the left operand's evaluation, and after any call in the right operand | **partly fixed**: the early reads #229 allows; the others at the operation |
| `order.volRMW` | 6.5p2, 6.5.16.2p3, 6.5.2.4p2, 5.1.2.3p6 | the volatile read before, during or after the right operand's evaluation, once the left operand's designator identifies the object and after any call in the right operand; an unsequenced sibling's access before, between or after the read and the write | **fixed to GCC's** (decision 26): right operand first, read and write consecutive |
| `assignReread` | the footnote to 6.5.16p3 | an assignment's value (simple, compound, prefix `++`/`--`) taken from the stored value, or read back after the write, for volatile and ordinary objects; not postfix `++`/`--`, whose value is the old one (6.5.2.4p2); a compound assignment's reread stays inside its single evaluation | **fixed**: the stored value, no reread |
| `order.bitField` | 6.5p2, 6.5.16p3, 6.5.16.2p3 | a bit-field store deferred as any store; a compound assignment's read early or late, as `order.compoundRead` | **fixed**: made at once; a compound assignment reads last |
| `order.init` | 6.7.9p23, p19 and its footnote, p10, p21 | the initialiser evaluations in any order, each indeterminately sequenced with the others (not interleaved); an overridden initialiser evaluated or not, but never stored (one that a nested designator overrides only in part is evaluated); the implicit zeroing of an omitted subobject at any point relative to them, scalar by scalar or a subobject at once (a union through its first named member, 6.7.9p10) | **partly fixed** for a declared object: the evaluations of the retained values of one elaborated initialiser with a destination (`InitStoreOK`) in any order, a value held before its write (`Step.initEarly`, issue #688), except while a GNU range temporary's assignment is pending, and a value with the implicit conversion as if by assignment (`convAtWrite`) evaluated only after every earlier step's write (its conversion is the write's, #812); each write between whole evaluations, not between a sibling's sequence points (#812); a value the frontend hoists (`hoistSelfReads`) evaluated before every store, refused by `Slice.checkHoisted` unless it is a `hoistSafe` address; the writes in the frontend's step order (list order), the zero steps at their places among the stores; an overridden initialiser not evaluated |
| `order.litInit` | 6.7.9p23 and the footnote to p19, through 6.5.2.5 | as `order.init`, for a compound literal; also the last initialiser's pending side effect before or after the literal's value is used (6.8p4) | **partly fixed**: kept initialisers may be held before their writes (`lit_both_picks`, `lit_write_waits`), one with the implicit conversion as if by assignment picked only at the head step (`Red.litPick`, `Red.litPickBF`, `convAtWrite`; `Red.litHold` still gives its result to the other stores of a GNU range); the last side effect stored first; an overridden initialiser not evaluated |
| `order.paramWrites` | 6.9.1p10, p11 | the parameters' writes in any order, each before a variably modified parameter's bound that reads it | **fixed**: declaration order |
| `padding.store` | 6.2.6.1p6 and its footnote; 6.7.2.1p18 and Example 2 for a flexible array member | the padding bytes of a stored structure or union take unspecified values: any byte, or the source's byte as a whole-representation copy leaves it, pointer fragments included; in a byte shared with a named bit-field, only the padding bits free; for the bytes from a flexible array member's offset to the end, also the destination's old bytes, or indeterminate bytes | **partly fixed**: any integer byte for whole padding bytes; padding bits shared with a bit-field kept; the fragment-preserving and indeterminate outcomes excluded |
| `padding.member` | 6.2.6.1p7 | after a store to a union member, the bytes outside that member that correspond to another member take any value, or keep theirs, fragments included | **fixed**: unchanged |
| `padding.memberEnclosing` | 6.2.6.1p6 | a member store may change the padding of the enclosing structure or union, except that the implicit initialisation of an omitted subobject leaves its padding zero (6.7.9p10, p21); a later member store into it is an ordinary member store | **fixed**: unchanged |
| `padding.autoInit` | 6.2.6.1p6, p7; 6.7.9p9, p10, p21 | for an automatic structure or union with an initialiser list: any value for the padding and other-member bytes of an explicitly initialised object or subobject; zero padding for an omitted subobject; any value for unnamed bit-fields; for an omitted union, the bytes only another member covers keep any value | **fixed**: zero prefill for a declared object; for a compound literal, indeterminate bytes no step covers zeroed and earlier determinate bytes kept |
| `padding.static` | 6.7.9p10, p19, p21, p9; 6.2.6.1p6, p7 | zero where p10 applies; any value for an explicitly initialised object's or subobject's padding, for an initialised union's other-member bytes, and for unnamed bit-fields | all of them: σ_gcc permits every byte C17 permits, so the frontend's flattened bytes are admitted wherever C17 leaves them free, and must be zero where C17 requires zero (the `Linked.WF` check, section 6); the pinned frontend writes zero throughout |
| `atomic.weakCas` | 7.17.7.4p3, p4, p5 | the outcome relation of 7.17.7.4p3–p5, apart from strict ISO argument validity (7.1.4p1, 7.17.7.4p2), which is S_std's, while lvcc keeps its branch-specific write-back check (section 11): with equal representations a weak operation succeeds or fails and a strong one succeeds; with unequal ones, both fail | all of them |
| `indet.charRead` | 3.19.3, 6.2.6.1p4, p5; 6.2.4p2 with DR 260, DR 451 | apart from the 6.3.2.1p2 case (section 9), a character read of a never-written byte, or of a pointer object's own bytes once the object it points to or just past has died, yields any byte, and repeated reads with no write between may differ; a detached copy (bytes copied into storage outside any pointer object or pointer subobject, such as an `unsigned char` array) made while the pointee lived keeps the address byte when the pointee dies (padding bytes among it still follow the padding rules at later stores), while a pointer object a copy writes into becomes indeterminate when the pointer its resulting bytes represent is to or just past the dead object; a copy of the pointer object's own byte made after the pointee died is indeterminate (DR 451), and repeated reads of that copy with no write between may differ; a later copy of a detached copy keeps its byte | **partly fixed**: for a C scalar character read (`Mem.LoadV`) of a byte stored as `.undef` in a block whose `regLike` is false, the byte chosen at the first read and kept (`Mem.LoadChar.pick`; a foreign `.read` of the byte, an external function's or an `asm` block's, reports a value of its own and leaves the byte `.undef`, so a later C read picks independently; the indeterminate-read fix's C1, section 10); since its C2's first PR (C2a), the byte of a live pointer object whose pointee died, a detached copy made while the pointee lived, and a copy made after the death, fixed to that byte of the pointer's address (the dead block's address under the run's placement plus the offset), the address revealed, if still unrecorded, by the first access that exposes or reveals the fragment (a load, a bit-field access, a boundary read), or at an `asm` block's entry, which fixes every block's address (`Mem.AllPlaced`); a placement-quantified undefinedness rule such as `RedUB.placed` fixes it only within its own verdict (`Mem.RevealMore.dead`), carrying no memory on (`Mem.intByte`, `Mem.RevealDead`; rulings 17′, 27; for the post-death copy, more defined than DR 451's proposed response, docs/C-SEMANTICS.md's `c17-145`); until C2's second PR (C2b), a return's snapshot (`Mem.SnapOK`), which must map the byte, may map it to any value, and the shared view (`SharedView.byte`) masks it, when the dead block still has no recorded address then, as neither reveals one, and an aggregate argument's view (`byteView`) gives a dead block's fragment no address, recorded or not, docs/C-SEMANTICS.md's `c17-143` and `c17-144`, #514 |
| `strings` | 6.4.5p7, 6.5.2.5p7 | string literals and const-qualified compound literals with equal elements distinct, or sharing storage where their overlapping elements agree (one object for equal ones, an overlap at any position otherwise, a suffix being one example), each keeping its own bounds (6.4.5p6) and its own storage duration (6.5.2.5p5: `(const char []){"abc"} == "abc"` may be true inside a function), the sharing valid while both live | **fixed**: distinct (lvcc's choice; GCC may merge) |
| `inline` | 6.7.4p7 | per evaluation of a call of a function with an inline definition in the unit, direct or through a pointer: either definition | **fixed** per run: σ_gcc admits each of today's link resolutions, and each resolution fixes one body per direct call position for the whole run (`c17-74`); a call through a pointer takes the external definition (ruling 25) |
| `vlaSizeof` | 6.7.6.2p5 | a size expression in a `sizeof` operand whose value cannot affect the result: evaluated or not | **fixed**: the frontend's choice (`c17-119`) |
| `order.vlaBounds` | 6.8p4, 6.5.2.2p10 | the bounds of one variably modified declarator, or of one inline type name, interleaved in any way, a called function's body running as a whole | **fixed**: each bound settled before the next, in the frontend's order |
| `placement` | 6.2.4p2, 6.5.9p6 | any assignment of addresses to the block origins no premise pins; whether an assignment is consistent with a run's actual blocks (their sizes and lifetimes, `Mem.Consistent`) is checked by the guards against the witness memory, not by `Sound` | all of them; revealed blocks at their load addresses (`ImageMem`) |
| `nan` | core C only: 5.2.4.2.2p3 with 6.2.6.1p1 (the format is the target's, 5.2.4.2.2p1; the IEEE operations are the dialect's own rules, docs/design/FLOATS.md, F7, not Annex F) | the sign and payload of a quiet NaN that an operation propagates from an operand, and of `fabs` and unary `-` of a NaN, which 7.12.7.2p2 and 6.5.3.3p3 do not give for a NaN (5.2.4.2.2p3 tells NaNs from floating-point numbers; the exact operations are the dialect's, FLOATS.md) (a representation copy, `memcpy`, copies the bytes, 6.2.6.1p4, 7.24.2.1p2, and is no choice); the evaluation format is not a choice (5.2.4.2.2p9's `FLT_EVAL_METHOD` 0 applies at translation time too, by the footnote to 6.6p5) | the runtime propagation points: all of them within the dialect's `Permitted` (FLOATS.md, F9), lvcc's narrowing; `fabs` and unary `-` **fixed** to the dialect's exact operations. A NaN from an exceptional condition is outside the `nan` field (ruling 24): the dialect's existing relation supplies its runtime outcomes (both signs for `0.0 / 0.0`), and S_std makes the operation undefined (6.5p5; 6.5.5p5 for a zero divisor). A static initialiser's NaN is **fixed** to the frontend's folded bytes (the intake refuses initialisers marked `freeFloat`, `checkGlobal`); widening it needs the frontend to keep the operation, so that a quiet-NaN propagation (5.2.4.2.2p3) can be told from a folded exceptional operation (6.5p5, 6.5.5p5) |
| `vaEnd` | 7.16.1.3p2 | `va_end`'s argument bytes kept or modified in any way (made indeterminate, or set to concrete bytes); its ended state independent of the bytes | **fixed**: made indeterminate (lvcc's choice; GCC keeps them); character reads that pick them can rebuild a list's bytes, so that particular later operations (`va_copy` once `gp_offset`'s bytes are picked, `va_arg` once the fields it needs are) accept the bytes as a list again: usability recovered for those operations, while the ended state, `Mem.vaLive`, stays false, a refinement (docs/C-SEMANTICS.md, *Bytes and the uninitialised-read rule*) |

`Permitted` also lets an operation on a signalling NaN return any result.
Core C does not define such operations (5.2.4.2.2p3 says only that a
signalling NaN generally raises an exception), so that is more-defined
dialect behaviour (section 2), not a choice.

The order of the explicit stores is not a choice. 6.7.9p19 initialises
the explicitly initialised subobjects in list order, and the frontend's
steps are in list order since lean-c-frontend 63fa194 (an out-of-layout
designation such as `{[2] = 3, [0] = 1}` writes `a[2]` first). The
intake refuses a list where GCC's layout order can be observably
different (`Slice.checkInitOrder`, and `Driver/VolInit.lean` for the
volatile case). These are restrictions of the supported domain, not σ
choices. The place
of an omitted subobject's zeroing among those stores is a choice
(`c17-57`), part of `order.init` and `order.litInit`.

**The shape of a field.** Each field is a relation `σ.f : P_f → O_f →
Prop` between the field's choice points `P_f` and their outcomes `O_f`,
where `σ.f p o` says that σ permits outcome `o` at point `p`. A rule that
makes the choice has the premise `σ.f p o` for the outcome it takes; that
and the antitonic placement-quantified tests (section 2) are the only
ways a rule reads σ. The trusted base defines C17's freedom at each point
as `C17.f std : P_f → O_f → Prop`.

A field that σ_gcc fixes (marked **fixed** or **partly fixed**) has every
outcome C17 allows in `O_f`, not only the ones σ_gcc takes. That way
`Allowed` can match C17 from the start, and σ_gcc permits only the
outcomes it has rules for. The other outcomes have no rules yet; section
9 adds them, except the unstable never-written character read, whose
guarded rule PR 4 adds (section 9). Until then the semantics at a σ that picks one of them is
incomplete, and no compiler-correctness statement is made at such a σ
(PR 4's progress lemmas at `Choice.top` are not such statements). Listing every C17
outcome makes each field's sound relation complete, but not the whole
`Allowed` predicate: an oracle that permits only an alternative without
rules is sound for its field, and whole-step liveness may still reject
it. Such an oracle need not be `Allowed` until the alternative's rules
land.

Some fields' choices are committed by elaboration today: whether a
`sizeof` operand's size expression is evaluated (`vlaSizeof`), whether an
overridden initialiser is evaluated (`order.init`, `order.litInit`), and a
static initialiser's NaN encoding (`nan`, folded by the frontend). The AST
has no point at which a rule could consult σ for them, so PR 4 adds no
guard, and S(σ) takes the elaborated outcome at every σ. They are
listed, with their outcomes, so that `Allowed` matches C17; PR 4's
guards and liveness cover only the retained choice points (`Sound`
still checks every field's permissions, these included), an `Allowed`
σ may reject the elaborated outcome at an erased one, and no
statement at σ ≠ σ_gcc relies on them until the widening's frontend
prerequisites (section 9) give them rule points.

An outcome that σ_gcc leaves free (interleavings, whole aggregate
padding bytes, placement, runtime NaN propagation) stays
nondeterministic at σ_gcc. lvcc's compiler
picks one outcome, and that is a refinement, so σ_gcc need not fix more
than today's semantics does.

## 4. `Allowed std σ` and the edition

Decision 70(b) adds the edition to the per-unit profile.
`VerifiedCCSpec/C/Profile.lean` gets:

```lean
/-- The C edition a unit is read under (decision 70(b)). -/
inductive Std where
  /-- ISO/IEC 9899:1999 with its technical corrigenda (`-std=c99`, `-std=gnu99`). -/
  | c99
  /-- ISO/IEC 9899:2011, and 9899:2018, which only corrects C11
  (`-std=c11`, `-std=c17` and their GNU forms). docs/C-SEMANTICS.md cites
  C11 by its N1570 numbering, with the C17 differences it lists. -/
  | c17
```

and `Profile.std : Std`, with no default value. C23 becomes a third
constructor once the GCC pin moves, without restructuring.

`Allowed` is the trusted statement that σ stays within the editions'
freedom. One σ covers a link, and each unit has its own edition, so
`Allowed` takes the edition of each unit, `stdOf : Nat → Std`. Each
choice point `p` carries the unit it arises in, `p.unit`. A point with no
unit, such as a block's placement, has the same freedom in every
edition. `Choice.top stdOf` is the record that permits every outcome the
editions allow.

```lean
def Sound (stdOf : Nat → Std) (σ : Choice) : Prop :=
  -- for each field f of the record (written out field by field):
  -- only outcomes the point's own edition allows
  (∀ p o, σ.f p o → C17.f (stdOf p.unit) p o) ∧
  -- one placement for the whole run is possible (section 6)
  Closed σ.placement

def LiveIn (stdOf : Nat → Std) (E : EnvSpec) (σ : Choice) : Prop :=
  -- whole steps: wherever the semantics at `top` has a `Live` step, so has it at σ
  (∀ L, (∀ u < L.units.length, (L.profile u).std = stdOf u) → ∀ tr c, Reach L σ E (c, tr) →
    (∃ l c', Live L (Choice.top stdOf) E tr c l c') → ∃ l c', Live L σ E tr c l c') ∧
  -- the same for the closed semantics, from states reachable at σ by `CStep`
  CLive stdOf E σ ∧
  StartLive stdOf E σ

def Allowed (stdOf : Nat → Std) (σ : Choice) : Prop :=
  Sound stdOf σ ∧ ∀ E, LiveIn stdOf E σ
```

`Sound` is the direction principle: σ may narrow the freedom but never
add an outcome. It also asks that the placement predicate be closed
(section 6), which a run needs for one global placement. It is checked per point against that point's own unit's
edition, so a C17 unit in the link does not narrow the freedom at a C99
unit's points.

`LiveIn` makes sure σ cannot make the source stuck where the semantics
at `Choice.top` has a `Live` step. Without it an `Allowed` σ could permit nothing and hide every
behaviour. It is stated for whole steps, not field by field, because one
step can need several fields' permissions at once: with a pending store
in an operand, `order.interleave` may permit only stepping that operand
while `order.store` permits only lifting the store past the enclosing
operator, and together they permit no step.

`Live` is `Step` without the idle steps (`Step.envIdle`, `Step.asmIdle`)
and the violation steps (`Step.envBad`, `Step.asmBad`, which go to
`.envWrong`). The idle steps exist unconditionally, so counting them
would let an oracle suppress every response a contract permits (by excluding the only
address the contract allows, say) while the call idles forever; the
violation steps are left out wherever they exist. With
them left out, wherever `Choice.top` has a response to a pending
external call or an inline `asm` block, σ has some `Live` successor too,
not necessarily of the same kind (an allowed `asmTrap` where the
placement an `asmRet` needs is excluded). The environment's results still live in
`EnvSpec`: σ filters only the placement-dependent witnesses of a response
or of a violation event's valid prefix (the addresses its effects
allocate, and the constraints its reads of unrevealed or dead addresses
commit), never the contract or validity checks.

The check covers only states reachable under σ (`Reach L σ E`, from an
initial state by steps at σ). Some states cannot arise under a given
oracle and are not checked; there `Choice.top` could reveal an address
that σ cannot, and checking such a state would wrongly reject a valid
placement policy.

**Per environment.** `LiveIn` is per environment, and `Allowed` asks
for it in every environment. A placement policy keyed by link and origin
cannot see the environment, and even within one environment two runs
of one link can need different policies: if a
placement-independent `choose()` returns 0, the program casts an
unrevealed `a` to `int *` (defined only at aligned placements), and if
it returns 1, it calls an `h()` whose only permitted response covers
every remaining aligned position for `a`. No policy is live for both branches and also realises the
defined cast execution, which needs an aligned address (6.3.2.3p7). `Allowed` is what
`gcc_allowed` proves, and σ_gcc, which permits every placement, is live
everywhere. Liveness is therefore not how the widening characterises
S_std. Its characterisation is per run (section 9): a run belongs when
one sound σ permits all of its choices, and a run that ends stuck
belongs only where `Choice.top` has no `Live` step either.

The guarantee is local. Liveness keeps a next step at each state the
semantics at σ reaches. It does not keep every state reachable, or every
undefined behaviour. A fixed order drops the executions of the other
orders, and with them any undefined behaviour only those executions
reach (docs/C-SEMANTICS.md, *Known imprecisions*). Dropping them is the
safe direction for S(σ_gcc). C17's all-orders reading of 6.5p2 is
S_std's strict rule (section 9), not the run union: a run union over σ
keeps a defined run beside the conflicting one, once the widening adds
the missing
outcomes' rules (section 9).

**Startup.** `StartLive stdOf E σ` is the startup half: for each
unresolved link `L` with those editions at its own units, each `LinkEnv` and, for the
closed semantics, each list of host arguments, wherever `Choice.top`
has an initial state (`openInitA`, `closedInitA` with `ArgsMem`), σ has
one for the same link, `LinkEnv` and arguments. The first startup choice
that reads σ is the inline resolution (PR 4), then `C.StartsAt` and the
startup placement (section 6). On the image-specific start, the startup
pins (#29, done by ledger decision 49:d: `ImageStart`'s `Main.pin` adds
them on top of an `InitMem` startup memory, which asks none) are added
before that placement point, which must honour them, and before
`C.StartupOK` is judged; the ordinary start (`openInitA`, `closedInitA`)
has no pins. `CLive` is the closed semantics' step check: wherever `Choice.top` has
a `CStep` other than an idle or violation step from a state reachable
under σ by `CStep`, boot included, σ has one.

`Allowed std σ` for one edition is `Allowed (fun _ => std) σ`; editions
are compared only at a link's own units (a past-the-end index has
`Profile.base`'s), in `CLive` and `StartLive` too. A link's σ
is allowed when `Allowed (fun u => (L.profile u).std) σ`.

**C99 and C11/17 have the same freedom today.** Every `C17.f` is the
same function of `std` at both editions. The C99 citation mapping table
(docs/C-SEMANTICS.md, PR 2) gives each field's C99 clause and records
which reading the semantics takes where C99's sequencing words differ
from C11's (N1256 5.1.2.3's sequence points against "sequenced before" and indeterminate
sequencing). `C17.f .c99` may grow only where C99 provably leaves more
freedom, and σ_gcc must stay within it. Fields with no ISO C99
counterpart, such as `atomic.weakCas`, arise in a C99 unit only from
extensions the frontend's C99 dialect accepts, which keep the C11
freedom. One known difference is recorded: C99 (N1256 6.7.8p10) does not
require the padding of an implicitly initialised aggregate to be zero,
which C11/17 6.7.9p10 adds, so the zero-padding requirements of the
padding fields are C11/17's, not carried over to C99 when the relation
is widened.

**Edition-sensitive rules and contract obligations read `std` directly,
not σ.**

| Rule | C99 | C11/17 | Today |
|---|---|---|---|
| `INT_MIN % -1` (and `/`), on the modelled two's-complement target, where the quotient is not representable | undefined, by decision 70(b) (N1256 6.5.5p6 states its identity only when the quotient is representable) | undefined, 6.5.5p6 | undefined in both: no change |
| uninitialised automatic object that could have been declared `register` (6.3.2.1p2: never addressed, not declared with an initializer, no assignment before the use; 6.7.5p2: no alignment specifier) | no such clause: an `unsigned char` one has an unspecified value (N1256 6.7.8p10, 6.2.6.1p3) | undefined, 6.3.2.1p2 | for the objects `C.regLikeIn` takes as `register`-like (its scan, with the frontend's `notRegisterable` for the uses the body does not keep, over-approximates the objects C17 excludes from the `register`-like case, so the set it takes is within C17's: an assignment the body keeps, anywhere, even after the read, excludes the object (for GNU `asm`, see `c17-148`, docs/C-SEMANTICS.md), and C1 takes the case per block, so a character member of such an aggregate is in it too, `c17-146`), a copy or a discarded value is defined when no read or write in the operation needs a determinate value (a volatile source or destination does, for its event), and a use that needs a determinate value (`x + 1`) is `wrong`, in both editions (a use undefined whatever the value, such as `1 / (0 * x)`, is undefined in C99 too): more defined than C11/17, but for C99 the `wrong` uses of an `unsigned char` object are less defined than C99, the deliberate C99-only departure `c17-127` (section 9); the strict rule, `S_std`'s, is C11/17-only and reads `std` |
| loops assumed to terminate | no such clause | 6.8.5p6 | not assumed (`Profile.loops = .preserved`); a later `assumed` value reads `std` |
| `realloc(p, 0)`, as an obligation on a supplied library contract (`EnvSpec.contract` is caller-supplied and defaults to `Contract.any`) | valid nonnull `p`: implementation-defined, a null pointer or a pointer that may not be used to access an object (N1256 7.20.3p1); null `p`: `malloc(0)`; invalid `p`: undefined whatever the size (7.20.3.4p3) | the same (7.22.3p1, 7.22.3.5p3); C17 alone adds that whether the old object is deallocated when no new one is allocated is implementation-defined, which N1570 lacks; the shared `.c17` contract follows C17's text for `-std=c11` too, C17 being C11 with its defects corrected | no edition-gated rule; undefined for valid nonnull `p` only in C23, which comes with C23 |

A rule reads the edition of the unit it runs in as `(X.L.profile
u).std`. Besides the edition-gated undefined behaviour, the external-call
rules read it to select an edition-indexed contract (section 7).
Decision 70(b) also asks for edition-indexed library contracts and
`<threads.h>` refused in C99 units. Those belong to the edition PRs
(section 10, PRs 2 and 2a), not to σ.

Two dialect rulings apply to those PRs:

* **C23 modes** (ruling 31). Before PR 2 the driver accepted `-std=c2x`,
  `c23`, `gnu2x` and `gnu23`. PR 2 refuses them for C input: a C23
  program can mean something different under the C17 semantics (`int
  f()` declares no parameters, `bool` and `true` are keywords, `nullptr`
  and `constexpr` exist), and C23 is deferred (decision 70's option d).
* **C99 modes** (ruling 29). The driver accepts `c99`, `gnu99` and
  `iso9899:1999` on main and passes them to the frontend, which accepts
  them (`Driver/Args.lean`, `knownStd`; the frontend's native C99
  dialects; docs/DRIVER.md), and they stay accepted: nothing in this design depends
  on refusing them. A `-std=c99` unit gets lvcc's
  current rules with its own edition: PR 2 maps those spellings to
  `Profile.std = .c99`, and since every `C17.f` is the same at both
  editions today, only the edition-indexed contracts and the
  edition-gated rules tell them apart. That equality is of the relations
  implemented at this stage, not of ISO C99 and C17: their differences
  (the C99-only departure `c17-127`, the padding of implicitly
  initialised subobjects above) are the bridges': the padding difference
  admitted by the widened C99 relation and accounted for by the
  external C99 bridge (σ_gcc keeps zero padding), and `c17-127` the internal bridge's, fixed
  or excluded (section 9).

## 5. σ_gcc and its lemma

`C.Choice.gcc` is the record of the table's σ_gcc column:

* every free field permits all of the outcomes the rules have today;
* every fixed or partly fixed field permits exactly the outcomes lvcc's
  rules take today. They preserve lvcc's current choices; some are
  GCC's (the volatile read-modify-write order, decision 26), and others
  are lvcc's own (`strings`, since GCC may merge literals, and `inline`,
  where GCC can devirtualise a call through a pointer to the inline
  body).

```lean
theorem Choice.gcc_allowed : ∀ stdOf, Allowed stdOf Choice.gcc
```

The lemma is trusted in its statement. It covers every assignment of
editions to units, which includes every single edition. Its sound half
is by construction. For most fields its live half holds because no rule
exists yet for an outcome σ_gcc excludes, so a step at `Choice.top`
takes only outcomes σ_gcc permits. The unstable character read is the
exception (PR 4 adds its guarded rule; the earlier fix supplies only the
stable one, section 9): there the proof shows that
wherever `Choice.top` can take an unstable read, a stable successor
exists at σ_gcc. When the widening adds the other rules, liveness is
proved again with them.

**Preservation.** The refactor preserves behaviour: S(std, σ_gcc) has
exactly today's steps. PR 4 proves this against a test-module copy of
today's `Step`, `CStep`, `openInitA`, `closedInitA`, `InitMem` and
`ArgsMem`, with every helper PR 4 changes copied too. The obligation:

* the copy is checked against PR 4's base revision: a script generates
  it from the base by extraction and renaming, and the copy's remaining
  dependencies are fingerprinted against a base-revision manifest that
  includes the frozen inductives and their constructors (section 11);
* the initial states correspond in both directions: for the same link,
  `LinkEnv` and host arguments, every baseline start (each inline
  resolution, each `ArgsMem` witness) is related to a refactored start
  at σ_gcc, and conversely;
* the equivalence relates states through a projection that erases any
  bookkeeping PR 4 adds (origin keys, the unstable-read cache), and that
  bookkeeping stays out of every contract input (`Mem.sharedView` and
  `Mem.argView` for an external contract, `Mem.sharedView` for the
  top-level caller, `EnvSpec.topLevel`, `Mem.envView` for an `asm`
  block's precondition), so both
  sides present the same inputs to the same contract; it is a bisimulation on related reachable states: from
  related states, each labelled transition on either side has one with
  the same label on the other, to related states (on arbitrary states it
  fails, since today's rules accept inconsistent memories that the
  guarded rules reject);
* the existing semantics tests (`VerifiedCC/C/SemTests*.lean`) hold
  unchanged at σ_gcc.

Section 6 makes `Allowed stdOf Choice.gcc` a main statement, so a reader
sees that the choice record the theorems use is sound and live for both
editions. That is a fact about the choice record, not conformance of the
whole semantics: σ-free rules can still have extra undefined behaviour
(the named over-approximations, section 9), which the widening and its
prerequisites address.

## 6. The change to `Correctness.lean` (waits for Kim)

The semantics takes σ as an argument, `C.openLTS (L : Linked) (σ :
Choice) (E : EnvSpec)`, and so do `C.closedLTS` and `C.Step`. The
statements take σ as a parameter next to the C-level target `T` and are
instantiated at `C.Choice.gcc`. The proposed text follows, with
docstrings abbreviated where they do not change, and with a new
paragraph in the module documentation.

The new paragraph, after *Reading the refinement statement*:

```lean
/-
## The choice record

The source semantics is read at the choice record `C.Choice.gcc`
(`C.openLTS (srcOf T units) σ E` with `σ = C.Choice.gcc`;
docs/design/CHOICE-ORACLE.md): the choices lvcc makes within C17's
unspecified behaviour (3.4.4), one field per choice, each citing the
clause whose freedom it resolves. `GccChoiceStatement` states that the
record stays within that freedom for every assignment of editions to
units (`C.Allowed`, `C.Std`). The statements say nothing about the other
records; widening them to the runs of every sound record is a later
milestone (docs/design/CHOICE-ORACLE.md, section 9).
-/
```

The statements:

```lean
/-- **The choice record lvcc implements stays within C17's freedom**, for
every assignment of editions to units (`C.Allowed`). Each choice it
permits at a point is one that the point's unit's edition allows. In
every environment, from every state reachable at it, it has a
successor wherever the semantics with every implemented outcome
permitted (`C.Choice.top`) has one, counting neither idle nor
contract-violation steps (`C.Live`, and `C.CLive` for the closed
semantics, boot included); and it has an initial state
wherever `C.Choice.top` has one. That successor need not be the same
transition. Soundness covers every field's permissions; the liveness
parts cover neither C17 alternatives that have no rules yet nor the
choices elaboration commits. -/
def GccChoiceStatement : Prop := ∀ stdOf : Nat → C.Std, C.Allowed stdOf C.Choice.gcc

/-- **Theorem 2 (refinement, …), for a C-level target and a choice
record.** … The source semantics is read at the choice record `σ`
(module documentation, *The choice record*); the main theorem is about
`Target.x86_64_linux` and `C.Choice.gcc` (`RefinesStatement`). -/
def RefinesAt (T : Target) (σ : C.Choice) (compile : Compiler) : Prop :=
  ∀ (E : C.EnvSpec) (units : List (Opts × Ast.Program)) (bases : List (List Nat)) (foreign : List Link.Component)
    (envRet : Label) (L : Link.Linked) (st : Link.Linked.Stack) (s₀ : MachineState),
    LinkedFrom compile units bases foreign envRet L → (srcOf T units).WF → Open.LinkLoaded L st (ifaceOf T units) s₀ →
    (∀ x, Open.footprint L st (ifaceOf T units) x → E.imageArea x) →
    ∃ c₀, ImageStart T σ units L s₀ c₀ ∧
      Refines (Open.lts (Open.image L st (ifaceOf T units))) (Open.init s₀) (C.openLTS (srcOf T units) σ E) c₀

/-- **Theorem 2, its statement for x86-64 Linux**: `RefinesAt` at the
C-level target of the x86-64 instance and the choice record lvcc
implements. -/
def RefinesStatement (compile : Compiler) : Prop := RefinesAt Target.x86_64_linux C.Choice.gcc compile

/-- **Theorem 2' (no unexpected stuck states), its statement.** … The
source semantics is read at `C.Choice.gcc`. -/
def NoStuckStatement (compile : Compiler) : Prop :=
  ∀ (E : C.EnvSpec) (units : List (Opts × Ast.Program)) (bases : List (List Nat)) (foreign : List Link.Component)
    (envRet : Label) (L : Link.Linked) (st : Link.Linked.Stack) (s₀ : MachineState),
    LinkedFrom compile units bases foreign envRet L → (srcOf Target.x86_64_linux units).WF →
    Open.LinkLoaded L st (ifaceOf Target.x86_64_linux units) s₀ →
    (∀ x, Open.footprint L st (ifaceOf Target.x86_64_linux units) x → E.imageArea x) →
    (∀ u ∈ units, Intake u.2) →
    ∃ c₀, ImageStart Target.x86_64_linux C.Choice.gcc units L s₀ c₀ ∧
      ∀ bt, Behaves (Open.lts (Open.image L st (ifaceOf Target.x86_64_linux units))) (Open.init s₀) bt →
        ∃ bs, Behaves (C.openLTS (srcOf Target.x86_64_linux units) C.Choice.gcc E) c₀ bs ∧ bt.Improves bs ∧
          ∀ tr, bs ≠ .stuck tr

/-- **The safe-program corollary, for a C-level target and a choice
record.** … Safety is of the source read at `σ`, as is the behaviour
it yields. -/
def SafeAt (T : Target) (σ : C.Choice) (compile : Compiler) : Prop :=
  ∀ (E : C.EnvSpec) (units : List (Opts × Ast.Program)) (bases : List (List Nat)) (foreign : List Link.Component)
    (envRet : Label) (L : Link.Linked) (st : Link.Linked.Stack) (s₀ : MachineState),
    LinkedFrom compile units bases foreign envRet L → (srcOf T units).WF → Open.LinkLoaded L st (ifaceOf T units) s₀ →
    (∀ x, Open.footprint L st (ifaceOf T units) x → E.imageArea x) →
    (∀ c₀, ImageStart T σ units L s₀ c₀ → Safe (C.openLTS (srcOf T units) σ E) c₀) →
    ∃ c₀, ImageStart T σ units L s₀ c₀ ∧
      ∀ bt, Behaves (Open.lts (Open.image L st (ifaceOf T units))) (Open.init s₀) bt →
        ∃ bs, Behaves (C.openLTS (srcOf T units) σ E) c₀ bs ∧
          (bt = bs ∨ (∃ tr, bs = .envBad tr ∧ bt.HasPrefix tr) ∨ ∃ tr, bt = .fault tr ∧ bs.HasPrefix tr)

/-- **The safe-program corollary, its statement for x86-64 Linux**:
`SafeAt` at `Target.x86_64_linux` and `C.Choice.gcc`. -/
def SafeStatement (compile : Compiler) : Prop := SafeAt Target.x86_64_linux C.Choice.gcc compile
```

`ImageStart` takes σ and checks it on its own memory witness, the one it
matches against the image, in both branches:

```lean
def ImageStart (T : Target) (σ : C.Choice) (units : List (Opts × Ast.Program)) (L : Link.Linked)
    (s₀ : MachineState) (c : C.State × List C.Event) : Prop :=
  (srcOf T units).WF ∧ c.2 = [] ∧ ∃ m, C.InitMem (srcOf T units) m ∧ C.StartsAt (srcOf T units) σ m ∧
    ImageMem T units L s₀ m ∧
    ((C.StartupOK (srcOf T units) σ m ∧ c.1 = .wait [] m) ∨ (C.StartupUB (srcOf T units) σ m ∧ c.1 = .wrong))
```

The other definitions:

* `srcOf` is unchanged. Its profile now carries `std` through
  `Opts.profile`, and its docstring names it.
* `C.StartsAt S σ m` (new, in `VerifiedCCSpec/C/Step.lean`): σ permits
  the startup choices that the memory `m` of the linked program `S`
  embodies (its static padding, the startup instances of `strings`), and
  `m` has a placement σ permits for that link that is consistent with
  its recorded constraints, revealed addresses included, without pinning
  unrevealed statics. Runtime instances of a field (an automatic const
  compound literal's sharing, say) are checked by the rules that select
  them.
* `C.StartupOK S σ m` is today's `StartupOK` with σ read only through
  placements, antitonically (section 2): it negates a
  static-initialiser UB search (`StaticExprUB`) whose placement-dependent
  witnesses, along the whole `RedStar` prefix and at the terminal step,
  range over mutually compatible placements σ permits (`static char a[8]; static int *p = (int *)a;` is undefined, 6.3.2.3p7,
  only at a misaligned such placement), and that ordinary outcome
  guards never enter, so ordinary guards cannot turn a memory whose initialiser is
  undefined (`static int b[2]; static int *q = (b + 3) - 2;`, 6.5.6p8)
  into a defined start by refusing the steps that reach it.
* `C.StartupUB S σ m` (new) is the positive undefined branch: either the
  flattened-address check fails (`¬ InitAddrsOK`, σ-free, as in
  `static_addr_out_of_bounds_ub`), or there is a `StaticExprUB` witness
  whose selections along its `RedStar` prefix and at its terminal step σ
  permits. A memory with an undefined initialiser
  but no permitted witness has neither branch: it is no start (an
  unavailable choice, not undefined behaviour). The same pair replaces
  the startup check in `openInit` and in closed boot.
* `ImageMem` is unchanged. `C.InitMem` takes no σ: with placement
  pinning it takes the pins as constraints, and σ consumes them at the
  placement point (section 9); the startup fields (`strings`, `padding.static`,
  `placement`'s startup constraints) are consulted, for admitting the
  initial memory, only by `C.StartsAt` until then; the retained-initialiser
  search (`C.StartupOK`, `C.StartupUB`) and closed boot's `ArgsMem`
  witness keep their own placement checks.
* `TotalStatement`, `TotalIntakeStatement` and `TotalWTStatement` keep
  their text, but their linking conjunct uses `Linked.WF`, so the
  zero-padding check below narrows what they guarantee too; PR 4's
  statement review and dependency goldens include that.

Lemmas PR 4 proves about them: at σ_gcc, `C.StartupOK` is today's
predicate, `C.StartupUB` is its negation, and `C.StartsAt` holds of
every startup memory of a well-formed link. That last needs an
initialiser invariant: `InitMem` takes an object's bytes from the
frontend's flattened initialiser, and `Linked.WF.initOK` checks only
that they cover the object, so PR 4 adds the check that the padding
C17 requires to be zero (6.7.9p10, p19, p21) is zero in the flattened
data. That check narrows the domain of preservation and of the
statements (whose premises include `(srcOf T units).WF`) to links whose
flattened data meets it, a change Kim reviews with the statement text.
The pinned frontend zero-fills every padding byte, so the GCC
instances lose nothing for the links it produces.

**Placement.** The design of the `placement` field:

* `σ.placement` is one predicate on whole assignments of addresses to
  origins, fixed for the run; `Closed` is a property of that predicate.
  Its legality for a run (consistency with that execution's block sizes
  and lifetimes, so `char a[n]` with `n == 1` and with `n == 2` differ) is
  checked by each guard against its witness memory.
  Its point is the link (with the startup pins #29 added, `Main.pins`,
  section 9),
  not the set of blocks present, and its outcome places every block
  origin the link can allocate (the static object or literal a block
  holds, or the allocation's site, activation path and occurrence
  count). Block identifiers are local to a run, so a policy is keyed by
  origin, not by identifier. Since the predicate is fixed and a run's
  recorded constraints only grow, the set of permitted consistent
  placements only shrinks along a run, so a fact that a successful
  placement-quantified check relied on (a cast's alignment) stays true
  later.
* Every rule that selects a placement-dependent witness carries a guard
  that σ permits a placement consistent with it and with the memory's
  recorded constraints: comparisons, reveals and integer conversions,
  allocations, environment effects and reads, and every rule that
  selects such a witness and then discards it on the way to `.wrong`, a
  terminal state or a violation. The guard sits on the positive
  transition; the negated checks (`Step.callUB`, `Step.blockUB`, the
  jump checks, `Mem.EnvBadOps.allocBad`) stay σ-free, so an excluded
  placement makes a transition unavailable, never undefined or a
  violation. The inventory of such rules is PR 4's (section 11).
* One placement for the whole run. `Sound` requires the predicate to be
  closed: a placement is permitted if each of its restrictions to
  finitely many blocks extends to a permitted placement. Every origin's
  address, allocated in the run or not, lies in the target's finite
  address space, so by König's lemma a closed predicate that permits a
  placement for each finite prefix of a run permits one for the whole
  run (6.2.4p2). Without closedness, a policy "some occurrence of this
  allocation site is at address A" fails for a site that allocates for
  ever, freeing each block before the next, in a run that reveals every
  occurrence at address B: each prefix has a witness (a later occurrence
  at A) and the whole run has none. σ_gcc
  permits every placement, so it is closed, and S_std's characterisation
  (section 9) has closedness too. How the prefix witnesses arise is PR
  4's (section 11).

`scripts/main-statements.txt` gains `VerifiedCCSpec.Correctness
VerifiedCC.Main.GccChoiceStatement`, proved by `theorem gcc_choice :
GccChoiceStatement` in `Main/Theorems.lean` and listed in
`scripts/main-proved.txt`. `scripts/check-axioms.sh` learns that this
statement takes no compiler (section 11).

The statement dependencies change in the expected way. Each refinement
statement gains `C.Choice`, `C.Choice.gcc` and the σ argument of
`C.openLTS`, and `GccChoiceStatement` brings `C.Allowed`, `C.Std` and the
`C17.*` freedoms into the trusted base.

## 7. One semantics, one interpreter, one progress proof

Decision 72(b) says: "There is still one set of rules, one interpreter
and one progress proof."

* **One set of rules** (until the widening, whose S_std is a separate
  trusted definition by decision 72(d), section 9). σ is an argument of
  the existing rules, read only where section 2 says. The rule set is
  shared: no rule is duplicated per field, distinct outcomes may have
  distinct rules (the stable and unstable reads of section 9), and there is no separate "lvcc
  semantics" beside a "C17 semantics". `Std` is read by the
  edition-gated UB rules and by the external-call rules: with
  edition-indexed library contracts (PR 2), every reader of a contract's
  library clauses selects the contract by the calling unit's edition,
  and a response keeps the pending call's selection. The definition
  metadata (`Contract.type`, `Mem.extDefs`) stays symbol-wide, shared by
  both editions.
* **One interpreter.** The reference interpreter is the frontend's
  `LeanCFrontend.Interp` (PLAN.md). This repository has no executable C
  semantics, and the refactor adds none. The interpreter's planned
  soundness result is stated against the semantics as "permitted by some
  sound σ", and needs the interpreter to agree with the relational rules
  as well as with the choice record (the documented discrepancies, such
  as the union-member conflict, docs/C-SEMANTICS.md, stay outside it):
  * if the interpreter's run replays at σ_gcc, with every relational
    premise evaluated there (its choices permitted by σ_gcc, and the
    universal placement checks such as `Mem.Aligned` holding over every
    placement σ_gcc permits, not only the one the interpreter chose), the
    result holds at σ_gcc; an order σ_gcc permits is not enough, since an interpreter
    that merges `"x"` literals still disagrees with σ_gcc (6.4.5p7);
  * otherwise its witness is one sound oracle that permits every choice
    of the run, not a pointwise permitted trace (section 9). Its rules come with section 9.
* **One progress proof.** `C.progress_units` is proved once, at σ_gcc,
  by the existing proof with σ threaded through. The claim keeps its
  domain: the open semantics (`C.openLTS`) from an open startup state
  `(.wait [] m₀, [])` with `InitMem` (with `C.StartsAt` at σ), `L.target
  = Target.x86_64_linux`, each unit `Typed` and `Scoped`; a closed-semantics
  claim would also need the hosted `main` and boot hypotheses. A
  σ-generic proof is the milestone's (section 9); PR 4 proves its parts
  at σ_gcc and `Choice.top`, which keeps one proof (its structure,
  section 11).

**No proof may rely on determinism** (decision 72(a)). No simulation
proof may use the uniqueness of a σ-consulting transition at σ_gcc to
justify a match or to drop a case. Positive facts about σ_gcc's outcomes
(that it permits the stored value, that it rejects every reread) are
allowed, and the guard proofs need them, even though together they
imply uniqueness at that point. Lemmas about functions the semantics
computes are unaffected, such as `resolve_det` and `ptrAdd_det`.

## 8. The direction principle (PLAN.md note)

This PR adds a dated note to PLAN.md, *The source semantics*, under
*Nondeterminism*:

> Direction principle (decision 72, 2026-12-17): `Allowed` must match
> C17; σ_gcc must satisfy `Allowed`; no proof may rely on determinism
> (docs/design/CHOICE-ORACLE.md).

## 9. Later work: the widening milestone (unnumbered)

This section is a design target for the widening milestone, not an
obligation of this PR or of PRs 2–4. Its characterisation of S_std, the
bridge and the prerequisites are settled by that milestone; where they
bear on PR 3, PR 4 or the proposed `Correctness.lean` text, those PRs'
obligations (sections 5, 6 and 10) govern. Decision 72(d) and (e)
schedule two pieces of work after the refactor, alongside the external
C99 bridge.

**Widening (decision 72(d), option c).** The statements' source becomes
S_std, C17's behaviour set for the unit's edition within the modelled
domain: single-threaded programs in a hosted environment, as today:
the primary theorem still covers open links, a library with no `main`
included, and 5.1.2.2.1's `main` requirement applies at closed boot (an announced `.threadStart`
event is an environment violation today, `VerifiedCCSpec/C/Env.lean`,
and a contract that lets thread creation succeed unannounced is outside
the domain) and the constructs the semantics covers, with the theorem
premises and the bridge stated on that domain. S_std is relative to the
supplied environment `E`; it is C17's behaviour set only for programs in
the ISO subset (extensions such as `asm` and GNU builtins keep their
dialect and contract meaning, `AsmContract`, and the bridge covers them
too) and only when `E`'s library contracts conform to C17 (under `Contract.any`, `getchar()` may
return `INT_MAX`, which 7.21.7.1 excludes, and no σ removes it). For
each `E`, S_std consists of:

* the behaviours of the runs of S(std, σ, E), each run taken at one σ
  with `Sound stdOf σ` that permits all of its choices; a run that ends
  stuck counts only where `Choice.top` has no `Live` step from its final
  state either, so that a restrictive σ adds no stuck behaviour
  (liveness is not used: in section 4's `choose()` example no live σ
  realises the defined cast execution);
* runs that idle for ever at a pending call (`Step.envIdle`,
  `Step.asmIdle`) are kept as today: where the contract forbids
  divergence (`Contract.diverge` false for a call, as for `_Exit`,
  7.22.4.5p2, or `AsmContract.diverge` false for an `asm` block), such a
  run is the environment's violation of the infinite execution, modelled
  as a silent divergence, which a target matches only by diverging
  silently after the same trace or by faulting after a prefix of it
  (`Beh.Improves`; `Step.envIdle`'s documentation). A conforming environment
  never takes it, so it adds no C17 behaviour. The C17-equivalence claim
  is over the runs in which the environment keeps its contracts, finite
  and infinite: no `.envBad` violation (a conforming `getchar` contract
  still admits a run in which the environment answers `INT_MAX` and the
  run ends in `.envWrong`), and every pending call eventually returns or
  terminates where its contract requires (`Contract.diverge` false),
  whether the environment idles or keeps responding with `.envStep`. Both kinds stay
  in the refinement relation; the bridge relates S_lvcc and S_std on the same runs,
  with the same treatment on both sides;
* the C17 undefined behaviour that lvcc defines, made undefined again
  (section 2), replacing, not joining, the continuation at its first
  strict UB point: a run that reaches one goes `wrong` there and has no
  defined continuation in S_std. Among these is 6.5p2's all-orders rule:
  an evaluation is undefined at the point where some allowable ordering
  of its unsequenced operands reaches a conflict, even if this run's
  ordering does not (with `p` pointing to `b` and `set()` setting `p` to
  `&a` and returning it, `(*p)++ + *set()`).

docs/C-SEMANTICS.md's *More defined than C17* table is the inventory of
the strict undefined behaviour; the widening sorts its entries into choice
restrictions, strict undefined behaviour and restrictions of the
supported domain. One example of strict undefined behaviour: the
misaligned round trip through `void *` that lvcc defines (`c17-4`) is
undefined in S_std in both editions, since 6.3.2.3p7 covers the
conversion from `void *` (N1256 6.3.2.3p7 names incomplete types
explicitly; ruling 26). Some strict rules need information the frontend drops
(for example `va_start`'s second operand, `c17-52`, and `[static n]`
bounds), and some outcomes need finer memory state than today's bytes
(per-bit determinacy for bit-fields, #280). Those are widening
prerequisites.

S_std is specified on its own, as a separate trusted definition
(decision 72(d), option c). It uses neither the rules of S(std, σ) nor
`Allowed`, so the implementation rules leave the theorems' statement
dependencies (docs/TRUST.md). The characterisation above is a design
target, not a theorem. The milestone proves one bridge theorem: S_lvcc =
S(std, σ_gcc) refines S_std. The main statements are then stated end to
end against S_std; the bridge is used in their proofs and is not a main
statement, and `GccChoiceStatement` stops being one. Startup has the
same issue (`ImageStart` reaches the implementation's `Red` through
`StartupOK`), so the widened statements get an independent startup
predicate for S_std, and the bridge relates initial states as well as
steps. The milestone:

* adds the rules for the outcomes σ_gcc excludes (the **fixed** and
  **partly fixed** rows of section 3), so that the rules implement every
  admissible outcome; completeness concerns the per-run set above, not
  every sound σ (one that refuses both inline bodies is sound and has no
  start);
* proves progress for every σ live in the environment (section 7);
* restates the theorems against S_std. Their proofs factor through
  S_lvcc ⊑ S_std, with no rewrite of the simulation proofs.

**Extra behaviours are widening prerequisites.** Where the semantics
allows an outcome C17 excludes, adding σ outcomes does not remove it.
The widening therefore starts by reviewing docs/C-SEMANTICS.md's *Known
imprecisions*, *Less defined than C17* and *Restrictions of the supported
domain*. Each extra behaviour is fixed first, or the construct is left
out of the widening's domain explicitly. The known ones are VLA pointer
updates lowered to plain assignments (met by lean-c-frontend 2ea5ed2 and
#294), initialiser stores in layout order (resolved: lean-c-frontend
63fa194, #166, puts the explicit stores in list order; the implicit
zero steps' placement, `c17-57`, remains a choice to widen),
aggregate pre-zeroing of explicitly initialised members (`Step.initAgg`),
the ended `va_list`'s `.undef` bytes, and a compound literal's
zero-step footprint. Compound literals and backward jumps over
initialisers are outside the slice, so the compiler is unaffected by
these today.

**Pinned placements (decision 72(e), issue #29).** Done by ledger
decision 49:d. `ImageStart`'s initial memory records `pins` for every
static object whose label the link places (`Main.pin`): `C.InitMem`
still asks no recorded comparisons, and the pins are added on top of a
startup memory, so every placement of the initial memory puts each such
block, revealed or not, where the image has it, and `C.StartupOK` is
decided in that memory. Before it, `ImageStart` fixed the addresses of
the revealed blocks only.

What is left is the oracle's: the placement point takes the pins, which
the image-specific start supplies, and σ_gcc permits exactly the
placements that honour the pins it is given. The pins are
image-specific: two images of the same units at different bases have
the same `srcOf T units` and different `pins T units L`, so a policy
keyed only by link and origin could not pick both images' addresses.
Placement is unspecified (6.2.4p2), so both the pinned and the unpinned
outcome are within C17's freedom.

**The over-approximations named in decision 72(d)** each get their own
PR, before or alongside the milestone. Each is a place where the
semantics has more undefined behaviour or more outcomes than the bound
it should meet:

* internal statics not pinned (#29, above; done by ledger decision
  49:d): they had more placements than the loaded image has, not more
  than C17 allows (6.2.4p2), so #29 removed no C17 outcome from S_std;
* `rmw_builtin_outcomes`, which exceeds the GNU builtin's callee-like
  contract (it adopts C17's RMW sequencing, 6.5.2.4p2, 6.5.16.2p3; ISO
  C17 does not specify the builtin), and the spurious distinct-member
  conflict UB, which exceeds C17;
* indeterminate `unsigned char` arithmetic being undefined, which
  exceeds C17 too (the indeterminate-read fix's C1 removes it for a
  character read of a byte stored as `.undef` in a block whose `regLike`
  is false; it stays for a `register`-like block's byte that is still
  `.undef`, through any member's lvalue, `c17-146`; a byte holding a dead pointer's
  fragment reads as its address byte since C2a, and C2b covers the
  snapshot and shared-view observations of it).

The C99-only departure (`c17-127`: in C99 units, the uses that need a
determinate value of an uninitialised `unsigned char` object in the
`register`-like case, `C.regLikeIn`: never addressed, assigned or
declared with an initialiser, and declared with no alignment, `_Alignas`
or GNU `aligned`; uses which C99 leaves defined) is not among them: the indeterminate-read fix keeps it,
and the widening decides it, by an lvcc-side C99 rule or an explicit
exclusion. An exclusion is carried through the premises of the internal
bridge `S_lvcc ⊑ S_std` and of the widened statements as well as the
external C99 bridge, since `Beh.Improves` cannot match lvcc's `.ub` to
a defined C99 behaviour.

**The indeterminate-read fix** (the last of these; its C1 and C2 come
before PR 3, and C3 need not, by the coordinator's ruling of 20 December
in section 9's dated note; rulings
15, 17, 17′, 19, 22, 23, 27). Its scope:

* the bytes that 6.2.6.1p6 and p7 make unspecified (padding, and a
  union's other-member bytes after a member store) yield byte-wise
  unspecified values for a read of any type, chosen once and then kept;
* a character read of an indeterminate byte (`.undef`: never written,
  or since made so by a copy, `va_end`, an `asm` block's write-only memory output (`"=m"`) that no memory input or read-write memory output of the block covers (`asmKill`) or a
  declaration reached again, `Step.initIndet`) yields an
  unspecified value (`indet.charRead`), except in the 6.3.2.1p2 case
  as C1 takes it (`C.regLikeIn`, a static over-approximation of the
  objects C17 excludes, with the frontend's `notRegisterable` for the
  uses the body does not keep (for GNU `asm`, see `c17-148`), and the per-block reading of
  `c17-146`, which takes a character member of such an aggregate as in
  the case too; the strict rule, `S_std`'s, is
  C17's own condition), whose copy
  and discarded value stay defined when no read or write in the
  operation needs a determinate value (a volatile source or destination
  does) and a use that needs a determinate value goes `wrong`; σ_gcc chooses it at the first
  read and keeps it, while C17's relation also allows repeated reads to
  differ (DR 260, DR 451). The stages: this fix adds only the stable
  rule, with outcome-specific success and undefined-behaviour
  transitions (a fused step's arithmetic judged at the byte it read, its
  read event first, as section 2's fused steps), the baseline PR 4's equivalence compares against; PR 3's
  `C17.indet.charRead` lists the unstable alternative; PR 4 adds the
  unstable rule behind its σ guard, which σ_gcc does not pass; no definedness test reads σ's
  permission for the value, though ordinary checks read the values
  permitted choices produce;
* a decode through `Mem.intBytes` of a pointer-fragment byte, live or
  dead, yields that
  byte of the pointer's address under the run's placement, stable across
  the lifetime boundary, for every such decode: a character read, a
  `_Bool` read (whose 0-or-1 check `Decode.bool` then applies to the
  resolved byte; `SemTestsLostFrag.bool_dead`), a wider integer load
  (`wide_dead`) and a floating one (`Decode.flt`, `Decode.cplx`;
  `float_dead`; floating objects and loads are in the compiler's default
  intake since #692 S3b, reachable from source through a
  structure's floating member; `double_dead`) (part C2 of the fix; part C1, #532, is the
  stored indeterminate bytes above; C2 addresses the byte criterion of
  docs/C-SEMANTICS.md's `c17-143`, #514, a detached copy's byte lost
  when its pointee dies, and
`c17-144`, a pointer object's own byte read once its pointee is dead
and a `__builtin_memcpy` copy of it made then. A pointer object whose
bytes are not one pointer's fragments, as `p = a + 1` whose equal high
byte was copied in from a pointer to a local that has since died, is
not decoded whole (`Mem.Decode.ptrWhole`): since C2 gives the dead
fragment its byte, the reload is rebuilt from the candidates
(`Mem.Decode.ptrInts`). Preserving the value of the
pointer it still represents, its provenance included, is a separate
completion condition of #514. C2 must
  give the same byte on the environment-boundary paths as well as the
  character and wider integer loads, with one byte-agreement rule for the normal, the
  violation and the resource-failure paths that complete exposure
  (`EnvPlaceFail.readExpose`, the resource failure that fires when
  exposure has no witness, checks the response separately, before
  exposure, with `Mem.ByteMayRead`, whose placement omits the
  lifetime-overlap disjointness `DeadAddr` asks): `Mem.ReadOK`'s
  agreement check after `ExposeFrags` (VerifiedCCSpec/C/Mem.lean; its
  callers in Env.lean), whose `intByte = some` disjunct constrains a
  resolved dead fragment's byte (`bnd_read_only`) and whose
  `intByte = none` disjunct admits any byte for one that stays
  unresolved, such as `.undef`,
  `Mem.AsmOps.read` and `Mem.AsmBadOps.read` (VerifiedCCSpec/C/Asm.lean;
  the latter before `Step.asmBad` classifies a response),
  `EnvPlaceFail.readClosure` (Env.lean), and `Mem.SnapOK` at a return
  (VerifiedCCSpec/C/Mem.lean), used by `Step.retOut`
  (VerifiedCCSpec/C/Step.lean);
  `SemTestsLostFrag.bnd_read_only` pins `ReadOK`); for a live pointee that is the result on the
  character load and on the boundary reads that expose the pointee
  (`Mem.SnapOK` exposes nothing, so a snapshot may carry a byte no
  placement gives, #554), and a
  dead block's address legitimises nothing about the dead block (ruling
  17′); the widening also admits unstable bytes for the original pointer
  object after the object it points to or just past dies (ruling 27),
  and for a copy of such a byte made after that death (DR 451, as the
  `indet.charRead` row reads it);
  C2 also resolves a dead fragment's byte before PR 4's partial
  bit-field write fills its untouched bits (unreachable today: the
  intake refuses bit-field accesses);
  C2 makes a post-death copy's byte stable, which is more defined than
  DR 451; C2a extends `c17-145` and its row with it (a byte fixed by
  the placement, not chosen at the first C read); C2 also covers the direct `Mem.intBytes` consumers outside
  `Mem.Decode`'s integer cases (`Mem.BFRead`, and the non-whole pointer
  decodes `Decode.ptrInts` and `ptrIndet`; `wholePtr` takes no byte
  values), and a partly indeterminate result (`mixed`, through
  `Mem.intAByte`) keeps the resolved byte;
* in `S_std`, indeterminacy propagates through assignment and arithmetic
  (DR 451: `a[0] = a[0]`, `a[0] += 0`);
* non-character reads of never-written objects are out of scope
  (section 11).

With the fix, σ_gcc's "kept" outcome for `padding.member` and
`padding.memberEnclosing` reads as an unspecified value, which C17
allows. PR 3's sound-half proof for σ_gcc needs it.

> Note (2026-12-20, coordinator ruling of 20 December, made in C2's PR):
> the sentence above is retired, and PR 3 does not wait on C3. Section
> 3's C17 column already permits the kept bytes: for `padding.member`,
> "or keep theirs, fragments included", and for
> `padding.memberEnclosing`, a member store "may" change the padding,
> so it may also leave it. A kept `.undef` padding byte, observed
> through an `unsigned char` view of the representation (6.2.6.1p4),
> has no trap representation (6.2.6.1p3, p5), so it is an unspecified
> value at byte level, and
> σ_gcc's "unchanged" outcome lies within `C17.padding.member` and
> `C17.padding.memberEnclosing` by definition: the sound half follows
> from the definitions. What stays less defined than C17 is not the
> choice but the scalar reads. A non-volatile non-character scalar
> lvalue conversion of bytes that include such a `.undef` byte (a
> member read through another type, or a union member that overlaps
> the padding) steps, but gives an indeterminate
> result (for a multi-byte integer `Mem.Decode.indet`'s `mixed`; for a
> pointer `Decode.ptrIndet` or `Decode.fnIndet`; for a one-byte `_Bool`,
> `.undef`), which can be copied (an assignment stores it, `encode`)
> or discarded (6.3.2.2, `Conv.toVoid`) but not used
> where an operation needs its value (arithmetic, a comparison, a
> conversion, a truth test), where the model goes `wrong`; a volatile
> load, whose event needs a determinate value (`VolAbi`), is undefined
> (`Step.volUB`; for a complex object, `RedUB.volCplxLoad`). C17 makes the padding bytes
> unspecified (6.2.6.1p6, p7), so it defines the value whenever the
> representation read is a value of the load's type (one that is not,
> such as a `_Bool` byte other than 0 or 1, is undefined in C17 too,
> 6.2.6.1p5): those uses of the result, and the volatile load, are the
> known less-defined case tracked by #574 and fixed by C3 (section
> 10's note). A whole structure or union load is not among them: it
> gives `Val.agg` with the original bytes, `.undef` padding included,
> and a later aggregate store or ABI conversion handles the padding
> through `PadStore` (6.2.6.1p6).

The direction principle makes each of these a bug to fix, not a choice
to keep.

## 10. The PR sequence

Each PR's obligations are listed; the test kinds named are illustrative,
and each PR chooses its fixtures, reviewed there.

1. **This design PR.** This document, the PLAN.md note (section 8) and
   two docs/SOURCES.md rows (WG14 N1256; DR 260 and DR 451), and the
   `c17-127` entry and its *Less defined* row in docs/C-SEMANTICS.md. No
   code.
2. **TRUSTED: the edition** (decision 70(b)). Obligations:
   * `C.Std` and `Profile.std`; the driver maps `c99`, `gnu99` and
     `iso9899:1999` to `.c99`, and `c11`, `gnu11`, `c17`, `gnu17`, `c18`,
     `gnu18` and the ISO forms to `.c17`, with no `-std` giving the
     frontend's GNU17 default;
   * the C23 modes refused for C input on every path that reads a
     dialect (compilation, the separate-link replay, `-E`, `-M` and `-MM`,
     dialects forwarded through `-Wp,` or `-Xpreprocessor`), with
     assembler-with-cpp a host passthrough; the tests that ran C23 on C
     input kept at the helper level, rewritten in GNU17 (issue #62's
     regression among them) or deferred to C23; docs/DRIVER.md and the
     driver's stale dialect texts updated;
   * the edition threaded wherever a profile is built: compilation, the
     separate-link replay, the standalone image check, and
     `C.progress_units`, generalised to the units' own profiles so that
     `compile_no_stuck` holds for mixed-edition links;
   * edition-indexed library contracts, read by every contract reader;
   * the C99 citation mapping table in docs/C-SEMANTICS.md;
   * the statement-dependency goldens regenerated (`Profile.mk`), under
     the existing review gate; the statements' text is unchanged.

   Test kinds: profile inspection per spelling, driver refusal
   diagnostics, and mixed-edition semantic tests with distinguishable
   contracts.
2a. **`<threads.h>` in C99 units** (decision 70(b)). The refusal, tested
   under `-std=c99` and `-std=gnu99` on a host that provides the header.
3. **TRUSTED: the choice record.** `C.Choice` with the fields of section
   3, the `C17.*` freedoms, `C.Choice.gcc`, and `C.Allowed.Sound` with its
   proof for σ_gcc. No rule reads σ yet, and the statements are
   unchanged. Test kinds: direct relation properties (σ_gcc permits its
   outcome and rejects the alternatives it excludes; `C17.f` permits
   those alternatives and rejects the outcomes C17 itself excludes; a relation
   characterisation or exhaustive finite check where a claim is
   universal). These are the mutation targets of the new definitions.
4. **TRUSTED: the semantics at σ** (waits for Kim). Obligations:
   * σ threaded through `Ctx`, `Step`, `C.openLTS` and `C.closedLTS`, each
     choosing rule (at the retained choice points, section 3) given its
     `σ.f p o` premise and each
     placement-dependent witness its guard (section 6), the startup
     predicates included;
   * every proof updated at σ_gcc, `C.progress_units` included;
   * the guarded unstable never-written character-read rule (section 9)
     and its case of the `Choice.top` liveness proof (section 5);
   * `Live`, `LiveIn`, `StartLive` and `C.Allowed`, with `gcc_allowed`;
   * the antitonicity lemma for each placement-quantified test, and its
     equality with today's test at σ_gcc;
   * the preservation bisimulation of section 5;
   * the change to `Correctness.lean` in section 6, `GccChoiceStatement`,
     the goldens and the trusted-base documentation.

   Test kinds: transition tests under restricted test oracles (orders,
   placements, compare-exchange, NaN encodings) beside the unchanged
   σ_gcc tests, and direct tests that `Allowed` rejects a field-sound
   oracle with no startup and an oracle that is sound field by field but
   not live for whole steps.
5. **The over-approximation fixes** (section 9), one PR each, except
   #29, which was item 6 (done); the
   indeterminate-read fix's C1 and C2 come before PR 3 (C3 need not:
   section 9's dated note of 20 December).

   > Note (2026-12-18, the split of the indeterminate-read fix, #267):
   > it lands in three PRs. **C1**, the character read of an indeterminate (`.undef`) byte
   > (`Mem.LoadChar`: picked once and kept outside the 6.3.2.1p2 case,
   > `Block.regLike`; `RedUB.picked`, judged at the redex's own
   > character read). C1 takes the 6.3.2.1p2 case per block, so a
   > character member of a `register`-like structure or union whose byte is
   > still `.undef` (not zeroed by `Step.initAgg`) reads as `.undef`, and,
   > if volatile, its read goes `wrong` for its event (`c17-146`, less defined than C17, kept out by
   > `slice.init`); a distinction between a whole-object and a member
   > read in `Mem.LoadChar` (the lvalue's designated object) would lift
   > it. **C2**, a dead pointer object's bytes read as
   > characters, the matching byte of its address under the run's
   > placement; it starts after #494 merges, which changes `Mem.norm`.
   > **C3**, the 6.2.6.1p6, p7 bytes (padding, a union's other-member
   > bytes) read at any type; it starts after the 6.2.6.1p7 union
   > learning PR (B), whose member identity it needs for writes through
   > converted pointers. PR 3's choice record (D) depends on C1 and C2, and its
   > `indet.charRead` and padding fields are laid out so that C3's picks
   > extend them without a change of format.

   > Note (2026-12-20, C2's split; sketch, the definitions it names are normative): C2 lands in two PRs. **C2a** gives a
   > dead block's fragment the byte of its address (`Mem.fragAddr`,
   > `Mem.intByte`) and, at every access that exposes a byte's fragments
   > (`ExposeFrags.fragDead`) or only reveals them (`RevealFrags.fragDead`,
   > for the non-whole pointer decodes), reveals an address for a dead
   > block that died with none (`Mem.RevealDead`, at an address some
   > placement of the memory gives it, `Mem.DeadAddr`;
   > `Mem.RevealMore.dead` counts it among the refinements of the
   > placement, and an `asm` block's entry fixes every block's,
   > `Mem.AllPlaced`): the loads at every width, `Mem.BFRead`, a partial
   > bit-field store's kept bits (`Mem.BFWrite`), the non-whole pointer
   > decodes (revealing without exposing), and the boundary reads `Mem.ReadOK`,
   > `Mem.AsmOps.read`, `Mem.AsmBadOps.read`, `EnvPlaceFail.readClosure`
   > and `ToAbi.agg`'s `AbiBytes` (#555). **C2b** covers the readers
   > that reveal nothing: `Mem.SnapOK` and the shared view
   > (`SharedView.byte`), whose byte for a fragment of a dead block that
   > still has no recorded address when they look stays unconstrained
   > (the snapshot maps it to any value) or masked until then, and the
   > aggregate argument's view (`ArgView.agg`, `byteView`, through
   > `ptrView`), which gives a dead block's fragment no address even when
   > one is recorded (docs/C-SEMANTICS.md, `c17-143`, `c17-144`).
   > PR 3 merges after C2b.
6. **The planned milestone** (section 9): placement pinning (#29, a
   statement change, done by ledger decision 49:d: `ImageStart`'s
   `Main.pins`), then the widening.

## 11. Open for implementing PRs

Field and plumbing decisions:

* The exact Lean types of `P_f` and `O_f` for each field (PR 3), and
  whether a free field is a relation or `True` at σ_gcc with `C17.f`
  carrying the side conditions. `True` can only mean no further
  filtering of outcomes that are already legal: legality comes from the
  field's domain or by normalising the stored field to `σ.f p o ∧ C17.f
  (stdOf p.unit) p o`, so that `Sound` checks the stored field. That
  needs the edition at construction: `Choice.top stdOf` takes it, and
  `Choice.gcc` is one record normalised against the intersection of the
  editions' freedoms (equal today), so `gcc_allowed` stays universal in
  `stdOf`. Points carrying their unit's verified edition are the
  alternative.
* How σ reaches the rules (PR 4): as an argument or through a context.
* How `Sound`'s closedness conjunct is stated (PR 3, PR 4); any
  alternative formulation must give a whole-run witness under the same
  assumptions and stay inside `Sound`.
* The exact `C17.f .c99` for each field, from the C99 citation table
  (PR 2, PR 3).
* What constitutes a volatile access (C17 6.7.3p8, implementation-defined)
  belongs to the `Target`, separately from `assignReread`.
* Whether bit-field storage-unit alignment (6.7.2.1p11, unspecified)
  belongs in σ; layouts come from the frontend's elaborated AST.

Deferred mechanisms, each to the PR named:

* PR 4: the inventory of rules that select placement-dependent
  witnesses, including those that discard them, the startup rules, the
  environment effects and reads, and the valid prefixes of violation
  events; `order.compoundRead`'s implementation rules (`Red.compoundHeld`,
  the effect-free speculative snapshot that `Red.compoundDrop` discards,
  which is not a C17 read); the read-only `*expected` compare-exchange
  rule, which is lvcc's more-defined dialect extension (`c17-65`): the
  `atomic.weakCas` field governs it as it does a valid call, and the
  strict ISO validity check is S_std's (a frontend prerequisite, since
  the ISO function and the GNU builtin share a node).
* PR 4: the whole-run placement bookkeeping: recorded constraints only
  grow, origin keys are stable (foreign and startup allocations
  included), a fused step checks its placement constraints jointly and
  records only the address facts its outcomes establish (an
  allocation's feasibility placement stays existential), and no
  placement is committed at startup (the preservation bisimulation
  would fail).
* PR 4 and the milestone: the σ-generic progress proof, over an
  invariant `Inv L E` (typed and scoped code, a consistent memory, a
  well-formed continuation and stack) preserved at every σ; a `Live`
  step at `Choice.top` from each program-controlled nonterminal state;
  a σ-independent `Step` at top-level waits, pending calls and `asm`
  blocks (`Step.envIdle`, `Step.asmIdle`, `Step.envBad`); the transfer by
  liveness at σ-reachable states.
* PR 4: how the frozen-relation manifest is computed. `StatementDeps`'s
  `depsOf` rejects an inductive root, so either wrapper propositions or
  a root walker that fingerprints constructor types.
* The 6.2.6.1p7 fix (pre-PR-3): how a store through a saved or converted
  member pointer learns the enclosing union and member (decision 52's
  designated subobject, or a path recorded on the pointer), with
  character views of the whole union kept distinct from member
  designators; the inventory of member-store writers by the operation
  that commits each store; a deferred member store (`Red.defer`,
  `Red.pendFire`) applying its 6.2.6.1p6–p7 effect when it fires.
* The widening: a variably modified parameter's bound that reads another
  parameter reads its bound value (6.9.1p10, 6.7.6.2p5); foreign member
  paths and `va_list` lifecycle effects as ghost metadata of the
  source-side effect, checked against and projected out of the machine's
  events; the `va_list` lifecycle by location and initialising
  activation, foreign ones included, with consumption following the list
  actually advanced through `va_list` parameter passes and `va_arg`
  keeping today's checks; under an unstable oracle, whether a
  representation copy (`memcpy`) of a never-written byte copies its
  indeterminacy or the value it observes, under the adopted DR 451
  reading (scalar assignment propagates indeterminacy, section 9); the frontend prerequisites of section
  9.
* Non-character reads of never-written objects, which the
  indeterminate-read fix leaves as they are: the separate queued item
  about indeterminate values and 6.3.2.1p2, with its own design note.

Tooling and process:

* `scripts/check-axioms.sh` and `scripts/CheckStatementType.lean` support
  a main statement that takes no compiler (`GccChoiceStatement`), keeping
  the rejection of an ordinary compiler theorem whose statement is a bare
  `Prop`.
* The HYGIENE.md checklist item for "no proof relies on determinism"
  (section 7), and whether a lint can find uses of transition
  uniqueness in simulation proofs.
* Mutation targets for the new trusted definitions: a mutant that adds
  one of the excluded outcomes the tests name to `C17.f`, or drops
  σ_gcc's only outcome, is killed by a test in
  `VerifiedCC/C/SemTests*.lean`.
* C99 units use the frontend's native `c99` and `gnu99` dialects.
  Whether their predefined macros match GCC 11's native baseline is
  compared before the driver's documented overlays, and a mismatch is a
  frontend issue.
* The widening milestone's number and its place beside the external C99
  bridge in PLAN.md's *Milestones*, which are Kim's. These are raised
  with Kim when PR 4 goes for review; until then the milestone is
  unnumbered.
