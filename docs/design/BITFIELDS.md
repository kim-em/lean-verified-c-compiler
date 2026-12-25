# Bit-fields: the compiler slice

Status: **design note for the bit-field slice**, written on 2026-12-25
against `main` at `f3f7616e9`. It fixes the intermediate forms, the PR
sequence and the interim refusals. The C semantics is merged
(`VerifiedCCSpec/C/BitField.lean`; the rules `Red.bfLoad`,
`Red.bfAssign`, `Red.bfAssignIndet`, `Red.bfCompound`, `Red.bfIncDec`,
`Step.initBFV`, `Step.initBFIndet` and their undefined cases in
`VerifiedCCSpec/C/Expr.lean` and `Step.lean`; docs/C-SEMANTICS.md,
*Bit-fields*). This note does not change it.

## 1. Why new instructions

A bit-field cannot be lowered to a plain load, shift and mask, then a
plain store, of its bytes. The `Lc` and `Cfg` rules run on the C
semantics' memory, and their operators are undefined on an
indeterminate operand, so:

- a copy of an indeterminate field, defined in C (`Red.bfAssignIndet`),
  would be undefined in `Lc`;
- a store's choice of the other bits of an indeterminate byte it
  rewrites (`Mem.BFWrite`'s `fill`) has no `Lc` counterpart;
- a multi-byte `Mem.Load` of partly indeterminate bytes gives `.mixed`
  where `Mem.BFRead` gives `.undef`.

So `IR.Instr` has two bit-field instructions whose block rules are
exactly the C semantics' read and write (section 2). Selection expands
them into existing `Mx` byte loads, shifts, masks and stores (BF-2), so
`Mx` gains no form and emission is untouched.

## 2. The intermediate forms

| instruction | rule | C rule |
|---|---|---|
| `bfload x p bf sz` | `InstrStep.bfload`: `Mem.Resolve` of the `sz`-byte structure or union at `p` (alignment 1, as `C.BFAt`), `NoVolHit`, `Mem.commit`, `Mem.BFRead` | `Red.bfLoad` |
| `bfstore p v bf sz false` | `InstrStep.bfstore`: as `bfload`, and `Block.BFWritable` (the field's bits, mask-level), `Mem.BFWrite` | `Red.bfAssign`, `Red.bfAssignIndet` |
| `bfstore p v bf sz true` | `InstrStep.bfinit`: as `bfstore` without `BFWritable`, into the current instance of one of the activation's slots only (as `init`) | `Step.initBFV`, `Step.initBFIndet` |

The rules' further premises:

- **The layout** is one the slice admits (`BFOk`): a positive width,
  its bytes (`C.bfCoverOff`, `C.bfCoverLen`) within the `sz` bytes.
- **The temporary's type** holds every value of the field
  (`bfload`'s `Sty.IntFits` premise; the field's declared type does).
- **The stored value** (`BFStoreVal`) is an integer, written as it is
  (`Mem.BFWrite` reduces it to the field's width), or an indeterminate
  value (`C.bfIndetVal`), which writes any value of the field's width,
  as `Red.bfAssignIndet` does.
- **Volatile bits, at byte granularity** (ruling on BF-1):
  `NoVolHit` is asked of the whole bytes that hold the field, not of the
  field's own bits (`C.BFTouch`). It is more than C asks, since a field
  sharing a byte with a volatile bit of another member is undefined in
  these rules. The flat machine's volatile bytes (`FlatLayout.vols`)
  are byte-granular, so the bridge needs it. The intake keeps the
  difference out (section 4, BF-5).

The flat machine (`FAct.instr`) reads the field's bytes, and a store
writes back their merge with the new value (`C.bfMerge`); an access
whose bytes run past `2 ^ 64` is undefined, as `va_start`'s is (no
object of the source does, `C.Mem.addrBound`). The bridge
relates the two (`Bridge/BitField.lean`: `MemInv.bfRead_sim`,
`MemInv.bfWrite_sim`; `instr_sim`'s cases). A byte the source holds as
an integer is the flat byte, so the source's value is the flat one or
indeterminate; an indeterminate byte the source writes back takes the
flat byte as its `fill`.

**Selection** (BF-2) lowers each form by a fixed rule
(`Rules.bfLoadRule`, `bfStoreRule`), not a table pattern, into existing
`Mx` instructions; `Mx` and emission are unchanged. Its proof is
`Proof/Select/BitField.lean` (`bfload_flat`, `bfstore_flat`).

- **A load** (`Rules.bfLoadCode`) reads the bytes that hold the field
  one at a time (zero-extended byte loads), exactly the flat load's,
  combines them in one register, and shifts the field's bits down to
  bit 0, up to bit 63 and down again, arithmetically for a signed field
  (its sign extended), into the destination, last.
- **A store** (`Rules.bfStoreCode`) reads every byte that holds the
  field, as the flat store does, clears the field's bits, adds the
  value's low `width` bits (the value extended to 64 bits by its
  signedness) at the field's position, then stores the bytes one at a
  time. An initialisation (`init`) has the same code. Reading only the
  bytes it keeps bits of (`C.bfKept`) would read fewer: an optimisation,
  docs/OPTIMISATIONS.md, B9b (ruling on BF-2). The extra reads touch no
  byte outside the field's memory location (C17 3.14), whose bytes the
  C store touches. On volatile memory each would be an observable
  access, so this rests on volatile bit-field objects staying refused:
  the rules' `NoVolHit` over the bytes, the flat machine's reserved
  bytes (which hold its volatile ones; `Select.BitFieldTests.sel_bf_reserved`),
  and BF-5's refusal of volatile bit-field members (section 4).
- **Read-modify-write order.** Every read of a store's code precedes
  every write, and no other instruction runs between them: the
  sequence is one IR instruction's, and `Mx` is sequential. So its
  outcome is the one-step flat store's, the bits of a neighbouring
  field that shares a byte included (`bfstore_flat`). Concurrency is
  BF-5's and milestone 10's: a neighbouring field is in the same memory
  location (C17 3.14), so another thread's access to it while the store
  runs is a data race.
- **The range guard** (`Rules.BfSel`, `Select.scaleOkB`): selection
  lowers a field of positive width whose bytes number at most 8, so that
  the field and its shift fit one 64-bit register; it refuses the
  others. This is a guard, not a completeness limit: every bit-field
  the intake can admit has such a layout (BF-3's `Typed.bfMemberOk`).
- One byte at a time: wider accesses are an optimisation,
  docs/OPTIMISATIONS.md, B9a.

## 3. The PRs

Each PR refuses downstream what it does not yet carry, so no compiled
program changes behaviour before BF-5 admits bit-fields. BF-2 and BF-3
may run in parallel.

| PR | Scope | Trusted | State |
|---|---|---|---|
| BF-1 | section 2's forms, their `Lc` and `Cfg` semantics and every pass's structural cases; the flat semantics and the bridge's simulation (`instr_sim`); selection refuses both forms (`scaleOkB`, interim until BF-2); this note | no | #1654 |
| BF-2 | selection's expansion of both forms into existing `Mx` byte loads, shifts, masks and stores, one byte at a time (a load reads the field's bytes exactly; a store reads every byte that holds the field, as the flat store does, not only the partial first and last bytes `C.bfKept` keeps bits of), with selection's proof; the range guard `Rules.BfSel` (section 2, *Selection*) | no | this PR |
| BF-3 | `Typed`'s facts for bit-field designators in a load, `=`, an integer compound assignment and `++`/`--` (`bf := true`); `check` pins `bf := false` until BF-5 | yes (`Typed.lean`) | #1646 |
| BF-4 | the lowering of `Red.bfLoad`, `bfAssign`, `bfAssignIndet`, `bfCompound` and `bfIncDec` to the forms, with its simulation and progress; still refused by the intake | no | planned |
| BF-5 | admission (section 4) | yes | planned |
| BF-6 | automatic initialisers of bit-fields: the intake lifts `slice.init` for a bit-field's path, and the lowering of `Step.initBFV`, `initBFIndet` and the zero-initialisation uses `bfstore`'s `init` form | partly (`Slice.lean`) | planned |
| BF-7 | `_Bool` bit-fields (`memberOk` exempts them from `boolHeld`); a floating compound assignment to a bit-field (`Red.bfFCompound`), if floating compound assignment is in the slice | yes | planned |
| BF-8 | enumerated bit-fields (docs/design/ENUMS.md's E5 part): `C.BFAt`, `BFRedex`, the subobjects and `memberEnumOk`; waits for the enums owner's E5 sign-off | yes (semantics) | planned |

## 4. BF-5: admission

- **The intake admits** a bit-field designator whose lvalue is not
  volatile, whose promoted type is in the slice, whose computation type
  is an integer, outside a compound literal.
- **Volatile bit-field members (a completeness limit).** The intake
  refuses a structure or union that declares a volatile bit-field
  member. That is what makes section 2's byte-level `NoVolHit` exact:
  in an admitted object no byte that holds a field holds a volatile
  bit. Refusing is allowed (decision 72). BF-5 records the limit in
  COMPLETENESS.md and in its digest line.
- **`slice.bf-unseq`** (decision 72): an unsequenced pair of bit-field
  accesses, one a write, with distinct designations and the same first
  bit and width, is refused. `Touch.Same` makes two such fields of
  distinct union members conflict, a spurious undefined behaviour; the
  pair cannot occur within one structure type. BF-5 drafts an issue for
  `Touch.Same` itself.
- **Model choices recorded.** A store exposes the pointer fragments of
  the bytes it keeps bits of (`C.bfKept`). BF-5 gives this a model-choice
  row and a `__builtin_memcpy` test. The *Not yet kept out: Using an
  indeterminate value* exception names bit-fields.
- **docs/PROFILE.md.** BF-5 settles the row "plain `int` bit-fields are
  signed" and lists it in its trusted delta.
- **The rest of BF-5.**
  - Text: C-SEMANTICS's *Bit-fields* introduction and decision-72 lists.
  - Tests: the intake's accept and reject goldens.
  - Tracker: a `bitfields` unblocker with a classic program it alone
    blocks.
  - Layout: the GCC 14 layout cases.
  - Digest: BF-5 sends the "bit-fields admitted" wording at its stop
    round.
