# Linking: the target semantics of linked programs (milestone 3)

Status: **draft; the definitions it describes are part of the trusted
base (docs/TARGET-SEMANTICS.md, *Linked programs*) and wait for human
review.**

PLAN.md asks for the target semantics to be Kraken's x86-64 semantics
"lifted to linked programs using the asm library's link model", and for
the theorem to be about the bytes that are loaded. Milestone 3 covers
non-PIC static linking of one or more of our units with foreign
components. This note explains the design; the definitions are in

| File | Contents |
|---|---|
| `VerifiedCC/Target/X64.lean` | `Image.readOnly`, `Image.perms` (writes refused on read-only data), `Loaded.readOnly` |
| `VerifiedCC/Target/Link.lean` | pieces, components, `link`, `Linked`, `Linked.exe`, `Linked.model`, `Linked.toImage`, `InitMem`, `LinkLoaded`, `Linked.single`, `SepCompCorrect` |
| `VerifiedCC/Target/LinkCheck.lean` | `RawImage`, `check`, `check_initMem`, `check_code_unmapped`, `check_code`, `check_symbols` |
| `VerifiedCC/Target/LinkTests.lean` | regression tests (definitions only), the targets of the milestone-3 mutations |
| `VerifiedCC/Spike/LinkedSingle.lean` | the milestone-2 theorems restated for `Linked.single` |

## The idea

The single-unit semantics (`X64.Step` over an `Image`) already treats
the environment as code that is not modelled: control reaching the
address of an external's label is a call out; the environment calls in at
exported labels and returns through `envRet`. In milestone 2 those labels
were one-byte stubs at the end of the unit's code.

Linking changes *where* the boundary is, not *what* it is. In a linked
program the externals are the entry points of foreign functions, which
live in the foreign components' `.text`; calls between our units become
ordinary Kraken `call`s between labels of one executable and disappear
from the trace. So a linked program is again one `Image`:

* its `Executable` is every placed piece of every component, laid out at
  its final address (`Linked.exe`). Our units' pieces are their Kraken
  directives. Foreign pieces are *opaque*: the labels of their symbols
  and runs of bytes that are no instruction (`blank n`, an empty
  `byteArray` claiming `n` bytes, inert as Kraken runs it, refused by
  `Fetch`). Execution never enters foreign code: it is intercepted at the
  foreign function's label (`Boundary.stub` holds since no instruction is
  there), and entering foreign code anywhere else is a stuck state, which
  the theorem rules out. The opacity is enforced, not assumed: a foreign
  piece with any directive but labels and empty `byteArray`s is a link
  error (`LinkError.notOpaque`, part of `Linked.wfErrors` and so of
  `LinkLoaded`; PR 10's first review, test `foreign_instr`). Without it a
  foreign instruction away from the intercepted labels could be fetched,
  and the linked-image check, which skips foreign pieces, would never
  have compared it with the image;
* its code range is the `.text` hull, its read-only data the `.rodata`
  hull (`Linked.toImage`); the stack is the loader's (`Linked.Stack`).
  The executable runs past the code range: after `.text` come the
  labels and data directives of `.rodata`, `.data` and `.bss`, which give
  the data labels their addresses and are never fetched (`Fetch` asks for
  the code range). `Loaded.extent` therefore bounds the executable by the
  canonical lower half (`2^47`), not by `codeHi` (PR 10's first review:
  with `codeHi` no linked program with data was loaded, so `LinkLoaded`
  was vacuous for them; `fixture_loaded` now proves it for the test
  fixture);
* its externals are the foreign functions with an arity (from their
  contracts) that won resolution, and every foreign function one of our
  units refers to must have one (`LinkError.noArity`, PR 10's fourth
  review: without it the function is no external, so a call of it from
  our code would reach an opaque foreign address and get stuck); its exported functions are our units'
  functions that won; `envRet` is a label of a foreign `.text` piece (the
  startup code's return site).

The milestone-2 stubs are the degenerate case: `Linked.single` is one
`.text` piece holding the unit's code and stubs, `single_exe` shows its
executable is exactly the unit's laid-out code, and
`compile_correct_single`/`spike_correct_single` are the old theorems for
it. Nothing in `X64.Step` changed for linking except read-only data.

## Sections and permissions

`SecKind` is `.text`, `.rodata`, `.data`, `.bss`, in that address order
(`Linked.wfErrors` checks it; ld's default non-PIC layout). Permissions:

| Section | Kraken | Data memory | Read | Write | Execute |
|---|---|---|---|---|---|
| `.text` | directives, fetched from `exe` | unmapped (`Loaded.code`) | refused | refused | `Image.canExec` |
| `.rodata` | labels and data directives | mapped (`InitMem.mapped`) | yes | refused (`Image.readOnly`) | refused |
| `.data` | labels and data directives | mapped, initial bytes (`InitMem.bytes`) | yes | yes | refused |
| `.bss` | labels and zero fill | mapped, zero (`InitMem.zero`) | yes | yes | refused |

Data directives in `exe` give the labels their addresses; their bytes are
in data memory, where the loader put them. Reading `.text` as data is
refused although hardware allows it: compiled code never does, and the
code-not-data separation is what keeps Kraken's fetch from `exe`
faithful (milestone 2's choice, kept).

The environment's own writes (`Accesses`) are not checked against
`readOnly`: an environment that writes our `.rodata` breaks its contract
in the source; letting the target environment do it only adds target
behaviours to cover.

## Symbol resolution and preemption

`link cs envRet` is the static linker's resolution (ELF gABI):

* every name has at most one strong (global) definition
  (`multiplyDefined`);
* the winner is the strong definition, else the first weak one in link
  order (`winner`);
* every name one of our units refers to (`Component.refs`: the names its
  instructions and data words mention and it does not define) has a
  winner (`undefinedRef`; undefined weak references are out of scope);
* a losing definition is *preempted*: its label is erased (`erase`), so
  Kraken resolves the name, in every component, to the winner. This is
  what the linker's relocations against the symbol do; the asm library's
  checker already rejects the references `as` would fold to the local
  definition of a weak symbol (`replaceableFolded`);
* all labels of the linked program are distinct (`duplicateLabel`):
  local labels and static symbols of different units must have distinct
  names. Kraken's executable has one label namespace; the compiler
  qualifies local names per unit (a requirement on milestone 3's code
  generator).

Dynamic preemption (interposition at load time) needs PIC and the GOT
(milestone 6). In a static link the link unit is the whole executable, so
`Linked.model` has `pre = false` for every name and binds each to its
label's address: `LinkModel.Wf` holds (`model_wf`), and the asm library's
loader hypothesis `∀ l, label? l = M.defAddr l` is `model_place`, so the
asm library's lowering theorems (`dataAddr_correct`, `call_correct`, …)
apply to code run in the linked program.

## External calls

`X64.Step.extCall` is unchanged: at a foreign function's label, with the
stack aligned, the return slot mapped and inside the stack and the
direction flag clear, the machine emits `extCall g args` (the integer
argument registers, SysV) and waits; `extRet`, `callIn` and `retOut` are
as in milestone 2. These are the spike's source events (`Spike.Event`:
64-bit argument and result words, the environment's accesses as byte
reads and writes), and `SepCompCorrect` asks for a source LTS over
exactly `Spike.Event`. Calls between our units, and from our units to
our units through function pointers, are Kraken steps and produce no
event.

**Outstanding: the C semantics' events differ.** The C LTS
(`VerifiedCC/C`, docs/C-SEMANTICS.md) uses `VerifiedCC.C.Event`, whose
calls and returns carry sized ABI values, whose results are optional
(`void`), and whose environment operations include allocation and
freeing as well as accesses; it also has termination events (`exit`,
`abort`), which the target does not. So it cannot instantiate
`SepCompCorrect` as stated. Milestone 3 must either give the target the C events (an
ABI-level reading of `extCall`/`extRet`/`callIn`/`retOut`: argument
widths from the external's type, `void` returns, the environment's
allocations as newly mapped memory) or state the theorem through a
relation between the two event types; until then the statement shape
and the C semantics do not meet (docs/C-SEMANTICS.md, *Known
imprecisions*: the target lifting must carry the allocation and free
annotations and the ABI-width events).

## The separate-compilation statement

`SepCompCorrect compile obj Meets srcLink Init envRet` is the statement
shape of the primary theorem: if every unit compiles, every foreign
object meets its specification (`Meets`: the ABI and its behavioural
contract), the objects link into `L`, the loader assumption holds
(`LinkLoaded`) and the initial states are related (`Init`), then the image
of `L` refines `srcLink units specs`, the linked sources with the foreign
specifications. The whole-program theorem is the corollary with the C
library and startup files as the foreign components. It is a `Prop` with
the source side as parameters; the C semantics and the milestone-3
compiler instantiate and prove it.

## The loader assumption

`LinkLoaded L st s₀`: `L.wfErrors = []`; `X64.Loaded (L.toImage st) s₀`
(code unmapped, guard unmapped, stack mapped, read-only data outside the
guard and the stack, the boundary, the executable inside the canonical
lower half); and `InitMem L (byte s₀.data.dmem)`. It is satisfiable for
a program with data: `fixture_loaded` (`Target/LinkTests.lean`) proves
it for the test fixture with the stack and the image's data sections
mapped, using `check_initMem` for `InitMem`.

The linked-image check proves the parts that are about the image's bytes
from the image: `check_initMem` gives `InitMem L R.dataByte`, and
`check_code_unmapped` the image's part of `Loaded.code`. What remains
trusted (docs/TRUST.md) is that the loader maps the image's allocated
non-executable sections as `R.dataByte` says, sets up the stack and guard
as `Stack` says, and leaves the rest (heap, other mappings) to the
environment.

## The linked-image check (PLAN.md, *Testing*, item 6)

`check L R` compares a produced image `R` (`RawImage`: allocated
sections with flags and bytes, global and weak symbols, as an ELF reader
gives them) with the model:

* **sections**: no overlap, no writable-and-executable section, no data
  mapped in the code range (no non-executable section meets it; checked
  per section, not per byte, so the kernel can evaluate the check of an
  image whose `.text` hull is large), each section inside the model's hull of its
  kind (so every executable byte is in the model's code range and every
  read-only byte in its read-only data: the model's permissions are the
  image's);
* **sizes**: every byte of every piece lies in a section of its kind;
* **code**: at every instruction of our units, an encoding by the asm
  library's encoder (near or short branches) of the layout's size, with no
  GOT/PLT/TLS relocation, whose relocations resolve against the model's
  addresses without overflow (`Fragment.resolve`: `S + A − P` in range of
  its field), equals the image's bytes; so the instruction boundaries,
  the resolved relocations and the branch targets are the model's;
* **data**: our `.rodata`/`.data` bytes are the directives' bytes with
  data words resolved (in range), our `.bss` is zero;
* **symbols**: each symbol of the model is in the image's symbol table at
  its label's address, with the model's size, type and binding for ours.

What the check does not do yet, and where it goes:

* **The ELF reader** producing `RawImage` from `ld`'s output, and the
  driver step that runs the check and fails the compilation when it does
  not pass (the check is part of the delivery path): with the milestone-3
  compiler, which produces our units as Kraken directives with the
  encoder's sizes. The placeholder backend emits text, so there is no
  model of its output to check against.
* **The independent comparison**: an independent disassembler on the
  image against the asm library's decoder, so that matching bugs in the
  encoder and decoder cannot both pass. The check above compares with the
  encoder's output; the encoder is proved against the decoder in the asm
  library.
* **Linker relaxation**: under the static model nothing is relaxed
  (no GOT, no TLS). GOT-to-direct call relaxation and TLS relaxation
  come with the GOT and TLS.

## Hooks for later milestones

* GOT, PLT: `Linked.model.got`/`plt` are `none`; `Linked.exe` resolves no
  modifier (`resolve? = none`), and `Linked.wfErrors` rejects every
  `sym@MOD` in a linked program (`LinkError.modifier`, collected by
  `Directive.symMods`; PR 10's third review, tests `plt_call_rejected`
  and `tpoff_word_rejected`), so `LinkLoaded` enforces the no-modifier
  invariant rather than relying on the byte check; later `exe` uses
  `withResolver model.resolver`, and the checker accepts the GOT kinds
  and checks the GOT's contents (`GotFilled`) as data.
* TLS: `SecKind` gains `.tdata`/`.tbss`, `model.tp`/`tlsBlock` are set,
  and the image gets a TLS block per thread.
* PIE and shared objects: `pre` from `CodeModel.indirectName`,
  interposition (`LinkModel.interpose`), dynamic relocations, RELRO
  (read-only after relocation).
* Common symbols (`.comm`) and undefined weak references.
