# Code models (milestone 6): PIE, then PIC shared libraries

Status: **PIE landed (#150, #169, #187); PIC shared libraries designed
(section 10), its PRs 2 (#304), 3, 4a, 4b (PIC PRs 4a and 4b read and
check a shared object, section 10) and 6a (the compile side: `-fpic` and
`-fPIC` objects for executables), 5 (the library statement) and 6b
(lean-cc's own checked `-shared` link) and 6c (a checked consumer of a
checked library) implemented.** PLAN.md, milestone 6, asks for the
code-model slices "PIE, then PIC shared libraries", each with the link
model's lowering theorems. This note fixes what changes for a
position-independent executable (PIE). Shared libraries are section 10. Measurements are from this host: gcc 11.5
(configured `--enable-host-pie`, not `--enable-default-pie`, so its own
default is `-no-pie`), GNU ld 2.41, glibc 2.34, Linux 6.12.

The rule throughout is the milestone-3 one: the theorems are about the
bytes that are loaded, the linked-image check compares those bytes with
the model, and a linker setup that the model does not cover is refused,
not modelled.

## 1. What the compiler already emits

**The code is position-independent already.** Emission addresses every
symbol PC-relatively and never absolutely:

* the address of an object or function is `lea R, [rip + l]` (`Frame.leaLabel`),
  with an `R_X86_64_PC32` relocation;
* calls are `call l` (`Frame.relTo`, `rel32`), which `as` emits as
  `R_X86_64_PLT32` for a global or undefined symbol (a call of a local
  label in the same section, a `pic` alias, it resolves itself). That is the relocation GCC's `call f@PLT` produces,
  so `ld` routes a call of a shared library's function through a PLT
  entry in a PIE exactly as GCC's code is routed. The `@PLT` spelling
  changes nothing in the object, so emission keeps `call l`, and the link
  model keeps rejecting relocation modifiers (`LinkError.modifier`);
* jumps are `lea r11, [rip + l]; jmp r11`, also PC-relative.

So a PIE needs **no change to the code** we emit. The code is the same
at every load address, and its bytes do not depend on the bias.

**Data words are the one absolute form.** An address in an initialiser
is an 8-byte word `sym + off` (`Emit.dataItem`, `R_X86_64_64`). In a PIE,
`ld` turns each one into a dynamic `R_X86_64_RELATIVE` relocation (when
`sym` is defined in the executable), and the loader adds the load bias.
Measured: `ld` also writes the link-time value `S + A` into the field in
the file, but the loader ignores it (`RELA`), so the reader must not
rely on it (section 4).

**The one emission change: read-only data holding addresses.** A `const`
object whose initialiser holds an address (`static const char *const
names[] = {"a", "b"};`) used to go to `.rodata` (`Emit.globalKind`).
Since the qualifiers slice admits `const` (docs/design/SLICES.md,
*Qualifiers*), intake units have such objects (`int *const p = &x;`,
tests/intake/accept/const.c). In `.rodata` in a PIE, its
`RELATIVE` relocation lands in a read-only segment, and `ld` warns
"creating DT_TEXTREL in a PIE". The reader refuses text relocations
(`DT_TEXTREL`), and the check refuses dynamic relocations in our pieces.
GCC puts such objects in `.data.rel.ro`, which `ld` makes part of
`PT_GNU_RELRO`: writable while the loader relocates, read-only after.

Emission puts such an object in `.data` instead, whatever the code
model (checked from C source by the const placement test in
tests/run.sh). So objects keep linking both ways, and an object compiled
`-fno-pie` can still go into a PIE that the check accepts. (`ld` links
the `.rodata` placement into a PIE too, with `DT_TEXTREL` and a
warning, and the program runs; it is the reader's refusal of text
relocations that rules it out.) The model then maps it writable,
which is less protection than GCC's RELRO gives but sound. The C
semantics makes a store to a `const` object undefined, and the units
never make one. Lowering keeps it read-only (`Lc.Global.readOnly`), so
`Component.writable` still leaves it out. The model adds the checked
file's foreign RELRO pages to `Image.readOnly` (`Linked.relro`, D5, PIC
PR 2);
what stays deferred is emitting our own objects into `.data.rel.ro`
(a fifth section kind), which would also move the RELRO check, which
keeps our pieces out of RELRO (`ImageCheck.dynamicProblems`).

One case links differently in the non-PIE link too: a read-only object
whose address word is the only reference to a shared library's object.
In `.rodata`, which may not hold a dynamic relocation, `ld` resolves the
word by copying the object into the executable (`R_X86_64_COPY`). In
`.data` it leaves a symbolic `R_X86_64_64` against the undefined symbol
instead, so the image has no definition of it, and the model's link is
refused (`LinkError.undefinedRef`), as it is today for a writable
pointer to such an object (section 2). Since `const` entered the intake
(docs/design/SLICES.md, *Qualifiers*), C units reach the case:
`extern int optind; int *const p = &optind;`, with `p` the only
reference to glibc's `optind`, compiles, and its checked link is refused
(`LinkError.undefinedRef`) where GCC's `-fno-pie` build links. The
placement stays code-model independent: the other choice, `.rodata`
under `-fno-pie` as GCC does, would stop an object compiled `-fno-pie`
from going into a PIE the check accepts (`ld` would link it, with a text
relocation, which the reader refuses).

## 2. GOT accesses and PLT calls

**Calls of shared-library functions** go through the PLT, as in the non-PIE
dynamic link (docs/design/LINKING.md, *Dynamically linked executables*).
A PIE's `.plt`/`.plt.sec` entries are the same `jmp *G(%rip)` through a
`R_X86_64_JUMP_SLOT` field, so `Elf.File.pltSymbols` reads them
unchanged. When control reaches the entry, outside our code,
`Open.Step.callOut` takes a call out there, and `Abi.AbiMatch` relates
it to the source's `extCall` of the function (section 10). Eager binding (`-z now`) stays
required.

**External objects need no GOT either.** For `extern char **environ;`,
GCC's `-fPIE` code is `movq environ(%rip), %rax` (PC-relative), not a GOT
load. On x86-64, GCC relies on `ld`'s copy relocations in a PIE
(`HAVE_LD_PIE_COPYRELOC`). Measured: our `lea environ(%rip)` links as a
PIE with an `R_X86_64_COPY`, exactly as in the non-PIE link. So the
shared libraries' objects stay the executable's copies
(`dynDefSymbols`), and the foreign objects our units declare stay inside
the image. `Open.objsFit`, `Open.declsFit`, the footprint and
`Main.ImageMem` all keep their meaning.

**Function addresses are where a PIE needs the GOT, and we have none
yet.** GCC's `-fPIE` code takes the address of an undefined function
through the GOT: `movq labs@GOTPCREL(%rip), %rax`. A PC-relative
reference to a shared library's function cannot be linked into a PIE.
Measured: `ld` refuses `lea labs(%rip)` with "relocation R_X86_64_PC32
against symbol `labs' can not be used when making a PIE object". The
GOT slot then holds the function's address inside the shared library,
outside the image, where the boundary does not intercept (a call
through a pointer to such a shared-library body address, with no
modelled entry, is stuck, docs/TARGET-SEMANTICS.md, *Known gaps*; one
that lands at a modelled foreign entry, as of a regular object linked
into the image, takes `Step.callOut`, `Open.lean`). The PIE slice adds **no GOT
access to our code**. Since fn-ptr F3a the intake has function pointer
values (since F3b-i also as parameters, results and members), so units
take such addresses, and four cases arise:

* the address of a function defined in the executable needs no GOT:
  `lea f(%rip)` links as a PIE;
* a unit that takes the address of a shared library's function in a
  function body (`int (*p)(int) = putchar;`), so that the output carries a
  PC-relative relocation against it, is refused at link time by `ld`,
  under `-pie`, with the error above (a discarded `(void)putchar;`
  emits none, so `ld` accepts it; the image check refuses it unless the
  unit also calls `putchar`, `Open.declsFit`, as for any used declaration
  the image does not define), which the driver passes on as
  the link's failure: the compile cannot tell a shared library's
  function from one another unit of the executable defines;
* a dynamically linked non-PIE link is refused by the driver, for the
  address of a function no lean-cc unit of the link defines
  (`Driver.FnAddr`, `[driver.fn-addr-nopie]`). A `-no-pie` link resolves our PC-relative
  reference to a PLT stub of the executable's, and a PLT stub is not the
  function's canonical address unless `ld` made it so (a nonzero
  `st_value` for the function in the executable's `.dynsym`). Measured
  (fn-ptr F3a's sixth review): with GCC 11.5 and GNU ld 2.41, a GCC
  library's `grab()` storing the address of its own `inc` gave the
  library's body address, through its GOT, while our `-fno-pie` unit's
  `lea inc(%rip)` gave the stub, with `st_value` 0, so the two compared
  unequal (C17 6.5.9p6), and the check, which compares only our bytes,
  accepted the image. So a dynamically linked `ET_EXEC` (without
  `DF_1_PIE`: a PIE GNU ld linked at a fixed address gets its own
  diagnostic) is refused when
  one of its kept C units takes the address, in a body or an address
  word alike, of a function no kept lean-cc C unit of the link defines
  with external linkage (a definition in another compiler's object does
  not count, nor does an inline definition alone, no external definition, which emits no
  symbol): by the delivery link's check, by `--check-image`, and by the
  driver's own `-z lazy` link, which skips the linked-image comparison
  (the common-symbol gate still runs), over the units compiled there and
  the recorded units it replays, a definition counting only from a unit
  known to be in the image, and only where the image binds the name in
  the executable (its dynamic symbol table does not hold the name, or
  its `--wrap` name, undefined; `CheckImage.dynBound`), so it may refuse
  a link that would pass, as where the only defining unit is a recorded
  one whose replay fails (an image with no dynamic segment, a static
  link, is not judged). The refusal is the link's,
  under `-fno-pie` and `-fPIE` alike: for the same elaborated unit a
  `-fno-pie` compile emits the code a `-fPIE` one does (section 1) and cannot know what its link
  defines, so neither compile refuses it (a PIC compile's refusal,
  section 10, is another). The address
  of a function a kept lean-cc unit of the link defines is unaffected
  where the reference binds to that definition (a checked link's
  comparison shows it; `--wrap` can redirect it): `ld` resolves both references to its body, with no PLT entry and no
  dynamic relocation, and, in the loader's ordinary lookup (not a
  library's locally bound reference, section 10), the executable's
  definition is canonical;
* modelling it as GCC's PIE and PIC code does (`-fPIE`: `movq
  f@GOTPCREL(%rip)`), through a GOT slot holding the function's
  own address, lifts the refusal of the address taken in a body (#859),
  not that of an address word: `static F p = putchar;` forms no address
  in an instruction, and its word, with its dynamic relocation, stays
  whatever the body references become, so lifting it needs the loader's
  write to it modelled and checked (the address word below); GCC's `-fno-pie` code instead writes
  the absolute `movl $f` and relies on the link's canonical PLT entry
  (fa-grab's gcc control), and belongs with the GOT slice that
  follows the first PIC slice (section 10). There, every preemptible
  symbol needs the GOT: `LinkModel.got`, a resolver for `@GOTPCREL`,
  `ld`'s `GOTPCRELX`-to-`lea` relaxation, and calls intercepted at
  addresses outside the image.

An address word in our data naming a shared library's function
(`long (*f)(long) = labs;`, with `<stdlib.h>`) is different from a
PC-relative reference:
`ld` links it into a PIE as a symbolic dynamic `R_X86_64_64` against
the function. The check refuses it, as it refuses every symbolic
relocation of our pieces, because the address it resolves to lies
outside the image. That refusal is the checker's, not the linker's,
and it waits for the PIC slice with the GOT. Measured since fn-ptr F3a,
in a PIE, it is what the link makes of the function that decides. When
the link gives it no address in the image, the model's link has no
definition of it usable by the model, and fails
(`LinkError.undefinedRef`; `fa-dso-data.c`, the word alone). When the
loader writes the word, a dynamic relocation (as when a direct call
gave the function a PLT entry, `fa-dso-mixed.c`), the check refuses
that relocation. A non-PIE build of either, and of a word with a body
also taking the address (`fa-dso-canon.c`), is refused by the link,
as above: a `-no-pie` link can resolve the word to a PLT stub at link
time, with no dynamic relocation, and the check would accept it, but
the stub is not canonical unless `ld` made it so (tests/run.sh, the
`fa-dso` and `fa-grab` tests, handed to #859). GOT loads lift the body
references among these; the word itself needs the loader's write to it
modelled and checked as well.

An address word naming a shared library's **object**
(`extern int optind; int *p = &optind;`, valid under C17 6.6p7 and p9)
has two cases:

* **The unit also refers to the object PC-relatively** (reads or writes
  it). Then `ld` copies the object into the executable
  (`R_X86_64_COPY`), and the word is a symbolic dynamic `R_X86_64_64`
  against it. Measured: `.quad optind` gives
  `R_X86_64_64 optind@GLIBC_2.2.5` at the word, and the symbol is
  defined in the executable's `.dynsym`, at its copy in `.bss`. The
  executable comes first in the loader's lookup scope, so the loader
  binds that relocation to the executable's own definition, the copy,
  and writes `β + st_value + r_addend` (measured: `p == &optind` at run
  time). The reader therefore treats an `R_X86_64_64` whose symbol is an
  object the executable defines in one of its sections, with global
  binding, exactly as a `RELATIVE` with link-time value
  `st_value + r_addend`: a *bias relocation* (section 3). An absolute
  symbol (`SHN_ABS`) is not one, since glibc adds no bias to it. Nor is
  one that glibc's lookup does not find in the executable: glibc looks
  the symbol up by name there too, with `DT_GNU_HASH` if the executable
  has it (the Bloom filter's two bits, then the bucket's chain, by hash
  and name), else with `DT_HASH` (the bucket's chain, by name), and the
  reader walks the same way to the definition (`Elf.File.lookupFinds`,
  #169's fourth review). Nor is one with `st_value` 0, which glibc
  skips. Version matching is not walked: the relocation names the
  definition itself, whose version entry glibc's `check_match` compares
  with itself, once the reader has required every `DT_VERSYM` index
  above 1 to name a defined version, and the Bloom shift to be below 32
  (#169's fifth review). A version with a zero hash, a name's true hash
  that GNU ld emits, makes glibc look the symbol up unversioned, so a
  relocation naming such a symbol is not a bias relocation (#169's
  fourteenth review). Nor is
  a weak definition: under `LD_DYNAMIC_WEAK` glibc passes over the
  executable's weak definition for a strong one later in the scope (a
  preloaded library's), while the direct references stay at the copy. A
  copy takes the library's binding, so a word holding `&environ`, which
  is weak in glibc, stays refused. Every other symbolic dynamic
  relocation stays refused in our pieces. In the non-PIE link the word
  is the copy's address, resolved by `ld`, and it links as today.
* **No input to the link refers to it in a way that needs a copy.** The
  copy is the link's decision, not the unit's: one other unit whose
  function returns `&optind` PC-relatively makes `ld` copy the object,
  and the first unit's word becomes the copied object's `R_X86_64_64`
  above. When the only references are address words, `ld` makes no
  copy, in a PIE or not (measured: `R_X86_64_64 optind` against the
  undefined symbol, with `-no-pie` too). The object then has no
  definition in the image, so the model's link fails
  (`LinkError.undefinedRef`), as it does today for the non-PIE link.
  This stays unsupported, and is tested as a refusal, with a link whose
  only input refers to `optind` by an address word.

## 3. The link model: placement at the load address

**The trusted link model needed no change for the PIE slice** (PRs 1–3 of
section 8; D5, PIC PR 2, later added `PT_GNU_RELRO` ranges to it, which
move with the pieces). `Link.link` places the
components at the bases it is given. The statements
(`VerifiedCCSpec/Correctness.lean`) quantify over every placement
`bases`, and `Main.LinkedFrom` asks only that each base be a multiple of
its section's alignment. For a PIE loaded at bias `β`, the linked
program `L` the theorems are about is the one placed at the **run-time
addresses**: the link-time base of each piece plus `β`. Everything the
target semantics reads is then at the address the machine uses:

* `Linked.exe`'s labels and Kraken's `rip`-relative operands;
* `Linked.toImage`'s code range and read-only ranges (the `.rodata`
  hull and, since D5, the kept `PT_GNU_RELRO` ranges);
* `InitMem`'s resolved data words, `S + A` with `S` at its run-time
  address, which is what the loader's `RELATIVE` relocations write;
* `Open.image`'s foreign code and visible ranges, and `Open.footprint`;
* `Main.ImageMem`'s symbol addresses.

A non-PIE is the case `β = 0` with its fixed link addresses.

**So the statement text is unchanged.** (Their text did not change for
the PIE slice, nor for D5; D5 changed trusted definitions they reach,
`Link.Component`, `Link.Linked` and `Linked.toImage`, so their
dependency fingerprints, tests/statement-deps, changed with it.)
`Main.RefinesStatement`,
`NoStuckStatement` and `SafeStatement` and their premises
`Open.LinkLoaded` and `Main.ImageStart` keep their text. What changes is
how a produced image discharges them. For a PIE, the premises are
instantiated at `L` placed at its load bias, and the linked-image check
must establish their image-dependent parts at **every** bias the loader
may choose, not only at the link addresses (section 5).
`scripts/statement-deps.sh` should therefore show no change in the
statements' dependencies from the PIE slice. If an implementation PR
finds that a statement must change after all, it stops for Kim's
review.

**What changes in the trusted base** is the loader's part
(docs/TRUST.md, *The dynamic loader*). These facts are trusted, not
checked:

* **Bias** (`Elf.File.BiasOk`). The kernel loads an `ET_DYN`
  executable with a program interpreter at a bias it chooses
  (`load_elf_binary`): it takes a base `A` in the `ELF_ET_DYN_BASE`
  region, randomised, rounds it down to the largest `p_align` of the
  loadable segments (Linux 5.10 on, `maximum_alignment`, which counts
  only powers of two and at least the page), and sets
  `β = ELF_PAGESTART(A − v₀)`, with `v₀` the first loadable segment's
  `p_vaddr`. The reader requires `v₀ = 0` (section 4), as `ld` lays a
  PIE out, so `β = A`: never negative, and a multiple of
  `Elf.File.loadAlign`, the largest `p_align` of the loadable segments
  and at least the page (4096). The kernel maps each loadable segment at
  `p_vaddr + β`, as for `ET_EXEC`.
* **Bias relocations** (`Elf.File.biasRelocs`). Before `e_entry`,
  `ld.so` writes `β + r_addend` (8 bytes, little-endian) into every
  `R_X86_64_RELATIVE` field at `r_offset + β`, whatever the file holds
  there. That includes the leading `DT_RELACOUNT` entries, which glibc
  applies as relative without reading their type: the reader checks that
  each of them is one. It writes `β + st_value + r_addend` into an
  `R_X86_64_64` field whose symbol is an object the executable defines
  (section 2). The other dynamic relocations are as today.
* **glibc uses the bias from `PT_PHDR`.** `ld.so` computes the
  executable's bias from its `PT_PHDR` entry as it walks the program
  headers, and uses it for the entries after it (`PT_DYNAMIC`,
  `PT_INTERP`). When `PT_DYNAMIC` is `PF_W`, it also adds the bias in
  place to the pointer entries of `.dynamic` that
  `elf_get_dynamic_info` adjusts (`DT_HASH`, `DT_STRTAB`, `DT_SYMTAB`,
  `DT_RELA`, `DT_JMPREL` and the like); when it is not, it adds the bias
  on each read instead. Other entries (`DT_INIT`, `DT_INIT_ARRAY`) keep
  their link-time values, and the bias is added where they are used.
  glibc 2.36 reads a zero `DT_RELA` as no table, and rebases a zero
  `DT_STRTAB` or the like to the ELF header; as a conservative policy
  (docs/TRUST.md) the reader refuses a zero value in a PIE for each
  table pointer it reads; the other address tags (`DT_INIT`, `DT_FINI`
  and their arrays) are not constrained this way. The reader requires the first program header to be
  `PT_PHDR`, and, conservatively, a `PF_W` `PT_DYNAMIC` in a writable
  loadable segment (section 4),
  so only the in-place case is trusted: that is a restriction of the
  reader, not a requirement of glibc's. Those writes are to the loader's
  metadata, outside our pieces.
* **The loader's memory.** The reader's loader view stays `toRawImage`,
  read at the link addresses. For a PIE it is the memory at bias 0: the
  file's bytes, except that every bias relocation's field holds its
  link-time value `v`. `ld` writes `S + A` there for a `RELATIVE`, which
  the loader ignores, and 0 for the symbolic `R_X86_64_64` of a copied
  object, so the reader writes `v` itself. The data check compares the
  model with that view. A bias relocation's field in a `@nobits` section,
  which has no bytes to write, is refused. At bias `β` the memory is
  `Elf.dataByteAt R (f.biasRelocs) β`: the byte at `a` is the view's
  byte at `a − β`, except inside a bias relocation's field, which holds
  `β + v`. The code is `Elf.codeByteAt R β`, the view's code byte at
  `a − β`. These definitions are trusted, as `toRawImage` is today. For
  an `ET_EXEC` file the loader's memory stays `R.dataByte` and
  `R.codeByte`.

  The claim is exact for the bytes of our pieces, which are what the
  check models (`Link.InitMem`). The loader also writes foreign bytes
  (`R_X86_64_COPY`, `GLOB_DAT` and `JUMP_SLOT` fields, the adjusted
  `.dynamic`), at bias 0 as at any other. Those keep today's
  assumptions: they are mapped, and their contents are the
  environment's.

The kernel is trusted to choose a `β` that keeps the image in the
canonical lower half and apart from the stack. `Link.LinkLoaded.pieces`
and `X64.Loaded` already ask both, and they stay premises.

## 4. The reader: what a PIE may ask of the loader

`Elf.File.toRawImage` accepts an `ET_DYN` file as a PIE only when all
of these hold:

* it has the psABI's interpreter, `PT_DYNAMIC`, and `DF_1_PIE` in
  `DT_FLAGS_1`. An `ET_DYN` without `DF_1_PIE` is refused: it may still
  run as an executable, but the marker, which GNU ld gives every PIE, is
  what tells a PIE from a shared library, so the reader requires it
  (#169's thirteenth review). So is one without an interpreter
  (`-static-pie`, which relocates itself). These are the rules for a
  PIE; since PIC PR 4a an `ET_DYN` file without an interpreter or
  `DF_1_PIE` is read as a shared object, by section 10's rules;
* eager binding, as today;
* its first program header is its one `PT_PHDR`, matching the table as
  today, so glibc has the bias before it reads any address from a
  program header;
* its dynamic section is in a writable loadable segment, whether or not
  it has `DT_DEBUG`, and its `PT_DYNAMIC` is `PF_W` (`ld`'s `RW`);
* no address-valued dynamic tag (`DT_PLTGOT`, `DT_HASH`, `DT_STRTAB`,
  `DT_SYMTAB`, `DT_RELA`, `DT_JMPREL`, `DT_GNU_HASH`, `DT_VERSYM`,
  `DT_VERDEF`, `DT_VERNEED`) is 0;
* the first loadable segment's `p_vaddr` is 0, so that the kernel's
  bias is the base it chose: a multiple of `Elf.File.loadAlign` (at least
  the page), and not negative;
* `loadAlign` is at most `2 ^ 30` (`Elf.File.pieAlignMax`): the kernel
  rounds its base down to it, and a larger alignment (up to `2 ^ 47`)
  can round every base down to 0, below `mmap_min_addr`, so that the
  program does not start (#169's fourth review);
* every loadable segment's pages end by `2 ^ 44` (`Elf.File.pieSpan`):
  the kernel's base for a PIE is at most `ELF_ET_DYN_BASE`
  (`0x555555554aaa`) plus a random offset below `2 ^ 44` (at most 32 bits
  of pages, `arch_mmap_rnd`), so every segment then ends below
  `0x755555555000`, under `2 ^ 47` and the stack (`BiasOk`). A segment
  ending at `0x400000000000` passes the link-time bound of `2 ^ 47` but
  not the model's run-time one, and the check refuses it. That is the
  model's bound, not a Linux limit: with four-level paging the kernel
  cannot map such a segment at a randomised base near `ELF_ET_DYN_BASE`
  (it would cross the `2 ^ 47` user space), but with five-level paging
  it may map one there (#169's twelfth review);
* the dynamic relocations allowed today, plus `R_X86_64_RELATIVE` with
  no symbol. Its field is 8 bytes, under the same rules as the others
  (see `File.dynRelocErrors`). A bias relocation's field (a `RELATIVE`
  one, or a symbolic one that resolves to the PIE itself) must also
  hold file bytes, not lie in a nonempty `SHT_NOBITS` section of the
  view, ours or foreign: the reader's view at bias 0 writes its link-time
  value into the section's bytes (`RawSection.withBias`), which a
  `@nobits` section has none of. The restriction follows the check's
  classification (`isBiasRelocIn`), which is conservative, not where
  the loader finally binds the symbol: a symbolic relocation the check
  does not classify as a bias relocation may write zero-filled storage
  even when glibc binds it to the PIE itself (a weak copied object,
  which `selfObjectIn` leaves out, `LD_DYNAMIC_WEAK` unset); one the
  check classifies as a bias relocation is refused there (#169's
  nineteenth, twentieth and twenty-second reviews). `DT_RELACOUNT` occurs at
  most once (glibc keeps the last one, the reader's `tag` the first),
  and is at most the number of leading `RELATIVE` entries of `DT_RELA`.
  `DT_RELR` and `DT_TEXTREL` stay refused;
* the rest of the loader-view checks are unchanged, read at the link
  addresses: the segments, the permissions, the program-header table,
  `PT_GNU_RELRO` and the `.dynamic` placement.

Everything else is refused with a reader error naming it. That covers
`R_X86_64_IRELATIVE`, thread-local dynamic symbols and TLS dynamic
relocations (another object's `PT_TLS` is accepted: *Foreign
thread-local storage* in `Target/Elf.lean`), lazy binding and text
relocations. The
retained relocations (`--emit-relocs`) are not required, in a PIE as in
a non-PIE: the check compares the image's bytes with the model, and uses
the retained relocations it finds only to refuse unsupported static
relocation types in our pieces (`ImageCheck.relocProblems`). The driver
keeps them (`-Wl,--emit-relocs`), as it does today. A PIE without them
passes the check (measured).

The lookups are read once per symbol (`selfObjects`), but each one
reads the symbol's name (its hash, `lookupStart`, and the walk's keys,
`lookupWalk`), as the check's other per-symbol name tests do. So on a
file whose `N` dynamic symbols share one name of length `L` at a single
string-table offset, the check takes time of the order of `N * L`, not
linear in the file's size. This bounds only its running time, on crafted
files, not what it accepts. GNU ld gives each name one entry, apart from
a few versioned ones (the coordinator, on #169's twenty-third review).

## 5. The linked-image check of a PIE

The check runs once, on the file at its link addresses (`β = 0`, where
`objdump` lists it), and must give the premises' image-dependent parts
at every admissible `β`. It adds four rules to the milestone-3 check,
each with its own `ImageCheck.Problem` and its own mutant:

1. **Our code is position-independent** (`absCode`). Every relocation the
   encoder makes for an instruction of ours is PC-relative (`pcRel`:
   `S + A − P`), never absolute (`R_X86_64_32`, `_32S`, `_64`). Then
   the encoding at the model's addresses shifted by `β` is the encoding
   at link time, since `S + β + A − (P + β) = S + A − P`, and the range
   checks are the same. `ld` refuses the narrow absolute code
   relocations (`R_X86_64_32`, `_32S`) in a PIE against a symbol that
   needs rebasing. An `R_X86_64_64` in code (`movabs $sym`) against such
   a symbol it links, with a dynamic relocation of the code and
   `DT_TEXTREL`, which the reader refuses before the check runs. Against
   an absolute symbol (`SHN_ABS`, say from `--defsym`), `ld` resolves
   `movabs $sym` statically: no dynamic relocation and no `DT_TEXTREL`,
   only the retained `R_X86_64_64` under `--emit-relocs`. So the absence
   of `DT_TEXTREL` does not establish the rule; the rule is checked on
   our units' encodings, not inferred from the dynamic section. It is
   exercised directly on hand-built models (`Target/ElfTests.lean`).
   Our emission satisfies it by construction (section 1): lean-cc emits
   no `movabs $sym`.
2. **Every absolute data word of ours is relocated, and nothing else of
   ours is** (`relative`). Every data word of our pieces whose value is
   `sym + off` (`wordShape .abs`) is 8 bytes: a narrower one
   (`.long sym`, `R_X86_64_32`) is refused, since no loader relocation
   fits it. For each such word there is exactly one bias relocation
   (section 3) whose field is that word, with the word's value at link
   time as its link-time value. No bias relocation's field meets our
   pieces anywhere else, and no other dynamic relocation's field meets
   them at all, which is today's rule. Constants, label differences and
   PC-relative words need no relocation: they are the same at every
   bias.
3. **The bias keeps our alignment** (`biasAlign`). The alignment of each
   of our sections (`ObjSection.align`), and of each foreign object our
   units declare (`Open.declsFit`'s alignments), divides
   `Elf.File.loadAlign`. With the trusted bias rule, every
   section base stays a multiple of its alignment at every `β`
   (`Main.LinkedFrom`), and every declared object stays aligned.
4. **Every piece ends inside the loadable segments** (`beyondLoads`).
   Each piece of the model, ours or foreign, ends by the end of some
   loadable segment's pages. The trusted bias rule keeps the segments
   below `2 ^ 47`, so the pieces stay in the canonical lower half at
   every `β` (`Linked.wfErrors`). A piece with bytes lies in a section
   inside a segment anyway; the rule also covers the empty ones.

**The proved transfer** (`PieTransfer.checkFile_nil_at`): if
`checkFile` passes on a PIE, then for every `β` that `BiasOk` admits (a
multiple of `loadAlign`, with every loadable segment ending at most at
`2 ^ 47` after the shift), the conclusions of `checkFile_nil` about the
program at its addresses hold at `β` (`AtBias`; not the checker's own
results at the link addresses, nor the foreign arities' agreement with
the declarations, which does not depend on the placement).
Here the model is `L.rebase β`, every piece placed at its link-time base
plus `β`, ours and foreign alike, and the memory is `Elf.dataByteAt` and
`Elf.codeByteAt` at `β`. Each conclusion is a lemma:

* `Linked.addr` shifts by `β`. Resolution, the layout order, the
  duplicate labels, the content and opacity rules and the modifiers do not
  depend on the addresses, so `wfErrors` holds at `β` given the
  canonical bound;
* `InitMem` holds at `β`. A byte of ours outside every bias
  relocation's field is the view's, unchanged, and so is its model value
  (constants, differences, PC-relative words: rule 2 says no bias
  relocation's field is there). An address word's field is that of its
  one bias relocation, and holds `β + v`, with `v` the relocation's
  link-time value: `r_addend` for a `RELATIVE`, `st_value + r_addend`
  for a copied object's `R_X86_64_64` (`Elf.File.biasRelocs`). By rule 2,
  `v` is the word's model value at link time, so `β + v` is its model
  value at `β`;
* the encodings of our instructions are unchanged (rule 1), and the code
  bytes are unchanged, since no dynamic relocation meets code;
* the boundary's addresses, `Fetch` at the exports, the entry point, the
  segments' page ranges, the code range, the `.rodata` hull (its ends,
  when there are `.rodata` pieces; with none it is `(0, 0)` and covers
  no byte at any `β`) and `0 < base` all shift by `β`, and no writable
  or executable segment meets the shifted `.rodata` hull
  (`AtBias.segRo`). The `PT_GNU_RELRO` ranges (D5) shift with the
  link itself: `AtBias.link` is the link of the rebased components,
  whose kept ranges are the link-time ones moved by `β`
  (`PieTransfer.Rebase.relroKept_rebase`); that the loader protects them at
  `β` is the trusted loader fact of `docs/TRUST.md`. `Open.objsFit` does not depend on addresses;
  `Open.declsFit` holds by rule 3;
* the read-back by the decoder and by `objdump` is checked at the link
  addresses only, where `objdump` lists the file (its rows are indexed by
  their printed addresses, and direct branches print link-time
  targets). What it establishes there, that the instructions are the
  bytes, is carried to `β` by the encoding lemma of rule 1, not by
  running the read-back again.

The non-PIE check is the case where the file is `ET_EXEC` and only
`β = 0` is admitted. Its conclusions are unchanged, but the reader's
validation, shared by both kinds, is stricter, so some `ET_EXEC` files
it accepted before are now refused: `PT_LOAD` headers out of address
order, a `DT_GNU_HASH` Bloom shift from 32 to 63, `DF_1_PIE` in
`DT_FLAGS_1`, and a nonzero `DT_RELACOUNT`; and the full image check
(not the reader, so not `--loader-only`) refused an object of size 0
starting in `PT_GNU_RELRO` (a PIE's `__dso_handle` that the units did not
mention and the reader modeled as 8 bytes, its raw `st_size` 0, was
exempt, and, just before #550, by `f.isPie`, any `ET_DYN` file's; one
whose modeled size stayed 0 was not, nor an `ET_EXEC` file's;
since #244's foreign-RELRO PR the object predicate of `Problem.relro`
refuses only objects our units mention, in either kind, while a range a
writable extent meets is still dropped and refused when the link
otherwise succeeds, `relroDropped` (a writable extent in `.rodata` is
refused first, `readOnlyObject`);
docs/TRUST.md, *The dynamic loader*)
(#169's twenty-fourth review).

## 6. The driver

Status: implemented (PR 3).

GCC's own default depends on how it was configured: Ubuntu's gcc, which
the CI runs, links PIE by default (`--enable-default-pie`), and this
host's (Amazon Linux 2023) does not. **`lean-cc` follows the host gcc's
default**, as `gcc` does on that host, so that `CC=lean-cc` builds what
the host's builds expect and links the host's plain `gcc -c` objects
(an object compiled `-fno-pie` may hold absolute relocations, such as
`R_X86_64_32` for an address in a 32-bit immediate, that a PIE link
cannot resolve, though one without them links). The default is therefore
host-dependent. The driver reads the compile default, when the
frontend compiles or checks C without a code-model flag (not for `-E`,
`-M` or `-MM` alone, which run gcc directly; #187's fifteenth review),
from the preprocessor (`gcc -E -dM`'s `__pie__`, `__PIE__`, `__pic__` and
`__PIC__`: `Driver.hostPieLevel`, `Options.hostPieLevel`). It
does not read the link default: the link gets no `-pie` or `-no-pie` of
the driver's, so it is gcc's own, and the check reads the kind from the
image: its ELF type and its marker `DF_1_PIE` (in `DT_FLAGS_1`). An
`ET_DYN` image with the marker is a PIE; an `ET_EXEC` image without it
is not; an `ET_DYN` image without it is refused as an executable (a
shared object is read by section 10's rules since PIC PR 4a, and the
driver links one only under `-shared`, PIC PR 6b's separate path), and
so is a fixed-address `-pie` link, which GNU ld makes an `ET_EXEC` with
the marker (`docs/DRIVER.md`; #187's sixth, twenty-eighth and
twenty-ninth reviews). A `specs` file
may set the two defaults apart (#187's third and sixth reviews):

  * code compiled for a PIE (our level 1 or 2, or a foreign `-fpie`
    object) linked into an `ET_EXEC` is fine: position-independent code
    runs at a fixed address too;
  * code compiled for a non-PIE executable linked into a PIE is the
    dangerous case, and never yields a binary silently. For a fixed elaborated unit and tag our own code is
    the same under every PIE level (section 1; the `pic` model of
    `-fpic`/`-fPIC` adds own-unit aliases), takes addresses
    RIP-relative and holds 8-byte address words, so it links into a PIE
    and is checked under the PIE rules. A foreign `-fno-pie` object with
    an absolute reference that a PIE cannot hold (`R_X86_64_32S`, say)
    fails the link (ld: "relocation ... can not be used when making a
    PIE object"), and ld leaves no output. What reaches a PIE is held
    to the PIE rules (sections 2 and 3): a text relocation
    (`DT_TEXTREL`) or a dynamic relocation of a type the reader does not
    accept is refused, and our code may have only PC-relative
    relocations. An 8-byte absolute
    address in foreign data (`int *p = &x;` in a `-fno-pie` object, an
    `R_X86_64_64`) is supported: ld turns it into an
    `R_X86_64_RELATIVE` or symbolic dynamic relocation, which the
    loader applies (#187's eighth review). `tests/run.sh` fakes this
    mismatch through a `gcc` wrapper first on `PATH`.

Then:

* a link with the host C library gets `-Wl,-z,now -Wl,--emit-relocs`
  (`Driver.hostLinkArgs`, `CheckImage.dynLinkFlags`) and is checked. A
  user's `-pie` or `-no-pie` (the last of them wins, as today,
  `Driver.effectivePie`) selects the kind, also checked. The PIE is
  no longer among the links outside the check (`Driver.uncheckedReason`).
  A user's `-static` overrides `-pie`, as in GCC, and stays outside the
  check;
* a freestanding link (`-nostdlib`) stays static and non-PIE. A hosted static
  PIE relocates itself before `main` (the C library's startup), which nothing models, so
  `-static-pie` stays refused, and `-pie` with `-nostdlib` is refused as
  today;
* `-fpie`/`-fPIE` and `-fno-pie` select the preprocessor's
  `__pie__`/`__PIE__` (1 or 2, as gcc defines them), and
  `__pic__`/`__PIC__` likewise (since PIC PR 6a, `-fpic`/`-fPIC` define
  `__pic__`/`__PIC__` alone, the code model then `pic`: section 10).
  Without any of the eight code-model flags the macros follow the
  host gcc's compile default, read with `gcc -E -dM` apart from its link
  default (a `specs` file may set the two differently): 2 under a
  default of `-fPIE`, 1 under `-fpie`, undefined under `-fno-pie`
  (`Frontend.pieMacros`, `Driver.hostPieLevel`; the host preprocessing
  pass gets no code-model flag but the user's, so it starts from the
  same predefined PIE macros, `Driver.hostBaseline` (how a unit then
  uses them can differ with the other predefined macros, docs/DRIVER.md),
  unless a `specs` file or a header gcc
  alone includes changes the value or the definedness of one of the
  macros, the restriction below). The default is read with the target
  baseline alone, in one probe that reads no header (`-nostdinc`), the
  four macros' replacements compared exactly (`1` in all four, `2` in
  all four, or none). A `specs` file that selects the code
  model by another option of the invocation, or a header gcc's
  preprocessor alone includes (its implicit `stdc-predef.h`) that
  defines, redefines or `#undef`s one of the macros, is an unsupported toolchain
  setup that the probe does not detect (docs/DRIVER.md, *Known
  restriction*; the coordinator, on #187's twelfth review; #324). Beyond the macros, the flags
  select `Opts.codeModel` (`CUnit.codeModelOf`: `pie` at a PIE level above 0,
  else `pic` at a PIC level above 0, else `nonPic`; PIC PRs 3 and 6a)
  and the levels the unit record holds: for a fixed elaborated
  unit and tag `nonPic` and `pie` give the same code (section 1), while `pic`
  adds its local aliases (section 10, D1), though
  a source that branches on these macros compiles the branch the
  macros' values select (its level's, unless an override such as
  `-U__PIE__` changes them). `-fpic`/`-fPIC` were refused until PIC PR
  6a, which accepts them for executables under the `pic` model (section
  10, PR 6's status); PIC PR 6b's checked `-shared` link takes only `pic` units;
* a configure-time probe that links a `-fno-pie` object of ours into a
  PIE, or the other way round, links: the code-model flags never stop
  our objects linking into either kind of executable. They are not
  identical: a source that branches on the PIE macros compiles a
  different branch, and the unit record stores the level, which the
  check replays (#187's sixth review). The check of a PIE may still
  refuse a link that passes with `-no-pie`: the PIE's relocation
  restrictions (sections 2 and 3) refuse some address words of ours
  that a non-PIE accepts, such as section 2's example, an initializer
  `&environ` (a valid C17 address constant, 6.6p7 and p9) in a unit
  that also reads `environ`. Such a program links checked with
  `-no-pie` (#187's ninth review).

## 7. Tests

Each implementation PR links with GCC's toolchain and runs the result:

* `tests/link-image.sh` gains PIE fixtures. `dynMain`, and the
  `addr-data` fixture's lean-cc units (8-byte address words in `.data`;
  `demo`'s `.long` word is an `R_X86_64_32`, which `ld` refuses in a PIE,
  as rule 2 does), also with `-z ibtplt`, are linked by gcc with `-pie
  -Wl,-z,now,--emit-relocs` and checked. So is a unit holding the
  address of a copied object (`int *p = &optind;` with a direct use of
  `optind`, section 2). `addr-data` is also linked without
  `--emit-relocs` and checked in full, and its changed addend refused
  there too. `dynMain`, `addr-data` and the copied object's
  PIE each run twice with randomisation, and the two runs' `AT_ENTRY`
  (`LD_SHOW_AUXV`), so their biases, must differ when ASLR is on. Each
  also runs under `setarch -R` (no randomisation) where the host allows
  it. A unit that only takes the address is refused;
* corruptions, each refused for its reason: a `RELATIVE` addend changed,
  a `RELATIVE` moved off our word (so none relocates it) and onto a
  constant of ours, and, passing, a `RELATIVE`'s field in the file
  changed with its addend kept (the loader writes `β + r_addend`
  whatever the file holds, so the reader uses the addend, not the file's
  word), a `DT_RELACOUNT` larger than the leading relative
  run or given twice, a missing or late `PT_PHDR`, `DF_1_PIE` cleared
  (the marker missing), no interpreter (a static PIE), and a text
  relocation (`movabs $sym` in code). A read-only dynamic section in a
  PIE is refused on hand-built files (`ElfTests.pie_loader`), not on a
  linked one (#169's twenty-first review). Rules 1
  and 3 cannot be reached from lean-cc's output (it emits no absolute
  code relocation, and `loadAlign` is at least the page, above any
  alignment our units ask), so they are tested on hand-built models;
* `Target/ElfTests.lean`: the reader's PIE parts on a hand-built file
  (with a segment ending past `pieSpan`, `pie_span`),
  the bias relocations, the view at bias 0 and the memory at a bias
  (`dataByteAt`), and the four rules on hand-built models. The transfer,
  `checkFile_nil_at`, is a theorem (`Target/PieTransfer.lean`), checked
  by the kernel rather than evaluated;
* `tests/run.sh`: the two-unit fixtures linked by the driver by default
  (the host gcc's kind) and with the opposite flag, both checked, and
  run. A gcc wrapper first on `PATH` fakes each default: the compile
  default for the `gcc -E -dM` probe and every compiling run, the link
  default for every run that links. The macros, the host
  preprocessor's and the frontend's, and the checked link follow it
  both ways; the two defaults set apart give the cases of section 6. The
  driver links each fixture's lean-cc unit with the other unit's gcc
  `-fPIE` object, both ways round, under `-fvcc-require-image-check`,
  as the host's kind and with `-pie` and `-no-pie`; `gcc -pie` links the three combinations of
  lean-cc and gcc `-fPIE` objects, unchecked, and checks that none has a
  text relocation.
  The all-gcc executable is the output reference: it has no unit for
  the check, so the driver refuses that link under the flag
  (`Driver.linkRefusal`).

## 8. The PR series

1. This note, and emission's placement of read-only objects holding
   addresses in `.data` (section 1, `Proof/Emit/Tests.lean`
   `globalKind_cases`). `tests/run.sh` links every two-unit fixture's
   lean-cc objects with `gcc -pie -Wl,-z,now`, alone and with a gcc
   `-fPIE` unit in either position, checks that there is no text relocation, and runs the
   result. A new fixture, `tests/fixtures/addr-data`, holds address
   words. No trusted change.
2. **TRUSTED**: the reader's PIE view (section 4), the loader's memory
   at a bias (`dataByteAt`, `codeByteAt`, `biasRelocs`) with
   docs/TRUST.md's loader facts (section 3), and the check's four rules
   with `checkFile_nil_at` (section 5), with the `tests/link-image.sh`
   fixtures and one mutant per new rule.
3. The driver (section 6): the host gcc's code-model default, `-pie`
   and `-no-pie`, the macros, the checked PIE link, and docs/DRIVER.md.

PIC shared libraries (`-fpic`, `-shared`) are section 10, with their own
PR series.

**`PT_GNU_RELRO` in the model** (the coordinator, on #169's eighteenth
to twentieth reviews; done in PR 2 of the PIC series, D5). The image check
gives the foreign component its nonempty candidates
(`Component.relro`, from `ImageCheck.relroRanges`), and `Link.link` keeps
each nonempty range that meets no other component's piece and no object our
units may modify (`Linked.relroKept`, into `Linked.relro`).
`Linked.toImage`'s `readOnly` includes the kept ranges besides the
`.rodata` hull, so that the model refuses there an environment's
announcement of writable storage (`EnvOp.alloc`, a positive span,
`Open.Ops.alloc`), which the process's protection would contradict; a
foreign function may still return a pointer into those pages, to a
const object, which is no such announcement (docs/TRUST.md). In a
checked executable the caller can test such a pointer against null and
compare it for equality (C17 6.5.9p6); reading the object needs a
source block for it, which a foreign unit's local object does not
have (docs/C-SEMANTICS.md, *Restrictions*,
8); and an object symbol of the model's symbol table (`L.symbols`,
global and weak ones) whose recorded extent meets the range was
refused even when our units only read it (`dynamicProblems`, settled on
this PR, with a `__dso_handle` exception). Since #244's foreign-RELRO
PR the object predicate of `Problem.relro` refuses only an object our
units mention there, with the size-0 cases, and a range a writable
extent meets is still dropped and refused when the link otherwise
succeeds (`relroDropped`; a writable extent in `.rodata` is refused
first, `readOnlyObject`); its full
rule is in docs/TRUST.md, *The dynamic loader*. The link drops
rather than refuses: Theorem 1 proves that the
link succeeds for every foreign set `ForeignFor` allows, given the
premises on our units and their placement (`Placed`). The full
linked-image check (`--unit`, `--c-unit`, a standalone `--check-image`
replaying the file's unit records, the driver's; `--loader-only` builds
no model) refuses every image whose model dropped a range (`ImageCheck.modelWith`,
`Problem.relroDropped`), so a checked image drops none (docs/TRUST.md, *What the open target
semantics assumes of the environment*). `ImageCheck.dynamicProblems` can refuse such
images too, but reads the objects' extents from the file's symbols,
which in `--unit` (no `Open.objsFit`) may be shorter than our units'
declarations.

## 9. Decisions

Taken for milestone 6 (the coordinator, on #169), with what each leaves
open:

1. **The driver's code model is the host gcc's default** (decided on
   PR 3, refining the first decision, "PIE by default, as GCC does").
   This host's gcc does not default to PIE, and a fixed PIE default
   broke plain `gcc -c` objects there. A hosted link is the kind gcc
   links by default (a PIE on a PIE-default host; the driver adds no
   `-pie` or `-no-pie`, section 6), with `-Wl,-z,now -Wl,--emit-relocs`
   for a final hosted executable link when the driver compiles C in it or finds unit records among its
   inputs (a link of foreign objects alone gets neither flag; its `-o`
is docs/DRIVER.md's default-output rule). The user's `-pie` or `-no-pie` selects the kind
   it names, and both kinds are checked, for a hosted link within the
   check's scope: `-static` overrides `-pie` and stays outside the
   check, as does an effective `-z lazy` (section 6). A freestanding executable link of the driver's
   units is static and non-PIE (section 6); a foreign-only one keeps
   GCC's kind.
2. **The GOT is deferred to the PIC slice.** Our code makes no GOT
   accesses: calls go through the PLT, and an object's address comes
   from a copy relocation (section 2). The resulting refusals are
   documented where they arise: an address-only reference to a shared
   library's object with no copy in the link (`LinkError.undefinedRef`),
   a weak or `SHN_ABS` copy, and a symbolic `R_X86_64_64` relocation
   of one of our address words whose definition glibc's lookup does not
   find in the PIE, even with the symbol in `.dynsym`: it is then no
   bias relocation (`Elf.File.selfObjectIn` requires the lookup,
   `lookupFinds`), so it stays among `symbolicTargets` and is refused
   where its field meets our pieces (#169's eighteenth review; a PIE
   whose address words have only `R_X86_64_RELATIVE` relocations needs
   no lookup table). The GOT is designed once, for the PIC work, but
   not in its first slice. Section 10 makes the first checked PIC
   slice PLT-only (no GOT access in our code, D2 and D3), and GOT
   lowering is a later slice of its own (section 10, *The PR series*).
3. **Read-only objects holding addresses go in `.data`** for every code
   model (section 1). A machine store our code emitted into such an
   object (a write through a cast, undefined under C17 6.7.3p7 (N1570's p6)) is to a
   page that is writable at startup in the checked layout, where the
   same store into GCC's `.data.rel.ro` would fault once the loader has
   protected its `PT_GNU_RELRO` pages (GCC may also remove the store). Emitting our own objects into `.data.rel.ro`, which adds a
   section kind to the link model, stays deferred (`const` pointer
   initialisers are in the intake already, section 1). The trusted loader fact
   (the `mprotect` after relocation) and the checked file's
   `PT_GNU_RELRO` pages in `Image.readOnly` are in already (`Linked.relro`,
   D5, PIC PR 2); our own objects are not yet emitted there.

## 10. PIC shared libraries

The second slice of milestone 6, designed after PIE landed (#187) and
ruled by the coordinator (decisions D1 to D5 below). It builds a shared
library from our units, `-fpic` or `-fPIC` and `-shared`, and checks the
image as one.

What this section fixes is the design: decisions D1 to D5, the PR
series, the scope and the refusals, the trust boundary, and the shape of
the theorem, its contract and its profile. The exact check
specifications and fixture lists below (the per-rule sub-checks, the
named fixtures and mutants, in the model description and in the series'
items 4 to 6) are non-normative. They are the starting checklist of the
PR that owns them, PR 4 for the reader and the check unless an item
names another, and that PR may refine, merge or replace them.

### What a shared library is in the model

* **The image** is an `ET_DYN` file without `DF_1_PIE` and without
  `PT_INTERP`, which `ld.so` maps at a bias of its choosing, as a
  `DT_NEEDED` dependency or through `dlopen`. `e_entry` is not
  validated as a startup address. `DT_SONAME` is optional. The
  reader's `Elf.File.dynamicErrors` refuses tags outside `knownTags`,
  and since PIC PR 4a accepts `DT_SONAME` besides them in a shared
  object, with its offset checked to name a NUL-terminated UTF-8 string
  in `DT_STRTAB` (within `DT_STRSZ`; UTF-8 is the checker's restriction), and a fixture links with
  `-Wl,-soname,libfoo.so.1`.
* **The bias** is handled as for a PIE (sections 3 to 5), with the
  same `R_X86_64_RELATIVE` relocations, view at bias 0, and relocation
  and encoding lemmas. The transfer did not carry over unchanged:
  `AtBias.entry` asked for executable bytes at `e_entry`. A GNU ld shared object
  has `e_entry = 0` by default, but not always: `gcc -shared -Wl,-e,f`
  puts `f`'s address there. Since PIC PR 4b the library's transfer does
  not read the entry, whatever its value: `AtBias.entry` holds of an
  executable (`isShared = false`), and `PieTransfer.checkFile_nil_at`
  covers every `isPie` file that passes the full check, at every bias
  `BiasOk` admits (for a shared
  object, a multiple of the page). A fixture links with a nonzero
  `e_entry` outside every loadable segment (`-Wl,-e,0x12345678`): the
  library passes the check and loads and runs normally
  (`tests/link-image.sh`), which shows that no executable bytes are
  required at a nonzero entry either. The bias
  is a `Nat`, as for a PIE: the check carries over the PIE requirement
  that the first loadable segment's `p_vaddr` is 0 (section 4), so
  that a mapping address is the bias plus a link-time address and is
  never below it. A library whose first `PT_LOAD` starts above 0, which
  `ld.so` could map below its link-time base, is refused, and a
  refusal fixture links one (`-Wl,-Ttext-segment=` with a nonzero
  base). Its bias premises (every `PT_LOAD` mapped at one
  page-aligned bias, the relative layout kept) come from `ld.so`'s
  mapping of a shared object, a loader fact in docs/TRUST.md, not from
  the kernel's loading of an executable that the PIE argument uses.
  The loader fact is page alignment only. `PieTransfer.dvd_bias`'s
  premise was stronger (the bias a multiple of `Elf.File.loadAlign`,
  which comes from `PT_LOAD`'s `p_align` and is 2 MiB in an ordinary
  GNU ld link with a 2 MiB maximum page size); since PIC PR 4a it is
  stated over `Elf.File.biasAlign`, the page for a shared object. Upstream glibc 2.34
  guarantees no more than a page for a shared object. A `dlopen` probe on
  this host's 2.34 build once returned a 2 MiB-aligned address, but one
  such address is consistent with page-only alignment, and the build now
  installed (`glibc-2.34-231.amzn2023.0.8`) maps `PT_LOAD` with page
  alignment and checks page congruence without reading `p_align`; the
  probe established nothing beyond the page. So the library check does not rely on `loadAlign`.
  It checks directly that every alignment a compiled piece requires
  (the alignments `ImageCheck.biasAlignProblems` reads) divides 4096,
  and the transfer uses that fact with a page-aligned bias. A fixture
  with an over-aligned piece is refused. It is a checker-level fixture,
  with a synthetic compiled piece that requires 8192-byte alignment,
  and it asserts the bias-alignment diagnostic. A C object with
  `_Alignas(8192)` would not reach the check, since `Slice.checkAlign`
  refuses it first. Separately,
  the check requires each `PT_LOAD`'s `p_align` to be a positive
  multiple of the page size, as upstream glibc 2.34's `dl-load.c` does
  before it maps a shared object (a distribution build may check page
  congruence alone, as this host's does; the rule is then the checker's
  own). `Elf.parseSegment` allows `p_align = 1`, and 0,
  when the address and offset are page-congruent. Upstream glibc 2.34
  refuses `p_align = 1` in a shared object. It does not refuse 0
  outright: it
  masks the difference of address and offset with `p_align - 1`, so a
  segment with equal address and offset passes. Refusing 0 is the
  checker's own, stricter requirement. The refusal fixture covers both
  1 and 0.
* **The environment's return label.** The check of an executable takes
  the environment's return label from the file (`CheckImage.envRetFor`:
  `__vcc_env_ret`, else `_start`, which `ImageCheck.modelWith` requires
  in the file). An ordinary shared object has neither: since PIC PR 4a
  the standalone check takes `_fini` for one (`CheckImage.sharedEnvRet`),
  unless `--env-ret` names a label or the image defines `__vcc_env_ret`,
  and the driver's `-shared` (PR 6b) passes `_fini` whatever the image
  defines; that
  is the checker's executable-style link, while the statement's `.lib`
  link takes a fresh label (`Link.link_lib_envRet`). Dropping the lookup is not
  enough: `Link.link` requires `envRet` to label a foreign `.text`
  piece, and `Link.LinkLoaded` inherits `X64.Boundary`, which requires
  the resolved `envRet` in the code range. A model-only foreign `.text`
  piece standing for the caller's code does not work either. It would
  stretch the image's code hull (`Linked.toImage` takes the hull of
  every `.text` piece) across mapped data, failing
  `ImageCheck.segmentProblems` and `X64.Loaded.code`. Left out of the
  hull, it would still be in `Open.image`'s `foreignCode`, whose ranges
  `Open.Boundary.foreignInCode` requires inside the hull. So the library
  profile keeps the return label apart from the loaded pieces. There
  is no single return address for a library. A constructor's call and
  a later host call push different ones into the same loaded instance,
  and `Open.lts` already takes each call in's own return address
  (`ForeignRet`, which may differ for every call in; docs/TRUST.md) and
  does not use the milestone-2 `envRet`. So the validity premise is
  stated per call, for that call's actual return address. Any `envRet`
  that the legacy loading model still needs is a placeholder, not a
  piece of the link, and nothing in the library guarantee reads it.
  The static link premise drops the return label: `LinkedFrom` goes
  through `Link.link`, and Theorem 1's `ForeignFor.envRetLabel`
  (`VerifiedCCSpec/Correctness.lean`) asks for it in a linked foreign
  `.text` piece, which a library has no distinguished one of. For the library
  profile neither `Link.link` nor `ForeignFor` asks for a return label,
  and the rest of their premises apply unchanged. Theorem 1's
  totality, which is decided at static link time with no loaded image
  and no caller, therefore needs no return-address or run-time loading
  facts. It keeps its static placement premises (`Placed`: the linked
  pieces' non-overlap and the canonical address bound). The validity of
  each call's return address is a premise of the call-in boundary,
  which has the load bias and the segment mappings. It keeps both of
  `ForeignRet`'s branches. The address may be in the environment's code
  outside the image (outside every piece and `PT_LOAD`, the library's
  `EnvCode`), or in foreign code inside it, which in a first-slice
  library means an authenticated CRT object's code. The second branch
  is needed: `_init` calls a dependency's `__gmon_start__` hook, which
  can tail-call an export and leave `_init`'s return address in the
  library's own CRT code on the stack. That return address is the
  environment's, so the call is covered, not excluded. It replaces the boundary's requirement
  that `envRet` lie in the code range. `foreignCode`, the hull and the loaded-piece checks
  see only the real pieces. This changes both the link and the loading
  premises, so it is part of the D4 statement. PR 4's check relies on
  that shape, so PR 4's report (each PR is reported before it starts)
  puts it to Kim with the D4 shape, under PLAN.md's review gate for
  the main theorems' statements. A
  `gcc -shared -Wl,-z,now,-z,relro -Wl,-Bsymbolic-functions` link, with
  no custom entry or return label, is among the fixtures (plain
  `gcc -shared` sets neither `DF_BIND_NOW` nor `DF_1_NOW`, so the check
  refuses it). The loaded runs (tests/link-image.sh) use the dependency,
  pointer and `e_entry` fixtures, linked with the same flags (the
  `e_entry` one also with `-Wl,-e,0x12345678`, an entry its run shows is
  not used), not `plain.so` itself: an executable
  opens each, calls an export and gets the result back, a loaded
  call-and-return trace, not only the checker's acceptance.
* **The environment calls our entries.** The executable, the other
  libraries and `ld.so` are the environment. The existing statements
  already start with the environment in control (`ImageStart`,
  `Open.init`, `Open.lts`); `ImageStart` relates the source's startup
  memory to the loaded image, not to a call of `main`. The environment
  calls into our units as the open boundary lets it for an executable,
  as the source's sharing contract allows (`C.CallInTarget`). D4 targets
  whichever boundary the executable profile has when PR 5 lands, and
  adds no gate of its own. Since AbiMatch's PR C2c
  (docs/design/ABI-MATCH.md) that is `Open.lts` without an entry list
  (it had `Open.entriesOf`: our non-variadic functions whose signatures
  fit in registers): the machine admits a call in at any address of our
  text, and a call at a non-entry or with a signature it does not cover
  is a source-side contract violation (if its operations are admissible:
  a read that disagrees with memory before any violation makes the
  response impossible). The library profile then follows that rule and
  does not restore the entry list as a machine gate. That is a function with external linkage, or one
  with internal linkage whose address has escaped, and not an unescaped
  `static` function. The ELF exports are a separate matter: `.dynsym`
  validates the named exports (PR 4 below), which are some of those
  external functions. A call through an escaped address stays governed
  by the sharing contract, whether or not the function is exported.
* **Initialisers.** `ld.so` runs the foreign initialisers, `DT_INIT`
  first (`crti.o`'s `_init`) and then `DT_INIT_ARRAY` (`crtbeginS.o`'s
  `frame_dummy`), before the `dlopen` that loads it returns. These are environment code,
  as the startup code is for an executable. A foreign constructor may
  call one of our exports. The library's initial state is therefore the
  state after relocation and `PT_GNU_RELRO` protection, before `ld.so`
  dispatches any initialiser of this load (a newly loaded dependency's
  included; a constructor already running that called `dlopen` is the
  environment's), and each call an initialiser makes into our units is
  an ordinary call in of `Open.lts` from that state, under the usual
  call-in conditions (its other calls, `malloc` say, are the
  environment's own). Our units contribute no initialiser of their own.
  A positive fixture, added in PR 6b with the checked `-shared` link
  (`tests/run.sh`, the driver area's shared-object block), tests that
  boundary in one direction. The object `dlopen` opens is gcc's, with a
  foreign constructor (a first-slice library holds no foreign object
  but the CRT's, D1); the checked library is its dependency, loaded by
  the same `dlopen`. The constructor calls a checked export, after the
  checked library's relocation and before `dlopen` returns: the export
  reaches its `static` object through a pointer the loader relocates
  (`R_X86_64_RELATIVE`), and a call after `dlopen` returns sees the
  update. A dependency's constructor calling a checked root before the
  root's own initialisers is not tested.
* **Initialiser and finaliser targets.** GNU ld's `-init` and `-fini`
  can name one of our functions, which need not be in `.dynsym` (a
  version script can make it local), so the export check does not cover
  it. The check refuses a `DT_INIT` or `DT_FINI` address in our pieces.
  `DT_PREINIT_ARRAY` stays refused in a shared object, as today: glibc
  2.34's `_dl_init` runs it only for the root map (the executable, or
  the object `dlopen` opens directly), not with a dependency's
  initialisers. `DT_INIT_ARRAY` and `DT_FINI_ARRAY` name tables
  of pointers, which glibc calls after relocation, so the check reads
  each table as the loader sees it. First the tags: glibc reads
  `DT_INIT_ARRAYSZ` whenever `DT_INIT_ARRAY` is present, and
  `DT_FINI_ARRAYSZ` with `DT_FINI_ARRAY`, and it keeps the last of
  duplicate tags, while `Elf.File.tag` takes the first. So each array
  tag must come with its size tag, and each of `DT_INIT`, `DT_FINI`,
  `DT_INIT_ARRAY`, `DT_INIT_ARRAYSZ`, `DT_FINI_ARRAY` and
  `DT_FINI_ARRAYSZ` must occur at most once. A missing size, or a
  conflicting duplicate, is refused, with a fixture. Then the slots.
  glibc calls the pointer stored in a slot without adding the load bias,
  so an unrelocated slot that looks outside our pieces at bias 0 could
  point into them at another bias. Each slot must therefore have one
  complete `R_X86_64_RELATIVE` relocation, and its target (bias plus
  addend) must lie outside our pieces at every admitted bias. A target
  outside our pieces need not be executable either: GNU ld accepts
  `-Wl,-init,__dso_handle`, a `DT_INIT` in CRT data, which faults when
  glibc calls it. So each direct tag's address and each slot's target
  must be a callable CRT entry (PR 4b checks only that each is in
  foreign executable code outside our pieces). As implemented in PR 6b,
  the driver checks by the link map that the output `.init` and `.fini`
  are `crti.o`'s part then `crtn.o`'s, alone, with `DT_INIT` and
  `DT_FINI` at their start, and that each table entry's target is in an
  authenticated CRT object's input section in an executable output
  section; the link takes only the linker options the driver lists
  (no `-init`, `-fini`, `--defsym` or multiple definitions), so the
  tables are the CRT's own input sections, whose entries the CRT's
  relocations fix, rather than a symbol test. A
  refusal fixture's target is foreign data. The whole linked CRT
  routine counts, not only its entry: a custom linker script could add
  bytes to the output `.init` without a foreign input, and `_init`
  would fall through them before reaching `crtn.o`. So a `-shared`
  link with a user linker script (by option, as an input that is
  neither ELF nor an archive, or loaded from outside gcc's and ld's own
  library directories) is refused in the first slice, and the output
  `.init` and `.fini` must be exactly the two CRT parts by size.

  What the check establishes about the CRT, and what it trusts, are
  kept apart. Foreign code stays opaque (docs/TRUST.md): the model never
  executes it. PR 6b's check, with the link map, establishes three
  things (PR 4b checks only that each target is foreign executable code
  outside our pieces). Each included CRT input is the reference file,
  by its real path (not its contents). Each initialiser or finaliser
  target lies in an input section of one of those inputs, by the link
  map. And no other input contributes to the output `.init`, `.fini` or
  the arrays (no foreign object but the CRT's, a file with records
  placing exactly its units' pieces in allocated output sections but
  for read-only call frame information, which only the output
  `.eh_frame` and `.eh_frame_hdr` hold, no user linker script). It does not
  reconcile the map's ranges with the image's sections independently:
  that the map is right is trusted (docs/TRUST.md, *Shared objects*).
  It trusts,
  as a linker fact that goes into docs/TRUST.md with PR 6, that GNU ld
  places each input section at the map's address with that input's
  bytes, relocated as its relocations say, so that the linked routine
  is the reference input's, and that GNU ld binds and relaxes the CRT's
  own references as the link's options say. `-Bsymbolic-functions`
  reaches the CRT too: when the library defines the GNU `__gmon_start__`
  hook, GNU ld 2.41 drops the hook's `GLOB_DAT` relocation and rewrites
  `crti.o`'s `_init` to load the library-local address directly. That
  binding and relaxation are part of the trusted linked CRT behaviour
  (PLAN.md's linked-bytes requirement), not something the check
  compares. A call that `_init` makes that way into one of our
  functions is an environment call in, with its return address in CRT
  code (`ForeignRet`'s in-image branch, above). The check also trusts
  that the routine follows the SysV contract, as for all foreign code. These are among the
  "remaining linker and loader facts" that PLAN.md's linked-bytes
  requirement lists in docs/TRUST.md, and the check does not compare
  the linked CRT bytes themselves.
  Finaliser-only fixtures, each with only a `DT_FINI` or a
  `DT_FINI_ARRAY` target invalid, show that the finaliser paths, which
  glibc reads on close, enforce the same rules. An
  unrelocated slot is refused, and so is every symbolic relocation of
  an entry. A symbolic target is not fixed by the file even when the
  library defines the name: a preemptible symbol can bind elsewhere at
  run time, which the `JUMP_SLOT` rule does not cover. The tables and
  the whole `.dynamic` section (glibc reads `DT_INIT` and the
  `DT_INIT_ARRAY` pair when it initialises the library, before `dlopen`
  returns, and `DT_FINI_ARRAY`, its size and `DT_FINI` at unload or
  through `exit`, when it finalises
  it)
  must lie on pages the loader actually protects, within the image's
  single `PT_GNU_RELRO` range (`relroRanges`' page rounding; in the
  full check, for the nonempty tables, as an empty one has no entry).
  glibc makes those pages read-only after relocation; their later uses
  rest on the premise (below) that their bytes, mapping and read access
  are preserved. A link with
  `-z norelro`, or a layout that leaves them writable, is refused.
  Fixtures link with `-Wl,-init,f`, and change an array entry's
  relocation addend after linking so that it points at one of our
  functions.
* **No call into our units before relocation ends.** While `ld.so`
  relocates the library, it may run a dependency's IFUNC resolver to
  fill one of our import slots, even when the library itself has no
  IFUNC symbol. A resolver that called one of our exports then would
  run before the modelled start, against relocations not yet complete.
  The guarantee therefore assumes that the environment makes no call
  into our units until `ld.so` has relocated the library and applied its
  `PT_GNU_RELRO` protection: a premise of D4's statement (PR 5), which
  docs/TRUST.md, *Shared objects*, *Relocations, protection and
  initialisers*, records with the preservation of the checked state
  during relocation (which an IFUNC resolver could break without calling
  us). The initialiser rule above covers only the phase after that. Early environment code must also leave the checked
  state alone. A resolver that runs while the library's relocation
  targets and metadata are still writable must not change a byte of our
  pieces, an already-filled slot, or the relocated metadata, before the
  modelled start: RELRO would then protect the changed value. Nor may
  it change the PLT entries, which lie outside our pieces. At the
  modelled start, each PLT entry that a modelled call goes through must
  hold the checked bytes, the file's `jmp *G(%rip)` that
  `Elf.File.pltSymbols` read. `Open` reports the import call without
  executing the stub, so an altered stub would otherwise go unseen. The
  premise states all of this, and the post-start preservation rule then
  keeps those bytes.
* **Imports resolve outside our pieces.** An import's resolver (an
  IFUNC of a dependency) could also return the address of one of our
  exports without calling it. The eagerly bound PLT entry would then
  jump straight into our code, with a return address in our own text,
  where `Open.lts` sees a call out, and `Open.ForeignRet` cannot
  represent it. The check's rule (no `R_X86_64_JUMP_SLOT` for a name the
  library defines) does not exclude this. So another premise in
  docs/TRUST.md, stated at the boundary, says that each import slot a
  modelled call from our units uses resolves to callable environment
  code outside our pieces. Callability holds at each use, not only at
  resolution: at every modelled call through the slot, its destination
  is mapped and executable. A destination that lost execute permission
  after binding would fault after the stub's jump, where `Open` records
  a normal call out. Other slots are not constrained: GCC's CRT
  has weak `GLOB_DAT` imports such as `__gmon_start__` and
  `_ITM_registerTMCloneTable`, which glibc may resolve to zero, and a
  plain `gcc -shared` link must satisfy the premise.
* **Callbacks by tail jump.** An import can resolve to ordinary foreign
  code that re-enters the library by a tail jump. GCC 11 at `-O2
  -fPIC` compiles a foreign wrapper `return callback();` so, keeping the
  return address that the library's call to the wrapper pushed. The
  call then reaches our code with a return address in our own text,
  which `Open.Step.callIn` cannot take (it requires `ForeignRet`). The
  import-slot premise does not exclude this. So D4 states, as a premise
  in docs/TRUST.md, that the environment enters our units only by a
  call whose return address lies in the environment's code, never by
  a tail jump that keeps one of ours. The normal reentrant fixture,
  which re-enters with an ordinary call, is not this case.
* **One loaded instance.** The guarantee covers one load of the
  library, from the start above until a `dlclose` unloads it. That is
  the loaded instance's lifetime, not the set of observations. The
  theorem relates the trace's events. `Open.lts` records the top-level
  operations after the final return only when a later call in, `exit`
  or `abort` carries them (docs/TRUST.md). So if a host reads a shared
  buffer after its last export call and then unloads the library with
  no further call in, that read is outside what the theorem relates,
  although the library is still loaded at that point.
  `Open.lts` has no unload or reinitialisation transition. A later load,
  even at the same address, is a fresh start, with the `static` objects
  of our units initialised again.
* **One caller stack.** `Open.Step.callIn` requires each return slot to
  lie in the fixed stack chosen at the start. So every call into our
  units, including callbacks from constructors and destructors, must
  run on that modelled stack. A host that switches to another stack
  between calls (a user-space stack, another thread) is outside the
  guarantee, a premise in docs/TRUST.md.
* **The caller's objects on the same stack.** A C caller may pass `&x`,
  for a live automatic object `x` of its own, to an export such as
  `void increment(int *p) { ++*p; }`. `x` lies on the stack our code
  runs on. Before PR C2b, `Open.footprint` reserved the whole modelled
  stack, so the environment could not announce `x` (`C.Mem.EnvOps.alloc`),
  and the argument had no provenance in the source; since PR C2b a
  shared object's footprint keeps, of its stack, only the 16 bytes below
  it (its code and objects stay). A smaller fixed stack does
  not help: a shallow call can need a stack top above a later, deeper
  caller's local. So the D4 statement takes each call's stack top from
  the caller's stack pointer at that call. Calls nest: an export may
  call a host function that creates a buffer and passes it to a second
  export. So ownership is per call. The stack each active call into our
  units holds is `C.ActiveCall.Holds`'s: while it waits on a call out,
  from that call out's witness up to the call's top. Space that a
  completed internal helper used below the witness is dead and is not
  ours. A foreign callee may put a buffer
  there and pass it to a callback. While a nested call runs, the
  outer call's live frames are suspended but stay ours: the environment
  cannot allocate over them, and makes no unlisted change to them. It
  may still make the listed writes `Mem.EnvOps.write` permits to a
  shared writable object there. An export may pass `&x` of a local `x`
  to a host function, and `x` lives on while the host calls a second
  export (C17 6.2.4p6). The ranges between active calls, which hold the
  host's frames and buffers, are the environment's, and the environment
  may announce them (`C.Mem.EnvOps.alloc`). `Mem.EnvOps.alloc` always
  creates a writable source block with no volatile bytes, also when
  the announced storage is a host object defined `const` or `volatile`
  (a caller's initialised `volatile int x = 1` passed as `(int *)&x`,
  announced with `EnvOp.write`s of its bytes, say). The source is then
  more defined than C17 6.7.3p7 makes it: the original qualifiers alone
  make no otherwise permitted access undefined, so a store through a
  non-`const` lvalue to a `const` object, or an access to `x` through a
  non-volatile lvalue, is defined; the ordinary access and sequencing
  rules still apply (docs/C-SEMANTICS.md, row c17-60 and restriction 8
  (a)). That is sound: the erased qualifier adds no volatile-range
  obligation, and refinement relates the observable behaviour under the
  environment's contract as for any announced block. An announcement
  of the image's read-only data is refused (`Open.Ops.alloc`), and an
  announcement of other physically read-only storage is outside the
  guarantee by the premise that announcements are of storage the
  process can write (docs/TRUST.md); changes outside the modelled
  steps are outside it too (docs/TRUST.md, *Volatile objects*). The R3
  premise #645's PR C2a added for this case was removed (ledger
  173 B), as no proof or soundness argument used it. (#645's Q2 made
  breaches of the caller-side stack-ownership premises the
  environment's violation, `envBad`; the exact rules are the held-stack
  note of `VerifiedCCSpec/C/Env.lean`. The writability premise is not
  one of them: it is a premise on the concrete environment,
  docs/TRUST.md.)
  A read-only announcement, so that a unit can dereference read-only
  foreign storage that needs an announcement to get a block, is
  restriction 8 (a)'s TODO (#926). Once announced,
  a stack buffer is a shared object. It must keep its contents between
  calls except for listed writes, and it must stay mapped with the
  access the contract grants it (read and write) until the
  announcement ends. A host that removed write permission from the
  page while the announcement lives would make a store that the source
  permits fault on the machine; that host breaks the ongoing premise
  that announcements are of storage the process can write
  (docs/TRUST.md). Before PR C1, at the top level, `Open.bound` was
  the fixed stack top, `Open.Scribble` allowed unlisted changes below
  it, and `Open.EnvMem` ran it again after the listed operations. The
  draft therefore keeps `Scribble` off every live announced range, as
  PR C1 does (`Open.FreeStack`, below).
  
  This is not a change to the loading premise alone. One stack address
  can be a library frame's on one call and a caller-owned buffer's on a
  later one, so no fixed address predicate serves: reserving the
  address refuses the later buffer, and leaving it unreserved does not
  protect the earlier frame. Since PR C2a the step rules pass the
  source's `C.EnvSpec.area log` to the operation rules instead: the
  image's area together with the stack the calls in progress hold.
  Until PR C2b the linked theorem asked the `imageArea` component to
  cover the whole stack; since then, of a shared object's stack, it
  asks only the 16 bytes below it (the footprint's other terms still
  count, `Open.footprint`). So the draft makes the environment's area
  depend on the state. In the draft the open LTS tracks the active
  calls (each one's top and lowest frame) and the live announcements,
  and `alloc` and `Scribble` test that state, not a fixed set; this was
  proposed for Kim with the D4 text. As shipped, the source does the
  test (`C.EnvSpec.area`, `C.RetBreach`, `C.Mem.EnvMeets`, PR C2a), the
  machine's `Open.Ops.alloc` checks no frame range, its `Scribble`
  spares the live recorded allocations (PR C1), and the composed
  simulation (`Main/Compose.lean`) relates the two.

  PLAN.md asks for the environment to be specified at the source
  level, and a C state has neither the caller's `%rsp` nor the lowest
  address our frames reach. So the draft separates two checks. The
  source memory transition checks object lifetimes: an announcement
  must not overlap a live source object, a private one included
  (`Mem.EnvOps.alloc`). A contract cannot make that check in full: it
  reads its own inputs only (`Contract.pre` and `Contract.allowed`,
  VerifiedCCSpec/C/Env.lean: among them the edition, the trace, the
  arguments and their views, `SharedView` and, for `allowed`, the
  response), and a private live block is in none of them, so two states whose inputs to the contract agree, one of them
  with a private live block in the proposed range, get the same answer.
  The stack ranges of the active calls
  are a layout witness carried with the trace. They are not part of the
  events that source contracts read: `Contract.allowed` and
  `Contract.pre` see the event log with the witness projected out. A
  contract's answer is therefore invariant when only the witness
  changes and its source-visible inputs stay the same. That is all the
  projection hides. A layout change can still move a revealed object:
  if an export calls `host(&local)`, `local`'s block is shared, so its
  address is in the shared view (`Mem.sharedView`) and in the
  argument's `PtrView`, and a contract may tell two such addresses apart, as
  it may for any compiler-chosen address that reaches a contract's
  inputs (an argument, a shared byte, a shared block's base in the
  view, `SharedView.blocks`, or the trace). A call in's witness is the low end of
  the stack it runs on (`stackLo`, PR C1) and its stack top, the caller's
  `%rsp`, chosen by the environment. A call out's witness is that
  call's `min (rsp + 8 + Open.argWindow) top`, the end of its argument window
  (since stack arguments, `Open.envBound`: the environment may change
  at most 128 bytes above the return slot, ending before the stack top, where our suspended frame keeps
  only its outgoing argument area; docs/design/ABI-MATCH.md §4). The
  geometric limit for a callback's return slot still ends at the pending call out's saved `rsp + 8`, the end of that call's return slot, as `Open.bound` takes it
  today (docs/TRUST.md). So the calling frames lie above it, and the
  outgoing return slot stays in the geometric window (free stack unless
  a live recorded allocation covers it): the host callee may pop it and
  reuse it for a callback's return address, an ordinary call and not
  the tail-jump case. The ownership check, that an announcement lies
  outside the witnessed ranges, reads the witness. A source step takes
  its witness as a free choice (at a call in the environment's; at a
  call out the source does not know the stack), and the simulation
  fixes it to the machine's, as it fixes other compiler-chosen
  addresses. Since PR C2a the source's ownership checks read it
  (`C.EnvViolation`, below), so the choice can decide whether a
  response is the environment's violation. Two runs with
  the same trace and witness hold the same stack (`C.ActiveCall.Holds`,
  in `C.EnvSpec.area`); the rest of an operation's verdict reads the
  memory (`C.Mem.EnvOps`, `C.Mem.EnvBadOps`) and the contract's inputs.
  The contracts see the same log whatever the witness. In the
  draft the machine checks frame ranges too, its `alloc` and `Scribble`
  guards testing the same ranges, read off the machine's state at each
  event. As shipped, the source checks announcements against its
  witnessed held ranges; the target bounds the environment's unlisted
  changes to the stack geometrically (`Open.Scribble`, below
  `Open.envBound`), lets it change its private bytes elsewhere
  (`Open.Private`), and spares the live recorded allocations; its
  allocation step
  (`Open.Ops.alloc`) checks no held range. The
  simulation relates the two through the witness, and it shows that
  the held part of each machine frame stays within the witnessed
  ranges, while the outgoing argument window below a pending call
  out's witness, also part of the emitted frame, stays the
  environment's while the call waits. The witness
  stays out of `Contract.pre` and `Contract.allowed`, but refinement
  compares it. A target trace matches a source trace only with the same
  witness, both for ordinary traces and for the bad prefixes that
  `Beh.ImprovesBy` uses (through `Abi.EvMatch`) to excuse a target continuation. Otherwise a
  source run could pick another call-out bound, treat a valid caller
  buffer's announcement as `envBad`, and so permit any target
  behaviour. With matching witnesses, lifetimes and memory permissions
  agree in both directions. The machine-side guards and the simulation
  are part of the proposed shape for Kim, not settled text; what has
  shipped is below.
  Since #645's PR B the events carry the witness: a call out's is
  `C.Event.extCall`'s `sp`, a call in's `C.Event.callIn`'s `lo` and
  `top` (`lo`, the stack's bottom, since PR C1: the caller-side premises
  need it to tell a stack buffer from a heap one at a lower address).
  `Abi.AbiMatch` fixes them to the machine's (`Abi.outWitness`, the
  argument window's end cut at the top as `Open.envBound` is, and
  `Abi.inWitness`, the callee's `rsp + 8`), the source's steps take any
  witness (PR C2a's ownership checks, below, then read it), and every rule that consults a contract gives it the erased
  events (`C.Event.erase`, `C.Event.eraseLog`, in `C.ContractOK` and at
  each `pre`, `allowed` and `trap`). Until PR C2a, no source step or
  memory-ownership check read the witness apart from `Abi.AbiMatch`;
  PR C2a's reads are below, and the footprint and the simulation over
  them are PR C2b.
  Besides the `lo` field above, PR C1's only change on the machine
  side is to what the environment may do to memory unlisted: `Open.Scribble` changes the stack below `Open.envBound` only
  outside the live recorded allocations (`Open.FreeStack`), so an
  announced stack buffer keeps its bytes but for listed writes, as the
  draft above asks. The footprint then still reserved the whole stack,
  so under the linked theorem's premise a stack announcement was a bad
  operation on the source side (the target's `Open.Ops.alloc` never
  consults the footprint); PR C2 permits announcements in the
  caller-owned ranges of a shared object's stack (PR C2b-ii), under the
  state-dependent check: a call's held interval (`[lo, top)` while it
  runs, `[witness, top)` while it waits) stays the units' and cannot be
  announced, while the outgoing argument window below a pending call
  out's witness, part of the emitted frame, is the environment's (a
  foreign callee may announce a stack-passed argument there for a
  callback, and must end the announcement before it returns,
  `C.RetBreach`).
  PR C2a gives the source that check. `C.activeCalls` reads the calls in
  progress off the trace's witnesses (a call in's `[lo, top)`; while it
  waits for a call out with witness `sp`, `[sp, top)`, a narrowing on the
  ABI-matched witnesses, where `lo ≤ sp`), and
  the environment's area is the image's and the stack they hold
  (`C.EnvSpec.area`, which every `EnvOps` and `EnvBadOps` of a step now
  takes). Two more caller-side breaches are `envBad` (`C.EnvViolation`),
  each judged in the memory after the response's operations, for a
  response of an admissible shape (`C.CallInShape`, `C.RetShape`) whose
  operations have an outcome: a call in after which a live
  announcement meets `[lo, top)` (`C.Mem.EnvMeets`), and a return from
  a call out after which one meets `[lo, sp)`, the innermost call's
  `lo` to the call out's witness, when the innermost call
  `C.activeCalls` records waits on that call out (`C.RetBreach`; a call
  out of the closed startup call of `main` has no such range); one below `lo` may stay
  live, and the response's own `.free` ends one before the check. The
  good rules take their negation.
  While the footprint reserves the whole stack these change no matched
  execution: no announcement can lie in the stack, so the area adds
  nothing to the image's on the stack and neither breach can hold. They
  take effect with PR C2b, whose library footprint drops the stack (an
  executable's keeps it).
  The invariant also binds the library's own calls: when a call into
  our units takes its stack range (`Open.Step.callIn`'s return slot) or
  grows it (a prologue's reservation), that range must be disjoint from
  every live announced buffer. An announcement valid when made could
  otherwise overlap the next callback's frame. Source tests: a call in
  whose stack meets a live buffer is refused, and entered with its top
  at the buffer's start (`callIn_callable_envWrong`); a freed buffer no
  longer meets the range (`callIn_dead_ok`). For a callback followed by
  reuse of the same addresses, #645 PR E adds separate checks over
  synthetic states. A callback's range is in the forbidden area while
  it runs and leaves it once it returns
  (`C.SemTestsStackOwn.reuse_held_then_free`). A second call in over a
  live buffer there meets it (`reuse_callIn_envBad`), and with a
  callable target it is a violation and only that
  (`SemTestsStackOwnCall.reuse_callable_envWrong`). On `Mx`, from a
  given wait state, such a call in forgets the buffers below its own top
  and keeps the rest (`Mx.SemTests.callIn_reuse_drops`). A live
  announcement could
  also miss the return slot but overlap the frame that the first
  prologue reserves, and the call would then be stuck with no
  stack-exhaustion fault. The caller-side premise therefore excludes
  this: at a call into our units, no live announced buffer intersects
  the modelled stack below the caller's pre-call `%rsp`, including the
  128-byte red zone just below it. That `%rsp` bounds the frames, and
  it is not the stack-argument window. At the callee's entry, the first
  stack argument starts at `%rsp + 8`, which is the caller's pre-call
  `%rsp`, and the argument area is the callee's during the call
  (docs/design/ABI-MATCH.md, "The callee owns its stack arguments").
  Calls into our units take stack parameters since #755
  (`Bounds.maxParams`: up to 22 INTEGER parameters, the seventh on in
  the area, and `Slice.maxSseArgs` SSE ones, all in registers), so a call in's
  incoming argument area is not empty in general: it runs from the
  pre-call `%rsp` up by the call's stack-argument size (eight bytes per
  INTEGER parameter past the sixth; one eightbyte for a callback with
  seven INTEGER parameters), and ends there. In the draft that incoming footprint, the one
  this premise concerns, is a second bound kept apart from the first:
  no live announcement may intersect it either, and its end is that
  area's end, not the pre-call `%rsp`. As shipped, `C.Mem.EnvMeets`
  checks only `[lo, top)`, up to the pre-call `%rsp`; the arguments are
  read at the call in (`Abi.ArgsInAt`), and the callee's prologue moves
  them into their assigned homes (registers, or spill slots inside its
  frame). The other direction is a different extent:
  a pending call out from our code (stack arguments since
  call-stack-args) gives the environment the fixed 128-byte outgoing
  window `Open.argWindow` from the caller's body `%rsp` (its
  `Frame.outArea`), whatever the number of stack arguments the call
  passes, even none. The premise is about the stack range
  only: a buffer elsewhere, on the heap or in static data, at a lower
  address is unaffected. As the psABI has it, nothing below the
  caller's `%rsp` survives a call: the red zone is for a function's own
  use between calls, and the return address and the callee's frame
  take that memory. A call that breaks the
  premise is a contract violation by the environment, outside the
  guarantee, not a stuck state of ours. #645 PR E checks a live buffer
  inside the caller's red zone, below an otherwise valid return slot.
  Under the call in's other premises the machine takes that call in, as
  its slot placement does not consult the allocations
  (`Target.OpenTests.callIn_redZone_taken`). At the source the buffer
  meets the call's range, and the call in is a violation
  (`C.SemTestsStackOwn.callIn_redZone_envBad`), and only that with a
  callable target (`SemTestsStackOwnCall.callIn_redZone_callable_envWrong`).

  Returns need the same care as calls. `Open.Step.extRet` resumes a
  suspended activation of ours without a call in. During a callback, the
  host callee may have announced a local buffer of its own, and that
  buffer's lifetime ends when the host function returns (C17 6.2.4p6).
  Which announcements end must not depend on the layout. Two runs with
  the same events can place one buffer in an older caller's frame in
  one layout and in the returning callee's in another, and
  `Contract.pre` sees which shared blocks are live (`Mem.sharedView`,
  whose blocks are the live shared ones). So lifetime
  ends are source-visible operations. The environment ends its
  announcements explicitly, in its responses' operations (an
  `envStep`'s or the return's), as it makes them. The witness only checks the result: at
  the return, no live announcement may remain in the stack below the
  resumed call out's witness (its `rsp + 8 + Open.argWindow`, cut at
  the top as `Open.envBound` is), the space the resumed activation may
  reuse: the free stack below its `rsp + 8` and its outgoing argument
  area above it, which its next call out writes. The host may announce a
  buffer in the argument window while the call is pending (the callee
  owns its stack arguments, and the window is below the witness, so not
  ours), but must end it by the return. A return that leaves one there is the
  environment's contract violation, outside the guarantee.
  Announcements in older caller frames above it stay live unless the
  operations end them. The source and the machine see the same
  operations, so lifetimes match in both directions, and the resumed
  code neither overwrites a live announcement nor gets stuck on one
  without a guard-page fault. A fixture has a callback's
  host function announce a local buffer and return, after which the
  resumed export calls deeper over the same addresses. Source tests
  cover the return's two sides (`ret_leak_only_envWrong`,
  `ret_free_step`). The case that only the window's cutoff decides is a
  host function that announces bytes in the export's outgoing argument
  window (in `[rsp + 8, envBound)` of the pending call out, where stack
  arguments go), calls back while the announcement is live, and then
  either ends it by the return (allowed) or leaves it live at the return
  (refused). #645 PR E checks its parts separately, over synthetic
  histories whose call out passes no arguments. At the source:
  - the window is not in the held area (`C.SemTestsStackOwn.window_not_held`);
  - the buffer does not meet a callback's range below it (`window_callback_ok`);
  - a return that leaves it live is `envWrong` and only that (`window_ret_only_envWrong`);
  - a return whose own `.free` ends it resumes (`window_ret_free_step`);
  - with only the witness moved to the return slot's end, the same
    return resumes with the buffer live (`window_cutoff_step`).
  The witness is the window's end (`Target.AbiTests.outWitness_stackArg_fixture`).
  On the machine, a window byte is free stack only while no allocation
  covers it (`Target.OpenTests.window_announced_kept`). On `Mx`, from a
  synthetic wait state, the announcement is accepted (`envStep_alloc_window`),
  a response with no operations may not change it while it is live
  (`env_scribble_window_kept`), and one whose `.free` ends it may
  (`env_scribble_window_freed`); the snapshot predicate keeps a covered
  window byte (`snapAt_window_announced`). A
  fixture passes a buffer the caller owns to an export. A reentrant
  fixture has an export call a host function, which passes its own
  local buffer to a second export, and then checks the first export's
  frame after it resumes. In it, the host makes a listed update to the
  first export's shared local before the second call. Another fixture
  announces one caller buffer and passes it to two successive exports,
  and the second sees only the first's writes. These four fixtures (a
  caller's buffer, one buffer to two exports, the reentrant callback
  with a host-local buffer, and the host function that passes a local
  buffer and returns before deeper calls) are run tests of
  `tests/run.sh` (#806, PR D), a gcc host calling a library from the checked
  `-shared` link: they check the outputs the machine gives. Since #645's
  PR C2b-ii, whose shared-object footprint leaves the stack to the
  caller, the behaviours they exercise are within the theorem, under its
  loader and environment premises.
  PR C2b-i proves the refinements below the C level over the
  argument windows; of the caller-side rules above it uses only the
  shipped C2a checks (`C.RetBreach`, `C.Mem.EnvMeets`, and the
  environment's area `C.EnvSpec.area`, which keeps an announcement off
  the held stack while a call is suspended), and the linked
  footprint there still reserves the whole stack (PR C2b-ii drops it
  for a shared object, below). The
  flat and `Mx` semantics give the environment the free stack and every
  pending call's argument window, outside the live allocations
  (`Flat.EnvFree`, `Mx.EnvStack.windows`), so an announced stack buffer
  keeps its bytes except for listed writes. At a return to a resuming chain they forget the
  recorded allocations that meet the stack below the chain's top,
  `[stackLo, chainBase)`, and at a call in those that meet the stack
  below the callee's `sp'` (`Bridge.Flat.heapDrop`). Without the drop
  the source would keep a buffer live under frames the target code then
  writes (a host buffer left in a pending call's argument window, over
  which the resumed code passes a deeper call's stack arguments), and
  the source's later snapshot and environment reads would disagree with
  the machine's. At the C level the drop loses nothing: `C.RetBreach`
  refuses a return that leaves an announcement in `[lo, sp)`, the C
  state's own stack above the witness holds none (it lies in the
  environment's area `C.EnvSpec.area` while the call is suspended, where
  an announcement is refused, and `StackOwn` holds it), and
  `C.Mem.EnvMeets` refuses a call in after which one meets `[lo, top)`.
  The machine keeps the forgotten records; emission relates the source's
  allocations to a sublist of the target's.
  PR C2b-ii drops the stack term, above the 16-byte margin, from a
  shared object's footprint (its symbol extents still count). The link
  records its profile (`Link.Linked.profile`, `LibLink.link_profile`), and
  `Open.footprint` keeps, of the stack, the 16 bytes below it and, for
  an executable only, the stack itself; the statements' text is
  unchanged. Summary of the soundness argument; the exact statement is
  `Open.footprint`'s docstring (with the held-stack note of
  `VerifiedCCSpec/C/Env.lean`): a shared object has no live frame
  when no call into it is in progress, and the frames its calls in progress hold lie
  in the environment's area (`C.EnvSpec.area`), where the caller-side
  rules refuse announcements (tested during a callback by
  `C.SemTestsStackOwn.alloc_nested_frames_envBad`); an executable keeps
  its whole stack for the reason given there. The bridge needs the image's area
  only on the 16 bytes below the stack and the symbols
  (`Bridge.ImageAreaOK`, `Cfg.Owned`), which both footprints hold
  (`Main.SymsInFootprint`, `Proof.Emit.symsInFootprint_of`).

### What GCC emits (GCC 11, `-O1 -fPIC`)

The GOT and PLT cases below are for default-visibility symbols. An
ordinary data reference to a hidden symbol is direct (`movl h(%rip)`),
defined in the unit or not (an undefined weak one still uses the GOT;
weak symbols are outside the slice).

* A global object of the unit's own is read through the GOT (`movq
  g@GOTPCREL(%rip)`). An executable may hold a copy relocation of it,
  and the copy is then the object.
* An undefined object is read through the GOT too.
* A `static` object is reached directly (`lea s(%rip)`).
* An ordinary call of another of the unit's own global functions goes
  through the PLT (`call g@PLT`), so it is interposable; GCC binds some
  calls locally itself, such as a recursive one (`call g.localalias`;
  docs/DRIVER.md, `semanticInterposition`). With
  `-fno-semantic-interposition` a call that is not inlined is
  `call g.localalias` instead, with `.set g.localalias,g`: it binds
  locally, with no linker flag.

The assembly library has the hooks this needs: `LinkModel`'s `pre`,
`got`, `plt`, `inUnit`, `localBound` and `interpose` with their
well-formedness, and the lowering theorems `gotAddr_runs`,
`gotLoad_runs`, `gotCall_runs`, `call_correct` and `dataAddr_correct`
for `CodeModel.pic` with `CodeModel.indirectName`. Today
`Link.Linked.model` (`VerifiedCCSpec/Target/X64/Link.lean`) sets
`got := none` and `pre := false`.

The first slice does not use `CodeModel.pic`'s call lowering. For an
imported function, `CodeModel.call .pic true` emits
`call *sym@GOTPCREL(%rip)`, and `call_correct`'s indirect case proves
that sequence, which needs the GOT. Our PIC compile keeps the PIE
emission instead: the direct `call l` (`Frame.relTo`, an
`R_X86_64_PLT32`), with `l` the import's name in the link model.
Today's emitted calls are not proved by the asm library's
`call_correct`. `VerifiedCC/Proof/Emit/SimCall.lean` proves the placed
instruction with `jumpWp_callRel` and handles stack exhaustion
separately, and the PLT interception rule does not by itself connect
that proof to a lowering theorem of the link model. PR 3 makes the
connection. Its emission proofs cover the PIC mode's calls, the same
`jumpWp_callRel` proof at `l`, and it states the code model's call
lowering theorem (`importCall_lowering`): a call to an import lands at
the address the link gives its name (`Image.addr`; its PLT entry when
the image gives it a PLT symbol), where the boundary takes it over. That theorem, connected to the
emitted program, is what PLAN.md's code-model criterion counts. The bridge from
that call to the boundary is the PIE one (section 2). `ld` routes the
call through a PLT entry, `Elf.File.pltSymbols` reads that entry's
`jmp *G(%rip)` through its checked `R_X86_64_JUMP_SLOT` slot, and
reaching the entry, outside our code, enables a call out
(`Open.Step.callOut`), which `Abi.AbiMatch` relates to the source's
`extCall` of the import. That is the first slice's exit criterion for the lowering
theorem: PR 3's call lowering theorem over the `SimCall` proof, the
PLT-entry bridge, and the data-address lowering, with no GOT lowering
and no PLT-specific change to `Open`. (D4's stack-ownership work
changes `Open.lts`'s transitions separately, above.) The first slice still emits `lea R, [rip + l]`
(`Frame.leaLabel`) for static and localised objects. That is proved
today by `wp_lea` (`VerifiedCC/Proof/Emit/Access.lean`) with
`norm_leaLabel`, at link-time addresses. The library transfer then
rebases it like the PIE's: `PieTransfer.checkFile_nil_at` runs the
model as `L.rebase β` (section 5), so a PC-relative address computed
in the rebased image is the rebased object address. The library's
transfer is that same theorem (PIC PR 4b), so it keeps this property.
At the PLT entry the machine emits an address-based `callOut`, and
`AbiMatch` relates it to the source's `extCall` through `Abi.Ctx.addr`,
the symbol's resolved address (`Open.addrNat`; for an import with a PLT
symbol, `Elf.File.pltSymbols`, its PLT entry). This needs no
PLT-specific exception.

### Decisions

* **D1. Our own global functions bind locally.** A call from our units
  to one of our own functions reaches our definition, whatever other
  module defines the same name. This is done in two parts:
  * *In the defining unit*, the compiler emits a local alias for each
    exported function and calls the alias, as GCC does under
    `-fno-semantic-interposition` (`.set f.localalias,f`). The alias
    is named in the compiler's reserved `.Lv` namespace, not
    `f.localalias`. That literal name could collide with an
    internal-linkage label (`Open.localLabel` makes `f.localalias` of a
    C identifier `localalias` in a unit tagged `f`), and `Main.Reserved`
    protects it only when a unit has tag `f`. `.Lv` is reserved for
    every unit (`Main.Reserved`), and no C identifier or unit tag spells
    it. A test pairs an alias with an internal-linkage `localalias`
    function.
  * *Across units*, a caller compiled apart cannot name another
    object's local alias: GCC 11 still emits `call f@PLT` there, under
    `-fno-semantic-interposition` too, and a call of the other object's
    alias would be an unresolved reference. The driver's `-shared` link
    therefore adds `-Wl,-Bsymbolic-functions`. GNU ld then binds every
    reference to a function the library defines to that definition,
    and leaves a function it does not define (a real import) on the
    PLT.
  
  The check confirms the result. Every call from our pieces to a
  function defined in the library lands on its definition, with no
  `R_X86_64_JUMP_SLOT` slot for it; a PLT slot is accepted only for a
  name the library does not define. The test (PR 6b) is a two-unit
  library whose unit `f` calls `g` of the other, linked with an
  executable that defines another `g`: the library's call must reach
  the library's `g`, and the executable's call its own, with a control
  linked without `-Bsymbolic-functions` whose call reaches the
  executable's. A call of a unit's own definition goes to its local
  alias whatever the link (PR 3).
  
  D1 fixes the references within the library. Resolution outside it is
  the caller's ordinary ELF lookup, with its scope and version rules:
  another module's definition of one of our names may win it (an
  executable's definition, `LD_PRELOAD`), and `dlsym` on the library's
  own handle finds the library's export under its default version. A
  function exported only as `f@V1`, with no default version, is
  absent from `dlsym(handle, "f")` and found by `dlvsym`. The local
  binding of the library's own calls is unaffected either way.
  
  **Not interposable, unlike GCC's default.** The library's own calls
  to functions it defines are not interposable. Neither `LD_PRELOAD`
  nor an executable's definition of the same name redirects them. This
  differs from GCC's default `-fPIC`, where such calls go through the
  PLT and can be interposed. The shared-library documentation
  (docs/DRIVER.md, PR 6) and the D4 statement draft (PR 5) say so
  explicitly.
  
  **Data stay interposable.** `-Bsymbolic-functions` binds functions
  only. In the first slice, our checked units export no objects (D2)
  and import none (D3), so no data symbol of theirs can be interposed.
  The first slice's library has no other units (D1). When the GOT slice adds them, they are reached through
  the GOT as GCC does, so they stay interposable and an executable's
  copy relocation of a library object remains the object, under a
  lookup-scope premise that the GOT slice must state. Not every lookup
  chooses the executable's copy: on this host (GCC 11, glibc 2.34), a
  second shared object loaded with `RTLD_DEEPBIND` through the provider
  resolved its GOT reference to the provider's original `x`, while the
  non-PIE executable used its copy, and the two addresses compared
  unequal. C17 gives an
  identifier with external linkage at most one external definition in a
  program (6.9p5); a `static` function, with internal linkage, is no
  such identifier. Binding our external names locally is therefore the
  faithful reading of the source semantics' single binding.
  `-Bsymbolic-functions` also binds locally an address `&f` taken in
  the library. A non-PIE consumer can take `&f` as its canonical PLT
  entry. GCC 11's `-fno-pie -no-pie` build does, while a `-fPIC
  -no-pie` consumer goes through the GOT and gets the address that
  `dlsym` returns for `f` on the library's handle, when the global
  lookup for the consumer's reference and the handle lookup resolve
  `f` to the same definition (a single provider of `f`, and the
  reference's version one whose body is the default's, which a bare
  `dlsym` finds: version selection can change the address, as glibc
  2.34's `realpath@GLIBC_2.2.5` has another body than `realpath`'s,
  or not, as its `pthread_create@GLIBC_2.2.5` aliases the default's;
  with two providers, the global lookup can find an earlier provider's,
  by the lookup rules above), unless the executable's final link gives
  the definition that reference resolves to a canonical PLT entry
  (another unit's non-PIC body reference resolving to the same symbol
  and version), when its GOT slot holds that entry too. In the canonical case the two compare unequal
  (tested with GCC 11 and GNU ld),
  although C17 6.5.9p6 makes pointers to the same function equal. The
  first slice therefore refuses, in a `-shared` build, taking the
  address of a function the library exports (with F3a's guard, below). Calls are unaffected.
  A `-fPIC -c` compile cannot know what a later `-shared` link exports.
  So in a PIC compile (`-fpic` or `-fPIC`), and at the `-shared` link,
  the compiler is to refuse forming the address of any function with
  external linkage, in its own unit or another (fn-ptr F3a, #752,
  `Driver.FnAddr`). That covers the implicit conversion of a function
  designator to a pointer (C17 6.3.2.1p4: `return f;`, an initialiser
  `= f`) and explicit `&f`, where `&` suppresses that conversion and
  forms the pointer itself (6.5.3.2p3; the slice admits it since fn-ptr
  F3b-i, and the PIC driver refuses it in the same way for a function of
  external linkage), but not a direct call `f()`. The refusal is a
  conservative scan of the elaborated bodies and the flattened static
  initialisers, not of the output: it refuses `(void)ext;`, whose address
  lowering drops (Autoconf's undeclared-builtins probe,
  docs/design/REAL-CODE.md), and does not see a static initialiser's
  condition the frontend folds (`static F p = ext ? impl : 0;` and
  `(&ext != 0) ? impl : 0` are admitted under `-fPIC`, and their output
  names no `ext`, #862). Tests cover each implicit form separately from
  an allowed direct call. The address of a `static`
  function, which no link exports, is unaffected. A test compiles the
  cross-unit case separately and sees the refusal. The refusal depends
  on the code model, and Theorem 1's totality (`TotalStatement`) gives
  `Accepted` only the program, for every `Opts`. So it is not a
  rejection of the `Compiler` that Theorem 1 covers: lean-cc's driver
  makes it, from its code-model options, before that compiler runs, and
  docs/COMPLETENESS.md lists it as a driver refusal. What the
  theorem-covered compiler accepts does not depend on the code model.
  The refusal does not apply to `-fpie`, `-fPIE` or the default PIE
  build (#187). Those builds use no `-Bsymbolic-functions`, and taking
  the address of an external function there (`= f`, and `&f` and a callback
  argument, which fn-ptr F3b-i admits) stays accepted at the compile:
  of a function a unit of the executable defines, the link is checked;
  of a shared library's function, the PIE link or its image check
  refuses it (section 2), until the GOT model (#859). The refusal's
  remedy says so, and in a dynamically linked non-PIE link the address
  of a function no lean-cc unit of the link defines meets the non-PIE
  link's refusal
  (section 2). The refusal and
  its tests landed with function pointers in the intake (fn-ptr F3a;
  `Driver.FnAddr`, `[driver.fn-addr-pic]`; tests/run.sh, *shared*): `=
  f` in an initialiser, an assignment, a static initialiser naming `f`
  and a function only declared in the unit are each refused under
  `-fPIC -c`, and also at a `-fpic -shared` link, while
  a direct call and a `static` function's address are accepted, and an
  explicit `-fPIE -pie` build and a default build (the PIE default the
  harness's fake GCC gives) of `int (*f)(int) = inc;` are linked and
  run. Since fn-ptr F3b-i, which adds `&f` and function-pointer
  parameters and results, `&f`, `return f;` and `f` as an argument are
  refused under `-fPIC` too, and the default-PIE test also passes a real
  callback, `&f` to an `int apply(int (*g)(int), int x)` of the same
  program (`qsort` with a `static` comparison is
  tests/intake/accept-libc/qsort.c). The `-shared` link also
  requires every included recorded unit to be a PIC one, by its record's
  code-model kind. A non-PIC or PIE unit could carry a RIP-relative
  address of an export into the library, which `-Bsymbolic-functions`
  would resolve locally. A separate-link fixture links a PIE unit into
  `-shared` and is refused.
  `-Bsymbolic-functions` would also bind the address references, and
  the calls through GOT slots, of foreign units in the same library. A
  check of the retained relocations cannot see them all: the assembler
  resolves some references itself, such as a `lea` to a local label at
  a foreign function's entry. So a first-slice `-shared` link contains
  only lean-cc units and GCC's CRT objects (`crti.o`, `crtbeginS.o`,
  `crtendS.o`, `crtn.o`). The lean-cc units are identified by their
  records. The CRT objects are authenticated, not merely recognised: a
  lookalike with the same section names and layout could carry other
  code. The reference must not depend on the invocation's options:
  gcc uses `-B` both to choose the `crti.o` it links and to answer
  `-print-file-name=crti.o`, so a query with the user's options would
  only compare a replacement with itself. The reference is therefore
  resolved by the host gcc with no user options and with the search
  environment cleared: `GCC_EXEC_PREFIX` and `LIBRARY_PATH`, which on
  GCC 11 change both the query's answer and the startfiles the link
  selects (`gcc -print-file-name=crti.o`, and the same for the rest),
  and `COMPILER_PATH`, which changes the programs gcc runs. In a `-shared` link, the options that change the
  CRT inputs are refused: `-B`, `--sysroot`, `-specs=`, `-nostartfiles`
  and `-nostdlib`, and so is any of those variables set. Each
  included CRT input, by the path in the link map, must then be that
  reference file (PR 6b compares real paths, not contents; that the
  file is the host's genuine CRT object is trusted). Refusal fixtures
  give a CRT directory through `-B`, and through each variable, and
  name an ordinary object `crti.o` at another path, each refused. A record
  identifies a replayable unit, not the whole object that holds it: a
  partial link (`-r`) can merge a recorded PIC unit with an ordinary GCC
  object into one input. So each object the link includes must be
  covered by its records. Its loaded contents (every allocatable
  section's bytes) must be exactly the pieces of the units it records,
  and its symbols and their storage the recorded units'. PR 6b refuses
  an object that fails the first, by the link map (each
  nonempty input section the file gives to an allocated output section
  is exactly its units' pieces, one after another, but for call frame
  information the loader maps read-only, which the image check reads
  as opaque foreign bytes (docs/DRIVER.md, *Shared objects*); sections
  the image does not load, such as debug information, are not
  checked), which also catches
  a common symbol's storage; it does not inventory the file's symbols,
  relying on the image's export check for the ones `dlsym` can find,
  and trusts the rest, a local symbol, say (docs/TRUST.md, *Shared
  objects*). Bytes alone do not suffice: a GCC unit with only
  `int foreign_counter;` under `-fcommon` adds an `SHN_COMMON` symbol
  and no allocatable bytes to an `ld -r` merge. The final link would
  allocate it in `.bss` and could export it outside our pieces. Mixed
  partial-link fixtures, one with a code object and one with a
  common-only object, are refused.
  Any other foreign object is refused, with a dedicated refusal code
  (`link.shared.foreign`) and a test (the coordinator, on round 8). The
  flag then affects only our code and the authenticated CRT, and the
  driver's refusal of `&f` suffices for our code. The CRT's own
  references are the one exception. When the library defines
  `__gmon_start__`, GNU ld rewrites `crti.o`'s `_init` to use the local
  address, and the check trusts that relaxation rather than comparing
  it (the CRT paragraph above). The address refusal does not cover it,
  and does not need to: no C program observes the CRT's address
  comparisons. The GOT slice revisits mixed libraries (*Open* below).
  Excluding canonical-PLT consumers from the guarantee was not chosen:
  the theorem would then silently fail to cover an ordinary C program.
  The GOT slice lifts the refusal by binding calls locally without
  binding address references locally, and its test plan includes the
  comparison. Not chosen: modelling
  interposition (the source call becomes possibly external, a semantics
  change and a premise in docs/TRUST.md), and a premise alone that no
  other module defines our names (unchecked, and `LD_PRELOAD` breaks
  it).
* **D2. Our own exported objects are refused first.** The first slice
  accepts `static` and unexported data and exported functions only. GOT
  access to exported objects (as GCC does, correct with an executable's
  copy relocations; `LinkModel.got` with `R_X86_64_GLOB_DAT` checking,
  and the lowering's proofs) comes later, as its own PR.
* **D3. Foreign objects are refused first.** An object defined in
  another module (`stdout`, `environ`) needs the GOT in a shared library,
  which has no copy relocations, so the object lies outside our image.
  That breaks `Open`'s assumption that the foreign objects our units
  declare lie in the image (`objsFit`, `declsFit`, the footprint,
  `Main.ImageMem`). The first slice accepts only a library whose
  linked units reference no foreign object. An unused declaration
  (`extern int x;` with `x` never used) does not count. C17 6.9p5
  requires no definition for it, and `Open.objsOf` already leaves it
  out, so no foreign storage enters the footprint. Changing the `Open` footprint
  statement is a later slice, through Kim's review.
* **D4. The library statement generalises the existing ones.** The
  existing statements (Theorem 2 and its companions) already run the
  image as an open process from `ImageStart` with the environment in
  control. For a library, the premises about how the image is loaded
  differ:
  * `Open.LinkLoaded` and `Link.LinkLoaded`: an executable loaded with
    its stack; a shared object mapped by `ld.so` at a bias, running on
    the caller's stack.
  * The footprint's stack.
  * The entries the environment may call.
  
  Those premises, the start predicate of the ruling, are generalised so
  that one statement covers both, since the proofs factor through
  `Open.lts`. That covers the start only. The caller-buffer design
  (state-dependent stack ownership, above) changes the transitions
  after the start too, and with them the simulation. For example,
  `VerifiedCC/Proof/Emit/SimCallIn.lean` uses `Open.bound` to build the
  next activation, and `VerifiedCC/Proof/Emit/EnvMirror.lean` consumes
  the current `Open.EnvMem` rule. The draft sent to Kim separates the
  start-only generalisation from that simulation work. The generalised statement text goes to Kim's review
  before any code. The draft says that the library's own calls to
  functions it defines are not interposable (D1), unlike GCC's default
  `-fPIC`.

  PR 5 (#646) implements the start-only part. The statements quantify
  over a link profile (`Link.Profile`: `exe` or `lib`). For `lib`,
  `Link.link` asks for no return label, `ForeignFor.envRetLabel` asks
  for none, the link takes a fresh return label that resolves nowhere
  (`Link.freshLabel`, `Link.link_lib_envRet`), so the load's boundary
  asks nothing of the one given, and the image exports no function
  (`Link.Linked.toImageAs`), so the milestone-2 call-in protocol does
  not apply. The statements take the same placement parameter (`bases`)
  for both, while each file kind keeps its own bias rule (a shared
  object's bias a multiple of the page, a PIE's of `loadAlign`,
  `Elf.File.biasAlign`). The stack, the entries, `ImageStart` and the
  footprint are as for an executable (at PR 5; since PR C2b-ii a shared
  object's footprint drops the stack, section 10). The proofs prove both profiles, and for `exe` the
  statements are unchanged. The start's trusted premises are in
  docs/TRUST.md, *Shared objects*. The work after the start, the
  caller-owned stack and its simulation, is #645's PRs A, B, C1, C2a,
  C2b-prep, C2b-i, C2b-ii, D and E (section 10, *The caller's objects on
  the same stack*). The statements' text did not change: the layout
  witness is a field of the events.
* **D5. `PT_GNU_RELRO` in the model comes first** (section 8; done in
  PR 2). With `-z relro` (GNU ld's usual configured default) and `-z
  now`, a library's `.dynamic` and GOT, its PLT slots included, lie in
  it, with GNU ld's default script; for a lazy link the lazily bound
  slots, which the loader writes later, stay writable; and `-z norelro` gives a
  library without one. PR 2 checks what a range covers (it meets none of
  our pieces, no code, and, as PR 2 had it, no extent of an object
  symbol of `L.symbols`: an unmentioned size-0 symbol by its address in
  the range, a mentioned one, of unknown extent, whenever it starts
  below the range's end, and a PIE's (just before #550, any `ET_DYN`
  file's, by `f.isPie`) unmentioned 8-byte `__dso_handle`
  exempt; since #244's foreign-RELRO PR only objects our units mention,
  `dynamicProblemsWith`'s current predicate, docs/TRUST.md, *The
  dynamic loader*; and every page is mapped); the header is optional
  in the general RELRO model (an executable may have none), though a
  shared object passing either check needs a nonempty protected range
  covering its dynamic section, which the reader requires in a writable
  load:
  the shared-object check (PR 4b) requires the
  protection its rules ask for: every `JUMP_SLOT` slot wholly on
  `PT_GNU_RELRO` pages (the coordinator's ruling: every slot, not only
  those a modelled call uses), and the lookup metadata, the dynamic
  section, the `PT_DYNAMIC` extent and the nonempty initialiser and
  finaliser tables meeting no writable load's pages or wholly on the
  protected ones
  (`ImageCheck.sharedLoadProblems`; the reader requires the dynamic
  section, and the full check the arrays' relocated entries, writable
  at load, so in the full check for them it means protected pages; section 10, *The PR series*). `Linked.relro` holds the kept, nonempty candidate
  ranges, and `readOnly` includes them. A
  range that meets another component's piece or an object our units may
  modify is dropped by the link (`Linked.relroKept`; the coordinator's
  ruling on PR 2, replacing a link refusal, which Theorem 1 rules out),
  and refused by the image check. The link with commons
  (`Link.linkWith`, docs/design/COMMONS.md, settled items 13 and 14)
  first drops empty and reversed candidates, then a nonempty one only
  where it meets a nonempty piece of another
  component that is not foreign, or a nonforeign common piece
  (`Linked.relroCandidatesWith`), classifying each piece by its placed
  owner, so a range of one foreign object over another foreign
  object's piece, as GNU ld lays out two GCC objects' `.data.rel.ro` in
  one PIE, survives the candidate filter; it then applies `relroKept`,
  which still drops a range meeting an object our units may modify, even
  when every piece it meets is foreign. `Link.link` keeps the rule
  above. The
  candidates are the page-rounded ranges of the headers
  (`ImageCheck.relroRanges`, empty ones included: none for a supported static
  `ET_EXEC`; a static PIE, `ET_DYN` without `PT_INTERP`, would count as
  dynamically loaded for the helper, but the reader refuses it before
  any model is built), as
  link-time virtual-address intervals (`p_vaddr`), which a PIE's rebase moves by `β` at both ends, as it moves
  the pieces (`Linked.rebase`). `ld.so` protects a shared object's `PT_GNU_RELRO` pages
  too, so the helper that reads the ranges (`ImageCheck.relroRanges`,
  which read them only with `PT_INTERP` before PR 2) also reads them
  for an `ET_DYN` file, which a shared object is, with no `PT_INTERP`;
  since PIC PR 4a the reader passes it one (below). glibc 2.34 keeps one address and size, and
  overwrites them as it walks the headers: in `dl-load.c` for a shared
  object, and in `rtld.c` for the main executable. Only the last header
  takes effect. Both executable entry points therefore refuse a
  dynamically loaded executable with more than one `PT_GNU_RELRO`
  header, rather than mark pages read-only that the loader leaves
  writable (`ImageCheck.relroCountProblems`, which classifies a
  constructed shared-object input the same way). It is a trusted PR.
  Before PIC PR 4a the shared-object case was exercised by the helpers
  alone; both image-check entry points now read a supported shared
  object with `Elf.File.toRawImage` and apply these checks to it, and
  still refuse a static PIE.

### Constraints

* `Open.lean` gets no exclusions specific to the PLT: a PLT call
  resolves through the link's symbol addresses.

### Open

* **Mixed libraries.** A `-shared` link with foreign units besides
  GCC's CRT objects is refused in the first slice (D1). The GOT slice
  revisits it, together with the cases that made the first slice refuse
  it: address references and `-fno-plt` GOT calls of foreign units
  under `-Bsymbolic-functions`, and assembler-resolved references the
  retained relocations do not show.
* **Function pointers passed into the library.** The intake admits
  function-pointer parameters (fn-ptr F3b-i), so a non-PIE C consumer
  can pass `f` to an export that calls it. When the link gives `f` a
  canonical PLT entry, as a non-PIC consumer's body reference does under
  `-fno-pie -no-pie` (GCC and GNU ld, §2), and the consumer passes that
  entry's address, the pointer is the stub's. What decides is the final
  link's binding of `f`, not the consumer's code model: when no unit of
  the executable gives `f` a canonical PLT entry, a `-fPIC -no-pie`
  consumer goes through the GOT and passes the address `dlsym` returns
  for `f` on the library's handle, as in D1, when the relocation's
  lookup and the handle's select the same definition (both the
  definition and the version are the lookup's: the library `f`'s only
  provider, and the relocation's version one whose body is the
  default's, as an alias can be, glibc 2.34's
  `pthread_create@GLIBC_2.2.5`, and another version need not be,
  `realpath@GLIBC_2.2.5`; an earlier provider in the global lookup
  scope supplies its body if it defines the version the relocation
  requires, or if it has no version table at all, an unversioned
  interposer, which glibc 2.34's `check_match` accepts for a versioned
  reference; either way recovery must follow the address the loader
  resolved, not map it to what a bare `dlsym` on the provider's handle
  returns), and a consumer naming `f`
  only in a static initialiser gets a loader-resolved word
  (`fa-dso-data`, §2), neither of them this case; when one does (another
  unit's non-PIC body reference to `f` resolving to the same symbol and
  version: a canonical entry applies to the references that resolve to
  it), the GOT slot and the word hold the canonical entry too (GCC 11.5, GNU ld 2.41: a `-fPIC` function
  returning `f` in such an executable returns the stub's address, unequal
  to `dlsym`'s), so they are this case as well. `Mem.IntToFunPtr` looks for an exact function-block
  address, so it does not recover our `f` from that pointer. Calling it
  enters the PLT stub, environment code, which jumps to `f` keeping our
  return address: the tail-jump case, outside the guarantee by its
  premise. Since fn-ptr F3b-i the slice has function-pointer parameters,
  so the case arises through one, as it already did through a function
  pointer the consumer stores in an object the library shares: that call
  has no block at the supplied address and is `c17-151` in
  docs/C-SEMANTICS.md, not yet kept out, even when the library refers to
  `f` and so has a block for it, at another address (by external linkage
  the consumer's `f` and the library's denote one function, 6.2.2p2, and
  the call is at a compatible type, 6.5.2.2p9). Resolving such an incoming
  canonical PLT address, owned by the executable, to the block of the
  library's own `f`, at the library's body address, is the GOT model's
  (#859), when the lookup that gave the entry resolved `f` to the
  library's definition and version, not callback registration's: #236 is for functions the units
  neither refer to nor were given, and this `f` is the library's own.

### The PR series

Each PR is reported before it starts.

1. This section. No code.
2. **TRUSTED**: `PT_GNU_RELRO` in the model (D5).
3. **TRUSTED**: the compiler: when `Compile.Opts.codeModel = .pic`
   only, a local alias for every emitted non-weak function definition
   with external linkage, with its emission proofs (D1); and, for every
   code model, the import call's lowering theorem over `SimCall`'s
   proof (*What GCC emits*, above; `importCall_lowering`). Verified emission then depends on
   the unit's code model, which PR 3 adds to `Opts`
   (`VerifiedCCSpec/Compile/Error.lean`). That moves the statements'
   dependency fingerprints and goldens but leaves the text of
   `VerifiedCCSpec/Correctness.lean` unchanged. So PR 3 waits for Kim
   only if it changes Correctness.lean text, such as `Opts.TagOk` or a
   statement that constrains the mode (the coordinator, under Kim's
   decisions 22c and 23a). It does not wait for PR 5. Theorem 1 already takes each unit's own
   `Opts` (`units : List (Opts × Ast.Program)`), so a link of PIC and
   non-PIC recorded objects is covered unit by unit. PR 6's record
   change is what lets the driver replay each unit with its own mode.
   In an executable, a non-weak
   definition is not preempted either, so the alias binds as the link
   does. For executables, calls to weak definitions stay on the ordinary
   path of symbol resolution: the assembler would bind an alias call to
   a weak body, though a strong foreign definition wins the link (the
   `wcall-foreign` fixture, `tests/link-image.sh`). In a library, a
   call to a weak definition is likewise left to the link, where
   `-Bsymbolic-functions` binds it to the definition that won.
   Status: implemented. `Opts.codeModel` is the asm library's
   `CodeModel`, with no default; the driver sets `nonPic`, `pie`, or, since PR 6a,
   `pic` for `-fpic` and `-fPIC` (`Driver.CUnit.codeModelOf`). Under `pic`,
   `emitFunc` (`Backend/X64/Emit.lean`) starts with `entryLabels`, which puts the alias `.Lv<encTag tag>_<fi>_a` (from `aliasCode`; `fi` the
   function's zero-based position in `Mx.Unit.funcs`, the unit's function
   definitions, internal ones included; an earlier declaration can set
   where a definition comes in that order, as in `srcFwd` of
   `Compile/CodeModelTests.lean`) just before an external
   function's label, and `callLabel` (`Backend/X64/Seq.lean`) sends the unit's direct calls of
   its own external functions to it. The compiler emits no weak
   definition. The call lowering theorem is `importCall_lowering`
   (`Proof/Emit/SimCall.lean`; see it for its premises): an import
   call is `call f.name`, and its step is one `Open.Step` to
   `Image.addr f.name`, with the return address pushed.
   `ev_call_direct` uses its effect (`importCall_wp`), and takes the
   push fault apart (`ev_call_pushFault`). In a checked ELF image that
   gives the import a PLT symbol (`Elf.File.pltSymbols`, for
   dynamically linked executables and, since PIC PR 4a, shared objects) that address
   is the PLT entry; for a foreign function linked into the image it is
   the function's own. The tests
   (`Compile/CodeModelTests.lean`) check the emitted labels and calls,
   and the placed targets of the calls in model links (PIC with PIC, with
   non-PIC, and with a foreign `imp`).
4. **TRUSTED**: the reader and the check of a shared object. It accepts
   an `ET_DYN` file without `DF_1_PIE` or `PT_INTERP`, and checks our
   ELF exports. Three lists stay distinct. The model's symbols
   (`definedFuns`, which `TotalStatement`'s `L.exported` must contain)
   are every external function definition (`definedFuns` keeps
   function definitions only), as today. A data definition with
   external linkage is not one of them, whether or not D2 lets it be
   exported. The call-in entries are
   what the boundary's call-in rule admits, which the open statement
   uses. The ELF exports are `.dynsym`'s names, which the image check
   validates. The D4 statement uses them only to say that a
   default-version lookup on the checked library's own handle
   (`dlsym(handle, name)`) finds the entry, and only for the validated
   exports: the `.dynsym` names that are model function symbols of our
   units, each checked to be found at its checked entry. Other defined
   names carry no promise. These are the CRT's, and names that GNU ld
   adds without an input or a linker script
   (`-Wl,--defsym,extra=ADDR(.fini)` gives a lookup-visible `extra`
   that resolves to CRT code, neither `SHN_ABS` nor an entry). They are
   environment symbols. A `--defsym` that reuses one of our names is
   still refused, since that name's lookup must find our entry. It does not speak of a
   consumer's ordinary lookup, which in D1's two-unit example finds the
   executable's own definition of the name. A version script can hide an
   external `helper` from `.dynsym`. It stays a model symbol and stays
   eligible for a valid call in by address. `C.ExportReach.sym` makes an
   external-linkage definition shared from startup, and
   `C.CallInTarget` uses that sharing, not ELF visibility. So
   localisation removes named lookup only, and the escape requirement
   is for internal-linkage functions. The first slice refuses forming
   `&helper` in our units (D1), which does not change that eligibility. The ELF list therefore narrows neither the call-in
   boundary nor `TotalStatement`'s. GNU ld 2.41 makes such a
   hidden definition `STB_LOCAL` in `.symtab` and drops it from
   `.dynsym`, and the same happens to an external data definition
   hidden to comply with D2. `Elf.File.rawSymbols` discarded local
   definitions before PIC PR 4a, so `LinkCheck.symErrors` reported the
   model symbol missing; it now keeps a shared object's qualifying
   locals (`Elf.File.localCandidate`), and since #245's second part a
   dynamically linked executable's too, where the model takes no foreign
   definition from one (`ImageCheck.modelWith`). Keeping one is reader
   intake, not acceptance: the full check still refuses a shared
   object's localised hidden definition, for now (`hiddenLocalized`),
   and accepts a localised one in an executable only for a hidden
   definition of ours. The shared profile therefore validates localised
   definitions separately from the dynamic exports. A model symbol of
   ours that is not in `.dynsym` must be a `.symtab` definition, local
   or global, under its own name, at its checked address, in our
   pieces. A library without `.symtab` (stripped) is refused.
   `dynExport` no longer runs on a shared object; our exported objects
   are refused by `ImageCheck.sharedExportProblems` (D2). Each `.dynsym` symbol defined with an ordinary
   section index (not `SHN_ABS`, whose rule follows) in our pieces must
   be an entry: a definition of our units with external linkage (when
   an interface was supplied, also a function that the boundary's
   call-in rule admitted, `Open.entriesOf`, until AbiMatch's PR C2c
   removed the entry list; the export policy is a check of the image,
   separate from that rule), under
   its own name, at its checked address. It must also be an `STT_FUNC`
   definition with an ordinary section index whose address is in our
   `.text` piece (the address is checked, not which section the index
   names), so that `ld.so` adds the
   load bias to it as to the entry. Every lookup-visible `SHN_ABS`
   symbol in `.dynsym` is refused, wherever its value lies and whatever
   its type: `STT_FUNC`, `STT_OBJECT` or `STT_NOTYPE`, all of which
   glibc's `dlsym` resolves (`Elf.lean`'s lookup rules). glibc does not
   rebase such a symbol, so a fixed value outside our pieces at bias 0
   could fall in them at another admitted bias. One whose value equals an entry's link-time
   address is refused too, and a negative fixture covers it. Its
   location is not enough: glibc must also find it. The check requires
   each export to be found by the loader's lookup through the hash
   table (`Elf.File.lookupFinds`, as for a PIE's own objects), with
   default visibility, `STB_GLOBAL` binding and its default version.
   The hash walk alone accepts an `STB_LOCAL` candidate, which glibc
   ignores. An export it cannot find so is not promised as one, and a
   negative lookup fixture (an `STB_LOCAL` entry) sits beside the
   `SHN_ABS` one. Named GNU symbol version definitions on the library's
   exports are outside the first slice. Versioned imports are not: a
   minimal GCC library already imports `__cxa_finalize@GLIBC_2.2.5`
   through the CRT, and that stays accepted.
   GNU ld 2.41 emits a version node `V1` as a lookup-visible
   `STB_GLOBAL`, `STT_OBJECT`, `SHN_ABS` symbol of value 0, which the
   blanket `SHN_ABS` refusal rejects, so a library linked with a named
   version script is refused even when each export passes. The fixture
   plan records that refusal (glibc 2.34's `dlsym(handle, "V1")`
   returns NULL). Any other dynamic symbol there
   is refused: another name at an entry's address (a dynamic alias,
   which the duplicate-name check of `Elf.File.rawSymbols` does not
   catch), or an object. The library statement takes its exports from
   the same list.
   
   Refusing a foreign object other than GCC's CRT objects that gives the
   link an input section (`link.shared.foreign`, D1; a shared library
   linked against gives none) is PR 6b's, in the driver's `-shared`
   link (`Driver/Main.lean`), with the link map; the
   standalone check accepts a target in other foreign executable code.

   It accepts `R_X86_64_RELATIVE` relocations, `R_X86_64_JUMP_SLOT`
   only for names with no definition in the library's `.dynsym` (D1), and
   `R_X86_64_GLOB_DAT` and symbolic `R_X86_64_64` relocations (whatever
   definition they name, the library's own included) only with their
   fields outside our pieces.
   
   Eager binding carries over from the PIE check. The driver is to link
   with `-Wl,-z,now` (PR 6b's `lean-cc -shared` does), and the
   check requires `DF_BIND_NOW` (or `DF_1_NOW`,
   or a `DT_BIND_NOW` tag),
   which makes `ld.so` bind the library's slots when it loads it, even
   under `dlopen`'s `RTLD_LAZY`. docs/TRUST.md's loader-environment
   premises (`LD_PROFILE` unset, no active loader auditing) carry over
   too. For a library, the premise is no active auditing however the
   auditor was loaded: `LD_AUDIT`, or the host executable's `DT_AUDIT` or
   a `DT_DEPAUDIT`. In glibc 2.34, an auditor with PLT hooks can keep
   `_dl_relocate_object` from honouring `DT_BIND_NOW` under
   `RTLD_LAZY`. Checking the library alone cannot rule out the host's
   tags. A first PLT
   call therefore never enters the resolver. Each `JUMP_SLOT` slot (every
   one, not only those a modelled call uses: the coordinator's ruling)
   must also lie wholly on the pages the single `PT_GNU_RELRO` header
   protects, both its ends rounded down to the page (a slot below the
   header's raw start but on its first page is protected). `-z now` fixes when glibc fills a
   slot, not whether it stays read-only, and a foreign constructor
   could otherwise change its destination after binding. A refusal
   fixture uses a layout that leaves a slot writable. The same holds
   for the loader metadata, as the checker's protection policy:
   `.dynsym`, `.dynstr`, the hash tables, the version tables,
   `.dynamic`, `PT_DYNAMIC` and the nonempty `DT_INIT_ARRAY` and
   `DT_FINI_ARRAY` tables must meet no writable load's pages or lie
   wholly on protected pages (on a later lookup `do_lookup_x` rereads the
   `DT_SYMTAB` and `DT_STRTAB` entries of `.dynamic`, then the symbol and
   string tables, and walks the hash table and `.gnu.version` through
   pointers cached in the `link_map` (`l_versyms` for the latter);
   version checking at load (`_dl_check_map_versions`) builds the version
   records from `.gnu.version_d` and `.gnu.version_r` once, and walks a
   provider's `.gnu.version_d` again when a later `dlopen` brings a
   consumer of its versions). Two more layers: the reader requires the dynamic
   section in a writable loadable segment and `PT_DYNAMIC` `PF_W`
   (`Elf.File.dynamicErrors`), and the full check (not `--loader-only`)
   requires each nonempty array entry to have a relative relocation,
   whose field the reader requires in a writable, non-executable section
   (`dynRelocErrors`). So in an image the full check accepts, `.dynamic`
   and the nonempty arrays are writable at load and must be on the
   protected pages, and only the lookup tables can be in an initially
   read-only segment.

   Protection at load time does not keep these bytes for the rest of
   the run. A host can change or unmap foreign memory outside
   `Image.visible`, which the open boundary's `Open.Private` and
   `Open.Scribble` steps allow today, or change a mapping's protection
   later, and a dependency's constructor can run after this library is
   relocated and protected but before its own initialisers are read.
   The guarantee therefore carries an ongoing premise. From the modelled
   post-relocation state, each range the check relies on keeps its
   bytes, stays mapped and keeps the access the loader's use needs
   through the loader's last use of it. Read access is needed for the
   slots, the tables, `.dynamic` and the lookup metadata, and execute
   access for the CRT routines that the initialiser and finaliser tags
   name. A host that removes read access from a checked slot's page
   without changing its bytes breaks the premise, just as a write
   would. The initialiser
   tags (`DT_INIT`, `DT_INIT_ARRAY`, `DT_INIT_ARRAYSZ` in `.dynamic`) and
   the `DT_INIT_ARRAY` table are kept until `ld.so` has run this
   library's initialisers. The checked `JUMP_SLOT` slots and the lookup
   metadata are kept until the library is unloaded, or the trace ends.
   So are the PLT entries (`.plt`, `.plt.sec`) that a modelled call
   goes through: their bytes, their mapping and their execute
   permission, through their last modelled use. `Open` records a call
   out at the entry without fetching the stub, so a host that removed
   execute permission from a PLT page would make the hardware fault
   where the model records a normal call. The premise excludes that
   (PLAN.md's linked-bytes requirement covers resolved branch targets).
   So is what glibc rereads when `dlclose` unloads it: `.dynamic`, with
   its `DT_FINI`, `DT_FINI_ARRAY` and `DT_FINI_ARRAYSZ` tags, and the
   `DT_FINI_ARRAY` table. The check validates the targets of both
   tables. Their preservation is a premise on the concrete environment,
   not a check of `Open`: a metadata byte outside `Image.visible` and
   the code can satisfy `Open.Private`. A trace that changes those
   ranges, by a listed write or an unlisted one, is outside the
   guarantee. They are
   reserved against announcements too, as a premise on the concrete
   environment; it is not one of the allocation guards
   (`C.Mem.EnvOps.alloc` over `C.EnvSpec.area`, and `Open.Ops.alloc`).
   Where those guards hold, both models admit an announcement of the
   bytes of a `.dynsym` in a read-only, non-executable load outside
   RELRO and the `.rodata` hull, which `Elf.File.rawSections` omits and
   `Image.readOnly` does not reserve; this premise excludes
   it, and so, for a physically read-only page, does the general
   premise that announcements are of storage the process can write
   (docs/TRUST.md).

   The compiled image itself is covered the same way, with one
   distinction. Throughout the run, our pieces stay mapped and keep the
   access permissions that the model assumes for them
   (`X64.Image.perms`: code executable, writable data writable,
   read-only data readable). So does the whole modelled stack, not only
   the live frames: all of it stays mapped readable and writable, and
   its guard stays unmapped. Otherwise a host could revoke an unused
   stack page between calls, and the next export would pass the
   return-slot checks and then fault in its prologue outside the guard.
   Only the ownership of the stack's bytes varies by activation. Code, read-only data and the
   loader metadata also keep their bytes. Writable data and the stack
   do not: their bytes change through compiled stores (a prologue's
   frame, the `static` update of the fixture below) and through the
   environment writes the boundary permits, and through nothing else.
   A host that made a page with a private writable
   counter read-only between calls would otherwise let the model
   increment the counter on the next export call while the real store
   faults. This changes the contract's statement, and it goes to Kim
   with the D4 text.
   
   It comes with `tests/link-image.sh` fixtures and one mutant per new
   rule. Among the fixtures is a run-time one for a genuine import: a
   checked library loaded with `RTLD_LAZY`, whose export calls a
   function defined in a separate dependency. A negative variant, with
   an unresolved strong import, shows that `-z now` fails at load time,
   not at the first call. A positive fixture runs an export that reads
   and updates a `static` object through a statically initialised
   pointer in a checked unit's data, a load-and-run check of glibc's
   relocation of an `R_X86_64_RELATIVE` word of our own pieces (it does
   not use `checkFile_nil_at`).
   The CRT's relative relocations lie outside them.

   Status: split in two (the coordinator). PR 4a, implemented: the
   reader (`Elf.File.isShared`, `sharedLayoutErrors`, `DT_SONAME`,
   `e_entry` not validated as a startup address, a static PIE told by `DF_1_PIE`), the bias
   alignment of the page (`Elf.File.biasAlign`), the exports and the
   `SHN_ABS` refusal (`ImageCheck.sharedExportProblems`), the localised
   definitions (`Elf.File.rawSymbols`), no startup symbol
   (`ImageCheck.sharedStartProblems`), and the placeholder return label
   (`CheckImage.sharedEnvRet`), with `tests/link-image.sh` fixtures (the
   units compiled at the PIE level, which emits the PIC code for units
   with no alias call; `call.c`'s same-unit call, which PIC code would
   send through the local alias, makes its pair a PIE-mode test of what
   the linker and the reader make of a direct call to an export) and
   mutants; docs/TRUST.md, *Shared objects*,
   records the premises of 4a's checks that PR 5's statement takes. PR 4b
   records the relocation premises, the conditions before the modelled
   start and those on import destinations at each use there too, for
   PR 5's D4. PR 4b, implemented: the relocation rules
   (`Elf.File.dynRelocErrors`: no `R_X86_64_COPY`, `R_X86_64_JUMP_SLOT`
   only for names with no definition in `.dynsym`; `Elf.File.dynamicErrors`:
   each initialiser and finaliser tag at most once; `Elf.File.selfObjects` has no object of a
   shared object, so an `R_X86_64_64` naming the library's own object is
   not a bias relocation), every `JUMP_SLOT` slot on the `PT_GNU_RELRO`
   pages and the loader metadata (lookup tables, `.dynamic`,
   `PT_DYNAMIC`, the nonempty initialiser and finaliser tables; the
   reader's rules make `.dynamic` writable at load, and the full check's
   relative-relocation rule the nonempty tables) meeting no writable load's
   pages or wholly on the protected ones (`ImageCheck.sharedLoadProblems`; every slot, the
   coordinator's ruling, so a layout that leaves a slot unprotected, as
   `-z norelro` does, is a recorded refusal, docs/COMPLETENESS.md), the initialiser and finaliser
   targets in foreign code outside our pieces, with the table and size
   pairing (the full check only; `--loader-only` checks neither)
   (`ImageCheck.initFiniProblems`), the bias
   transfer of a library (`Elf.File.BiasOk` a multiple of `biasAlign`,
   the page for a shared object, and `PieTransfer.checkFile_nil_at` for
   every `isPie` file that passes the full check, the entry point's
   facts an executable's), and the
   loaded-run fixtures of `tests/link-image.sh` (an import from a
   separate dependency under `RTLD_LAZY`, an unresolved import failing
   at `dlopen` with a `-z lazy` control that loads, our relocated
   `R_X86_64_RELATIVE` word, and a library with `e_entry` outside every
   loadable segment). The refusal
   of other foreign objects (`link.shared.foreign`), which also
   authenticates the initialiser and finaliser targets as GCC's CRT
   code, needs the link map and is the driver's (PR 6b).
5. The library statement (D4), through Kim's review: start-only, PR 5
   (#646, above); the work after the start is #645 (PRs A, B, C1, C2a,
   C2b-prep, C2b-i, C2b-ii, D and E). Status: done. Unifying the executable's
   stack with the library's is #723, and a second stack window for the
   incoming stack arguments is #724.
6. The driver: as GCC does, `-fpic` defines `__pic__` and `__PIC__` as
   1, `-fPIC` defines them as 2, and both leave `__pie__` and `__PIE__`
   undefined. A driver fixture tells the two PIC levels apart, and both
   from PIE. A `-shared` link (with `-Wl,-z,now` and
   `-Wl,-Bsymbolic-functions`, D1) is checked as a library. The D1
   two-unit test lands here (6b). Before 6a, a unit's record (`Driver/UnitRecord.lean`)
   held only a numeric PIE level, which `Driver/CUnit.lean`
   replayed as a PIE setting. 6a gives it a distinct code-model kind (PIC or
   PIE, and the level), so that a `-fPIC` object's replay seeds
   `__pic__` and `__PIC__` and no `__PIE__`, before its recorded `-D` and `-U` apply. The local aliases
   (PR 3) depend on that kind alone, not on whether the invocation also
   links with `-shared`: every PIC compile emits them for its non-weak
   definitions, so that a replay from the record reproduces the
   assembly that `CUnit.compileRecorded` hashes. A `-fPIC` object linked
   into an executable is accepted with its aliases intact. Its alias
   calls are already bound to the unit's own non-weak definitions, and
   in an executable such a definition is not preempted either (PR 3), so
   the aliases bind as the link would. By default GNU ld makes a strong
   duplicate elsewhere a link error. The driver accepts the user's
   `--allow-multiple-definition` (`Driver/ToolArgs.lean`), and with it
   and the foreign definition first, GNU ld 2.41 links a PIE whose
   public `f` names the foreign body while a local alias still calls
   ours. The image check refuses that link: the symbol's address does
   not match our checked definition. A fixture covers that override
   case, and another links a `-fPIC -c` unit into a PIE and checks it.
   For each driver call site that compiles a unit (`compileToAsm`,
   `compileCSrc`, `compileRecorded`, `AstRecord.checkWith`), a test at a
   PIC level observes the code model reaching that compile (PR 3's tests
   observe only the level, since `nonPic` and `pie` emit the same code):
   for `compileToAsm` and `compileCSrc`, the assembly carries the
   aliases; for the replays (`compileRecorded`, `checkWith`), the
   fixture is an alias-bearing compile, checked so on its own, and the
   test asserts the replay's assembly-hash comparison (the record's
   stale-unit gate in `--check-image`, the asm digest in the record
   check), which a replay under another model fails even where the
   linked bytes agree (`call g` and `call .Lv…_a` can link alike). For
   `checkWith`, that needs the AST record to name the PIC kind too: its
   `config.codegen` gets the code-model kind beside the level, the proof
   identity and the writer take `pic` from it, and the checker replays
   under it. Tests compile the D1 two-unit library (`f` calling the
   other unit's `g`) with `-fPIC -c`, then make a separate checked
   `-shared` link, and build the same library in one `-fPIC -shared`
   invocation. Both are checked by their own `-shared` link.
   The user's `-fvisibility=` other than `default` and `hidden` (#245)
   and `-Bsymbolic` are refused for now; in a shared object a hidden
   definition the link localises is refused by the image check
   (`hiddenLocalized`, ack 111). docs/DRIVER.md.

   Status: split in three (#243, #660). **6a, the compile side, is implemented**:
   `-fpic` and `-fPIC` (`Codegen.pic`, `Options.picLevel`; the eight
   code-model flags one family, the last winning, as in gcc), their
   macros (`Frontend.pieMacros`), `CUnit.codeModelOf` selecting `pic`, the
   unit record's code-model word (`pic1`, `pic2`;
   `UnitRecord.codeModelWord`) and the AST record's `config.codegen.pic`
   and `source.pic`. Each replay takes the levels from its own input:
   `compileRecorded` from the decoded unit record note the linked ELF carries (the executable link's pre-scan having found where each note came from), `--c-unit` and
   `--emit-c-unit` from the invocation's code-model flags or the host
   default (as for PIE), and `checkWith` from the AST record's
   `config.codegen`. `compileProgram` and `emitText` take
   the code model itself (`scripts/main-compiler.txt`). Tests
   (`tests/run.sh`, the driver area's code-model block): both PIC levels
   under either host default, the aliases in the assembly, a checked
   executable link from a `-fPIC -c` object and in one invocation, the
   replays, a `-fPIC` unit with a `-fPIE` or `-fno-pie` one in one
   executable, a stale `-fPIC` note refused, the AST record's PIC level
   (and its boundaries, `tests/driver/ast-record.sh`), `-fPIC -shared`
   refused (6a's fixture, which 6b replaced with its own), and the
   `--allow-multiple-definition` override refused by the image check.
   **6b**, the checked `-shared` link (#660; docs/DRIVER.md, *Shared
   objects*), is implemented. The driver's `-shared` adds `-z now`,
   `--emit-relocs`, `-z relro` and `-Bsymbolic-functions`, takes only
   `pic` units, and checks the image as a shared object, with `_fini` as
   the environment's return label and no start symbol. From the link map
   (`link.shared.foreign`), as D1 above asks: every foreign object that
   gives the link an input section, kept or discarded, is one of GCC's `crti.o`, `crtbeginS.o`, `crtendS.o` and `crtn.o`, by
   real path against the host gcc's own, found with no option of the
   invocation and the search variables cleared, with `-B`, `--sysroot`,
   `-nostartfiles`, `-nostdlib`, a user-supplied linker script and
   the variables refused, each of the four once; what each file with
   records places in allocated output sections is exactly its units'
   pieces, but for read-only call frame information (docs/DRIVER.md,
   *Shared objects*); the output `.init` and `.fini` are
   `crti.o`'s then `crtn.o`'s, with `DT_INIT` and `DT_FINI` at their
   start, and the table entries' targets are in the CRT's code
   (`CheckImage.sharedProvenanceProblems`). The link takes only the
   linker options and `-z` keywords the driver lists
   (`Build.sharedLdOptions`, `Build.sharedZKeywords`), and no input
   given to the linker itself (but one spelled as an input the driver
   is also given, the same file). A linker script the link loads is
   the toolchain's, in gcc's or ld's own library directories (read from
   the map's `LOAD` rows).
   `VerifiedCC/Target/LibLink.lean` relates the check's link to PR 5's
   `.lib` profile: a link that succeeds under either profile succeeds
   under `.lib`, with the same pieces. Tests (`tests/run.sh`, the driver
   area), each library at a fresh path with the check seen in the time
   report: `-fpic` and `-fPIC` libraries in one invocation, from
   `-fPIC -c` objects, from an archive member and from a partial link of
   lean-cc units; the D1 two-unit test (the library's `f` calls `g` of
   its other unit, which binds within the library though the executable
   defines another `g`, with a control linked without
   `-Bsymbolic-functions` that binds it to the executable's); the
   initialiser fixture above; and the refusals (a `-fPIE`, `-fno-pie`
   or non-PIC unit or object, a foreign object, partial links with
   gcc's code and with a common symbol, an archive of which the link
   takes no member, units of declarations alone, `-B`, `--sysroot`,
   `GCC_EXEC_PREFIX`, `-nostartfiles`, a linker script, `-z lazy`,
   `-z norelro`, `-Bsymbolic`, `-nostdlib`, `-static`, `-pie`,
   `-no-pie`, the linker's `-pie`, `-r`, a link with no lean-cc unit,
   the linker's own `-shared`, `-init`, `-fini`, `--remap-inputs`,
   `--defsym`, `-z muldefs`, an input given to the linker itself, and
   `-z nodlopen`, which the image check refuses after the link, leaving
   an earlier output as it was), with `-nodefaultlibs`, `-nolibc` and
   `--gc-sections` links checked.
   **6c**, the consumer relaxations below (#722), is implemented: a
   checked link against a checked library.
   
   A checked library also carries its units' records (`.note.vcc.unit`,
   which GNU ld keeps in a shared object). Before 6c a link that loaded
   a shared library with records was refused, both when it was named
   (`UnitRecord.prescan`) and when it was loaded through a linker script
   (`Driver/Main.lean`, after the map). A consumer link against such a
   library treats it as foreign, as any shared library is: part of the
   consumer's environment. Its records are ignored, neither replayed
   nor trusted. The consumer's guarantee does not rest on the library's,
   so the consumer link does not recheck it. A recheck could not
   establish the library's guarantee anyway. From the final bytes it
   cannot tell that every byte outside the recorded units came from the
   CRT objects (GNU ld merges their `.text` with the rest), and it would
   need the recorded sources at their recorded paths
   (`CUnit.compileRecorded`), which an installed library does not ship.
   The library's own guarantee comes from the check of its `-shared`
   link, which has the link map. 6c therefore removes both refusals: the
   pre-scan skips a shared library's records, and the map's loaded
   files are not read for them. Fixtures (`tests/run.sh`, the driver
   area's *Shared objects* block and *Separate links*) link a
   checked consumer against a checked library, directly and through a
   linker script, and against a library linked by plain `gcc -shared`
   from recorded objects: the consumer is checked the same way in each
   case.

Later: the GOT slice (D2's GOT access, D3's foreign objects), which also
covers function addresses through the GOT (section 2's deferred cases).
Its design must settle two points this note leaves to it. Function
identity: binding calls locally while address references stay
preemptible does not by itself keep `&f` equal to the function `f()`
reaches. With `LD_PRELOAD` supplying another `f`, the call reaches our
body while `&f` resolves to the preloaded one (GCC 11, GNU ld), so the
slice needs a resolution rule or premise that tells a canonical PLT
address of the same function from another definition's. Static
initialisers: `static int (*p)(void) = f;` with `f` imported needs the
loader to write the resolved address into `p` through a symbolic
relocation, which GOT-load lowering does not establish. The slice
either covers symbolic relocations of our initialisers or keeps the
case refused, as the check refuses it today (section 2).

## 11. The GOT slice (#859)

Status: **design notes for G2, with G3's proposed statement text.** The
survey, plan and PR series are in #859. G2 is the link model and the
check. G3 changes `VerifiedCCSpec/Correctness.lean` and waits for Kim.
The asm library's relaxation lemmas (A1) and the ruling on the library's
own functions' addresses (G6) are ledger 229.

### Measurements (GCC 11.5, GNU ld 2.41, glibc 2.34)

* For `movq s@GOTPCREL(%rip), %r`, `as` emits `R_X86_64_REX_GOTPCRELX`.
  When `s` binds in the output, `ld` rewrites the instruction: to
  `lea s(%rip), %r` in a PIE or a shared object, and to `mov $s, %r`
  (`48 c7 c0+r`, a sign-extended imm32) in a non-PIE executable. All
  three forms are 7 bytes, so relaxation moves no label. An import keeps
  the load, through a slot with an `R_X86_64_GLOB_DAT`.
* `ld` relaxes plain `R_X86_64_GOTPCREL` too (`as
  -mrelax-relocations=no`): from `mov` to `lea` in a PIE. Only `ld
  --no-relax` keeps the load, which then reads a `RELATIVE` slot. So the
  model includes the relaxation.
* Under `-Bsymbolic-functions`, the GOT reference to a function the
  library defines binds locally as well: it is relaxed to a `lea` of the
  body, or reads a `RELATIVE` slot. A gcc `-fno-pie -no-pie` consumer
  with a canonical PLT entry then compares unequal. Without the flag the
  slot is `GLOB_DAT` and the two compare equal. No `ld` option binds
  calls locally and leaves address references preemptible, so D1's
  sentence on how the GOT slice lifts the refusal does not hold. G6
  waits on ledger 229 B.

### G2: the link model and the check (no emission, no statement change)

* **Slots.** The ordinary statements link through `Link.linkWith` and
  the joint one (`DynLinkedFrom`) through `Link.link`, both over the
  units' components and the foreign ones, so the slots come in as
  input, on a foreign component: `Component.gotSlots : List (Label ×
  Nat)` names, for the linker's `.got` piece (opaque, `.data`), each
  claimed name with a claimed slot address. Both links keep in
  `Linked.got : List (Label × Nat)` (`gotKept`) the candidates that pass
  the slot rules. They drop, and do not refuse, any candidate on one of
  our units, any not wholly inside a single `.data` piece of its own
  component, any for a name that is a definition row or a label of our
  units, and both candidates of a clash (two that overlap, or two for
  one name). In the joint link, slot names are renamed with the image's
  other names, and a raw `$` spelling is listed twice so that it is
  dropped while its range still counts (`Link.renameComp`). The kept
  slots are then pairwise apart and for distinct names
  (`gotKept_pairwise`). Dropping rather than refusing keeps Theorem 1's
  totality, whose `ForeignFor` says nothing of slots (coordinator's
  ruling, G2a). A dropped slot adds no memory claim: the 8 bytes at its
  candidate address keep the usual piece and loader rules of the piece
  that holds them, if any (data, our data or code), and so do the bytes
  of the name it is for. A retained GOT load (not relaxed) of ours needs a kept slot for
  its name, and is refused otherwise. A relaxed reference to a name the
  image defines needs no slot. The check builds that component from
  the image. A slot is an 8-byte field in an allocated, writable,
  non-executable section, wholly on the `PT_GNU_RELRO` pages.
  It is written by exactly one dynamic relocation, an `R_X86_64_GLOB_DAT`
  with addend 0 against the name, whose version is the one the image's
  `.dynsym` gives it. It meets no other field, none of the loader's
  metadata, and none of our pieces. A name the image defines is relaxed
  instead (below). An image linked with `--no-relax`, which has a
  `RELATIVE` slot, is refused. So is a relaxed reference whose target
  is a PLT entry (`pltSymbols`).
* **Relaxation form.** Whether `ld` relaxed to the `lea` or to the
  `mov $imm32` depends on the output's kind (an `ET_EXEC` takes the
  second), which `Profile` does not record. The linker's component
  carries it (`Component.fixedLoad : Bool`, added in G2a, whose value
  the later image reader supplies: true for an `ET_EXEC`). That keeps Correctness.lean's text unchanged: the
  statements already quantify over every foreign component. The link
  takes the flag from any component (`Linked.fixedLoad := cs.any
  (·.fixedLoad)`, G2a); which component carries it, and agreement with
  the image's `e_type`, are the image reader's to check.
* **Model.** `Linked.model` keeps `got _ := none` for the static
  argument. The loaded model is `Linked.modelAt (res : Label → Option
  Int64)`, with `pre l = true` and `got l = some slot` for a slotted
  name, `sel l = (res l).map ({ addr := · })` for it, and every other
  name as before. `modelAt_wf` holds for every `res`: a slotted name is
  not `inUnit`, so `Wf.lookup` is vacuous for it.
* **Bytes.** `Linked.exe` resolves the `.got` modifier: `S` is the slot's
  address for a slotted name. A reference to a name the image defines is
  rewritten as `ld` rewrites it (to the `lea`, or to the `mov $imm32` in
  an `ET_EXEC`, where the address must fit), using A1's predicate for
  when `ld` relaxes. `LinkError.modifier` is kept for `@PLT`, `@TPOFF`
  and the other modifiers. LinkTests' `sse_got_rejected` stays a
  refusal: its four SSE and FMA operands name our own `counter`, whose
  slots the rules drop, and the relaxation applies to `movq` loads only.
  The acceptance tests are a `movq` GOT load of an import with a kept
  slot, and an image with a real RIP-relative GOT load and its matching
  `GLOB_DAT` slot, rather than ImageTests' synthetic `reloc_gotpcrel`.
  Each slot rule has a fixture. In G2a these are successful links whose
  GOT lacks the dropped slot (LinkTests, *GOT slots*). The image check's
  slot rules (relocation, RELRO, version) get refusal fixtures of their
  own.
* **Two images' slots for one import** (a limit of the joint link). An
  executable and a library may each have a GOT word for one exported
  import. `Linked.got` maps a name to one slot, so the clash rule drops
  both, and a `.got` operand of that name in the joint link stays
  refused. Supporting it needs a slot key that tells the referring
  images apart. Until then it is a completeness limit of the joint
  statement.
* **The loaded slots.** `Link.GotLoaded L s₀` is part of
  `Open.LinkLoaded`. It is a premise of the statements, in Open.lean,
  not in Correctness.lean's text. Its clauses:
  * (a) each slot holds 8 bytes at load (`X64.load64`), its value
    `gotValue L s₀ l`;
  * (b) the value is outside our pieces and our text, or is the address
    a foreign piece of the image gives the name (a canonical PLT entry);
  * (c) the slotted names our units name (`Iface.extNames`) have
    distinct values, distinct also from every other external's address
    in the image;
  * (d) the slot is on `Image.readOnly`'s pages, so it stays as loaded.

  TRUST.md, *The dynamic loader*, gains the loader facts behind (a) and
  (d), and the premise (c). (a) and (d): glibc writes a `GLOB_DAT` field
  with the global lookup's result for the name and version, the
  definition its `JUMP_SLOT` and a symbolic `R_X86_64_64` against the
  same name get too, before any of our code runs (`-z now`), then
  protects the RELRO pages. (c) is a premise, not a fact: aliases in a
  library, such as glibc's `fopen` and `fopen64`, can break it, and
  then the units must not name both.

### G3: the statement text (proposed, for Kim)

Only these Correctness.lean definitions change. Each statement then
passes `s₀`, which it already binds, to `abiRel`.

```lean
/-- The address of the source block of the static object or function
`l`: for a name our pieces reach through the GOT, the value its slot
holds at load (`Link.gotValue`; the loader's lookup, which other modules'
references to the name get too); for any other name, its address in the
link (`Open.addrNat`). -/
def blockAddr (L : Link.Linked) (s₀ : MachineState) (l : Label) : Option Nat :=
  (Link.gotValue L s₀ l).orElse fun _ => Open.addrNat L l

def ImageMem (units : List (Opts × Ast.Program)) (S : C.Linked) (L : Link.Linked) (s₀ : MachineState) (m : C.Mem) :
    Prop :=
  m.next = S.statics.length ∧
  (∀ b s blk a, S.statics[b]? = some s → m.blocks b = some blk → blk.addr = some a →
    ∃ l, imageLabel units s = some l ∧ blockAddr L s₀ l = some a) ∧
  (∀ b s blk, S.syms[b]? = some s → m.blocks b = some blk → blk.owner = .env → blk.isObject = true →
    ∀ i, i < blk.size → ∃ l a w, imageLabel units s = some l ∧ Open.addrNat L l = some a ∧
      X64.byte s₀.data.dmem (a + i) = some w ∧ blk.contents i = .int w)

def pins (units : List (Opts × Ast.Program)) (S : C.Linked) (L : Link.Linked) (s₀ : MachineState) :
    List C.PlaceCon :=
  S.statics.zipIdx.filterMap fun (s, b) => do
    let a ← blockAddr L s₀ (← imageLabel units s)
    pure ⟨.blk b 0, .addr (BitVec.ofNat 64 a), true⟩

def pin (units : List (Opts × Ast.Program)) (S : C.Linked) (L : Link.Linked) (s₀ : MachineState) (m : C.Mem) :
    C.Mem :=
  { m with constraints := pins units S L s₀ ++ m.constraints }

/-- ... `gotAddr`: for a function our pieces reach through the GOT, the
value its slot holds at load. A call out to `f` may go to either address:
the PLT entry a direct call reaches, or the resolved address that a call
through a pointer reaches. -/
def abiCtx (F : Open.Iface) (L : Link.Linked) (st : Link.Linked.Stack) (s₀ : MachineState) : Abi.Ctx :=
  { addr := Open.addrNat L, gotAddr := Link.gotValue L s₀, volRanges := Open.volRangesOf L st F }

def abiRel (F : Open.Iface) (L : Link.Linked) (st : Link.Linked.Stack) (s₀ : MachineState) :
    Abi.X64Event → List C.Event → Prop :=
  Abi.EvMatch (abiCtx F L st s₀)
```

`ImageStart` passes `s₀` to `pin`. In `RefinesAt`, `NoStuckStatement`,
`SafeAt` and `RefinesDynAt`, `abiRel F L st` becomes
`abiRel F L st s₀`, with no other change. In `VerifiedCCSpec/Target/X64/Abi.lean`
(trusted, not Correctness text), `Ctx` gains `gotAddr : String → Option
Nat`, and `AbiMatch`'s `extCall`/`callOut` case reads `(X.addr f = some pc
∨ X.gotAddr f = some pc)`. The ESC pair's other cases are unchanged.

What the text says, in words: an imported function the units take the
address of has one source block, at the address the loader resolved, the
one other modules' pointers to it carry. A call of it reaches the
environment at the PLT entry or at that address. With no slot (no GOT
reference), every definition reads exactly as today, so links without
GOT references keep their meaning.

Not in G3: words in our data that the loader writes (G5), objects
through the GOT (G7, G8), and the library's own functions (G6).
