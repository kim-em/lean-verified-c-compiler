/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Backend.X64
import VerifiedAsm.Program.Print
import X86Asm.Elf.Object

/-!
# Emission tests

Hand-built `Mx` units (selection is lane D's) emitted with `spillAll`,
and one with explicit register assignments (`regsAl`):
the asm library's checker accepts the program, every instruction
encodes with a nonzero size, and the model's directives agree with the
program's items. `tests/emit/` (the shell harness) assembles the printed
programs, links them with a C driver and runs them.
-/

namespace VerifiedCC.Proof.Emit.Tests

open VerifiedCC.IR VerifiedCC.Compile VerifiedCC.Backend.X64

def v (n : Nat) : Mx.VReg := ⟨n⟩

/-- `int add3(int a, int b, int c) { return a + b * c; }` -/
def add3 : Mx.Func where
  name := { name := "add3" }
  sig := { params := [.cint, .cint, .cint], ret := some .cint }
  slots := []
  params := [(.b32, v 0), (.b32, v 1), (.b32, v 2)]
  entry := 0
  blocks := [(0, { params := [], body := [.alu .imul .b32 (v 3) (v 1) (.reg (v 2)),
    .alu .add .b32 (v 4) (v 0) (.reg (v 3))], term := .ret (some (.b32, v 4)) })]

/-- A loop with block parameters, a slot, a global, a call and an internal
function:
```
static int counter = 7;
static int twice(int x) { return x + x; }
int sumto(int n) {      // sum of twice(i) for i < n, plus counter, via a slot
  int acc_slot;          // slot 0
  i = 0; acc = 0;
  loop(i, acc): if i < n { acc' = acc + twice(i); loop(i + 1, acc') }
  acc_slot = acc; return acc_slot + counter;
}
``` -/
def twice : Mx.Func where
  name := { name := "twice", internal := true }
  sig := { params := [.cint], ret := some .cint }
  slots := []
  params := [(.b32, v 0)]
  entry := 0
  blocks := [(0, { params := [], body := [.alu .add .b32 (v 1) (v 0) (.reg (v 0))], term := .ret (some (.b32, v 1)) })]

/-- The declared type of a fixture's slot of `n` bytes: `char`, `int`,
`long`, or else `char[n]` (`SlotDecl.type`, which only the slots'
blocks of the IR semantics read). -/
private def slotTy : Nat → LeanCFrontend.Ast.QualType
  | 1 => .mk (.int .char) {} none
  | 4 => .mk (.int .int) {} none
  | 8 => .mk (.int .long) {} none
  | n => .mk (.array (.mk (.int .char) {} none) (.fixed n)) {} none

def sumto : Mx.Func where
  name := { name := "sumto" }
  sig := { params := [.cint], ret := some .cint }
  slots := [{ id := 0, size := 4, align := 4, type := slotTy 4 }]
  params := [(.b32, v 0)]
  entry := 0
  blocks := [
    (0, { params := [], body := [.mov .b32 (v 1) (.imm 0), .mov .b32 (v 2) (.imm 0)],
          term := .jmp { target := 1, args := [v 1, v 2] } }),
    (1, { params := [v 3, v 4], body := [],
          term := .br .b32 .l (v 3) (.reg (v 0)) { target := 2, args := [] } { target := 3, args := [v 4] } }),
    (2, { params := [], body := [.call { name := "twice", internal := true } [⟨.b32, true, v 3, false⟩] (some (.b32, false, v 5)),
            .alu .add .b32 (v 6) (v 4) (.reg (v 5)), .alu .add .b32 (v 7) (v 3) (.imm 1)],
          term := .jmp { target := 1, args := [v 7, v 6] } }),
    (3, { params := [v 8], body := [.store .b32 { base := .slot 0 } (.reg (v 8)),
            .mov .b32 (v 9) (.mem { base := .slot 0 }),
            .mov .b32 (v 10) (.mem { base := .sym { name := "counter", internal := true } }),
            .alu .add .b32 (v 11) (v 9) (.reg (v 10))],
          term := .ret (some (.b32, v 11)) })]

/-- Division, shifts, comparisons and extensions at every width, calling
an external `ext_check(long, ...)`, and 8- and 16-bit arguments of both
signednesses, which the callee reads as `int`s (`ext_small`). -/
def opsBody : List Mx.Instr :=
  [.div true .b32 (some (v 2)) (some (v 3)) (v 0) (v 1),
   .div false .b8 (some (v 4)) none (v 0) (v 1),
   .shift .sar .b16 (v 5) (v 0) (.imm 17),
   .shift .shl .b64 (v 6) (v 0) (.reg (v 1)),
   .setcc .b64 .b (v 7) (v 0) (.reg (v 1)),
   .movx .sign .b8 (v 8) (.reg (v 0)),
   .neg .b16 (v 9) (v 0), .not .b64 (v 10) (v 0),
   .lea (v 11) { base := .reg (v 0), index := some (v 1, .s8), disp := 5000000000 },
   .call { name := "ext_check" } [⟨.b64, true, v 2, false⟩, ⟨.b64, true, v 3, false⟩, ⟨.b64, true, v 4, false⟩, ⟨.b64, true, v 5, false⟩, ⟨.b64, true, v 6, false⟩, ⟨.b64, true, v 7, false⟩] none,
   .call { name := "ext_check" } [⟨.b64, true, v 8, false⟩, ⟨.b64, true, v 9, false⟩, ⟨.b64, true, v 10, false⟩, ⟨.b64, true, v 11, false⟩, ⟨.b64, true, v 0, false⟩, ⟨.b64, true, v 1, false⟩]
     none,
   .call { name := "ext_small" } [⟨.b8, true, v 0, false⟩, ⟨.b16, false, v 0, false⟩, ⟨.b16, true, v 0, false⟩, ⟨.b8, false, v 0, false⟩] none]

def ops : Mx.Func where
  name := { name := "ops" }
  sig := { params := [.int .b64 true, .int .b64 true], ret := some (.int .b64 true) }
  slots := []
  params := [(.b64, v 0), (.b64, v 1)]
  entry := 0
  blocks := [(0, { params := [], body := opsBody, term := .ret (some (.b64, v 2)) })]

/-- Volatile accesses (milestone 4, volatile part (c)), at the byte
level (`Mx.vexec`; each `vol` is one access of exactly its width, its
bytes little-endian):
```
a := vol read16(p + 2)        -- zero-extended to 64 bits
vol write8(p, low8(a))
q := vol read64(p)
vol write16(p + 5, read16(p + 4))   -- a memory source, read first; overlapping
c := vol read32(&vcount)      -- zero-extended to 64 bits
return q + c + a              -- 64-bit wrapping additions
```
-/
def volx : Mx.Func where
  name := { name := "volx" }
  sig := { params := [.int .b64 true], ret := some (.int .b64 true) }
  slots := []
  params := [(.b64, v 0)]
  entry := 0
  blocks := [(0, { params := [], body := [.vload .b16 (v 1) { base := .reg (v 0), disp := 2 },
    .vstore .b8 { base := .reg (v 0) } (.reg (v 1)), .vload .b64 (v 2) { base := .reg (v 0) },
    .vstore .b16 { base := .reg (v 0), disp := 5 } (.mem { base := .reg (v 0), disp := 4 }),
    .vload .b32 (v 3) { base := .sym { name := "vcount", internal := true } },
    .alu .add .b64 (v 4) (v 2) (.reg (v 3)), .alu .add .b64 (v 5) (v 4) (.reg (v 1))], term := .ret (some (.b64, v 5)) })]

def unit1 : Mx.Unit where
  target := "x86_64-linux"
  globals := [
    { name := { name := "counter", internal := true }, size := 4, align := 4, readOnly := false,
      init := some #[.int 4 7] },
    { name := { name := "table" }, size := 24, align := 8, readOnly := true,
      init := some #[.addr "counter" 0, .addr "sumto" 0, .int 8 0x1122334455667788] },
    { name := { name := "zeros" }, size := 64, align := 16, readOnly := false, init := some #[.zeros 64] },
    -- `volx`'s volatile 32-bit datum, bit 31 set (so a narrower read or
    -- a sign extension shows in the result).
    { name := { name := "vcount", internal := true }, size := 4, align := 4, readOnly := false,
      init := some #[.int 4 0x89ABCDEF] }]
  -- Of the calls' widths (`callDeclared`).
  decls := [{ name := { name := "ext_check" }, sig := { params := List.replicate 6 (.int .b64 true), ret := none }, variadic := false },
            { name := { name := "ext_small" },
              sig := { params := [.int .b8 true, .int .b16 false, .int .b16 true, .int .b8 false], ret := none },
              variadic := false }]
  funcs := [add3, twice, sumto, ops, volx]

def opts1 : Opts := { debugLines := false, debugPrefixMap := [], unitTag := "u1", profile := VerifiedCC.C.Profile.base, codeModel := .nonPic }

def emitted1 := emitUnit opts1 unit1 spillAll

-- The checker accepts the program.
#guard emitted1.asm.check.isEmpty

-- So `emit` succeeds.
#guard (emit opts1 unit1 spillAll).toOption.isSome

-- Every instruction of the model has a nonzero size (the encoder
-- encodes it).
#guard emitted1.sections.all fun s => s.dirs.all fun d =>
  match d.directive with | .instr _ => d.size > 0 | _ => true

-- The frame of `sumto`: one 4-byte slot below the return address, then
-- the spill slots; a multiple of 16.
#guard (Frame.ofFunc sumto (spillAll sumto)).size % 16 = 0
#guard (Frame.ofFunc sumto (spillAll sumto)).slots = [(0, 12)]

-- Internal names are qualified by the encoded tag.
#guard symLabel opts1 { name := "twice", internal := true } = "u1.twice"

-- The label of an internal symbol carries the tag verbatim (lane G's
-- `Open.localLabel`). The tag `unit-1`, which is not a plain label, gives
-- names the printer quotes in instruction operands (lean-verified-asm
-- 0c65452, `Arch.quotesInstrNames`), so the checker accepts the unit and
-- `emit` succeeds. (In a unit where the tag appears in an internal
-- symbol's name, as here, a tag with a character no symbol name may have,
-- such as `@`, the checker refuses.)
#guard (emit { debugLines := false, debugPrefixMap := [], unitTag := "unit-1", profile := VerifiedCC.C.Profile.base, codeModel := .nonPic } unit1 spillAll).toOption.isSome
#guard (((emitUnit { debugLines := false, debugPrefixMap := [], unitTag := "unit-1", profile := VerifiedCC.C.Profile.base, codeModel := .nonPic } unit1 spillAll).asm.print).splitOn "\n").contains
  "\tcall \"unit-1.twice\""
#guard encTag "a_b" ≠ encTag "a.b"

/-- A volatile load's code is a `mov` from memory's, and a volatile
store's a `store`'s: the volatile access, of its width, is the load's
read of `a` and the store's final write of `a` (`SCtx.instr`; the
emission proof's `simAt_vload`, `simAt_vstore`). -/
theorem vload_code (c : SCtx) (w : IR.Bits) (d : Mx.VReg) (a : Mx.Addr) :
    c.instr (.vload w d a) = c.instr (.mov w d (.mem a)) := rfl
theorem vstore_code (c : SCtx) (w : IR.Bits) (a : Mx.Addr) (o : Mx.Opnd) :
    c.instr (.vstore w a o) = c.instr (.store w a o) := rfl

/-- A volatile access's external symbols are references of the code
(`instrExtRefs`, so an undefined one the unit declares hidden is
emitted hidden, `undefVis`): a load's
address, a store's address and memory source; not an internal one. -/
example : instrExtRefs (.vload .b32 (v 0) { base := .sym { name := "e" } }) = ["e"] := by decide
example : instrExtRefs (.vstore .b32 { base := .sym { name := "e" } } (.mem { base := .sym { name := "f" } })) =
    ["e", "f"] := by decide
example : instrExtRefs (.vload .b32 (v 0) { base := .sym { name := "vcount", internal := true } }) = [] := by decide

def volv : Mx.Func where
  name := { name := "volv" }
  sig := { params := [], ret := none }
  slots := []
  params := []
  entry := 0
  blocks := [(0, { params := [], body := [.vload .b32 (v 0) { base := .sym { name := "e" } },
    .vstore .b32 { base := .sym { name := "f" } } (.mem { base := .sym { name := "g" } })], term := .ret none })]

/-- Hidden undefined objects `e`, `f`, `g` referred to only by volatile
accesses (a load's address; a store's address and memory source), and
`h`, hidden and referred to by nothing. -/
def volVisUnit : Mx.Unit where
  target := "x86_64-linux"
  globals := ["e", "f", "g", "h"].map fun n =>
    { name := { name := n }, size := 4, align := 4, readOnly := false, init := none }
  decls := []
  funcs := [volv]
  visAttrs := [("e", true), ("f", true), ("g", true), ("h", true)]

def volVisOf (n : String) : Option VerifiedAsm.Visibility :=
  ((emitUnit opts1 volVisUnit spillAll).asm.symbols.find? (·.name == n)).map (·.visibility)

-- The three are emitted hidden; the unreferenced one stays default.
#guard volVisOf "e" == some .hidden && volVisOf "f" == some .hidden && volVisOf "g" == some .hidden
#guard volVisOf "h" == some .default

/-- The terminator `trap` is emitted as `ud2` (the invalid-opcode
exception: `Open.Step.trap`). -/
theorem term_trap_ud2 (c : SCtx) (n : Nat) : c.term n .trap = ([i64 (w := .W64) .ud2], []) := rfl
/-! ### Common symbols (`.comm`; docs/design/COMMONS.md, section 2)

A global marked common (`Lc.Global.common`), of external linkage and with
an initialiser record (`X64.isComm`), is emitted as a common symbol: `.comm name, size, align`, with no label or storage in
the object's sections, and a model definition of form `common align`
(`SymDef.FormModels`). An internal one stays an ordinary definition of
its unit, and a declaration marked common an undefined symbol. A
function and a stored object beside it are unchanged. -/

def cxRef : SymRef := { name := "cx" }

/-- A function that reads the first four bytes of the common `cx`
(`int cx[3];`): `return cx[0];` -/
def readCx : Mx.Func where
  name := { name := "readCx" }
  sig := { params := [], ret := some .cint }
  slots := []
  params := []
  entry := 0
  blocks := [(0, { params := [], body := [.mov .b32 (v 0) (.mem { base := .sym cxRef })], term := .ret (some (.b32, v 0)) })]

/-- The globals of `unitC`: with `withCommons`, the two external commons
`cx` and `ck` first, then the rest; without, the rest alone. -/
def unitCGlobals (withCommons : Bool) : List Lc.Global :=
  (if withCommons then [
    -- A common whose alignment (16) is above every stored object's: the
    -- `.bss` alignment must not count it.
    { name := { name := "cx" }, size := 12, align := 16, readOnly := false, init := some #[.zeros 12], common := true },
    -- A `const` common: read-only in the unit (`Lc.Global.readOnly`), still
    -- `.comm`; its alignment (8) is above the stored read-only `r`'s.
    { name := { name := "ck" }, size := 4, align := 8, readOnly := true, init := some #[.zeros 4], common := true }]
    else []) ++ [
    -- An internal global marked common is an ordinary definition (`isComm`).
    { name := { name := "cs", internal := true }, size := 8, align := 8, readOnly := false, init := some #[.zeros 8],
      common := true },
    -- An external declaration marked common is no common (`isComm` asks
    -- for an initialiser record): an undefined symbol.
    { name := { name := "ce" }, size := 4, align := 4, readOnly := false, init := none, common := true },
    { name := { name := "d" }, size := 4, align := 4, readOnly := false, init := some #[.int 4 7] },
    -- A stored read-only object, in `.rodata`.
    { name := { name := "r" }, size := 2, align := 2, readOnly := true, init := some #[.int 2 5] },
    -- A pair of pointers (`int *p[2] = { cx, &ce };`), the addresses of
    -- the common `cx` and the declaration `ce`.
    { name := { name := "p" }, size := 16, align := 8, readOnly := false, init := some #[.addr "cx" 0, .addr "ce" 0] }]

def unitC : Mx.Unit where
  target := "x86_64-linux"
  globals := unitCGlobals true
  decls := []
  funcs := [add3, readCx]

/-- `unitC` with no common symbol (`cx` and `ck` left out) and without
`readCx`, which reads `cx`: the comparison for what the commons must not
change in the data sections. -/
def unitCnc : Mx.Unit := { unitC with globals := unitCGlobals false, funcs := [add3] }

def emittedC := emitUnit opts1 unitC spillAll

/-- The kind of the section holding the label `l`. -/
def kindOfLabel (e : Emitted) (l : String) : List Target.Link.SecKind :=
  (e.sections.filter fun s => s.dirs.any fun d => d.directive == .label l).map (·.kind)

#guard emittedC.asm.check.isEmpty
#guard (emit opts1 unitC spillAll).toOption.isSome
#guard commLabelFree opts1 unitC emittedC.sections
-- The `.comm` directives, of the size and alignment the global gives.
-- Exactly these two, once each: none for `cs` or `ce`.
#guard ((emittedC.asm.print).splitOn "\n").filter (·.startsWith "\t.comm") == ["\t.comm cx, 12, 16", "\t.comm ck, 4, 8"]
-- The references: `readCx` takes the address of `cx`, and `p`'s two words
-- are the addresses of `cx` and `ce`, in order.
#guard ((emittedC.asm.print).splitOn "\n").contains "\tlea cx(%rip), %rcx"
#guard ((emittedC.asm.print).splitOn "\n").filter (·.startsWith "\t.quad") == ["\t.quad cx+0", "\t.quad ce+0"]
-- The common symbols are global objects with no label in any section, and
-- each is one symbol-table entry, though code and data refer to `cx`.
#guard emittedC.asm.symbols.any fun s => s.name == "cx" && s.definition == some (.common 12 16) &&
  s.binding == .global && s.type == .object
#guard (emittedC.asm.symbols.filter (·.name == "cx")).length == 1
#guard (emittedC.asm.symbols.filter (·.name == "ck")).length == 1
#guard emittedC.sections.all fun s => s.dirs.all fun d => d.directive != .label "cx" && d.directive != .label "ck"
-- The marked declaration `ce` is an undefined symbol, no definition.
#guard emittedC.asm.symbols.any fun s => s.name == "ce" && s.definition == none
#guard (emittedC.asm.symbols.filter (·.name == "ce")).length == 1
-- The internal one and the stored ones are labelled in their sections.
#guard kindOfLabel emittedC "u1.cs" == [.bss]
#guard kindOfLabel emittedC "d" == [.data]
#guard kindOfLabel emittedC "r" == [.rodata]
-- The model's definitions, exactly: the functions, the external stored
-- objects (regular), then the commons' requests of the global's
-- alignment and size. Neither spelling of the internal `cs` is one.
#guard emittedC.defs == [
  { name := "add3", func := true, size := 91 }, { name := "readCx", func := true, size := 42 },
  { name := "d", func := false, size := 4 }, { name := "r", func := false, size := 2 },
  { name := "p", func := false, size := 16 },
  { name := "cx", func := false, size := 12, form := .common 16 },
  { name := "ck", func := false, size := 4, form := .common 8 }]
-- Contributions (`Link.SymDef.contribution`): the commons are requests.
#guard ((emit opts1 unitC spillAll).toOption.map fun o => o.toObject.contributions.filter (!·.func)) == some [
  { name := "d", func := false, form := .strong }, { name := "r", func := false, form := .strong },
  { name := "p", func := false, form := .strong },
  { name := "cx", func := false, form := .common 12 16 }, { name := "ck", func := false, form := .common 4 8 }]
-- Only the stored objects count towards the data sections' alignment
-- (`secAlign`): `.bss` holds `cs` (8, not `cx`'s 16), `.data` holds `d`
-- and `p` (8), `.rodata` holds `r` (2, not `ck`'s 8).
#guard secAlign unitC .bss = 8
#guard secAlign unitC .data = 8
#guard secAlign unitC .rodata = 2
-- The commons change no data section: kinds, alignments and directives
-- are those of the unit without them.
#guard (emittedC.sections.filter (·.kind != .text)).map (fun s => (s.kind, s.align, s.dirs.map fun d => (d.directive, d.size))) ==
  ((emitUnit opts1 unitCnc spillAll).sections.filter (·.kind != .text)).map
    (fun s => (s.kind, s.align, s.dirs.map fun d => (d.directive, d.size)))
-- The const common stays read-only in the unit's writability metadata;
-- the writable common is listed (`Emitted.writable`).
#guard emittedC.writable.contains ("cx", 12)
#guard !emittedC.writable.any (·.1 == "ck")

/-! The checker's common rules at their boundaries, on one common symbol
(no bytes are allocated, so the sizes cost nothing): the alignment is a
power of two of at most `2 ^ 16`, the size below `2 ^ 64`, each refusal
for its own reason. A size of zero passes the checker (and `linkWith`
refuses the request, `badCommon`). -/

def unitComm (size align : Nat) (vis : List (String × Bool) := []) : Mx.Unit where
  target := "x86_64-linux"
  globals := [{ name := { name := "c" }, size, align, readOnly := false, init := some #[], common := true }]
  decls := []
  funcs := []
  visAttrs := vis

def commErrors (size align : Nat) : List String :=
  (emitUnit opts1 (unitComm size align) spillAll).asm.check.map fun e => match e.kind with
    | .badCommonAlign n a => s!"align {n} {a}"
    | .sizeTooLarge n => s!"size {n}"
    | _ => "other"

#guard commErrors 4 1 == [] && commErrors 4 (2 ^ 16) == [] && commErrors (2 ^ 64 - 1) 4 == [] && commErrors 0 4 == []
#guard commErrors 4 0 == ["align c 0"] && commErrors 4 3 == ["align c 3"] && commErrors 4 (2 ^ 17) == ["align c 131072"]
#guard commErrors (2 ^ 64) 4 == ["size c"]

/-- The visibility of the emitted common `c` under the options `o`. -/
def commVis (o : Opts) (vis : List (String × Bool)) : Option VerifiedAsm.Visibility :=
  ((emitUnit o (unitComm 4 4 vis) spillAll).asm.symbols.find? (·.name == "c")).map (·.visibility)

-- An explicit hidden attribute; hidden by default (`Opts.hiddenDefault`)
-- with no attribute; default visibility by an explicit attribute under
-- hidden-default options. Each checks.
#guard commVis opts1 [("c", true)] == some .hidden
#guard commVis { opts1 with hiddenDefault := true } [] == some .hidden
#guard commVis { opts1 with hiddenDefault := true } [("c", false)] == some .default
#guard (emitUnit { opts1 with hiddenDefault := true } (unitComm 4 4) spillAll).asm.check.isEmpty

/-! A unit that labels a common symbol is refused: by the asm library's
checker (`commonHasLabel`), which `emit` runs first, and by
`commLabelFree`. The label is a function's in `.text` (`unitCLab`) or a
stored object's of the same name in `.data` (`unitCDLab`). -/

def unitCLab : Mx.Unit := { unitC with funcs := [{ add3 with name := { name := "cx" } }] }

def unitCDLab : Mx.Unit :=
  { unitC with globals := unitC.globals ++
    [{ name := { name := "cx" }, size := 4, align := 4, readOnly := false, init := some #[.int 4 1] }] }

def commonHasLabelOf (u : Mx.Unit) : Bool :=
  (emitUnit opts1 u spillAll).asm.check.any fun e => match e.kind with
    | .commonHasLabel n => n == "cx"
    | _ => false

#guard commonHasLabelOf unitCLab && commonHasLabelOf unitCDLab
#guard !commLabelFree opts1 unitCLab (emitUnit opts1 unitCLab spillAll).sections
#guard !commLabelFree opts1 unitCDLab (emitUnit opts1 unitCDLab spillAll).sections
#guard (emitUnit opts1 unitCDLab spillAll).sections.any fun s =>
  s.kind == .data && s.dirs.any fun d => d.directive == .label "cx"
#guard match emit opts1 unitCLab spillAll with
  | .error (.internal "emit" m) => m.startsWith "the asm library's checker rejected the program"
  | _ => false
-- The checker runs before `unitChecks`: alignment 3 fails both, and `emit`
-- reports the checker.
#guard !unitChecks (unitComm 4 3) (emitUnit opts1 (unitComm 4 3) spillAll).sections
#guard match emit opts1 (unitComm 4 3) spillAll with
  | .error (.internal "emit" m) => m.startsWith "the asm library's checker rejected the program"
  | _ => false

/-! ### The dynamic stack (docs/design/VLA.md section 10, row 4a)

`emit` refuses every unit with a `dynAlloc`, an `alloca` or a `release`
(`Emit.NoDynForms`, the interim condition), while the common checks
(`unitChecks`) refuse only a `release` in a function with no allocation
(`releaseOk`). -/

/-- A well-formed, named, one-block `alloca` leaf, as hand-built `Mx`:
its parameter `v 0` the size, its 64-bit result the block's address
(`alloca`'s pointer, at the machine-width class). -/
def allocaLeaf : Mx.Func where
  name := { name := "aleaf" }
  sig := { params := [.int .b64 true], ret := some (.int .b64 true) }
  slots := []
  params := [(.b64, v 0)]
  entry := 0
  blocks := [(0, { params := [], body := [.alloca (v 1) (v 0)], term := .ret (some (.b64, v 1)) })]

def allocaU : Mx.Unit := { target := "x86_64-linux", globals := [], decls := [], funcs := [allocaLeaf] }

-- Well-formed, and its checked assembly passes the common checks.
#guard allocaU.check
#guard (emitUnit opts1 allocaU spillAll).asm.check.isEmpty
#guard unitChecks allocaU (emitUnit opts1 allocaU spillAll).sections
-- The interim condition fails, so `emit` refuses it, with its message.
#guard !decide (Emit.NoDynForms allocaU)
#guard match emit opts1 allocaU spillAll with
  | .error (.internal "emit" m) => m.startsWith "a function has a dynAlloc, an alloca or a release"
  | _ => false

/-- The same leaf with a `dynAlloc` (its mark in `v 2`). -/
def dynLeaf : Mx.Func :=
  { allocaLeaf with
    name := { name := "dleaf" }
    blocks := [(0, { params := [], body := [.dynAlloc (v 1) (v 2) (v 0)], term := .ret (some (.b64, v 1)) })] }

def dynU : Mx.Unit := { allocaU with funcs := [dynLeaf] }

#guard dynU.check
#guard (emitUnit opts1 dynU spillAll).asm.check.isEmpty
#guard unitChecks dynU (emitUnit opts1 dynU spillAll).sections
#guard !decide (Emit.NoDynForms dynU)
#guard match emit opts1 dynU spillAll with
  | .error (.internal "emit" m) => m.startsWith "a function has a dynAlloc, an alloca or a release"
  | _ => false

/-- A one-block leaf with a `cmpxchg` loop (`aloop`, PR A7): `*v 0 ^= v 1`
at 32 bits, its old value returned. `emit` refuses it with the loop's
own message, after the common checks pass. -/
def loopLeaf : Mx.Func where
  name := { name := "lleaf" }
  sig := { params := [.int .b64 true, .int .b32 true], ret := some (.int .b32 true) }
  slots := []
  params := [(.b64, v 0), (.b32, v 1)]
  entry := 0
  blocks := [(0, { params := [], body := [.aloop .xor .b32 (v 2) (Mx.Addr.mk (.reg (v 0)) none 0) (v 1)], term := .ret (some (.b32, v 2)) })]

def loopU : Mx.Unit := { allocaU with funcs := [loopLeaf] }

#guard loopU.check
#guard (emitUnit opts1 loopU spillAll).asm.check.isEmpty
#guard unitChecks loopU (emitUnit opts1 loopU spillAll).sections
#guard !decide (Emit.NoDynForms loopU)
#guard match emit opts1 loopU spillAll with
  | .error (.internal "emit" m) => m.startsWith "a function has a cmpxchg-loop read-modify-write"
  | _ => false
-- A unit with both forms gets the dynamic-stack message, though its loop
-- comes first.
#guard match emit opts1 { loopU with funcs := [loopLeaf, dynLeaf] } spillAll with
  | .error (.internal "emit" m) => m.startsWith "a function has a dynAlloc, an alloca or a release"
  | _ => false

/-- A release-only function: zero in a register, a `release` of it, a
return. -/
def relOnly (pre : List Mx.Instr) : Mx.Func where
  name := { name := "relonly" }
  sig := { params := [], ret := none }
  slots := []
  params := []
  entry := 0
  blocks := [(0, { params := [], body := pre ++ [.mov .b64 (v 0) (.imm 0), .release (v 0)], term := .ret none })]

def relU (pre : List Mx.Instr) : Mx.Unit :=
  { target := "x86_64-linux", globals := [], decls := [], funcs := [relOnly pre] }

-- `unitChecks` refuses the release-only function (`releaseOk`), with
-- its checked assembly; with a `dynAlloc` or an `alloca` before the
-- release it passes, against its own checked assembly.
#guard (relU []).check
#guard (emitUnit opts1 (relU []) spillAll).asm.check.isEmpty
#guard !unitChecks (relU []) (emitUnit opts1 (relU []) spillAll).sections
#guard (emitUnit opts1 (relU [.dynAlloc (v 1) (v 2) (v 3)]) spillAll).asm.check.isEmpty
#guard unitChecks (relU [.dynAlloc (v 1) (v 2) (v 3)])
  (emitUnit opts1 (relU [.dynAlloc (v 1) (v 2) (v 3)]) spillAll).sections
#guard (emitUnit opts1 (relU [.alloca (v 1) (v 3)]) spillAll).asm.check.isEmpty
#guard unitChecks (relU [.alloca (v 1) (v 3)]) (emitUnit opts1 (relU [.alloca (v 1) (v 3)]) spillAll).sections
-- The condition is per function: another function's allocation does not
-- admit the release-only one.
#guard !unitChecks { relU [] with funcs := [relOnly [], allocaLeaf] } []
-- `release` alone fails the interim condition.
#guard !decide (Emit.NoDynForms (relU []))
-- Without the release the same function passes.
#guard unitChecks { relU [] with funcs := [{ relOnly [] with
  blocks := [(0, { params := [], body := [.mov .b64 (v 0) (.imm 0)], term := .ret none })] }] } []

end VerifiedCC.Proof.Emit.Tests

namespace VerifiedCC.Proof.Emit.Tests

open VerifiedCC.Backend.X64

-- The general lowerings of large frame offsets and displacements encode.
#guard ((ldRsp .rax (2 ^ 33)) ++ stRsp (2 ^ 33) .rax ++ leaRsp .rcx (2 ^ 40) ++ ldRsp .rcx 8 ++ stRsp 8 .rdx).all
  fun d => match d with | .instr i => instrSize i > 0 | _ => false
#guard (grow (3 * 4096 + 5)).length = 8

-- An offset of `2 ^ 63` (`Int64.minValue`, which the asm library could not
-- print before lean-verified-asm 5982692, and `ldImm` still loads in two
-- instructions) and offsets at and above `2 ^ 64` (taken modulo `2 ^ 64`) go
-- through `ldImm`: every instruction passes the checker's instruction
-- checks and encodes. Emission needs no bound on frame sizes.
def imm63Ok (c : Code) : Bool := c.all fun d => match d with
  | .instr i => X86Asm.X86.instrIssues i == [] && instrSize i > 0 | _ => false

open Lean Elab Tactic in
/-- Fail (an elaboration error) unless `a == b`. -/
def expectEq {α : Type} [BEq α] [Repr α] (a b : α) : TacticM Unit :=
  unless a == b do throwError m!"got {repr a}, want {repr b}"

theorem large_offsets_printable : True := by
  run_tac expectEq (imm63Ok (ldRsp .rax (2 ^ 63) ++ stRsp (2 ^ 63) .rax ++ leaRsp .rcx (2 ^ 63) ++
    ldRsp .rax (2 ^ 64 + 2 ^ 63) ++ stRsp (2 ^ 65) .rax ++ leaRsp .rcx (2 ^ 64))) true
  run_tac expectEq (imm63Ok [movImm .rax immSpecial]) true
  trivial

-- Every frame offset near `2 ^ 63` and beyond `2 ^ 64`, as each of the
-- three frame accesses: a frame of any size emits printable code. (A whole
-- unit with such a frame is not built here: its prologue probes every page.)
theorem large_offsets_sweep : True := by
  run_tac expectEq ((((List.range 9).map fun k => 2 ^ 63 - 32 + 8 * k) ++ [2 ^ 64, 2 ^ 64 + 2 ^ 63]).all fun n =>
    imm63Ok (ldRsp .rax n ++ stRsp n .rax ++ leaRsp .rcx n)) true
  trivial
#guard (shrink (2 ^ 31 + 7)).length = 3

-- Data words with negative and positive offsets, symbols defined elsewhere,
-- and calls to names that are not plain (`-`, a leading `$`): the x86-64
-- printer quotes them in instruction operands (lean-verified-asm 0c65452),
-- so the checker accepts them; for a direct, unmodified operand such as
-- these calls, the remaining restriction on quoting a name is a trailing
-- `\` (`backslashNameInInstr`; under a relocation modifier, `@PLT` say,
-- the checker also refuses a `,` or `;` in the name, `modifierNameOk`;
-- its other checks, of reserved symbols say, still apply), and
-- then `emit` fails with its one internal error rather than producing a
-- bad program.
def callBlock (fname : String) : Mx.Block :=
  { params := [], body := [.call { name := fname } [] none], term := .ret none }

def unit2 (fname : String) : Mx.Unit where
  target := "x86_64-linux"
  globals := [{ name := { name := "p" }, size := 16, align := 8, readOnly := false,
                init := some #[.addr "q" (-4), .addr "q" 12] },
              { name := { name := "q" }, size := 8, align := 8, readOnly := false, init := none }]
  decls := [{ name := { name := fname }, sig := { params := [], ret := none }, variadic := false }]
  funcs := [{ name := { name := "f" }, sig := { params := [], ret := none }, slots := [], params := [],
              entry := 0, blocks := [(0, callBlock fname)] }]

#guard (emitUnit opts1 (unit2 "g") spillAll).asm.check.isEmpty
#guard (emitUnit opts1 (unit2 "g-x") spillAll).asm.check.isEmpty
#guard (emit opts1 (unit2 "g-x") spillAll).toOption.isSome
#guard (emitUnit opts1 (unit2 "g$x") spillAll).asm.check.isEmpty
#guard (emitUnit opts1 (unit2 "$gx") spillAll).asm.check.isEmpty
-- The operands as printed, quoted.
#guard (((emitUnit opts1 (unit2 "g-x") spillAll).asm.print).splitOn "\n").contains "\tcall \"g-x\""
#guard (((emitUnit opts1 (unit2 "$gx") spillAll).asm.print).splitOn "\n").contains "\tcall \"$gx\""
#guard !(emitUnit opts1 (unit2 "g\\") spillAll).asm.check.isEmpty
#guard (emit opts1 (unit2 "g\\") spillAll).toOption.isNone

-- An indirect call through a parameter (lane D's `callInd`): the program
-- checks and every instruction encodes.
def indBlock : Mx.Block :=
  { params := [], body := [.callInd (v 0) [⟨.b64, true, v 1, false⟩, ⟨.b32, true, v 1, false⟩] (some (.b16, false, v 2))], term := .ret none }

def unit3 : Mx.Unit where
  target := "x86_64-linux"
  globals := []
  decls := []
  funcs := [{ name := { name := "h" }, sig := { params := [.int .b64 true, .int .b64 true], ret := none },
              slots := [], params := [(.b64, v 0), (.b64, v 1)], entry := 0, blocks := [(0, indBlock)] }]

#guard (emitUnit opts1 unit3 spillAll).asm.check.isEmpty
#guard (emitUnit opts1 unit3 spillAll).sections.all fun s => s.dirs.all fun d =>
  match d.directive with | .instr _ => d.size > 0 | _ => true

-- The immediate `2^63`, which the asm library cannot print, as an operand
-- and as a displacement (`ldImm`): the program checks.
def immBlock : Mx.Block :=
  { params := [], body := [.mov .b64 (v 1) (.imm immSpecial),
      .lea (v 2) { base := .reg (v 0), disp := 2 ^ 63 }, .lea (v 3) { base := .reg (v 0), disp := -2 ^ 63 }],
    term := .ret none }

def unit4 : Mx.Unit where
  target := "x86_64-linux"
  globals := []
  decls := []
  funcs := [{ name := { name := "k" }, sig := { params := [.int .b64 true], ret := none },
              slots := [], params := [(.b64, v 0)], entry := 0, blocks := [(0, immBlock)] }]

#guard (emitUnit opts1 unit4 spillAll).asm.check.isEmpty


/-! ### Emission's checks (`unitChecks`)

The hand-built units pass them; a unit that breaks one of them still
passes the asm library's checker but is refused by `emit` with its
internal error (and correctness may assume each check). -/

#guard unitChecks unit1 emitted1.sections
#guard unitChecks unit3 (emitUnit opts1 unit3 spillAll).sections
#guard unitChecks (unit2 "g") (emitUnit opts1 (unit2 "g") spillAll).sections

/-- A function of `n` parameters, returning its first. -/
def manyParams (n : Nat) : Mx.Unit where
  target := "x86_64-linux"
  globals := []
  decls := []
  funcs := [{ name := { name := "many" }, sig := { params := List.replicate n .cint, ret := some .cint },
              slots := [], params := (List.range n).map fun i => (.b32, v i), entry := 0,
              blocks := [(0, { params := [], body := [], term := .ret (some (.b32, v 0)) })] }]

-- Up to 22 parameters emit, six in registers and the rest on the stack;
-- 23 are refused (`maxArgs`: a call passes at most 22), although the asm
-- library's checker accepts the program.
#guard (emit opts1 (manyParams 6) spillAll).toOption.isSome
#guard (emit opts1 (manyParams 7) spillAll).toOption.isSome
#guard (emit opts1 (manyParams 22) spillAll).toOption.isSome
#guard (emitUnit opts1 (manyParams 23) spillAll).asm.check.isEmpty
#guard (emit opts1 (manyParams 23) spillAll).toOption.isNone

/-- A function whose return has the wrong width for its result type
(`b64` for `int`), or calls `callee`. -/
def badUnit (retW : VerifiedCC.IR.Bits) (body : List Mx.Instr) (decls : List VerifiedCC.IR.Lc.FuncDecl := []) : Mx.Unit where
  target := "x86_64-linux"
  globals := []
  decls
  funcs := [{ name := { name := "r" }, sig := { params := [.cint], ret := some .cint },
              slots := [], params := [(.b32, v 0)], entry := 0,
              blocks := [(0, { params := [], body, term := .ret (some (retW, v 0)) })] }]

#guard (emit opts1 (badUnit .b32 []) spillAll).toOption.isSome
#guard (emitUnit opts1 (badUnit .b64 []) spillAll).asm.check.isEmpty
#guard (emit opts1 (badUnit .b64 []) spillAll).toOption.isNone

-- A direct call of an internal function the unit declares but does not
-- define (C17 6.9p3 forbids it; the link could not resolve its
-- unit-qualified label) is refused; of an external one, accepted.
def nothere (internal : Bool) : VerifiedCC.IR.SymRef := { name := "nothere", internal }
def nothereDecl (internal : Bool) : VerifiedCC.IR.Lc.FuncDecl := { name := nothere internal, sig := { params := [], ret := none }, variadic := false }
#guard (emitUnit opts1 (badUnit .b32 [.call (nothere true) [] none] [nothereDecl true]) spillAll).asm.check.isEmpty
#guard (emit opts1 (badUnit .b32 [.call (nothere true) [] none] [nothereDecl true]) spillAll).toOption.isNone
#guard (emit opts1 (badUnit .b32 [.call (nothere false) [] none] [nothereDecl false]) spillAll).toOption.isSome
#guard callResolved { (badUnit .b32 []) with funcs := (badUnit .b32 []).funcs.map fun f =>
  { f with name := { name := "r", internal := true } } } (.call { name := "r", internal := true } [] none)

-- A directive is placeable: an instruction of size zero (an encoding
-- failure) is not; zero-size data is inert, a zero-size label is fine,
-- nonempty data and words of size zero are not.
#guard !dirPlaceable ⟨movReg .rax .rcx, 0⟩
#guard dirPlaceable ⟨movReg .rax .rcx, dirSize (movReg .rax .rcx)⟩
#guard dirPlaceable ⟨.label "x", 0⟩
#guard dirPlaceable ⟨.byteArray ByteArray.empty, 0⟩
#guard !dirPlaceable ⟨.byteArray (ByteArray.mk #[1]), 0⟩
#guard !dirPlaceable ⟨.word 0 (.int64 0), 0⟩
#guard !dirPlaceable ⟨.word 8 (.int64 0), 0⟩
#guard dirPlaceable ⟨.word 8 (.int64 0), 8⟩


/-- 23 parameters fail emission's checks; 22 pass, as do seven. -/
theorem many_params_unchecked :
    unitChecks (manyParams 23) [] = false ∧ unitChecks (manyParams 22) [] = true ∧
      unitChecks (manyParams 7) [] = true := by
  decide

/-- A return of the wrong width fails emission's checks. -/
theorem ret_width_unchecked : unitChecks (badUnit .b64 []) [] = false ∧ unitChecks (badUnit .b32 []) [] = true := by
  decide

/-- A call of an undefined internal function fails emission's checks; of
an external one, or of the unit's own internal function, passes. -/
theorem undef_internal_unchecked :
    unitChecks (badUnit .b32 [.call (nothere true) [] none] [nothereDecl true]) [] = false ∧
      unitChecks (badUnit .b32 [.call (nothere false) [] none] [nothereDecl false]) [] = true ∧
      callResolved { (badUnit .b32 []) with funcs := (badUnit .b32 []).funcs.map fun f =>
        { f with name := { name := "r", internal := true } } } (.call { name := "r", internal := true } [] none) = true := by
  decide

/-- An instruction of size zero, nonempty data of size zero and a word
of size zero are not placeable; labels and empty data of size zero are; a model section of them fails
emission's checks. -/
theorem placeable_cases :
    dirPlaceable ⟨movReg .rax .rcx, 0⟩ = false ∧ dirPlaceable ⟨movReg .rax .rcx, 3⟩ = true ∧
      dirPlaceable ⟨.label "x", 0⟩ = true ∧ dirPlaceable ⟨.byteArray ByteArray.empty, 0⟩ = true ∧
      dirPlaceable ⟨.byteArray (ByteArray.mk #[1]), 0⟩ = false ∧ dirPlaceable ⟨.word 0 (.int64 0), 0⟩ = false ∧
      dirPlaceable ⟨.word 8 (.int64 0), 0⟩ = false ∧ dirPlaceable ⟨.word 8 (.int64 0), 8⟩ = true ∧
      unitChecks (manyParams 1) [{ kind := .text, start := "s", dirs := [⟨movReg .rax .rcx, 0⟩] }] = false := by
  decide

/-! `Object.component` drops the sections without a base: with one base
fewer than sections, a section of the unit is not linked. The statements
ask for one base per section (`Main.LinkedFrom`, lane E6). -/
#guard match emit opts1 unit1 spillAll with
  | .ok o => 2 ≤ o.sections.length &&
      (o.component (o.sections.map fun _ => 0)).pieces.length == o.sections.length &&
      (o.component (o.sections.map fun _ => 0).dropLast).pieces.length + 1 == o.sections.length
  | .error _ => false

/-! ### The sections' alignment (integration round 3) -/

/-- Two `.data` objects, aligned to 8 and to 16, and a `.rodata` one
aligned to 4. -/
def alignUnit : Mx.Unit where
  target := "x86_64-linux"
  globals := [
    { name := { name := "a8" }, size := 8, align := 8, readOnly := false, init := some #[.int 8 1] },
    { name := { name := "a16" }, size := 16, align := 16, readOnly := false, init := some #[.int 8 2] },
    { name := { name := "r4" }, size := 4, align := 4, readOnly := true, init := some #[.int 4 3] },
    { name := { name := "d32" }, size := 4, align := 32, readOnly := false, init := none }]
  decls := []
  funcs := []

/-- **A section's alignment is its objects' largest**: 16 for `.data`, 4
for `.rodata`, 1 for `.text` and `.bss` (no objects; a declaration does
not count). -/
theorem secAlign_cases :
    secAlign alignUnit .data = 16 ∧ secAlign alignUnit .rodata = 4 ∧ secAlign alignUnit .text = 1 ∧
      secAlign alignUnit .bss = 1 := by
  decide +kernel

-- The emitted `.data` section records it.
#guard (emitUnit opts1 alignUnit spillAll).sections.map (fun s => (s.kind == .data, s.align)) ==
  [(false, 4), (true, 16)]

/-! ### Read-only objects holding addresses (docs/design/CODE-MODELS.md, section 1) -/

/-- **A read-only object holding an address goes to `.data`**, where a
PIE's loader may relocate its address words (in `.rodata` they would be
a text relocation), also when the address is not its first item; one
holding none stays in `.rodata`, and a writable one of zeros in
`.bss`. -/
theorem globalKind_cases :
    globalKind { name := { name := "t" }, size := 8, align := 8, readOnly := true, init := none } #[.addr "x" 0] = .data ∧
      globalKind { name := { name := "t" }, size := 24, align := 8, readOnly := true, init := none }
        #[.int 8 1, .zeros 8, .addr "x" 0] = .data ∧
      globalKind { name := { name := "t" }, size := 8, align := 8, readOnly := true, init := none } #[.int 8 1] = .rodata ∧
      globalKind { name := { name := "t" }, size := 8, align := 8, readOnly := true, init := none } #[.zeros 8] = .rodata ∧
      globalKind { name := { name := "t" }, size := 8, align := 8, readOnly := false, init := none } #[.addr "x" 0] = .data ∧
      globalKind { name := { name := "t" }, size := 8, align := 8, readOnly := false, init := none } #[.zeros 8] = .bss := by
  decide +kernel

-- `unit1`'s read-only `table` holds addresses: it is in `.data`, and the
-- unit has no `.rodata`.
#guard (emitted1.sections.map (·.kind)).contains .data && !(emitted1.sections.map (·.kind)).contains .rodata

/-- **A defined object's alignment must be a power of two**: 12 and 0
fail emission's checks, 16 and a declaration of any alignment pass. -/
theorem global_align_cases :
    globalAlignOk { name := { name := "x" }, size := 12, align := 12, readOnly := false, init := some #[] } = false ∧
      globalAlignOk { name := { name := "x" }, size := 4, align := 0, readOnly := false, init := some #[] } = false ∧
      globalAlignOk { name := { name := "x" }, size := 16, align := 16, readOnly := false, init := some #[] } = true ∧
      globalAlignOk { name := { name := "x" }, size := 4, align := 12, readOnly := false, init := none } = true ∧
      unitChecks { alignUnit with globals := [{ name := { name := "x" }, size := 12, align := 12, readOnly := false, init := some #[] }] } [] = false := by
  decide +kernel

/-! Every call passes at most 22 INTEGER arguments (`callArgsOk`,
`maxArgs`: six in registers, sixteen on the stack; SSE ones are bounded
apart, eight) and every declaration has at most 22 INTEGER parameters (`unitChecks`'s declaration check; lane E6): 23
arguments, or a declaration of 23 parameters, are refused, directly
or indirectly, although the asm library's checker accepts the
program. -/
def argsN (n : Nat) : List Mx.Arg := List.replicate n ⟨.b32, true, v 0, false⟩
def declN (n : Nat) : VerifiedCC.IR.Lc.FuncDecl :=
  { name := { name := "ext7" }, sig := { params := List.replicate n .cint, ret := none }, variadic := false }
def vdeclN (n : Nat) : VerifiedCC.IR.Lc.FuncDecl := { declN n with variadic := true }

#guard (emit opts1 (badUnit .b32 [.call { name := "ext7" } (argsN 6) none] [declN 6]) spillAll).toOption.isSome
#guard (emitUnit opts1 (badUnit .b32 [.call { name := "ext7" } (argsN 23) none] [vdeclN 1]) spillAll).asm.check.isEmpty
#guard (emit opts1 (badUnit .b32 [.call { name := "ext7" } (argsN 7) none] [declN 6]) spillAll).toOption.isNone
#guard (emit opts1 (badUnit .b32 [.call { name := "ext7" } (argsN 9) none] [vdeclN 1]) spillAll).toOption.isSome
#guard (emit opts1 (badUnit .b32 [.call { name := "ext7" } (argsN 22) none] [vdeclN 1]) spillAll).toOption.isSome
#guard (emit opts1 (badUnit .b32 [.call { name := "ext7" } (argsN 23) none] [vdeclN 1]) spillAll).toOption.isNone
#guard (emit opts1 (badUnit .b32 [.callInd (v 0) (argsN 23) none]) spillAll).toOption.isNone
#guard (emit opts1 (badUnit .b32 [.callInd (v 0) (argsN 22) none]) spillAll).toOption.isSome
#guard (emit opts1 (badUnit .b32 [.callInd (v 0) (argsN 6) none]) spillAll).toOption.isSome
/-! The two classes are counted apart (`callArgsOk`, `regsFit`): next to
22 INTEGER arguments, eight SSE ones (`%xmm0`-`%xmm7`) pass and a ninth
is refused (no SSE argument goes on the stack); an SSE argument or
result is 32 or 64 bits (`sseWidthOk`), so one of 8 or 16 bits is
refused; an SSE result passes, used or discarded. -/
def sseN (n : Nat) : List Mx.Arg := List.replicate n ⟨.b64, true, v 0, true⟩

#guard (emit opts1 (badUnit .b32 [.callInd (v 0) (argsN 22 ++ sseN 8) none]) spillAll).toOption.isSome
#guard (emit opts1 (badUnit .b32 [.callInd (v 0) (sseN 8 ++ argsN 22) none]) spillAll).toOption.isSome
#guard (emit opts1 (badUnit .b32 [.callInd (v 0) (argsN 22 ++ sseN 9) none]) spillAll).toOption.isNone
#guard (emit opts1 (badUnit .b32 [.callInd (v 0) (sseN 9) none]) spillAll).toOption.isNone
#guard (emit opts1 (badUnit .b32 [.callInd (v 0) (argsN 23 ++ sseN 1) none]) spillAll).toOption.isNone
#guard (emit opts1 (badUnit .b32 [.callInd (v 0) [⟨.b32, true, v 0, true⟩] none]) spillAll).toOption.isSome
#guard (emit opts1 (badUnit .b32 [.callInd (v 0) [⟨.b16, true, v 0, true⟩] none]) spillAll).toOption.isNone
#guard (emit opts1 (badUnit .b32 [.callInd (v 0) [⟨.b8, true, v 0, true⟩] none]) spillAll).toOption.isNone
#guard (emit opts1 (badUnit .b32 [.callInd (v 0) (argsN 22) (some (.b64, true, some (v 0)))]) spillAll).toOption.isSome
#guard (emit opts1 (badUnit .b32 [.callInd (v 0) (argsN 22) (some (.b64, true, none))]) spillAll).toOption.isSome
#guard (emit opts1 (badUnit .b32 [.callInd (v 0) [] (some (.b32, true, some (v 0)))]) spillAll).toOption.isSome
#guard (emit opts1 (badUnit .b32 [.callInd (v 0) [] (some (.b16, true, some (v 0)))]) spillAll).toOption.isNone
#guard (emit opts1 (badUnit .b32 [.callInd (v 0) (argsN 22) (some (.b64, false, none))]) spillAll).toOption.isSome

/-! A declaration's or a defined function's parameters fit per class
(`regsFit`): 22 INTEGER (six in registers, the rest on the stack) and
eight SSE pass, a 23rd INTEGER or a ninth SSE one is refused. -/
def declF (ni nf : Nat) : VerifiedCC.IR.Lc.FuncDecl :=
  { name := { name := "extF" }, variadic := false,
    sig := { params := List.replicate ni .cint ++ List.replicate nf (.flt .f64), ret := some (.flt .f64) } }

/-- A defined function of `ni` `int` and `nf` `double` parameters,
returning a `double` constant's register (zero). -/
def fltFunUnit (ni nf : Nat) : Mx.Unit where
  target := "x86_64-linux"
  globals := []
  decls := []
  funcs := [{ name := { name := "f" },
              sig := { params := List.replicate ni .cint ++ List.replicate nf (.flt .f64), ret := some (.flt .f64) },
              slots := [],
              params := (List.range ni).map (fun i => (.b32, v i)) ++ (List.range nf).map (fun i => (.b64, v (ni + i))),
              entry := 0,
              blocks := [(0, { params := [], body := [.mov .b64 (v (ni + nf)) (.imm 0)],
                               term := .ret (some (.b64, v (ni + nf))) })] }]

#guard (emit opts1 (badUnit .b32 [] [declF 22 8]) spillAll).toOption.isSome
#guard (emit opts1 (badUnit .b32 [] [declF 0 9]) spillAll).toOption.isNone
#guard (emit opts1 (badUnit .b32 [] [declF 23 0]) spillAll).toOption.isNone
#guard (emit opts1 (fltFunUnit 6 8) spillAll).toOption.isSome
#guard (emit opts1 (fltFunUnit 22 8) spillAll).toOption.isSome
#guard (emit opts1 (fltFunUnit 0 9) spillAll).toOption.isNone
#guard (emit opts1 (fltFunUnit 23 1) spillAll).toOption.isNone
#guard (emit opts1 (badUnit .b32 [] [declN 23]) spillAll).toOption.isNone
#guard (emit opts1 (badUnit .b32 [] [declN 22]) spillAll).toOption.isSome
#guard (emit opts1 (badUnit .b32 [.call { name := "ext7" } (argsN 7) none] [declN 7]) spillAll).toOption.isSome

/-! The placements, in signature order, with a distinct register for
each parameter or argument: six `int`s, a `double`, an `int`, a
`double`, an `int`. The six `int`s take `rdi`-`r9`, the `double`s
`%xmm0` and `%xmm1`, and the two `int`s after the sixth the stack
eightbytes 0 and 1 (counting INTEGER positions only, so the `double`
between them takes no slot); for a call the same, through `stackArgs`'
`(intArgs args).drop 6` and `sseMoves`' pairing with `xmmRegs`. -/
def mixFl : List Bool := List.replicate 6 false ++ [true, false, true, false]
def mixPs : List (VerifiedCC.IR.Bits × Mx.VReg) := (List.range 10).map fun i => (if i = 6 ∨ i = 8 then .b64 else .b32, v i)
def mixArgs : List Mx.Arg := (List.range 10).map fun i => ⟨if i = 6 ∨ i = 8 then .b64 else .b32, true, v i, i = 6 ∨ i = 8⟩

#guard (paramSrcs mixPs mixFl).map (fun (p, q) => (p.2, q)) ==
  [(v 0, .gpr .rdi), (v 1, .gpr .rsi), (v 2, .gpr .rdx), (v 3, .gpr .rcx), (v 4, .gpr .r8), (v 5, .gpr .r9),
    (v 6, .xmm .mm0), (v 8, .xmm .mm1)]
#guard (stackParams mixPs mixFl).zipIdx.map (fun (p, j) => (p.2, j)) == [(v 7, 0), (v 9, 1)]
#guard ((intArgs mixArgs).drop argRegs.length).zipIdx.map (fun (a, j) => (a.reg, 8 * j)) == [(v 7, 0), (v 9, 8)]
#guard ((sseArgs mixArgs).zip xmmRegs).map (fun (a, r) => (a.reg, r)) == [(v 6, .mm0), (v 8, .mm1)]
#guard (emit opts1 (badUnit .b32 [.callInd (v 0) mixArgs none]) spillAll).toOption.isSome

/-- A function of the mixed signature returning a `float`: it calls
`v 0` with the mixed arguments, keeping a `float` result, then with no
arguments, discarding a `double` result, and returns the kept one. -/
def mixUnit : Mx.Unit where
  target := "x86_64-linux"
  globals := []
  decls := []
  funcs := [{ name := { name := "f" },
              sig := { params := mixFl.map (fun b => if b then .flt .f64 else .cint), ret := some (.flt .f32) },
              slots := [], params := mixPs, entry := 0,
              blocks := [(0, { params := [],
                               body := [.callInd (v 0) mixArgs (some (.b32, true, some (v 10))),
                                        .callInd (v 0) [] (some (.b64, true, none))],
                               term := .ret (some (.b32, v 10)) })] }]

/-- The printed lines of a unit's emitted code (empty if emission fails). -/
def asmLines (u : Mx.Unit) : List String :=
  match emit opts1 u spillAll with
  | .ok o => o.asm.print.splitOn "\n"
  | .error _ => []

/-- `xs` occurs in `ys` as consecutive lines. -/
def hasRun (xs ys : List String) : Bool :=
  (List.range (ys.length + 1)).any fun i => (ys.drop i).take xs.length == xs

/-! The emitted moves of `mixUnit` (its frame, `Frame.size`, is 224
bytes with the return address's slot, so the prologue subtracts 216 and
the entry `rsp + 8` is `224(%rsp)`): the prologue reads `%xmm0` and `%xmm1` into
the two `double`s' homes and the two stack `int`s from the entry
eightbytes 0 and 1, `224` and `232`; the call stores the stack `int`s
at the outgoing eightbytes 0 and 8, moves the `double`s into `%xmm0`
and `%xmm1`, sets `%al` to 2, and reads the kept `float` from `%xmm0`,
zero-extended from 32 bits; the call discarding its result moves
nothing out of `%xmm0` after it; the return moves the `float` into
`%xmm0`. -/
#guard hasRun ["\tmovq %xmm0, %rax", "\tmovq %rax, 160(%rsp)", "\tmovq %xmm1, %rax", "\tmovq %rax, 144(%rsp)",
  "\tlea 224(%rsp), %rcx", "\tmovl (%rcx), %eax", "\tmovq %rax, 152(%rsp)",
  "\tlea 232(%rsp), %rcx", "\tmovl (%rcx), %eax", "\tmovq %rax, 136(%rsp)"] (asmLines mixUnit)
#guard hasRun ["\tmovq 152(%rsp), %rax", "\tmovq %rax, (%rsp)", "\tmovq 136(%rsp), %rax", "\tmovq %rax, 8(%rsp)"]
  (asmLines mixUnit)
#guard hasRun ["\tmovq 160(%rsp), %rax", "\tmovq %rax, %xmm0", "\tmovq 144(%rsp), %rax", "\tmovq %rax, %xmm1",
  "\tmovq $2, %rax", "\tcall *%r10", "\tmovq %xmm0, %rax", "\tmovl %eax, %eax", "\tmovq %rax, 128(%rsp)"]
  (asmLines mixUnit)
#guard hasRun ["\txorl %eax, %eax", "\tcall *%r10", "\tmovq 128(%rsp), %rax", "\tmovq %rax, %xmm0"] (asmLines mixUnit)

/-- A call whose `double` argument comes before the sixth INTEGER one
(five `int`s, a `double`, an `int`), keeping a `double` result. -/
def mixArgs2 : List Mx.Arg :=
  (List.range 7).map fun i => ⟨if i = 5 then .b64 else .b32, true, v i, i = 5⟩

def mixUnit2 : Mx.Unit where
  target := "x86_64-linux"
  globals := []
  decls := []
  funcs := [{ name := { name := "f" },
              sig := { params := (List.range 7).map (fun i => if i = 5 then .flt .f64 else .cint), ret := some (.flt .f64) },
              slots := [], params := mixArgs2.map (fun a => (a.w, a.reg)), entry := 0,
              blocks := [(0, { params := [],
                               body := [.callInd (v 0) mixArgs2 (some (.b64, true, some (v 11)))],
                               term := .ret (some (.b64, v 11)) })] }]

/-! Its emitted moves: the prologue stores `%r8` (the fifth `int`), then
`%xmm0` (the `double`), then `%r9` (the sixth INTEGER parameter, the
seventh overall); the call loads the fifth `int` into `%r8` and the
sixth INTEGER argument into `%r9`, the `double` into `%xmm0`, sets `%al`
to 1, and stores the kept `double` result from `%xmm0` at its full
width (`movq` then the store, no 32-bit zero-extension). -/
#guard hasRun ["\tmovq %r8, %rax", "\tmovl %eax, %eax", "\tmovq %rax, 192(%rsp)", "\tmovq %xmm0, %rax",
  "\tmovq %rax, 184(%rsp)", "\tmovq %r9, %rax", "\tmovl %eax, %eax", "\tmovq %rax, 176(%rsp)"] (asmLines mixUnit2)
#guard hasRun ["\tmovq 192(%rsp), %r8", "\tmovq 176(%rsp), %r9", "\tmovq 224(%rsp), %r10", "\tmovq 184(%rsp), %rax",
  "\tmovq %rax, %xmm0", "\tmovq $1, %rax", "\tcall *%r10", "\tmovq %xmm0, %rax", "\tmovq %rax, 136(%rsp)"]
  (asmLines mixUnit2)

/-- 23 arguments to a call, direct or indirect, or a declaration of
23 parameters fail emission's checks; 22 pass, as do six. -/
theorem seven_args_unchecked :
    unitChecks (badUnit .b32 [.call { name := "ext7" } (argsN 23) none] [vdeclN 1]) [] = false ∧
      unitChecks (badUnit .b32 [.call { name := "ext7" } (argsN 22) none] [vdeclN 1]) [] = true ∧
      unitChecks (badUnit .b32 [.callInd (v 0) (argsN 23) none]) [] = false ∧
      unitChecks (badUnit .b32 [.callInd (v 0) (argsN 22) none]) [] = true ∧
      unitChecks (badUnit .b32 [.callInd (v 0) (argsN 6) none]) [] = true ∧
      unitChecks (badUnit .b32 [] [declN 23]) [] = false ∧
      unitChecks (badUnit .b32 [] [declN 22]) [] = true ∧
      unitChecks (badUnit .b32 [.call { name := "ext7" } (argsN 6) none] [declN 6]) [] = true := by
  decide

/-- **A variadic declaration's calls** (issue #687, `callDeclared`): a
call of `int vext(int, ...)` may pass more arguments than its one named
parameter, and must pass that one at its width, with the declaration's
result width; a non-variadic `int vext(int)` takes exactly its one. -/
def vaDecl (variadic : Bool) : VerifiedCC.IR.Lc.FuncDecl :=
  { name := { name := "vext" }, sig := { params := [.cint], ret := some .cint }, variadic }
theorem variadic_call_declared :
    let ok := fun (args : List Mx.Arg) (ret : Option (VerifiedCC.IR.Bits × Bool × Option Mx.VReg)) (va : Bool) =>
      unitChecks (badUnit .b32 [.call { name := "vext" } args ret] [vaDecl va]) []
    (ok (argsN 3) (some (.b32, false, some (v 1))) true, ok (argsN 1) (some (.b32, false, some (v 1))) true,
      ok [] (some (.b32, false, some (v 1))) true, ok [⟨.b64, true, v 0, false⟩, ⟨.b32, true, v 0, false⟩] (some (.b32, false, some (v 1))) true,
      ok (argsN 3) (some (.b64, false, some (v 1))) true, ok (argsN 3) (some (.b32, false, some (v 1))) false) =
    (true, true, false, false, false, false) := by
  decide +kernel

/-- `int vext2(int, long, ...)`: the second fixed width is checked too. -/
def vaDecl2 : VerifiedCC.IR.Lc.FuncDecl :=
  { name := { name := "vext2" }, sig := { params := [.cint, .int .b64 true], ret := some .cint }, variadic := true }
theorem variadic_call_declared_two :
    (unitChecks (badUnit .b32 [.call { name := "vext2" } [⟨.b32, true, v 0, false⟩, ⟨.b64, true, v 0, false⟩, ⟨.b32, true, v 0, false⟩]
        (some (.b32, false, some (v 1)))] [vaDecl2]) [],
      unitChecks (badUnit .b32 [.call { name := "vext2" } (argsN 3) (some (.b32, false, some (v 1)))] [vaDecl2]) []) =
    (true, false) := by
  decide +kernel

/-- `int vext2(int, int, ...)` at the type level: a same-width but other
second fixed type does not agree. -/
theorem variadic_declSigOK_two :
    let d : VerifiedCC.IR.Lc.FuncDecl :=
      { name := { name := "vext2" }, sig := { params := [.cint, .cint], ret := some .cint }, variadic := true }
    VerifiedCC.IR.Lc.DeclSigOK d { params := [.cint, .cint, .cint], ret := some .cint } ∧
      ¬ VerifiedCC.IR.Lc.DeclSigOK d { params := [.cint, .int .b32 false, .cint], ret := some .cint } := by
  intro d; unfold VerifiedCC.IR.Lc.DeclSigOK; decide +kernel

/-- `Lc.DeclSigOK`: a variadic declaration agrees with a call's
signature that starts with its parameters and has its result; a
non-variadic one only with its own signature. -/
theorem variadic_declSigOK :
    VerifiedCC.IR.Lc.DeclSigOK (vaDecl true) { params := [.cint, .cint], ret := some .cint } ∧
      ¬ VerifiedCC.IR.Lc.DeclSigOK (vaDecl true) { params := [], ret := some .cint } ∧
      ¬ VerifiedCC.IR.Lc.DeclSigOK (vaDecl true) { params := [.cint, .cint], ret := none } ∧
      ¬ VerifiedCC.IR.Lc.DeclSigOK (vaDecl true) { params := [.int .b32 false, .cint], ret := some .cint } ∧
      ¬ VerifiedCC.IR.Lc.DeclSigOK (vaDecl false) { params := [.cint, .cint], ret := some .cint } ∧
      VerifiedCC.IR.Lc.DeclSigOK (vaDecl false) { params := [.cint], ret := some .cint } := by
  unfold VerifiedCC.IR.Lc.DeclSigOK; decide +kernel

/-- `Lc.DeclSigOK` compares a variadic declaration's marks of pointers to
functions too (`Sig.fnParams`, `Sig.fnRet`): `FP pick(FP, ...)` agrees
with a call that has its marks and trailing arguments, not with one of
`int *pick(int *, ...)` (C17 6.7.6.3p15), at either the result or the
named parameter. Only the named parameters' marks are compared, so a
call that omits a trailing argument's (unmarked) agrees too, and so does
one passing a pointer to a function through `...` (C17 6.5.2.2p7). -/
theorem variadic_declSigOK_marks :
    let d : VerifiedCC.IR.Lc.FuncDecl :=
      { name := { name := "pick" }, variadic := true,
        sig := { params := [.ptr], ret := some .ptr, fnParams := [true], fnRet := true } }
    VerifiedCC.IR.Lc.DeclSigOK d
        { params := [.ptr, .cint], ret := some .ptr, fnParams := [true, false], fnRet := true } ∧
      ¬ VerifiedCC.IR.Lc.DeclSigOK d
        { params := [.ptr, .cint], ret := some .ptr, fnParams := [true, false], fnRet := false } ∧
      ¬ VerifiedCC.IR.Lc.DeclSigOK d
        { params := [.ptr, .cint], ret := some .ptr, fnParams := [false, false], fnRet := true } ∧
      VerifiedCC.IR.Lc.DeclSigOK d
        { params := [.ptr, .cint], ret := some .ptr, fnParams := [true], fnRet := true } ∧
      VerifiedCC.IR.Lc.DeclSigOK d
        { params := [.ptr, .ptr], ret := some .ptr, fnParams := [true, true], fnRet := true } := by
  intro d; unfold VerifiedCC.IR.Lc.DeclSigOK; decide +kernel

/-- The marks compare literally at the declaration's parameters: a
declaration that omits them (`fnParams := []`, every parameter unmarked)
agrees with a call that omits them, and with no call that marks its
named parameter, nor with one that writes its `false` out. -/
theorem variadic_declSigOK_omitted :
    let d : VerifiedCC.IR.Lc.FuncDecl :=
      { name := { name := "pick" }, variadic := true, sig := { params := [.ptr], ret := some .ptr } }
    VerifiedCC.IR.Lc.DeclSigOK d { params := [.ptr, .cint], ret := some .ptr } ∧
      ¬ VerifiedCC.IR.Lc.DeclSigOK d { params := [.ptr], ret := some .ptr, fnParams := [true] } ∧
      ¬ VerifiedCC.IR.Lc.DeclSigOK d { params := [.ptr], ret := some .ptr, fnParams := [false] } := by
  intro d; unfold VerifiedCC.IR.Lc.DeclSigOK; decide +kernel

/-! `Emit.symName` (5fc22a0): a symbol of internal linkage has a name only
if its unit defines the label `tag.name`; an internal object the unit
declares and does not define (synthetic IR: in C, an unused `static int
ghost;` would be a tentative definition, C17 6.9.2p2, so the C case is
an unused `static` function declaration, 6.9p3) has none, so no address,
whatever labels its own or other components define. A symbol of external
linkage is named by its name. `namesUnit` also defines an external
object `ghost`, a label of the internal name's bare spelling in the same
unit. -/
def namesUnit : Mx.Unit where
  target := "x86_64-linux"
  globals := [
    { name := { name := "kept", internal := true }, size := 4, align := 4, readOnly := false,
      init := some #[.int 4 7] },
    { name := { name := "ghost", internal := true }, size := 4, align := 4, readOnly := false, init := none },
    { name := { name := "ghost", internal := false }, size := 4, align := 4, readOnly := false,
      init := some #[.int 4 1] }]
  decls := []
  funcs := []

-- Emission labels `kept` and not `ghost`.
#guard ((emit { debugLines := false, debugPrefixMap := [], unitTag := "t", profile := VerifiedCC.C.Profile.base, codeModel := .nonPic } namesUnit spillAll).toOption.map Obj.labels).any
  fun ls => ls.contains "t.kept" && !ls.contains "t.ghost"

/-- A unit of tag `g` whose object `t.ghost` (external linkage) is a label
of exactly the qualified spelling of `namesUnit`'s internal `ghost`. -/
def ghostUnit : Mx.Unit where
  target := "x86_64-linux"
  globals := [
    { name := { name := "t.ghost", internal := false }, size := 4, align := 4, readOnly := false,
      init := some #[.int 4 1] }]
  decls := []
  funcs := []

/-! **An internal symbol is named only if its unit defines its label**,
on the emitted objects of `namesUnit` (tag `t`) and `ghostUnit` (tag
`g`): `kept` of unit 0 is `t.kept`; `ghost` of unit 0 has no name
although unit 0 defines the label `ghost` and unit 1 the label `t.ghost`;
a unit that does not exist names nothing; the external `ghost` is
`ghost`. -/
#guard match emit { debugLines := false, debugPrefixMap := [], unitTag := "t", profile := VerifiedCC.C.Profile.base, codeModel := .nonPic } namesUnit spillAll, emit { debugLines := false, debugPrefixMap := [], unitTag := "g", profile := VerifiedCC.C.Profile.base, codeModel := .nonPic } ghostUnit spillAll with
  | .ok o0, .ok o1 =>
    o0.labels.contains "ghost" && o1.labels.contains "t.ghost" &&
    Emit.symName [o0, o1] ⟨some 0, "kept"⟩ == some "t.kept" &&
      Emit.symName [o0, o1] ⟨some 0, "ghost"⟩ == none &&
      Emit.symName [o0, o1] ⟨some 2, "kept"⟩ == none &&
      Emit.symName [o0, o1] ⟨none, "ghost"⟩ == some "ghost"
  | _, _ => false

/-! A direct call of an external function the unit does not define has a
declaration of its widths (`callDeclared`, lane A22: `IfaceMx.callDecl`;
for a variadic declaration, of a prefix of them; the call's actual
arguments are `AbiMatch`'s): a call with
no declaration, or one of other argument or result widths, fails
emission's checks; a call of the unit's own function, or of an internal
one, needs none. -/
theorem undeclared_call_unchecked :
    unitChecks (badUnit .b32 [.call { name := "ext7" } (argsN 2) none] [declN 2]) [] = true ∧
      unitChecks (badUnit .b32 [.call { name := "ext7" } (argsN 2) none]) [] = false ∧
      unitChecks (badUnit .b32 [.call { name := "ext7" } (argsN 2) none] [declN 3]) [] = false ∧
      unitChecks (badUnit .b32 [.call { name := "ext7" } [⟨.b64, true, v 0, false⟩] none] [declN 1]) [] = false ∧
      unitChecks (badUnit .b32 [.call { name := "ext7" } (argsN 1) (some (.b32, false, v 1))] [declN 1]) [] = false ∧
      unitChecks (badUnit .b32 [.call { name := "r" } (argsN 1) (some (.b32, false, v 1))]) [] = true := by
  decide

/-! ## Registers shared across a call

A caller's value live across an inner call and the callee's own write
share the callee-saved register `rbx`, under explicit valid assignments
(`regsAl`): `inner x = 3x + 1` computes `3x` in `rbx`; `outer a` keeps
`a + 1000` in `rbx` across `inner a`, and returns their sum (so
`outer 5 = 1021`, and `31` if `inner` clobbered the caller's `rbx`).
`tests/emit/smoke.sh` runs `outer` from a foreign caller
(`tests/emit/regs-shim.s`, called from `tests/emit/regs-harness.c`) that
puts sentinels in `rbx`, `r12` and `r13` and checks them after the
return. `six x = 6x + 21` holds `x + 1`…`x + 6` in all six allocatable
registers at once (`sixAl`); the shim's second entry puts a sentinel in
each of the six, calls it and checks all six after the return.
`viaCb a` keeps `a + 1000` in `rbx` (under `outerAl`) across a call of
the foreign `regs_cb`, which puts its own value in `rbx` and calls back
into `inner`: `regs_cb` returns `-1` if its `rbx` value did not survive
the callback, and `viaCb 5 = 1021` only if the caller's survived
`regs_cb`. `swap a b n` swaps a register home with a spill slot on a
back edge, `n` times (`swapAl`). -/

def regsInner : Mx.Func where
  name := { name := "regsInner" }
  sig := { params := [.int .b64 true], ret := some (.int .b64 true) }
  slots := []
  params := [(.b64, v 0)]
  entry := 0
  blocks := [(0, { params := [], body := [.alu .imul .b64 (v 1) (v 0) (.imm 3),
    .alu .add .b64 (v 2) (v 1) (.imm 1)], term := .ret (some (.b64, v 2)) })]

def regsOuter : Mx.Func where
  name := { name := "regsOuter" }
  sig := { params := [.int .b64 true], ret := some (.int .b64 true) }
  slots := []
  params := [(.b64, v 0)]
  entry := 0
  blocks := [(0, { params := [], body := [.alu .add .b64 (v 1) (v 0) (.imm 1000),
    .call { name := "regsInner" } [⟨.b64, true, v 0, false⟩] (some (.b64, false, v 2)),
    .alu .add .b64 (v 3) (v 1) (.reg (v 2))], term := .ret (some (.b64, v 3)) })]

def regsSix : Mx.Func where
  name := { name := "regsSix" }
  sig := { params := [.int .b64 true], ret := some (.int .b64 true) }
  slots := []
  params := [(.b64, v 0)]
  entry := 0
  blocks := [(0, { params := [], body := [.alu .add .b64 (v 1) (v 0) (.imm 1), .alu .add .b64 (v 2) (v 0) (.imm 2), .alu .add .b64 (v 3) (v 0) (.imm 3), .alu .add .b64 (v 4) (v 0) (.imm 4), .alu .add .b64 (v 5) (v 0) (.imm 5), .alu .add .b64 (v 6) (v 0) (.imm 6),
    .alu .add .b64 (v 7) (v 1) (.reg (v 2)), .alu .add .b64 (v 8) (v 7) (.reg (v 3)),
    .alu .add .b64 (v 9) (v 8) (.reg (v 4)), .alu .add .b64 (v 10) (v 9) (.reg (v 5)),
    .alu .add .b64 (v 11) (v 10) (.reg (v 6))], term := .ret (some (.b64, v 11)) })]

/-- The loop's branch: done when the count is 0, else round again with
`x` and `y` swapped. -/
def swapBr : Mx.Term := .br .b64 .e (v 4) (.imm 0) ⟨2, [v 2, v 3]⟩ ⟨1, [v 3, v 2, v 5]⟩

/-- `viaCb a` keeps `a + 1000` in `rbx` across a call of the foreign
`regs_cb` (`tests/emit/regs-shim.s`), which itself puts a value in
`rbx` and calls back into `regsInner` before returning. -/
def regsViaCb : Mx.Func where
  name := { name := "regsViaCb" }
  sig := { params := [.int .b64 true], ret := some (.int .b64 true) }
  slots := []
  params := [(.b64, v 0)]
  entry := 0
  blocks := [(0, { params := [], body := [.alu .add .b64 (v 1) (v 0) (.imm 1000),
    .call { name := "regs_cb" } [⟨.b64, true, v 0, false⟩] (some (.b64, false, v 2)),
    .alu .add .b64 (v 3) (v 1) (.reg (v 2))], term := .ret (some (.b64, v 3)) })]

/-- `swap a b n` swaps `x` and `y` `n` times on its loop's back edge (a
parallel copy `x, y ← y, x` that emission's edge moves must not
sequentialise naively) and returns `1000 x + y`. Under `swapAl`, `x`
is in `rbx` and `y` spilled, so the swap is between a register and a
spill slot; the unit is emitted as it stands (not through `prepare`,
which would turn the edge arguments into moves first). -/
def regsSwap : Mx.Func where
  name := { name := "regsSwap" }
  sig := { params := [.int .b64 true, .int .b64 true, .int .b64 true], ret := some (.int .b64 true) }
  slots := []
  params := [(.b64, v 0), (.b64, v 1), (.b64, v 9)]
  entry := 0
  blocks := [
    (0, { params := [], body := [], term := .jmp ⟨1, [v 0, v 1, v 9]⟩ }),
    (1, { params := [v 2, v 3, v 4], body := [.alu .sub .b64 (v 5) (v 4) (.imm 1)], term := swapBr }),
    (2, { params := [v 6, v 7], body := [.alu .imul .b64 (v 8) (v 6) (.imm 1000),
      .alu .add .b64 (v 10) (v 8) (.reg (v 7))], term := .ret (some (.b64, v 10)) })]

def regsUnit : Mx.Unit where
  target := "x86_64-linux"
  globals := []
  decls := [{ name := { name := "regs_cb" }, sig := { params := [.int .b64 true], ret := some (.int .b64 true) }, variadic := false }]
  funcs := [regsInner, regsOuter, regsSix, regsViaCb, regsSwap]

/-- `inner`: the parameter spilled, `3x` in `rbx`, the result in `r12`. -/
def innerAl : Assignment := ⟨fun r => match r.id with
  | 1 => .reg .rbx
  | 2 => .reg .r12
  | k => .spill k⟩

/-- `outer`: the parameter in `r13`, `a + 1000` in `rbx` (live across the
call), the call's result spilled, the sum in `r12`. -/
def outerAl : Assignment := ⟨fun r => match r.id with
  | 0 => .reg .r13
  | 1 => .reg .rbx
  | 2 => .spill 0
  | 3 => .reg .r12
  | k => .spill (k + 1)⟩

/-- `six`: `x + 1`…`x + 6` in the six allocatable registers, the rest
spilled. -/
def sixAl : Assignment := ⟨fun r => match r.id with
  | 1 => .reg .rbx
  | 2 => .reg .rbp
  | 3 => .reg .r12
  | 4 => .reg .r13
  | 5 => .reg .r14
  | 6 => .reg .r15
  | k => .spill k⟩

/-- `swap`: `x` in `rbx`, `y` and the rest spilled. -/
def swapAl : Assignment := ⟨fun r => match r.id with
  | 2 => .reg .rbx
  | k => .spill k⟩

def regsAl (f : Mx.Func) : Assignment :=
  if f.name.name == "regsInner" then innerAl else if f.name.name == "regsOuter" then outerAl
  else if f.name.name == "regsSix" then sixAl else if f.name.name == "regsViaCb" then outerAl
  else if f.name.name == "regsSwap" then swapAl else spillAll f

/-- A home inside `allocatable`, as a function. -/
def allocLoc : Loc → Bool
  | .reg .rbx | .reg .rbp | .reg .r12 | .reg .r13 | .reg .r14 | .reg .r15 | .spill _ => true
  | .reg _ => false

/-- Validity from a decidable check of the homes. -/
theorem valid_of_check {a : Assignment} {f : Mx.Func}
    (hi : ∀ v ∈ f.vregs, ∀ w ∈ f.vregs, a.loc v = a.loc w → v = w)
    (hr : ∀ v ∈ f.vregs, allocLoc (a.loc v) = true) : a.Valid f where
  inj := hi
  regs v hv r h := by
    have := hr v hv; rw [h] at this
    cases r <;> first | exact absurd this (by decide) | simp [allocatable]

theorem innerAl_valid : innerAl.Valid regsInner := valid_of_check (by decide) (by decide)
theorem outerAl_valid : outerAl.Valid regsOuter := valid_of_check (by decide) (by decide)
theorem sixAl_valid : sixAl.Valid regsSix := valid_of_check (by decide) (by decide)
theorem viaCbAl_valid : outerAl.Valid regsViaCb := valid_of_check (by decide) (by decide)
theorem swapAl_valid : swapAl.Valid regsSwap := valid_of_check (by decide) (by decide)

/-- The assignments are valid, so `Emit.correct` covers the unit. -/
theorem regsAl_valid : ∀ f ∈ regsUnit.funcs, (regsAl f).Valid f := by
  intro f hf
  simp only [regsUnit, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact innerAl_valid
  · exact outerAl_valid
  · exact sixAl_valid
  · exact viaCbAl_valid
  · exact swapAl_valid

def regsOpts : VerifiedCC.Compile.Opts := { debugLines := false, debugPrefixMap := [], unitTag := "regs", profile := VerifiedCC.C.Profile.base, codeModel := .nonPic }

def emittedRegs := emitUnit regsOpts regsUnit regsAl

#guard regsUnit.check
#guard (emit regsOpts regsUnit regsAl).toOption.isSome
-- Both functions save and restore `rbx`, `outer` also `r12` and `r13`.
#guard (Frame.ofFunc regsInner (regsAl regsInner)).saves.map (·.1) == [.rbx, .r12]
#guard (Frame.ofFunc regsOuter (regsAl regsOuter)).saves.map (·.1) == [.rbx, .r12, .r13]
#guard (Frame.ofFunc regsSix (regsAl regsSix)).saves.map (·.1) == [.rbx, .rbp, .r12, .r13, .r14, .r15]

/-! ## Placement: which colours get registers

`placeFn` has nine colours, more than the six allocatable registers.
The entry defines `v1`…`v8` from the parameter `v0` and jumps to block
2, stored last, which jumps back to block 1, stored between them, a
self-loop. In storage order the edge from 2 to 1 is retreating, but in
reverse postorder (0, 2, 1) only the self-loop is a back edge, so block 1
alone has depth 1 (`Place.depths`). The weights: `v8` is 1 + 2·8 = 17
(its definition, and two mentions in the loop), `v0` 1 + 8 = 9 (the
parameter, and eight uses), `v7` 1 + 3 = 4 (block 2 mentions it three
times at depth 0), and `v1`…`v6` 1 each. So `v8`, `v0`, `v7` take the
first three registers in that order (with block 2 at depth 1, `v7` would
weigh 25 and come before `v0`), the tie among `v1`…`v6` goes to the lower
ids, `v1`…`v3` taking the remaining registers, and `v4`…`v6` spill in
rank order. -/

def placeFn : Mx.Func where
  name := { name := "placeFn" }
  sig := { params := [.int .b64 true], ret := none }
  slots := []
  params := [(.b64, v 0)]
  entry := 0
  blocks := [
    (0, { params := [], body := [.alu .add .b64 (v 1) (v 0) (.imm 1), .alu .add .b64 (v 2) (v 0) (.imm 2), .alu .add .b64 (v 3) (v 0) (.imm 3), .alu .add .b64 (v 4) (v 0) (.imm 4),
        .alu .add .b64 (v 5) (v 0) (.imm 5), .alu .add .b64 (v 6) (v 0) (.imm 6), .alu .add .b64 (v 7) (v 0) (.imm 7), .alu .add .b64 (v 8) (v 0) (.imm 8)], term := .jmp ⟨2, []⟩ }),
    (1, { params := [], body := [.alu .add .b64 (v 8) (v 8) (.imm 1)], term := .jmp ⟨1, []⟩ }),
    (2, { params := [], body := [.alu .add .b64 (v 7) (v 7) (.reg (v 7))], term := .jmp ⟨1, []⟩ })]

#guard Place.depths placeFn == [0, 1, 0]
#guard (List.range 9).map (fun k => (place placeFn).loc (v k)) ==
  [.reg .rbp, .reg .r13, .reg .r14, .reg .r15, .spill 0, .spill 1, .spill 2, .reg .r12, .reg .rbx]
#guard Place.order placeFn == [(8, 17), (0, 9), (7, 4), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1)]

/-! Every kind of mention counts, once per mention: in `termFn` the
parameter `v0` counts once as a parameter and once in the body (2), `v1`
once defined and once in the branch (2), `v2` once as the branch's
operand (1), `v3` once in each of the branch's edge arguments (2), and
`v4` once as block 1's parameter and once in its return (2). -/

def termBr : Mx.Term := .br .b64 .e (v 1) (.reg (v 2)) ⟨1, [v 3]⟩ ⟨1, [v 3]⟩

def termFn : Mx.Func where
  name := { name := "termFn" }
  sig := { params := [.int .b64 true], ret := some (.int .b64 true) }
  slots := []
  params := [(.b64, v 0)]
  entry := 0
  blocks := [
    (0, { params := [], body := [.alu .add .b64 (v 1) (v 0) (.imm 1)], term := termBr }),
    (1, { params := [v 4], body := [], term := .ret (some (.b64, v 4)) })]

#guard Place.order termFn == [(0, 2), (1, 2), (3, 2), (4, 2), (2, 1)]

/-! A back edge's span ends at its source. In `spanFn` (0 → 1 → 2, 2
back to 1 or on to 4, 4 to itself or on to 3; reverse postorder
0, 1, 2, 4, 3) the loop of `2 → 1` is blocks 1 and 2. Block 4, after
that span, has depth 1 from its own self-loop only, and block 3, after
both spans, depth 0: a count that never ended would give both 2. -/

def spanFn : Mx.Func where
  name := { name := "spanFn" }
  sig := { params := [.int .b64 true], ret := none }
  slots := []
  params := [(.b64, v 0)]
  entry := 0
  blocks := [
    (0, { params := [], body := [], term := .jmp ⟨1, []⟩ }),
    (1, { params := [], body := [], term := .br .b64 .e (v 0) (.imm 0) ⟨2, []⟩ ⟨2, []⟩ }),
    (2, { params := [], body := [], term := .br .b64 .e (v 0) (.imm 0) ⟨1, []⟩ ⟨4, []⟩ }),
    (4, { params := [], body := [], term := .br .b64 .e (v 0) (.imm 0) ⟨4, []⟩ ⟨3, []⟩ }),
    (3, { params := [], body := [], term := .ret none })]

#guard Place.depths spanFn == [0, 1, 1, 1, 0]

/-! Overlapping spans add up, to the cap. In `capFn` the chain 1 → 2 → …
→ 9 has a back edge to 1 from each of 2…8, so block `j` lies in the
spans of the `9 - j` edges from blocks `j`…8 (all seven for block 1):
seven for blocks 1 and 2, capped at `maxDepth` = 6, then 6, 5, …, 1,
and 0 for the exit 9. -/

def capFn : Mx.Func where
  name := { name := "capFn" }
  sig := { params := [.int .b64 true], ret := none }
  slots := []
  params := [(.b64, v 0)]
  entry := 0
  blocks := [
    (0, { params := [], body := [], term := .jmp ⟨1, []⟩ }),
    (1, { params := [], body := [], term := .jmp ⟨2, []⟩ }),
    (2, { params := [], body := [], term := .br .b64 .e (v 0) (.imm 0) ⟨3, []⟩ ⟨1, []⟩ }),
    (3, { params := [], body := [], term := .br .b64 .e (v 0) (.imm 0) ⟨4, []⟩ ⟨1, []⟩ }),
    (4, { params := [], body := [], term := .br .b64 .e (v 0) (.imm 0) ⟨5, []⟩ ⟨1, []⟩ }),
    (5, { params := [], body := [], term := .br .b64 .e (v 0) (.imm 0) ⟨6, []⟩ ⟨1, []⟩ }),
    (6, { params := [], body := [], term := .br .b64 .e (v 0) (.imm 0) ⟨7, []⟩ ⟨1, []⟩ }),
    (7, { params := [], body := [], term := .br .b64 .e (v 0) (.imm 0) ⟨8, []⟩ ⟨1, []⟩ }),
    (8, { params := [], body := [], term := .br .b64 .e (v 0) (.imm 0) ⟨9, []⟩ ⟨1, []⟩ }),
    (9, { params := [], body := [], term := .ret none })]

#guard Place.depths capFn == [0, 6, 6, 6, 5, 4, 3, 2, 1, 0]

/-! The emitter's instructions are none of the forms GNU `as` assembles to
another length than the asm library's encoder (`X86Asm.Elf.asLengthDiffers`;
docs/TRUST.md, *Known imprecisions*, the object model's sizes): checked
on emitted units (spilled and with registers) and on the general lowering
of large frame offsets and displacements. -/
def noAsMismatch (c : List Directive) : Bool := c.all fun d => match d with
  | .instr i => (X86Asm.Elf.asLengthDiffers i).isNone && !layoutBranch i | _ => true

def objNoAsMismatch (e : Except VerifiedCC.Compile.CompileError Obj) : Bool :=
  match e with
  | .ok o => o.sections.all fun s => noAsMismatch (s.dirs.map (·.directive))
  | .error _ => false

#guard objNoAsMismatch (emit { debugLines := false, debugPrefixMap := [], unitTag := "r", profile := VerifiedCC.C.Profile.base, codeModel := .nonPic } regsUnit regsAl)
#guard objNoAsMismatch (emit { debugLines := false, debugPrefixMap := [], unitTag := "r", profile := VerifiedCC.C.Profile.base, codeModel := .nonPic } regsUnit spillAll)
#guard objNoAsMismatch (emit { debugLines := false, debugPrefixMap := [], unitTag := "a", profile := VerifiedCC.C.Profile.base, codeModel := .nonPic } alignUnit spillAll)
#guard objNoAsMismatch (emit { debugLines := false, debugPrefixMap := [], unitTag := "t", profile := VerifiedCC.C.Profile.base, codeModel := .nonPic } namesUnit spillAll)
#guard noAsMismatch (ldRsp .rax (2 ^ 33) ++ stRsp (2 ^ 33) .rax ++ leaRsp .rcx (2 ^ 40) ++ ldRsp .rcx 8 ++
  stRsp 8 .rdx ++ ldRsp .rax 0 ++ stRsp 127 .rax ++ ldRsp .rax 128 ++ leaRsp .rcx (2 ^ 31) ++
  ldRsp .rax (2 ^ 63) ++ grow (3 * 4096 + 5))

/-! The backend's CFI limits (`cfiFitsN`, docs/TRUST.md, *Call frame
information*): a frame below `2 ^ 31` bytes, code of `len`
directives with `15 * len < 2 ^ 31` (at most 143,165,576), at each exact
cutoff. -/

#guard cfiFitsN (2 ^ 31 - 16) 0
#guard !cfiFitsN (2 ^ 31) 0
#guard cfiFitsN 16 143165576
#guard !cfiFitsN 16 143165577

end VerifiedCC.Proof.Emit.Tests
