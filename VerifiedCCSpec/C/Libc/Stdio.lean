/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.C.Libc

/-!
# The stdio contracts: `printf`, `puts`, `fputs`, and `stdout` as an object

Contracts in the format of `C.Contract` (`VerifiedCCSpec/C/Env.lean`)
for the output functions of `<stdio.h>` that the tracker's sample
theorems use (docs/design/TRACKER-THEOREMS.md sections 4.1 to 4.5),
beside `putchar` and the hosted caller (`VerifiedCCSpec/C/Libc.lean`),
whose premises they inherit (section 4.1, rule 6: foreign code, the
library's own state, a signal that ends the process during a call).

* `StrAt` and `BytesAt`: a string designated by a pointer argument's
  provenance, and the same bytes read by address (section 4.1, rule 4).
* `Fmt`: the subset of `printf` formats the contracts accept, and its
  rendering (section 4.3).
* `printf so`, `puts so`, `fputs so` (C17 7.21.6.3, 7.21.7.9,
  7.21.7.4), and `putcharS so` (`putchar` with reads of `stdout`), where
  `so` is the address of the object `stdout` in a world whose units read
  it (section 4.2).
* `hostedTopS fm so`: `hostedTopAt fm` with no write to `stdout`.

*What a response is.* Each of these functions returns (`diverge` is
`False`, rule 7). Before it returns it may make `envStep` responses
while it is pending (a stream may write part of its output and block,
C17 7.21.3p3), each with at least one output operation (rule 8, so a
call has finitely many), and after each the call's outputs so far are a
prefix of the text the call writes. Over all its responses the outputs
in order (`EnvOp.output 1`, the bytes the call delivered to the stream
`stdout`, rule 5 and `Libc.putchar`'s *What the output operation stands
for*) are the call's whole text with the success result, or a prefix of
it with the error result. A response lists no other operation but
reads (`EnvOp.read`) of the bytes the call may read (rule 2): the
strings it was passed, with their terminators, and, when `so` is given,
the eight bytes of `stdout`. A read is admitted by its address
only: the value it carries is already judged by the semantics, which
applies the operations through `Mem.EnvOps` and checks each read there
(`Mem.ReadOK`); asking the view's byte as well would refuse a read of a
pointer fragment whose address the view does not reveal (`stdout`'s own
bytes). Reads are
optional, and may come in any order and number, interleaved with the
outputs. A response with reads and no output, before the return, is
not admitted (rule 8's named premise: the reads a call makes are
reported with its next output or with its return).

*Views.* A contract's response is judged against the shared view at the
call (`V₀`, `Mem.lastView`): these functions call no unit and write no
memory, so it is the view of every response of the call. The strings
are read through it by address (`BytesAt`), and `pre`'s provenance
check (`StrAt`) gives the same bytes (`strAt_bytesAt`).
-/

namespace VerifiedCC.C.Libc

open LeanCFrontend LeanCFrontend.Ast

/-! ### Strings -/

/-- **The bytes of `s` and its terminator at the address `a`** in the
view `V`: every byte of `s` is non-zero and is the view's byte at its
address, and the byte after them is 0, so it is the first null byte, the
string's end (C17 7.1.1p1). `SharedView.byte` is a relation: where it
is single-valued on the bytes read (in `m.sharedView` under `MInv m`),
`s` is unique. -/
def BytesAt (V : SharedView) (a : Nat) (s : List (BitVec 8)) : Prop :=
  (∀ i (h : i < s.length), s[i] ≠ 0 ∧ V.byte (a + i) s[i]) ∧ V.byte (a + s.length) 0

/-- **`p` designates a block that holds the string `s` and its
terminating null byte, from `p`'s address on** (section 4.1, rule 4): `p`
has an address `a`, and some block among its candidates (`PtrView.blocks`:
one, or two for an ambiguous pointer) is a live shared block that
contains the whole of `s` and its terminator from `a` on, whose bytes
there are `s` and then 0 (`BytesAt`). A pointer one past the end of a
block designates no byte of it, so it designates no string through that
block, though its address may be the start of the next block (C17
6.5.6p8). The bound is the block, a complete object, not the member a
pointer into a structure designates (section 4.1, rule 4: the semantics'
pointer arithmetic is bounded the same way, until decision 52). -/
def StrAt (V : SharedView) (p : PtrView) (s : List (BitVec 8)) : Prop :=
  ∃ a B, p.addr = some a ∧ B ∈ p.blocks ∧ V.blocks B ∧ B.base ≤ a ∧ a + s.length + 1 ≤ B.base + B.size ∧
    BytesAt V a s

/-- A string `pre` admits through its provenance is the one `allowed`
reads by address. -/
theorem strAt_bytesAt {V : SharedView} {p : PtrView} {s : List (BitVec 8)} (h : StrAt V p s) :
    ∃ a, p.addr = some a ∧ BytesAt V a s := by
  obtain ⟨a, _, ha, _, _, _, _, hb⟩ := h
  exact ⟨a, ha, hb⟩

/-- The addresses of the string `s` at `a` and of its terminator. -/
def StrRange (a : Nat) (s : List (BitVec 8)) (x : Nat) : Prop := a ≤ x ∧ x ≤ a + s.length

/-- The eight bytes of the object `stdout` at `so` (`FILE *`, 8 bytes on
x86-64 Linux). -/
def StdoutRange (so : Nat) (x : Nat) : Prop := so ≤ x ∧ x < so + 8

/-- The 8 little-endian bytes of the view at `a` are the value `x` (a
pointer's representation on x86-64, as `stdout`'s value is read). -/
def WordAt (V : SharedView) (a : Nat) (x : BitVec 64) : Prop :=
  ∀ i, i < 8 → V.byte (a + i) (x.extractLsb' (8 * i) 8)

/-! ### The responses of an output call -/

/-- The bytes the operations `ops` write to `stdout` (`EnvOp.output 1`). -/
def outs (ops : List EnvOp) : List (BitVec 8) :=
  ops.filterMap fun
    | .output 1 v => some v
    | _ => none

/-- The bytes a call's earlier responses wrote (its `envStep`s, the
history `hist` that `Contract.allowed` gets). -/
def histOuts (hist : List Event) : List (BitVec 8) :=
  hist.flatMap fun
    | .envStep ops => outs ops
    | _ => []

/-- Every operation of `ops` is an output to `stdout` or a read of an
address `R` admits. -/
def OutOps (R : Nat → Prop) (ops : List EnvOp) : Prop :=
  ∀ op ∈ ops, (∃ v, op = .output 1 v) ∨ ∃ a v, op = .read a v ∧ R a

/-- **A response of an output call whose text is `text`** (module
documentation): with the reads `R` admits, and the success results `ok`
and error results `bad`, after the call's earlier responses `hist`:
* an `envStep` with at least one output, after which the outputs so far
  are a prefix of `text`;
* the return of a 32-bit value `r`, after which either the outputs are
  `text` and `ok r`, or they are a prefix of it and `bad r`. -/
def OutResp (R : Nat → Prop) (ok bad : BitVec 32 → Prop) (text : List (BitVec 8)) (hist : List Event) :
    Event → Prop
  | .envStep ops => OutOps R ops ∧ outs ops ≠ [] ∧ histOuts hist ++ outs ops <+: text
  | .extRet (some (.mk 32 r)) ops => OutOps R ops ∧
      ((histOuts hist ++ outs ops = text ∧ ok r) ∨ (histOuts hist ++ outs ops <+: text ∧ bad r))
  | _ => False

/-- The reads of `stdout` a world admits: those of its eight bytes when
the units read it (`so`), none otherwise. -/
def StdoutReads (so : Option Nat) (x : Nat) : Prop := ∃ s, so = some s ∧ StdoutRange s x

/-! ### `printf`'s formats -/

namespace Fmt

/-- A conversion of the subset: `%d %ld %u %lu %s %c`. -/
inductive Conv where
  | d | ld | u | lu | s | c
  deriving DecidableEq, Repr

/-- A piece of a format: a literal byte (ASCII, not `%`), `%%`, or a
conversion with an optional field width (a decimal number with no
leading 0, C17 7.21.6.1p6: a leading 0 is a flag). -/
inductive Piece where
  | lit (b : BitVec 8)
  | pct
  | conv (width : Option Nat) (k : Conv)
  deriving DecidableEq, Repr

/-- A conversion's argument: an integer's ABI value, or the bytes of a
string (before its terminator). -/
inductive Arg where
  | int (bits : AbiVal)
  | str (bytes : List (BitVec 8))

/-- Where `parse` is in a conversion: after `%`, in the width `w`, or
after `l` with the width `w`. -/
inductive St where
  | top | pct | width (w : Nat) | l (w : Option Nat)

/-- The byte of the ASCII character `c`. -/
def b (ch : Char) : BitVec 8 := BitVec.ofNat 8 ch.toNat

/-- The digit `x` is, if it is one (`'0'` to `'9'`). -/
def digit? (x : BitVec 8) : Option Nat :=
  if b '0' ≤ x ∧ x ≤ b '9' then some (x.toNat - 48) else none

/-- The conversion a byte ends, with no length modifier. -/
def conv? (x : BitVec 8) : Option Conv :=
  if x = b 'd' then some .d else if x = b 'u' then some .u
  else if x = b 's' then some .s else if x = b 'c' then some .c else none

/-- The conversion a byte ends after the length modifier `l`. -/
def lconv? (x : BitVec 8) : Option Conv :=
  if x = b 'd' then some .ld else if x = b 'u' then some .lu else none

/-- `parse` from the state `st`. -/
def go : St → List (BitVec 8) → Option (List Piece)
  | .top, [] => some []
  | .top, x :: xs =>
    if x = b '%' then go .pct xs
    else if x.toNat < 0x80 then (Piece.lit x :: ·) <$> go .top xs else none
  | .pct, x :: xs =>
    if x = b '%' then (Piece.pct :: ·) <$> go .top xs
    else if x = b 'l' then go (.l none) xs
    else match digit? x with
      | some n => if n = 0 then none else go (.width n) xs
      | none => match conv? x with
        | some k => (Piece.conv none k :: ·) <$> go .top xs
        | none => none
  | .width w, x :: xs =>
    match digit? x with
    | some n => go (.width (10 * w + n)) xs
    | none =>
      if x = b 'l' then go (.l (some w)) xs
      else match conv? x with
        | some k => (Piece.conv (some w) k :: ·) <$> go .top xs
        | none => none
  | .l w, x :: xs =>
    match lconv? x with
    | some k => (Piece.conv w k :: ·) <$> go .top xs
    | none => none
  | _, [] => none

/-- **The pieces of the format `f`** (its bytes before the terminator),
if it is in the subset (section 4.3): literal ASCII bytes other than
`%`, `%%` alone, and the conversions `%d %ld %u %lu %s %c`, each with an
optional width with no leading 0. Anything else (a flag, a precision, a
`*`, another length modifier or conversion, a `%` at the end, a byte of
0x80 or above) is outside it: `none`. -/
def parse (f : List (BitVec 8)) : Option (List Piece) := go .top f

/-- The conversions of the pieces, in order: one argument each. -/
def convs : List Piece → List Conv
  | [] => []
  | .conv _ k :: ps => k :: convs ps
  | _ :: ps => convs ps

/-- The decimal digits of `n`, most significant first (`Nat.toDigits 10`). -/
def dec (n : Nat) : List (BitVec 8) := (Nat.toDigits 10 n).map (b ·)

/-- The decimal text of the integer `i`: a `-` before a negative one. -/
def decInt (i : Int) : List (BitVec 8) := if i < 0 then b '-' :: dec i.natAbs else dec i.natAbs

/-- The text of one conversion of its argument, before padding: the
integer's value at the conversion's width (32 bits for `%d %u %c`, 64
for `%ld %lu`; `none` for another width, C17 7.21.6.1p9), signed for
`%d %ld`; `%c`'s argument converted to `unsigned char` (p8); `%s`'s
bytes. -/
def body : Conv → Arg → Option (List (BitVec 8))
  | .d, .int (.mk 32 v) => some (decInt v.toInt)
  | .ld, .int (.mk 64 v) => some (decInt v.toInt)
  | .u, .int (.mk 32 v) => some (dec v.toNat)
  | .lu, .int (.mk 64 v) => some (dec v.toNat)
  | .c, .int (.mk 32 v) => some [v.truncate 8]
  | .s, .str s => some s
  | _, _ => none

/-- Right-justified with spaces to the width, if one is given (p4). -/
def pad : Option Nat → List (BitVec 8) → List (BitVec 8)
  | none, t => t
  | some w, t => List.replicate (w - t.length) (b ' ') ++ t

/-- **The text `printf` writes for the pieces `ps` and the conversions'
arguments `as`** (section 4.3), or `none` if an argument does not fit
its conversion or is missing. Arguments beyond those the format uses
are ignored (p2). -/
def render : List Piece → List Arg → Option (List (BitVec 8))
  | [], _ => some []
  | .lit x :: ps, as => (x :: ·) <$> render ps as
  | .pct :: ps, as => (b '%' :: ·) <$> render ps as
  | .conv w k :: ps, a :: as => do
    let t ← body k a
    let r ← render ps as
    pure (pad w t ++ r)
  | .conv _ _ :: _, [] => none

/-- The argument of the conversion `c` as `pre` sees it: an integer for
`%d %ld %u %lu %c`, a string (`StrAt`) for `%s`. -/
def PreArg (V : SharedView) : Conv → ArgView → Prop
  | .s, .ptr p => ∃ s, StrAt V p s
  | .s, _ => False
  | _, .int _ => True
  | _, _ => False

/-- The argument of the conversion `c` with the ABI value `v`, as
`allowed` reads it: the value itself, or for `%s` the string at its
address (`BytesAt`). -/
def ArgAt (V : SharedView) : Conv → AbiVal → Arg → Prop
  | .s, v, a => ∃ p s, v = .mk 64 p ∧ BytesAt V p.toNat s ∧ a = .str s
  | _, v, a => a = .int v

/-- **The conversions' arguments** `as`, for the conversions `cs` and
the ABI values `vs` after the format (`ArgAt`, in order): each
conversion has a value; values beyond the conversions are not read. -/
def ArgsAt (V : SharedView) : List Conv → List AbiVal → List Arg → Prop
  | [], _, as => as = []
  | k :: cs, v :: vs, a :: as => ArgAt V k v a ∧ ArgsAt V cs vs as
  | _, _, _ => False

/-- **The conversions' arguments as `pre` sees them** (`PreArg`, in
order): each conversion has an argument; arguments beyond the
conversions are evaluated and ignored (C17 7.21.6.1p2). -/
def PreArgs (V : SharedView) : List Conv → List ArgView → Prop
  | [], _ => True
  | k :: cs, v :: vs => PreArg V k v ∧ PreArgs V cs vs
  | _ :: _, [] => False

/-- The addresses a `%s` argument's string occupies, with its terminator. -/
def ArgRange (V : SharedView) : Conv → AbiVal → Nat → Prop
  | .s, v, x => ∃ p s, v = .mk 64 p ∧ BytesAt V p.toNat s ∧ StrRange p.toNat s x
  | _, _, _ => False

end Fmt

/-! ### The contracts -/

/-- `printf`'s type, `int printf(const char *restrict, ...)` (C17
7.21.6.3p1), in unit 0 (it names no structure type). The parameter's own
`restrict` is not part of the function type (6.7.6.3p15). -/
def printfTy : FunType :=
  .mk (.mk (.int .int) {} none) [.mk (.pointer (.mk (.int .char) { const := true } none)) {} none] true true

/-- `puts`'s type, `int puts(const char *)` (C17 7.21.7.9p1). -/
def putsTy : FunType :=
  .mk (.mk (.int .int) {} none) [.mk (.pointer (.mk (.int .char) { const := true } none)) {} none] false true

/-- **`printf`'s contract** (C17 7.21.6.3p2, 7.21.6.1; section 4.3),
with `so` the address of `stdout` when the units read it (section
4.2). `pre`: the first argument designates a string (`StrAt`) that
`Fmt.parse` accepts, and each conversion has an argument, an integer
for `%d %ld %u %lu %c` and a string for `%s` (`Fmt.PreArg`); a format
outside the subset fails `pre`, stricter than C17 and sound
(section 4.1, rule 1). `allowed`: the format and the `%s` strings read
at their addresses (`BytesAt`), the arguments at their conversions'
widths, rendered (`Fmt.render`; a call whose widths do not fit admits
no response), and the responses those of an output call of that text
(`OutResp`), with reads of the format, the `%s` strings and `stdout`,
the result the count of bytes written, or a negative value after a
prefix of them (an output error, 7.21.6.3p3). The rendering is at most
`INT_MAX` bytes by the theorems' `CallsOK`, not by this contract. -/
def printf (so : Option Nat) : Contract where
  pre _ _ args V := ∃ p vs, args = .ptr p :: vs ∧ ∃ f ps, StrAt V p f ∧ Fmt.parse f = some ps ∧
    Fmt.PreArgs V (Fmt.convs ps) vs
  allowed _ _ args hist V₀ _ ev := ∃ fp vs, args = .mk 64 fp :: vs ∧ ∃ f ps as text,
    BytesAt V₀ fp.toNat f ∧ Fmt.parse f = some ps ∧ Fmt.ArgsAt V₀ (Fmt.convs ps) vs as ∧
    Fmt.render ps as = some text ∧
    OutResp (fun x => StrRange fp.toNat f x ∨ (∃ cv ∈ (Fmt.convs ps).zip vs, Fmt.ArgRange V₀ cv.1 cv.2 x) ∨
        StdoutReads so x)
      (fun r => r = BitVec.ofNat 32 text.length) (fun r => r.msb = true) text hist ev
  diverge _ _ _ _ := False
  type := some (0, printfTy)

/-- **`puts`'s contract** (C17 7.21.7.9; section 4.4): `pre`, the
argument designates a string (`StrAt`); its responses are those of an
output call of the string's bytes and then `'\n'`, with reads of the
string and `stdout`, the result non-negative, or `EOF` after a prefix
of them (7.21.7.9p3). -/
def puts (so : Option Nat) : Contract where
  pre _ _ args V := ∃ p, args = [.ptr p] ∧ ∃ s, StrAt V p s
  allowed _ _ args hist V₀ _ ev := ∃ sp, args = [.mk 64 sp] ∧ ∃ s, BytesAt V₀ sp.toNat s ∧
    OutResp (fun x => StrRange sp.toNat s x ∨ StdoutReads so x) (fun r => r.msb = false) (fun r => r = eof)
      (s ++ [Fmt.b '\n']) hist ev
  diverge _ _ _ _ := False
  type := some (0, putsTy)

/-- **`fputs`'s contract, to `stdout`** (C17 7.21.7.4; section 4.5),
with `so` the address of the object `stdout`. `pre`: the first argument
designates a string (`StrAt`), and the second is the value of `stdout`
(its 8 bytes in the view, `WordAt`); a call with any other stream fails
`pre`, stricter than C17 and sound (section 4.1, rule 1). That `stdout`
holds the library's open stream is section 4.2's premise. Its responses
are those of an output call of the string's bytes (no newline is
added, p2), with reads of the string and of `stdout`, the result
non-negative, or `EOF` after a prefix of them (p3). Its type names
`FILE`, a structure type, so it is not given here: the descriptor
`Libc.Glibc.fputsEntry` gives it in glibc's header table, rebased into
the home unit's tables where the contract is installed
(`Library.rebase`). -/
def fputs (so : Nat) : Contract where
  pre _ _ args V := ∃ p q, args = [.ptr p, .ptr q] ∧ (∃ s, StrAt V p s) ∧ ∃ a x, q.addr = some a ∧
    WordAt V so x ∧ a = x.toNat
  allowed _ _ args hist V₀ _ ev := ∃ sp fp, args = [.mk 64 sp, .mk 64 fp] ∧ WordAt V₀ so fp ∧ ∃ s,
    BytesAt V₀ sp.toNat s ∧
    OutResp (fun x => StrRange sp.toNat s x ∨ StdoutRange so x) (fun r => r.msb = false) (fun r => r = eof) s hist ev
  diverge _ _ _ _ := False

/-- **`putchar`'s contract in a world whose units read `stdout`**
(section 4.2): `Libc.putchar`'s, with reads of the eight bytes of
`stdout` at `so` admitted (glibc's `putchar` reads the object
`stdout`), before or after the output. -/
def putcharS (so : Nat) : Contract where
  allowed _ _ args _ _ _ ev := ∃ c : BitVec 32, args = [.mk 32 c] ∧ ∃ r ops, ev = .extRet (some (.mk 32 r)) ops ∧
    OutOps (StdoutRange so) ops ∧
    ((r = (c.truncate 8).zeroExtend 32 ∧ outs ops = [c.truncate 8]) ∨
      (r = eof ∧ (outs ops = [] ∨ outs ops = [c.truncate 8])))
  diverge _ _ _ _ := False
  type := some (0, putcharTy)

/-- **The hosted caller entering at `fm`, writing no byte of `stdout`**
(section 4.2): `hostedTopAt fm`, with no `EnvOp.write` to the eight
bytes at `so` in the operations of its responses. -/
def hostedTopS (fm so : Nat) (log : List Event) (V₀ V : SharedView) : Event → Prop
  | .callIn fa args ops lo top =>
    hostedTopAt fm log V₀ V (.callIn fa args ops lo top) ∧ ∀ a v, .write a v ∈ ops → ¬ StdoutRange so a
  | .exit s ops => hostedTopAt fm log V₀ V (.exit s ops) ∧ ∀ a v, .write a v ∈ ops → ¬ StdoutRange so a
  | ev => hostedTopAt fm log V₀ V ev

end VerifiedCC.C.Libc
