/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Backend.X64.Destruct
import VerifiedCC.Backend.X64.Prepare
import VerifiedCC.Backend.X64.Place
import VerifiedCC.Backend.X64.Emit

/-!
# Tests of SSA destruction (`Backend/X64/Destruct.lean`)

Independent of the proofs (`Proof/Destruct`). `Linearise` produces no
block parameters, so no C program reaches the copies and the split
edges yet (docs/design/SSA.md, section 10, PR 4); these are direct `Mx`
tests:

* the sequentialiser (`seq`): a swap needs the scratch register, an
  acyclic dependency `p ← q, r ← p` emits `r ← p` first (in list order
  `r` would get the new `p`), a free copy that reads a cycle's register
  goes first, a chain of 800 copies is sequentialised in quadratic time,
  and the moves, run, give the parallel copy (`runMoves`, `parallel`);
* `swap2`: a loop's back edge exchanges two parameters, a cycle through
  the scratch colour, which is above every register of the function;
* `acyc`: the entry edge's copies `p ← q, r ← p` with distinct initial
  values, `r` gets the old `p`;
* `brEdge`: a branch whose true edge alone passes arguments (a cycle):
  only that edge gets a block of moves, the other goes straight to its
  target, so the copies run only when their edge is taken;
* `brBoth`: a branch both of whose edges pass different arguments to one
  block: two split blocks, under distinct labels; `twoBr`: two branch
  blocks whose true edges both need moves, into one block: distinct
  labels, from the predecessor's;
* `selfMoves`: 64-bit self-moves are dropped, a 32-bit one is not (it
  clears the upper half);
* `dupParams`: a block whose parameters are `[p, p]` fails `Mx.Func.check`
  (`Mx.Func.Ok.blockParams`), and rightly: `Mx.takeEdge` keeps `p` for
  arguments `[q, p]` (the later duplicate wins), while the moves write `q`
  into `p`;
* every destructed function has no block parameters and passes
  `Mx.Func.check`, also after allocation;
* runs (by tests/regalloc-corpus.sh), against the host compiler's build
  of tests/regalloc/host/dx-ref.c (driver dx-main.c): `swap2`, `acyc`, `brEdge`,
  `brBoth`, `twoBr` and `selfMoves` destructed directly (`dxAsm`), and after allocation
  (`dxAllocAsm`, as `compileUnit` emits).
-/

namespace VerifiedCC.Backend.X64.DestructTests

open VerifiedCC.IR VerifiedCC.Backend.X64 VerifiedCC.Backend.X64.Mx VerifiedCC.Backend.X64.Destruct

def r (i : Nat) : VReg := ⟨i⟩

/-- The moves `ms`, run one after the other on `ρ`. -/
def runMoves (ρ : VReg → Int) : List (VReg × VReg) → VReg → Int
  | [] => ρ
  | (d, s) :: ms => runMoves (fun x => if x = d then ρ s else ρ x) ms

/-- The parallel copy `ps` on `ρ`. -/
def parallel (ρ : VReg → Int) (ps : List (VReg × VReg)) : VReg → Int := fun x =>
  match ps.find? (·.1 == x) with
  | some p => ρ p.2
  | none => ρ x

/-- Distinct initial values: register `k` holds `100 + k`. -/
def init (x : VReg) : Int := 100 + x.id

/-- The moves of `ps` with scratch `t` agree with the parallel copy on the
registers `xs` (all but `t`). -/
def seqOk (t : VReg) (ps : List (VReg × VReg)) (xs : List VReg) : Bool :=
  let ms := seq t ps
  xs.all fun x => runMoves init ms x == parallel init ps x

/-! ## The sequentialiser -/

/- A swap: `t ← a; a ← b; b ← t`. -/
#guard seq (r 9) [(r 1, r 2), (r 2, r 1)] == [(r 9, r 1), (r 1, r 2), (r 2, r 9)]
#guard seqOk (r 9) [(r 1, r 2), (r 2, r 1)] [r 1, r 2, r 3]

/- `p ← q, r ← p`: `r ← p` first; in list order `r` would get the new `p`. -/
#guard seq (r 9) [(r 1, r 2), (r 3, r 1)] == [(r 3, r 1), (r 1, r 2)]
#guard seqOk (r 9) [(r 1, r 2), (r 3, r 1)] [r 1, r 2, r 3]
#guard runMoves init [(r 1, r 2), (r 3, r 1)] (r 3) != parallel init [(r 1, r 2), (r 3, r 1)] (r 3)

/- A three-cycle with a free copy reading it: the free copy goes first. -/
#guard seq (r 9) [(r 1, r 2), (r 2, r 3), (r 3, r 1), (r 4, r 1)] ==
  [(r 4, r 1), (r 9, r 1), (r 1, r 2), (r 2, r 3), (r 3, r 9)]
#guard seqOk (r 9) [(r 1, r 2), (r 2, r 3), (r 3, r 1), (r 4, r 1)] [r 1, r 2, r 3, r 4, r 5]

/- Two cycles and a chain: the scratch register is reused, one cycle at a time. -/
#guard seqOk (r 99) [(r 1, r 2), (r 2, r 1), (r 3, r 4), (r 4, r 5), (r 5, r 3), (r 6, r 7), (r 7, r 8)]
  ((List.range 12).map r)
#guard ((seq (r 99) [(r 1, r 2), (r 2, r 1), (r 3, r 4), (r 4, r 5), (r 5, r 3)]).filter (·.1 == r 99)).length == 2

/- A chain of 800 copies `r(i+1) ← r i`, listed so that only the last is
free at every step: in time quadratic in its length (a search for a free
copy that rescanned the sources for every candidate would be cubic). -/
#guard let ps := (List.range 800).map fun i => (r (i + 1), r i)
  let ms := seq (r 1000) ps
  ms.length == 800 && ms.head? == some (r 800, r 799) &&
    [r 1, r 400, r 800].all fun x => runMoves init ms x == parallel init ps x

/- A reversal of 40 registers: 20 swaps. -/
#guard let ps := (List.range 40).map fun k => (r k, r (39 - k))
  let ps := ps.filter fun p => p.1 != p.2
  seqOk (r 100) ps ((List.range 41).map r) && (seq (r 100) ps).length == 60

/-! ## Functions -/

def sig3 : Sig := { params := [.int .b64 true, .int .b64 true, .int .b64 true], ret := some (.int .b64 true) }

/-- A loop whose back edge swaps two block parameters: `swap2(n, a, b)`
swaps `a` and `b` `n` times, then returns `a - 3 * b`. The entry edge's
copies are coalesced (each argument is its parameter). -/
def swap2 : Mx.Func where
  name := { name := "swap2" }
  sig := sig3
  slots := []
  params := [(.b64, r 0), (.b64, r 1), (.b64, r 2)]
  entry := 0
  blocks := [
    (0, { params := [], body := [], term := .jmp ⟨1, [r 0, r 1, r 2]⟩ }),
    (1, { params := [r 0, r 1, r 2], body := [], term := .br .b64 .l (r 0) (.imm 1) ⟨2, []⟩ ⟨3, []⟩ }),
    (2, { params := [], body := [.alu .imul .b64 (r 6) (r 2) (.imm 3), .alu .sub .b64 (r 7) (r 1) (.reg (r 6))],
          term := .ret (some (.b64, r 7)) }),
    (3, { params := [], body := [.alu .sub .b64 (r 8) (r 0) (.imm 1)], term := .jmp ⟨1, [r 8, r 2, r 1]⟩ })]

/- The scratch colour is above every register. -/
#guard scratch swap2 == r 9
/- The entry edge needs no move; the back edge is a free copy and a swap
through the scratch colour. -/
#guard (func swap2).block 0 == some { params := [], body := [], term := .jmp ⟨1, []⟩ }
#guard (func swap2).block 3 == some { params := [], body := [.alu .sub .b64 (r 8) (r 0) (.imm 1), mv (r 0) (r 8), mv (r 9) (r 1), mv (r 1) (r 2), mv (r 2) (r 9)], term := .jmp ⟨1, []⟩ }
#guard (func swap2).blocks.length == 4

/-- The entry edge's copies `p ← q, r ← p` (`r 0 ← r 1`, `r 2 ← r 0`):
`acyc(a, b, c)` returns `1000 b + a` (`r` gets the old `p`; in list order
it would get `b`). -/
def acyc : Mx.Func where
  name := { name := "acyc" }
  sig := sig3
  slots := []
  params := [(.b64, r 0), (.b64, r 1), (.b64, r 2)]
  entry := 0
  blocks := [
    (0, { params := [], body := [], term := .jmp ⟨1, [r 1, r 0]⟩ }),
    (1, { params := [r 0, r 2], body := [.alu .imul .b64 (r 3) (r 0) (.imm 1000), .alu .add .b64 (r 4) (r 3) (.reg (r 2))],
          term := .ret (some (.b64, r 4)) })]

#guard (func acyc).block 0 == some { params := [], body := [mv (r 2) (r 0), mv (r 0) (r 1)], term := .jmp ⟨1, []⟩ }

/-- A branch whose true edge alone passes arguments, exchanging `a` and
`b`: `brEdge(c, a, b)` is `10 b + a` if `c < 1`, else `10 a + b`. -/
def brEdge : Mx.Func where
  name := { name := "brEdge" }
  sig := sig3
  slots := []
  params := [(.b64, r 0), (.b64, r 1), (.b64, r 2)]
  entry := 0
  blocks := [
    (0, { params := [], body := [], term := .br .b64 .l (r 0) (.imm 1) ⟨1, [r 2, r 1]⟩ ⟨2, []⟩ }),
    (1, { params := [r 1, r 2], body := [], term := .jmp ⟨2, []⟩ }),
    (2, { params := [], body := [.alu .imul .b64 (r 3) (r 1) (.imm 10), .alu .add .b64 (r 4) (r 3) (.reg (r 2))],
          term := .ret (some (.b64, r 4)) })]

/- Only the true edge is split, to a block above every label; the false
edge goes straight to block 2. -/
#guard splitBase brEdge == 3 && splitLabel (splitBase brEdge) 0 0 == 3
#guard (func brEdge).block 0 == some { params := [], body := [], term := .br .b64 .l (r 0) (.imm 1) ⟨3, []⟩ ⟨2, []⟩ }
#guard (func brEdge).block 3 == some { params := [], body := [mv (r 5) (r 1), mv (r 1) (r 2), mv (r 2) (r 5)], term := .jmp ⟨1, []⟩ }
#guard (func brEdge).blocks.length == 4

/-- A branch both of whose edges pass arguments to the same block, neither
coalesced: the true edge exchanges `a` and `b` (a cycle), the false edge
passes `b` and `c` (a chain). `brBoth(c, a, b)` is `10 b + a` if `c < 1`,
else `10 b + c`. -/
def brBoth : Mx.Func where
  name := { name := "brBoth" }
  sig := sig3
  slots := []
  params := [(.b64, r 0), (.b64, r 1), (.b64, r 2)]
  entry := 0
  blocks := [
    (0, { params := [], body := [], term := .br .b64 .l (r 0) (.imm 1) ⟨1, [r 2, r 1]⟩ ⟨1, [r 2, r 0]⟩ }),
    (1, { params := [r 1, r 2], body := [.alu .imul .b64 (r 3) (r 1) (.imm 10), .alu .add .b64 (r 4) (r 3) (.reg (r 2))],
          term := .ret (some (.b64, r 4)) })]

/- Each edge gets its own block, under distinct labels above every label. -/
#guard splitBase brBoth == 2
#guard (func brBoth).block 0 == some { params := [], body := [], term := .br .b64 .l (r 0) (.imm 1) ⟨2, []⟩ ⟨3, []⟩ }
#guard (func brBoth).block 2 == some { params := [], body := [mv (r 5) (r 1), mv (r 1) (r 2), mv (r 2) (r 5)], term := .jmp ⟨1, []⟩ }
#guard (func brBoth).block 3 == some { params := [], body := [mv (r 1) (r 2), mv (r 2) (r 0)], term := .jmp ⟨1, []⟩ }
#guard (func brBoth).blocks.length == 4

/-- Two branch blocks, each with moves on its true edge, to the same
block: the split labels depend on the predecessor (`base + 2l + j`), so
they differ. `twoBr(c, a, b)` is `10 b + a` if `c < 1`, else `10 a + c`
if `c < 2`, else `c`. -/
def twoBr : Mx.Func where
  name := { name := "twoBr" }
  sig := sig3
  slots := []
  params := [(.b64, r 0), (.b64, r 1), (.b64, r 2)]
  entry := 0
  blocks := [
    (0, { params := [], body := [], term := .br .b64 .l (r 0) (.imm 1) ⟨3, [r 2, r 1]⟩ ⟨1, []⟩ }),
    (1, { params := [], body := [], term := .br .b64 .l (r 0) (.imm 2) ⟨3, [r 1, r 0]⟩ ⟨2, []⟩ }),
    (2, { params := [], body := [], term := .ret (some (.b64, r 0)) }),
    (3, { params := [r 1, r 2], body := [.alu .imul .b64 (r 3) (r 1) (.imm 10), .alu .add .b64 (r 4) (r 3) (.reg (r 2))],
          term := .ret (some (.b64, r 4)) })]

#guard splitBase twoBr == 4
#guard (func twoBr).block 0 == some { params := [], body := [], term := .br .b64 .l (r 0) (.imm 1) ⟨4, []⟩ ⟨1, []⟩ }
#guard (func twoBr).block 1 == some { params := [], body := [], term := .br .b64 .l (r 0) (.imm 2) ⟨6, []⟩ ⟨2, []⟩ }
#guard (func twoBr).block 4 == some { params := [], body := [mv (r 5) (r 1), mv (r 1) (r 2), mv (r 2) (r 5)], term := .jmp ⟨3, []⟩ }
#guard (func twoBr).block 6 == some { params := [], body := [mv (r 2) (r 0)], term := .jmp ⟨3, []⟩ }
#guard (func twoBr).blocks.map (·.1) == [0, 1, 2, 3, 4, 6]

/-- 64-bit self-moves, which the coalescing leaves, are dropped; a 32-bit
one clears the upper half and stays. `selfMoves(a, b, c)` is
`(a & 0xffffffff) + b`. -/
def selfMoves : Mx.Func where
  name := { name := "selfMoves" }
  sig := sig3
  slots := []
  params := [(.b64, r 0), (.b64, r 1), (.b64, r 2)]
  entry := 0
  blocks := [
    (0, { params := [], body := [mv (r 0) (r 0), .mov .b32 (r 0) (.reg (r 0)), mv (r 1) (r 1),
            .alu .add .b64 (r 3) (r 0) (.reg (r 1)), mv (r 3) (r 3)], term := .ret (some (.b64, r 3)) })]

#guard (func selfMoves).block 0 == some { params := [], body := [.mov .b32 (r 0) (.reg (r 0)), .alu .add .b64 (r 3) (r 0) (.reg (r 1))], term := .ret (some (.b64, r 3)) }

/-- Duplicate block parameters, which `Mx.Ok` excludes: for parameters
`[p, p]` and arguments `[q, p]`, `Mx.takeEdge` keeps `p` (the later
duplicate wins), while the moves, without the self-move `p ← p`, write
`q`. -/
def dupParams : Mx.Func where
  name := { name := "dup" }
  sig := { params := [.int .b64 true, .int .b64 true], ret := some (.int .b64 true) }
  slots := []
  params := [(.b64, r 0), (.b64, r 1)]
  entry := 0
  blocks := [
    (0, { params := [], body := [], term := .jmp ⟨1, [r 1, r 0]⟩ }),
    (1, { params := [r 0, r 0], body := [], term := .ret (some (.b64, r 0)) })]

#guard !dupParams.check
#guard copies [r 0, r 0] ⟨1, [r 1, r 0]⟩ == [(r 0, r 1)]
/- The edge keeps `p` (`r 0`); the moves give it `q` (`r 1`). -/
#guard runMoves init (seq (scratch dupParams) (copies [r 0, r 0] ⟨1, [r 1, r 0]⟩)) (r 0) == init (r 1)

/-! ## Well-formedness, with and without allocation -/

def funcs : List Mx.Func := [swap2, acyc, brEdge, brBoth, twoBr, selfMoves]

/-- The hand-built functions, for tests/regalloc-corpus.sh. -/
def dxUnit : Mx.Unit where
  target := "x86_64-linux"
  globals := []
  decls := []
  funcs := funcs

#guard dxUnit.check
#guard (Destruct.unit dxUnit).check
#guard (prepare dxUnit).check
#guard ((Destruct.unit dxUnit).funcs ++ (prepare dxUnit).funcs).all fun f =>
  f.blocks.all fun lb => lb.2.params.isEmpty && lb.2.term.edges.all (·.args.isEmpty)

/-- The destructed unit's assembly. -/
def dxAsm : Except String String := do
  match emit { debugLines := false, debugPrefixMap := [], unitTag := "dx", profile := VerifiedCC.C.Profile.base, codeModel := .nonPic } (Destruct.unit dxUnit) spillAll with
  | .error e => throw s!"the destructed unit does not emit: {reprStr e}"
  | .ok o => return o.asm.print

/-- The allocated and destructed unit's assembly, as `compileUnit` emits
it, under other names. -/
def dxAllocAsm : Except String String := do
  let m := { dxUnit with funcs := dxUnit.funcs.map fun f => { f with name := { name := f.name.name ++ "_ra" } } }
  match emit { debugLines := false, debugPrefixMap := [], unitTag := "dxra", profile := VerifiedCC.C.Profile.base, codeModel := .nonPic } (prepare m) place with
  | .error e => throw s!"the allocated, destructed unit does not emit: {reprStr e}"
  | .ok o => return o.asm.print

#guard dxAsm.toOption.isSome && dxAllocAsm.toOption.isSome

/-- A call whose result is discarded (a width and no register) emits no
result move: its code is that of a call with no result. -/
theorem call_discarded_no_move (c : SCtx) (f : SymRef) (args : List Mx.Arg) :
    c.instr (.call f args (some (.b32, false, none))) = c.instr (.call f args none) := rfl

theorem callInd_discarded_no_move (c : SCtx) (f : Mx.VReg) (args : List Mx.Arg) :
    c.instr (.callInd f args (some (.b32, false, none))) = c.instr (.callInd f args none) := rfl

/-- A kept result does move: the code differs from a discarded one's. -/
theorem call_kept_moves (c : SCtx) (f : SymRef) (args : List Mx.Arg) (v : Mx.VReg) :
    c.instr (.call f args (some (.b32, false, some v))) ≠ c.instr (.call f args none) := by
  simp [SCtx.instr, callSeq, callRet, Mx.Instr.retReg, zext]

/-- Every call sets `rax` to the number of its SSE arguments modulo 256
(`alSet`; `xor eax, eax` when there are none; the exact count for a call
that passes `callArgsOk`, at most eight) just before the `call` (psABI
§3.5.7; decision 50), direct or indirect, after the stack arguments'
stores, the INTEGER argument moves, for an indirect call the target's
load into `r10`, and the SSE argument moves, so setting `%al` cannot
clobber an argument or the target. -/
theorem call_sets_al (c : SCtx) (f : SymRef) (args : List Mx.Arg) (r : Option (Bits × Bool × Option Mx.VReg)) :
    c.instr (.call f args r) = stackArgs c.toFCtx args ++ argMoves c.toFCtx args ++ sseMoves c.toFCtx args ++
      [alSet (sseArgs args).length, i64 (w := .W64) (.call (relTo (callLabel c.o c.fns f)) false)] ++
      callRet c.toFCtx (Mx.Instr.retFlt r) (Mx.Instr.retReg r) :=
  rfl

theorem callInd_sets_al (c : SCtx) (g : Mx.VReg) (args : List Mx.Arg) (r : Option (Bits × Bool × Option Mx.VReg)) :
    c.instr (.callInd g args r) = stackArgs c.toFCtx args ++ argMoves c.toFCtx args ++ c.toFCtx.ldV .r10 g ++
      sseMoves c.toFCtx args ++ [alSet (sseArgs args).length, i64 (w := .W64) (.call (.reg (r64 .r10)) false)] ++
      callRet c.toFCtx (Mx.Instr.retFlt r) (Mx.Instr.retReg r) :=
  rfl

/-- With no SSE argument `alSet` is the old `xor eax, eax`. -/
example : alSet 0 = alZero := rfl

/-- A mixed call's `%al` is its SSE count, independently of `alSet`'s
helper: two `double`s among three arguments set `mov rax, 2`, and the
full bank, eight, sets `mov rax, 8`. -/
example : alSet (sseArgs [⟨.b64, false, r 0, true⟩, ⟨.b32, true, r 1, false⟩, ⟨.b64, false, r 2, true⟩]).length =
    movImm .rax 2 := rfl
example : alSet (sseArgs (List.replicate 8 ⟨.b64, false, r 0, true⟩ ++ [⟨.b64, false, r 1, false⟩])).length =
    movImm .rax 8 := rfl


end VerifiedCC.Backend.X64.DestructTests
