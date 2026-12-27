/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Compile.Opt.PromoteRw
import VerifiedCC.Compile.Opt.PromoteSelTests

/-!
# Tests of slot promotion's rewrite (`Compile/Opt/PromoteRw.lean`, M3-c-2)

C programs through the middle end (`SsaTests.middleOf`), then the
rewrite (`rwFunc`) and the pass (`promote.run`, whose reported body,
when it reports a change, is the rewrite in SSA form, `promoteBody`):

* the number of ordinary memory loads (`Instr.load`) before and after
  (`loadCount`): fewer by the number of replaced loads, as `PromoteSelTests` counts them (`inc`, `loop`, `deep`,
  `copyLoop`, `tern`, `sw`, `bothArms`, `ptrArith`; the loads left read
  parameter slots, which are not candidates), none where no load is
  replaced (`readFirst`, `fromParam`, `fromCall`, `mixArms`, and
  `stale`, a certified write overwritten by an uncertified one), and
  the pass reports a change exactly when one is;
* SSA construction's premises on the rewrite's output, as
  `Proof/Opt/PromoteRw.lean` proves them (`funcOk_rwFuncWith`,
  `params_rwFuncWith`): the checker (`Cfg.checkFunc`, `checkFunc_iff`)
  accepts it, and every block's parameters are distinct; the body the
  pass reports is accepted, has distinct parameters and is in SSA form
  (`Ssa.check`);
* positions (`posOk`): the rewrite's table in step with its code, and
  the reported body's aligned.
* slots: a write's added `set` names its value's slots (a pointer
  candidate written the address of slot 1), a replaced load's none; and
  on a unit of a changed and an unchanged function, the x86-64 checks
  (`ShapeExtra.check`, `progExtra`) before and after the pass
  (`Proof/Opt/PromoteX64.lean` proves them kept).

With parameters admitted (M3-d-2): the prologue's loads at the entry's
start, of the parameter candidates' slots, at position `none`, and
none in the pass as run.

By hand: a write sets the candidate's temporary to its value converted
to the candidate's type (`roundExpr`), so an integer temporary holding a
value outside its type's range (`u8` holding 300) gives the temporary
the value a load of the stored byte reads back (44; signed, `i8`
holding 128 gives −128); a write whose value `detE` does not certify
sets no temporary.
-/

namespace VerifiedCC.Compile.Opt.PromoteRwTests

open VerifiedCC.IR VerifiedCC.IR.Cfg VerifiedCC.Compile.SsaTests VerifiedCC.Compile.Opt.PromoteTests
open VerifiedCC.Compile.Opt.PromoteSelTests

/-- An instruction the rewrite adds: a `set` of a temporary of index at
least `N` (`promT`'s; a replaced load sets the load's own temporary,
below `N`). -/
def isAdded (N : Nat) : Inst → Bool
  | .op (.set x _) => N ≤ x.idx
  | _ => false

/-- The rewrite's positions (`rwPosWith`) in step with its code: an
aligned table stays aligned; in each entry of a block, an added `set`
has its predecessor's position (the write's), and the other
instructions, in order, have the input's positions; the terminators'
positions kept. -/
def posOk (f f' : Func) : Bool :=
  let N := Compile.Ssa.modulus f
  (!f.posAligned || f'.posAligned) && f.pos.length == f'.pos.length &&
  (f.pos.zip f'.pos).all fun (e, e') =>
    e.1 == e'.1 && e.2.term == e'.2.term &&
    match f'.block e'.1 with
    | none => e.2 == e'.2
    | some b' =>
      let ps := b'.body.zip e'.2.body
      let prevOk := (List.range ps.length).all fun k =>
        match ps[k]? with
        | some (i, p) => !isAdded N i || (k > 0 && ps[k-1]?.map (·.2) == some p)
        | none => true
      prevOk && (ps.filter (!isAdded N ·.1)).map (·.2) ++ e'.2.body.drop ps.length == e.2.body

/-- The loads before and after the rewrite, whether the pass reports a
change, and the checks on the rewrite's output and on the body the pass
reports (`.changed`): SSA construction's premises (`checkFunc`, distinct
block parameters) and positions in step (`posOk`) of the rewrite; the
checker, distinct parameters, SSA form (`Ssa.check`) and aligned
positions of the reported body. The input's table is aligned. -/
def rwSumm (src fname : String) : Option (Nat × Nat × Bool × Bool) :=
  match middleOf src with
  | .ok g => (g.funcs.find? (·.name.name == fname)).map fun f =>
    let f' := rwFunc f
    let nd (h : Func) : Bool := h.blocks.all fun lb => lb.2.params.Nodup
    let (changed, bodyOk) := match promote.run (promote.prep g) f with
      | .changed h _ => (true, checkFunc h && nd h && Ssa.check h && h.posAligned &&
          loadCount h == loadCount f')
      | .noChange => (false, true)
      | _ => (false, false)
    (loadCount f, loadCount f', changed,
      f.posAligned && !f.pos.isEmpty && checkFunc f' && nd f' && posOk f f' && bodyOk)
  | .error _ => none

/-! ### The replaced loads gone -/

#guard rwSumm inc "inc" == some (2, 0, true, true)
#guard rwSumm loop "loop" == some (6, 1, true, true)
#guard rwSumm deep "deep" == some (10, 2, true, true)
#guard rwSumm copyLoop "copyLoop" == some (6, 1, true, true)
#guard rwSumm tern "tern" == some (2, 1, true, true)
#guard rwSumm sw "sw" == some (2, 1, true, true)
#guard rwSumm bothArms "bothArms" == some (2, 1, true, true)
#guard rwSumm ptrArith "ptrArith" == some (2, 1, true, true)

/-! ### No load replaced: no change -/

#guard rwSumm readFirst "readFirst" == some (2, 2, false, true)
#guard rwSumm fromParam "fromParam" == some (2, 2, false, true)
#guard rwSumm fromCall "fromCall" == some (2, 2, false, true)
#guard rwSumm mixArms "mixArms" == some (3, 3, false, true)

/- A certified write, then an uncertified one: the load after is kept
(the second write clears the `det` bit), and so is the parameter's. -/
def stale := "int stale(int p) { int x = 1; x = p; return x; }"
#guard rwSumm stale "stale" == some (2, 2, false, true)

/-! ### Positions, by hand -/

#guard rwExpand [some ⟨"a.c", 1⟩, some ⟨"a.c", 2⟩] [2, 1] == [some ⟨"a.c", 1⟩, some ⟨"a.c", 1⟩, some ⟨"a.c", 2⟩]
#guard rwExpand [some ⟨"a.c", 1⟩, some ⟨"a.c", 2⟩] [2] == [some ⟨"a.c", 1⟩, some ⟨"a.c", 1⟩, some ⟨"a.c", 2⟩]
#guard rwExpand [some ⟨"a.c", 1⟩] [1, 2] == [some ⟨"a.c", 1⟩]

/-! ### A value outside its type's range -/

/-- A `u8` temporary, claimed determinate. -/
def x8 : Temp u8 := ⟨5⟩
def i8 : Sty := .int .b8 true
def cU : Cand := { slot := 0, idx := 0, ty := u8, decl := ucD }
def CU : Std.HashMap SlotId Cand := candTab [cU]
def DU : Claims := cl [⟨u8, x8⟩]
def stU : St := ⟨1, 0, 0⟩

/-- A typed check of a write of slot 0: a store (`init = false`) or an
initialisation of temporary `x` at type `t`, alignment 1. `reprStr`
would not do: the derived `Repr` omits implicit arguments, the types
among them. -/
def writeIs (init : Bool) (t : Sty) (x : Nat) : Inst → Bool
  | .op (.store (t := t') (.slot 0) (.temp y) 1) => !init && decide (t' = t) && y.idx == x
  | .op (.init (t := t') (.slot 0) (.temp y) 1) => init && decide (t' = t) && y.idx == x
  | _ => false

/-- A typed check of an added assignment: temporary `n` at integer type
`.int w s` set to the conversion of temporary `x` at type `src`. -/
def setConvIs (n : Nat) (w : Bits) (s : Bool) (x : Nat) (src : Sty) : Inst → Bool
  | .op (.set (t := .int w' s') y (.conv (w := w₀) (s := s₀) (.temp z))) =>
    decide (w' = w) && s' == s && y.idx == n && decide (Sty.int w₀ s₀ = src) && z.idx == x
  | _ => false

def ctx0 : Cfg.Ctx := { sym := fun _ => none, slot := fun _ => none }

/-- The rewrite of a write as checked: the write kept, then (with
`added`) the candidate's temporary set to the converted value, whose
evaluation in `ρ` is `v`. -/
def rwIs (is : List Inst) (init : Bool) (t : Sty) (w : Bits) (s : Bool) (ρ : Cfg.Temps) (v : Option C.Val)
    (added : Bool) : Bool :=
  match is, added with
  | [i, j@(.op (.set (t := .int w' s') _ e))], true =>
    writeIs init t 5 i && setConvIs 9 w s 5 t j && decide (w' = w) && s' == s && e.eval ctx0 ρ == v
  | [i], false => writeIs init t 5 i
  | _, _ => false

/-- `x8` holding 300, and 511. -/
def ρU : Cfg.Temps := fun y => if y = ⟨u8, x8⟩ then .int 300 else .undef
def ρU' : Cfg.Temps := fun y => if y = ⟨u8, x8⟩ then .int 511 else .undef

/- The store of `x8` also sets the candidate's temporary (index `9 + 0`)
to `x8` converted to `u8`, which in `ρU` is 44 (and 255 of 511, which a
signed reading would make −1); with `x8` unclaimed, `rwInstP` emits the
store alone. -/
#guard rwIs (rwInstP CU DU 9 stU (.op (.store (.slot 0) (.temp x8) 1))) false u8 .b8 false ρU (some (.int 44)) true
#guard rwIs (rwInstP CU DU 9 stU (.op (.store (.slot 0) (.temp x8) 1))) false u8 .b8 false ρU' (some (.int 255)) true
#guard rwIs (rwInstP CU {} 9 stU (.op (.store (.slot 0) (.temp x8) 1))) false u8 .b8 false ρU none false
/- An initialisation too. -/
#guard rwIs (rwInstP CU DU 9 stU (.op (.init (.slot 0) (.temp x8) 1))) true u8 .b8 false ρU (some (.int 44)) true
/- The checks refuse a wrong operand type or a wrong value. -/
#guard !rwIs (rwInstP CU DU 9 stU (.op (.store (.slot 0) (.temp x8) 1))) false i8 .b8 false ρU (some (.int 44)) true
#guard !rwIs (rwInstP CU DU 9 stU (.op (.store (.slot 0) (.temp x8) 1))) false u8 .b8 false ρU (some (.int 300)) true

/-- The two halves of the round trip, checked separately: the byte a
store of 300 at `u8` writes (`Mem.encode`), and that byte read as an
unsigned integer (`intOfBytes`, `Mem.Decode`'s integer case): 44, the
temporary's value (`Proof.Opt.load_roundTrip` proves the whole). -/
example : C.Mem.encode (chunkOf u8) (.int 300) = some ((C.bytesOfInt 1 300).map .int) := by decide
example : C.intOfBytes false (C.bytesOfInt 1 300) = 44 := by decide
example : C.intOfBytes false (C.bytesOfInt 1 511) = 255 := by decide

/-- Signed: an `i8` temporary holding 128 gives the candidate's
temporary −128. -/
def x8s : Temp i8 := ⟨5⟩
def ρS : Cfg.Temps := fun y => if y = ⟨i8, x8s⟩ then .int 128 else .undef
example : C.intOfBytes true (C.bytesOfInt 1 128) = -128 := by decide
def cS : Cand := { slot := 0, idx := 0, ty := i8, decl := ucD }
def DS : Claims := cl [⟨i8, x8s⟩]
#guard rwIs (rwInstP (candTab [cS]) DS 9 stU (.op (.store (.slot 0) (.temp x8s) 1))) false i8 .b8 true ρS
  (some (.int (-128))) true

/-! ### Slots, and the x86-64 checks on a unit -/

/-- A pointer candidate: a write of `.slot 1`'s address to it keeps the
write (slots 0 and 1) and adds a `set` naming slot 1 alone; a replaced
pointer load's `set` names no slot. -/
def cP : Cand := { slot := 0, idx := 0, ty := .ptr, decl := ucD }
def xP : Temp .ptr := ⟨5⟩
def slotsOf (is : List Inst) : List (List SlotId) := is.map Backend.X64.Select.instSlots
#guard slotsOf (rwInstP (candTab [cP]) {} 9 stU (.op (.store (.slot 0) (.slot 1) 8))) == [[0, 1], [1]]
#guard slotsOf (rwInstP (candTab [cP]) {} 9 stU (.op (.init (.slot 0) (.slot 1) 8))) == [[0, 1], [1]]
#guard slotsOf (rwInstP (candTab [cP]) {} 9 ⟨1, 1, 1⟩ (.op (.load xP (.slot 0) 8 .plain))) == [[]]

/-- A unit of a function the pass changes (`inc`) and one it leaves
(`fromCall`, whose call stays): for each function, whether the pass
reports a change, and whether the output differs from the input
exactly then (compared by `reprStr`; `Func` has no `BEq`), and the x86-64 checks
(`ShapeExtra.check`, `progExtra`) on the input and on the output. -/
def incCall := "int g(void); int inc(void) { int x = 1; x += 2; return x; } " ++
  "int fromCall(void) { int x = g(); return x + x; }"
def unitSumm (src : String) : Option (List (String × Bool × Bool) × Bool) :=
  match middleOf src with
  | .ok g =>
    let g' := promote.unit g
    let same (f f' : Func) : Bool := reprStr f == reprStr f'
    let ch (f : Func) : Bool := match promote.run (promote.prep g) f with | .changed .. => true | _ => false
    some ((g.funcs.zip g'.funcs).map (fun (f, f') => (f.name.name, ch f, ch f != same f f')),
      Backend.X64.Select.ShapeExtra.check g && progExtra g &&
        Backend.X64.Select.ShapeExtra.check g' && progExtra g')
  | .error _ => none
#guard unitSumm incCall == some ([("inc", true, true), ("fromCall", false, true)], true)

/-! ### The prologue (M3-d-2, parameters admitted)

With parameters admitted (`selection f true`), the entry block starts
with one load per parameter candidate, in candidate order: a plain load
of its slot at its type, at the slot's declared alignment, into its
temporary (`promT`, index `N` plus the candidate's index), and the
replaced loads' `set`s read only those temporaries. The entry's position
row is kept, with one `none` per prologue load first and the rest the
input's positions; no other block has a prologue load, and the pass as
run (`rwFunc`, parameters not admitted until M3-d-3) has none in any
block. `pinc`'s two loads of `p` are replaced by the prologue's one;
`pl`'s three of two parameters by two; `ps` reads its parameter in a
successor block. -/

/-- A load into a temporary of index at least `N`: its slot, type,
alignment, kind and the index less `N`. -/
def proLoad (N : Nat) : Inst → Option (SlotId × Sty × Nat × Bool × Nat)
  | .op (.load (t := t) x (.slot s) a k) => if N ≤ x.idx then some (s, t, a, k == .plain, x.idx - N) else none
  | _ => none

/-- The temporaries of index at least `N` that a `set` reads. -/
def setReads (N : Nat) : Inst → List Nat
  | .op (.set _ (.temp y)) => if N ≤ y.idx then [y.idx - N] else []
  | _ => []

/-- For the rewrite with parameters admitted: the loads before and
after; the entry block's leading prologue loads; whether any other
block has such a load; whether every temporary of index at least `N`
that a `set` reads is a prologue load's (in the entry) or another added
`set`'s; whether the entry has a position row in the input and in the
output, the output's starting with one `none` per prologue load, then the
input's positions (as a set) and terminator position; the checker,
distinct block parameters and SSA form after SSA construction; and
whether the pass's own rewrite has no such load in any block. -/
def proSumm (src fname : String) :
    Option (Nat × Nat × List (SlotId × Sty × Nat × Bool × Nat) × Bool × Bool × Bool × Bool × Bool) :=
  match middleOf src with
  | .ok g => (g.funcs.find? (·.name.name == fname)).map fun f =>
    let N := Compile.Ssa.modulus f
    let f' := rwFuncWith f (selection f true)
    let lead (b : Block) := (b.body.takeWhile fun i => (proLoad N i).isSome).filterMap (proLoad N)
    let pro := match f'.block f'.entry with | some b => lead b | none => []
    let others := f'.blocks.any fun lb => lb.1 != f'.entry && lb.2.body.any fun i => (proLoad N i).isSome
    let defs : List Nat := pro.map (·.2.2.2.2) ++ f'.blocks.flatMap fun lb => lb.2.body.filterMap fun
      | .op (.set x _) => if N ≤ x.idx then some (x.idx - N) else none
      | _ => none
    let readsOk := f'.blocks.all fun lb => lb.2.body.all fun i => (setReads N i).all (defs.contains ·)
    let k := pro.length
    let posOk := match f.pos.find f.entry, f'.pos.find f'.entry with
      | some r, some r' => f'.posAligned && r'.body.take k == List.replicate k none &&
          (r'.body.drop k).eraseDups == r.body.eraseDups && r'.term == r.term
      | _, _ => false
    let nd (h : Func) : Bool := h.blocks.all fun lb => lb.2.params.Nodup
    let none' := (rwFunc f).blocks.all fun lb => lb.2.body.all fun i => (proLoad N i).isNone
    (loadCount f, loadCount f', pro, others, readsOk, posOk,
      checkFunc f' && nd f' && Ssa.check (Compile.Ssa.func f'), none')
  | .error _ => none

#guard proSumm pinc "pinc" == some (2, 1, [(0, .cint, 4, true, 0)], false, true, true, true, true)
#guard proSumm "long pl(char c, long l) { return c + l + c; }" "pl" ==
  some (3, 2, [(0, .int .b8 true, 1, true, 0), (1, .int .b64 true, 8, true, 1)], false, true, true, true, true)
#guard proSumm "int ps(int c, int p) { if (c) return p; return 0; }" "ps" ==
  some (2, 2, [(0, .cint, 4, true, 0), (1, .cint, 4, true, 1)], false, true, true, true, true)

/- A local candidate (slot 0, index 0) before a parameter candidate
(slot 1, index 1, declared at alignment 8, accessed at 4): the prologue
loads slot 1 at alignment 8 into the temporary of index `N + 1`. -/
def d8 : SlotDecl := { decl (qt intTy) with id := 1, align := 8 }
def locParF : Func :=
  let f := fn [decl (qt intTy), d8]
    [(0, { params := [], body := [.alloc [0], .op (.store (.slot 0) one 4), .op plainLoad,
             .op (.load yi (.slot 1) 4 .plain)], term := ret1 })]
  { f with params := [(1, .cint)], sig := { f.sig with params := [.cint] } }
def locParSel : Sel := select locParF true
#guard locParSel.cands.map (fun c => (c.slot, c.idx, c.par)) == [(0, 0, false), (1, 1, true)] &&
  selOk locParF locParSel true
#guard match (rwFuncWith locParF locParSel).block 0 with
  | some b => b.body.filterMap (proLoad (Compile.Ssa.modulus locParF)) == [(1, .cint, 8, true, 1)] &&
      b.body.any (fun i => setReads (Compile.Ssa.modulus locParF) i == [1])
  | none => false

end VerifiedCC.Compile.Opt.PromoteRwTests
