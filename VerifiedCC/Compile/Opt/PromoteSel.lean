/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Compile.Opt.Promote
import VerifiedCC.IR.Cfg.Live
import VerifiedCC.Compile.Opt.Refs

/-!
# Slot promotion's selection: which loads read a temporary (M3-c-1)

docs/design/OPT.md, section 3.3 (M3). Slot promotion keeps a slot's
stores and replaces only loads (ruling R1a): each store or
initialisation `*s := v` of a promoted slot `s` whose value `v` the
claims certify determinate (`detE`) is followed by `T_s := round(v)`
(`Compile/Opt/PromoteRw.lean`, `roundExpr`), and a load of `s` that is
**replaceable** becomes
`x := T_s` (`T_s` the slot's value, which M3-c-2 represents in SSA
form of the non-floating temporaries, `Cfg.SsaIntF`, its definitions and joins kept as `keepsSsa` asks). The memory is
then the source's at every step, given the slot's privacy and that each
replaced load passes its checks with no memory effect (M3-c-2's). This module chooses the promoted slots (the
candidates), the replaceable loads, and a set of temporaries claimed
determinate. Each traversal handles every candidate at once: one walk
collects the occurrences, and the flow transfer visits each block once
per round for all candidates (the search iterates rounds; the check
walks each block once); `selOk` re-checks the choice, so the
search needs no proof (`Proof/Opt/PromoteSel.lean` states what a choice
that passes guarantees). M3-c-2's rewrite (`Compile/Opt/PromoteRw.lean`,
the pass `promote`, the schedule's first) uses it.

**Candidates** (`candOk`, `instOkC`, `termOkC`): a static, non-dynamic
slot of a writable, non-volatile, non-atomic integer or
pointer type (`promotableType`), not a parameter's unless parameters are
admitted (`pm`, M3-d: an integer parameter at its binding's type,
`parOk`, whose binding the analysis takes as a write of a determinate
value made before the entry, `entrySt`), every `Expr.slot` occurrence of which
is the address of a `plain` or `char` load, a store or an
initialisation at one scalar type `ty` of its full size (`accessTy`), at
a positive alignment dividing the slot's, whose stored value does not
mention it, as `promotable` (M3-b) asks, but checked of all the
candidates in one walk: each instruction's slot occurrences
(`instrSlots`) are looked up in the candidates' table, which names each
slot once (`candsTabOk`). Mixed load kinds and reads before a store do
not refuse a candidate: each load is decided by the state reaching it,
and one that may come before a write on some path stays a memory load
(memory is exact).

**Replaceable loads.** A forward must-analysis over the candidates at
once (`St`, one bit per candidate in each of three masks): `live`, the
slot has a live instance on every path; `set`, a store or
initialisation was made into it since its `alloc` on every path; `det`,
on every path the latest such write's value is determinate
(`detE`). `alloc` sets `live` and clears the others, `free` clears all
three, a write sets `set` to `live` and `det` to `live` and the value's
determinacy. A load of candidate `s` at type `ty` is replaceable where
`set` and `det` hold of `s`: the bytes it reads are then those a write
of a determinate value put there, which read back as that value
converted to the candidate's access type `ty` with no memory effect (`Mem.Decode.int`,
`ptrWhole`; no pick), so `x := T_s` gives the source's result. That
read-back is M3-c-2's round-trip lemma (`Proof/Opt/PromoteRound.lean`),
whose premises are the bytes matching the value's encoding, the load
succeeding (its own checks) and an unambiguous access pointer; the
slot's privacy is what keeps the bytes from the write to the load. A
value outside its type's range
(`.int 300` stored at one unsigned byte reads back as `44`) needs no
typing premise: the temporary is set to the value converted to the
access type `ty` (`roundExpr`), which is what the load reads.

**Determinacy** (`detE`, `defOk`, `edgeDetOk`, `claimsOk`). Every
operator of `Expr.eval` needs determinate operands (integers, or
floating values for the floating ones), so an expression that is not a
bare temporary is determinate wherever it evaluates; `.temp x` is
determinate where `x` is claimed determinate (`D`). A claim is justified
by `x`'s definition: `x := e` with `e` determinate; a pointer
instruction (`ptrAdd`, `ptrCmp`, `ptrDiff`, `ptrToInt`, `intToPtr`,
`ptrTruth`, `ptrAddDyn`, `ptrDiffDyn`, `alloca`), each of which gives a
pointer or an integer or no step; a replaceable load of a candidate; a
block parameter whose argument on every edge into its block is
determinate. Every other definition (a memory load, a call's result, a
`va_arg`, an atomic or volatile access, a floating result of `.farith`
or `.fconv`) refutes a
claim. A claim is of a temporary by type and index (`tkey`; `Cfg.Temps`
tells two temporaries of one index apart), of non-floating type, with a
definition site in a block, and not the temp entry parameter
(`claimsOk`): a temporary with no definition holds `.undef`, `Cfg.SsaIntF`
asks nothing of floating ones, and `Act.start` assigns the entry
parameter from the caller. The claims may be circular (a loop's
`x := T_s; *s := x`). M3-c-2's induction over the execution keeps
"every claimed temporary whose definition site is in scope at the
point is determinate" (`Proof/Opt/PromoteInv.lean`, `ClaimsAt`; a
temporary assigned on one arm may be out of scope at the join); a
claimed temporary read at a reachable point has its one definition
site in scope, dominating the read (`Cfg.SsaIntF`, for its non-floating
type), so every certified read sees a value an earlier step
established.
-/

namespace VerifiedCC.Compile.Opt

open VerifiedCC.IR VerifiedCC.IR.Cfg

/-! ### Slot occurrences -/

/-- The slots an expression's `Expr.slot` occurrences name, with
repetitions. -/
def slotsOf : {t : Sty} → Expr t → List SlotId
  | _, .temp _ | _, .const _ | _, .sym _ | _, .null | _, .fconst _ => []
  | _, .slot s => [s]
  | _, .bin _ a b => slotsOf a ++ slotsOf b
  | _, .shift _ a n => slotsOf a ++ slotsOf n
  | _, .un _ a | _, .lnot a | _, .conv a | _, .fneg a | _, .ftruth a | _, .itof a | _, .ftoi a => slotsOf a
  | _, .cmp _ a b | _, .fcmp _ a b => slotsOf a ++ slotsOf b

def argsSlots (args : List AExpr) : List SlotId := args.flatMap fun a => slotsOf a.2

def calleeSlots : Callee → List SlotId
  | .direct _ => []
  | .indirect p => slotsOf p

/-- The slots of an instruction's operands, as `instrCount` counts them. -/
def instrSlots : Instr → List SlotId
  | .set _ e => slotsOf e
  | .load _ p _ _ => slotsOf p
  | .store p v _ => slotsOf p ++ slotsOf v
  | .init p v _ => slotsOf p ++ slotsOf v
  | .ptrAdd _ p n _ _ => slotsOf p ++ slotsOf n
  | .ptrCmp _ _ p q => slotsOf p ++ slotsOf q
  | .ptrDiff _ p q _ => slotsOf p ++ slotsOf q
  | .ptrToInt _ p => slotsOf p
  | .intToPtr _ e => slotsOf e
  | .ptrTruth _ p => slotsOf p
  | .copy d p _ _ => slotsOf d ++ slotsOf p
  | .vaCopy d p => slotsOf d ++ slotsOf p
  | .call _ f _ args => calleeSlots f ++ argsSlots args
  | .farith _ _ a b => slotsOf a ++ slotsOf b
  | .fconv _ a => slotsOf a
  | .vload _ p _ _ => slotsOf p
  | .vstore p v _ => slotsOf p ++ slotsOf v
  | .ptrAddDyn _ p n _ st => slotsOf p ++ slotsOf n ++ slotsOf st
  | .ptrDiffDyn _ p q st => slotsOf p ++ slotsOf q ++ slotsOf st
  | .aload _ p _ _ _ => slotsOf p
  | .astore p v _ _ => slotsOf p ++ slotsOf v
  | .armw _ _ p v _ _ _ => slotsOf p ++ slotsOf v
  | .afence _ | .asfence _ => []
  | .vaStart p => slotsOf p
  | .vaEnd p => slotsOf p
  | .vaArg _ p _ => slotsOf p
  | .bfload _ p _ _ => slotsOf p
  | .bfstore p v _ _ _ => slotsOf p ++ slotsOf v

def instSlots : Inst → List SlotId
  | .op i => instrSlots i
  | .alloc _ | .free _ => []
  | .dynAlloc _ n dims => slotsOf n ++ dims.flatMap slotsOf
  | .alloca _ n => slotsOf n
  | .callMem _ f _ _ _ args => calleeSlots f ++ argsSlots args
  | .endFull => []

def termSlots : Term → List SlotId
  | .jump e => argsSlots e.args
  | .branch c t f => slotsOf c ++ argsSlots t.args ++ argsSlots f.args
  | .ret v _ => (v.map fun a => slotsOf a.2).getD []
  | .trap => []

/-- An access of a slot (`access`), with its slot, type, alignment and the
slots its stored value names. -/
def accessOf : Instr → Option (SlotId × Sty × Nat × List SlotId)
  | .load (t := t) _ (.slot s) al k => if k = .plain ∨ k = .char then some (s, t, al, []) else none
  | .store (t := t) (.slot s) v al => some (s, t, al, slotsOf v)
  | .init (t := t) (.slot s) v al => some (s, t, al, slotsOf v)
  | _ => none

/-! ### Candidates -/

/-- A candidate: its slot, its bit's index, its access type, its
declaration, and whether it is a parameter's slot (M3-d, `parOk`). -/
structure Cand where
  slot : SlotId
  idx : Nat
  ty : Sty
  decl : SlotDecl
  par : Bool := false
  deriving Repr

/-- The candidates' table, by slot (the first entry winning for a slot
listed twice, which `candsTabOk` refuses). -/
def candTab (cs : List Cand) : Std.HashMap SlotId Cand :=
  cs.foldr (fun c m => m.insert c.slot c) {}

/-- The declarations by identifier, the first winning (`Func.slotDecl`). -/
def declTab (f : Func) : Std.HashMap SlotId SlotDecl :=
  f.slots.foldr (fun d m => m.insert d.id d) {}

/-- The slots an `alloc` or a `free` of `f`'s blocks names. -/
def allocFreeSlots (f : Func) : List SlotId :=
  f.blocks.flatMap fun lb => lb.2.body.flatMap fun
    | .alloc ss | .free ss => ss
    | _ => []

/-- The same as a set, built once per search or check (`parOk`). -/
def allocFreeSet (f : Func) : Std.HashSet SlotId := Std.HashSet.ofList (allocFreeSlots f)

/-- No edge of `f` targets its entry block (lowering gives the entry no
predecessor), computed once per search or check (`parOk`). -/
def entryFree (f : Func) : Bool := !f.blocks.any fun lb => lb.2.term.edges.any (·.target == f.entry)

/-- The slots of `f` that some instruction or terminator of `f`
references (`funcRefs`'s slot keys of `f`'s name), built once per search
or check (`parOk`). -/
def refSlotSet (f : Func) : Std.HashSet SlotId :=
  Std.HashSet.ofList ((Proof.Opt.funcRefs f).filterMap fun
    | .slot fn s => if fn = f.name then some s else none
    | _ => none)

/-- **A parameter's slot as a candidate** (M3-d; docs/design/OPT.md,
section 3.3, *M3*, the ruling of 2026-12-25): the first entry of `f`'s
parameters (`Func.params`) that names the slot binds it at the
candidate's access type, which is an IR integer type (no pointer, no
floating type), so that the binding's chunk (`chunkOf`) is every access's
(every candidate's accesses are at its access type), and no `alloc` or
`free` of `f` names it (`af`, `allocFreeSet`), and no edge of `f`
targets its entry block (`ef`, `entryFree`), so that the prologue the
rewrite puts first in the entry block runs once, at the activation's
start, and the entry's state is the selection's seed; and some
instruction or terminator of `f` references the slot (`rs`,
`refSlotSet`: a `funcRefs` key of it), so that the prologue's load adds
no reference (the pass's contract: each of the output's references is
one of the input's). Which references may survive is the occurrence
rule's, below. The first entry is the
binding only with no slot bound twice (`Cfg.FuncOk`'s `paramsNodup`,
which the pass's premises give). A C `_Bool` lowers to the IR type
`.int .b8 false`, decoded as any integer; the C intake refuses
definitions with `_Bool` parameters. The slot's privacy is `candOk`'s
and the occurrence rule's, as for a local: a parameter whose slot has a
surviving IR occurrence other than a candidate's load, store or
initialisation (its address passed out, stored or compared) is no
candidate (`instOkC`, `termOkC`); that later loads see the bytes the
binding left also uses M3-c's startup, ownership and privacy
invariant. -/
def parOk (f : Func) (af : Std.HashSet SlotId) (ef : Bool) (rs : Std.HashSet SlotId) (c : Cand) : Bool :=
  (f.params.lookup c.slot == some c.ty) && (match c.ty with | .int _ _ => true | _ => false) &&
    !af.contains c.slot && ef && rs.contains c.slot

/-- A candidate's own facts: its declaration is `f`'s, and its slot and
type are of the kinds promotion keeps; a parameter's slot only with
parameters admitted (`pm`) and `parOk`, any other slot not a
parameter's. -/
def candOk (pm : Bool) (f : Func) (dt : Std.HashMap SlotId SlotDecl) (dyn par af : Std.HashSet SlotId) (ef : Bool)
    (rs : Std.HashSet SlotId) (c : Cand) : Bool :=
  dt[c.slot]?.isEqSome c.decl && !dyn.contains c.slot &&
    (if c.par then pm && parOk f af ef rs c else !par.contains c.slot) &&
    promotableType c.decl.type && accessTy c.decl c.ty

/-- The candidates' indices are their positions, from `n`. -/
def idxOk : Nat → List Cand → Bool
  | _, [] => true
  | n, c :: cs => c.idx == n && idxOk (n + 1) cs

/-- The slot occurrences of an instruction against the candidates: an
access of a candidate is at its type and a positive alignment dividing
its declaration's, and no other occurrence names a candidate. -/
def instOkC (C : Std.HashMap SlotId Cand) : Inst → Bool
  | .op i =>
    match accessOf i with
    | some (s, t, al, rest) =>
      (match C[s]? with
        | none => true
        | some c => c.ty == t && al != 0 && c.decl.align % al == 0) &&
        rest.all fun m => !C.contains m
    | none => (instrSlots i).all fun m => !C.contains m
  | i => (instSlots i).all fun m => !C.contains m

def termOkC (C : Std.HashMap SlotId Cand) (t : Term) : Bool := (termSlots t).all fun m => !C.contains m

/-! ### The states -/

/-- The analysis's state: bit `i` of each mask for candidate `i`. -/
structure St where
  live : Nat
  set : Nat
  det : Nat
  deriving DecidableEq, Repr

def bitOn (n j : Nat) : Nat := n ||| (1 <<< j)
def bitOff (n j : Nat) : Nat := if n.testBit j then n ^^^ (1 <<< j) else n
def bitTo (n j : Nat) (b : Bool) : Nat := if b then bitOn n j else bitOff n j

def St.meet (a b : St) : St := ⟨a.live &&& b.live, a.set &&& b.set, a.det &&& b.det⟩
/-- `a` says at least what `b` does. -/
def St.imp (a b : St) : Bool := (b.live &&& a.live) == b.live && (b.set &&& a.set) == b.set && (b.det &&& a.det) == b.det
def St.zero : St := ⟨0, 0, 0⟩

/-- The certificate's state at the entry: a parameter candidate's bits
all set (live, set and determinate: the binding's value, which the
prologue reads, M3-d), every other candidate's clear. -/
def entrySt (cs : List Cand) : St :=
  cs.foldl (fun st c => if c.par then ⟨bitOn st.live c.idx, bitOn st.set c.idx, bitOn st.det c.idx⟩ else st)
    St.zero

/-! ### Determinacy -/

deriving instance Hashable for VerifiedCC.C.FFmt, Bits, Sty

/-- A temporary's key: its type and index (`Cfg.Temps` tells two
temporaries of one index apart by type). -/
def tkey (x : ATemp) : Sty × Nat := (x.1, x.2.idx)

/-- The determinacy claims, by temporary. -/
abbrev Claims := Std.HashSet (Sty × Nat)

def claimed (D : Claims) (x : ATemp) : Bool := D.contains (tkey x)

/-- An expression determinate wherever it evaluates, given the claims. -/
def detE (D : Claims) : {t : Sty} → Expr t → Bool
  | t, .temp x => claimed D ⟨t, x⟩
  | _, _ => true

/-- A write of candidate `c` in the state `st`. -/
def St.write (st : St) (c : Cand) (d : Bool) : St :=
  let l := st.live.testBit c.idx
  { st with set := bitTo st.set c.idx l, det := bitTo st.det c.idx (l && d) }

/-- An `alloc` of slot `s`. -/
def allocF (C : Std.HashMap SlotId Cand) (st : St) (s : SlotId) : St :=
  match C[s]? with
  | some c => ⟨bitOn st.live c.idx, bitOff st.set c.idx, bitOff st.det c.idx⟩
  | none => st

/-- A `free` of slot `s`. -/
def freeF (C : Std.HashMap SlotId Cand) (st : St) (s : SlotId) : St :=
  match C[s]? with
  | some c => ⟨bitOff st.live c.idx, bitOff st.set c.idx, bitOff st.det c.idx⟩
  | none => st

/-- A write of slot `s`, of a value determinate if `d`. -/
def writeF (C : Std.HashMap SlotId Cand) (st : St) (s : SlotId) (d : Bool) : St :=
  match C[s]? with
  | some c => st.write c d
  | none => st

/-- The state after an instruction. -/
def stepC (C : Std.HashMap SlotId Cand) (D : Claims) (st : St) : Inst → St
  | .alloc ss => ss.foldl (allocF C) st
  | .free ss => ss.foldl (freeF C) st
  | .op (.store (.slot s) v _) => writeF C st s (detE D v)
  | .op (.init (.slot s) v _) => writeF C st s (detE D v)
  | _ => st

/-- A load of candidate `s` is replaceable in the state `st`. -/
def replaceable (C : Std.HashMap SlotId Cand) (st : St) (s : SlotId) : Bool :=
  match C[s]? with
  | some c => st.set.testBit c.idx && st.det.testBit c.idx
  | none => false

/-- Every claim an instruction's definition makes is justified, in the
state before it. -/
def defOk (C : Std.HashMap SlotId Cand) (D : Claims) (st : St) : Inst → Bool
  | .op (.set (t := t) x e) => !claimed D ⟨t, x⟩ || detE D e
  | .op (.load (t := t) x (.slot s) _ _) => !claimed D ⟨t, x⟩ || replaceable C st s
  | .op (.ptrAdd ..) | .op (.ptrCmp ..) | .op (.ptrDiff ..) | .op (.ptrToInt ..) | .op (.intToPtr ..)
  | .op (.ptrTruth ..) | .op (.ptrAddDyn ..) | .op (.ptrDiffDyn ..) | .alloca .. => true
  | i => i.defs.all fun x => !claimed D x

/-- A block's body: every claim justified, and the state after it. -/
def bodyC (C : Std.HashMap SlotId Cand) (D : Claims) : St → List Inst → Option St
  | st, [] => some st
  | st, i :: is => if defOk C D st i then bodyC C D (stepC C D st i) is else none

/-- An edge's arguments justify the claims on its target's parameters. -/
def edgeDetOk (ix : Std.HashMap Label Block) (D : Claims) (e : Edge) : Bool :=
  match ix[e.target]? with
  | none => true
  | some b => b.params.length == e.args.length &&
      (b.params.zip e.args).all fun pa => !claimed D pa.1 || detE D pa.2.2

/-- The temporaries with a definition site in a block: a block's
parameter or an instruction's destination (not the temp entry
parameter, `Func.resParam`). -/
def defKeys (f : Func) : Std.HashSet (Sty × Nat) :=
  f.blocks.foldl (fun D lb =>
    let D := lb.2.params.foldl (fun D p => D.insert (tkey p)) D
    lb.2.body.foldl (fun D i => i.defs.foldl (fun D x => D.insert (tkey x)) D) D) {}

/-- Every claim is of a non-floating temporary (`Cfg.SsaIntF` gives its
definition's dominance) with a definition site in a block, and not the
temp entry parameter, which `Act.start` assigns from the caller. -/
def claimsOk (f : Func) (D : Claims) : Bool :=
  let ks := defKeys f
  D.toList.all fun k => !k.1.isFlt && ks.contains k && f.resParam.all fun r => tkey r != k

/-- Every candidate is its slot's entry of the table (no slot twice). -/
def candsTabOk (cs : List Cand) : Bool :=
  let C := candTab cs
  cs.all fun c => (C[c.slot]?.map (·.idx)) == some c.idx

/-! ### The selection and its check -/

/-- A choice: the candidates, the claims, and the blocks' start states. -/
structure Sel where
  cands : List Cand
  claims : Claims
  ins : Std.HashMap Label St

def Sel.st (σ : Sel) (l : Label) : St := σ.ins.getD l .zero

/-- **The check.** Every candidate's facts, no slot twice; the claims'
temporaries (`claimsOk`); every instruction's and
terminator's slot occurrences against them; at the entry the state
`entrySt` (a parameter candidate's bits set, for its binding's value,
any other candidate's clear); every block's body justifies its claims
from its start state and ends in a state giving each successor's; every
edge justifies its target's parameter claims. Parameter candidates are
admitted only with `pm` (M3-d; off in the pass until M3-d-3). -/
def selOk (f : Func) (σ : Sel) (pm : Bool := false) : Bool :=
  let C := candTab σ.cands
  let dyn : Std.HashSet SlotId := Std.HashSet.ofList f.dynIds
  let par : Std.HashSet SlotId := Std.HashSet.ofList (f.params.map (·.1))
  let af := allocFreeSet f
  let ef := entryFree f
  let rs := refSlotSet f
  let ix := f.index
  idxOk 0 σ.cands && σ.cands.all (candOk pm f (declTab f) dyn par af ef rs) && candsTabOk σ.cands && claimsOk f σ.claims &&
    σ.st f.entry == entrySt σ.cands &&
    f.blocks.all fun lb =>
      lb.2.body.all (instOkC C) && termOkC C lb.2.term &&
        (lb.2.term.edges.all (edgeDetOk ix σ.claims)) &&
        match bodyC C σ.claims (σ.st lb.1) lb.2.body with
        | none => false
        | some o => (lb.2.term.edges.map (·.target)).all fun l' => o.imp (σ.st l')

/-! ### The search (no proof: `selOk` checks what it gives) -/

/-- Per slot, from one walk: refused (a non-access occurrence, or two
access types), or the access type seen, if any. -/
def scanUse (m : Std.HashMap SlotId (Option Sty)) (s : SlotId) (t? : Option Sty) : Std.HashMap SlotId (Option Sty) :=
  match m[s]?, t? with
  | none, some t => m.insert s (some t)
  | none, none => m.insert s none
  | some (some t'), some t => if t' == t then m else m.insert s none
  | some _, _ => m.insert s none

/-- One walk: each slot occurrence, an access recording its type (with
alignment checked against the declaration) and any other a refusal. A
slot absent from the result is never accessed. -/
def scan (f : Func) (dt : Std.HashMap SlotId SlotDecl) : Std.HashMap SlotId (Option Sty) :=
  let bad (m : Std.HashMap SlotId (Option Sty)) (ss : List SlotId) := ss.foldl (fun m s => m.insert s none) m
  f.blocks.foldl (fun m lb =>
    let m := lb.2.body.foldl (fun m i =>
      match i with
      | .op ins =>
        match accessOf ins with
        | some (s, t, al, rest) =>
          let ok := match dt[s]? with
            | some d => al != 0 && d.align % al == 0
            | none => false
          bad (scanUse m s (if ok then some t else none)) rest
        | none => bad m (instrSlots ins)
      | i => bad m (instSlots i)) m
    bad m (termSlots lb.2.term)) {}

/-- The candidates the walk leaves: an accessed slot of the right kind,
with one access type of its size, in declaration order; a parameter's
slot only with `pm` and `parOk`. -/
def findCands (f : Func) (pm : Bool := false) : List Cand :=
  let dt := declTab f
  let sc := scan f dt
  let dyn : Std.HashSet SlotId := Std.HashSet.ofList f.dynIds
  let par : Std.HashSet SlotId := Std.HashSet.ofList (f.params.map (·.1))
  let af := allocFreeSet f
  let ef := entryFree f
  let rs := refSlotSet f
  let ok := f.slots.filterMap fun d =>
    match sc[d.id]? with
    | some (some t) =>
      let isPar := par.contains d.id
      if dt[d.id]?.isEqSome d && !dyn.contains d.id &&
          (!isPar || pm && parOk f af ef rs { slot := d.id, idx := 0, ty := t, decl := d, par := true }) &&
          promotableType d.type && accessTy d t then some (d, t, isPar) else none
    | _ => none
  -- One candidate per slot: the first declaration.
  let ok := ok.foldl (fun (acc : List (SlotDecl × Sty × Bool) × Std.HashSet SlotId) dt =>
    if acc.2.contains dt.1.id then acc else (dt :: acc.1, acc.2.insert dt.1.id)) ([], {})
  ok.1.reverse.zipIdx.map fun (dt, i) => { slot := dt.1.id, idx := i, ty := dt.2.1, decl := dt.1, par := dt.2.2 }

/-- All bits of the first `k` candidates. -/
def allBits (k : Nat) : Nat := (1 <<< k) - 1

/-- One round of the flow analysis, given the claims (the states only:
the claims' justification is `claimRound`'s). -/
def flowRoundC (f : Func) (C : Std.HashMap SlotId Cand) (D : Claims) (en top : St) (ins : Std.HashMap Label St) :
    Std.HashMap Label St :=
  f.blocks.foldl (fun acc lb =>
    let o := lb.2.body.foldl (stepC C D) (ins.getD lb.1 top)
    (lb.2.term.edges.map (·.target)).foldl (fun acc l' => acc.insert l' ((acc.getD l' top).meet o)) acc)
    (({} : Std.HashMap Label St).insert f.entry en)

/-- The labels the flow analysis solves for: the entry, every block's,
and every successor's (a successor no block has keeps the state its
edges give it, as a round records it). -/
def flowLabels (f : Func) : List Label :=
  f.entry :: f.blocks.map (·.1) ++ f.blocks.flatMap fun lb => lb.2.term.edges.map (·.target)

/-- The bits of a state, as numbers: a meet is at most each side
(`Nat.and_le_left`), so this falls with the states. -/
def St.size (st : St) : Nat := st.live + st.set + st.det

/-- The measure the flow analysis descends: its labels' states' sizes. -/
def flowMeasure (f : Func) (top : St) (ins : Std.HashMap Label St) : Nat :=
  ((flowLabels f).map fun l => (ins.getD l top).size).sum

/-- One round of the flow analysis, met with the states before it, at
its labels: the states only fall. -/
def flowStepC (f : Func) (C : Std.HashMap SlotId Cand) (D : Claims) (en top : St) (ins : Std.HashMap Label St) :
    Std.HashMap Label St :=
  let r := flowRoundC f C D en top ins
  (flowLabels f).foldl (fun m l => m.insert l ((ins.getD l top).meet (r.getD l top))) {}

/-- The flow analysis's states, iterated until the measure stops
falling (well-founded recursion on `flowMeasure`, PLAN.md, *No fuel and
no iteration caps*). Each state is at most the one before it, so when
the measure does not fall every state is unchanged, and each label's
state says at most what one more round gives it (`selOk` checks the
result whatever it is). -/
def flowSolveC (f : Func) (C : Std.HashMap SlotId Cand) (D : Claims) (en top : St)
    (ins : Std.HashMap Label St) : Std.HashMap Label St :=
  let ins' := flowStepC f C D en top ins
  if flowMeasure f top ins' < flowMeasure f top ins then flowSolveC f C D en top ins' else ins'
termination_by flowMeasure f top ins

/-- The claims an instruction's definition keeps, given the state. -/
def keepClaims (C : Std.HashMap SlotId Cand) (D : Claims) (st : St) (i : Inst) (D' : Claims) : Claims :=
  if defOk C D st i then D' else i.defs.foldl (fun D' x => D'.erase (tkey x)) D'

/-- One round of the claims: drop every claim a definition or an edge does
not justify, in the states `ins`. -/
def claimRound (f : Func) (ix : Std.HashMap Label Block) (C : Std.HashMap SlotId Cand) (D : Claims) (atL : Label → St) : Claims :=
  f.blocks.foldl (fun D' lb =>
    let r := lb.2.body.foldl (fun (acc : St × Claims) i =>
      (stepC C D acc.1 i, keepClaims C D acc.1 i acc.2)) (atL lb.1, D')
    lb.2.term.edges.foldl (fun D' e =>
      match ix[e.target]? with
      | none => D'
      | some b =>
        if b.params.length == e.args.length then
          (b.params.zip e.args).foldl (fun D' pa => if !claimed D pa.1 || detE D pa.2.2 then D' else D'.erase (tkey pa.1)) D'
        else b.params.foldl (fun D' p => D'.erase (tkey p)) D') r.2) D

/-- Claims rounds in fixed states `atL`, until a round drops no claim
(well-founded recursion on the number of claims; a round only drops
claims). -/
def claimFix (f : Func) (ix : Std.HashMap Label Block) (C : Std.HashMap SlotId Cand) (atL : Label → St)
    (D : Claims) : Claims :=
  let D' := claimRound f ix C D atL
  if D'.size < D.size then claimFix f ix C atL D' else D
termination_by D.size

/-- The claims to start from: every temporary `claimsOk` allows. -/
def allTemps (f : Func) : Claims :=
  (defKeys f).fold (fun D k =>
    if !k.1.isFlt && f.resParam.all (fun r => tkey r != k) then D.insert k else D) {}

/-- **The search**: candidates from one walk (none: no search), then
claims from all temporaries down: the flow states solved for the
claims, from the states of the claims before (fewer claims give lower
states, so the iteration starts above them), then claims rounds in
those states until one drops no claim (`claimFix`), until the claims
are stable (well-founded recursion on the number of claims; a round
only drops claims). With candidates, every block's state is in the
result (`flowStepC` records each of `flowLabels`), as `Sel.st` reads it;
with none the map is empty and `Sel.st` reads `.zero` at every label,
which every transfer keeps. -/
def select (f : Func) (pm : Bool := false) : Sel :=
  let cs := findCands f pm
  let C := candTab cs
  let k := cs.length
  let top : St := ⟨allBits k, allBits k, allBits k⟩
  let en := entrySt cs
  let ix := f.index
  let rec go (D : Claims) (ins₀ : Std.HashMap Label St) : Sel :=
    let ins := flowSolveC f C D en top ins₀
    let D' := claimFix f ix C (fun l => ins.getD l top) D
    if D'.size < D.size then go D' ins else { cands := cs, claims := D, ins }
  termination_by D.size
  if cs.isEmpty then { cands := [], claims := {}, ins := {} } else go (allTemps f) {}

/-- Whether the pass's selection makes parameter candidates (M3-d):
`selection`'s default. False until M3-d-3. The invariant, the
structural fields of the pass's contract (`Pass.Correct` but its
refinement) and x86-64's checks (`Proof/Opt/PromoteX64.lean`) are proved
without unfolding it, so they hold for either value; the simulation,
and so the refinement field, takes its value from one transitional lemma
(`Proof/Opt/PromoteMatch.lean`'s `parPm_eq`) until M3-d-2b
(`tests/lean/ParPmTests.lean` checks both). -/
@[irreducible] def parPm : Bool := false

/-- The selection if it passes its check, else no candidate; parameter
candidates only with `pm` (M3-d), by default `parPm`, the pass's. -/
def selection (f : Func) (pm : Bool := parPm) : Sel :=
  let σ := select f pm
  if selOk f σ pm then σ else { cands := [], claims := {}, ins := {} }

end VerifiedCC.Compile.Opt

namespace VerifiedCC.Compile.Opt

open VerifiedCC.IR VerifiedCC.IR.Cfg

/-- The replaceable loads of a choice: each block's label with the
positions in its body of the loads of a candidate that `replaceable`
accepts, in the states the check walks. -/
def Sel.replaced (f : Func) (σ : Sel) : List (Label × List Nat) :=
  let C := candTab σ.cands
  f.blocks.map fun lb =>
    let r := lb.2.body.foldl (fun (acc : St × Nat × List Nat) i =>
      let hit := match i with
        | .op (.load _ (.slot s) _ _) => replaceable C acc.1 s
        | _ => false
      (stepC C σ.claims acc.1 i, acc.2.1 + 1, if hit then acc.2.1 :: acc.2.2 else acc.2.2)) (σ.st lb.1, 0, [])
    (lb.1, r.2.2.reverse)

/-- The promoted slots of `f`, and how many loads read a temporary. -/
def promoSummary (f : Func) : List SlotId × Nat :=
  let σ := selection f
  (σ.cands.map (·.slot), ((σ.replaced f).map (·.2.length)).sum)

end VerifiedCC.Compile.Opt
