/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Emit.OpenRun

/-!
# Where emitted code is

Two parts.

* **Inside a function** (proved): the code `emitFunc` gives a function
  is its entry labels (`entryLabels`: its symbol's label, preceded by
  its alias in a PIC compile when it has external linkage), prologue, the jump to the entry block, then each block
  (its label, its instructions' code, its terminator's code) in the
  order of `f.blocks`, then the trampolines and the end label
  (`emitFunc_eq`, `blocks_fold`). The block found by `Mx.Func.block l`
  (the first with label `l`) starts at `blockOff`, and instruction `k`
  of it at `instrOff` (`emitFunc_instr`, `emitFunc_term`): the code of
  instruction `k` sits at `instrOff … k` and the next one starts right
  after it (`instrOff_succ`).
* **In the linked image** (`Placed`): the placement `E.pl` puts each
  function's code contiguously at `E.pl.entry u fi` (`func`), with body
  positions at the offsets above (`body`); the executable is well formed
  (`ExeGood`); every instruction of our code meets `InstrAt` and lies
  in our code and outside the foreign code (`plain`).
  From `Placed`, the code of instruction `k` of block `l` is placed and
  runnable at `E.pl.body … l k` under any boundary whose innermost call
  in returns to foreign code (`placed_instr`). That the link gives a
  `Placed` placement (from `Link.link`, `Emit.layout`, fork H's
  `labelPlacement`) is owed.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace VerifiedCC.Proof.Emit

open VerifiedCC.IR VerifiedCC.Target VerifiedCC.Target.X64 VerifiedCC.Backend.X64 VerifiedCC.Compile

/-! ## Inside a function -/

/-- Emission's context of function `f` number `fi` with assignment `a`. -/
abbrev sctxOf (o : Opts) (fns : List SymRef) (fi : Nat) (f : Mx.Func) (a : Assignment) : SCtx :=
  SCtx.ofFunc o fns fi f a

/-! ### The code of a block's instructions (`SCtx.bodyFrom`) -/

/-- An instruction other than a volatile access has `SCtx.instr`'s code
at every position. -/
theorem instrAt_of {c : SCtx} {l : IR.Label} {j : Nat} {i : Mx.Instr} (hv : i.isVol = false) :
    c.instrAt l j i = c.instr i := by
  cases i <;> first | rfl | cases hv

@[simp] theorem bodyFrom_nil (c : SCtx) (l : IR.Label) (j : Nat) : c.bodyFrom l j [] = [] := rfl

theorem bodyFrom_cons (c : SCtx) (l : IR.Label) (j : Nat) (i : Mx.Instr) (is : List Mx.Instr) :
    c.bodyFrom l j (i :: is) = c.instrAt l j i ++ c.bodyFrom l (j + 1) is := SCtx.bodyFrom_cons c l j i is

theorem bodyFrom_cons_of {c : SCtx} {l : IR.Label} {j : Nat} {i : Mx.Instr} (is : List Mx.Instr)
    (hv : i.isVol = false) : c.bodyFrom l j (i :: is) = c.instr i ++ c.bodyFrom l (j + 1) is := by
  rw [bodyFrom_cons, instrAt_of hv]

/-- An instruction `Mx.exec` runs to `.ok` is no volatile access (`exec`
is stuck on one). -/
theorem isVol_of_exec {P : List Mx.Unit} {FL : Bridge.FlatLayout} {R : Nat → Bool} {a : Mx.Act} {m : Mx.FMem}
    {i : Mx.Instr} {r : Mx.Regs × Mx.FMem} (h : Mx.exec P FL R a m i = .ok r) : i.isVol = false := by
  cases i <;> first | rfl | simp [Mx.exec] at h

theorem bodyFrom_append (c : SCtx) (l : IR.Label) :
    ∀ (j : Nat) (xs ys : List Mx.Instr), c.bodyFrom l j (xs ++ ys) = c.bodyFrom l j xs ++ c.bodyFrom l (j + xs.length) ys
  | j, [], ys => by simp
  | j, x :: xs, ys => by
    simp only [List.cons_append, bodyFrom_cons, bodyFrom_append c l (j + 1) xs ys, List.append_assoc, List.length_cons]
    congr 3; omega

/-- The code of the instructions from `k` on, numbered from `j + k`. -/
theorem bodyFrom_take_drop (c : SCtx) (l : IR.Label) (j k : Nat) (xs : List Mx.Instr) :
    c.bodyFrom l j xs = c.bodyFrom l j (xs.take k) ++ c.bodyFrom l (j + k) (xs.drop k) := by
  by_cases hk : k ≤ xs.length
  · conv => lhs; rw [← List.take_append_drop k xs]
    rw [bodyFrom_append, List.length_take, Nat.min_eq_left hk]
  · rw [List.take_of_length_le (by omega), List.drop_of_length_le (by omega)]; simp

/-- The code of one block: its label, its instructions, its terminator
(`n` numbers its trampolines). -/
def blockCode (c : SCtx) (n : Nat) (lb : IR.Label × Mx.Block) : Code :=
  [.label (blockLabel c.o c.fi lb.1)] ++ c.bodyFrom lb.1 0 lb.2.body ++ (c.term n lb.2.term).1

/-- The code of the blocks `bl`, the first one's trampolines numbered from `n`. -/
def blocksCode (c : SCtx) : Nat → List (IR.Label × Mx.Block) → Code
  | _, [] => []
  | n, lb :: bl => blockCode c n lb ++ blocksCode c (n + 2) bl

/-- The trampolines of the blocks `bl`. -/
def trampsCode (c : SCtx) : Nat → List (IR.Label × Mx.Block) → Code
  | _, [] => []
  | n, lb :: bl => (c.term n lb.2.term).2 ++ trampsCode c (n + 2) bl

theorem blocks_fold (c : SCtx) : ∀ (bl : List (IR.Label × Mx.Block)) (bs ts : Code) (n : Nat),
    bl.foldl (fun (acc : Code × Code × Nat) (lb : IR.Label × Mx.Block) =>
      (acc.1 ++ [.label (blockLabel c.o c.fi lb.1)] ++ c.bodyFrom lb.1 0 lb.2.body ++ (c.term acc.2.2 lb.2.term).1,
       acc.2.1 ++ (c.term acc.2.2 lb.2.term).2, acc.2.2 + 2)) (bs, ts, n) =
      (bs ++ blocksCode c n bl, ts ++ trampsCode c n bl, n + 2 * bl.length)
  | [], bs, ts, n => by simp [blocksCode, trampsCode]
  | lb :: bl, bs, ts, n => by
    rw [List.foldl_cons]
    rw [blocks_fold c bl]
    simp only [blocksCode, trampsCode, blockCode, List.append_assoc, List.length_cons]
    refine Prod.ext rfl (Prod.ext rfl ?_)
    simp only; omega

/-- **The code of a function.** -/
theorem emitFunc_eq (o : Opts) (fns : List SymRef) (fi : Nat) (f : Mx.Func) (a : Assignment) :
    emitFunc o fns fi f a = entryLabels o fi f ++ prologue (sctxOf o fns fi f a).toFCtx f.params f.pflt ++
      jumpTo (blockLabel o fi f.entry) ++ blocksCode (sctxOf o fns fi f a) 0 f.blocks ++
      trampsCode (sctxOf o fns fi f a) 0 f.blocks ++ [.label (endLabel o fi)] := by
  unfold emitFunc entryLabels
  have := blocks_fold (sctxOf o fns fi f a) f.blocks [] [] 0
  simp only [List.nil_append] at this
  simp only [sctxOf, SCtx.ofFunc] at this ⊢
  rw [this]
  simp only [List.append_assoc]

theorem blocksCode_append (c : SCtx) : ∀ (n : Nat) (xs ys : List (IR.Label × Mx.Block)),
    blocksCode c n (xs ++ ys) = blocksCode c n xs ++ blocksCode c (n + 2 * xs.length) ys
  | n, [], ys => by simp [blocksCode]
  | n, x :: xs, ys => by
    simp only [List.cons_append, blocksCode, List.append_assoc, List.length_cons]
    rw [blocksCode_append c (n + 2) xs ys]
    congr 3; omega

/-- The prefix of the function's code before the blocks. -/
def headCode (o : Opts) (fns : List SymRef) (fi : Nat) (f : Mx.Func) (a : Assignment) : Code :=
  entryLabels o fi f ++ prologue (sctxOf o fns fi f a).toFCtx f.params f.pflt ++ jumpTo (blockLabel o fi f.entry)

/-- The blocks before the first one labelled `l`. -/
def blocksBefore (l : IR.Label) : List (IR.Label × Mx.Block) → List (IR.Label × Mx.Block)
  | [] => []
  | lb :: bl => if lb.1 == l then [] else lb :: blocksBefore l bl

theorem blocks_split (l : IR.Label) : ∀ (bl : List (IR.Label × Mx.Block)) (b : Mx.Block),
    (bl.find? (·.1 == l)).map (·.2) = some b →
    ∃ post, bl = blocksBefore l bl ++ (l, b) :: post
  | [], b, h => by simp at h
  | lb :: bl, b, h => by
    obtain ⟨l', b'⟩ := lb
    by_cases hl : l' = l
    · subst hl
      simp only [List.find?_cons, beq_self_eq_true, Option.map_some, Option.some.injEq] at h
      subst h
      exact ⟨bl, by simp [blocksBefore]⟩
    · have hl' : (l' == l) = false := by simp [hl]
      simp only [List.find?_cons, hl'] at h
      obtain ⟨post, hp⟩ := blocks_split l bl b h
      exact ⟨post, by simp only [blocksBefore, hl', Bool.false_eq_true, ite_false, List.cons_append]; rw [← hp]⟩

/-- The offset (in directives) of the code of instruction `k` of block
`l`, from the start of the function's code (its first entry label). -/
def instrOff (o : Opts) (fns : List SymRef) (fi : Nat) (f : Mx.Func) (a : Assignment) (l : IR.Label) (b : Mx.Block) (k : Nat) : Nat :=
  (headCode o fns fi f a).length + (blocksCode (sctxOf o fns fi f a) 0 (blocksBefore l f.blocks)).length + 1 +
    ((sctxOf o fns fi f a).bodyFrom l 0 (b.body.take k)).length

theorem instrOff_succ (o : Opts) (fns : List SymRef) (fi : Nat) (f : Mx.Func) (a : Assignment) (l : IR.Label) (b : Mx.Block)
    {k : Nat} {i : Mx.Instr} (hi : b.body[k]? = some i) :
    instrOff o fns fi f a l b (k + 1) = instrOff o fns fi f a l b k + ((sctxOf o fns fi f a).instrAt l k i).length := by
  unfold instrOff
  have hk : k < b.body.length := (List.getElem?_eq_some_iff.1 hi).1
  rw [List.take_add_one, hi, Option.toList_some, bodyFrom_append, List.length_take, Nat.min_eq_left (by omega)]
  simp [bodyFrom_cons]
  omega

/-- **The code from instruction `k` of block `l` on**: the instructions
`k, k+1, …`, then the terminator. -/
theorem emitFunc_from (o : Opts) (fns : List SymRef) (fi : Nat) (f : Mx.Func) (a : Assignment) {l : IR.Label} {b : Mx.Block}
    (hb : f.block l = some b) (k : Nat) :
    ∃ post, emitFunc o fns fi f a = (emitFunc o fns fi f a).take (instrOff o fns fi f a l b k) ++
      ((sctxOf o fns fi f a).bodyFrom l k (b.body.drop k) ++
        ((sctxOf o fns fi f a).term (2 * (blocksBefore l f.blocks).length) b.term).1 ++ post) ∧
      ((emitFunc o fns fi f a).take (instrOff o fns fi f a l b k)).length = instrOff o fns fi f a l b k := by
  obtain ⟨rest, hp⟩ := blocks_split l f.blocks b hb
  have hcode : emitFunc o fns fi f a =
      (headCode o fns fi f a ++ blocksCode (sctxOf o fns fi f a) 0 (blocksBefore l f.blocks) ++ [Kraken.Directive.label (blockLabel o fi l)] ++
        (sctxOf o fns fi f a).bodyFrom l 0 (b.body.take k)) ++
      ((sctxOf o fns fi f a).bodyFrom l k (b.body.drop k) ++ ((sctxOf o fns fi f a).term (2 * (blocksBefore l f.blocks).length) b.term).1 ++
        (blocksCode (sctxOf o fns fi f a) (2 * (blocksBefore l f.blocks).length + 2) rest ++ trampsCode (sctxOf o fns fi f a) 0 f.blocks ++
          [.label (endLabel o fi)])) := by
    rw [emitFunc_eq]
    conv => lhs; rw [hp]
    rw [blocksCode_append]
    simp only [blocksCode, blockCode, headCode, List.append_assoc, Nat.zero_add]
    rw [← hp]
    rw [bodyFrom_take_drop _ l 0 k b.body, Nat.zero_add]
    simp only [List.append_assoc]
    rfl
  have hlen : (headCode o fns fi f a ++ blocksCode (sctxOf o fns fi f a) 0 (blocksBefore l f.blocks) ++ [Kraken.Directive.label (blockLabel o fi l)] ++
      (sctxOf o fns fi f a).bodyFrom l 0 (b.body.take k)).length = instrOff o fns fi f a l b k := by
    simp [instrOff]; omega
  refine ⟨blocksCode (sctxOf o fns fi f a) (2 * (blocksBefore l f.blocks).length + 2) rest ++ trampsCode (sctxOf o fns fi f a) 0 f.blocks ++
    [.label (endLabel o fi)], ?_, ?_⟩
  · conv => lhs; rw [hcode]
    rw [hcode, ← hlen, List.take_left]
  · rw [List.length_take]
    have : instrOff o fns fi f a l b k ≤ (emitFunc o fns fi f a).length := by
      rw [hcode, ← hlen]; simp
    omega

/-! ## In the linked image -/

/-- The emission context of the function `f`, number `fi` of unit `u`,
under the context's assignment. -/
def ectxOf (E : ECtx) (u fi : Nat) (f : Mx.Func) : SCtx := sctxOf (E.opts u) (E.fns u) fi f (E.al f)

/-- The code of a call before its result's store (`callRet`): the
stack arguments and the INTEGER argument moves, for an indirect call the
target into `r10`, the SSE argument moves, then `%al` (`alSet`) and the
`call`, in that order. For a volatile load (`vload`) at position `j` of
block `l`, its address, its label (`volLabel`) and its access, after
which its code is a call's `callRet` (`instrAt_vload`): the zero
extension of `rax` from the load's width (`zext`, nothing at 64 bits),
then the store of `rax` into the destination's home. Empty for other
instructions. -/
def callPre (c : SCtx) (l : IR.Label) (j : Nat) : Mx.Instr → Code
  | .call f args _ =>
      stackArgs c.toFCtx args ++ argMoves c.toFCtx args ++ sseMoves c.toFCtx args ++
        [alSet (sseArgs args).length, i64 (w := .W64) (.call (relTo (callLabel c.o c.fns f)) false)]
  | .callInd g args _ =>
      stackArgs c.toFCtx args ++ argMoves c.toFCtx args ++ c.ldV .r10 g ++ sseMoves c.toFCtx args ++
        [alSet (sseArgs args).length, i64 (w := .W64) (.call (.reg (r64 .r10)) false)]
  | .vload w _ a => c.addr a ++ .label (volLabel c.o c.fi l j) :: loadAt w .rax
  | _ => []

theorem instr_call (c : SCtx) (l : IR.Label) (j : Nat) (f : SymRef) (args : List Mx.Arg)
    (ret : Option (Bits × Bool × Option Mx.VReg)) :
    c.instrAt l j (.call f args ret) =
      callPre c l j (.call f args ret) ++ callRet c.toFCtx (Mx.Instr.retFlt ret) (Mx.Instr.retReg ret) := rfl

theorem instr_callInd (c : SCtx) (l : IR.Label) (j : Nat) (g : Mx.VReg) (args : List Mx.Arg)
    (ret : Option (Bits × Bool × Option Mx.VReg)) :
    c.instrAt l j (.callInd g args ret) =
      callPre c l j (.callInd g args ret) ++ callRet c.toFCtx (Mx.Instr.retFlt ret) (Mx.Instr.retReg ret) := rfl

theorem instrAt_vload (c : SCtx) (l : IR.Label) (j : Nat) (w : Bits) (d : Mx.VReg) (a : Mx.Addr) :
    c.instrAt l j (.vload w d a) = callPre c l j (.vload w d a) ++ callRet c.toFCtx false (some (w, d)) := by
  simp [SCtx.instrAt, callPre, callRet]

/-- **A placement of the emitted code** in the open image. -/
structure Placed (E : ECtx) : Prop where
  good : ExeGood E.I.base
  /-- Each function's code at its entry index. -/
  func : ∀ (u : Nat) (un : Mx.Unit) (fi : Nat) (f : Mx.Func), E.P[u]? = some un → un.funcs[fi]? = some f →
    PlacedAt E.I.base (E.pl.entry u fi) (sized (emitFunc (E.opts u) (E.fns u) fi f (E.al f)))
  /-- Each instruction of it is runnable, in our code and not in foreign
  code. -/
  plain : ∀ (u : Nat) (un : Mx.Unit) (fi : Nat) (f : Mx.Func), E.P[u]? = some un → un.funcs[fi]? = some f →
    ∀ (m : Nat) (c : Kraken.Sized Directive), (sized (emitFunc (E.opts u) (E.fns u) fi f (E.al f)))[m]? = some c →
      ∀ i, c.directive = .instr i →
      InstrAt E.I.base (E.pl.entry u fi + m) i ∧
      Open.OurCode E.I (E.I.base.exe.addrOf (E.pl.entry u fi + m)) ∧
      ¬ Open.InRanges E.I.foreignCode (E.I.base.exe.addrOf (E.pl.entry u fi + m)).toBitVec.toNat
  /-- Every directive of a function's code is an instruction or of size
  zero (labels). -/
  kinds : ∀ (u : Nat) (un : Mx.Unit) (fi : Nat) (f : Mx.Func), E.P[u]? = some un → un.funcs[fi]? = some f →
    ∀ (m : Nat) (c : Kraken.Sized Directive), (sized (emitFunc (E.opts u) (E.fns u) fi f (E.al f)))[m]? = some c →
      (∃ i, c.directive = .instr i) ∨ c.size = 0
  /-- The body positions are the offsets of `instrOff`. -/
  body : ∀ (u : Nat) (un : Mx.Unit) (fi : Nat) (f : Mx.Func) (l : IR.Label) (b : Mx.Block) (k : Nat),
    E.P[u]? = some un → un.funcs[fi]? = some f → f.block l = some b →
    E.pl.body u fi l k = E.pl.entry u fi + instrOff (E.opts u) (E.fns u) fi f (E.al f) l b k
  /-- The position just after a call's `call` instruction, or a volatile
load's access: after its `callPre`. -/
  cont : ∀ (u : Nat) (un : Mx.Unit) (fi : Nat) (f : Mx.Func) (l : IR.Label) (b : Mx.Block) (k : Nat) (i : Mx.Instr),
    E.P[u]? = some un → un.funcs[fi]? = some f → f.block l = some b → b.body[k]? = some i →
    E.pl.cont u fi l k = E.pl.body u fi l k + (callPre (ectxOf E u fi f) l k i).length
  /-- No byte of the stack is read-only. -/
  stackRW : ∀ x, E.I.base.stackLo ≤ x → x < E.I.base.top → ¬ E.I.base.ReadOnlyAt x
  /-- The stack ends below `2 ^ 64`. -/
  topLe : E.I.base.top ≤ 2 ^ 64
  /-- The flat layout's symbol addresses are the image's addresses of
  their labels. -/
  sym : ∀ (u : Nat) (g : IR.SymRef) (A : Nat), E.FL.symAddr (IR.Cfg.symOfRef u g) = some A →
    ∃ ad, E.I.base.addr (symLabel (E.opts u) g) = some ad ∧ ad.toBitVec = BitVec.ofNat 64 A
  /-- The assignment is valid for every function of the units. -/
  valid : AlValid E
  /-- Every call passes at most `maxArgs` INTEGER and `maxSse` SSE
  arguments (`callArgsOk`, from `unitChecks`). -/
  callsOk : ∀ (u : Nat) (un : Mx.Unit) (f : Mx.Func), E.P[u]? = some un → f ∈ un.funcs →
    ∀ lb ∈ f.blocks, ∀ i ∈ lb.2.body, callArgsOk i = true
  /-- Every `ret` of a value has the width of the function's result type
  (`retWidthOk`, from `unitChecks`): an SSE result is 32 or 64 bits. -/
  retsOk : ∀ (u : Nat) (un : Mx.Unit) (f : Mx.Func), E.P[u]? = some un → f ∈ un.funcs →
    ∀ lb ∈ f.blocks, retWidthOk f lb.2.term = true
  /-- The flat layout has no volatile bytes (`Emit.layout`: the lowering
  refuses volatile objects of static storage duration), so `Mx`'s
  ordinary accesses refuse the reserved bytes only (`Mx.ordReserved_nil`);
  volatile part (c), c-1c-iii, drops this. -/
  noVols : E.FL.vols = []

/-- With the layout's volatile bytes absent (`Placed.noVols`), `Mx`'s
ordinary accesses refuse the reserved bytes only. -/
theorem Placed.ord {E : ECtx} (hP : Placed E) (a : Mx.Act) (stk : List Mx.Frame) :
    Mx.ordReserved E.FL a stk = Mx.accReserved E.FL a stk :=
  Mx.ordReserved_nil hP.noVols a stk

/-- The innermost call in of `ctl` returns to foreign code. -/
def EnvForeign (I : Open.Image) (ctl : List Open.Ctl) : Prop :=
  ∀ sv ra ctl', ctl = .env sv ra :: ctl' → Open.ForeignRet I ra

/-- An instruction of ours outside the foreign code is not at a return
address of the environment (`Open.ForeignRet`): that lies in the foreign
code or outside the code range (`Open.EnvCode`), and the instruction is
inside it (`InstrAt.at_`). -/
theorem instr_ne_foreignRet {I : Open.Image} {k : Nat} {i : _} {ra : BitVec 64} (hat : InstrAt I.base k i)
    (hfor : ¬ Open.InRanges I.foreignCode (I.base.exe.addrOf k).toBitVec.toNat) (hra : Open.ForeignRet I ra)
    (heq : (I.base.exe.addrOf k).toBitVec = ra) : False := by
  subst heq
  rcases hra with ⟨h, -⟩ | ⟨⟨-, hc, -⟩, -⟩
  · exact hfor h
  · obtain ⟨c, -, -, hsz, hlo, hhi⟩ := hat.at_
    exact hc ⟨hlo, by omega⟩

theorem sized_length (c : Code) : (sized c).length = c.length := List.length_map ..

/-- **The entry labels take no space**: placed at `j`, the address past
them is `j`'s. -/
theorem entryLabels_addr {I : Image} {j : Nat} {o : Opts} {fi : Nat} {f : Mx.Func}
    (h : PlacedAt I j (sized (entryLabels o fi f))) :
    I.exe.addrOf (j + (sized (entryLabels o fi f)).length) = I.exe.addrOf j := by
  unfold entryLabels aliasCode at h ⊢
  by_cases ha : hasAlias o f.name = true
  · simp only [ha, ite_true, sized, List.map_cons, List.map_nil, List.cons_append, List.nil_append] at h ⊢
    have e0 := addrOf_succ_eq h.cons.1
    have e1 := addrOf_succ_eq h.cons.2.cons.1
    simp only [dirSize] at e0 e1
    simp only [List.length_cons, List.length_nil]
    rw [show j + (0 + 1 + 1) = j + 1 + 1 by omega, ← e1, ← e0]; simp
  · simp only [ha, Bool.false_eq_true, ite_false, sized, List.map_cons, List.map_nil, List.nil_append,
      List.length_cons, List.length_nil, Nat.zero_add] at h ⊢
    have e0 := addrOf_succ_eq h.cons.1
    simp only [dirSize] at e0
    rw [← e0]; simp

theorem sized_getElem? (c : Code) (m : Nat) : (sized c)[m]? = (c[m]?).map fun d => ⟨d, dirSize d⟩ := by
  simp [sized]

/-- **The code of instruction `k` of block `l` is placed and runnable**
at its body position, followed by the code of the rest of the block. -/
theorem placed_from {E : ECtx} (hP : Placed E) {u fi : Nat} {un : Mx.Unit} {f : Mx.Func} {l : IR.Label}
    {b : Mx.Block} {ctl : List Open.Ctl} (hu : E.P[u]? = some un) (hf : un.funcs[fi]? = some f)
    (hb : f.block l = some b) (henv : EnvForeign E.I ctl) (k : Nat) :
    ∃ post, PlacedAt E.I.base (E.pl.body u fi l k)
      (sized ((ectxOf E u fi f).bodyFrom l k (b.body.drop k) ++
        ((ectxOf E u fi f).term (2 * (blocksBefore l f.blocks).length) b.term).1 ++ post)) ∧
      ORunnable E.I ctl (E.pl.body u fi l k)
      (sized ((ectxOf E u fi f).bodyFrom l k (b.body.drop k) ++
        ((ectxOf E u fi f).term (2 * (blocksBefore l f.blocks).length) b.term).1 ++ post)) := by
  simp only [ectxOf]
  obtain ⟨post, hcode, hlen⟩ := emitFunc_from (E.opts u) (E.fns u) fi f (E.al f) hb k
  have hpl := hP.func u un fi f hu hf
  rw [hcode, sized_append] at hpl
  have hpl2 := hpl.append.2
  rw [sized_length, hlen, ← hP.body u un fi f l b k hu hf hb] at hpl2
  refine ⟨post, hpl2, fun m c hm hc => ?_⟩
  by_cases hz : c.size = 0
  · exact .inr hz
  · refine .inl ?_
    have hd := hpl2 m hm
    rw [hc] at hd
    -- `c` is directive `instrOff + m` of the function's code
    have hm' : (sized (emitFunc (E.opts u) (E.fns u) fi f (E.al f)))[instrOff (E.opts u) (E.fns u) fi f (E.al f) l b k + m]? = some c := by
      rw [hcode, sized_append, List.getElem?_append_right (by rw [sized_length, hlen]; omega), sized_length, hlen,
        Nat.add_sub_cancel_left]
      exact hc
    rcases hP.kinds u un fi f hu hf _ c hm' with ⟨i, hdc⟩ | hz'
    · obtain ⟨hat, hext, hfor⟩ := hP.plain u un fi f hu hf _ c hm' i hdc
      have hidx : E.pl.entry u fi + (instrOff (E.opts u) (E.fns u) fi f (E.al f) l b k + m) = E.pl.body u fi l k + m := by
        rw [hP.body u un fi f l b k hu hf hb]; omega
      rw [hidx] at hat hext hfor
      refine ⟨i, hdc, hat, hext, ?_⟩
      rintro ⟨sv, ra, ctl', rfl, hra⟩
      exact instr_ne_foreignRet hat hfor (henv sv ra ctl' rfl) hra
    · exact absurd hz' hz

end VerifiedCC.Proof.Emit
