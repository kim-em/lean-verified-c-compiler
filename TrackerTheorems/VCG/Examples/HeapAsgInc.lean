/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.VCG.HeapAsgInc
import TrackerTheorems.VCG.Examples.IncLv
import TrackerTheorems.VCG.Examples.HeapAmb
import TrackerTheorems.VCG.Examples.HeapDest
import TrackerTheorems.VCG.FreeFrame

/-!
# naugraph.c:316, `workperm[bucket[count[i]]++] = lab[i];`

For `VCG/HeapAsgInc.lean`, at the statement of `refine` as the frontend
gives it (`stmt316_eq`, the source positions left free). `workperm` and
`bucket` are statics (`DYNALLSTAT`), `count` and `lab` pointer locals
(`refine`'s parameters) and `i` an `int` local. Each of the four pointer
cells holds an ambiguous `.amb b₁ b₂ j .whole` (`b₁ ≠ b₂`, no choice made
for its class), as `DYNALLOC1`'s `malloc` result may be, pointing at the
start of `b₂`: four heap pointer cells (`HCells`, `PtrTo`'s ambiguous
case), each read at its literal in the view (`ptrCellAt_hview_lit`).
`count`, `bucket` and `lab` point at arrays of `int`s (`IntsAt`); `i`
holds `iv`, `count[i]` is `c`, `bucket[c]` is `x`. The run commits
`bucket`'s and `count`'s classes at the pointer steps when the index is
not `0` and at the load or store otherwise, `workperm`'s at `+ x` or at
the assignment's store; the rule covers every order (its module
documentation), the fixture only states the premises.

`N316.OK` lists the premises on the memory; `N316.OK.iah` discharges
the rule's `IAH.OK` from them. The globals' blocks are not `bucket`'s
array: their cells hold pointer bytes at offset 0 where the array holds
an `int` (`ne_of_ptr_int`); the locals' slots are not a destination
block (`FrB.dest_ne_slot`). One premise is about distinct objects:
`lab`'s array is not `bucket`'s (`N316.OK.LB`). `reach316` runs the
statement into both destinations, each a `HeapDest`; the continuation
reads `bucket[c]` as `x + 1` and `workperm[x]` as `lab[i]`. The examples
take each destination from either branch of `HeapDest`, and one has both
indices `0`.
-/

namespace VerifiedCC.Logic.VCG.Examples.HeapAsgIncEx

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Logic VerifiedCC.Logic.VCG LeanCFrontend LeanCFrontend.Ast
  TrackerTheorems.Run
open VerifiedCC.Logic.VCG.Examples.IncLvEx (tI tPI rdP rdV elemE incE acc_tI)

/-! ### The statement -/

/-- The `int` lvalue `e` read. -/
abbrev ld (e : Ast.Expr) (l : SrcPos) : Ast.Expr := .mk (.conv .lvalue e false false []) tI .rvalue l

/-- The source positions of naugraph.c:316's nodes. -/
structure Pos316 where
  /-- `workperm`'s variable and read. -/
  w₁ : SrcPos
  w₂ : SrcPos
  /-- `bucket`'s. -/
  b₁ : SrcPos
  b₂ : SrcPos
  /-- `count`'s. -/
  c₁ : SrcPos
  c₂ : SrcPos
  /-- `i`'s, `count`'s index. -/
  i₁ : SrcPos
  i₂ : SrcPos
  /-- `count[i]`'s addition, element and read. -/
  ce₁ : SrcPos
  ce₂ : SrcPos
  ce₃ : SrcPos
  /-- `bucket[…]`'s addition and element. -/
  be₁ : SrcPos
  be₂ : SrcPos
  /-- The `++`. -/
  inc : SrcPos
  /-- `workperm[…]`'s addition and element. -/
  we₁ : SrcPos
  we₂ : SrcPos
  /-- `lab`'s. -/
  l₁ : SrcPos
  l₂ : SrcPos
  /-- `i`'s, `lab`'s index. -/
  j₁ : SrcPos
  j₂ : SrcPos
  /-- `lab[i]`'s addition, element and read. -/
  le₁ : SrcPos
  le₂ : SrcPos
  le₃ : SrcPos
  /-- The assignment. -/
  asg : SrcPos

/-- `workperm`. -/
abbrev oE (p : Pos316) : Ast.Expr := rdP (.global "workperm" none) p.w₁ p.w₂
/-- `count[i]`. -/
abbrev cntE (p : Pos316) : Ast.Expr := ld (elemE (rdP (.local "count") p.c₁ p.c₂) (rdV "i" p.i₁ p.i₂) p.ce₁ p.ce₂) p.ce₃
/-- `bucket[count[i]]`. -/
abbrev lvE (p : Pos316) : Ast.Expr := elemE (rdP (.global "bucket" none) p.b₁ p.b₂) (cntE p) p.be₁ p.be₂
/-- `lab[i]`. -/
abbrev rhsE (p : Pos316) : Ast.Expr := ld (elemE (rdP (.local "lab") p.l₁ p.l₂) (rdV "i" p.j₁ p.j₂) p.le₁ p.le₂) p.le₃
/-- `workperm[bucket[count[i]]++] = lab[i]`. -/
abbrev s316 (p : Pos316) : Ast.Expr :=
  .mk (.assign (elemE (oE p) (incE false (lvE p) p.inc) p.we₁ p.we₂) (rhsE p)) tI .rvalue p.asg

mutual
/-- The first expression statement, in source order, at source line
`line`, in the statement and the statements nested in it as statements
(not into expressions). -/
def exprIn (line : Nat) : Stmt → Option Ast.Expr
  | .expr e => if e.loc.line = line then some e else none
  | .ite _ t e => (exprIn line t).orElse fun _ => exprIn line e
  | .block _ ⟨ss⟩ => exprInList line ss
  | .while _ b => exprIn line b
  | .doWhile b _ => exprIn line b
  | .for _ _ b _ => exprIn line b
  | .switch _ b => exprIn line b
  | .case _ _ s => exprIn line s
  | .default s => exprIn line s
  | .label _ s => exprIn line s
  | .vlaExit _ s => exprIn line s
  | _ => none

/-- `exprIn` over a list of statements, the first match. -/
def exprInList (line : Nat) : List Stmt → Option Ast.Expr
  | [] => none
  | s :: ss => (exprIn line s).orElse fun _ => exprInList line ss
end

/-- The first expression statement (`exprIn`) at source line `line` in
the body of the first function of `p` with symbol `f` and a body. -/
def exprAt (p : Ast.Program) (f : String) (line : Nat) : Option Ast.Expr :=
  match p.functions.find? (fun d => d.symbol = f && d.body.isSome) with
  | some d => match d.body with
    | some b => exprIn line b.body
    | none => none
  | none => none

set_option maxRecDepth 200000 in
/-- **The frontend's naugraph.c:316 is `workperm[bucket[count[i]]++] = lab[i];`.** -/
theorem stmt316_eq : ∃ p : Pos316, exprAt TrackerTheorems.NautyCanonIO.naugraph "refine" 316 = some (s316 p) :=
  ⟨⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, rfl⟩

/-! ### The setting -/

/-- The blocks and values of the setting (module documentation):
`gW`, `gB` the statics' blocks, `sc`, `sl`, `si` the locals' slots, the
cells' ambiguities `.amb b₁ b₂ j`, `i`'s value `iv`, `count[i] = c`,
`bucket[c] = x`, and the three arrays' lengths and elements. -/
structure N316 where
  gW : BlockId
  gB : BlockId
  sc : Slot
  sl : Slot
  si : Slot
  bW₁ : BlockId
  bW₂ : BlockId
  bB₁ : BlockId
  bB₂ : BlockId
  bC₁ : BlockId
  bC₂ : BlockId
  bL₁ : BlockId
  bL₂ : BlockId
  jW : Nat
  jB : Nat
  jC : Nat
  jL : Nat
  iv : Nat
  c : Nat
  x : Nat
  lenC : Nat
  lenB : Nat
  lenL : Nat
  fC : Nat → Int
  fB : Nat → Int
  fL : Nat → Int

namespace N316
variable (N : N316)

/-- The four pointer cells. -/
abbrev cells : List HCell :=
  [⟨N.gW, 0, .amb N.bW₁ N.bW₂ N.jW .whole, N.bW₂, 0⟩, ⟨N.gB, 0, .amb N.bB₁ N.bB₂ N.jB .whole, N.bB₂, 0⟩,
    ⟨N.sc.b, 0, .amb N.bC₁ N.bC₂ N.jC .whole, N.bC₂, 0⟩, ⟨N.sl.b, 0, .amb N.bL₁ N.bL₂ N.jL .whole, N.bL₂, 0⟩]

/-- The memory after both stores: `bucket[c]` holds `x + 1`, `workperm[x]` holds `lab[i]`. -/
abbrev mem (m : Mem) : Mem :=
  VerifiedCC.Logic.setMem (VerifiedCC.Logic.setMem m N.bB₂ (4 * N.c) (HeapAmbEx.ib ((N.x : Int) + 1))) N.bW₂
    (4 * N.x) (HeapAmbEx.ib (N.fL N.iv))

/-- The rule's instance. -/
abbrev S (p : Pos316) : IAH where
  O := oE p
  R := rhsE p
  lv := lvE p
  pre := false
  inc := true
  k := .signed 32
  ct := tI
  fe := false
  tyI := tI
  catI := .rvalue
  locI := p.inc
  sz := 4
  sub := false
  tP := tPI
  catP := .rvalue
  locP := p.we₁
  sb := true
  tL := tI
  lL := p.we₂
  ty := tI
  cat := .rvalue
  loc := p.asg
  bI := N.bB₂
  offI := 4 * N.c
  nI := 4
  sI := true
  alI := 4
  x := N.x
  r := N.x + 1
  kl := .int
  pO := .blk N.bW₂ 0 .whole
  b := N.bW₂
  off := 4 * N.x
  n := 4
  sg := true
  al := 4
  v := N.fL N.iv

end N316

/-- **The premises of naugraph.c:316** on the memory `M` and the scopes
`S` (module documentation). -/
structure N316.OK (L : Linked) (A : Act) (S : List Scope) (M : Mem) (N : N316) : Prop where
  hT : L.target = .x86_64_linux
  rW : L.resolve A.unit "workperm" = some N.gW
  dW : declVol ⟨L, A⟩ (.global "workperm" none) = false
  rB : L.resolve A.unit "bucket" = some N.gB
  dB : declVol ⟨L, A⟩ (.global "bucket" none) = false
  lc : look S "count" = some N.sc
  ll : look S "lab" = some N.sl
  li : look S "i" = some N.si
  ilay : N.si.lay = .int 4 true 4
  ival : N.si.v = .int N.iv
  pW : ptrCellAt M N.gW 0 8 = some (.amb N.bW₁ N.bW₂ N.jW .whole)
  pB : ptrCellAt M N.gB 0 8 = some (.amb N.bB₁ N.bB₂ N.jB .whole)
  pC : ptrCellAt M N.sc.b 0 8 = some (.amb N.bC₁ N.bC₂ N.jC .whole)
  pL : ptrCellAt M N.sl.b 0 8 = some (.amb N.bL₁ N.bL₂ N.jL .whole)
  nW : N.bW₁ ≠ N.bW₂
  nB : N.bB₁ ≠ N.bB₂
  nC : N.bC₁ ≠ N.bC₂
  nL : N.bL₁ ≠ N.bL₂
  hW : M.choiceOf N.jW = none
  hB : M.choiceOf N.jB = none
  hC : M.choiceOf N.jC = none
  hL : M.choiceOf N.jL = none
  aC : IntsAt M N.bC₂ 0 4 true N.lenC N.fC
  aB : IntsAt M N.bB₂ 0 4 true N.lenB N.fB
  aL : IntsAt M N.bL₂ 0 4 true N.lenL N.fL
  iC : N.iv < N.lenC
  iL : N.iv < N.lenL
  ec : N.fC N.iv = N.c
  cB : N.c < N.lenB
  ex : N.fB N.c = N.x
  /-- `x + 1` is an `int`: the `++` does not overflow. -/
  xr : N.x + 1 < 2 ^ 31
  sB : SlotAt M N.bB₂ (4 * N.c) 4 4
  sW : SlotAt M N.bW₂ (4 * N.x) 4 4
  /-- The two destinations: `workperm`'s and `bucket`'s arrays, two `DYNALLOC1` objects. -/
  WB : N.bW₂ ≠ N.bB₂
  /-- **`lab`'s array is not `bucket`'s**: `lab` is the caller's array
  (`refine`'s parameter, the partition's labelling), `bucket` the static
  `DYNALLOC1`'d work array, two distinct objects in nauty. C17 6.5p2
  needs it here: `lab[i]`'s reads are unsequenced with the store of
  `bucket[count[i]]++`. -/
  LB : N.bL₂ ≠ N.bB₂

/-! ### The premises of the rule -/

/-- A block whose offset 0 holds a pointer's bytes holds no `int` there. -/
theorem ne_of_ptr_int {m : Mem} {g b : BlockId} {q : Ptr} {s : Bool} {v : Int} (hp : ptrCellAt m g 0 8 = some q)
    (hv : cellValAt m b 0 4 s 4 = some v) : g ≠ b := by
  rintro rfl
  obtain ⟨blk, ints, hb, -, hi, -⟩ := cellValAt_some hv
  have h0 := cell_byte hp hb (k := 0) (by decide)
  simp [Mem.getBytes, List.range_succ, h0, intsOf] at hi

/-- **Cells at offset 0 holding ambiguities into their blocks' starts are disjoint.** -/
theorem hdisj_amb {M : Mem} {E : List HCell} (hE : ∀ c ∈ E, ptrCellAt M c.sb c.so 8 = some c.q)
    (hs : ∀ c ∈ E, c.so = 0 ∧ c.off = 0 ∧ ∃ b₁ j, c.q = .amb b₁ c.b j .whole) : HDisj E := by
  intro c hc d hd hsb _ _
  obtain ⟨hc0, hco, b₁, j, hcq⟩ := hs c hc
  obtain ⟨hd0, hdo, b₁', j', hdq⟩ := hs d hd
  have h1 := hE c hc
  have h2 := hE d hd
  rw [hc0, hsb] at h1
  rw [hd0, h1, hcq, hdq] at h2
  simp only [Option.some.injEq, Ptr.amb.injEq] at h2
  refine ⟨by omega, ?_⟩
  simp [HCell.lit, hco, hdo, h2.2.1]

section
variable {L : Linked} {heap : Bool} {m₀ : Mem} {A : Act} {S : List Scope} {M : Mem} {N : N316}

theorem N316.OK.lay_tPI (hN : N.OK L A S M) : LayOK L A tPI .ptr := ⟨rfl, by rw [hN.hT]; rfl⟩

theorem N316.OK.lay_tI (hN : N.OK L A S M) : LayOK L A tI (.int 4 true 4) := ⟨rfl, acc_tI hN.hT⟩

theorem N316.OK.acc_tPI (hN : N.OK L A S M) : accessOf L.target (L.enums A.unit) tPI = some (.ptr, 8) := by
  rw [hN.hT]; rfl

theorem N316.OK.cells (hN : N.OK L A S M) : HCells M N.cells := by
  have hlive {b len g} (hA : IntsAt M b 0 4 true len g) (hl : 0 < len) :
      M.aliveB b = true ∧ 0 < M.blockSize b := by
    obtain ⟨blk, hb, ha, -, hs⟩ := hA.blk
    simp only [Mem.aliveB, Mem.blockSize, hb]; exact ⟨ha, by omega⟩
  obtain ⟨blkW, hbW, hokW, -⟩ := hN.sW
  have hW : M.aliveB N.bW₂ = true ∧ 0 < M.blockSize N.bW₂ := by
    simp only [Mem.aliveB, Mem.blockSize, hbW]; exact ⟨hokW.2.1, by have := hokW.2.2.2.1; omega⟩
  have hB := hlive hN.aB (by have := hN.cB; omega)
  have hC := hlive hN.aC (by have := hN.iC; omega)
  have hL := hlive hN.aL (by have := hN.iL; omega)
  intro c hc
  simp only [N316.cells, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl
  · exact ⟨hN.pW, .inr ⟨rfl, _, _, hN.nW, rfl, hN.hW⟩, hW⟩
  · exact ⟨hN.pB, .inr ⟨rfl, _, _, hN.nB, rfl, hN.hB⟩, hB⟩
  · exact ⟨hN.pC, .inr ⟨rfl, _, _, hN.nC, rfl, hN.hC⟩, hC⟩
  · exact ⟨hN.pL, .inr ⟨rfl, _, _, hN.nL, rfl, hN.hL⟩, hL⟩

theorem N316.OK.cellsE (hN : N.OK L A S M) : ∀ c ∈ N.cells, ptrCellAt M c.sb c.so 8 = some c.q :=
  fun c hc => (hN.cells c hc).1

theorem N316.OK.disj (hN : N.OK L A S M) : HDisj N.cells := by
  refine hdisj_amb hN.cellsE fun c hc => ?_
  simp only [N316.cells, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl, _, _, rfl⟩

/-- The view's blocks: the memory's, the cells' slots written. -/
theorem hview_blk {m : Mem} {E : List HCell} {b : BlockId} {blk : Block} (hb : m.blocks b = some blk) :
    (hview m E).blocks b = some (wblk E b blk) := by
  rw [hview_blocks, hb]; rfl

/-- A write to another block leaves the view's block. -/
theorem hview_setMem_ne {m : Mem} {E : List HCell} {b b' : BlockId} {off : Nat} {bs : List AByte} (h : b' ≠ b) :
    (hview (VerifiedCC.Logic.setMem m b off bs) E).blocks b' = (hview m E).blocks b' := by
  rw [hview_blocks, hview_blocks, setMem_blocks_ne h]

/-- `p[k]`'s location in the view, `p` at the start of an array of `int`s with `k` in it. -/
theorem loc_elem {X : Ctx} {V : Mem} {p i : Ast.Expr} {l₁ : SrcPos} {b : BlockId} {len k : Nat} {f : Nat → Int}
    (hp : VerifiedCC.Logic.ptrVal X V p = some (.blk b 0 .whole)) (hi : pureVal X V i = some (k : Int))
    (hA : IntsAt V b 0 4 true len f) (hk : k < len) :
    VerifiedCC.Logic.ptrVal X V (.mk (.ptrAdd p i 4 false) tPI .rvalue l₁) = some (.blk b (4 * k) .whole) := by
  obtain ⟨blk, hb, ha, ho, hs⟩ := hA.blk
  have h := ptrVal_ptrAdd (sz := 4) (pt := tPI) (cat := .rvalue) (l := l₁) hp hi hb ha ho (Nat.zero_le _)
    (Int.natCast_nonneg _) (by push_cast; omega)
  rw [h]; congr 2; omega

end

section
variable {L : Linked} {heap : Bool} {m₀ : Mem} {A : Act} {S : List Scope} {M : Mem} {N : N316}

/-- **The rule's premises, from the setting's.** -/
theorem N316.OK.iah (hF : FrB heap L m₀ A S M) (hN : N.OK L A S M) (hdB : HeapDest m₀ M N.bB₂) (p : Pos316) :
    (N.S p).OK L A M N.cells := by
  have hE := hN.cells
  have hE' := hN.cellsE
  have hD := hN.disj
  have hT := hN.hT
  have pvW : VerifiedCC.Logic.ptrVal ⟨L, A⟩ (hview M N.cells) (oE p) = some (.blk N.bW₂ 0 .whole) :=
    ptrv_static hN.rW rfl hN.dW hN.acc_tPI
      (ptrCellAt_hview_lit hD (c := ⟨N.gW, 0, .amb N.bW₁ N.bW₂ N.jW .whole, N.bW₂, 0⟩) (by simp) hN.pW)
  have pvB : VerifiedCC.Logic.ptrVal ⟨L, A⟩ (hview M N.cells) (rdP (.global "bucket" none) p.b₁ p.b₂) =
      some (.blk N.bB₂ 0 .whole) :=
    ptrv_static hN.rB rfl hN.dB hN.acc_tPI
      (ptrCellAt_hview_lit hD (c := ⟨N.gB, 0, .amb N.bB₁ N.bB₂ N.jB .whole, N.bB₂, 0⟩) (by simp) hN.pB)
  have pvC : VerifiedCC.Logic.ptrVal ⟨L, A⟩ (hview M N.cells) (rdP (.local "count") p.c₁ p.c₂) =
      some (.blk N.bC₂ 0 .whole) :=
    hF.ptrVal_at hN.lc hN.lay_tPI
      (ptrCellAt_hview_lit hD (c := ⟨N.sc.b, 0, .amb N.bC₁ N.bC₂ N.jC .whole, N.bC₂, 0⟩) (by simp) hN.pC)
  have pvL : VerifiedCC.Logic.ptrVal ⟨L, A⟩ (hview M N.cells) (rdP (.local "lab") p.l₁ p.l₂) =
      some (.blk N.bL₂ 0 .whole) :=
    hF.ptrVal_at hN.ll hN.lay_tPI
      (ptrCellAt_hview_lit hD (c := ⟨N.sl.b, 0, .amb N.bL₁ N.bL₂ N.jL .whole, N.bL₂, 0⟩) (by simp) hN.pL)
  have hiv : VerifiedCC.Logic.readVal ⟨L, A⟩ M (.local "i") tI = some (N.iv : Int) :=
    hF.readVal hN.li hN.ilay hN.ival hN.lay_tI
  have piv : ∀ l₁ l₂, pureVal ⟨L, A⟩ (hview M N.cells) (rdV "i" l₁ l₂) = some (N.iv : Int) := fun _ _ => by
    simp only [pureVal]; exact readVal_to_hview hE' hiv
  have aC := HeapAmbEx.IntsAt.to_hview hE' hN.aC
  have aB := HeapAmbEx.IntsAt.to_hview hE' hN.aB
  have aL := HeapAmbEx.IntsAt.to_hview hE' hN.aL
  have locC := loc_elem (l₁ := p.ce₁) pvC (piv p.i₁ p.i₂) aC hN.iC
  have cv : pureVal ⟨L, A⟩ (hview M N.cells) (cntE p) = some (N.c : Int) := by
    rw [pureVal_derefInt rfl (by simp [volFree, namedObj, ptrObj]) locC (acc_tI hT)]
    simpa [hN.ec] using aC.val N.iv hN.iC
  have locB := loc_elem (l₁ := p.be₁) pvB cv aB hN.cB
  have locL := loc_elem (l₁ := p.le₁) pvL (piv p.j₁ p.j₂) aL hN.iL
  have rv : pureVal ⟨L, A⟩ (hview M N.cells) (rhsE p) = some (N.fL N.iv) := by
    rw [pureVal_derefInt rfl (by simp [volFree, namedObj, ptrObj]) locL (acc_tI hT)]
    simpa using aL.val N.iv hN.iL
  have hB0 : cellValAt M N.bB₂ 0 4 true 4 = some (N.fB 0) := by
    simpa using hN.aB.val 0 (by have := hN.cB; omega)
  have hgW : N.gW ≠ N.bB₂ := ne_of_ptr_int hN.pW hB0
  have hgB : N.gB ≠ N.bB₂ := ne_of_ptr_int hN.pB hB0
  have hsc : N.sc.b ≠ N.bB₂ := hF.dest_ne_slot hdB (lookL_mem hN.lc).1
  have hsl : N.sl.b ≠ N.bB₂ := hF.dest_ne_slot hdB (lookL_mem hN.ll).1
  have hsi : N.si.b ≠ N.bB₂ := hF.dest_ne_slot hdB (lookL_mem hN.li).1
  have rW : refBlock ⟨L, A⟩ (.global "workperm" none) = some N.gW := by simp [refBlock, hN.rW]
  have hla {e : Ast.Expr} (h : ∀ s cst fe rp ty cat loc, e ≠ .mk (.conv .lvalue s cst fe rp) ty cat loc) :
      LA ⟨L, A⟩ (hview M N.cells) N.bB₂ e := la_other h
  obtain ⟨blkW, hbW, hokW, -⟩ := hN.sW
  refine
    { cells := hE
      lfrag := .deref (.ptrAdd (.conv (.inl rfl) .var) (.conv (.inl rfl) (.deref (.ptrAdd (.conv (.inl rfl) .var)
        (.conv (.inl rfl) .var)))))
      lloc := ⟨_, by rw [locVal_deref]; exact locB, rfl⟩
      lvol := by simp [volFree, namedObj, ptrObj]
      lity := rfl
      lkind := rfl
      lacc := acc_tI hT
      lslot := hN.sB
      lcell := by simpa [hN.ex] using hN.aB.val N.c hN.cB
      arith := ⟨.int, true, 32, rfl, rfl, ?_⟩
      lne := ?_
      ofrag := .conv (.inl rfl) .var
      optr := pvW
      add := ?_
      ne := hN.WB
      vol := by simp [volFree, namedObj, ptrObj]
      ity := rfl
      acc := acc_tI hT
      slot := hN.sW
      rfrag := .conv (.inl rfl) (.deref (.ptrAdd (.conv (.inl rfl) .var) (.conv (.inl rfl) .var)))
      rval := rv
      agO := allSub_conv (va_rdVar rW (hview_setMem_ne hgW)) (allSub_var va_var)
      agR := ?_
      avO := loadsAvoid_of (allSub_conv (la_rdVar rW hgW) (allSub_var (hla (by intros; simp))))
      avR := ?_ }
  · have hx := hN.xr
    rw [hT, convInt_signed (by decide) rfl (by decide) (by change -2 ^ 31 ≤ (N.x : Int); omega)
      (by change (N.x : Int) < 2 ^ 31; omega)]
    simp [intArith, checkS, FitsSigned]; omega
  · intro c hc
    simp only [N316.cells, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl
    · exact hgW
    · exact hgB
    · exact hsc
    · exact hsl
  · have hsz := hokW.2.2.2.1
    simp only [IAH.kI, IAH.vI, incVal, Bool.false_eq_true, ↓reduceIte, addPtr, hview_blk hbW]
    split
    · congr 2; omega
    · rename_i hn
      exact absurd ⟨hokW.2.1, hokW.2.2.1, by simp [wblk], by omega, by simp [wblk]; omega⟩ hn
  · have hvl := fun l₁ l₂ => va_rdVar (m' := hview ((N.S p).mI L.target M) N.cells) (m := hview M N.cells)
      (t := tPI) (ty := tPI) (cat := .rvalue) (f₁ := false) (f₂ := false) (l := l₁) (l' := l₂)
      (hF.refBlock hN.ll) (hview_setMem_ne hsl)
    have hvi := fun l₁ l₂ => va_rdVar (m' := hview ((N.S p).mI L.target M) N.cells) (m := hview M N.cells)
      (t := tI) (ty := tI) (cat := .rvalue) (f₁ := false) (f₂ := false) (l := l₁) (l' := l₂)
      (hF.refBlock hN.li) (hview_setMem_ne hsi)
    have hpa := va_ptrAdd (sz := 4) (sub := false) (t := tPI) (c := .rvalue) (l := p.le₁) (hvl p.l₁ p.l₂)
      (hvi p.j₁ p.j₂) pvL (hview_setMem_ne hN.LB)
    exact allSub_conv (va_loadDeref hpa locL (hview_setMem_ne hN.LB))
      (allSub_deref (va_deref hpa) (allSub_ptrAdd hpa (allSub_conv (hvl _ _) (allSub_var va_var))
        (allSub_conv (hvi _ _) (allSub_var va_var))))
  · exact loadsAvoid_of (allSub_conv (la_loadDeref locL hN.LB) (allSub_deref (hla (by intros; simp))
      (allSub_ptrAdd (hla (by intros; simp))
        (allSub_conv (la_rdVar (hF.refBlock hN.ll) hsl) (allSub_var (hla (by intros; simp))))
        (allSub_conv (la_rdVar (hF.refBlock hN.li) hsi) (allSub_var (hla (by intros; simp)))))))

/-- The rule's exit memory is the setting's: `x + 1` is an `int`. -/
theorem N316.OK.mIA (hN : N.OK L A S M) (p : Pos316) (m : Mem) : (N.S p).mIA L.target m = N.mem m := by
  have hx := hN.xr
  have hc : convInt L.target .int ((N.x : Int) + 1) = (N.x : Int) + 1 := by
    rw [hN.hT, convInt_signed (by decide) rfl (by decide) (by change -2 ^ 31 ≤ (N.x : Int) + 1; omega)
      (by change (N.x : Int) + 1 < 2 ^ 31; omega)]
  simp only [IAH.mIA, IAH.mI, IAH.bsI, cpdLBytes, hc]

end

/-! ### The statement's run -/

section
variable {L : Linked} {E' : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop} {log : List Event}
  {heap : Bool} {m₀ : Mem} {A : Act} {S : List Scope} {M : Mem} {k : Cont} {stk : List Frame} {N : N316}

/-- **naugraph.c:316 into the two destinations**: both stores made,
`bucket[c]` reading `x + 1` (wrapped to an `int`, `x + 1` itself) and
`workperm[x]` reading `lab[i]` (wrapped likewise), into a memory `M₁`
with `HInv` relative to `M` (its choices may be made), the frame written
on both sides, the protected blocks' bound and both destinations kept. -/
theorem reach316 (hIK : IKeep I K) (hF : FrB heap L m₀ A S M) (hN : N.OK L A S M)
    (hdB : HeapDest m₀ M N.bB₂) (hdW : HeapDest m₀ M N.bW₂) (hKB : ¬ K N.bB₂) (hKW : ¬ K N.bW₂)
    (hK : ∀ b, K b → b < m₀.next) (p : Pos316) (hI : I (.stmt (.expr (s316 p)) k A stk M, log))
    (h : ∀ m₀' M₁, HInv M N.cells M₁ → FrB heap L (N.mem m₀') A S (N.mem M₁) →
      (∀ b, K b → b < (N.mem m₀').next) →
      HeapDest (N.mem m₀') (N.mem M₁) N.bB₂ → HeapDest (N.mem m₀') (N.mem M₁) N.bW₂ →
      cellValAt (N.mem M₁) N.bB₂ (4 * N.c) 4 true 4 = some (wrapInt true 4 (N.x + 1)) →
      cellValAt (N.mem M₁) N.bW₂ (4 * N.x) 4 true 4 = some (wrapInt true 4 (N.fL N.iv)) →
      I (.stmt .null k A stk (N.mem M₁), log) →
      Reach (openLTS L E') I W Q (.stmt .null k A stk (N.mem M₁), log)) :
    Reach (openLTS L E') I W Q (.stmt (.expr (s316 p)) k A stk M, log) := by
  refine reach_vcg_asgIncHDest (S := N.S p) hIK hF (hN.iah hF hdB p) hdB hdW hKB hKW hK hI
    fun m₀' M₁ _ _ _ hI₁ _ hF₁ hK₁ hdB₁ hdW₁ _ hI' => ?_
  simp only [hN.mIA p] at hF₁ hK₁ hdB₁ hdW₁ hI' ⊢
  obtain ⟨blkB, hbB, hokB, -⟩ := hN.sB
  obtain ⟨blkW, hbW, hokW, -⟩ := hN.sW
  refine h m₀' M₁ hI₁ hF₁ hK₁ hdB₁ hdW₁ ?_ ?_ hI'
  · rw [cellValAt_setMem_ne hN.WB.symm]
    exact cellValAt_setMem_self ⟨blkB, by rw [hI₁.blocks]; exact hbB, hokB⟩ _
  · exact cellValAt_setMem_self ⟨blkW, by rw [setMem_blocks_ne hN.WB, hI₁.blocks]; exact hbW, hokW⟩ _

/-- `workperm`'s array a block of the environment's heap, `bucket`'s
reused (`DYNALLOC1`'s second call: below the entry memory's `next`,
live and pointed to by `bucket`'s cell). -/
example (hIK : IKeep I K) (hF : FrB heap L m₀ A S M) (hN : N.OK L A S M) (hhW : HeapBlock M N.bW₂)
    (hbB : N.bB₂ < m₀.next) (hlB : LiveAt M N.bB₂ (4 * N.lenB) 4) (hKB : ¬ K N.bB₂) (hKW : ¬ K N.bW₂)
    (hK : ∀ b, K b → b < m₀.next) (p : Pos316) (hI : I (.stmt (.expr (s316 p)) k A stk M, log))
    (h : ∀ m₀' M₁, HInv M N.cells M₁ → FrB heap L (N.mem m₀') A S (N.mem M₁) →
      (∀ b, K b → b < (N.mem m₀').next) →
      HeapDest (N.mem m₀') (N.mem M₁) N.bB₂ → HeapDest (N.mem m₀') (N.mem M₁) N.bW₂ →
      cellValAt (N.mem M₁) N.bB₂ (4 * N.c) 4 true 4 = some (wrapInt true 4 (N.x + 1)) →
      cellValAt (N.mem M₁) N.bW₂ (4 * N.x) 4 true 4 = some (wrapInt true 4 (N.fL N.iv)) →
      I (.stmt .null k A stk (N.mem M₁), log) →
      Reach (openLTS L E') I W Q (.stmt .null k A stk (N.mem M₁), log)) :
    Reach (openLTS L E') I W Q (.stmt (.expr (s316 p)) k A stk M, log) :=
  reach316 hIK hF hN (HeapDest.of_reuse hbB hlB (HeapDestEx.ptrToAt_q hN.pB hN.nB hN.hB)) (.inl hhW) hKB hKW hK
    p hI h

/-- The branches swapped: `bucket`'s array a heap block, `workperm`'s reused. -/
example (hIK : IKeep I K) (hF : FrB heap L m₀ A S M) (hN : N.OK L A S M) (hhB : HeapBlock M N.bB₂)
    (hbW : N.bW₂ < m₀.next) (hlW : LiveAt M N.bW₂ (4 * N.x + 4) 4) (hKB : ¬ K N.bB₂) (hKW : ¬ K N.bW₂)
    (hK : ∀ b, K b → b < m₀.next) (p : Pos316) (hI : I (.stmt (.expr (s316 p)) k A stk M, log))
    (h : ∀ m₀' M₁, HInv M N.cells M₁ → FrB heap L (N.mem m₀') A S (N.mem M₁) →
      (∀ b, K b → b < (N.mem m₀').next) →
      HeapDest (N.mem m₀') (N.mem M₁) N.bB₂ → HeapDest (N.mem m₀') (N.mem M₁) N.bW₂ →
      cellValAt (N.mem M₁) N.bB₂ (4 * N.c) 4 true 4 = some (wrapInt true 4 (N.x + 1)) →
      cellValAt (N.mem M₁) N.bW₂ (4 * N.x) 4 true 4 = some (wrapInt true 4 (N.fL N.iv)) →
      I (.stmt .null k A stk (N.mem M₁), log) →
      Reach (openLTS L E') I W Q (.stmt .null k A stk (N.mem M₁), log)) :
    Reach (openLTS L E') I W Q (.stmt (.expr (s316 p)) k A stk M, log) :=
  reach316 hIK hF hN (.inl hhB) (HeapDest.of_reuse hbW hlW (HeapDestEx.ptrToAt_q hN.pW hN.nW hN.hW)) hKB hKW hK
    p hI h

/-- **Both indices `0`**, `count[i] = 0` and `bucket[0] = 0`: no pointer
step moves an ambiguity off its start, so `bucket`'s class is committed
by the `++`'s load and `workperm`'s by the assignment's store, not by
`Red.ptrAdd`. `bucket[0]` then reads `1` and `workperm[0]` `lab[i]`. -/
example (hIK : IKeep I K) (hF : FrB heap L m₀ A S M) (hN : N.OK L A S M) (hc : N.c = 0) (hx : N.x = 0)
    (hhB : HeapBlock M N.bB₂) (hhW : HeapBlock M N.bW₂) (hKB : ¬ K N.bB₂) (hKW : ¬ K N.bW₂)
    (hK : ∀ b, K b → b < m₀.next) (p : Pos316) (hI : I (.stmt (.expr (s316 p)) k A stk M, log))
    (h : ∀ m₀' M₁, HInv M N.cells M₁ → FrB heap L (N.mem m₀') A S (N.mem M₁) →
      cellValAt (N.mem M₁) N.bB₂ 0 4 true 4 = some 1 →
      cellValAt (N.mem M₁) N.bW₂ 0 4 true 4 = some (wrapInt true 4 (N.fL N.iv)) →
      I (.stmt .null k A stk (N.mem M₁), log) →
      Reach (openLTS L E') I W Q (.stmt .null k A stk (N.mem M₁), log)) :
    Reach (openLTS L E') I W Q (.stmt (.expr (s316 p)) k A stk M, log) :=
  reach316 hIK hF hN (.inl hhB) (.inl hhW) hKB hKW hK p hI fun m₀' M₁ hI₁ hF₁ _ _ _ hB hW hI' =>
    h m₀' M₁ hI₁ hF₁ (by simpa [hc, hx, show wrapInt true 4 1 = 1 by decide] using hB) (by simpa [hx] using hW) hI'

end

end VerifiedCC.Logic.VCG.Examples.HeapAsgIncEx
