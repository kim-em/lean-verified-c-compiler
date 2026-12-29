/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.VCG.CallArgHeapStmt
import TrackerTheorems.VCG.Examples.CallArgHeap

/-!
# naugraph.c:156's call to `permset`, its first argument a graph row

`permset(GRAPHROW(g,lab[i],m), …)`: the first argument, as the frozen
tree has it (`Check156.lean` checks `permsetCall` against it by `rfl`),
is, in equivalent C notation,

`(const set *)((set *)g + (size_t)m * (size_t)lab[i])`

of which the source spells two casts, of `g` (`graph *` to `set *`,
both pointers to `setword`, `castSameB`) and of `lab[i]` to `size_t`;
the frontend inserts the other two conversions, `m`'s to `unsigned long`
(the usual arithmetic conversions, C17 6.3.1.8p1) and the argument's to
the parameter's `const set *` (C17 6.5.2.2p7, `addsQuals`). The types
carry the typedef names the frontend keeps (`graph`, `set`, `size_t`),
and each node its own source position (`RowPos`). Between them is a
pointer addition scaled by 8. Every node is of the heap fragment
(`HFrag`): the pointer cast and conversion by `HConv`'s `cast` and
`pointerToPointer` disjuncts, the index's integer conversions by its
integer disjunct, and `lab[i]` a read through a pointer. `ptrVal_rowE`
gives the view's value for `(size_t)m = mm` and `(size_t)lab[i] = v`:
byte `8 * (mm * v)` of `g`'s block (`ptrVal_rowE_48`: 48 for 2 and 3).

The call goes through `reach_vcg_callGHStmt`. The `example` is
parameterized by the cells `E`, the other arguments and the view's values
of the arguments, subject to the rule's premises (the cells, the
arguments' evaluation in the view, the callee's contract). The
continuation is given the exports a loop around the call needs to
rebuild the frame: the moved entry memory framed by `m₀` and `M₁` by `M`
(`HeapFrame`), both moved by the same choices, and no raw choice of `M`
undone (`ChoiceMono`).

**`g` an uncommitted ambiguity** (`.amb b₁ b₂ j`, a `malloc` result),
the row shifted by `κ = 8 * (mm * v)` bytes. The model's pointer step
(`Mem.PtrAdd`, on the pointer as memory reads it, `Mem.norm`) never makes
a shifted ambiguity. With both candidates live and no choice made, `g + 0`
is the ambiguity itself (`ambZero`), and `g + κ`, `κ > 0`, the block
pointer `.blk b₂ κ` with the class committed to `b₂` (`ambUp`,
`Mem.commitAdd`); with the lower candidate dead, memory already reads `g`
as `.blk b₂ 0`. `rowAdd_zero_keeps` and `rowAdd_commits` check the step.
So the pointer the callee needs is `PtrTo` as it is (`PtrToM`, the first
conjunct of PermsetOpenP's `ArgP`): its literal case, or its ambiguous
case at offset 0. `rowArg_ptrTo` gives it of the real argument, the
literal for `κ > 0`; `call156` (from `argView156`'s slots and cells)
passes the callee `RowArg`, that and `j` not chosen `false`, with the
rule's `HInv` and `VRels`. The rest of `ArgP` for an ambiguous row (its
upper candidate alive, `UpperOK`, both candidates below `next`) and the
rest of `permset`'s precondition are the caller's, from its own facts.
The rule's frame (`HInv`) leaves whether `j` is chosen in the call's
memory open; `call156_zero` (`lab[i] = 0`) and `call156_pos` (`m = 2`,
`lab[i] = 3`) are the two instances.
-/


namespace VerifiedCC.Logic.VCG.Examples.CallArgHeapGraphRowEx

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast TrackerTheorems.Run
open VerifiedCC.Logic.VCG.Examples.CallArgHeapEx

/-- `int`. -/
abbrev tI : QualType := .mk (.int .int) {} none
/-- `int *`. -/
abbrev tIP : QualType := .mk (.pointer tI) {} none
/-- `graph` (`setword`, `unsigned long`), by its typedef name. -/
abbrev tGW : QualType := .mk (.int .ulong) {} (some "graph")
/-- `set` (`setword`, `unsigned long`), by its typedef name. -/
abbrev tW : QualType := .mk (.int .ulong) {} (some "set")
/-- `const set`. -/
abbrev tCW : QualType := .mk (.int .ulong) { const := true } (some "set")
/-- `graph *`. -/
abbrev tG : QualType := .mk (.pointer tGW) {} none
/-- `set *`. -/
abbrev tS : QualType := .mk (.pointer tW) {} none
/-- `const set *`. -/
abbrev tCS : QualType := .mk (.pointer tCW) {} none
/-- `unsigned long`: the type of `m`'s usual arithmetic conversion and
of the product. -/
abbrev tZ : QualType := .mk (.int .ulong) {} none
/-- `size_t`, by its typedef name: the type of the cast of `lab[i]`. -/
abbrev tZs : QualType := .mk (.int .ulong) {} (some "size_t")

/-- A local read. -/
abbrev rd (x : String) (t : QualType) (l : SrcPos) : Ast.Expr :=
  .mk (.conv .lvalue (.mk (.var (.local x)) t .lvalue l) false false []) t .rvalue l

/-- The source positions of the graph row's nodes, as the frontend
gives them: `g`'s read and cast, `m`'s read and conversion, `lab`'s
read, `i`'s read, `lab[i]` (the addition, the read and the cast), the
product, and the row's addition and conversion. -/
structure RowPos where
  g : SrcPos
  m : SrcPos
  lab : SrcPos
  i : SrcPos
  ix : SrcPos
  mul : SrcPos
  row : SrcPos

/-- `lab[i]`, read. -/
abbrev labE (p : RowPos) : Ast.Expr :=
  .mk (.conv .lvalue (.mk (.deref (.mk (.ptrAdd (rd "lab" tIP p.lab) (rd "i" tI p.i) 4 false) tIP .rvalue p.ix) true)
    tI .lvalue p.ix) false false []) tI .rvalue p.ix

/-- `(size_t)m`, the usual arithmetic conversion. -/
abbrev mZ (p : RowPos) : Ast.Expr := .mk (.conv .usualArith (rd "m" tI p.m) false false []) tZ .rvalue p.m

/-- `(size_t)lab[i]`, the cast. -/
abbrev labZ (p : RowPos) : Ast.Expr := .mk (.conv .cast (labE p) true false []) tZs .rvalue p.ix

/-- `(size_t)m * (size_t)lab[i]`. -/
abbrev idxE (p : RowPos) : Ast.Expr :=
  .mk (.arith .mul (.unsigned 64) (mZ p) (labZ p) false) tZ .rvalue p.mul

/-- The first argument, in equivalent C notation
`(const set *)((set *)g + (size_t)m * (size_t)lab[i])`. -/
abbrev rowE (p : RowPos) : Ast.Expr :=
  .mk (.conv .pointerToPointer
    (.mk (.ptrAdd (.mk (.conv .cast (rd "g" tG p.g) true false []) tS .rvalue p.g) (idxE p) 8 false) tS .rvalue p.row)
    false false []) tCS .rvalue p.row

theorem castSameB_tS : castSameB tG.ty tS.ty = true := by decide

theorem addsQuals_tCS : addsQuals tS.ty tCW = true := by decide

/-- **The argument is of the heap fragment.** -/
theorem hfrag_rowE (p : RowPos) : HFrag (rowE p) :=
  .conv (.inr (.inr (.inr (.inr (.inr ⟨rfl, tCW, rfl, .inl addsQuals_tCS⟩)))))
    (.ptrAdd (.conv (.inr (.inr (.inr (.inr (.inl ⟨rfl, castSameB_tS⟩))))) (.conv (.inl rfl) .var))
      (.arith (.conv (.inr (.inr (.inl ⟨rfl, _, rfl⟩))) (.conv (.inl rfl) .var))
        (.conv (.inr (.inr (.inl ⟨rfl, _, rfl⟩)))
          (.conv (.inl rfl) (.deref (.ptrAdd (.conv (.inl rfl) .var) (.conv (.inl rfl) .var)))))))

/-- **The view evaluates the row**: for `(size_t)m = mm` and
`(size_t)lab[i] = v`, the operands converted to `size_t`, their product
`mm * v` (not wrapped, `hw`), scaled by 8, is byte `8 * (mm * v)` of
`g`'s block, and both pointer conversions keep the pointer. -/
theorem ptrVal_rowE {X : Ctx} {V : Mem} {p : RowPos} {bgr : BlockId} {blk : Block} {mm v : Nat}
    (hg : VerifiedCC.Logic.ptrVal X V (rd "g" tG p.g) = some (.blk bgr 0 .whole))
    (hm : pureVal X V (mZ p) = some (mm : Int)) (hlab : pureVal X V (labZ p) = some (v : Int)) (hw : mm * v < 2 ^ 64)
    (hb : V.blocks bgr = some blk) (ha : blk.alive = true) (ho : blk.isObject = true) (hs : 8 * (mm * v) ≤ blk.size) :
    VerifiedCC.Logic.ptrVal X V (rowE p) = some (.blk bgr (8 * (mm * v)) .whole) := by
  have h₁ := ptrVal_cast (cst := true) (fe := false) (rp := []) (ty := tS) (cat := .rvalue) (loc := p.g) hg castSameB_tS
  have hi : pureVal X V (idxE p) = some ((mm * v : Nat) : Int) := by
    rw [pureVal]; simp [hm, hlab, intTy, arithIntOf, intArith, Ast.Expr.ty, wrapU, tZ]
    refine ⟨⟨rfl, rfl⟩, ?_⟩
    have : ((mm : Int) * (v : Int)) = ((mm * v : Nat) : Int) := by push_cast; rfl
    rw [this]; exact Int.emod_eq_of_lt (by omega) (by omega)
  generalize mm * v = N at hi hs ⊢
  have h₂ := ptrVal_ptrAdd (sz := 8) (pt := tS) (cat := .rvalue) (l := p.row) h₁ hi hb ha ho (by omega) (by omega)
    (by omega)
  have e : ((0 : Nat) : Int) + (N : Int) * ((8 : Nat) : Int) = ((8 * N : Nat) : Int) := by omega
  rw [e, Int.toNat_natCast] at h₂
  have hc : castPtr X V tS.ty tCS.ty (.blk bgr (8 * N) .whole) = some (.blk bgr (8 * N) .whole) := by
    show castPtr _ _ (CType.pointer tW) (CType.pointer tCW) _ = _
    have hq : addsQuals (CType.pointer tW) tCW = true := by decide
    simp only [castPtr, hq, true_or, ite_true]
  rw [VerifiedCC.Logic.ptrVal, h₂]; exact hc

/-- **The view's row for `(size_t)m = 2` and `(size_t)lab[i] = 3`**: byte
48 of `g`'s block (`ptrVal_rowE`'s instance). -/
theorem ptrVal_rowE_48 {X : Ctx} {V : Mem} {p : RowPos} {bgr : BlockId} {blk : Block}
    (hg : VerifiedCC.Logic.ptrVal X V (rd "g" tG p.g) = some (.blk bgr 0 .whole))
    (hm : pureVal X V (mZ p) = some 2) (hlab : pureVal X V (labZ p) = some 3)
    (hb : V.blocks bgr = some blk) (ha : blk.alive = true) (ho : blk.isObject = true) (hs : 48 ≤ blk.size) :
    VerifiedCC.Logic.ptrVal X V (rowE p) = some (.blk bgr 48 .whole) :=
  ptrVal_rowE (mm := 2) (v := 3) hg hm hlab (by omega) hb ha ho hs

/-- A global read. -/
abbrev rdG (x : String) (t : QualType) (l : SrcPos) : Ast.Expr :=
  .mk (.conv .lvalue (.mk (.var (.global x none)) t .lvalue l) false false []) t .rvalue l

/-- `permset`'s other arguments at naugraph.c:156: `ph`, `M` (`m` in the
dynamic build) and `workperm`. -/
abbrev rest156 (lph lm lw : SrcPos) : Array Ast.Expr := #[rd "ph" tS lph, rd "m" tI lm, rdG "workperm" tIP lw]

/-- `permset(row, …)`, the designator at `ld`, the call at `lc`. -/
abbrev permsetCall (r : VarRef) (tF tFP : QualType) (rest : Array Ast.Expr) (fty : FunType) (tR : QualType)
    (ld lc : SrcPos) (p : RowPos) : Ast.Expr :=
  callGE (gD r tF tFP ld) (#[rowE p] ++ rest) fty false tR .rvalue lc

/-! ### The real argument -/

/-- **The real first argument against the view's literal** `.blk b k`
(`VRels.ptrTo`): a pointer to `b` at `k` in the call's memory `M₁`, and,
for `k > 0`, that literal itself. A real leaf other than the view's
literal is a cell's pointer standing for the cell's literal; an
ambiguous cell's offset is 0, as `HCells` bounds each cell's offset
short of one past the end of its block (`PtrTo.amb_off`), so a leaf at
a positive offset is a literal (`Mem.PtrAdd.ambUp` gives the block
pointer). No bound on `k` itself is needed here: the view's value of the
row is already in `b₂` or one past its end (`ptrVal_rowE`'s
`8 * (mm * v) ≤ size`, C17 6.5.6p8). At naugraph.c:156 the permutation's
`lab[i] < n` puts the whole row, `8 * m` bytes from there, inside `g`'s
`8 * m * n` bytes. -/
theorem rowArg_ptrTo {M M₁ : Mem} {E : List HCell} (hE : HCells M E) (hI : HInv M E M₁) {ws vs : List Val}
    (hws : VRels E ws vs) {b : BlockId} {k : Nat} (hv : vs[0]? = some (.ptr (.blk b k .whole))) :
    ∃ p, ws[0]? = some (.ptr p) ∧ PtrTo M₁ p b k ∧ (0 < k → p = .blk b k .whole) := by
  obtain ⟨p, hp, hP⟩ := VRels.ptrTo hE hI hws (i := 0) hv rfl
  refine ⟨p, hp, hP, fun hk => ?_⟩
  cases hws with
  | nil => simp at hv
  | cons hw _ =>
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hv hp
    subst hv hp
    cases hw with
    | val hnp => exact absurd rfl (hnp _)
    | ptr hl =>
      rcases hl with rfl | ⟨c, hc, rfl, he⟩
      · rfl
      · simp only [HCell.lit, Ptr.blk.injEq] at he
        obtain ⟨rfl, rfl, -⟩ := he
        obtain ⟨-, hPc, -, hS⟩ := hE c hc
        cases hq : c.q with
        | amb b₁ b₂ i s => rw [hq] at hPc; have := hPc.amb_off hS; omega
        | blk b' o s =>
          rw [hq] at hPc
          rcases hPc with h | ⟨_, _, _, _, h, _⟩
          · simpa [Mem.norm] using h
          · cases h
        | addr a =>
          rw [hq] at hPc
          rcases hPc with h | ⟨_, _, _, _, h, _⟩
          · simp [Mem.norm] at h
          · cases h

/-- No choice of `M` is made `false` in a memory `HInv` relates: the
frame only makes choices `true` (`HeapFrame.choice`). -/
theorem HInv.choice_ne_false {M M₁ : Mem} {E : List HCell} (hI : HInv M E M₁) {j : Nat}
    (hj : M.choiceOf j ≠ some false) : M₁.choiceOf j ≠ some false := by
  rcases hI.frame.choice j with e | ⟨-, e⟩
  · rw [e]; exact hj
  · rw [e]; simp

/-! ### The real addition step: what commits -/

section
variable {L : Linked} {A : Act} {M : Mem} {b₁ b₂ : BlockId} {j : Nat} {e i : Ast.Expr} {ty : QualType}
  {f₁ f₂ : Footprint} {r : RExpr} {M' : Mem}

/-- **`g + k`, `k > 0` words, commits `g`'s class**: the pointer step
(`Red.ptrAdd`) on the uncommitted ambiguity, both blocks live, returns
the block pointer `8 k` bytes into the upper block (`Mem.PtrAdd.ambUp`),
and its memory (`Mem.commitAdd`) records the choice `true`. -/
theorem rowAdd_commits (hch : M.choiceOf j = none) (ha₁ : M.aliveB b₁ = true) (ha₂ : M.aliveB b₂ = true)
    {k : Nat} (hk : 0 < k)
    (hred : Red ⟨L, A⟩ (.op (.ptrAdd e i 8 false) ty [.val (.ptr (.amb b₁ b₂ j .whole)) f₁, .val (.int k) f₂]) M r M') :
    r = .val (.ptr (.blk b₂ (8 * k) .whole)) (f₁ ++ f₂) ∧ M'.choiceOf j = some true := by
  have hc := PtrTo.choiceOf_commit_self (m := M) (b₁ := b₁) (b₂ := b₂) (s := .whole) hch
  cases hred
  case ptrAdd p' hpa =>
    have hn : M.norm (.amb b₁ b₂ j .whole) = .amb b₁ b₂ j .whole := by simp [Mem.norm, hch, ha₁, ha₂]
    rw [hn] at hpa
    have hK : (if false = true then -(k : Int) else (k : Int)) * ((8 : Nat) : Int) = ((8 * k : Nat) : Int) := by
      simp; omega
    rw [hK] at hpa ⊢
    generalize hK' : ((8 * k : Nat) : Int) = K at hpa ⊢
    have hp : 0 < K := by omega
    cases hpa with
    | ambZero => omega
    | ambUp =>
      refine ⟨?_, ?_⟩
      · congr 3; omega
      · have h0 : K ≠ 0 := by omega
        simpa [Mem.commitAdd, h0, hp] using hc
    | ambDown => omega
  case pendLift i' _ _ _ hk =>
    match i', hk with
    | 0, hk => simp at hk
    | 1, hk => simp at hk
  all_goals simp_all [vmStride]

/-- **`g + 0` keeps `g`'s class uncommitted**: the step on the
uncommitted ambiguity, both blocks live, returns the ambiguity itself
(`Mem.PtrAdd.ambZero`) and leaves the memory as it was
(`Mem.commitAdd` by 0). -/
theorem rowAdd_zero_keeps (hch : M.choiceOf j = none) (ha₁ : M.aliveB b₁ = true) (ha₂ : M.aliveB b₂ = true)
    (hred : Red ⟨L, A⟩ (.op (.ptrAdd e i 8 false) ty [.val (.ptr (.amb b₁ b₂ j .whole)) f₁, .val (.int 0) f₂]) M r M') :
    r = .val (.ptr (.amb b₁ b₂ j .whole)) (f₁ ++ f₂) ∧ M' = M := by
  cases hred
  case ptrAdd p' hpa =>
    have hn : M.norm (.amb b₁ b₂ j .whole) = .amb b₁ b₂ j .whole := by simp [Mem.norm, hch, ha₁, ha₂]
    rw [hn] at hpa
    generalize hO : _ * ((8 : Nat) : Int) = O at hpa ⊢
    have hO0 : O = 0 := by rw [← hO]; simp
    subst hO0
    cases hpa with
    | ambZero => exact ⟨rfl, by simp [Mem.commitAdd]⟩
    | ambUp => omega
    | ambDown => omega
  case pendLift i' _ _ _ hk =>
    match i', hk with
    | 0, hk => simp at hk
    | 1, hk => simp at hk
  all_goals simp_all [vmStride]

end

/-! ### naugraph.c:156 with `g` an uncommitted ambiguity -/

/-- The cells: `g`'s slot holds the uncommitted ambiguity `.amb b₁ b₂ j`
(the view's literal the start of `b₂`), `lab`'s the start of `bl`. -/
abbrev cells156 (sg sl b₁ b₂ bl : BlockId) (j : Nat) : List HCell :=
  [⟨sg, 0, .amb b₁ b₂ j .whole, b₂, 0⟩, ⟨sl, 0, .blk bl 0 .whole, bl, 0⟩]

section
variable {L : Linked} {heap : Bool} {m₀ : Mem} {A : Act} {S : List Scope} {M : Mem}

/-- **The view's facts at naugraph.c:156**: `g`'s slot holds the
uncommitted ambiguity `.amb b₁ b₂ j` of two distinct blocks, `b₂` a live
object of at least `8 * (mm * v)` bytes; `lab`'s slot the start of `bl`,
an `int` array `f` of `len` entries; the `int` locals `m` and `i` hold
`mm` and `iv < len`, and `f iv = v`. The cells are heap cells, and the
view's row is byte `8 * (mm * v)` of `b₂`. -/
theorem argView156 (hF : FrB heap L m₀ A S M) (hT : L.target = .x86_64_linux) {sg sl sm si : Slot} (hlg : look S "g" = some sg)
    (hll : look S "lab" = some sl) (hlm : look S "m" = some sm) (hli : look S "i" = some si) (hgl : sg.b ≠ sl.b)
    (hloG : LayOK L A tG .ptr) (hloL : LayOK L A tIP .ptr) (hloI : LayOK L A tI (.int 4 true 4))
    (hacc : accessOf L.target (L.enums A.unit) tI = some (.int 4 true, 4))
    (hlm' : sm.lay = .int 4 true 4) (hli' : si.lay = .int 4 true 4) {mm iv v : Nat}
    (hvm : sm.v = .int mm) (hvi : si.v = .int iv)
    {b₁ b₂ bl : BlockId} {j : Nat} (hq : ptrCellAt M sg.b 0 8 = some (.amb b₁ b₂ j .whole)) (hne : b₁ ≠ b₂)
    (hch : M.choiceOf j = none) {blk : Block} (hb : M.blocks b₂ = some blk) (ha : blk.alive = true)
    (ho : blk.isObject = true) (hs : 8 * (mm * v) ≤ blk.size) (hs0 : 0 < blk.size)
    (hp : ptrCellAt M sl.b 0 8 = some (.blk bl 0 .whole)) {len : Nat} {f : Nat → Int}
    (hA : IntsAt M bl 0 4 true len f) (hk : iv < len) (hf : f iv = v) (hw : mm * v < 2 ^ 64) (hm4 : mm < 2 ^ 31) (hv4 : v < 2 ^ 31)
    {p : RowPos} :
    HCells M (cells156 sg.b sl.b b₁ b₂ bl j) ∧
      VerifiedCC.Logic.ptrVal ⟨L, A⟩ (hview M (cells156 sg.b sl.b b₁ b₂ bl j)) (rowE p) =
        some (.blk b₂ (8 * (mm * v)) .whole) := by
  have hA₀ := hA
  obtain ⟨-, ⟨blkl, hbl, hall, -, hsl⟩, -⟩ := hA₀
  have hE : HCells M (cells156 sg.b sl.b b₁ b₂ bl j) := by
    intro c hc
    simp only [cells156, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact ⟨hq, .inr ⟨rfl, b₁, j, hne, rfl, hch⟩, by simp [Mem.aliveB, hb, ha], by simp [Mem.blockSize, hb]; omega⟩
    · exact ⟨hp, .inl rfl, by simp [Mem.aliveB, hbl, hall], by simp [Mem.blockSize, hbl]; omega⟩
  have hE' : ∀ c ∈ cells156 sg.b sl.b b₁ b₂ bl j, ptrCellAt M c.sb c.so 8 = some c.q := fun c hc => (hE c hc).1
  have hD : HDisj (cells156 sg.b sl.b b₁ b₂ bl j) := by
    intro c hc d hd hcd _ _
    simp only [cells156, List.mem_cons, List.not_mem_nil, or_false] at hc hd
    rcases hc with rfl | rfl <;> rcases hd with rfl | rfl <;> simp_all
  have hgv : VerifiedCC.Logic.ptrVal ⟨L, A⟩ (hview M (cells156 sg.b sl.b b₁ b₂ bl j)) (rd "g" tG p.g) =
      some (.blk b₂ 0 .whole) :=
    hF.ptrVal_at hlg hloG (ptrCellAt_hview_lit hD (c := ⟨sg.b, 0, .amb b₁ b₂ j .whole, b₂, 0⟩) (by simp) hq)
  have hlv : VerifiedCC.Logic.ptrVal ⟨L, A⟩ (hview M (cells156 sg.b sl.b b₁ b₂ bl j)) (rd "lab" tIP p.lab) =
      some (.blk bl 0 .whole) :=
    hF.ptrVal_at hll hloL (ptrCellAt_hview_lit hD (c := ⟨sl.b, 0, .blk bl 0 .whole, bl, 0⟩) (by simp) hp)
  have hiv : pureVal ⟨L, A⟩ (hview M (cells156 sg.b sl.b b₁ b₂ bl j)) (rd "i" tI p.i) = some (iv : Int) := by
    have h := readVal_to_hview hE' (hF.readVal hli hli' hvi hloI)
    simpa [pureVal] using h
  have hmv : pureVal ⟨L, A⟩ (hview M (cells156 sg.b sl.b b₁ b₂ bl j)) (rd "m" tI p.m) = some (mm : Int) := by
    have h := readVal_to_hview hE' (hF.readVal hlm hlm' hvm hloI)
    simpa [pureVal] using h
  have hlab := pv_ptrIdx (k := iv) hlv (HeapAmbEx.IntsAt.to_hview hE' hA)
    hiv hk rfl (by simp [volFree, namedObj, ptrObj]) hacc
    (pt := tIP) (cat := .rvalue) (l := p.ix) (l' := p.ix) (l'' := p.ix) (f₁ := false) (f₂ := false) (rp := [])
    (sb := true) (ty := tI) (cat' := .rvalue) (i := rd "i" tI p.i) (p := rd "lab" tIP p.lab)
  rw [hf] at hlab
  have hlz : pureVal ⟨L, A⟩ (hview M (cells156 sg.b sl.b b₁ b₂ bl j)) (labZ p) = some (v : Int) := by
    rw [pureVal]
    all_goals try (intros; contradiction)
    simp [hlab, intConvKind, intTy, Ast.Expr.ty, convInt, hT, Target.intWidth, wrapU, tI, QualType.ty, QualType.quals, Target.isSigned]
    have h64 : (if (IntKind.ulong == IntKind.bool) = true then 1
        else 8 * (Target.x86_64_linux.intLayout IntKind.ulong).size) = 64 := by decide
    rw [h64]
    exact ⟨by decide, Int.emod_eq_of_lt (by omega) (by omega)⟩
  have hmz : pureVal ⟨L, A⟩ (hview M (cells156 sg.b sl.b b₁ b₂ bl j)) (mZ p) = some (mm : Int) := by
    rw [pureVal]
    all_goals try (intros; contradiction)
    simp [hmv, intConvKind, intTy, Ast.Expr.ty, convInt, hT, Target.intWidth, wrapU, tI, QualType.ty, QualType.quals, Target.isSigned]
    have h64 : (if (IntKind.ulong == IntKind.bool) = true then 1
        else 8 * (Target.x86_64_linux.intLayout IntKind.ulong).size) = 64 := by decide
    rw [h64]
    exact ⟨by decide, Int.emod_eq_of_lt (by omega) (by omega)⟩
  have hbv : (hview M (cells156 sg.b sl.b b₁ b₂ bl j)).blocks b₂ = some (wblk (cells156 sg.b sl.b b₁ b₂ bl j) b₂ blk) := by
    rw [hview_blocks, hb]; rfl
  exact ⟨hE, ptrVal_rowE hgv hmz hlz hw hbv ha ho hs⟩

end

/-! ### The call -/

section
variable {L : Linked} {E' : EnvSpec} {I : State × List Event → Prop} {K : BlockId → Prop} {W Q : State × List Event → Prop}
  {log : List Event} {m₀ : Mem} {A : Act} {S : List Scope} {M : Mem} {k : Cont} {stk : List Frame}
  {u : Nat} {sym : String} {d : FunctionDecl} {b : FunctionBody} {bg : BlockId}
  {r : VarRef} {tF tFP tR : QualType} {fty : FunType} {ld lc : SrcPos} {p : RowPos} {E : List HCell} {vsv : List Val}
  {Pre : List Event → List Val → Mem → Prop} {Post : List Event → List Val → Mem → Val → List Event → Mem → Prop}

/-- **`permset(GRAPHROW(g,lab[i],m), …);`** through the cells `E`, the
other arguments of the fragment: the continuation is given the moved
entry memory `m₁` with its frame, `HeapFrame m₀ m₁ []` and
`HeapFrame M M₁ []`, the one choice table `f` both moved to, and
`ChoiceMono M M₁`. -/
example (hIK : IKeep I K) (hF : FrB true L m₀ A S M) (hK : ∀ b, K b → b < m₀.next) (hE : HCells M E)
    {rest : Array Ast.Expr} (hrest : ∀ e ∈ rest.toList, HFrag e) (hrb : refBlock ⟨L, A⟩ r = some bg)
    (hv : argVals ⟨L, A⟩ (hview M E) (#[rowE p] ++ rest).toList = some vsv)
    (hS : OpenSpec L E' I W u d b Pre Post) (hstk : Internal stk)
    (hk : ∀ M₁ ws, HInv M E M₁ → VRels E ws vsv → CallOK L A u sym d b fty bg (#[rowE p] ++ rest) ws M₁)
    (hpre : ∀ M₁ ws, HInv M E M₁ → VRels E ws vsv → Pre log ws M₁)
    (hsc : ∀ M₁ ws w log' M', HInv M E M₁ → VRels E ws vsv → Post log ws M₁ w log' M' → ScalarVal w)
    (bs : List BlockId)
    (hPK : ∀ M₁ ws w log' M', HInv M E M₁ → VRels E ws vsv → Post log ws M₁ w log' M' → ∃ cs, KeepsOn M₁ M' bs cs)
    (hI : I (.stmt (.expr (permsetCall r tF tFP rest fty tR ld lc p)) k A stk M, log))
    (h : ∀ M₁ m₁ ws w log' M' cs, HInv M E M₁ → VRels E ws vsv → FrB true L m₁ A S M₁ → m₁.next = m₀.next →
      HeapFrame m₀ m₁ [] → HeapFrame M M₁ [] →
      (∃ f, M₁ = { M with ambChoice := f } ∧ m₁ = { m₀ with ambChoice := f }) → ChoiceMono M M₁ →
      Post log ws M₁ w log' M' → KeepsOn M₁ M' bs cs → FrB true L (overlay m₁ M' bs cs) A (forget S bs) M' →
      I (.stmt .null k A stk M', log') → Reach (openLTS L E') I W Q (.stmt .null k A stk M', log')) :
    Reach (openLTS L E') I W Q (.stmt (.expr (permsetCall r tF tFP rest fty tR ld lc p)) k A stk M, log) :=
  reach_vcg_callGHStmt hF hstk hS hE ⟨_, _, _, _, _, _, _, _, _, rfl⟩ (FnG.src_var hrb)
    (fun e he => by
      simp only [Array.toList_append, List.mem_append] at he
      rcases he with he | he
      · simp at he; subst he; exact hfrag_rowE p
      · exact hrest e he)
    hv hk hIK hK hI hpre hsc bs hPK h

/-- **What the callee is given for the row** at naugraph.c:156, `g` the
uncommitted ambiguity of `cells156`, the row `κ = 8 * (mm * v)` bytes into
`b₂`: the real argument `q` points there in the call's memory `M₁`
(`PtrTo`), is the literal `.blk b₂ κ` when `κ > 0`, and `g`'s class is
not committed to its lower block. The rule's frame (`HInv`) leaves
whether `j` is chosen in `M₁` open (`HeapFrame.choice`: kept, or made
`true`); the callee's `ArgP` (PermsetOpenP) allows either choice state,
given its other premises for an ambiguous argument (the upper candidate
alive, `UpperOK`, both candidates below `next`), which are the caller's.
`rowAdd_commits` and `rowAdd_zero_keeps` check the step itself. -/
def RowArg (M₁ : Mem) (ws : List Val) (b₂ : BlockId) (j κ : Nat) : Prop :=
  ∃ q, ws[0]? = some (.ptr q) ∧ PtrTo M₁ q b₂ κ ∧ (0 < κ → q = .blk b₂ κ .whole) ∧ M₁.choiceOf j ≠ some false

/-- At a positive offset the row `RowArg` gives is the literal. -/
theorem RowArg.lit {M₁ : Mem} {ws : List Val} {b₂ : BlockId} {j κ : Nat} (h : RowArg M₁ ws b₂ j κ) (hκ : 0 < κ) :
    ws[0]? = some (.ptr (.blk b₂ κ .whole)) := by
  obtain ⟨q, hq, -, hl, -⟩ := h
  rw [hq, hl hκ]

/-- **naugraph.c:156 with `g` an uncommitted ambiguity**: from the
slots of `g`, `lab`, `m` and `i` (`argView156`'s premises) and the other
arguments' values `vs` in the view, the call steps by
`reach_vcg_callGHStmt`, at the row's offset `κ = 8 * (mm * v)`. Every
premise and the continuation get what the rule gives them (`HInv`,
`VRels` of the arguments against the view's values, and the
continuation's frame exports), and the callee's precondition and the
continuation also get `RowArg` for the row (`rowArg_ptrTo`,
`HInv.choice_ne_false`). -/
theorem call156 (hIK : IKeep I K) (hF : FrB true L m₀ A S M) (hK : ∀ b, K b → b < m₀.next)
    (hT : L.target = .x86_64_linux) {sg sl sm si : Slot} (hlg : look S "g" = some sg)
    (hll : look S "lab" = some sl) (hlm : look S "m" = some sm) (hli : look S "i" = some si) (hgl : sg.b ≠ sl.b)
    (hloG : LayOK L A tG .ptr) (hloL : LayOK L A tIP .ptr) (hloI : LayOK L A tI (.int 4 true 4))
    (hacc : accessOf L.target (L.enums A.unit) tI = some (.int 4 true, 4))
    (hlm' : sm.lay = .int 4 true 4) (hli' : si.lay = .int 4 true 4) {mm iv v : Nat}
    (hvm : sm.v = .int mm) (hvi : si.v = .int iv)
    {b₁ b₂ bl : BlockId} {j : Nat} (hq : ptrCellAt M sg.b 0 8 = some (.amb b₁ b₂ j .whole)) (hne : b₁ ≠ b₂)
    (hch : M.choiceOf j = none) {blk : Block} (hb : M.blocks b₂ = some blk) (ha : blk.alive = true)
    (ho : blk.isObject = true) {κ : Nat} (hκ : 8 * (mm * v) = κ) (hs : κ ≤ blk.size) (hs0 : 0 < blk.size)
    (hp : ptrCellAt M sl.b 0 8 = some (.blk bl 0 .whole)) {len : Nat} {f : Nat → Int}
    (hA : IntsAt M bl 0 4 true len f) (hk : iv < len) (hf : f iv = v) (hw : mm * v < 2 ^ 64) (hm4 : mm < 2 ^ 31)
    (hv4 : v < 2 ^ 31)
    {rest : Array Ast.Expr} (hrest : ∀ e ∈ rest.toList, HFrag e) {vs : List Val}
    (hvs : argVals ⟨L, A⟩ (hview M (cells156 sg.b sl.b b₁ b₂ bl j)) rest.toList = some vs)
    (hrb : refBlock ⟨L, A⟩ r = some bg) (hS : OpenSpec L E' I W u d b Pre Post) (hstk : Internal stk)
    (hok : ∀ M₁ ws, HInv M (cells156 sg.b sl.b b₁ b₂ bl j) M₁ →
      VRels (cells156 sg.b sl.b b₁ b₂ bl j) ws (.ptr (.blk b₂ κ .whole) :: vs) →
      CallOK L A u sym d b fty bg (#[rowE p] ++ rest) ws M₁)
    (hpre : ∀ M₁ ws, HInv M (cells156 sg.b sl.b b₁ b₂ bl j) M₁ →
      VRels (cells156 sg.b sl.b b₁ b₂ bl j) ws (.ptr (.blk b₂ κ .whole) :: vs) → RowArg M₁ ws b₂ j κ →
      Pre log ws M₁)
    (hsc : ∀ M₁ ws w log' M', HInv M (cells156 sg.b sl.b b₁ b₂ bl j) M₁ →
      VRels (cells156 sg.b sl.b b₁ b₂ bl j) ws (.ptr (.blk b₂ κ .whole) :: vs) → Post log ws M₁ w log' M' →
      ScalarVal w)
    (bs : List BlockId)
    (hPK : ∀ M₁ ws w log' M', HInv M (cells156 sg.b sl.b b₁ b₂ bl j) M₁ →
      VRels (cells156 sg.b sl.b b₁ b₂ bl j) ws (.ptr (.blk b₂ κ .whole) :: vs) → Post log ws M₁ w log' M' →
      ∃ cs, KeepsOn M₁ M' bs cs)
    (hI : I (.stmt (.expr (permsetCall r tF tFP rest fty tR ld lc p)) k A stk M, log))
    (h : ∀ M₁ m₁ ws w log' M' cs, HInv M (cells156 sg.b sl.b b₁ b₂ bl j) M₁ →
      VRels (cells156 sg.b sl.b b₁ b₂ bl j) ws (.ptr (.blk b₂ κ .whole) :: vs) → RowArg M₁ ws b₂ j κ →
      FrB true L m₁ A S M₁ → m₁.next = m₀.next → HeapFrame m₀ m₁ [] → HeapFrame M M₁ [] →
      (∃ f, M₁ = { M with ambChoice := f } ∧ m₁ = { m₀ with ambChoice := f }) → ChoiceMono M M₁ →
      Post log ws M₁ w log' M' → KeepsOn M₁ M' bs cs → FrB true L (overlay m₁ M' bs cs) A (forget S bs) M' →
      I (.stmt .null k A stk M', log') → Reach (openLTS L E') I W Q (.stmt .null k A stk M', log')) :
    Reach (openLTS L E') I W Q (.stmt (.expr (permsetCall r tF tFP rest fty tR ld lc p)) k A stk M, log) := by
  subst hκ
  obtain ⟨hE, hrow⟩ := argView156 (p := p) hF hT hlg hll hlm hli hgl hloG hloL hloI hacc hlm' hli' hvm hvi hq hne hch
    hb ha ho hs hs0 hp hA hk hf hw hm4 hv4
  have hv : argVals ⟨L, A⟩ (hview M (cells156 sg.b sl.b b₁ b₂ bl j)) (#[rowE p] ++ rest).toList =
      some (.ptr (.blk b₂ (8 * (mm * v)) .whole) :: vs) := by
    simp [argVals, argVal_of_ptrVal hrow, hvs]
  have harg : ∀ M₁ ws, HInv M (cells156 sg.b sl.b b₁ b₂ bl j) M₁ →
      VRels (cells156 sg.b sl.b b₁ b₂ bl j) ws (.ptr (.blk b₂ (8 * (mm * v)) .whole) :: vs) →
      RowArg M₁ ws b₂ j (8 * (mm * v)) := fun M₁ ws hI₁ hws => by
    obtain ⟨q, hq', hP, hlit⟩ := rowArg_ptrTo hE hI₁ hws rfl
    exact ⟨q, hq', hP, hlit, HInv.choice_ne_false hI₁ (by rw [hch]; simp)⟩
  exact reach_vcg_callGHStmt hF hstk hS hE ⟨_, _, _, _, _, _, _, _, _, rfl⟩ (FnG.src_var hrb)
    (fun e he => by
      simp only [Array.toList_append, List.mem_append] at he
      rcases he with he | he
      · simp at he; subst he; exact hfrag_rowE p
      · exact hrest e he)
    hv hok hIK hK hI (fun M₁ ws hI₁ hws => hpre M₁ ws hI₁ hws (harg M₁ ws hI₁ hws)) hsc bs hPK
    fun M₁ m₁ ws w log' M' cs hI₁ hws => h M₁ m₁ ws w log' M' cs hI₁ hws (harg M₁ ws hI₁ hws)

/-- **naugraph.c:156 at `lab[i] = 0`**: the row is `g + 0`, and the
callee is given the real argument `q` pointing to the start of `b₂` in
the call's memory (`PtrTo`, by its literal or its ambiguous case) with
`g`'s class not committed to its lower block. The rule's frame leaves
whether `j` is chosen in `M₁` open; the step itself commits nothing
(`rowAdd_zero_keeps`: with both candidates live, the result is the
ambiguity and the memory as it was; with the lower one dead, memory
reads `g` as `.blk b₂ 0` and the result is that, the choice again unchanged),
and the callee's `ArgP` allows the ambiguity uncommitted or committed up,
given its other premises for an ambiguous argument, which are the caller's. -/
theorem call156_zero (hIK : IKeep I K) (hF : FrB true L m₀ A S M) (hK : ∀ b, K b → b < m₀.next)
    (hT : L.target = .x86_64_linux) {sg sl sm si : Slot} (hlg : look S "g" = some sg)
    (hll : look S "lab" = some sl) (hlm : look S "m" = some sm) (hli : look S "i" = some si) (hgl : sg.b ≠ sl.b)
    (hloG : LayOK L A tG .ptr) (hloL : LayOK L A tIP .ptr) (hloI : LayOK L A tI (.int 4 true 4))
    (hacc : accessOf L.target (L.enums A.unit) tI = some (.int 4 true, 4))
    (hlm' : sm.lay = .int 4 true 4) (hli' : si.lay = .int 4 true 4) {mm iv : Nat}
    (hvm : sm.v = .int mm) (hvi : si.v = .int iv)
    {b₁ b₂ bl : BlockId} {j : Nat} (hq : ptrCellAt M sg.b 0 8 = some (.amb b₁ b₂ j .whole)) (hne : b₁ ≠ b₂)
    (hch : M.choiceOf j = none) {blk : Block} (hb : M.blocks b₂ = some blk) (ha : blk.alive = true)
    (ho : blk.isObject = true) (hs0 : 0 < blk.size)
    (hp : ptrCellAt M sl.b 0 8 = some (.blk bl 0 .whole)) {len : Nat} {f : Nat → Int}
    (hA : IntsAt M bl 0 4 true len f) (hk : iv < len) (hf : f iv = 0) (hm4 : mm < 2 ^ 31)
    {rest : Array Ast.Expr} (hrest : ∀ e ∈ rest.toList, HFrag e) {vs : List Val}
    (hvs : argVals ⟨L, A⟩ (hview M (cells156 sg.b sl.b b₁ b₂ bl j)) rest.toList = some vs)
    (hrb : refBlock ⟨L, A⟩ r = some bg) (hS : OpenSpec L E' I W u d b Pre Post) (hstk : Internal stk)
    (hok : ∀ M₁ ws, HInv M (cells156 sg.b sl.b b₁ b₂ bl j) M₁ →
      VRels (cells156 sg.b sl.b b₁ b₂ bl j) ws (.ptr (.blk b₂ 0 .whole) :: vs) →
      CallOK L A u sym d b fty bg (#[rowE p] ++ rest) ws M₁)
    (hpre : ∀ M₁ ws, HInv M (cells156 sg.b sl.b b₁ b₂ bl j) M₁ →
      VRels (cells156 sg.b sl.b b₁ b₂ bl j) ws (.ptr (.blk b₂ 0 .whole) :: vs) → RowArg M₁ ws b₂ j 0 →
      Pre log ws M₁)
    (hsc : ∀ M₁ ws w log' M', HInv M (cells156 sg.b sl.b b₁ b₂ bl j) M₁ →
      VRels (cells156 sg.b sl.b b₁ b₂ bl j) ws (.ptr (.blk b₂ 0 .whole) :: vs) → Post log ws M₁ w log' M' →
      ScalarVal w)
    (bs : List BlockId)
    (hPK : ∀ M₁ ws w log' M', HInv M (cells156 sg.b sl.b b₁ b₂ bl j) M₁ →
      VRels (cells156 sg.b sl.b b₁ b₂ bl j) ws (.ptr (.blk b₂ 0 .whole) :: vs) → Post log ws M₁ w log' M' →
      ∃ cs, KeepsOn M₁ M' bs cs)
    (hI : I (.stmt (.expr (permsetCall r tF tFP rest fty tR ld lc p)) k A stk M, log))
    (h : ∀ M₁ m₁ ws w log' M' cs, HInv M (cells156 sg.b sl.b b₁ b₂ bl j) M₁ →
      VRels (cells156 sg.b sl.b b₁ b₂ bl j) ws (.ptr (.blk b₂ 0 .whole) :: vs) → RowArg M₁ ws b₂ j 0 →
      FrB true L m₁ A S M₁ → m₁.next = m₀.next → HeapFrame m₀ m₁ [] → HeapFrame M M₁ [] →
      (∃ f, M₁ = { M with ambChoice := f } ∧ m₁ = { m₀ with ambChoice := f }) → ChoiceMono M M₁ →
      Post log ws M₁ w log' M' → KeepsOn M₁ M' bs cs → FrB true L (overlay m₁ M' bs cs) A (forget S bs) M' →
      I (.stmt .null k A stk M', log') → Reach (openLTS L E') I W Q (.stmt .null k A stk M', log')) :
    Reach (openLTS L E') I W Q (.stmt (.expr (permsetCall r tF tFP rest fty tR ld lc p)) k A stk M, log) :=
  call156 (v := 0) hIK hF hK hT hlg hll hlm hli hgl hloG hloL hloI hacc hlm' hli' hvm hvi hq hne hch hb ha ho
    (by simp) (Nat.zero_le _) hs0 hp hA hk hf (by simp) hm4 (by omega) hrest hvs hrb hS hstk hok hpre hsc bs hPK hI h

/-- **naugraph.c:156 at `m = 2`, `lab[i] = 3`**: the row is 6 words
(48 bytes) into `b₂`, and the callee is given `RowArg` at 48: the real
argument is the literal `.blk b₂ 48` (`RowArg.lit`; `rowArg_ptrTo`: a
positive offset leaves no ambiguous leaf), with `g`'s class not
committed to its lower block. The rule's frame leaves whether
`j` is chosen in `M₁` open; the step itself commits it to `b₂`
(`rowAdd_commits`), and the callee's `ArgP` accepts the literal either
way. -/
theorem call156_pos (hIK : IKeep I K) (hF : FrB true L m₀ A S M) (hK : ∀ b, K b → b < m₀.next)
    (hT : L.target = .x86_64_linux) {sg sl sm si : Slot} (hlg : look S "g" = some sg)
    (hll : look S "lab" = some sl) (hlm : look S "m" = some sm) (hli : look S "i" = some si) (hgl : sg.b ≠ sl.b)
    (hloG : LayOK L A tG .ptr) (hloL : LayOK L A tIP .ptr) (hloI : LayOK L A tI (.int 4 true 4))
    (hacc : accessOf L.target (L.enums A.unit) tI = some (.int 4 true, 4))
    (hlm' : sm.lay = .int 4 true 4) (hli' : si.lay = .int 4 true 4) {iv : Nat}
    (hvm : sm.v = .int 2) (hvi : si.v = .int iv)
    {b₁ b₂ bl : BlockId} {j : Nat} (hq : ptrCellAt M sg.b 0 8 = some (.amb b₁ b₂ j .whole)) (hne : b₁ ≠ b₂)
    (hch : M.choiceOf j = none) {blk : Block} (hb : M.blocks b₂ = some blk) (ha : blk.alive = true)
    (ho : blk.isObject = true) (hs : 48 ≤ blk.size) (hs0 : 0 < blk.size)
    (hp : ptrCellAt M sl.b 0 8 = some (.blk bl 0 .whole)) {len : Nat} {f : Nat → Int}
    (hA : IntsAt M bl 0 4 true len f) (hk : iv < len) (hf : f iv = 3)
    {rest : Array Ast.Expr} (hrest : ∀ e ∈ rest.toList, HFrag e) {vs : List Val}
    (hvs : argVals ⟨L, A⟩ (hview M (cells156 sg.b sl.b b₁ b₂ bl j)) rest.toList = some vs)
    (hrb : refBlock ⟨L, A⟩ r = some bg) (hS : OpenSpec L E' I W u d b Pre Post) (hstk : Internal stk)
    (hok : ∀ M₁ ws, HInv M (cells156 sg.b sl.b b₁ b₂ bl j) M₁ →
      VRels (cells156 sg.b sl.b b₁ b₂ bl j) ws (.ptr (.blk b₂ 48 .whole) :: vs) →
      CallOK L A u sym d b fty bg (#[rowE p] ++ rest) ws M₁)
    (hpre : ∀ M₁ ws, HInv M (cells156 sg.b sl.b b₁ b₂ bl j) M₁ →
      VRels (cells156 sg.b sl.b b₁ b₂ bl j) ws (.ptr (.blk b₂ 48 .whole) :: vs) → RowArg M₁ ws b₂ j 48 →
      Pre log ws M₁)
    (hsc : ∀ M₁ ws w log' M', HInv M (cells156 sg.b sl.b b₁ b₂ bl j) M₁ →
      VRels (cells156 sg.b sl.b b₁ b₂ bl j) ws (.ptr (.blk b₂ 48 .whole) :: vs) → Post log ws M₁ w log' M' →
      ScalarVal w)
    (bs : List BlockId)
    (hPK : ∀ M₁ ws w log' M', HInv M (cells156 sg.b sl.b b₁ b₂ bl j) M₁ →
      VRels (cells156 sg.b sl.b b₁ b₂ bl j) ws (.ptr (.blk b₂ 48 .whole) :: vs) → Post log ws M₁ w log' M' →
      ∃ cs, KeepsOn M₁ M' bs cs)
    (hI : I (.stmt (.expr (permsetCall r tF tFP rest fty tR ld lc p)) k A stk M, log))
    (h : ∀ M₁ m₁ ws w log' M' cs, HInv M (cells156 sg.b sl.b b₁ b₂ bl j) M₁ →
      VRels (cells156 sg.b sl.b b₁ b₂ bl j) ws (.ptr (.blk b₂ 48 .whole) :: vs) → RowArg M₁ ws b₂ j 48 →
      FrB true L m₁ A S M₁ → m₁.next = m₀.next → HeapFrame m₀ m₁ [] → HeapFrame M M₁ [] →
      (∃ f, M₁ = { M with ambChoice := f } ∧ m₁ = { m₀ with ambChoice := f }) → ChoiceMono M M₁ →
      Post log ws M₁ w log' M' → KeepsOn M₁ M' bs cs → FrB true L (overlay m₁ M' bs cs) A (forget S bs) M' →
      I (.stmt .null k A stk M', log') → Reach (openLTS L E') I W Q (.stmt .null k A stk M', log')) :
    Reach (openLTS L E') I W Q (.stmt (.expr (permsetCall r tF tFP rest fty tR ld lc p)) k A stk M, log) :=
  call156 (mm := 2) (v := 3) hIK hF hK hT hlg hll hlm hli hgl hloG hloL hloI hacc hlm' hli' hvm hvi hq hne hch hb
    ha ho rfl hs hs0 hp hA hk hf (by omega) (by omega) (by omega) hrest hvs hrb hS hstk hok hpre hsc bs hPK hI h

end

end VerifiedCC.Logic.VCG.Examples.CallArgHeapGraphRowEx
