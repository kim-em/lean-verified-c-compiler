/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.VCG.Examples.Check206
import TrackerTheorems.VCG.Examples.HeapOp
import TrackerTheorems.VCG.Examples.AmbToy

/-!
# naugraph.c:206's `ISELEMENT(active,split1)` through an ambiguous `active`

The premises `fix206NextH` (`Examples/CallNest.lean`) adds to `fix206Next`'s, where `active`
holds a raw ambiguous pointer whose class has no choice yet: the heap premises (`hE₁`, `hB1`)
from conditions on the memory, the passability premise (`hpq`) and the callee precondition's
memory premises (`hPM₁`, `hPM₃`) at a separate concrete memory. These are separate
premise-level fixtures; no one framed entry of `fix206NextH` is instantiated with all of them:

* `elem206` is nauty's `ISELEMENT(active,split1)` (the multi-word `ISELEMENT0`,
  `(active[split1 >> 6] & bit[split1 & 63]) != 0`), node by node the shape of naugraph.c:239's
  `ISELEMENT(active,cell1)` (`HeapOpEx.a239`) with `split1` for `cell1`; `refineCond_B1` checks
  that the frontend's tree of naugraph.c:206 has it as `D1`'s right operand (`fix206NextH`'s
  `B1`), and `hfrag206` puts it in the fragment (`hf₁`).
* `elem206_amb` states, on the memory after `split1 = hint` with `hint` `0` (its value at
  naugraph.c:206's first test, naugraph.c:204), conditions under which `active`'s cell is a
  heap pointer cell (`hE₁`), `pureVal` of `elem206` is `none` in the memory (`ptrVal` of the
  addition `active + (split1 >> 6)` is `none`; operationally the step `PtrAdd.ambZero` gives the
  raw ambiguity at index `0`) and `some` in the view (`hB1`). Its
  docstring lists the conditions; it is not a claim about a particular run of nauty.
* `hpq206` meets `hpq` at a concrete memory `m206` of two adjacent live blocks with the
  class of `q206 = .amb 0 1 0 .whole` uncommitted (`passable_amb_below`).
* `hPM206` meets `hPM₁` and `hPM₃` at `m206` for a callee precondition's memory part `PM206` of
  nauty's `nextelement` shape (`PtrTo` the upper block and `AmbJoin`), which depends on the
  choices and so is no fact of the blocks below `m206.next` alone: every real memory satisfying
  `HInv` from the memory after `split1 = hint` has only new `true` choices (`HeapFrame`) and keeps
  `AmbJoin` (`ambJoin_hInv`), and the callee's postcondition `R206` gives it after a return
  (`ambJoin_storeMem` for the store into `split1`). An `example` after it passes it as
  `fix206NextH`'s `hPM₁` and `hPM₃`, so it is checked against the rule's binder types.
-/

namespace VerifiedCC.Logic.VCG.Examples.Heap206Ex

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast
open VerifiedCC.Logic.VCG.Examples.HeapOpEx (tSet tPSet tCW tW tUL rd ptrVal_ptrAdd_amb pureVal_deref_none)

/-- `ISELEMENT0(active,split1)`, multi-word: `(active[split1 >> 6] & bit[split1 & 63]) != 0`. -/
abbrev elem206 (l₁ l₂ l₃ l₄ l₅ l₆ l₇ l₈ l₉ l₁₀ l₁₁ l₁₂ l₁₃ l₁₄ l₁₅ l₁₆ l₁₇ l₁₈ l₁₉ l₂₀ l₂₁ l₂₂ : SrcPos) :
    Ast.Expr :=
  .mk (.cmp .ne (.unsigned 64)
    (.mk (.arith .bitAnd (.unsigned 64)
      (.mk (.conv .lvalue (.mk (.deref (.mk (.ptrAdd (rd (.local "active") tPSet l₁ l₂)
          (.mk (.arith .shr (.signed 32) (rd (.local "split1") HeapOpEx.tI l₃ l₄)
            (.mk (.intConst 6) HeapOpEx.tI .rvalue l₅) false) HeapOpEx.tI .rvalue l₆) 8 false) tPSet .rvalue l₇) true)
          tSet .lvalue l₈) false false []) tSet .rvalue l₉)
      (.mk (.conv .lvalue (.mk (.deref (.mk (.ptrAdd
          (.mk (.conv .arrayDecay (.mk (.var (.global "bit" none)) (.mk (.array tCW (.fixed 64)) {} none) .lvalue l₁₀)
            false false []) (.mk (.pointer tCW) {} none) .rvalue l₁₁)
          (.mk (.arith .bitAnd (.signed 32) (rd (.local "split1") HeapOpEx.tI l₁₂ l₁₃)
            (.mk (.intConst 63) HeapOpEx.tI .rvalue l₁₄) false) HeapOpEx.tI .rvalue l₁₅) 8 false)
          (.mk (.pointer tCW) {} none) .rvalue l₁₆) true) tCW .lvalue l₁₇) false false [])
        tW .rvalue l₁₈) false) tUL .rvalue l₁₉)
    (.mk (.conv .usualArith (.mk (.intConst 0) HeapOpEx.tI .rvalue l₂₀) false false []) tUL .rvalue l₂₁) false)
    HeapOpEx.tI .rvalue l₂₂

theorem hfrag206 (l₁ l₂ l₃ l₄ l₅ l₆ l₇ l₈ l₉ l₁₀ l₁₁ l₁₂ l₁₃ l₁₄ l₁₅ l₁₆ l₁₇ l₁₈ l₁₉ l₂₀ l₂₁ l₂₂ : SrcPos) :
    HFrag (elem206 l₁ l₂ l₃ l₄ l₅ l₆ l₇ l₈ l₉ l₁₀ l₁₁ l₁₂ l₁₃ l₁₄ l₁₅ l₁₆ l₁₇ l₁₈ l₁₉ l₂₀ l₂₁ l₂₂) :=
  .cmp (.arith (.conv (.inl rfl) (.deref (.ptrAdd (.conv (.inl rfl) .var) (.arith (.conv (.inl rfl) .var) .intConst))))
    (.conv (.inl rfl) (.deref (.ptrAdd (.conv (.inr (.inl rfl)) .var) (.arith (.conv (.inl rfl) .var) .intConst)))))
    (.conv (.inr (.inr ⟨rfl, .int, rfl⟩)) .intConst)

set_option maxRecDepth 200000 in
/-- **The frontend's naugraph.c:206 condition has `elem206` as `D1`'s right operand**
(`refineCond_eq` with `B1` fixed). -/
theorem refineCond_B1 : ∃ (l₁ l₂ l₃ l₄ l₅ l₆ lt lo lo' l lv las l0 lg lv' las' l0' lg' lv₁ las₁ lcm
    lc lc' ld₁ ld₂ ld₁' ld₂' la₁ la₂ la₃ la₁' la₂' la₃' lm₁ lm₂ lm₁' lm₂' lb lb' ln₁ ln₂
    e₁ e₂ e₃ e₄ e₅ e₆ e₇ e₈ e₉ e₁₀ e₁₁ e₁₂ e₁₃ e₁₄ e₁₅ e₁₆ e₁₇ e₁₈ e₁₉ e₂₀ e₂₁ e₂₂ : SrcPos) (H : Ast.Expr),
    CallEx.refineCond = some (CallEx.cond206Next false l₁ l₂ l₃ l₄ l₅ l₆ lt lo lo' l lv₁ las₁ lcm lv las l0 lg lv'
      las' l0' lg' lc lc' H (elem206 e₁ e₂ e₃ e₄ e₅ e₆ e₇ e₈ e₉ e₁₀ e₁₁ e₁₂ e₁₃ e₁₄ e₁₅ e₁₆ e₁₇ e₁₈ e₁₉ e₂₀ e₂₁ e₂₂)
      ld₁ ld₂ ld₁' ld₂' la₁ la₂ la₃ la₁' la₂' la₃' lm₁ lm₂ lm₁' lm₂' lb lb' ln₁ ln₂) :=
  ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩

/-- The one heap pointer cell: `active`'s slot (block `ab`) holding `.amb b₁ b₂ i .whole`,
which points to the start of `b₂`. -/
abbrev cells206 (ab b₁ b₂ : BlockId) (i : Nat) : List HCell := [⟨ab, 0, .amb b₁ b₂ i .whole, b₂, 0⟩]

/-- `pureVal` of an arithmetic operation whose left operand's `pureVal` is `none` is `none`. -/
theorem pureVal_arith_none {X : Ctx} {m : Mem} {o : ArithOp} {k : ArithKind} {a b : Ast.Expr} {f : Bool}
    {ty : QualType} {cat : ValueCat} {l : SrcPos} (h : pureVal X m a = none) :
    pureVal X m (.mk (.arith o k a b f) ty cat l) = none := by
  simp only [pureVal, h]
  split <;> simp

/-- `pureVal` of a comparison whose left operand's `pureVal` is `none` is `none`. -/
theorem pureVal_cmp_none_l {X : Ctx} {m : Mem} {o : CmpOp} {k : CmpKind} {a b : Ast.Expr} {fe : Bool}
    {ty : QualType} {cat : ValueCat} {l : SrcPos} (h : pureVal X m a = none) :
    pureVal X m (.mk (.cmp o k a b fe) ty cat l) = none := by
  simp only [pureVal, h]
  split <;> simp

section
variable {L : Linked} {heap : Bool} {m₁ : Mem} {A : Act} {S : List Scope} {M : Mem}

/-- **naugraph.c:206's `ISELEMENT(active,split1)` with `active` holding an ambiguous
pointer**, the conditions stated on the memory `M` after `split1 = hint` (`hint` `0`), over a
frame: `active`'s slot holds the raw `.amb b₁ b₂ i .whole`, `b₁ ≠ b₂`, its class has no choice
yet in `M`, `b₂` is a live object of at least 8 bytes whose first `set` word `w` is
initialized, `split1`'s slot holds `0`, `bit` is the unit's global array of `const setword`
(not `volatile`), resolving to a block that passes the decay's check, whose first word `bv`
is initialized, and `set` and `setword` have the 8-byte layout. Nothing is asked of `b₁`.
`active`'s cell is a heap pointer cell (`HCells`), `pureVal` of `elem206` is `none` in `M`
(`ptrVal` of the addition is `none`: `addPtr` refuses the raw ambiguous pointer), and it is
`some z` in the view. -/
theorem elem206_amb (hF : FrB heap L m₁ A S M) {sa s : Slot} {b₁ b₂ : BlockId} {i : Nat}
    (hla : look S "active" = some sa) (hlaya : sa.lay = .ptr) (hva : sa.v = .ptr (.amb b₁ b₂ i .whole))
    (hloa : LayOK L A tPSet .ptr) (hne : b₁ ≠ b₂) (hch : M.choiceOf i = none)
    {blk : Block} (hb : M.blocks b₂ = some blk) (hal : blk.alive = true) (hobj : blk.isObject = true)
    (hsz : 8 ≤ blk.size) {w : Int} (hw : cellValAt M b₂ 0 8 false 8 = some w)
    (hl : look S "split1" = some s) (hlay : s.lay = .int 4 true 4) (hv : s.v = .int 0)
    (hlo : LayOK L A HeapOpEx.tI (.int 4 true 4))
    (hacc : accessOf L.target (L.enums A.unit) tSet = some (.int 8 false, 8))
    {P : Program} {g : GlobalVar} {len : ArrayLen} {qb : Quals} {an : Option String} {bb : BlockId} {bblk : Block}
    (hu : L.units[A.unit]? = some P) (hg : P.globals.toList.find? (·.symbol == "bit") = some g)
    (hgt : g.type = .mk (.array tCW len) qb an) (hqb : qb.volatile = false)
    (hres : L.resolve A.unit "bit" = some bb) (hbb : M.blocks bb = some bblk)
    (hok : DecayOK bblk 0 (max ({} : Quals).align (arrayExtent L.target (L.prog A.unit) (.array tCW (.fixed 64))).2))
    (hcw : accessOf L.target (L.enums A.unit) tCW = some (.int 8 false, 8))
    {bv : Int} (hbit : cellValAt M bb 0 8 false 8 = some bv)
    (l₁ l₂ l₃ l₄ l₅ l₆ l₇ l₈ l₉ l₁₀ l₁₁ l₁₂ l₁₃ l₁₄ l₁₅ l₁₆ l₁₇ l₁₈ l₁₉ l₂₀ l₂₁ l₂₂ : SrcPos) :
    HCells M (cells206 sa.b b₁ b₂ i) ∧
      pureVal ⟨L, A⟩ M (elem206 l₁ l₂ l₃ l₄ l₅ l₆ l₇ l₈ l₉ l₁₀ l₁₁ l₁₂ l₁₃ l₁₄ l₁₅ l₁₆ l₁₇ l₁₈ l₁₉ l₂₀ l₂₁ l₂₂) = none ∧
      ∃ z, pureVal ⟨L, A⟩ (hview M (cells206 sa.b b₁ b₂ i))
        (elem206 l₁ l₂ l₃ l₄ l₅ l₆ l₇ l₈ l₉ l₁₀ l₁₁ l₁₂ l₁₃ l₁₄ l₁₅ l₁₆ l₁₇ l₁₈ l₁₉ l₂₀ l₂₁ l₂₂) = some z := by
  have hq : ptrCellAt M sa.b 0 8 = some (.amb b₁ b₂ i .whole) := by
    obtain ⟨hs, -⟩ := lookL_mem hla
    have h := hF.base.slots sa (by simpa [flat] using hs)
    have hva' := h.val
    rw [hlaya] at hva'; rw [hva] at hva'
    exact hva'.1
  have ha₂ : M.aliveB b₂ = true := by simp only [Mem.aliveB, hb]; exact hal
  have hs₂ : 0 < M.blockSize b₂ := by simp only [Mem.blockSize, hb]; omega
  have hE : HCells M (cells206 sa.b b₁ b₂ i) := by
    intro c hc
    simp only [cells206, List.mem_cons, List.not_mem_nil, or_false] at hc
    subst hc
    exact ⟨hq, .inr ⟨rfl, b₁, i, hne, rfl, hch⟩, ha₂, hs₂⟩
  have hE' : ∀ c ∈ cells206 sa.b b₁ b₂ i, ptrCellAt M c.sb c.so 8 = some c.q := fun c hc => (hE c hc).1
  have hD : HDisj (cells206 sa.b b₁ b₂ i) := by
    intro c hc d hd _ _ _
    simp only [cells206, List.mem_cons, List.not_mem_nil, or_false] at hc hd
    subst hc hd; exact ⟨rfl, rfl⟩
  -- `split1` reads `0`, in the memory and in the view.
  have hsp : readVal ⟨L, A⟩ (hview M (cells206 sa.b b₁ b₂ i)) (.local "split1") HeapOpEx.tI = some 0 :=
    readVal_to_hview hE' (hF.readVal hl hlay hv hlo)
  -- `active`'s pointer: the raw ambiguity in the memory, the start of `b₂` in the view.
  have hpm : VerifiedCC.Logic.ptrVal ⟨L, A⟩ M (rd (.local "active") tPSet l₁ l₂) = some (.amb b₁ b₂ i .whole) :=
    hF.ptrVal_at hla hloa hq
  have hpv : VerifiedCC.Logic.ptrVal ⟨L, A⟩ (hview M (cells206 sa.b b₁ b₂ i)) (rd (.local "active") tPSet l₁ l₂) =
      some (.blk b₂ 0 .whole) :=
    hF.ptrVal_at hla hloa (ptrCellAt_hview_lit hD (c := ⟨sa.b, 0, .amb b₁ b₂ i .whole, b₂, 0⟩) (by simp) hq)
  -- `split1 >> 6` and `split1 & 63` are `0` in the view.
  have hi₁ : pureVal ⟨L, A⟩ (hview M (cells206 sa.b b₁ b₂ i))
      (.mk (.arith .shr (.signed 32) (rd (.local "split1") HeapOpEx.tI l₃ l₄)
        (.mk (.intConst 6) HeapOpEx.tI .rvalue l₅) false) HeapOpEx.tI .rvalue l₆) = some 0 := by
    simp only [pureVal, hsp]; rfl
  have hi₂ : pureVal ⟨L, A⟩ (hview M (cells206 sa.b b₁ b₂ i))
      (.mk (.arith .bitAnd (.signed 32) (rd (.local "split1") HeapOpEx.tI l₁₂ l₁₃)
        (.mk (.intConst 63) HeapOpEx.tI .rvalue l₁₄) false) HeapOpEx.tI .rvalue l₁₅) = some 0 := by
    simp only [pureVal, hsp]; rfl
  -- `active[0]` in the view is `w`.
  have hbv : (hview M (cells206 sa.b b₁ b₂ i)).blocks b₂ = some (wblk (cells206 sa.b b₁ b₂ i) b₂ blk) := by
    rw [hview_blocks, hb]; rfl
  have hpa₀ := ptrVal_ptrAdd (sz := 8) (pt := tPSet) (cat := .rvalue) (l := l₇) hpv hi₁ hbv hal hobj
    (Nat.zero_le _) (Int.le_refl _) (by simp)
  have hpa : VerifiedCC.Logic.ptrVal ⟨L, A⟩ (hview M (cells206 sa.b b₁ b₂ i))
      (.mk (.ptrAdd (rd (.local "active") tPSet l₁ l₂) (.mk (.arith .shr (.signed 32)
        (rd (.local "split1") HeapOpEx.tI l₃ l₄) (.mk (.intConst 6) HeapOpEx.tI .rvalue l₅) false)
        HeapOpEx.tI .rvalue l₆) 8 false) tPSet .rvalue l₇) = some (.blk b₂ 0 .whole) := by
    rw [hpa₀]; rfl
  have hx := pureVal_derefInt (f₁ := false) (f₂ := false) (rp := []) (ty := tSet) (cat := .rvalue) (l' := l₉)
    (sb := true) (l := l₈) rfl (by simp [volFree, namedObj, ptrObj, rd]) hpa hacc
  rw [cellValAt_to_hview hE' hw] at hx
  -- `bit[0]` in the view is `bv`.
  have hbb' : (hview M (cells206 sa.b b₁ b₂ i)).blocks bb = some (wblk (cells206 sa.b b₁ b₂ i) bb bblk) := by
    rw [hview_blocks, hbb]; rfl
  have hy := pureVal_globalElem (X := ⟨L, A⟩) (m := hview M (cells206 sa.b b₁ b₂ i)) (f₃ := false) (f₄ := false)
    (rp := []) (ty := tW) (cat := .rvalue) (l₄ := l₁₈) (l₃ := l₁₇) (sb := true) (pt' := .mk (.pointer tCW) {} none)
    (l₂ := l₁₆) (sz := 8) (f₁ := false) (f₂ := false) (rp₂ := []) (pt := .mk (.pointer tCW) {} none) (l₁ := l₁₁)
    (l := l₁₀) (t := .mk (.array tCW (.fixed 64)) {} none) hu hg hgt hqb rfl rfl hres hbb'
    (by rw [decayExtent_arrayVar rfl]; simpa [DecayOK, wblk, BlkAligned, Block.isObject, QualType.quals, QualType.ty] using hok)
    hi₂ (Int.le_refl _) (by simp) rfl hcw
  rw [show ((0 : Int) * ((8 : Nat) : Int)).toNat = 0 from rfl, cellValAt_to_hview hE' hbit] at hy
  refine ⟨hE, ?_, ?_⟩
  · have hn := ptrVal_ptrAdd_amb (i := .mk (.arith .shr (.signed 32) (rd (.local "split1") HeapOpEx.tI l₃ l₄)
      (.mk (.intConst 6) HeapOpEx.tI .rvalue l₅) false) HeapOpEx.tI .rvalue l₆) (sz := 8) (sub := false)
      (ty := tPSet) (cat := .rvalue) (l := l₇) hpm (by simp [hch])
    have hd := pureVal_deref_none (sb := true) (t := tSet) (ty := tSet) (cat := .rvalue) (l := l₈) (l' := l₉)
      (f₁ := false) (f₂ := false) (rp := []) hn
    exact pureVal_cmp_none_l (pureVal_arith_none hd)
  · simp only [pureVal, Ast.Expr.ty] at hx hy ⊢
    simp only [hx, hy]
    exact ⟨_, rfl⟩

end

/-! ### `hpq` at a concrete memory -/

/-- Two adjacent live blocks `0` and `1` (`AmbToy.m₀`'s), the class of every ambiguity
uncommitted. -/
def m206 : Mem := { AmbToy.m₀ with ambChoice := fun _ => none }

/-- `active`'s ambiguous pointer: one past the end of block `0`, or the start of block `1`. -/
abbrev q206 : Ptr := .amb 0 1 0 .whole

/-- **`fix206NextH`'s `hpq` at `m206`**, frame entry memory and entry memory both `m206`:
`q206`'s class has no choice at entry, and `q206` is passable at every memory keeping blocks
`0` and `1`. -/
theorem hpq206 : m206.choiceOf 0 = none ∧ ∀ M, CallEx.AgreeBelow m206 m206 M → Passable M (.ptr q206) := by
  refine ⟨rfl, fun M hag => CallEx.passable_amb_below (show 0 < 2 by decide) (show 1 < 2 by decide) ?_ ?_ hag⟩
  · exact ⟨AmbToy.blkLo, rfl, rfl⟩
  · exact ⟨AmbToy.blkHi, rfl, rfl⟩

/-! ### `hPM₁` and `hPM₃` for an ambiguous `active` -/

/-- **The callee's precondition's memory part at `q206`**, the shape of nauty's `nextelement`
Pre: `q206` points to the start of block `1`, and its ambiguity may join the memory
(`AmbJoin`, the ambiguities of `[.ptr q206]`, which are those of every argument list
`[.ptr q206, .int _, .int _]`). -/
def PM206 (M : Mem) : Prop := PtrTo M q206 1 0 ∧ AmbJoin M (ValsAmb [.ptr q206])

/-- **A callee postcondition for the fixture**: the callee leaves `q206`'s class uncommitted or
committed to the upper block, and `q206`'s ambiguity may still join its return memory. -/
def R206 : List Event → List Val → Mem → Val → List Event → Mem → Prop :=
  fun _ _ _ _ _ M => M.choiceOf 0 ≠ some false ∧ AmbJoin M (ValsAmb [.ptr q206])

/-- `PtrTo M q206 1 0` in every memory `M` whose class of `0` is not committed to the lower
block. -/
theorem ptrTo206 {M : Mem} (h : M.choiceOf 0 ≠ some false) : PtrTo M q206 1 0 := by
  cases hc : M.choiceOf 0 with
  | none => exact .inr ⟨rfl, 0, 0, by decide, rfl, hc⟩
  | some c =>
    cases c with
    | false => exact absurd hc h
    | true => left; simp [Mem.norm, hc]

/-- An integer store keeps the choices. -/
theorem storeMem_choiceOf (m : Mem) (b : BlockId) (n : Nat) (v : Int) (i : Nat) :
    (storeMem m b n v).choiceOf i = m.choiceOf i := by
  unfold storeMem; split <;> rfl

/-- **`AmbJoin` is kept in every real memory satisfying `HInv`**: such a memory is the entry
memory with another choice table (`HInv.eq`), and `AmbJoin` does not read the choice table. -/
theorem ambJoin_hInv {m₀ M : Mem} {E : List HCell} {X : BlockId → BlockId → Nat → Prop} (h : HInv m₀ E M)
    (hj : AmbJoin m₀ X) : AmbJoin M X := by
  obtain ⟨f, rfl⟩ := h.eq
  exact hj

/-- **`AmbJoin` is kept by an integer store**: it writes no fragment, and keeps the classes, the
next identifier and every block's size and address. -/
theorem ambJoin_storeMem {M : Mem} {X : BlockId → BlockId → Nat → Prop} (hj : AmbJoin M X) (b : BlockId)
    (n : Nat) (v : Int) : AmbJoin (storeMem M b n v) X := by
  rw [storeMem_eq_setMem]
  exact AmbJoin.sub hj (by simp) (by simp) (KeepsAddr.setMem _ _ _ _) fun _ _ _ ha =>
    (AmbAt.setMem ha).resolve_right (BytesAmb.none (by simp) _ _ _)

/-- **`fix206NextH`'s `hPM₁` and `hPM₃` at `m206`**, for the ambiguous `q206 = .amb 0 1 0 .whole`
(`0 ≠ 1`), with `PM206` the callee's precondition's memory part and `R206` its postcondition, any
`split1` block `sb`, hint `zh`, cells `Eh`, log and arguments: at every memory satisfying `HInv`
from the memory after `split1 = hint`, that memory itself included (`hPM₁`: `HeapFrame` makes every
new choice `true`, and `AmbJoin` does not read the choices), and after each negative return of the
callee from one in a sound memory and the store into `split1` (`hPM₃`, from `R206`). `PM206` holds at `m206`, and it is not a fact of the blocks
below `m206.next` alone: a memory with the same blocks has `q206` one past the end of block `0`. -/
theorem hPM206 {sb : BlockId} {zh : Int} {Eh : List HCell} {log : List Event} {vs₂ : List Val} :
    (∀ M₁, HInv (storeMem m206 sb 4 zh) Eh M₁ → PM206 M₁) ∧
    (∀ M₁, HInv (storeMem m206 sb 4 zh) Eh M₁ → ∀ lg Mr z, CallEx.KPost R206 log vs₂ M₁ (.int z) lg Mr →
      MemOK Mr → z < 0 → PM206 (storeMem Mr sb 4 z)) ∧
    PM206 m206 ∧
    ¬ ∀ M M', PM206 M → (∀ b, b < m206.next → M'.blocks b = M.blocks b) → PM206 M' := by
  have hj : AmbJoin m206 (ValsAmb [.ptr q206]) := by
    rintro b₁ b₂ j ⟨v, hv, hh⟩
    simp only [List.mem_singleton] at hv; subst hv
    obtain ⟨_, he⟩ := hh
    cases he
    refine ⟨by decide, fun b₁' b₂' j' ha _ => ?_, by decide, AmbToy.blkLo, AmbToy.blkHi, 4096, rfl, rfl, rfl, rfl⟩
    rcases ha with (⟨b, blk, i, s, k, hb, -, -, -, hc⟩ | ⟨c, hc, -⟩ | ⟨f, h, cs, hf, -⟩) | ⟨v, hv, hh⟩
    · simp only [m206, AmbToy.m₀] at hb
      split at hb
      · cases hb; cases hc
      · split at hb
        · cases hb; cases hc
        · cases hb
    · simp [m206, AmbToy.m₀, Mem.empty] at hc
    · simp [m206, AmbToy.m₀, Mem.empty] at hf
    · simp only [List.mem_singleton] at hv; subst hv
      obtain ⟨_, he⟩ := hh
      cases he
      exact ⟨rfl, rfl⟩
  have h0 : PM206 m206 := ⟨ptrTo206 (by simp [m206, Mem.choiceOf]), hj⟩
  refine ⟨fun M₁ hI => ⟨ptrTo206 ?_, ambJoin_hInv hI (ambJoin_storeMem hj _ _ _)⟩,
    fun M₁ _ lg Mr z hpo _ _ => ⟨ptrTo206 (by rw [storeMem_choiceOf]; exact hpo.2.2.1),
      ambJoin_storeMem hpo.2.2.2 _ _ _⟩, h0, fun hb => ?_⟩
  · rcases hI.frame.choice 0 with e | ⟨-, t⟩
    · rw [e, storeMem_choiceOf]; simp [m206, Mem.choiceOf]
    · rw [t]; simp
  · have h := (hb m206 { m206 with ambChoice := fun _ => some false } h0 fun _ _ => rfl).1
    rcases h with h | ⟨-, b₁', i', -, he, hc⟩
    · simp [Mem.norm, Mem.choiceOf] at h
    · cases he; simp [Mem.choiceOf] at hc

/-- `hPM206` is `fix206NextH`'s `hPM₁` and `hPM₃` at `m206`, `PM206`, `R206` and `q206`: the rule
applied to them elaborates, so a change of the rule's binders that `hPM206` does not meet fails
here. -/
example (log : List Event) (s : Slot) (zm : Int) (fc : Nat → Int) (zn zh z₁ : Int) (Eh : List HCell) :=
  @CallEx.fix206NextH (m₀ := m206) (PM := PM206) (R := R206) (q := q206) (log := log) (s := s) (zm := zm)
    (fc := fc) (zn := zn) (zh := zh) (z₁ := z₁) (Eh := Eh)
    (hPM₁ := fun _ _ => (hPM206 (log := log) (vs₂ := [])).1) (hPM₃ := fun _ _ => hPM206.2.1)

end VerifiedCC.Logic.VCG.Examples.Heap206Ex
