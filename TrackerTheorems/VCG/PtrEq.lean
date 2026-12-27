/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.VCG.FrameObs
import TrackerTheorems.VCG.ReachVCG

/-!
# Pointer equality in conditions, over the frame

`condVal` gives `p == q` and `p != q` the outcome `Mem.PtrEq` determines
(`ptrEqVal`, `VerifiedCCLogic/Cond.lean`): one live block, the offsets
compared; a pointer into a live block and null, unequal, if the block is
not at address 0 (`nonNullB`); two distinct live blocks kept apart
(`apartB`), unequal; an ambiguous pointer and null, unequal, if both
blocks are alive and not at address 0 (`ambNonNullB`; its `c_val` rules
are in `VCG/AmbNull.lean`); two integer addresses, compared. A memory with a
consistent placement has `nonNullB` for every block (`MemOK.nonNullB`),
and `apartB` for pointers strictly inside two distinct live blocks
(`MemOK.apartB`); a frame's memory has one (`Fr0.ok`), so over the frame
`c_side` discharges `nonNullB` (`Fr.nonNullB`). Outside a frame, `Kept`
does not keep `MemOK`: there `nonNullB` is a premise to prove.

* The `c_val` lemmas: `condVal` of `==`/`!=` (`cv_ptrEq`, `cv_ptrNe`), `!`,
  `&&`, `||` over the truths of their operands (`opVal`: a condition's
  value, or a pointer's truth, `ptrTruthVal`, as for `p && p->next` and a
  function pointer `dispatch.refine1 && ..`), `ptrEqVal`'s cases, and
  `ptrVal` of `NULL` (`nullToPointer`).
* The frame rules: `vcg_iteC`, `vcg_whileC`, `vcg_retC` (`Exec`) and
  `reach_vcg_iteC`, `reach_vcg_whileC`, `reach_vcg_retC` (`Reach`), whose
  continuations take the frame after the condition's observations, the
  entry memory with constraints added (`Fr.observed`, `addCons`).
-/

namespace VerifiedCC.Logic.VCG

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast
  TrackerTheorems.Run

/-! ### What a consistent placement gives -/

/-- **No block of a memory with a consistent placement is at address 0**
(`Mem.Consistent` puts every block at a positive address, and at its
revealed one). -/
theorem _root_.VerifiedCC.Logic.MemOK.nonNullB {m : Mem} (h : MemOK m) (b : BlockId) (o : Nat) : VerifiedCC.Logic.nonNullB m b o = true := by
  obtain ⟨pl, hpl⟩ := h.minv.consistent
  unfold VerifiedCC.Logic.nonNullB
  cases hb : m.blocks b with
  | none => rfl
  | some blk =>
    cases ha : blk.addr with
    | none => simp [ha]
    | some a =>
      have h1 := (hpl.1 b blk hb).2.1
      have h2 := (hpl.1 b blk hb).2.2.2 a ha
      simp [ha]; omega

/-- **Pointers strictly inside two distinct live blocks of a memory with a
consistent placement are kept apart** (`apartB`: live blocks have not
died, `MInv.died`, so their lifetimes overlap, and `Mem.Consistent`
places their revealed addresses apart). -/
theorem _root_.VerifiedCC.Logic.MemOK.apartB {m : Mem} (h : MemOK m) {b₁ b₂ : BlockId} {o₁ o₂ : Nat} {k₁ k₂ : Block} (hne : b₁ ≠ b₂)
    (h₁ : m.blocks b₁ = some k₁) (h₂ : m.blocks b₂ = some k₂) (ha₁ : k₁.alive = true) (ha₂ : k₂.alive = true)
    (hs₁ : o₁ < k₁.size) (hs₂ : o₂ < k₂.size) : VerifiedCC.Logic.apartB m b₁ o₁ b₂ o₂ = true := by
  obtain ⟨pl, hpl⟩ := h.minv.consistent
  have hd₁ := h.minv.died b₁ k₁ h₁ ha₁
  have hd₂ := h.minv.died b₂ k₂ h₂ ha₂
  have hov₁ : overlapB k₁ k₂ = true := by simp [overlapB, hd₂]
  have hov₂ : overlapB k₂ k₁ = true := by simp [overlapB, hd₁]
  have hdis := hpl.2.1 _ _ _ _ hne h₁ h₂ (overlapB_iff.mp hov₁) (overlapB_iff.mp hov₂)
  unfold VerifiedCC.Logic.apartB
  simp only [h₁, h₂, ha₁, ha₂, hov₁, hov₂, hs₁, hs₂, decide_true, Bool.and_true, Bool.true_and]
  cases e₁ : k₁.addr with
  | none => simp [hne]
  | some a₁ =>
    cases e₂ : k₂.addr with
    | none => simp [hne]
    | some a₂ =>
      have p₁ : pl b₁ = a₁ := (hpl.1 b₁ k₁ h₁).2.2.2 a₁ e₁
      have p₂ : pl b₂ = a₂ := (hpl.1 b₂ k₂ h₂).2.2.2 a₂ e₂
      rw [p₁, p₂] at hdis
      simp [hne]; omega

section
variable {L : Linked} {heap : Bool} {m₀ : Mem} {A : Act} {S : List Scope} {M : Mem}

theorem FrB.nonNullB (hF : FrB heap L m₀ A S M) (b : BlockId) (o : Nat) : VerifiedCC.Logic.nonNullB M b o = true :=
  hF.base.ok.nonNullB b o

theorem FrB.apartB (hF : FrB heap L m₀ A S M) {b₁ b₂ : BlockId} {o₁ o₂ : Nat} {k₁ k₂ : Block} (hne : b₁ ≠ b₂)
    (h₁ : M.blocks b₁ = some k₁) (h₂ : M.blocks b₂ = some k₂) (ha₁ : k₁.alive = true) (ha₂ : k₂.alive = true)
    (hs₁ : o₁ < k₁.size) (hs₂ : o₂ < k₂.size) : VerifiedCC.Logic.apartB M b₁ o₁ b₂ o₂ = true :=
  hF.base.ok.apartB hne h₁ h₂ ha₁ ha₂ hs₁ hs₂

/-- **A slot's block is alive** (and unshared), the frame's slots being in
blocks its chain pushed and has not freed (`Chain.live`): the `isAlive`
premise of `pe_same`, `pe_nullR`, … for a pointer into a slot. -/
theorem FrB.isAlive_slot (hF : FrB heap L m₀ A S M) {x : String} {s : Slot} (hl : look S x = some s) :
    M.isAlive s.b := by
  obtain ⟨c, k, hck, h1, h2⟩ := hF.base.live s (lookL_mem hl).1
  exact (hF.base.chain.live hck h1 h2).1
end

macro_rules | `(tactic| c_side_ext) => `(tactic| exact FrB.nonNullB (by assumption) _ _)

/-! ### `c_val` lemmas -/

section
variable {X : Ctx} {m : Mem}

/-- `NULL`: a null pointer constant converted to a pointer type
(`Conv.nullInt`). -/
@[c_val] theorem pv_null {e : Ast.Expr} {cst fe : Bool} {rp : List ConvKind} {ty : QualType} {cat : ValueCat}
    {loc : SrcPos} (hd : ptrDst ty.ty = true) (h : pureVal X m e = some 0) :
    ptrVal X m (.mk (.conv .nullToPointer e cst fe rp) ty cat loc) = some (.addr 0) := by
  have hp : ptrVal X m e = none := by
    cases hq : ptrVal X m e with
    | none => rfl
    | some q => exact (pureVal_ptrVal h hq).elim
  simp [ptrVal, hp, hd, h]

/-- A pointer converted by `nullToPointer` (`Conv.nullPtr`: `(T *)(void *)0`). -/
@[c_val] theorem pv_nullPtr {e : Ast.Expr} {cst fe : Bool} {rp : List ConvKind} {ty : QualType} {cat : ValueCat}
    {loc : SrcPos} {p : Ptr} (hd : ptrDst ty.ty = true) (h : ptrVal X m e = some p) :
    ptrVal X m (.mk (.conv .nullToPointer e cst fe rp) ty cat loc) = some p := by
  simp [ptrVal, h, hd]

/-- **`p == q`** (C17 6.5.9p6), the outcome `ptrEqVal` gives. -/
@[c_val] theorem cv_ptrEq {a b : Ast.Expr} {fe : Bool} {ty : QualType} {cat : ValueCat} {loc : SrcPos} {p q : Ptr}
    {r : Bool} (ha : ptrVal X m a = some p) (hb : ptrVal X m b = some q) (hr : ptrEqVal m p q = some r) :
    condVal X m (.mk (.cmp .eq .pointer a b fe) ty cat loc) = some (if r then 1 else 0) := by
  rw [condVal_ptrEq (.inl rfl) ha hb hr]; cases r <;> rfl

/-- **`p != q`** (C17 6.5.9p3). -/
@[c_val] theorem cv_ptrNe {a b : Ast.Expr} {fe : Bool} {ty : QualType} {cat : ValueCat} {loc : SrcPos} {p q : Ptr}
    {r : Bool} (ha : ptrVal X m a = some p) (hb : ptrVal X m b = some q) (hr : ptrEqVal m p q = some r) :
    condVal X m (.mk (.cmp .ne .pointer a b fe) ty cat loc) = some (if r then 0 else 1) := by
  rw [condVal_ptrEq (.inr rfl) ha hb hr]; cases r <;> rfl

attribute [c_val_low] condVal_of_pureVal

/-- `!a` (C17 6.5.3.3p5). -/
@[c_val] theorem cv_logNot {a : Ast.Expr} {ty : QualType} {cat : ValueCat} {loc : SrcPos} {x : Int}
    (h : opVal X m a = some x) : condVal X m (.mk (.logNot a) ty cat loc) = some (if x = 0 then 1 else 0) := by
  simp only [opVal] at h; simp only [condVal, h]; rfl

/-- `a && b` with `a` 0 (C17 6.5.13p4). -/
theorem condVal_logAnd0 {a b : Ast.Expr} {ty : QualType} {cat : ValueCat} {loc : SrcPos}
    (h : opVal X m a = some 0) : condVal X m (.mk (.logAnd a b) ty cat loc) = some 0 := by
  simp only [opVal] at h; simp only [condVal, h]; rfl

/-- `a && b` (C17 6.5.13p3). -/
theorem condVal_logAnd {a b : Ast.Expr} {ty : QualType} {cat : ValueCat} {loc : SrcPos} {x y : Int}
    (ha : opVal X m a = some x) (hb : opVal X m b = some y) :
    condVal X m (.mk (.logAnd a b) ty cat loc) = some (if x = 0 then 0 else if y = 0 then 0 else 1) := by
  simp only [opVal] at ha hb; simp only [condVal, ha]
  by_cases hx : x = 0
  · simp [hx]
  · simp only [hx, ↓reduceIte, hb]; rfl

/-- `a || b` with `a` nonzero (C17 6.5.14p4). -/
theorem condVal_logOr1 {a b : Ast.Expr} {ty : QualType} {cat : ValueCat} {loc : SrcPos} {x : Int}
    (h : opVal X m a = some x) (hx : x ≠ 0) : condVal X m (.mk (.logOr a b) ty cat loc) = some 1 := by
  simp only [opVal] at h; simp [condVal, h, hx]

/-- `a || b` (C17 6.5.14p3). -/
theorem condVal_logOr {a b : Ast.Expr} {ty : QualType} {cat : ValueCat} {loc : SrcPos} {x y : Int}
    (ha : opVal X m a = some x) (hb : opVal X m b = some y) :
    condVal X m (.mk (.logOr a b) ty cat loc) = some (if x = 0 then (if y = 0 then 0 else 1) else 1) := by
  simp only [opVal] at ha hb; simp only [condVal, ha]
  by_cases hx : x = 0
  · simp only [hx, ↓reduceIte, hb]; rfl
  · simp [hx]

end

/-- **The rest of `a && b`** once `a` has the value `x`: 0 when `x` is 0,
`b` not looked at (C17 6.5.13p4); otherwise `b`'s truth. A `c_val` head,
so that `a`'s value is computed once, before the rules for the rest. -/
def andRest (X : Ctx) (m : Mem) (x : Int) (b : Ast.Expr) : Option Int :=
  if x = 0 then some 0 else (opVal X m b).map fun y => if y = 0 then 0 else 1

/-- **The rest of `a || b`** once `a` has the value `x`: 1 when `x` is
nonzero, `b` not looked at (C17 6.5.14p4); otherwise `b`'s truth. -/
def orRest (X : Ctx) (m : Mem) (x : Int) (b : Ast.Expr) : Option Int :=
  if x = 0 then (opVal X m b).map (fun y => if y = 0 then 0 else 1) else some 1

section
variable {X : Ctx} {m : Mem}

/-- `a && b` (C17 6.5.13p3-4): `a`'s value, then the rest (`andRest`). -/
@[c_val] theorem cv_logAnd {a b : Ast.Expr} {ty : QualType} {cat : ValueCat} {loc : SrcPos} {x r : Int}
    (ha : opVal X m a = some x) (h : andRest X m x b = some r) :
    condVal X m (.mk (.logAnd a b) ty cat loc) = some r := by
  unfold andRest at h
  by_cases hx : x = 0
  · subst hx; simp only [↓reduceIte, Option.some.injEq] at h; subst h; exact condVal_logAnd0 ha
  · rcases hb : opVal X m b with _ | y <;> simp [hx, hb] at h
    rw [condVal_logAnd ha hb]; simp [hx, ← h]

/-- `a` 0: the rest is 0, `b` not looked at. Tried first: its side
condition `x = 0`, when `x` is a numeral other than 0, rejects it. -/
@[c_val] theorem ar_zero {b : Ast.Expr} {x : Int} (hx : x = 0) : andRest X m x b = some 0 := by
  subst hx; simp [andRest]

/-- `b`'s truth. -/
@[c_val] theorem ar_val {b : Ast.Expr} {x y : Int} (hb : opVal X m b = some y) :
    andRest X m x b = some (if x = 0 then 0 else if y = 0 then 0 else 1) := by
  unfold andRest; by_cases hx : x = 0 <;> simp [hx, hb]

/-- `a || b` (C17 6.5.14p3-4): `a`'s value, then the rest (`orRest`). -/
@[c_val] theorem cv_logOr {a b : Ast.Expr} {ty : QualType} {cat : ValueCat} {loc : SrcPos} {x r : Int}
    (ha : opVal X m a = some x) (h : orRest X m x b = some r) :
    condVal X m (.mk (.logOr a b) ty cat loc) = some r := by
  unfold orRest at h
  by_cases hx : x = 0
  · rcases hb : opVal X m b with _ | y <;> simp [hx, hb] at h
    rw [condVal_logOr ha hb]; simp [hx, ← h]
  · simp only [hx, ↓reduceIte, Option.some.injEq] at h; subst h; exact condVal_logOr1 ha hx

/-- `a` nonzero: the rest is 1, `b` not looked at. Tried first: its side
condition `x ≠ 0`, when `x` is the numeral 0, rejects it. -/
@[c_val] theorem or_nz {b : Ast.Expr} {x : Int} (hx : x ≠ 0) : orRest X m x b = some 1 := by
  simp [orRest, hx]

/-- `b`'s truth. -/
@[c_val] theorem or_val {b : Ast.Expr} {x y : Int} (hb : opVal X m b = some y) :
    orRest X m x b = some (if x = 0 then (if y = 0 then 0 else 1) else 1) := by
  unfold orRest; by_cases hx : x = 0 <;> simp [hx, hb]

/-- The truth of an operand with a value as a condition. -/
@[c_val] theorem ov_cond {e : Ast.Expr} {v : Int} (h : condVal X m e = some v) : opVal X m e = some v := by
  simp [opVal, h]

/-- The truth of a pointer operand (`ptrTruthVal`). -/
@[c_val] theorem ov_ptr {e : Ast.Expr} {p : Ptr} {x : Int} (hp : ptrVal X m e = some p) (ht : ptrDst e.ty.ty = true)
    (hx : ptrTruthVal m p = some x) : opVal X m e = some x := by
  obtain ⟨q, hq⟩ := ptrDst_iff.mp ht
  rw [opVal_ptr hp hq]; exact hx

@[c_val] theorem ptv_null : ptrTruthVal m (.addr 0) = some 0 := by simp [ptrTruthVal]

@[c_val] theorem ptv_blk {b : BlockId} {o : Nat} {s : PtrSub} (hb : m.isAlive b) : ptrTruthVal m (.blk b o s) = some 1 := by
  simp [ptrTruthVal, aliveB_iff.mpr hb]

/-- An ambiguous pointer with both candidates live is true (as a fresh
`malloc` result can be at canonio.c:70, when its block begins where
another exposed live block ends). -/
@[c_val] theorem ptv_amb {b₁ b₂ : BlockId} {i : Nat} {s : PtrSub} (h₁ : m.isAlive b₁) (h₂ : m.isAlive b₂) :
    ptrTruthVal m (.amb b₁ b₂ i s) = some 1 := by
  simp [ptrTruthVal, aliveB_iff.mpr h₁, aliveB_iff.mpr h₂]

/-- Two pointers into one live block. -/
@[c_val] theorem pe_same {b : BlockId} {o₁ o₂ : Nat} {s₁ s₂ : PtrSub} (hb : m.isAlive b) :
    ptrEqVal m (.blk b o₁ s₁) (.blk b o₂ s₂) = some (o₁ == o₂) := by
  simp [aliveB_iff.mpr hb]

/-- A pointer into a live block and null (C17 6.3.2.3p3). -/
@[c_val] theorem pe_nullR {b : BlockId} {o : Nat} {s : PtrSub} (hb : m.isAlive b) (hn : nonNullB m b o = true) :
    ptrEqVal m (.blk b o s) (.addr 0) = some false := by
  simp [ptrEqVal, aliveB_iff.mpr hb, hn]

@[c_val] theorem pe_nullL {b : BlockId} {o : Nat} {s : PtrSub} (hb : m.isAlive b) (hn : nonNullB m b o = true) :
    ptrEqVal m (.addr 0) (.blk b o s) = some false := by
  simp [ptrEqVal, aliveB_iff.mpr hb, hn]

/-- Two integer addresses (`NULL == NULL`). -/
@[c_val] theorem pe_addr {x y : BitVec 64} : ptrEqVal m (.addr x) (.addr y) = some (x == y) := rfl

/-- Two pointers into distinct blocks kept apart. -/
@[c_val] theorem pe_apart {b₁ b₂ : BlockId} {o₁ o₂ : Nat} {s₁ s₂ : PtrSub} (hne : b₁ ≠ b₂)
    (h : apartB m b₁ o₁ b₂ o₂ = true) : ptrEqVal m (.blk b₁ o₁ s₁) (.blk b₂ o₂ s₂) = some false := by
  simp [ptrEqVal, hne, h]

end

/-! ### The frame rules -/

section
variable {L : Linked} {heap : Bool} {E : EnvSpec} {log : List Event} {Q : State → Prop}
  {m₀ : Mem} {A : Act} {S : List Scope} {M : Mem} {k : Cont} {stk : List Frame}

/-- **`if (c) t else e`** of a condition (`exec_iteC`), the branch run on
the frame after the condition's observations (`Fr.observed`). -/
theorem vcg_iteC (hF : FrB heap L m₀ A S M) {c : Ast.Expr} {t e : Stmt} {x : Int} (hv : condVal ⟨L, A⟩ M c = some x)
    (ht : ∀ cs M', FrB heap L (addCons m₀ cs) A S M' → Observed M M' → x ≠ 0 → Exec L E log Q (.stmt t k A stk M'))
    (hf : ∀ cs M', FrB heap L (addCons m₀ cs) A S M' → Observed M M' → x = 0 → Exec L E log Q (.stmt e k A stk M')) :
    Exec L E log Q (.stmt (.ite c t e) k A stk M) :=
  exec_iteC hv (fun _ ho hx => let ⟨cs, h⟩ := hF.observed ho; ht cs _ h ho hx)
    (fun _ ho hx => let ⟨cs, h⟩ := hF.observed ho; hf cs _ h ho hx)

/-- **A `while` loop's test** of a condition (`exec_whileC`). -/
theorem vcg_whileC (hF : FrB heap L m₀ A S M) {c : Ast.Expr} {body : Stmt} {x : Int} (hv : condVal ⟨L, A⟩ M c = some x)
    (ht : ∀ cs M', FrB heap L (addCons m₀ cs) A S M' → Observed M M' → x ≠ 0 → Exec L E log Q (.stmt body (.loopWhile c body k) A stk M'))
    (hf : ∀ cs M', FrB heap L (addCons m₀ cs) A S M' → Observed M M' → x = 0 → Exec L E log Q (.stmt .null k A stk M')) :
    Exec L E log Q (.stmt (.while c body) k A stk M) :=
  exec_whileC hv (fun _ ho hx => let ⟨cs, h⟩ := hF.observed ho; ht cs _ h ho hx)
    (fun _ ho hx => let ⟨cs, h⟩ := hF.observed ho; hf cs _ h ho hx)

/-- **`return c`** of a condition (`exec_retC`). -/
theorem vcg_retC (hF : FrB heap L m₀ A S M) {c : Ast.Expr} {x : Int} (hv : condVal ⟨L, A⟩ M c = some x)
    (h : ∀ cs M', FrB heap L (addCons m₀ cs) A S M' → Observed M M' → Exec L E log Q (.ret (.int x) k A stk M')) :
    Exec L E log Q (.stmt (.ret (some c)) k A stk M) :=
  exec_retC hv (fun _ ho => let ⟨cs, h'⟩ := hF.observed ho; h cs _ h' ho)

end

section
variable {L : Linked} {heap : Bool} {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop} {log : List Event}
  {m₀ : Mem} {A : Act} {S : List Scope} {M : Mem} {k : Cont} {stk : List Frame}

/-- **`if (c) t else e`** of a condition (`reach_iteC`), on the frame after
the condition's observations. -/
theorem reach_vcg_iteC (hIK : IKeep I K) (hF : FrB heap L m₀ A S M) {c : Ast.Expr} {t e : Stmt} {x : Int}
    (hv : condVal ⟨L, A⟩ M c = some x) (hK : ∀ b, K b → b < m₀.next) (hI : I (.stmt (.ite c t e) k A stk M, log))
    (ht : ∀ cs M', FrB heap L (addCons m₀ cs) A S M' → Observed M M' → (∀ b, K b → b < (addCons m₀ cs).next) → x ≠ 0 →
      I (.stmt t k A stk M', log) → Reach (openLTS L E) I W Q (.stmt t k A stk M', log))
    (hf : ∀ cs M', FrB heap L (addCons m₀ cs) A S M' → Observed M M' → (∀ b, K b → b < (addCons m₀ cs).next) → x = 0 →
      I (.stmt e k A stk M', log) → Reach (openLTS L E) I W Q (.stmt e k A stk M', log)) :
    Reach (openLTS L E) I W Q (.stmt (.ite c t e) k A stk M, log) :=
  reach_iteC hIK hv hI (fun _ ho hx hI' => let ⟨cs, h⟩ := hF.observed ho; ht cs _ h ho (by simpa using hK) hx hI')
    (fun _ ho hx hI' => let ⟨cs, h⟩ := hF.observed ho; hf cs _ h ho (by simpa using hK) hx hI')

/-- **A `while` loop's test** of a condition (`reach_whileC`). -/
theorem reach_vcg_whileC (hIK : IKeep I K) (hF : FrB heap L m₀ A S M) {c : Ast.Expr} {body : Stmt} {x : Int}
    (hv : condVal ⟨L, A⟩ M c = some x) (hK : ∀ b, K b → b < m₀.next) (hI : I (.stmt (.while c body) k A stk M, log))
    (ht : ∀ cs M', FrB heap L (addCons m₀ cs) A S M' → Observed M M' → (∀ b, K b → b < (addCons m₀ cs).next) → x ≠ 0 →
      I (.stmt body (.loopWhile c body k) A stk M', log) →
      Reach (openLTS L E) I W Q (.stmt body (.loopWhile c body k) A stk M', log))
    (hf : ∀ cs M', FrB heap L (addCons m₀ cs) A S M' → Observed M M' → (∀ b, K b → b < (addCons m₀ cs).next) → x = 0 →
      I (.stmt .null k A stk M', log) → Reach (openLTS L E) I W Q (.stmt .null k A stk M', log)) :
    Reach (openLTS L E) I W Q (.stmt (.while c body) k A stk M, log) :=
  reach_whileC hIK hv hI (fun _ ho hx hI' => let ⟨cs, h⟩ := hF.observed ho; ht cs _ h ho (by simpa using hK) hx hI')
    (fun _ ho hx hI' => let ⟨cs, h⟩ := hF.observed ho; hf cs _ h ho (by simpa using hK) hx hI')

/-- **`return c`** of a condition (`reach_retC`). -/
theorem reach_vcg_retC (hIK : IKeep I K) (hF : FrB heap L m₀ A S M) {c : Ast.Expr} {x : Int}
    (hv : condVal ⟨L, A⟩ M c = some x) (hK : ∀ b, K b → b < m₀.next) (hI : I (.stmt (.ret (some c)) k A stk M, log))
    (h : ∀ cs M', FrB heap L (addCons m₀ cs) A S M' → Observed M M' → (∀ b, K b → b < (addCons m₀ cs).next) →
      I (.ret (.int x) k A stk M', log) → Reach (openLTS L E) I W Q (.ret (.int x) k A stk M', log)) :
    Reach (openLTS L E) I W Q (.stmt (.ret (some c)) k A stk M, log) :=
  reach_retC hIK hv hI (fun _ ho hI' => let ⟨cs, h'⟩ := hF.observed ho; h cs _ h' ho (by simpa using hK) hI')

end

attribute [c_stmt] vcg_iteC vcg_retC reach_vcg_iteC reach_vcg_retC
attribute [c_enter_rule] vcg_whileC reach_vcg_whileC

end VerifiedCC.Logic.VCG
