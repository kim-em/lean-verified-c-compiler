/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Digits.Print
import TrackerTheorems.Logic.CallCond

/-!
# `main`'s locals, memory and calls

`main`'s locals `v`, `sum` and `i`, in the blocks `b`, `b + 1` and
`b + 2` of the activation `mA u b`, and the values of its pure
expressions from their cells (`pv_*`). `MInv` says what `main` keeps of
the memory from its first loop on: it is sound, the functions' blocks
live, the globals' cells (`GCells`), and `v`, `sum` and `i` holding
`x`, `s` and `i`. A call of `print_ulong` keeps it (`MInv.gf`), so does
one of `putchar` (`MInv.recordExt`), and the stores to the locals
(`MInv.storeV`, `MInv.storeS`, `MInv.storeI`). From a memory with
`MInv`: a ready call of `print_ulong` with the argument `v` makes the
calls of `putchar` for `v` in decimal (`reach_puReady`, by `pu_spec`),
and a ready call of `putchar` with the code of `ch` the call for `ch`
(`reach_pcReady`).
-/

namespace TrackerTheorems.Digits

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic TrackerTheorems.Run
  TrackerTheorems.Common LeanCFrontend LeanCFrontend.Ast

/-! ### The locals and the activation -/

/-- `main`'s local `x`. -/
def mLV (x : String) : LocalVar := ((Act.start 0 mainDecl mainBody).localVar x).get!

/-- `main`'s activation, `v`, `sum` and `i` in the blocks from `b`. -/
abbrev mA (u : Nat) (b : BlockId) : Act := bindFrom (Act.start u mainDecl mainBody) ["v", "sum", "i"] b

section
variable {L : Linked} {u : Nat} {b : BlockId}

theorem mLV_eq (u : Nat) {x : String} (hx : x = "v" ∨ x = "sum" ∨ x = "i") :
    (Act.start u mainDecl mainBody).localVar x = some (mLV x) := by
  rcases hx with rfl | rfl | rfl <;> rfl

theorem mA_localVar (u : Nat) (b : BlockId) {x : String} (hx : x = "v" ∨ x = "sum" ∨ x = "i") :
    (mA u b).localVar x = some (mLV x) := by
  rcases hx with rfl | rfl | rfl <;> rfl

theorem mLV_v : (mLV "v").type = tULong := by rfl
theorem mLV_sum : (mLV "sum").type = tULong := by rfl
theorem mLV_i : (mLV "i").type = tInt := by rfl

theorem mLV_v_int (hT : L.target = Target.x86_64_linux) : IntVar L.target (mLV "v") 8 false := by
  rw [hT]; exact IntVar.x86 rfl rfl (by simp [x86Ints])

theorem mLV_sum_int (hT : L.target = Target.x86_64_linux) : IntVar L.target (mLV "sum") 8 false := by
  rw [hT]; exact IntVar.x86 rfl rfl (by simp [x86Ints])

theorem mLV_i_int (hT : L.target = Target.x86_64_linux) : IntVar L.target (mLV "i") 4 true := by
  rw [hT]; exact IntVar.x86 rfl rfl (by simp [x86Ints])

theorem mA_v (u : Nat) (b : BlockId) : (mA u b).locals "v" = some b :=
  bindFrom_locals (xs := ["v", "sum", "i"]) b 0 (by decide) (by decide)

theorem mA_sum (u : Nat) (b : BlockId) : (mA u b).locals "sum" = some (b + 1) :=
  bindFrom_locals (xs := ["v", "sum", "i"]) b 1 (by decide) (by decide)

theorem mA_i (u : Nat) (b : BlockId) : (mA u b).locals "i" = some (b + 2) :=
  bindFrom_locals (xs := ["v", "sum", "i"]) b 2 (by decide) (by decide)

theorem refBlock_v : refBlock ⟨L, mA u b⟩ (.local "v") = some b := mA_v u b
theorem refBlock_sum : refBlock ⟨L, mA u b⟩ (.local "sum") = some (b + 1) := mA_sum u b
theorem refBlock_i : refBlock ⟨L, mA u b⟩ (.local "i") = some (b + 2) := mA_i u b

theorem refBlock_global_m {s : String} {b' : BlockId} (h : L.resolve u s = some b') :
    refBlock ⟨L, mA u b⟩ (.global s none) = some b' := h
end

/-! ### Values -/

section
variable {L : Linked} {u : Nat} {b : BlockId} {M : Mem} (hT : L.target = Target.x86_64_linux)
include hT

omit hT in
theorem pv_rdLoc {x : String} {t : QualType} {c : BlockId} {n : Nat} {sg : Bool} {al : Nat} {y : Int}
    (hx : x = "v" ∨ x = "sum" ∨ x = "i") (hc : refBlock ⟨L, mA u b⟩ (.local x) = some c) (hacc : accessOf L.target (L.enums (mA u b).unit) t = some (.int n sg, al)) (ht : intTy t = true)
    (hv : cellVal M c n sg al = some y) (l₁ l₂ : SrcPos) : pureVal ⟨L, mA u b⟩ M (rdL x t l₁ l₂) = some y := by
  simp only [pureVal]
  rw [readVal_eq ht (by rcases hx with rfl | rfl | rfl <;> rfl) hc hacc, hv]

/-- `i < n`. -/
theorem pv_condI {j : Nat} (hc : cellVal M (b + 2) 4 true 4 = some (j : Int)) (n : Int) (l₁ l₂ l₃ l₄ : SrcPos) :
    pureVal ⟨L, mA u b⟩ M (condI n l₁ l₂ l₃ l₄) = some (if (j : Int) < n then 1 else 0) := by
  rw [pureVal, pv_rdLoc (by simp) refBlock_i (access_int hT) rfl hc]
  simp [cmpNum, cmpIsInt, intTy_tInt, Ast.Expr.ty, pureVal]

/-- `i == 19`. -/
theorem pv_eq19 {j : Nat} (hc : cellVal M (b + 2) 4 true 4 = some (j : Int)) (l₁ l₂ l₃ l₄ : SrcPos) :
    pureVal ⟨L, mA u b⟩ M (.mk (.cmp .eq (.signed 32) (rdL "i" tInt l₁ l₂) (cI 19 l₃) false) tInt .rvalue l₄) =
      some (if j = 19 then 1 else 0) := by
  rw [pureVal, pv_rdLoc (by simp) refBlock_i (access_int hT) rfl hc]
  simp [cmpNum, cmpIsInt, intTy_tInt, Ast.Expr.ty, pureVal]
  by_cases h : j = 19 <;> simp [h] <;> omega

/-- An `int` constant converted to `unsigned long` as if by assignment. -/
theorem pv_cA (k : Int) (h0 : 0 ≤ k) (h1 : k < 2 ^ 31) (l₁ l₂ : SrcPos) :
    pureVal ⟨L, mA u b⟩ M (.mk (.conv .assign (cI k l₁) false false []) tULong .rvalue l₂) = some k := by
  simp only [pureVal, intConvKind, intTy_tInt, Ast.Expr.ty, Bool.and_self, ↓reduceIte, Option.map_some]
  show some (convInt L.target .ulong k) = _
  rw [convInt_ulong hT h0 (by omega)]

/-- `v * 7 + 1`, modulo `2 ^ 64`. -/
theorem pv_nextV {x : Nat} (hc : cellVal M b 8 false 8 = some (x : Int)) (l : List SrcPos) :
    pureVal ⟨L, mA u b⟩ M (nextV l) = some (((x * 7 + 1) % 2 ^ 64 : Nat) : Int) := by
  have hmul : pureVal ⟨L, mA u b⟩ M (.mk (.arith .mul (.unsigned 64) (rdL "v" tULong l[0]! l[1]!) (cUL 7 l[2]! l[3]!)
      false) tULong .rvalue l[4]!) = some ((x : Int) * 7 % 2 ^ 64) := by
    rw [pureVal, pv_rdLoc (by simp) refBlock_v (access_ulong hT) rfl hc, pv_cUL hT 7 (by decide) (by decide)]
    simp only [intTy_tULong, arithIntOf, Ast.Expr.ty, Bool.and_self, ↓reduceIte]
    exact intArith_mul_unsigned
  rw [nextV, pureVal, hmul, pv_cUL hT 1 (by decide) (by decide)]
  simp only [intTy_tULong, arithIntOf, Ast.Expr.ty, Bool.and_self, ↓reduceIte]
  rw [intArith_add_unsigned]
  congr 1
  omega

/-- `(unsigned long)i * (unsigned long)i`. -/
theorem pv_sq {j : Nat} (hj : j < 100000) (hc : cellVal M (b + 2) 4 true 4 = some (j : Int)) (l : List SrcPos) :
    pureVal ⟨L, mA u b⟩ M (.mk (.arith .mul (.unsigned 64) (castI l[1]! l[2]! l[3]!) (castI l[4]! l[5]! l[6]!) false)
      tULong .rvalue l[7]!) = some ((j * j : Nat) : Int) := by
  have hcast : ∀ l₁ l₂ l₃ : SrcPos, pureVal ⟨L, mA u b⟩ M (castI l₁ l₂ l₃) = some (j : Int) := by
    intro l₁ l₂ l₃
    rw [castI, pureVal, pv_rdLoc (by simp) refBlock_i (access_int hT) rfl hc]
    · simp only [intConvKind, intTy_tInt, Ast.Expr.ty, Bool.and_self, ↓reduceIte, Option.map_some]
      show some (convInt L.target .ulong _) = _
      rw [convInt_ulong hT (by omega) (by omega)]
    all_goals (intros; contradiction)
  rw [pureVal, hcast, hcast]
  simp only [intTy_tULong, arithIntOf, Ast.Expr.ty, Bool.and_self, ↓reduceIte]
  rw [intArith_mul_unsigned]
  have : j * j < 2 ^ 64 := by
    have : j * j ≤ 100000 * 100000 := Nat.mul_le_mul (by omega) (by omega)
    omega
  rw [show ((j : Int) * (j : Int)) = ((j * j : Nat) : Int) by push_cast; rfl]
  rw [Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast this)]
end

/-! ### The memory of `main`'s body -/

/-- **The memory of `main`'s body** (module documentation), its locals
from the block `b`. -/
structure MInv (L : Linked) (E : EnvSpec) (u bB bL bP bc bn bp : Nat) (b : BlockId) (x s i : Nat) (M : Mem) :
    Prop where
  target : L.target = Target.x86_64_linux
  ok : MemOK M
  ext : ExtInv L E u pcFty M
  db : DBlocks u bp bc bn M
  gc : GCells bB bL bP M
  lt : ∀ c ∈ [bB, bL, bP], c < b
  flt : ∀ c ∈ [bp, bc, bn], c < b
  next : b + 2 < M.next
  cv : cellVal M b 8 false 8 = some (x : Int)
  cs : cellVal M (b + 1) 8 false 8 = some (s : Int)
  ci : cellVal M (b + 2) 4 true 4 = some (i : Int)
  blks : ∀ c, b ≤ c → c ≤ b + 2 → ∃ blk, M.blocks c = some blk ∧ blk.alive = true ∧ blk.shared = false

namespace MInv
variable {L : Linked} {E : EnvSpec} {u bB bL bP bc bn bp : Nat} {b : BlockId} {x s i : Nat} {M M' : Mem}

/-- **A call of `print_ulong` keeps `MInv`.** -/
theorem gf (h : MInv L E u bB bL bP bc bn bp b x s i M) (hF : GF bB bL bP M M') (hok : MemOK M')
    (hext : ExtInv L E u pcFty M') : MInv L E u bB bL bP bc bn bp b x s i M' := by
  have e : ∀ c, b ≤ c → c ≤ b + 2 → M'.blocks c = M.blocks c := fun c h1 h2 =>
    hF.old c (by have := h.next; bomega) (by have := h.lt bB (by simp); bomega)
      (by have := h.lt bL (by simp); bomega) (by have := h.lt bP (by simp); bomega)
  exact {
    target := h.target, ok := hok, ext := hext, db := h.db.gf h.gc h.ok.fresh hF, gc := h.gc.gf hF, lt := h.lt, flt := h.flt
    next := Nat.lt_of_lt_of_le h.next hF.next_le
    cv := by rw [cellVal_eqB (e b (Nat.le_refl _) (by bomega))]; exact h.cv
    cs := by rw [cellVal_eqB (e (b + 1) (by bomega) (by bomega))]; exact h.cs
    ci := by rw [cellVal_eqB (e (b + 2) (by bomega) (by bomega))]; exact h.ci
    blks := fun c h1 h2 => by rw [e c h1 h2]; exact h.blks c h1 h2 }

theorem recordExt (h : MInv L E u bB bL bP bc bn bp b x s i M) {hh : Nat} {t : FunType} {knr : Bool} {y : Int}
    (hx : ExtCallOK L E M u "putchar" pcFty [.int .int] [.int y] hh t knr) :
    MInv L E u bB bL bP bc bn bp b x s i (M.recordExt "putchar" hh ⟨u, pcFty, [.int .int], [.int y]⟩) where
  target := h.target
  ok := h.ok.recordExt _ _ _
  ext := ExtInv.recordExt rfl hx
  db := h.db
  gc := h.gc.of_blocks rfl rfl rfl
  lt := h.lt
  flt := h.flt
  next := h.next
  cv := h.cv
  cs := h.cs
  ci := h.ci
  blks := h.blks

/-- A store into one of the locals keeps the rest. -/
theorem store (h : MInv L E u bB bL bP bc bn bp b x s i M) {c : BlockId} (h1 : b ≤ c) (h2 : c ≤ b + 2) (n : Nat)
    (w : Int) : MemOK (storeMem M c n w) ∧ ExtInv L E u pcFty (storeMem M c n w) ∧
      DBlocks u bp bc bn (storeMem M c n w) ∧ GCells bB bL bP (storeMem M c n w) ∧
      (∀ c', b ≤ c' → c' ≤ b + 2 → ∃ blk, (storeMem M c n w).blocks c' = some blk ∧ blk.alive = true ∧
        blk.shared = false) := by
  obtain ⟨blk, hb, ha, hs⟩ := h.blks c h1 h2
  have hfn : ∀ c' ∈ [bp, bc, bn], (storeMem M c n w).blocks c' = M.blocks c' := fun c' hc' =>
    storeMem_blocks_ne (by have := h.flt c' hc'; bomega)
  have hgl : ∀ c' ∈ [bB, bL, bP], (storeMem M c n w).blocks c' = M.blocks c' := fun c' hc' =>
    storeMem_blocks_ne (by have := h.lt c' hc'; bomega)
  refine ⟨h.ok.storeMem (fun blk' hb' => by rw [hb] at hb'; cases hb'; exact hs) n w,
    h.ext.of_ext storeMem_extCalls', ?_, h.gc.of_blocks (hgl _ (by simp)) (hgl _ (by simp)) (hgl _ (by simp)), ?_⟩
  · obtain ⟨⟨b₁, e₁, a₁, k₁⟩, ⟨b₂, e₂, a₂, k₂⟩, ⟨b₃, e₃, a₃, k₃⟩⟩ := h.db
    exact ⟨⟨b₁, by rw [hfn _ (by simp), e₁], a₁, k₁⟩, ⟨b₂, by rw [hfn _ (by simp), e₂], a₂, k₂⟩,
      ⟨b₃, by rw [hfn _ (by simp), e₃], a₃, k₃⟩⟩
  · intro c' h1' h2'
    by_cases e : c' = c
    · subst e
      obtain ⟨blk', hb', ha', hs'⟩ := storeMem_flags hb n w
      exact ⟨blk', hb', ha'.trans ha, hs'.trans hs⟩
    · rw [storeMem_blocks_ne e]; exact h.blks c' h1' h2'

/-- A store to `v`. -/
theorem storeV (h : MInv L E u bB bL bP bc bn bp b x s i M) {x' : Nat} (hx : x' < 2 ^ 64) :
    MInv L E u bB bL bP bc bn bp b x' s i (storeMem M b 8 x') := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h.store (c := b) (Nat.le_refl _) (by bomega) 8 x'
  exact { target := h.target, ok := h1, ext := h2, db := h3, gc := h4, lt := h.lt, flt := h.flt
          next := by rw [storeMem_next]; exact h.next
          cv := by rw [cellVal_storeMem' (cellAt_of_cellVal h.cv), (mLV_v_int h.target).wrap (fits_unsigned hx)]
          cs := by rw [cellVal_storeMem_ne (show b + 1 ≠ b by bomega)]; exact h.cs
          ci := by rw [cellVal_storeMem_ne (show b + 2 ≠ b by bomega)]; exact h.ci
          blks := h5 }

/-- A store to `sum`. -/
theorem storeS (h : MInv L E u bB bL bP bc bn bp b x s i M) {s' : Nat} (hs : s' < 2 ^ 64) :
    MInv L E u bB bL bP bc bn bp b x s' i (storeMem M (b + 1) 8 s') := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h.store (c := b + 1) (by bomega) (by bomega) 8 s'
  exact { target := h.target, ok := h1, ext := h2, db := h3, gc := h4, lt := h.lt, flt := h.flt
          next := by rw [storeMem_next]; exact h.next
          cv := by rw [cellVal_storeMem_ne (show b ≠ b + 1 by bomega)]; exact h.cv
          cs := by rw [cellVal_storeMem' (cellAt_of_cellVal h.cs), (mLV_sum_int h.target).wrap (fits_unsigned hs)]
          ci := by rw [cellVal_storeMem_ne (show b + 2 ≠ b + 1 by bomega)]; exact h.ci
          blks := h5 }

/-- A store to `i`. -/
theorem storeI (h : MInv L E u bB bL bP bc bn bp b x s i M) {i' : Nat} (hi : i' < 2 ^ 31) :
    MInv L E u bB bL bP bc bn bp b x s i' (storeMem M (b + 2) 4 i') := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h.store (c := b + 2) (by bomega) (Nat.le_refl _) 4 i'
  exact { target := h.target, ok := h1, ext := h2, db := h3, gc := h4, lt := h.lt, flt := h.flt
          next := by rw [storeMem_next]; exact h.next
          cv := by rw [cellVal_storeMem_ne (show b ≠ b + 2 by bomega)]; exact h.cv
          cs := by rw [cellVal_storeMem_ne (show b + 1 ≠ b + 2 by bomega)]; exact h.cs
          ci := by rw [cellVal_storeMem' (cellAt_of_cellVal h.ci), (mLV_i_int h.target).wrap (by simp [Fits]; bomega)]
          blks := h5 }

end MInv

/-! ### The calls -/

section
variable {L : Linked} {E : EnvSpec} {u bB bL bP bc bn bp : Nat} {b : BlockId} {x s i : Nat} {M : Mem}
  {P : List Event → Prop} {W Q : State × List Event → Prop} {K : Cont} {log : List Event}

/-- **A ready call of `print_ulong`** (module documentation). -/
theorem reach_puReady (hL : DLink L E u bB bL bP bc bn bp) (hW : ∀ c, PutW c → W c)
    (hi : MInv L E u bB bL bP bc bn bp b x s i M) {t : QualType} {lv : SrcPos} {pT : QualType} {lf : SrcPos}
    {e : Ast.Expr} (he : e.ty.ty = .int .ulong) {v : Nat} (hv : v < 2 ^ 64) {fpa : Footprint} (hfa : Reads fpa)
    (hP : ∀ p, WritesPre (decimal v) p → P (log ++ p))
    (hk : ∀ evs M', Writes (decimal v) evs → MInv L E u bB bL bP bc bn bp b x s i M' →
      Reach (openLTS L E) (fun c => P c.2) W Q (.stmt .null K (mA u b) [] M', log ++ evs)) :
    Reach (openLTS L E) (fun c => P c.2) W Q
      (.expr (puReady t lv pT lf e bp (v : Int) fpa) .discard K (mA u b) [] M, log) := by
  haveI := hL.pre
  have hP₀ : P log := by simpa using hP [] ⟨[], decimal v, [], rfl, .nil, .inl rfl⟩
  have h0 : (0 : Int) ≤ v := by omega
  have h1 : (v : Int) < 2 ^ 64 := by exact_mod_cast hv
  refine reach_ready1_internal notAsm_discard (pu_callsInternal hL hi.db)
    ⟨_, pu_callStep hL rfl hi.ok hi.db he h0 h1 hfa⟩ hP₀ fun st hs => ?_
  rw [pu_callStep_inv hL hi.db h0 h1 hs]
  refine pu_spec hL hW v hv M log _ hi.ok hi.ext hi.db hi.gc hP fun evs M₂ hw hF hok₂ hext₂ => ?_
  exact reach_of_rule (fun h => exec_retVoid rfl (puDecl_noreturn L) h) (hP _ (WritesPre.done hw))
    (hk evs M₂ hw (hi.gf hF hok₂ hext₂))

/-- **A ready call of `putchar`** (module documentation). -/
theorem reach_pcReady (hL : DLink L E u bB bL bP bc bn bp) (hW : ∀ c, PutW c → W c)
    (hi : MInv L E u bB bL bP bc bn bp b x s i M) {t : QualType} {lv : SrcPos} {pT : QualType} {lf : SrcPos}
    {e : Ast.Expr} (he : e.ty.ty = .int .int) {w : Int} {ch : Char} (hch : charArg ch = BitVec.ofInt 32 w)
    {fpa : Footprint} (hP : ∀ p, WritesPre [ch] p → P (log ++ p))
    (hk : ∀ evs M', Writes [ch] evs → MInv L E u bB bL bP bc bn bp b x s i M' →
      Reach (openLTS L E) (fun c => P c.2) W Q (.stmt .null K (mA u b) [] M', log ++ evs)) :
    Reach (openLTS L E) (fun c => P c.2) W Q
      (.expr (ready1 (.global "putchar" none) t lv pT lf e pcFty false tInt bc w fpa) .discard K (mA u b) [] M,
        log) := by
  haveI := hL.pre
  have hT := hi.target
  obtain ⟨d₀, hd₀⟩ := hL.d₀
  obtain ⟨-, ⟨blkc, hbc, halc, hkc⟩, -⟩ := hi.db
  have hP₀ : P log := by simpa using hP [] ⟨[], [ch], [], rfl, .nil, .inl rfl⟩
  have hok : ∃ h t' knr, ExtCallOK L E M (mA u b).unit "putchar" pcFty [e.ty.ty] [.int w] h t' knr := by
    rw [he]; exact hi.ext.callOK hd₀ rfl _
  refine reach_putchar hW hL.contract hL.noret notAsm_discard ⟨blkc, hbc, halc, hkc⟩ he (scalar_int hT)
    (signed_int hT) rfl (by rw [hT]; rfl) hok hi.ok.envClosed hi.ok.sharedResolved hP₀ ?_ ?_
  · intro sp
    rw [← hch]
    simpa using hP _ (WritesPre.call (ch := ch) (sp := sp) .nil)
  intro sp h t' knr rv ops hx hr
  rw [← hch] at hr ⊢
  rw [he] at hx
  have hw := Writes.single (sp := sp) hr
  exact reach_of_rule (fun h' => only_discardV.exec h') (hP _ (WritesPre.done hw)) (hk _ _ hw (hi.recordExt hx))
end

end TrackerTheorems.Digits
