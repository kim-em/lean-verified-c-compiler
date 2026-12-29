/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.VCG.PtrCompoundAmbUp
import TrackerTheorems.VCG.Examples.IncLv

/-!
# `++p[i];` and `++i, p += n` through a `malloc` result's ambiguity, by its choice

* `incAmb_cases`: `++p[i];`, the shape of `++bucket[v1];` (naugraph.c:590, `bucket590_eq`;
  :591 is `++bucket[v2];`), with `p` a local pointer slot holding `.amb b₁ b j .whole` into a heap
  block of `int`s, `i` an `int` slot holding `v`, the element holding 5. The class is uncommitted
  or committed to `b` (the two cases `HInv.choice_cases` leaves), and every case makes the
  element 6: committed (`reach_vcg_incLHeap`, through the literal `litC`), uncommitted with
  `v > 0` (`reach_vcg_incLAmb`), and uncommitted with `v = 0` (`reach_vcg_incLAmb0`, whether or
  not `b₁` is alive). For `v > 0` the class is committed to `b` after it. In `bestcell` itself the
  zeroing loop at naugraph.c:562 has already committed `bucket` by the time :590 runs, so the site
  is the committed case; the uncommitted cases are exercised here on local slots.
* `incAmb_reuse`: the two uncommitted cases into a block below the entry memory's `next`
  (`DYNALLOC1`'s reuse case, `HeapDest`'s second branch), with the choices-only export: every
  choice the entry memory records is still recorded after the store.
* `step664_eq`: the frontend's step of the loop at naugraph.c:664 in `densenauty` is
  `++i, gi += m` (function 374; its body's statement 5, an `if`, whose then-branch is a block,
  its statement 0, a block, its statement 1, the `for`), compared in full; only the source
  positions are free.
* `step664_cases`: that step's pass, `gi` a pointer slot holding `.amb b₁ b₂ j ps`, `m`'s
  value `y ≥ 1` words, uncommitted or committed to `b₂`, both cases in one rule
  (`reach_vcg_nullForIncPtrCompoundAmb`: `reach_vcg_nullForIncPtrCompoundAmbUp`, or
  `reach_vcg_nullForIncPtrCompoundTo` through the literal). In both cases `gi` then holds
  `.blk b₂ (8 y) ps` and the class is committed to `b₂`.
* `step155_committed`: updatecan's step `++i, ph += m` (naugraph.c:155) with `ph`'s class
  already committed to its upper block (`reach_vcg_nullForIncPtrCompoundLit`, through the
  literal): every other block below `M.next`, and every choice, as it was. `step155_blk`: the
  same rule from a block pointer at offset 8 of a 16-byte block, to one past its end.
-/

namespace VerifiedCC.Logic.VCG.Examples.IncLAmb

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic VerifiedCC.Logic.VCG
  LeanCFrontend LeanCFrontend.Ast TrackerTheorems.Run
open VerifiedCC.Logic.VCG.Examples.IncLvEx

/-! ### `++p[i];` by the choice -/

section
variable {L : Linked} {A : Act} {M : Mem}

/-- `p + i` for `p` an ambiguity committed to its upper block `b`: the literal moved. -/
theorem ptrVal_ptrAdd_ambC {p i : Ast.Expr} {sz : Nat} {pt : QualType} {cat : ValueCat} {l : SrcPos}
    {b₁ b : BlockId} {j : Nat} {k : Int} {blk : Block}
    (hp : ptrVal ⟨L, A⟩ M p = some (.amb b₁ b j .whole)) (hc : M.choiceOf j = some true)
    (hi : pureVal ⟨L, A⟩ M i = some k) (hblk : M.blocks b = some blk) (hal : blk.alive = true)
    (hobj : blk.isObject = true) (h0 : 0 ≤ k) (hle : k * sz ≤ blk.size) :
    ptrVal ⟨L, A⟩ M (.mk (.ptrAdd p i sz false) pt cat l) = some (.blk b (k * sz).toNat .whole) := by
  have h0' : 0 ≤ k * sz := Int.mul_nonneg h0 (Int.natCast_nonneg sz)
  simp only [ptrVal, hp, hi, Bool.false_eq_true, ↓reduceIte]
  rw [addPtr_amb, ite_eq_left hc]
  simp [addPtr, hblk, hal, hobj, h0', hle]

/-- **`++p[i]` at byte `4 v`** of `b`, `p[i]` designating it: an `IncL`. -/
theorem incL_at (hT : L.target = .x86_64_linux) {p i : Ast.Expr} {l₁ l₂ : SrcPos} {M' : Mem} {b : BlockId}
    {v : Nat} (hloc : locVal ⟨L, A⟩ M' (elemE p i l₁ l₂) = some (.blk b (4 * v) .whole))
    (hvol : volFree ⟨L, A⟩ (elemE p i l₁ l₂) = true) (hs : SlotAt M' b (4 * v) 4 4)
    (hc : cellValAt M' b (4 * v) 4 true 4 = some 5) :
    IncL ⟨L, A⟩ M' (elemE p i l₁ l₂) true (.signed 32) tI b (4 * v) 4 true 4 5 6 .int := by
  refine ⟨hloc, hvol, rfl, rfl, acc_tI hT, hs, hc, .int, true, 32, rfl, rfl, ?_⟩
  rw [convInt_signed (by decide) (by rw [hT]; rfl) (by rw [hT]; decide) (by rw [hT]; decide) (by rw [hT]; decide)]
  rfl

theorem cell6 (hT : L.target = .x86_64_linux) {M' : Mem} {b : BlockId} {off : Nat} (hs : SlotAt M' b off 4 4) :
    cellValAt (VerifiedCC.Logic.setMem M' b off (cpdLBytes 4 (convInt L.target .int 6))) b off 4 true 4 = some 6 := by
  rw [convInt_6 hT, cpdLBytes, cellValAt_setMem_self hs.readAt]; rfl

end

section
variable {L : Linked} {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop} {log : List Event}
  {heap : Bool} {m₀ : Mem} {A : Act} {S : List Scope} {M : Mem} {k : Cont} {stk : List Frame}
  {lp₁ lp₂ li₁ li₂ l₁ l₂ l : SrcPos}

/-- **`++p[i];` through an ambiguity into a heap block, uncommitted or committed to the upper
block** (module documentation): the element holding 5 holds 6 after it, over a frame of the same
slots, and for `v ≠ 0` the class is committed to the upper block. -/
theorem incAmb_cases (hT : L.target = .x86_64_linux) (hIK : IKeep I K) (hF : FrB heap L m₀ A S M)
    {sp : Slot} (hlp : look S "p" = some sp) (hlayp : sp.lay = .ptr) {b₁ b : BlockId} {j : Nat}
    (hvp : sp.v = .ptr (.amb b₁ b j .whole)) (hlop : LayOK L A tPI .ptr) {si : Slot}
    (hli : look S "i" = some si) (hlayi : si.lay = .int 4 true 4) {v : Nat} (hvi : si.v = .int v)
    (hloi : LayOK L A tI (.int 4 true 4))
    {blk : Block} (hb : M.blocks b = some blk) (hal : blk.alive = true) (hobj : blk.isObject = true)
    (hsz : 4 * v + 4 ≤ blk.size) (hh : HeapBlock M b)
    (hch : M.choiceOf j = none ∨ M.choiceOf j = some true)
    (hvol : volFree ⟨L, A⟩ (elemE (rdP (.local "p") lp₁ lp₂) (rdV "i" li₁ li₂) l₁ l₂) = true)
    (hs : SlotAt M b (4 * v) 4 4) (h5 : cellValAt M b (4 * v) 4 true 4 = some 5)
    (hKb : ¬ K b) (hK : ∀ b, K b → b < m₀.next)
    (hI : I (.stmt (.expr (incE true (elemE (rdP (.local "p") lp₁ lp₂) (rdV "i" li₁ li₂) l₁ l₂) l)) k A stk M, log))
    (hk : ∀ M' m₀', cellValAt M' b (4 * v) 4 true 4 = some 6 → (v ≠ 0 → M'.choiceOf j = some true) →
      FrB heap L m₀' A S M' → (∀ b, K b → b < m₀'.next) → I (.stmt .null k A stk M', log) →
      Reach (openLTS L E) I W Q (.stmt .null k A stk M', log)) :
    Reach (openLTS L E) I W Q
      (.stmt (.expr (incE true (elemE (rdP (.local "p") lp₁ lp₂) (rdV "i" li₁ li₂) l₁ l₂) l)) k A stk M, log) := by
  have hp := hF.ptrVal (l₁ := lp₁) (l₂ := lp₂) (f₁ := false) (f₂ := false) (rp := []) (c := .rvalue) (t' := tPI)
    hlp hlayp hvp hlop
  have hi := hF.pureVal (l₁ := li₁) (l₂ := li₂) (f₁ := false) (f₂ := false) (rp := []) (c := .rvalue) (t' := tI)
    hli hlayi hvi hloi
  have hle : (v : Int) * (4 : Nat) ≤ blk.size := by push_cast; omega
  rcases hch with hj | hc
  · rcases Nat.eq_zero_or_pos v with rfl | hv0
    · -- uncommitted, `p[0]`
      have hz : AddZ ⟨L, A⟩ M (rdP (.local "p") lp₁ lp₂) (rdV "i" li₁ li₂) 4 (.amb b₁ b j .whole) ((0 : Nat) : Int) b :=
        ⟨hp, hi, by simp, b₁, j, blk, rfl, hj, hb, hal, hobj⟩
      have hpost := incL_at (v := 0) hT (M' := M.commit (.amb b₁ b j .whole) true)
        (by rw [locVal_deref]; exact hz.ptrVal₁) hvol (slotAt_commit.mpr hs)
        (by rw [cellValAt_commit]; exact h5)
      exact reach_vcg_incLAmb0 hIK hF ⟨hz, hpost⟩ (.inl hh) hKb hK hI fun hF' _ hK' hI' =>
        hk _ _ (cell6 hT (slotAt_commit.mpr hs)) (fun h => absurd rfl h) hF' (by simpa only [setMem_next] using hK') hI'
    · -- uncommitted, `p[v]`, `v > 0`
      have hu : AddUp ⟨L, A⟩ M (rdP (.local "p") lp₁ lp₂) (rdV "i" li₁ li₂) 4 (.amb b₁ b j .whole) (v : Int)
          (.blk b (4 * v) .whole) :=
        ⟨hp, hi, b₁, b, j, .whole, blk, rfl, hj, hb, hal, hobj, by push_cast; omega, hle,
          by congr 1; push_cast; omega⟩
      have hpost := incL_at hT (M' := M.commit (.amb b₁ b j .whole) true)
        (by rw [locVal_deref]; exact hu.ptrVal₁) hvol (slotAt_commit.mpr hs)
        (by rw [cellValAt_commit]; exact h5)
      exact reach_vcg_incLAmb hIK hF ⟨hu, hpost⟩ (.inl hh) hKb hK hI fun hF' _ hK' ⟨_, _, hq, hc'⟩ hI' => by
        cases hq
        exact hk _ _ (cell6 hT (slotAt_commit.mpr hs)) (fun _ => hc') hF' (by simpa only [setMem_next] using hK') hI'
  · -- committed to `b`: the literal
    have hpa := ptrVal_ptrAdd_ambC (sz := 4) (pt := tPI) (cat := .rvalue) (l := l₁) hp hc hi hb hal hobj
      (by omega) hle
    have ha := incL_at hT (M' := M) (by rw [locVal_deref, hpa]; congr 2; push_cast; omega) hvol hs h5
    exact reach_vcg_incLHeap hIK hF ha hh hKb hK hI fun hF' hK' hI' =>
      hk _ _ (cell6 hT hs) (fun _ => by rw [setMem_choiceOf]; exact hc) hF' hK' hI'

end

/-! ### `++p[i];` into a reused block -/

section
variable {L : Linked} {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop} {log : List Event}
  {heap : Bool} {m₀ : Mem} {A : Act} {S : List Scope} {M : Mem} {k : Cont} {stk : List Frame}
  {lp₁ lp₂ li₁ li₂ l₁ l₂ l : SrcPos}

theorem setMem_ambChoice (m : Mem) (b off : Nat) (bs : List AByte) :
    (VerifiedCC.Logic.setMem m b off bs).ambChoice = m.ambChoice := by
  unfold VerifiedCC.Logic.setMem; split <;> rfl

/-- **`++p[i];` through an uncommitted ambiguity into a block below the entry `next`**
(`DYNALLOC1`'s reuse case, `HeapDest`'s second branch; no `HeapBlock`): for `v > 0`
(`reach_vcg_incLAmb`) and `v = 0` (`reach_vcg_incLAmb0`) the element holding 5 holds 6, and
the choices-only export in full: one new choice table `f`, the memory's after the store, which
keeps every choice the entry memory records, the entry memory after it being the store into
`m₀` with `f`; for `v > 0` the class is committed to `b`. -/
theorem incAmb_reuse (hT : L.target = .x86_64_linux) (hIK : IKeep I K) (hF : FrB heap L m₀ A S M)
    {sp : Slot} (hlp : look S "p" = some sp) (hlayp : sp.lay = .ptr) {b₁ b : BlockId} {j : Nat}
    (hvp : sp.v = .ptr (.amb b₁ b j .whole)) (hlop : LayOK L A tPI .ptr) {si : Slot}
    (hli : look S "i" = some si) (hlayi : si.lay = .int 4 true 4) {v : Nat} (hvi : si.v = .int v)
    (hloi : LayOK L A tI (.int 4 true 4))
    {blk : Block} (hb : M.blocks b = some blk) (hal : blk.alive = true) (hobj : blk.isObject = true)
    (hsz : 4 * v + 4 ≤ blk.size) (hlt : b < m₀.next) (hj : M.choiceOf j = none)
    (hvol : volFree ⟨L, A⟩ (elemE (rdP (.local "p") lp₁ lp₂) (rdV "i" li₁ li₂) l₁ l₂) = true)
    (hs : SlotAt M b (4 * v) 4 4) (h5 : cellValAt M b (4 * v) 4 true 4 = some 5)
    (hKb : ¬ K b) (hK : ∀ b, K b → b < m₀.next)
    (hI : I (.stmt (.expr (incE true (elemE (rdP (.local "p") lp₁ lp₂) (rdV "i" li₁ li₂) l₁ l₂) l)) k A stk M, log))
    (hk : ∀ M' m₀', cellValAt M' b (4 * v) 4 true 4 = some 6 → (v ≠ 0 → M'.choiceOf j = some true) →
      (∃ f off bs, M'.ambChoice = f ∧ m₀' = VerifiedCC.Logic.setMem { m₀ with ambChoice := f } b off bs ∧
        ∀ i c, m₀.ambChoice i = some c → f i = some c) →
      FrB heap L m₀' A S M' → (∀ b, K b → b < m₀'.next) → I (.stmt .null k A stk M', log) →
      Reach (openLTS L E) I W Q (.stmt .null k A stk M', log)) :
    Reach (openLTS L E) I W Q
      (.stmt (.expr (incE true (elemE (rdP (.local "p") lp₁ lp₂) (rdV "i" li₁ li₂) l₁ l₂) l)) k A stk M, log) := by
  have hp := hF.ptrVal (l₁ := lp₁) (l₂ := lp₂) (f₁ := false) (f₂ := false) (rp := []) (c := .rvalue) (t' := tPI)
    hlp hlayp hvp hlop
  have hi := hF.pureVal (l₁ := li₁) (l₂ := li₂) (f₁ := false) (f₂ := false) (rp := []) (c := .rvalue) (t' := tI)
    hli hlayi hvi hloi
  have hle : (v : Int) * (4 : Nat) ≤ blk.size := by push_cast; omega
  rcases Nat.eq_zero_or_pos v with rfl | hv0
  · have hz : AddZ ⟨L, A⟩ M (rdP (.local "p") lp₁ lp₂) (rdV "i" li₁ li₂) 4 (.amb b₁ b j .whole) ((0 : Nat) : Int) b :=
      ⟨hp, hi, by simp, b₁, j, blk, rfl, hj, hb, hal, hobj⟩
    have hpost := incL_at (v := 0) hT (M' := M.commit (.amb b₁ b j .whole) true)
      (by rw [locVal_deref]; exact hz.ptrVal₁) hvol (slotAt_commit.mpr hs)
      (by rw [cellValAt_commit]; exact h5)
    exact reach_vcg_incLAmb0 hIK hF ⟨hz, hpost⟩ (.inr hlt) hKb hK hI fun hF' ⟨f, hM, h₀, hmono⟩ hK' hI' =>
      hk _ _ (cell6 hT (slotAt_commit.mpr hs)) (fun h => absurd rfl h)
        ⟨f, _, _, by rw [setMem_ambChoice, hM], by rw [h₀], hmono⟩ hF'
        (by simpa only [setMem_next] using hK') hI'
  · have hu : AddUp ⟨L, A⟩ M (rdP (.local "p") lp₁ lp₂) (rdV "i" li₁ li₂) 4 (.amb b₁ b j .whole) (v : Int)
        (.blk b (4 * v) .whole) :=
      ⟨hp, hi, b₁, b, j, .whole, blk, rfl, hj, hb, hal, hobj, by push_cast; omega, hle,
        by congr 1; push_cast; omega⟩
    have hpost := incL_at hT (M' := M.commit (.amb b₁ b j .whole) true)
      (by rw [locVal_deref]; exact hu.ptrVal₁) hvol (slotAt_commit.mpr hs)
      (by rw [cellValAt_commit]; exact h5)
    exact reach_vcg_incLAmb hIK hF ⟨hu, hpost⟩ (.inr hlt) hKb hK hI
      fun hF' ⟨f, hM, h₀, hmono⟩ hK' ⟨_, _, hq, hc'⟩ hI' => by
        cases hq
        exact hk _ _ (cell6 hT (slotAt_commit.mpr hs)) (fun _ => hc')
          ⟨f, _, _, by rw [setMem_ambChoice, hM], by rw [h₀], hmono⟩ hF'
          (by simpa only [setMem_next] using hK') hI'

end

/-! ### naugraph.c:664, `++i, gi += m` -/

/-- `graph`, `unsigned long` under its typedef name. -/
abbrev tG : QualType := .mk (.int .ulong) {} (some "graph")
/-- `graph *`. -/
abbrev tPG : QualType := .mk (.pointer tG) {} none

/-- `++i, gi += m`, in `int` and `graph *` (8-byte elements). -/
abbrev step664 (l₁ l₂ l₃ l₄ l₅ l₆ l₇ : SrcPos) : Ast.Expr :=
  .mk (.comma (incE true (.mk (.var (.local "i")) tI .lvalue l₁) l₂)
    (.mk (.ptrCompoundAssign (.mk (.var (.local "gi")) tPG .lvalue l₃) (rdV "m" l₄ l₅) 8 false) tPG .rvalue l₆))
    tPG .rvalue l₇

/-- The `for` statement at naugraph.c:664 in the frontend's tree (module documentation); its
step is `step664_eq`'s. -/
def densenautyFor : Option Stmt :=
  match TrackerTheorems.NautyCanonIO.naugraph.functions[374]? with
  | some d => if d.symbol = "densenauty" then
      match d.body with
      | some b => match b.body with
        | .block _ ss => match ss[5]? with
          | some (Stmt.ite _ (Stmt.block _ ts) _) => match ts[0]? with
            | some (Stmt.block _ us) => us[1]?
            | _ => none
          | _ => none
        | _ => none
      | none => none
    else none
  | none => none

set_option maxRecDepth 200000 in
/-- **The frontend's naugraph.c:664 step is `++i, gi += m`.** -/
theorem step664_eq : ∃ (c : Option Ast.Expr) (body : Stmt) (i : ForInit) (l₁ l₂ l₃ l₄ l₅ l₆ l₇ : SrcPos),
    densenautyFor = some (.for c (some (step664 l₁ l₂ l₃ l₄ l₅ l₆ l₇)) body i) :=
  ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩

section
variable {L : Linked} {heap : Bool} {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop}
  {log : List Event} {m₀ : Mem} {A : Act} {S : List Scope} {M : Mem} {k : Cont} {stk : List Frame}

theorem extCalls_of_keptOut {X : List BlockId} {M M' : Mem} (h : KeptOut X M M') : M'.extCalls = M.extCalls := by
  have e : (stepRest M').extCalls = (stepRest M).extCalls := by rw [h.rest]
  exact e

variable {l₁ l₂ l₃ l₄ l₅ l₆ l₇ : SrcPos}

/-- **The pass's step `++i, gi += m` with `gi` holding a `malloc` result's ambiguity**,
uncommitted or committed to the upper block (module documentation): the frame at exactly
`m₀.commit (.amb b₁ b₂ j ps) true` (the protected blocks' bound is `hK`, by `commit_next`),
`i`'s new value `v'`, `gi` holding `.blk b₂ (8 y) ps`, every other block below `M.next` (a
`malloc` block among them) unchanged, the record of library calls unchanged, and the class
committed to `b₂` after it. -/
theorem step664_cases (hT : L.target = .x86_64_linux) (hIK : IKeep I K) (hF : FrB heap L m₀ A S M)
    {s : Slot} (hl : look S "i" = some s) (hlay : s.lay = .int 4 true 4) {z : Int} (hv : s.v = .int z)
    (hlo : LayOK L A tI (.int 4 true 4)) {r : Int} (har : intArith .add true 32 z 1 = some r)
    {v' : Int} (hw : wrapInt true 4 (convInt L.target .int r) = v') (hz0 : -2 ^ 31 ≤ z) (hz1 : z < 2 ^ 31)
    {sp : Slot} (hlp : look (upd S "i" (.int v')) "gi" = some sp) (hlayp : sp.lay = .ptr)
    {b₁ b₂ : BlockId} {j : Nat} {ps : PtrSub} (hvp : sp.v = .ptr (.amb b₁ b₂ j ps))
    (hch : M.choiceOf j = none ∨ M.choiceOf j = some true)
    {blk : Block} (hb : M.blocks b₂ = some blk) (hne : b₂ ≠ s.b) (hal : blk.alive = true)
    (hob : blk.isObject = true) (hlop : LayOK L A tPG .ptr) {y : Int}
    (hy : ∀ M₁, FrB heap L m₀ A (upd S "i" (.int v')) M₁ → KeptOut [s.b] M M₁ →
      VerifiedCC.Logic.pureVal ⟨L, A⟩ M₁ (rdV "m" l₄ l₅) = some y)
    (hy1 : 1 ≤ y) (hks : y * 8 ≤ blk.size)
    {c : Option Ast.Expr} {body : Stmt} {i : ForInit} (hK : ∀ b, K b → b < m₀.next)
    (hI : I (.stmt .null (.loopFor c (some (step664 l₁ l₂ l₃ l₄ l₅ l₆ l₇)) body i k) A stk M, log))
    (h : ∀ M', FrB heap L (m₀.commit (.amb b₁ b₂ j ps) true) A
        (upd (upd S "i" (.int v')) "gi" (.ptr (.blk b₂ (y * 8).toNat ps))) M' →
      (∀ b', b' < M.next → b' ≠ s.b → b' ≠ sp.b → M'.blocks b' = M.blocks b') →
      M'.extCalls = M.extCalls → M'.choiceOf j = some true →
      I (.stmt (.for c (some (step664 l₁ l₂ l₃ l₄ l₅ l₆ l₇)) body i) k A stk M', log) →
      Reach (openLTS L E) I W Q (.stmt (.for c (some (step664 l₁ l₂ l₃ l₄ l₅ l₆ l₇)) body i) k A stk M', log)) :
    Reach (openLTS L E) I W Q (.stmt .null (.loopFor c (some (step664 l₁ l₂ l₃ l₄ l₅ l₆ l₇)) body i k) A stk M, log) := by
  have hzc : convInt L.target .int z = z := by
    rw [convInt_signed (by decide) (by rw [hT]; rfl) (by rw [hT]; decide) (by rw [hT]; exact hz0)
      (by rw [hT]; exact hz1)]
  exact reach_vcg_nullForIncPtrCompoundAmb hIK hF hl hlay hv hlo rfl (inc := true) rfl rfl hzc har rfl hw hlp hlayp hvp
    hch hb hne hal hob hlop rfl hy (sz := 8) (by push_cast; omega) hks hK hI fun M' hF' hko hc' hI' => h M' hF'
      (fun b' hb' h1 h2 => by
        rw [hko.blocks b' (by simpa [commit_next] using hb') (by simp [h1, h2]), PtrTo.commit_blocks])
      (by
        have e := extCalls_of_keptOut hko
        obtain ⟨f, hf⟩ := commit_eta M (.amb b₁ b₂ j ps) true
        rw [hf] at e; exact e)
      hc' hI'


/-! ### naugraph.c:155, `++i, ph += M` with `ph` committed -/

/-- `set`, `unsigned long` under its typedef name. -/
abbrev tSet : QualType := .mk (.int .ulong) {} (some "set")
/-- `set *`. -/
abbrev tPSet : QualType := .mk (.pointer tSet) {} none

/-- `++i, ph += m`, in `int` and `set *` (8-byte elements): updatecan's step at naugraph.c:155
(`M` is `m` when `MAXN` is 0). -/
abbrev step155 (l₁ l₂ l₃ l₄ l₅ l₆ l₇ : SrcPos) : Ast.Expr :=
  .mk (.comma (incE true (.mk (.var (.local "i")) tI .lvalue l₁) l₂)
    (.mk (.ptrCompoundAssign (.mk (.var (.local "ph")) tPSet .lvalue l₃) (rdV "m" l₄ l₅) 8 false) tPSet .rvalue l₆))
    tPSet .rvalue l₇

/-- **updatecan's step `++i, ph += m` with `ph` holding a `malloc` result's ambiguity already
committed to its upper block** (after pass 1's writes through `ph`; `reach_vcg_nullForIncPtrCompoundLit`
through the literal `litC`, `.blk b₂ 0 ps`): `ph` holds `.blk b₂ (8 y) ps` after it, every other
block below `M.next` (a `malloc` block among them) is unchanged, and so are the choices. -/
theorem step155_committed (hT : L.target = .x86_64_linux) (hIK : IKeep I K) (hF : FrB heap L m₀ A S M)
    {s : Slot} (hl : look S "i" = some s) (hlay : s.lay = .int 4 true 4) {z : Int} (hv : s.v = .int z)
    (hlo : LayOK L A tI (.int 4 true 4)) {r : Int} (har : intArith .add true 32 z 1 = some r)
    {v' : Int} (hw : wrapInt true 4 (convInt L.target .int r) = v') (hz0 : -2 ^ 31 ≤ z) (hz1 : z < 2 ^ 31)
    {sp : Slot} (hlp : look (upd S "i" (.int v')) "ph" = some sp) (hlayp : sp.lay = .ptr)
    {b₁ b₂ : BlockId} {j : Nat} {ps : PtrSub} (hvp : sp.v = .ptr (.amb b₁ b₂ j ps))
    (hc : M.choiceOf j = some true)
    {blk : Block} (hb : M.blocks b₂ = some blk) (hal : blk.alive = true)
    (hob : blk.isObject = true) (hlop : LayOK L A tPSet .ptr) {y : Int}
    (hy : ∀ M₁, FrB heap L m₀ A (upd S "i" (.int v')) M₁ → KeptOut [s.b] M M₁ →
      VerifiedCC.Logic.pureVal ⟨L, A⟩ M₁ (rdV "m" l₄ l₅) = some y)
    (hy0 : 0 ≤ y) (hks : y * 8 ≤ blk.size)
    {c : Option Ast.Expr} {body : Stmt} {i : ForInit} (hK : ∀ b, K b → b < m₀.next)
    (hI : I (.stmt .null (.loopFor c (some (step155 l₁ l₂ l₃ l₄ l₅ l₆ l₇)) body i k) A stk M, log))
    (h : ∀ M', FrB heap L m₀ A (upd (upd S "i" (.int v')) "ph" (.ptr (.blk b₂ (y * 8).toNat ps))) M' →
      (∀ b', b' < M.next → b' ≠ s.b → b' ≠ sp.b → M'.blocks b' = M.blocks b') →
      (∀ j', M'.choiceOf j' = M.choiceOf j') →
      I (.stmt (.for c (some (step155 l₁ l₂ l₃ l₄ l₅ l₆ l₇)) body i) k A stk M', log) →
      Reach (openLTS L E) I W Q (.stmt (.for c (some (step155 l₁ l₂ l₃ l₄ l₅ l₆ l₇)) body i) k A stk M', log)) :
    Reach (openLTS L E) I W Q (.stmt .null (.loopFor c (some (step155 l₁ l₂ l₃ l₄ l₅ l₆ l₇)) body i k) A stk M, log) := by
  have hzc : convInt L.target .int z = z := by
    rw [convInt_signed (by decide) (by rw [hT]; rfl) (by rw [hT]; decide) (by rw [hT]; exact hz0)
      (by rw [hT]; exact hz1)]
  have hlit : litC M (.amb b₁ b₂ j ps) = .blk b₂ 0 ps := by simp [litC, hc]
  have hadd : addPtr M (.blk b₂ 0 ps) (cpdBy false y 8) =
      some (.blk b₂ ((((0 : Nat) : Int) + cpdBy false y 8).toNat) ps) := by
    have h0 : 0 ≤ y * 8 := by omega
    simp [addPtr, cpdBy, hb, hal, hob, h0, hks]
  have e : ((((0 : Nat) : Int) + cpdBy false y 8).toNat) = (y * 8).toNat := by simp [cpdBy]
  exact reach_vcg_nullForIncPtrCompoundLit hIK hF hl hlay hv hlo rfl (inc := true) rfl rfl hzc har rfl hw hlp hlayp
    hvp hlit hlop rfl hy hadd hK hI fun M' hF' hko hch' hI' => h M' (by rw [← e]; exact hF')
      (fun b' hb' h1 h2 => hko.blocks b' hb' (by simp [h1, h2])) hch' hI'


/-- **`reach_vcg_nullForIncPtrCompoundLit` from a nonzero offset**: `ph` holding `.blk b₂ 8 ps`
into a 16-byte block, `m`'s value 1 word, holds the one-past pointer `.blk b₂ 16 ps` after the
step. -/
theorem step155_blk (hT : L.target = .x86_64_linux) (hIK : IKeep I K) (hF : FrB heap L m₀ A S M)
    {s : Slot} (hl : look S "i" = some s) (hlay : s.lay = .int 4 true 4) {z : Int} (hv : s.v = .int z)
    (hlo : LayOK L A tI (.int 4 true 4)) {r : Int} (har : intArith .add true 32 z 1 = some r)
    {v' : Int} (hw : wrapInt true 4 (convInt L.target .int r) = v') (hz0 : -2 ^ 31 ≤ z) (hz1 : z < 2 ^ 31)
    {sp : Slot} (hlp : look (upd S "i" (.int v')) "ph" = some sp) (hlayp : sp.lay = .ptr)
    {b₂ : BlockId} {ps : PtrSub} (hvp : sp.v = .ptr (.blk b₂ 8 ps))
    {blk : Block} (hb : M.blocks b₂ = some blk) (hal : blk.alive = true)
    (hob : blk.isObject = true) (hsz : blk.size = 16) (hlop : LayOK L A tPSet .ptr)
    (hy : ∀ M₁, FrB heap L m₀ A (upd S "i" (.int v')) M₁ → KeptOut [s.b] M M₁ →
      VerifiedCC.Logic.pureVal ⟨L, A⟩ M₁ (rdV "m" l₄ l₅) = some 1)
    {c : Option Ast.Expr} {body : Stmt} {i : ForInit} (hK : ∀ b, K b → b < m₀.next)
    (hI : I (.stmt .null (.loopFor c (some (step155 l₁ l₂ l₃ l₄ l₅ l₆ l₇)) body i k) A stk M, log))
    (h : ∀ M', FrB heap L m₀ A (upd (upd S "i" (.int v')) "ph" (.ptr (.blk b₂ 16 ps))) M' →
      I (.stmt (.for c (some (step155 l₁ l₂ l₃ l₄ l₅ l₆ l₇)) body i) k A stk M', log) →
      Reach (openLTS L E) I W Q (.stmt (.for c (some (step155 l₁ l₂ l₃ l₄ l₅ l₆ l₇)) body i) k A stk M', log)) :
    Reach (openLTS L E) I W Q (.stmt .null (.loopFor c (some (step155 l₁ l₂ l₃ l₄ l₅ l₆ l₇)) body i k) A stk M, log) := by
  have hzc : convInt L.target .int z = z := by
    rw [convInt_signed (by decide) (by rw [hT]; rfl) (by rw [hT]; decide) (by rw [hT]; exact hz0)
      (by rw [hT]; exact hz1)]
  have hadd : addPtr M (.blk b₂ 8 ps) (cpdBy false 1 8) =
      some (.blk b₂ ((((8 : Nat) : Int) + cpdBy false 1 8).toNat) ps) := by
    simp [addPtr, cpdBy, hb, hal, hob, hsz]
  have e : ((((8 : Nat) : Int) + cpdBy false 1 8).toNat) = 16 := by simp [cpdBy]
  exact reach_vcg_nullForIncPtrCompoundLit hIK hF hl hlay hv hlo rfl (inc := true) rfl rfl hzc har rfl hw hlp hlayp
    hvp (q := .blk b₂ 8 ps) rfl hlop rfl hy hadd hK hI fun M' hF' _ _ hI' => h M' (by rw [← e]; exact hF') hI'

end

end VerifiedCC.Logic.VCG.Examples.IncLAmb
