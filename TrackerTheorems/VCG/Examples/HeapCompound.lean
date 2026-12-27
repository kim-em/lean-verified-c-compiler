/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.VCG.HeapCompound
import TrackerTheorems.VCG.Examples.HeapDest

/-!
# Compound assignments through an ambiguous pointer cell

For `VCG/HeapCompound.lean`, in `HeapAmb.lean`'s setting: `p` holds the
start of `b₁`, `q` the ambiguity `.amb b₁ b₂ i` with no choice made, `b₂`
an array of `int`s (`IntsAt`), reused (below the entry memory's `next`)
or a block of the environment's heap. `q[1] |= p[0];` reads `q[1]`
through the real location and stores the bitwise or of it and `p[0]`
(shortprune's and fmptn's `&=`/`|=` shape, at `int`). The arithmetic's
result `z` is a premise; `bitOr_some` shows one always exists. The
continuation receives the post-store `cellValAt` equality of the element
(the value `z`, converted back to `int`), the destination and the cells
after the write.

The two points where the real run commits `q`'s class: the pointer step
`q + 1` (`ptrAdd_amb_commits`, `HeapAmb.lean`), or, for `*q |= …`, the
node's own read; an early held read (`Red.compoundRead`) cannot be made
through the uncommitted location (`early_read_needs_settled`).
-/

namespace VerifiedCC.Logic.VCG.Examples.HeapCompoundEx

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast TrackerTheorems.Run
open VerifiedCC.Logic.VCG.Examples.HeapAmbEx VerifiedCC.Logic.VCG.Examples.HeapDestEx

/-- `q[1] |= p[0]`, as the frontend writes it at `int`. -/
abbrev orAsg (l : SrcPos) : Ast.Expr :=
  .mk (.compoundAssign .bitOr (.signed 32) (lidx "q" 1 l) (idx "p" 0 l) tI .usualArith .assign false) tI .rvalue l

/-- The arithmetic of `|=` always has a result. -/
theorem bitOr_some (a b : Int) : ∃ z, intArith .bitOr true 32 a b = some z := ⟨_, rfl⟩

/-- An uncommitted ambiguity is not settled: an early read through it
would commit, so `Red.compoundRead` (whose read keeps the memory) cannot
take it. -/
theorem early_read_needs_settled {M : Mem} {b₁ b₂ : BlockId} {i : Nat} (hch : M.choiceOf i = none) :
    ¬ Settled M (.amb b₁ b₂ i .whole) ∧ M.commit (.amb b₁ b₂ i .whole) true ≠ M := by
  refine ⟨fun h => by simpa [hch] using h b₁ b₂ i .whole rfl, fun h => ?_⟩
  have := PtrTo.choiceOf_commit_self (m := M) (b₁ := b₁) (b₂ := b₂) (s := .whole) hch
  rw [h, hch] at this; cases this

section
variable {L : Linked} {E' : EnvSpec} {I : State × List Event → Prop} {K : BlockId → Prop} {W Q : State × List Event → Prop}
  {log : List Event} {heap : Bool} {m₀ : Mem} {A : Act} {S : List Scope} {M : Mem} {k : Cont} {stk : List Frame}

/-- **`q[1] |= p[0];` into a destination `b₂`**, either branch of
`HeapDest`: the element reads back `z` converted to `int`, at a real
memory of the run, with the destination and the cells after the write. -/
theorem orStore (hIK : IKeep I K) (hF : FrB heap L m₀ A S M) {l : SrcPos} {sp sq : Slot}
    (hlp : look S "p" = some sp) (hlq : look S "q" = some sq) (hspq : sp.b ≠ sq.b) (hlo : LayOK L A tP .ptr)
    (hacc : accessOf L.target (L.enums A.unit) tI = some (.int 4 true, 4)) {b₁ b₂ : BlockId} {i : Nat}
    (hp : ptrCellAt M sp.b 0 8 = some (.blk b₁ 0 .whole)) (hq : ptrCellAt M sq.b 0 8 = some (.amb b₁ b₂ i .whole))
    (hne : b₁ ≠ b₂) (hch : M.choiceOf i = none) {len₁ len₂ : Nat} {f₁ f₂ : Nat → Int}
    (hA₁ : IntsAt M b₁ 0 4 true len₁ f₁) (h₁ : 0 < len₁) (hA₂ : IntsAt M b₂ 0 4 true len₂ f₂) (h₂ : 1 < len₂)
    (hd : HeapDest m₀ M b₂) (hs : SlotAt M b₂ 4 4 4) (hKb : ¬ K b₂) (hK : ∀ b, K b → b < m₀.next) {z : Int}
    (hz : intArith .bitOr true 32 (convInt L.target .int (f₂ 1)) (f₁ 0) = some z)
    (hI : I (.stmt (.expr (orAsg l)) k A stk M, log))
    (h : ∀ m₀' M₁, FrB heap L (VerifiedCC.Logic.setMem m₀' b₂ 4 (cpdLBytes 4 (convInt L.target .int z))) A S
        (VerifiedCC.Logic.setMem M₁ b₂ 4 (cpdLBytes 4 (convInt L.target .int z))) →
      HInv M (cells sp.b sq.b b₁ b₂ i) M₁ →
      HeapDest (VerifiedCC.Logic.setMem m₀' b₂ 4 (cpdLBytes 4 (convInt L.target .int z)))
        (VerifiedCC.Logic.setMem M₁ b₂ 4 (cpdLBytes 4 (convInt L.target .int z))) b₂ →
      HCells (VerifiedCC.Logic.setMem M₁ b₂ 4 (cpdLBytes 4 (convInt L.target .int z))) (cells sp.b sq.b b₁ b₂ i) →
      cellValAt (VerifiedCC.Logic.setMem M₁ b₂ 4 (cpdLBytes 4 (convInt L.target .int z))) b₂ 4 4 true 4 =
        some (wrapInt true 4 (convInt L.target .int z)) →
      I (.stmt .null k A stk (VerifiedCC.Logic.setMem M₁ b₂ 4 (cpdLBytes 4 (convInt L.target .int z))), log) →
      Reach (openLTS L E') I W Q
        (.stmt .null k A stk (VerifiedCC.Logic.setMem M₁ b₂ 4 (cpdLBytes 4 (convInt L.target .int z))), log)) :
    Reach (openLTS L E') I W Q (.stmt (.expr (orAsg l)) k A stk M, log) := by
  obtain ⟨blk₂, hb₂, hok, hw⟩ := hs
  have ha₂ : M.aliveB b₂ = true := by simp only [Mem.aliveB, hb₂]; exact hok.2.1
  have hs₂ : 0 < M.blockSize b₂ := by simp only [Mem.blockSize, hb₂]; have := hok.2.2.2.1; omega
  obtain ⟨hE, hqv, hv⟩ := storeView (l := l) hF hlp hlq hspq hlo hacc hp hq hne hch hA₁ h₁ ha₂ hs₂
  have hx : cellValAt M b₂ 4 4 true 4 = some (f₂ 1) := by simpa using hA₂.val 1 h₂
  refine reach_vcg_compoundHDest hIK hF hE (hfrag_lidx "q" 1 l) (hloc_q1 hqv hb₂ hok) rfl
    (by simp [volFree, namedObj, ptrObj]) rfl rfl hacc ⟨blk₂, hb₂, hok, hw⟩ hx hd (hfrag_idx "p" 0 l) hv
    ⟨rfl, rfl⟩ ⟨.int, true, 32, rfl, rfl, hz⟩ hKb hK hI
    fun m₀' M₁ _ _ _ hI₁ _ hF₁ _ hd₁ hE₁ hI' => h m₀' M₁ hF₁ hI₁ hd₁ (hE₁ ?_) ?_ hI'
  · intro c hc
    simp only [cells, List.mem_cons, List.not_mem_nil, or_false] at hc
    have hne₂ : ∀ {s : Slot} {x : String}, look S x = some s → s.b ≠ b₂ := fun hl =>
      hF.dest_ne_slot hd (lookL_mem hl).1
    rcases hc with rfl | rfl
    · exact hne₂ hlp
    · exact hne₂ hlq
  · exact cellValAt_setMem_self ⟨blk₂, by rw [hI₁.blocks]; exact hb₂, hok⟩ _

/-- The reuse case: `b₂` below the entry memory's `next`, live and
pointed to by `q`'s cell. -/
example (hIK : IKeep I K) (hF : FrB heap L m₀ A S M) {l : SrcPos} {sp sq : Slot}
    (hlp : look S "p" = some sp) (hlq : look S "q" = some sq) (hspq : sp.b ≠ sq.b) (hlo : LayOK L A tP .ptr)
    (hacc : accessOf L.target (L.enums A.unit) tI = some (.int 4 true, 4)) {b₁ b₂ : BlockId} {i : Nat}
    (hp : ptrCellAt M sp.b 0 8 = some (.blk b₁ 0 .whole)) (hq : ptrCellAt M sq.b 0 8 = some (.amb b₁ b₂ i .whole))
    (hne : b₁ ≠ b₂) (hch : M.choiceOf i = none) {len₁ len₂ : Nat} {f₁ f₂ : Nat → Int}
    (hA₁ : IntsAt M b₁ 0 4 true len₁ f₁) (h₁ : 0 < len₁) (hA₂ : IntsAt M b₂ 0 4 true len₂ f₂) (h₂ : 1 < len₂)
    (hb : b₂ < m₀.next) (hlv : LiveAt M b₂ 8 4) (hs : SlotAt M b₂ 4 4 4) (hKb : ¬ K b₂)
    (hK : ∀ b, K b → b < m₀.next) {z : Int}
    (hz : intArith .bitOr true 32 (convInt L.target .int (f₂ 1)) (f₁ 0) = some z)
    (hI : I (.stmt (.expr (orAsg l)) k A stk M, log))
    (h : ∀ m₀' M₁, FrB heap L (VerifiedCC.Logic.setMem m₀' b₂ 4 (cpdLBytes 4 (convInt L.target .int z))) A S
        (VerifiedCC.Logic.setMem M₁ b₂ 4 (cpdLBytes 4 (convInt L.target .int z))) →
      HInv M (cells sp.b sq.b b₁ b₂ i) M₁ →
      HeapDest (VerifiedCC.Logic.setMem m₀' b₂ 4 (cpdLBytes 4 (convInt L.target .int z)))
        (VerifiedCC.Logic.setMem M₁ b₂ 4 (cpdLBytes 4 (convInt L.target .int z))) b₂ →
      HCells (VerifiedCC.Logic.setMem M₁ b₂ 4 (cpdLBytes 4 (convInt L.target .int z))) (cells sp.b sq.b b₁ b₂ i) →
      cellValAt (VerifiedCC.Logic.setMem M₁ b₂ 4 (cpdLBytes 4 (convInt L.target .int z))) b₂ 4 4 true 4 =
        some (wrapInt true 4 (convInt L.target .int z)) →
      I (.stmt .null k A stk (VerifiedCC.Logic.setMem M₁ b₂ 4 (cpdLBytes 4 (convInt L.target .int z))), log) →
      Reach (openLTS L E') I W Q
        (.stmt .null k A stk (VerifiedCC.Logic.setMem M₁ b₂ 4 (cpdLBytes 4 (convInt L.target .int z))), log)) :
    Reach (openLTS L E') I W Q (.stmt (.expr (orAsg l)) k A stk M, log) :=
  orStore hIK hF hlp hlq hspq hlo hacc hp hq hne hch hA₁ h₁ hA₂ h₂
    (HeapDest.of_reuse hb hlv (ptrToAt_q hq hne hch)) hs hKb hK hz hI h

/-- The other branch: `b₂` a block of the environment's heap (allocated
in this frame, say). -/
example (hIK : IKeep I K) (hF : FrB heap L m₀ A S M) {l : SrcPos} {sp sq : Slot}
    (hlp : look S "p" = some sp) (hlq : look S "q" = some sq) (hspq : sp.b ≠ sq.b) (hlo : LayOK L A tP .ptr)
    (hacc : accessOf L.target (L.enums A.unit) tI = some (.int 4 true, 4)) {b₁ b₂ : BlockId} {i : Nat}
    (hp : ptrCellAt M sp.b 0 8 = some (.blk b₁ 0 .whole)) (hq : ptrCellAt M sq.b 0 8 = some (.amb b₁ b₂ i .whole))
    (hne : b₁ ≠ b₂) (hch : M.choiceOf i = none) {len₁ len₂ : Nat} {f₁ f₂ : Nat → Int}
    (hA₁ : IntsAt M b₁ 0 4 true len₁ f₁) (h₁ : 0 < len₁) (hA₂ : IntsAt M b₂ 0 4 true len₂ f₂) (h₂ : 1 < len₂)
    (hh : HeapBlock M b₂) (hs : SlotAt M b₂ 4 4 4) (hKb : ¬ K b₂) (hK : ∀ b, K b → b < m₀.next) {z : Int}
    (hz : intArith .bitOr true 32 (convInt L.target .int (f₂ 1)) (f₁ 0) = some z)
    (hI : I (.stmt (.expr (orAsg l)) k A stk M, log))
    (h : ∀ m₀' M₁, FrB heap L (VerifiedCC.Logic.setMem m₀' b₂ 4 (cpdLBytes 4 (convInt L.target .int z))) A S
        (VerifiedCC.Logic.setMem M₁ b₂ 4 (cpdLBytes 4 (convInt L.target .int z))) →
      HInv M (cells sp.b sq.b b₁ b₂ i) M₁ →
      HeapDest (VerifiedCC.Logic.setMem m₀' b₂ 4 (cpdLBytes 4 (convInt L.target .int z)))
        (VerifiedCC.Logic.setMem M₁ b₂ 4 (cpdLBytes 4 (convInt L.target .int z))) b₂ →
      HCells (VerifiedCC.Logic.setMem M₁ b₂ 4 (cpdLBytes 4 (convInt L.target .int z))) (cells sp.b sq.b b₁ b₂ i) →
      cellValAt (VerifiedCC.Logic.setMem M₁ b₂ 4 (cpdLBytes 4 (convInt L.target .int z))) b₂ 4 4 true 4 =
        some (wrapInt true 4 (convInt L.target .int z)) →
      I (.stmt .null k A stk (VerifiedCC.Logic.setMem M₁ b₂ 4 (cpdLBytes 4 (convInt L.target .int z))), log) →
      Reach (openLTS L E') I W Q
        (.stmt .null k A stk (VerifiedCC.Logic.setMem M₁ b₂ 4 (cpdLBytes 4 (convInt L.target .int z))), log)) :
    Reach (openLTS L E') I W Q (.stmt (.expr (orAsg l)) k A stk M, log) :=
  orStore hIK hF hlp hlq hspq hlo hacc hp hq hne hch hA₁ h₁ hA₂ h₂ (.inl hh) hs hKb hK hz hI h

end

end VerifiedCC.Logic.VCG.Examples.HeapCompoundEx
