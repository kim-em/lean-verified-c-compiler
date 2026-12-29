/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCLogic.AssignChain
import TrackerTheorems.VCG.ReachPtrCompound
import TrackerTheorems.VCG.FrameStore

/-!
# Chained assignments to statics, outside the frame

`x₁ = x₂ = … = xₖ = e;` (nauty.c:872 `gca_first = allsamelevel =
eqlev_first = level;`, 880, and 334 `g = canong = NULL;`), with `e` pure
of value `w` and every `xᵢ` a variable of a block below the frame's entry
memory's `next` (`AsgChain`, `AssignChain.lean`): `AsgChain.exec` with the
frame moved by `FrB.setMemS_lt` once per link, its entry memory written too.

`w` is the chain's value as `e` gives it, not converted: every link
stores `bs`, the encoding of `w` at the one chunk `c` all the links share
(*Scope* in `AssignChain.lean`: mixed-type chains are a follow-up). The
block premise `hb` (`b < m₀.next`) admits, for a variable, only a static:
the frame's own locals are at or above `m₀.next`. `hst`: each store is
sound (`StoreOK`), the block unshared or the bytes shareable
(`StoreOK.encode_int` for an integer chain, any block).

* `StoresIn.kept`, `storeOK_setMems`, `FrB.setMems_lt`: the stores keep
  the protected blocks, each other's soundness, and the frame, in either
  mode.
* `vcg_assignChain`: the `Exec` rule.
* `reach_vcg_assignChain`: its `Reach` twin, in `reach_vcg_assignLt`'s
  premise order.
-/

namespace VerifiedCC.Logic.VCG

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast
  TrackerTheorems.Run

theorem _root_.VerifiedCC.Logic.StoresIn.kept {K : BlockId → Prop} {B : List BlockId} {m M : Mem} (h : StoresIn B m M)
    (hK : ∀ b ∈ B, ¬ K b) : Kept K m M := by
  induction h with
  | refl => exact Kept.refl _
  | set _ hb ih => exact ih.trans (Kept.setMem (hK _ hb) _ _)

theorem setMems_next (m : Mem) (B : List BlockId) (bs : List AByte) : (setMems m B bs).next = m.next := by
  induction B with
  | nil => rfl
  | cons b B ih => simp [ih]

theorem setMem_blocks_map (M : Mem) (b : BlockId) (off : Nat) (bs : List AByte) (b₀ : BlockId) :
    (VerifiedCC.Logic.setMem M b off bs).blocks b₀ =
      (M.blocks b₀).map fun blk => if b₀ = b then Mem.setBytes blk off bs else blk := by
  by_cases he : b₀ = b
  · subst he
    cases h : M.blocks b₀ with
    | none => simp [VerifiedCC.Logic.setMem, h]
    | some blk => simp [setMem_blocks_self h]
  · rw [setMem_blocks_ne he]; cases M.blocks b₀ <;> simp [he]

/-- A store changes no block's `shared` or `addr`. -/
theorem setMems_blocks_fields (M : Mem) (B : List BlockId) (bs : List AByte) (b₀ : BlockId) :
    ((setMems M B bs).blocks b₀).map (fun blk => (blk.shared, blk.addr)) =
      (M.blocks b₀).map (fun blk => (blk.shared, blk.addr)) := by
  induction B with
  | nil => rfl
  | cons b B ih =>
    rw [setMems_cons, setMem_blocks_map, Option.map_map, ← ih]
    cases (setMems M B bs).blocks b₀ <;> simp; split <;> simp [Mem.setBytes]

/-- **A store stays sound after stores into other blocks** (it reads only
the blocks' `shared` and `addr`). -/
theorem storeOK_setMems {M : Mem} {b : BlockId} {bs : List AByte} (h : StoreOK M b bs) (B : List BlockId)
    (bs' : List AByte) : StoreOK (setMems M B bs') b bs := by
  have hf := setMems_blocks_fields M B bs'
  rcases h with h | h
  · refine .inl fun blk hb => ?_
    have := hf b; rw [hb] at this
    cases hM : M.blocks b with
    | none => rw [hM] at this; cases this
    | some blk₀ => rw [hM] at this; simp at this; rw [this.1]; exact h _ hM
  · refine .inr fun x hx p k hxp b₀ hpb => ?_
    obtain ⟨blk₀, hb₀, hs, ha⟩ := h x hx p k hxp b₀ hpb
    have := hf b₀; rw [hb₀] at this
    cases hM : (setMems M B bs').blocks b₀ with
    | none => rw [hM] at this; cases this
    | some blk => rw [hM] at this; simp at this; exact ⟨blk, rfl, this.1 ▸ hs, this.2 ▸ ha⟩

/-- The ambiguities of the bytes `bs`, which may join `M`, may join it
after a store of `bs` (`AmbJoin.shift`: the store adds only those). -/
theorem AmbJoin.setMem_self {M : Mem} {bs : List AByte} (h : AmbJoin M (BytesAmb bs)) (b : BlockId) (off : Nat) :
    AmbJoin (VerifiedCC.Logic.setMem M b off bs) (BytesAmb bs) :=
  AmbJoin.shift (Y := BytesAmb bs) (h.mono fun _ _ _ h => h.elim id id) (by simp) (by simp)
    (KeepsAddr.setMem _ _ _ _) fun _ _ _ ha => AmbAt.setMem ha

/-- The same, after the stores of `bs` into the blocks `B`. -/
theorem AmbJoin.setMems_self {M : Mem} {bs : List AByte} (h : AmbJoin M (BytesAmb bs)) (B : List BlockId) :
    AmbJoin (setMems M B bs) (BytesAmb bs) := by
  induction B with
  | nil => exact h
  | cons b B ih => exact AmbJoin.setMem_self ih b 0

section
variable {heap : Bool} {L : Linked} {m₀ : Mem} {A : Act} {S : List Scope} {M : Mem}

/-- **The frame after stores into blocks below its entry memory's
`next`**, each sound (`StoreOK`), made on both sides, the bytes'
ambiguities joining `M` (`AmbJoin`, as for one store, `FrB.setMemS_lt`). -/
theorem FrB.setMems_lt (hF : FrB heap L m₀ A S M) {B : List BlockId} {bs : List AByte}
    (hb : ∀ b ∈ B, b < m₀.next) (hst : ∀ b ∈ B, StoreOK M b bs)
    (hbs : AmbJoin M (BytesAmb bs) := by amb_none) :
    FrB heap L (setMems m₀ B bs) A S (setMems M B bs) := by
  induction B with
  | nil => exact hF
  | cons b B ih =>
    have ih' := ih (fun b' h => hb b' (List.mem_cons_of_mem _ h)) (fun b' h => hst b' (List.mem_cons_of_mem _ h))
    exact ih'.setMemS_lt (by rw [setMems_next]; exact hb b (List.mem_cons_self ..))
      (storeOK_setMems (hst b (List.mem_cons_self ..)) B bs) 0 (AmbJoin.setMems_self hbs B)

end

section
variable {heap : Bool} {L : Linked} {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop} {log : List Event}
  {m₀ : Mem} {A : Act} {S : List Scope} {M : Mem} {k : Cont} {stk : List Frame} {c : Chunk} {w : Val}
  {bs : List AByte} {e : Ast.Expr} {B : List BlockId}

/-- **`x₁ = … = xₖ = e;` into statics** (module documentation): the frame
holds after the stores, made on both sides. -/
theorem vcg_assignChain (hF : FrB heap L m₀ A S M) (ha : AsgChain ⟨L, A⟩ M c w bs e B) (hb : ∀ b ∈ B, b < m₀.next)
    (hst : ∀ b ∈ B, StoreOK M b bs) {Q' : State → Prop}
    (h : ∀ M', FrB heap L (setMems m₀ B bs) A S M' → Exec L E log Q' (.stmt .null k A stk M'))
    (hbs : AmbJoin M (BytesAmb bs) := by amb_none) :
    Exec L E log Q' (.stmt (.expr e) k A stk M) :=
  ha.exec (h _ (hF.setMems_lt hb hst hbs))

/-- **The `Reach` twin of `vcg_assignChain`**, the blocks not protected
(`¬ K b`), in `reach_vcg_assignLt`'s premise order. -/
theorem reach_vcg_assignChain (hIK : IKeep I K) (hF : FrB heap L m₀ A S M) (ha : AsgChain ⟨L, A⟩ M c w bs e B)
    (hb : ∀ b ∈ B, b < m₀.next) (hst : ∀ b ∈ B, StoreOK M b bs)
    (hKb : ∀ b ∈ B, ¬ K b) (hK : ∀ b, K b → b < m₀.next) (hI : I (.stmt (.expr e) k A stk M, log))
    (h : ∀ M', FrB heap L (setMems m₀ B bs) A S M' → (∀ b', K b' → b' < (setMems m₀ B bs).next) →
      I (.stmt .null k A stk M', log) → Reach (openLTS L E) I W Q (.stmt .null k A stk M', log))
    (hbs : AmbJoin M (BytesAmb bs) := by amb_none) :
    Reach (openLTS L E) I W Q (.stmt (.expr e) k A stk M, log) := by
  obtain ⟨F, μ, hC, h0⟩ := ha.forms
  refine reach_formsStmt hIK hC.forms h0 (fun r M' hr hd => ?_) (fun r M' hr => (hC.stores_same hr).kept hKb) hI ?_
  · obtain ⟨f, rfl⟩ := hC.done_val hr hd; exact ⟨w, f, rfl⟩
  · intro r M' hr hd hI'
    obtain rfl := hC.fin_same (setMems_ambChoice M B bs) hr hd
    exact h _ (hF.setMems_lt hb hst hbs) (by rw [setMems_next]; exact hK) hI'

end

/-! ### Regression: nauty.c:872 and 880

The frontend's form of `gca_first = allsamelevel = eqlev_first = level;`
(872) and `canonlevel = eqlev_canon = gca_canon = level;` (880): bare
nested assignments to `int` statics, the innermost operand `level`'s
lvalue conversion. Three links over a pure integer. -/

section
variable {X : Ctx} {m : Mem} {c : Chunk} {v : Int} {bs : List AByte} {t ty : QualType} {cat : ValueCat}
  {l : SrcPos} {e : Ast.Expr} {b₁ b₂ b₃ al₁ al₂ al₃ : Nat}

/-- The chain of three links whose variables are `x₁`, `x₂`, `x₃`. -/
theorem asgChain_three {r₁ r₂ r₃ : VarRef}
    (h₁ : LinkV X (.mk (.var r₁) t .lvalue l) b₁ c al₁ (.int v) bs)
    (h₂ : LinkV X (.mk (.var r₂) t .lvalue l) b₂ c al₂ (.int v) bs)
    (h₃ : LinkV X (.mk (.var r₃) t .lvalue l) b₃ c al₃ (.int v) bs)
    (h₁₂ : b₁ ≠ b₂) (h₁₃ : b₁ ≠ b₃) (h₂₃ : b₂ ≠ b₃)
    (hs₁ : SlotAt m b₁ 0 c.size al₁) (hs₂ : SlotAt m b₂ 0 c.size al₂) (hs₃ : SlotAt m b₃ 0 c.size al₃)
    (he : AsgChain X m c (.int v) bs e []) :
    AsgChain X m c (.int v) bs
      (.mk (.assign (.mk (.var r₁) t .lvalue l)
        (.mk (.assign (.mk (.var r₂) t .lvalue l)
          (.mk (.assign (.mk (.var r₃) t .lvalue l) e) ty cat l)) ty cat l)) ty cat l) [b₁, b₂, b₃] :=
  .link h₁ (by simp [h₁₂, h₁₃]) hs₁ (.link h₂ (by simp [h₂₃]) hs₂ (.link h₃ (by simp) hs₃ he))

/-- nauty.c:872. -/
example (h₁ : LinkV X (.mk (.var (.global "gca_first" none)) t .lvalue l) b₁ c al₁ (.int v) bs)
    (h₂ : LinkV X (.mk (.var (.global "allsamelevel" none)) t .lvalue l) b₂ c al₂ (.int v) bs)
    (h₃ : LinkV X (.mk (.var (.global "eqlev_first" none)) t .lvalue l) b₃ c al₃ (.int v) bs)
    (h₁₂ : b₁ ≠ b₂) (h₁₃ : b₁ ≠ b₃) (h₂₃ : b₂ ≠ b₃)
    (hs₁ : SlotAt m b₁ 0 c.size al₁) (hs₂ : SlotAt m b₂ 0 c.size al₂) (hs₃ : SlotAt m b₃ 0 c.size al₃)
    {lv : Ast.Expr} {cst fe : Bool} {rp : List ConvKind} {lt : QualType}
    (hg : Good X m (.mk (.conv .lvalue lv cst fe rp) lt .rvalue l))
    (hv : pureVal X m (.mk (.conv .lvalue lv cst fe rp) lt .rvalue l) = some v) :
    AsgChain X m c (.int v) bs
      (.mk (.assign (.mk (.var (.global "gca_first" none)) t .lvalue l)
        (.mk (.assign (.mk (.var (.global "allsamelevel" none)) t .lvalue l)
          (.mk (.assign (.mk (.var (.global "eqlev_first" none)) t .lvalue l)
            (.mk (.conv .lvalue lv cst fe rp) lt .rvalue l)) ty cat l)) ty cat l)) ty cat l) [b₁, b₂, b₃] :=
  asgChain_three h₁ h₂ h₃ h₁₂ h₁₃ h₂₃ hs₁ hs₂ hs₃ (.pureInt hg hv)

/-- nauty.c:880. -/
example (h₁ : LinkV X (.mk (.var (.global "canonlevel" none)) t .lvalue l) b₁ c al₁ (.int v) bs)
    (h₂ : LinkV X (.mk (.var (.global "eqlev_canon" none)) t .lvalue l) b₂ c al₂ (.int v) bs)
    (h₃ : LinkV X (.mk (.var (.global "gca_canon" none)) t .lvalue l) b₃ c al₃ (.int v) bs)
    (h₁₂ : b₁ ≠ b₂) (h₁₃ : b₁ ≠ b₃) (h₂₃ : b₂ ≠ b₃)
    (hs₁ : SlotAt m b₁ 0 c.size al₁) (hs₂ : SlotAt m b₂ 0 c.size al₂) (hs₃ : SlotAt m b₃ 0 c.size al₃)
    {lv : Ast.Expr} {cst fe : Bool} {rp : List ConvKind} {lt : QualType}
    (hg : Good X m (.mk (.conv .lvalue lv cst fe rp) lt .rvalue l))
    (hv : pureVal X m (.mk (.conv .lvalue lv cst fe rp) lt .rvalue l) = some v) :
    AsgChain X m c (.int v) bs
      (.mk (.assign (.mk (.var (.global "canonlevel" none)) t .lvalue l)
        (.mk (.assign (.mk (.var (.global "eqlev_canon" none)) t .lvalue l)
          (.mk (.assign (.mk (.var (.global "gca_canon" none)) t .lvalue l)
            (.mk (.conv .lvalue lv cst fe rp) lt .rvalue l)) ty cat l)) ty cat l)) ty cat l) [b₁, b₂, b₃] :=
  asgChain_three h₁ h₂ h₃ h₁₂ h₁₃ h₂₃ hs₁ hs₂ hs₃ (.pureInt hg hv)

end

end VerifiedCC.Logic.VCG
