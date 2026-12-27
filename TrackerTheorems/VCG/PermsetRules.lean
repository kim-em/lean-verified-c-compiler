/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.VCG.CompoundLt
import TrackerTheorems.VCG.PtrEq
import TrackerTheorems.VCG.ReachIncStmt
import TrackerTheorems.VCG.ReachPtrCompound
import VerifiedCCLogic.AssignPreInc
import TrackerTheorems.VCG.Tactic

/-!
# Frame rules for nautil.c's `permset`

Three small `Reach` frame rules the body of `permset` needs, each the twin
of an existing one:

* `reach_vcg_forC`: a `for` loop whose condition `condVal` computes
  (`for (; es_ > set2;)`, a pointer comparison), as `reach_vcg_whileC`
  (`reach_forC` with the frame after the condition's observations).
* `reach_vcg_compoundSlot`: `x op= e;` for an integer slot `x`
  (`setw ^= bit[b]`), as `reach_vcg_incStmt` (`reach_compoundStmt` with
  the slot's store, `Fr.store`).
* `reach_vcg_asgPIncLt`: `*--p = R;` for a pointer slot `p` pointing into
  a block below the frame's entry memory's `next` (`*--es_ = 0`), from
  PR2a's forms of the evaluation (`PAF`, packaged as `Forms` by
  `PAS.OK.forms`) by `reach_formsStmt`; the frame after `p`'s store
  (`Fr.storePtr`) and the object's (`Fr.setMem_lt`).
  `reach_vcg_asgPIncLtK` also gives the continuation `KeptOut [s.b, P.bo]`.

`cv_ptrRel` is `condVal_ptrRel` for `c_val`; `ia_xor_u`, `ia_or_u` (now in `Eval.lean`) are `ia_and_u`'s
twins for `^` and `|`.
-/

namespace VerifiedCC.Logic.VCG

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast
  TrackerTheorems.Run

/-- **`p > q`, `p < q`, …** of two pointers into one live object (`condVal_ptrRel`). -/
@[c_val] theorem cv_ptrRel {X : Ctx} {m : Mem} {o : CmpOp} {a b : Ast.Expr} {fe : Bool} {ty : QualType}
    {cat : ValueCat} {loc : SrcPos} {bk o₁ o₂ : Nat} (ho : o = .lt ∨ o = .gt ∨ o = .le ∨ o = .ge)
    (ha : ptrVal X m a = some (.blk bk o₁ .whole)) (hb : ptrVal X m b = some (.blk bk o₂ .whole))
    (hl : m.isLiveObject bk) :
    condVal X m (.mk (.cmp o .pointer a b fe) ty cat loc) = some (if cmpNum o (o₁ : Int) (o₂ : Int) then 1 else 0) :=
  condVal_ptrRel ho ha hb hl

/-- **A cast between compatible pointer types** keeps the pointer. -/
@[c_val] theorem ptv_cast {X : Ctx} {m : Mem} {e : Ast.Expr} {f₁ f₂ : Bool} {rp} {ty : QualType} {cat : ValueCat}
    {loc : SrcPos} {p : Ptr} (hp : ptrVal X m e = some p) (hc : castSameB e.ty.ty ty.ty = true) :
    ptrVal X m (.mk (.conv .cast e f₁ f₂ rp) ty cat loc) = some p := by
  simp [ptrVal, hp, hc]

section
variable {L : Linked} {m₀ : Mem} {A : Act} {S : List Scope} {M : Mem}

/-- **`++p`, `--p` on a pointer slot's variable**: `PInc` from the slot. -/
theorem Fr.pinc {heap : Bool} (hF : FrB heap L m₀ A S M) {x : String} {s : Slot} (hl : look S x = some s)
    (hlay : s.lay = .ptr) {q : Ptr} (hv : s.v = .ptr q) {t : QualType} (hlo : LayOK L A t .ptr)
    (hvt : t.quals.volatile = false)
    {l : SrcPos} {inc : Bool} {sz : Nat} {q' : Ptr} (hadd : addPtr M q (incBy inc sz) = some q') :
    PInc ⟨L, A⟩ M (.mk (.var (.local x)) t .lvalue l) inc sz s.b 8 q q' := by
  obtain ⟨hs, rfl⟩ := lookL_mem hl
  have hok := hF.base.slots s (by simpa [flat] using hs)
  have hva := hok.val; rw [hlay, hv] at hva
  exact ⟨⟨.local s.x, t, l, rfl, hok.loc, hok.vol, hvt, hlo.2⟩, hva.1, hva.2, hadd⟩

end

/-- A condition's observations keep the changed blocks. -/
theorem _root_.VerifiedCC.Logic.VCG.ChangesOnly.addCons {m M : Mem} {bs : List BlockId} (h : ChangesOnly m M bs)
    (cs : List PlaceCon) : ChangesOnly m (addCons M cs) bs := h

/-- One element back from offset `o + sz` of a live object. -/
theorem addPtr_dec {M : Mem} {b : BlockId} {blk : Block} (hb : M.blocks b = some blk) (hal : blk.alive = true)
    (hobj : blk.isObject = true) {o sz : Nat} (hs : o + sz ≤ blk.size) :
    addPtr M (.blk b (o + sz) .whole) (incBy false sz) = some (.blk b o .whole) := by
  simp only [addPtr, hb, incBy, Bool.false_eq_true, ↓reduceIte]
  rw [if_pos (by simp [hal, hobj]; omega)]
  congr; omega

section
variable {L : Linked} {heap : Bool} {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop} {log : List Event}
  {m₀ : Mem} {A : Act} {S : List Scope} {M : Mem} {k : Cont} {stk : List Frame}

/-- **A `for` loop on a condition** (`reach_forC`), the frame after the
condition's observations (`Fr.observed`), as `reach_vcg_whileC`. -/
theorem reach_vcg_forC (hIK : IKeep I K) (hF : FrB heap L m₀ A S M) {c : Ast.Expr} {st : Option Ast.Expr} {body : Stmt}
    {i : ForInit} {x : Int} (hv : condVal ⟨L, A⟩ M c = some x) (hK : ∀ b, K b → b < m₀.next)
    (hI : I (.stmt (.for (some c) st body i) k A stk M, log))
    (ht : ∀ cs M', FrB heap L (addCons m₀ cs) A S M' → (∀ b, K b → b < (addCons m₀ cs).next) → x ≠ 0 →
      I (.stmt body (.loopFor (some c) st body i k) A stk M', log) →
      Reach (openLTS L E) I W Q (.stmt body (.loopFor (some c) st body i k) A stk M', log))
    (hf : ∀ cs M', FrB heap L (addCons m₀ cs) A S M' → (∀ b, K b → b < (addCons m₀ cs).next) → x = 0 →
      I (.stmt .null k A stk M', log) → Reach (openLTS L E) I W Q (.stmt .null k A stk M', log)) :
    Reach (openLTS L E) I W Q (.stmt (.for (some c) st body i) k A stk M, log) :=
  reach_forC hIK hv hI (fun _ ho hx hI' => let ⟨cs, h⟩ := hF.observed ho; ht cs _ h (by simpa using hK) hx hI')
    (fun _ ho hx hI' => let ⟨cs, h⟩ := hF.observed ho; hf cs _ h (by simpa using hK) hx hI')

/-- **`x op= e;`** for an integer slot `x` (`reach_compoundStmt`), the
slot's new value the operation's, converted to `x`'s type and wrapped. -/
theorem reach_vcg_compoundSlot (hIK : IKeep I K) (hF : Fr L m₀ A S M) {x : String} {s : Slot}
    (hl : look S x = some s) {n : Nat} {sg : Bool} {al : Nat} (hlay : s.lay = .int n sg al) {z : Int}
    (hv : s.v = .int z) {t : QualType} {l : SrcPos} (hlo : LayOK L A t (.int n sg al)) {kl : IntKind}
    (hkl : t.ty = .int kl) {rhs : Ast.Expr} {o : ArithOp} {kd : ArithKind} {ct : QualType} {tc fc : ConvKind}
    {fe : Bool} {kc : IntKind} {sg' : Bool} {w : Nat} (hct : ct.ty = .int kc) (hkd : arithIntOf kd = some (sg', w))
    (htc : intConvKind tc = true) (hfc : intConvKind fc = true) {y : Int}
    (hy : VerifiedCC.Logic.pureVal ⟨L, A⟩ M rhs = some y) {z' : Int} (hzc : convInt L.target kc z = z') {r : Int}
    (har : intArith o sg' w z' y = some r) {r' : Int} (hrc : convInt L.target kl r = r') {v' : Int}
    (hw : wrapInt sg n r' = v') {ty : QualType} {cat : ValueCat} {loc : SrcPos} (hK : ∀ b, K b → b < m₀.next)
    (hI : I (.stmt (.expr (.mk (.compoundAssign o kd (.mk (.var (.local x)) t .lvalue l) rhs ct tc fc fe) ty cat loc))
      k A stk M, log))
    (h : ∀ M', Fr L m₀ A (upd S x (.int v')) M' → I (.stmt .null k A stk M', log) →
      Reach (openLTS L E) I W Q (.stmt .null k A stk M', log)) :
    Reach (openLTS L E)
      I W Q (.stmt (.expr (.mk (.compoundAssign o kd (.mk (.var (.local x)) t .lvalue l) rhs ct tc fc fe) ty cat loc))
        k A stk M, log) := by
  subst hzc hrc
  have hnk := hF.notK hK hl
  obtain ⟨hs, rfl⟩ := lookL_mem hl
  have hok := hF.base.slots s (by simpa [flat] using hs)
  have hva := hok.val; rw [hlay, hv] at hva
  have hF' := hw ▸ hF.store hl hlay (convInt L.target kl r)
  exact reach_compoundStmt hIK ⟨⟨.local s.x, t, l, rfl, hok.loc, hlo.1, hok.vol, hlo.2, hkl⟩, hva.2, hy,
    ⟨htc, hfc⟩, kc, sg', w, hct, hkd, har⟩ hnk hI (h _ hF')

end

attribute [c_stmt] reach_vcg_compoundSlot
attribute [c_enter_rule] reach_vcg_forC

/-! ### `*I = R` as forms -/

section
variable {L : Linked} {a : Act} {m : Mem} {S : PAS}

/-- **The forms of `*I = R`** (PR2a's `PAF`) as a `Forms`. -/
theorem _root_.VerifiedCC.Logic.PAS.OK.forms (hS : S.OK L a m) : Forms L a (PAF L a m S) (paW S.lv S.R) where
  nc h _ := h.nc
  inert h _ _ _ _ hp := h.inert hS hp
  inertRet h _ _ _ _ hp := h.inertRet hS hp
  step h _ _ _ _ _ hp hred := h.step hS hp hred
  ex h hd := h.exists hS hd

/-- The memories of `*I = R`'s forms keep `K` of the first when neither
`I`'s variable nor the object is protected. -/
theorem _root_.VerifiedCC.Logic.PAF.kept {K : BlockId → Prop} (hx : ¬ K S.bx) (ho : ¬ K S.bo) {r : RExpr} {M : Mem}
    (h : PAF L a m S r M) : Kept K m M := by
  cases h with
  | done => exact (Kept.storePtrMem hx _ _).trans (Kept.setMem ho _ _)
  | pI => exact Kept.setMem ho _ _
  | pA => exact Kept.storePtrMem hx _ _
  | node hL _ _ => rcases hL.inM with rfl | rfl <;> first | exact Kept.refl _ | exact Kept.storePtrMem hx _ _
  | _ => exact Kept.refl _

end

section
variable {L : Linked} {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop} {log : List Event}
  {k : Cont} {stk : List Frame}

/-- **The statement `*I = R;`** under `I` (`exec_asgPIncStmt`'s twin),
neither `I`'s variable nor the object protected. -/
theorem reach_asgPIncStmt (hIK : IKeep I K) {a : Act} {m : Mem} {S : PAS} (hS : S.OK L a m) (hx : ¬ K S.bx)
    (ho : ¬ K S.bo) (hI : I (.stmt (.expr S.A) k a stk m, log))
    (h : I (.stmt .null k a stk (setMem (S.mS m) S.bo S.off S.bs), log) →
      Reach (openLTS L E) I W Q (.stmt .null k a stk (setMem (S.mS m) S.bo S.off S.bs), log)) :
    Reach (openLTS L E) I W Q (.stmt (.expr S.A) k a stk m, log) :=
  reach_formsStmt (F := PAF L a m S) hIK hS.forms .src
    (fun r M (h : PAF L a m S r M) hd => by cases h <;> simp_all [RExpr.done])
    (fun _ _ h => h.kept hx ho) hI (fun r M (h : PAF L a m S r M) hd hI' => by
      cases h <;> simp_all [RExpr.done])

/-- A block pointer's fragments name no ambiguity: they join any memory. -/
theorem AmbJoin.blkFrags {M : Mem} {b : BlockId} {o : Nat} {s : PtrSub} :
    AmbJoin M (BytesAmb (ptrFrags (.blk b o s))) :=
  AmbJoin.none fun _ _ _ ⟨_, _, hm⟩ => by
    obtain ⟨i, -, e⟩ := List.mem_map.mp hm
    cases e

/-- **`*--p = R;` into a block below the frame's entry memory's `next`**
for a pointer slot `p` (`reach_asgPIncStmt`): the frame after `p`'s store
(`Fr.storePtr`) and the object's (`FrB.setMemS_lt`, a `StoreOK` store), the entry memory
written too. -/
theorem reach_vcg_asgPIncLt {heap : Bool} {m₀ : Mem} {A : Act} {S : List Scope} {M : Mem} (hIK : IKeep I K)
    (hF : FrB heap L m₀ A S M) {x : String} {s : Slot} (hl : look S x = some s) (hlay : s.lay = .ptr) {P : PAS}
    (hS : P.OK L A M) (hbx : P.bx = s.b) (hlt : P.bo < m₀.next)
    (hst : StoreOK (P.mS M) P.bo P.bs) (hK : ∀ b, K b → b < m₀.next) (ho : ¬ K P.bo)
    (hI : I (.stmt (.expr P.A) k A stk M, log))
    (h : ∀ M', FrB heap L (setMem m₀ P.bo P.off P.bs) A (upd S x (.ptr P.q')) M' → I (.stmt .null k A stk M', log) →
      Reach (openLTS L E) I W Q (.stmt .null k A stk M', log))
    (hq : AmbJoin M (BytesAmb (ptrFrags P.q')) := by first | exact AmbJoin.blkFrags | amb_none)
    (hbs : AmbJoin (P.mS M) (BytesAmb P.bs) := by amb_none) :
    Reach (openLTS L E) I W Q (.stmt (.expr P.A) k A stk M, log) := by
  refine reach_asgPIncStmt hIK hS (hbx ▸ hF.notK hK hl) ho hI (h _ ?_)
  have h1 := (hF.storePtr hl hlay P.q' hq).setMemS_lt hlt (by simpa only [PAS.mS, hbx] using hst) P.off
    (by simpa only [PAS.mS, hbx] using hbs)
  simpa only [PAS.mS, hbx] using h1

/-- **`reach_vcg_asgPIncLt`, the memory beyond the two written blocks
kept**: the continuation is also given `KeptOut [s.b, P.bo] M M'` (the
pointer slot and the target are the only blocks written, the ambiguity
counter, choices and constraints as they were), so facts about other
blocks, such as a heap block above the entry memory's `next`, survive
the store. -/
theorem reach_vcg_asgPIncLtK {heap : Bool} {m₀ : Mem} {A : Act} {S : List Scope} {M : Mem} (hIK : IKeep I K)
    (hF : FrB heap L m₀ A S M) {x : String} {s : Slot} (hl : look S x = some s) (hlay : s.lay = .ptr) {P : PAS}
    (hS : P.OK L A M) (hbx : P.bx = s.b) (hlt : P.bo < m₀.next)
    (hst : StoreOK (P.mS M) P.bo P.bs) (hK : ∀ b, K b → b < m₀.next) (ho : ¬ K P.bo)
    (hI : I (.stmt (.expr P.A) k A stk M, log))
    (h : ∀ M', FrB heap L (setMem m₀ P.bo P.off P.bs) A (upd S x (.ptr P.q')) M' → KeptOut [s.b, P.bo] M M' →
      I (.stmt .null k A stk M', log) → Reach (openLTS L E) I W Q (.stmt .null k A stk M', log))
    (hq : AmbJoin M (BytesAmb (ptrFrags P.q')) := by first | exact AmbJoin.blkFrags | amb_none)
    (hbs : AmbJoin (P.mS M) (BytesAmb P.bs) := by amb_none) :
    Reach (openLTS L E) I W Q (.stmt (.expr P.A) k A stk M, log) := by
  have hk : KeptOut [s.b, P.bo] M (setMem (P.mS M) P.bo P.off P.bs) := by
    have h₁ : KeptOut [P.bx] M (setMem M P.bx 0 (ptrFrags P.q')) := keptOut_setMem M P.bx 0 (ptrFrags P.q')
    have h₂ := h₁.trans (keptOut_setMem (setMem M P.bx 0 (ptrFrags P.q')) P.bo P.off P.bs)
      (Nat.le_of_eq setMem_next.symm)
    simpa only [PAS.mS, storePtrMem, hbx, List.singleton_append] using h₂
  refine reach_asgPIncStmt hIK hS (hbx ▸ hF.notK hK hl) ho hI (h _ ?_ hk)
  have h1 := (hF.storePtr hl hlay P.q' hq).setMemS_lt hlt (by simpa only [PAS.mS, hbx] using hst) P.off
    (by simpa only [PAS.mS, hbx] using hbs)
  simpa only [PAS.mS, hbx] using h1

/-- **`lhs = rhs;` into a block below the frame's entry memory's `next`**,
a `StoreOK` store (`reach_vcg_assignLt` with `FrB.setMemS_lt`: integer
bytes, `StoreOK.ints`, need no unshared block). -/
theorem reach_vcg_assignLtS {heap : Bool} {m₀ : Mem} {A : Act} {S : List Scope} {M : Mem} (hIK : IKeep I K)
    (hF : FrB heap L m₀ A S M) {lhs rhs : Ast.Expr} {b off : Nat} {c : Chunk}
    {al : Nat} {w : Val} {bs : List AByte} (ha : AsgL ⟨L, A⟩ M lhs rhs b off c al w bs) (hb : b < m₀.next)
    (hst : StoreOK M b bs) {ty : QualType} {cat : ValueCat} {loc : SrcPos}
    (hKb : ¬ K b) (hK : ∀ b, K b → b < m₀.next)
    (hI : I (.stmt (.expr (.mk (.assign lhs rhs) ty cat loc)) k A stk M, log))
    (h : ∀ M', FrB heap L (VerifiedCC.Logic.setMem m₀ b off bs) A S M' →
      (∀ b', K b' → b' < (VerifiedCC.Logic.setMem m₀ b off bs).next) → I (.stmt .null k A stk M', log) →
      Reach (openLTS L E) I W Q (.stmt .null k A stk M', log)) :
    Reach (openLTS L E) I W Q (.stmt (.expr (.mk (.assign lhs rhs) ty cat loc)) k A stk M, log) :=
  reach_assignLStmt hIK ha hKb hI (h _ (hF.setMemS_lt hb hst off (ha.ambJoin hF.base.ok)) (by simpa using hK))

end

end VerifiedCC.Logic.VCG
