/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.VCG.ReachStmt
import VerifiedCCLogic.PtrStmt

/-!
# Reach statement rules: pointer values (`VerifiedCCLogic/PtrStmt.lean`)

The twins of the rules of `PtrStmt.lean` under a state-and-trace invariant
`I` kept by the changes of memory that keep the protected blocks `K`
(`IKeep`), in the convention of `ReachStmt.lean`: `hIK` first, the `Exec`
rule's premises, `¬ K b` for the block stored into, `I` at the first
state, and continuations given `I` at theirs.

* `reach_ptrPE`, `reach_ptr`: a pure pointer expression runs to its
  pointer (`PtrOut`), in the same memory.
* `reach_retPtr`: `return e;` of a pure pointer expression.
* Declarations `T x = e;` of a scalar object, in execution order:
  `reach_initEnterI` enters any initialiser `e` (no purity or protection
  premise; `CallStmt.lean`'s `reach_initEnter` is the same step with a
  plain `Reach` continuation); then `e` is evaluated, by a proof of the
  caller's (`int *p = make_pointer();`) or by `reach_ptr`; then its value
  is stored into a nonvolatile slot, a block not protected:
  `reach_initValPtr` for a pointer, data (`.ptr`) or function (`.fnPtr`),
  `reach_initValIntI` for an integer (`.int`). `reach_initPtr` packages
  the three for a pure pointer initialiser (not a volatile slot).
* `reach_ptrIncDec`, `reach_ptrIncDecStmt`: `p++`, `p--`, `++p`, `--p` on
  a nonvolatile pointer variable (`PInc`; not a member such as `s.p`)
  whose cell is not protected.
No rule here gives a block an address (no memory but `m`, `storePtrMem`
and `storeMem`); any future rule that reveals an address must handle
zero-size and dead-block reveals.
-/

namespace VerifiedCC.Logic.VCG

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast
  TrackerTheorems.Run

section
variable {L : Linked} {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop} {log : List Event}

/-! ### Pure pointer expressions -/

/-- **A partly evaluated pure pointer expression** runs to its pointer
(`exec_ptrPE`), in the same memory. -/
theorem reach_ptrPE (hIK : IKeep I K) {e : Ast.Expr} {c : ExprCont} {k : Cont} {a : Act} {stk : List Frame}
    {m : Mem} (hc : NotAsm c) (hv : (ptrVal ⟨L, a⟩ m e).isSome) {r : RExpr} (h : PE ⟨L, a⟩ m e r)
    (hI : I (.expr r c k a stk m, log))
    (hk : ∀ s, PtrOut L a m e c k stk s → I (s, log) → Reach (openLTS L E) I W Q (s, log)) :
    Reach (openLTS L E) I W Q (.expr r c k a stk m, log) := by
  refine reach_exprInv hIK (s₀ := .expr r c k a stk m) rfl (fun r m' => m' = m ∧ PE ⟨L, a⟩ m e r)
    VerifiedCC.Logic.W ?_ ?_ ?_ hI ?_ r m ⟨rfl, h⟩
  · rintro r m' ⟨rfl, -⟩; exact Kept.refl _
  · rintro r m' ⟨rfl, h⟩ hd; exact step_PE_exists h hd
  · rintro r m' ⟨rfl, h⟩ hd l s hs
    obtain ⟨hl, r', rfl, h', hw⟩ := step_PE h hd hc hs
    exact ⟨hl, r', m', rfl, ⟨rfl, h'⟩, hw⟩
  · rintro r m' ⟨rfl, h⟩ hd hI'
    obtain ⟨q, fp, hq, hf, rfl⟩ := h.done_ptr hd hv
    exact hk _ ⟨q, fp, hq, hf, rfl⟩ hI'

/-- **A pure pointer expression** from the source (`exec_ptr`). -/
theorem reach_ptr (hIK : IKeep I K) {e : Ast.Expr} {c : ExprCont} {k : Cont} {a : Act} {stk : List Frame}
    {m : Mem} (hc : NotAsm c) (hv : (ptrVal ⟨L, a⟩ m e).isSome) (hI : I (.expr (.src e) c k a stk m, log))
    (hk : ∀ s, PtrOut L a m e c k stk s → I (s, log) → Reach (openLTS L E) I W Q (s, log)) :
    Reach (openLTS L E) I W Q (.expr (.src e) c k a stk m, log) :=
  reach_ptrPE hIK hc hv (.src (.inr (.inr (.inl hv)))) hI hk

/-- **`return e;` of a pure pointer expression** (`exec_retPtr`). -/
theorem reach_retPtr (hIK : IKeep I K) {e : Ast.Expr} {k a stk m} {q : Ptr} (hv : ptrVal ⟨L, a⟩ m e = some q)
    (hI : I (.stmt (.ret (some e)) k a stk m, log))
    (h : I (.ret (.ptr q) k a stk m, log) → Reach (openLTS L E) I W Q (.ret (.ptr q) k a stk m, log)) :
    Reach (openLTS L E) I W Q (.stmt (.ret (some e)) k a stk m, log) := by
  refine Only.reachSame hIK only_retSome rfl rfl hI fun hI₀ => reach_ptr hIK notAsm_ret (by simp [hv]) hI₀ ?_
  rintro _ ⟨q', fp, hq', -, rfl⟩ hI₁
  rw [hv] at hq'; cases hq'
  exact Only.reachSame hIK only_retPtr rfl rfl hI₁ h

/-! ### Scalar declarations: entry and stores -/

/-- **A declaration with one initialiser, entered** (`exec_initEnter`):
`T x = e;` for a scalar object `x`, any `e`, starts evaluating `e` for the
object's store, in the same memory. -/
theorem reach_initEnterI (hIK : IKeep I K) {x : String} {e : Ast.Expr} {k a stk m} {b : BlockId} {lv : LocalVar}
    (hb : a.locals x = some b) (hlv : a.localVar x = some lv)
    (hcomp : holdsComp lv.type.ty = false) (hbf : bfSubobject L.target (L.comps a.unit) (L.enums a.unit) lv.type [] = none)
    (hI : I (.stmt (.init x #[.store #[] e]) k a stk m, log))
    (h : I (.expr (.src e) (.init b 0 lv.type) (.initRest b lv.type [] k) a stk m, log) →
      Reach (openLTS L E) I W Q (.expr (.src e) (.init b 0 lv.type) (.initRest b lv.type [] k) a stk m, log)) :
    Reach (openLTS L E) I W Q (.stmt (.init x #[.store #[] e]) k a stk m, log) := by
  have hbf' : bfSubobject L.target (L.comps a.unit) (L.enums a.unit) lv.type (#[] : Array SubobjectStep).toList = none :=
    hbf
  refine Only.reachSame hIK ⟨.initS hb hlv (.inl hcomp), ?_⟩ rfl rfl hI fun hI₁ => ?_
  · intro l st hs
    cases hs with
    | initS hb' hlv' => rw [hb] at hb'; cases hb'; rw [hlv] at hlv'; cases hlv'; exact ⟨rfl, rfl⟩
    | initAgg hb' hlv' hc' => rw [hlv] at hlv'; cases hlv'; simp [hcomp] at hc'
  have hsub : subobject L.target (L.comps a.unit) (L.enums a.unit) lv.type (#[] : Array SubobjectStep).toList =
      some (0, lv.type) := rfl
  have hiv : inheritVol (L.comps a.unit) lv.type (#[] : Array SubobjectStep).toList lv.type = lv.type := by
    simp [inheritVol, inheritsVol, volAbove]
  refine Only.reachSame hIK ⟨.initStore hsub, ?_⟩ rfl rfl hI₁ fun hI₂ => ?_
  · intro l st hs
    cases hs with
    | initStore hs' => rw [hsub] at hs'; cases hs'; exact ⟨rfl, rfl⟩
    | initStoreBF hs' => rw [hbf'] at hs'; cases hs'
  rw [hiv] at hI₂ ⊢
  exact h hI₂

/-- **A pointer initialiser's value stored** (`exec_initValPtr`) into a
nonvolatile slot whose access is `.ptr` or, for a function pointer,
`.fnPtr` (`hch`), a block not protected: the object's cell then holds it, and
the declaration is done. -/
theorem reach_initValPtr (hIK : IKeep I K) {k a stk m} {b : BlockId} {ty : QualType} {c : Chunk} {al : Nat} {q : Ptr}
    {fp : Footprint} (hch : c = .ptr ∨ c = .fnPtr) (hcomp : holdsComp ty.ty = false)
    (hacc : accessOf L.target (L.enums a.unit) ty = some (c, al))
    (hvol : ty.quals.volatile = false) (hc : ReadAt m b 0 8 al) (hK : ¬ K b)
    (hI : I (.expr (.val (.ptr q) fp) (.init b 0 ty) (.initRest b ty [] k) a stk m, log))
    (h : I (.stmt .null k a stk (storePtrMem m b 0 q), log) →
      Reach (openLTS L E) I W Q (.stmt .null k a stk (storePtrMem m b 0 q), log)) :
    Reach (openLTS L E) I W Q (.expr (.val (.ptr q) fp) (.init b 0 ty) (.initRest b ty [] k) a stk m, log) := by
  have hinit := initialise_ptrCell hch hc q
  refine Only.reachI hIK ⟨.initV hacc hvol hinit, ?_⟩ rfl rfl (Kept.storePtrMem hK _ _) hI fun hI₁ => ?_
  · intro l st hs
    cases hs
    all_goals first | (exfalso; val_generic) | skip
    case initV =>
      rename_i c' al' m'' _ hacc' hin
      rw [hacc] at hacc'; cases hacc'
      exact ⟨rfl, by rw [initialise_ptrCell_inv hch hc hin]⟩
    all_goals exfalso
    case initAggUB => simp_all [holdsComp]
    all_goals (have hnp : ty.ty = .nullptr := ‹_›; simp [accessOf, chunkOf, hnp] at hacc)
  exact Only.reachSame hIK ⟨.initNil, by intro l st hs; cases hs <;> simp_all⟩ rfl rfl hI₁ h

/-- **An integer initialiser's value stored** (`exec_initValInt`) into a
nonvolatile slot whose access is `.int n s`, a block not protected, the
continuation given `I` at the declaration's end (`CallStmt.lean`'s
`reach_initValInt` takes a plain `Reach` continuation). The block may be
read-only (`ReadAt`): `const long d = 7;`. -/
theorem reach_initValIntI (hIK : IKeep I K) {k a stk m} {b : BlockId} {ty : QualType} {n : Nat} {s : Bool} {al : Nat}
    {v : Int} {fp : Footprint} (hcomp : holdsComp ty.ty = false)
    (hacc : accessOf L.target (L.enums a.unit) ty = some (.int n s, al)) (hvol : ty.quals.volatile = false)
    (hc : ReadAt m b 0 n al) (hK : ¬ K b)
    (hI : I (.expr (.val (.int v) fp) (.init b 0 ty) (.initRest b ty [] k) a stk m, log))
    (h : I (.stmt .null k a stk (storeMem m b n v), log) →
      Reach (openLTS L E) I W Q (.stmt .null k a stk (storeMem m b n v), log)) :
    Reach (openLTS L E) I W Q (.expr (.val (.int v) fp) (.init b 0 ty) (.initRest b ty [] k) a stk m, log) := by
  have hinit := initialise_cellAt (s := s) hc v
  refine Only.reachI hIK ⟨.initV hacc hvol hinit, ?_⟩ rfl rfl (Kept.storeMem hK _ _) hI fun hI₁ => ?_
  · intro l st hs
    cases hs
    all_goals first | (exfalso; val_generic) | skip
    case initV =>
      rename_i c' al' m'' _ hacc' hin
      rw [hacc] at hacc'; cases hacc'
      exact ⟨rfl, by rw [initialise_cellAt_inv hc hin]⟩
    all_goals exfalso
    case initAggUB => simp_all [holdsComp]
    all_goals (have hnp : ty.ty = .nullptr := ‹_›; simp [accessOf, chunkOf, hnp] at hacc)
  exact Only.reachSame hIK ⟨.initNil, by intro l st hs; cases hs <;> simp_all⟩ rfl rfl hI₁ h

/-- **A declaration of a pointer object with a pure initialiser**,
`int *end = table + 12;` (`exec_initPtr`), the object nonvolatile with
access `.ptr` or `.fnPtr` (`hch`; not `int *volatile p`), its block not
protected: its cell holds the pointer. -/
theorem reach_initPtr (hIK : IKeep I K) {x : String} {e : Ast.Expr} {k a stk m} {b : BlockId} {lv : LocalVar}
    {c : Chunk} {al : Nat} {q : Ptr} (hch : c = .ptr ∨ c = .fnPtr) (hb : a.locals x = some b)
    (hlv : a.localVar x = some lv)
    (hcomp : holdsComp lv.type.ty = false) (hbf : bfSubobject L.target (L.comps a.unit) (L.enums a.unit) lv.type [] = none)
    (hacc : accessOf L.target (L.enums a.unit) lv.type = some (c, al)) (hvol : lv.type.quals.volatile = false)
    (hc : ReadAt m b 0 8 al) (hv : ptrVal ⟨L, a⟩ m e = some q) (hK : ¬ K b)
    (hI : I (.stmt (.init x #[.store #[] e]) k a stk m, log))
    (h : I (.stmt .null k a stk (storePtrMem m b 0 q), log) →
      Reach (openLTS L E) I W Q (.stmt .null k a stk (storePtrMem m b 0 q), log)) :
    Reach (openLTS L E) I W Q (.stmt (.init x #[.store #[] e]) k a stk m, log) := by
  refine reach_initEnterI hIK hb hlv hcomp hbf hI fun hI₁ => reach_ptr hIK notAsm_init (by simp [hv]) hI₁ ?_
  rintro _ ⟨q', fp, hq', -, rfl⟩ hI₂
  rw [hv] at hq'; cases hq'
  exact reach_initValPtr hIK hch hcomp hacc hvol hc hK hI₂ h

/-! ### `++` and `--` on a pointer variable -/

/-- **`++`/`--` on a nonvolatile pointer variable evaluates silently**
(`PInc`: the operand is the variable itself, not a member such as `s.p`,
and its move succeeds) to its value (the new pointer for a prefix
operator, the old one for a postfix one), with the new pointer stored
into the variable's cell, a block not protected (`exec_ptrIncDec`). -/
theorem reach_ptrIncDec (hIK : IKeep I K) {a : Act} {m : Mem} {lhs : Ast.Expr} {inc : Bool} {sz b al : Nat}
    {q q' : Ptr} (ha : PInc ⟨L, a⟩ m lhs inc sz b al q q') {pre : Bool} {ty : QualType} {cat : ValueCat}
    {loc : SrcPos} {c : ExprCont} {kc : Cont} {stk : List Frame} (hc : NotAsm c) (hK : ¬ K b)
    (hI : I (.expr (.src (.mk (.ptrIncDec pre inc lhs sz) ty cat loc)) c kc a stk m, log))
    (hk : ∀ fp, I (.expr (.val (.ptr (if pre then q' else q)) fp) c kc a stk (storePtrMem m b 0 q'), log) →
      Reach (openLTS L E) I W Q (.expr (.val (.ptr (if pre then q' else q)) fp) c kc a stk
        (storePtrMem m b 0 q'), log)) :
    Reach (openLTS L E) I W Q (.expr (.src (.mk (.ptrIncDec pre inc lhs sz) ty cat loc)) c kc a stk m, log) := by
  refine reach_exprInv hIK (s₀ := .expr (.src (.mk (.ptrIncDec pre inc lhs sz) ty cat loc)) c kc a stk m) rfl
    (PIS ⟨L, a⟩ m pre inc lhs sz ty cat loc b (if pre then q' else q) q') (incW lhs) ?_ ?_ ?_ hI ?_ _ _ .src
  · intro r m' h; cases h <;> first | exact Kept.refl _ | exact Kept.storePtrMem hK _ _
  · intro r m' h hd; exact step_PIS_exists ha h hd
  · intro r m' h hd l s hs; exact step_PIS ha h hd hc hs
  · intro r m' h hd hI'
    cases h with
    | done => exact hk _ hI'
    | _ => simp [RExpr.done] at hd

/-- **A pointer increment or decrement statement** (`p++;`, `--p;`;
`exec_ptrIncDecStmt`) of a nonvolatile pointer variable satisfying
`PInc`, into a cell not protected. -/
theorem reach_ptrIncDecStmt (hIK : IKeep I K) {lhs : Ast.Expr} {inc : Bool} {sz b al : Nat} {q q' : Ptr}
    {pre : Bool} {ty : QualType} {cat : ValueCat} {loc : SrcPos} {k a stk m}
    (ha : PInc ⟨L, a⟩ m lhs inc sz b al q q') (hK : ¬ K b)
    (hI : I (.stmt (.expr (.mk (.ptrIncDec pre inc lhs sz) ty cat loc)) k a stk m, log))
    (h : I (.stmt .null k a stk (storePtrMem m b 0 q'), log) →
      Reach (openLTS L E) I W Q (.stmt .null k a stk (storePtrMem m b 0 q'), log)) :
    Reach (openLTS L E) I W Q (.stmt (.expr (.mk (.ptrIncDec pre inc lhs sz) ty cat loc)) k a stk m, log) :=
  Only.reachSame hIK only_exprS rfl rfl hI fun hI₀ =>
    reach_ptrIncDec hIK ha notAsm_discard hK hI₀ fun _ hI₁ => Only.reachSame hIK only_discardV rfl rfl hI₁ h

end

end VerifiedCC.Logic.VCG
