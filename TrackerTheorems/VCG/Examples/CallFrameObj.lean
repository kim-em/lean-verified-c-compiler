/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.VCG.CallFrame
import TrackerTheorems.VCG.ReachStore
import TrackerTheorems.VCG.ReachMember

/-!
# An object slot through a call that writes it (canonio.c:50, :81)

`statsblk stats; … f(&stats); … stats.errstatus`: the declaration of an
object slot (`reach_vcg_initNoneObj`), a call passing its address whose
callee writes the block (`reach_vcg_callGStmt` with `bs = [s.b]`), and the
read of a member after the call. The frame forgets the slot's value (its
block is in `bs`); the member's value comes from the callee's
postcondition, the slot's cell from the frame over the return memory.
-/

namespace VerifiedCC.Logic.VCG.Examples

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast
  TrackerTheorems.Run

/-- The address `&x` of a local whose block is `b` is the pointer to `b`
(an argument `argVals` takes). -/
theorem argVal_addrLocal {X : Ctx} {m : Mem} {x : String} {b : BlockId} (hb : X.act.locals x = some b)
    {t pt : QualType} {cat : ValueCat} {l l' : SrcPos} :
    argVal X m (.mk (.addrOf (.mk (.var (.local x)) t .lvalue l)) pt cat l') = some (.ptr (.blk b 0 .whole)) := by
  simp [argVal, pureVal, ptrVal, locVal, refBlock, hb]

/-- A member offset within a live object cell is a valid pointer move. -/
theorem addPtr_of_cellAt {m : Mem} {b : BlockId} {n al : Nat} (h : CellAt m b n al) {k : Nat} (hk : k ≤ n) (s : PtrSub) :
    (addPtr m (.blk b 0 s) k).isSome := by
  obtain ⟨blk, hb, _, ha, hkind, hsz, -⟩ := h
  have : (k : Int) ≤ blk.size := by omega
  simp [addPtr, hb, ha, Block.isObject, hkind, this]

section
variable {L : Linked} {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop} {log : List Event}
  {u : Nat} {sym : String} {d : FunctionDecl} {b : FunctionBody} {fty : FunType} {bg : BlockId}
  {f : Ast.Expr} {gen : Bool} {ty : QualType} {cat : ValueCat} {l : SrcPos} {k : Cont} {stk : List Frame}
  {m₀ : Mem} {A : Act} {S : List Scope} {M : Mem}

/-- `stats` of the type `t` at `l`. -/
abbrev statsV (t : QualType) (l : SrcPos) : Ast.Expr := .mk (.var (.local "stats")) t .lvalue l

/-- **`statsblk stats; f(&stats);` then `stats.errstatus`**: the callee
writes `stats` (its block in `bs`) and its postcondition gives the
member's new value `e`; after the call the frame has `stats` forgotten
and the member reads `e` in the return memory. -/
example (hIK : IKeep I K) (hF : FrB true L m₀ A S M) {s : Slot} (hl : look S "stats" = some s) {n al : Nat}
    (hlay : s.lay = .obj n al) {lv : LocalVar} (hlv : A.localVar "stats" = some lv)
    (hcomp : holdsComp lv.type.ty = true) (hn : objSize L.target (L.comps A.unit) (L.enums A.unit) lv.type.ty = some n)
    (hK : ∀ b, K b → b < m₀.next)
    {t pt : QualType} {lt : SrcPos}
    {Pre : List Event → List Val → Mem → Prop} {R : List Event → List Val → Mem → Val → List Event → Mem → Prop}
    {c : CompositeId} {i : Nat} {mb : Member} {sz : Nat} {te tr : QualType} {e : Int}
    (hS : OpenSpec L E I W u d b Pre fun log vs m w log' M' =>
      KeepsOn m M' [s.b] [] ∧ ScalarVal w ∧ cellValAt M' s.b mb.offset 4 true 4 = some e ∧ R log vs m w log' M')
    (hstk : Internal stk)
    (hk : ∀ z : AByte, CallOK L A u sym d b fty bg #[.mk (.addrOf (statsV t lt)) pt .rvalue lt]
      [.ptr (.blk s.b 0 .whole)] (VerifiedCC.Logic.setMem M s.b 0 (List.replicate n z)))
    (hpre : ∀ z : AByte, Pre log [.ptr (.blk s.b 0 .whole)] (VerifiedCC.Logic.setMem M s.b 0 (List.replicate n z)))
    (hfs : ∀ z : AByte, FnG ⟨L, A⟩ (VerifiedCC.Logic.setMem M s.b 0 (List.replicate n z)) bg f (.src f))
    (hmb : memberOf (L.comps A.unit) c i = some mb) (hsz : compSize (L.comps A.unit) c = some sz) (hle : mb.offset ≤ sz)
    (hszn : sz ≤ n) (ht : intTy te = true)
    (hvf : volFree ⟨L, A⟩ (.mk (.member (statsV t lt) c i) te .lvalue lt) = true)
    (hacc : accessOf L.target (L.enums A.unit) te = some (.int 4 true, 4))
    (hI : I (.stmt (.init "stats" #[]) (.seq [.expr (callGE f #[.mk (.addrOf (statsV t lt)) pt .rvalue lt] fty gen ty cat l)] k)
      A stk M, log))
    (hfin : ∀ log' M', FrB true L (overlay m₀ M' [s.b] []) A (forget (upd S "stats" .undef) [s.b]) M' →
      pureVal ⟨L, A⟩ M' (.mk (.conv .lvalue (.mk (.member (statsV t lt) c i) te .lvalue lt) false false []) tr .rvalue lt)
        = some e →
      I (.stmt .null (.seq [] k) A stk M', log') → Reach (openLTS L E) I W Q (.stmt .null (.seq [] k) A stk M', log')) :
    Reach (openLTS L E) I W Q
      (.stmt (.init "stats" #[]) (.seq [.expr (callGE f #[.mk (.addrOf (statsV t lt)) pt .rvalue lt] fty gen ty cat l)] k)
        A stk M, log) := by
  obtain ⟨hs, hx⟩ := lookL_mem hl
  have hloc : A.locals "stats" = some s.b := hx ▸ (hF.base.slots s hs).loc
  refine reach_vcg_initNoneObj hIK hF hl hlay hlv hcomp hn hK hI fun z _ hF₁ hI₁ => ?_
  refine reach_nullSeq hIK hI₁ fun hI₂ => ?_
  have hv : argVals ⟨L, A⟩ (VerifiedCC.Logic.setMem M s.b 0 (List.replicate n z))
      (#[Ast.Expr.mk (.addrOf (statsV t lt)) pt .rvalue lt] : Array Ast.Expr).toList = some [.ptr (.blk s.b 0 .whole)] := by
    simp only [argVals, argVal_addrLocal (X := ⟨L, A⟩) hloc]
  refine reach_vcg_callGStmt hF₁ hS hstk (hk z) hIK hK hI₂ (hpre z) (fun _ _ _ hpo => hpo.2.1) (hfs z) hv [s.b]
    (fun _ _ _ hpo => ⟨[], hpo.1⟩) fun w log' M' cs hpo hC hF' hI' => ?_
  -- the constraints: `cs` is the postcondition's `[]`
  have hcs : cs = [] := List.append_cancel_right (hC.cons.symm.trans hpo.1.cons)
  subst hcs
  -- the slot's cell survives in the return memory
  have hs₁ : { s with v := .undef } ∈ flat (upd S "stats" .undef) := by
    rw [flat_upd]; exact List.mem_map.mpr ⟨s, hs, by simp [hx]⟩
  have hcell : CellAt M' s.b n al := by
    have := hF₁.slot_overwrite hC hs₁; simp only [hlay] at this; exact this.objCell
  have hlocM : locVal ⟨L, A⟩ M' (.mk (.member (statsV t lt) c i) te .lvalue lt) = some (.blk s.b (0 + mb.offset) .whole) :=
    locVal_memberV (by simp [locVal, refBlock, hloc]) hmb hsz hle (addPtr_of_cellAt hcell hszn _)
  refine hfin log' M' hF' ?_ hI'
  exact pv_memberInt hlocM ht hvf hacc (by simpa using hpo.2.2.1)

/-- **`int x = f(&x);`**, the callee storing `3` through its argument and
returning `7`: the destination's block is in `bs`, the postcondition sees
`3` in the return memory, and the continuation sees `7`, stored after the
return, in the cell and in the frame (C17 6.5.2.2p10, 6.7.9p11). -/
example (hIK : IKeep I K) (hF : FrB true L m₀ A S M) {s : Slot} (hl : look S "x" = some s) {n : Nat} {sg : Bool}
    {al : Nat} (hlay : s.lay = .int n sg al) (hd : IntDecl L A "x" n sg al) (hK : ∀ b, K b → b < m₀.next)
    {t pt : QualType} {lt : SrcPos} {Pre : List Event → List Val → Mem → Prop}
    (hS : OpenSpec L E I W u d b Pre fun _ _ m w _ M' =>
      KeepsOn m M' [s.b] [] ∧ w = .int 7 ∧ cellVal M' s.b n sg al = some 3)
    (hstk : Internal stk)
    (hk : CallOK L A u sym d b fty bg #[.mk (.addrOf (.mk (.var (.local "x")) t .lvalue lt)) pt .rvalue lt]
      [.ptr (.blk s.b 0 .whole)] M)
    (hpre : Pre log [.ptr (.blk s.b 0 .whole)] M) (hfs : FnG ⟨L, A⟩ M bg f (.src f))
    (hI : I (.stmt (.init "x" #[.store #[] (callGE f #[.mk (.addrOf (.mk (.var (.local "x")) t .lvalue lt)) pt .rvalue lt]
      fty gen ty cat l)]) k A stk M, log))
    (hfin : ∀ log' M', cellVal M' s.b n sg al = some 3 →
      cellVal (storeMem M' s.b n 7) s.b n sg al = some (wrapInt sg n 7) →
      FrB true L (overlay m₀ M' [s.b] []) A (upd (forget S [s.b]) "x" (.int (wrapInt sg n 7))) (storeMem M' s.b n 7) →
      I (.stmt .null k A stk (storeMem M' s.b n 7), log') →
      Reach (openLTS L E) I W Q (.stmt .null k A stk (storeMem M' s.b n 7), log')) :
    Reach (openLTS L E) I W Q
      (.stmt (.init "x" #[.store #[] (callGE f #[.mk (.addrOf (.mk (.var (.local "x")) t .lvalue lt)) pt .rvalue lt]
        fty gen ty cat l)]) k A stk M, log) := by
  obtain ⟨hs, hx⟩ := lookL_mem hl
  have hloc : A.locals "x" = some s.b := hx ▸ (hF.base.slots s hs).loc
  have hv : argVals ⟨L, A⟩ M
      (#[Ast.Expr.mk (.addrOf (.mk (.var (.local "x")) t .lvalue lt)) pt .rvalue lt] : Array Ast.Expr).toList =
        some [.ptr (.blk s.b 0 .whole)] := by
    simp only [argVals, argVal_addrLocal (X := ⟨L, A⟩) hloc]
  refine reach_vcg_initCallG hF hl hlay hd hS hstk hk hIK hK hI hpre (fun _ _ _ hpo => ⟨7, hpo.2.1⟩) hfs hv [s.b]
    (fun _ _ _ hpo => ⟨[], hpo.1⟩) fun z log' M' cs hpo hC hF' hI' => ?_
  have hz : z = 7 := by simpa using hpo.2.1
  subst hz
  have hcs : cs = [] := List.append_cancel_right (hC.cons.symm.trans hpo.1.cons)
  subst hcs
  have hc : CellAt M' s.b n al := by
    have := hF.slot_overwrite hC hs; rw [hlay] at this; exact this.cellAt
  exact hfin log' M' hpo.2.2 (cellVal_storeMem' hc 7) hF' hI'

/-- **`if (x = f(…)) t else e`**: the expression twin in a condition's
context (`.ite`, `NotAsm`); the continuation is at the call's value in
that context, the frame with `x` holding it. -/
example (hIK : IKeep I K) (hF : FrB true L m₀ A S M) {s : Slot} (hl : look S "x" = some s) {n : Nat} {sg : Bool}
    {al : Nat} (hlay : s.lay = .int n sg al) {tx : QualType} (hlo : LayOK L A tx (.int n sg al)) {lx : SrcPos}
    (hK : ∀ b, K b → b < m₀.next) {es : Array Ast.Expr} {vs : List Val} {tyg : QualType} {catg : ValueCat}
    {lg : SrcPos} {Pre : List Event → List Val → Mem → Prop}
    {R : List Event → List Val → Mem → Val → List Event → Mem → Prop}
    (hS : OpenSpec L E I W u d b Pre fun log vs m w log' M' => KeepsOn m M' [] [] ∧ (∃ z : Int, w = .int z) ∧
      R log vs m w log' M')
    (hstk : Internal stk) (hk : CallOK L A u sym d b fty bg es vs M) (hpre : Pre log vs M)
    (hfs : FnG ⟨L, A⟩ M bg f (.src f)) (hv : argVals ⟨L, A⟩ M es.toList = some vs) {t e : Stmt}
    (hI : I (.expr (.src (asgGE (.mk (.var (.local "x")) tx .lvalue lx) f es fty gen tyg catg lg ty cat l)) (.ite t e)
      k A stk M, log))
    (hfin : ∀ (z : Int) log' M' fp, R log vs M (.int z) log' M' →
      FrB true L (overlay m₀ M' [] []) A (upd (forget S []) "x" (.int (wrapInt sg n z))) (storeMem M' s.b n z) →
      I (.expr (.val (.int z) fp) (.ite t e) k A stk (storeMem M' s.b n z), log') →
      Reach (openLTS L E) I W Q (.expr (.val (.int z) fp) (.ite t e) k A stk (storeMem M' s.b n z), log')) :
    Reach (openLTS L E) I W Q
      (.expr (.src (asgGE (.mk (.var (.local "x")) tx .lvalue lx) f es fty gen tyg catg lg ty cat l)) (.ite t e)
        k A stk M, log) :=
  reach_vcg_asgCallG hF hl hlay hlo notAsm_ite hS hstk hk hIK hK hI hpre (fun _ _ _ hpo => hpo.2.1) hfs hv []
    (fun _ _ _ hpo => ⟨[], hpo.1⟩) fun z log' M' cs fp hpo hC hF' hI' => by
      have hcs : cs = [] := List.append_cancel_right (hC.cons.symm.trans hpo.1.cons)
      subst hcs
      exact hfin z log' M' fp hpo.2.2 hF' hI'

end

end VerifiedCC.Logic.VCG.Examples
