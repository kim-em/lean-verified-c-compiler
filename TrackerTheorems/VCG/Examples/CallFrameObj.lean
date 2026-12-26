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

/-- **`statsblk stats; f(&stats);` then `stats.errstatus`**: the callee's
footprint is `stats`'s block (`bs = [s.b]`) and its abstract postcondition
says the member's bytes read `e` (not that `e` differs from the old value).
The call's premises need only hold for the two initial byte representations
the declaration may choose (zero or `.undef`). At the post-call cut the
frame has `stats` forgotten and the member's symbolic `pureVal` is `e`. -/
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
    (hk : ∀ z : AByte, z = .int 0 ∨ z = .undef → CallOK L A u sym d b fty bg #[.mk (.addrOf (statsV t lt)) pt .rvalue lt]
      [.ptr (.blk s.b 0 .whole)] (VerifiedCC.Logic.setMem M s.b 0 (List.replicate n z)))
    (hpre : ∀ z : AByte, z = .int 0 ∨ z = .undef → Pre log [.ptr (.blk s.b 0 .whole)] (VerifiedCC.Logic.setMem M s.b 0 (List.replicate n z)))
    (hfs : ∀ z : AByte, z = .int 0 ∨ z = .undef → FnG ⟨L, A⟩ (VerifiedCC.Logic.setMem M s.b 0 (List.replicate n z)) bg f (.src f))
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
  refine reach_vcg_initNoneObj hIK hF hl hlay hlv hcomp hn hK hI fun z hz hF₁ hI₁ => ?_
  refine reach_nullSeq hIK hI₁ fun hI₂ => ?_
  have hv : argVals ⟨L, A⟩ (VerifiedCC.Logic.setMem M s.b 0 (List.replicate n z))
      (#[Ast.Expr.mk (.addrOf (statsV t lt)) pt .rvalue lt] : Array Ast.Expr).toList = some [.ptr (.blk s.b 0 .whole)] := by
    simp only [argVals, argVal_addrLocal (X := ⟨L, A⟩) hloc]
  refine reach_vcg_callGStmt hF₁ hS hstk (hk z hz) hIK hK hI₂ (hpre z hz) (fun _ _ _ hpo => hpo.2.1) (hfs z hz) hv [s.b]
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

/-- **Two calls whose footprints miss the slots, composed** (v16's
`ChangesOnly` of the whole run): freshness of the entry memory comes from
`MemOK.fresh`, the second call's from the first relation (`KeepsOn.fresh`),
and the two relations compose with the footprints concatenated and the
second call's constraints first. -/
example (hF : FrB true L m₀ A S M) (hok₀ : MemOK m₀) {M₁ M₂ : Mem} {bs₁ bs₂ : List BlockId}
    {cs₁ cs₂ : List PlaceCon} (hC₁ : KeepsOn M M₁ bs₁ cs₁) (hC₂ : KeepsOn M₁ M₂ bs₂ cs₂)
    (hd₁ : ∀ s ∈ flat S, s.b ∉ bs₁) (hd₂ : ∀ s ∈ flat S, s.b ∉ bs₂) (hok₁ : MemOK M₁) (hok₂ : MemOK M₂) :
    ∃ m₂, (∃ cs, KeepsOn m₀ m₂ (bs₁ ++ bs₂) cs) ∧ FrB true L m₂ A S M₂ := by
  obtain ⟨m₁, -, -, hK₁, hF₁⟩ := hF.overwrite_keepOn hC₁ hd₁ hok₁ hok₀.fresh
  obtain ⟨m₂, -, -, hK₂, hF₂⟩ := hF₁.overwrite_keepOn hC₂ hd₂ hok₂ hK₁.fresh
  exact ⟨m₂, ⟨_, hK₁.trans hK₂⟩, hF₂⟩

theorem scopes_forget (S : List Scope) (bs : List BlockId) : scopes (forget S bs) = scopes S := by
  simp [scopes, forget, Function.comp_def]

/-- **`return f(&x);`**, the callee writing `x` and returning an integer:
the return closes the caller's scopes from the frame rebuilt over the
return memory (`FrB.ret`), keeping its entry memory as overlaid. -/
example (hF : FrB true L m₀ A S M) {s : Slot} (hl : look S "x" = some s) (hIK : IKeep I K)
    (hK : ∀ b, K b → b < m₀.next) {t pt : QualType} {lt : SrcPos} {Pre : List Event → List Val → Mem → Prop}
    {R : List Event → List Val → Mem → Val → List Event → Mem → Prop}
    (hS : OpenSpec L E I W u d b Pre fun log vs m w log' M' =>
      KeepsOn m M' [s.b] [] ∧ (∃ z : Int, w = .int z) ∧ R log vs m w log' M')
    (hstk : Internal stk)
    (hk : CallOK L A u sym d b fty bg #[.mk (.addrOf (.mk (.var (.local "x")) t .lvalue lt)) pt .rvalue lt]
      [.ptr (.blk s.b 0 .whole)] M)
    (hpre : Pre log [.ptr (.blk s.b 0 .whole)] M) (hfs : FnG ⟨L, A⟩ M bg f (.src f)) (hks : k.scopes = scopes S)
    (hI : I (.stmt (.ret (some (callGE f #[.mk (.addrOf (.mk (.var (.local "x")) t .lvalue lt)) pt .rvalue lt]
      fty gen ty cat l))) k A stk M, log))
    (hfin : ∀ (z : Int) log' M', R log [.ptr (.blk s.b 0 .whole)] M (.int z) log' M' →
      KeepsH (overlay m₀ M' [s.b] []) (M'.freeAll k.scopes) → MemOK (M'.freeAll k.scopes) →
      I (.ret (.int z) k A stk M', log') → Reach (openLTS L E) I W Q (.ret (.int z) k A stk M', log')) :
    Reach (openLTS L E) I W Q
      (.stmt (.ret (some (callGE f #[.mk (.addrOf (.mk (.var (.local "x")) t .lvalue lt)) pt .rvalue lt]
        fty gen ty cat l))) k A stk M, log) := by
  obtain ⟨hs, hx⟩ := lookL_mem hl
  have hloc : A.locals "x" = some s.b := hx ▸ (hF.base.slots s hs).loc
  have hv : argVals ⟨L, A⟩ M
      (#[Ast.Expr.mk (.addrOf (.mk (.var (.local "x")) t .lvalue lt)) pt .rvalue lt] : Array Ast.Expr).toList =
        some [.ptr (.blk s.b 0 .whole)] := by
    simp only [argVals, argVal_addrLocal (X := ⟨L, A⟩) hloc]
  refine reach_vcg_retCallG hF hS hstk hk hIK hK hI hpre (fun _ _ _ hpo => hpo.2.1) hfs hv [s.b]
    (fun _ _ _ hpo => ⟨[], hpo.1⟩) fun z log' M' cs hpo hC hF' hI' => ?_
  have hcs : cs = [] := List.append_cancel_right (hC.cons.symm.trans hpo.1.cons)
  subst hcs
  obtain ⟨hkp, hok⟩ := hF'.ret (by rw [hks, scopes_forget])
  exact hfin z log' M' hpo.2.2 (KeepsB.true_iff.mp hkp) hok hI'

/-- **A call in an inner scope writing an outer slot**: `{ int y = …; f(&x); … y … }`
with `x` an outer scope's slot (`sx ∈ flat S`) and `y` the inner scope's
(`sy ∈ τ`), the call passing `&x`. At the post-call cut `x` is forgotten
(its block in `bs`) and `y` reads its old value in the return memory; the
frame popped over the memory with the inner scope's blocks freed is what a
following scope exit receives. -/
example (hIK : IKeep I K) {c nk : Nat} {τ : List Slot} (hF : FrB true L m₀ A (⟨c, nk, τ⟩ :: S) M)
    {sx sy : Slot} (hlx : look (⟨c, nk, τ⟩ :: S) "x" = some sx) (hly : look (⟨c, nk, τ⟩ :: S) "y" = some sy)
    (_hxS : sx ∈ flat S) (_hyτ : sy ∈ τ)
    {n : Nat} {sg : Bool} {al : Nat} (hlay : sy.lay = .int n sg al) {v : Int} (hvy : sy.v = .int v)
    {ty' : QualType} (hlo : LayOK L A ty' (.int n sg al)) (hK : ∀ b, K b → b < m₀.next)
    {t pt : QualType} {lt : SrcPos} {Pre : List Event → List Val → Mem → Prop}
    {R : List Event → List Val → Mem → Val → List Event → Mem → Prop}
    (hS : OpenSpec L E I W u d b Pre fun log vs m w log' M' => KeepsOn m M' [sx.b] [] ∧ ScalarVal w ∧
      R log vs m w log' M')
    (hstk : Internal stk)
    (hk : CallOK L A u sym d b fty bg #[.mk (.addrOf (.mk (.var (.local "x")) t .lvalue lt)) pt .rvalue lt]
      [.ptr (.blk sx.b 0 .whole)] M)
    (hpre : Pre log [.ptr (.blk sx.b 0 .whole)] M) (hfs : FnG ⟨L, A⟩ M bg f (.src f))
    (hI : I (.stmt (.expr (callGE f #[.mk (.addrOf (.mk (.var (.local "x")) t .lvalue lt)) pt .rvalue lt]
      fty gen ty cat l)) k A stk M, log))
    (hfin : ∀ w log' M', R log [.ptr (.blk sx.b 0 .whole)] M w log' M' →
      pureVal ⟨L, A⟩ M' (.mk (.conv .lvalue (.mk (.var (.local "y")) ty' .lvalue l) false false []) ty' .rvalue l)
        = some v →
      FrB true L (overlay m₀ M' [sx.b] []) A (forget S [sx.b]) (M'.freeAll (List.range' c nk)) →
      I (.stmt .null k A stk M', log') → Reach (openLTS L E) I W Q (.stmt .null k A stk M', log')) :
    Reach (openLTS L E) I W Q (.stmt (.expr (callGE f #[.mk (.addrOf (.mk (.var (.local "x")) t .lvalue lt)) pt
      .rvalue lt] fty gen ty cat l)) k A stk M, log) := by
  have hne : sy.b ≠ sx.b := fun e => by
    have := hF.b_ne hly hlx; simp_all
  obtain ⟨hs, hx⟩ := lookL_mem hlx
  have hloc : A.locals "x" = some sx.b := hx ▸ (hF.base.slots sx hs).loc
  have hv : argVals ⟨L, A⟩ M
      (#[Ast.Expr.mk (.addrOf (.mk (.var (.local "x")) t .lvalue lt)) pt .rvalue lt] : Array Ast.Expr).toList =
        some [.ptr (.blk sx.b 0 .whole)] := by
    simp only [argVals, argVal_addrLocal (X := ⟨L, A⟩) hloc]
  refine reach_vcg_callGStmt hF hS hstk hk hIK hK hI hpre (fun _ _ _ hpo => hpo.2.1) hfs hv [sx.b]
    (fun _ _ _ hpo => ⟨[], hpo.1⟩) fun w log' M' cs hpo hC hF' hI' => ?_
  have hcs : cs = [] := List.append_cancel_right (hC.cons.symm.trans hpo.1.cons)
  subst hcs
  have hly' : look (forget (⟨c, nk, τ⟩ :: S) [sx.b]) "y" = some sy := by
    rw [look_forget, hly]; simp [forgetSlot, hne]
  refine hfin w log' M' hpo.2.2 (hF'.pureVal hly' hlay hvy hlo) ?_ hI'
  exact hF'.pop

/-- **The callee's `*b = c;`** (canonio.c:43, `getbyte`), `b` pointing
into its caller's unshared object below the entry memory's `next`
(`reach_vcg_assignLt`): its return gives the caller `KeepsOn` with that
block in the footprint (`KeepsOn.setMem_left`), what the caller's call
twin asks of the callee's postcondition (`hPK`). -/
example (hIK : IKeep I K) (hF : FrB true L m₀ A S M) {lhs rhs : Ast.Expr} {bx off : Nat} {ch : Chunk} {al : Nat}
    {w : Val} {bs : List AByte} (ha : AsgL ⟨L, A⟩ M lhs rhs bx off ch al w bs) (hb : bx < m₀.next)
    (hsh : ∀ blk, M.blocks bx = some blk → blk.shared = false) {ty : QualType} {cat : ValueCat} {loc : SrcPos}
    (hKb : ¬ K bx) (hK : ∀ b, K b → b < m₀.next) (hks : k.scopes = scopes S)
    (hI : I (.stmt (.expr (.mk (.assign lhs rhs) ty cat loc)) k A stk M, log))
    (hfin : ∀ M', KeepsOn m₀ (M'.freeAll k.scopes) [bx] [] → I (.stmt .null k A stk M', log) →
      Reach (openLTS L E) I W Q (.stmt .null k A stk M', log)) :
    Reach (openLTS L E) I W Q (.stmt (.expr (.mk (.assign lhs rhs) ty cat loc)) k A stk M, log) :=
  reach_vcg_assignLt hIK hF ha hb hsh hKb hK hI fun M' hF' _ _ hI' =>
    hfin M' (KeepsOn.setMem_left (KeepsOn.of_keepsH (KeepsB.true_iff.mp (hF'.ret hks).1))) hI'

end

end VerifiedCC.Logic.VCG.Examples
