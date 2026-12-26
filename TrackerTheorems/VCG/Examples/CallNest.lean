/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.VCG.CallNest
import TrackerTheorems.VCG.CallAsgCmp
import TrackerTheorems.VCG.Examples.ConvProgram
import TrackerTheorems.VCG.Examples.CallFacts

/-!
# A call inside a condition, over the frame (`reach_nestG`, `reach_vcg_andG`/`orG`)

The shapes of nauty.c's conditions with an indirect call through a function-pointer field of
a static structure (`(*dispatch.cheapautom)(..)`), here `(*tbl.f)(a)` of the call example
(`decTbl`, `TblAt`, `pv_tblF`), of any callee with an open specification that keeps the
caller's memory (`KeepsOn m M [] []`) and returns an integer:

* `fix643`: `nl >= lev && !(*tbl.f)(a)` (nauty.c:643);
* `fix823`: `!(*tbl.f)(a)` alone (nauty.c:823);
* `fix938`: `gf >= nl || (*tbl.f)(a)` (nauty.c:938);
* `fixSib`: `(*tbl.f)(a) >= y`, a sibling read after the call returns;
* `fixShort`: `c && 1 / 0` at `c = 0`: the right operand, undefined if evaluated, is not;
* `fixRefine`: naugraph.c:206's `*numcells < n && (D1 || D2 || D3)`, the operands `D1`,
  `D2`, `D3` any `OpReach` (pending stores allowed);
* `Disp.asgCmpOp`: naugraph.c:206's `D2`/`D3` shape, `(split1 = (*tbl.f)(a)) >= 0`
  (`OpReach.asgCallCmp`), every premise from the frame, the table and the callee's
  postcondition; `Disp.asgCmp_fr`: the store it leaves pending is into a slot (`PendsFr`), so live
  and unprotected (`fixRefine`'s `hl2`/`hl3` for it);
* `fixD2`: `D1 || (split1 = (*tbl.f)(a)) >= 0`, `D1` pure (`reach_vcg_orP`);
* `fixAsgConst`: `(x = 1) >= y` (`OpReach.asgPureCmp`), the store free to lift out before `y`
  is read;
* `ConvEx.conv_inserted`, `ConvEx.conv_excluded`: in `char c; (c = f()) >= 0`, `f` returning
  `int`, the frontend puts a conversion between the assignment and the call
  (`ConvProgram.lean`), so the shape is not `OpReach.asgCallCmp`'s; `ConvEx.same_type`: with
  `int x` it is.

Every variable is a slot of the frame (`FrB`); the values of the reads, the siblings'
definedness (`NestSibs`) and their stability across the call (`NestStable`) come from the
slots (`FrB.pureVal`, `va_rdVar`, `KeepsOn.old`), not from premises.
-/

namespace VerifiedCC.Logic.VCG.Examples.CallEx

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast
  TrackerTheorems.Run

/-! ### Expressions -/

/-- `!e`. -/
abbrev notI (e : Ast.Expr) (l : SrcPos) : Ast.Expr := .mk (.logNot e) tI .rvalue l
/-- An `int` comparison. -/
abbrev cmpI (o : CmpOp) (a b : Ast.Expr) (l : SrcPos) : Ast.Expr := .mk (.cmp o (.signed 32) a b false) tI .rvalue l
/-- `a && b`. -/
abbrev andI (a b : Ast.Expr) (l : SrcPos) : Ast.Expr := .mk (.logAnd a b) tI .rvalue l
/-- `a || b`. -/
abbrev orI (a b : Ast.Expr) (l : SrcPos) : Ast.Expr := .mk (.logOr a b) tI .rvalue l
/-- `(*tbl.f)(a)`. -/
abbrev dispCall (sb : Bool) (ls : List SrcPos) (la la' l : SrcPos) : Ast.Expr :=
  callI (decTbl sb ls) (rdI "a" la la') l

/-! ### The setting -/

/-- An integer slot `x` of the frame holding `z`. -/
def IntSlot (L : Linked) (A : Act) (S : List Scope) (x : String) (z : Int) : Prop :=
  ∃ s, look S x = some s ∧ s.lay = .int 4 true 4 ∧ s.v = .int z ∧ LayOK L A tI (.int 4 true 4)

theorem IntSlot.pv {L : Linked} {heap : Bool} {m₀ M : Mem} {A : Act} {S : List Scope} {x : String} {z : Int}
    (hF : FrB heap L m₀ A S M) (h : IntSlot L A S x z) (l₁ l₂ : SrcPos) :
    pureVal ⟨L, A⟩ M (rdI x l₁ l₂) = some z := by
  obtain ⟨s, hl, hlay, hv, hlo⟩ := h
  exact hF.pureVal hl hlay hv hlo

/-- The slot's block, below the frame's memory. -/
theorem IntSlot.block {L : Linked} {heap : Bool} {m₀ M : Mem} {A : Act} {S : List Scope} {x : String} {z : Int}
    (hF : FrB heap L m₀ A S M) (h : IntSlot L A S x z) :
    ∃ b, refBlock ⟨L, A⟩ (.local x) = some b ∧ b < M.next := by
  obtain ⟨s, hl, hlay, hv, -⟩ := h
  obtain ⟨hs, rfl⟩ := lookL_mem hl
  have hok := hF.base.slots s hs
  have hval := hok.val
  rw [hlay, hv] at hval
  obtain ⟨⟨blk, hb, -⟩, -⟩ := hval
  exact ⟨s.b, by simpa [refBlock] using hok.loc, Nat.lt_of_not_le fun h' => by
    rw [hF.base.ok.fresh _ h'] at hb; cases hb⟩

/-! ### The call `(*tbl.f)(a)` -/

section
variable {L : Linked} {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop}
  {u : Nat} {sym : String} {d : FunctionDecl} {b : FunctionBody} {A : Act} {m₀' m₀ : Mem} {S : List Scope}
  {btbl bg : BlockId} {za : Int} {sb : Bool} {ls : List SrcPos} {la la' lc : SrcPos}
  {Pre : List Event → List Val → Mem → Prop} {R : List Event → List Val → Mem → Val → List Event → Mem → Prop}

/-- The callee's postcondition: it keeps the caller's memory and returns an integer. -/
def KPost (R : List Event → List Val → Mem → Val → List Event → Mem → Prop) :
    List Event → List Val → Mem → Val → List Event → Mem → Prop :=
  fun log vs m w log' M => KeepsOn m M [] [] ∧ (∃ z : Int, w = .int z) ∧ R log vs m w log' M

/-- The link facts `pv_tblF` needs, `tbl` holding the callee's pointer, the frame with `a`,
and the call's checks. -/
structure Disp (L : Linked) (A : Act) (m₀' m₀ : Mem) (S : List Scope) (btbl bg : BlockId) (za : Int)
    (u : Nat) (sym : String) (d : FunctionDecl) (b : FunctionBody) (la la' : SrcPos) : Prop where
  target : L.target = Target.x86_64_linux
  unit : L.units[A.unit]? = some program
  comps : L.comps A.unit = program.composites
  resolve : L.resolve A.unit "tbl" = some btbl
  tbl : TblAt m₀ btbl bg
  frame : FrB true L m₀' A S m₀
  a : IntSlot L A S "a" za
  call : CallOK L A u sym d b iFty bg #[rdI "a" la la'] [.int za] m₀

/-- The call's run: `CallG` at `m₀`, the callee found through `tbl`. -/
def Disp.run (h : Disp L A m₀' m₀ S btbl bg za u sym d b la la') :
    CallRun L A m₀ (decTbl sb ls) #[rdI "a" la la'] iFty false tI .rvalue lc bg [.int za] :=
  CallRun.pure (FnG.src_deref (pv_tblF h.target h.unit h.comps h.resolve h.tbl ls))
    (by simp only [argVals, argVal_of_pureVal (h.a.pv h.frame la la')])

theorem Disp.rel (h : Disp L A m₀' m₀ S btbl bg za u sym d b la la') {M₁ : Mem}
    (hr : (h.run (sb := sb) (ls := ls) (lc := lc)).Rel M₁) : M₁ = m₀ := hr

/-- **`!(*tbl.f)(a)` is an operand**, over the frame. -/
theorem Disp.notOp (hD : Disp L A m₀' m₀ S btbl bg za u sym d b la la') (hS : OpenSpec L E I W u d b Pre (KPost R))
    (hIK : IKeep I K) (hK : ∀ b, K b → b < m₀'.next) {log₀ : List Event} (hpre : Pre log₀ [.int za] m₀) {ln : SrcPos} :
    OpReach L E I W Q A (notI (dispCall sb ls la la' lc) ln) (fun M log => M = m₀ ∧ log = log₀)
      fun z ps M' log' => ps = [] ∧ ∃ w cs, KPost R log₀ [.int za] m₀ w log' M' ∧ KeepsOn m₀ M' [] cs ∧
        FrB true L (overlay m₀' M' [] cs) A (forget S []) M' ∧
        NestVal ⟨L, A⟩ m₀ M' (dispCall sb ls la la' lc) (notI (dispCall sb ls la la' lc) ln) w (.int z) M' := by
  refine (OpReach.vcg_nest hIK (.logNot .here) (.logNot .here) rfl hD.run (fun M₁ h => hD.rel h ▸ hD.frame) hS
    (fun M₁ h => hD.rel h ▸ hD.call) hK (fun M₁ h => hD.rel h ▸ hpre)
    (fun M₁ w log' M _ hpo => by obtain ⟨z, rfl⟩ := hpo.2.1; exact .int z)
    (fun _ _ => .logNot .here) (fun _ _ _ _ _ _ => .logNot .here)
    (fun M₁ w log' M _ hpo => by obtain ⟨z, rfl⟩ := hpo.2.1; exact ⟨_, _, .logNot .here⟩)
    (fun M₁ w log' M v M' _ _ hv => by cases hv; exact ⟨_, rfl⟩) [] (fun _ _ _ _ _ hpo => ⟨[], hpo.1⟩)).mono ?_
  rintro z ps M' log' ⟨hps, M₁, w, cs, hr, hpo, hC, hF', hv⟩
  cases hD.rel hr
  exact ⟨hps, w, cs, hpo, hC, hF', hv⟩

/-- **`(*tbl.f)(a)` is an operand**, over the frame. -/
theorem Disp.callOp (hD : Disp L A m₀' m₀ S btbl bg za u sym d b la la') (hS : OpenSpec L E I W u d b Pre (KPost R))
    (hIK : IKeep I K) (hK : ∀ b, K b → b < m₀'.next) {log₀ : List Event} (hpre : Pre log₀ [.int za] m₀) :
    OpReach L E I W Q A (dispCall sb ls la la' lc) (fun M log => M = m₀ ∧ log = log₀)
      fun z ps M' log' => ps = [] ∧ ∃ cs, KPost R log₀ [.int za] m₀ (.int z) log' M' ∧ KeepsOn m₀ M' [] cs ∧
        FrB true L (overlay m₀' M' [] cs) A (forget S []) M' := by
  refine (OpReach.vcg_nest hIK .here .here rfl hD.run (fun M₁ h => hD.rel h ▸ hD.frame) hS
    (fun M₁ h => hD.rel h ▸ hD.call) hK (fun M₁ h => hD.rel h ▸ hpre)
    (fun M₁ w log' M _ hpo => by obtain ⟨z, rfl⟩ := hpo.2.1; exact .int z)
    (fun _ _ => .here) (fun _ _ _ _ _ _ => .here)
    (fun M₁ w log' M _ _ => ⟨_, _, .here⟩)
    (fun M₁ w log' M v M' _ hpo hv => by
      obtain ⟨rfl, -⟩ := hv.here_inv; exact hpo.2.1) [] (fun _ _ _ _ _ hpo => ⟨[], hpo.1⟩)).mono ?_
  rintro z ps M' log' ⟨hps, M₁, w, cs, hr, hpo, hC, hF', hv⟩
  cases hD.rel hr
  obtain ⟨rfl, -⟩ := hv.here_inv
  exact ⟨hps, cs, hpo, hC, hF'⟩
end

/-! ### nauty.c:643, `nl >= lev && !(*tbl.f)(a)` -/

section
variable {L : Linked} {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop}
  {u : Nat} {sym : String} {d : FunctionDecl} {b : FunctionBody} {A : Act} {m₀' m₀ : Mem} {S : List Scope}
  {btbl bg : BlockId} {za : Int} {sb : Bool} {ls : List SrcPos} {la la' lc : SrcPos}
  {Pre : List Event → List Val → Mem → Prop} {R : List Event → List Val → Mem → Val → List Event → Mem → Prop}
  {c : ExprCont} {k : Cont} {stk : List Frame} {log : List Event}

/-- The frame at a memory. -/
abbrev HasFr (L : Linked) (A : Act) (M : Mem) : Prop := ∃ m₁ S₁, FrB true L m₁ A S₁ M

/-- **nauty.c:643**: `nl >= lev && !(*tbl.f)(a)` is `0` when `nl < lev`, without the call;
otherwise the call is made, and the condition is `1` exactly when it returns `0`. -/
theorem fix643 (hD : Disp L A m₀' m₀ S btbl bg za u sym d b la la') (hS : OpenSpec L E I W u d b Pre (KPost R))
    (hstk : Internal stk) (hc : NotAsm c) (hIK : IKeep I K) (hK : ∀ b, K b → b < m₀'.next)
    (hpre : Pre log [.int za] m₀) {z₁ z₂ : Int} (h₁ : IntSlot L A S "nl" z₁) (h₂ : IntSlot L A S "lev" z₂)
    {l₁ l₂ l₃ l₄ lg ln l : SrcPos}
    (hI : I (.expr (.src (andI (cmpI .ge (rdI "nl" l₁ l₂) (rdI "lev" l₃ l₄) lg)
      (notI (dispCall sb ls la la' lc) ln) l)) c k A stk m₀, log))
    (h : ∀ r fp M' log', HasFr L A M' →
      ((z₁ < z₂ ∧ r = 0 ∧ M' = m₀ ∧ log' = log) ∨
        (z₂ ≤ z₁ ∧ ∃ y : Int, R log [.int za] m₀ (.int y) log' M' ∧ r = if y = 0 then 1 else 0)) →
      I (.expr (.val (.int r) fp) c k A stk M', log') → Reach (openLTS L E) I W Q (.expr (.val (.int r) fp) c k A stk M', log')) :
    Reach (openLTS L E) I W Q (.expr (.src (andI (cmpI .ge (rdI "nl" l₁ l₂) (rdI "lev" l₃ l₄) lg)
      (notI (dispCall sb ls la la' lc) ln) l)) c k A stk m₀, log) := by
  have hF := hD.frame
  have hv : pureVal ⟨L, A⟩ m₀ (cmpI .ge (rdI "nl" l₁ l₂) (rdI "lev" l₃ l₄) lg) =
      some (if cmpNum .ge z₁ z₂ then 1 else 0) := pv_cmpI (h₁.pv hF _ _) (h₂.pv hF _ _) rfl rfl _
  have hA := OpReach.vcg_pure (L := L) (E := E) (I := I) (W := W) (Q := Q) (a := A)
    (Pre := fun M log' => M = m₀ ∧ log' = log) hIK
    (A := cmpI .ge (rdI "nl" l₁ l₂) (rdI "lev" l₃ l₄) lg) fun M _ h => by rw [h.1, hv]; rfl
  have hAND := reach_vcg_andG (ty := tI) (cat := .rvalue) (l := l)
    (PB := fun M lgg y psB MB log' => psB = [] ∧ M = m₀ ∧ ∃ w cs, KPost R lgg [.int za] m₀ w log' MB ∧
      KeepsOn m₀ MB [] cs ∧ FrB true L (overlay m₀' MB [] cs) A (forget S []) MB ∧
      NestVal ⟨L, A⟩ m₀ MB (dispCall sb ls la la' lc) (notI (dispCall sb ls la la' lc) ln) w (.int y) MB)
    hIK hA (fun _ _ _ _ h => ⟨h.1, h.2.1⟩)
    (fun z M lgg hPA _ => by
      obtain ⟨-, -, ⟨hM, hl⟩, -⟩ := hPA
      rw [hM, hl]
      exact (hD.notOp hS hIK hK hpre).mono fun y ps M' log' ⟨hps, hw⟩ => ⟨hps, rfl, hw⟩)
    (fun _ _ _ _ _ _ h => by
      obtain ⟨hps, -, w, cs, -, -, hF', -⟩ := h
      exact ⟨hps, _, _, hF'⟩)
  refine hAND [] c k stk m₀ log hc hstk .nil ⟨⟨_, _, hF⟩, rfl, rfl⟩ hI ?_
  intro w₁ ps w' hw₁ hP z fp M' log' hPz hI'
  obtain ⟨rfl, hFr, hcase⟩ := hPz
  have hw' : w' = [] := by rcases hw₁ with rfl | rfl <;> simpa using hP.nil_eq rfl
  subst hw'
  refine h z fp M' log' hFr ?_ hI'
  rcases hcase with ⟨⟨-, -, ⟨hM, hl⟩, hz⟩, rfl⟩ | ⟨z', M₁, log₁, y, ⟨-, -, ⟨hM, hl⟩, hz⟩, hz0, hPB, rfl⟩
  · rw [hM, hv] at hz
    refine .inl ⟨?_, rfl, hM, hl⟩
    by_cases hle : z₂ ≤ z₁
    · simp [cmpNum, hle] at hz
    · omega
  · rw [hM, hv] at hz
    subst hM hl
    obtain ⟨-, -, w, cs, ⟨-, -, hR⟩, -, -, hnv⟩ := hPB
    cases hnv with
    | logNot hnv =>
      cases hnv
      refine .inr ⟨?_, _, hR, ?_⟩
      · by_cases hle : z₂ ≤ z₁
        · exact hle
        · simp [cmpNum, hle] at hz; exact (hz0 hz.symm).elim
      · split <;> simp_all
end

/-! ### nauty.c:823, nauty.c:938, a sibling after the call, short circuit, refine -/

section
variable {L : Linked} {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop}
  {u : Nat} {sym : String} {d : FunctionDecl} {b : FunctionBody} {A : Act} {m₀' m₀ : Mem} {S : List Scope}
  {btbl bg : BlockId} {za : Int} {sb : Bool} {ls : List SrcPos} {la la' lc : SrcPos}
  {Pre : List Event → List Val → Mem → Prop} {R : List Event → List Val → Mem → Val → List Event → Mem → Prop}
  {c : ExprCont} {k : Cont} {stk : List Frame} {log : List Event}

/-- The value of an operand at the top (`w = []`): its continuation is at `[].plug`. -/
theorem top_cont {ps : List PendStore} {w₁ w' : Wrap} (hw₁ : w₁ = [] ∨ w₁ = Wrap.settleCall []) (hps : ps = [])
    (hP : Wrap.PendIn w₁ ps w') : w' = [] := by
  subst hps; rcases hw₁ with rfl | rfl <;> simpa using hP.nil_eq rfl

/-- **nauty.c:823**: `!(*tbl.f)(a)` is `1` exactly when the call returns `0`. -/
theorem fix823 (hD : Disp L A m₀' m₀ S btbl bg za u sym d b la la') (hS : OpenSpec L E I W u d b Pre (KPost R))
    (hstk : Internal stk) (hc : NotAsm c) (hIK : IKeep I K) (hK : ∀ b, K b → b < m₀'.next)
    (hpre : Pre log [.int za] m₀) {ln : SrcPos}
    (hI : I (.expr (.src (notI (dispCall sb ls la la' lc) ln)) c k A stk m₀, log))
    (h : ∀ (y : Int) fp M' log' cs, R log [.int za] m₀ (.int y) log' M' →
      FrB true L (overlay m₀' M' [] cs) A (forget S []) M' →
      I (.expr (.val (.int (if y = 0 then 1 else 0)) fp) c k A stk M', log') →
      Reach (openLTS L E) I W Q (.expr (.val (.int (if y = 0 then 1 else 0)) fp) c k A stk M', log')) :
    Reach (openLTS L E) I W Q (.expr (.src (notI (dispCall sb ls la la' lc) ln)) c k A stk m₀, log) := by
  refine hD.notOp (Q := Q) hS hIK hK hpre [] c k stk m₀ log hc hstk .nil ⟨rfl, rfl⟩ hI ?_
  rintro w₁ ps w' hw₁ hP z fp M' log' ⟨hps, w, cs, ⟨-, -, hR⟩, -, hF', hv⟩ hI'
  cases top_cont hw₁ hps hP
  cases hv with
  | logNot hv => cases hv; exact h _ fp M' log' cs hR hF' hI'

/-- **nauty.c:938**: `gf >= nl || (*tbl.f)(a)` is `1` when `nl ≤ gf`, without the call;
otherwise the call is made, and the condition is its result's truth. -/
theorem fix938 (hD : Disp L A m₀' m₀ S btbl bg za u sym d b la la') (hS : OpenSpec L E I W u d b Pre (KPost R))
    (hstk : Internal stk) (hc : NotAsm c) (hIK : IKeep I K) (hK : ∀ b, K b → b < m₀'.next)
    (hpre : Pre log [.int za] m₀) {z₁ z₂ : Int} (h₁ : IntSlot L A S "gf" z₁) (h₂ : IntSlot L A S "nl" z₂)
    {l₁ l₂ l₃ l₄ lg l : SrcPos}
    (hI : I (.expr (.src (orI (cmpI .ge (rdI "gf" l₁ l₂) (rdI "nl" l₃ l₄) lg) (dispCall sb ls la la' lc) l))
      c k A stk m₀, log))
    (h : ∀ r fp M' log', HasFr L A M' →
      ((z₂ ≤ z₁ ∧ r = 1 ∧ M' = m₀ ∧ log' = log) ∨
        (z₁ < z₂ ∧ ∃ y : Int, R log [.int za] m₀ (.int y) log' M' ∧ r = if y ≠ 0 then 1 else 0)) →
      I (.expr (.val (.int r) fp) c k A stk M', log') → Reach (openLTS L E) I W Q (.expr (.val (.int r) fp) c k A stk M', log')) :
    Reach (openLTS L E) I W Q (.expr (.src (orI (cmpI .ge (rdI "gf" l₁ l₂) (rdI "nl" l₃ l₄) lg)
      (dispCall sb ls la la' lc) l)) c k A stk m₀, log) := by
  have hF := hD.frame
  have hv : pureVal ⟨L, A⟩ m₀ (cmpI .ge (rdI "gf" l₁ l₂) (rdI "nl" l₃ l₄) lg) =
      some (if cmpNum .ge z₁ z₂ then 1 else 0) := pv_cmpI (h₁.pv hF _ _) (h₂.pv hF _ _) rfl rfl _
  have hA := OpReach.vcg_pure (L := L) (E := E) (I := I) (W := W) (Q := Q) (a := A)
    (Pre := fun M log' => M = m₀ ∧ log' = log) hIK
    (A := cmpI .ge (rdI "gf" l₁ l₂) (rdI "nl" l₃ l₄) lg) fun M _ h => by rw [h.1, hv]; rfl
  have hOR := reach_vcg_orG (ty := tI) (cat := .rvalue) (l := l)
    (PB := fun M lgg y psB MB log' => psB = [] ∧ M = m₀ ∧ ∃ cs, KPost R lgg [.int za] m₀ (.int y) log' MB ∧
      KeepsOn m₀ MB [] cs ∧ FrB true L (overlay m₀' MB [] cs) A (forget S []) MB)
    hIK hA (fun _ _ _ _ h => ⟨h.1, h.2.1⟩)
    (fun M lgg hPA => by
      obtain ⟨-, -, ⟨hM, hl⟩, -⟩ := hPA
      rw [hM, hl]
      exact (hD.callOp (sb := sb) (ls := ls) (lc := lc) (Q := Q) hS hIK hK hpre).mono fun y ps M' log' ⟨hps, hw⟩ => ⟨hps, rfl, hw⟩)
    (fun _ _ _ _ _ _ h => by
      obtain ⟨hps, -, cs, -, -, hF'⟩ := h
      exact ⟨hps, _, _, hF'⟩)
  refine hOR [] c k stk m₀ log hc hstk .nil ⟨⟨_, _, hF⟩, rfl, rfl⟩ hI ?_
  intro w₁ ps w' hw₁ hP z fp M' log' hPz hI'
  obtain ⟨hps, hFr, hcase⟩ := hPz
  cases top_cont hw₁ hps hP
  refine h z fp M' log' hFr ?_ hI'
  rcases hcase with ⟨z', ⟨-, -, ⟨hM, hl⟩, hz⟩, hz0, rfl⟩ | ⟨M₁, log₁, y, ⟨-, -, ⟨hM, hl⟩, hz⟩, hPB, rfl⟩
  · rw [hM, hv] at hz
    refine .inl ⟨?_, rfl, hM, hl⟩
    by_cases hle : z₂ ≤ z₁
    · exact hle
    · simp [cmpNum, hle] at hz; exact (hz0 hz.symm).elim
  · rw [hM, hv] at hz
    subst hM hl
    obtain ⟨-, -, cs, ⟨-, -, hR⟩, -, -⟩ := hPB
    refine .inr ⟨?_, y, hR, rfl⟩
    by_cases hle : z₂ ≤ z₁
    · simp [cmpNum, hle] at hz
    · omega

/-- **A sibling read after the call returns**, its definedness and stability from its slot:
`(*tbl.f)(a) >= y` is `1` exactly when the call's result is at least `y`. -/
theorem fixSib (hD : Disp L A m₀' m₀ S btbl bg za u sym d b la la') (hS : OpenSpec L E I W u d b Pre (KPost R))
    (hstk : Internal stk) (hc : NotAsm c) (hIK : IKeep I K) (hK : ∀ b, K b → b < m₀'.next)
    (hpre : Pre log [.int za] m₀) {zy : Int} (hy : IntSlot L A S "y" zy) {l₁ l₂ lg : SrcPos}
    (hI : I (.expr (.src (cmpI .ge (dispCall sb ls la la' lc) (rdI "y" l₁ l₂) lg)) c k A stk m₀, log))
    (h : ∀ (z : Int) fp M' log' cs, R log [.int za] m₀ (.int z) log' M' →
      FrB true L (overlay m₀' M' [] cs) A (forget S []) M' →
      I (.expr (.val (.int (if zy ≤ z then 1 else 0)) fp) c k A stk M', log') →
      Reach (openLTS L E) I W Q (.expr (.val (.int (if zy ≤ z then 1 else 0)) fp) c k A stk M', log')) :
    Reach (openLTS L E) I W Q (.expr (.src (cmpI .ge (dispCall sb ls la la' lc) (rdI "y" l₁ l₂) lg)) c k A stk m₀,
      log) := by
  have hF := hD.frame
  have hpy := hy.pv hF l₁ l₂
  obtain ⟨by', hby, hlt⟩ := hy.block hF
  have hnc : NoCall (rdI "y" l₁ l₂) = true := rfl
  have hag : ∀ M, M.blocks by' = m₀.blocks by' → AllSub (ValsAgree ⟨L, A⟩ M m₀) (rdI "y" l₁ l₂) :=
    fun M he => allSub_conv (va_rdVar hby he) (allSub_var va_var)
  refine reach_vcg_nestG (wr := []) hc .nil (.cmpL .here hnc) (.cmpL .here (by rw [hpy]; rfl)) rfl hD.run
    (fun M₁ h => hD.rel h ▸ hD.frame) hS hstk (fun M₁ h => hD.rel h ▸ hD.call) hIK hK hI
    (fun M₁ h => hD.rel h ▸ hpre) (fun M₁ w log' M _ hpo => by obtain ⟨z, rfl⟩ := hpo.2.1; exact .int z)
    (fun M₁ h => .cmpL .here (hag _ (by rw [hD.rel h])))
    (fun M₁ w log' M hr hpo => by
      cases hD.rel hr
      exact .cmpL .here (hag _ (hpo.1.old _ hlt (by simp))))
    (fun M₁ w log' M _ hpo => by obtain ⟨z, rfl⟩ := hpo.2.1; exact ⟨_, _, .cmpL .here hpy rfl⟩)
    [] (fun _ _ _ _ _ hpo => ⟨[], hpo.1⟩) ?_
  intro M₁ w log' M v fp cs hr hpo _ hF' _ hv hI'
  cases hD.rel hr
  cases hv with
  | cmpL hv hy' _ =>
    cases hv
    rw [hpy] at hy'; cases hy'
    simp only [cmpNum, decide_eq_true_eq] at hI' ⊢
    exact h _ fp M log' cs hpo.2.2 hF' hI'
  | cmpR ha _ _ => simp [pureVal] at ha

/-- **Short circuit**: `c && 1 / 0` at `c = 0` is `0`; the division, undefined if evaluated,
is not: nothing is assumed of it. -/
theorem fixShort (hF : FrB true L m₀' A S m₀) (hstk : Internal stk) (hc : NotAsm c) (hIK : IKeep I K)
    (h0 : IntSlot L A S "c" 0) {l₁ l₂ l₃ l₄ la l : SrcPos}
    (hI : I (.expr (.src (andI (rdI "c" l₁ l₂) (arI .div (cI 1 l₃) (cI 0 l₄) la) l)) c k A stk m₀, log))
    (h : ∀ fp, I (.expr (.val (.int 0) fp) c k A stk m₀, log) →
      Reach (openLTS L E) I W Q (.expr (.val (.int 0) fp) c k A stk m₀, log)) :
    Reach (openLTS L E) I W Q (.expr (.src (andI (rdI "c" l₁ l₂) (arI .div (cI 1 l₃) (cI 0 l₄) la) l)) c k A stk m₀,
      log) := by
  have hv := h0.pv hF l₁ l₂
  have hA := OpReach.vcg_pure (L := L) (E := E) (I := I) (W := W) (Q := Q) (a := A)
    (Pre := fun M log' => M = m₀ ∧ log' = log) hIK (A := rdI "c" l₁ l₂) fun M _ h => by rw [h.1, hv]; rfl
  have hAND := reach_vcg_andG (ty := tI) (cat := .rvalue) (l := l) (B := arI .div (cI 1 l₃) (cI 0 l₄) la)
    (PB := fun _ _ _ _ _ _ => False) hIK hA (fun _ _ _ _ h => ⟨h.1, h.2.1⟩)
    (fun z M lgg hPA hz => by
      obtain ⟨-, -, ⟨hM, -⟩, hz'⟩ := hPA
      rw [hM, hv] at hz'; cases hz'; exact (hz rfl).elim)
    (fun _ _ _ _ _ _ h => h.elim)
  refine hAND [] c k stk m₀ log hc hstk .nil ⟨⟨_, _, hF⟩, rfl, rfl⟩ hI ?_
  intro w₁ ps w' hw₁ hP z fp M' log' hPz hI'
  obtain ⟨hps, -, hcase⟩ := hPz
  cases top_cont hw₁ hps hP
  rcases hcase with ⟨⟨-, -, ⟨rfl, rfl⟩, -⟩, rfl⟩ | ⟨_, _, _, _, -, -, hPB, -⟩
  · exact h fp hI'
  · exact hPB.elim
end

/-! ### naugraph.c:206, `*numcells < n && (D1 || D2 || D3)` -/

/-- `int *`. -/
abbrev tPI : QualType := .mk (.pointer tI) {} none
/-- The rvalue of the `int *` variable `x`. -/
abbrev rdP (x : String) (l₁ l₂ : SrcPos) : Ast.Expr := .mk (.conv .lvalue (.mk (.var (.local x)) tPI .lvalue l₁) false false []) tPI .rvalue l₂
/-- `*p`, an `int`, read. -/
abbrev starI (p : Ast.Expr) (sb : Bool) (l₁ l₂ : SrcPos) : Ast.Expr :=
  .mk (.conv .lvalue (.mk (.deref p sb) tI .lvalue l₁) false false []) tI .rvalue l₂

/-- The result of `A || B` (`reach_orG`). -/
def OrP (PA : Int → List PendStore → Mem → List Event → Prop)
    (PB : Mem → List Event → Int → List PendStore → Mem → List Event → Prop) :
    Int → List PendStore → Mem → List Event → Prop := fun r ps' M' log' =>
  (∃ z ps M, PA z ps M log' ∧ PendsFired ps M M' ∧ z ≠ 0 ∧ ps' = [] ∧ r = 1) ∨
    ∃ ps M M₁ log₁ y psB MB psf, PA 0 ps M log₁ ∧ PendsFired ps M M₁ ∧ PB M₁ log₁ y psB MB log' ∧
      psB.Perm (psf ++ ps') ∧ PendsFired psf MB M' ∧ r = if y ≠ 0 then 1 else 0

/-- The stores `A || B` leaves pending are live and unprotected if its operands' are. -/
theorem OrP.live {K : BlockId → Prop} {PA : Int → List PendStore → Mem → List Event → Prop}
    {PB : Mem → List Event → Int → List PendStore → Mem → List Event → Prop}
    (hB : ∀ M₁ lg y psB MB lg', PB M₁ lg y psB MB lg' → PendsLive psB MB ∧ PendsOut K psB) :
    ∀ r ps M lg, OrP PA PB r ps M lg → PendsLive ps M ∧ PendsOut K ps := by
  rintro r ps M lg (⟨_, _, _, -, -, -, rfl, -⟩ | ⟨_, _, _, _, _, psB, MB, psf, -, -, hPB, hperm, hpf, -⟩)
  · exact ⟨by simp [PendsLive], by simp [PendsOut]⟩
  · obtain ⟨hl, ho⟩ := hB _ _ _ _ _ _ hPB
    exact ⟨hl.perm_after hperm hpf, ho.perm_after hperm⟩

section
variable {L : Linked} {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop} {A : Act}
  {m₀' m₀ : Mem} {S : List Scope} {c : ExprCont} {k : Cont} {stk : List Frame} {log : List Event}

/-- **naugraph.c:206** (and :363): `*numcells < n && ((D1 || D2) || D3)`. `*numcells` is read
through a pointer slot into an array of integers outside the frame (`IntsAt`); at
`*numcells ≥ n` the condition is `0` and no `Dᵢ` runs; otherwise it is the disjunction's truth,
whose stores (each `Dᵢ` may leave one pending, `D2`/`D3`'s `split1 = ..`) fire or stay pending
as `reach_andG`/`reach_orG` say. The operands are any `OpReach`. -/
theorem fixRefine (hT : L.target = Target.x86_64_linux) (hF : FrB true L m₀' A S m₀) (hstk : Internal stk)
    (hc : NotAsm c) (hIK : IKeep I K)
    {q : Ptr} {bc : BlockId} {off len : Nat} {fc : Nat → Int} {zn : Int}
    (hp : ∃ s, look S "numcells" = some s ∧ s.lay = .ptr ∧ s.v = .ptr (.blk bc off .whole) ∧ LayOK L A tPI .ptr)
    (hA : IntsAt m₀ bc off 4 true len fc) (hlen : 0 < len) (hn : IntSlot L A S "n" zn)
    {D1 D2 D3 : Ast.Expr} {P1 P2 P3 : Mem → List Event → Int → List PendStore → Mem → List Event → Prop}
    (hD1 : ∀ M₁ lg, OpReach L E I W Q A D1 (fun M lg' => M = M₁ ∧ lg' = lg) (P1 M₁ lg))
    (hD2 : ∀ M₁ lg, OpReach L E I W Q A D2 (fun M lg' => M = M₁ ∧ lg' = lg) (P2 M₁ lg))
    (hD3 : ∀ M₁ lg, OpReach L E I W Q A D3 (fun M lg' => M = M₁ ∧ lg' = lg) (P3 M₁ lg))
    (hl1 : ∀ M₁ lg z ps M lg', P1 M₁ lg z ps M lg' → PendsLive ps M ∧ PendsOut K ps)
    (hl2 : ∀ M₁ lg z ps M lg', P2 M₁ lg z ps M lg' → PendsLive ps M ∧ PendsOut K ps)
    (hl3 : ∀ M₁ lg z ps M lg', P3 M₁ lg z ps M lg' → PendsLive ps M ∧ PendsOut K ps)
    {sb : Bool} {l₁ l₂ l₃ l₄ l₅ l₆ lt lo lo' l : SrcPos}
    (hI : I (.expr (.src (andI (cmpI .lt (starI (rdP "numcells" l₁ l₂) sb l₃ l₄) (rdI "n" l₅ l₆) lt)
      (orI (orI D1 D2 lo) D3 lo') l)) c k A stk m₀, log))
    (h : ∀ r ps w' fp M' log', Wrap.PendIn [] ps w' →
      ((¬ fc 0 < zn ∧ r = 0 ∧ ps = [] ∧ M' = m₀ ∧ log' = log) ∨
        (fc 0 < zn ∧ ∃ y psB MB psf, OrP (OrP (P1 m₀ log) P2) P3 y psB MB log' ∧ psB.Perm (psf ++ ps) ∧
          PendsFired psf MB M' ∧ r = if y ≠ 0 then 1 else 0)) →
      I (.expr (w'.plug (.val (.int r) fp)) c k A stk M', log') →
      Reach (openLTS L E) I W Q (.expr (w'.plug (.val (.int r) fp)) c k A stk M', log')) :
    Reach (openLTS L E) I W Q (.expr (.src (andI (cmpI .lt (starI (rdP "numcells" l₁ l₂) sb l₃ l₄) (rdI "n" l₅ l₆) lt)
      (orI (orI D1 D2 lo) D3 lo') l)) c k A stk m₀, log) := by
  obtain ⟨sp, hlp, hlay, hvp, hlo⟩ := hp
  have hpv : ptrVal ⟨L, A⟩ m₀ (rdP "numcells" l₁ l₂) = some (.blk bc off .whole) := hF.ptrVal hlp hlay hvp hlo
  have hstar : pureVal ⟨L, A⟩ m₀ (starI (rdP "numcells" l₁ l₂) sb l₃ l₄) = some (fc 0) := by
    rw [pureVal_derefInt rfl (by simp [volFree, namedObj, ptrObj]) hpv (access_tI hT _)]
    simpa using hA.val 0 hlen
  have hv : pureVal ⟨L, A⟩ m₀ (cmpI .lt (starI (rdP "numcells" l₁ l₂) sb l₃ l₄) (rdI "n" l₅ l₆) lt) =
      some (if cmpNum .lt (fc 0) zn then 1 else 0) := pv_cmpI hstar (hn.pv hF _ _) rfl rfl _
  have hPA := OpReach.pure (L := L) (E := E) (I := I) (W := W) (Q := Q) (a := A)
    (Pre := fun M log' => M = m₀ ∧ log' = log) hIK
    (A := cmpI .lt (starI (rdP "numcells" l₁ l₂) sb l₃ l₄) (rdI "n" l₅ l₆) lt) fun M _ h => by rw [h.1, hv]; rfl
  have h12 : ∀ M₁ lg, OpReach L E I W Q A (orI D1 D2 lo) (fun M lg' => M = M₁ ∧ lg' = lg) (OrP (P1 M₁ lg) P2) :=
    fun M₁ lg => reach_orG hIK (hD1 M₁ lg) (hl1 M₁ lg) (fun _ _ lg' M₂ _ _ => hD2 M₂ lg') hl2
  have h123 : ∀ M₁ lg, OpReach L E I W Q A (orI (orI D1 D2 lo) D3 lo') (fun M lg' => M = M₁ ∧ lg' = lg)
      (OrP (OrP (P1 M₁ lg) P2) P3) :=
    fun M₁ lg => reach_orG hIK (h12 M₁ lg) (OrP.live hl2) (fun _ _ lg' M₂ _ _ => hD3 M₂ lg') hl3
  have hAND := reach_andG (ty := tI) (cat := .rvalue) (l := l) (PB := fun M₁ lg => OrP (OrP (P1 M₁ lg) P2) P3)
    hIK hPA (fun _ _ _ _ h => by rw [h.1]; exact ⟨by simp [PendsLive], by simp [PendsOut]⟩)
    (fun _ _ _ lg M₁ _ _ _ => h123 M₁ lg) (fun _ _ => OrP.live hl3)
  refine hAND [] c k stk m₀ log hc hstk .nil ⟨rfl, rfl⟩ hI ?_
  intro w₁ ps w' hw₁ hP z fp M' log' hPz hI'
  have hw₁' : w₁ = [] := by rcases hw₁ with rfl | rfl <;> rfl
  subst hw₁'
  refine h z ps w' fp M' log' hP ?_ hI'
  rcases hPz with ⟨ps₀, M₀, ⟨hps₀, ⟨hM, hl⟩, hz⟩, hpf, rfl, rfl⟩ |
    ⟨z', ps₀, M₀, M₁, log₁, y, psB, MB, psf, ⟨hps₀, ⟨hM, hl⟩, hz⟩, hpf, hz0, hPB, hperm, hpf₃, rfl⟩
  · subst hps₀ hM
    cases hpf.nil_eq
    rw [hv] at hz
    refine .inl ⟨fun hlt => by simp [cmpNum, hlt] at hz, rfl, rfl, rfl, hl⟩
  · subst hps₀ hM hl
    cases hpf.nil_eq
    rw [hv] at hz
    refine .inr ⟨?_, y, psB, MB, psf, hPB, hperm, hpf₃, rfl⟩
    by_cases hlt : fc 0 < zn
    · exact hlt
    · simp [cmpNum, hlt] at hz; exact (hz0 hz.symm).elim
end

/-! ### naugraph.c:206's `D2`/`D3`, `(split1 = (*tbl.f)(a)) >= 0` (`OpReach.asgCallCmp`) -/

/-- `x = e`, `x` an `int` variable. -/
abbrev asgI (x : String) (e : Ast.Expr) (l₁ l : SrcPos) : Ast.Expr := .mk (.assign (lvI x l₁) e) tI .rvalue l

section
variable {L : Linked} {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop}
  {u : Nat} {sym : String} {d : FunctionDecl} {b : FunctionBody} {A : Act} {m₀' m₀ : Mem} {S : List Scope}
  {btbl bg : BlockId} {za : Int} {sb : Bool} {ls : List SrcPos} {la la' lc : SrcPos}
  {Pre : List Event → List Val → Mem → Prop} {R : List Event → List Val → Mem → Val → List Event → Mem → Prop}
  {c : ExprCont} {k : Cont} {stk : List Frame} {log : List Event}

/-- The result of `(x = (*tbl.f)(a)) >= 0`, `x`'s cell `bx`: the call returned `z` in `Mr`, the
value is `z >= 0`, and the store of `z` is pending or made. -/
def AsgP (R : List Event → List Val → Mem → Val → List Event → Mem → Prop) (log₀ : List Event) (za : Int)
    (m₀ : Mem) (bx : Nat) : Int → List PendStore → Mem → List Event → Prop := fun r ps M' log' =>
  ∃ Mr z, KPost R log₀ [.int za] m₀ (.int z) log' Mr ∧ MemOK Mr ∧ r = (if cmpNum .ge z 0 then 1 else 0) ∧
    ((ps = [asgPend bx 4 z] ∧ M' = Mr) ∨ (ps = [] ∧ PendsFired [asgPend bx 4 z] Mr M'))

/-- **`(split1 = (*tbl.f)(a)) >= 0` is an operand**, every premise of `OpReach.asgCallCmp` from
the frame, the table and the callee's postcondition: `split1` an `int` slot. -/
theorem Disp.asgCmpOp (hD : Disp L A m₀' m₀ S btbl bg za u sym d b la la') (hS : OpenSpec L E I W u d b Pre (KPost R))
    (hIK : IKeep I K) (hK : ∀ b, K b → b < m₀'.next) {log₀ : List Event} (hpre : Pre log₀ [.int za] m₀)
    {s : Slot} (hl : look S "split1" = some s) (hlay : s.lay = .int 4 true 4) (hlo : LayOK L A tI (.int 4 true 4))
    {lv las l0 lg : SrcPos} :
    OpReach L E I W Q A (cmpI .ge (asgI "split1" (dispCall sb ls la la' lc) lv las) (cI 0 l0) lg)
      (fun M log => M = m₀ ∧ log = log₀) (AsgP R log₀ za m₀ s.b) := by
  have hF := hD.frame
  have hlt : s.b < m₀.next := hF.base.slot_lt (lookL_mem hl).1
  have hlv := hF.asgVar hl hlay hlo (l := lv)
  exact OpReach.asgCallCmp (y := 0) hIK rfl hS hD.call
    (fun b hb => Nat.lt_of_lt_of_le (hK b hb) hF.base.chain.next_le) (hF.notK hK hl) hpre
    (fun w _ _ hpo => hpo.2.1) (FnG.src_deref (pv_tblF hD.target hD.unit hD.comps hD.resolve hD.tbl ls))
    (by simp only [argVals, argVal_of_pureVal (hD.a.pv hF la la')]) hlv
    (fun w log' M hpo => hlv.of_blocks (hpo.1.old _ hlt (by simp))) rfl
    (loadsAvoid_of (allSub_const (la_other fun _ _ _ _ _ _ _ h => by cases h)))
    (fun _ _ _ _ => ⟨allSub_const ⟨rfl, rfl, rfl⟩, allSub_const ⟨rfl, rfl, rfl⟩⟩)

/-- **The store it leaves pending is into the frame's slots** (`PendsFr`), so it is live and
unprotected (`PendsFr.live`): `fixRefine`'s `hl2`/`hl3` for this operand, from the frame. -/
theorem Disp.asgCmp_fr (hD : Disp L A m₀' m₀ S btbl bg za u sym d b la la') (hK : ∀ b, K b → b < m₀'.next)
    {log₀ : List Event} {s : Slot} (hl : look S "split1" = some s) (hlay : s.lay = .int 4 true 4)
    (hlo : LayOK L A tI (.int 4 true 4)) :
    ∀ r ps M' log', AsgP R log₀ za m₀ s.b r ps M' log' → PendsFr L A K ps M' := by
  rintro r ps M' log' ⟨Mr, z, hpo, hok, -, h⟩
  obtain ⟨m₁, hn, -, hF'⟩ := hD.frame.overwrite_keep hpo.1 (by simp) hok
  have hK' : ∀ b, K b → b < m₁.next := by rw [hn]; exact hK
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, hpf⟩
  · exact hF'.pendsFr hK' hl 4 z
  · obtain ⟨rfl, -⟩ := asgPend_fired (s := true) hpf (hF'.asgVar hl hlay hlo (l := default)).cell
    exact PendsFr.nil (hF'.store hl hlay z) hK'
/-- **naugraph.c:206's `D1 || D2`, `D2` the call-assignment** (`reach_vcg_orP`): `D1` a pure
operand of value `z₁`. At `z₁ ≠ 0` the condition is `1` and `D2` does not run; at `z₁ = 0` it is
`D2`'s truth, `split1`'s store pending or made as `reach_orG` says; the stores left pending are
live and unprotected, from the frame. -/
theorem fixD2 (hD : Disp L A m₀' m₀ S btbl bg za u sym d b la la') (hS : OpenSpec L E I W u d b Pre (KPost R))
    (hstk : Internal stk) (hc : NotAsm c) (hIK : IKeep I K) (hK : ∀ b, K b → b < m₀'.next)
    (hpre : Pre log [.int za] m₀) {D1 : Ast.Expr} {z₁ : Int} (hD1 : pureVal ⟨L, A⟩ m₀ D1 = some z₁)
    {s : Slot} (hl : look S "split1" = some s) (hlay : s.lay = .int 4 true 4) (hlo : LayOK L A tI (.int 4 true 4))
    {lv las l0 lg lo : SrcPos}
    (hI : I (.expr (.src (orI D1 (cmpI .ge (asgI "split1" (dispCall sb ls la la' lc) lv las) (cI 0 l0) lg) lo))
      c k A stk m₀, log))
    (h : ∀ r ps w' fp M' log', Wrap.PendIn [] ps w' → PendsLive ps M' ∧ PendsOut K ps →
      ((z₁ ≠ 0 ∧ r = 1 ∧ ps = [] ∧ M' = m₀ ∧ log' = log) ∨
        (z₁ = 0 ∧ ∃ y psB MB psf, AsgP R log za m₀ s.b y psB MB log' ∧ psB.Perm (psf ++ ps) ∧
          PendsFired psf MB M' ∧ r = if y ≠ 0 then 1 else 0)) →
      I (.expr (w'.plug (.val (.int r) fp)) c k A stk M', log') →
      Reach (openLTS L E) I W Q (.expr (w'.plug (.val (.int r) fp)) c k A stk M', log')) :
    Reach (openLTS L E) I W Q (.expr (.src (orI D1 (cmpI .ge (asgI "split1" (dispCall sb ls la la' lc) lv las)
      (cI 0 l0) lg) lo)) c k A stk m₀, log) := by
  have hPA := OpReach.pure (L := L) (E := E) (I := I) (W := W) (Q := Q) (a := A)
    (Pre := fun M log' => M = m₀ ∧ log' = log) hIK (A := D1) fun M _ h => by rw [h.1, hD1]; rfl
  have hOR := reach_vcg_orP (ty := tI) (cat := .rvalue) (l := lo)
    (B := cmpI .ge (asgI "split1" (dispCall sb ls la la' lc) lv las) (cI 0 l0) lg)
    (PB := fun M₁ lg => fun y psB MB log' => M₁ = m₀ ∧ AsgP R lg za m₀ s.b y psB MB log') hIK hPA
    (fun _ _ _ _ h => by obtain ⟨hps, ⟨hM, -⟩, -⟩ := h; rw [hps, hM]; exact PendsFr.nil hD.frame hK)
    (fun ps M lg M₁ hP hpf => by
      obtain ⟨hps, ⟨hM, hlg⟩, -⟩ := hP
      subst hps
      rw [hpf.nil_eq, hM, hlg]
      exact (hD.asgCmpOp hS hIK hK hpre hl hlay hlo).mono fun _ _ _ _ hp => ⟨rfl, hp⟩)
    (fun M₁ lg y psB MB log' h => by
      obtain ⟨-, h⟩ := h
      exact hD.asgCmp_fr hK hl hlay hlo _ _ _ _ h)
  refine hOR [] c k stk m₀ log hc hstk .nil ⟨rfl, rfl⟩ hI ?_
  intro w₁ ps w' hw₁ hP z fp M' log' hPz hI'
  have hw₁' : w₁ = [] := by rcases hw₁ with rfl | rfl <;> rfl
  subst hw₁'
  obtain ⟨hlive, hcase⟩ := hPz
  refine h z ps w' fp M' log' hP hlive ?_ hI'
  rcases hcase with ⟨z', ps₀, M₀, ⟨rfl, ⟨rfl, rfl⟩, hz⟩, hpf, hz0, rfl, rfl⟩ |
    ⟨ps₀, M₀, M₁, log₁, y, psB, MB, psf, ⟨rfl, ⟨rfl, rfl⟩, hz⟩, hpf, ⟨rfl, hPB⟩, hperm, hpf₃, rfl⟩
  · cases hpf.nil_eq
    rw [hD1] at hz; cases hz
    exact .inl ⟨hz0, rfl, rfl, rfl, rfl⟩
  · rw [hD1] at hz; cases hz
    exact .inr ⟨rfl, y, psB, MB, psf, hPB, hperm, hpf₃, rfl⟩

/-- **`(x = 1) >= y`** (`OpReach.asgPureCmp`), `x` and `y` `int` slots of the frame: its value
is `1 >= y`, the store of `1` to `x` pending or made. The run may lift the store out of the
comparison and fire it before `y` is read: `y`'s value does not depend on it (`FrB.agreeRd`). -/
theorem fixAsgConst (hF : FrB true L m₀' A S m₀) (hstk : Internal stk) (hc : NotAsm c) (hIK : IKeep I K)
    (hK : ∀ b, K b → b < m₀'.next) {s : Slot} (hl : look S "x" = some s) (hlay : s.lay = .int 4 true 4)
    (hlo : LayOK L A tI (.int 4 true 4)) {zy : Int} (hy : IntSlot L A S "y" zy) {lx las l1 l₁ l₂ lg : SrcPos}
    (hI : I (.expr (.src (cmpI .ge (asgI "x" (cI 1 l1) lx las) (rdI "y" l₁ l₂) lg)) c k A stk m₀, log))
    (h : ∀ ps w' fp M', Wrap.PendIn [] ps w' →
      ((ps = [asgPend s.b 4 1] ∧ M' = m₀) ∨ (ps = [] ∧ M' = storeMem m₀ s.b 4 1)) →
      I (.expr (w'.plug (.val (.int (if zy ≤ 1 then 1 else 0)) fp)) c k A stk M', log) →
      Reach (openLTS L E) I W Q (.expr (w'.plug (.val (.int (if zy ≤ 1 then 1 else 0)) fp)) c k A stk M', log)) :
    Reach (openLTS L E) I W Q (.expr (.src (cmpI .ge (asgI "x" (cI 1 l1) lx las) (rdI "y" l₁ l₂) lg)) c k A stk m₀,
      log) := by
  obtain ⟨t, hly, hlayy, hvy, hloy⟩ := hy
  have hxy : s.x ≠ "y" := by rw [(lookL_mem hl).2]; decide
  have hl' : look S s.x = some s := by rw [(lookL_mem hl).2]; exact hl
  have hlv := hF.asgVar hl hlay hlo (l := lx)
  have hOp := OpReach.asgPureCmp (E := E) (I := I) (W := W) (Q := Q) (log₀ := log) (z := 1) (y := zy)
    (ty := tI) (cat := .rvalue) (loc := las) (tyc := tI) (catc := .rvalue) (lc := lg) (o := .ge) (fe := false)
    hIK (lhs := lvI "x" lx) (R := cI 1 l1) (B := rdI "y" l₁ l₂) (kc := .signed 32) rfl (hF.notK hK hl) hlv rfl (hF.pureVal hly hlayy hvy hloy)
    (hF.avoidRd hl' hly hxy) (hF.agreeRd hl' hly hxy)
  refine hOp [] c k stk m₀ log hc hstk .nil ⟨rfl, rfl⟩ hI ?_
  intro w₁ ps w' hw₁ hP z fp M' log' ⟨hlg, hz, hcase⟩ hI'
  subst hlg hz
  have hw₁' : w₁ = [] := by rcases hw₁ with rfl | rfl <;> rfl
  subst hw₁'
  have hr : (if cmpNum .ge 1 zy then (1 : Int) else 0) = if zy ≤ 1 then 1 else 0 := by
    simp [cmpNum]
  rw [hr] at hI' ⊢
  refine h ps w' fp M' hP ?_ hI'
  rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, hpf⟩
  · exact .inl ⟨rfl, rfl⟩
  · exact .inr ⟨rfl, (asgPend_fired (s := true) hpf hlv.cell).1⟩
end

/-! ### The frontend's conversion of a narrower assignment target -/

namespace ConvEx

/-- The expression `s`'s body returns, its last statement, in `ConvProgram.lean`'s unit. -/
def retOf (s : String) : Option Ast.Expr :=
  match (VerifiedCC.Logic.VCG.Examples.ConvEx.program.functions.toList.find? (·.symbol == s)).bind (·.body) with
  | some b => match b.body with
    | .block _ ss => match ss.back? with
      | some (.ret (some e)) => some e
      | _ => none
    | _ => none
  | none => none

/-- **`int x; (x = f()) >= 0`**: the assignment's right operand is the call itself, the shape
`OpReach.asgCallCmp` covers (`acE`). -/
theorem same_type : ∃ lhs f es fty gen tyg catg lg ty cat loc kc B fe tyc catc lc,
    retOf "h" = some (acE lhs f es fty gen tyg catg lg ty cat loc .ge kc B fe tyc catc lc) :=
  ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩

/-- **`char c; (c = f()) >= 0`, `f` returning `int`**: the frontend converts the call's value to
`char` (a `conv` node between the assignment and the call, C17 6.5.16.1p2), and promotes the
assignment's value (C17 6.3.1.1p2), so the comparison is not of the shape `acE`. -/
theorem conv_inserted : ∃ kc lhs f es fty gen tyg catg lg B fe tyc catc lc t₁ c₁ l₁ t₂ c₂ l₂ t₃ c₃ l₃,
    retOf "g" = some (.mk (.cmp .ge kc (.mk (.conv .intPromotion (.mk (.assign lhs
      (.mk (.conv .assign (callGE f es fty gen tyg catg lg) false false []) t₁ c₁ l₁)) t₂ c₂ l₂) false false [])
      t₃ c₃ l₃) B fe) tyc catc lc) :=
  ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩

theorem conv_excluded : ∀ lhs f es fty gen tyg catg lg ty cat loc kc B fe tyc catc lc,
    retOf "g" ≠ some (acE lhs f es fty gen tyg catg lg ty cat loc .ge kc B fe tyc catc lc) := by
  intro lhs f es fty gen tyg catg lg ty cat loc kc B fe tyc catc lc h
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h'⟩ := conv_inserted
  rw [h'] at h
  simp [acE, asgGE] at h

end ConvEx

end VerifiedCC.Logic.VCG.Examples.CallEx
