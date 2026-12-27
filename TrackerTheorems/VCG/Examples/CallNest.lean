/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.VCG.CallNest
import TrackerTheorems.VCG.Examples.CallFacts

/-!
# A call inside a condition, over the frame (`reach_nestG`, `reach_vcg_andG`/`orG`)

The shapes of nauty.c's conditions with an indirect call through a function-pointer field of
a static structure (`(*dispatch.cheapautom)(..)`), here `(*tbl.f)(a)` of the call example
(`decTbl`, `TblAt`, `pv_tblF`), of any callee with an open specification that keeps the
caller's memory (`KeepsOn m M [] []`) and returns an integer:

* `fix643`: `nl >= lev && !(*tbl.f)(a)` (nauty.c:643), the call's facts asked only when it is
  made, the exact frame and `KeepsOn` passed on; `fix643_skip`: the skip with no call facts;
* `fix823`: `!(*tbl.f)(a)` alone (nauty.c:823);
* `fix938`: `gf >= nl || (*tbl.f)(a)` (nauty.c:938), likewise; `fix938_skip`;
* `fixSib`: `(*tbl.f)(a) >= y`, a sibling read after the call returns;
* `fixShort`: `c && 1 / 0` at `c = 0`: the right operand, undefined if evaluated, is not;
* `fixRefine`: naugraph.c:206's `*numcells < n && (D1 || D2 || D3)`, the operands `D1`,
  `D2`, `D3` any `OpReach` (pending stores allowed), each asked only where it runs;
* `fixFire2`: two pending stores over a value fired (`reach_firePends`), in either order, to the
  memory with both stores' bytes, the trace unchanged (`fired_two`).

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
  {c : ExprCont} {k : Cont} {stk : List Frame} {log : List Event} {z₁ z₂ : Int}

/-- **nauty.c:643**: `nl >= lev && !(*tbl.f)(a)` is `0` when `nl < lev`, without the call, at
`m₀` and its frame; otherwise the call is made, the condition is `1` exactly when it returns
`0`, and the memory is the callee's, kept from `m₀` (`KeepsOn`), with the frame over it. The
call's facts (`hD`), its specification (`hS`), the protected-block bound (`hK`) and the
callee's precondition (`hpre`) are asked only when the call is made (`lev ≤ nl`). -/
theorem fix643 (hF : FrB true L m₀' A S m₀) (hD : z₂ ≤ z₁ → Disp L A m₀' m₀ S btbl bg za u sym d b la la')
    (hS : z₂ ≤ z₁ → OpenSpec L E I W u d b Pre (KPost R))
    (hstk : Internal stk) (hc : NotAsm c) (hIK : IKeep I K) (hK : z₂ ≤ z₁ → ∀ b, K b → b < m₀'.next)
    (hpre : z₂ ≤ z₁ → Pre log [.int za] m₀) (h₁ : IntSlot L A S "nl" z₁) (h₂ : IntSlot L A S "lev" z₂)
    {l₁ l₂ l₃ l₄ lg ln l : SrcPos}
    (hI : I (.expr (.src (andI (cmpI .ge (rdI "nl" l₁ l₂) (rdI "lev" l₃ l₄) lg)
      (notI (dispCall sb ls la la' lc) ln) l)) c k A stk m₀, log))
    (h : ∀ r fp M' log',
      ((z₁ < z₂ ∧ r = 0 ∧ M' = m₀ ∧ log' = log ∧ FrB true L m₀' A S M') ∨
        (z₂ ≤ z₁ ∧ ∃ (y : Int) (cs : List PlaceCon), R log [.int za] m₀ (.int y) log' M' ∧ KeepsOn m₀ M' [] cs ∧
          FrB true L (overlay m₀' M' [] cs) A (forget S []) M' ∧ r = if y = 0 then 1 else 0)) →
      I (.expr (.val (.int r) fp) c k A stk M', log') → Reach (openLTS L E) I W Q (.expr (.val (.int r) fp) c k A stk M', log')) :
    Reach (openLTS L E) I W Q (.expr (.src (andI (cmpI .ge (rdI "nl" l₁ l₂) (rdI "lev" l₃ l₄) lg)
      (notI (dispCall sb ls la la' lc) ln) l)) c k A stk m₀, log) := by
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
    (fun z M lgg hPA hz0 => by
      obtain ⟨-, -, ⟨hM, hl⟩, hz⟩ := hPA
      rw [hM, hv] at hz
      have hle : z₂ ≤ z₁ := by
        by_cases hle : z₂ ≤ z₁
        · exact hle
        · simp [cmpNum, hle] at hz; exact (hz0 hz.symm).elim
      rw [hM, hl]
      exact ((hD hle).notOp (hS hle) hIK (hK hle) (hpre hle)).mono fun y ps M' log' ⟨hps, hw⟩ => ⟨hps, rfl, hw⟩)
    (fun _ _ _ _ _ _ h => by
      obtain ⟨hps, -, w, cs, -, -, hF', -⟩ := h
      exact ⟨hps, _, _, hF'⟩)
  refine hAND [] c k stk m₀ log hc hstk .nil ⟨⟨_, _, hF⟩, rfl, rfl⟩ hI ?_
  intro w₁ ps w' hw₁ hP z fp M' log' hPz hI'
  obtain ⟨rfl, -, hcase⟩ := hPz
  have hw' : w' = [] := by rcases hw₁ with rfl | rfl <;> simpa using hP.nil_eq rfl
  subst hw'
  refine h z fp M' log' ?_ hI'
  rcases hcase with ⟨⟨-, -, ⟨hM, hl⟩, hz⟩, rfl⟩ | ⟨z', M₁, log₁, y, ⟨-, -, ⟨hM, hl⟩, hz⟩, hz0, hPB, rfl⟩
  · rw [hM, hv] at hz
    refine .inl ⟨?_, rfl, hM, hl, hM ▸ hF⟩
    by_cases hle : z₂ ≤ z₁
    · simp [cmpNum, hle] at hz
    · omega
  · rw [hM, hv] at hz
    subst hM hl
    obtain ⟨-, -, w, cs, ⟨-, -, hR⟩, hC, hF', hnv⟩ := hPB
    cases hnv with
    | logNot hnv =>
      cases hnv
      refine .inr ⟨?_, _, cs, hR, hC, hF', ?_⟩
      · by_cases hle : z₂ ≤ z₁
        · exact hle
        · simp [cmpNum, hle] at hz; exact (hz0 hz.symm).elim
      · split <;> simp_all

/-- **nauty.c:643's skip with no call facts**: at `nl < lev` the condition is `0` at `m₀`, with
no dispatch, `CallOK`, callee specification, protected-block bound or callee precondition (the
call's argument may violate it). -/
theorem fix643_skip (hF : FrB true L m₀' A S m₀)
    (hstk : Internal stk) (hc : NotAsm c) (hIK : IKeep I K)
    (h₁ : IntSlot L A S "nl" z₁) (h₂ : IntSlot L A S "lev" z₂) (hlt : z₁ < z₂)
    {l₁ l₂ l₃ l₄ lg ln l : SrcPos}
    (hI : I (.expr (.src (andI (cmpI .ge (rdI "nl" l₁ l₂) (rdI "lev" l₃ l₄) lg)
      (notI (dispCall sb ls la la' lc) ln) l)) c k A stk m₀, log))
    (h : ∀ fp, I (.expr (.val (.int 0) fp) c k A stk m₀, log) →
      Reach (openLTS L E) I W Q (.expr (.val (.int 0) fp) c k A stk m₀, log)) :
    Reach (openLTS L E) I W Q (.expr (.src (andI (cmpI .ge (rdI "nl" l₁ l₂) (rdI "lev" l₃ l₄) lg)
      (notI (dispCall sb ls la la' lc) ln) l)) c k A stk m₀, log) :=
  fix643 (btbl := 0) (bg := 0) (za := 0) (sym := "") (u := 0) (d := default) (b := default)
    (Pre := fun _ _ _ => True) (R := fun _ _ _ _ _ _ => True) hF (fun hle => absurd hlt (by omega))
    (fun hle => absurd hlt (by omega)) hstk hc hIK (fun hle => absurd hlt (by omega))
    (fun hle => absurd hlt (by omega)) h₁ h₂ hI fun r fp M' log' hr hI' => by
      rcases hr with ⟨-, rfl, rfl, rfl, -⟩ | ⟨hle, -⟩
      · exact h fp hI'
      · exact absurd hlt (by omega)
end

/-! ### nauty.c:823, nauty.c:938, a sibling after the call, short circuit, refine -/

section
variable {L : Linked} {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop}
  {u : Nat} {sym : String} {d : FunctionDecl} {b : FunctionBody} {A : Act} {m₀' m₀ : Mem} {S : List Scope}
  {btbl bg : BlockId} {za : Int} {sb : Bool} {ls : List SrcPos} {la la' lc : SrcPos}
  {Pre : List Event → List Val → Mem → Prop} {R : List Event → List Val → Mem → Val → List Event → Mem → Prop}
  {c : ExprCont} {k : Cont} {stk : List Frame} {log : List Event} {z₁ z₂ : Int}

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

/-- **nauty.c:938**: `gf >= nl || (*tbl.f)(a)` is `1` when `nl ≤ gf`, without the call, at
`m₀` and its frame; otherwise the call is made, the condition is its result's truth, and the
memory is the callee's, kept from `m₀` (`KeepsOn`), with the frame over it. The call's facts
(`hD`), its specification (`hS`), the protected-block bound (`hK`) and the callee's precondition
(`hpre`) are asked only when the call is made (`gf < nl`). -/
theorem fix938 (hF : FrB true L m₀' A S m₀) (hD : z₁ < z₂ → Disp L A m₀' m₀ S btbl bg za u sym d b la la')
    (hS : z₁ < z₂ → OpenSpec L E I W u d b Pre (KPost R))
    (hstk : Internal stk) (hc : NotAsm c) (hIK : IKeep I K) (hK : z₁ < z₂ → ∀ b, K b → b < m₀'.next)
    (hpre : z₁ < z₂ → Pre log [.int za] m₀) (h₁ : IntSlot L A S "gf" z₁) (h₂ : IntSlot L A S "nl" z₂)
    {l₁ l₂ l₃ l₄ lg l : SrcPos}
    (hI : I (.expr (.src (orI (cmpI .ge (rdI "gf" l₁ l₂) (rdI "nl" l₃ l₄) lg) (dispCall sb ls la la' lc) l))
      c k A stk m₀, log))
    (h : ∀ r fp M' log',
      ((z₂ ≤ z₁ ∧ r = 1 ∧ M' = m₀ ∧ log' = log ∧ FrB true L m₀' A S M') ∨
        (z₁ < z₂ ∧ ∃ (y : Int) (cs : List PlaceCon), R log [.int za] m₀ (.int y) log' M' ∧ KeepsOn m₀ M' [] cs ∧
          FrB true L (overlay m₀' M' [] cs) A (forget S []) M' ∧ r = if y ≠ 0 then 1 else 0)) →
      I (.expr (.val (.int r) fp) c k A stk M', log') → Reach (openLTS L E) I W Q (.expr (.val (.int r) fp) c k A stk M', log')) :
    Reach (openLTS L E) I W Q (.expr (.src (orI (cmpI .ge (rdI "gf" l₁ l₂) (rdI "nl" l₃ l₄) lg)
      (dispCall sb ls la la' lc) l)) c k A stk m₀, log) := by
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
      obtain ⟨-, -, ⟨hM, hl⟩, hz⟩ := hPA
      rw [hM, hv] at hz
      have hlt : z₁ < z₂ := by
        by_cases hle : z₂ ≤ z₁
        · simp [cmpNum, hle] at hz
        · omega
      rw [hM, hl]
      exact ((hD hlt).callOp (sb := sb) (ls := ls) (lc := lc) (Q := Q) (hS hlt) hIK (hK hlt) (hpre hlt)).mono
        fun y ps M' log' ⟨hps, hw⟩ => ⟨hps, rfl, hw⟩)
    (fun _ _ _ _ _ _ h => by
      obtain ⟨hps, -, cs, -, -, hF'⟩ := h
      exact ⟨hps, _, _, hF'⟩)
  refine hOR [] c k stk m₀ log hc hstk .nil ⟨⟨_, _, hF⟩, rfl, rfl⟩ hI ?_
  intro w₁ ps w' hw₁ hP z fp M' log' hPz hI'
  obtain ⟨hps, -, hcase⟩ := hPz
  cases top_cont hw₁ hps hP
  refine h z fp M' log' ?_ hI'
  rcases hcase with ⟨z', ⟨-, -, ⟨hM, hl⟩, hz⟩, hz0, rfl⟩ | ⟨M₁, log₁, y, ⟨-, -, ⟨hM, hl⟩, hz⟩, hPB, rfl⟩
  · rw [hM, hv] at hz
    refine .inl ⟨?_, rfl, hM, hl, hM ▸ hF⟩
    by_cases hle : z₂ ≤ z₁
    · exact hle
    · simp [cmpNum, hle] at hz; exact (hz0 hz.symm).elim
  · rw [hM, hv] at hz
    subst hM hl
    obtain ⟨-, -, cs, ⟨-, -, hR⟩, hC, hF'⟩ := hPB
    refine .inr ⟨?_, y, cs, hR, hC, hF', rfl⟩
    by_cases hle : z₂ ≤ z₁
    · simp [cmpNum, hle] at hz
    · omega

/-- **nauty.c:938's skip with no call facts**: at `nl ≤ gf` the condition is `1` at `m₀`, with
no dispatch (the `tbl` field may be null), `CallOK`, callee specification, protected-block bound
or callee precondition. -/
theorem fix938_skip (hF : FrB true L m₀' A S m₀)
    (hstk : Internal stk) (hc : NotAsm c) (hIK : IKeep I K)
    (h₁ : IntSlot L A S "gf" z₁) (h₂ : IntSlot L A S "nl" z₂) (hle : z₂ ≤ z₁)
    {l₁ l₂ l₃ l₄ lg l : SrcPos}
    (hI : I (.expr (.src (orI (cmpI .ge (rdI "gf" l₁ l₂) (rdI "nl" l₃ l₄) lg) (dispCall sb ls la la' lc) l))
      c k A stk m₀, log))
    (h : ∀ fp, I (.expr (.val (.int 1) fp) c k A stk m₀, log) →
      Reach (openLTS L E) I W Q (.expr (.val (.int 1) fp) c k A stk m₀, log)) :
    Reach (openLTS L E) I W Q (.expr (.src (orI (cmpI .ge (rdI "gf" l₁ l₂) (rdI "nl" l₃ l₄) lg)
      (dispCall sb ls la la' lc) l)) c k A stk m₀, log) :=
  fix938 (btbl := 0) (bg := 0) (za := 0) (sym := "") (u := 0) (d := default) (b := default)
    (Pre := fun _ _ _ => True) (R := fun _ _ _ _ _ _ => True) hF (fun hlt => absurd hle (by omega))
    (fun hlt => absurd hle (by omega)) hstk hc hIK (fun hlt => absurd hle (by omega))
    (fun hlt => absurd hle (by omega)) h₁ h₂ hI fun r fp M' log' hr hI' => by
      rcases hr with ⟨-, rfl, rfl, rfl, -⟩ | ⟨hlt, -⟩
      · exact h fp hI'
      · exact absurd hle (by omega)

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

/-! ### Two pending stores fired (`reach_firePends`) -/

section
variable {L : Linked} {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop} {A : Act}
  {c : ExprCont} {k : Cont} {stk : List Frame} {log : List Event}

/-- The memory after the store `st` into `blk`, `st`'s block. -/
abbrev fireMem (M : Mem) (st : PendStore) (blk : Block) : Mem :=
  M.update st.blk (Mem.setBytes blk st.off st.bytes)

/-- Two stores into different blocks fired in either order give the one memory: each store's
bytes in its block, every other block as it was. -/
theorem fired_two {st₁ st₂ : PendStore} {M M₁ : Mem} {blk₁ blk₂ : Block} (hne : st₁.blk ≠ st₂.blk)
    (hb₁ : M.blocks st₁.blk = some blk₁) (hb₂ : M.blocks st₂.blk = some blk₂)
    (h : PendsFired [st₁, st₂] M M₁) : M₁ = fireMem (fireMem M st₁ blk₁) st₂ blk₂ := by
  have hup : ∀ {M : Mem} {b b' : BlockId} {x : Block}, b' ≠ b → (M.update b x).blocks b' = M.blocks b' :=
    fun h => by simp [Mem.update, h]
  cases h with
  | fire i st hi hb _ h =>
    match i, hi with
    | 0, hi =>
      cases hi; rw [hb₁] at hb; cases hb
      cases h with
      | fire j st' hj hb' _ h' =>
        match j, hj with
        | 0, hj =>
          cases hj; rw [hup (Ne.symm hne), hb₂] at hb'; cases hb'
          exact (PendsFired.nil_eq h')
    | 1, hi =>
      cases hi; rw [hb₂] at hb; cases hb
      cases h with
      | fire j st' hj hb' _ h' =>
        match j, hj with
        | 0, hj =>
          cases hj; rw [hup hne, hb₁] at hb'; cases hb'
          rw [PendsFired.nil_eq h']
          exact update_comm (Ne.symm hne)

/-- **Two pending stores fired**: the value of a condition with two stores pending over it (a
store lifted out of each operand, `Wrap.PendIn`) goes on at the memory with both stores' bytes
and the same trace, whichever store fires first. -/
theorem fixFire2 (hIK : IKeep I K) (hc : NotAsm c) {st₁ st₂ : PendStore} {M : Mem} {blk₁ blk₂ : Block}
    (hne : st₁.blk ≠ st₂.blk) (hb₁ : M.blocks st₁.blk = some blk₁) (ha₁ : blk₁.alive)
    (hb₂ : M.blocks st₂.blk = some blk₂) (ha₂ : blk₂.alive) (hK₁ : ¬ K st₁.blk) (hK₂ : ¬ K st₂.blk)
    {v : Val} {fp : Footprint}
    (hI : I (.expr (Wrap.plug [.pend st₁, .pend st₂] (.val v fp)) c k A stk M, log))
    (h : I (.expr (.val v fp) c k A stk (fireMem (fireMem M st₁ blk₁) st₂ blk₂), log) →
      Reach (openLTS L E) I W Q (.expr (.val v fp) c k A stk (fireMem (fireMem M st₁ blk₁) st₂ blk₂), log)) :
    Reach (openLTS L E) I W Q (.expr (Wrap.plug [.pend st₁, .pend st₂] (.val v fp)) c k A stk M, log) := by
  refine reach_firePends hIK (ps := [st₁, st₂]) ?_ ?_ hc (fun M₁ hpf hI' => ?_) (.pend st₁ (.pend st₂ (.nil []))) hI
  · intro st hst; simp at hst
    rcases hst with rfl | rfl
    · exact ⟨_, hb₁, ha₁⟩
    · exact ⟨_, hb₂, ha₂⟩
  · intro st hst; simp at hst
    rcases hst with rfl | rfl
    · exact hK₁
    · exact hK₂
  · rw [fired_two hne hb₁ hb₂ hpf] at hI' ⊢
    exact h hI'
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
as `reach_andG`/`reach_orG` say. The operands are any `OpReach` whose results' pending stores
are live and unprotected (`hl1`-`hl3`), each asked only where it runs (C17 6.5.13p4,
6.5.14p4): `D1` at `m₀` and `log` once `*numcells < n`; `D2` once `D1` gave `0` and its stores
fired; `D3` once `D1 || D2` gave `0` and its stores fired. -/
theorem fixRefine (hT : L.target = Target.x86_64_linux) (hF : FrB true L m₀' A S m₀) (hstk : Internal stk)
    (hc : NotAsm c) (hIK : IKeep I K)
    {bc : BlockId} {off len : Nat} {fc : Nat → Int} {zn : Int}
    (hp : ∃ s, look S "numcells" = some s ∧ s.lay = .ptr ∧ s.v = .ptr (.blk bc off .whole) ∧ LayOK L A tPI .ptr)
    (hA : IntsAt m₀ bc off 4 true len fc) (hlen : 0 < len) (hn : IntSlot L A S "n" zn)
    {D1 D2 D3 : Ast.Expr} {P1 : Int → List PendStore → Mem → List Event → Prop}
    {P2 P3 : Mem → List Event → Int → List PendStore → Mem → List Event → Prop}
    (hD1 : fc 0 < zn → OpReach L E I W Q A D1 (fun M lg' => M = m₀ ∧ lg' = log) P1)
    (hD2 : ∀ ps M lg M₁, fc 0 < zn → P1 0 ps M lg → PendsFired ps M M₁ →
      OpReach L E I W Q A D2 (fun M' lg' => M' = M₁ ∧ lg' = lg) (P2 M₁ lg))
    (hD3 : ∀ ps M lg M₁, fc 0 < zn → OrP P1 P2 0 ps M lg → PendsFired ps M M₁ →
      OpReach L E I W Q A D3 (fun M' lg' => M' = M₁ ∧ lg' = lg) (P3 M₁ lg))
    (hl1 : ∀ z ps M lg', P1 z ps M lg' → PendsLive ps M ∧ PendsOut K ps)
    (hl2 : ∀ M₁ lg z ps M lg', P2 M₁ lg z ps M lg' → PendsLive ps M ∧ PendsOut K ps)
    (hl3 : ∀ M₁ lg z ps M lg', P3 M₁ lg z ps M lg' → PendsLive ps M ∧ PendsOut K ps)
    {sb : Bool} {l₁ l₂ l₃ l₄ l₅ l₆ lt lo lo' l : SrcPos}
    (hI : I (.expr (.src (andI (cmpI .lt (starI (rdP "numcells" l₁ l₂) sb l₃ l₄) (rdI "n" l₅ l₆) lt)
      (orI (orI D1 D2 lo) D3 lo') l)) c k A stk m₀, log))
    (h : ∀ r ps w' fp M' log', Wrap.PendIn [] ps w' →
      ((¬ fc 0 < zn ∧ r = 0 ∧ ps = [] ∧ M' = m₀ ∧ log' = log) ∨
        (fc 0 < zn ∧ ∃ y psB MB psf, OrP (OrP P1 P2) P3 y psB MB log' ∧ psB.Perm (psf ++ ps) ∧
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
  have h12 : fc 0 < zn → OpReach L E I W Q A (orI D1 D2 lo) (fun M lg' => M = m₀ ∧ lg' = log) (OrP P1 P2) :=
    fun hlt => reach_orG hIK (hD1 hlt) hl1 (fun ps M lg M₂ hP hpf => hD2 ps M lg M₂ hlt hP hpf) hl2
  have h123 : fc 0 < zn → OpReach L E I W Q A (orI (orI D1 D2 lo) D3 lo') (fun M lg' => M = m₀ ∧ lg' = log)
      (OrP (OrP P1 P2) P3) :=
    fun hlt => reach_orG hIK (h12 hlt) (OrP.live hl2) (fun ps M lg M₂ hP hpf => hD3 ps M lg M₂ hlt hP hpf) hl3
  have hAND := reach_andG (ty := tI) (cat := .rvalue) (l := l) (PB := fun _ _ => OrP (OrP P1 P2) P3)
    hIK hPA (fun _ _ _ _ h => by rw [h.1]; exact ⟨by simp [PendsLive], by simp [PendsOut]⟩)
    (fun z ps M lg M₁ hP hpf hz0 => by
      obtain ⟨hps, ⟨hM, hlg⟩, hz⟩ := hP
      subst hps
      rw [hpf.nil_eq, hM, hlg]
      rw [hM, hv] at hz
      have hlt : fc 0 < zn := by
        by_cases hlt : fc 0 < zn
        · exact hlt
        · simp [cmpNum, hlt] at hz; exact (hz0 hz.symm).elim
      exact h123 hlt) (fun _ _ => OrP.live hl3)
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

end VerifiedCC.Logic.VCG.Examples.CallEx
