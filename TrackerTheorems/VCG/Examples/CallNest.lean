/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.VCG.CallNest
import TrackerTheorems.VCG.CallAsgCmp
import TrackerTheorems.VCG.CallComma
import TrackerTheorems.VCG.HeapOp
import TrackerTheorems.VCG.Examples.ConvProgram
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
  memory with both stores' bytes, the trace unchanged (`fired_two`);
* `Disp.asgCmpOp`: naugraph.c:206's `D2`/`D3` shape, `(split1 = (*tbl.f)(a)) >= 0`
  (`OpReach.asgCallCmp`), every premise from the frame, the table and the callee's
  postcondition; `Disp.asgCmp_fr`: the store it leaves pending is into a slot (`PendsFr`), so live
  and unprotected (`fixRefine`'s `hl2`/`hl3` for it);
* `fixD2`: `D1 || (split1 = (*tbl.f)(a)) >= 0`, `D1` pure (`reach_vcg_orP`);
* `fix206G`: naugraph.c:206-208 in full, `*numcells < n && (D1 || D2 || D3)`, `D2`
  `(split1 = f₂(es₂)) >= 0` and `D3` `(split1 = f₃(es₃)) >= 0` for any designators,
  arguments and function type, two calls (`OpReach.orChain`, `DispG.asgCmpOp`): each call's
  facts taken at the entry and moved to the memory where it runs, from the frame and `D2`'s
  callee's postcondition (`CallOK.transport`, `AgreeBelow`), the callee's precondition's memory part
  asked at those memories; `D1` nauty's
  `(split1 = hint, B1)`, any operand whose memories `P₁` keep the frame. Its instances:
  `fix206`, the calls through `tbl` (`(*tbl.f)(split1)`, `(*tbl.f)(-1)`), and `fix206Next`, the
  frontend's tree of the site (`naugraph` in `TrackerTheorems/NautyCanonIO/Program.lean`, checked
  by `refineCond_eq` in `Examples/Check206.lean`), `nextelement(active,M,split1)` and
  `nextelement(active,M,-1)`, their arguments from the slots `active`, `M` and `split1` and the
  constant `-1` (`argVals_next`), both with `B1` pure after the store (`d1Pure206`,
  `OpReach.asgComma`); `fix206NextH`, `fix206Next` with `B1` reading through heap pointer cells
  (`OpReach.asgCommaH`), so `active` may hold an ambiguous pointer whose class has no choice yet
  (`passable_amb_below`; `Examples/Heap206.lean` gives its heap premises from conditions on the
  memory after `split1 = hint`, and its passability premise and its `hPM₁`/`hPM₃` for a
  precondition of nauty's `nextelement` shape at a concrete memory);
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
def AsgP (R : List Event → List Val → Mem → Val → List Event → Mem → Prop) (log₀ : List Event)
    (vs : List Val) (m₀ : Mem) (bx : Nat) : Int → List PendStore → Mem → List Event → Prop := fun r ps M' log' =>
  ∃ Mr z, KPost R log₀ vs m₀ (.int z) log' Mr ∧ MemOK Mr ∧ r = (if cmpNum .ge z 0 then 1 else 0) ∧
    ((ps = [asgPend bx 4 z] ∧ M' = Mr) ∨ (ps = [] ∧ PendsFired [asgPend bx 4 z] Mr M'))

/-- **`(split1 = (*tbl.f)(a)) >= 0` is an operand**, every premise of `OpReach.asgCallCmp` from
the frame, the table and the callee's postcondition: `split1` an `int` slot. -/
theorem Disp.asgCmpOp (hD : Disp L A m₀' m₀ S btbl bg za u sym d b la la') (hS : OpenSpec L E I W u d b Pre (KPost R))
    (hIK : IKeep I K) (hK : ∀ b, K b → b < m₀'.next) {log₀ : List Event} (hpre : Pre log₀ [.int za] m₀)
    {s : Slot} (hl : look S "split1" = some s) (hlay : s.lay = .int 4 true 4) (hlo : LayOK L A tI (.int 4 true 4))
    {lv las l0 lg : SrcPos} :
    OpReach L E I W Q A (cmpI .ge (asgI "split1" (dispCall sb ls la la' lc) lv las) (cI 0 l0) lg)
      (fun M log => M = m₀ ∧ log = log₀) (AsgP R log₀ [.int za] m₀ s.b) := by
  have hF := hD.frame
  have hlt : s.b < m₀.next := hF.base.slot_lt (lookL_mem hl).1
  have hlv := hF.asgVar hl hlay hlo (l := lv)
  exact OpReach.asgCallCmp (y := 0) hIK rfl hS hD.call
    (fun b hb => Nat.lt_of_lt_of_le (hK b hb) hF.base.chain.next_le) (hF.notK hK hl) hpre
    (fun w _ _ hpo _ => hpo.2.1) (FnG.src_deref (pv_tblF hD.target hD.unit hD.comps hD.resolve hD.tbl ls))
    (by simp only [argVals, argVal_of_pureVal (hD.a.pv hF la la')]) hlv
    (fun w log' M hpo _ => hlv.of_blocks (hpo.1.old _ hlt (by simp))) rfl
    (loadsAvoid_of (allSub_const (la_other fun _ _ _ _ _ _ _ h => by cases h)))
    (fun _ _ _ _ _ => ⟨allSub_const ⟨rfl, rfl, rfl⟩, allSub_const ⟨rfl, rfl, rfl⟩⟩)

/-- **The store it leaves pending is into the frame's slots** (`PendsFr`), so it is live and
unprotected (`PendsFr.live`): `fixRefine`'s `hl2`/`hl3` for this operand, from the frame. -/
theorem Disp.asgCmp_fr (hD : Disp L A m₀' m₀ S btbl bg za u sym d b la la') (hK : ∀ b, K b → b < m₀'.next)
    {log₀ : List Event} {s : Slot} (hl : look S "split1" = some s) (hlay : s.lay = .int 4 true 4)
    (hlo : LayOK L A tI (.int 4 true 4)) :
    ∀ r ps M' log', AsgP R log₀ [.int za] m₀ s.b r ps M' log' → PendsFr L A K ps M' := by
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
        (z₁ = 0 ∧ ∃ y psB MB psf, AsgP R log [.int za] m₀ s.b y psB MB log' ∧ psB.Perm (psf ++ ps) ∧
          PendsFired psf MB M' ∧ r = if y ≠ 0 then 1 else 0)) →
      I (.expr (w'.plug (.val (.int r) fp)) c k A stk M', log') →
      Reach (openLTS L E) I W Q (.expr (w'.plug (.val (.int r) fp)) c k A stk M', log')) :
    Reach (openLTS L E) I W Q (.expr (.src (orI D1 (cmpI .ge (asgI "split1" (dispCall sb ls la la' lc) lv las)
      (cI 0 l0) lg) lo)) c k A stk m₀, log) := by
  have hPA := OpReach.pure (L := L) (E := E) (I := I) (W := W) (Q := Q) (a := A)
    (Pre := fun M log' => M = m₀ ∧ log' = log) hIK (A := D1) fun M _ h => by rw [h.1, hD1]; rfl
  have hOR := reach_vcg_orP (ty := tI) (cat := .rvalue) (l := lo)
    (B := cmpI .ge (asgI "split1" (dispCall sb ls la la' lc) lv las) (cI 0 l0) lg)
    (PB := fun M₁ lg => fun y psB MB log' => M₁ = m₀ ∧ AsgP R lg [.int za] m₀ s.b y psB MB log') hIK hPA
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

/-! ### naugraph.c:206 in full: two calls in the `||` chain (`OpReach.orChain`) -/

/-- Every block below `m₀'.next` (the frame's entry memory) is in `M` as in `m₀`. -/
def AgreeBelow (m₀' m₀ M : Mem) : Prop := ∀ b, b < m₀'.next → M.blocks b = m₀.blocks b

theorem AgreeBelow.trans {m₀' m₀ m₁ M : Mem} (h₁ : AgreeBelow m₀' m₀ m₁) (h : AgreeBelow m₀' m₁ M) :
    AgreeBelow m₀' m₀ M := fun b hb => (h b hb).trans (h₁ b hb)

/-- Integer values and pointers into blocks below `m₀'.next` stay passable while those blocks
are kept. -/
theorem passable_below {m₀' m₀ : Mem} {vs : List Val}
    (hvs : ∀ v ∈ vs, (∃ z : Int, v = .int z) ∨ ∃ b o s, v = .ptr (.blk b o s) ∧ b < m₀'.next)
    (h₀ : ∀ v ∈ vs, Passable m₀ v) : ∀ M, AgreeBelow m₀' m₀ M → ∀ v ∈ vs, Passable M v := by
  intro M hM v hv
  rcases hvs v hv with ⟨z, rfl⟩ | ⟨b, o, s, rfl, hb⟩
  · simpa [Passable] using h₀ _ hv
  · have := h₀ _ hv
    simp only [Passable, Mem.norm, Mem.LivePtr, Mem.isAlive] at this ⊢
    rwa [hM b hb]

/-- **The facts of a call `f(es)`** at `m₀`, `es` of values `vs`: the designator `f` evaluating
to the callee's block `bg` (`FnG`), the frame, and the call's checks. -/
structure DispG (L : Linked) (A : Act) (m₀' m₀ : Mem) (S : List Scope) (f : Ast.Expr) (bg : BlockId)
    (es : Array Ast.Expr) (vs : List Val) (fty : FunType) (u : Nat) (sym : String) (d : FunctionDecl)
    (b : FunctionBody) : Prop where
  fn : FnG ⟨L, A⟩ m₀ bg f (.src f)
  frame : FrB true L m₀' A S m₀
  argv : argVals ⟨L, A⟩ m₀ es.toList = some vs
  call : CallOK L A u sym d b fty bg es vs m₀

section
variable {L : Linked} {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop}
  {u : Nat} {sym : String} {d : FunctionDecl} {b : FunctionBody} {A : Act} {m₀' m₀ : Mem} {S : List Scope}
  {bg : BlockId} {f : Ast.Expr} {es : Array Ast.Expr} {vs : List Val} {fty : FunType}
  {Pre : List Event → List Val → Mem → Prop} {R : List Event → List Val → Mem → Val → List Event → Mem → Prop}

/-- **`(split1 = f(es)) >= 0` is an operand** (`OpReach.asgCallCmp`), any designator, arguments
and function type, every other premise from the frame and the callee's postcondition. -/
theorem DispG.asgCmpOp (hD : DispG L A m₀' m₀ S f bg es vs fty u sym d b)
    (hS : OpenSpec L E I W u d b Pre (KPost R)) (hIK : IKeep I K) (hK : ∀ b, K b → b < m₀'.next)
    {log₀ : List Event} (hpre : Pre log₀ vs m₀)
    {s : Slot} (hl : look S "split1" = some s) (hlay : s.lay = .int 4 true 4) (hlo : LayOK L A tI (.int 4 true 4))
    {gen : Bool} {lc lv las l0 lg : SrcPos} :
    OpReach L E I W Q A (cmpI .ge (asgI "split1" (callGE f es fty gen tI .rvalue lc) lv las) (cI 0 l0) lg)
      (fun M log => M = m₀ ∧ log = log₀) (AsgP R log₀ vs m₀ s.b) := by
  have hF := hD.frame
  have hlt : s.b < m₀.next := hF.base.slot_lt (lookL_mem hl).1
  have hlv := hF.asgVar hl hlay hlo (l := lv)
  exact OpReach.asgCallCmp (y := 0) hIK rfl hS hD.call
    (fun b hb => Nat.lt_of_lt_of_le (hK b hb) hF.base.chain.next_le) (hF.notK hK hl) hpre
    (fun w _ _ hpo _ => hpo.2.1) hD.fn hD.argv hlv
    (fun w log' M hpo _ => hlv.of_blocks (hpo.1.old _ hlt (by simp))) rfl
    (loadsAvoid_of (allSub_const (la_other fun _ _ _ _ _ _ _ h => by cases h)))
    (fun _ _ _ _ _ => ⟨allSub_const ⟨rfl, rfl, rfl⟩, allSub_const ⟨rfl, rfl, rfl⟩⟩)

/-- The store `AsgP` leaves pending is into the frame's slots (`Disp.asgCmp_fr`, from the frame
alone). -/
theorem AsgP.fr (hF : FrB true L m₀' A S m₀) (hK : ∀ b, K b → b < m₀'.next) {log₀ : List Event}
    {s : Slot} (hl : look S "split1" = some s) (hlay : s.lay = .int 4 true 4)
    (hlo : LayOK L A tI (.int 4 true 4)) :
    ∀ r ps M' log', AsgP R log₀ vs m₀ s.b r ps M' log' → PendsFr L A K ps M' := by
  rintro r ps M' log' ⟨Mr, z, hpo, hok, -, h⟩
  obtain ⟨m₁, hn, -, hF'⟩ := hF.overwrite_keep hpo.1 (by simp) hok
  have hK' : ∀ b, K b → b < m₁.next := by rw [hn]; exact hK
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, hpf⟩
  · exact hF'.pendsFr hK' hl 4 z
  · obtain ⟨rfl, -⟩ := asgPend_fired (s := true) hpf (hF'.asgVar hl hlay hlo (l := default)).cell
    exact PendsFr.nil (hF'.store hl hlay z) hK'

/-- **The memory once `AsgP`'s store is made**: the store of the call's value `z` into the
return memory. -/
theorem AsgP.fired (hF : FrB true L m₀' A S m₀) {log₀ : List Event}
    {s : Slot} (hl : look S "split1" = some s) (hlay : s.lay = .int 4 true 4)
    (hlo : LayOK L A tI (.int 4 true 4)) {r : Int} {ps : List PendStore} {M' M₁ : Mem} {log' : List Event}
    (h : AsgP R log₀ vs m₀ s.b r ps M' log') (hpf : PendsFired ps M' M₁) :
    ∃ Mr z, KPost R log₀ vs m₀ (.int z) log' Mr ∧ MemOK Mr ∧ r = (if cmpNum .ge z 0 then 1 else 0) ∧
      M₁ = storeMem Mr s.b 4 z := by
  obtain ⟨Mr, z, hpo, hok, hr, h⟩ := h
  obtain ⟨m₁, -, -, hF'⟩ := hF.overwrite_keep hpo.1 (by simp) hok
  have hc := (hF'.asgVar hl hlay hlo (l := default)).cell
  refine ⟨Mr, z, hpo, hok, hr, ?_⟩
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, hpf'⟩
  · exact (asgPend_fired (s := true) hpf hc).1
  · rw [hpf.nil_eq]; exact (asgPend_fired (s := true) hpf' hc).1
end

/-- **The invariants of naugraph.c:206's `D1 || D2 || D3`**, from `m₀` and `log`: `D1` runs at
`m₀` (`0`); `D2` at a memory `M₁` after `D1` (one of `P₁`'s), once `D1` is `0` (`1`); `D3` once
`D2`'s call (arguments `vs₂`) returned `z₂ < 0` from such an `M₁` in `Mr` and its store into
`split1` (block `bx`) is made (`2`); after `D3`'s call (arguments `vs₃`) returned `z₃ < 0`
likewise (`3`). -/
def Inv206 (R : List Event → List Val → Mem → Val → List Event → Mem → Prop) (m₀ : Mem) (P₁ : Mem → Prop)
    (log : List Event) (z₁ : Int) (vs₂ vs₃ : List Val) (bx : Nat) : Nat → Mem → List Event → Prop
  | 0, M, lg => M = m₀ ∧ lg = log
  | 1, M, lg => P₁ M ∧ lg = log ∧ z₁ = 0
  | 2, M, lg => z₁ = 0 ∧ ∃ M₁ Mr z₂, P₁ M₁ ∧ KPost R log vs₂ M₁ (.int z₂) lg Mr ∧ MemOK Mr ∧ z₂ < 0 ∧
      M = storeMem Mr bx 4 z₂
  | 3, M, lg => z₁ = 0 ∧ ∃ M₁ M₂ lg₂ Mr z₂ Mr₃ z₃, P₁ M₁ ∧ KPost R log vs₂ M₁ (.int z₂) lg₂ Mr ∧ MemOK Mr ∧
      z₂ < 0 ∧ M₂ = storeMem Mr bx 4 z₂ ∧ KPost R lg₂ vs₃ M₂ (.int z₃) lg Mr₃ ∧ MemOK Mr₃ ∧ z₃ < 0 ∧
      M = storeMem Mr₃ bx 4 z₃
  | _, _, _ => False

/-- The operands' results: `D1`'s value `z₁` at one of `P₁`'s memories with no store pending,
`D2`'s and `D3`'s `AsgP`. -/
def P206 (R : List Event → List Val → Mem → Val → List Event → Mem → Prop) (P₁ : Mem → Prop) (z₁ : Int)
    (vs₂ vs₃ : List Val) (bx : Nat) : Nat → Mem → List Event → Int → List PendStore → Mem → List Event → Prop
  | 0, _, lg => fun r ps M' lg' => ps = [] ∧ P₁ M' ∧ lg' = lg ∧ r = z₁
  | 1, M, lg => AsgP R lg vs₂ M bx
  | 2, M, lg => AsgP R lg vs₃ M bx
  | _, _, _ => fun _ _ _ _ => False

/-- `D3` runs: `D2`'s callee returned a negative value in a sound memory (after `D1` gave `0`). -/
def Neg206 (R : List Event → List Val → Mem → Val → List Event → Mem → Prop) (log : List Event) (vs₂ : List Val)
    (m₁ : Mem) : Prop :=
  ∃ lg Mr z₂, KPost R log vs₂ m₁ (.int z₂) lg Mr ∧ MemOK Mr ∧ z₂ < 0

/-- naugraph.c:206's condition, `D2` the call `f₂(es₂)` and `D3` `f₃(es₃)`. -/
abbrev cond206 (sbn : Bool) (l₁ l₂ l₃ l₄ l₅ l₆ lt lo lo' l lv₁ las₁ lcm lv las l0 lg lv' las' l0' lg' lc lc' : SrcPos)
    (H B1 f₂ f₃ : Ast.Expr) (es₂ es₃ : Array Ast.Expr) (fty : FunType) (gen : Bool) : Ast.Expr :=
  andI (cmpI .lt (starI (rdP "numcells" l₁ l₂) sbn l₃ l₄) (rdI "n" l₅ l₆) lt)
    (orI (orI (.mk (.comma (asgI "split1" H lv₁ las₁) B1) tI .rvalue lcm)
      (cmpI .ge (asgI "split1" (callGE f₂ es₂ fty gen tI .rvalue lc) lv las) (cI 0 l0) lg) lo)
      (cmpI .ge (asgI "split1" (callGE f₃ es₃ fty gen tI .rvalue lc') lv' las') (cI 0 l0') lg') lo') l

section
variable {L : Linked} {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop}
  {u : Nat} {sym : String} {d : FunctionDecl} {b : FunctionBody} {A : Act} {m₀' m₀ : Mem} {S : List Scope}
  {bg : BlockId} {fty : FunType} {gen : Bool}
  {R : List Event → List Val → Mem → Val → List Event → Mem → Prop} {PA : List Val → Prop} {PM : Mem → Prop}
  {c : ExprCont} {k : Cont} {stk : List Frame} {log : List Event}

/-- **naugraph.c:206-208 in full, any calls**: `*numcells < n && (D1 || D2 || D3)`, `D1`
`(split1 = H, B1)` (nauty's `(split1 = hint, ISELEMENT(active,split1))`), any operand of value
`z₁` with no store pending, in one of the memories `P₁` (`hD1`; `OpReach.asgComma` when `B1` is
pure after the store of `H`'s value `zh`, `OpReach.asgCommaH` when it reads through heap pointer
cells), each over the frame with `split1` holding `wrapInt true 4 zh` and keeping the blocks below the frame's
entry memory (`hP₁`), `D2` `(split1 = f₂(es₂)) >= 0` and `D3`
`(split1 = f₃(es₃)) >= 0`, both calls of the one callee (block `bg`, open specification `hS`; these
asked only when `D2` runs),
any designators, arguments and function type. The callee's precondition is an argument part
`PA` and a memory part `PM`, asked at the memories where the calls run: `D2`'s at each of `P₁`'s
memories (`hPM₁`), `D3`'s at each negative return of `D2`'s callee from one in a sound memory
(`MemOK Mr`), after `split1`'s store (`hPM₃`), so `PM` may depend on the whole memory, its choices
included. Each call's checks (`hk₂`, `hk₃`) are taken at `m₀` and moved to the memory where it
runs (`CallOK.transport`), from the frame and `D2`'s callee's postcondition (`KeepsOn`); its
other facts are asked at the memory where it runs, not of every memory: its designator and its
arguments' passability at every memory that keeps the blocks below the frame's entry memory (`AgreeBelow`; `hfn₂`, `hfn₃`,
`hps₂`, `hps₃`), and its arguments' values over the frame at that point (`hv₂` at each memory after `D1`, `hv₃`
at each negative return of `D2`'s callee from one, in the memory after `split1`'s store:
`split1`'s value there is the store's). At `*numcells ≥ n` the condition is `0` and no `Dᵢ`
runs; otherwise it is the chain's truth (`OrCR`): at `0`, every operand gave `0`
(`Inv206 .. 3`). Each operand's premises are asked only when it runs: `D1`'s at `*numcells < n`,
`D2`'s when `D1` also gave `0`, `D3`'s when `D2`'s callee also returned a negative value
(`Neg206`, from a memory after `D1`); `split1`'s slot facts and the protected blocks' bound (`hsp`) only at
`*numcells < n`. -/
theorem fix206G (hT : L.target = Target.x86_64_linux)
    (hstk : Internal stk) (hc : NotAsm c) (hIK : IKeep I K)
    (hF : FrB true L m₀' A S m₀)
    {s : Slot}
    {bc : BlockId} {off len : Nat} {fc : Nat → Int} {zn : Int}
    {l₁ l₂ l₃ l₄ l₅ l₆ lt lo lo' l lv las l0 lg lv' las' l0' lg' lv₁ las₁ lcm lc lc' : SrcPos} {sbn : Bool}
    {H B1 : Ast.Expr} {zh z₁ : Int} {P₁ : Mem → Prop}
    (hD1 : fc 0 < zn → OpReach L E I W Q A (.mk (.comma (asgI "split1" H lv₁ las₁) B1) tI .rvalue lcm)
      (fun M lg => M = m₀ ∧ lg = log) fun r ps M' lg' => ps = [] ∧ P₁ M' ∧ lg' = log ∧ r = z₁)
    (hP₁ : fc 0 < zn → ∀ M₁, P₁ M₁ → (∃ m₁, FrB true L m₁ A (upd S "split1" (.int (wrapInt true 4 zh))) M₁ ∧
      m₁.next = m₀'.next) ∧ AgreeBelow m₀' m₀ M₁)
    (hsp : fc 0 < zn → (∀ b, K b → b < m₀'.next) ∧ look S "split1" = some s ∧ s.lay = .int 4 true 4 ∧
      LayOK L A tI (.int 4 true 4))
    (hS : fc 0 < zn → z₁ = 0 → OpenSpec L E I W u d b (fun _ vs M => PA vs ∧ PM M) (KPost R))
    (hbg : fc 0 < zn → z₁ = 0 → bg < m₀'.next)
    {f₂ f₃ : Ast.Expr} {es₂ es₃ : Array Ast.Expr} {vs₂ vs₃ : List Val}
    (hfn₂ : fc 0 < zn → z₁ = 0 → ∀ M, AgreeBelow m₀' m₀ M → FnG ⟨L, A⟩ M bg f₂ (.src f₂))
    (hfn₃ : fc 0 < zn → z₁ = 0 → ∀ M₁, P₁ M₁ → Neg206 R log vs₂ M₁ →
      ∀ M, AgreeBelow m₀' m₀ M → FnG ⟨L, A⟩ M bg f₃ (.src f₃))
    (hk₂ : fc 0 < zn → z₁ = 0 → CallOK L A u sym d b fty bg es₂ vs₂ m₀)
    (hk₃ : fc 0 < zn → z₁ = 0 → ∀ M₁, P₁ M₁ → Neg206 R log vs₂ M₁ → CallOK L A u sym d b fty bg es₃ vs₃ m₀)
    (hps₂ : fc 0 < zn → z₁ = 0 → ∀ M, AgreeBelow m₀' m₀ M → ∀ v ∈ vs₂, Passable M v)
    (hps₃ : fc 0 < zn → z₁ = 0 → ∀ M₁, P₁ M₁ → Neg206 R log vs₂ M₁ →
      ∀ M, AgreeBelow m₀' m₀ M → ∀ v ∈ vs₃, Passable M v)
    (hv₂ : fc 0 < zn → z₁ = 0 → ∀ M₁, P₁ M₁ → ∀ m₁, FrB true L m₁ A (upd S "split1" (.int (wrapInt true 4 zh)))
      M₁ → argVals ⟨L, A⟩ M₁ es₂.toList = some vs₂)
    (hv₃ : fc 0 < zn → z₁ = 0 → ∀ M₁, P₁ M₁ → ∀ lg Mr z, KPost R log vs₂ M₁ (.int z) lg Mr → MemOK Mr →
      z < 0 → ∀ m₁, FrB true L m₁ A (upd (upd S "split1" (.int (wrapInt true 4 zh))) "split1"
      (.int (wrapInt true 4 z))) (storeMem Mr s.b 4 z) → argVals ⟨L, A⟩ (storeMem Mr s.b 4 z) es₃.toList = some vs₃)
    (hPM₁ : fc 0 < zn → z₁ = 0 → ∀ M₁, P₁ M₁ → PM M₁)
    (hPM₃ : fc 0 < zn → z₁ = 0 → ∀ M₁, P₁ M₁ → ∀ lg Mr z, KPost R log vs₂ M₁ (.int z) lg Mr → MemOK Mr →
      z < 0 → PM (storeMem Mr s.b 4 z))
    (hPA₂ : fc 0 < zn → z₁ = 0 → PA vs₂)
    (hPA₃ : fc 0 < zn → z₁ = 0 → ∀ M₁, P₁ M₁ → Neg206 R log vs₂ M₁ → PA vs₃)
    (hp : ∃ s, look S "numcells" = some s ∧ s.lay = .ptr ∧ s.v = .ptr (.blk bc off .whole) ∧ LayOK L A tPI .ptr)
    (hA : IntsAt m₀ bc off 4 true len fc) (hlen : 0 < len) (hn : IntSlot L A S "n" zn)
    (hI : I (.expr (.src (cond206 sbn l₁ l₂ l₃ l₄ l₅ l₆ lt lo lo' l lv₁ las₁ lcm lv las l0 lg lv' las' l0' lg' lc lc'
      H B1 f₂ f₃ es₂ es₃ fty gen)) c k A stk m₀, log))
    (h : ∀ r ps w' fp M' log', Wrap.PendIn [] ps w' →
      ((¬ fc 0 < zn ∧ r = 0 ∧ ps = [] ∧ M' = m₀ ∧ log' = log) ∨
        (fc 0 < zn ∧ ∃ y psB MB psf, OrCR K (Inv206 R m₀ P₁ log z₁ vs₂ vs₃ s.b)
          (P206 R P₁ z₁ vs₂ vs₃ s.b) 3 y psB MB log' ∧
          psB.Perm (psf ++ ps) ∧ PendsFired psf MB M' ∧ r = if y ≠ 0 then 1 else 0)) →
      I (.expr (w'.plug (.val (.int r) fp)) c k A stk M', log') →
      Reach (openLTS L E) I W Q (.expr (w'.plug (.val (.int r) fp)) c k A stk M', log')) :
    Reach (openLTS L E) I W Q (.expr (.src (cond206 sbn l₁ l₂ l₃ l₄ l₅ l₆ lt lo lo' l lv₁ las₁ lcm lv las l0 lg lv' las'
      l0' lg' lc lc' H B1 f₂ f₃ es₂ es₃ fty gen)) c k A stk m₀, log) := by
  obtain ⟨sp, hlp, hlayp, hvp, hlop⟩ := hp
  have hpv : ptrVal ⟨L, A⟩ m₀ (rdP "numcells" l₁ l₂) = some (.blk bc off .whole) := hF.ptrVal hlp hlayp hvp hlop
  have hstar : pureVal ⟨L, A⟩ m₀ (starI (rdP "numcells" l₁ l₂) sbn l₃ l₄) = some (fc 0) := by
    rw [pureVal_derefInt rfl (by simp [volFree, namedObj, ptrObj]) hpv (access_tI hT _)]
    simpa using hA.val 0 hlen
  have hv : pureVal ⟨L, A⟩ m₀ (cmpI .lt (starI (rdP "numcells" l₁ l₂) sbn l₃ l₄) (rdI "n" l₅ l₆) lt) =
      some (if cmpNum .lt (fc 0) zn then 1 else 0) := pv_cmpI hstar (hn.pv hF _ _) rfl rfl _
  -- The chain runs only at `*numcells < n` (`hg`); each operand's premises only when it runs.
  have hOR : fc 0 < zn → OpReach L E I W Q A (orI (orI (.mk (.comma (asgI "split1" H lv₁ las₁) B1) tI .rvalue lcm)
      (cmpI .ge (asgI "split1" (callGE f₂ es₂ fty gen tI .rvalue lc) lv las) (cI 0 l0) lg) lo)
      (cmpI .ge (asgI "split1" (callGE f₃ es₃ fty gen tI .rvalue lc') lv' las') (cI 0 l0') lg') lo')
      (fun M' lg' => M' = m₀ ∧ lg' = log)
      (OrCR K (Inv206 R m₀ P₁ log z₁ vs₂ vs₃ s.b)
        (P206 R P₁ z₁ vs₂ vs₃ s.b) 3) := fun hg => by
    obtain ⟨hK, hl, hlay, hlo⟩ := hsp hg
    have hge : m₀'.next ≤ s.b := hF.slot_ge (lookL_mem hl).1
    -- After `D1`: the frame and `D2`'s call facts at each of `P₁`'s memories (`PM` there is `hPM₁`).
    have hl₁ := look_upd_self (v := .int (wrapInt true 4 zh)) hl
    have hD₂ : z₁ = 0 → ∀ M₁, P₁ M₁ → ∃ m₁ : Mem, m₁.next = m₀'.next ∧
        DispG L A m₁ M₁ (upd S "split1" (.int (wrapInt true 4 zh))) f₂ bg es₂ vs₂ fty u sym d b := by
      intro hz M₁ hP
      obtain ⟨⟨m₁, hF₁, hn⟩, hag₁⟩ := hP₁ hg M₁ hP
      exact ⟨m₁, hn, hfn₂ hg hz _ hag₁, hF₁, hv₂ hg hz M₁ hP _ hF₁,
        CallOK.transport (hk₂ hg hz) hF₁.base.ok (hag₁ bg (hbg hg hz)) (hps₂ hg hz _ hag₁)⟩
    -- At `Inv206 .. 2`, `D3`'s call facts, from `D2`'s callee's postcondition and the frame.
    have h2 : ∀ M lg, Inv206 R m₀ P₁ log z₁ vs₂ vs₃ s.b 2 M lg →
        ∃ (m₂ : Mem) (z₂ : Int), m₂.next = m₀'.next ∧
        DispG L A m₂ M (upd (upd S "split1" (.int (wrapInt true 4 zh))) "split1" (.int (wrapInt true 4 z₂)))
          f₃ bg es₃ vs₃ fty u sym d b ∧ PM M ∧ PA vs₃ := by
      rintro M lg ⟨hz, M₁, Mr, z₂, hP, hpo, hok, hz₂, rfl⟩
      have hN : Neg206 R log vs₂ M₁ := ⟨lg, Mr, z₂, hpo, hok, hz₂⟩
      obtain ⟨⟨m₁, hF₁, hn₁⟩, hag₁⟩ := hP₁ hg M₁ hP
      have hle₁ : m₀'.next ≤ M₁.next := hn₁ ▸ hF₁.base.chain.next_le
      obtain ⟨m₂, hn, -, hF'⟩ := hF₁.overwrite_keep hpo.1 (by simp) hok
      rw [hn₁] at hn
      have hF₂ := hF'.store hl₁ hlay z₂
      have hag : AgreeBelow m₀' m₀ (storeMem Mr s.b 4 z₂) := hag₁.trans fun b hb => by
        rw [storeMem_blocks_ne (by intro he; subst he; bomega)]
        exact hpo.1.old b (by bomega) (by simp)
      exact ⟨m₂, z₂, hn, ⟨hfn₃ hg hz M₁ hP hN _ hag, hF₂, hv₃ hg hz M₁ hP lg Mr z₂ hpo hok hz₂ _ hF₂,
        CallOK.transport (hk₃ hg hz M₁ hP hN) hF₂.base.ok (hag bg (hbg hg hz)) (hps₃ hg hz M₁ hP hN _ hag)⟩,
        hPM₃ hg hz M₁ hP lg Mr z₂ hpo hok hz₂, hPA₃ hg hz M₁ hP hN⟩
    have hneg : ∀ z : Int, (0 : Int) = (if cmpNum .ge z 0 then 1 else 0) → z < 0 := by
      intro z hr
      rcases Int.lt_or_le z 0 with hz | hz
      · exact hz
      · simp [cmpNum, hz] at hr
    have hDs : ∀ i D, ((.mk (.comma (asgI "split1" H lv₁ las₁) B1) tI .rvalue lcm : Ast.Expr) ::
        [(cmpI .ge (asgI "split1" (callGE f₂ es₂ fty gen tI .rvalue lc) lv las) (cI 0 l0) lg, tI, ValueCat.rvalue, lo),
          (cmpI .ge (asgI "split1" (callGE f₃ es₃ fty gen tI .rvalue lc') lv' las') (cI 0 l0') lg', tI,
            ValueCat.rvalue, lo')].map (·.1))[i]? = some D → ∀ M lg,
        Inv206 R m₀ P₁ log z₁ vs₂ vs₃ s.b i M lg →
        OpReach L E I W Q A D (fun M' lg' => M' = M ∧ lg' = lg)
          (P206 R P₁ z₁ vs₂ vs₃ s.b i M lg) := by
      intro i D hi M lg hM
      match i, hi, hM with
      | 0, hi, hM =>
        simp at hi; subst hi
        obtain ⟨hM', hlg⟩ := hM
        subst M lg
        exact hD1 hg
      | 1, hi, hM =>
        simp at hi; subst hi
        obtain ⟨hP, hlg, hz⟩ := hM
        subst lg
        obtain ⟨m₁, hn, hDE⟩ := hD₂ hz M hP
        exact hDE.asgCmpOp (hS hg hz) hIK (by rw [hn]; exact hK) ⟨hPA₂ hg hz, hPM₁ hg hz M hP⟩ hl₁ hlay hlo
      | 2, hi, hM =>
        simp at hi; subst hi
        have hz : z₁ = 0 := hM.1
        obtain ⟨m₂, z₂, hn, hDE, hPMM, hPA₃⟩ := h2 M lg hM
        exact hDE.asgCmpOp (hS hg hz) hIK (by rw [hn]; exact hK) ⟨hPA₃, hPMM⟩ (look_upd_self hl₁) hlay hlo
      | _ + 3, hi, _ => simp at hi
    have hFr : ∀ i M lg r ps M' lg', i < 2 + 1 → Inv206 R m₀ P₁ log z₁ vs₂ vs₃ s.b i M lg →
        P206 R P₁ z₁ vs₂ vs₃ s.b i M lg r ps M' lg' → PendsFr L A K ps M' := by
      intro i M lg r ps M' lg' hi hM hP
      match i, hi, hM, hP with
      | 0, _, _, hP =>
        obtain ⟨hps, hM', -⟩ := hP
        obtain ⟨⟨m₁, hF₁, hn⟩, -⟩ := hP₁ hg M' hM'
        rw [hps]; exact PendsFr.nil hF₁ (by rw [hn]; exact hK)
      | 1, _, hM, hP =>
        obtain ⟨⟨m₁, hF₁, hn⟩, -⟩ := hP₁ hg M hM.1
        exact AsgP.fr hF₁ (by rw [hn]; exact hK) hl₁ hlay hlo _ _ _ _ hP
      | 2, _, hM, hP =>
        obtain ⟨m₂, z₂, hn, hDE, -⟩ := h2 M lg hM
        exact AsgP.fr hDE.frame (by rw [hn]; exact hK) (look_upd_self hl₁) hlay hlo _ _ _ _ hP
    have hInv : ∀ i M lg ps M' lg' M₁, i < 2 + 1 →
        Inv206 R m₀ P₁ log z₁ vs₂ vs₃ s.b i M lg →
        P206 R P₁ z₁ vs₂ vs₃ s.b i M lg 0 ps M' lg' → PendsFired ps M' M₁ →
        Inv206 R m₀ P₁ log z₁ vs₂ vs₃ s.b (i + 1) M₁ lg' := by
      intro i M lg ps M' lg' M₁ hi hM hP hpf
      match i, hi, hM, hP with
      | 0, _, hM, hP =>
        obtain ⟨hps, hM', hlg', hz⟩ := hP
        subst hps
        exact ⟨hpf.nil_eq ▸ hM', hlg'.trans hM.2, hz.symm⟩
      | 1, _, hM, hP =>
        obtain ⟨hP₁M, hlg, hz₁⟩ := hM
        obtain ⟨⟨m₁, hF₁, -⟩, -⟩ := hP₁ hg M hP₁M
        obtain ⟨Mr, z, hpo, hok, hr, hM₁⟩ := AsgP.fired hF₁ hl₁ hlay hlo hP hpf
        rw [hlg] at hpo
        exact ⟨hz₁, M, Mr, z, hP₁M, hpo, hok, hneg z hr, hM₁⟩
      | 2, _, hM, hP =>
        obtain ⟨m₂, z₂, hn, hDE, -⟩ := h2 M lg hM
        obtain ⟨hz₁, M₁', Mr, z₂', hP₁M, hpo, hok, hz₂, hMe⟩ := hM
        obtain ⟨Mr₃, z₃, hpo₃, hok₃, hr, hM₁⟩ := AsgP.fired hDE.frame (look_upd_self hl₁) hlay hlo hP hpf
        exact ⟨hz₁, M₁', M, lg, Mr, z₂', Mr₃, z₃, hP₁M, hpo, hok, hz₂, hMe, hpo₃, hok₃, hneg z₃ hr, hM₁⟩
    exact OpReach.orChain (L := L) (E := E) (I := I) (W := W) (Q := Q) (a := A) (K := K) hIK hDs hFr hInv
      m₀ log ⟨rfl, rfl⟩
  have hPA := OpReach.pure (L := L) (E := E) (I := I) (W := W) (Q := Q) (a := A)
    (Pre := fun M log' => M = m₀ ∧ log' = log) hIK
    (A := cmpI .lt (starI (rdP "numcells" l₁ l₂) sbn l₃ l₄) (rdI "n" l₅ l₆) lt) fun M _ h => by rw [h.1, hv]; rfl
  have hAND := reach_andG (ty := tI) (cat := .rvalue) (l := l)
    (PB := fun _ _ => OrCR K (Inv206 R m₀ P₁ log z₁ vs₂ vs₃ s.b)
      (P206 R P₁ z₁ vs₂ vs₃ s.b) 3)
    hIK hPA (fun _ _ _ _ h => by rw [h.1]; exact ⟨by simp [PendsLive], by simp [PendsOut]⟩)
    (fun _ _ _ lg M₁ hP hpf hz0 => by
      obtain ⟨hps, ⟨hM, hlg⟩, hz⟩ := hP
      subst hps
      rw [hpf.nil_eq, hM, hlg]
      rw [hM, hv] at hz
      refine hOR ?_
      by_cases hlt : fc 0 < zn
      · exact hlt
      · simp [cmpNum, hlt] at hz; exact (hz0 hz.symm).elim)
    (fun _ _ _ _ _ _ h => h.1)
  refine hAND [] c k stk m₀ log hc hstk .nil ⟨rfl, rfl⟩ hI ?_
  intro w₁ ps w' hw₁ hP z fp M' log' hPz hI'
  have hw₁' : w₁ = [] := by rcases hw₁ with rfl | rfl <;> rfl
  subst hw₁'
  refine h z ps w' fp M' log' hP ?_ hI'
  rcases hPz with ⟨ps₀, M₀, ⟨hps₀, ⟨hM, hl⟩, hz⟩, hpf, rfl, rfl⟩ |
    ⟨z', ps₀, M₀, M₁, log₁, y, psB, MB, psf, ⟨hps₀, ⟨hM, hl⟩, hz⟩, hpf, hz0, hPB, hperm, hpf₃, rfl⟩
  · subst hps₀
    rw [hpf.nil_eq, hM]
    rw [hM, hv] at hz
    refine .inl ⟨fun hlt => by simp [cmpNum, hlt] at hz, rfl, rfl, rfl, hl⟩
  · rw [hM, hv] at hz
    refine .inr ⟨?_, y, psB, MB, psf, hPB, hperm, hpf₃, rfl⟩
    by_cases hlt : fc 0 < zn
    · exact hlt
    · simp [cmpNum, hlt] at hz; exact (hz0 hz.symm).elim
end

/-- The slot named `y` after another slot `x` is updated. -/
theorem look_upd_ne {S : List Scope} {x y : String} {v : SV} (hne : y ≠ x) : look (upd S x v) y = look S y := by
  unfold look; rw [flat_upd]; unfold lookL updL
  rw [List.find?_map]
  have : ((fun t : Slot => t.x == y) ∘ fun t : Slot => if t.x = x then { t with v := v } else t) =
      fun t => t.x == y := by
    funext t; by_cases ht : t.x = x <;> simp [ht]
  rw [this]
  cases h : List.find? (fun t : Slot => t.x == y) (flat S) with
  | none => rfl
  | some t =>
    have ht : t.x = y := by simpa using List.find?_some h
    have : t.x ≠ x := ht ▸ hne
    simp [this]

section
variable {L : Linked} {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop}
  {u : Nat} {sym : String} {d : FunctionDecl} {b : FunctionBody} {A : Act} {m₀' m₀ : Mem} {S : List Scope}
  {btbl bg : BlockId} {sb : Bool} {ls ls' : List SrcPos}
  {R : List Event → List Val → Mem → Val → List Event → Mem → Prop} {PA : List Val → Prop} {PM : Mem → Prop}
  {c : ExprCont} {k : Cont} {stk : List Frame} {log : List Event}

/-- **`D1` with `H` and `B1` pure** (`fix206G`'s `hD1` and `hP₁`): `(split1 = H, B1)`, the comma
storing `H`'s value `zh` (pure at `m₀`) into `split1` and then `B1` pure of value `z₁` after the
store, by `OpReach.asgComma`; its one memory is `split1`'s store, over the frame and keeping the
blocks below its entry memory. -/
theorem d1Pure206 (hIK : IKeep I K) (hF : FrB true L m₀' A S m₀) {s : Slot}
    (hK : ∀ b, K b → b < m₀'.next) (hl : look S "split1" = some s) (hlay : s.lay = .int 4 true 4)
    (hlo : LayOK L A tI (.int 4 true 4)) {H B1 : Ast.Expr} {zh z₁ : Int} (hH : pureVal ⟨L, A⟩ m₀ H = some zh)
    (hB1 : pureVal ⟨L, A⟩ (storeMem m₀ s.b 4 zh) B1 = some z₁) {lv₁ las₁ lcm : SrcPos} :
    OpReach L E I W Q A (.mk (.comma (asgI "split1" H lv₁ las₁) B1) tI .rvalue lcm)
      (fun M lg => M = m₀ ∧ lg = log)
      (fun r ps M' lg' => ps = [] ∧ M' = storeMem m₀ s.b 4 zh ∧ lg' = log ∧ r = z₁) ∧
    ∀ M₁, M₁ = storeMem m₀ s.b 4 zh → (∃ m₁, FrB true L m₁ A (upd S "split1" (.int (wrapInt true 4 zh))) M₁ ∧
      m₁.next = m₀'.next) ∧ AgreeBelow m₀' m₀ M₁ := by
  refine ⟨OpReach.asgComma hIK (hF.asgLInt hl hlay hlo hH) (hF.notK hK hl) hB1, ?_⟩
  rintro M₁ rfl
  have hge : m₀'.next ≤ s.b := hF.slot_ge (lookL_mem hl).1
  exact ⟨⟨m₀', hF.store hl hlay zh, rfl⟩, fun b hb => storeMem_blocks_ne (by intro he; subst he; bomega)⟩

/-- **naugraph.c:206-208, the table instance** (`fix206G`): `D2` `(split1 = (*tbl.f)(split1)) >= 0`
and `D3` `(split1 = (*tbl.f)(-1)) >= 0`, one `int` argument, the callee through `tbl`'s field
(`TblAt`, below the frame's entry memory). The designator at every memory keeping those blocks
is `tbl`'s (`pv_tblF`), the argument values are `split1`'s slot and `-1`. The table's facts
(`htb`) and the callee's specification are asked only when `D2` runs. -/
theorem fix206 (hT : L.target = Target.x86_64_linux)
    (hstk : Internal stk) (hc : NotAsm c) (hIK : IKeep I K)
    (hF : FrB true L m₀' A S m₀)
    {s : Slot}
    {bc : BlockId} {off len : Nat} {fc : Nat → Int} {zn : Int}
    {H : Ast.Expr} {zh : Int} (hH : fc 0 < zn → pureVal ⟨L, A⟩ m₀ H = some zh)
    {B1 : Ast.Expr} {z₁ : Int} (hB1 : fc 0 < zn → pureVal ⟨L, A⟩ (storeMem m₀ s.b 4 zh) B1 = some z₁)
    (hsp : fc 0 < zn → (∀ b, K b → b < m₀'.next) ∧ look S "split1" = some s ∧ s.lay = .int 4 true 4 ∧
      LayOK L A tI (.int 4 true 4))
    (htb : fc 0 < zn → z₁ = 0 → L.units[A.unit]? = some program ∧ L.comps A.unit = program.composites ∧
      L.resolve A.unit "tbl" = some btbl ∧ TblAt m₀ btbl bg ∧ btbl < m₀'.next ∧ bg < m₀'.next)
    (hS : fc 0 < zn → z₁ = 0 → OpenSpec L E I W u d b (fun _ vs M => PA vs ∧ PM M) (KPost R))
    {lb lb' lm : SrcPos}
    (hk₂ : fc 0 < zn → z₁ = 0 → CallOK L A u sym d b iFty bg #[rdI "split1" lb lb'] [.int (wrapInt true 4 zh)] m₀)
    (hk₃ : fc 0 < zn → z₁ = 0 → Neg206 R log [.int (wrapInt true 4 zh)] (storeMem m₀ s.b 4 zh) →
      CallOK L A u sym d b iFty bg #[cI (-1) lm] [.int (-1)] m₀)
    (hPM₁ : fc 0 < zn → z₁ = 0 → PM (storeMem m₀ s.b 4 zh))
    (hPM₃ : fc 0 < zn → z₁ = 0 → ∀ lg Mr z, KPost R log [.int (wrapInt true 4 zh)] (storeMem m₀ s.b 4 zh) (.int z) lg Mr →
      MemOK Mr → z < 0 → PM (storeMem Mr s.b 4 z))
    (hPA₂ : fc 0 < zn → z₁ = 0 → PA [.int (wrapInt true 4 zh)])
    (hPA₃ : fc 0 < zn → z₁ = 0 → Neg206 R log [.int (wrapInt true 4 zh)] (storeMem m₀ s.b 4 zh) → PA [.int (-1)])
    (hp : ∃ s, look S "numcells" = some s ∧ s.lay = .ptr ∧ s.v = .ptr (.blk bc off .whole) ∧ LayOK L A tPI .ptr)
    (hA : IntsAt m₀ bc off 4 true len fc) (hlen : 0 < len) (hn : IntSlot L A S "n" zn)
    {l₁ l₂ l₃ l₄ l₅ l₆ lt lo lo' l lv las l0 lg lv' las' l0' lg' lv₁ las₁ lcm lc lc' : SrcPos} {sbn : Bool}
    (hI : I (.expr (.src (cond206 sbn l₁ l₂ l₃ l₄ l₅ l₆ lt lo lo' l lv₁ las₁ lcm lv las l0 lg lv' las' l0' lg' lc lc'
      H B1 (decTbl sb ls) (decTbl sb ls') #[rdI "split1" lb lb'] #[cI (-1) lm] iFty false)) c k A stk m₀, log))
    (h : ∀ r ps w' fp M' log', Wrap.PendIn [] ps w' →
      ((¬ fc 0 < zn ∧ r = 0 ∧ ps = [] ∧ M' = m₀ ∧ log' = log) ∨
        (fc 0 < zn ∧ ∃ y psB MB psf, OrCR K (Inv206 R m₀ (· = storeMem m₀ s.b 4 zh) log z₁
          [.int (wrapInt true 4 zh)] [.int (-1)] s.b)
          (P206 R (· = storeMem m₀ s.b 4 zh) z₁ [.int (wrapInt true 4 zh)] [.int (-1)] s.b) 3 y psB MB log' ∧
          psB.Perm (psf ++ ps) ∧ PendsFired psf MB M' ∧ r = if y ≠ 0 then 1 else 0)) →
      I (.expr (w'.plug (.val (.int r) fp)) c k A stk M', log') →
      Reach (openLTS L E) I W Q (.expr (w'.plug (.val (.int r) fp)) c k A stk M', log')) :
    Reach (openLTS L E) I W Q (.expr (.src (cond206 sbn l₁ l₂ l₃ l₄ l₅ l₆ lt lo lo' l lv₁ las₁ lcm lv las l0 lg lv' las'
      l0' lg' lc lc' H B1 (decTbl sb ls) (decTbl sb ls') #[rdI "split1" lb lb'] #[cI (-1) lm] iFty false))
      c k A stk m₀, log) := by
  have hint : ∀ z : Int, ∀ v ∈ [Val.int z], (∃ z : Int, v = .int z) ∨
      ∃ b o s, v = .ptr (.blk b o s) ∧ b < m₀'.next := by
    intro z v hv; simp at hv; subst hv; exact .inl ⟨_, rfl⟩
  have hD := fun g => let ⟨hK, hl, hlay, hlo⟩ := hsp g
    d1Pure206 (E := E) (W := W) (Q := Q) (log := log) (lv₁ := lv₁) (las₁ := las₁) (lcm := lcm)
      hIK hF hK hl hlay hlo (hH g) (hB1 g)
  exact fix206G hT hstk hc hIK hF (fun g => (hD g).1) (fun g => (hD g).2) hsp hS (fun g z => (htb g z).2.2.2.2.2)
    (fun g z M hag => by
      obtain ⟨hU, hC, hR, htbl, htb, -⟩ := htb g z
      exact FnG.src_deref (pv_tblF hT hU hC hR (htbl.of_blocks (hag btbl htb)) ls))
    (fun g z _ _ _ M hag => by
      obtain ⟨hU, hC, hR, htbl, htb, -⟩ := htb g z
      exact FnG.src_deref (pv_tblF hT hU hC hR (htbl.of_blocks (hag btbl htb)) ls'))
    hk₂ (fun g z _ hP n => hk₃ g z (hP ▸ n)) (fun g z => passable_below (hint _) (hk₂ g z).pass)
    (fun g z _ hP n => passable_below (hint _) (hk₃ g z (hP ▸ n)).pass)
    (fun g _ M₁ hP m₁ hF' => by
      subst hP
      obtain ⟨-, hl, hlay, hlo⟩ := hsp g
      simp only [argVals,
        argVal_of_pureVal (hF'.pureVal (look_upd_self (v := .int (wrapInt true 4 zh)) hl) hlay rfl hlo)])
    (fun _ _ _ _ _ _ _ _ _ _ _ _ => rfl)
    (fun g z _ hP => hP ▸ hPM₁ g z) (fun g z _ hP => hP ▸ hPM₃ g z) hPA₂ (fun g z _ hP n => hPA₃ g z (hP ▸ n)) hp hA hlen hn hI h

/-! ### naugraph.c:206-208 as the frontend gives it: `nextelement(active, M, ..)` -/

/-- nauty's `set`, an `unsigned long` (`setword`, WORDSIZE 64) named `set`. -/
abbrev tSet : QualType := .mk (.int .ulong) {} (some "set")
/-- `const set`. -/
abbrev tCSet : QualType := .mk (.int .ulong) { const := true } (some "set")
/-- `set *`. -/
abbrev tPS : QualType := .mk (.pointer tSet) {} none
/-- `const set *`. -/
abbrev tPCS : QualType := .mk (.pointer tCSet) {} none
/-- `nextelement`'s type, `int (const set *, int, int)`, with a prototype. -/
abbrev nextFty : FunType := .mk tI [tPCS, tI, tI] false true
/-- `nextelement`, decayed to a pointer. -/
abbrev nextD (l₁ l₂ : SrcPos) : Ast.Expr :=
  .mk (.conv .functionDecay (.mk (.var (.global "nextelement" none)) (.mk (.function nextFty) {} none) .lvalue l₁)
    false false []) (.mk (.pointer (.mk (.function nextFty) {} none)) {} none) .rvalue l₂
/-- `active`, a `set *` slot, read and converted to `const set *`. -/
abbrev actA (l₁ l₂ l₃ : SrcPos) : Ast.Expr :=
  .mk (.conv .pointerToPointer (.mk (.conv .lvalue (.mk (.var (.local "active")) tPS .lvalue l₁) false false [])
    tPS .rvalue l₂) false false []) tPCS .rvalue l₃
/-- `-1`, the negation of the constant `1`. -/
abbrev negOne (l₁ l₂ : SrcPos) : Ast.Expr := .mk (.unary .neg (.signed 32) (cI 1 l₁)) tI .rvalue l₂

/-- **naugraph.c:206's condition as the frontend gives it**: `cond206` with `nextelement`'s
designator, its arguments `(active, M, split1)` and `(active, M, -1)` and its type. Shared by
`fix206Next` and `refineCond_eq` (`Examples/Check206.lean`), so the two cannot drift apart. -/
abbrev cond206Next (sbn : Bool) (l₁ l₂ l₃ l₄ l₅ l₆ lt lo lo' l lv₁ las₁ lcm lv las l0 lg lv' las' l0' lg' lc lc' : SrcPos)
    (H B1 : Ast.Expr)
    (ld₁ ld₂ ld₁' ld₂' la₁ la₂ la₃ la₁' la₂' la₃' lm₁ lm₂ lm₁' lm₂' lb lb' ln₁ ln₂ : SrcPos) : Ast.Expr :=
  cond206 sbn l₁ l₂ l₃ l₄ l₅ l₆ lt lo lo' l lv₁ las₁ lcm lv las l0 lg lv' las' l0' lg' lc lc'
    H B1 (nextD ld₁ ld₂) (nextD ld₁' ld₂') #[actA la₁ la₂ la₃, rdI "m" lm₁ lm₂, rdI "split1" lb lb']
    #[actA la₁' la₂' la₃', rdI "m" lm₁' lm₂', negOne ln₁ ln₂] nextFty false

/-- The arguments `(active, M, x)` over the frame: `active`'s pointer, `M`'s value, `x`'s. -/
theorem argVals_next {heap : Bool} {m₁ M : Mem} {S' : List Scope} {pa : Ptr} {zm : Int}
    (hF : FrB heap L m₁ A S' M) {sa : Slot} (hla : look S' "active" = some sa) (hlaya : sa.lay = .ptr)
    (hva : sa.v = .ptr pa) (hloa : LayOK L A tPS .ptr) (hm : IntSlot L A S' "m" zm) {x : Ast.Expr} {zx : Int}
    (hx : pureVal ⟨L, A⟩ M x = some zx) {l₁ l₂ l₃ l₄ l₅ : SrcPos} :
    argVals ⟨L, A⟩ M [actA l₁ l₂ l₃, rdI "m" l₄ l₅, x] = some [.ptr pa, .int zm, .int zx] := by
  have hpa : ptrVal ⟨L, A⟩ M (actA l₁ l₂ l₃) = some pa := by
    have hin : ptrVal ⟨L, A⟩ M (.mk (.conv .lvalue (.mk (.var (.local "active")) tPS .lvalue l₁) false false [])
      tPS .rvalue l₂) = some pa := hF.ptrVal hla hlaya hva hloa
    simp only [ptrVal] at hin ⊢
    rw [hin]
    rfl
  simp only [argVals, argVal_of_ptrVal hpa, argVal_of_pureVal (hm.pv hF l₄ l₅), argVal_of_pureVal hx]

/-- **naugraph.c:206-208 as the frontend gives it** (`fix206G`): `*numcells < n &&
((split1 = hint, B1) || (split1 = nextelement(active,M,split1)) >= 0 ||
(split1 = nextelement(active,M,-1)) >= 0)`, the shape of the frontend's tree for `refine`'s
first `while` condition in `naugraph` (`TrackerTheorems/NautyCanonIO/Program.lean`; checked by
`refineCond_eq` in `Examples/Check206.lean`): the designator
`conv functionDecay (var (global "nextelement"))` of type `int (const set *, int, int)`, the
arguments `conv pointerToPointer (lvalue active)` to `const set *`, `lvalue M` and `lvalue split1`,
resp. `unary neg (intConst 1)`). The designator is `nextelement`'s block at every memory
(`FnG.src_var`); the arguments' values come from the slots `active` (a `set *` to a block below
the frame's entry memory), `M` and `split1`; `B1` (nauty's `ISELEMENT(active,split1)`) is any
pure operand with a value after `split1 = hint`. The callee's facts (`hnx`, `hS`) are asked only
when `D2` runs. -/
theorem fix206Next (hT : L.target = Target.x86_64_linux)
    (hstk : Internal stk) (hc : NotAsm c) (hIK : IKeep I K)
    (hF : FrB true L m₀' A S m₀)
    {s : Slot}
    {sa : Slot} {ba oa : Nat} {zm : Int}
    {bc : BlockId} {off len : Nat} {fc : Nat → Int} {zn : Int}
    {H : Ast.Expr} {zh : Int} (hH : fc 0 < zn → pureVal ⟨L, A⟩ m₀ H = some zh)
    {B1 : Ast.Expr} {z₁ : Int} (hB1 : fc 0 < zn → pureVal ⟨L, A⟩ (storeMem m₀ s.b 4 zh) B1 = some z₁)
    (hsp : fc 0 < zn → (∀ b, K b → b < m₀'.next) ∧ look S "split1" = some s ∧ s.lay = .int 4 true 4 ∧
      LayOK L A tI (.int 4 true 4))
    (hnx : fc 0 < zn → z₁ = 0 → refBlock ⟨L, A⟩ (.global "nextelement" none) = some bg ∧ bg < m₀'.next ∧
      look S "active" = some sa ∧ sa.lay = .ptr ∧ sa.v = .ptr (.blk ba oa .whole) ∧ LayOK L A tPS .ptr ∧
      ba < m₀'.next ∧ IntSlot L A S "m" zm)
    (hS : fc 0 < zn → z₁ = 0 → OpenSpec L E I W u d b (fun _ vs M => PA vs ∧ PM M) (KPost R))
    {ld₁ ld₂ ld₁' ld₂' la₁ la₂ la₃ la₁' la₂' la₃' lm₁ lm₂ lm₁' lm₂' lb lb' ln₁ ln₂ : SrcPos}
    (hk₂ : fc 0 < zn → z₁ = 0 → CallOK L A u sym d b nextFty bg #[actA la₁ la₂ la₃, rdI "m" lm₁ lm₂, rdI "split1" lb lb']
      [.ptr (.blk ba oa .whole), .int zm, .int (wrapInt true 4 zh)] m₀)
    (hk₃ : fc 0 < zn → z₁ = 0 → Neg206 R log [.ptr (.blk ba oa .whole), .int zm, .int (wrapInt true 4 zh)]
      (storeMem m₀ s.b 4 zh) →
      CallOK L A u sym d b nextFty bg #[actA la₁' la₂' la₃', rdI "m" lm₁' lm₂', negOne ln₁ ln₂]
      [.ptr (.blk ba oa .whole), .int zm, .int (-1)] m₀)
    (hPM₁ : fc 0 < zn → z₁ = 0 → PM (storeMem m₀ s.b 4 zh))
    (hPM₃ : fc 0 < zn → z₁ = 0 → ∀ lg Mr z, KPost R log [.ptr (.blk ba oa .whole), .int zm, .int (wrapInt true 4 zh)]
      (storeMem m₀ s.b 4 zh) (.int z) lg Mr → MemOK Mr → z < 0 → PM (storeMem Mr s.b 4 z))
    (hPA₂ : fc 0 < zn → z₁ = 0 → PA [.ptr (.blk ba oa .whole), .int zm, .int (wrapInt true 4 zh)])
    (hPA₃ : fc 0 < zn → z₁ = 0 → Neg206 R log [.ptr (.blk ba oa .whole), .int zm, .int (wrapInt true 4 zh)]
      (storeMem m₀ s.b 4 zh) → PA [.ptr (.blk ba oa .whole), .int zm, .int (-1)])
    (hp : ∃ s, look S "numcells" = some s ∧ s.lay = .ptr ∧ s.v = .ptr (.blk bc off .whole) ∧ LayOK L A tPI .ptr)
    (hA : IntsAt m₀ bc off 4 true len fc) (hlen : 0 < len) (hn : IntSlot L A S "n" zn)
    {l₁ l₂ l₃ l₄ l₅ l₆ lt lo lo' l lv las l0 lg lv' las' l0' lg' lv₁ las₁ lcm lc lc' : SrcPos} {sbn : Bool}
    (hI : I (.expr (.src (cond206Next sbn l₁ l₂ l₃ l₄ l₅ l₆ lt lo lo' l lv₁ las₁ lcm lv las l0 lg lv' las' l0' lg' lc lc'
      H B1 ld₁ ld₂ ld₁' ld₂' la₁ la₂ la₃ la₁' la₂' la₃' lm₁ lm₂ lm₁' lm₂' lb lb' ln₁ ln₂)) c k A stk m₀, log))
    (h : ∀ r ps w' fp M' log', Wrap.PendIn [] ps w' →
      ((¬ fc 0 < zn ∧ r = 0 ∧ ps = [] ∧ M' = m₀ ∧ log' = log) ∨
        (fc 0 < zn ∧ ∃ y psB MB psf, OrCR K (Inv206 R m₀ (· = storeMem m₀ s.b 4 zh) log z₁
          [.ptr (.blk ba oa .whole), .int zm, .int (wrapInt true 4 zh)] [.ptr (.blk ba oa .whole), .int zm, .int (-1)] s.b)
          (P206 R (· = storeMem m₀ s.b 4 zh) z₁ [.ptr (.blk ba oa .whole), .int zm, .int (wrapInt true 4 zh)]
            [.ptr (.blk ba oa .whole), .int zm, .int (-1)] s.b) 3 y psB MB log' ∧
          psB.Perm (psf ++ ps) ∧ PendsFired psf MB M' ∧ r = if y ≠ 0 then 1 else 0)) →
      I (.expr (w'.plug (.val (.int r) fp)) c k A stk M', log') →
      Reach (openLTS L E) I W Q (.expr (w'.plug (.val (.int r) fp)) c k A stk M', log')) :
    Reach (openLTS L E) I W Q (.expr (.src (cond206Next sbn l₁ l₂ l₃ l₄ l₅ l₆ lt lo lo' l lv₁ las₁ lcm lv las l0 lg lv' las' l0' lg' lc lc'
      H B1 ld₁ ld₂ ld₁' ld₂' la₁ la₂ la₃ la₁' la₂' la₃' lm₁ lm₂ lm₁' lm₂' lb lb' ln₁ ln₂)) c k A stk m₀, log) := by
  have hvs : fc 0 < zn → z₁ = 0 → ∀ z : Int, ∀ v ∈ [Val.ptr (.blk ba oa .whole), .int zm, .int z],
      (∃ z : Int, v = .int z) ∨ ∃ b o s, v = .ptr (.blk b o s) ∧ b < m₀'.next := by
    intro g z₀ z v hv; simp at hv
    have hba := (hnx g z₀).2.2.2.2.2.2.1
    rcases hv with rfl | rfl | rfl
    · exact .inr ⟨_, _, _, rfl, hba⟩
    · exact .inl ⟨_, rfl⟩
    · exact .inl ⟨_, rfl⟩
  have hna : ("active" : String) ≠ "split1" := by decide
  have hnm : ("m" : String) ≠ "split1" := by decide
  have hm₁ : ∀ {S' : List Scope} {v : SV}, IntSlot L A S' "m" zm → IntSlot L A (upd S' "split1" v) "m" zm := by
    rintro S' v ⟨t, ht, h1, h2, h3⟩; exact ⟨t, (look_upd_ne hnm).trans ht, h1, h2, h3⟩
  have hD := fun g => let ⟨hK, hl, hlay, hlo⟩ := hsp g
    d1Pure206 (E := E) (W := W) (Q := Q) (log := log) (lv₁ := lv₁) (las₁ := las₁) (lcm := lcm)
      hIK hF hK hl hlay hlo (hH g) (hB1 g)
  refine fix206G hT hstk hc hIK hF (fun g => (hD g).1) (fun g => (hD g).2) hsp hS (fun g z => (hnx g z).2.1)
    (fun g z _ _ => FnG.src_var (hnx g z).1) (fun g z _ _ _ _ _ => FnG.src_var (hnx g z).1)
    hk₂ (fun g z _ hP n => hk₃ g z (hP ▸ n)) (fun g z => passable_below (hvs g z _) (hk₂ g z).pass)
    (fun g z _ hP n => passable_below (hvs g z _) (hk₃ g z (hP ▸ n)).pass)
    ?_ ?_ (fun g z _ hP => hP ▸ hPM₁ g z) (fun g z _ hP => hP ▸ hPM₃ g z) hPA₂
    (fun g z _ hP n => hPA₃ g z (hP ▸ n)) hp hA hlen hn hI h
  · intro g z₀ M₁ hP m₁ hF'
    subst hP
    obtain ⟨-, -, hla, hlaya, hva, hloa, -, hm⟩ := hnx g z₀
    obtain ⟨-, hl, hlay, hlo⟩ := hsp g
    exact argVals_next hF' ((look_upd_ne hna).trans hla) hlaya hva hloa (hm₁ hm)
      (hF'.pureVal (look_upd_self (v := .int (wrapInt true 4 zh)) hl) hlay rfl hlo)
  · intro g z₀ _ _ _ _ z _ _ _ m₁ hF'
    obtain ⟨-, -, hla, hlaya, hva, hloa, -, hm⟩ := hnx g z₀
    exact argVals_next hF' ((look_upd_ne hna).trans ((look_upd_ne hna).trans hla)) hlaya hva hloa (hm₁ (hm₁ hm)) rfl

/-- **An ambiguous pointer between two live blocks below the frame's entry memory is
passable** at every memory keeping those blocks (`AgreeBelow`), whatever its class's choice
there (C17 6.2.4p2). By `Mem.norm`'s cases: a choice of the lower block gives the pointer one
past the end of `b₁`, of the upper the start of `b₂`; with no choice, both blocks live, the
pointer stays ambiguous, and `LivePtr` asks `b₂` live. Each block asked is live. -/
theorem passable_amb_below {m₀' m₀ M : Mem} {b₁ b₂ i : Nat} {sub : PtrSub}
    (h₁ : b₁ < m₀'.next) (h₂ : b₂ < m₀'.next) (ha₁ : m₀.isAlive b₁) (ha₂ : m₀.isAlive b₂)
    (hag : AgreeBelow m₀' m₀ M) : Passable M (.ptr (.amb b₁ b₂ i sub)) := by
  have a₁ : M.isAlive b₁ := by unfold Mem.isAlive; rw [hag b₁ h₁]; exact ha₁
  have a₂ : M.isAlive b₂ := by unfold Mem.isAlive; rw [hag b₂ h₂]; exact ha₂
  simp only [Passable, Mem.norm]
  split
  · exact a₁
  · exact a₂
  · split
    · split
      · exact a₂
      · exact a₂
    · exact a₁

/-- **naugraph.c:206-208 as the frontend gives it, `B1` reading through heap pointer cells**
(`fix206G`, `fix206Next`'s twin for `active` holding any pointer `q`): `B1` (nauty's
`ISELEMENT(active,split1)`) is an operand of the fragment (`HFrag`) with value `z₁` in the
view, through the cells `Eh` (`HCells`) of the memory after `split1 = hint`, so `active` may
hold an ambiguous pointer whose class has no choice yet (`D1` by `OpReach.asgCommaH`). `D2`
runs at a memory `M₁` that `HInv` allows from there; `D3` after `D2`'s callee returned a negative
value from such an `M₁` and its store into `split1` is made. `D3`'s premises (`hk₃`, `hPA₃`) are
asked at each `M₁` from which `D2`'s callee may return a negative value (`Neg206`), and the
callee's precondition's memory part `PM` at each `M₁` (`hPM₁`) and at each memory after such a
return and the store into `split1` (`hPM₃`). `q` is
passable at every memory keeping the blocks below the frame's entry memory (`hpq`). -/
theorem fix206NextH (hT : L.target = Target.x86_64_linux)
    (hstk : Internal stk) (hc : NotAsm c) (hIK : IKeep I K)
    (hF : FrB true L m₀' A S m₀)
    {s : Slot}
    {sa : Slot} {q : Ptr} {zm : Int}
    {bc : BlockId} {off len : Nat} {fc : Nat → Int} {zn : Int}
    {H : Ast.Expr} {zh : Int} (hH : fc 0 < zn → pureVal ⟨L, A⟩ m₀ H = some zh)
    {B1 : Ast.Expr} {z₁ : Int} {Eh : List HCell} (hE₁ : fc 0 < zn → HCells (storeMem m₀ s.b 4 zh) Eh)
    (hf₁ : HFrag B1) (hB1 : fc 0 < zn → pureVal ⟨L, A⟩ (hview (storeMem m₀ s.b 4 zh) Eh) B1 = some z₁)
    (hsp : fc 0 < zn → (∀ b, K b → b < m₀'.next) ∧ look S "split1" = some s ∧ s.lay = .int 4 true 4 ∧
      LayOK L A tI (.int 4 true 4))
    (hnx : fc 0 < zn → z₁ = 0 → refBlock ⟨L, A⟩ (.global "nextelement" none) = some bg ∧ bg < m₀'.next ∧
      look S "active" = some sa ∧ sa.lay = .ptr ∧ sa.v = .ptr q ∧ LayOK L A tPS .ptr ∧ IntSlot L A S "m" zm)
    (hpq : fc 0 < zn → z₁ = 0 → ∀ M, AgreeBelow m₀' m₀ M → Passable M (.ptr q))
    (hS : fc 0 < zn → z₁ = 0 → OpenSpec L E I W u d b (fun _ vs M => PA vs ∧ PM M) (KPost R))
    {ld₁ ld₂ ld₁' ld₂' la₁ la₂ la₃ la₁' la₂' la₃' lm₁ lm₂ lm₁' lm₂' lb lb' ln₁ ln₂ : SrcPos}
    (hk₂ : fc 0 < zn → z₁ = 0 → CallOK L A u sym d b nextFty bg #[actA la₁ la₂ la₃, rdI "m" lm₁ lm₂, rdI "split1" lb lb']
      [.ptr q, .int zm, .int (wrapInt true 4 zh)] m₀)
    (hk₃ : fc 0 < zn → z₁ = 0 → ∀ M₁, HInv (storeMem m₀ s.b 4 zh) Eh M₁ →
      Neg206 R log [.ptr q, .int zm, .int (wrapInt true 4 zh)] M₁ →
      CallOK L A u sym d b nextFty bg #[actA la₁' la₂' la₃', rdI "m" lm₁' lm₂', negOne ln₁ ln₂]
      [.ptr q, .int zm, .int (-1)] m₀)
    (hPM₁ : fc 0 < zn → z₁ = 0 → ∀ M₁, HInv (storeMem m₀ s.b 4 zh) Eh M₁ → PM M₁)
    (hPM₃ : fc 0 < zn → z₁ = 0 → ∀ M₁, HInv (storeMem m₀ s.b 4 zh) Eh M₁ → ∀ lg Mr z,
      KPost R log [.ptr q, .int zm, .int (wrapInt true 4 zh)] M₁ (.int z) lg Mr → MemOK Mr → z < 0 →
      PM (storeMem Mr s.b 4 z))
    (hPA₂ : fc 0 < zn → z₁ = 0 → PA [.ptr q, .int zm, .int (wrapInt true 4 zh)])
    (hPA₃ : fc 0 < zn → z₁ = 0 → ∀ M₁, HInv (storeMem m₀ s.b 4 zh) Eh M₁ →
      Neg206 R log [.ptr q, .int zm, .int (wrapInt true 4 zh)] M₁ → PA [.ptr q, .int zm, .int (-1)])
    (hp : ∃ s, look S "numcells" = some s ∧ s.lay = .ptr ∧ s.v = .ptr (.blk bc off .whole) ∧ LayOK L A tPI .ptr)
    (hA : IntsAt m₀ bc off 4 true len fc) (hlen : 0 < len) (hn : IntSlot L A S "n" zn)
    {l₁ l₂ l₃ l₄ l₅ l₆ lt lo lo' l lv las l0 lg lv' las' l0' lg' lv₁ las₁ lcm lc lc' : SrcPos} {sbn : Bool}
    (hI : I (.expr (.src (cond206Next sbn l₁ l₂ l₃ l₄ l₅ l₆ lt lo lo' l lv₁ las₁ lcm lv las l0 lg lv' las' l0' lg' lc lc'
      H B1 ld₁ ld₂ ld₁' ld₂' la₁ la₂ la₃ la₁' la₂' la₃' lm₁ lm₂ lm₁' lm₂' lb lb' ln₁ ln₂)) c k A stk m₀, log))
    (h : ∀ r ps w' fp M' log', Wrap.PendIn [] ps w' →
      ((¬ fc 0 < zn ∧ r = 0 ∧ ps = [] ∧ M' = m₀ ∧ log' = log) ∨
        (fc 0 < zn ∧ ∃ y psB MB psf, OrCR K (Inv206 R m₀ (HInv (storeMem m₀ s.b 4 zh) Eh) log z₁
          [.ptr q, .int zm, .int (wrapInt true 4 zh)] [.ptr q, .int zm, .int (-1)] s.b)
          (P206 R (HInv (storeMem m₀ s.b 4 zh) Eh) z₁ [.ptr q, .int zm, .int (wrapInt true 4 zh)]
            [.ptr q, .int zm, .int (-1)] s.b) 3 y psB MB log' ∧
          psB.Perm (psf ++ ps) ∧ PendsFired psf MB M' ∧ r = if y ≠ 0 then 1 else 0)) →
      I (.expr (w'.plug (.val (.int r) fp)) c k A stk M', log') →
      Reach (openLTS L E) I W Q (.expr (w'.plug (.val (.int r) fp)) c k A stk M', log')) :
    Reach (openLTS L E) I W Q (.expr (.src (cond206Next sbn l₁ l₂ l₃ l₄ l₅ l₆ lt lo lo' l lv₁ las₁ lcm lv las l0 lg lv' las' l0' lg' lc lc'
      H B1 ld₁ ld₂ ld₁' ld₂' la₁ la₂ la₃ la₁' la₂' la₃' lm₁ lm₂ lm₁' lm₂' lb lb' ln₁ ln₂)) c k A stk m₀, log) := by
  have hps : fc 0 < zn → z₁ = 0 → ∀ z : Int, ∀ M, AgreeBelow m₀' m₀ M → ∀ v ∈ [Val.ptr q, .int zm, .int z],
      Passable M v := by
    intro g z₀ z M hag v hv; simp at hv
    rcases hv with rfl | rfl | rfl
    · exact hpq g z₀ M hag
    · simp [Passable, Val.Indet]
    · simp [Passable, Val.Indet]
  have hna : ("active" : String) ≠ "split1" := by decide
  have hnm : ("m" : String) ≠ "split1" := by decide
  have hm₁ : ∀ {S' : List Scope} {v : SV}, IntSlot L A S' "m" zm → IntSlot L A (upd S' "split1" v) "m" zm := by
    rintro S' v ⟨t, ht, h1, h2, h3⟩; exact ⟨t, (look_upd_ne hnm).trans ht, h1, h2, h3⟩
  have hD1 : fc 0 < zn → OpReach L E I W Q A (.mk (.comma (asgI "split1" H lv₁ las₁) B1) tI .rvalue lcm)
      (fun M lg => M = m₀ ∧ lg = log)
      fun r ps M' lg' => ps = [] ∧ HInv (storeMem m₀ s.b 4 zh) Eh M' ∧ lg' = log ∧ r = z₁ := fun g => by
    obtain ⟨hK, hl, hlay, hlo⟩ := hsp g
    exact OpReach.asgCommaH hIK (hF.asgLInt hl hlay hlo (hH g)) (hF.notK hK hl) (hE₁ g) hf₁ (hB1 g)
  have hP₁ : fc 0 < zn → ∀ M₁, HInv (storeMem m₀ s.b 4 zh) Eh M₁ →
      (∃ m₁, FrB true L m₁ A (upd S "split1" (.int (wrapInt true 4 zh))) M₁ ∧ m₁.next = m₀'.next) ∧
        AgreeBelow m₀' m₀ M₁ := fun g M₁ hI₁ => by
    obtain ⟨-, hl, hlay, -⟩ := hsp g
    have hge : m₀'.next ≤ s.b := hF.slot_ge (lookL_mem hl).1
    obtain ⟨m₁, hF₁, -, hn₁, -⟩ := (hF.store hl hlay zh).heapInv hI₁
    refine ⟨⟨m₁, hF₁, hn₁⟩, fun b hb => ?_⟩
    rw [hI₁.blocks]
    exact storeMem_blocks_ne (by intro he; subst he; bomega)
  refine fix206G hT hstk hc hIK hF hD1 hP₁ hsp hS (fun g z => (hnx g z).2.1)
    (fun g z _ _ => FnG.src_var (hnx g z).1) (fun g z _ _ _ _ _ => FnG.src_var (hnx g z).1)
    hk₂ hk₃ (fun g z => hps g z _) (fun g z _ _ _ => hps g z _)
    ?_ ?_ hPM₁ hPM₃ hPA₂ hPA₃ hp hA hlen hn hI h
  · intro g z₀ M₁ _ m₁ hF'
    obtain ⟨-, -, hla, hlaya, hva, hloa, hm⟩ := hnx g z₀
    obtain ⟨-, hl, hlay, hlo⟩ := hsp g
    exact argVals_next hF' ((look_upd_ne hna).trans hla) hlaya hva hloa (hm₁ hm)
      (hF'.pureVal (look_upd_self (v := .int (wrapInt true 4 zh)) hl) hlay rfl hlo)
  · intro g z₀ _ _ _ _ z _ _ _ m₁ hF'
    obtain ⟨-, -, hla, hlaya, hva, hloa, hm⟩ := hnx g z₀
    exact argVals_next hF' ((look_upd_ne hna).trans ((look_upd_ne hna).trans hla)) hlaya hva hloa (hm₁ (hm₁ hm)) rfl
end

end VerifiedCC.Logic.VCG.Examples.CallEx
