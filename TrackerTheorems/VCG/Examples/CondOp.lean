/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.NautyCanonIO.Program
import TrackerTheorems.VCG.CondOp
import TrackerTheorems.VCG.Examples.CallNest

/-!
# naugraph.c:80, `while ((pos = nextelement(pg,M,pos)) >= 0)` (`reach_vcg_whileOp`)

`isautom`'s inner loop (naugraph.c:80) tests a call-assignment: `pos` gets `nextelement`'s
value and the loop runs while it is `>= 0`.

* `while80_eq`: the loop in the frontend's tree of naugraph
  (`TrackerTheorems.NautyCanonIO.naugraph`, function 350, `isautom`; its body's statement 5, a
  block, its statement 1, the `for`, whose body is a block, its statement 2) is
  `.while (cond80 ..) B`, the condition compared in full (the designator
  `conv functionDecay (var (global "nextelement"))` of type `int (const set *, int, int)`, the
  arguments `conv pointerToPointer (lvalue pg)` to `const set *`, `lvalue M`, `lvalue pos`,
  the assignment to the `int` local `pos`, the comparison with `0`); only the source positions
  and the body `B` are left free.
* `asgCmp80`: the condition is an operand (`OpReach.asgCallCmp`), every premise from the frame
  (the slots `pg`, `M`, `pos`), `nextelement`'s block (`FnG.src_var`) and the callee's
  postcondition in the `KPost` form (it keeps the caller's memory and returns an integer).
* `fix80`: the loop (`reach_vcg_whileOp`): the store into `pos` is into the frame's slots
  (`AsgP.frX`), made before the test; the body runs at `0 ≤ z` and the loop ends at `z < 0`,
  `z` the call's value, both in the memory with `z` stored into `pos`, over the frame with
  `pos` holding `z` (`FrB.store`).
* `fix80_exit`: a callee that returns only negative values (`nextelement` on an empty set
  returns `-1`) leaves the loop: no premise about the body is needed.
-/

namespace VerifiedCC.Logic.VCG.Examples.CallEx

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast
  TrackerTheorems.Run

/-- `pg`, a `set *` slot, read and converted to `const set *`. -/
abbrev pgA (l₁ l₂ l₃ : SrcPos) : Ast.Expr :=
  .mk (.conv .pointerToPointer (.mk (.conv .lvalue (.mk (.var (.local "pg")) tPS .lvalue l₁) false false [])
    tPS .rvalue l₂) false false []) tPCS .rvalue l₃

/-- The arguments of naugraph.c:80's call, `(pg, M, pos)`. -/
abbrev args80 (la₁ la₂ la₃ lm₁ lm₂ lp₁ lp₂ : SrcPos) : Array Ast.Expr :=
  #[pgA la₁ la₂ la₃, rdI "m" lm₁ lm₂, rdI "pos" lp₁ lp₂]

/-- naugraph.c:80's condition, `(pos = nextelement(pg,M,pos)) >= 0`. -/
abbrev cond80 (ld₁ ld₂ la₁ la₂ la₃ lm₁ lm₂ lp₁ lp₂ lc lv las l0 lg : SrcPos) : Ast.Expr :=
  cmpI .ge (asgI "pos" (callGE (nextD ld₁ ld₂) (args80 la₁ la₂ la₃ lm₁ lm₂ lp₁ lp₂) nextFty false tI .rvalue lc)
    lv las) (cI 0 l0) lg

/-- `isautom`'s loop at naugraph.c:80 in the frontend's tree of naugraph (module
documentation). -/
def while80 : Option Stmt :=
  match TrackerTheorems.NautyCanonIO.naugraph.functions[350]? with
  | some d => if d.symbol = "isautom" then
      match d.body with
      | some b => match b.body with
        | .block _ ss => match ss[5]? with
          | some (Stmt.block _ ts) => match ts[1]? with
            | some (Stmt.for _ _ (Stmt.block _ us) _) => us[2]?
            | _ => none
          | _ => none
        | _ => none
      | none => none
    else none
  | none => none

set_option maxRecDepth 200000 in
/-- **The frontend's naugraph.c:80 is `while (cond80 ..) B`.** -/
theorem while80_eq : ∃ (ld₁ ld₂ la₁ la₂ la₃ lm₁ lm₂ lp₁ lp₂ lc lv las l0 lg : SrcPos) (B : Stmt),
    while80 = some (.while (cond80 ld₁ ld₂ la₁ la₂ la₃ lm₁ lm₂ lp₁ lp₂ lc lv las l0 lg) B) :=
  ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩

section
variable {L : Linked} {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop}
  {u : Nat} {sym : String} {d : FunctionDecl} {b : FunctionBody} {A : Act} {m₀' m₀ : Mem} {S : List Scope}
  {bg : BlockId} {Pre : List Event → List Val → Mem → Prop}
  {R : List Event → List Val → Mem → Val → List Event → Mem → Prop} {k : Cont} {stk : List Frame}
  {log : List Event}

/-- The arguments `(pg, M, pos)` over the frame. -/
theorem argVals80 {heap : Bool} {m₁ M : Mem} {S' : List Scope} {pa : Ptr} {zm zp : Int}
    (hF : FrB heap L m₁ A S' M) {sp : Slot} (hlg : look S' "pg" = some sp) (hlayg : sp.lay = .ptr)
    (hvg : sp.v = .ptr pa) (hlog : LayOK L A tPS .ptr) (hm : IntSlot L A S' "m" zm)
    (hp : IntSlot L A S' "pos" zp) {la₁ la₂ la₃ lm₁ lm₂ lp₁ lp₂ : SrcPos} :
    argVals ⟨L, A⟩ M (args80 la₁ la₂ la₃ lm₁ lm₂ lp₁ lp₂).toList = some [.ptr pa, .int zm, .int zp] := by
  have hpa : ptrVal ⟨L, A⟩ M (pgA la₁ la₂ la₃) = some pa := by
    have hin : ptrVal ⟨L, A⟩ M (.mk (.conv .lvalue (.mk (.var (.local "pg")) tPS .lvalue la₁) false false [])
      tPS .rvalue la₂) = some pa := hF.ptrVal hlg hlayg hvg hlog
    simp only [ptrVal] at hin ⊢
    rw [hin]
    rfl
  simp only [argVals, argVal_of_ptrVal hpa, argVal_of_pureVal (hm.pv hF lm₁ lm₂),
    argVal_of_pureVal (hp.pv hF lp₁ lp₂)]

/-- **`(x = f(es)) >= 0` is an operand** (`OpReach.asgCallCmp`), `x` any `int` slot of the
frame (`DispG.asgCmpOp`, there `split1`). -/
theorem DispG.asgCmpOpX {f : Ast.Expr} {es : Array Ast.Expr} {vs : List Val} {fty : FunType}
    (hD : DispG L A m₀' m₀ S f bg es vs fty u sym d b)
    (hS : OpenSpec L E I W u d b Pre (KPost R)) (hIK : IKeep I K) (hK : ∀ b, K b → b < m₀'.next)
    {log₀ : List Event} (hpre : Pre log₀ vs m₀) {x : String}
    {s : Slot} (hl : look S x = some s) (hlay : s.lay = .int 4 true 4) (hlo : LayOK L A tI (.int 4 true 4))
    {gen : Bool} {lc lv las l0 lg : SrcPos} :
    OpReach L E I W Q A (cmpI .ge (asgI x (callGE f es fty gen tI .rvalue lc) lv las) (cI 0 l0) lg)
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

/-- The store `AsgP` leaves pending is into the frame's slots (`AsgP.fr`, any `int` slot). -/
theorem AsgP.frX {vs : List Val} (hF : FrB true L m₀' A S m₀) (hK : ∀ b, K b → b < m₀'.next)
    {log₀ : List Event} {x : String} {s : Slot} (hl : look S x = some s) (hlay : s.lay = .int 4 true 4)
    (hlo : LayOK L A tI (.int 4 true 4)) :
    ∀ r ps M' log', AsgP R log₀ vs m₀ s.b r ps M' log' → PendsFr L A K ps M' := by
  rintro r ps M' log' ⟨Mr, z, hpo, hok, -, h⟩
  obtain ⟨m₁, hn, -, hF'⟩ := hF.overwrite_keep hpo.1 (by simp) hok
  have hK' : ∀ b, K b → b < m₁.next := by rw [hn]; exact hK
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, hpf⟩
  · exact hF'.pendsFr hK' hl 4 z
  · obtain ⟨rfl, -⟩ := asgPend_fired (s := true) hpf (hF'.asgVar hl hlay hlo (l := default)).cell
    exact PendsFr.nil (hF'.store hl hlay z) hK'

/-- **The memory and the frame once `AsgP`'s store is made** (`AsgP.fired`, any `int` slot):
the store of the call's value `z` into the return memory, `x` holding `z` in the frame. -/
theorem AsgP.firedX {vs : List Val} (hF : FrB true L m₀' A S m₀) {log₀ : List Event} {x : String}
    {s : Slot} (hl : look S x = some s) (hlay : s.lay = .int 4 true 4)
    (hlo : LayOK L A tI (.int 4 true 4)) {r : Int} {ps : List PendStore} {M' M₁ : Mem} {log' : List Event}
    (h : AsgP R log₀ vs m₀ s.b r ps M' log') (hpf : PendsFired ps M' M₁) :
    ∃ Mr z, KPost R log₀ vs m₀ (.int z) log' Mr ∧ MemOK Mr ∧ r = (if cmpNum .ge z 0 then 1 else 0) ∧
      M₁ = storeMem Mr s.b 4 z ∧
      ∃ m₁ : Mem, m₁.next = m₀'.next ∧ FrB true L m₁ A (upd S x (.int (wrapInt true 4 z))) M₁ := by
  obtain ⟨Mr, z, hpo, hok, hr, h⟩ := h
  obtain ⟨m₁, hn, -, hF'⟩ := hF.overwrite_keep hpo.1 (by simp) hok
  have hc := (hF'.asgVar hl hlay hlo (l := default)).cell
  have hM₁ : M₁ = storeMem Mr s.b 4 z := by
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, hpf'⟩
    · exact (asgPend_fired (s := true) hpf hc).1
    · rw [hpf.nil_eq]; exact (asgPend_fired (s := true) hpf' hc).1
  subst hM₁
  exact ⟨Mr, z, hpo, hok, hr, rfl, m₁, hn, hF'.store hl hlay z⟩

/-- **naugraph.c:80's condition is an operand**: `asgCmpOpX` with `nextelement`'s block as the
designator's value and the arguments from the slots `pg`, `M` and `pos`. -/
theorem asgCmp80 (hrb : refBlock ⟨L, A⟩ (.global "nextelement" none) = some bg)
    (hS : OpenSpec L E I W u d b Pre (KPost R)) (hIK : IKeep I K) (hK : ∀ b, K b → b < m₀'.next)
    (hF : FrB true L m₀' A S m₀)
    {s : Slot} (hl : look S "pos" = some s) (hlay : s.lay = .int 4 true 4) (hlo : LayOK L A tI (.int 4 true 4))
    {zp : Int} (hvp : s.v = .int zp)
    {sp : Slot} {pa : Ptr} (hlg : look S "pg" = some sp) (hlayg : sp.lay = .ptr) (hvg : sp.v = .ptr pa)
    (hlog : LayOK L A tPS .ptr) {zm : Int} (hm : IntSlot L A S "m" zm)
    {ld₁ ld₂ la₁ la₂ la₃ lm₁ lm₂ lp₁ lp₂ lc lv las l0 lg : SrcPos}
    (hk : CallOK L A u sym d b nextFty bg (args80 la₁ la₂ la₃ lm₁ lm₂ lp₁ lp₂) [.ptr pa, .int zm, .int zp] m₀)
    {log₀ : List Event} (hpre : Pre log₀ [.ptr pa, .int zm, .int zp] m₀) :
    OpReach L E I W Q A (cond80 ld₁ ld₂ la₁ la₂ la₃ lm₁ lm₂ lp₁ lp₂ lc lv las l0 lg)
      (fun M log => M = m₀ ∧ log = log₀) (AsgP R log₀ [.ptr pa, .int zm, .int zp] m₀ s.b) :=
  DispG.asgCmpOpX ⟨FnG.src_var hrb, hF, argVals80 hF hlg hlayg hvg hlog hm ⟨s, hl, hlay, hvp, hlo⟩, hk⟩
    hS hIK hK hpre hl hlay hlo

/-- **naugraph.c:80, `while ((pos = nextelement(pg,M,pos)) >= 0) B`** (`reach_vcg_whileOp`):
every run either stays in `W` or the call returns `z` in `Mr` (its postcondition `KPost R`),
`z` is stored into `pos`, and the body runs at `0 ≤ z`, the loop ends at `z < 0`, in
`storeMem Mr pos 4 z`, over the frame with `pos` holding `z`. -/
theorem fix80 (hrb : refBlock ⟨L, A⟩ (.global "nextelement" none) = some bg)
    (hS : OpenSpec L E I W u d b Pre (KPost R)) (hstk : Internal stk) (hIK : IKeep I K)
    (hK : ∀ b, K b → b < m₀'.next) (hF : FrB true L m₀' A S m₀)
    {s : Slot} (hl : look S "pos" = some s) (hlay : s.lay = .int 4 true 4) (hlo : LayOK L A tI (.int 4 true 4))
    {zp : Int} (hvp : s.v = .int zp)
    {sp : Slot} {pa : Ptr} (hlg : look S "pg" = some sp) (hlayg : sp.lay = .ptr) (hvg : sp.v = .ptr pa)
    (hlog : LayOK L A tPS .ptr) {zm : Int} (hm : IntSlot L A S "m" zm)
    {ld₁ ld₂ la₁ la₂ la₃ lm₁ lm₂ lp₁ lp₂ lc lv las l0 lg : SrcPos} {B : Stmt}
    (hk : CallOK L A u sym d b nextFty bg (args80 la₁ la₂ la₃ lm₁ lm₂ lp₁ lp₂) [.ptr pa, .int zm, .int zp] m₀)
    (hpre : Pre log [.ptr pa, .int zm, .int zp] m₀)
    (hI : I (.stmt (.while (cond80 ld₁ ld₂ la₁ la₂ la₃ lm₁ lm₂ lp₁ lp₂ lc lv las l0 lg) B) k A stk m₀, log))
    (ht : ∀ z log' Mr (m₁ : Mem), KPost R log [.ptr pa, .int zm, .int zp] m₀ (.int z) log' Mr → MemOK Mr →
      m₁.next = m₀'.next → FrB true L m₁ A (upd S "pos" (.int (wrapInt true 4 z))) (storeMem Mr s.b 4 z) →
      0 ≤ z →
      I (.stmt B (.loopWhile (cond80 ld₁ ld₂ la₁ la₂ la₃ lm₁ lm₂ lp₁ lp₂ lc lv las l0 lg) B k) A stk
        (storeMem Mr s.b 4 z), log') →
      Reach (openLTS L E) I W Q (.stmt B (.loopWhile (cond80 ld₁ ld₂ la₁ la₂ la₃ lm₁ lm₂ lp₁ lp₂ lc lv las l0 lg)
        B k) A stk (storeMem Mr s.b 4 z), log'))
    (hf : ∀ z log' Mr (m₁ : Mem), KPost R log [.ptr pa, .int zm, .int zp] m₀ (.int z) log' Mr → MemOK Mr →
      m₁.next = m₀'.next → FrB true L m₁ A (upd S "pos" (.int (wrapInt true 4 z))) (storeMem Mr s.b 4 z) →
      z < 0 → I (.stmt .null k A stk (storeMem Mr s.b 4 z), log') →
      Reach (openLTS L E) I W Q (.stmt .null k A stk (storeMem Mr s.b 4 z), log')) :
    Reach (openLTS L E) I W Q
      (.stmt (.while (cond80 ld₁ ld₂ la₁ la₂ la₃ lm₁ lm₂ lp₁ lp₂ lc lv las l0 lg) B) k A stk m₀, log) := by
  refine reach_vcg_whileOp hIK hstk (asgCmp80 hrb hS hIK hK hF hl hlay hlo hvp hlg hlayg hvg hlog hm hk hpre)
    ⟨rfl, rfl⟩ (AsgP.frX hF hK hl hlay hlo) hI (fun r ps M' log' M₁ hP hpf hr hI' => ?_)
    (fun r ps M' log' M₁ hP hpf hr hI' => ?_)
  · obtain ⟨Mr, z, hpo, hok, rfl, rfl, m₁, hn, hF'⟩ := AsgP.firedX hF hl hlay hlo hP hpf
    have hz : 0 ≤ z := by
      rcases Int.lt_or_le z 0 with hz | hz
      · simp [cmpNum, Int.not_le.mpr hz] at hr
      · exact hz
    exact ht z log' Mr m₁ hpo hok hn hF' hz hI'
  · obtain ⟨Mr, z, hpo, hok, rfl, rfl, m₁, hn, hF'⟩ := AsgP.firedX hF hl hlay hlo hP hpf
    have hz : z < 0 := by
      rcases Int.lt_or_le z 0 with hz | hz
      · exact hz
      · simp [cmpNum, hz] at hr
    exact hf z log' Mr m₁ hpo hok hn hF' hz hI'

/-- **A callee that returns only negative values leaves the loop** (`fix80`): the body's
premise is discharged by the postcondition, so only the exit is asked for. -/
theorem fix80_exit (hrb : refBlock ⟨L, A⟩ (.global "nextelement" none) = some bg)
    (hS : OpenSpec L E I W u d b Pre (KPost R)) (hstk : Internal stk) (hIK : IKeep I K)
    (hK : ∀ b, K b → b < m₀'.next) (hF : FrB true L m₀' A S m₀)
    {s : Slot} (hl : look S "pos" = some s) (hlay : s.lay = .int 4 true 4) (hlo : LayOK L A tI (.int 4 true 4))
    {zp : Int} (hvp : s.v = .int zp)
    {sp : Slot} {pa : Ptr} (hlg : look S "pg" = some sp) (hlayg : sp.lay = .ptr) (hvg : sp.v = .ptr pa)
    (hlog : LayOK L A tPS .ptr) {zm : Int} (hm : IntSlot L A S "m" zm)
    {ld₁ ld₂ la₁ la₂ la₃ lm₁ lm₂ lp₁ lp₂ lc lv las l0 lg : SrcPos} {B : Stmt}
    (hk : CallOK L A u sym d b nextFty bg (args80 la₁ la₂ la₃ lm₁ lm₂ lp₁ lp₂) [.ptr pa, .int zm, .int zp] m₀)
    (hpre : Pre log [.ptr pa, .int zm, .int zp] m₀)
    (hneg : ∀ z log' Mr, R log [.ptr pa, .int zm, .int zp] m₀ (.int z) log' Mr → z < 0)
    (hI : I (.stmt (.while (cond80 ld₁ ld₂ la₁ la₂ la₃ lm₁ lm₂ lp₁ lp₂ lc lv las l0 lg) B) k A stk m₀, log))
    (hf : ∀ z log' Mr, R log [.ptr pa, .int zm, .int zp] m₀ (.int z) log' Mr →
      I (.stmt .null k A stk (storeMem Mr s.b 4 z), log') →
      Reach (openLTS L E) I W Q (.stmt .null k A stk (storeMem Mr s.b 4 z), log')) :
    Reach (openLTS L E) I W Q
      (.stmt (.while (cond80 ld₁ ld₂ la₁ la₂ la₃ lm₁ lm₂ lp₁ lp₂ lc lv las l0 lg) B) k A stk m₀, log) :=
  fix80 hrb hS hstk hIK hK hF hl hlay hlo hvp hlg hlayg hvg hlog hm hk hpre hI
    (fun z log' Mr _ hpo _ _ _ hz _ => absurd (hneg z log' Mr hpo.2.2) (Int.not_lt.mpr hz))
    (fun z log' Mr _ hpo _ _ _ _ hI' => hf z log' Mr hpo.2.2 hI')

end

end VerifiedCC.Logic.VCG.Examples.CallEx
