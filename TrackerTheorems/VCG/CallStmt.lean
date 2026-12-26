/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.VCG.CallSpec

/-!
# Statements that are a call

The statements of a call `f(e₁, …, eₙ)` (`callGE`, through a
designator `FnG` accepts) of a callee with a specification, each as an `Exec`
rule for a `SilentSpec` callee and a `Reach` rule for an `OpenSpec` one:

* `f(…);` (`exec_callGStmt`, `reach_callGStmt`): the value discarded;
* `return f(…);` (`exec_retCallG`, `reach_retCallG`): an integer value,
  returned;
* `T x = f(…);` (`exec_initCallG`, `reach_initCallG`), `x` an integer
  object: the value stored in its cell (C17 6.7.9p11), which every memory
  of the callee's return leaves readable. As for lvcc's
  `exec_initPtrCallH`, the initializer is the bare call, of `x`'s type
  (no conversion in the AST).

In each, the continuation is given every return the callee's
postcondition allows, the memory sound.
-/

namespace VerifiedCC.Logic.VCG

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast
  TrackerTheorems.Run

section
variable {L : Linked} {E : EnvSpec} {log : List Event} {a : Act} {u : Nat} {sym : String}
  {d : FunctionDecl} {b : FunctionBody} {fty : FunType} {bg : BlockId} {es : Array Ast.Expr} {vs : List Val}
  {f : Ast.Expr} {gen : Bool} {ty : QualType} {cat : ValueCat} {l : SrcPos} {k : Cont} {stk : List Frame} {m₀ : Mem}

/-! ### Silent callees -/

section
variable {Q : State → Prop} {Pre : List Val → Mem → Prop} {Post : List Val → Mem → Val → Mem → Prop}

/-- **`f(…);`**, `f` with a silent specification. -/
theorem exec_callGStmt (hS : SilentSpec L E u d b Pre Post) (hk : CallOK L a u sym d b fty bg es vs m₀)
    (hpre : Pre vs m₀) (hsc : ∀ w M, Post vs m₀ w M → ScalarVal w) (hfs : FnG ⟨L, a⟩ m₀ bg f (.src f))
    (hv : argVals ⟨L, a⟩ m₀ es.toList = some vs)
    (h : ∀ w M, Post vs m₀ w M → MemOK M → Exec L E log Q (.stmt .null k a stk M)) :
    Exec L E log Q (.stmt (.expr (callGE f es fty gen ty cat l)) k a stk m₀) :=
  only_exprS.exec <| exec_callG notAsm_discard hS hk hpre hsc hfs hv fun w M _ hpo hok _ =>
    only_discardV.exec (h w M hpo hok)

/-- **`return f(…);`**, `f` with a silent specification returning
integers. -/
theorem exec_retCallG (hS : SilentSpec L E u d b Pre Post) (hk : CallOK L a u sym d b fty bg es vs m₀)
    (hpre : Pre vs m₀) (hint : ∀ w M, Post vs m₀ w M → ∃ z : Int, w = .int z)
    (hfs : FnG ⟨L, a⟩ m₀ bg f (.src f)) (hv : argVals ⟨L, a⟩ m₀ es.toList = some vs)
    (h : ∀ (z : Int) M, Post vs m₀ (.int z) M → MemOK M → Exec L E log Q (.ret (.int z) k a stk M)) :
    Exec L E log Q (.stmt (.ret (some (callGE f es fty gen ty cat l))) k a stk m₀) := by
  refine only_retSome.exec <| exec_callG notAsm_ret hS hk hpre
    (fun w M hpo => by obtain ⟨z, rfl⟩ := hint w M hpo; exact .int z) hfs hv fun w M _ hpo hok _ => ?_
  obtain ⟨z, rfl⟩ := hint w M hpo
  exact only_retV.exec (h z M hpo hok)

/-- **`T x = f(…);`**, `x` an integer object whose cell is `b₀` (its
access `(.int n s, al)`), `f` with a silent specification returning
integers and leaving the cell readable. -/
theorem exec_initCallG {x : String} {b₀ : BlockId} {lv : LocalVar} {n : Nat} {sg : Bool} {al : Nat}
    (hS : SilentSpec L E u d b Pre Post) (hk : CallOK L a u sym d b fty bg es vs m₀)
    (hpre : Pre vs m₀) (hint : ∀ w M, Post vs m₀ w M → ∃ z : Int, w = .int z)
    (hfs : FnG ⟨L, a⟩ m₀ bg f (.src f)) (hv : argVals ⟨L, a⟩ m₀ es.toList = some vs)
    (hb : a.locals x = some b₀) (hlv : a.localVar x = some lv) (hcomp : holdsComp lv.type.ty = false)
    (hbf : bfSubobject L.target (L.comps a.unit) (L.enums a.unit) lv.type [] = none)
    (hacc : accessOf L.target (L.enums a.unit) lv.type = some (.int n sg, al)) (hvol : lv.type.quals.volatile = false)
    (hcb : ∀ w M, Post vs m₀ w M → ReadAt M b₀ 0 n al)
    (h : ∀ (z : Int) M, Post vs m₀ (.int z) M → MemOK M → Exec L E log Q (.stmt .null k a stk (storeMem M b₀ n z))) :
    Exec L E log Q (.stmt (.init x #[.store #[] (callGE f es fty gen ty cat l)]) k a stk m₀) := by
  refine exec_initEnter hb hlv hcomp hbf <| exec_callG notAsm_init hS hk hpre
    (fun w M hpo => by obtain ⟨z, rfl⟩ := hint w M hpo; exact .int z) hfs hv fun w M _ hpo hok _ => ?_
  obtain ⟨z, rfl⟩ := hint w M hpo
  exact exec_initValInt hcomp hacc hvol (hcb _ _ hpo) (h z M hpo hok)
end

/-! ### Open callees -/

section
variable {I W Q : State × List Event → Prop} {K : BlockId → Prop} {Pre : List Event → List Val → Mem → Prop}
  {Post : List Event → List Val → Mem → Val → List Event → Mem → Prop}

/-- **A declaration with one initialiser, entered** (`exec_initEnter`),
under an invariant `I` kept by a change of no memory. -/
theorem reach_initEnter {x : String} {e : Ast.Expr} {b₀ : BlockId} {lv : LocalVar} (hIK : IKeep I K)
    (hb : a.locals x = some b₀) (hlv : a.localVar x = some lv) (hcomp : holdsComp lv.type.ty = false)
    (hbf : bfSubobject L.target (L.comps a.unit) (L.enums a.unit) lv.type [] = none)
    (hI : I (.stmt (.init x #[.store #[] e]) k a stk m₀, log))
    (h : Reach (openLTS L E) I W Q (.expr (.src e) (.init b₀ 0 lv.type) (.initRest b₀ lv.type [] k) a stk m₀, log)) :
    Reach (openLTS L E) I W Q (.stmt (.init x #[.store #[] e]) k a stk m₀, log) := by
  have hbf' : bfSubobject L.target (L.comps a.unit) (L.enums a.unit) lv.type (#[] : Array SubobjectStep).toList = none := hbf
  refine reach_det hI (.initS hb hlv (.inl hcomp)) ?_ ?_
  · intro l st hs
    cases hs with
    | initS hb' hlv' => rw [hb] at hb'; cases hb'; rw [hlv] at hlv'; cases hlv'; exact ⟨rfl, rfl⟩
    | initAgg hb' hlv' hc' => rw [hlv] at hlv'; cases hlv'; simp [hcomp] at hc'
  have hsub : subobject L.target (L.comps a.unit) (L.enums a.unit) lv.type (#[] : Array SubobjectStep).toList = some (0, lv.type) := rfl
  have hiv : inheritVol (L.comps a.unit) lv.type (#[] : Array SubobjectStep).toList lv.type = lv.type := by
    simp [inheritVol, inheritsVol, volAbove]
  refine reach_det (hIK.same rfl rfl hI) (.initStore hsub) ?_ (by rw [hiv]; exact h)
  intro l st hs
  cases hs with
  | initStore hs' => rw [hsub] at hs'; cases hs'; exact ⟨rfl, rfl⟩
  | initStoreBF hs' => rw [hbf'] at hs'; cases hs'

/-- **An integer initialiser's value stored** (`exec_initValInt`), into a
block not protected, under an invariant `I` kept by such a store. -/
theorem reach_initValInt {b₀ : BlockId} {ty : QualType} {n : Nat} {sg : Bool} {al : Nat} {v : Int} {fp : Footprint}
    (hIK : IKeep I K) (hk : ¬ K b₀) (hcomp : holdsComp ty.ty = false)
    (hacc : accessOf L.target (L.enums a.unit) ty = some (.int n sg, al))
    (hvol : ty.quals.volatile = false) (hc : ReadAt m₀ b₀ 0 n al)
    (hI : I (.expr (.val (.int v) fp) (.init b₀ 0 ty) (.initRest b₀ ty [] k) a stk m₀, log))
    (h : Reach (openLTS L E) I W Q (.stmt .null k a stk (storeMem m₀ b₀ n v), log)) :
    Reach (openLTS L E) I W Q (.expr (.val (.int v) fp) (.init b₀ 0 ty) (.initRest b₀ ty [] k) a stk m₀, log) := by
  have hinit := initialise_cellAt (s := sg) hc v
  refine reach_det hI (.initV hacc hvol hinit) ?_ ?_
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
  refine reach_det (hIK _ _ log m₀ _ rfl rfl (Kept.storeMem hk _ _) hI) .initNil
    (by intro l st hs; cases hs <;> simp_all) h

/-- **`f(…);`**, `f` with an open specification, under its invariant `I`
(`reach_callG`). -/
theorem reach_callGStmt (hS : OpenSpec L E I W u d b Pre Post) (hstk : Internal stk) (hk : CallOK L a u sym d b fty bg es vs m₀)
    (hIK : IKeep I K) (hK : ∀ b, K b → b < m₀.next)
    (hI : I (.stmt (.expr (callGE f es fty gen ty cat l)) k a stk m₀, log))
    (hpre : Pre log vs m₀) (hsc : ∀ w log' M, Post log vs m₀ w log' M → ScalarVal w)
    (hfs : FnG ⟨L, a⟩ m₀ bg f (.src f)) (hv : argVals ⟨L, a⟩ m₀ es.toList = some vs)
    (h : ∀ w log' M, Post log vs m₀ w log' M → MemOK M → I (.stmt .null k a stk M, log') →
      Reach (openLTS L E) I W Q (.stmt .null k a stk M, log')) :
    Reach (openLTS L E) I W Q (.stmt (.expr (callGE f es fty gen ty cat l)) k a stk m₀, log) :=
  Only.reachK only_exprS hI <| reach_callG notAsm_discard hstk hS hk hIK hK (hIK.same rfl rfl hI) hpre hsc hfs hv
    fun w log' M _ hpo hok _ hI' =>
      Only.reachK only_discardV hI' (h w log' M hpo hok (hIK.same rfl rfl hI'))

/-- **`return f(…);`**, `f` with an open specification returning
integers, under its invariant `I`. -/
theorem reach_retCallG (hS : OpenSpec L E I W u d b Pre Post) (hstk : Internal stk) (hk : CallOK L a u sym d b fty bg es vs m₀)
    (hIK : IKeep I K) (hK : ∀ b, K b → b < m₀.next)
    (hI : I (.stmt (.ret (some (callGE f es fty gen ty cat l))) k a stk m₀, log))
    (hpre : Pre log vs m₀) (hint : ∀ w log' M, Post log vs m₀ w log' M → ∃ z : Int, w = .int z)
    (hfs : FnG ⟨L, a⟩ m₀ bg f (.src f)) (hv : argVals ⟨L, a⟩ m₀ es.toList = some vs)
    (h : ∀ (z : Int) log' M, Post log vs m₀ (.int z) log' M → MemOK M → I (.ret (.int z) k a stk M, log') →
      Reach (openLTS L E) I W Q (.ret (.int z) k a stk M, log')) :
    Reach (openLTS L E) I W Q (.stmt (.ret (some (callGE f es fty gen ty cat l))) k a stk m₀, log) := by
  refine Only.reachK only_retSome hI <| reach_callG notAsm_ret hstk hS hk hIK hK (hIK.same rfl rfl hI) hpre
    (fun w log' M hpo => by obtain ⟨z, rfl⟩ := hint w log' M hpo; exact .int z) hfs hv
    fun w log' M _ hpo hok _ hI' => ?_
  obtain ⟨z, rfl⟩ := hint w log' M hpo
  exact Only.reachK only_retV hI' (h z log' M hpo hok (hIK.same rfl rfl hI'))

/-- **`T x = f(…);`**, `x` an integer object in a block not protected,
`f` with an open specification, under its invariant `I`: as
`exec_initCallG`. -/
theorem reach_initCallG {x : String} {b₀ : BlockId} {lv : LocalVar} {n : Nat} {sg : Bool} {al : Nat}
    (hS : OpenSpec L E I W u d b Pre Post) (hstk : Internal stk) (hk : CallOK L a u sym d b fty bg es vs m₀)
    (hIK : IKeep I K) (hK : ∀ b, K b → b < m₀.next) (hkb : ¬ K b₀)
    (hI : I (.stmt (.init x #[.store #[] (callGE f es fty gen ty cat l)]) k a stk m₀, log))
    (hpre : Pre log vs m₀) (hint : ∀ w log' M, Post log vs m₀ w log' M → ∃ z : Int, w = .int z)
    (hfs : FnG ⟨L, a⟩ m₀ bg f (.src f)) (hv : argVals ⟨L, a⟩ m₀ es.toList = some vs)
    (hb : a.locals x = some b₀) (hlv : a.localVar x = some lv) (hcomp : holdsComp lv.type.ty = false)
    (hbf : bfSubobject L.target (L.comps a.unit) (L.enums a.unit) lv.type [] = none)
    (hacc : accessOf L.target (L.enums a.unit) lv.type = some (.int n sg, al)) (hvol : lv.type.quals.volatile = false)
    (hcb : ∀ w log' M, Post log vs m₀ w log' M → ReadAt M b₀ 0 n al)
    (h : ∀ (z : Int) log' M, Post log vs m₀ (.int z) log' M → MemOK M →
      I (.stmt .null k a stk (storeMem M b₀ n z), log') →
      Reach (openLTS L E) I W Q (.stmt .null k a stk (storeMem M b₀ n z), log')) :
    Reach (openLTS L E) I W Q (.stmt (.init x #[.store #[] (callGE f es fty gen ty cat l)]) k a stk m₀, log) := by
  refine reach_initEnter hIK hb hlv hcomp hbf hI <| reach_callG notAsm_init hstk hS hk hIK hK (hIK.same rfl rfl hI) hpre
    (fun w log' M hpo => by obtain ⟨z, rfl⟩ := hint w log' M hpo; exact .int z) hfs hv
    fun w log' M _ hpo hok _ hI' => ?_
  obtain ⟨z, rfl⟩ := hint w log' M hpo
  exact reach_initValInt hIK hkb hcomp hacc hvol (hcb _ _ _ hpo) hI'
    (h z log' M hpo hok (hIK _ _ log' M _ rfl rfl (Kept.storeMem hkb _ _) hI'))
end

end

end VerifiedCC.Logic.VCG
