/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.VCG.CallFrame
import TrackerTheorems.VCG.Examples.ReachGcdH

/-!
# The frame across a call: its premise met by a real callee

The call rules over the frame (`reach_vcg_callGStmt` and its twins) ask
for the callee's postcondition to give `KeepsOn M M' bs cs`. `gcd`'s body,
proved on the heap mode's frame (`gcdReachH`), returns with its caller's
memory kept (`KeepsH`, `FrB.ret`), and `KeepsOn.of_keepsH` turns that into
a `KeepsOn` with nothing written. So a `gcd` specification whose
postcondition states it is proved by the body, and it meets `hPK`.

The second example applies `reach_vcg_callGStmt` to such a callee: the
continuation gets the frame back over the call's return memory.
-/

namespace VerifiedCC.Logic.VCG.Examples

open VerifiedCC VerifiedCC.C VerifiedCC.Sem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast TrackerTheorems.Gcdkr
  TrackerTheorems.Run

/-- `gcd`'s body proves a postcondition giving `KeepsOn` of its caller's
memory, with nothing written. -/
theorem gcdReachKeepsOn {L : Linked} {E : EnvSpec} {u : Nat} (hT : L.target = Target.x86_64_linux)
    {I W Q : State × List Event → Prop} {K : BlockId → Prop} (hIK : IKeep I K) (x y : Nat) (hx : x < 2 ^ 64)
    (hy : y < 2 ^ 64) (m : Mem) (log : List Event) (stk : List Frame) (hok : MemOK m) (hK : ∀ b, K b → b < m.next)
    (hk : ∀ (k : Cont) m₂ (a' : Act), a'.fn = gDecl → KeepsOn m (m₂.freeAll k.scopes) [] [] →
      MemOK (m₂.freeAll k.scopes) → I (.ret (.int (Nat.gcd x y : Nat)) k a' stk m₂, log) →
      Reach (openLTS L E) I W Q (.ret (.int (Nat.gcd x y : Nat)) k a' stk m₂, log))
    (hI : I (.stmt gBody.body (.endBlock (List.range' m.next 2) .stop) (gAct u m.next) stk (gEntry L u m x y), log)) :
    Reach (openLTS L E) I W Q
      (.stmt gBody.body (.endBlock (List.range' m.next 2) .stop) (gAct u m.next) stk (gEntry L u m x y), log) :=
  gcdReachH hT hIK x y hx hy m log stk hok hK
    (fun k m₂ a' ha hkp hok' hI' => hk k m₂ a' ha (KeepsOn.of_keepsH hkp) hok' hI') hI

/-- `f(…);` of a callee whose postcondition gives `KeepsOn` (as `gcd`'s
does): `hPK` holds by that conjunct, and the continuation has the frame
over the return memory. -/
example {L : Linked} {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop} {log : List Event}
    {u : Nat} {sym : String} {d : FunctionDecl} {b : FunctionBody} {fty : FunType} {bg : BlockId}
    {es : Array Ast.Expr} {vs : List Val} {f : Ast.Expr} {gen : Bool} {ty : QualType} {cat : ValueCat} {l : SrcPos}
    {k : Cont} {stk : List Frame} {m₀ : Mem} {A : Act} {S : List Scope} {M : Mem}
    {Pre : List Event → List Val → Mem → Prop} {R : List Event → List Val → Mem → Val → List Event → Mem → Prop}
    (hF : FrB true L m₀ A S M)
    (hS : OpenSpec L E I W u d b Pre fun log vs m w log' M' => KeepsOn m M' [] [] ∧ R log vs m w log' M')
    (hstk : Internal stk) (hk : CallOK L A u sym d b fty bg es vs M) (hIK : IKeep I K) (hK : ∀ b, K b → b < m₀.next)
    (hI : I (.stmt (.expr (callGE f es fty gen ty cat l)) k A stk M, log)) (hpre : Pre log vs M)
    (hsc : ∀ w log' M', R log vs M w log' M' → ScalarVal w)
    (hfs : FnG ⟨L, A⟩ M bg f (.src f)) (hv : argVals ⟨L, A⟩ M es.toList = some vs)
    (h : ∀ w log' M', R log vs M w log' M' → ∀ cs, FrB true L (overlay m₀ M' [] cs) A (forget S []) M' →
      I (.stmt .null k A stk M', log') → Reach (openLTS L E) I W Q (.stmt .null k A stk M', log')) :
    Reach (openLTS L E) I W Q (.stmt (.expr (callGE f es fty gen ty cat l)) k A stk M, log) :=
  reach_vcg_callGStmt hF hS hstk hk hIK hK hI hpre (fun w log' M' hpo => hsc w log' M' hpo.2) hfs hv
    [] (fun _ _ _ hpo => ⟨[], hpo.1⟩)
    fun w log' M' _ hpo _ hF' hI' => h w log' M' hpo.2 _ hF' hI'

/-- `x = f(…);` for an integer slot `x`, of a callee whose postcondition
gives `KeepsOn` with nothing written and an integer result (as `gcd`'s
does): `hPK` and `hint` hold by those conjuncts, and the continuation has
the frame over the return memory with `x` holding the result. -/
example {L : Linked} {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop} {log : List Event}
    {u : Nat} {sym : String} {d : FunctionDecl} {b : FunctionBody} {fty : FunType} {bg : BlockId}
    {es : Array Ast.Expr} {vs : List Val} {f : Ast.Expr} {gen : Bool} {tyg ty t : QualType} {catg cat : ValueCat}
    {lg loc lx : SrcPos} {k : Cont} {stk : List Frame} {m₀ : Mem} {A : Act} {S : List Scope} {M : Mem}
    {x : String} {s : Slot} {n : Nat} {sg : Bool} {al : Nat}
    {Pre : List Event → List Val → Mem → Prop} {R : List Event → List Val → Mem → Val → List Event → Mem → Prop}
    (hF : FrB true L m₀ A S M) (hl : look S x = some s) (hlay : s.lay = .int n sg al)
    (hlo : LayOK L A t (.int n sg al))
    (hS : OpenSpec L E I W u d b Pre fun log vs m w log' M' =>
      KeepsOn m M' [] [] ∧ (∃ z : Int, w = .int z) ∧ R log vs m w log' M')
    (hstk : Internal stk) (hk : CallOK L A u sym d b fty bg es vs M) (hIK : IKeep I K) (hK : ∀ b, K b → b < m₀.next)
    (hI : I (.stmt (.expr (asgGE (.mk (.var (.local x)) t .lvalue lx) f es fty gen tyg catg lg ty cat loc)) k A stk M,
      log)) (hpre : Pre log vs M)
    (hfs : FnG ⟨L, A⟩ M bg f (.src f)) (hv : argVals ⟨L, A⟩ M es.toList = some vs)
    (h : ∀ (z : Int) log' M', R log vs M (.int z) log' M' → ∀ cs,
      FrB true L (overlay m₀ M' [] cs) A (upd (forget S []) x (.int (wrapInt sg n z))) (storeMem M' s.b n z) →
      I (.stmt .null k A stk (storeMem M' s.b n z), log') →
      Reach (openLTS L E) I W Q (.stmt .null k A stk (storeMem M' s.b n z), log')) :
    Reach (openLTS L E) I W Q
      (.stmt (.expr (asgGE (.mk (.var (.local x)) t .lvalue lx) f es fty gen tyg catg lg ty cat loc)) k A stk M,
        log) :=
  reach_vcg_asgCallGStmt hF hl hlay hlo hS hstk hk hIK hK hI hpre (fun _ _ _ hpo => hpo.2.1) hfs hv
    [] (fun _ _ _ hpo => ⟨[], hpo.1⟩)
    fun z log' M' _ hpo _ _ hF' hI' => h z log' M' hpo.2.2 _ hF' hI'

/-! ### A call that merges two ambiguity classes (v17 item 10)

`KeepsOn`'s `rep` and `choiceKept` are not vacuous: a callee whose run
merges the classes of `i` and `j` (`Mem.link`, as `SameObj.ambLink`
steps; `j`'s class unchosen, which `ambLink` asks of both) returns a memory `KeepsOn` of its caller's,
with nothing written. In the concrete memory below the classes of `0` and
`1` differ before the call and agree after it, and the choice made for
`2`'s class stays made. -/

/-- A merge into `i`'s class of an unchosen class is a call's effect writing nothing. -/
theorem KeepsOn.link {m : Mem} {i j : Nat} (hf : Mem.Fresh m)
    (hj : m.choiceOf j = none) : KeepsOn m (m.link i j) [] [] where
  next_le := Nat.le_refl _
  old _ _ _ := rfl
  shape _ hb := by cases hb
  dead b blk hb e := by rw [show (m.link i j).blocks b = none from hf b hb] at e; cases e
  priv b blk hb e := by rw [show (m.link i j).blocks b = none from hf b hb] at e; cases e
  fresh := hf
  clock_le := Nat.le_refl _
  ambNext_le := Nat.le_refl _
  choice _ _ e := e
  rep a c e := by simp only [Mem.link, e]
  choiceKept a c e := by
    simp only [Mem.choiceOf, Mem.link] at e hj ⊢
    split
    · rename_i h; rw [h] at e; rw [hj] at e; cases e
    · exact e
  cons := rfl
  rest := rfl

/-- The caller's memory: every identifier alone in its class, `2`'s class
chosen. -/
def linkM : Mem := { Mem.empty with ambChoice := fun k => if k = 2 then some true else none }

example : linkM.ambRep 0 ≠ linkM.ambRep 1 ∧ (linkM.link 0 1).ambRep 0 = (linkM.link 0 1).ambRep 1 ∧
    KeepsOn linkM (linkM.link 0 1) [] [] ∧ linkM.choiceOf 2 = some true ∧
    (linkM.link 0 1).choiceOf 2 = some true := by
  have hK : KeepsOn linkM (linkM.link 0 1) [] [] := KeepsOn.link (fun _ _ => rfl) (by decide)
  refine ⟨by decide, by decide, hK, by decide, hK.choiceKept 2 true (by decide)⟩

end VerifiedCC.Logic.VCG.Examples
