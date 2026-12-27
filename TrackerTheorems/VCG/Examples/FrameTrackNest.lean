/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.NautyCanonIO.Program
import TrackerTheorems.VCG.FrameTrack

/-!
# `if (!putbyte(e)) return 1;` over the tracked frame (`reach_vcgT_nestG`)

* `put87_eq`: canonio.c:87, `if (!putbyte(h[i] >> (8 * k))) return 1;`, in the frontend's
  tree of canonio (`TrackerTheorems.NautyCanonIO.canonio`, function 378, `main`; its body's
  statement 27, a block, its statement 1, a `for`, whose body is a block, its statement 1, a
  `for`, whose body is the `if`): the condition is `!` of the direct call of `putbyte`
  (`int (unsigned long)`) with one argument, the then-branch `return 1;`, no else-branch.
  The argument and the source positions are free, but the condition's position is on line
  87 (so the path does not select line 84's statement, which has the same shape).
* `fixPut87`: that condition, for an argument `argVals` evaluates (with no side effects; the
  call run is `CallRun.pure`), over the tracked frame (`FrT`): the condition's value is `1`
  exactly when `putbyte` returned `0`, at the return memory. The frame tracks every block it
  tracked before, plus the blocks the call created; of the blocks it tracked before, those
  outside the call's footprint `bs` are as they were in the old ghost.
-/

namespace VerifiedCC.Logic.VCG.Examples.FrameTrackNestEx

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast
  TrackerTheorems.Run

/-- `int`, as the frontend writes it. -/
abbrev tI : QualType := .mk (.int .int) {} none
/-- `unsigned long`. -/
abbrev tUL : QualType := .mk (.int .ulong) {} none
/-- `putbyte`'s type, `int (unsigned long)`, prototyped. -/
abbrev putFty : FunType := .mk tI [tUL] false true
/-- `putbyte` decayed to a pointer to its function. -/
abbrev putF (l : SrcPos) : Ast.Expr :=
  .mk (.conv .functionDecay (.mk (.var (.global "putbyte" none)) (.mk (.function putFty) {} none) .lvalue l)
    false false []) (.mk (.pointer (.mk (.function putFty) {} none)) {} none) .rvalue l
/-- `!putbyte(arg)`. -/
abbrev notPut (arg : Ast.Expr) (lf l₁ l₂ : SrcPos) : Ast.Expr :=
  .mk (.logNot (callGE (putF lf) #[arg] putFty false tI .rvalue l₁)) tI .rvalue l₂

/-- The statement at canonio.c:87 in the frontend's tree of canonio (module documentation). -/
def put87 : Option Stmt :=
  match TrackerTheorems.NautyCanonIO.canonio.functions[378]? with
  | some d => if d.symbol = "main" then
      match d.body with
      | some b => match b.body with
        | .block _ ss => match ss[27]? with
          | some (Stmt.block _ ts) => match ts[1]? with
            | some (Stmt.for _ _ (Stmt.block _ us) _) => match us[1]? with
              | some (Stmt.for _ _ s _) => some s
              | _ => none
            | _ => none
          | _ => none
        | _ => none
      | none => none
    else none
  | none => none

set_option maxRecDepth 200000 in
/-- **The frontend's canonio.c:87 is `if (!putbyte(arg)) return 1;`**, its condition on line 87. -/
theorem put87_eq : ∃ (arg : Ast.Expr) (lf l₁ l₂ l₃ : SrcPos),
    put87 = some (.ite (notPut arg lf l₁ l₂) (.ret (some (.mk (.intConst 1) tI .rvalue l₃))) .null) ∧
      l₂.line = 87 :=
  ⟨_, _, _, _, _, rfl, rfl⟩

section
variable {L : Linked} {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop} {log : List Event}
  {u : Nat} {sym : String} {d : FunctionDecl} {b : FunctionBody} {bg : BlockId}
  {c : ExprCont} {k : Cont} {stk : List Frame} {m₀' m₀ G : Mem} {A : Act} {S : List Scope} {T : List BlockId}

/-- **`!putbyte(arg)` over the tracked frame**, `putbyte` of any open specification whose
results are integers and whose footprint is `bs`: the value is `1` exactly when the call
returned `0`. -/
theorem fixPut87 (hF : FrT true L m₀' A S m₀ G T) {arg : Ast.Expr} {lf l₁ l₂ : SrcPos} {vs : List Val}
    (hfs : FnG ⟨L, A⟩ m₀ bg (putF lf) (.src (putF lf))) (hv : argVals ⟨L, A⟩ m₀ [arg] = some vs)
    {Pre : List Event → List Val → Mem → Prop} {Post : List Event → List Val → Mem → Val → List Event → Mem → Prop}
    (hS : OpenSpec L E I W u d b Pre Post) (hstk : Internal stk) (hc : NotAsm c)
    (hk : CallOK L A u sym d b putFty bg #[arg] vs m₀) (hIK : IKeep I K) (hK : ∀ b, K b → b < m₀'.next)
    (hpre : Pre log vs m₀) (hint : ∀ w log' M, Post log vs m₀ w log' M → ∃ z : Int, w = .int z)
    (bs : List BlockId) (hPK : ∀ w log' M, Post log vs m₀ w log' M → ∃ cs, KeepsOn m₀ M bs cs)
    (hI : I (.expr (.src (notPut arg lf l₁ l₂)) c k A stk m₀, log))
    (h : ∀ (z : Int) fp log' M cs, Post log vs m₀ (.int z) log' M → KeepsOn m₀ M bs cs →
      FrT true L (overlay m₀' M bs cs) A (forget S bs) M M (T ++ newBlocks m₀ M) →
      (∀ b ∈ T, b ∉ bs → M.blocks b = G.blocks b) →
      I (.expr (.val (.int (if z = 0 then 1 else 0)) fp) c k A stk M, log') →
      Reach (openLTS L E) I W Q (.expr (.val (.int (if z = 0 then 1 else 0)) fp) c k A stk M, log')) :
    Reach (openLTS L E) I W Q (.expr (.src (notPut arg lf l₁ l₂)) c k A stk m₀, log) := by
  refine reach_vcgT_nestG (wr := []) hc .nil (.logNot .here) (.logNot .here) rfl (CallRun.pure hfs hv)
    (fun M₁ h => h ▸ hF) hS hstk (fun M₁ h => h ▸ hk) hIK hK hI (fun M₁ h => h ▸ hpre)
    (fun M₁ w log' M hr hpo => by
      cases hr; obtain ⟨z, rfl⟩ := hint w log' M hpo; exact .int z)
    (fun _ _ => .logNot .here) (fun _ _ _ _ _ _ => .logNot .here)
    (fun M₁ w log' M hr hpo => by
      cases hr; obtain ⟨z, rfl⟩ := hint w log' M hpo; exact ⟨_, _, .logNot .here⟩)
    bs (fun M₁ w log' M hr hpo => by cases hr; exact hPK w log' M hpo) ?_
  intro M₁ w log' M v fp cs hr hpo hC hT hold _ hv' hI'
  cases hr
  cases hv' with
  | logNot hv'' =>
    cases hv''
    exact h _ fp log' M cs hpo hC hT hold hI'

end

end VerifiedCC.Logic.VCG.Examples.FrameTrackNestEx
