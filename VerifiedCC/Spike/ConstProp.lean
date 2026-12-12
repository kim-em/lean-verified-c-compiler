/-
Copyright (c) 2026 the lean-verified-c-compiler contributors.
Released under the MIT licence; see LICENSE.
-/
import VerifiedCC.Spike.Lang

/-!
# The spike's pass: constant propagation

An intraprocedural forward constant propagation over the spike language,
with constant folding of integer operators and of floating-point
operations (folding a NaN-producing operation picks one permitted NaN, so
the proof exercises NaN payload freedom).

Loops are handled without iteration: every variable the loop body may
assign is forgotten at the loop head, so no fixpoint (and no fuel) is
needed.
-/

namespace VerifiedCC.Spike.ConstProp

open VerifiedCC.Sem

/-- Abstract environment: the known integer constant of each variable. -/
abbrev AEnv := Var → Option (BitVec 64)

def AEnv.top : AEnv := fun _ => none

def AEnv.set (ae : AEnv) (x : Var) (v : Option (BitVec 64)) : AEnv :=
  fun y => if y = x then v else ae y

def AEnv.join (a b : AEnv) : AEnv := fun x => if a x = b x then a x else none

/-- The variables a statement may assign. -/
def assigned : Stmt → List Var
  | .skip | .store .. | .ret _ => []
  | .assign x _ | .load x .. | .ptrAdd x .. | .ptrToInt x _ | .intToPtr x _ | .ptrEq x .. | .addrOf x _
  | .fop x .. | .call x .. | .ext x .. => [x]
  | .scope x _ body => x :: assigned body
  | .seq s₁ s₂ | .ite _ s₁ s₂ => assigned s₁ ++ assigned s₂
  | .loop _ body => assigned body

def AEnv.kill (ae : AEnv) (xs : List Var) : AEnv := fun y => if y ∈ xs then none else ae y

/-- Simplify an expression: substitute known constants and fold. -/
def simp (ae : AEnv) : Expr → Expr
  | .const v => .const v
  | .var x => match ae x with
    | some v => .const v
    | none => .var x
  | .binop op a b => match simp ae a, simp ae b with
    | .const x, .const y => .const (op.eval x y)
    | a', b' => .binop op a' b'

/-- The transformed statement, and the abstract environment after it. -/
def transf (fm : FloatModel) : AEnv → Stmt → Stmt × AEnv
  | ae, .skip => (.skip, ae)
  | ae, .assign x e => match simp ae e with
    | .const v => (.assign x (.const v), ae.set x (some v))
    | e' => (.assign x e', ae.set x none)
  | ae, .load x c p => (.load x c (simp ae p), ae.set x none)
  | ae, .store c p v => (.store c (simp ae p) (simp ae v), ae)
  | ae, .ptrAdd x p k => (.ptrAdd x (simp ae p) (simp ae k), ae.set x none)
  | ae, .ptrToInt x p => (.ptrToInt x (simp ae p), ae.set x none)
  | ae, .intToPtr x e => (.intToPtr x (simp ae e), ae.set x none)
  | ae, .ptrEq x p q => (.ptrEq x (simp ae p) (simp ae q), ae.set x none)
  | ae, .addrOf x g => (.addrOf x g, ae.set x none)
  | ae, .fop x op a b => match simp ae a, simp ae b with
    | .const u, .const v => let r := fm.eval op u v; (.assign x (.const r), ae.set x (some r))
    | a', b' => (.fop x op a' b', ae.set x none)
  | ae, .scope x n body =>
    let (body', ae') := transf fm (ae.set x none) body
    (.scope x n body', ae')
  | ae, .call x f args => (.call x f (args.map (simp ae)), ae.set x none)
  | ae, .ext x f args => (.ext x f (args.map (simp ae)), ae.set x none)
  | ae, .seq s₁ s₂ =>
    let (s₁', ae₁) := transf fm ae s₁
    let (s₂', ae₂) := transf fm ae₁ s₂
    (.seq s₁' s₂', ae₂)
  | ae, .ite c s₁ s₂ =>
    let (s₁', a₁) := transf fm ae s₁
    let (s₂', a₂) := transf fm ae s₂
    (.ite (simp ae c) s₁' s₂', a₁.join a₂)
  | ae, .loop c body =>
    let ae₀ := ae.kill (assigned body)
    let (body', _) := transf fm ae₀ body
    (.loop (simp ae₀ c) body', ae₀)
  | ae, .ret e => (.ret (simp ae e), ae)

def transfFunc (fm : FloatModel) (f : Func) : Func :=
  { f with body := (transf fm AEnv.top f.body).1 }

def transfProg (fm : FloatModel) (P : Prog) : Prog :=
  { P with funcs := P.funcs.map fun (n, f) => (n, transfFunc fm f) }

/-- **Correctness of the spike's constant propagation.** From the same
initial memory and an environment-controlled initial state, every
behaviour of the transformed program is permitted by the original. -/
theorem transfProg_correct (fm : FloatModel) (P : Prog) (genv : String → Option BlockId) (m : Mem) :
    Refines (lts fm (transfProg fm P) genv) (.wait [] m) (lts fm P genv) (.wait [] m) := by
  sorry

end VerifiedCC.Spike.ConstProp
