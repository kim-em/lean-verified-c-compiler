/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Opt.Plan

/-!
# Tests of the witness plan

`Compile/Opt/Plan.lean`, `Proof/Opt/Plan.lean`. A unit whose `main` calls
the foreign `puts` twice, names the foreign `errno_obj`'s address, and
calls its own `helper`: the plan designates the first call of `puts` and
the address of `errno_obj`, and nothing for `helper`, which the unit
defines. A candidate that drops the designated call fails the check;
one that drops only the other call passes it, and so does one that
keeps the body.
-/

namespace VerifiedCC.Proof.Opt.PlanTests

open VerifiedCC.IR VerifiedCC.IR.Cfg VerifiedCC.Compile.Opt

def sigV : Sig := { params := [], ret := none }

def callTo (f : String) : Inst := .op (.call none (.direct { name := f }) sigV [])

def addrOf (g : String) : Inst := .op (.set (t := .ptr) ⟨0⟩ (.sym { name := g }))

def mainF (body : List Inst) : Func :=
  { name := { name := "main" }, sig := sigV, slots := [], params := [], entry := 0,
    blocks := [(0, { params := [], body, term := .ret none })] }

def helperF : Func :=
  { name := { name := "helper" }, sig := sigV, slots := [], params := [], entry := 0,
    blocks := [(0, { params := [], body := [], term := .ret none })] }

def unitOf (body : List Inst) : Cfg.Unit :=
  { target := "x86_64", globals := [], decls := [], funcs := [mainF body, helperF] }

def body₀ : List Inst := [callTo "helper", callTo "puts", addrOf "errno_obj", callTo "puts"]

def g₀ : Cfg.Unit := unitOf body₀

/-- The plan: the first call of `puts` (position 1) and the address of
`errno_obj` (position 2); none for `helper`, defined by the unit. -/
example : planOf g₀ =
    [⟨{ name := "puts" }, true, { name := "main" }, 0, 1⟩, ⟨{ name := "errno_obj" }, false, { name := "main" }, 0, 2⟩] := by
  decide

/-- Dropping the designated call of `puts` fails the check. -/
example : keepsPlan (planOf g₀) (mainF body₀) (mainF [callTo "helper", addrOf "errno_obj", callTo "puts"]) = false := by
  decide

/-- Dropping the address use fails it too. -/
example : keepsPlan (planOf g₀) (mainF body₀) (mainF [callTo "helper", callTo "puts", callTo "puts"]) = false := by
  decide

/-- Dropping the other call of `puts` (position 3) passes: the designated
one is kept. -/
example : keepsPlan (planOf g₀) (mainF body₀) (mainF [callTo "helper", callTo "puts", addrOf "errno_obj"]) = true := by
  decide

/-- Replacing the call of the unit's own `helper` passes, the designated
references staying at their positions. -/
example : keepsPlan (planOf g₀) (mainF body₀)
    (mainF [.op (.set (t := .cint) ⟨1⟩ (.const 0)), callTo "puts", addrOf "errno_obj"]) = true := by
  decide

/-- An unchanged body passes, and a function of the unit the plan names
nothing in passes whatever its candidate. -/
example : keepsPlan (planOf g₀) (mainF body₀) (mainF body₀) = true := keepsPlan_self _ _
example : keepsPlan (planOf g₀) helperF (mainF []) = true := by decide

/-- The plan is complete for each foreign pair (`plan_complete`). -/
example : ∃ w ∈ planOf g₀, w.sym = { name := "puts" } ∧ w.call = true ∧ ∃ f ∈ g₀.funcs, w.holds f = true :=
  plan_complete (call := true) ⟨⟨sigV, mainF body₀, by simp [g₀, unitOf], by decide⟩, by decide⟩

/-! ## A pass that checks its candidates against the plan

`emptying` empties every block's body, and commits that candidate only
if it keeps the plan its `prep` computed (`UnitCtx.ofUnit`): otherwise it
falls back. `imports_of_keeps` gives it the contract's `imports` field.
On `g₀` it falls back on `main`, whose designated references the
candidate drops. -/

/-- Every block's body emptied. -/
def emptied (f : Func) : Func := { f with blocks := f.blocks.map fun lb => (lb.1, { lb.2 with body := [] }) }

theorem emptied_ne {f : Func} (h : f.blocks.any (fun lb => !lb.2.body.isEmpty) = true) : emptied f ≠ f := by
  intro e
  have hb := congrArg Func.blocks e
  simp only [emptied] at hb
  obtain ⟨lb, hlb, hne⟩ := List.any_eq_true.mp h
  have : (lb.1, { lb.2 with body := [] }) ∈ f.blocks := by rw [← hb]; exact List.mem_map_of_mem hlb
  have key : ∀ l : List (Label × Block), l.map (fun lb => (lb.1, { lb.2 with body := [] })) = l →
      ∀ x ∈ l, x.2.body = [] := by
    intro l hl x hx
    induction l with
    | nil => cases hx
    | cons y l ih =>
      simp only [List.map_cons, List.cons.injEq] at hl
      rcases List.mem_cons.mp hx with rfl | hx
      · rw [← hl.1]
      · exact ih hl.2 hx
  simp [key _ hb lb hlb] at hne

def emptying : Pass where
  name := "emptying"
  prep := UnitCtx.ofUnit
  run u f :=
    if keepsPlan u.plan f (emptied f) = true then
      if h : f.blocks.any (fun lb => !lb.2.body.isEmpty) = true then .changed (emptied f) (emptied_ne h) else .noChange
    else .fallback
  needsSsa := false
  levels := [.O1]

theorem emptying_body (g : Cfg.Unit) (f : Func) :
    emptying.func g f = f ∨ (emptying.func g f = emptied f ∧ keepsPlan (planOf g) f (emptied f) = true) := by
  simp only [Pass.func, emptying, UnitCtx.ofUnit]
  split
  · split
    · exact .inr ⟨rfl, by assumption⟩
    · exact .inl rfl
  · exact .inl rfl

theorem emptying_header (g : Cfg.Unit) (f : Func) : Opt.Header (emptying.func g f) = Opt.Header f := by
  rcases emptying_body g f with h | ⟨h, -⟩ <;> rw [h]; rfl

/-- **`emptying` keeps the imports**, by the plan. -/
theorem emptying_imports : ∀ g k, Opt.Foreign g k → Opt.Foreign (emptying.unit g) k :=
  imports_of_keeps emptying_header fun g f _ => by
    rcases emptying_body g f with h | ⟨h, hk⟩
    · rw [h]; exact keepsPlan_self _ _
    · rw [h]; exact hk

/-- On `g₀` it falls back on `main`, and empties nothing there. -/
example : emptying.func g₀ (mainF body₀) = mainF body₀ := by
  simp only [Pass.func, emptying, UnitCtx.ofUnit]
  rw [ite_eq_right (by decide)]
  rfl

end VerifiedCC.Proof.Opt.PlanTests
