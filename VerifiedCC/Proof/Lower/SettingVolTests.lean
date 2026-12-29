/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.ClosedAtTests
import VerifiedCC.Proof.Lower.TotalVolTests

/-!
# The setting and the refinement at `vol := true` (c-2a-iii-2f, c-2c)

`lowerAt fl · vo` runs the intake's decision at the flag `vo` of volatile
lvalues (`sourceCheckAt fl · vo`). Its setting is `SettingAt ⟨fl, vo, false, false, false⟩`, whose
`units` are the progress invariant's facts at `vo` (`UnitsAt ⟨fl, vo, false, false, false⟩`), and
`settingAt` and `correctAt` hold at every `vo`.

- The closed unit of `ClosedAtTests` lowers at `vol := true` as at
  `vol := false`. Its setting at `true` and its refinement are closed
  there too (`cUnit_settingV`, `cUnit_refinesV`).
- `total` and `lower_succeeds` hold at `vol := true` for that unit
  (`cUnit_totalV`).
- A unit with a volatile global, `volatile int v; int f(void) { v = 3;
  return v; }` (`rUnit`), is refused at `vol := false` and accepted at
  `vol := true` (`rUnit_src`), and lowers there to a `vstore` and a
  `vload` at `&v`. It links (`rUnit_wf`), so the setting and the whole
  simulation at `vol := true` hold for it (`rUnit_setting`,
  `rUnit_refines`): these statements cover volatile accesses. At any
  state of the simulation whose redex is the read of `v`, the read's
  block is `v`'s object, of the type the startup memory gives it
  (`rRead_block`, from the lowering's invariant `InvAt`: its designation
  part and `globalTys`).
-/

namespace VerifiedCC.Proof.Lower.SettingVolTests

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.IR VerifiedCC.Compile VerifiedCC.Sem
open VerifiedCC.Proof.Lower.ClosedAtTests
variable {bf : Bool}

theorem cUnit_src (vo : Bool) : sourceCheckAt ⟨true, vo, false, false, false⟩ cUnit false = .ok () := by
  have h : (sourceCheckAt ⟨true, vo, false, false, false⟩ cUnit false).isOk = true := by cases vo <;> decide +kernel
  revert h
  cases sourceCheckAt ⟨true, vo, false, false, false⟩ cUnit false with
  | ok u => intro _; rfl
  | error e => intro h; cases h

/-- The unit lowers at `vol := true` to the units it lowers to at `vol := false`. -/
theorem cUnit_lowersV : [cUnit].mapM (lowerAt true · true) = .ok cLcs := by
  have h : lowerAt true cUnit true = lowerAt true cUnit false := by
    simp only [lowerAt, lowerKAt, cUnit_src]
  have h0 := cUnit_lowers
  simp only [List.mapM_cons, List.mapM_nil] at h0 ⊢
  rw [h]; exact h0

/-- **The setting at `true` and `vol := true`, closed** (`settingAt` at
`vo := true`). -/
theorem cUnit_settingV : SettingAt ⟨true, true, false, false, false⟩ [cUnit] cLcs false := settingAt (lowersAt_iff_mapM.2 cUnit_lowersV) cUnit_wf

/-- **The closed refinement at `vol := true`** (`correctAt` at `vo := true`). -/
theorem cUnit_refinesV (E : C.EnvSpec) (m₀ : C.Mem) (hm : C.InitMem (srcL [cUnit]) m₀) :
    Refines (Lc.lts cLcs E) (.wait [] m₀, []) (C.openLTS (srcL [cUnit]) E) (.wait [] m₀, []) :=
  correctAt (lowersAt_iff_mapM.2 cUnit_lowersV) (RetainedOK.of_nil rfl) cUnit_wf (.of_initMem hm) nofun nofun

/-- The unit is typed at `vol := true`. -/
theorem cUnit_typedV : Frontend.Typed.checkAt true cUnit false true = true := by decide +kernel

/-- **`Lower.total` at `vol := true`** for the unit (`total` at
`vo := true`). -/
theorem cUnit_totalV : ∃ q, lowerAt true cUnit true = .ok q ∧ Lc.Ok q :=
  total cUnit_inSlice cUnit_bounds cUnit_names cUnit_typedV cUnit_scoped

/-- `lower_succeeds` at `vo := true`. -/
example : ∃ q, lowerAt true cUnit true = .ok q :=
  lower_succeeds cUnit_inSlice cUnit_bounds cUnit_names cUnit_typedV cUnit_scoped

/-! ### A volatile global, admitted (c-2c)

`volatile int v; int f(void) { v = 3; return v; }` (`rUnit`): a store to
and a read of a volatile global. The intake refuses it at `vol := false`
and accepts it at `vol := true` (`rUnit_src`), so the statements below
cover volatile accesses. -/

open VerifiedCC.Proof.Lower.TotalVolTests (gv rd vG)

def rBody : FunctionBody :=
  { params := #[], locals := #[],
    body := .block #[] #[.expr (TotalVolTests.rv (.assign gv (TotalVolTests.rv (.intConst 3) TotalVolTests.intTy))
      TotalVolTests.intTy), .ret (some (rd gv))] }

def rF : FunctionDecl :=
  { name := "f", symbol := "f", type := .mk TotalVolTests.intTy [] false true, linkage := .external,
    definition := .external, isInline := false, noreturn := false, body := some rBody, loc := TotalVolTests.pos0 }

def rUnit : Program :=
  { (default : Program) with target := "x86_64-linux", globals := #[vG], functions := #[rF] }

/-- The intake accepts the unit at `vol := true` only. -/
theorem rUnit_src : ((sourceCheckAt ⟨true, true, false, false, false⟩ rUnit false).isOk, (sourceCheckAt ⟨true, false, false, false, false⟩ rUnit false).isOk) = (true, false) := by
  decide +kernel

/-- The lowered unit. -/
def rLcs : List Lc.Unit := match [rUnit].mapM (lowerAt true · true) with | .ok u => u | .error _ => []

/-- The unit lowers at `vol := true`, the compiler's lowering (`lower`). -/
theorem rUnit_lowers : [rUnit].mapM (lowerAt true · true) = .ok rLcs := by
  have h : ([rUnit].mapM (lowerAt true · true)).isOk = true := by decide +kernel
  unfold rLcs
  revert h
  cases [rUnit].mapM (lowerAt true · true) with
  | ok u => intro _; rfl
  | error e => intro h; cases h

-- The lowered unit the refinement is of (`rLcs`): its one function `f`,
-- whose store and read of `v` are a `vstore` and a `vload` at `&v`, and
-- its one global, `v`, of four bytes.
#guard (rLcs.flatMap (·.funcs)).map (fun fn => (fn.name.name, IR.Lc.LowerTestsVolatile.acc fn.body)) =
  [("f", ["scope []", "vstore i32 @&v 3:i32 al4", "t0 := vload i32 @&v al4 char", "ret t0", "end"])]
#guard (rLcs.flatMap (·.globals)).map (fun g => (g.name.name, g.size)) = [("v", 4)]

instance : Profiles [rUnit] := ⟨fun _ => C.Profile.base, fun _ => []⟩

/-- **The unit links** (`C.Linked.WF`). -/
theorem rUnit_wf : (srcL [rUnit]).WF := by
  have hs : (srcL [rUnit]).syms = [⟨none, "v"⟩, ⟨none, "f"⟩] := by decide +kernel
  have hov : (srcL [rUnit]).objDecls ⟨none, "v"⟩ = [(0, vG)] := rfl
  have hof : (srcL [rUnit]).objDecls ⟨none, "f"⟩ = [] := by decide +kernel
  have hodv : (srcL [rUnit]).objDefs ⟨none, "v"⟩ = [(0, vG)] := rfl
  have hodf : (srcL [rUnit]).objDefs ⟨none, "f"⟩ = [] := by decide +kernel
  have hfv : (srcL [rUnit]).funDecls ⟨none, "v"⟩ = [] := rfl
  have hff : (srcL [rUnit]).funDecls ⟨none, "f"⟩ = [(0, rF)] := rfl
  have hfdv : (srcL [rUnit]).funDefs ⟨none, "v"⟩ = [] := rfl
  have hfdf : (srcL [rUnit]).funDefs ⟨none, "f"⟩ = [(0, rF, rBody)] := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?tlsNoRef, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by decide, fun _ _ _ _ => rfl⟩
  case tlsNoRef =>
    intro u P hP g hg i hi
    rcases u with _ | u <;> simp only [List.getElem?_cons_zero, List.getElem?_cons_succ,
      List.getElem?_nil, reduceCtorEq, Option.some.injEq] at hP
    subst hP
    rw [show rUnit.globals = #[vG] from rfl] at hg
    simp only [List.mem_singleton] at hg; subst hg; cases hi
  · intro P hP; simp only [List.mem_singleton] at hP; subst hP; rfl
  all_goals intro s hs'; rw [hs] at hs'; simp only [List.mem_cons, List.not_mem_nil, or_false] at hs'
  all_goals rcases hs' with rfl | rfl
  all_goals simp only [hov, hof, hodv, hodf, hfv, hff, hfdv, hfdf, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq, false_implies, implies_true, List.length_nil, List.length_cons]
  all_goals first | decide | trivial | rfl | decide +kernel |
    exact C.Linked.compatTy_none (by decide +kernel) |
    exact ⟨trivial, C.Linked.compatTy_none (by decide +kernel)⟩ |
    (intro h; exact absurd h (by decide)) |
    (intro _; unfold C.DeclTypeOK; rfl) |
    (intro h; simp [vG] at h; done) |
    (intro n n' h h'; rw [h] at h'; exact Option.some.inj h') |
    (intro i hi; cases hi)

/-- **The setting at `vol := true`, closed**, for the unit. -/
theorem rUnit_setting : SettingAt ⟨true, true, false, false, false⟩ [rUnit] rLcs false := settingAt (lowersAt_iff_mapM.2 rUnit_lowers) rUnit_wf

/-- **The whole simulation at `vol := true`** (`correctAt`): from any
startup memory of the C unit, in any environment, the lowered unit, with
its `vstore` and `vload` of `v`, refines it. -/
theorem rUnit_refines (E : C.EnvSpec) (m₀ : C.Mem) (hm : C.InitMem (srcL [rUnit]) m₀) :
    Refines (Lc.lts rLcs E) (.wait [] m₀, []) (C.openLTS (srcL [rUnit]) E) (.wait [] m₀, []) :=
  correctAt (lowersAt_iff_mapM.2 rUnit_lowers) (RetainedOK.of_nil rfl) rUnit_wf (.of_initMem hm) nofun nofun

/-- **The read's block is `v`'s object**, through the lowering's
invariant: at any state of the simulation (`InvAt` at `vol := true`)
whose redex is the read of `v` in `f`, its operand evaluated to a
location, the location is in block 0, the linked symbol `v`
(`InvAt.desig`, D2: the operand is at its root variable's block,
`L.resolve`), and that block has the declared type the startup memory
gives `v` (`InvAt.globalTys`). -/
theorem rRead_block {e c k a stk m b off w fp}
    (h : InvAt ⟨true, true, false, false, false⟩ [rUnit] (.expr e c k a stk m) bf) (ha : a.unit = 0)
    (he : e = .op (.conv .lvalue gv false false []) TotalVolTests.intTy [.loc (.blk b off w) fp]) :
    b = 0 ∧ (srcL [rUnit]).syms[b]? = some ⟨none, "v"⟩ ∧
      ∃ blk, m.blocks b = some blk ∧ ∃ blk₀, C.InitBlock (srcL [rUnit]) ⟨none, "v"⟩ blk₀ ∧ blk.ty = blk₀.ty := by
  have hd := h.desig.1
  subst he
  have hk := hd.1 [gv] (.inl rfl) 0 gv (.loc (.blk b off w) fp) rfl rfl true
    ((srcL [rUnit]).resolve a.unit "v") ⟨.global "v" none, rfl, rfl⟩
  have hr : (srcL [rUnit]).resolve 0 "v" = some 0 := by decide +kernel
  rw [ha, hr] at hk
  obtain ⟨-, hb⟩ := hk
  cases hb
  have hs : (srcL [rUnit]).syms[0]? = some ⟨none, "v"⟩ := by decide +kernel
  exact ⟨rfl, hs, h.globalTys m rfl 0 _ hs⟩

end VerifiedCC.Proof.Lower.SettingVolTests
