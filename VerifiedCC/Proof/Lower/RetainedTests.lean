/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.ClosedAtTests
import VerifiedCC.Proof.Lower.Final

/-!
# Tests of the lowering that keeps retained declarations

`LowersAt` with retained lists that are not empty (`Profiles.retained`,
`lowerKAt`), on units the intake accepts. Unused declarations stand in
for the retained ones, since the intake still refuses commons. An unused
declaration of `x` with no initialiser and the storage-class specifier
for external declarations is no definition (C17 6.9.2p2).

* **Which unit retains.** Unit 0 declares `x`, unused, then has `int a;`.
  Unit 1 declares `x`, unused, then has `int b;`.
  - When unit 1 retains `x`, the linked static objects are `a, x, b`.
    The lowered units' symbols match them (`lower_symsAt`; `one_statics`,
    `one_lc_syms`), and `b` of unit 1 is block 2 on both sides
    (`one_resolve_b`, `one_resolve_b_eq`). Unit 1's lowering has the
    global `x` (`one_globals`).
  - The retained `x` is an `int`, a `Good` type (`one_retainedOK`), and
    the units link (`one_wf`). So with the retention the setting holds
    (`one_setting`). From any startup memory (`InitMem`), its objects
    have positive sizes (`one_objPos`), and the lowered units refine
    the sources, by `correctAt` with `RetainedOK` (`one_refines`) and
    by `Lower.correct` itself (`one_correct`).
* **Which declaration is retained matters** (`RetainedOK`). Unit 0
  declares `volatile int y[]`, which has no size; unit 1 declares
  `volatile int y`. When unit 1 retains `y`, `RetainedOK` holds by its
  volatile case, with the size 4 (`vol_ok`). When unit 0 retains it,
  `RetainedOK` fails: the retained declaration has a volatile part and
  no size (`vol_wrong`).
  - When unit 0 retains `x` instead, `x` comes before `a`, and `a` is
    block 1 (`zero_statics`, `zero_resolve_a`).
  - When nothing is retained, the symbols are `a, b`, and `b` is block 1
    (`nil_statics`, `nil_resolve_b`).
* **The intake comes first.** `ClosedAtTests.cUnit`, with an unused
  declaration of the incomplete array `int arr[]` added. Retaining `arr` without the floats
  slice, the intake refuses the unit (`.rejected`), before the lowering
  could fail on the array's size (`keep_refused_false`). With the floats
  slice the intake accepts the unit, and lowering the retained
  incomplete array fails on its size (`keep_size_true`). Without the retention the
  unit lowers (`nokeep_true`).
-/

namespace VerifiedCC.Proof.Lower.RetainedTests

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.IR VerifiedCC.Compile VerifiedCC.Sem
open VerifiedCC.Proof.Lower.ClosedAtTests (pos0 intTy cUnit)
variable {bf : Bool}

/-- An `int` object of external linkage at status `st`. -/
def gI (n : String) (st : DefStatus) : GlobalVar :=
  { name := n, symbol := n, type := intTy, linkage := .external, status := st, threadLocal := false, align := 4,
    loc := pos0 }

def U0 : Program := { (default : Program) with target := "x86_64-linux", globals := #[gI "x" .declaration, gI "a" .tentative] }
def U1 : Program := { (default : Program) with target := "x86_64-linux", globals := #[gI "x" .declaration, gI "b" .tentative] }

/-- The lowering of a unit, retaining `k`, or no unit. -/
def low (k : List String) (p : Program) : Lc.Unit := match lowerKAt ⟨true, false, false, false, false⟩ k p false with
  | .ok U => U
  | .error _ => { target := "", syms := [], strs := [], globals := [], decls := [], funcs := [] }

theorem low_ok (k : List String) (p : Program) (h : (lowerKAt ⟨true, false, false, false, false⟩ k p false).isOk = true) :
    lowerKAt ⟨true, false, false, false, false⟩ k p false = .ok (low k p) := by
  unfold low; revert h; cases lowerKAt ⟨true, false, false, false, false⟩ k p false with
  | ok U => intro _; rfl
  | error e => intro h; cases h

/-- The units, unit `u` retaining `R u`, and their lowering. -/
def lows (R : Nat → List String) : List Lc.Unit := [low (R 0) U0, low (R 1) U1]

theorem lowers (R : Nat → List String) (h0 : (lowerKAt ⟨true, false, false, false, false⟩ (R 0) U0 false).isOk = true)
    (h1 : (lowerKAt ⟨true, false, false, false, false⟩ (R 1) U1 false).isOk = true) : LowersAt ⟨true, false, false, false, false⟩ R [U0, U1] (lows R) false :=
  .cons (low_ok _ _ h0) (.cons (low_ok _ _ h1) .nil)

/-! ### Unit 1 retains `x` -/

def R1 : Nat → List String := fun u => if u = 1 then ["x"] else []

instance P1 : Profiles [U0, U1] := { profile := fun _ => C.Profile.base, retained := R1 }

theorem one_lowers : LowersAt ⟨true, false, false, false, false⟩ (Profiles.retained [U0, U1]) [U0, U1] (lows R1) false :=
  lowers R1 (by decide +kernel) (by decide +kernel)

theorem one_statics : (srcL [U0, U1]).statics = [⟨none, "a"⟩, ⟨none, "x"⟩, ⟨none, "b"⟩] := by decide +kernel

/-- The lowered units' symbols are the link's static objects (`lower_symsAt`). -/
theorem one_lc_syms : Lc.syms (lows R1) = (srcL [U0, U1]).statics :=
  lower_symsAt one_lowers

theorem one_globals : (low (R1 1) U1).globals.map (·.name.name) = ["x", "b"] := by decide +kernel

theorem one_resolve_b : Lc.resolve (lows R1) 1 { name := "b" } = some 2 := by decide +kernel

/-- `b` resolves to the C semantics' block (`resolve_refOfAt`). -/
theorem one_resolve_b_eq : Lc.resolve (lows R1) 1 (Lower.refOf "b" .external) = (srcL [U0, U1]).resolve 1 "b" :=
  resolve_refOfAt (T := Target.x86_64_linux) one_lowers (u := 1) rfl (by decide +kernel)

theorem one_resolve_b_c : (srcL [U0, U1]).resolve 1 "b" = some 2 := by decide +kernel

/-- The units' globals. -/
theorem one_glob {u : Nat} {P : Program} (hP : (srcL [U0, U1]).units[u]? = some P) {g : GlobalVar}
    (hg : g ∈ P.globals.toList) : g = gI "x" .declaration ∨ g = gI "a" .tentative ∨ g = gI "b" .tentative := by
  rcases u with _ | _ | u <;> simp only [List.getElem?_cons_zero, List.getElem?_cons_succ,
    List.getElem?_nil, reduceCtorEq, Option.some.injEq] at hP <;> subst hP <;>
    simp only [U0, U1, List.mem_cons, List.not_mem_nil, or_false] at hg <;> rcases hg with rfl | rfl <;> simp

/-- The units' globals are all `int`. -/
theorem one_int {u : Nat} {P : Program} (hP : (srcL [U0, U1]).units[u]? = some P) {g : GlobalVar}
    (hg : g ∈ P.globals.toList) : g.type = intTy := by
  rcases one_glob hP hg with rfl | rfl | rfl <;> rfl

/-- Each declaration of an object is an `int` of a unit with no composites. -/
theorem one_decl {s : C.Sym} {d : Nat × GlobalVar} (hd : d ∈ (srcL [U0, U1]).objDecls s) :
    d.2.type = intTy ∧ (srcL [U0, U1]).comps d.1 = #[] := by
  obtain ⟨P, hP, hg⟩ := VolFree.objDecls_mem hd
  refine ⟨one_int hP hg, ?_⟩
  rw [CStep.comps_of_unit hP]
  rcases hu : d.1 with _ | _ | u <;> rw [hu] at hP <;> simp only [List.getElem?_cons_zero,
    List.getElem?_cons_succ, List.getElem?_nil, reduceCtorEq, Option.some.injEq] at hP <;> subst hP <;> rfl

/-- The units declare no function. -/
theorem one_noFun (s : C.Sym) : (srcL [U0, U1]).funDecls s = [] := by
  unfold C.Linked.funDecls
  rw [List.flatMap_eq_nil_iff]
  intro ⟨u, P⟩ hu
  have hP := VolFree.unitsOf_get' hu
  rcases u with _ | _ | u <;> simp only [List.getElem?_cons_zero, List.getElem?_cons_succ,
    List.getElem?_nil, reduceCtorEq, Option.some.injEq] at hP <;> subst hP <;> rfl

/-- Nor define one. -/
theorem one_noFunDef (s : C.Sym) : (srcL [U0, U1]).funDefs s = [] := by
  unfold C.Linked.funDefs; rw [one_noFun]; rfl

/-- The retained `x` has a `Good` type, `int` (`RetainedGood`), so
`RetainedOK` holds for the retention. -/
theorem one_retainedOK : RetainedOK (srcL [U0, U1]) :=
  RetainedGood.ok fun _ _ hP _ hg _ => by
    rw [one_int hP hg]
    have hn : Frontend.Slice.CType.heldComp? intTy.ty = none := rfl
    exact ⟨by decide, fun c h => by rw [hn] at h; cases h⟩

/-- **The units link** (`C.Linked.WF`) with unit 1 retaining `x`. -/
theorem one_wf : (srcL [U0, U1]).WF := by
  have hs : (srcL [U0, U1]).syms = [⟨none, "a"⟩, ⟨none, "x"⟩, ⟨none, "b"⟩] := by decide +kernel
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by decide,
    fun _ _ _ _ => rfl⟩
  case refine_13 =>
    intro u P hP g hg i hi
    rcases one_glob hP hg with rfl | rfl | rfl <;> cases hi
  case refine_20 =>
    intro s _ d hd hc
    obtain ⟨P, hP, hg⟩ := VolFree.objDecls_mem hd
    rcases one_glob hP hg with h | h | h <;> rw [h] at hc <;> cases hc
  · intro P hP; simp only [List.mem_cons, List.not_mem_nil, or_false] at hP; rcases hP with rfl | rfl <;> rfl
  all_goals intro s hs'; rw [hs] at hs'; simp only [List.mem_cons, List.not_mem_nil, or_false] at hs'
  all_goals rcases hs' with rfl | rfl | rfl
  all_goals first | decide +kernel | skip
  all_goals first
    | (intro d hd; rw [one_noFun] at hd; cases hd)
    | (intro d hd; rw [one_noFunDef] at hd; cases hd)
    | (intro d hd d' hd'
       obtain ⟨h1, -⟩ := one_decl hd
       obtain ⟨h1', -⟩ := one_decl hd'
       rw [h1, h1']
       exact ⟨rfl, C.Linked.compatTy_none (by first | rfl | (unfold C.tyCompatIn; decide))⟩)
    | (intro d hd d' hd' n n' h h'
       obtain ⟨h1, h2⟩ := one_decl hd
       obtain ⟨h1', h2'⟩ := one_decl hd'
       rw [h1, h2] at h; rw [h1', h2'] at h'
       exact Option.some.inj (h.symm.trans h'))
    | (intro d hd _
       obtain ⟨h1, h2⟩ := one_decl hd
       unfold C.DeclTypeOK; rw [h1, h2]; first | rfl | decide)
    | (intro d hd i hi
       obtain ⟨hdecl, -⟩ := List.mem_filter.1 (VerifiedCC.C.mem_keepFirstCommon hd)
       obtain ⟨P, hP, hg⟩ := VolFree.objDecls_mem hdecl
       rcases one_glob hP hg with h | h | h <;> rw [h] at hi <;> cases hi)

/-- **The positive object sizes of a startup memory, retaining**
(`objPos_init`, with unit 1 retaining `x`). -/
theorem one_objPos {m₀ : C.Mem} (hm : C.InitMem (srcL [U0, U1]) m₀) : CStep.ObjPos m₀ :=
  objPos_init one_lowers (SF.lowerAt_units one_lowers) hm

/-- **The setting at `true`, retaining** (`settingAt`). -/
theorem one_setting : SettingAt ⟨true, false, false, false, false⟩ [U0, U1] (lows R1) false := settingAt one_lowers one_wf

/-- **The refinement, retaining** (`correctAt`, with `RetainedOK` for the
retained `x`). -/
theorem one_refines (E : C.EnvSpec) (m₀ : C.Mem) (hm : C.InitMem (srcL [U0, U1]) m₀) :
    Refines (Lc.lts (lows R1) E) (.wait [] m₀, []) (C.openLTS (srcL [U0, U1]) E) (.wait [] m₀, []) :=
  correctAt one_lowers one_retainedOK one_wf (.of_initMem hm) nofun nofun

theorem u0_typed : Frontend.Typed U0 := by show Frontend.Typed.check U0 = true; decide +kernel
theorem u1_typed : Frontend.Typed U1 := by show Frontend.Typed.check U1 = true; decide +kernel

/-- The intake accepts a unit at `vol := false` and at `vol := true`
alike, so the lowering at either retains the same. -/
theorem lowerKAt_vo {k : List String} {P : Program} (h : (sourceCheckAt ⟨true, true, false, false, false⟩ P false).isOk = true)
    (h' : (sourceCheckAt ⟨true, false, false, false, false⟩ P false).isOk = true) : lowerKAt ⟨true, true, false, false, false⟩ k P false = lowerKAt ⟨true, false, false, false, false⟩ k P false := by
  unfold lowerKAt; revert h h'
  cases sourceCheckAt ⟨true, true, false, false, false⟩ P false <;> cases sourceCheckAt ⟨true, false, false, false, false⟩ P false <;> simp [Except.isOk, Except.toBool]

/-- The units lower at `vol := true` as at `vol := false` (`one_lowers`). -/
theorem one_lowersV : LowersAt ⟨true, true, false, false, false⟩ (Profiles.retained [U0, U1]) [U0, U1] (lows R1) false := by
  have h := one_lowers
  cases h with
  | cons h0 h =>
    cases h with
    | cons h1 h =>
      cases h
      exact .cons (by rw [lowerKAt_vo (by decide +kernel) (by decide +kernel)]; exact h0)
        (.cons (by rw [lowerKAt_vo (by decide +kernel) (by decide +kernel)]; exact h1) .nil)

/-- **`Lower.correct` at the retention** (`CorrectStatement`, with
`Profiles.retained` not empty). -/
theorem one_correct (E : C.EnvSpec) (m₀ : C.Mem) (hm : C.InitMem (srcL [U0, U1]) m₀) :
    Refines (Lc.lts (lows R1) E) (.wait [] m₀, []) (C.openLTS (srcL [U0, U1]) E) (.wait [] m₀, []) :=
  correct [U0, U1] (lows R1) E m₀ one_lowersV one_retainedOK
    (fun p hp => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · exact ⟨u0_typed, by decide +kernel⟩
      · exact ⟨u1_typed, by decide +kernel⟩)
    one_wf (.of_initMem hm)

/-! ### Which declaration is retained -/

/-- `volatile int`. -/
def vIntTy : QualType := .mk (.int .int) { volatile := true } none

/-- `volatile int y[];`, unused. -/
def gVA : GlobalVar := { gI "y" .declaration with type := .mk (.array vIntTy .incomplete) {} none }
/-- `volatile int y;`, unused. -/
def gVI : GlobalVar := { gI "y" .declaration with type := vIntTy }

def V0 : Program := { (default : Program) with target := "x86_64-linux", globals := #[gVA] }
def V1 : Program := { (default : Program) with target := "x86_64-linux", globals := #[gVI] }

/-- The link of `V0` and `V1`, unit `u` retaining `y` alone. -/
def LV (u : Nat) : C.Linked :=
  { target := Target.x86_64_linux, units := [V0, V1], profile := fun _ => C.Profile.base,
    retained := fun v => if v = u then ["y"] else [] }

/-- Unit 1 retains its `volatile int y`, which has a size. -/
theorem vol_ok : RetainedOK (LV 1) := by
  intro u P hP g hg hc
  rcases u with _ | _ | u
  · simp [LV] at hc
  · simp only [LV, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hP
    subst hP
    simp only [V1, List.mem_cons, List.not_mem_nil, or_false] at hg
    subst hg
    exact ⟨.inr (by decide), fun _ => ⟨4, by decide⟩⟩
  · simp [LV] at hP

/-- Unit 0 retains its `volatile int y[]`, which has no size. -/
theorem vol_wrong : ¬ RetainedOK (LV 0) := by
  intro h
  obtain ⟨-, hs⟩ := h 0 V0 rfl gVA (List.mem_singleton_self _) (by decide)
  obtain ⟨n, hn⟩ := hs (by decide)
  have h0 : C.objSize (LV 0).target ((LV 0).comps 0) ((LV 0).enums 0) gVA.type.ty = none := by decide +kernel
  rw [h0] at hn; cases hn

/-! ### Unit 0 retains `x`, and nothing is retained -/

def R0 : Nat → List String := fun u => if u = 0 then ["x"] else []

theorem zero_statics :
    ({ target := Target.x86_64_linux, units := [U0, U1], profile := fun _ => C.Profile.base, retained := R0 } :
      C.Linked).statics = [⟨none, "x"⟩, ⟨none, "a"⟩, ⟨none, "b"⟩] := by decide +kernel

theorem zero_resolve_a : Lc.resolve (lows R0) 0 { name := "a" } = some 1 := by decide +kernel

theorem nil_statics :
    ({ target := Target.x86_64_linux, units := [U0, U1], profile := fun _ => C.Profile.base } : C.Linked).statics =
      [⟨none, "a"⟩, ⟨none, "b"⟩] := by decide +kernel

theorem nil_resolve_b : Lc.resolve (lows fun _ => []) 1 { name := "b" } = some 1 := by decide +kernel

/-! ### The intake comes first -/

/-- A declaration of `arr`, an incomplete array of `int`, unused. -/
def gArr : GlobalVar :=
  { gI "arr" .declaration with type := .mk (.array intTy .incomplete) {} none }

def cArr : Program := { cUnit with globals := #[gArr] }

/-- The kind of a lowering's result: `0` for a lowering, `1` for the
intake's refusal, `2` for another error. -/
def kind : Except CompileError Lc.Unit → Nat
  | .ok _ => 0
  | .error (.rejected _) => 1
  | .error _ => 2

theorem keep_refused_false : kind (lowerKAt ⟨false, false, false, false, false⟩ ["arr"] cArr false) = 1 := by decide +kernel
/-- The pass and message of an internal error, or none. -/
def internalOf : Except CompileError Lc.Unit → Option (String × String)
  | .error (.internal p m) => some (p, m)
  | _ => none

theorem keep_size_true :
    internalOf (lowerKAt ⟨true, false, false, false, false⟩ ["arr"] cArr false) = some ("lower", "the global 'arr' has a type of no size") := by
  decide +kernel
theorem nokeep_true : kind (lowerKAt ⟨true, false, false, false, false⟩ [] cArr false) = 0 := by decide +kernel

end VerifiedCC.Proof.Lower.RetainedTests
