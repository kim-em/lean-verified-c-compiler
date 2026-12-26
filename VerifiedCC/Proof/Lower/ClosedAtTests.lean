/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.StmtAt
import VerifiedCC.Proof.Lower.Total

/-!
# A closed instance of the lowering's refinement with the floats slice

The unit of

```c
double g(double, float);
double f(double x, int n) {
  double s = x;
  if (s < 1.0) s += 2.0;
  switch ((int)s) { case 1: s = s * 0.5; break; default: break; }
  return g(s, (float)n);
}
```

as the frontend elaborates it (written out here, with its `__va_list_tag`
composite and its declarations' locations dropped),
with a floating parameter and a floating local, a floating initialiser, a
comparison of `double` operands (an `int` result, C17 6.5.8p6, so the
`if` is not a floating controlling expression), a floating compound assignment, a `switch` on a
conversion of a `double` to `int` (`ftoi`), a floating product, a
conversion of an `int` to `float` (`itof`), and a call of an external
function with `double` and `float` arguments and a `double` result. The
lowering at `true` accepts it and the lowering without the floats slice
refuses it, both by the kernel (`decide +kernel`). Its linking facts
(`C.Linked.WF`) are proved, which closes `SettingAt true` for it
(`settingAt`), and `correctAt` gives the refinement from any startup
memory of the C source, in any environment: every behaviour of the
lowered unit is one of the C unit, or C reaches undefined behaviour or an
environment contract violation after a prefix of its trace.

On that setting, entering `f` with `x = -0.0` binds C's parameters as
the lowered binding does (`actR_entry`), `-0.0` stored with its sign.
The lowered call in `f` is a direct call of the external `g`, with the
signature of every lowered declaration of `g` (`Lc.ExtSigOK`). A second unit, defining `double d0 = -0.0;`, lowers at
`true` only, and a startup memory of it has objects of positive sizes
(`objPos_init`).

The intake's premises at `true` hold for the first unit (and the slice
at `false` refuses it), so `Lower.total` at `true` (`total`) gives its
lowering with `Lc.Ok`: the unit of the closed setting. At `false`,
`total` is the theorem without the floats slice.
-/

namespace VerifiedCC.Proof.Lower.ClosedAtTests

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.IR VerifiedCC.Compile VerifiedCC.Sem

def pos0 : SrcPos := ⟨"t.c", 0, 0, 0⟩
def dblTy : QualType := .mk (.float .double) {} none
def fltTy : QualType := .mk (.float .float) {} none
def intTy : QualType := .mk (.int .int) {} none

/-- An rvalue of type `ty`. -/
def rv (n : ExprNode) (ty : QualType) : Expr := .mk n ty .rvalue pos0
/-- The local `x`, an lvalue of type `ty`. -/
def lv (x : String) (ty : QualType) : Expr := .mk (.var (.local x)) ty .lvalue pos0
/-- The value of the local `x` of type `ty` (an lvalue conversion). -/
def rd (x : String) (ty : QualType) : Expr := rv (.conv .lvalue (lv x ty) false false []) ty
/-- A `double` constant, by its bits. -/
def dc (b : BitVec 64) : Expr := rv (.floatConst (.binary64 b)) dblTy
/-- A cast of `e` to `ty`. -/
def cast (e : Expr) (ty : QualType) : Expr := rv (.conv .cast e true false []) ty

/-- `double (double, float)`. -/
def gTy : FunType := .mk dblTy [dblTy, fltTy] false true
def gFnTy : QualType := .mk (.function gTy) {} none

/-- `double g(double, float);`, a declaration. -/
def cG : FunctionDecl :=
  { name := "g", symbol := "g", type := gTy, linkage := .external, definition := .none, isInline := false,
    noreturn := false, body := none, loc := pos0 }

/-- The body of `f`, as the frontend elaborates it. -/
def cBody : FunctionBody :=
  { params := #[{ var := { name := "x", source := "x", type := dblTy, align := 8, loc := pos0 }, incoming := dblTy },
      { var := { name := "n", source := "n", type := intTy, align := 4, loc := pos0 }, incoming := intTy }],
    locals := #[{ name := "s", source := "s", type := dblTy, align := 8, loc := pos0 }],
    body := .block #["s"] #[
      -- `double s = x;`
      .init "s" #[.store #[] (rd "x" dblTy)],
      -- `if (s < 1.0) s += 2.0;`
      .ite (rv (.cmp .lt .double (rd "s" dblTy) (dc 0x3ff0000000000000) false) intTy)
        (.expr (rv (.compoundAssign .add .double (lv "s" dblTy) (dc 0x4000000000000000) dblTy .usualArith .assign false)
          dblTy))
        .null,
      -- `switch ((int)s) { case 1: s = s * 0.5; break; default: break; }`
      .switch (cast (rd "s" dblTy) intTy)
        (.block #[] #[
          .case 1 1 (.expr (rv (.assign (lv "s" dblTy)
            (rv (.arith .mul .double (rd "s" dblTy) (dc 0x3fe0000000000000) false) dblTy)) dblTy)),
          .break,
          .default .break]),
      -- `return g(s, (float)n);`
      .ret (some (rv (.call (rv (.conv .functionDecay (.mk (.var (.global "g" none)) gFnTy .lvalue pos0) false false [])
          (.mk (.pointer gFnTy) {} none))
        #[rd "s" dblTy, cast (rd "n" intTy) fltTy] gTy false) dblTy))] }

/-- `double f(double x, int n)`, the definition. -/
def cF : FunctionDecl :=
  { name := "f", symbol := "f", type := .mk dblTy [dblTy, intTy] false true, linkage := .external,
    definition := .external, isInline := false, noreturn := false, body := some cBody, loc := pos0 }

/-- The unit. -/
def cUnit : Program := { (default : Program) with target := "x86_64-linux", functions := #[cG, cF] }

/-- The lowered unit. -/
def cLcs : List Lc.Unit := match [cUnit].mapM (lowerAt true) with | .ok u => u | .error _ => []

/-- The lowering at `true` accepts the unit. -/
theorem cUnit_ok : ([cUnit].mapM (lowerAt true)).isOk = true := by decide +kernel

/-- The lowering without the floats slice refuses it. -/
theorem cUnit_refused : (lowerAt false cUnit).isOk = false := by decide +kernel

theorem cUnit_lowers : [cUnit].mapM (lowerAt true) = .ok cLcs := by
  have h := cUnit_ok
  unfold cLcs
  revert h
  cases [cUnit].mapM (lowerAt true) with
  | ok u => intro _; rfl
  | error e => intro h; cases h

instance : Profiles [cUnit] := { profile := fun _ => C.Profile.base }

/-- **The unit links** (`C.Linked.WF`). -/
theorem cUnit_wf : (srcL [cUnit]).WF := by
  have hs : (srcL [cUnit]).syms = [⟨none, "g"⟩, ⟨none, "f"⟩] := by decide +kernel
  have hog : (srcL [cUnit]).objDecls ⟨none, "g"⟩ = [] := by decide +kernel
  have hof : (srcL [cUnit]).objDecls ⟨none, "f"⟩ = [] := by decide +kernel
  have hodg : (srcL [cUnit]).objDefs ⟨none, "g"⟩ = [] := by decide +kernel
  have hodf : (srcL [cUnit]).objDefs ⟨none, "f"⟩ = [] := by decide +kernel
  have hfg : (srcL [cUnit]).funDecls ⟨none, "g"⟩ = [(0, cG)] := rfl
  have hff : (srcL [cUnit]).funDecls ⟨none, "f"⟩ = [(0, cF)] := rfl
  have hfdg : (srcL [cUnit]).funDefs ⟨none, "g"⟩ = [] := rfl
  have hfdf : (srcL [cUnit]).funDefs ⟨none, "f"⟩ = [(0, cF, cBody)] := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?tlsNoRef, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by decide, fun u hu u' hu' => by
    obtain rfl : u = 0 := by simpa using hu
    obtain rfl : u' = 0 := by simpa using hu'
    rfl⟩
  case tlsNoRef =>
    intro u P hP g hg
    rcases u with _ | u <;> simp only [List.getElem?_cons_zero, List.getElem?_cons_succ,
      List.getElem?_nil, reduceCtorEq, Option.some.injEq] at hP
    subst hP
    rw [show cUnit.globals = #[] from rfl] at hg; simp at hg
  · intro P hP; simp only [List.mem_singleton] at hP; subst hP; rfl
  all_goals intro s hs'; rw [hs] at hs'; simp only [List.mem_cons, List.not_mem_nil, or_false] at hs'
  all_goals rcases hs' with rfl | rfl
  all_goals simp only [hog, hof, hodg, hodf, hfg, hff, hfdg, hfdf, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq, false_implies, implies_true, List.length_nil, List.length_cons]
  all_goals first | decide | trivial | rfl |
    exact C.Linked.compatTy_none (by decide +kernel) |
    (intro h; exact absurd h (by decide)) |
    (intro h; simp [cF, cG] at h)

/-- **The setting at `true`, closed**, for the unit. -/
theorem cUnit_setting : SettingAt ⟨true, false, false, false, false⟩ [cUnit] cLcs := settingAt (lowersAt_iff_mapM.2 cUnit_lowers) cUnit_wf

/-- **The closed refinement at `true`**: from any startup memory of the C
unit, in any environment, the lowered unit refines it. -/
theorem cUnit_refines (E : C.EnvSpec) (m₀ : C.Mem) (hm : C.InitMem (srcL [cUnit]) m₀) :
    Refines (Lc.lts cLcs E) (.wait [] m₀, []) (C.openLTS (srcL [cUnit]) E) (.wait [] m₀, []) :=
  correctAt (lowersAt_iff_mapM.2 cUnit_lowers) (RetainedOK.of_nil rfl) cUnit_wf (.of_initMem hm)

/-- **The setting at `mem := true`**, for the same unit (`settingAt` at
any `mem`, `checkAt_mem`). -/
theorem cUnit_setting_mem : SettingAt ⟨true, false, false, false, true⟩ [cUnit] cLcs :=
  settingAt ((lowersAt_iff_mapM.2 cUnit_lowers).withMem true) cUnit_wf

/-- **The closed refinement at `mem := true`** (`correctAt` at any `mem`). -/
theorem cUnit_refines_mem (E : C.EnvSpec) (m₀ : C.Mem) (hm : C.InitMem (srcL [cUnit]) m₀) :
    Refines (Lc.lts cLcs E) (.wait [] m₀, []) (C.openLTS (srcL [cUnit]) E) (.wait [] m₀, []) :=
  correctAt ((lowersAt_iff_mapM.2 cUnit_lowers).withMem true) (RetainedOK.of_nil rfl) cUnit_wf (.of_initMem hm)

/-! ### An undefined function returning a structure in memory

The unit with, besides, `struct big { long a, b, c; };` and the
declaration `struct big h(int);`, which nothing calls and no unit
defines. Its result is returned in memory (`C.retInMem`), and the setting
at `mem := true` holds for it: no premise asks a function returned in
memory to be defined in the program (Quake Q5 PR C2-low-1b-iii-B). -/

def longTy : QualType := .mk (.int .long) {} none

/-- `struct big { long a, b, c; }`, 24 bytes at 8. -/
def cBig : Composite :=
  { tag := some "big", isUnion := false, size := 24, align := 8, complete := true, hasFlexibleArray := false,
    packed := false,
    members := #[{ name := some "a", type := longTy, offset := 0, align := 8 },
      { name := some "b", type := longTy, offset := 8, align := 8 },
      { name := some "c", type := longTy, offset := 16, align := 8 }] }

def bigTy : QualType := .mk (.composite 0) {} none

/-- `struct big (int)`. -/
def hTy : FunType := .mk bigTy [intTy] false true

/-- `struct big h(int);`, a declaration. -/
def cH : FunctionDecl :=
  { name := "h", symbol := "h", type := hTy, linkage := .external, definition := .none, isInline := false,
    noreturn := false, body := none, loc := pos0 }

/-- The unit with `struct big` and `h`. -/
def mUnit : Program := { cUnit with composites := #[cBig], functions := #[cH, cG, cF] }

/-- The lowered unit. -/
def mLcs : List Lc.Unit := match [mUnit].mapM (lowerAt true) with | .ok u => u | .error _ => []

/-- The lowering at `true` accepts the unit. -/
theorem mUnit_ok : ([mUnit].mapM (lowerAt true)).isOk = true := by decide +kernel

theorem mUnit_lowers : [mUnit].mapM (lowerAt true) = .ok mLcs := by
  have h := mUnit_ok
  unfold mLcs
  revert h
  cases [mUnit].mapM (lowerAt true) with
  | ok u => intro _; rfl
  | error e => intro h; cases h

/-- `h`'s result is returned in memory. -/
theorem mUnit_retInMem : C.retInMem Target.x86_64_linux mUnit.composites mUnit.enums hTy.ret.ty = true := by
  decide +kernel

instance : Profiles [mUnit] := { profile := fun _ => C.Profile.base }

/-- No unit defines `h`. -/
theorem mUnit_noDef : (srcL [mUnit]).funDefs ⟨none, "h"⟩ = [] := rfl

/-- **The unit links** (`C.Linked.WF`). -/
theorem mUnit_wf : (srcL [mUnit]).WF := by
  have hs : (srcL [mUnit]).syms = [⟨none, "g"⟩, ⟨none, "f"⟩] := by decide +kernel
  have hog : (srcL [mUnit]).objDecls ⟨none, "g"⟩ = [] := by decide +kernel
  have hof : (srcL [mUnit]).objDecls ⟨none, "f"⟩ = [] := by decide +kernel
  have hodg : (srcL [mUnit]).objDefs ⟨none, "g"⟩ = [] := by decide +kernel
  have hodf : (srcL [mUnit]).objDefs ⟨none, "f"⟩ = [] := by decide +kernel
  have hfg : (srcL [mUnit]).funDecls ⟨none, "g"⟩ = [(0, cG)] := rfl
  have hff : (srcL [mUnit]).funDecls ⟨none, "f"⟩ = [(0, cF)] := rfl
  have hfdg : (srcL [mUnit]).funDefs ⟨none, "g"⟩ = [] := rfl
  have hfdf : (srcL [mUnit]).funDefs ⟨none, "f"⟩ = [(0, cF, cBody)] := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?tlsNoRef, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by decide, fun u hu u' hu' => by
    obtain rfl : u = 0 := by simpa using hu
    obtain rfl : u' = 0 := by simpa using hu'
    rfl⟩
  case tlsNoRef =>
    intro u P hP g hg
    rcases u with _ | u <;> simp only [List.getElem?_cons_zero, List.getElem?_cons_succ,
      List.getElem?_nil, reduceCtorEq, Option.some.injEq] at hP
    subst hP
    rw [show mUnit.globals = #[] from rfl] at hg; simp at hg
  · intro P hP; simp only [List.mem_singleton] at hP; subst hP; rfl
  all_goals intro s hs'; rw [hs] at hs'; simp only [List.mem_cons, List.not_mem_nil, or_false] at hs'
  all_goals rcases hs' with rfl | rfl
  all_goals simp only [hog, hof, hodg, hodf, hfg, hff, hfdg, hfdf, List.mem_cons, List.not_mem_nil,
    or_false, forall_eq, false_implies, implies_true, List.length_nil, List.length_cons]
  all_goals first | decide | trivial | rfl |
    exact C.Linked.compatTy_none (by decide +kernel) |
    (intro h; exact absurd h (by decide)) |
    (intro h; simp [cF, cG, cH] at h)

/-- **The setting at `mem := true`**, for the unit with `h` (`settingAt`
at any `mem`). -/
theorem mUnit_setting_mem : SettingAt ⟨true, false, false, false, true⟩ [mUnit] mLcs :=
  settingAt ((lowersAt_iff_mapM.2 mUnit_lowers).withMem true) mUnit_wf

/-! ### Binding a floating parameter -/

/-- The lowering of `f`, as a function of its result: its parameters are
`x` in slot 0 as binary64 and `n` in slot 1 as a 32-bit `int`. -/
theorem cF_params {fn : Lc.Func} (hf : Lower.func Target.x86_64_linux cUnit.view cF cBody true = .ok fn) :
    fn.params = [(0, .flt .f64), (1, .int .b32 true)] := by
  have : (match Lower.func Target.x86_64_linux cUnit.view cF cBody true with
    | .ok fn => fn.params | .error _ => []) = [(0, .flt .f64), (1, .int .b32 true)] := by decide +kernel
  rw [hf] at this; exact this

/-- binary64 `-0.0`. -/
def negZero64 : BitVec 64 := 0x8000000000000000

/-- **Entering `f` with `x = -0.0`**: a lowered binding of the arguments
`-0.0` and `3` (`BindParams`, the target's) is C's binding of `f`'s
parameters to the same values (`C.BindParams`, from `actR_entry` on the
closed setting), with the activations related at `true`; `-0.0` is its
own value at entry (`C.entryVal`, a prototyped `double` parameter), so
C's binding initialises the parameter object of `x` with it at the
chunk of a binary64 (`C.accessOf`), whose encoding is eight
little-endian bytes ending in `0x80`, the sign (`C.Mem.encode`); the
lowering gives `x` slot 0 as binary64. This checks the binding relation,
the chunk and the encoding, not the bytes of the resulting memory. -/
example {fn : Lc.Func} (hf : Lower.func Target.x86_64_linux cUnit.view cF cBody true = .ok fn) {m m' : C.Mem} {σ' bs}
    (h : BindParams fn.slots (fn.tables.declTy 0) (fun _ => none) m fn.params [.f64 negZero64, .int 3] σ' m' bs) :
    (∃ a', C.BindParams (srcL [cUnit]) (C.Act.start 0 cF cBody) m cBody.params.toList [.f64 negZero64, .int 3] a' m' bs ∧
      ActRAt true [cUnit] cLcs cUnit a' { Lc.Act.start 0 fn [.f64 negZero64, .int 3] with slots := σ' } ∧ a'.body = cBody) ∧
    C.entryVal Target.x86_64_linux #[] dblTy.ty dblTy.ty (.f64 negZero64) = .f64 negZero64 ∧
    C.accessOf Target.x86_64_linux #[] dblTy = some (.flt .f64, 8) ∧
    C.Mem.encode (.flt .f64) (.f64 negZero64) = some ([0, 0, 0, 0, 0, 0, 0, 0x80].map .int) ∧
    fn.params[0]? = some (0, .flt .f64) := by
  have hd : (srcL [cUnit]).funDefIn 0 "f" = some (cF, cBody) := rfl
  have hD := (cUnit_setting.defs 0 "f" cUnit cF cBody fn rfl hd hf).1 (by decide)
  have hv : Pw (EntryId Target.x86_64_linux ((srcL [cUnit]).enums 0)) cBody.params.toList [.f64 negZero64, .int 3] :=
    .cons rfl (.cons (by unfold EntryId; decide) .nil)
  exact ⟨actR_entry rfl hf hD.entry (C.retInMem_of_notComp hD.retNotComp) hv h, rfl, rfl, by decide, by rw [cF_params hf]; rfl⟩

/-! ### The external call's signature -/

/-- A call's direct callee (`none` for a call through a pointer). -/
def directOf : Callee → Option SymRef
  | .direct r => some r
  | .indirect _ => none

/-- The callees and signatures of a statement's call instructions, in
order. -/
def callSigs : Lc.Stmt → List (Option SymRef × Sig)
  | .instr (.call _ f sig _) => [(directOf f, sig)]
  | .seq a b | .ite _ a b => callSigs a ++ callSigs b
  | .block b | .loop b | .scope _ b | .label _ b | .switch _ b | .case _ _ _ b | .dflt _ b => callSigs b
  | _ => []

/-- The callees and signatures of the calls in the lowered bodies of the
functions named `f`. -/
def callSigsOf (us : List Lc.Unit) (f : String) : List (Option SymRef × Sig) :=
  (us.flatMap (·.funcs)).flatMap fun fn => if fn.name.name == f then callSigs fn.body else []

/-- **The lowered call of `g` and the lowered declarations of `g`
agree**: the one call in `f`'s lowered body is a direct call of the
external symbol `g` with the signature `(binary64, binary32) →
binary64`, and every lowered declaration of the symbol it calls has
that signature (`Lc.ExtSigOK`, which `Lc.CallStep.external` asks), and
there is one; all decided by the kernel on the lowered unit. -/
example : callSigsOf cLcs "f" =
      [(some { name := "g", internal := false }, { params := [.flt .f64, .flt .f32], ret := some (.flt .f64), fnParams := [false, false] })] ∧
    (∀ c ∈ callSigsOf cLcs "f", ∀ r, c.1 = some r → Lc.ExtSigOK (cLcs.map (·.decls)) r.name c.2) ∧
    ∃ ds ∈ cLcs.map (·.decls), ∃ d ∈ ds, d.name = { name := "g", internal := false } := by
  have hc : callSigsOf cLcs "f" =
      [(some { name := "g", internal := false }, { params := [.flt .f64, .flt .f32], ret := some (.flt .f64), fnParams := [false, false] })] := by
    decide +kernel
  refine ⟨hc, ?_, by decide +kernel⟩
  rw [hc]
  intro c hs r hr
  rw [List.mem_singleton] at hs; subst hs
  cases hr
  unfold Lc.ExtSigOK Lc.DeclSigOK; decide +kernel

/-! ### A floating object at startup -/

/-- `double d0 = -0.0;`, a definition. -/
def d0 : GlobalVar :=
  { name := "d0", symbol := "d0", type := dblTy, linkage := .external, status := .definition, threadLocal := false,
    align := 8, init := some { typed := .scalar (dc 0x8000000000000000), flat := #[.float64 0x8000000000000000] },
    readOnly := false, loc := pos0 }

def dUnit : Program := { (default : Program) with target := "x86_64-linux", globals := #[d0] }

def dLcs : List Lc.Unit := match [dUnit].mapM (lowerAt true) with | .ok u => u | .error _ => []

/-- The lowering at `true` accepts it and the lowering without the
floats slice refuses it. -/
theorem dUnit_lowers : [dUnit].mapM (lowerAt true) = .ok dLcs ∧ (lowerAt false dUnit).isOk = false := by
  have h : ([dUnit].mapM (lowerAt true)).isOk = true := by decide +kernel
  refine ⟨?_, by decide +kernel⟩
  unfold dLcs
  revert h
  cases [dUnit].mapM (lowerAt true) with
  | ok u => intro _; rfl
  | error e => intro h; cases h

instance : Profiles [dUnit] := { profile := fun _ => C.Profile.base }

/-- **A startup memory of a unit defining a `double` object** has
objects of positive sizes (`objPos_init` at `true`, through
`objDef_pos`); the `double`'s object size is 8 bytes. This checks the
type's size, not the size of `d0`'s block in `m₀`. -/
example {m₀ : C.Mem} (hm : C.InitMem (srcL [dUnit]) m₀) :
    CStep.ObjPos m₀ ∧ C.objSize Target.x86_64_linux #[] #[] d0.type.ty = some 8 :=
  ⟨objPos_init (lowersAt_iff_mapM.2 dUnit_lowers.1) (SF.lowerAt_units (lowersAt_iff_mapM.2 dUnit_lowers.1)) hm,
    by decide⟩

/-! ### Totality at `true` (`Lower.total`)

The intake's premises at `true` hold for the unit, so `total` gives its
lowering at `true` and that lowering's `Lc.Ok`. At `false` the slice's
check refuses the unit, so the premises at `false` do not hold. -/

theorem cUnit_inSlice : Frontend.Slice.InSliceAt true cUnit := by
  unfold Frontend.Slice.InSliceAt; decide +kernel
theorem cUnit_notInSlice : ¬ Frontend.Slice.InSliceAt false cUnit := by
  unfold Frontend.Slice.InSliceAt; decide +kernel
theorem cUnit_bounds : Frontend.Bounds cUnit := by decide +kernel
theorem cUnit_names : Frontend.Names cUnit := by decide +kernel
theorem cUnit_typed : Frontend.TypedAt true cUnit := by
  show Frontend.Typed.checkAt true cUnit false true = true; decide +kernel
theorem cUnit_typed0 : Frontend.Typed.checkAt true cUnit false false = true := by decide +kernel
theorem cUnit_scoped : Proof.Progress.Scoped cUnit := by decide +kernel

/-- `Lower.total` at `true` for the unit. -/
theorem cUnit_total : ∃ q, lowerAt true cUnit = .ok q ∧ Lc.Ok q :=
  total cUnit_inSlice cUnit_bounds cUnit_names cUnit_typed0 cUnit_scoped

/-- The unit that `total` gives is the one the closed setting uses. -/
example : ∃ q, cLcs = [q] ∧ Lc.Ok q := by
  obtain ⟨q, hq, hok⟩ := cUnit_total
  have h : [cUnit].mapM (lowerAt true) = .ok [q] := by
    rw [List.mapM_cons, hq]; rfl
  rw [cUnit_lowers] at h
  exact ⟨q, Except.ok.inj h, hok⟩

/-- At `true`, `total` is the theorem of the compiler's pins (#692,
S3b): its flag-indexed premises are `InSlice` and `Typed` (with `Bounds`,
`Names` and `Scoped`), and its lowering is `lower` (`lowerAt_true`). -/
example {p : Program} (h1 : Frontend.Slice.InSlice p) (h2 : Frontend.Bounds p) (hn : Frontend.Names p)
    (h3 : Frontend.Typed p) (h4 : Proof.Progress.Scoped p) : ∃ q, lower p = .ok q ∧ Lc.Ok q := by
  rw [← lowerAt_true]; exact total (fl := true) (vo := true) h1 h2 hn h3 h4

/-- The lowering, the compiler's, accepts the unit of the floats slice. -/
theorem cUnit_lower : (lower cUnit).isOk = true := by decide +kernel

end VerifiedCC.Proof.Lower.ClosedAtTests
