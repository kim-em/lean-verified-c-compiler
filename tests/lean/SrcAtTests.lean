/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.Correctness
import VerifiedCC.C.SemTestsCommonRewrite
import Driver.CLinkCheck
import VerifiedCC.C.SemTestsAtomics
import VerifiedCC.C.SemTestsMainArgv
import VerifiedCC.C.SemTestsEvalOrderSteps
import VerifiedCC.Proof.CStep.Snap

/-!
# The statements' linked source `srcAt`, over AST units (issue #1076)

Tests of `Main.srcAt` (docs/design/COMMONS.md, section 3) over source
units and foreign components, the intake still refusing commons (the
checked C replays are PR 4's):

* **the retained entity with no direct use**: unit A defines the common
  `x` and never names it, declares `extern int *p;` and reads `*p`;
  foreign code has `int x = 7;` (and `int *p = &x;`). The foreign
  regular `x` overrides A's common (`retained_overridden`), and `x`
  survives as a symbol of `srcAt` (`retained_syms`) and as an object of
  the interface `Open.ifaceOf (srcAt …)` (`retained_objs`). Without the
  foreign `x`, the common is A's own definition: it stays a source
  symbol (`retained_own_syms`) and is a unit-owned definition, so no
  object of the environment in the interface (`retained_own_objs`);
* **a strong definition in another unit shadows the common, through
  `srcAt`**: unit A has the common `x`, then `int y;` and `int *p = &y;`,
  unit B `int x = 7;`, with no foreign code. `srcAt` starts from `srcJ`:
  B's definition is the only one of `x` (`ab_objDefs_x`, while `srcOf`
  keeps both, `ab_srcOf_objDefs_x`), and the retained declaration keeps
  the block order `x, y, p`, so `&y` names block 1 (`ab_syms`,
  `ab_statics`, `ab_resolve_y`);
* **the read gives 7, at the source**: `mR` is a startup memory of that
  `srcAt` (`mR_init`) whose environment blocks hold `x = 7` and `p = &x`;
  A's `p` names `p`'s block (`resolve_p`), its load gives the pointer to
  `x`'s block (`load_p`), and the load through it gives 7 (`load_x`,
  `seven`; C17 6.6p9, 6.5.3.2p4), and the state `(.wait [] mR, [])` is
  an initial state of the open semantics (`SR_boots`). In every startup memory of `srcAt`,
  `x`'s block is the environment's (`srcAt_x_env`); under `srcOf`, the
  control, it is A's own block of four zero bytes (`srcOf_x_zero`). And
  the run: from the startup state `(.wait [] mR, [])` the environment
  calls `g`, `return *p;` evaluates step by step, and `g` returns the
  32-bit `int` 7 to the environment (`g_returns_seven`, the trace
  `[callIn, retOut 7]`). The same run from `mI`, where `p` holds `&x`'s
  address as the image's integer bytes, as an `ImageMem` startup memory
  gives it: the load of `p` reconstructs the pointer to `x` from them
  (`Decode.ptrInts`, `IntToPtr`; `loadI_p`, `gI_boots_returns_seven`).
  The checked C-replay version is PR 4's;
* **`(srcAt …).WF`, by the link check `wfCheck`, on the rewritten
  AST**: unit A has the common `x`; unit B declares `x` hidden and uses
  it; foreign code defines `int x = 7;`. Under `srcJ` A defines `x`, so
  the check passes (a `#guard`; `hidden_srcJ_def`); under `srcAt` the
  foreign `x` overrides A's common, which becomes a declaration, so B's
  used hidden declaration has no definition among the units
  (`Linked.WF.visDef`): the check fails (a `#guard`) and the units do
  not link (`hidden_srcAt_not_WF`). The default-visibility
  control passes (`default_srcAt_wf`). `wfCheck` is sound
  (`Driver.CLinkCheck.wfCheck_sound`), so `default_srcAt_WF` is the
  statements' premise itself.
-/

namespace VerifiedCC.Main.SrcAtTests

open VerifiedCC.Target LeanCFrontend LeanCFrontend.Ast
open VerifiedCC.C.SemTests VerifiedCC.C.SemTestsR1 VerifiedCC.C.SemTestsLinkAttrs VerifiedCC.C.SemTestsCommonRewrite

/-- The options of a test unit with tag `t`. -/
def o (t : String) : Compile.Opts :=
  { debugLines := false, debugPrefixMap := [], unitTag := t, profile := VerifiedCC.C.Profile.base,
    codeModel := .nonPic }

/-- `int *` -/
def ptrTy : QualType := .mk (.pointer intTy) {} none

/-- `p`, the lvalue. -/
def pV : Ast.Expr := .mk (.var (.global "p")) ptrTy .lvalue default
/-- `p`'s value (lvalue conversion). -/
def loadPN : ExprNode := .conv .lvalue pV false false []
/-- `*p`. -/
def derefPN : ExprNode := .deref (.mk loadPN ptrTy .rvalue default) false
/-- `*p`'s value. -/
def loadXN : ExprNode := .conv .lvalue (.mk derefPN intTy .lvalue default) false false []
/-- The returned expression. -/
def retE : Ast.Expr := .mk loadXN intTy .rvalue default

/-- The body of `int g(void) { return *p; }`. -/
def gBody : FunctionBody := { mainRet0 with body := .ret (some retE) }

/-- `int g(void) { return *p; }` -/
def readP : FunctionDecl := { fd "g" .external .external (some gBody) with type := mainTy }

/-- `extern int *p;` -/
def gpDecl : GlobalVar := { gv "p" .external .declaration with type := ptrTy, align := 8 }

/-- Unit A: the common `int x;`, never named, and `extern int *p;`, read through. -/
def uR : List (Compile.Opts × Ast.Program) := [(o "u1", unitOf #[gx, gpDecl] #[readP])]

/-- Foreign `int x = 7;` and `int *p = &x;`, in one `.data` piece, at
`0x2000` and `0x2008`. The source side uses this component only to
resolve the names (`x`, defined here, overrides A's common); the startup
memory `mR` below is a separate fixture of the source semantics, whose
blocks have addresses of their own (`x` at `0x1000`, `p` at `0x2000`),
not this link's. -/
def fXP : Link.Component where
  relro := []
  foreign := true
  pieces := [Link.opaquePiece .data 0x2000 16 [("x", 0), ("p", 8)]]
  defs := [{ name := "x", func := false, size := 4 }, { name := "p", func := false, size := 8 }]

theorem retained_overridden : overriddenCommons uR [fXP] = ["x"] := by decide +kernel

theorem retained_syms : ⟨none, "x"⟩ ∈ (srcAt Target.x86_64_linux uR [fXP]).syms :=
  List.elem_iff.mp (by decide +kernel)

theorem retained_objs : ("x", 4, 4) ∈ (Open.ifaceOf (srcAt Target.x86_64_linux uR [fXP]) ["u1"]).objs :=
  List.elem_iff.mp (by decide +kernel)

/-- The control: with no foreign `x`, nothing is overridden, and the
common is A's definition: a symbol, but no object of the environment in
the interface. -/
theorem retained_own_overridden : overriddenCommons uR [] = [] := by decide +kernel

theorem retained_own_syms : ⟨none, "x"⟩ ∈ (srcAt Target.x86_64_linux uR []).syms :=
  List.elem_iff.mp (by decide +kernel)

theorem retained_own_objs : (Open.ifaceOf (srcAt Target.x86_64_linux uR []) ["u1"]).objs.any (·.1 == "x") = false := by
  decide +kernel

/-! ## A strong definition shadows a common, through `srcAt` -/

/-- Unit A: the common `x`, then `int y;` and `int *p = &y;`; unit B:
`int x = 7;` (`SemTestsCommonRewrite.LAB`, as compiled units). -/
def uAB : List (Compile.Opts × Ast.Program) := [(o "u1", unitOf #[gx, gy, gp] #[]), (o "u2", unitOf #[gx7] #[])]

/-- No foreign code, so nothing is overridden: the shadowing is `srcJ`'s. -/
theorem ab_overridden : overriddenCommons uAB [] = [] := by decide +kernel

/-- B's definition is the only one of `x` in `srcAt`. -/
theorem ab_objDefs_x :
    ((srcAt Target.x86_64_linux uAB []).objDefs ⟨none, "x"⟩).map (fun (u, g) => (u, g.status, g.init.isSome)) =
      [(1, .definition, true)] := by decide +kernel

/-- The control: `srcOf` keeps A's common as a second definition. -/
theorem ab_srcOf_objDefs_x : ((srcOf Target.x86_64_linux uAB).objDefs ⟨none, "x"⟩).map (·.1) = [0, 1] := by
  decide +kernel

/-- The retained declaration keeps `x` first: the order `x, y, p`. -/
theorem ab_syms : (srcAt Target.x86_64_linux uAB []).syms = [⟨none, "x"⟩, ⟨none, "y"⟩, ⟨none, "p"⟩] := by
  decide +kernel

theorem ab_statics : (srcAt Target.x86_64_linux uAB []).statics = [⟨none, "x"⟩, ⟨none, "y"⟩, ⟨none, "p"⟩] := by
  decide +kernel

/-- `&y`, in A's `p`, names block 1. -/
theorem ab_resolve_y : (srcAt Target.x86_64_linux uAB []).resolve 0 "y" = some 1 := by decide +kernel

/-! ## The read of `*p` gives 7, at the source

In the retained-entity fixture's `srcAt`, `x` and `p` are both objects
of the environment (no unit defines them). `mR` is a startup memory of it
(`mR_init`): block 0 is `x`, the environment's, holding `7`; block 1 is
`p`, the environment's, holding the whole pointer `&x`; block 2 is `g`.
A's `p` names block 1 (`resolve_p`), the load of `p` gives the pointer to
block 0 (`load_p`), and the load through it gives 7 (`load_x`,
`seven`): C17 6.5.3.2p4, the value of the object `p` points to, whose
initialiser `7` is foreign (6.6p9: `&x` an address constant). The block
of `x` is the environment's in every startup memory of `srcAt`
(`srcAt_x_env`), never a zero-filled block of ours; under `srcOf`, which
keeps A's common as its definition, it is always A's own block, of four
zero bytes (`srcOf_x_zero`). -/

/-- The statements' linked source of the fixture. -/
abbrev SR : C.Linked := srcAt Target.x86_64_linux uR [fXP]

theorem one_eq {α : Type} {l : List α} (a : α) (h : l.length = 1) : l = [l.headD a] := by
  match l, h with
  | [_], _ => rfl

/-- The declaration of `x` in `srcAt`: A's common after the override. -/
def dX : Nat × GlobalVar := (SR.objDecls ⟨none, "x"⟩).headD (0, gx)

/-- The declaration of `p`. -/
def dP : Nat × GlobalVar := (SR.objDecls ⟨none, "p"⟩).headD (0, gx)

theorem sr_syms : SR.syms = [⟨none, "x"⟩, ⟨none, "p"⟩, ⟨none, "g"⟩] := by decide +kernel
theorem sr_strs : SR.strs = [] := by decide +kernel
theorem sr_decls_x : SR.objDecls ⟨none, "x"⟩ = [dX] := one_eq _ (by decide +kernel)
theorem sr_decls_p : SR.objDecls ⟨none, "p"⟩ = [dP] := one_eq _ (by decide +kernel)

/-- `x` is A's declaration of an `int`, no longer a common definition. -/
theorem dX_facts : dX.1 = 0 ∧ dX.2.align = 4 ∧ dX.2.threadLocal = false ∧ dX.2.type = intTy ∧
    dX.2.status = .declaration ∧ dX.2.common = false := by decide +kernel

theorem dP_facts : dP.1 = 0 ∧ dP.2.align = 8 ∧ dP.2.threadLocal = false ∧ dP.2.type = ptrTy := by decide +kernel

/-- `x`, the environment's, at `0x1000`, holding `7`. -/
def bxR : C.Block :=
  { size := 4, align := 4, contents := fun i => .int ((C.bytesOfInt 4 7).getD i 0), alive := true, addr := some 4096,
    exposed := true, born := 0, died := none, shared := true, kind := .object true, owner := .env,
    volatile := [], ty := SR.declTy dX.1 dX.2.type }

/-- `p`, the environment's, at `0x2000`, holding the whole pointer `&x`. -/
def bpR : C.Block :=
  { size := 8, align := 8, contents := fun i => if i < 8 then .frag (.blk 0 0) i else .undef, alive := true,
    addr := some 8192, exposed := true, born := 0, died := none, shared := true, kind := .object true, owner := .env,
    volatile := [], ty := SR.declTy dP.1 dP.2.type }

/-- `g`, A's, at `0x3000`. -/
def bgR : C.Block :=
  { size := 1, align := 1, contents := fun _ => .undef, alive := true, addr := some 12288, exposed := true, born := 0,
    died := none, volatile := [], shared := true, kind := .function (some 0) "g", owner := .unit, ty := .untyped }

def mR : C.Mem :=
  { blocks := fun b => match b with
      | 0 => some bxR
      | 1 => some bpR
      | 2 => some bgR
      | _ => none,
    next := 3, clock := 1, retMasks := [], vaSlots := fun _ _ => none, ambRep := id, vaLive := fun _ _ => false }

theorem mR_cases (b : C.BlockId) (blk : C.Block) (h : mR.blocks b = some blk) :
    (b = 0 ∧ blk = bxR) ∨ (b = 1 ∧ blk = bpR) ∨ (b = 2 ∧ blk = bgR) := by
  match b, h with
  | 0, h => exact .inl ⟨rfl, (Option.some.inj h).symm⟩
  | 1, h => exact .inr (.inl ⟨rfl, (Option.some.inj h).symm⟩)
  | 2, h => exact .inr (.inr ⟨rfl, (Option.some.inj h).symm⟩)
  | _ + 3, h => cases h

theorem mR_grid : VerifiedCC.C.SemTestsMainArgv.Grid mR := by
  intro b blk hb
  rcases mR_cases b blk hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    exact ⟨by decide, by decide, by decide, fun a ha => by cases ha; rfl⟩

/-- **`mR` is a startup memory of `srcAt`**, with `x` and `p` the
environment's. -/
theorem mR_init : C.InitMem SR mR := by
  refine ⟨by rw [sr_syms, sr_strs]; decide, rfl, fun b s h => ?_, fun i x h => by simp [sr_strs] at h,
    fun b h₁ h₂ => ?_, fun b h => ?_, fun b blk hb _ _ => ?_, fun b blk hb => ?_, fun b blk hb => ?_, fun b blk hb => ?_,
    fun _ => rfl, fun _ => rfl, rfl, rfl, fun _ => rfl, rfl, ⟨_, VerifiedCC.C.SemTestsMainArgv.consistent_grid _ mR_grid rfl⟩,
    fun _ _ => rfl, fun _ _ => rfl, fun b blk hb => ?_, fun b blk hb => ?_⟩
  · rw [sr_syms] at h
    match b, h with
    | 0, h =>
      cases h
      obtain ⟨h1, h2, h3, h4, -⟩ := dX_facts
      refine ⟨bxR, rfl, .objEnv (u := dX.1) (g := dX.2) (by rw [sr_decls_x]; exact List.mem_singleton_self _)
        (List.isEmpty_iff.mp (by decide +kernel)) ?_
        h2.symm (fun d hd' => by rw [sr_decls_x, List.mem_singleton] at hd'; subst hd'; rw [h2]; exact Nat.dvd_refl _)
        (by rw [h4]; rfl) rfl (by decide) (by rw [sr_decls_x, List.flatMap_singleton, h4, h1]; decide +kernel)
        ⟨_, by rw [sr_decls_x]; exact List.mem_singleton_self _, rfl, by rw [h4, h1]; decide +kernel⟩,
        rfl, rfl, rfl⟩
      intro d hd' n hn
      rw [sr_decls_x, List.mem_singleton] at hd'
      subst hd'
      rw [h4, h1] at hn
      injection hn
    | 1, h =>
      cases h
      obtain ⟨h1, h2, h3, h4⟩ := dP_facts
      refine ⟨bpR, rfl, .objEnv (u := dP.1) (g := dP.2) (by rw [sr_decls_p]; exact List.mem_singleton_self _)
        (List.isEmpty_iff.mp (by decide +kernel)) ?_
        h2.symm (fun d hd' => by rw [sr_decls_p, List.mem_singleton] at hd'; subst hd'; rw [h2]; exact Nat.dvd_refl _)
        (by rw [h4]; rfl) rfl (by decide) (by rw [sr_decls_p, List.flatMap_singleton, h4, h1]; decide +kernel)
        ⟨_, by rw [sr_decls_p]; exact List.mem_singleton_self _, rfl, by rw [h4, h1]; decide +kernel⟩,
        rfl, rfl, rfl⟩
      intro d hd' n hn
      rw [sr_decls_p, List.mem_singleton] at hd'
      subst hd'
      rw [h4, h1] at hn
      injection hn
    | 2, h => cases h; exact ⟨bgR, rfl, .fnUnit rfl rfl rfl rfl rfl rfl rfl, rfl, rfl, rfl⟩
    | _ + 3, h => cases h
  · rw [sr_syms, sr_strs] at h₁
    exact absurd h₂ (by simp [mR]; omega)
  · match b, h with
    | _ + 3, _ => rfl
  · intro i hi
    rcases mR_cases b blk hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact .inl ⟨_, rfl⟩
    · refine .inr ⟨0, 0, 0, bxR, Nat.zero_le _, by simpa [bpR] using hi, Nat.le_refl _, ?_, rfl,
        .inl ⟨⟨none, "x"⟩, by rw [sr_syms]; rfl, rfl⟩, by decide, ?_⟩
      · simp [C.Mem.getBytes, bpR, List.range, List.range.loop]
      · intro s hs d hd
        rw [sr_syms] at hs
        cases hs
        rw [sr_decls_x, List.mem_singleton] at hd
        subst hd; exact dX_facts.2.2.1
    · cases ‹bgR.isObject = true›
  · rcases mR_cases b blk hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨fun _ => .sym (s := ⟨none, "x"⟩) (by rw [sr_syms]; rfl) rfl, fun _ => rfl⟩
    · exact ⟨fun _ => .sym (s := ⟨none, "p"⟩) (by rw [sr_syms]; rfl) rfl, fun _ => rfl⟩
    · exact ⟨fun _ => .sym (s := ⟨none, "g"⟩) (by rw [sr_syms]; rfl) rfl, fun _ => rfl⟩
  · rcases mR_cases b blk hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  · rcases mR_cases b blk hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  · rcases mR_cases b blk hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  · rcases mR_cases b blk hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl

/-- `SR` links: its link check passes (`Driver.CLinkCheck.wfCheck_sound`). -/
theorem SR_wf : SR.WF := Driver.CLinkCheck.wfCheck_sound (by decide +kernel)

/-- No unit defines an object of `SR`: `x` and `p` are the environment's. -/
theorem sr_objDefs_nil : ∀ s ∈ SR.syms, SR.objDefs s = [] := by rw [sr_syms]; decide +kernel

/-- **`(.wait [] mR, [])` is an initial state of the open semantics of
`srcAt`** (`C.openInit`): `SR` links, `mR` is a startup memory of it
(`mR_init`), and its static initialisers are defined, vacuously, as no
unit defines an object. -/
theorem SR_boots : C.openInit SR (.wait [] mR, []) := by
  refine ⟨SR_wf, rfl, mR, mR_init, .inl ⟨⟨fun s hs d hd => ?_, fun s hs d hd => ?_⟩, rfl⟩⟩ <;>
    (rw [sr_objDefs_nil s hs] at hd; cases hd)

/-- A's `p` names block 1; `x` is block 0. -/
theorem resolve_p : SR.resolve 0 "p" = some 1 := by decide +kernel
theorem resolve_x : SR.resolve 0 "x" = some 0 := by decide +kernel

/-- The load of `p` gives the pointer to `x`'s block, with its provenance. -/
theorem load_p : mR.Load .ptr 8 (.blk 1 0) 1 0 mR (.ptr (.blk 0 0)) :=
  .mk (.blk rfl rfl rfl (by decide) (VerifiedCC.C.SemTestsAtomics.al8 rfl rfl)) rfl
    (.ptrWhole (by simp [C.Mem.wholePtr, C.Mem.getBytes, bpR, C.Chunk.size, List.range, List.range.loop]))

/-- The load of `*p`, an `int` in block 0, gives the environment's bytes of `7`. -/
theorem load_x : mR.Load (.int 4 true) 4 (.blk 0 0) 0 0 mR (.int (C.intOfBytes true (C.bytesOfInt 4 7))) :=
  .mk (.blk rfl rfl rfl (by decide) (VerifiedCC.C.SemTestsAtomics.al4 rfl rfl)) rfl
    (.int (VerifiedCC.C.SemTestsCompoundCall.exposeInts _ (C.bytesOfInt 4 7)) rfl)

theorem seven : C.intOfBytes true (C.bytesOfInt 4 7) = 7 := by decide

/-- **In every startup memory of `srcAt`, `x`'s block is the
environment's**: A's overridden common is no definition. -/
theorem srcAt_x_env {m : C.Mem} (h : C.InitMem SR m) {blk : C.Block} (hb : m.blocks 0 = some blk) :
    blk.owner = .env := by
  obtain ⟨blk', hb', hi, -⟩ := h.blocks 0 ⟨none, "x"⟩ (by rw [sr_syms]; rfl)
  rw [hb] at hb'; cases hb'
  cases hi with
  | fnUnit hd =>
    have : (SR.funDefs ⟨none, "x"⟩).isEmpty = true := by decide +kernel
    rw [hd] at this; cases this
  | fnEnv hd => exact absurd (List.isEmpty_iff.mp (by decide +kernel)) hd
  | objUnit hd =>
    have : (SR.objDefs ⟨none, "x"⟩).isEmpty = true := by decide +kernel
    rw [hd] at this; cases this
  | objEnv _ _ _ _ _ _ ho => exact ho

/-- **The control, under `srcOf`**: A's common is its definition, and
`x`'s block is A's own, of four zero bytes, in every startup memory. -/
theorem srcOf_x_zero {m : C.Mem} (h : C.InitMem (srcOf Target.x86_64_linux uR) m) {blk : C.Block}
    (hb : m.blocks 0 = some blk) : blk.owner = .unit ∧ ∀ i < 4, blk.contents i = .int 0 := by
  obtain ⟨blk', hb', hi, -⟩ := h.blocks 0 ⟨none, "x"⟩ (List.getElem?_eq_some_iff.mpr ⟨by decide +kernel, by decide +kernel⟩)
  rw [hb] at hb'; cases hb'
  cases hi with
  | fnUnit hd =>
    have : ((srcOf Target.x86_64_linux uR).funDefs ⟨none, "x"⟩).isEmpty = true := by decide +kernel
    rw [hd] at this; cases this
  | fnEnv hd => exact absurd (List.isEmpty_iff.mp (by decide +kernel)) hd
  | objEnv _ hd =>
    have : ((srcOf Target.x86_64_linux uR).objDefs ⟨none, "x"⟩).isEmpty = false := by decide +kernel
    rw [hd] at this; cases this
  | objUnit hd hsz hbs _ _ _ ho hc =>
    have hf : ((srcOf Target.x86_64_linux uR).objDefs ⟨none, "x"⟩).map (fun d =>
        (C.objSize (srcOf Target.x86_64_linux uR).target ((srcOf Target.x86_64_linux uR).comps d.1) d.2.type.ty,
          C.initBytes (srcOf Target.x86_64_linux uR) d.1 d.2 4)) =
        [(some 4, some (List.replicate 4 (.int 0)))] := by decide +kernel
    rw [hd] at hf
    simp only [List.map_cons, List.map_nil, List.cons.injEq, Prod.mk.injEq, and_true] at hf
    rw [hf.1] at hsz; cases hsz
    rw [hf.2] at hbs; cases hbs
    refine ⟨ho, fun i hi => ?_⟩
    rw [hc]
    match i, hi with
    | 0, _ | 1, _ | 2, _ | 3, _ => rfl

/-! ### `g`'s call, step by step, returns 7

From the startup state `(.wait [] mR, [])`, the environment calls `g` at
its address (`Step.callIn`); `return *p;` starts (`Step.retSome`); the
nodes are started (`Red.unfold`), `p` designates block 1
(`Red.globalVar`), its load gives `&x` (`Red.load`, `load_p`), `*p`
designates block 0 (`Red.deref`) and its load gives 7 (`Red.load`,
`load_x7`); `g` returns 7 to the environment (`Step.retV`,
`Step.retOut`): the trace is the call and the return of the 32-bit
`int` 7 (`g_returns_seven`). -/

theorem load_x7 : mR.Load (.int 4 true) 4 (.blk 0 0) 0 0 mR (.int 7) := seven ▸ load_x

theorem mR_minv : C.MInv mR :=
  ⟨mR_init.noOther, fun b blk hb _ => by
    rcases mR_cases b blk hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl, mR_init.placed⟩

/-- One step of the open semantics of `SR`. -/
theorem stepS {s s' : C.State} {t : C.State × List C.Event} {tr : List C.Event} {l : Option C.Event} {log : List C.Event}
    (h : C.Step SR C.EnvSpec.any log s l s')
    (ht : VerifiedCC.Sem.Star (C.openLTS SR C.EnvSpec.any) (s', log ++ l.toList) tr t) :
    VerifiedCC.Sem.Star (C.openLTS SR C.EnvSpec.any) (s, log) (l.toList ++ tr) t :=
  VerifiedCC.Sem.Star.step ⟨h, rfl⟩ ht

theorem g_target : C.CallInTarget SR mR 12288 0 readP gBody :=
  ⟨2, _, "g", rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **`g`, called by the environment, returns 7**: the source run, from
the startup memory of `srcAt` whose environment blocks hold `x = 7` and
`p = &x`. -/
theorem g_returns_seven :
    ∃ sn m', VerifiedCC.Sem.Star (C.openLTS SR C.EnvSpec.any) (.wait [] mR, [])
      [.callIn 12288 [] [] 0 0, .retOut (some (.mk 32 7)) sn] (.wait [] m', [.callIn 12288 [] [] 0 0, .retOut (some (.mk 32 7)) sn]) := by
  refine ⟨Proof.CStep.snapOf mR, mR.recordRet, ?_⟩
  refine stepS (s := .wait [] mR) (log := []) (l := some (C.Event.callIn 12288 [] [] 0 0))
    (C.Step.callIn (bs := []) trivial g_target (by decide +kernel) .nil (.scalar rfl .nil) rfl .nil
      (C.Mem.not_envMeets_zero _ _)) ?_
  refine stepS (l := none) C.Step.retSome ?_
  refine stepS (l := none) (C.Step.exprStep (VerifiedCC.C.SemTestsEvalOrderSteps.nc_of (by decide))
    (C.PlugRed.of_plug rfl .here) (.unfold rfl)) ?_
  refine stepS (l := none) (C.Step.exprStep (VerifiedCC.C.SemTestsEvalOrderSteps.nc_of (by decide))
    (C.PlugRed.of_plug rfl (.kid (i := 0) rfl .here)) (.unfold rfl)) ?_
  refine stepS (l := none) (C.Step.exprStep (VerifiedCC.C.SemTestsEvalOrderSteps.nc_of (by decide))
    (C.PlugRed.of_plug rfl (.kid (i := 0) rfl <| .kid (i := 0) rfl .here)) (.unfold rfl)) ?_
  refine stepS (l := none) (C.Step.exprStep (VerifiedCC.C.SemTestsEvalOrderSteps.nc_of (by decide))
    (C.PlugRed.of_plug rfl (.kid (i := 0) rfl <| .kid (i := 0) rfl <| .kid (i := 0) rfl .here))
    (.globalVar resolve_p)) ?_
  refine stepS (l := none) (C.Step.exprStep (VerifiedCC.C.SemTestsEvalOrderSteps.nc_of (by decide))
    (C.PlugRed.of_plug rfl (.kid (i := 0) rfl <| .kid (i := 0) rfl .here))
    (.load (c := .ptr) (al := 8) rfl rfl (.ofLoad load_p (by simp)) (by simp [C.WriteClash]))) ?_
  refine stepS (l := none) (C.Step.exprStep (VerifiedCC.C.SemTestsEvalOrderSteps.nc_of (by decide))
    (C.PlugRed.of_plug rfl (.kid (i := 0) rfl .here)) .deref) ?_
  refine stepS (l := none) (C.Step.exprStep (VerifiedCC.C.SemTestsEvalOrderSteps.nc_of (by decide))
    (C.PlugRed.of_plug rfl .here)
    (.load (c := .int 4 true) (al := 4) rfl rfl (.ofLoad load_x7 (by simp))
      (by unfold C.WriteClash C.Touch.Same; decide))) ?_
  refine stepS (l := none) (C.Step.retV (by simp)) ?_
  refine stepS (l := some (C.Event.retOut (some (.mk 32 7)) (Proof.CStep.snapOf mR)))
    (C.Step.retOut (fun _ _ _ _ _ h => by cases h) rfl (.val (.int rfl)) (.done fun b blk _ hb => ?_)
      (Proof.CStep.snapOK_snapOf mR_minv)) (.refl _)
  rcases mR_cases b blk hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl

/-- **From an initial state, `g` returns 7**: the trace of
`g_returns_seven` starts at an initial state of the open semantics
(`SR_boots`). -/
theorem g_boots_returns_seven :
    C.openInit SR (.wait [] mR, []) ∧
    ∃ sn m', VerifiedCC.Sem.Star (C.openLTS SR C.EnvSpec.any) (.wait [] mR, [])
      [.callIn 12288 [] [] 0 0, .retOut (some (.mk 32 7)) sn] (.wait [] m', [.callIn 12288 [] [] 0 0, .retOut (some (.mk 32 7)) sn]) :=
  ⟨SR_boots, g_returns_seven⟩

/-! ### The same read, from the loaded address bytes

An `ImageMem` startup memory gives an environment-owned pointer object
the bytes of the image, as integers: the loader wrote `&x`'s address,
`0x1000`, into `p` (C17 6.6p9, 6.7.9p11: `&x` is an address constant).
`mI` is `mR` with `p` holding those eight `.int` bytes. The load of `p`
(C17 6.3.2.1p2) decodes them as an integer (`Decode.ptrInts`) and finds
the pointer's provenance by the integer-to-pointer rule (`IntToPtr.one`):
the only exposed live object containing `0x1000` is `x`'s block 0. The
load through it (C17 6.5.3.2p4) gives 7 (`gI_returns_seven`). -/

/-- `p`, the environment's, holding `&x`'s address as image bytes. -/
def bpI : C.Block := { bpR with contents := fun i => .int ((C.bytesOfInt 8 4096).getD i 0) }

def mI : C.Mem := { mR with blocks := fun b => if b = 1 then some bpI else mR.blocks b }

theorem mI_cases (b : C.BlockId) (blk : C.Block) (h : mI.blocks b = some blk) :
    (b = 0 ∧ blk = bxR) ∨ (b = 1 ∧ blk = bpI) ∨ (b = 2 ∧ blk = bgR) := by
  match b, h with
  | 0, h => exact .inl ⟨rfl, (Option.some.inj h).symm⟩
  | 1, h => exact .inr (.inl ⟨rfl, (Option.some.inj h).symm⟩)
  | 2, h => exact .inr (.inr ⟨rfl, (Option.some.inj h).symm⟩)
  | _ + 3, h => cases h

theorem mI_grid : VerifiedCC.C.SemTestsMainArgv.Grid mI := by
  intro b blk hb
  rcases mI_cases b blk hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    exact ⟨by decide, by decide, by decide, fun a ha => by cases ha; rfl⟩

/-- **`mI` is a startup memory of `srcAt`**: `p`'s bytes are integers. -/
theorem mI_init : C.InitMem SR mI := by
  refine ⟨by rw [sr_syms, sr_strs]; decide, rfl, fun b s h => ?_, fun i x h => by simp [sr_strs] at h,
    fun b h₁ h₂ => ?_, fun b h => ?_, fun b blk hb _ _ => ?_, fun b blk hb => ?_, fun b blk hb => ?_, fun b blk hb => ?_,
    fun _ => rfl, fun _ => rfl, rfl, rfl, fun _ => rfl, rfl, ⟨_, VerifiedCC.C.SemTestsMainArgv.consistent_grid _ mI_grid rfl⟩,
    fun _ _ => rfl, fun _ _ => rfl, fun b blk hb => ?_, fun b blk hb => ?_⟩
  · rw [sr_syms] at h
    match b, h with
    | 0, h =>
      cases h
      obtain ⟨h1, h2, h3, h4, -⟩ := dX_facts
      refine ⟨bxR, rfl, .objEnv (u := dX.1) (g := dX.2) (by rw [sr_decls_x]; exact List.mem_singleton_self _)
        (List.isEmpty_iff.mp (by decide +kernel)) ?_
        h2.symm (fun d hd' => by rw [sr_decls_x, List.mem_singleton] at hd'; subst hd'; rw [h2]; exact Nat.dvd_refl _)
        (by rw [h4]; rfl) rfl (by decide) (by rw [sr_decls_x, List.flatMap_singleton, h4, h1]; decide +kernel)
        ⟨_, by rw [sr_decls_x]; exact List.mem_singleton_self _, rfl, by rw [h4, h1]; decide +kernel⟩,
        rfl, rfl, rfl⟩
      intro d hd' n hn
      rw [sr_decls_x, List.mem_singleton] at hd'
      subst hd'
      rw [h4, h1] at hn
      injection hn
    | 1, h =>
      cases h
      obtain ⟨h1, h2, h3, h4⟩ := dP_facts
      refine ⟨bpI, rfl, .objEnv (u := dP.1) (g := dP.2) (by rw [sr_decls_p]; exact List.mem_singleton_self _)
        (List.isEmpty_iff.mp (by decide +kernel)) ?_
        h2.symm (fun d hd' => by rw [sr_decls_p, List.mem_singleton] at hd'; subst hd'; rw [h2]; exact Nat.dvd_refl _)
        (by rw [h4]; rfl) rfl (by decide) (by rw [sr_decls_p, List.flatMap_singleton, h4, h1]; decide +kernel)
        ⟨_, by rw [sr_decls_p]; exact List.mem_singleton_self _, rfl, by rw [h4, h1]; decide +kernel⟩,
        rfl, rfl, rfl⟩
      intro d hd' n hn
      rw [sr_decls_p, List.mem_singleton] at hd'
      subst hd'
      rw [h4, h1] at hn
      injection hn
    | 2, h => cases h; exact ⟨bgR, rfl, .fnUnit rfl rfl rfl rfl rfl rfl rfl, rfl, rfl, rfl⟩
    | _ + 3, h => cases h
  · rw [sr_syms, sr_strs] at h₁
    exact absurd h₂ (by simp [mI, mR]; omega)
  · match b, h with
    | _ + 3, _ => rfl
  · intro i hi
    rcases mI_cases b blk hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact .inl ⟨_, rfl⟩
    · exact .inl ⟨_, rfl⟩
    · cases ‹bgR.isObject = true›
  · rcases mI_cases b blk hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨fun _ => .sym (s := ⟨none, "x"⟩) (by rw [sr_syms]; rfl) rfl, fun _ => rfl⟩
    · exact ⟨fun _ => .sym (s := ⟨none, "p"⟩) (by rw [sr_syms]; rfl) rfl, fun _ => rfl⟩
    · exact ⟨fun _ => .sym (s := ⟨none, "g"⟩) (by rw [sr_syms]; rfl) rfl, fun _ => rfl⟩
  · rcases mI_cases b blk hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  · rcases mI_cases b blk hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  · rcases mI_cases b blk hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  · rcases mI_cases b blk hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl

/-- `(.wait [] mI, [])` is an initial state of the open semantics of `srcAt`. -/
theorem SI_boots : C.openInit SR (.wait [] mI, []) := by
  refine ⟨SR_wf, rfl, mI, mI_init, .inl ⟨⟨fun s hs d hd => ?_, fun s hs d hd => ?_⟩, rfl⟩⟩ <;>
    (rw [sr_objDefs_nil s hs] at hd; cases hd)

/-- `x`'s block 0 is the one exposed live object containing `0x1000`. -/
theorem cand_x : C.Mem.Cand mI 4096 0 bxR 4096 := ⟨rfl, rfl, rfl, rfl, rfl, Nat.le_refl _, by decide⟩

theorem cand_only (b : C.BlockId) (blk : C.Block) (a : Nat) (h : C.Mem.Cand mI 4096 b blk a) : b = 0 := by
  obtain ⟨hb, -, hobj, -, ha, hle, hlt⟩ := h
  rcases mI_cases b blk hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · cases ha; simp at hle
  · cases hobj

/-- **The load of `p` decodes the image bytes as an integer and gives the
pointer to `x`'s block** (`Decode.ptrInts`, `IntToPtr.one`). -/
theorem loadI_p : mI.Load .ptr 8 (.blk 1 0) 1 0 mI.bumpAmb (.ptr (.blk 0 0)) := by
  have hbs : C.Mem.getBytes bpI 0 C.Chunk.ptr.size = (C.bytesOfInt 8 4096).map .int := by decide
  have hv : (BitVec.ofNat 64 (C.natOfBytes (C.bytesOfInt 8 4096))).toNat = 4096 := by decide
  have h := C.Mem.Decode.ptrInts (m := mI) (m' := mI) (bs := C.Mem.getBytes bpI 0 C.Chunk.ptr.size) (ints := C.bytesOfInt 8 4096)
    (by rw [hbs]; decide) (by rw [hbs]; exact VerifiedCC.C.SemTestsAtomics.revealInts mI _)
    (by rw [hbs]; exact VerifiedCC.C.SemTestsAtomics.intBytes_ints _ _)
    (.one (hv ▸ cand_x) (fun b' blk' a' hc => cand_only b' blk' a' (hv ▸ hc)))
  rw [hv, Nat.sub_self] at h
  exact .mk (.blk rfl rfl rfl (by decide) (VerifiedCC.C.SemTestsAtomics.al8 rfl rfl)) rfl h

theorem loadI_x7 : mI.bumpAmb.Load (.int 4 true) 4 (.blk 0 0) 0 0 mI.bumpAmb (.int 7) :=
  seven ▸ .mk (.blk rfl rfl rfl (by decide) (VerifiedCC.C.SemTestsAtomics.al4 rfl rfl)) rfl
    (.int (VerifiedCC.C.SemTestsCompoundCall.exposeInts _ (C.bytesOfInt 4 7)) rfl)

theorem mIb_minv : C.MInv mI.bumpAmb :=
  ⟨mI_init.noOther, fun b blk hb _ => by
    rcases mI_cases b blk hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl, mI_init.placed⟩

theorem gI_target : C.CallInTarget SR mI 12288 0 readP gBody :=
  ⟨2, _, "g", rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **`g` returns 7 from the loaded address bytes**: the run of
`g_returns_seven` from `mI`, whose `p` holds `&x` as the image's integer
bytes; the load of `p` reconstructs the pointer to `x` from them. -/
theorem gI_returns_seven :
    ∃ sn m', VerifiedCC.Sem.Star (C.openLTS SR C.EnvSpec.any) (.wait [] mI, [])
      [.callIn 12288 [] [] 0 0, .retOut (some (.mk 32 7)) sn] (.wait [] m', [.callIn 12288 [] [] 0 0, .retOut (some (.mk 32 7)) sn]) := by
  refine ⟨Proof.CStep.snapOf mI.bumpAmb, mI.bumpAmb.recordRet, ?_⟩
  refine stepS (s := .wait [] mI) (log := []) (l := some (C.Event.callIn 12288 [] [] 0 0))
    (C.Step.callIn (bs := []) trivial gI_target (by decide +kernel) .nil (.scalar rfl .nil) rfl .nil
      (C.Mem.not_envMeets_zero _ _)) ?_
  refine stepS (l := none) C.Step.retSome ?_
  refine stepS (l := none) (C.Step.exprStep (VerifiedCC.C.SemTestsEvalOrderSteps.nc_of (by decide))
    (C.PlugRed.of_plug rfl .here) (.unfold rfl)) ?_
  refine stepS (l := none) (C.Step.exprStep (VerifiedCC.C.SemTestsEvalOrderSteps.nc_of (by decide))
    (C.PlugRed.of_plug rfl (.kid (i := 0) rfl .here)) (.unfold rfl)) ?_
  refine stepS (l := none) (C.Step.exprStep (VerifiedCC.C.SemTestsEvalOrderSteps.nc_of (by decide))
    (C.PlugRed.of_plug rfl (.kid (i := 0) rfl <| .kid (i := 0) rfl .here)) (.unfold rfl)) ?_
  refine stepS (l := none) (C.Step.exprStep (VerifiedCC.C.SemTestsEvalOrderSteps.nc_of (by decide))
    (C.PlugRed.of_plug rfl (.kid (i := 0) rfl <| .kid (i := 0) rfl <| .kid (i := 0) rfl .here))
    (.globalVar resolve_p)) ?_
  refine stepS (l := none) (C.Step.exprStep (VerifiedCC.C.SemTestsEvalOrderSteps.nc_of (by decide))
    (C.PlugRed.of_plug rfl (.kid (i := 0) rfl <| .kid (i := 0) rfl .here))
    (.load (c := .ptr) (al := 8) rfl rfl (.ofLoad loadI_p (by simp)) (by simp [C.WriteClash]))) ?_
  refine stepS (l := none) (C.Step.exprStep (VerifiedCC.C.SemTestsEvalOrderSteps.nc_of (by decide))
    (C.PlugRed.of_plug rfl (.kid (i := 0) rfl .here)) .deref) ?_
  refine stepS (l := none) (C.Step.exprStep (VerifiedCC.C.SemTestsEvalOrderSteps.nc_of (by decide))
    (C.PlugRed.of_plug rfl .here)
    (.load (c := .int 4 true) (al := 4) rfl rfl (.ofLoad loadI_x7 (by simp))
      (by unfold C.WriteClash C.Touch.Same; decide))) ?_
  refine stepS (l := none) (C.Step.retV (by simp)) ?_
  refine stepS (l := some (C.Event.retOut (some (.mk 32 7)) (Proof.CStep.snapOf mI.bumpAmb)))
    (C.Step.retOut (fun _ _ _ _ _ h => by cases h) rfl (.val (.int rfl)) (.done fun b blk _ hb => ?_)
      (Proof.CStep.snapOK_snapOf mIb_minv)) (.refl _)
  rcases mI_cases b blk hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl

theorem gI_boots_returns_seven :
    C.openInit SR (.wait [] mI, []) ∧
    ∃ sn m', VerifiedCC.Sem.Star (C.openLTS SR C.EnvSpec.any) (.wait [] mI, [])
      [.callIn 12288 [] [] 0 0, .retOut (some (.mk 32 7)) sn] (.wait [] m', [.callIn 12288 [] [] 0 0, .retOut (some (.mk 32 7)) sn]) :=
  ⟨SI_boots, gI_returns_seven⟩

/-! ## `wfCheck` on the rewritten AST -/

/-- `x`, the lvalue. -/
def xV : Ast.Expr := .mk (.var (.global "x")) intTy .lvalue default

/-- `x`'s value, as the frontend gives it (lvalue conversion, C17 6.3.2.1p2). -/
def loadXV : Ast.Expr := .mk (.conv .lvalue xV false false []) intTy .rvalue default

/-- `int h(void) { return x; }` -/
def readX : FunctionDecl :=
  { fd "h" .external .external (some { mainRet0 with body := .ret (some loadXV) }) with type := mainTy }

/-- Unit A: `int x;` (common); unit B: `extern int x;` with the
visibility `vis`, read by `h`. -/
def uH (vis : Option Visibility) : List (Compile.Opts × Ast.Program) :=
  [(o "u1", unitOf #[gx] #[]),
   (o "u2", unitOf #[{ gv "x" .external .declaration with attrs := { visibility := vis } }] #[readX])]

/-- Foreign `int x = 7;`. -/
def fX7 : Link.Component where
  relro := []
  foreign := true
  pieces := [Link.opaquePiece .data 0x2000 4 [("x", 0)]]
  defs := [{ name := "x", func := false, size := 4 }]

theorem hidden_overridden : overriddenCommons (uH (some .hidden)) [fX7] = ["x"] := by decide +kernel

/- Under `srcJ`, A's common defines `x`: B's hidden use links. (The
checker's verdicts on the hidden cases are evaluated, `#guard`; the kernel
does not reduce its hidden-visibility path, so the refusal is also
proved of the proposition, `hidden_srcAt_not_WF`.) -/
#guard Driver.CLinkCheck.wfCheck (srcJ Target.x86_64_linux (uH (some .hidden)))

/- **Under `srcAt` the foreign `x` wins**: A's common is a declaration,
and B's used hidden declaration has no definition among the units. -/
#guard !Driver.CLinkCheck.wfCheck (srcAt Target.x86_64_linux (uH (some .hidden)) [fX7])

theorem hidden_srcAt_not_WF : ¬ (srcAt Target.x86_64_linux (uH (some .hidden)) [fX7]).WF := fun h => by
  have hm : (⟨none, "x"⟩ : C.Sym) ∈ (srcAt Target.x86_64_linux (uH (some .hidden)) [fX7]).syms :=
    List.elem_iff.mp (by decide +kernel)
  have h1 : ((srcAt Target.x86_64_linux (uH (some .hidden)) [fX7]).objDefs ⟨none, "x"⟩).isEmpty = true := by
    decide +kernel
  have h2 : ((srcAt Target.x86_64_linux (uH (some .hidden)) [fX7]).funDefs ⟨none, "x"⟩).isEmpty = true := by
    decide +kernel
  rcases h.visDef _ hm rfl (by decide +kernel) with hv | hv
  · exact hv (List.isEmpty_iff.mp h1)
  · exact hv (List.isEmpty_iff.mp h2)

/-- The same units under `srcJ` meet `visDef` at `x`: A defines it. -/
theorem hidden_srcJ_def : ((srcJ Target.x86_64_linux (uH (some .hidden))).objDefs ⟨none, "x"⟩).isEmpty = false := by
  decide +kernel

/-- The control: B's declaration of default visibility binds to the
foreign definition. -/
theorem default_srcAt_wf : Driver.CLinkCheck.wfCheck (srcAt Target.x86_64_linux (uH none) [fX7]) = true := by
  decide +kernel

theorem default_srcAt_WF : (srcAt Target.x86_64_linux (uH none) [fX7]).WF :=
  Driver.CLinkCheck.wfCheck_sound default_srcAt_wf

end VerifiedCC.Main.SrcAtTests
