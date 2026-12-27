/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.Correctness
import VerifiedCC.C.SemTestsR1
import VerifiedCC.Target.LinkTests
import VerifiedCC.Target.ImageTests
import Driver.CLinkCheck
import Main.StartMem
import VerifiedCC.C.SemTestsR2

/-!
# The statements' initial states match the loaded image (PR 21's second review)

`Main.ImageStart` restricts the initial states the statements choose
from, and of which the safe-program corollary asks safety, to those whose
startup memory matches the loaded image (`Main.ImageMem`). The startup
memory `SemTestsR1.mE` of `int *p; int main(void) { p; ... }` holds,
besides the blocks of `p` and `main`, a block of the environment's own
static storage (`C.EnvStatic`): it is a startup memory of the source
(`SemTestsR1.env_static_startup`), so `C.openInit` admits it, but it
matches no image (`env_static_not_image`), whatever the link and the
loaded state. Such a block (one filling the address space, say) made the
safety premise unsatisfiable for programs the image runs safely.

`foreign_bytes_checked` (PR 21's third review): with a declared foreign
object `y` loaded with a nonzero byte, the memory whose block of `y`
holds the loaded bytes meets `ImageMem`, and one with that byte changed
does not (the clause `blk.contents i = .int w` of `ImageMem`). That
memory, `mY`, is an `ImageMem` fixture, not a startup memory (it has no
block for `main`); `foreign_start_witness` is the full startup witness.

`envTy_complete_either_order` (c17-profile PR 3b): the startup
selector `Main.StartBuild.envTyDecl` picks the complete declaration of an
environment object declared as `int a[]` in one unit and `int a[2]` in
another, in either order of the units, and `Main.StartBuild.envTy` gives its type:
the type `InitBlock.objEnv` requires (`SemTestsR2.objEnv_complete_either_order`).

`foreign_start_witness` (PR 21's fourth review): the same unit with a
full `ImageStart` witness, `y` shared, exposed and revealed at its linked
address `0x403100` and `main` at `0x401000` (as `C.InitMem.sharedIff` and
`revealed` require of external symbols), and the witness fails once the
loaded byte of `y` changes. The units link (`C.Linked.WF`) by the
driver's decision procedure (`Driver.CLinkCheck.wfCheck_sound`).
-/

namespace ImageStartTests

open VerifiedCC VerifiedCC.C VerifiedCC.C.SemTestsR1 VerifiedCC.C.SemTests

/-- The unit of `SemTestsR1.LE`, with a tag. -/
def unitsE : List (Compile.Opts × LeanCFrontend.Ast.Program) := [({ debugLines := false, debugPrefixMap := [], unitTag := "u", profile := VerifiedCC.C.Profile.base, codeModel := .nonPic }, unitE)]

theorem srcOf_unitsE : Main.srcOf .x86_64_linux unitsE = SemTestsR1.LE := by
  -- The one unit's profile is `Profile.base`, and so is that of an index past it.
  simp only [Main.srcOf, SemTestsR1.LE, C.Linked.mk.injEq, true_and]
  exact ⟨rfl, funext fun u => by rcases u with _ | _ <;> rfl, trivial⟩

/-- `mE`, with the environment's private block, is a startup memory of
the source but matches no loaded image. -/
theorem env_static_not_image (L : Target.Link.Linked) (s₀ : MachineState) :
    InitMem (Main.srcOf .x86_64_linux unitsE) mE ∧ ¬ Main.ImageMem unitsE (Main.srcOf .x86_64_linux unitsE) L s₀ mE := by
  refine ⟨srcOf_unitsE ▸ env_static_startup, fun h => ?_⟩
  have h1 := h.1
  have : (Main.srcOf .x86_64_linux unitsE).statics.length = 2 := by decide
  rw [this] at h1
  cases h1

/-! ### `ImageStart` is satisfiable, with a defined start and a call/return trace

`int main(void) { return 0; }` (`SemTestsR1.unitU`, which links,
`unused_decl_ignored`), against the linked fixture of
`Target/LinkTests.lean` (`fixtureL`, which is loaded,
`LinkTests.fixture_loaded`), whose label `main` is at `0x401000`: the
startup memory with the one block of `main`, revealed there, is a startup
memory of the source matching the image (`ImageMem`, for any loaded
state: the units declare no foreign object), its static initialisers are
defined (`StartupOK`), so the environment in control with it is an
initial state of the statements (`ImageStart`, with the image's
placement of `main`'s block recorded, `mUp`, a consistent one,
`mUp_consistent`), from which the environment calls `main` at its address and `main` returns 0: a
nonempty call/return trace (`Beh.term`). So the statements' initial
states are not accidentally empty. (A compiled unit cannot be the
fixture here: the kernel does not evaluate `compileUnit`,
`Compile/LinkPipelineTests.lean`.) -/

def unitsU : List (Compile.Opts × LeanCFrontend.Ast.Program) := [({ debugLines := false, debugPrefixMap := [], unitTag := "u", profile := VerifiedCC.C.Profile.base, codeModel := .nonPic }, unitU)]

theorem srcOf_unitsU : Main.srcOf .x86_64_linux unitsU = SemTestsR1.LU := by
  -- The one unit's profile is `Profile.base`, and so is that of an index past it.
  simp only [Main.srcOf, SemTestsR1.LU, C.Linked.mk.injEq, true_and]
  exact ⟨rfl, funext fun u => by rcases u with _ | _ <;> rfl, trivial⟩

/-- `main`'s block, at its link address. -/
def bMain : Block :=
  { size := 1, align := 1, contents := fun _ => .undef, alive := true, addr := some 0x401000, exposed := true,
    born := 0, died := none, shared := true, kind := .function (some 0) "main", owner := .unit, ty := .untyped }

def mU₀ : Mem := { blocks := fun b => if b = 0 then some bMain else none, next := 1, clock := 1, retMasks := [], handoffViews := [], vaSlots := fun _ _ => none, ambRep := id, vaLive := fun _ _ => false }

/-- `mU₀` with its own shared view as the one view at a handoff
(`InitMem.handoffViews`, #699). -/
def mU : Mem := { mU₀ with handoffViews := [mU₀.sharedView] }

theorem mU_cases (b : BlockId) (blk : Block) (h : mU.blocks b = some blk) : b = 0 ∧ blk = bMain := by
  by_cases hb : b = 0
  · subst hb; exact ⟨rfl, (Option.some.inj h).symm⟩
  · simp [mU, mU₀, hb] at h

theorem syms_U : (Main.srcOf .x86_64_linux unitsU).syms = [⟨none, "main"⟩] := unused_decl_ignored.1

/-- No string literal: the static objects are the symbols. -/
theorem statics_U : (Main.srcOf .x86_64_linux unitsU).statics = [⟨none, "main"⟩] := by
  rw [C.Linked.statics, syms_U]; rfl

theorem mU_init : InitMem (Main.srcOf .x86_64_linux unitsU) mU := by
  have hfd : (Main.srcOf .x86_64_linux unitsU).funDefs ⟨none, "main"⟩ = [(0, mainFd mainRet0, mainRet0)] := rfl
  have hst : (Main.srcOf .x86_64_linux unitsU).strs = [] := rfl
  refine ⟨by rw [syms_U, hst]; decide, rfl, fun b s h => ?_, fun i x h => by simp [hst] at h, fun b h₁ h₂ => ?_, fun b h => ?_, fun b blk hb _ _ => ?_,
    fun b blk hb => ?_, fun b blk hb => ?_, fun b blk hb => ?_, fun _ => rfl, fun _ => rfl, rfl, rfl, fun _ => rfl, rfl, rfl,
    ⟨fun _ => 0x401000, ?_, ?_, by simp [mU, mU₀]⟩, fun _ _ => rfl, fun _ _ => rfl,
    fun b blk hb => by
    revert hb; simp only [mU, mU₀]; intro hb; repeat' split at hb
    all_goals first | (injection hb with hb; subst hb; rfl) | simp at hb,
    fun b blk hb => by
    revert hb; simp only [mU, mU₀]; intro hb; repeat' split at hb
    all_goals first | (injection hb with hb; subst hb; rfl) | simp at hb,
    fun b blk hb => by
    rw [Linked.loaderDataOf_nil rfl b]; revert hb; simp only [mU, mU₀]; intro hb; repeat' split at hb
    all_goals first | (injection hb with hb; subst hb; rfl) | simp at hb,
    rfl, rfl, fun b blk hb _ _ => by
    revert hb; simp only [mU, mU₀]; intro hb; repeat' split at hb
    all_goals first | (injection hb with hb; subst hb; first | exact trivial | (simp only [bYr, bY]; split <;> exact trivial)) | simp at hb,
    fun b blk hb => by
    first | rfl | (revert hb; simp only [mU, mU₀]; intro hb; repeat' split at hb
                   all_goals first | (injection hb with hb; subst hb; first | rfl | (simp only [bYr, bY]; split <;> rfl)) | simp at hb)⟩
  · rw [syms_U] at h
    match b, h with
    | 0, h => cases h; exact ⟨bMain, rfl, .fnUnit hfd rfl rfl rfl rfl rfl, rfl, rfl, rfl⟩
    | _ + 1, h => cases h
  · rw [syms_U, hst] at h₁
    have : mU.next = 1 := rfl
    rw [this] at h₂; simp only [List.length_singleton, List.length_nil] at h₁; omega
  · show (if b = 0 then some bMain else none) = none
    rw [if_neg]; intro hb; subst hb; exact absurd h (by decide)
  · obtain ⟨rfl, rfl⟩ := mU_cases b blk hb; cases ‹bMain.isObject = true›
  · obtain ⟨rfl, rfl⟩ := mU_cases b blk hb
    exact ⟨fun _ => .sym (s := ⟨none, "main"⟩) (by rw [syms_U]; rfl) rfl (Linked.loaderDataOf_nil rfl _), fun _ => rfl⟩
  · obtain ⟨rfl, rfl⟩ := mU_cases b blk hb; rfl
  · obtain ⟨rfl, rfl⟩ := mU_cases b blk hb; rfl
  · intro b blk hb
    obtain ⟨rfl, rfl⟩ := mU_cases b blk hb
    exact ⟨by decide, by decide, by decide, fun a ha => by cases ha; rfl⟩
  · intro b b' blk blk' hne hb hb' _ _
    obtain ⟨rfl, rfl⟩ := mU_cases b blk hb
    obtain ⟨rfl, rfl⟩ := mU_cases b' blk' hb'
    exact absurd rfl hne

theorem addr_main : Target.Open.addrNat Target.LinkTests.fixtureL "main" = some 0x401000 := by
  decide +kernel

theorem mU_image (s₀ : MachineState) : Main.ImageMem unitsU (Main.srcOf .x86_64_linux unitsU) Target.LinkTests.fixtureL s₀ mU := by
  refine ⟨by rw [statics_U]; rfl, fun b s blk a hs hb ha => ?_, fun b s blk hs hb ho _ => ?_⟩
  · obtain ⟨rfl, rfl⟩ := mU_cases b blk hb
    rw [statics_U] at hs; cases hs; cases ha
    exact ⟨"main", rfl, addr_main⟩
  · obtain ⟨rfl, rfl⟩ := mU_cases b blk hb; cases ho

/-- No unit defines an object, so the initialisers are defined in every
memory, the pinned one included. -/
theorem mU_startupOK (m : Mem) : StartupOK (Main.srcOf .x86_64_linux unitsU) m := by
  have hod : (Main.srcOf .x86_64_linux unitsU).objDefs ⟨none, "main"⟩ = [] := rfl
  refine ⟨fun s hs d hd => ?_, fun s hs d hd => ?_⟩ <;>
    (rw [syms_U, List.mem_singleton] at hs; subst hs; rw [hod] at hd; cases hd)

/-- The statements' initial memory: `mU` with the image's placement of
its blocks recorded (`Main.pin`). -/
def mUp : Mem := Main.pin unitsU (Main.srcOf .x86_64_linux unitsU) Target.LinkTests.fixtureL mU

theorem pins_U : (Main.pins unitsU (Main.srcOf .x86_64_linux unitsU) Target.LinkTests.fixtureL).map (fun c => (c.p, c.q, c.eq)) =
    [(.blk 0 0, .addr 0x401000, true)] := by
  decide +kernel

/-- The recorded placement is a consistent one: `main`'s block at
`0x401000`, where the image puts it. -/
theorem mUp_consistent : Mem.Consistent mUp (fun _ => 0x401000) := by
  refine ⟨fun b blk hb => ?_, fun b b' blk blk' hne hb hb' _ _ => ?_, fun c hc => ?_⟩
  · obtain ⟨rfl, rfl⟩ := mU_cases b blk hb
    exact ⟨by decide, by decide, by decide, fun a ha => by cases ha; rfl⟩
  · obtain ⟨rfl, rfl⟩ := mU_cases b blk hb
    obtain ⟨rfl, rfl⟩ := mU_cases b' blk' hb'
    exact absurd rfl hne
  · have hc' : c ∈ Main.pins unitsU (Main.srcOf .x86_64_linux unitsU) Target.LinkTests.fixtureL ++ mU.constraints := hc
    rw [show mU.constraints = [] from rfl, List.append_nil] at hc'
    have hx := List.mem_map_of_mem (f := fun c : PlaceCon => (c.p, c.q, c.eq)) hc'
    rw [pins_U, List.mem_singleton] at hx
    obtain ⟨p, q, e⟩ := c
    simp only [Prod.mk.injEq] at hx
    obtain ⟨rfl, rfl, rfl⟩ := hx
    rfl

/-- **An initial state of the statements with a defined start and a
call/return trace.** -/
theorem image_start_witness (s₀ : MachineState) :
    Main.ImageStart unitsU (Main.srcOf .x86_64_linux unitsU) Target.LinkTests.fixtureL s₀ (.wait [] mUp, []) ∧
      Sem.Behaves (openLTS (Main.srcOf .x86_64_linux unitsU) EnvSpec.any) (.wait [] mUp, [])
        (.term [.callIn 0x401000 [] [] 0 0, .retOut (some (.mk 32 0)) (fun _ => none)]) := by
  refine ⟨⟨srcOf_unitsU ▸ unused_decl_ignored.2, rfl, mU, mU_init, mU_image s₀, .inl ⟨mU_startupOK _, rfl⟩⟩, ?_⟩
  have hct : CallInTarget (Main.srcOf .x86_64_linux unitsU) mUp 0x401000 0 (mainFd mainRet0) mainRet0 :=
    ⟨0, bMain, "main", rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have h1 : Step (Main.srcOf .x86_64_linux unitsU) EnvSpec.any [] (.wait [] mUp) (some (.callIn 0x401000 [] [] 0 0))
      (.stmt mainRet0.body (.endBlock [] .stop) (Act.start 0 (mainFd mainRet0) mainRet0) [] mUp) :=
    .callIn trivial hct rfl .nil (.scalar rfl .nil) rfl .nil (Mem.not_envMeets_zero _ _)
  have h2 : Step (Main.srcOf .x86_64_linux unitsU) EnvSpec.any [.callIn 0x401000 [] [] 0 0]
      (.stmt mainRet0.body (.endBlock [] .stop) (Act.start 0 (mainFd mainRet0) mainRet0) [] mUp) none
      (.expr (.src (ex (.intConst 0))) .ret (.endBlock [] .stop) (Act.start 0 (mainFd mainRet0) mainRet0) [] mUp) :=
    .retSome
  have h3 : Step (Main.srcOf .x86_64_linux unitsU) EnvSpec.any [.callIn 0x401000 [] [] 0 0]
      (.expr (.src (ex (.intConst 0))) .ret (.endBlock [] .stop) (Act.start 0 (mainFd mainRet0) mainRet0) [] mUp) none
      (.expr (.val (.int 0) []) .ret (.endBlock [] .stop) (Act.start 0 (mainFd mainRet0) mainRet0) [] mUp) :=
    .exprStep (fun ⟨_, _, _, _, _, h, _⟩ => by cases h) (.of_plug (by rfl) .here) .intConst
  have h4 : Step (Main.srcOf .x86_64_linux unitsU) EnvSpec.any [.callIn 0x401000 [] [] 0 0]
      (.expr (.val (.int 0) []) .ret (.endBlock [] .stop) (Act.start 0 (mainFd mainRet0) mainRet0) [] mUp) none
      (.ret (.int 0) (.endBlock [] .stop) (Act.start 0 (mainFd mainRet0) mainRet0) [] mUp) :=
    .retV (fun h => by cases h)
  have h5 : Step (Main.srcOf .x86_64_linux unitsU) EnvSpec.any [.callIn 0x401000 [] [] 0 0]
      (.ret (.int 0) (.endBlock [] .stop) (Act.start 0 (mainFd mainRet0) mainRet0) [] mUp)
      (some (.retOut (some (.mk 32 0)) (fun _ => none))) (.wait [] mUp.recordRet) :=
    .retOut (fun _ _ _ _ _ h => by cases h) rfl (.val (.int rfl))
      (.done fun b blk _ hb => by obtain ⟨rfl, rfl⟩ := mU_cases b blk (by simpa [mUp, Main.pin, Cont.scopes, Mem.freeAll] using hb); rfl)
      (.done fun _ ⟨_, b, blk, _, _, ⟨hb, _, hobj, _⟩, _⟩ => by
        obtain ⟨rfl, rfl⟩ := mU_cases b blk (by simpa [mUp, Main.pin, Cont.scopes, Mem.freeAll] using hb); cases hobj)
      (fun _ b blk _ ⟨hb, _, hobj, _⟩ => by obtain ⟨rfl, rfl⟩ := mU_cases b blk hb; cases hobj)
  let S := openLTS (Main.srcOf .x86_64_linux unitsU) EnvSpec.any
  let e₁ : Event := .callIn 0x401000 [] [] 0 0
  let e₂ : Event := .retOut (some (.mk 32 0)) (fun _ => none)
  have s1 : S.step (.wait [] mUp, []) (some e₁) (_, [e₁]) := ⟨h1, rfl⟩
  have s2 : S.step (_, [e₁]) none (_, [e₁]) := ⟨h2, rfl⟩
  have s3 : S.step (_, [e₁]) none (_, [e₁]) := ⟨h3, rfl⟩
  have s4 : S.step (_, [e₁]) none (_, [e₁]) := ⟨h4, rfl⟩
  have s5 : S.step (_, [e₁]) (some e₂) (.wait [] mUp.recordRet, [e₁, e₂]) := ⟨h5, rfl⟩
  have hst : Sem.Star S (.wait [] mUp, []) [e₁, e₂] (.wait [] mUp.recordRet, [e₁, e₂]) :=
    .step s1 (.step s2 (.step s3 (.step s4 (.step s5 (.refl _)))))
  exact .term hst trivial

/-! ### The image fixes the placement of unrevealed blocks (PR 21's fourth review)

The statements' initial memory records the image's placement
(`Main.pin`, `Main.ImageStart`; PR 21's fourth review, issue #29).
`static int a, b; int main(void) { return 0; }` (unit tag `u`), against
the fixture with a further `.bss` piece of ours at `0x405000` holding
`u.a` and, right after it, `u.b`. Neither block is revealed at startup
(internal linkage, not shared), so without the image's placement
(`Main.pin`) a placement of the memory may put `b` right after `a` or
apart, and `&a + 1 == &b` may be either (`Mem.PtrEq.unknownMay`). With
it, every placement has `b` right after `a`: the comparison is the
image's, `true`. -/

def abPiece : Target.Link.Piece :=
  { foreign := false, kind := .bss, base := 0x405000,
    dirs := [⟨.label "u.a", 0⟩, Target.Link.blank 4, ⟨.label "u.b", 0⟩, Target.Link.blank 4] }

def abComp : Target.Link.Component :=
  { Target.LinkTests.unitA with
    pieces := Target.LinkTests.unitA.pieces ++ [abPiece]
    defs := Target.LinkTests.unitA.defs ++ [{ name := "u.a", func := false, size := 4 }, { name := "u.b", func := false, size := 4 }] }

def abL : Target.Link.Linked :=
  match Target.Link.link [abComp, Target.LinkTests.libc] Target.LinkTests.envRetL with
  | .ok L => L
  | .error _ => { relro := [], pieces := [], externs := [], exported := [], envRet := "", profile := .exe }

def unitAB : LeanCFrontend.Ast.Program := { unitU with globals := #[gv "a" .internal .definition, gv "b" .internal .definition] }

def unitsAB : List (Compile.Opts × LeanCFrontend.Ast.Program) := [({ debugLines := false, debugPrefixMap := [], unitTag := "u", profile := VerifiedCC.C.Profile.base, codeModel := .nonPic }, unitAB)]

/-- The symbols are `a`, `b` (blocks 0 and 1) and `main`. -/
theorem syms_AB : (Main.srcOf .x86_64_linux unitsAB).syms = [⟨some 0, "a"⟩, ⟨some 0, "b"⟩, ⟨none, "main"⟩] := by decide

theorem pins_AB : (Main.pins unitsAB (Main.srcOf .x86_64_linux unitsAB) abL).map (fun c => (c.p, c.q, c.eq)) =
    [(.blk 0 0, .addr 0x405000, true), (.blk 1 0, .addr 0x405004, true), (.blk 2 0, .addr 0x401000, true)] := by
  decide +kernel

/-- An unrevealed `int` block, the one `mAB` gives `a` and `b`. -/
def blkI : Block :=
  { size := 4, align := 4, contents := fun _ => .undef, alive := true, addr := none, exposed := false,
    born := 0, died := none, kind := .object true, owner := .unit,
    ty := .declared { target := .x86_64_linux, unit := 0, comps := unitAB.composites, enums := unitAB.enums, type := intTy } }

/-- Two unrevealed `int` blocks, `a`'s and `b`'s (both `blkI`). `mAB`
has these two only, no block for `main`: it is a placement fixture, not
a startup memory. -/
def mAB : Mem := { blocks := fun b => if b < 2 then some blkI else none, next := 2, clock := 1, retMasks := [], handoffViews := [], vaSlots := fun _ _ => none, ambRep := id, vaLive := fun _ _ => false }

/-- Without the image's placement, `b` may be right after `a` or apart. -/
theorem unpinned_either : Mem.PlaceWith mAB (.blk 0 4 .whole) (.blk 1 0 .whole) true ∧ Mem.PlaceWith mAB (.blk 0 4 .whole) (.blk 1 0 .whole) false := by
  have hcase : ∀ b blk, mAB.blocks b = some blk → b < 2 ∧ blk = blkI := fun b blk h => by
    by_cases hb : b < 2
    · simp [mAB, hb] at h; exact ⟨hb, h.symm⟩
    · simp [mAB, hb] at h
  have cons : ∀ d, d = 4 ∨ d = 8 → Mem.Consistent mAB (fun b => (0x405000 : Nat) + b * d) := by
    intro d hd
    refine ⟨fun b blk hb => ?_, fun b b' blk blk' hne hb hb' _ _ => ?_, fun c hc => by cases hc⟩
    · obtain ⟨h2, rfl⟩ := hcase b blk hb
      have h2' : @LT.lt Nat _ b 2 := h2
      refine ⟨?_, ?_, ?_, fun a ha => by cases ha⟩
      · show ((0x405000 : Nat) + b * d) % 4 = 0
        rcases hd with rfl | rfl <;> omega
      · show 0 < (0x405000 : Nat) + b * d
        omega
      · simp [blkI, Block.Fits, Mem.addrBound]
    · obtain ⟨h2, rfl⟩ := hcase b blk hb
      obtain ⟨h3, rfl⟩ := hcase b' blk' hb'
      have h2n : @LT.lt Nat _ b 2 := h2
      have h3n : @LT.lt Nat _ b' 2 := h3
      have hne' : @Ne Nat b b' := hne
      show (0x405000 : Nat) + b * d + 4 ≤ 0x405000 + b' * d ∨ (0x405000 : Nat) + b' * d + 4 ≤ 0x405000 + b * d
      rcases hd with rfl | rfl <;> omega
  have bnd : ∀ d, d = 4 ∨ d = 8 → Mem.Bounded mAB (fun b => (0x405000 : Nat) + b * d) := by
    intro d hd b blk hb
    obtain ⟨h2, rfl⟩ := hcase b blk hb
    have h2' : @LT.lt Nat _ b 2 := h2
    show (0x405000 : Nat) + b * d + 4 ≤ 2 ^ 47
    rcases hd with rfl | rfl <;> omega
  exact ⟨⟨_, Mem.placement_of_bounded (cons 4 (.inl rfl)) (bnd 4 (.inl rfl)), by simp [Mem.locOf]⟩,
    ⟨_, Mem.placement_of_bounded (cons 8 (.inr rfl)) (bnd 8 (.inr rfl)), by simp [Mem.locOf]⟩⟩

/-- **With the image's placement, `&a + 1 == &b` is the image's
outcome**: no placement of the pinned memory (whatever the memory) puts
`b` anywhere but right after `a`. -/
theorem pinned_image_placement (m : Mem) : ¬ Mem.PlaceWith (Main.pin unitsAB (Main.srcOf .x86_64_linux unitsAB) abL m) (.blk 0 4 .whole) (.blk 1 0 .whole) false := by
  rintro ⟨pl, ⟨⟨_, _, hc⟩, _⟩, h⟩
  have hp : ∀ c ∈ Main.pins unitsAB (Main.srcOf .x86_64_linux unitsAB) abL, decide (Mem.locOf pl c.p = Mem.locOf pl c.q) = c.eq := by
    intro c hc'
    exact hc c (List.mem_append_left _ hc')
  have hm : ∀ x ∈ (Main.pins unitsAB (Main.srcOf .x86_64_linux unitsAB) abL).map (fun c => (c.p, c.q, c.eq)),
      decide (Mem.locOf pl x.1 = Mem.locOf pl x.2.1) = x.2.2 := by
    intro x hx
    obtain ⟨c, hc', rfl⟩ := List.mem_map.1 hx
    exact hp c hc'
  rw [pins_AB] at hm
  have h0 := hm _ (List.mem_cons_self ..)
  have h1 := hm _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  have l0 : Mem.locOf pl (.blk 0 0) = pl 0 := rfl
  have l1 : Mem.locOf pl (.blk 1 0) = pl 1 := rfl
  have l4 : Mem.locOf pl (.blk 0 4) = pl 0 + 4 := rfl
  have a0 : Mem.locOf pl (.addr 0x405000) = 0x405000 := rfl
  have a1 : Mem.locOf pl (.addr 0x405004) = 0x405004 := rfl
  have e0 := of_decide_eq_true h0
  have e1 := of_decide_eq_true h1
  have e := of_decide_eq_false h
  rw [l0, a0] at e0
  rw [l1, a1] at e1
  simp only [Ptr.loc] at e; rw [l4, l1] at e
  omega

/-- **The initial states with the environment in control have the
image's placement**: the memory of an `ImageStart` state `.wait [] m`
records the pins (`Main.pin`), so no placement of `m` makes `&a + 1 ==
&b` false, the outcome the image does not have (`pinned_image_placement`;
a `.wrong` start has no memory). This rules out the other outcome; it
does not by itself show that a placement giving `true` exists. -/
theorem image_start_pinned (s₀ : MachineState) (c : State × List Event)
    (h : Main.ImageStart unitsAB (Main.srcOf .x86_64_linux unitsAB) abL s₀ c) (m : Mem) (hc : c.1 = .wait [] m) :
    ¬ Mem.PlaceWith m (.blk 0 4 .whole) (.blk 1 0 .whole) false := by
  obtain ⟨-, -, m₀, -, -, hs⟩ := h
  rcases hs with ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h] at hc
  · injection hc with _ hm; subst hm; exact pinned_image_placement m₀
  · cases hc

/-- **The static initialisers are judged under the image's placement**:
an `ImageStart` state with the environment in control has the pinned
memory, and its initialisers are defined in that memory (`C.StartupOK`
of `Main.pin`), not in every placement of the unpinned one (the
alignment an address constant's conversion asks, C17 6.3.2.3p7, is the
image address's). -/
theorem image_start_startup_pinned {units : List (Compile.Opts × LeanCFrontend.Ast.Program)} {L : Target.Link.Linked}
    (s₀ : MachineState) (c : State × List Event) (h : Main.ImageStart units (Main.srcOf .x86_64_linux units) L s₀ c)
    (m : Mem) (hc : c.1 = .wait [] m) :
    ∃ m₀, m = Main.pin units (Main.srcOf .x86_64_linux units) L m₀ ∧ StartupOK (Main.srcOf .x86_64_linux units) m := by
  obtain ⟨-, -, m₀, -, -, hs⟩ := h
  rcases hs with ⟨hok, h⟩ | ⟨-, h⟩ <;> rw [h] at hc
  · injection hc with _ hm; subst hm; exact ⟨m₀, rfl, hok⟩
  · cases hc

/-! ### A string literal is a static object of the image (ledger decision 49:d)

`int main(void) { return 0; }` with the literal `"hi"` of its unit
(`.str.0`, unit tag `u`), against the fixture with a further `.rodata`
piece of ours at `0x402010` labelled `u..str.0`. The literal is the
second static object (`Linked.statics`), its label is `u..str.0`, the
image's placement puts its block there (`Main.pins`), and a startup
memory matching the image has its block (`m.next` counts it). -/

def strData : LeanCFrontend.Ast.StringData := { symbol := ".str.0", elem := .char, units := #[104, 105, 0] }

def unitStr : LeanCFrontend.Ast.Program := { unitU with strings := #[strData] }

def unitsStr : List (Compile.Opts × LeanCFrontend.Ast.Program) := [({ debugLines := false, debugPrefixMap := [], unitTag := "u", profile := VerifiedCC.C.Profile.base, codeModel := .nonPic }, unitStr)]

def strPiece : Target.Link.Piece :=
  { foreign := false, kind := .rodata, base := 0x402010,
    dirs := [⟨.label "u..str.0", 0⟩, ⟨.byteArray ⟨#[104, 105, 0]⟩, 3⟩] }

def strComp : Target.Link.Component :=
  { Target.LinkTests.unitA with pieces := Target.LinkTests.unitA.pieces ++ [strPiece] }

def strL : Target.Link.Linked :=
  match Target.Link.link [strComp, Target.LinkTests.libc] Target.LinkTests.envRetL with
  | .ok L => L
  | .error _ => { relro := [], pieces := [], externs := [], exported := [], envRet := "", profile := .exe }

theorem statics_Str : (Main.srcOf .x86_64_linux unitsStr).statics = [⟨none, "main"⟩, ⟨some 0, ".str.0"⟩] := by decide

theorem label_Str : Main.imageLabel unitsStr ⟨some 0, ".str.0"⟩ = some "u..str.0" := rfl

theorem pins_Str : (Main.pins unitsStr (Main.srcOf .x86_64_linux unitsStr) strL).map (fun c => (c.p, c.q, c.eq)) =
    [(.blk 0 0, .addr 0x401000, true), (.blk 1 0, .addr 0x402010, true)] := by
  decide +kernel

/-- A memory matching the image reserves two block identifiers, for
`main` and the literal (`m.next = 2`, `ImageMem`'s first clause). That
those blocks exist is `C.InitMem`'s (`blocks`, `strs`), not this
theorem's. -/
theorem str_image_next (s₀ : MachineState) (m : Mem) (h : Main.ImageMem unitsStr (Main.srcOf .x86_64_linux unitsStr) strL s₀ m) :
    m.next = 2 := by
  rw [h.1, statics_Str]; rfl

/-- A revealed literal block is at its label's address. -/
theorem str_image_revealed (s₀ : MachineState) (m : Mem) (h : Main.ImageMem unitsStr (Main.srcOf .x86_64_linux unitsStr) strL s₀ m)
    (blk : Block) (a : Nat) (hb : m.blocks 1 = some blk) (ha : blk.addr = some a) : a = 0x402010 := by
  obtain ⟨l, hl, hla⟩ := h.2.1 1 ⟨some 0, ".str.0"⟩ blk a (by rw [statics_Str]; rfl) hb ha
  rw [label_Str] at hl; cases hl
  have : Target.Open.addrNat strL "u..str.0" = some 0x402010 := by decide +kernel
  rw [this] at hla; cases hla; rfl

/-! ### The foreign objects hold the loaded bytes (PR 21's third review)

`int main(void) { return y; }`, with `y` an `int` declared and not defined, against the linked
`ImageTests.yL 4 0`, whose foreign `y` is at `0x403100`; the loaded state
has `5, 0, 0, 0` there. The environment's block of `y` (unrevealed) must
hold those bytes as integers: with `5` it matches, with `6` it does not. -/

/-- `y`, read. -/
def yRead : LeanCFrontend.Ast.Expr :=
  ex (.conv .lvalue (.mk (.var (.global "y")) intTy .lvalue default) false false [])

def unitY : LeanCFrontend.Ast.Program where
  target := "x86_64-linux"
  composites := #[]
  enums := #[]
  strings := #[]
  globals := #[gv "y" .external .declaration]
  functions := #[mainFd { params := #[], locals := #[], body := .ret (some yRead) }]

def unitsY : List (Compile.Opts × LeanCFrontend.Ast.Program) := [({ debugLines := false, debugPrefixMap := [], unitTag := "u", profile := VerifiedCC.C.Profile.base, codeModel := .nonPic }, unitY)]

theorem syms_Y : (Main.srcOf .x86_64_linux unitsY).syms = [⟨none, "y"⟩, ⟨none, "main"⟩] := by decide

theorem statics_Y : (Main.srcOf .x86_64_linux unitsY).statics = [⟨none, "y"⟩, ⟨none, "main"⟩] := by decide

/-- The environment's block of `y`, holding `b0` at offset 0 and zeros.
`mY` below, with this block only, is an `ImageMem` fixture, not a startup
memory. -/
def bY (b0 : BitVec 8) : Block :=
  { size := 4, align := 4, contents := fun i => if i = 0 then .int b0 else .int 0, alive := true, addr := none,
    exposed := false, born := 0, died := none, shared := true, kind := .object true, owner := .env, ty := (Main.srcOf LeanCFrontend.Target.x86_64_linux unitsY).declTy 0 (gv "y" .external .declaration).type }

def mY (b0 : BitVec 8) : Mem := { blocks := fun b => if b = 0 then some (bY b0) else none, next := 2, clock := 1, retMasks := [], handoffViews := [], vaSlots := fun _ _ => none, ambRep := id, vaLive := fun _ _ => false }

theorem addr_y : Target.Open.addrNat (Target.ImageTests.yL 4 0) "y" = some 0x403100 := by
  decide +kernel

/-- **The loaded bytes of a foreign object are checked**: the memory
holding them matches the image, the one with byte 0 changed does not. -/
theorem foreign_bytes_checked (s₀ : MachineState)
    (hb : Target.X64.byte s₀.data.dmem 0x403100 = some 5 ∧ Target.X64.byte s₀.data.dmem 0x403101 = some 0 ∧
      Target.X64.byte s₀.data.dmem 0x403102 = some 0 ∧ Target.X64.byte s₀.data.dmem 0x403103 = some 0) :
    Main.ImageMem unitsY (Main.srcOf .x86_64_linux unitsY) (Target.ImageTests.yL 4 0) s₀ (mY 5) ∧
      ¬ Main.ImageMem unitsY (Main.srcOf .x86_64_linux unitsY) (Target.ImageTests.yL 4 0) s₀ (mY 6) := by
  have hcase : ∀ b0 b blk, (mY b0).blocks b = some blk → b = 0 ∧ blk = bY b0 := fun b0 b blk h => by
    by_cases h0 : b = 0
    · subst h0; exact ⟨rfl, (Option.some.inj h).symm⟩
    · simp [mY, h0] at h
  refine ⟨⟨by rw [statics_Y]; rfl, fun b s blk a _ hb' ha => ?_, fun b s blk hs hb' _ _ i hi => ?_⟩, fun h => ?_⟩
  · obtain ⟨rfl, rfl⟩ := hcase 5 b blk hb'; cases ha
  · obtain ⟨rfl, rfl⟩ := hcase 5 b blk hb'
    rw [syms_Y] at hs; cases hs
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by simp [bY] at hi; omega
    rcases this with rfl | rfl | rfl | rfl
    · exact ⟨"y", 0x403100, _, rfl, addr_y, hb.1, rfl⟩
    · exact ⟨"y", 0x403100, _, rfl, addr_y, hb.2.1, rfl⟩
    · exact ⟨"y", 0x403100, _, rfl, addr_y, hb.2.2.1, rfl⟩
    · exact ⟨"y", 0x403100, _, rfl, addr_y, hb.2.2.2, rfl⟩
  · obtain ⟨l, a, w, hl, ha, hw, hc⟩ := h.2.2 0 ⟨none, "y"⟩ (bY 6) (by rw [syms_Y]; rfl) rfl rfl rfl 0 (by decide)
    cases hl
    rw [addr_y] at ha; cases ha
    rw [hb.1] at hw; cases hw
    simp [bY] at hc

/-! ### A startup witness with the foreign `y` revealed (PR 21's fourth review) -/

/-- The environment's block of `y`, revealed (shared, exposed) at its
linked address `0x403100`, holding `b0` at offset 0 and zeros. -/
def bYr (b0 : BitVec 8) : Block := { bY b0 with addr := some 0x403100, exposed := true }

/-- `main`'s block, at its link address in `yL`. -/
def bMainY : Block :=
  { size := 1, align := 1, contents := fun _ => .undef, alive := true, addr := some 0x401000, exposed := true,
    born := 0, died := none, shared := true, kind := .function (some 0) "main", owner := .unit, ty := .untyped }

def mYr₀ (b0 : BitVec 8) : Mem :=
  { blocks := fun b => if b = 0 then some (bYr b0) else if b = 1 then some bMainY else none, next := 2, clock := 1, retMasks := [], handoffViews := [], vaSlots := fun _ _ => none, ambRep := id, vaLive := fun _ _ => false }

/-- `mYr₀` with its own shared view as the one view at a handoff
(`InitMem.handoffViews`, #699). -/
def mYr (b0 : BitVec 8) : Mem := { mYr₀ b0 with handoffViews := [(mYr₀ b0).sharedView] }

theorem mYr_cases (b0 : BitVec 8) (b : BlockId) (blk : Block) (h : (mYr b0).blocks b = some blk) :
    (b = 0 ∧ blk = bYr b0) ∨ (b = 1 ∧ blk = bMainY) := by
  by_cases h0 : b = 0
  · subst h0; exact .inl ⟨rfl, (Option.some.inj h).symm⟩
  · by_cases h1 : b = 1
    · subst h1; exact .inr ⟨rfl, (Option.some.inj h).symm⟩
    · simp [mYr, mYr₀, h0, h1] at h

theorem unitsY_wf : (Main.srcOf .x86_64_linux unitsY).WF := Driver.CLinkCheck.wfCheck_sound (by decide +kernel)

theorem addr_main_y : Target.Open.addrNat (Target.ImageTests.yL 4 0) "main" = some 0x401000 := by
  decide +kernel

theorem mYr_init (b0 : BitVec 8) : InitMem (Main.srcOf .x86_64_linux unitsY) (mYr b0) := by
  have hfd : (Main.srcOf .x86_64_linux unitsY).funDefs ⟨none, "main"⟩ =
      [(0, mainFd { params := #[], locals := #[], body := .ret (some yRead) },
        { params := #[], locals := #[], body := .ret (some yRead) })] := rfl
  have hod : (Main.srcOf .x86_64_linux unitsY).objDecls ⟨none, "y"⟩ = [(0, gv "y" .external .declaration)] := rfl
  have hdf : (Main.srcOf .x86_64_linux unitsY).objDefs ⟨none, "y"⟩ = [] := rfl
  have hst : (Main.srcOf .x86_64_linux unitsY).strs = [] := rfl
  refine ⟨by rw [syms_Y, hst]; exact Nat.le_refl 2, rfl, fun b s h => ?_, fun i x h => by simp [hst] at h,
    fun b h₁ h₂ => ?_, fun b h => ?_, fun b blk hb ho _ => ?_,
    fun b blk hb => ?_, fun b blk hb => ?_, fun b blk hb => ?_, fun _ => rfl, fun _ => rfl, rfl, rfl, fun _ => rfl, rfl, rfl,
    ⟨fun b => if b = 0 then 0x403100 else 0x401000, ?_, ?_, by simp [mYr, mYr₀]⟩, fun _ _ => rfl, fun _ _ => rfl,
    fun b blk hb => by
    revert hb; simp only [mYr, mYr₀]; intro hb; repeat' split at hb
    all_goals first | (injection hb with hb; subst hb; rfl) | simp at hb,
    fun b blk hb => by
    revert hb; simp only [mYr, mYr₀]; intro hb; repeat' split at hb
    all_goals first | (injection hb with hb; subst hb; rfl) | simp at hb,
    fun b blk hb => by
    rw [Linked.loaderDataOf_nil rfl b]; revert hb; simp only [mYr, mYr₀]; intro hb; repeat' split at hb
    all_goals first | (injection hb with hb; subst hb; rfl) | simp at hb,
    rfl, rfl, fun b blk hb _ _ => by
    revert hb; simp only [mYr, mYr₀]; intro hb; repeat' split at hb
    all_goals first | (injection hb with hb; subst hb; first | exact trivial | (simp only [bYr, bY]; split <;> exact trivial)) | simp at hb,
    fun b blk hb => by
    first | rfl | (revert hb; simp only [mYr, mYr₀]; intro hb; repeat' split at hb
                   all_goals first | (injection hb with hb; subst hb; first | rfl | (simp only [bYr, bY]; split <;> rfl)) | simp at hb)⟩
  · rw [syms_Y] at h
    match b, h with
    | 0, h =>
      cases h
      refine ⟨bYr b0, rfl, .objEnv (by rw [hod]; exact List.mem_singleton_self _) hdf ?_ rfl ?_ rfl rfl
        (by show 0 < 4; decide) ⟨_, by rw [hod]; exact List.mem_singleton_self _, rfl, by decide⟩, rfl, rfl, rfl⟩
      · intro d hd n hn; rw [hod, List.mem_singleton] at hd; subst hd; cases hn; rfl
      · intro d hd; rw [hod, List.mem_singleton] at hd; subst hd; exact Nat.dvd_refl _
    | 1, h => cases h; exact ⟨bMainY, rfl, .fnUnit hfd rfl rfl rfl rfl rfl, rfl, rfl, rfl⟩
    | _ + 2, h => cases h
  · rw [syms_Y, hst] at h₁
    have : (mYr b0).next = 2 := rfl
    rw [this] at h₂; simp only [List.length_cons, List.length_nil] at h₁; omega
  · have h' : 2 ≤ b := h
    show (if b = 0 then _ else if b = 1 then _ else none) = none
    have h0 : b ≠ 0 := fun e => by subst e; exact absurd h' (by decide)
    have h1 : b ≠ 1 := fun e => by subst e; exact absurd h' (by decide)
    simp [h0, h1]
  · rcases mYr_cases b0 b blk hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · intro i _; left; by_cases hi : i = 0
      · exact ⟨b0, by simp [bYr, bY, hi]⟩
      · exact ⟨0, by simp [bYr, bY, hi]⟩
    · cases ho
  · rcases mYr_cases b0 b blk hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨fun _ => .sym (s := ⟨none, "y"⟩) (by rw [syms_Y]; rfl) rfl (Linked.loaderDataOf_nil rfl _), fun _ => rfl⟩
    · exact ⟨fun _ => .sym (s := ⟨none, "main"⟩) (by rw [syms_Y]; rfl) rfl (Linked.loaderDataOf_nil rfl _), fun _ => rfl⟩
  · rcases mYr_cases b0 b blk hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  · rcases mYr_cases b0 b blk hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  · intro b blk hb
    rcases mYr_cases b0 b blk hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨by show 0x403100 % 4 = 0; decide, by show 0 < 0x403100; decide,
        by simp [bYr, bY, Block.Fits, Mem.addrBound], fun a ha => by cases ha; rfl⟩
    · exact ⟨by show 0x401000 % 1 = 0; decide, by show 0 < 0x401000; decide,
        by simp [bMainY, Block.Fits, Mem.addrBound], fun a ha => by cases ha; rfl⟩
  · intro b b' blk blk' hne hb hb' _ _
    rcases mYr_cases b0 b blk hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases mYr_cases b0 b' blk' hb' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact absurd rfl hne
    · right; decide
    · left; decide
    · exact absurd rfl hne

theorem mYr_startupOK (m : Mem) : StartupOK (Main.srcOf .x86_64_linux unitsY) m := by
  have hy : (Main.srcOf .x86_64_linux unitsY).objDefs ⟨none, "y"⟩ = [] := rfl
  have hm : (Main.srcOf .x86_64_linux unitsY).objDefs ⟨none, "main"⟩ = [] := rfl
  refine ⟨fun s hs d hd => ?_, fun s hs d hd => ?_⟩ <;>
    (rw [syms_Y] at hs; simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
     rcases hs with rfl | rfl
     · rw [hy] at hd; cases hd
     · rw [hm] at hd; cases hd)

/-- `mYr b0` matches the image whose loaded byte of `y` at `0x403100` is
`b0` (and the next three are zero). -/
theorem mYr_image (b0 : BitVec 8) (s₀ : MachineState)
    (hb : Target.X64.byte s₀.data.dmem 0x403100 = some b0 ∧ Target.X64.byte s₀.data.dmem 0x403101 = some 0 ∧
      Target.X64.byte s₀.data.dmem 0x403102 = some 0 ∧ Target.X64.byte s₀.data.dmem 0x403103 = some 0) :
    Main.ImageMem unitsY (Main.srcOf .x86_64_linux unitsY) (Target.ImageTests.yL 4 0) s₀ (mYr b0) := by
  refine ⟨by rw [statics_Y]; rfl, fun b s blk a hs hb' ha => ?_, fun b s blk hs hb' ho _ i hi => ?_⟩
  · rw [statics_Y] at hs
    rcases mYr_cases b0 b blk hb' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · cases hs; cases ha; exact ⟨"y", rfl, addr_y⟩
    · cases hs; cases ha; exact ⟨"main", rfl, addr_main_y⟩
  · rcases mYr_cases b0 b blk hb' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [syms_Y] at hs; cases hs
      have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by simp [bYr, bY] at hi; omega
      rcases this with rfl | rfl | rfl | rfl
      · exact ⟨"y", 0x403100, _, rfl, addr_y, hb.1, rfl⟩
      · exact ⟨"y", 0x403100, _, rfl, addr_y, hb.2.1, rfl⟩
      · exact ⟨"y", 0x403100, _, rfl, addr_y, hb.2.2.1, rfl⟩
      · exact ⟨"y", 0x403100, _, rfl, addr_y, hb.2.2.2, rfl⟩
    · cases ho

/-- **A startup witness with a foreign object revealed at its linked
address**: with `y`'s loaded bytes `5, 0, 0, 0`, the environment in
control with `mYr 5`, its placement recorded (`Main.pin`), is an initial state of the statements
(`ImageStart`); with the loaded byte at `0x403100` changed to `6`, the
same state is not. -/
theorem foreign_start_witness (s₀ s₀' : MachineState)
    (hb : Target.X64.byte s₀.data.dmem 0x403100 = some 5 ∧ Target.X64.byte s₀.data.dmem 0x403101 = some 0 ∧
      Target.X64.byte s₀.data.dmem 0x403102 = some 0 ∧ Target.X64.byte s₀.data.dmem 0x403103 = some 0)
    (hb' : Target.X64.byte s₀'.data.dmem 0x403100 = some 6) :
    Main.ImageStart unitsY (Main.srcOf .x86_64_linux unitsY) (Target.ImageTests.yL 4 0) s₀
        (.wait [] (Main.pin unitsY (Main.srcOf .x86_64_linux unitsY) (Target.ImageTests.yL 4 0) (mYr 5)), []) ∧
      ¬ Main.ImageStart unitsY (Main.srcOf .x86_64_linux unitsY) (Target.ImageTests.yL 4 0) s₀'
        (.wait [] (Main.pin unitsY (Main.srcOf .x86_64_linux unitsY) (Target.ImageTests.yL 4 0) (mYr 5)), []) := by
  refine ⟨⟨unitsY_wf, rfl, mYr 5, mYr_init 5, mYr_image 5 s₀ hb, .inl ⟨mYr_startupOK _, rfl⟩⟩, ?_⟩
  rintro ⟨_, _, m, _, hm, hc⟩
  have hbl : m.blocks = (mYr 5).blocks := by
    rcases hc with ⟨_, h⟩ | ⟨_, h⟩
    · injection h with _ h; exact (congrArg Mem.blocks h).symm
    · cases h
  obtain ⟨l, a, w, hl, ha, hw, hc⟩ :=
    hm.2.2 0 ⟨none, "y"⟩ (bYr 5) (by rw [syms_Y]; rfl) (by rw [hbl]; rfl) rfl rfl 0 (by decide)
  cases hl
  rw [addr_y] at ha; cases ha
  rw [hb'] at hw; cases hw
  simp [bYr, bY] at hc

/-! ### The startup selector, with two declarations of `a` -/

open VerifiedCC.C.SemTestsR2 in
/-- **The startup block takes the complete declaration's type, in
either order**: with an external declaration `int a[]` in one unit and
`int a[2]` in the other, `Main.StartBuild.envTyDecl` selects the second unit's in
`LIC` and the first's in `LCI`, and `Main.StartBuild.envTy` is that declaration's
type in that unit's tables, not the incomplete one's. -/
theorem envTy_complete_either_order :
    Main.StartBuild.envTyDecl LIC ⟨none, "a"⟩ = some (1, gAC) ∧ Main.StartBuild.envTy LIC ⟨none, "a"⟩ = LIC.declTy 1 gAC.type ∧
      Main.StartBuild.envTy LIC ⟨none, "a"⟩ ≠ LIC.declTy 0 gAI.type ∧
      Main.StartBuild.envTyDecl LCI ⟨none, "a"⟩ = some (0, gAC) ∧ Main.StartBuild.envTy LCI ⟨none, "a"⟩ = LCI.declTy 0 gAC.type ∧
      Main.StartBuild.envTy LCI ⟨none, "a"⟩ ≠ LCI.declTy 1 gAI.type := by
  have h1 : Main.StartBuild.envTyDecl LIC ⟨none, "a"⟩ = some (1, gAC) := rfl
  have h2 : Main.StartBuild.envTyDecl LCI ⟨none, "a"⟩ = some (0, gAC) := rfl
  refine ⟨h1, by simp only [Main.StartBuild.envTy, h1], ?_, h2, by simp only [Main.StartBuild.envTy, h2], ?_⟩
  · simp only [Main.StartBuild.envTy, h1]; simp [Linked.declTy, gAI, gAC]
  · simp only [Main.StartBuild.envTy, h2]; simp [Linked.declTy, gAI, gAC]

end ImageStartTests
