/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import Main.Correctness
import VerifiedCC.C.SemTestsR1
import VerifiedCC.Target.LinkTests
import VerifiedCC.Target.ImageTests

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
object `y` loaded with a nonzero byte, the startup memory whose block of
`y` holds the loaded bytes matches the image, and one with that byte
changed does not (the clause `blk.contents i = .int w` of `ImageMem`).
-/

namespace ImageStartTests

open VerifiedCC VerifiedCC.C VerifiedCC.C.SemTestsR1 VerifiedCC.C.SemTests

/-- The unit of `SemTestsR1.LE`, with a tag. -/
def unitsE : List (Compile.Opts × CFrontend.Ast.Program) := [({ unitTag := "u" }, unitE)]

theorem srcOf_unitsE : Main.srcOf unitsE = SemTestsR1.LE := rfl

/-- `mE`, with the environment's private block, is a startup memory of
the source but matches no loaded image. -/
theorem env_static_not_image (L : Target.Link.Linked) (s₀ : MachineState) :
    InitMem (Main.srcOf unitsE) mE ∧ ¬ Main.ImageMem unitsE L s₀ mE := by
  refine ⟨env_static_startup, fun h => ?_⟩
  have h1 := h.1
  have : (Main.srcOf unitsE).syms.length = 2 := by decide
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
initial state of the statements (`ImageStart`), from which the
environment calls `main` at its address and `main` returns 0: a
nonempty call/return trace (`Beh.term`). So the statements' initial
states are not accidentally empty. (A compiled unit cannot be the
fixture here: the kernel does not evaluate `compileUnit`,
`Compile/LinkPipelineTests.lean`.) -/

def unitsU : List (Compile.Opts × CFrontend.Ast.Program) := [({ unitTag := "u" }, unitU)]

theorem srcOf_unitsU : Main.srcOf unitsU = SemTestsR1.LU := rfl

/-- `main`'s block, at its link address. -/
def bMain : Block :=
  { size := 1, align := 1, contents := fun _ => .undef, alive := true, addr := some 0x401000, exposed := true,
    born := 0, died := none, shared := true, kind := .function (some 0) "main", owner := .unit }

def mU : Mem := { blocks := fun b => if b = 0 then some bMain else none, next := 1, clock := 1 }

theorem mU_cases (b : BlockId) (blk : Block) (h : mU.blocks b = some blk) : b = 0 ∧ blk = bMain := by
  by_cases hb : b = 0
  · subst hb; exact ⟨rfl, (Option.some.inj h).symm⟩
  · simp [mU, hb] at h

theorem syms_U : (Main.srcOf unitsU).syms = [⟨none, "main"⟩] := unused_decl_ignored.1

theorem mU_init : InitMem (Main.srcOf unitsU) mU := by
  have hfd : (Main.srcOf unitsU).funDefs ⟨none, "main"⟩ = [(0, mainFd mainRet0, mainRet0)] := rfl
  refine ⟨by rw [syms_U]; decide, rfl, fun b s h => ?_, fun b h₁ h₂ => ?_, fun b h => ?_, fun b blk hb _ _ => ?_,
    fun b blk hb => ?_, fun b blk hb => ?_, fun b blk hb => ?_, fun _ => rfl, rfl, rfl, fun _ => rfl,
    ⟨fun _ => 0x401000, ?_, ?_, by simp [mU]⟩⟩
  · rw [syms_U] at h
    match b, h with
    | 0, h => cases h; exact ⟨bMain, rfl, .fnUnit hfd rfl rfl rfl rfl, rfl, rfl, rfl⟩
    | _ + 1, h => cases h
  · rw [syms_U] at h₁
    have : mU.next = 1 := rfl
    rw [this] at h₂; simp only [List.length_singleton] at h₁; omega
  · show (if b = 0 then some bMain else none) = none
    rw [if_neg]; intro hb; subst hb; exact absurd h (by decide)
  · obtain ⟨rfl, rfl⟩ := mU_cases b blk hb; cases ‹bMain.isObject = true›
  · obtain ⟨rfl, rfl⟩ := mU_cases b blk hb
    exact ⟨fun _ => .sym (s := ⟨none, "main"⟩) (by rw [syms_U]; rfl) rfl, fun _ => rfl⟩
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

theorem mU_image (s₀ : MachineState) : Main.ImageMem unitsU Target.LinkTests.fixtureL s₀ mU := by
  refine ⟨rfl, fun b s blk a hs hb ha => ?_, fun b s blk hs hb ho _ => ?_⟩
  · obtain ⟨rfl, rfl⟩ := mU_cases b blk hb
    rw [syms_U] at hs; cases hs; cases ha
    exact ⟨"main", rfl, addr_main⟩
  · obtain ⟨rfl, rfl⟩ := mU_cases b blk hb; cases ho

theorem mU_startupOK : StartupOK (Main.srcOf unitsU) mU := by
  have hod : (Main.srcOf unitsU).objDefs ⟨none, "main"⟩ = [] := rfl
  refine ⟨fun s hs d hd => ?_, fun s hs d hd => ?_⟩ <;>
    (rw [syms_U, List.mem_singleton] at hs; subst hs; rw [hod] at hd; cases hd)

/-- **An initial state of the statements with a defined start and a
call/return trace.** -/
theorem image_start_witness (s₀ : MachineState) :
    Main.ImageStart unitsU Target.LinkTests.fixtureL s₀ (.wait [] mU, []) ∧
      Sem.Behaves (openLTS (Main.srcOf unitsU) EnvSpec.any) (.wait [] mU, [])
        (.term [.callIn 0x401000 [] [], .retOut (some (.mk 32 0))]) := by
  refine ⟨⟨unused_decl_ignored.2, rfl, mU, mU_init, mU_image s₀, .inl ⟨mU_startupOK, rfl⟩⟩, ?_⟩
  have hct : CallInTarget (Main.srcOf unitsU) mU 0x401000 0 (mainFd mainRet0) mainRet0 :=
    ⟨0, bMain, "main", rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have h1 : Step (Main.srcOf unitsU) EnvSpec.any [] (.wait [] mU) (some (.callIn 0x401000 [] []))
      (.stmt mainRet0.body (.endBlock [] .stop) (Act.start 0 (mainFd mainRet0) mainRet0) [] mU) :=
    .callIn trivial hct .nil .nil .nil
  have h2 : Step (Main.srcOf unitsU) EnvSpec.any [.callIn 0x401000 [] []]
      (.stmt mainRet0.body (.endBlock [] .stop) (Act.start 0 (mainFd mainRet0) mainRet0) [] mU) none
      (.expr (.src (ex (.intConst 0))) .ret (.endBlock [] .stop) (Act.start 0 (mainFd mainRet0) mainRet0) [] mU) :=
    .retSome
  have h3 : Step (Main.srcOf unitsU) EnvSpec.any [.callIn 0x401000 [] []]
      (.expr (.src (ex (.intConst 0))) .ret (.endBlock [] .stop) (Act.start 0 (mainFd mainRet0) mainRet0) [] mU) none
      (.expr (.val (.int 0) []) .ret (.endBlock [] .stop) (Act.start 0 (mainFd mainRet0) mainRet0) [] mU) :=
    .exprStep (fun ⟨_, _, _, _, _, h, _⟩ => by cases h) .here .intConst
  have h4 : Step (Main.srcOf unitsU) EnvSpec.any [.callIn 0x401000 [] []]
      (.expr (.val (.int 0) []) .ret (.endBlock [] .stop) (Act.start 0 (mainFd mainRet0) mainRet0) [] mU) none
      (.ret (.int 0) (.endBlock [] .stop) (Act.start 0 (mainFd mainRet0) mainRet0) [] mU) :=
    .retV (fun h => by cases h)
  have h5 : Step (Main.srcOf unitsU) EnvSpec.any [.callIn 0x401000 [] []]
      (.ret (.int 0) (.endBlock [] .stop) (Act.start 0 (mainFd mainRet0) mainRet0) [] mU)
      (some (.retOut (some (.mk 32 0)))) (.wait [] mU) :=
    .retOut (fun _ _ _ _ _ h => by cases h) (.val (.int rfl))
      (.done fun b blk _ hb => by obtain ⟨rfl, rfl⟩ := mU_cases b blk (by simpa [Cont.scopes, Mem.freeAll] using hb); rfl)
  let S := openLTS (Main.srcOf unitsU) EnvSpec.any
  let e₁ : Event := .callIn 0x401000 [] []
  let e₂ : Event := .retOut (some (.mk 32 0))
  have s1 : S.step (.wait [] mU, []) (some e₁) (_, [e₁]) := ⟨h1, rfl⟩
  have s2 : S.step (_, [e₁]) none (_, [e₁]) := ⟨h2, rfl⟩
  have s3 : S.step (_, [e₁]) none (_, [e₁]) := ⟨h3, rfl⟩
  have s4 : S.step (_, [e₁]) none (_, [e₁]) := ⟨h4, rfl⟩
  have s5 : S.step (_, [e₁]) (some e₂) (.wait [] mU, [e₁, e₂]) := ⟨h5, rfl⟩
  have hst : Sem.Star S (.wait [] mU, []) [e₁, e₂] (.wait [] mU, [e₁, e₂]) :=
    .step s1 (.step s2 (.step s3 (.step s4 (.step s5 (.refl _)))))
  exact .term hst trivial

/-! ### The foreign objects hold the loaded bytes (PR 21's third review)

`int main(void) { return y; }`, with `y` an `int` declared and not defined, against the linked
`ImageTests.yL 4 0`, whose foreign `y` is at `0x403100`; the loaded state
has `5, 0, 0, 0` there. The environment's block of `y` (unrevealed) must
hold those bytes as integers: with `5` it matches, with `6` it does not. -/

/-- `y`, read. -/
def yRead : CFrontend.Ast.Expr :=
  ex (.conv .lvalue (.mk (.var (.global "y")) intTy .lvalue default))

def unitY : CFrontend.Ast.Program where
  target := "x86_64-linux"
  composites := #[]
  enums := #[]
  strings := #[]
  globals := #[gv "y" .external .declaration]
  functions := #[mainFd { params := #[], locals := #[], body := .ret (some yRead) }]

def unitsY : List (Compile.Opts × CFrontend.Ast.Program) := [({ unitTag := "u" }, unitY)]

theorem syms_Y : (Main.srcOf unitsY).syms = [⟨none, "y"⟩, ⟨none, "main"⟩] := by decide

/-- The environment's block of `y`, holding `b0` at offset 0 and zeros. -/
def bY (b0 : BitVec 8) : Block :=
  { size := 4, align := 4, contents := fun i => if i = 0 then .int b0 else .int 0, alive := true, addr := none,
    exposed := false, born := 0, died := none, shared := true, kind := .object true, owner := .env }

def mY (b0 : BitVec 8) : Mem := { blocks := fun b => if b = 0 then some (bY b0) else none, next := 2, clock := 1 }

theorem addr_y : Target.Open.addrNat (Target.ImageTests.yL 4 0) "y" = some 0x403100 := by
  decide +kernel

/-- **The loaded bytes of a foreign object are checked**: the memory
holding them matches the image, the one with byte 0 changed does not. -/
theorem foreign_bytes_checked (s₀ : MachineState)
    (hb : Target.X64.byte s₀.data.dmem 0x403100 = some 5 ∧ Target.X64.byte s₀.data.dmem 0x403101 = some 0 ∧
      Target.X64.byte s₀.data.dmem 0x403102 = some 0 ∧ Target.X64.byte s₀.data.dmem 0x403103 = some 0) :
    Main.ImageMem unitsY (Target.ImageTests.yL 4 0) s₀ (mY 5) ∧
      ¬ Main.ImageMem unitsY (Target.ImageTests.yL 4 0) s₀ (mY 6) := by
  have hcase : ∀ b0 b blk, (mY b0).blocks b = some blk → b = 0 ∧ blk = bY b0 := fun b0 b blk h => by
    by_cases h0 : b = 0
    · subst h0; exact ⟨rfl, (Option.some.inj h).symm⟩
    · simp [mY, h0] at h
  refine ⟨⟨by rw [syms_Y]; rfl, fun b s blk a _ hb' ha => ?_, fun b s blk hs hb' _ _ i hi => ?_⟩, fun h => ?_⟩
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

end ImageStartTests
