/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.Correctness
import VerifiedCC.C.SemTestsR1
import VerifiedCC.Target.LinkTests
import VerifiedCC.Target.ImageTests
import Driver.CLinkCheck
import VerifiedCC.C.SemTestsStrings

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
  have hst : (Main.srcOf unitsU).strs = [] := rfl
  refine ⟨by rw [syms_U, hst]; decide, rfl, fun b s h => ?_, fun i x h => by simp [hst] at h, fun b h₁ h₂ => ?_, fun b h => ?_, fun b blk hb _ _ => ?_,
    fun b blk hb => ?_, fun b blk hb => ?_, fun b blk hb => ?_, fun _ => rfl, rfl, rfl, fun _ => rfl,
    ⟨fun _ => 0x401000, ?_, ?_, by simp [mU]⟩⟩
  · rw [syms_U] at h
    match b, h with
    | 0, h => cases h; exact ⟨bMain, rfl, .fnUnit hfd rfl rfl rfl rfl, rfl, rfl, rfl⟩
    | _ + 1, h => cases h
  · rw [syms_U, hst] at h₁
    have : mU.next = 1 := rfl
    rw [this] at h₂; simp only [List.length_singleton, List.length_nil] at h₁; omega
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
  refine ⟨rfl, fun b s blk a hs hb ha => ?_, fun i x _ _ hx _ _ => by simp [show (Main.srcOf unitsU).strs = [] from rfl] at hx,
    fun b s blk hs hb ho _ => ?_⟩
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
    .callIn trivial hct .nil .nil rfl .nil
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

/-! ### The image fixes the placement of unrevealed blocks (PR 21's fourth review)

Groundwork for the follow-up of PR 21's fourth review (`Main.pin` is not
used by the statements yet; docs/TRUST.md, *Known restrictions*).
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
  | .error _ => { pieces := [], externs := [], exported := [], envRet := "" }

def unitAB : CFrontend.Ast.Program := { unitU with globals := #[gv "a" .internal .definition, gv "b" .internal .definition] }

def unitsAB : List (Compile.Opts × CFrontend.Ast.Program) := [({ unitTag := "u" }, unitAB)]

/-- The symbols are `a`, `b` (blocks 0 and 1) and `main`. -/
theorem syms_AB : (Main.srcOf unitsAB).syms = [⟨some 0, "a"⟩, ⟨some 0, "b"⟩, ⟨none, "main"⟩] := by decide

theorem pins_AB : (Main.pins unitsAB abL).map (fun c => (c.p, c.q, c.eq)) =
    [(.blk 0 0, .addr 0x405000, true), (.blk 1 0, .addr 0x405004, true), (.blk 2 0, .addr 0x401000, true)] := by
  decide +kernel

/-- Two unrevealed `int` blocks (`a` and `b`) and `main`'s. -/
def blkI : Block :=
  { size := 4, align := 4, contents := fun _ => .undef, alive := true, addr := none, exposed := false,
    born := 0, died := none }

def mAB : Mem := { blocks := fun b => if b < 2 then some blkI else none, next := 2, clock := 1 }

/-- Without the image's placement, `b` may be right after `a` or apart. -/
theorem unpinned_either : Mem.PlaceWith mAB (.blk 0 4) (.blk 1 0) true ∧ Mem.PlaceWith mAB (.blk 0 4) (.blk 1 0) false := by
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
      · show (0x405000 : Nat) + b * d + 4 ≤ 2 ^ 47
        rcases hd with rfl | rfl <;> omega
    · obtain ⟨h2, rfl⟩ := hcase b blk hb
      obtain ⟨h3, rfl⟩ := hcase b' blk' hb'
      have h2n : @LT.lt Nat _ b 2 := h2
      have h3n : @LT.lt Nat _ b' 2 := h3
      have hne' : @Ne Nat b b' := hne
      show (0x405000 : Nat) + b * d + 4 ≤ 0x405000 + b' * d ∨ (0x405000 : Nat) + b' * d + 4 ≤ 0x405000 + b * d
      rcases hd with rfl | rfl <;> omega
  exact ⟨⟨_, cons 4 (.inl rfl), by simp [Mem.locOf]⟩, ⟨_, cons 8 (.inr rfl), by simp [Mem.locOf]⟩⟩

/-- **With the image's placement, `&a + 1 == &b` is the image's
outcome**: no placement of the pinned memory (whatever the memory) puts
`b` anywhere but right after `a`. -/
theorem pinned_image_placement (m : Mem) : ¬ Mem.PlaceWith (Main.pin unitsAB abL m) (.blk 0 4) (.blk 1 0) false := by
  rintro ⟨pl, ⟨_, _, hc⟩, h⟩
  have hp : ∀ c ∈ Main.pins unitsAB abL, decide (Mem.locOf pl c.p = Mem.locOf pl c.q) = c.eq := by
    intro c hc'
    exact hc c (List.mem_append_left _ hc')
  have hm : ∀ x ∈ (Main.pins unitsAB abL).map (fun c => (c.p, c.q, c.eq)),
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
  rw [l4, l1] at e
  omega

/-! ### The foreign objects hold the loaded bytes (PR 21's third review)

`int main(void) { return y; }`, with `y` an `int` declared and not defined, against the linked
`ImageTests.yL 4 0`, whose foreign `y` is at `0x403100`; the loaded state
has `5, 0, 0, 0` there. The environment's block of `y` (unrevealed) must
hold those bytes as integers: with `5` it matches, with `6` it does not. -/

/-- `y`, read. -/
def yRead : CFrontend.Ast.Expr :=
  ex (.conv .lvalue (.mk (.var (.global "y")) intTy .lvalue default) false false)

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
  refine ⟨⟨by rw [syms_Y]; rfl, fun b s blk a _ hb' ha => ?_,
    fun i x _ _ hx _ _ => by simp [show (Main.srcOf unitsY).strs = [] from rfl] at hx,
    fun b s blk hs hb' _ _ i hi => ?_⟩, fun h => ?_⟩
  · obtain ⟨rfl, rfl⟩ := hcase 5 b blk hb'; cases ha
  · obtain ⟨rfl, rfl⟩ := hcase 5 b blk hb'
    rw [syms_Y] at hs; cases hs
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by simp [bY] at hi; omega
    rcases this with rfl | rfl | rfl | rfl
    · exact ⟨"y", 0x403100, _, rfl, addr_y, hb.1, rfl⟩
    · exact ⟨"y", 0x403100, _, rfl, addr_y, hb.2.1, rfl⟩
    · exact ⟨"y", 0x403100, _, rfl, addr_y, hb.2.2.1, rfl⟩
    · exact ⟨"y", 0x403100, _, rfl, addr_y, hb.2.2.2, rfl⟩
  · obtain ⟨l, a, w, hl, ha, hw, hc⟩ := h.2.2.2 0 ⟨none, "y"⟩ (bY 6) (by rw [syms_Y]; rfl) rfl rfl rfl 0 (by decide)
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
    born := 0, died := none, shared := true, kind := .function (some 0) "main", owner := .unit }

def mYr (b0 : BitVec 8) : Mem :=
  { blocks := fun b => if b = 0 then some (bYr b0) else if b = 1 then some bMainY else none, next := 2, clock := 1 }

theorem mYr_cases (b0 : BitVec 8) (b : BlockId) (blk : Block) (h : (mYr b0).blocks b = some blk) :
    (b = 0 ∧ blk = bYr b0) ∨ (b = 1 ∧ blk = bMainY) := by
  by_cases h0 : b = 0
  · subst h0; exact .inl ⟨rfl, (Option.some.inj h).symm⟩
  · by_cases h1 : b = 1
    · subst h1; exact .inr ⟨rfl, (Option.some.inj h).symm⟩
    · simp [mYr, h0, h1] at h

theorem unitsY_wf : (Main.srcOf unitsY).WF := Driver.CLinkCheck.wfCheck_sound (by decide +kernel)

theorem addr_main_y : Target.Open.addrNat (Target.ImageTests.yL 4 0) "main" = some 0x401000 := by
  decide +kernel

theorem mYr_init (b0 : BitVec 8) : InitMem (Main.srcOf unitsY) (mYr b0) := by
  have hfd : (Main.srcOf unitsY).funDefs ⟨none, "main"⟩ =
      [(0, mainFd { params := #[], locals := #[], body := .ret (some yRead) },
        { params := #[], locals := #[], body := .ret (some yRead) })] := rfl
  have hod : (Main.srcOf unitsY).objDecls ⟨none, "y"⟩ = [(0, gv "y" .external .declaration)] := rfl
  have hdf : (Main.srcOf unitsY).objDefs ⟨none, "y"⟩ = [] := rfl
  have hst : (Main.srcOf unitsY).strs = [] := rfl
  refine ⟨by rw [syms_Y, hst]; exact Nat.le_refl 2, rfl, fun b s h => ?_, fun i x h => by simp [hst] at h,
    fun b h₁ h₂ => ?_, fun b h => ?_, fun b blk hb ho _ => ?_,
    fun b blk hb => ?_, fun b blk hb => ?_, fun b blk hb => ?_, fun _ => rfl, rfl, rfl, fun _ => rfl,
    ⟨fun b => if b = 0 then 0x403100 else 0x401000, ?_, ?_, by simp [mYr]⟩⟩
  · rw [syms_Y] at h
    match b, h with
    | 0, h =>
      cases h
      refine ⟨bYr b0, rfl, .objEnv (by rw [hod]; exact List.mem_singleton_self _) hdf ?_ ?_ rfl ?_ rfl rfl
        (by show 0 < 4; decide), rfl, rfl, rfl⟩
      · intro d hd n hn; rw [hod, List.mem_singleton] at hd; subst hd; cases hn; rfl
      · intro d hd e n he; rw [hod, List.mem_singleton] at hd; subst hd; cases he
      · intro d hd; rw [hod, List.mem_singleton] at hd; subst hd; exact Nat.dvd_refl _
    | 1, h => cases h; exact ⟨bMainY, rfl, .fnUnit hfd rfl rfl rfl rfl, rfl, rfl, rfl⟩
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
    · exact ⟨fun _ => .sym (s := ⟨none, "y"⟩) (by rw [syms_Y]; rfl) rfl, fun _ => rfl⟩
    · exact ⟨fun _ => .sym (s := ⟨none, "main"⟩) (by rw [syms_Y]; rfl) rfl, fun _ => rfl⟩
  · rcases mYr_cases b0 b blk hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  · rcases mYr_cases b0 b blk hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  · intro b blk hb
    rcases mYr_cases b0 b blk hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨by show 0x403100 % 4 = 0; decide, by show 0 < 0x403100; decide,
        by show 0x403100 + 4 ≤ 2 ^ 47; decide, fun a ha => by cases ha; rfl⟩
    · exact ⟨by show 0x401000 % 1 = 0; decide, by show 0 < 0x401000; decide,
        by show 0x401000 + 1 ≤ 2 ^ 47; decide, fun a ha => by cases ha; rfl⟩
  · intro b b' blk blk' hne hb hb' _ _
    rcases mYr_cases b0 b blk hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases mYr_cases b0 b' blk' hb' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact absurd rfl hne
    · right; decide
    · left; decide
    · exact absurd rfl hne

theorem mYr_startupOK (b0 : BitVec 8) : StartupOK (Main.srcOf unitsY) (mYr b0) := by
  have hy : (Main.srcOf unitsY).objDefs ⟨none, "y"⟩ = [] := rfl
  have hm : (Main.srcOf unitsY).objDefs ⟨none, "main"⟩ = [] := rfl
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
    Main.ImageMem unitsY (Target.ImageTests.yL 4 0) s₀ (mYr b0) := by
  refine ⟨by rw [syms_Y]; rfl, fun b s blk a hs hb' ha => ?_,
    fun i x _ _ hx _ _ => by simp [show (Main.srcOf unitsY).strs = [] from rfl] at hx,
    fun b s blk hs hb' ho _ i hi => ?_⟩
  · rw [syms_Y] at hs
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
control with `mYr 5` is an initial state of the statements
(`ImageStart`); with the loaded byte at `0x403100` changed to `6`, the
same state is not. -/
theorem foreign_start_witness (s₀ s₀' : MachineState)
    (hb : Target.X64.byte s₀.data.dmem 0x403100 = some 5 ∧ Target.X64.byte s₀.data.dmem 0x403101 = some 0 ∧
      Target.X64.byte s₀.data.dmem 0x403102 = some 0 ∧ Target.X64.byte s₀.data.dmem 0x403103 = some 0)
    (hb' : Target.X64.byte s₀'.data.dmem 0x403100 = some 6) :
    Main.ImageStart unitsY (Target.ImageTests.yL 4 0) s₀ (.wait [] (mYr 5), []) ∧
      ¬ Main.ImageStart unitsY (Target.ImageTests.yL 4 0) s₀' (.wait [] (mYr 5), []) := by
  refine ⟨⟨unitsY_wf, rfl, mYr 5, mYr_init 5, mYr_image 5 s₀ hb, .inl ⟨mYr_startupOK 5, rfl⟩⟩, ?_⟩
  rintro ⟨_, _, m, _, hm, hc⟩
  have hm5 : m = mYr 5 := by
    rcases hc with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h; rfl
  subst hm5
  obtain ⟨l, a, w, hl, ha, hw, hc⟩ := hm.2.2.2 0 ⟨none, "y"⟩ (bYr 5) (by rw [syms_Y]; rfl) rfl rfl rfl 0 (by decide)
  cases hl
  rw [addr_y] at ha; cases ha
  rw [hb'] at hw; cases hw
  simp [bYr, bY] at hc

/-! ### String literals in the image's placement (`pins`, the strings slice)

Two units tagged `u` and `v`, each `static const char *p = "..";`, whose
literals have the same symbol `.str.0` (`SemTestsStrings.L2`), against a
synthetic link placing `u.p`, `v.p`, `u..str.0` and `v..str.0` (the
labels `Open.localLabel` gives the literals, as for internal symbols):
the symbols' blocks 0 and 1 are pinned at their labels, and the
literals' blocks 2 and 3, after them, each at its own unit's label. -/

def unitsStr : List (Compile.Opts × CFrontend.Ast.Program) :=
  [({ unitTag := "u" }, SemTestsStrings.unitS .internal),
    ({ unitTag := "v" }, { (SemTestsStrings.unitS .internal) with strings := #[SemTestsStrings.sYo] })]

def strL : Target.Link.Linked :=
  { pieces := [Target.Link.Piece.mk false .rodata 0x402000 [⟨.label "u.p", 0⟩, ⟨.byteArray ⟨#[0, 0, 0, 0, 0, 0, 0, 0]⟩, 8⟩, ⟨.label "v.p", 0⟩, ⟨.byteArray ⟨#[0, 0, 0, 0, 0, 0, 0, 0]⟩, 8⟩,
        ⟨.label "u..str.0", 0⟩, ⟨.byteArray ⟨#[104, 105, 0]⟩, 3⟩,
        ⟨.label "v..str.0", 0⟩, ⟨.byteArray ⟨#[121, 111, 0]⟩, 3⟩]],
    externs := [], exported := [], envRet := "" }

theorem str_pins :
    (Main.pins unitsStr strL).map (fun c => (c.p, c.q, c.eq)) =
      [(.blk 0 0, .addr 0x402000, true), (.blk 1 0, .addr 0x402008, true),
        (.blk 2 0, .addr 0x402010, true), (.blk 3 0, .addr 0x402013, true)] := by
  decide

/-- A memory whose only block is `u`'s literal (block 2), revealed at `a`. -/
def mStrAt (a : Nat) : Mem :=
  { blocks := fun b => if b = 2 then some { SemTestsStrings.bS with addr := some a } else none, next := 4, clock := 1 }

theorem srcOf_unitsStr_syms : (Main.srcOf unitsStr).syms.length = 2 := by decide

theorem srcOf_unitsStr_strs : (Main.srcOf unitsStr).strs = [(0, SemTestsStrings.sHi), (1, SemTestsStrings.sYo)] :=
  rfl

/-- **`ImageMem`'s clause on revealed literals**: `u`'s literal revealed
at its own unit's label `u..str.0` (`0x402010`) satisfies it; revealed at
`v..str.0` (`0x402013`, the other unit's `.str.0`), it matches no image
`strL` loads, whatever the loaded state. -/
theorem str_image_mem (s₀ : MachineState) :
    (∀ i x blk a, (Main.srcOf unitsStr).strs[i]? = some x →
      (mStrAt 0x402010).blocks ((Main.srcOf unitsStr).syms.length + i) = some blk → blk.addr = some a →
      ∃ l, Main.imageLabel unitsStr ⟨some x.1, x.2.symbol⟩ = some l ∧ Target.Open.addrNat strL l = some a) ∧
    ¬ Main.ImageMem unitsStr strL s₀ (mStrAt 0x402013) := by
  refine ⟨fun i x blk a hx hb ha => ?_, fun h => ?_⟩
  · rw [srcOf_unitsStr_strs] at hx; rw [srcOf_unitsStr_syms] at hb
    match i, hx with
    | 0, hx =>
      cases hx; cases hb; cases ha
      exact ⟨"u..str.0", rfl, by decide⟩
    | 1, hx => cases hb
  · obtain ⟨l, hl, ha⟩ := h.2.2.1 0 (0, SemTestsStrings.sHi) _ 0x402013 (by rw [srcOf_unitsStr_strs]; rfl)
      (by rw [srcOf_unitsStr_syms]; rfl) rfl
    cases hl
    exact absurd ha (by decide)

end ImageStartTests
