/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.C.SemTests
import VerifiedCC.Target.LinkTests
import VerifiedCCSpec.Target.X64.Open

/-!
# A foreign function's own global is private to the environment (PR 21's sixth review)

A GCC unit's `int count; int next(void) { return ++count; }`, linked with
a unit of ours that calls `next` and declares no `count`: the real call
changes `count`'s bytes. The source semantics has no block for `count`
(no unit declares and uses it, `Main.ImageMem`), so the change cannot be a listed
operation: a listed write there is the environment's contract violation
(`listed_envBad`). Since the sixth review it is an unlisted change of a
byte private to the environment (`Open.Private`: of the foreign
objects, `Open.image` makes visible only the extents of those the
interface selects, `Iface.declares`: objects some unit declares and some
unit uses, a use being one the frontend's elaborated program keeps,
`C.usedSyms`; our units' own pieces are visible as well), so the
real execution is a target behaviour with no operation in its trace
(`next_writes_count`), and the source's return with no operation is not
a violation (`unlisted_not_envBad`). Before, every object symbol was
visible, so the target environment could not change `count` unlisted.

* `c_links`: the fixture links; `count_private`: `count`'s bytes are
  private; `count_declared_visible`: with an interface entry for `count`
  in `F.objs` (`cFdecl`, built directly: what a unit's declaration and
  use of `count` would give, while a declaration with no use in any unit
  gives none, `C.usedSyms`), its first byte is not private;
  `count_footprint`: they are still in the
  loaded image's footprint (`Open.footprint`; geometry only: that the
  environment does not allocate over them comes from the statements'
  premise that `E.imageArea` covers the footprint, under which the source
  makes such an allocation a bad operation, `C.Mem.EnvBadOps.allocBad`);
* `next_writes_count`: a one-byte permission witness: the return of
  `next` with no listed operation, with `count`'s first byte changed (to
  its value plus one, with no carry into the next byte; `nextRet`), is a
  step of the open target semantics;
* `listed_envBad`, `unlisted_not_envBad`: the source side.
-/

namespace VerifiedCC.Target.ForeignPrivateTests

open VerifiedCC.Target.X64 (byte Saved)
open VerifiedCC.Target.Link

/-! ### The fixture -/

def callNextI : Instr := .regular .W64 .W64 (.call (.rel (.sub (.label "next") .after_current_instruction)) false) false

/-- Our unit: `main: call next; ret`. -/
def unitM : Component where
  relro := []
  foreign := false
  pieces := [
    { foreign := false, kind := .text, base := 0x401000,
      dirs := [⟨.label "main", 0⟩, ⟨.instr callNextI, 5⟩, ⟨.instr LinkTests.retI, 1⟩] }]
  defs := [{ name := "main", size := 6 }]

/-- The GCC object: `next` in its `.text`, its own `count` in its `.data`. -/
def libN : Component where
  relro := []
  foreign := true
  pieces := [opaquePiece .text 0x401010 16 [("next", 0), (LinkTests.envRetL, 8)],
    opaquePiece .data 0x403000 4 [("count", 0)]]
  defs := [{ name := "next", size := 8, arity := some 0 }, { name := LinkTests.envRetL },
    { name := "count", func := false, size := 4 }]

def cL : Linked := match link [unitM, libN] LinkTests.envRetL with
  | .ok L => L
  | .error _ => { relro := [], pieces := [], externs := [], exported := [], envRet := "", profile := .exe }

theorem c_links : (match link [unitM, libN] LinkTests.envRetL with | .ok _ => true | .error _ => false) = true := by
  decide +kernel

/-- The interface of our unit: it calls `next`; it declares no object. -/
def cF : Open.Iface := { extNames := ["next"], objs := [], objAligns := [], vols := [] }

/-- The same, had our unit declared `count` without defining it (a declaration, not the file-scope tentative definition `int count;`) and used it. -/
def cFdecl : Open.Iface := { cF with objs := [("count", 4, 4)] }

abbrev cI : Open.Image := Open.image cL LinkTests.st cF

/-! ### The target side -/

/-- **`count`'s bytes are private to the environment.** -/
theorem count_private : ∀ k, k < 4 → Open.Private cI [] (0x403000 + k) := by
  unfold Open.Private Open.InRanges; decide +kernel

/-- With an interface entry for `count` (`cFdecl`, as a unit's declaration
and use of it would give), the first byte of `count` is visible, not
private. -/
theorem count_declared_visible : ¬ Open.Private (Open.image cL LinkTests.st cFdecl) [] 0x403000 := by
  unfold Open.Private Open.InRanges; decide +kernel

/-- `count` is still in the loaded image's footprint (`Open.footprint`).
Geometry only: that the environment does not allocate over it is not
proved here, but comes from the statements' premise that `E.imageArea`
covers the footprint, under which the source makes such an allocation a
bad operation (`C.Mem.EnvBadOps.allocBad`). -/
theorem count_footprint : ∀ k, k < 4 → Open.footprint cL LinkTests.st cF (0x403000 + k) := by
  unfold Open.footprint Open.InRanges; decide +kernel

/-- ... in a shared object's footprint too: a symbol's kept extent counts
for either profile (`Link.Linked.profile`). -/
theorem count_footprint_lib :
    ∀ k, k < 4 → Open.footprint { cL with profile := .lib } LinkTests.st cF (0x403000 + k) := by
  unfold Open.footprint Open.InRanges; decide +kernel

/-- The machine data at the return of `next`: `count`'s first byte
`v + 1` (only that byte changes: no carry into the next one, so this is
not a model of `++count` on all four bytes), `rsp` above the return
slot. -/
def nextRet (s : MachineState) (v : BitVec 8) : MachineData :=
  { s.data with
    dmem := s.data.dmem.insert (BitVec.ofNat 64 0x403000) (UInt8.ofBitVec (v + 1))
    regs := { s.data.regs with rsp := s.data.regs.rsp + 8 }
    df := false }

/-- **The return of `next`, after changing the first byte of its own
`count` from `v` to `v + 1` (`nextRet`; a one-byte permission witness,
not a model of the full increment), with no listed operation, is a step
of the open target semantics.** -/
theorem next_writes_count (s : MachineState) (ra : BitVec 64) (dest : Open.Dest) (ctl : List Open.Ctl) (v : BitVec 8)
    (hv : byte s.data.dmem 0x403000 = some v) :
    Open.Step cI (.wait s (.ext (Saved.of s.data.regs) ra dest :: ctl) [])
      (some (.extRet (nextRet s v) []))
      (.run ⟨nextRet s v, Int64.ofBitVec ra⟩ ctl []) := by
  have hp := count_private 0 (by decide)
  refine Open.Step.extRet (d' := nextRet s v)
    ⟨_, _, fun a => ⟨fun _ => ?_, fun _ hnp => ?_⟩, .nil, fun _ => ⟨fun _ => rfl, fun _ _ => rfl⟩⟩ rfl
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl
  · show (byte (s.data.dmem.insert (BitVec.ofNat 64 0x403000) (UInt8.ofBitVec (v + 1))) a).isSome = _
    by_cases ha : a = 0x403000
    · subst ha; rw [LinkTests.byte_ins _ (a := 0x403000) (by decide), if_pos rfl, hv]; rfl
    · rw [LinkTests.byte_ins _ (a := 0x403000) (by decide), if_neg ha]
  · show byte (s.data.dmem.insert (BitVec.ofNat 64 0x403000) (UInt8.ofBitVec (v + 1))) a = _
    by_cases ha : a = 0x403000
    · subst ha; exact absurd hp hnp
    · rw [LinkTests.byte_ins _ (a := 0x403000) (by decide), if_neg ha]

/-! ### The source side -/

open VerifiedCC.C VerifiedCC.C.SemTests

/-- The pending call of `int next(void)`. -/
def nextFrame : Frame := .pending "next" [] [] intTy (.hole []) .discard .stop SemTests.actA

/-- Listing the write of `count` is the environment's contract violation:
the source has no object there. -/
theorem listed_envBad : C.Step L2 EnvSpec.any [.extCall "next" [] 0] (.wait [nextFrame] Mem.empty)
    (some (.extRet (some (.mk 32 1)) [.write 0x403000 1])) .envWrong :=
  .envBad ⟨rfl, .inl (.writeBad fun b blk base h => by simp [Mem.SharedAt, Mem.empty] at h)⟩

/-- **The return with no listed operation is no violation**: it steps on,
and no step on it is `envWrong`. -/
theorem unlisted_not_envBad :
    (∃ s', C.Step L2 EnvSpec.any [.extCall "next" [] 0] (.wait [nextFrame] Mem.empty)
      (some (.extRet (some (.mk 32 1)) [])) s') ∧
    ∀ s', C.Step L2 EnvSpec.any [.extCall "next" [] 0] (.wait [nextFrame] Mem.empty)
      (some (.extRet (some (.mk 32 1)) [])) s' → s' ≠ .envWrong := by
  have hof : OfAbiRet L2 (L2.comps 0) (L2.enums 0) Mem.empty (.int .int) (some (.mk 32 1)) Mem.empty (.int 1) :=
    .val (OfAbi.int (n := 4) (v := 1) (by decide) rfl rfl)
  refine ⟨⟨_, .extRet (by trivial) .nil hof .here (by simp [RetBreach, activeCalls, ActiveCall.next])⟩, fun s' h => ?_⟩
  cases h with
  | extRet => nofun
  | extRetNoreturnUB _ _ _ hd => exact absurd hd (by decide +kernel)
  | envPlaceUB => nofun
  | envBad hv =>
    rcases hv with ⟨-, hb | ⟨m₁, hm, hv⟩⟩
    · cases hb
    · cases hm
      rcases hv with hn | hn | ⟨f, args, hist, rt, e, c, k, a, stk', hs, hn⟩ | hr
      · exact absurd rfl (hn _ _ _ _ _ _ _ _ _)
      · exact absurd trivial hn
      · cases hs; exact absurd ⟨_, _, hof⟩ hn
      · simp [RetBreach, activeCalls, ActiveCall.next] at hr
  | asmBad hv => simp [AsmViolation] at hv

end VerifiedCC.Target.ForeignPrivateTests
