/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Bridge.FlatTests
import VerifiedCC.Bridge.Inv

/-!
# Tests of the flat-layout profile (docs/design/AARCH64.md, R6-ii)

The memory bridge reads its target facts from the layout's profile
(`Bridge.FlatProfile`, `FlatLayout.prof`; R6-i). These flat-only tests
check that each field is read, under profiles other than x86-64's, with
x86-64's profile as the negative control:

* **a high layout** (`aP`: a 48-bit address bound, no return slot, and
  a call in that needs no bytes above `stackLo` for a return address):
  the environment calls `k`, which
  binds its parameter and loads it back from a slot above `2 ^ 47`
  (`high_param_roundtrip`), and the layout is well formed
  (`high_wf`), which it is not under x86-64's profile (`high_x86_not_wf`:
  `WF.top`, with an x86-64 frame, so that only the bound differs); the
  flat call step does not ask `WF`, so the access alone
  would not show `WF.top` changed;
* **the environment's private bytes** above `2 ^ 47`: a byte outside the
  stack, the symbols and the allocations is private under `aP`
  (`high_private`) and not under x86-64's profile
  (`high_x86_not_private`);
* **a high symbol**: `k`, referenced by its unit (`unitKr`), placed
  above `2 ^ 47`, outside the stack and its exclusion, is well placed
  (`WF.sym`) under `aP` (`highSym_wf`) and not under x86-64's
  (`highSym_x86_not_wf`), which accepts it below `2 ^ 47`
  (`lowSym_x86_wf`), with a low stack, so that the symbol bound is what
  is tested;
* **no return slot**: `k`'s slot lies directly against the frame base
  (`frameZ`, the slot at `[B - 4, B)`), a well-formed frame under `aP`
  (`frameZ_wf`) and not under x86-64's (`frameZ_x86_not_wf`), bound and
  accessed by `high_param_roundtrip`;
* **the exclusion below the stack**: under `exP` (x86-64's profile with a
  64-byte exclusion) and x86-64's 16 bytes, the verdicts of
  `Cfg.Owned`, `FlatLayout.Private`, `OutStack`, `WF.stackLo` and
  `WF.sym` are stated on each side of each profile's boundary
  (`excl_owned`, `excl_private`, `excl_outStack`, `excl_stackLo`,
  `excl_sym`), and differ between the profiles between the two
  boundaries, so a literal `16` left in any of them is caught;
* **a call in at `stackLo`** (section 2.2): under `aP`, whose `envSlot`
  is 0, the environment may call in with `sp = stackLo`; the call in is
  the event, and the frame does not fit, so the outcome is frame
  exhaustion (`callIn_at_stackLo_faults`); its neighbour, entering with
  room for the frame, returns (`callIn_above_stackLo_returns`); under
  x86-64's profile `sp = stackLo` is no stack pointer to call in with
  (`callIn_at_stackLo_x86_not_envSP`).
-/

namespace VerifiedCC.Bridge.ProfileTests

open VerifiedCC.IR VerifiedCC.IR.Cfg VerifiedCC.Bridge VerifiedCC.Bridge.Flat VerifiedCC.Sem
open VerifiedCC.Bridge.FlatTests

/-! ### Profiles and layouts -/

/-- A 48-bit profile with no return slot, whose call in needs no bytes
above `stackLo` for a return address (`envSlot = 0`): AArch64-like, a
test fixture; S3 states AArch64's own values. -/
def aP : FlatProfile where
  privBound := 2 ^ 48
  addrBound := 2 ^ 48
  excl := 16
  envSlot := 0
  retSlot := 0
  flt := .x86_64

/-- x86-64's profile with a 64-byte exclusion below the stack. -/
def exP : FlatProfile := { FlatProfile.x86_64 with excl := 64 }

theorem aP_wf : aP.WF := ⟨by decide, by decide, IR.FltOps.x86_64_ok⟩

theorem exP_wf : exP.WF := ⟨by decide, by decide, IR.FltOps.x86_64_ok⟩

/-- A 16-byte frame whose slot 0 is at offset 4: `[B - 4, B)`, directly
against the frame base. -/
def frameZ : FrameLayout := { size := 16, outArea := 0, slotOff := fun s => if s = 0 then some 4 else none }

def kSym : C.Sym := ⟨none, "k"⟩

/-- `k` (`FlatTests.kFun`: `float k(float x) { return x; }`) at `ka`,
with frame `fr`, the stack `[lo, top)`, under the profile `P`. -/
def kLay (ka lo top : Nat) (fr : FrameLayout) (P : FlatProfile) : FlatLayout where
  symAddr s := if s = kSym then some ka else none
  frame s := if s = kSym then some fr else none
  stackLo := lo
  top := top
  vols := []
  prof := P

theorem symsOf_unitK : symsOf [unitK] = [(kSym, 1)] := by decide

theorem funcsOf_unitK : funcsOf [unitK] = [(0, kFun)] := rfl

theorem kFun_headerSize (P : FlatProfile) : kFun.headerSize P = P.retSlot := by
  simp [Func.headerSize, kFun, kBlock, Inst.isDyn]

/-- `k`'s frame `frameZ` is well formed under a profile with no return slot. -/
theorem frameZ_wf_of {P : FlatProfile} (h : P.retSlot = 0) : frameZ.WF P kFun where
  size16 := by decide
  slot d hd := by
    simp only [kFun, List.mem_singleton] at hd; subst hd
    exact ⟨4, rfl, by rw [kFun_headerSize, h]; decide, by decide, by decide, by decide, by decide⟩
  disjoint d hd d' hd' hne := by
    simp only [kFun, List.mem_singleton] at hd hd'; subst hd hd'; exact absurd rfl hne
  outSize := .inl rfl
  outCalls h := absurd h (by decide)
  outHeader := by show 0 + kFun.headerSize P ≤ 16; rw [kFun_headerSize, h]; decide
  outSlots d hd o ho := by
    simp only [kFun, List.mem_singleton] at hd; subst hd; cases ho; decide
  va h := absurd h (by decide)

theorem frameZ_wf : frameZ.WF aP kFun := frameZ_wf_of rfl

/-- **No return slot is no x86-64 frame**: under x86-64's profile the
slot at `[B - 4, B)` would overlap the return address. -/
theorem frameZ_x86_not_wf : ¬ frameZ.WF .x86_64 kFun := fun h => by
  obtain ⟨o, ho, h1, -⟩ := h.slot slot0 (by simp [kFun])
  cases ho; rw [kFun_headerSize] at h1; exact absurd h1 (by decide)

/-- `unitK` with `k` referenced (`Cfg.Unit.syms`), so that `WF.symAddr`
asks for its address. -/
def unitKr : Cfg.Unit := { unitK with syms := [kFun.name] }

theorem symsOf_unitKr : symsOf [unitKr] = [(kSym, 1)] := by decide

theorem funcsOf_unitKr : funcsOf [unitKr] = [(0, kFun)] := rfl

theorem kSym_mem_syms : kSym ∈ IR.Cfg.syms [unitKr] := by decide

/-- `kLay` is well formed for a unit defining only `k` when its numbers are. -/
theorem kLay_wf_of {g : Cfg.Unit} (hf : funcsOf [g] = [(0, kFun)]) (hs : symsOf [g] = [(kSym, 1)])
    (hgl : g.globals = []) {ka lo top : Nat} {fr : FrameLayout} {P : FlatProfile} (hP : P.WF)
    (hfr : fr.WF P kFun)
    (h1 : P.excl ≤ lo ∧ lo % 16 = 0) (h2 : lo ≤ top ∧ top % 16 = 0 ∧ top ≤ P.addrBound)
    (h3 : 0 < ka ∧ ka + 1 ≤ P.addrBound ∧ (ka + 1 + P.excl ≤ lo ∨ top ≤ ka)) :
    (kLay ka lo top fr P).WF [g] where
  stackLo := h1
  top := h2
  frame u f h := by
    rw [hf, List.mem_singleton] at h; cases h
    exact ⟨fr, rfl, hfr⟩
  globalAlign u g' x hg hx := by
    rcases u with _ | u <;> simp at hg; subst hg; simp [hgl] at hx
  symAddr s n h _ := by
    rw [hs, List.mem_singleton] at h; cases h; rfl
  sym s n a h ha := by
    rw [hs, List.mem_singleton] at h; cases h
    simp only [kLay, ite_true, Option.some.injEq] at ha; subst ha; exact h3
  oneSize s n n' h h' := by
    rw [hs, List.mem_singleton] at h h'; cases h; cases h'; rfl
  disjoint s n s' n' a a' h h' hne := by
    rw [hs, List.mem_singleton] at h h'; cases h; cases h'; exact absurd rfl hne
  vols x h := by simp [FlatLayout.volB, kLay] at h
  prof := hP

/-- `kLay` is well formed for `[unitK]` when its numbers are. -/
theorem kLay_wf {ka lo top : Nat} {fr : FrameLayout} {P : FlatProfile} (hP : P.WF) (hfr : fr.WF P kFun)
    (h1 : P.excl ≤ lo ∧ lo % 16 = 0) (h2 : lo ≤ top ∧ top % 16 = 0 ∧ top ≤ P.addrBound)
    (h3 : 0 < ka ∧ ka + 1 ≤ P.addrBound ∧ (ka + 1 + P.excl ≤ lo ∨ top ≤ ka)) :
    (kLay ka lo top fr P).WF [unitK] :=
  kLay_wf_of funcsOf_unitK symsOf_unitK rfl hP hfr h1 h2 h3

/-- The same for `[unitKr]`. -/
theorem kLay_wfr {ka lo top : Nat} {fr : FrameLayout} {P : FlatProfile} (hP : P.WF) (hfr : fr.WF P kFun)
    (h1 : P.excl ≤ lo ∧ lo % 16 = 0) (h2 : lo ≤ top ∧ top % 16 = 0 ∧ top ≤ P.addrBound)
    (h3 : 0 < ka ∧ ka + 1 ≤ P.addrBound ∧ (ka + 1 + P.excl ≤ lo ∨ top ≤ ka)) :
    (kLay ka lo top fr P).WF [unitKr] :=
  kLay_wf_of funcsOf_unitKr symsOf_unitKr rfl hP hfr h1 h2 h3

/-- `frame32` is a well-formed frame for `k` under a profile with
x86-64's 8-byte return slot (its slot at `[B - 12, B - 8)`, below the
return slot). -/
theorem frame32_wf_of {P : FlatProfile} (h : P.retSlot = 8) : frame32.WF P kFun where
  size16 := by decide
  slot d hd := by
    simp only [kFun, List.mem_singleton] at hd; subst hd
    exact ⟨12, rfl, by rw [kFun_headerSize, h]; decide, by decide, by decide, by decide, by decide⟩
  disjoint d hd d' hd' hne := by
    simp only [kFun, List.mem_singleton] at hd hd'; subst hd hd'; exact absurd rfl hne
  outSize := .inl rfl
  outCalls h := absurd h (by decide)
  outHeader := by show 0 + kFun.headerSize P ≤ 32; rw [kFun_headerSize, h]; decide
  outSlots d hd o ho := by
    simp only [kFun, List.mem_singleton] at hd; subst hd; cases ho; decide
  va h := absurd h (by decide)

theorem frame32_wf : frame32.WF .x86_64 kFun := frame32_wf_of rfl

/-! ### A high layout -/

/-- The stack's top at `2 ^ 48`, 64 KiB of stack, `k` at `0x1000` with
the frame `frameZ`, under `aP`. -/
def hiLo : Nat := 2 ^ 48 - 0x10000

def FLH : FlatLayout := kLay 0x1000 hiLo (2 ^ 48) frameZ aP

/-- The same stack and symbol under x86-64's profile, with x86-64's
frame `frame32` (`frameZ` has no room for its return slot). -/
def FLHx : FlatLayout := kLay 0x1000 hiLo (2 ^ 48) frame32 .x86_64

/-- The high stack is mapped (all zero); nothing else is. -/
def mH : FMem := fun a => if hiLo ≤ a ∧ a < 2 ^ 48 then some 0 else none

theorem high_wf : FLH.WF [unitK] :=
  kLay_wf aP_wf frameZ_wf (by decide) (by decide) (by decide)

/-- **The x86-64 profile refuses the high stack** (`WF.top`: the top is
above its `addrBound`, `C.Mem.addrBound = 2 ^ 47`); its frame, symbol
and stack bottom are well placed (`FLHx_frame_wf`, `FLHx_sym`), so the
refusal is the bound's. -/
theorem high_x86_not_wf : ¬ FLHx.WF [unitK] := fun h => absurd h.top.2.2 (by decide)

theorem FLHx_frame_wf : frame32.WF FLHx.prof kFun := frame32_wf

theorem FLHx_sym : 0 < 0x1000 ∧ 0x1000 + 1 ≤ FLHx.prof.addrBound ∧
    (0x1000 + 1 + FLHx.prof.excl ≤ FLHx.stackLo ∨ FLHx.top ≤ 0x1000) ∧
    FLHx.prof.excl ≤ FLHx.stackLo ∧ FLHx.stackLo % 16 = 0 := by decide

/-- **A parameter bound and a local accessed above `2 ^ 47`**, against
the frame base, under `aP`: the environment calls `k` at the stack's top
`2 ^ 48`; `k` binds its argument to its slot `[2 ^ 48 - 4, 2 ^ 48)`,
loads it back and returns it. -/
theorem high_param_roundtrip : ∃ m, Star (flatLTS [unitK] FLH) (flatInit FLH mH)
    [.callIn 0x1000 [.sse 32 sNaN32] [] hiLo (2 ^ 48), .retOut (some (.sse 32 sNaN32)) m]
    (.wait [] m (2 ^ 48) []) := by
  apply Exists.intro
  refine Star.event (.callIn (sp' := 2 ^ 48) notInternal_nil rfl rfl
    ⟨mH, mH, scribble_refl _ _ _, .nil, scribble_refl _ _ _⟩
    rfl ⟨by decide, by decide, by decide⟩ rfl (by decide) rfl rfl) ?_
  refine Star.silent (.instr rfl) ?_
  exact Star.event (.retOut (r := some ⟨.flt .f32, sNaN32⟩) notInternal_nil rfl rfl (frameMem_refl _ _ _)
    (fun _ _ _ => rfl)) (.refl _)

/-! ### The environment's private bytes above `2 ^ 47` -/

/-- A byte at or above x86-64's `privBound` (`2 ^ 47`), below the high
stack's exclusion. -/
def hiPriv : Nat := 2 ^ 47 + 0x5000

theorem high_private : FLH.Private (symsOf [unitK]) [] hiPriv := by
  refine ⟨by decide, by decide, ?_, by simp [InRanges]⟩
  rintro ⟨s, n, b, hs, hb, h1, h2⟩
  rw [symsOf_unitK, List.mem_singleton] at hs; cases hs
  simp only [FLH, kLay, ite_true, Option.some.injEq] at hb; subst hb
  exact absurd h2 (by decide)

/-- **Not private under x86-64's profile**: the byte is at or above its
`privBound`. -/
theorem high_x86_not_private : ¬ FLHx.Private (symsOf [unitK]) [] hiPriv := fun h => absurd h.1 (by decide)

/-! ### A high symbol -/

/-- `k` placed at `2 ^ 47 + 0x1000`, with the low stack `[0x10000,
0x20000)` and frame `frameZ`: only the symbol is above `2 ^ 47`. -/
def hiK : Nat := 2 ^ 47 + 0x1000

theorem highSym_wf : (kLay hiK 0x10000 0x20000 frameZ aP).WF [unitKr] :=
  kLay_wfr aP_wf frameZ_wf (by decide) (by decide) (by decide)

/-- **The x86-64 profile refuses the high symbol** (`WF.sym`), with
x86-64's own frame `FlatTests.frame32`. -/
theorem highSym_x86_not_wf : ¬ (kLay hiK 0x10000 0x20000 frame32 .x86_64).WF [unitKr] := fun h =>
  absurd (h.sym kSym 1 hiK (by rw [symsOf_unitKr]; exact List.mem_singleton_self _) rfl).2.1 (by decide)

/-- The control for `highSym_x86_not_wf`: the same profile, frame and
stack, with `k` placed below `2 ^ 47`, is accepted, so the refusal is
the symbol bound's. -/
theorem lowSym_x86_wf : (kLay 0x1000 0x10000 0x20000 frame32 .x86_64).WF [unitKr] :=
  kLay_wfr FlatProfile.x86_64_wf frame32_wf (by decide) (by decide) (by decide)

/-! ### The exclusion below the stack -/

/-- The stack `[0x10000, 0x20000)`, no symbols, under the profile `P`. -/
def exLay (P : FlatProfile) : FlatLayout :=
  { symAddr := fun _ => none, frame := fun _ => none, stackLo := 0x10000, top := 0x20000, vols := [], prof := P }

/-- **`Cfg.Owned` reads the exclusion**: `stackLo - 64` and `stackLo - 17`
are owned under the 64-byte exclusion and not under x86-64's 16 bytes;
`stackLo - 16` is owned under both, `stackLo - 65` under neither. -/
theorem excl_owned :
    Owned [] (exLay exP) (0x10000 - 64) ∧ ¬ Owned [] (exLay .x86_64) (0x10000 - 64) ∧
    Owned [] (exLay exP) (0x10000 - 17) ∧ ¬ Owned [] (exLay .x86_64) (0x10000 - 17) ∧
    Owned [] (exLay .x86_64) (0x10000 - 16) ∧ Owned [] (exLay exP) (0x10000 - 16) ∧
    ¬ Owned [] (exLay exP) (0x10000 - 65) ∧ ¬ Owned [] (exLay .x86_64) (0x10000 - 65) := by
  simp [Owned, exLay, exP, funcsOf]

/-- **`FlatLayout.Private` reads the exclusion**, at the same addresses
with the verdicts the other way round: `stackLo - 64` and `stackLo - 17`
are private under x86-64's profile only, `stackLo - 65` under both and
`stackLo - 16` under neither. -/
theorem excl_private :
    ¬ (exLay exP).Private [] [] (0x10000 - 64) ∧ (exLay .x86_64).Private [] [] (0x10000 - 64) ∧
    ¬ (exLay exP).Private [] [] (0x10000 - 17) ∧ (exLay .x86_64).Private [] [] (0x10000 - 17) ∧
    (exLay exP).Private [] [] (0x10000 - 65) ∧ (exLay .x86_64).Private [] [] (0x10000 - 65) ∧
    ¬ (exLay exP).Private [] [] (0x10000 - 16) ∧ ¬ (exLay .x86_64).Private [] [] (0x10000 - 16) := by
  simp [FlatLayout.Private, exLay, exP, InRanges]

/-- **`OutStack` reads the exclusion** (exclusive ends): a 4-byte range
ending at `stackLo - 64` is outside the stack and its exclusion under
both profiles; one ending at `stackLo - 63`, or at `stackLo - 16`, only
under x86-64's; one ending at `stackLo - 15` under neither. -/
theorem excl_outStack :
    OutStack (exLay exP) (0x10000 - 68) 4 ∧ OutStack (exLay .x86_64) (0x10000 - 68) 4 ∧
    ¬ OutStack (exLay exP) (0x10000 - 67) 4 ∧ OutStack (exLay .x86_64) (0x10000 - 67) 4 ∧
    ¬ OutStack (exLay exP) (0x10000 - 20) 4 ∧ OutStack (exLay .x86_64) (0x10000 - 20) 4 ∧
    ¬ OutStack (exLay exP) (0x10000 - 19) 4 ∧ ¬ OutStack (exLay .x86_64) (0x10000 - 19) 4 := by
  simp [OutStack, exLay, exP]

/-- **`WF.stackLo` reads the exclusion**: the lowest aligned stack bottom
is `0x40` under the 64-byte exclusion (`0x30` is refused) and `0x10`
under x86-64's 16 bytes (`0` is refused); `0x30` is accepted under
x86-64's. `k` sits at the stack's top, out of the exclusion's way. -/
theorem excl_stackLo :
    (kLay 0x20000 0x40 0x20000 frame32 exP).WF [unitK] ∧
    ¬ (kLay 0x20000 0x30 0x20000 frame32 exP).WF [unitK] ∧
    (kLay 0x20000 0x30 0x20000 frame32 .x86_64).WF [unitK] ∧
    (kLay 0x20000 0x10 0x20000 frame32 .x86_64).WF [unitK] ∧
    ¬ (kLay 0x20000 0 0x20000 frame32 .x86_64).WF [unitK] :=
  ⟨kLay_wf exP_wf (frame32_wf_of rfl) (by decide) (by decide) (by decide),
    fun h => absurd h.stackLo.1 (by decide),
    kLay_wf FlatProfile.x86_64_wf frame32_wf (by decide) (by decide) (by decide),
    kLay_wf FlatProfile.x86_64_wf frame32_wf (by decide) (by decide) (by decide),
    fun h => absurd h.stackLo.1 (by decide)⟩

/-- **`WF.sym` reads the exclusion**: `k`'s one-byte extent starting 65
bytes below the stack (ending 64 below) is clear of the 64-byte
exclusion; starting 64 bytes below, it is not. Under x86-64's 16 bytes
both are clear, as is one starting 17 bytes below, and one starting 16
bytes below is not. -/
theorem excl_sym :
    (kLay (0x10000 - 65) 0x10000 0x20000 frame32 exP).WF [unitK] ∧
    ¬ (kLay (0x10000 - 64) 0x10000 0x20000 frame32 exP).WF [unitK] ∧
    (kLay (0x10000 - 64) 0x10000 0x20000 frame32 .x86_64).WF [unitK] ∧
    (kLay (0x10000 - 17) 0x10000 0x20000 frame32 .x86_64).WF [unitK] ∧
    ¬ (kLay (0x10000 - 16) 0x10000 0x20000 frame32 .x86_64).WF [unitK] :=
  ⟨kLay_wf exP_wf (frame32_wf_of rfl) (by decide) (by decide) (by decide),
    fun h => absurd (h.sym kSym 1 _ (by rw [symsOf_unitK]; exact List.mem_singleton_self _) rfl).2.2
      (by decide),
    kLay_wf FlatProfile.x86_64_wf frame32_wf (by decide) (by decide) (by decide),
    kLay_wf FlatProfile.x86_64_wf frame32_wf (by decide) (by decide) (by decide),
    fun h => absurd (h.sym kSym 1 _ (by rw [symsOf_unitK]; exact List.mem_singleton_self _) rfl).2.2
      (by decide)⟩

/-! ### A call in at `stackLo` (section 2.2) -/

/-- **A call in at `stackLo`** under `aP` (`envSlot = 0`): the stack
pointer is one the environment may call in with (`EnvSP`), and the
16-byte frame does not fit above `stackLo`: the call in is the event,
and the outcome frame exhaustion. -/
theorem callIn_at_stackLo_faults :
    (flatLTS [unitK] FLH).step (flatInit FLH mH) (some (.callIn 0x1000 [.sse 32 sNaN32] [] hiLo hiLo)) .fault :=
  .callInFault (sp' := hiLo) notInternal_nil rfl rfl ⟨mH, mH, scribble_refl _ _ _, .nil, scribble_refl _ _ _⟩
    rfl ⟨by decide, by decide, by decide⟩ rfl (by decide)

/-- Its neighbour, 16 bytes up, leaves exactly the frame above
`stackLo`: `k` binds its parameter at `[stackLo + 12, stackLo + 16)`,
loads it back and returns it, to the environment's stack pointer. -/
theorem callIn_above_stackLo_returns : ∃ m, Star (flatLTS [unitK] FLH) (flatInit FLH mH)
    [.callIn 0x1000 [.sse 32 sNaN32] [] hiLo (hiLo + 16), .retOut (some (.sse 32 sNaN32)) m]
    (.wait [] m (2 ^ 48) []) := by
  apply Exists.intro
  refine Star.event (.callIn (sp' := hiLo + 16) notInternal_nil rfl rfl
    ⟨mH, mH, scribble_refl _ _ _, .nil, scribble_refl _ _ _⟩
    rfl ⟨by decide, by decide, by decide⟩ rfl (by decide) rfl rfl) ?_
  refine Star.silent (.instr rfl) ?_
  exact Star.event (.retOut (r := some ⟨.flt .f32, sNaN32⟩) notInternal_nil rfl rfl (frameMem_refl _ _ _)
    (fun _ _ _ => rfl)) (.refl _)

/-- **Not under x86-64's profile**: there a call in needs `envSlot = 8`
bytes above `stackLo` for its return address. -/
theorem callIn_at_stackLo_x86_not_envSP : ¬ EnvSP FLHx [] (2 ^ 48) hiLo := fun h => absurd h.2.1 (by decide)

end VerifiedCC.Bridge.ProfileTests
