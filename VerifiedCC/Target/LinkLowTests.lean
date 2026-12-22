/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Target.LinkTests
import VerifiedCC.Target.ImageRuns

/-!
# A linked program with `.rodata` below its code is loaded (issue #244)

`Target/LinkTests.lean`'s fixture with its `.rodata` piece moved below
`.text`, to `0x400000`, as lld lays read-only data out (`.text` and
`.rodata` share `SecKind.rank`): the image comparison passes it
(`fixture_check`: `LinkCheck.check` of a constructed `RawImage` against
the model, not the ELF reader or its program-header checks, which
`tests/link-image.sh`'s lld fixtures exercise), and `fixture_loaded` proves `Link.LinkLoaded` of it for
a concrete initial state, so the loader premise is satisfiable for such a
layout. The executable starts at the `.rodata` piece, below the code
range, which `X64.Loaded.extent` allows since it is only the no-wrap
bound (#490; docs/TRUST.md). The definitions and proofs are
`LinkTests`'s, with the read-only data's address changed (and the `.data`
word holding it).
-/

namespace VerifiedCC.Target.LinkLowTests

open VerifiedCC.Target.X64 VerifiedCC.Target.Link VerifiedCC.Target.LinkCheck
-- The generic helpers are `LinkTests`'s (#490's second review).
open VerifiedCC.Target.LinkTests (ite_t' ite_f' byte_ins fill byte_fill initMem_mono sized_eta withAddrs
  withAddrs_eq dirsAt dirsAt_eq)

/-! ### The fixture -/

def callI : Instr := .regular .W64 .W64 (.call (.rel (.sub (.label "helper") .after_current_instruction)) false) false
def loadI : Instr := .regular .W64 .W64 (.mov (.reg (.low .rax .W64)) (.regOrMem (.mem
    { base := some .rip, idx := none, disp := .sub (.label "counter") .after_current_instruction, seg := none }))) false
def retI : Instr := .regular .W64 .W64 .ret false

def unitA : Component where
  relro := []
  foreign := false
  pieces := [
    { foreign := false, kind := .text, base := 0x401000,
      dirs := [⟨.label "main", 0⟩, ⟨.instr callI, 5⟩, ⟨.instr loadI, 7⟩, ⟨.instr retI, 1⟩] },
    { foreign := false, kind := .rodata, base := 0x400000,
      dirs := [⟨.label "msg", 0⟩, ⟨.byteArray ⟨#[0x68, 0x69, 0x00]⟩, 3⟩] },
    { foreign := false, kind := .data, base := 0x403000,
      dirs := [⟨.label "counter", 0⟩, ⟨.word 8 (.label "msg"), 8⟩] },
    { foreign := false, kind := .bss, base := 0x404000, dirs := [⟨.label "buf", 0⟩, blank 16] }]
  defs := [{ name := "main", size := 13 }, { name := "counter", func := false, size := 8 },
    { name := "buf", func := false, size := 16 }]

def envRetL : Label := "__vcc_env_ret"

def libc : Component where
  relro := []
  foreign := true
  pieces := [opaquePiece .text 0x401010 16 [("helper", 0), (envRetL, 8)]]
  defs := [{ name := "helper", size := 8, arity := some 1 }, { name := envRetL }]

def fixture : Except (List LinkError) Linked := link [unitA, libc] envRetL

def fixtureL : Linked := match fixture with
  | .ok L => L
  | .error _ => { relro := [], pieces := [], externs := [], exported := [], envRet := "", profile := .exe }

def textBytes : ByteArray := ⟨#[0xe8, 0x0b, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x05, 0xf4, 0x1f, 0x00, 0x00, 0xc3,
  0x90, 0x90, 0x90, 0xf3, 0x0f, 0x1e, 0xfa, 0x31, 0xc0, 0xc3, 0x90, 0xf4, 0xf4, 0xf4, 0xf4, 0xf4, 0xf4, 0xf4, 0xf4]⟩

def textS : RawSection := { name := ".text", addr := 0x401000, size := 0x20, exec := true, bytes := textBytes }
def rodataS : RawSection := { name := ".rodata", addr := 0x400000, size := 3, bytes := ⟨#[0x68, 0x69, 0x00]⟩ }
def dataS : RawSection :=
  { name := ".data", addr := 0x403000, size := 8, write := true,
    bytes := ⟨#[0x00, 0x00, 0x40, 0x00, 0x00, 0x00, 0x00, 0x00]⟩ }
def bssS : RawSection := { name := ".bss", addr := 0x404000, size := 16, write := true, nobits := true }

def syms : List RawSym := [
  { name := "main", value := 0x401000, size := 13, func := true, obj := false },
  { name := "helper", value := 0x401010, size := 8, func := true, obj := false },
  { name := envRetL, value := 0x401018, size := 0, func := true, obj := false },
  { name := "counter", value := 0x403000, size := 8, func := false, obj := true },
  { name := "buf", value := 0x404000, size := 16, func := false, obj := true }]

def image : RawImage := { sections := [textS, rodataS, dataS, bssS], symbols := syms }

theorem fixture_check : check fixtureL image = [] := by decide +kernel

theorem fixture_boundary : fixtureL.externs = [("helper", 1)] ∧ fixtureL.exported = ["main"] := by decide +kernel

theorem fixture_addrs :
    (["main", "helper", envRetL, "msg", "counter", "buf"].map fixtureL.addr) =
      [some (Int64.ofNat 0x401000), some (Int64.ofNat 0x401010), some (Int64.ofNat 0x401018),
        some (Int64.ofNat 0x400000), some (Int64.ofNat 0x403000), some (Int64.ofNat 0x404000)] ∧
    fixtureL.symValue "counter" = some 0x403000 := by decide +kernel

def st : Linked.Stack := ⟨0x10000, 0x11000, 0x20000⟩

/-- The image's code range `[0x401000, 0x401020)`, its read-only range
(the `.rodata` piece, below the code range), and the external's arity. -/
theorem fixture_image :
    (fixtureL.toImage st).code = [(0x401000, 0x401020)] ∧
      (fixtureL.toImage st).readOnly = [(0x400000, 0x400003)] ∧
      (fixtureL.toImage st).extArity "helper" = some 1 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

/-- The executable starts at the `.rodata` piece, below the code range. -/
theorem fixture_start : fixtureL.exe.startAddr = Int64.ofNat 0x400000 := by decide +kernel

def ldSt : Linked.Stack := ⟨0x10000, 0x11000, 0x11010⟩

/-- The image's data bytes. -/
def imgByte (a : Nat) : BitVec 8 := (image.dataByte a).getD 0


/-- The initial data memory: the stack (zero), then `.rodata`, `.data` and
`.bss` as the image holds them. -/
def ldMem : DataMem :=
  fill imgByte (fill imgByte (fill imgByte (fill (fun _ => 0) ∅ 0x11000 16) 0x400000 3) 0x403000 8) 0x404000 16

def ldState : MachineState := ⟨{ dmem := ldMem }, 0⟩

/-- Where the image maps data. -/
abbrev InData (a : Nat) : Prop :=
  (0x400000 ≤ a ∧ a < 0x400000 + 3) ∨ (0x403000 ≤ a ∧ a < 0x403000 + 8) ∨ (0x404000 ≤ a ∧ a < 0x404000 + 16)

theorem byte_ldMem (a : Nat) :
    byte ldMem a = if InData a then some (imgByte a) else if 0x11000 ≤ a ∧ a < 0x11000 + 16 then some 0 else none := by
  unfold ldMem InData
  rw [byte_fill _ _ _ _ (by omega), byte_fill _ _ _ _ (by omega), byte_fill _ _ _ _ (by omega),
    byte_fill _ _ _ _ (by omega)]
  have he : byte (∅ : DataMem) a = none := by unfold byte; split <;> simp
  rw [he]
  by_cases h1 : 0x404000 ≤ a ∧ a < 0x404000 + 16
  · rw [ite_t' h1, ite_t' (Or.inr (Or.inr h1))]
  · rw [ite_f' h1]
    by_cases h2 : 0x403000 ≤ a ∧ a < 0x403000 + 8
    · rw [ite_t' h2, ite_t' (Or.inr (Or.inl h2))]
    · rw [ite_f' h2]
      by_cases h3 : 0x400000 ≤ a ∧ a < 0x400000 + 3
      · rw [ite_t' h3, ite_t' (Or.inl h3)]
      · have hn : ¬ InData a := by unfold InData; omega
        rw [ite_f' h3, ite_f' hn]

theorem ldMem_none (a : Nat) (h1 : a < 0x11000 ∨ 0x11010 ≤ a) (h2 : a < 0x400000 ∨ 0x400003 ≤ a)
    (h3 : a < 0x403000 ∨ 0x403008 ≤ a) (h4 : a < 0x404000 ∨ 0x404010 ≤ a) : byte ldMem a = none := by
  rw [byte_ldMem, ite_f' (by omega), ite_f' (by omega)]

/-- The image maps data only in its data sections. -/
theorem dataByte_inData (a : Nat) (h : image.dataByte a ≠ none) : InData a := by
  unfold RawImage.dataByte RawImage.sectionAt at h
  cases hs : image.sections.find? (fun s => decide (s.Contains a)) with
  | none => rw [hs] at h; exact absurd rfl h
  | some s =>
    rw [hs] at h
    have hc := List.find?_some hs
    simp only [decide_eq_true_eq] at hc
    have hm := List.mem_of_find?_eq_some hs
    simp only [image, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl
    · exact absurd rfl h
    · exact .inl hc
    · exact .inr (.inl hc)
    · exact .inr (.inr hc)

/-- In its data sections, the image's bytes are `imgByte`'s. -/
theorem dataByte_eq (a : Nat) (h : InData a) : image.dataByte a = some (imgByte a) := by
  have hr : ∀ k, k < 3 → image.dataByte (0x400000 + k) = some (imgByte (0x400000 + k)) := by decide +kernel
  have hd : ∀ k, k < 8 → image.dataByte (0x403000 + k) = some (imgByte (0x403000 + k)) := by decide +kernel
  have hb : ∀ k, k < 16 → image.dataByte (0x404000 + k) = some (imgByte (0x404000 + k)) := by decide +kernel
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have := hr (a - 0x400000) (by omega); rwa [Nat.add_sub_cancel' h1] at this
  · have := hd (a - 0x403000) (by omega); rwa [Nat.add_sub_cancel' h1] at this
  · have := hb (a - 0x404000) (by omega); rwa [Nat.add_sub_cancel' h1] at this

/-- The fixture's initial memory is its image's data (`check_initMem`). -/
theorem fixture_initMem : InitMem fixtureL (byte ldState.data.dmem) :=
  initMem_mono (check_initMem fixtureL image fixture_check) fun a v hv => by
    have hin := dataByte_inData a (by rw [hv]; simp)
    show byte ldMem a = some v
    rw [byte_ldMem, ite_t' hin, ← dataByte_eq a hin, hv]

abbrev ldI : Image := fixtureL.toImageAs .exe ldSt

theorem ld_addr (l : Label) : ldI.addr l = fixtureL.addr l := fixtureL.addr_eq l

theorem ld_ext (g : Label) : ldI.extArity g = [("helper", 1)].lookup g := by
  show fixtureL.externs.lookup g = _
  rw [fixture_boundary.1]

theorem ld_ext_some {g : Label} {n : Nat} (h : ldI.extArity g = some n) : g = "helper" ∧ n = 1 := by
  rw [ld_ext] at h
  simp only [List.lookup_cons, List.lookup_nil] at h
  by_cases e : g = "helper"
  · subst e; simp at h; exact ⟨rfl, h.symm⟩
  · have : (g == "helper") = false := by simpa using e
    rw [this] at h; cases h

theorem ld_exp {f : Label} (h : ldI.exported f) : f = "main" := by
  have h : f ∈ fixtureL.exported := h.2
  rw [fixture_boundary.2] at h
  simpa using h

theorem ld_addrs : fixtureL.addr "main" = some (Int64.ofNat 0x401000) ∧
    fixtureL.addr "helper" = some (Int64.ofNat 0x401010) ∧ fixtureL.addr envRetL = some (Int64.ofNat 0x401018) := by
  have := fixture_addrs.1
  simp only [List.map_cons, List.map_nil, List.cons.injEq] at this
  exact ⟨this.1, this.2.1, this.2.2.1⟩

theorem ld_intercepted {pc : Int64} (h : Intercepted ldI pc) :
    pc = Int64.ofNat 0x401010 ∨ pc = Int64.ofNat 0x401018 := by
  rcases h with h | ⟨g, n, hg, h⟩
  · rw [ld_addr, show ldI.envRet = envRetL from rfl, ld_addrs.2.2] at h
    exact .inr (Option.some.inj h).symm
  · obtain ⟨rfl, -⟩ := ld_ext_some hg
    rw [ld_addr, ld_addrs.2.1] at h
    exact .inl (Option.some.inj h).symm

/-- The directives Kraken finds at the boundary's addresses and at `main`. -/
theorem ld_at :
    (dirsAt fixtureL.exe (Int64.ofNat 0x401010)).map (·.directive) =
        [.label "helper", .byteArray ByteArray.empty] ∧
      (dirsAt fixtureL.exe (Int64.ofNat 0x401018)).map (·.directive) =
        [.label envRetL, .byteArray ByteArray.empty] ∧
      (dirsAt fixtureL.exe (Int64.ofNat 0x401000)).map (·.directive) = [.label "main", .instr callI] ∧
      (dirsAt fixtureL.exe (Int64.ofNat 0x401000)).map (·.size) = [0, 5] := by
  decide +kernel

theorem ld_main_at : fixtureL.exe.directivesAtAddress (Int64.ofNat 0x401000) = [⟨.label "main", 0⟩, ⟨.instr callI, 5⟩] := by
  rw [dirsAt_eq, sized_eta (dirsAt fixtureL.exe _), ld_at.2.2.1, ld_at.2.2.2]; rfl

theorem ld_code : ldI.code = [(0x401000, 0x401020)] ∧ ldI.readOnly = [(0x400000, 0x400003)] :=
  ⟨fixture_image.1, fixture_image.2.1⟩

theorem ld_fetch : Fetch ldI (Int64.ofNat 0x401000) := by
  have he : ldI.exe = fixtureL.exe := rfl
  refine ⟨⟨⟨.instr callI, 5⟩, ?_, ⟨_, rfl⟩, by decide⟩, fun d hd i hi => ?_, fun d hd hn => ?_, fun d hd => ?_⟩
  · rw [he, ld_main_at]; simp
  · rw [he, ld_main_at] at hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl
    · cases hi
    · decide
  · rw [he, ld_main_at] at hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl
    · intro _ _ _ _; rfl
    · exact absurd rfl (hn callI)
  · rw [he, ld_main_at] at hd
    rw [ld_code.1]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl <;> decide

theorem ld_boundary : Boundary ldI where
  stub pc h d hd i hi := by
    have he : ldI.exe = fixtureL.exe := rfl
    rw [he, dirsAt_eq] at hd
    rcases ld_intercepted h with rfl | rfl
    · rw [sized_eta (dirsAt fixtureL.exe _), ld_at.1] at hd
      revert hd; generalize (dirsAt fixtureL.exe (Int64.ofNat 0x401010)).map (·.size) = ns
      intro hd
      rcases ns with _ | ⟨n₁, _ | ⟨n₂, ns⟩⟩ <;> simp at hd <;> rcases hd with rfl | rfl <;> cases hi
    · rw [sized_eta (dirsAt fixtureL.exe _), ld_at.2.1] at hd
      revert hd; generalize (dirsAt fixtureL.exe (Int64.ofNat 0x401018)).map (·.size) = ns
      intro hd
      rcases ns with _ | ⟨n₁, _ | ⟨n₂, ns⟩⟩ <;> simp at hd <;> rcases hd with rfl | rfl <;> cases hi
  inCode pc h := by
    unfold Image.InCode; rw [ld_code.1]
    rcases ld_intercepted h with rfl | rfl <;> decide
  arity g n h := by obtain ⟨-, rfl⟩ := ld_ext_some h; decide
  extInj g g' n n' pc h h' _ _ := by rw [(ld_ext_some h).1, (ld_ext_some h').1]
  extRet g n pc h ha := by
    obtain ⟨rfl, -⟩ := ld_ext_some h
    rw [ld_addr, ld_addrs.2.1] at ha
    rw [ld_addr, show ldI.envRet = envRetL from rfl, ld_addrs.2.2, ← ha]
    decide
  entry f pc hf ha hi := by
    rw [ld_exp hf, ld_addr, ld_addrs.1] at ha
    cases ha
    rcases ld_intercepted hi with h | h <;> revert h <;> decide
  extAddr g n h := by
    obtain ⟨rfl, -⟩ := ld_ext_some h
    exact ⟨_, by rw [ld_addr, ld_addrs.2.1]⟩
  envAddr _ _ := ⟨_, by rw [ld_addr, show ldI.envRet = envRetL from rfl, ld_addrs.2.2]⟩
  entryFetch f hf := by
    rw [ld_exp hf]
    exact ⟨_, by rw [ld_addr, ld_addrs.1], ld_fetch⟩

/-- **The linked fixture is loaded** with its `.rodata` below the code (a
non-vacuity test of `LinkLoaded` for lld's layout, #490; based on
`LinkTests.fixture_loaded`, PR 10's first review): with the stack `ldSt`, the memory `ldMem` (the
image's data sections and the stack) satisfies the loader assumption of
the fixture, data sections and all. -/
theorem fixture_loaded : LinkLoaded fixtureL ldSt ldState := by
  have hc := ld_code
  have hs : ldI.guardLo = 0x10000 ∧ ldI.stackLo = 0x11000 ∧ ldI.top = 0x11010 := ⟨rfl, rfl, rfl⟩
  refine ⟨by decide +kernel, VerifiedCC.Target.ImageRuns.imageErrors_of_image0 (by decide +kernel),
    ⟨fun r hr a h1 h2 => ?_, ?_, by rw [hc.1]; exact List.pairwise_singleton _ _,
    fun a h1 h2 => ?_, fun a h1 h2 => ?_, by decide, ?_, fun r hr => .inr ?_, by decide, ld_boundary, ?_, ?_, ⟨?_, by decide, fun a h => ?_⟩, fun r hr => ?_, ⟨by rw [hs.2.1], by rw [hs.2.2]⟩⟩, fixture_initMem,
    by decide +kernel⟩
  · rw [hc.1, List.mem_singleton] at hr; subst hr
    exact ldMem_none a (by omega) (by omega) (by omega) (by omega)
  · rw [hc.1]; decide
  · rw [hs.1] at h1; rw [hs.2.1] at h2
    exact ldMem_none a (by omega) (by omega) (by omega) (by omega)
  · rw [hs.2.1] at h1; rw [hs.2.2] at h2
    show (byte ldMem a).isSome
    rw [byte_ldMem, ite_f' (by omega), ite_t' (by omega)]; rfl
  · exact ldMem_none _ (by omega) (by omega) (by omega) (by omega)
  · rw [hc.1, List.mem_singleton] at hr; subst hr; decide
  · decide +kernel
  · intro d hd l hl
    have : (fixtureL.exe.program.all fun d => (Directive.usedLabels d.directive).all fun l => (fixtureL.addr l).isSome) = true := by
      decide +kernel
    have := List.all_eq_true.mp (List.all_eq_true.mp this d hd) l hl
    rw [ld_addr]; exact this
  · rw [hc.1]; decide
  · exact ldMem_none a (by omega) (by omega) (by omega) (by omega)
  · rw [hc.2] at hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    subst hr; decide


end VerifiedCC.Target.LinkLowTests
