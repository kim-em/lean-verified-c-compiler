/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Compile.OpenLoadedTests

/-!
# A two-image linked program, loaded (draft evidence for Theorem 2D)

The kernel side of `DynLinkTests`: a hand-built linked program of two
loaded objects (`Piece.image`), the executable (object `0`: `f: ret` in
`.text` at `0x401000`, a byte `x` in `.data` at `0x402000`) and a library
(object `1`: `g: ret` in `.text` at `0x7f0000000000`, a byte `y` in
`.data` at `0x7f0000001000`, the library bases of `DynLinkTests`), with
the stack `ldSt`. Its objects do not interleave (`dyn_images`), its code
is two ranges (`dyn_code`), and it inhabits `Open.LinkLoaded`
(`dyn_loaded`) for an empty interface: both code ranges unmapped as
data, both data bytes mapped and holding their directives' bytes. A call
in at the library's `g` returns (`dyn_call_return`): the fetch and the
execute permission come from the second code range.

The executable the link builds (`Linked.exe`) fills each gap between two
pieces with one sized directive, an empty byte array claiming the gap's
bytes (`Link.blank`), so the distance between the images costs the
kernel nothing: with the library a few pages above the executable
instead, the module checks in the same time (about 2.5 s each, measured
on this fixture).

Not shown: a call from the executable's code into the library's, which
needs an executable `call` across the two objects (a relocation the link
model resolves at link time); `g` is called in from the environment.
Nor does this program meet `DynLinkTests`'s: it is not compiled, has no
interface, no loader operation and no source.
-/

namespace VerifiedCC.Compile.DynLoadedTests

open VerifiedCC.Sem VerifiedCC.Target VerifiedCC.Target.X64 VerifiedCC.Target.Link
  VerifiedCC.Target.LinkTests VerifiedCC.Proof.Emit

/-- The two-image linked program. -/
def dynL : Linked where
  relro := []
  profile := .exe
  pieces := [
    { foreign := false, kind := .text, base := 0x401000, dirs := [⟨.label "f", 0⟩, ⟨.instr retI, 1⟩] },
    { foreign := false, kind := .data, base := 0x402000, dirs := [⟨.label "x", 0⟩, ⟨.byteArray ⟨#[0]⟩, 1⟩] },
    { foreign := false, kind := .text, base := 0x7f0000000000, dirs := [⟨.label "g", 0⟩, ⟨.instr retI, 1⟩], image := 1 },
    { foreign := false, kind := .data, base := 0x7f0000001000, dirs := [⟨.label "y", 0⟩, ⟨.byteArray ⟨#[0]⟩, 1⟩], image := 1 }]
  externs := []
  exported := []
  envRet := envRetL

/-- The interface: it declares no external function and no external
object. The fixture's call of `g` reaches a definition of the link. -/
def dynF : Open.Iface := { extNames := [], objs := [], objAligns := [], vols := [] }

/-- The initial memory: the stack `[0x11000, 0x11010)` and the two data
bytes, all zero. -/
def dynMem : DataMem :=
  fill (fun _ => 0) (fill (fun _ => 0) (fill (fun _ => 0) ∅ 0x11000 16) 0x402000 1) 0x7f0000001000 1

def dynState : MachineState := ⟨{ dmem := dynMem }, 0⟩

abbrev dynI : Image := dynL.toImageAs .exe ldSt

/-- The mapped bytes. -/
def InMem (a : Nat) : Prop := (0x11000 ≤ a ∧ a < 0x11010) ∨ a = 0x402000 ∨ a = 0x7f0000001000

instance (a : Nat) : Decidable (InMem a) := by unfold InMem; infer_instance

theorem byte_dynMem (a : Nat) : byte dynMem a = if InMem a then some 0 else none := by
  unfold dynMem InMem
  rw [byte_fill _ _ _ _ (by omega), byte_fill _ _ _ _ (by omega), byte_fill _ _ _ _ (by omega)]
  have he : byte (∅ : DataMem) a = none := by unfold byte; split <;> simp
  rw [he]
  by_cases h1 : 0x7f0000001000 ≤ a ∧ a < 0x7f0000001000 + 1
  · rw [ite_eq_left h1, ite_eq_left (by omega)]
  · rw [ite_eq_right h1]
    by_cases h2 : 0x402000 ≤ a ∧ a < 0x402000 + 1
    · rw [ite_eq_left h2, ite_eq_left (by omega)]
    · rw [ite_eq_right h2]
      by_cases h3 : 0x11000 ≤ a ∧ a < 0x11000 + 16
      · rw [ite_eq_left h3, ite_eq_left (by omega)]
      · rw [ite_eq_right h3, ite_eq_right (by omega)]

theorem dynMem_none (a : Nat) (h : ¬ InMem a) : byte dynMem a = none := by
  rw [byte_dynMem, ite_eq_right h]

/-- **Two code ranges, one per object**, and no read-only range. -/
theorem dyn_code : dynI.code = [(0x401000, 0x401001), (0x7f0000000000, 0x7f0000000001)] ∧ dynI.readOnly = [] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel

/-- **The objects do not interleave**, and the link is well formed. -/
theorem dyn_images : dynL.wfErrors = [] ∧ dynL.imageErrors = [] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel

theorem dyn_addr_env : dynL.addr envRetL = none := by decide +kernel

theorem dyn_addr (l : Label) : dynI.addr l = dynL.addr l := dynL.addr_eq l

theorem dyn_dirs : (dirsAt dynL.exe (Int64.ofNat 0x7f0000000000)).map (·.directive) = [.label "g", .instr retI] ∧
    (dirsAt dynL.exe (Int64.ofNat 0x7f0000000000)).map (·.size) = [0, 1] := by
  decide +kernel

theorem dyn_at : dynL.exe.directivesAtAddress (Int64.ofNat 0x7f0000000000) = [⟨.label "g", 0⟩, ⟨.instr retI, 1⟩] := by
  rw [dirsAt_eq, sized_eta (dirsAt dynL.exe _), dyn_dirs.1, dyn_dirs.2]; rfl

/-- **`g` may be fetched**: its directives lie in the second code range. -/
theorem dyn_fetch : Fetch dynI (Int64.ofNat 0x7f0000000000) := by
  have he : dynI.exe = dynL.exe := rfl
  refine ⟨⟨⟨.instr retI, 1⟩, ?_, ⟨_, rfl⟩, by decide⟩, fun d hd i hi => ?_, fun d hd hn => ?_, fun d hd => ?_⟩
  · rw [he, dyn_at]; simp
  · rw [he, dyn_at] at hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl
    · cases hi
    · decide
  · rw [he, dyn_at] at hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl
    · intro _ _ _ _; rfl
    · exact absurd rfl (hn retI)
  · rw [he, dyn_at] at hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rw [dyn_code.1]
    rcases hd with rfl | rfl <;> decide

theorem dyn_boundary : X64.Boundary dynI :=
  Boundary.of_none (fun _ => rfl) (fun _ h => by cases h.2) (by rw [dyn_addr]; exact dyn_addr_env)

/-- Each data piece's directives' bytes: `0` at its base. -/
theorem dyn_dataBytes : ∀ p ∈ dynL.pieces, p.kind = .data → ∀ x ∈ p.withAddrs,
    dynL.dirBytes x.2 x.1 = some [0] ∧ x.1 = p.base ∨ dynL.dirBytes x.2 x.1 = some [] := by
  decide +kernel

/-- **The two-image program is loaded** (`Link.LinkLoaded`): both code
ranges unmapped as data, both data bytes mapped with their bytes. -/
theorem dyn_link_loaded : Link.LinkLoaded dynL ldSt dynState := by
  have hc := dyn_code
  have hs : dynI.guardLo = 0x10000 ∧ dynI.stackLo = 0x11000 ∧ dynI.top = 0x11010 := ⟨rfl, rfl, rfl⟩
  refine ⟨dyn_images.1, dyn_images.2,
    ⟨fun r hr a h1 h2 => ?_, ?_, by rw [hc.1]; decide,
    fun a h1 h2 => ?_, fun a h1 h2 => ?_, by decide, ?_, fun r hr => .inr ?_, by decide, dyn_boundary, ?_, ?_,
    ⟨?_, by decide, fun a h => ?_⟩, fun r hr => ?_, ⟨by rw [hs.2.1], by rw [hs.2.2]⟩⟩,
    ⟨fun p hp hk a h1 h2 => ?_, fun p hp _ hk x hx => ?_, fun p hp _ hk => ?_⟩, by decide +kernel⟩
  · rw [hc.1] at hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> exact dynMem_none a (by unfold InMem; omega)
  · rw [hc.1]; decide
  · rw [hs.1] at h1; rw [hs.2.1] at h2
    exact dynMem_none a (by unfold InMem; omega)
  · rw [hs.2.1] at h1; rw [hs.2.2] at h2
    show (byte dynMem a).isSome
    rw [byte_dynMem, ite_eq_left (by unfold InMem; omega)]; rfl
  · exact dynMem_none _ (by unfold InMem; omega)
  · rw [hc.1] at hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> decide
  · decide +kernel
  · intro d hd l hl
    have : (dynL.exe.program.all fun d => (Directive.usedLabels d.directive).all fun l => (dynL.addr l).isSome) = true := by
      decide +kernel
    have := List.all_eq_true.mp (List.all_eq_true.mp this d hd) l hl
    rw [dyn_addr]; exact this
  · rw [hc.1]; decide
  · exact dynMem_none a (by unfold InMem; omega)
  · rw [hc.2] at hr; cases hr
  · -- mapped: the two data pieces, one byte each
    simp only [dynL, List.mem_cons, List.not_mem_nil, or_false] at hp
    show (byte dynMem a).isSome
    rcases hp with rfl | rfl | rfl | rfl
    · exact absurd rfl hk
    · rw [byte_dynMem, ite_eq_left (by unfold InMem; simp [Piece.hi, Piece.size] at h1 h2 ⊢; omega)]; rfl
    · exact absurd rfl hk
    · rw [byte_dynMem, ite_eq_left (by unfold InMem; simp [Piece.hi, Piece.size] at h1 h2 ⊢; omega)]; rfl
  · -- bytes: each data piece holds `0` at its base
    have hk' : p.kind = .data := by
      rcases hk with hk | hk
      · simp only [dynL, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl <;> cases hk
      · exact hk
    rcases dyn_dataBytes p hp hk' x hx with ⟨hb, hx1⟩ | hb
    · refine ⟨[0], hb, fun i hi => ?_⟩
      have hi0 : i = 0 := by simp at hi; omega
      subst hi0
      simp only [dynL, List.mem_cons, List.not_mem_nil, or_false] at hp
      show byte dynMem (x.1 + 0) = _
      rw [Nat.add_zero, byte_dynMem, ite_eq_left ?_]; · rfl
      unfold InMem
      rcases hp with rfl | rfl | rfl | rfl <;> simp_all
    · exact ⟨[], hb, fun i hi => by simp at hi⟩
  · -- zero: no `.bss`
    simp only [dynL, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> cases hk

/-! ### The open process -/

abbrev OI : Open.Image := Open.image dynL ldSt dynF

/-- **The full open loader assumption holds** (`Open.LinkLoaded`). -/
theorem dyn_loaded : Open.LinkLoaded dynL ldSt dynF dynState where
  link := dyn_link_loaded
  boundary :=
    { extOutside := fun a ha => by
        have : OI.foreignFuns = [] := by decide +kernel
        rw [this] at ha; cases ha
      extInj := fun g hg => by cases hg
      foreignInCode := fun r hr => by
        have : OI.foreignCode = [] := by decide +kernel
        rw [this] at hr; cases hr
      guard := by decide }
  objsFit := by decide +kernel
  volsFit := rfl
  declsFit := by decide +kernel

/-! ### A call in at the library's `g`, and its return -/

/-- The machine data at the call in: `rsp` at `0x11008`, the return slot
holding `0`, an address of the environment's code. -/
def d1 : MachineData := { regs := { rsp := 0x11008, rdi := 5, rax := 7 }, dmem := dynMem }

def s1 : MachineState := ⟨d1, Int64.ofNat 0x7f0000000000⟩

def sv1 : Saved := { Saved.of d1.regs with rsp := d1.regs.rsp + 8 }

def d2 : MachineData := { d1 with regs := d1.regs.set64 .rsp (d1.regs.get64 .rsp + 8) }

def s2 : MachineState := ⟨d2, Int64.ofBitVec (ofBytes (List.replicate 8 0))⟩

theorem dynMem_slot : load64 dynMem 0x11008 = some 0 := by
  simp only [load64, byte_dynMem]; decide

theorem readBytes_slot : readBytes (byte dynMem) 0x11008 8 = some (List.replicate 8 0) := by
  simp only [readBytes, byte_dynMem]; decide

theorem ra0_foreign : Open.ForeignRet OI 0 := by
  refine .inr ?_
  unfold Open.EnvCode Open.InRanges; decide +kernel

/-- Every zero-size directive of the program is a label, and every
instruction is sized. -/
theorem dyn_prog_ok : (OI.base.exe.program.all fun c =>
    (c.size != 0 || (match c.directive with | .label _ => true | _ => false)) &&
      (match c.directive with | .instr _ => decide (0 < c.size) | _ => true)) = true := by
  decide +kernel

theorem oi_good : ExeGood OI.base where
  ov := by decide +kernel
  inert c hc hz := by
    have h := List.all_eq_true.mp dyn_prog_ok c hc
    rw [hz] at h
    cases hd : c.directive
    case label => intro _ _ _ _; rfl
    all_goals (rw [hd] at h; simp at h)
  instrSized c hc i hi := by
    have h := List.all_eq_true.mp dyn_prog_ok c hc
    rw [hi] at h
    simp at h
    exact h.2

/-- The `ret` of `g`, the program's eighth directive, steps from `s1` to `s2`. -/
theorem ret_out : Out (OI.base.perms d1.dmem) (Executable.step OI.base.exe s1 .done) (.next s2) := by
  have hc : OI.base.exe.program[7]? = some ⟨.instr retI, 1⟩ := rfl
  have hpc : s1.pc = OI.base.exe.addrOf 7 := by decide +kernel
  have h2 : OI.base.exe.addrOf 8 = Int64.ofNat 0x7f0000000001 := by decide +kernel
  rw [step_at oi_good hc (by decide) s1 hpc]
  have hcan : OI.base.canExec ⟨s1.pc, OI.base.exe.addrOf (7 + 1)⟩ := by
    rw [show 7 + 1 = 8 from rfl, h2]
    show dynI.canExec _
    unfold Image.canExec; rw [dyn_code.1]; decide
  have hw := letI := OI.base.exe.labels
    wp_ret (I := OI.base) (s := s1.data) (F := fun _ => False) (Q := (· = s2))
      (next := fun d' => .done ⟨d', OI.base.exe.addrOf (7 + 1)⟩) (jmp := fun pc d' => .done ⟨d', pc⟩)
      (bs := List.replicate 8 0) hcan readBytes_slot rfl
  obtain ⟨o, ho⟩ := Out.exists (OI.base.perms d1.dmem) _
  have := WpF.out hw ho
  match o, this, ho with
  | .next s', h', ho => rw [← h'.1 s' rfl]; exact ho
  | .fault f, h', _ => exact absurd (h'.2.1 f rfl) id
  | .unimplemented m, h', _ => exact absurd rfl (h'.2.2 m)

/-- **A call in at the library's `g` returns** (as
`OpenLoadedTests.id_call_return` at `f`): the environment calls in at
`0x7f0000000000`, in the second code range; `g`'s `ret` reads the return slot
and returns to the environment's return address, a final state. -/
theorem dyn_call_return :
    ∃ t accs, Star (Open.lts OI) (Open.init dynState)
      (.callIn 0x7f0000000000 d1 OI.base.stackLo 0x11010 [] :: ((Open.memLabel OI s1 (some d2.dmem) accs).toList ++ [.retOut d2])) t ∧
        (Open.lts OI).final t := by
  have h1 : Open.Step OI (Open.init dynState) (some (.callIn 0x7f0000000000 d1 OI.base.stackLo 0x11010 []))
      (.run s1 [.env sv1 0] []) :=
    Open.Step.callIn (pc := Int64.ofNat 0x7f0000000000) (d' := d1) (ra := 0)
      (by unfold Open.OurCode Open.InRanges; decide +kernel)
      ⟨dynMem, dynMem, fun _ => ⟨fun _ => rfl, fun _ _ => rfl⟩, .nil, fun _ => ⟨fun _ => rfl, fun _ _ => rfl⟩⟩
      (by decide) (by decide) (by decide) ra0_foreign dynMem_slot rfl rfl
  obtain ⟨accs, ho⟩ := ret_out.outA
  have h2 : Open.Step OI (.run s1 [.env sv1 0] []) (Open.memLabel OI s1 (some d2.dmem) accs)
      (.run s2 [.env sv1 0] []) := by
    refine Open.Step.exec (s := s1) (s' := s2) ?_ ?_ dyn_fetch ho
    · unfold Open.OurCode Open.InRanges; decide +kernel
    · rintro ⟨sv, ra, ctl', h, hpc⟩
      cases h; revert hpc; decide
  have h3 : Open.Step OI (.run s2 [.env sv1 0] []) (some (.retOut d2)) (.wait s2 [] []) :=
    Open.Step.retOut (by decide) (by unfold Saved.Holds; decide) rfl
  exact ⟨.wait s2 [] [], accs, Star.step (L := Open.lts OI) h1 (Star.step (L := Open.lts OI) h2
    (Star.step (L := Open.lts OI) h3 (Star.refl (L := Open.lts OI) _))), trivial⟩

end VerifiedCC.Compile.DynLoadedTests
