/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Target.LinkTests
import VerifiedCC.Target.Open
import VerifiedCC.Proof.Emit.Instr
import VerifiedCC.Proof.Emit.Exec

/-!
# The full open loader assumption is satisfiable, with a call/return trace (PR 21's fifth review)

`Compile.LinkPipelineTests.id_unit_premises` checks the computable parts
of the main theorems' premises for a compiled unit, and
`Target.LinkTests.fixture_loaded` proves `Link.LinkLoaded` for a
hand-written linked program, but neither inhabits `Open.LinkLoaded`, the
premise of the milestone-3 statements: an unsatisfiable new requirement
of `Open.Boundary` would go unnoticed. Here a hand-built linked program,
one function `f` of ours (`ret`, at `0x401000`) with the interface entry
`f` (one 32-bit argument, a 32-bit result), satisfies the whole of
`Open.LinkLoaded` for a concrete initial state (`id_loaded`), and the
open process takes a call/return trace from it (`id_call_return`): the
environment calls `f` with `5`, the unit returns to the environment. All
of it is proved in the kernel (no `compileUnit` evaluation is needed).
-/

namespace VerifiedCC.Compile.OpenLoadedTests

open VerifiedCC.Sem VerifiedCC.Target VerifiedCC.Target.X64 VerifiedCC.Target.Link
  VerifiedCC.Target.LinkTests VerifiedCC.Proof.Emit

/-- The linked program: our `.text` piece, `f: ret`. The environment's
return label `envRetL` is not one of its labels (the open semantics does
not use it), and nothing is exported or external at the milestone-2
boundary. -/
def idL : Linked where
  pieces := [{ foreign := false, kind := .text, base := 0x401000, dirs := [⟨.label "f", 0⟩, ⟨.instr retI, 1⟩] }]
  externs := []
  exported := []
  envRet := envRetL

/-- The interface: the entry `f`, `int f(int)`. -/
def idF : Open.Iface := { ext := [], entries := [⟨"f", "f", ⟨[32], some 32⟩⟩] }

/-- The initial memory: the stack `[0x11000, 0x11010)` (`ldSt`), zero. -/
def idMem : DataMem := fill (fun _ => 0) ∅ 0x11000 16

def idState : MachineState := ⟨{ dmem := idMem }, 0⟩

abbrev idI : Image := idL.toImage ldSt

theorem byte_idMem (a : Nat) : byte idMem a = if 0x11000 ≤ a ∧ a < 0x11000 + 16 then some 0 else none := by
  unfold idMem
  rw [byte_fill _ _ _ _ (by omega)]
  have he : byte (∅ : DataMem) a = none := by unfold byte; split <;> simp
  rw [he]

theorem idMem_none (a : Nat) (h : a < 0x11000 ∨ 0x11010 ≤ a) : byte idMem a = none := by
  rw [byte_idMem, ite_f' (by omega)]

theorem id_code : idI.codeLo = 0x401000 ∧ idI.codeHi = 0x401001 ∧ idI.readOnly = [] := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

theorem id_addr_f : idL.addr "f" = some (Int64.ofNat 0x401000) := by decide +kernel

theorem id_addr_env : idL.addr envRetL = none := by decide +kernel

theorem id_dirs : (dirsAt idL.exe (Int64.ofNat 0x401000)).map (·.directive) = [.label "f", .instr retI] ∧
    (dirsAt idL.exe (Int64.ofNat 0x401000)).map (·.size) = [0, 1] := by
  decide +kernel

theorem id_at : idL.exe.directivesAtAddress (Int64.ofNat 0x401000) = [⟨.label "f", 0⟩, ⟨.instr retI, 1⟩] := by
  rw [dirsAt_eq, sized_eta (dirsAt idL.exe _), id_dirs.1, id_dirs.2]; rfl

theorem id_fetch : Fetch idI (Int64.ofNat 0x401000) := by
  have he : idI.exe = idL.exe := rfl
  refine ⟨⟨⟨.instr retI, 1⟩, ?_, ⟨_, rfl⟩, by decide⟩, fun d hd i hi => ?_, fun d hd hn => ?_, fun d hd => ?_⟩
  · rw [he, id_at]; simp
  · rw [he, id_at] at hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl
    · cases hi
    · decide
  · rw [he, id_at] at hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl
    · intro _ _ _ _; rfl
    · exact absurd rfl (hn retI)
  · rw [he, id_at] at hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl <;> decide

theorem id_addr (l : Label) : idI.addr l = idL.addr l := idL.addr_eq l

theorem id_boundary : X64.Boundary idI :=
  Boundary.of_none (fun _ => rfl) (fun _ h => by cases h) (by rw [id_addr]; exact id_addr_env)

/-- **The hand-built program is loaded** (`Link.LinkLoaded`). -/
theorem id_link_loaded : Link.LinkLoaded idL ldSt idState := by
  have hc := id_code
  have hs : idI.guardLo = 0x10000 ∧ idI.stackLo = 0x11000 ∧ idI.top = 0x11010 := ⟨rfl, rfl, rfl⟩
  refine ⟨by decide +kernel, ⟨fun a h1 h2 => ?_, ?_, fun a h1 h2 => ?_, fun a h1 h2 => ?_, by decide, ?_,
    .inr ?_, by decide, id_boundary, ?_, ?_, ⟨?_, by decide, fun a h => ?_⟩, fun r hr => ?_, ⟨by rw [hs.2.1], by rw [hs.2.2]⟩⟩,
    ⟨fun p hp hk => ?_, fun p hp _ hk => ?_, fun p hp _ hk => ?_⟩, by decide +kernel⟩
  · rw [hc.1] at h1; rw [hc.2.1] at h2
    exact idMem_none a (by omega)
  · rw [hc.2.1]; decide
  · rw [hs.1] at h1; rw [hs.2.1] at h2
    exact idMem_none a (by omega)
  · rw [hs.2.1] at h1; rw [hs.2.2] at h2
    show (byte idMem a).isSome
    rw [byte_idMem, ite_t' (by omega)]; rfl
  · exact idMem_none _ (by omega)
  · rw [hc.1]; decide
  · decide +kernel
  · intro d hd l hl
    have : (idL.exe.program.all fun d => (Directive.usedLabels d.directive).all fun l => (idL.addr l).isSome) = true := by
      decide +kernel
    have := List.all_eq_true.mp (List.all_eq_true.mp this d hd) l hl
    rw [id_addr]; exact this
  · rw [hc.2.1]; decide
  · exact idMem_none a (by omega)
  · rw [hc.2.2] at hr; cases hr
  all_goals
    simp only [idL, List.mem_cons, List.not_mem_nil, or_false] at hp
    subst hp; first | exact absurd rfl hk | exact absurd hk (by decide)


/-! ### The open process -/

abbrev OI : Open.Image := Open.image idL ldSt idF

theorem oi_ext (g : Label) : OI.ext g = none := rfl

/-- **The full open loader assumption holds** (`Open.LinkLoaded`): the
linked program's, the boundary's (`Open.Boundary`), and the fit of the
foreign definitions (none here). -/
theorem id_loaded : Open.LinkLoaded idL ldSt idF idState where
  link := id_link_loaded
  boundary :=
    { extAddr := fun g sig h => by rw [oi_ext] at h; cases h
      extStub := fun g sig pc h => by rw [oi_ext] at h; cases h
      extForeign := fun g sig pc h => by rw [oi_ext] at h; cases h
      extInj := fun g g' sig sig' pc h => by rw [oi_ext] at h; cases h
      arity := fun g sig h => by rw [oi_ext] at h; cases h
      entryArity := fun e he => by
        simp only [Open.image, idF, List.mem_cons, List.not_mem_nil, or_false] at he
        subst he; decide
      entryFetch := fun e he => by
        simp only [Open.image, idF, List.mem_cons, List.not_mem_nil, or_false] at he
        subst he
        exact ⟨_, (id_addr "f").trans id_addr_f, id_fetch⟩
      foreignInCode := fun r hr => by
        have : OI.foreignCode = [] := by decide +kernel
        rw [this] at hr; cases hr
      guard := by decide }
  objsFit := by decide +kernel
  declsFit := by decide +kernel

/-- The machine data at the call in: `rsp` at `0x11008` (16-byte
aligned after the return address), the argument `5` in `rdi`, `7` in
`rax`; the return slot holds `0`, an address of the environment's code
outside the image (`Open.EnvCode`). -/
def d1 : MachineData := { regs := { rsp := 0x11008, rdi := 5, rax := 7 }, dmem := idMem }

def s1 : MachineState := ⟨d1, Int64.ofNat 0x401000⟩

def sv1 : Saved := { Saved.of d1.regs with rsp := d1.regs.rsp + 8 }

/-- After `ret`: `rsp` popped, at the return address `0`. -/
def d2 : MachineData := { d1 with regs := d1.regs.set64 .rsp (d1.regs.get64 .rsp + 8) }

def s2 : MachineState := ⟨d2, Int64.ofBitVec (ofBytes (List.replicate 8 0))⟩

theorem idMem_slot : load64 idMem 0x11008 = some 0 := by
  simp only [load64, byte_idMem]; decide

theorem readBytes_slot : readBytes (byte idMem) 0x11008 8 = some (List.replicate 8 0) := by
  simp only [readBytes, byte_idMem]; decide

theorem ra0_foreign : Open.ForeignRet OI 0 := by
  refine ⟨.inr ?_, fun g sig h => by rw [oi_ext] at h; cases h⟩
  unfold Open.EnvCode Open.InRanges; decide +kernel

theorem oi_good : ExeGood OI.base where
  ov := by decide +kernel
  inert c hc hz := by
    have he : OI.base.exe.program = [⟨.label "f", 0⟩, ⟨.instr retI, 1⟩] := rfl
    rw [he] at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · intro _ _ _ _; rfl
    · cases hz
  instrSized c hc i hi := by
    have he : OI.base.exe.program = [⟨.label "f", 0⟩, ⟨.instr retI, 1⟩] := rfl
    rw [he] at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · cases hi
    · decide

/-- The `ret` of `f` steps from `s1` to `s2`. -/
theorem ret_out : Out (OI.base.perms d1.dmem) (Executable.step OI.base.exe s1 .done) (.next s2) := by
  have hc : OI.base.exe.program[1]? = some ⟨.instr retI, 1⟩ := rfl
  have hpc : s1.pc = OI.base.exe.addrOf 1 := by decide +kernel
  have h2 : OI.base.exe.addrOf 2 = Int64.ofNat 0x401001 := by decide +kernel
  rw [step_at oi_good hc (by decide) s1 hpc]
  have hcan : OI.base.canExec ⟨s1.pc, OI.base.exe.addrOf (1 + 1)⟩ := by
    rw [show 1 + 1 = 2 from rfl, h2]
    show idI.canExec _
    unfold Image.canExec; rw [id_code.1, id_code.2.1]; decide
  have hw := letI := OI.base.exe.labels
    wp_ret (I := OI.base) (s := s1.data) (F := fun _ => False) (Q := (· = s2))
      (next := fun d' => .done ⟨d', OI.base.exe.addrOf (1 + 1)⟩) (jmp := fun pc d' => .done ⟨d', pc⟩)
      (bs := List.replicate 8 0) hcan readBytes_slot rfl
  obtain ⟨o, ho⟩ := Out.exists (OI.base.perms d1.dmem) _
  have := WpF.out hw ho
  match o, this, ho with
  | .next s', h', ho => rw [← h'.1 s' rfl]; exact ho
  | .fault f, h', _ => exact absurd (h'.2.1 f rfl) id
  | .unimplemented m, h', _ => exact absurd rfl (h'.2.2 m)

/-- **A call/return trace from the loaded state** (`id_call_return`):
the environment calls `f` (at `0x401000`) with `5`; `f` returns `7`
(`rax` as the environment left it) to the environment's return address;
the environment then has control with nothing pending, a final state. -/
theorem id_call_return :
    ∃ t, Star (Open.lts OI) (Open.init idState)
      [.callIn 0x401000 [Open.abiOf 32 5] [], .retOut (some (Open.abiOf 32 7))] t ∧ (Open.lts OI).final t := by
  have h1 : Open.Step OI (Open.init idState) (some (.callIn 0x401000 [Open.abiOf 32 5] []))
      (.run s1 [.env sv1 0 (some 32)] []) :=
    Open.Step.callIn (e := ⟨"f", "f", ⟨[32], some 32⟩⟩) (pc := Int64.ofNat 0x401000) (d' := d1) (ra := 0)
      (by simp [OI, Open.image, idF]) ((id_addr "f").trans id_addr_f) (by decide)
      ⟨idMem, idMem, fun _ => ⟨fun _ => rfl, fun _ _ => rfl⟩, .nil, fun _ => ⟨fun _ => rfl, fun _ _ => rfl⟩⟩
      (by decide) (by decide) (by decide) ra0_foreign idMem_slot rfl rfl
  have h2 : Open.Step OI (.run s1 [.env sv1 0 (some 32)] []) none (.run s2 [.env sv1 0 (some 32)] []) := by
    refine Open.Step.exec ?_ ?_ ret_out
    · rintro (⟨g, sig, h, -⟩ | ⟨sv, ra, w, ctl', h, hpc⟩)
      · rw [oi_ext] at h; cases h
      · cases h; revert hpc; decide
    · exact id_fetch
  have h3 : Open.Step OI (.run s2 [.env sv1 0 (some 32)] []) (some (.retOut (some (Open.abiOf 32 7))))
      (.wait s2 [] []) :=
    Open.Step.retOut (by decide) (by unfold Saved.Holds; decide) rfl
  have hs := Star.step (L := Open.lts OI) h1 (Star.step (L := Open.lts OI) h2
    (Star.step (L := Open.lts OI) h3 (Star.refl (L := Open.lts OI) _)))
  exact ⟨.wait s2 [] [], hs, trivial⟩

end VerifiedCC.Compile.OpenLoadedTests
