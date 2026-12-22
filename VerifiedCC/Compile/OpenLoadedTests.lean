/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Target.LinkTests
import VerifiedCC.Target.ImageRuns
import VerifiedCCSpec.Target.X64.Open
import VerifiedCC.Proof.Emit.Instr
import VerifiedCC.Proof.Emit.Exec
import VerifiedCCSpec.Sem.MatchSim
import VerifiedCCSpec.Target.X64.Abi

/-!
# The full open loader assumption is satisfiable, with a call/return trace (PR 21's fifth review)

`Compile.LinkPipelineTests.id_unit_premises` checks the computable parts
of the main theorems' premises for a compiled unit, and
`Target.LinkTests.fixture_loaded` proves `Link.LinkLoaded` for a
hand-written linked program, but neither inhabits `Open.LinkLoaded`, the
premise of the milestone-3 statements: an unsatisfiable new requirement
of `Open.Boundary` would go unnoticed. Here a hand-built linked program,
one function `f` of ours (`ret`, at `0x401000`), satisfies the whole of
`Open.LinkLoaded` for a concrete initial state (`id_loaded`), and the
open process takes a call/return trace from it (`id_call_return`): the
environment calls in at `f` with `5` in `rdi`, the unit returns to the
environment. All of it is proved in the kernel (no `compileUnit`
evaluation is needed). The events are the machine's (decision 50);
`id_call_return_chop` chops that trace through `Abi.EvMatch`, in the
statements' context, to the C trace of a call in of `f` with `5` and its
return of `7` with the machine's memory as the snapshot (the `ret`'s
stack read matching no C event), and `id_retOut_snapshot` checks that
another snapshot does not match.

`id_loaded` has no foreign function, so the boundary's obligations about
them hold vacuously; `tc_loaded` (PR 21's sixth review) inhabits
`Open.LinkLoaded` for a program whose `f` tail-calls a resolved foreign
`g`, and `tc_call_out` takes a trace with its `callOut` and `extRet`.
-/

namespace VerifiedCC.Compile.OpenLoadedTests

open VerifiedCC.Sem VerifiedCC.Target VerifiedCC.Target.X64 VerifiedCC.Target.Link
  VerifiedCC.Target.LinkTests VerifiedCC.Proof.Emit

/-- The linked program: our `.text` piece, `f: ret`. The environment's
return label `envRetL` is not one of its labels (the open semantics does
not use it), and nothing is exported or external at the milestone-2
boundary. -/
def idL : Linked where
  relro := []
  profile := .exe
  pieces := [{ foreign := false, kind := .text, base := 0x401000, dirs := [⟨.label "f", 0⟩, ⟨.instr retI, 1⟩] }]
  externs := []
  exported := []
  envRet := envRetL

/-- The interface: no function called, no object declared. -/
def idF : Open.Iface := { extNames := [], objs := [], objAligns := [], vols := [] }

/-- The initial memory: the stack `[0x11000, 0x11010)` (`ldSt`), zero. -/
def idMem : DataMem := fill (fun _ => 0) ∅ 0x11000 16

def idState : MachineState := ⟨{ dmem := idMem }, 0⟩

abbrev idI : Image := idL.toImageAs .exe ldSt

theorem byte_idMem (a : Nat) : byte idMem a = if 0x11000 ≤ a ∧ a < 0x11000 + 16 then some 0 else none := by
  unfold idMem
  rw [byte_fill _ _ _ _ (by omega)]
  have he : byte (∅ : DataMem) a = none := by unfold byte; split <;> simp
  rw [he]

theorem idMem_none (a : Nat) (h : a < 0x11000 ∨ 0x11010 ≤ a) : byte idMem a = none := by
  rw [byte_idMem, ite_f' (by omega)]

theorem id_code : idI.code = [(0x401000, 0x401001)] ∧ idI.readOnly = [] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel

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
  Boundary.of_none (fun _ => rfl) (fun _ h => by cases h.2) (by rw [id_addr]; exact id_addr_env)

/-- **The hand-built program is loaded** (`Link.LinkLoaded`). -/
theorem id_link_loaded : Link.LinkLoaded idL ldSt idState := by
  have hc := id_code
  have hs : idI.guardLo = 0x10000 ∧ idI.stackLo = 0x11000 ∧ idI.top = 0x11010 := ⟨rfl, rfl, rfl⟩
  refine ⟨by decide +kernel, VerifiedCC.Target.ImageRuns.imageErrors_of_image0 (by decide +kernel),
    ⟨fun r hr a h1 h2 => ?_, ?_, by rw [hc.1]; exact List.pairwise_singleton _ _,
    fun a h1 h2 => ?_, fun a h1 h2 => ?_, by decide, ?_, fun r hr => .inr ?_, by decide, id_boundary, ?_, ?_, ⟨?_, by decide, fun a h => ?_⟩, fun r hr => ?_, ⟨by rw [hs.2.1], by rw [hs.2.2]⟩⟩,
    ⟨fun p hp hk => ?_, fun p hp _ hk => ?_, fun p hp _ hk => ?_⟩, by decide +kernel⟩
  · rw [hc.1, List.mem_singleton] at hr; subst hr
    exact idMem_none a (by omega)
  · rw [hc.1]; decide
  · rw [hs.1] at h1; rw [hs.2.1] at h2
    exact idMem_none a (by omega)
  · rw [hs.2.1] at h1; rw [hs.2.2] at h2
    show (byte idMem a).isSome
    rw [byte_idMem, ite_t' (by omega)]; rfl
  · exact idMem_none _ (by omega)
  · rw [hc.1, List.mem_singleton] at hr; subst hr; decide
  · decide +kernel
  · intro d hd l hl
    have : (idL.exe.program.all fun d => (Directive.usedLabels d.directive).all fun l => (idL.addr l).isSome) = true := by
      decide +kernel
    have := List.all_eq_true.mp (List.all_eq_true.mp this d hd) l hl
    rw [id_addr]; exact this
  · rw [hc.1]; decide
  · exact idMem_none a (by omega)
  · rw [hc.2] at hr; cases hr
  all_goals
    simp only [idL, List.mem_cons, List.not_mem_nil, or_false] at hp
    subst hp; first | exact absurd rfl hk | exact absurd hk (by decide)


/-! ### The open process -/

abbrev OI : Open.Image := Open.image idL ldSt idF

/-- **The full open loader assumption holds** (`Open.LinkLoaded`): the
linked program's, the boundary's (`Open.Boundary`), and the fit of the
foreign definitions (none here). -/
theorem id_loaded : Open.LinkLoaded idL ldSt idF idState where
  link := id_link_loaded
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
  refine .inr ?_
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
    unfold Image.canExec; rw [id_code.1]; decide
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
the environment calls in at `f` (`0x401000`) with `5` in `rdi`; `f`'s
`ret`, labelled by its accesses (the read of the return slot), returns
with `rax` `7` (as the environment left it) to the environment's return
address; the environment then has control with nothing pending, a final
state. -/
theorem id_call_return :
    ∃ t accs, Star (Open.lts OI) (Open.init idState)
      (.callIn 0x401000 d1 OI.base.stackLo 0x11010 [] :: ((Open.memLabel OI s1 (some d2.dmem) accs).toList ++ [.retOut d2])) t ∧
        (Open.lts OI).final t := by
  have h1 : Open.Step OI (Open.init idState) (some (.callIn 0x401000 d1 OI.base.stackLo 0x11010 []))
      (.run s1 [.env sv1 0] []) :=
    Open.Step.callIn (pc := Int64.ofNat 0x401000) (d' := d1) (ra := 0)
      (by unfold Open.OurCode Open.InRanges; decide +kernel)
      ⟨idMem, idMem, fun _ => ⟨fun _ => rfl, fun _ _ => rfl⟩, .nil, fun _ => ⟨fun _ => rfl, fun _ _ => rfl⟩⟩
      (by decide) (by decide) (by decide) ra0_foreign idMem_slot rfl rfl
  obtain ⟨accs, ho⟩ := ret_out.outA
  have h2 : Open.Step OI (.run s1 [.env sv1 0] []) (Open.memLabel OI s1 (some d2.dmem) accs)
      (.run s2 [.env sv1 0] []) := by
    refine Open.Step.exec (s := s1) (s' := s2) ?_ ?_ id_fetch ho
    · unfold Open.OurCode Open.InRanges; decide +kernel
    · rintro ⟨sv, ra, ctl', h, hpc⟩
      cases h; revert hpc; decide
  have h3 : Open.Step OI (.run s2 [.env sv1 0] []) (some (.retOut d2)) (.wait s2 [] []) :=
    Open.Step.retOut (by decide) (by unfold Saved.Holds; decide) rfl
  exact ⟨.wait s2 [] [], accs, Star.step (L := Open.lts OI) h1 (Star.step (L := Open.lts OI) h2
    (Star.step (L := Open.lts OI) h3 (Star.refl (L := Open.lts OI) _))), trivial⟩

/-! ### The call/return trace through the ABI relation (Codex's first review of PR #558)

`id_call_return`'s machine trace chopped (`Chop`) by the boundary
relation in the statements' context (`Main.abiCtx`'s shape: the link's
addresses and the interface's volatile ranges, none here): the call in
matches `callIn f [5]` (`ArgsInAt`: `5` in `%edi`), the `ret`'s access
(the read of the return slot) touches no volatile range and matches no C
event, and the return matches `retOut` of `7`, from `%eax`, with the
machine's memory at the return as its snapshot; another snapshot does
not match. -/

/-- The statements' context for `idL` with `idF`. -/
def idX : Abi.Ctx := { addr := Open.addrNat idL, volRanges := Open.volRangesOf idL ldSt idF }

/-- With no volatile range, any accesses match no C event. -/
theorem accs_none {X : Abi.Ctx} (hX : X.volRanges = []) (x : Bool) :
    ∀ accs, Abi.AccsMatch X x accs []
  | [] => .nil
  | _ :: as => .skip (by rw [hX]; rintro ⟨r, hr, -⟩; cases hr) (accs_none hX x as)

theorem chop_memLabel {X : Abi.Ctx} (hX : X.volRanges = []) (I : Open.Image) (s : MachineState)
    (m' : Option DataMem) (accs : List DataAccess) :
    Chop (Abi.EvMatch X) (Open.memLabel I s m' accs).toList [] := by
  cases accs with
  | nil => exact .nil
  | cons a as => exact Chop.cons (b := []) (.mem (accs_none hX _ _)) .nil

theorem id_callIn_match :
    Abi.AbiMatch idX (.callIn 0x401000 [.mk 32 5] [] OI.base.stackLo (Abi.inWitness d1)) (.callIn 0x401000 d1 OI.base.stackLo 0x11010 []) := by
  refine ⟨rfl, rfl, ⟨_, rfl, by decide, ?_⟩, rfl, rfl⟩
  intro i v a hv ha
  match i, hv, ha with
  | 0, hv, ha => cases hv; cases ha; exact .inr ⟨rfl, trivial, by decide⟩
  | _ + 1, hv, _ => simp at hv

theorem id_retOut_match : Abi.AbiMatch idX (.retOut (some (.mk 32 7)) (byte d2.dmem)) (.retOut d2) := by
  refine ⟨⟨_, rfl, ?_⟩, rfl⟩
  rw [show X86Asm.Call.retLocOf (some (.scalar (.int .b4 false))) = .regs [⟨.gpr .rax, 0, 4⟩] from by decide]
  decide

theorem id_retOut_snapshot : ¬ Abi.AbiMatch idX (.retOut (some (.mk 32 7)) fun _ => none) (.retOut d2) := by
  rintro ⟨-, h⟩
  have := congrFun h 0x11000
  rw [show d2.dmem = idMem from rfl, byte_idMem] at this
  simp at this

/-- **The loaded call/return trace, through the ABI relation**: a run of
`id_call_return` whose machine trace chops to the C trace `callIn f [5]`,
`retOut 7` with the return's memory. -/
theorem id_call_return_chop :
    ∃ t tt, Star (Open.lts OI) (Open.init idState) tt t ∧ (Open.lts OI).final t ∧
      Chop (Abi.EvMatch idX) tt [.callIn 0x401000 [.mk 32 5] [] OI.base.stackLo (Abi.inWitness d1), .retOut (some (.mk 32 7)) (byte d2.dmem)] := by
  obtain ⟨t, accs, hs, hf⟩ := id_call_return
  refine ⟨t, _, hs, hf, ?_⟩
  have hX : idX.volRanges = [] := by decide +kernel
  have hm := chop_memLabel hX OI s1 (some d2.dmem) accs
  have h3 : Chop (Abi.EvMatch idX) [.retOut d2] [.retOut (some (.mk 32 7)) (byte d2.dmem)] :=
    Chop.cons (b := [_]) (.one id_retOut_match) .nil
  have happ := hm.append h3
  exact Chop.cons (b := [_]) (.one id_callIn_match) (by simpa using happ)

/-! ### A resolved foreign function, with a call out and its return (PR 21's sixth review)

`id_loaded` has no foreign function, so the boundary's obligations about
them (`extOutside`, `extInj`) hold vacuously. Here a linked program with
one function `f` of ours, `jmp g` (a tail call), and a foreign `.text`
piece defining the function `g`, which the interface calls, satisfies the
whole of `Open.LinkLoaded` (`tc_loaded`, with `declsFit`'s (c) and (e)),
and the open process takes the trace `callIn f`, the `jmp`'s step,
`callOut` at `g`, `extRet` with `9` in `rax`, `retOut` from it
(`tc_call_out`). -/

/-- `jmp g`. -/
def jmpG : Instr := .regular .W64 .W64 (.jmp (.rel (.sub (.label "g") .after_current_instruction)) false) false

/-- The linked program: our `f: jmp g` at `0x401000`, the foreign `g` at
`0x401010`, the external `g` of one argument. -/
def tcL : Linked where
  relro := []
  profile := .exe
  pieces := [{ foreign := false, kind := .text, base := 0x401000, dirs := [⟨.label "f", 0⟩, ⟨.instr jmpG, 5⟩] },
    opaquePiece .text 0x401010 16 [("g", 0)]]
  externs := [("g", 1)]
  exported := []
  envRet := envRetL
  symbols := [{ name := "g" }]

/-- The interface: our unit calls `g`. -/
def tcF : Open.Iface := { extNames := ["g"], objs := [], objAligns := [], vols := [] }

abbrev tcI : Image := tcL.toImageAs .exe ldSt

theorem tc_code : tcI.code = [(0x401000, 0x401020)] ∧ tcI.readOnly = [] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel

theorem tc_addrs : tcL.addr "f" = some (Int64.ofNat 0x401000) ∧ tcL.addr "g" = some (Int64.ofNat 0x401010) ∧
    tcL.addr envRetL = none := by
  decide +kernel

theorem tc_addr (l : Label) : tcI.addr l = tcL.addr l := tcL.addr_eq l

theorem tc_ext_some {g : Label} {n : Nat} (h : tcI.extArity g = some n) : g = "g" ∧ n = 1 := by
  change [("g", 1)].lookup g = some n at h
  simp only [List.lookup_cons, List.lookup_nil] at h
  by_cases e : g = "g"
  · subst e; simp at h; exact ⟨rfl, h.symm⟩
  · have : (g == "g") = false := by simpa using e
    rw [this] at h; cases h

theorem tc_dirs : (dirsAt tcL.exe (Int64.ofNat 0x401000)).map (·.directive) = [.label "f", .instr jmpG] ∧
    (dirsAt tcL.exe (Int64.ofNat 0x401000)).map (·.size) = [0, 5] ∧
    (dirsAt tcL.exe (Int64.ofNat 0x401010)).map (·.directive) = [.label "g", .byteArray ByteArray.empty] := by
  decide +kernel

theorem tc_at : tcL.exe.directivesAtAddress (Int64.ofNat 0x401000) = [⟨.label "f", 0⟩, ⟨.instr jmpG, 5⟩] := by
  rw [dirsAt_eq, sized_eta (dirsAt tcL.exe _), tc_dirs.1, tc_dirs.2.1]; rfl

/-- No instruction at `g`'s address. -/
theorem tc_stub (d : Kraken.Sized Directive) (hd : d ∈ tcL.exe.directivesAtAddress (Int64.ofNat 0x401010))
    (i : Instr) : d.directive ≠ .instr i := by
  intro hi
  rw [dirsAt_eq, sized_eta (dirsAt tcL.exe _), tc_dirs.2.2] at hd
  revert hd; generalize (dirsAt tcL.exe (Int64.ofNat 0x401010)).map (·.size) = ns
  intro hd
  rcases ns with _ | ⟨n₁, _ | ⟨n₂, ns⟩⟩ <;> simp at hd <;> rcases hd with rfl | rfl <;> cases hi

theorem tc_fetch : Fetch tcI (Int64.ofNat 0x401000) := by
  have he : tcI.exe = tcL.exe := rfl
  refine ⟨⟨⟨.instr jmpG, 5⟩, ?_, ⟨_, rfl⟩, by decide⟩, fun d hd i hi => ?_, fun d hd hn => ?_, fun d hd => ?_⟩
  · rw [he, tc_at]; simp
  · rw [he, tc_at] at hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl
    · cases hi
    · decide
  · rw [he, tc_at] at hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl
    · intro _ _ _ _; rfl
    · exact absurd rfl (hn jmpG)
  · rw [he, tc_at] at hd
    rw [tc_code.1]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl <;> decide

theorem tc_intercepted {pc : Int64} (h : Intercepted tcI pc) : pc = Int64.ofNat 0x401010 := by
  rcases h with h | ⟨g, n, hg, h⟩
  · rw [tc_addr, show tcI.envRet = envRetL from rfl, tc_addrs.2.2] at h; cases h
  · obtain ⟨rfl, -⟩ := tc_ext_some hg
    rw [tc_addr, tc_addrs.2.1] at h
    exact (Option.some.inj h).symm

theorem tc_boundary : X64.Boundary tcI where
  stub pc h d hd i := by
    rw [tc_intercepted h] at hd
    exact tc_stub d hd i
  inCode pc h := by
    unfold Image.InCode; rw [tc_code.1, tc_intercepted h]; decide
  arity g n h := by obtain ⟨-, rfl⟩ := tc_ext_some h; decide
  extInj g g' n n' pc h h' _ _ := by rw [(tc_ext_some h).1, (tc_ext_some h').1]
  extRet g n pc h ha := by
    rw [tc_addr, show tcI.envRet = envRetL from rfl, tc_addrs.2.2]; nofun
  entry f pc hf := absurd hf (by simp [tcI, Linked.toImageAs, Linked.toImage, tcL])
  extAddr g n h := by
    obtain ⟨rfl, -⟩ := tc_ext_some h
    exact ⟨_, by rw [tc_addr, tc_addrs.2.1]⟩
  envAddr f hf := absurd hf (by simp [tcI, Linked.toImageAs, Linked.toImage, tcL])
  entryFetch f hf := absurd hf (by simp [tcI, Linked.toImageAs, Linked.toImage, tcL])

/-- **The program is loaded** (`Link.LinkLoaded`). -/
theorem tc_link_loaded : Link.LinkLoaded tcL ldSt idState := by
  have hc := tc_code
  have hs : tcI.guardLo = 0x10000 ∧ tcI.stackLo = 0x11000 ∧ tcI.top = 0x11010 := ⟨rfl, rfl, rfl⟩
  refine ⟨by decide +kernel, VerifiedCC.Target.ImageRuns.imageErrors_of_image0 (by decide +kernel),
    ⟨fun r hr a h1 h2 => ?_, ?_, by rw [hc.1]; exact List.pairwise_singleton _ _,
    fun a h1 h2 => ?_, fun a h1 h2 => ?_, by decide, ?_, fun r hr => .inr ?_, by decide, tc_boundary, ?_, ?_, ⟨?_, by decide, fun a h => ?_⟩, fun r hr => ?_, ⟨by rw [hs.2.1], by rw [hs.2.2]⟩⟩,
    ⟨fun p hp hk => ?_, fun p hp _ hk => ?_, fun p hp _ hk => ?_⟩, by decide +kernel⟩
  · rw [hc.1, List.mem_singleton] at hr; subst hr
    exact idMem_none a (by omega)
  · rw [hc.1]; decide
  · rw [hs.1] at h1; rw [hs.2.1] at h2
    exact idMem_none a (by omega)
  · rw [hs.2.1] at h1; rw [hs.2.2] at h2
    show (byte idMem a).isSome
    rw [byte_idMem, ite_t' (by omega)]; rfl
  · exact idMem_none _ (by omega)
  · rw [hc.1, List.mem_singleton] at hr; subst hr; decide
  · decide +kernel
  · intro d hd l hl
    have : (tcL.exe.program.all fun d => (Directive.usedLabels d.directive).all fun l => (tcL.addr l).isSome) = true := by
      decide +kernel
    have := List.all_eq_true.mp (List.all_eq_true.mp this d hd) l hl
    rw [tc_addr]; exact this
  · rw [hc.1]; decide
  · exact idMem_none a (by omega)
  · rw [hc.2] at hr; cases hr
  all_goals
    simp only [tcL, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> first | exact absurd rfl hk | exact absurd hk (by decide)

abbrev TI : Open.Image := Open.image tcL ldSt tcF

theorem ti_foreignCode : TI.foreignCode = [(0x401010, 0x401020)] := by decide +kernel

/-- **The full open loader assumption holds with a foreign function**
(`Open.LinkLoaded`): every obligation of `Open.Boundary` about the import
`g` is met by its resolved address, not by contradiction. -/
theorem tc_loaded : Open.LinkLoaded tcL ldSt tcF idState where
  link := tc_link_loaded
  boundary :=
    { extOutside := fun a ha => by
        have h1 : TI.foreignFuns = [0x401010] := by decide +kernel
        have h2 : TI.ourText = [(0x401000, 0x401005)] := by decide +kernel
        rw [h1] at ha
        rw [h2]
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        subst ha
        unfold Open.InRanges; decide
      extInj := fun g hg g' hg' _ _ _ => by
        have : TI.extNames = ["g"] := rfl
        rw [this] at hg hg'
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hg hg'
        rw [hg, hg']
      foreignInCode := fun r hr => by
        rw [ti_foreignCode] at hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        subst hr
        rw [show TI.base.code = tcI.code from rfl, tc_code.1]
        decide
      guard := by decide }
  objsFit := by decide +kernel
  volsFit := rfl
  declsFit := by decide +kernel

/-- At the call out: `f` jumped to `g`, the stack as the environment left it. -/
def t2 : MachineState := ⟨d1, Int64.ofNat 0x401010⟩

/-- At the return from `g`: `9` in `rax`, `rsp` above the return slot. -/
def d3 : MachineData := { d1 with regs := { d1.regs with rsp := 0x11010, rax := 9 } }

theorem tc_good : ExeGood TI.base where
  ov := by decide +kernel
  inert c hc hz := by
    have he : TI.base.exe.program = tcL.exe.program := rfl
    have hp : tcL.exe.program = [⟨.label "f", 0⟩, ⟨.instr jmpG, 5⟩, Link.blank 11, ⟨.label "g", 0⟩, Link.blank 16] :=
      rfl
    rw [he, hp] at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl
    · intro _ _ _ _; rfl
    · cases hz
    · cases hz
    · intro _ _ _ _; rfl
    · cases hz
  instrSized c hc i hi := by
    have he : TI.base.exe.program = tcL.exe.program := rfl
    have hp : tcL.exe.program = [⟨.label "f", 0⟩, ⟨.instr jmpG, 5⟩, Link.blank 11, ⟨.label "g", 0⟩, Link.blank 16] :=
      rfl
    rw [he, hp] at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl <;> first | decide | cases hi

/-- The `jmp g` of `f` steps from `s1` to `t2`. -/
theorem jmp_out : Out (TI.base.perms d1.dmem) (Executable.step TI.base.exe s1 .done) (.next t2) := by
  have hc : TI.base.exe.program[1]? = some ⟨.instr jmpG, 5⟩ := rfl
  have hpc : s1.pc = TI.base.exe.addrOf 1 := by decide +kernel
  have h2 : TI.base.exe.addrOf 2 = Int64.ofNat 0x401005 := by decide +kernel
  rw [step_at tc_good hc (by decide) s1 hpc]
  have hcan : TI.base.canExec ⟨s1.pc, TI.base.exe.addrOf (1 + 1)⟩ := by
    rw [show 1 + 1 = 2 from rfl, h2]
    show tcI.canExec _
    unfold Image.canExec; rw [tc_code.1]; decide
  have hl : TI.base.exe.labels.label? "g" = some (Int64.ofNat 0x401010) := (tcL.addr_eq "g").trans tc_addrs.2.1
  have hw : letI := TI.base.exe.labels; letI := TI.base.exe.resolver
      WpF (F := fun _ => False) (Q := (· = t2)) TI.base s1.data.dmem
        (Directive.interp (.instr jmpG) s1.data ⟨s1.pc, TI.base.exe.addrOf (1 + 1)⟩
          (fun d' => .done ⟨d', TI.base.exe.addrOf (1 + 1)⟩) (fun pc d' => .done ⟨d', pc⟩)) := by
    simp only [jmpG, Directive.interp, Instr.interp, WpF, Operation.interp, RelRegOrMem.interp,
      ConstExpr.interp!]
    refine ⟨hcan, ?_⟩
    simp [Int64.ofBitVec_toBitVec, i64_add_sub, Kraken.Labels.label!_of_label? hl, t2, s1]
  obtain ⟨o, ho⟩ := Out.exists (TI.base.perms d1.dmem) _
  have := WpF.out hw ho
  match o, this, ho with
  | .next s', h', ho => rw [← h'.1 s' rfl]; exact ho
  | .fault f, h', _ => exact absurd (h'.2.1 f rfl) id
  | .unimplemented m, h', _ => exact absurd rfl (h'.2.2 m)

theorem ra0_foreign_tc : Open.ForeignRet TI 0 := by
  refine .inr ?_
  unfold Open.EnvCode Open.InRanges; decide +kernel

/-- **A call out and its return from the loaded state** (`tc_call_out`):
the environment calls in at `f` with `5` in `rdi`; `f` jumps to `g`
(the `jmp`'s step, with no data access, is silent), a call out at `g`'s
address with the machine data of the call; `g` returns `9` in `rax` to
the environment's return address, which is the return of `f` to the
environment. -/
theorem tc_call_out :
    ∃ t accs, Star (Open.lts TI) (Open.init idState)
      (.callIn 0x401000 d1 TI.base.stackLo 0x11010 [] :: ((Open.memLabel TI s1 (some t2.data.dmem) accs).toList ++
        [.callOut 0x401010 d1 0x11010, .extRet d3 [], .retOut d3])) t ∧ (Open.lts TI).final t := by
  have hnil : ∀ (b : Nat) (m : DataMem), Open.EnvMem TI b m [] [] m [] := fun _ m =>
    ⟨m, m, fun _ => ⟨fun _ => rfl, fun _ _ => rfl⟩, .nil, fun _ => ⟨fun _ => rfl, fun _ _ => rfl⟩⟩
  have h1 : Open.Step TI (Open.init idState) (some (.callIn 0x401000 d1 TI.base.stackLo 0x11010 []))
      (.run s1 [.env sv1 0] []) :=
    Open.Step.callIn (pc := Int64.ofNat 0x401000) (d' := d1) (ra := 0)
      (by unfold Open.OurCode Open.InRanges; decide +kernel)
      (hnil _ _) (by decide) (by decide) (by decide) ra0_foreign_tc idMem_slot rfl rfl
  obtain ⟨accs, ho⟩ := jmp_out.outA
  have h2 : Open.Step TI (.run s1 [.env sv1 0] []) (Open.memLabel TI s1 (some t2.data.dmem) accs)
      (.run t2 [.env sv1 0] []) := by
    refine Open.Step.exec (s := s1) (s' := t2) ?_ ?_ tc_fetch ho
    · unfold Open.OurCode Open.InRanges; decide +kernel
    · rintro ⟨sv, ra, ctl', h, hpc⟩
      cases h; revert hpc; decide
  have h3 : Open.Step TI (.run t2 [.env sv1 0] []) (some (.callOut 0x401010 d1 0x11010))
      (.wait t2 [.ext (Saved.of d1.regs) 0 (.at t2.pc), .env sv1 0] []) := by
    refine Open.Step.callOut ?_ ?_ idMem_slot (by decide) (by decide)
    · unfold Open.OurCode Open.InRanges; decide +kernel
    · rintro ⟨sv, ra, ctl', h, hpc⟩
      cases h; revert hpc; decide
  have h4 : Open.Step TI (.wait t2 [.ext (Saved.of d1.regs) 0 (.at t2.pc), .env sv1 0] [])
      (some (.extRet d3 [])) (.run ⟨d3, Int64.ofBitVec 0⟩ [.env sv1 0] []) :=
    Open.Step.extRet (d' := d3) (hnil _ _) rfl (by unfold Saved.Holds; decide) (by decide) rfl
  have h5 : Open.Step TI (.run ⟨d3, Int64.ofBitVec 0⟩ [.env sv1 0] []) (some (.retOut d3))
      (.wait ⟨d3, Int64.ofBitVec 0⟩ [] []) :=
    Open.Step.retOut (by decide) (by unfold Saved.Holds; decide) rfl
  exact ⟨_, accs, Star.step (L := Open.lts TI) h1 (Star.step (L := Open.lts TI) h2 (Star.step (L := Open.lts TI) h3
    (Star.step (L := Open.lts TI) h4 (Star.step (L := Open.lts TI) h5 (Star.refl (L := Open.lts TI) _))))), trivial⟩

end VerifiedCC.Compile.OpenLoadedTests
