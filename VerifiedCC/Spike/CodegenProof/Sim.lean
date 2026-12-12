/-
Copyright (c) 2026 the lean-verified-c-compiler contributors.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Spike.CodegenProof.Rel

/-!
# Codegen proof: the simulation relation

The relation between x86 states and flat states:

* `RunRel`: at the start of a statement's code;
* `ExtRel`: at the stub of an external function, with the source still at
  the `ext` statement (the call's event is the next step);
* `RetRel`: at `envRet`, with the source returning to the environment;
* `WaitRel`: both waiting for the environment;
* `Mid i`: in the middle of some code, which runs (within `i` steps, or to
  a guard fault, or stuck where the source is stuck) to a state related by
  one of the first three after the source took its steps (`Next`).

`Setup` collects the static facts about the program, its layout and the
image the proof uses.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace VerifiedCC.Spike.CodegenProof

open VerifiedCC.Sem VerifiedCC.Target VerifiedCC.Target.X64 VerifiedCC.Spike VerifiedCC.Spike.Codegen
open Kraken (WellFormedLayout Layout)

section
variable (fm : FloatModel) (P : Prog) (L : Flat.Layout) (I : Image) (prog : Program) [l : WellFormedLayout prog]
  (exts : List (String × Nat)) (eret : Int64)

/-- Where the code of function `f` sits: its label at `j`, then the
prologue, the body and the epilogue. -/
def FuncAt (f : String) (fn : Func) (j : Nat) : Prop :=
  prog[j]? = some (.label f) ∧ (FrameInfo.of fn).overhead ≤ guardSize ∧ fn.params.length ≤ 6 ∧
  ∃ cp je, paramStores (fctx L.globalAddr (arityOf P) fn) (fn.params.zip argRegs) = .ok cp ∧
    At prog (j + 1) (grow ((FrameInfo.of fn).overhead - 8) ++ zeroSlots (fctx L.globalAddr (arityOf P) fn) ++ cp) ∧
    SAt prog exts (fctx L.globalAddr (arityOf P) fn) fn.body
      (j + 1 + (grow ((FrameInfo.of fn).overhead - 8) ++ zeroSlots (fctx L.globalAddr (arityOf P) fn) ++ cp).length) je ∧
    At prog je (movRaxImm 0 :: retSeq (fctx L.globalAddr (arityOf P) fn))

/-- The static facts the proof uses. -/
structure Setup : Prop where
  good : Good I prog
  stackLo : L.stackLo = I.stackLo
  guard : I.guardLo + guardSize ≤ I.stackLo
  top : I.top < 2 ^ 64
  overhead : ∀ f fn, P.funcs.lookup f = some fn → L.overhead f = (FrameInfo.of fn).overhead
  funcs : ∀ f fn, P.funcs.lookup f = some fn → ∃ j, FuncAt P L prog exts f fn j
  exts : ∀ g n, (g, n) ∈ exts → I.extArity g = some n
  stub : ∀ g n, I.extArity g = some n → ∃ j : Nat, prog[j]? = some (Kraken.Directive.label g)
  stub_inj : ∀ g g' n n', I.extArity g = some n → I.extArity g' = some n' → I.addr g = I.addr g' → g = g'
  envRet : I.addr I.envRet = some eret
  eret_ne : ∀ g n, I.extArity g = some n → I.addr g ≠ some eret
  exported : ∀ f, I.exported f ↔ ∃ fn, P.funcs.lookup f = some fn ∧ fn.exported = true

/-- At the start of the code of statement `s` with continuation `k`. -/
def RunRel (s : Stmt) (k : Flat.FCont) (env : Flat.FLocals) (stk : List Flat.FFrame) (fmem : Flat.FMem)
    (sp : Nat) (m : MachineState) (ctl : List Ctl) : Prop :=
  ∃ c j j', m.pc = prog.toExecutable.addrOf j ∧ SAt prog exts c s j j' ∧ CodeK prog exts c k sp j' ∧
    ActOK P L I c k sp ∧ Dyn P L I prog exts eret c k env stk fmem sp m.data ctl

/-- At the stub of external `f`, about to call out. -/
def ExtRel (x : Var) (f : String) (args : List Expr) (k : Flat.FCont) (env : Flat.FLocals)
    (stk : List Flat.FFrame) (fmem : Flat.FMem) (sp : Nat) (m : MachineState) (ctl : List Ctl) : Prop :=
  ∃ c jr, I.addr f = some m.pc ∧ I.extArity f = some args.length ∧ args.length ≤ 6 ∧
    (argRegs m.data.regs).take args.length = args.map (Flat.evalExpr env) ∧
    (m.data.regs.get64 .rsp).toNat = Flat.frameBase sp - 8 ∧
    Pend P L I prog exts c x k env sp (Saved.of m.data.regs) jr m.data.dmem ∧
    MemRel (Flat.StackReserved (.pending x k env :: stk) sp) fmem m.data.dmem ∧
    m.data.df = false ∧ Glob I m.data.dmem ∧
    Chain P L I prog exts eret k.frame.2 k.base stk ctl m.data.dmem (CSave.of m.data.regs)

/-- At `envRet`, returning `v` to the environment. -/
def RetRel (v : BitVec 64) (stk : List Flat.FFrame) (fmem : Flat.FMem) (sp : Nat) (m : MachineState)
    (ctl : List Ctl) : Prop :=
  ∃ sv ctl', ctl = .env sv :: ctl' ∧ m.pc = eret ∧ m.data.regs.get64 .rax = v ∧ sv.Holds m.data.regs ∧
    m.data.df = false ∧ Glob I m.data.dmem ∧ MemRel (Flat.StackReserved stk sp) fmem m.data.dmem ∧
    Wait P L I prog exts eret stk sp ctl' m.data.dmem

def Bnd : XState → Flat.FState → Prop
  | .run m ctl, .run s k env stk fmem sp => RunRel P L I prog exts eret s k env stk fmem sp m ctl
  | .run m ctl, .ret v stk fmem sp => RetRel P L I prog exts eret v stk fmem sp m ctl
  | _, _ => False

def ExtB : XState → Flat.FState → Prop
  | .run m ctl, .run (.ext x f args) k env stk fmem sp => ExtRel P L I prog exts eret x f args k env stk fmem sp m ctl
  | _, _ => False

/-- The source silently gets stuck. -/
def SilentStuck (s : Flat.FState) : Prop :=
  ∃ s', Star (Flat.lts fm P L) s [] s' ∧ (Flat.lts fm P L).Stuck s'

/-- The machine state `t` is related to a silent successor of `s`. -/
def Next (s : Flat.FState) (t : XState) : Prop :=
  ∃ s', (Plus (Flat.lts fm P L) s [] s' ∧ Bnd P L I prog exts eret t s') ∨
    (Star (Flat.lts fm P L) s [] s' ∧ ExtB P L I prog exts eret t s')

def WaitRel : XState → Flat.FState → Prop
  | .wait m ctl, .wait stk fmem sp => Wait P L I prog exts eret stk sp ctl m.data.dmem ∧
      MemRel (Flat.StackReserved stk sp) fmem m.data.dmem ∧ Glob I m.data.dmem
  | _, _ => False

/-- In the middle of some code. -/
def Mid (i : Nat) (t : XState) (s : Flat.FState) : Prop :=
  ∃ m ctl, t = .run m ctl ∧ ∃ Q stk, Reach I ctl stk Q i m ∧ (stk → SilentStuck fm P L s) ∧
    ∀ m', Q m' → Next fm P L I prog exts eret s (.run m' ctl)

/-- The simulation relation. -/
def Rel (i : Nat) (t : XState) (s : Flat.FState) : Prop :=
  s = .wrong ∨ t = .fault ∨ Mid fm P L I prog exts eret i t s ∨ WaitRel P L I prog exts eret t s

/-- What the boundary lemma provides for the source state `s` at code
index `j`: the source silently reaches undefined behaviour, or the code
runs, from every related machine state, to a `Next` state within a
bound that does not depend on the machine state. -/
def BndOut (s : Flat.FState) (j : Nat) (D : MachineData → List Ctl → Prop) : Prop :=
  SilentUB (Flat.lts fm P L) s ∨ ∃ n, ∀ d ctl, D d ctl →
    Reach I ctl (SilentStuck fm P L s) (fun m' => Next fm P L I prog exts eret s (.run m' ctl)) (n + 1)
      ⟨d, prog.toExecutable.addrOf j⟩

end

/-! ### Basic facts -/

section
variable {fm : FloatModel} {P : Prog} {L : Flat.Layout} {I : Image} {prog : Program} [l : WellFormedLayout prog]
  {exts : List (String × Nat)} {eret : Int64}

theorem Next.of_star {s s' : Flat.FState} {t : XState} (h : Star (Flat.lts fm P L) s [] s')
    (hn : Next fm P L I prog exts eret s' t) : Next fm P L I prog exts eret s t := by
  obtain ⟨s'', h1 | h1⟩ := hn
  · exact ⟨s'', Or.inl ⟨by simpa using h.trans_plus h1.1, h1.2⟩⟩
  · exact ⟨s'', Or.inr ⟨by simpa using h.trans h1.1, h1.2⟩⟩

theorem SilentStuck.of_star {s s' : Flat.FState} (h : Star (Flat.lts fm P L) s [] s')
    (hn : SilentStuck fm P L s') : SilentStuck fm P L s := by
  obtain ⟨s'', h1, h2⟩ := hn
  exact ⟨s'', by simpa using h.trans h1, h2⟩

theorem SilentUB.of_star {s s' : Flat.FState} (h : Star (Flat.lts fm P L) s [] s')
    (hn : SilentUB (Flat.lts fm P L) s') : SilentUB (Flat.lts fm P L) s := by
  obtain ⟨s'', h1, h2⟩ := hn
  exact ⟨s'', by simpa using h.trans h1, h2⟩

theorem Reach.mono_stk {ctl : List Ctl} {stk stk' : Prop} {Q : MachineState → Prop} {n : Nat} {s : MachineState}
    (hs : stk → stk') (h : Reach I ctl stk Q n s) : Reach I ctl stk' Q n s := by
  induction h with
  | done hq => exact .done hq
  | step h₁ _ h₃ ih => exact .step h₁ ih (h₃.imp id hs)

/-- Moving the source state of a `BndOut` back along silent steps. -/
theorem BndOut.of_star {s s' : Flat.FState} {j : Nat} {D : MachineData → List Ctl → Prop}
    (h : Star (Flat.lts fm P L) s [] s') (hb : BndOut fm P L I prog exts eret s' j D) :
    BndOut fm P L I prog exts eret s j D := by
  rcases hb with hb | ⟨n, hb⟩
  · exact Or.inl (SilentUB.of_star h hb)
  · refine Or.inr ⟨n, fun d ctl hd => ?_⟩
    exact ((hb d ctl hd).mono (fun _ hq => hq.of_star h) (Nat.le_refl _)).mono_stk (SilentStuck.of_star h)

theorem star_one {s s' : Flat.FState} (h : Flat.Step fm P L s none s') : Star (Flat.lts fm P L) s [] s' :=
  Star.single (L := Flat.lts fm P L) h

theorem plus_one {s s' : Flat.FState} (h : Flat.Step fm P L s none s') : Plus (Flat.lts fm P L) s [] s' :=
  by simpa using Plus.step (L := Flat.lts fm P L) h (Star.refl _)

theorem silentUB_wrong {s : Flat.FState} (h : Flat.Step fm P L s none .wrong) : SilentUB (Flat.lts fm P L) s :=
  ⟨.wrong, star_one h, trivial⟩

end

end VerifiedCC.Spike.CodegenProof
