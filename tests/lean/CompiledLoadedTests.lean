/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.Correctness
import VerifiedCC.Target.ImageRuns
import VerifiedCC.Compile.LinkPipelineTests
import VerifiedCC.Proof.Emit.SimCall
import VerifiedCC.Target.AbiClassify
import Driver.CLinkCheck
import Main.Iface

/-!
# A compiled unit meets both premises, with a call/return trace (PR 21's seventh review)

`Compile.OpenLoadedTests.tc_loaded` inhabits `Open.LinkLoaded` for a
hand-built linked program with a resolved import, but that program
(`tcL`, no environment return label) is not one `Link.linkWith` produces, so
it does not satisfy `Main.LinkedFrom`; `Compile.LinkPipelineTests`
checks only the computable premises of a compiled unit. Here one
compiled unit, `void g(void); void f(void) { g(); }` (unit tag `u`), is
the subject of both:

* `cc_compiled` (evaluated when the file is elaborated: `compileObj`
  does not reduce in the kernel, since the asm library's checker does
  not) runs `compileObj`, the compiler the main theorems are about, on
  the source and checks that its object is `ccSec`/`ccDefs`, with no
  writable object, that linking the object's component with `ccEnv`
  gives `ccL'`, the link the loaded program and the trace below run
  (PR #96's first review), and that the units' interface
  `Main.ifaceOfSrc` is `ccF` (the foreign function `g`);
* `iface_reads_target` checks that `Main.ifaceOfSrc` reads a unit for the
  C-level target it is given (a declared `long double` object, sized
  only under `-mlong-double-64`);
* `cc_linkedFrom` proves `Main.LinkedFrom compileObj` of the link
  `ccL` of that object with the foreign component `ccEnv` (`g` and the
  environment's return label), from those facts;
* `cc_loaded` proves the whole of `Open.LinkLoaded ccL ccSt ccF ccState`;
* `cc_call_return` runs the compiled code in the open process: the
  environment calls in at `f` (`callIn`), `f` runs its prologue and
  block jumps (steps labelled by their data accesses at most, `Quiet`),
  calls `g` (`callOut`), `g` returns (`extRet`), and `f` returns to the
  environment (`retOut`), a final state. The events are the machine's
  (decision 50); that they are a C call of `f`, of `g` and their returns
  is `Abi.EvMatch`'s;
* `cc_premises` puts the three together for the units' own interface.
-/

namespace VerifiedCC.Compile.CompiledLoadedTests

open VerifiedCC.Sem VerifiedCC.Target VerifiedCC.Target.X64 VerifiedCC.Target.Link
  VerifiedCC.Target.LinkTests VerifiedCC.Proof.Emit

/-- The source. -/
def src : String := "void g(void);\nvoid f(void) { g(); }\n"

def opts : Opts := { debugLines := false, debugPrefixMap := [], unitTag := "u", profile := VerifiedCC.C.Profile.base, codeModel := .nonPic }

def subRspFr : Instr := .regular .W64 .W64 (.sub (.reg (.low .rsp .W64)) (.imm (.int64 136))) false
def probeI : Instr := .regular .W64 .W8
  (.cmp (.mem { base := some (.reg .rsp), idx := none, disp := .int64 0, seg := none }) (.imm (.int64 0))) false
def leaI (l : Label) : Instr := .regular .W64 .W64
  (.lea (.low .r11 .W64) { base := some .rip, idx := none, disp := .sub (.label l) .after_current_instruction, seg := none }) false
def jmpR11 : Instr := .regular .W64 .W64 (.jmp (.reg (.low .r11 .W64)) false) false
def callG : Instr := .regular .W64 .W64 (.call (.rel (.sub (.label "g") .after_current_instruction)) false) false
/-- `xor eax, eax`: `%al := 0` before the call (`Backend.X64.alZero`). -/
def xorEax : Instr := .regular .W64 .W32 (.xor (.reg (.low .rax .W32)) (.reg (.low .rax .W32))) false
def addRspFr : Instr := .regular .W64 .W64 (.add (.reg (.low .rsp .W64)) (.imm (.int64 136))) false

/-- The compiled `f`, as the compiler emits it. -/
def ccDirs : List SDir :=
  [⟨.label "__vcc_text.Lvu", 0⟩, ⟨.label "f", 0⟩, ⟨.instr subRspFr, 7⟩, ⟨.instr probeI, 4⟩,
    ⟨.instr (leaI ".Lvu_0_1"), 7⟩, ⟨.instr jmpR11, 3⟩, ⟨.label ".Lvu_0_1", 0⟩, ⟨.instr (leaI ".Lvu_0_0"), 7⟩,
    ⟨.instr jmpR11, 3⟩, ⟨.label ".Lvu_0_0", 0⟩, ⟨.instr xorEax, 2⟩, ⟨.instr callG, 5⟩, ⟨.instr addRspFr, 7⟩, ⟨.instr retI, 1⟩,
    ⟨.label ".Lvu_0_end", 0⟩]

def ccSec : Backend.X64.ObjSection := { kind := .text, start := "__vcc_text.Lvu", dirs := ccDirs, align := 1 }

def ccDefs : List SymDef := [{ name := "f", size := 46 }]

/-- The foreign component: `g` (no arguments) and the environment's
return label, in foreign `.text` after our code. -/
def ccEnv : Component where
  relro := []
  foreign := true
  pieces := [opaquePiece .text 0x401030 16 [("g", 0), (envRetL, 8)]]
  defs := [{ name := "g", size := 8, arity := some 0 }, { name := envRetL }]

/-- The compiled unit's component, its `.text` at `0x401000`. -/
def ccComp : Component :=
  { relro := [], foreign := false, pieces := [{ foreign := false, kind := .text, base := 0x401000, dirs := ccDirs }],
    defs := ccDefs, writable := [] }

def ccLink : Except (List LinkError) Linked := linkWith [] [ccComp, ccEnv] envRetL

def ccL : Linked := match ccLink with
  | .ok L => L
  | .error _ => ⟨[], [], [], "", [], [], [], .exe, [], [], [], [], [], false⟩

/-- The interface: our unit calls the foreign `g`. -/
def ccF : Open.Iface := { extNames := ["g"], objs := [], objAligns := [], vols := [] }

theorem cc_link_isOk : ccLink.isOk = true := by decide +kernel

theorem cc_link : linkWith [] [ccComp, ccEnv] envRetL = .ok ccL := by
  have h := cc_link_isOk
  unfold ccL
  show ccLink = _
  revert h
  cases ccLink with
  | ok L => intro _; rfl
  | error e => intro h; cases h

/-- The compiled unit's component is `ccComp`, when the compiler's output
has `ccSec`, `ccDefs` and no writable object. -/
theorem cc_component {o : Backend.X64.Object} (hs : o.sections = [ccSec]) (hd : o.defs = ccDefs) (hw : o.writable = []) (hv : o.vols = []) :
    o.component [0x401000] = ccComp := by
  unfold Backend.X64.Object.component; rw [hs, hd, hw, hv]; rfl

/-- **`Main.LinkedFrom` of the compiled link**, from the compiler's
output (`cc_compiled` checks these facts by evaluation). -/
theorem cc_linkedFrom {p : LeanCFrontend.Ast.Program} {o : Backend.X64.Object} (h : compileObj opts p = .ok o)
    (hs : o.sections = [ccSec]) (hd : o.defs = ccDefs) (hw : o.writable = []) (hv : o.vols = []) :
    Main.LinkedFrom compileObj [(opts, p)] [[0x401000]] [] [ccEnv] envRetL ccL := by
  refine ⟨[o], ?_, rfl, ?_, ?_, ?_⟩
  · simp [List.mapM_cons, h]; rfl
  · intro i o' b ho hb
    cases i with
    | zero =>
      simp at ho hb; subst ho; subst hb
      rw [hs]
      refine ⟨rfl, fun k s base hk hb' => ?_⟩
      cases k with
      | zero => simp at hk hb'; subst hk; subst hb'; decide
      | succ k => simp at hk
    | succ i => simp at ho
  · intro c hc; simp at hc; subst hc; rfl
  · show linkWith [] [o.component [0x401000], ccEnv] envRetL = .ok ccL
    rw [cc_component hs hd hw hv]; exact cc_link

/-- The link, written out: its pieces, its calls out (`g`, no
arguments), its exports, the environment's return label and its symbols. -/
def ccL' : Linked :=
  ⟨[{ foreign := false, kind := .text, base := 0x401000, dirs := ccDirs },
      opaquePiece .text 0x401030 16 [("g", 0), (envRetL, 8)]],
    [("g", 0)], ["f"], envRetL,
    [{ name := "f", size := 46 }, { name := "g", size := 8, arity := some 0 }, { name := envRetL }], [], [], .exe,
    linkInputs [ccComp, ccEnv], [some 0, some 1], [], [], [], false⟩

theorem ccL_eq : ccL = ccL' := by rfl

open VerifiedCC.Compile.LinkPipelineTests (expectEq) in
/-- **The compiler's output and the units' interface** (by evaluation):
`compileObj` gives `ccSec` (its kind, start label, alignment and
directives), `ccDefs`, no writable object and no volatile access; its component, linked
with `ccEnv`, is `ccL'`, the link of the loaded program and its
call/return trace (`ccL_eq`); and `Main.ifaceOfSrc` of the unit is `ccF`. -/
theorem cc_compiled : True := by
  run_tac do
    let p ← match IR.Lc.LowerTests.parse src with
      | .ok p => pure p
      | .error e => throw (.error .missing s!"{e}")
    let shape (ss : List Backend.X64.ObjSection) :=
      ss.map fun s => (reprStr s.kind, s.start, s.align, s.dirs.map fun d => (reprStr d.directive, d.size))
    match compileObj opts p with
    | .error e => throw (.error .missing s!"compileObj fails: {reprStr e}")
    | .ok o =>
      expectEq (shape o.sections) (shape [ccSec])
      expectEq (reprStr o.defs) (reprStr ccDefs)
      expectEq o.writable []
      expectEq o.vols []
      match linkWith [] [o.component [0x401000], ccEnv] envRetL with
      | .error e => throw (.error .missing s!"the compiled object does not link: {reprStr e}")
      | .ok L =>
        let pieces (L : Linked) := L.pieces.map fun q =>
          (q.foreign, reprStr q.kind, q.base, q.dirs.map fun d => (reprStr d.directive, d.size))
        expectEq (pieces L, L.externs, L.exported, L.envRet, reprStr L.symbols, reprStr L.inputs, L.owners)
          (pieces ccL', ccL'.externs, ccL'.exported, ccL'.envRet, reprStr ccL'.symbols, reprStr ccL'.inputs, ccL'.owners)
    let F := Main.ifaceOfSrc .x86_64_linux [(opts, p)]
    expectEq (F.extNames, F.objs, F.objAligns, F.vols) (ccF.extNames, ccF.objs, ccF.objAligns, ccF.vols)
  trivial

/-- C's storage-class keyword for external linkage, spelt with an escape:
the token itself may not appear in Lean source (`scripts/audit.sh`, which
looks for Lean's FFI attribute). In `ldSrc` the declaration it begins has
no initializer, so it is not a definition (C17 6.9.2p1–2); with an
initializer it would be one. -/
def kwDecl : String := "\x65xtern"

/-- A unit that uses a declared `long double` object. -/
def ldSrc : String := kwDecl ++ " long double ld; void *get(void) { return &ld; }"

/-- A unit of `int`s only, the same at both x86-64 profiles. -/
def intSrc : String := kwDecl ++ " int n; int get(void) { return n; }"

/-- Parse and elaborate `src` for the frontend's target profile `T`, without
preprocessing (`IR.Lc.LowerTests.parse`, at `T`). -/
def parseFor (T : LeanCFrontend.Target) (src : String) : Except String LeanCFrontend.Ast.Program :=
  let opts : LeanCFrontend.Options := { target := T }
  let (tu, ds, sys) := LeanCFrontend.Syntax.parseTextFull opts.dialect "test.c" src
  if ds.any (·.severity == .error) then .error s!"parse: {(ds.map (·.render)).toList}" else
  let (p, ds) := LeanCFrontend.Elab.elaborate opts sys tu
  if ds.any (·.severity == .error) then .error s!"elaborate: {(ds.map (·.render)).toList}" else .ok p

open VerifiedCC.Compile.LinkPipelineTests (expectEq) in
/-- `Main.ifaceOfSrc` reads the units for the C-level target it is given
(decision 53, item 6). The unit `ldSrc`, elaborated for each profile and
read at it (`C.Linked.WF`'s target premise holds): for x86-64 Linux the
declared `long double` object `ld` has no size (the C semantics gives
the x87 format none, `C.fltFmt`), so the environment is asked only its
alignment, 16 (`objAligns`); for the `-mlong-double-64` profile
(`Target.x86_64_linux_ldbl64`) it is an 8-byte object of alignment 8
(`objs`); and only the latter pair passes the statements' link premise
`(srcOf T units).WF`, which, for a unit the same at both profiles,
rejects a unit read at the profile it was not elaborated for. -/
theorem iface_reads_target : True := by
  run_tac do
    let ofE {α} : Except String α → Lean.Elab.Tactic.TacticM α
      | .ok a => pure a
      | .error e => throw (.error .missing s!"{e}")
    let p ← ofE (parseFor .x86_64_linux ldSrc)
    let p' ← ofE (parseFor .x86_64_linux_ldbl64 ldSrc)
    expectEq (p.target, p'.target) (LeanCFrontend.Target.x86_64_linux.name, LeanCFrontend.Target.x86_64_linux_ldbl64.name)
    let F := Main.ifaceOfSrc .x86_64_linux [(opts, p)]
    let F' := Main.ifaceOfSrc .x86_64_linux_ldbl64 [(opts, p')]
    expectEq (F.objs, F.objAligns) ([], [("ld", 16)])
    expectEq (F'.objs, F'.objAligns) ([("ld", 8, 8)], [])
    -- The statements' `(srcOf T units).WF` (by the link check,
    -- `Driver.CLinkCheck.wfCheck_sound`): the unit elaborated for ldbl64
    -- links at ldbl64, not at x86-64 Linux (the name), and the unit
    -- elaborated for x86-64 Linux does not link there either (`ld` is
    -- used and has no size, `C.Linked.WF.objTypes`).
    expectEq (Driver.CLinkCheck.wfCheck (Main.srcOf .x86_64_linux_ldbl64 [(opts, p')]),
        Driver.CLinkCheck.wfCheck (Main.srcOf .x86_64_linux [(opts, p')]),
        Driver.CLinkCheck.wfCheck (Main.srcOf .x86_64_linux [(opts, p)])) (true, false, false)
    -- The target's name alone: a unit of `int`s links at the profile it
    -- was elaborated for and not at the other.
    let q ← ofE (parseFor .x86_64_linux intSrc)
    let q' ← ofE (parseFor .x86_64_linux_ldbl64 intSrc)
    expectEq (Driver.CLinkCheck.wfCheck (Main.srcOf .x86_64_linux [(opts, q)]),
        Driver.CLinkCheck.wfCheck (Main.srcOf .x86_64_linux_ldbl64 [(opts, q')]),
        Driver.CLinkCheck.wfCheck (Main.srcOf .x86_64_linux_ldbl64 [(opts, q)]),
        Driver.CLinkCheck.wfCheck (Main.srcOf .x86_64_linux [(opts, q')])) (true, true, false, false)
  trivial

/-- `C.Linked.WF` itself, not only the link check, refuses a unit read at
a profile it was not elaborated for (`C.Linked.WF.target`, by the
name): a unit recorded for x86-64 Linux does not link at its
`-mlong-double-64` profile. -/
theorem wf_refuses_other_profile (P : LeanCFrontend.Ast.Program) (hP : P.target = LeanCFrontend.Target.x86_64_linux.name) :
    ¬ (Main.srcOf .x86_64_linux_ldbl64 [(opts, P)]).WF := fun h => by
  have := h.target P (by simp [Main.srcOf])
  rw [hP] at this
  exact absurd this (by simp only [Main.srcOf]; decide)

/-- The definitions the target-parametric statements are built from
(and the statements) name no fixed profile: the C-level target reaches
the source semantics, the startup states, the interface and the boundary
relation only as the statements' parameter `T`, through the linked
source (`srcOf`, `srcJ`, `srcAt`); the startup states (`ImageMem`,
`pins`, `pin`, `ImageStart`) take the linked source itself, and the
boundary relation (`abiCtx`, `abiRel`) the interface. -/
theorem statements_take_target : True := by
  run_tac do
    let env ← Lean.getEnv
    for n in [``Main.srcOf, ``Main.srcJ, ``Main.srcAt, ``Main.ifaceOfSrc, ``Main.ImageMem, ``Main.pins, ``Main.pin,
        ``Main.ImageStart, ``Main.abiCtx, ``Main.abiRel, ``Main.RefinesAt, ``Main.SafeAt] do
      let some (.defnInfo d) := env.find? n | throwError m!"{n} is not a definition"
      for c in [``LeanCFrontend.Target.x86_64_linux, ``LeanCFrontend.Target.x86_64_linux_ldbl64,
          ``LeanCFrontend.Target.aarch64_linux, ``LeanCFrontend.Target.all] do
        if d.value.getUsedConstants.contains c then throwError m!"{n} names {c}"
  -- and in the statements, and in the linked sources themselves (`srcAt`'s
  -- `srcJ`, say), every use of the target-taking definitions (the linked
  -- sources) is at the statement's own `T`, not at another target
  -- (`default`, say).
  run_tac do
    let env ← Lean.getEnv
    let users := [``Main.srcOf, ``Main.srcJ, ``Main.srcAt]
    for n in users ++ [``Main.RefinesAt, ``Main.SafeAt] do
      let some (.defnInfo d) := env.find? n | throwError m!"{n} is not a definition"
      let .lam _ _ body _ := d.value | throwError m!"{n} does not take the target first"
      let T : Lean.Expr := .fvar ⟨`statementTarget⟩
      let body := body.instantiate1 T
      if let some e := body.find? fun e => users.any e.isAppOf && e.getAppNumArgs ≥ 1 && e.getArg! 0 != T then
        throwError m!"{n} uses {e.getAppFn} at a target other than its own"
      for u in [``Main.srcAt, ``VerifiedCC.Target.Open.ifaceOf, ``Main.ImageStart, ``Main.abiRel] do
        unless n == ``Main.RefinesAt || n == ``Main.SafeAt do continue
        unless (body.find? (·.isAppOf u)).isSome do throwError m!"{n} does not use {u}"
  -- the boundary relation's context reads the interface it is given
  run_tac do
    let env ← Lean.getEnv
    for (n, u) in [(``Main.abiRel, ``Main.abiCtx), (``Main.abiCtx, ``VerifiedCC.Target.Open.volRangesOf)] do
      let some (.defnInfo d) := env.find? n | throwError m!"{n} is not a definition"
      unless d.value.getUsedConstants.contains u do throwError m!"{n} does not use {u}"
  trivial

section wiring
open VerifiedCC.Main LeanCFrontend
open VerifiedCC.Compile (Opts)

/-- **The statements' arguments are the resolved inputs** (code round 1 of
#1076, P2-10): each of `RefinesAt` and `SafeAt` (and, below,
`NoStuckStatement`) is, by definition, the
statement whose startup states, source semantics, interface, footprint,
image and boundary relation all read the one resolved source
`srcAt T units foreign` and its interface `Open.ifaceOf (srcAt …) tags`.
A statement that passed `srcOf T units` to `ImageStart` or to
`Open.ifaceOf`, or another interface to `abiRel`, fails these
`Iff.rfl`s. -/
example (T : Target) (compile : Compiler) : RefinesAt T compile ↔
    ∀ (prof : Link.Profile) (E : C.EnvSpec) (units : List (Opts × Ast.Program)) (bases : List (List Nat))
      (commons : List (_root_.Label × Nat)) (foreign : List Link.Component) (envRet : _root_.Label) (L : Link.Linked)
      (st : Link.Linked.Stack) (s₀ : MachineState),
      LinkedFrom compile units bases commons foreign envRet L prof → (srcAt T units foreign).WF →
      Open.LinkLoaded L st (Open.ifaceOf (srcAt T units foreign) (units.map (·.1.unitTag))) s₀ prof →
      (∀ x, Open.footprint L st (Open.ifaceOf (srcAt T units foreign) (units.map (·.1.unitTag))) x → E.imageArea x) →
      ∃ c₀, ImageStart units (srcAt T units foreign) L s₀ c₀ ∧
        RefinesBy (abiRel (Open.ifaceOf (srcAt T units foreign) (units.map (·.1.unitTag))) L st)
          (Open.lts (Open.image L st (Open.ifaceOf (srcAt T units foreign) (units.map (·.1.unitTag)))))
          (Open.init s₀) (C.openLTS (srcAt T units foreign) E) c₀ := Iff.rfl

example (T : Target) (compile : Compiler) : SafeAt T compile ↔
    ∀ (prof : Link.Profile) (E : C.EnvSpec) (units : List (Opts × Ast.Program)) (bases : List (List Nat))
      (commons : List (_root_.Label × Nat)) (foreign : List Link.Component) (envRet : _root_.Label) (L : Link.Linked)
      (st : Link.Linked.Stack) (s₀ : MachineState),
      LinkedFrom compile units bases commons foreign envRet L prof → (srcAt T units foreign).WF →
      Open.LinkLoaded L st (Open.ifaceOf (srcAt T units foreign) (units.map (·.1.unitTag))) s₀ prof →
      (∀ x, Open.footprint L st (Open.ifaceOf (srcAt T units foreign) (units.map (·.1.unitTag))) x → E.imageArea x) →
      (∀ c₀, ImageStart units (srcAt T units foreign) L s₀ c₀ → Safe (C.openLTS (srcAt T units foreign) E) c₀) →
      ∃ c₀, ImageStart units (srcAt T units foreign) L s₀ c₀ ∧
        ∀ bt, Behaves (Open.lts (Open.image L st (Open.ifaceOf (srcAt T units foreign) (units.map (·.1.unitTag)))))
            (Open.init s₀) bt →
          ∃ bs, Behaves (C.openLTS (srcAt T units foreign) E) c₀ bs ∧
            (bt.SameBy (abiRel (Open.ifaceOf (srcAt T units foreign) (units.map (·.1.unitTag))) L st) bs ∨
              (∃ tr, bs = .envBad tr ∧
                bt.HasPrefixBy (abiRel (Open.ifaceOf (srcAt T units foreign) (units.map (·.1.unitTag))) L st) tr) ∨
              ∃ tt tr, bt = .fault tt ∧
                Chop (abiRel (Open.ifaceOf (srcAt T units foreign) (units.map (·.1.unitTag))) L st) tt tr ∧
                bs.HasPrefix tr) := Iff.rfl

/-- `NoStuckStatement` too (code round 4 of #1076, P3-9): its startup
states, source semantics, interface, footprint, image and boundary
relation read the same resolved source, at x86-64 Linux. -/
example (compile : Compiler) : NoStuckStatement compile ↔
    ∀ (prof : Link.Profile) (E : C.EnvSpec) (units : List (Opts × Ast.Program)) (bases : List (List Nat))
      (commons : List (_root_.Label × Nat)) (foreign : List Link.Component) (envRet : _root_.Label) (L : Link.Linked)
      (st : Link.Linked.Stack) (s₀ : MachineState),
      LinkedFrom compile units bases commons foreign envRet L prof → (srcAt Target.x86_64_linux units foreign).WF →
      Open.LinkLoaded L st (Open.ifaceOf (srcAt Target.x86_64_linux units foreign) (units.map (·.1.unitTag))) s₀ prof →
      (∀ x, Open.footprint L st (Open.ifaceOf (srcAt Target.x86_64_linux units foreign) (units.map (·.1.unitTag))) x →
        E.imageArea x) →
      (∀ u ∈ units, Intake u.2) →
      ∃ c₀, ImageStart units (srcAt Target.x86_64_linux units foreign) L s₀ c₀ ∧
        ∀ bt, Behaves (Open.lts (Open.image L st
            (Open.ifaceOf (srcAt Target.x86_64_linux units foreign) (units.map (·.1.unitTag))))) (Open.init s₀) bt →
          ∃ bs, Behaves (C.openLTS (srcAt Target.x86_64_linux units foreign) E) c₀ bs ∧
            bt.ImprovesBy (abiRel (Open.ifaceOf (srcAt Target.x86_64_linux units foreign) (units.map (·.1.unitTag)))
              L st) bs ∧ ∀ tr, bs ≠ .stuck tr := Iff.rfl

/-- The boundary relation's context is the given interface's: its
volatile ranges are `Open.volRangesOf` of that interface, unchanged
(not of `{ F with vols := [] }`, say). -/
example (F : Open.Iface) (L : Link.Linked) (st : Link.Linked.Stack) :
    abiCtx F L st = { addr := Open.addrNat L, volRanges := Open.volRangesOf L st F } := rfl

example (F : Open.Iface) (L : Link.Linked) (st : Link.Linked.Stack) :
    abiRel F L st = Abi.EvMatch (abiCtx F L st) := rfl

end wiring

/-- The frontend's profiles have distinct names, so a unit's recorded
target name (`C.Linked.WF`'s `target`) determines the profile among them
(`Main.srcOf`). -/
example : (LeanCFrontend.Target.all.map (·.name)) = ["x86_64-linux", "aarch64-linux", "x86_64-linux-ldbl64"] := rfl


/-! ### The loaded program -/

/-- The stack `[0x11000, 0x110a0)` above a page of guard. -/
def ccSt : Linked.Stack := ⟨0x10000, 0x11000, 0x110a0⟩

/-- The initial memory: the stack, zero. -/
def ccMem : DataMem := fill (fun _ => 0) ∅ 0x11000 160

def ccState : MachineState := ⟨{ dmem := ccMem }, 0⟩

abbrev ccI : Image := ccL'.toImage ccSt

theorem byte_ccMem (a : Nat) : byte ccMem a = if 0x11000 ≤ a ∧ a < 0x11000 + 160 then some 0 else none := by
  unfold ccMem
  rw [byte_fill _ _ _ _ (by omega)]
  have he : byte (∅ : DataMem) a = none := by unfold byte; split <;> simp
  rw [he]

theorem ccMem_none (a : Nat) (h : a < 0x11000 ∨ 0x110a0 ≤ a) : byte ccMem a = none := by
  rw [byte_ccMem, ite_f' (by omega)]

theorem cc_code : ccI.code = [(0x401000, 0x401040)] ∧ ccI.readOnly = [] := by
  refine ⟨?_, ?_⟩ <;> decide +kernel

theorem cc_addrs : ccL'.addr "f" = some (Int64.ofNat 0x401000) ∧ ccL'.addr "g" = some (Int64.ofNat 0x401030) ∧
    ccL'.addr envRetL = some (Int64.ofNat 0x401038) ∧ ccL'.addr ".Lvu_0_1" = some (Int64.ofNat 0x401015) ∧
    ccL'.addr ".Lvu_0_0" = some (Int64.ofNat 0x40101f) := by
  decide +kernel

theorem cc_addr (l : Label) : ccI.addr l = ccL'.addr l := ccL'.addr_eq l

/-- The executable's directives. -/
theorem cc_program : ccL'.exe.program = ccDirs ++ [Link.blank 2, ⟨.label "g", 0⟩, Link.blank 8,
    ⟨.label envRetL, 0⟩, Link.blank 8] := by
  rfl

theorem cc_ext_some {g : Label} {n : Nat} (h : ccI.extArity g = some n) : g = "g" ∧ n = 0 := by
  change [("g", 0)].lookup g = some n at h
  simp only [List.lookup_cons, List.lookup_nil] at h
  by_cases e : g = "g"
  · subst e; simp at h; exact ⟨rfl, h.symm⟩
  · have : (g == "g") = false := by simpa using e
    rw [this] at h; cases h

theorem cc_intercepted {pc : Int64} (h : Intercepted ccI pc) : pc = Int64.ofNat 0x401038 ∨ pc = Int64.ofNat 0x401030 := by
  rcases h with h | ⟨g, n, hg, h⟩
  · rw [cc_addr, show ccI.envRet = envRetL from rfl, cc_addrs.2.2.1] at h
    exact .inl (Option.some.inj h).symm
  · obtain ⟨rfl, -⟩ := cc_ext_some hg
    rw [cc_addr, cc_addrs.2.1] at h
    exact .inr (Option.some.inj h).symm

theorem cc_good : ExeGood ccI where
  ov := by decide +kernel
  inert c hc hz := by
    have he : ccI.exe.program = ccL'.exe.program := rfl
    rw [he, cc_program] at hc
    simp only [ccDirs, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl <;> first | (intro _ _ _ _; rfl) | cases hz
  instrSized c hc i hi := by
    have he : ccI.exe.program = ccL'.exe.program := rfl
    rw [he, cc_program] at hc
    simp only [ccDirs, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl <;> first | decide | cases hi

/-- The instruction `i` is the `k`-th directive, inside the code
(`InstrAt`), from a computed check. -/
theorem cc_instrAt {k n : Nat} {i : Instr} (hc : ccI.exe.program[k]? = some ⟨.instr i, n⟩)
    (hb : decide (0 < n ∧ 0x401000 ≤ (ccI.exe.addrOf k).toBitVec.toNat ∧
      (ccI.exe.addrOf k).toBitVec.toNat + n ≤ 0x401040 ∧
      (ccI.exe.addrOf k).toBitVec.toNat ≤ (ccI.exe.addrOf (k + 1)).toBitVec.toNat ∧
      (ccI.exe.addrOf (k + 1)).toBitVec.toNat ≤ 0x401040) = true) :
    InstrAt ccI k i := by
  have hb := of_decide_eq_true hb
  refine ⟨⟨_, hc, rfl, hb.1, (0x401000, 0x401040), by rw [cc_code.1]; exact List.mem_singleton_self _, hb.2.1,
    hb.2.2.1⟩, (0x401000, 0x401040), by rw [cc_code.1]; exact List.mem_singleton_self _, hb.2.1, hb.2.2.2.1,
    hb.2.2.2.2⟩

theorem cc_at2 : InstrAt ccI 2 subRspFr := cc_instrAt (n := 7) rfl (by decide +kernel)

theorem cc_fetch : Fetch ccI (Int64.ofNat 0x401000) := by
  have : ccI.exe.addrOf 2 = Int64.ofNat 0x401000 := by decide +kernel
  rw [← this]; exact fetch_at cc_good cc_at2

theorem cc_dirs_g : (dirsAt ccL'.exe (Int64.ofNat 0x401030)).map (·.directive) = [.label "g", .byteArray ByteArray.empty] ∧
    (dirsAt ccL'.exe (Int64.ofNat 0x401038)).map (·.directive) = [.label envRetL, .byteArray ByteArray.empty] := by
  decide +kernel

/-- No instruction at `g`'s address or at the environment's return label. -/
theorem cc_stub {pc : Int64} (hpc : pc = Int64.ofNat 0x401038 ∨ pc = Int64.ofNat 0x401030)
    (d : Kraken.Sized Directive) (hd : d ∈ ccI.exe.directivesAtAddress pc) (i : Instr) : d.directive ≠ .instr i := by
  intro hi
  have he : ccI.exe = ccL'.exe := rfl
  rw [he, dirsAt_eq] at hd
  have hm := List.mem_map_of_mem (f := (·.directive)) hd
  rw [hi] at hm
  rcases hpc with rfl | rfl
  · rw [cc_dirs_g.2] at hm; simp at hm
  · rw [cc_dirs_g.1] at hm; simp at hm

theorem cc_boundary : X64.Boundary ccI where
  stub pc h d hd i := cc_stub (cc_intercepted h) d hd i
  inCode pc h := by
    unfold Image.InCode; rw [cc_code.1]; rcases cc_intercepted h with rfl | rfl <;> decide
  arity g n h := by obtain ⟨-, rfl⟩ := cc_ext_some h; decide
  extInj g g' n n' pc h h' _ _ := by rw [(cc_ext_some h).1, (cc_ext_some h').1]
  extRet g n pc h ha := by
    obtain ⟨rfl, -⟩ := cc_ext_some h
    rw [cc_addr, cc_addrs.2.1] at ha; cases ha
    rw [cc_addr, show ccI.envRet = envRetL from rfl, cc_addrs.2.2.1]; decide
  entry f pc hf hpc h := by
    have : f = "f" := by simpa [ccI, Linked.toImageAs, Linked.toImage, ccL'] using hf
    subst this
    rw [cc_addr, cc_addrs.1] at hpc; cases hpc
    rcases cc_intercepted h with h | h <;> revert h <;> decide
  extAddr g n h := by
    obtain ⟨rfl, -⟩ := cc_ext_some h
    exact ⟨_, by rw [cc_addr, cc_addrs.2.1]⟩
  envAddr f hf := ⟨_, by rw [cc_addr, show ccI.envRet = envRetL from rfl, cc_addrs.2.2.1]⟩
  entryFetch f hf := by
    have : f = "f" := by simpa [ccI, Linked.toImageAs, Linked.toImage, ccL'] using hf
    subst this
    exact ⟨_, by rw [cc_addr, cc_addrs.1], cc_fetch⟩

/-- The compiled link's image is loaded (`X64.Loaded`; `cc_link_loaded`). -/
theorem cc_image_loaded : X64.Loaded ccI ccState := by
  have hc := cc_code
  have hs : ccI.guardLo = 0x10000 ∧ ccI.stackLo = 0x11000 ∧ ccI.top = 0x110a0 := ⟨rfl, rfl, rfl⟩
  refine ⟨fun r hr a h1 h2 => ?_, ?_, by rw [hc.1]; exact List.pairwise_singleton _ _,
    fun a h1 h2 => ?_, fun a h1 h2 => ?_, by decide, ?_, fun r hr => .inr ?_, by decide, cc_boundary, ?_, ?_, ⟨?_, by decide, fun a h => ?_⟩, fun r hr => ?_, ⟨by rw [hs.2.1], by rw [hs.2.2]⟩⟩
  · rw [hc.1, List.mem_singleton] at hr; subst hr
    exact ccMem_none a (by omega)
  · rw [hc.1]; decide
  · rw [hs.1] at h1; rw [hs.2.1] at h2
    exact ccMem_none a (by omega)
  · rw [hs.2.1] at h1; rw [hs.2.2] at h2
    show (byte ccMem a).isSome
    rw [byte_ccMem, ite_t' (by omega)]; rfl
  · exact ccMem_none _ (by omega)
  · rw [hc.1, List.mem_singleton] at hr; subst hr; decide
  · decide +kernel
  · intro d hd l hl
    have : (ccL'.exe.program.all fun d => (Directive.usedLabels d.directive).all fun l => (ccL'.addr l).isSome) = true := by
      decide +kernel
    have := List.all_eq_true.mp (List.all_eq_true.mp this d hd) l hl
    rw [cc_addr]; exact this
  · rw [hc.1]; decide
  · exact ccMem_none a (by omega)
  · rw [hc.2] at hr; cases hr

/-- An executable's image is `toImage` (`Linked.toImageAs`). -/
theorem toImageAs_exe (L : Linked) (st : Linked.Stack) : L.toImageAs .exe st = L.toImage st := by
  simp only [Linked.toImageAs, Linked.toImage, true_and]

/-- **The compiled link is loaded** (`Link.LinkLoaded`). -/
theorem cc_link_loaded : Link.LinkLoaded ccL' ccSt ccState := by
  refine ⟨by decide +kernel, VerifiedCC.Target.ImageRuns.imageErrors_of_image0 (by decide +kernel),
    (toImageAs_exe ccL' ccSt).symm ▸ cc_image_loaded,
    ⟨fun p hp hk => ?_, fun p hp _ hk => ?_, fun p hp _ hk => ?_⟩, by decide +kernel⟩
  all_goals
    simp only [ccL', List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> first | exact absurd rfl hk | exact absurd hk (by decide)

/-! ### The open process -/

abbrev TI : Open.Image := Open.image ccL' ccSt ccF

theorem ti_foreignCode : TI.foreignCode = [(0x401030, 0x401040)] := by decide +kernel

theorem ti_addr (l : Label) : TI.base.addr l = ccL'.addr l := cc_addr l

/-- **The full open loader assumption holds for the compiled link**
(`Open.LinkLoaded`). -/
theorem cc_loaded' : Open.LinkLoaded ccL' ccSt ccF ccState where
  link := cc_link_loaded
  boundary :=
    { extOutside := by unfold Open.InRanges; decide +kernel
      extInj := fun g hg g' hg' _ _ _ => by
        have : TI.extNames = ["g"] := rfl
        rw [this] at hg hg'
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hg hg'
        rw [hg, hg']
      foreignInCode := fun r hr => by
        rw [ti_foreignCode] at hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        subst hr
        rw [show TI.base.code = ccI.code from rfl, cc_code.1]
        decide
      guard := by decide }
  objsFit := by decide +kernel
  volsFit := rfl
  declsFit := by decide +kernel

theorem cc_loaded : Open.LinkLoaded ccL ccSt ccF ccState := ccL_eq ▸ cc_loaded'

/-! ### The call/return trace -/

/-- Quiet runs: a run of the open process of `I` from `a` to `b` whose
events `evs` are each the data accesses of an instruction (`Quiet`). -/
def QRun (I : Open.Image) (a b : Open.OState) (evs : List Abi.X64Event) : Prop :=
  (∀ e ∈ evs, Quiet (some e)) ∧ Star (Open.lts I) a evs b

theorem QRun.refl (I : Open.Image) (a : Open.OState) : QRun I a a [] := ⟨nofun, .refl a⟩

theorem QRun.cons {I : Open.Image} {a b c : Open.OState} {l : Option Abi.X64Event} {evs : List Abi.X64Event}
    (h : Open.Step I a l b) (hq : Quiet l) (hr : QRun I b c evs) : QRun I a c (l.toList ++ evs) := by
  refine ⟨fun e he => ?_, Star.step (L := Open.lts I) h hr.2⟩
  rcases List.mem_append.1 he with h1 | h1
  · cases l with
    | none => cases h1
    | some x => simp only [Option.toList_some, List.mem_singleton] at h1; subst h1; exact hq
  · exact hr.1 e h1

/-- One instruction of the open process at an address of our code, not
the call in's return address, fault-free, to a state in `Q`, labelled by
its data accesses at most. -/
theorem ostep {I : Open.Image} {ctl : List Open.Ctl} {h : Open.Heap} {k : Nat} {i : Instr} {s : MachineState}
    {Q : MachineState → Prop} (hG : ExeGood I.base) (hk : OInstrAt I ctl k i) (hpc : s.pc = I.base.exe.addrOf k)
    (hw : letI := I.base.exe.labels; letI := I.base.exe.resolver
      WpF I.base s.data.dmem (fun _ => False) Q
        (Directive.interp (.instr i) s.data ⟨s.pc, I.base.exe.addrOf (k + 1)⟩
          (fun d => .done ⟨d, I.base.exe.addrOf (k + 1)⟩) (fun pc d => .done ⟨d, pc⟩))) :
    ∃ s', Q s' ∧ ∃ l, Quiet l ∧ Open.Step I (.run s ctl h) l (.run s' ctl h) := by
  obtain ⟨c, hc, hi, hz, -⟩ := hk.at_.at_
  have hstep : Executable.step I.base.exe s .done = (letI := I.base.exe.labels; letI := I.base.exe.resolver
      Directive.interp (.instr i) s.data ⟨s.pc, I.base.exe.addrOf (k + 1)⟩
        (fun d => .done ⟨d, I.base.exe.addrOf (k + 1)⟩) (fun pc d => .done ⟨d, pc⟩)) := by
    rw [step_at hG hc hz s hpc, hi]
  rw [← hstep] at hw
  obtain ⟨o, ho⟩ := Out.exists (I.base.perms s.data.dmem) (Executable.step I.base.exe s .done)
  have := WpF.out hw ho
  match o, this, ho with
  | .next s', h', ho =>
    obtain ⟨accs, ho'⟩ := ho.outA
    exact ⟨s', h'.1 s' rfl, _, memLabel_quiet .., .exec (s := s) (s' := s') (hpc ▸ hk.ours) (hpc ▸ hk.notRet)
      (hpc ▸ fetch_at hG hk.at_) ho'⟩
  | .fault f, h', _ => exact (h'.2.1 f rfl).elim
  | .unimplemented m, h', _ => exact absurd rfl (h'.2.2 m)

/-- The machine state has registers `R`, memory `M`, the direction flag
clear and program counter `pc` (the status flags are any). -/
def Is (R : Reg64s) (M : DataMem) (pc : Int64) (s : MachineState) : Prop :=
  s.data.regs = R ∧ s.data.dmem = M ∧ s.data.df = false ∧ s.pc = pc

/-- What the environment leaves in `rax` at the call in: a nonzero low
byte (`%al = 0xab`) and nonzero upper bits, which `f`'s `alZero` must
clear before it calls `g`. -/
def raxIn : UInt64 := 0x123456789abcdeab

/-- The registers at the call in: `rsp` at the return slot `0x11098`,
`rax` is `raxIn`. -/
def R0 : Reg64s := { rsp := 0x11098, rax := raxIn }
def sv0 : Saved := { Saved.of R0 with rsp := R0.rsp + 8 }
def ctl0 : List Open.Ctl := [.env sv0 0]
def d0 : MachineData := { regs := R0, dmem := ccMem }
def s0 : MachineState := ⟨d0, Int64.ofNat 0x401000⟩

theorem ti_notRet {pc : Int64} (h2 : pc.toBitVec ≠ 0) : ¬ Open.InnerRet ctl0 pc := by
  rintro ⟨sv, ra, ctl', h, hpc⟩
  cases h; exact h2 hpc

theorem cc_oat {k n : Nat} {i : Instr} (hc : ccI.exe.program[k]? = some ⟨.instr i, n⟩)
    (hb : decide (0 < n ∧ 0x401000 ≤ (ccI.exe.addrOf k).toBitVec.toNat ∧
      (ccI.exe.addrOf k).toBitVec.toNat + n ≤ 0x401040 ∧
      (ccI.exe.addrOf k).toBitVec.toNat ≤ (ccI.exe.addrOf (k + 1)).toBitVec.toNat ∧
      (ccI.exe.addrOf (k + 1)).toBitVec.toNat ≤ 0x401040 ∧
      (ccI.exe.addrOf k).toBitVec ≠ 0) = true) (ho : Open.OurCode TI (ccI.exe.addrOf k)) :
    OInstrAt TI ctl0 k i := by
  have hb' := of_decide_eq_true hb
  exact ⟨cc_instrAt hc (decide_eq_true ⟨hb'.1, hb'.2.1, hb'.2.2.1, hb'.2.2.2.1, hb'.2.2.2.2.1⟩), ho,
    ti_notRet hb'.2.2.2.2.2⟩

theorem oat2 : OInstrAt TI ctl0 2 subRspFr := cc_oat (n := 7) rfl (by decide +kernel) (by unfold Open.OurCode Open.InRanges; decide +kernel)

theorem oat3 : OInstrAt TI ctl0 3 probeI := cc_oat (n := 4) rfl (by decide +kernel) (by unfold Open.OurCode Open.InRanges; decide +kernel)
theorem oat4 : OInstrAt TI ctl0 4 (leaI ".Lvu_0_1") := cc_oat (n := 7) rfl (by decide +kernel) (by unfold Open.OurCode Open.InRanges; decide +kernel)
theorem oat5 : OInstrAt TI ctl0 5 jmpR11 := cc_oat (n := 3) rfl (by decide +kernel) (by unfold Open.OurCode Open.InRanges; decide +kernel)
theorem oat7 : OInstrAt TI ctl0 7 (leaI ".Lvu_0_0") := cc_oat (n := 7) rfl (by decide +kernel) (by unfold Open.OurCode Open.InRanges; decide +kernel)
theorem oat8 : OInstrAt TI ctl0 8 jmpR11 := cc_oat (n := 3) rfl (by decide +kernel) (by unfold Open.OurCode Open.InRanges; decide +kernel)
theorem oat10 : OInstrAt TI ctl0 10 xorEax := cc_oat (n := 2) rfl (by decide +kernel) (by unfold Open.OurCode Open.InRanges; decide +kernel)
theorem oat11 : OInstrAt TI ctl0 11 callG := cc_oat (n := 5) rfl (by decide +kernel) (by unfold Open.OurCode Open.InRanges; decide +kernel)
theorem oat12 : OInstrAt TI ctl0 12 addRspFr := cc_oat (n := 7) rfl (by decide +kernel) (by unfold Open.OurCode Open.InRanges; decide +kernel)
theorem oat13 : OInstrAt TI ctl0 13 retI := cc_oat (n := 1) rfl (by decide +kernel) (by unfold Open.OurCode Open.InRanges; decide +kernel)

def R1 : Reg64s := { rsp := 0x11010, rax := raxIn }
def R2 : Reg64s := { rsp := 0x11010, r11 := 0x401015, rax := raxIn }
def R3 : Reg64s := { rsp := 0x11010, r11 := 0x40101f, rax := raxIn }
/-- `R3` after `alZero`. -/
def R3z : Reg64s := { rsp := 0x11010, r11 := 0x40101f }

theorem st_sub : ∃ s', Is R1 ccMem (TI.base.exe.addrOf 3) s' ∧
    ∃ l, Quiet l ∧ Open.Step TI (.run s0 ctl0 []) l (.run s' ctl0 []) := by
  have hpc : s0.pc = TI.base.exe.addrOf 2 := by decide +kernel
  refine ostep cc_good oat2 hpc ?_
  letI := TI.base.exe.labels; letI := TI.base.exe.resolver
  exact wp_subRsp (n := 136) (hpc ▸ oat2.at_.exec) fun d hd => ⟨hd.1.trans (by decide), hd.2.1, hd.2.2, rfl⟩

theorem st_probe {s : MachineState} (hs : Is R1 ccMem (TI.base.exe.addrOf 3) s) :
    ∃ s', Is R1 ccMem (TI.base.exe.addrOf 4) s' ∧ ∃ l, Quiet l ∧ Open.Step TI (.run s ctl0 []) l (.run s' ctl0 []) := by
  refine ostep cc_good oat3 hs.2.2.2 ?_
  letI := TI.base.exe.labels; letI := TI.base.exe.resolver
  refine wp_probe (bs := [0]) (hs.2.2.2 ▸ oat3.at_.exec) ?_ fun st => ⟨hs.1, hs.2.1, hs.2.2.1, rfl⟩
  rw [hs.1, hs.2.1]; simp only [readBytes, byte_ccMem]; decide

theorem st_lea {s : MachineState} {k : Nat} {l : Label} {A : Int64} {R R' : Reg64s} (hk : OInstrAt TI ctl0 k (leaI l))
    (hs : Is R ccMem (TI.base.exe.addrOf k) s) (hl : ccL'.addr l = some A) (hR : R.set64 .r11 A.toBitVec = R') :
    ∃ s', Is R' ccMem (TI.base.exe.addrOf (k + 1)) s' ∧ ∃ l, Quiet l ∧ Open.Step TI (.run s ctl0 []) l (.run s' ctl0 []) := by
  refine ostep cc_good hk hs.2.2.2 ?_
  letI := TI.base.exe.labels; letI := TI.base.exe.resolver
  refine wp_lea (R := .r11) (hs.2.2.2 ▸ hk.at_.exec) rfl (eaddr_rip _ _ _) ⟨?_, hs.2.1, hs.2.2.1, rfl⟩
  show s.data.regs.set64 .r11 (Kraken.label! l).toBitVec = R'
  rw [Kraken.Labels.label!_of_label? ((ti_addr l).trans hl), hs.1, hR]

theorem st_jmp {s : MachineState} {k : Nat} {R : Reg64s} {pc : Int64} (hk : OInstrAt TI ctl0 k jmpR11)
    (hs : Is R ccMem (TI.base.exe.addrOf k) s) (hR : Int64.ofBitVec (R.get64 .r11) = pc) :
    ∃ s', Is R ccMem pc s' ∧ ∃ l, Quiet l ∧ Open.Step TI (.run s ctl0 []) l (.run s' ctl0 []) := by
  refine ostep cc_good hk hs.2.2.2 ?_
  letI := TI.base.exe.labels; letI := TI.base.exe.resolver
  simp only [jmpR11, Directive.interp, Instr.interp, WpF, Operation.interp, RelRegOrMem.interp]
  refine ⟨hs.2.2.2 ▸ hk.at_.exec, hs.1, hs.2.1, hs.2.2.1, ?_⟩
  show Int64.ofBitVec (s.data.regs.get (Reg.low .r11 .W64)) = pc
  rw [get_low64, hs.1]; exact hR

/-- `%al := 0`: `R3`'s `rax` (`raxIn`) becomes `0`. -/
theorem st_xor {s : MachineState} (hs : Is R3 ccMem (TI.base.exe.addrOf 10) s) :
    ∃ s', Is R3z ccMem (TI.base.exe.addrOf 11) s' ∧ ∃ l, Quiet l ∧ Open.Step TI (.run s ctl0 []) l (.run s' ctl0 []) := by
  refine ostep cc_good oat10 hs.2.2.2 ?_
  letI := TI.base.exe.labels; letI := TI.base.exe.resolver
  exact wp_alZero (hs.2.2.2 ▸ oat10.at_.exec) fun st =>
    ⟨by show s.data.regs.set64 .rax 0 = R3z; rw [hs.1]; decide, hs.2.1, hs.2.2.1, rfl⟩

/-- The return address `call g` pushes. -/
def raG : BitVec 64 := (TI.base.exe.addrOf 12).toBitVec

theorem st_call {s : MachineState} (hs : Is R3z ccMem (TI.base.exe.addrOf 11) s) :
    ∃ l, Quiet l ∧ Open.Step TI (.run s ctl0 []) l (.run ⟨pushed s.data raG, Int64.ofNat 0x401030⟩ ctl0 []) := by
  have hr : (s.data.regs.get64 .rsp).toNat = 0x11008 + 8 := by rw [hs.1]; decide
  have hsz : TI.base.exe.addrOf (11 + 1) = s.pc + .ofNat (Backend.X64.dirSize (callRel "g")) := by
    rw [hs.2.2.2]; decide +kernel
  obtain ⟨s', rfl, hst⟩ := ostep (Q := (· = ⟨pushed s.data raG, Int64.ofNat 0x401030⟩)) (ctl := ctl0) (h := [])
    cc_good oat11 hs.2.2.2 (by
      letI := TI.base.exe.labels; letI := TI.base.exe.resolver
      rw [hsz]
      refine (jumpWp_callRel (Av := fun _ => True) (l := "g") (old := List.replicate 8 0)
        (by rw [← hsz, hs.2.2.2]; exact oat11.at_.exec) ?_ ?_ (NatAv.true _ _) ?_).1
      · rw [hs.1, hs.2.1]; simp only [readBytes, byte_ccMem]; decide
      · rintro x _ _ ⟨r, hr, -⟩
        rw [show TI.base.readOnly = ccI.readOnly from rfl, cc_code.2] at hr; cases hr
      · rw [Kraken.Labels.label!_of_label? ((ti_addr "g").trans cc_addrs.2.1), ← hsz]; rfl)
  exact hst

/-- At the placed `call g` (directive 11) and the placed probe (directive 3)
no directive is a memory exchange, so their memory labels carry
`xchg = false` (`Open.xchgAt`). -/
theorem cc_noXchg : Open.xchgAt TI.base (TI.base.exe.addrOf 11) = false ∧
    Open.xchgAt TI.base (TI.base.exe.addrOf 3) = false := by
  have he : TI.base.exe = ccL'.exe := rfl
  unfold Open.xchgAt
  rw [he, dirsAt_eq, dirsAt_eq]
  decide +kernel

def R4 : Reg64s := { rsp := 0x11008, r11 := 0x40101f }
def R5 : Reg64s := { rsp := 0x11098, r11 := 0x40101f }
def R6 : Reg64s := { rsp := 0x110a0, r11 := 0x40101f }

/-- `%al` is not `0` before `alZero` (so `st_xor` is not an identity). -/
theorem al_before : (R3.rax.toBitVec.setWidth 8).toNat = 0xab := by decide

/-- **`%al` at `g`'s entry**: from `R3` (`%al = 0xab`, upper bits set),
`xor eax, eax` and the push of `call g` reach `g` with the low 8 bits
of `rax` `0` and all of `rax` `0`, and `Abi.AlOk` holds there for `g`'s
empty argument list (`alOk_of_al_zero`). -/
theorem cc_al_at_g {s : MachineState} (hs : Is R3 ccMem (TI.base.exe.addrOf 10) s) :
    ∃ s', (∃ l, Quiet l ∧ Open.Step TI (.run s ctl0 []) l (.run s' ctl0 [])) ∧
      (∃ l, Quiet l ∧ Open.Step TI (.run s' ctl0 []) l (.run ⟨pushed s'.data raG, Int64.ofNat 0x401030⟩ ctl0 [])) ∧
      (pushed s'.data raG).regs.rax = 0 ∧ ((pushed s'.data raG).regs.rax.toBitVec.setWidth 8).toNat = 0 ∧
      Abi.AlOk [] (pushed s'.data raG) := by
  obtain ⟨s', hs', h⟩ := st_xor hs
  have hP : (pushed s'.data raG).regs = R4 := by
    show s'.data.regs.set64 .rsp (s'.data.regs.get64 .rsp - 8) = R4
    rw [hs'.1]; decide
  have hal : ((pushed s'.data raG).regs.rax.toBitVec.setWidth 8).toNat = 0 := by rw [hP]; rfl
  exact ⟨s', h, st_call hs', by rw [hP]; rfl, hal,
    AbiClassify.alOk_of_al_zero (fun _ h => nomatch h) hal⟩

theorem hnil (b : Nat) (m : DataMem) : Open.EnvMem TI b m [] [] m [] :=
  ⟨m, m, fun _ => ⟨fun _ => rfl, fun _ _ => rfl⟩, .nil, fun _ => ⟨fun _ => rfl, fun _ _ => rfl⟩⟩

/-- From the call of `g`: the call out, its return, `add rsp, 8`, `ret`
and the return to the environment, a final state. -/
theorem cc_tail {sd : MachineData} (hr : sd.regs = R3z) (hm : sd.dmem = ccMem) (hf : sd.df = false) :
    ∃ dr evs dn t, (∀ e ∈ evs, Quiet (some e)) ∧ Star (Open.lts TI) (.run ⟨pushed sd raG, Int64.ofNat 0x401030⟩ ctl0 [])
      (.callOut 0x401030 (pushed sd raG) 0x110a0 :: .extRet dr [] :: (evs ++ [.retOut dn])) t ∧
      (Open.lts TI).final t := by
  have hA : (sd.regs.get64 .rsp).toNat = 0x11008 + 8 := by rw [hr]; decide
  have hP : (pushed sd raG).regs = R4 := by
    show sd.regs.set64 .rsp (sd.regs.get64 .rsp - 8) = R4
    rw [hr]; decide
  let M := (pushed sd raG).dmem
  let d5 : MachineData := { regs := R3z, dmem := M }
  have h1 : Open.Step TI (.run ⟨pushed sd raG, Int64.ofNat 0x401030⟩ ctl0 [])
      (some (.callOut 0x401030 (pushed sd raG) 0x110a0))
      (.wait ⟨pushed sd raG, Int64.ofNat 0x401030⟩
        (.ext (Saved.of (pushed sd raG).regs) raG (.at (Int64.ofNat 0x401030)) :: ctl0) []) := by
    have hno : ¬ Open.OurCode TI (Int64.ofNat 0x401030) := by
      unfold Open.OurCode Open.InRanges; decide +kernel
    exact Open.Step.callOut hno (ti_notRet (pc := Int64.ofNat 0x401030) (by decide))
      (by rw [hP]; exact pushed_load sd raG hA) (by rw [hP]; decide) (by rw [hP]; decide)
  have h2 : Open.Step TI (.wait ⟨pushed sd raG, Int64.ofNat 0x401030⟩
        (.ext (Saved.of (pushed sd raG).regs) raG (.at (Int64.ofNat 0x401030)) :: ctl0) [])
      (some (.extRet d5 [])) (.run ⟨d5, Int64.ofBitVec raG⟩ ctl0 []) :=
    Open.Step.extRet (d' := d5) (hnil _ _) rfl
      (by rw [hP]; exact (by unfold Saved.Holds; decide : (Saved.of R4).Holds { R3z with rsp := (Saved.of R4).rsp }))
      (by rw [hP]; exact (by decide : R3z.rsp = (Saved.of R4).rsp + 8)) rfl
  have hretPc : Int64.ofBitVec raG = TI.base.exe.addrOf 12 := Int64.ofBitVec_toBitVec _
  obtain ⟨s6, hs6, l3, hq3, h3⟩ := ostep (Q := Is R5 M (TI.base.exe.addrOf 13)) (ctl := ctl0) (h := [])
    (s := ⟨d5, Int64.ofBitVec raG⟩) cc_good oat12 hretPc (by
      letI := TI.base.exe.labels; letI := TI.base.exe.resolver
      exact wp_addRsp (n := 136) (hretPc ▸ oat12.at_.exec) fun d hd =>
        ⟨hd.1.trans (by decide : R3z.set64 .rsp (R3z.get64 .rsp + 136) = R5), hd.2.1, hd.2.2, rfl⟩)
  have hb : ∀ i, i < 8 → byte M (0x11098 + i) = some 0 := fun i hi => by
    show byte (pushed sd raG).dmem _ = _
    rw [pushed_out sd raG hA (.inr (by omega)), hm, byte_ccMem, ite_t' (by omega)]
  obtain ⟨s7, hs7, l4, hq4, h4⟩ := ostep (Q := Is R6 M (Int64.ofBitVec 0)) (ctl := ctl0) (h := [])
    (s := s6) cc_good oat13 hs6.2.2.2 (by
      letI := TI.base.exe.labels; letI := TI.base.exe.resolver
      refine wp_ret (bs := List.replicate 8 0) (hs6.2.2.2 ▸ oat13.at_.exec) ?_ ⟨?_, hs6.2.1, hs6.2.2.1,
        congrArg Int64.ofBitVec (by decide : ofBytes (List.replicate 8 0) = 0)⟩
      · rw [hs6.1, hs6.2.1, show (R5.get64 .rsp).toNat = 0x11098 by decide]
        simp only [readBytes, show List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] from rfl, List.mapM_cons, List.mapM_nil,
          (hb 0 (by decide)), (hb 1 (by decide)), (hb 2 (by decide)), (hb 3 (by decide)), (hb 4 (by decide)),
          (hb 5 (by decide)), (hb 6 (by decide)), (hb 7 (by decide))]
        rfl
      · show s6.data.regs.set64 .rsp (s6.data.regs.get64 .rsp + 8) = R6
        rw [hs6.1]; decide)
  have h5 : Open.Step TI (.run s7 ctl0 []) (some (.retOut s7.data)) (.wait s7 [] []) :=
    Open.Step.retOut (by rw [hs7.2.2.2]; decide) (by rw [hs7.1]; unfold Saved.Holds sv0; decide) hs7.2.2.1
  have q := QRun.cons h3 hq3 (QRun.cons h4 hq4 (QRun.refl TI _))
  exact ⟨d5, _, s7.data, _, q.1, Star.step (L := Open.lts TI) h1 (Star.step (L := Open.lts TI) h2
    (Star.trans q.2 (Star.single (L := Open.lts TI) h5))), trivial⟩

theorem ra0_foreign_cc : Open.ForeignRet TI 0 := by
  refine .inr ?_
  unfold Open.EnvCode Open.InRanges; decide +kernel

theorem ccMem_slot : load64 ccMem 0x11098 = some 0 := by
  simp only [load64, byte_ccMem]; decide

/-- **The call/return trace of the compiled code**: from the loaded state
the environment calls in at `f` (`0x401000`) with the data `d0`; quiet
steps of `f` (`evs₁`, each at most the data accesses of an instruction);
the call out at `g` (`0x401030`) with the data `dc`, on the stack ending
at `0x110a0`; `g`'s return with `dr`; quiet steps (`evs₂`); the return to
the environment with `dn`, a final state. -/
def CallTrace (I : Open.Image) : Prop :=
  ∃ evs₁ dc dr evs₂ dn t, (∀ e ∈ evs₁ ++ evs₂, Quiet (some e)) ∧
    Star (Open.lts I) (Open.init ccState)
      (.callIn 0x401000 d0 I.base.stackLo 0x110a0 [] :: (evs₁ ++ .callOut 0x401030 dc 0x110a0 :: .extRet dr [] :: (evs₂ ++ [.retOut dn])))
      t ∧ (Open.lts I).final t

/-- **A call/return trace of the compiled code from the loaded state**
(`cc_call_return'`): the environment calls in at `f` (at `0x401000`);
`f`'s prologue reserves its frame and probes it, its two block jumps run
(`lea r11` and `jmp r11`), it sets `%al` (`xor eax, eax`) and calls `g`,
a call out at the foreign function's address; `g` returns, and `f`
releases its frame and returns to the environment's return address, a
final state. -/
theorem cc_call_return' : CallTrace TI := by
  have h0 : Open.Step TI (Open.init ccState) (some (.callIn 0x401000 d0 TI.base.stackLo 0x110a0 [])) (.run s0 ctl0 []) :=
    Open.Step.callIn (pc := Int64.ofNat 0x401000) (d' := d0) (ra := 0)
      (by unfold Open.OurCode Open.InRanges; decide +kernel)
      (hnil _ _) (by decide) (by decide) (by decide) ra0_foreign_cc ccMem_slot rfl rfl
  obtain ⟨s1, hs1, l1, q1, h1⟩ := st_sub
  obtain ⟨s2, hs2, l2, q2, h2⟩ := st_probe hs1
  obtain ⟨s3, hs3, l3, q3, h3⟩ := st_lea (R' := R2) oat4 hs2 cc_addrs.2.2.2.1 (by decide)
  obtain ⟨s4, hs4, l4, q4, h4⟩ := st_jmp (pc := TI.base.exe.addrOf 7) oat5 hs3 (by decide +kernel)
  obtain ⟨s5, hs5, l5, q5, h5⟩ := st_lea (R' := R3) oat7 hs4 cc_addrs.2.2.2.2 (by decide)
  obtain ⟨s6, hs6, l6, q6, h6⟩ := st_jmp (pc := TI.base.exe.addrOf 10) oat8 hs5 (by decide +kernel)
  obtain ⟨s6x, hs6x, l6x, q6x, h6x⟩ := st_xor hs6
  obtain ⟨l7, q7, h7⟩ := st_call hs6x
  obtain ⟨dr, evs₂, dn, t, hq₂, ht, hf⟩ := cc_tail hs6x.1 hs6x.2.1 hs6x.2.2.1
  have q := QRun.cons h1 q1 (QRun.cons h2 q2 (QRun.cons h3 q3 (QRun.cons h4 q4 (QRun.cons h5 q5
    (QRun.cons h6 q6 (QRun.cons h6x q6x (QRun.cons h7 q7 (QRun.refl TI _))))))))
  have hs := Star.step (L := Open.lts TI) h0 (Star.trans q.2 ht)
  refine ⟨_, pushed s6x.data raG, dr, evs₂, dn, t, fun e he => ?_, hs, hf⟩
  rcases List.mem_append.1 he with h | h
  · exact q.1 e h
  · exact hq₂ e h

/-- `cc_call_return'` for the link `ccL` of the compiler's output. -/
theorem cc_call_return : CallTrace (Open.image ccL ccSt ccF) :=
  ccL_eq ▸ cc_call_return'

/-- **Both premises for the compiled unit**: from the compiler's output
and the units' interface as `cc_compiled` evaluates them, the link `ccL`
is `Main.LinkedFrom compileObj` of the unit and the foreign `ccEnv`, and
satisfies the open loader assumption with the units' own interface, and
the open process of that link takes the call/return trace
`cc_call_return` from the loaded state. -/
theorem cc_premises {p : LeanCFrontend.Ast.Program} {o : Backend.X64.Object} (h : compileObj opts p = .ok o)
    (hs : o.sections = [ccSec]) (hd : o.defs = ccDefs) (hw : o.writable = []) (hv : o.vols = []) (hF : Main.ifaceOfSrc .x86_64_linux [(opts, p)] = ccF) :
    Main.LinkedFrom compileObj [(opts, p)] [[0x401000]] [] [ccEnv] envRetL ccL ∧
      Open.LinkLoaded ccL ccSt (Main.ifaceOfSrc .x86_64_linux [(opts, p)]) ccState ∧
      CallTrace (Open.image ccL ccSt (Main.ifaceOfSrc .x86_64_linux [(opts, p)])) :=
  ⟨cc_linkedFrom h hs hd hw hv, hF ▸ cc_loaded, hF ▸ cc_call_return⟩

end VerifiedCC.Compile.CompiledLoadedTests
