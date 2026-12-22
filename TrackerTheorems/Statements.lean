/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Common
import Main.Theorems

/-!
# The statements of the sample theorems, for any program

`CSpecOf units W P` and `MachineSpecOf units W P`: the C theorem and
the machine-code corollary of the program whose translation units are
`units`, in the world `W` (`Common.World`), stating that every behaviour
has the property `P` (docs/design/TRACKER-THEOREMS.md, section 3.3). A
sample theorem's `P` is one fact about what the program writes,
`Common.Says W` of a property of its written text, such as a line's
value. Each program's statements (`CSpec`, `MachineSpec` in
`TrackerTheorems/*/Spec.lean`) are these applied to its units, its
world and its fact, which `scripts/tracker/theorem-proofs.py` checks: so
these definitions, `Common`, `Text` and the contracts are what a reader
of any sample theorem trusts, with the fact the page shows.

Beside safety and the fact, the C theorem states that the link is well
formed, that the world fits the program (`WorldFits`), that the fact is
not vacuous (`Realizable`: some execution makes the world's entry and
returns, with no failed output call), and the conditions on the library
calls that the contracts cannot see (`CallsOK`).

`CallsOK` and `Realizable` are conjuncts the theorems state, never
premises: each row proves them, `CallsOK` from its derivation's trace
invariant (the C theorem `c_spec`, with `c_run` in
`TrackerTheorems/<Row>/Theorem.lean`, and for the machine-code
corollary's witness `machine_spec`, with `machine_run`), and
`Realizable` from the startup memory of `TrackerTheorems/Top/StartMem.lean`
and a returning execution of the same derivation. Neither can be
discharged vacuously by a reader: a statement with a false `CallsOK` or
`Realizable` is false, and the row's proof does not build.
-/

namespace TrackerTheorems.Common

open VerifiedCC VerifiedCC.C VerifiedCC.Sem VerifiedCC.Main VerifiedCC.Target LeanCFrontend

/-- **Options for the units `units`**: one record per unit, each of the
C17 profile (lean-cc's, `-std=gnu17`), with pairwise distinct unit tags
(local labels are qualified by them, docs/design/LINKING.md). -/
def UnitOpts (os : List Compile.Opts) (units : List Ast.Program) : Prop :=
  os.length = units.length ∧ (∀ o ∈ os, o.profile = C.Profile.ofStd .c17) ∧ (os.map (·.unitTag)).Nodup

/-- The linked program of the units `units` compiled with the options
`os`. -/
abbrev linkOf (units : List Ast.Program) (os : List Compile.Opts) : C.Linked :=
  srcOf Target.x86_64_linux (os.zip units)

/-! ### The library calls -/

/-- **An external call, at the state that makes it**: the call's unit
`u`, the external function's name `sym`, the call's function type `fty`,
the argument expressions' types (converted to the parameter types, or
promoted for a call without a prototype), the argument values with
their provenance, the units' memory and the trace before the call. -/
structure CallSite where
  u : Nat
  sym : String
  fty : Ast.FunType
  argTys : List Ast.CType
  args : List Val
  mem : Mem
  log : List Event

/-- **The state `c` makes the external call `cs`**: `CallStep.external`'s
step from it, with all of that rule's premises (`VerifiedCCSpec/C/Step.lean`),
and the step's own (`Step.call`). -/
inductive ExtCallAt (L : Linked) (E : EnvSpec) : State × List Event → CallSite → Prop
  | mk {e c k a stk m fn args fty gen ty kids e' p vs fps b blk sym h t knr m₁ abis m₂ m₃ log} :
      ¬ ExprConflict e → e.rmwOpen = false →
      Plug e (.op (.call fn args fty gen) ty kids) (.hole fps.flatten) e' →
      valsOf kids = some (.ptr p :: vs, fps) → NoConflict fps →
      m.norm p = .blk b 0 → m.blocks b = some blk → blk.alive → blk.kind = .function none sym →
      ExtCallOK L E m a.unit sym fty (args.toList.map (·.ty.ty)) vs h t knr → noAbiTy L.target fty.ret.ty = false →
      ¬ VarAggs t.params.length (args.toList.map (·.ty.ty)) →
      (E.contract sym).pre (L.profile a.unit).std (Event.eraseLog (m₃.histView log))
        (m₃.argViewsAt L.target (L.comps a.unit) (args.toList.map (·.ty.ty)) vs) m₃.sharedView →
      ToAbiList L.target (L.comps a.unit) (L.enums a.unit) m ((args.toList.map (·.ty.ty)).zip vs) m₁ abis →
      abis.length = vs.length → m₁.ExposeClosure vs m₂ → m₂.RevealShared m₃ →
      ExtCallAt L E (.expr e c k a stk m, log) ⟨a.unit, sym, fty, args.toList.map (·.ty.ty), vs, m, log⟩

/-- The conditions on a call of the library function `fn` that its
contract cannot see (section 4.10): its type against the library's
definition, `printf`'s argument types, the volatile objects and pointer
fragments in what it reads. No function of this revision's worlds has
one (`putchar`'s argument is a value its contract checks). -/
def LibFn.callClause (_fn : LibFn) (_W : World) (_S : C.Linked) (_syms : String → Nat) (_cs : CallSite) : Prop :=
  True

/-- The condition on each step of the units that the contracts cannot
see: in a world with `fputs`, that it stores to no byte of `stdout`
(section 4.10). No world of this revision has `fputs`. -/
def StepClause (_W : World) (_S : C.Linked) (_syms : String → Nat) (_c : State × List Event) (_l : Option Event)
    (_c' : State × List Event) : Prop :=
  True

/-- **The library calls of every execution from `c₀` are the world's**
(section 4.10): at every state an execution reaches, every external call
it makes is to a function of `W.libc` (so `Contract.any` is never
reached), meeting that function's `callClause`; and every step from it
meets `StepClause`. -/
def CallsOK (S : C.Linked) (W : World) (syms : String → Nat) (A : Nat → Prop) (c₀ : State × List Event) : Prop :=
  ∀ tr c, Star (C.openLTS S (envOf W S syms A)) c₀ tr c →
    (∀ cs, ExtCallAt S (envOf W S syms A) c cs → ∃ fn ∈ W.libc, fn.name = cs.sym ∧ fn.callClause W S syms cs) ∧
    ∀ l c', (C.openLTS S (envOf W S syms A)).step c l c' → StepClause W S syms c l c'

/-- The trace of an execution that made the world's entry and is back
at its return: for the hosted start, it ends with the return of `main`'s
call. -/
def Returns (W : World) (tr : List Event) : Prop :=
  match W.start with
  | .main => ∃ pre v sn, tr = pre ++ [.retOut v sn]

/-- **The fact is not vacuous** (section 3.3): for some image area,
startup and symbol addresses fitting it, some execution makes the
world's entry and returns to the top level (`Returns`, with the
environment in control and nothing pending), with no failed output
call (`OutFailed`). -/
def Realizable (S : C.Linked) (W : World) : Prop :=
  ∃ (A : Nat → Prop) (c₀ : State × List Event) (syms : String → Nat) (tr : List Event) (c : State × List Event),
    C.openInit S c₀ ∧ SymsAt S W c₀ syms ∧ Star (C.openLTS S (envOf W S syms A)) c₀ tr c ∧
      (∃ m, c.1 = .wait [] m) ∧ Returns W tr ∧ ¬ OutFailed tr

/-! ### The statements -/

/-- **The C theorem's statement.** For options `os` of the units
(`UnitOpts`): the link is well formed, the world fits it, the fact is
not vacuous (`Realizable`), and for every image area `A`, from every
initial state of the open semantics with the world's symbols at `syms`
(`SymsAt`), no execution has undefined behaviour, the library calls are
the world's (`CallsOK`), and every behaviour has the property `P`. -/
def CSpecOf (units : List Ast.Program) (W : World) (P : Beh C.Event → Prop) : Prop :=
  ∀ (os : List Compile.Opts), UnitOpts os units →
    (linkOf units os).WF ∧ WorldFits (linkOf units os) W ∧ Realizable (linkOf units os) W ∧
      ∀ (A : Nat → Prop) (c₀ : C.State × List C.Event) (syms : String → Nat),
        C.openInit (linkOf units os) c₀ → SymsAt (linkOf units os) W c₀ syms →
          Safe (C.openLTS (linkOf units os) (envOf W (linkOf units os) syms A)) c₀ ∧
            CallsOK (linkOf units os) W syms A c₀ ∧
            ∀ b, Behaves (C.openLTS (linkOf units os) (envOf W (linkOf units os) syms A)) c₀ b → P b

/-- **The machine-code corollary's statement.** For options `os` of the
units, every link profile `prof` (an executable, or another the linker
supports, `Link.Profile`), every link `L` of the units' compiled objects
(`Main.LinkedFrom` with `Compile.compileObj`) with that profile loaded at
`s₀`, and every image area `A` that covers the image's footprint, in the
world's environment with the link's symbol addresses (`Open.addrNat`):
some initial state `c₀` of the source matches the loaded image
(`Main.ImageStart`), the library calls of its executions are the world's
(`CallsOK`), and every behaviour of the machine is matched, through the
boundary relation (`Main.abiRel`), by a source behaviour from `c₀` with
the property `P`: the same behaviour, or one after a prefix of which the
environment broke its contract, or a stack-exhaustion fault after a
prefix of it. -/
def MachineSpecOf (units : List Ast.Program) (W : World) (P : Beh C.Event → Prop) : Prop :=
  ∀ (os : List Compile.Opts) (prof : Link.Profile) (bases : List (List Nat)) (foreign : List Link.Component)
    (envRet : Label) (L : Link.Linked) (st : Link.Linked.Stack) (s₀ : MachineState) (A : Nat → Prop),
    UnitOpts os units →
    LinkedFrom Compile.compileObj (os.zip units) bases foreign envRet L prof →
    Open.LinkLoaded L st (ifaceOf Target.x86_64_linux (os.zip units)) s₀ prof →
    (∀ x, Open.footprint L st (ifaceOf Target.x86_64_linux (os.zip units)) x → A x) →
    ∃ c₀, ImageStart Target.x86_64_linux (os.zip units) L s₀ c₀ ∧
      CallsOK (linkOf units os) W (fun s => (Open.addrNat L s).getD 0) A c₀ ∧
      ∀ bt, Behaves (Open.lts (Open.image L st (ifaceOf Target.x86_64_linux (os.zip units)))) (Open.init s₀) bt →
        ∃ bs, Behaves (C.openLTS (linkOf units os) (envOf W (linkOf units os) (fun s => (Open.addrNat L s).getD 0) A))
            c₀ bs ∧ P bs ∧
          (bt.SameBy (abiRel Target.x86_64_linux (os.zip units) L st) bs ∨
            (∃ tr, bs = .envBad tr ∧ bt.HasPrefixBy (abiRel Target.x86_64_linux (os.zip units) L st) tr) ∨
            ∃ tt tr, bt = .fault tt ∧ Chop (abiRel Target.x86_64_linux (os.zip units) L st) tt tr ∧ bs.HasPrefix tr)

end TrackerTheorems.Common
