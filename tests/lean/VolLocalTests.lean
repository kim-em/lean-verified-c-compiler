/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import Main.Theorems
import VerifiedCC.Proof.Lower.TotalVolTests
import VerifiedCC.C.SemTestsVolatile
import VerifiedCC.IR.Lc.LowerTests

/-!
# The third volatile flip's non-vacuity instance (F4)

The definition of

```c
int f(volatile int p) { volatile int v = 7; v = p; return v; }
```

as the frontend elaborates it (written out here, locations dropped; the
function type's parameter without its qualifiers, C17 6.7.6.3p15, the
parameter received at its declared type): a volatile parameter, an
automatic volatile object initialised by a store, a store to it of the
parameter's value and a read of it. It is in the intake (`intake`: the
slice, `Typed` and `Scoped`, by the kernel), so Theorem 2'
(`Main.compile_no_stuck`) applies to every link of it with its intake
premise discharged (`no_stuck`), and the lowering is total on it with its
volatile accesses `vload`s and `vstore`s, the initialisation a `vstore`
into the object's slot (`lowers`).

The intake is a check only: the program the semantics runs is the one
given, and this unit's local has the declared type `volatile int`
(`local_volatile`). Three checks are separate, not connected by a proof:

- the frontend's elaboration of the source is admitted, with the same
  declared and incoming types (`parsed_admitted`), not proved equal to
  `nUnit` up to positions;
- at the local's declared type, an initialisation redex storing 7 is a
  volatile write with its event (`C.Step.initVol`, `init_event`) and has
  no silent step to the statement after it (`init_not_silent`):
  `C/SemTestsVolatile`'s `vol_init_event` and `vol_init_not_silent`, on a
  synthetic block, not a state reached from `nUnit`'s call in;
- `no_stuck` discharges the intake premise of Theorem 2' for every link
  and loaded image of the unit, which it does not construct.
-/

namespace VerifiedCC.VolLocalTests

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.IR VerifiedCC.Compile VerifiedCC.Main VerifiedCC.Sem VerifiedCC.Target
open VerifiedCC.Proof.Lower.TotalVolTests (pos0 intTy vIntTy rv lv rd)
open VerifiedCC.IR.Lc.LowerTestsVolatile (acc)

def pLv : Expr := lv (.var (.local "p")) vIntTy
def vLv : Expr := lv (.var (.local "v")) vIntTy

def nBody : FunctionBody :=
  { params := #[{ var := { name := "p", source := "p", type := vIntTy, align := 4, loc := pos0 }, incoming := vIntTy }],
    locals := #[{ name := "v", source := "v", type := vIntTy, align := 4, loc := pos0 }],
    body := .block #["v"] #[
      -- `volatile int v = 7;`
      .init "v" #[.store #[] (rv (.intConst 7) intTy)],
      -- `v = p;`
      .expr (rv (.assign vLv (rd pLv)) intTy),
      -- `return v;`
      .ret (some (rd vLv))] }

def nF : FunctionDecl :=
  { name := "f", symbol := "f", type := .mk intTy [intTy] false true, linkage := .external,
    definition := .external, isInline := false, noreturn := false, body := some nBody, loc := pos0 }

def nUnit : Ast.Program := { (default : Ast.Program) with target := "x86_64-linux", functions := #[nF] }

/-- **The unit is in the intake**: the slice admits it (no refusal), and
`Typed` and `Scoped` hold, by the kernel. -/
theorem intake : Intake nUnit := ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- **Theorem 2' applies**: every link of the unit (with any options)
has the guarantee of `compile_no_stuck`, its intake premise discharged
by `intake`. -/
theorem no_stuck (o : Opts) (prof : Link.Profile) (E : C.EnvSpec) (bases : List (List Nat))
    (commons : List (_root_.Label × Nat)) (foreign : List Link.Component) (envRet : _root_.Label) (L : Link.Linked)
    (st : Link.Linked.Stack) (s₀ : MachineState)
    (hl : LinkedFrom Compile.compileObj [(o, nUnit)] bases commons foreign envRet L prof)
    (hwf : (srcAt Target.x86_64_linux [(o, nUnit)] foreign).WF) :
    let F := Open.ifaceOf (srcAt Target.x86_64_linux [(o, nUnit)] foreign) ([(o, nUnit)].map (·.1.unitTag))
    Open.LinkLoaded L st F s₀ prof →
    (∀ x, Open.footprint L st F x → E.imageArea x) →
    ∃ c₀, ImageStart [(o, nUnit)] (srcAt Target.x86_64_linux [(o, nUnit)] foreign) L s₀ c₀ ∧
      ∀ bt, Behaves (Open.lts (Open.image L st F)) (Open.init s₀) bt →
        ∃ bs, Behaves (C.openLTS (srcAt Target.x86_64_linux [(o, nUnit)] foreign) E) c₀ bs ∧
          bt.ImprovesBy (abiRel F L st) bs ∧ ∀ tr, bs ≠ .stuck tr := fun hld hfp =>
  compile_no_stuck prof E [(o, nUnit)] bases commons foreign envRet L st s₀ hl hwf hld hfp
    (by simp only [List.mem_singleton, forall_eq]; exact intake)

theorem nF_typed (fl : Bool) : Frontend.Typed.func Target.x86_64_linux nUnit nF nBody fl false true = true := by
  cases fl <;> decide +kernel

/-- **The lowering is total on it** (`func_ok` at `vol := true`). -/
theorem lowers (fl : Bool) :
    ∃ fn, Lower.func Target.x86_64_linux nUnit.view nF nBody fl = .ok fn ∧ fn.check = true :=
  (Proof.Lower.func_ok (vo := true) (nF_typed fl) (by decide +kernel)).imp fun _ h => ⟨h.1, h.2.1⟩

/- The parameter's entry read (`entry`) and its store into its slot (a
`vstore`), the initialisation a `vstore` into `v`'s slot, `v = p` a
`vload` of `p`'s slot and a `vstore`, and `return v` a `vload`. -/
#guard [false, true].map (fun fl => match Lower.func Target.x86_64_linux nUnit.view nF nBody fl with
  | .ok fn => acc fn.body | .error _ => []) =
  List.replicate 2 ["scope []", "t0 := load i32 @&slot0 al4 entry", "vstore i32 @&slot0 t0 al4", "scope [1]",
    "vstore i32 @&slot1 7:i32 al4", "t1 := vload i32 @&slot0 al4 char", "vstore i32 @&slot1 t1 al4",
    "t2 := vload i32 @&slot1 al4 char", "ret t2", "end", "end"]

/-- **The intake leaves the local's type volatile**: the program is the
semantics' as given, and `v`'s declared type is `volatile int`,
`C/SemTestsVolatile`'s `vintTy`. -/
theorem local_volatile :
    (nUnit.functions[0]!.body.map (·.locals.toList.map (·.type))) = some [C.SemTestsVolatile.vintTy] ∧
      VerifiedCC.C.hasVolatile C.SemTestsVolatile.vintTy = true := ⟨rfl, rfl⟩

/-- **`v`'s initialisation is a volatile write of 7 with its event**
(`C.Step.initVol`), at the local's declared type. -/
theorem init_event (E : C.EnvSpec) (log : List C.Event) (a : C.Act) (k : C.Cont) :
    ∃ m', C.Step C.SemTestsVolatile.L E log
        (.expr (.val (.int 7) []) (.init 0 4 nBody.locals[0]!.type) k a [] (C.SemTestsVolatile.mem 8 C.SemTestsVolatile.zeros C.SemTestsVolatile.vI2))
        (some (.vol true 20 (.mk 32 7))) (.stmt .null k a [] m') :=
  (C.SemTestsVolatile.vol_init_event E log a k).imp fun _ h => h.1

/-- **and it has no silent step.** -/
theorem init_not_silent (E : C.EnvSpec) (log : List C.Event) (a : C.Act) (k : C.Cont) (m' : C.Mem) :
    ¬ C.Step C.SemTestsVolatile.L E log
        (.expr (.val (.int 7) []) (.init 0 4 nBody.locals[0]!.type) k a [] (C.SemTestsVolatile.mem 8 C.SemTestsVolatile.zeros C.SemTestsVolatile.vI2))
        none (.stmt .null k a [] m') :=
  C.SemTestsVolatile.vol_init_not_silent E log a k m'

/-- **The frontend's elaboration of the source is admitted, with the
local's type volatile**: the slice has no refusal of it, `Typed` and
`Scoped` hold, and `v`'s declared type is `volatile int`. -/
def parsed_admitted : Bool :=
  match Lc.LowerTests.parse "int f(volatile int p) { volatile int v = 7; v = p; return v; }" with
  | .error _ => false
  | .ok p => (Frontend.Slice.check p).isEmpty && Frontend.Typed.check p && Proof.Progress.Scoped.check p &&
      p.functions.any fun f => f.body.any fun b => b.locals.any fun v => v.name == "v" && v.type == vIntTy &&
        b.params.any fun q => q.var.type == vIntTy && q.incoming == vIntTy

#guard parsed_admitted

end VerifiedCC.VolLocalTests
