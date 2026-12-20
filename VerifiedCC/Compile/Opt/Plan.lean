/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Compile.Opt.Pass
import VerifiedCC.Compile.Opt.Refs

/-!
# The witness plan of the kept imports

docs/design/OPT.md, section 2.1, *Imports are kept*. A pass decides
function by function, but the imports it must keep (`Opt.Foreign`) are
unit-wide: two deletions in two functions that are each harmless can
together erase a link's last reference to a shared-library function.
So `prep` computes once, from the input unit, a **witness plan**
(`planOf`): one designated reference (`Witness`) for each pair of a
foreign symbol and a reference kind that the unit's blocks refer to
(`ForeignRef g`), at its first site, in the order of the unit's
functions, blocks and positions. Each function's `run` receives it as a
set (`UnitCtx.ofUnit`), and a candidate `f'` for `f` is accepted only if
it keeps every designated reference that `f` holds (`keepsPlan`). The
accepted functions then compose into a unit that keeps every such pair
(`Opt.importsRef_of_keeps`, `Proof/Opt/Plan.lean`). `ForeignRef g` is
a predicate on the blocks' references alone: the plan does not read the
unit's import witnesses (`Cfg.Unit.imports`, recorded by a prune for
pairs only removed blocks referred to). A pair recorded there is kept by
that field, which every pass carries unchanged (`Pass.unit_imports`);
if some block also refers to it (a unit can hold both, as the prune's
test input with a witness already recorded does, `DynOkTests`), it is
in `ForeignRef g` too, and the plan names its first site as for any
other. So `Opt.imports_of_keeps` keeps every pair of
`Foreign g`.

A site is a block's label and a position in its body (the body's length
for its terminator). A function's references of a symbol, a direct call
(`call`) or its address named (not `call`), are its witnesses at their
sites (`funcWitnesses`), and a witness holds in a function when it is
one of them (`Witness.holds`). `Cfg.Ok` gives each block its own label,
so the site is the block's.

**Cost.** Each pass over the unit is linear in its size, the loop
over a block's instructions in constant stack (`bodyWitnesses` compiles
to `bodyWitnessesTR`; an expression's references, `exprRefs`, still take
stack proportional to its depth), up to the
hash sets' expected constant time: `planOf` enumerates every function's
sites once, with the unit's definitions as a set, and keeps the first
witness of each key with a set of the keys seen; `keepsPlan` enumerates
the sites of `f` once, looking the plan up as a set, and those of `f'`
once only when `f` holds a designated witness.
-/

namespace VerifiedCC.Compile.Opt

open VerifiedCC.IR VerifiedCC.IR.Cfg VerifiedCC.Proof.Opt

/-- The key a reference witnesses: a direct call of a symbol, or its
address named. -/
def keyOf : RefKey → Option (SymRef × Bool)
  | .call (some r) _ => some (r, true)
  | .sym r => some (r, false)
  | _ => none

/-- The kind of reference a witness names (`keyOf`'s flag: a direct
call, or a symbol's address). -/
def kindOf (call : Bool) : ForeignKind := if call then .call else .addr

/-- The witnesses of the references `ks` at a site. -/
def siteWitnesses (fn : SymRef) (l : Label) (i : Nat) (ks : List RefKey) : List Witness :=
  ks.filterMap fun k => (keyOf k).map fun p => ⟨p.1, p.2, fn, l, i⟩

/-- The witnesses of a body's instructions, from position `i`. -/
def bodyWitnesses (fn : SymRef) (l : Label) : Nat → List Inst → List Witness
  | _, [] => []
  | i, x :: xs => siteWitnesses fn l i (instRefs fn x) ++ bodyWitnesses fn l (i + 1) xs

/-- `bodyWitnesses` by a loop (`bodyWitnesses_eq`, the compiled form):
the witnesses so far in reverse. -/
def bodyWitnessesTR.go (fn : SymRef) (l : Label) : Nat → List Inst → List Witness → List Witness
  | _, [], acc => acc.reverse
  | i, x :: xs, acc => go fn l (i + 1) xs ((siteWitnesses fn l i (instRefs fn x)).reverse ++ acc)

def bodyWitnessesTR (fn : SymRef) (l : Label) (i : Nat) (xs : List Inst) : List Witness :=
  bodyWitnessesTR.go fn l i xs []

theorem bodyWitnessesTR.go_eq (fn : SymRef) (l : Label) :
    ∀ (i : Nat) (xs : List Inst) (acc : List Witness), go fn l i xs acc = acc.reverse ++ bodyWitnesses fn l i xs
  | _, [], acc => by simp [go, bodyWitnesses]
  | i, x :: xs, acc => by simp [go, bodyWitnesses, go_eq fn l (i + 1) xs]

@[csimp] theorem bodyWitnesses_eq : @bodyWitnesses = @bodyWitnessesTR := by
  funext fn l i xs
  simp [bodyWitnessesTR, bodyWitnessesTR.go_eq]

/-- The witnesses of a block: its body's, then its terminator's at the
body's length. -/
def blockWitnesses (fn : SymRef) (l : Label) (b : Block) : List Witness :=
  bodyWitnesses fn l 0 b.body ++ siteWitnesses fn l b.body.length (termRefs fn b.term)

/-- **A function's witnesses**: each of its references of a symbol, at
its site, in the order of its blocks and positions. -/
def funcWitnesses (f : Func) : List Witness :=
  f.blocks.flatMap fun lb => blockWitnesses f.name lb.1 lb.2

/-- **The witness holds in `f`**: `f` has a reference of the witness's
key at the witness's site. -/
def Witness.holds (w : Witness) (f : Func) : Prop := w ∈ funcWitnesses f

instance (w : Witness) (f : Func) : Decidable (w.holds f) := by unfold Witness.holds; infer_instance

/-- The symbols unit `g` defines (`Opt.Defines`). -/
def definedSet (g : Cfg.Unit) : Std.HashSet SymRef :=
  .ofList (g.funcs.map (·.name) ++ (g.globals.filter (·.init.isSome)).map (·.name))

/-- Every foreign reference of `g`, as a witness at its site, in order. -/
def candidates (g : Cfg.Unit) : List Witness :=
  let d := definedSet g
  g.funcs.flatMap fun f => (funcWitnesses f).filter fun w => !d.contains w.sym

/-- Keep the first witness of each key `(sym, call)`, with the keys seen
so far and the kept witnesses in reverse. -/
def firstOfEach.go : List Witness → Std.HashSet (SymRef × Bool) → List Witness → List Witness
  | [], _, acc => acc.reverse
  | w :: ws, seen, acc =>
    if seen.contains (w.sym, w.call) then go ws seen acc else go ws (seen.insert (w.sym, w.call)) (w :: acc)

/-- Keep the first witness of each key `(sym, call)`. -/
def firstOfEach (ws : List Witness) : List Witness := firstOfEach.go ws ∅ []

/-- **The witness plan** of unit `g`: one designated reference for each
foreign pair of its blocks' references (`ForeignRef g`, not the import
witnesses), its first. -/
def planOf (g : Cfg.Unit) : List Witness := firstOfEach (candidates g)

/-- The context a pass's `prep` gives: the unit and its witness plan, as
a set. -/
def UnitCtx.ofUnit (g : Cfg.Unit) : UnitCtx := { unit := g, plan := .ofList (planOf g) }

/-- **The check of a candidate** `f'` for `f`: it keeps every designated
reference of the plan that `f` holds. -/
def keepsPlan (plan : Std.HashSet Witness) (f f' : Func) : Bool :=
  let mine := (funcWitnesses f).filter plan.contains
  mine.isEmpty || (let kept := Std.HashSet.ofList (funcWitnesses f'); mine.all kept.contains)

end VerifiedCC.Compile.Opt
