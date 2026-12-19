/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Opt.Pass

/-!
# The witness plan of the kept imports

docs/design/OPT.md, section 2.1, *Imports are kept*. A pass decides
function by function, but the imports it must keep (`Opt.Foreign`) are
unit-wide: two deletions in two functions that are each harmless can
together erase a link's last reference to a shared-library function.
So `prep` computes once, from the input unit, a **witness plan**
(`planOf`): one designated reference (`Witness`) for each pair of a
foreign symbol and a reference kind (`Foreign g`), at its first site,
in the order of the unit's functions, blocks and positions. Each
function's `run` receives it (`UnitCtx.ofUnit`), and a candidate `f'` for
`f` is accepted only if it keeps every designated reference that `f`
holds (`keepsPlan`). The accepted functions then compose into a unit
that keeps every foreign pair (`Opt.imports_of_keeps`,
`Proof/Opt/Plan.lean`).

A site is a block's label and a position in its body (the body's length
for its terminator); a witness holds in a function when one of its
blocks with that label has, at that position, a reference of the
witness's key: a direct call of the symbol (`call`), or its address
named (not `call`). `Cfg.Ok` gives each block its own label, so the
site is the block's.
-/

namespace VerifiedCC.Compile.Opt

open VerifiedCC.IR VerifiedCC.IR.Cfg VerifiedCC.Proof.Opt

/-- The references at position `i` of block `b` of function `fn`: an
instruction's, or the terminator's at the body's length. -/
def siteRefs (fn : SymRef) (b : Block) (i : Nat) : List RefKey :=
  if h : i < b.body.length then instRefs fn b.body[i] else if i = b.body.length then termRefs fn b.term else []

/-- A reference of the witness's key. -/
def Witness.isKey (w : Witness) : RefKey → Bool
  | .call (some r) _ => w.call && r == w.sym
  | .sym r => !w.call && r == w.sym
  | _ => false

/-- **The witness holds in `f`**: `f` is the witness's function, and a
block of `f` with the witness's label has a reference of its key at its
position. -/
def Witness.holds (w : Witness) (f : Func) : Bool :=
  f.name == w.func && f.blocks.any fun lb => lb.1 == w.label && (siteRefs f.name lb.2 w.index).any w.isKey

/-- The witness a reference `k` at a site of `f` would be, if `k` is a
foreign reference of unit `g`. -/
def witnessOf (g : Cfg.Unit) (fn : SymRef) (l : Label) (i : Nat) : RefKey → Option Witness
  | .call (some r) _ => if foreignCallB g r then some ⟨r, true, fn, l, i⟩ else none
  | .sym r => if decide (Foreign g (r, .addr)) then some ⟨r, false, fn, l, i⟩ else none
  | _ => none

/-- Every foreign reference of `g`, as a witness at its site, in order. -/
def candidates (g : Cfg.Unit) : List Witness :=
  g.funcs.flatMap fun f => f.blocks.flatMap fun lb => (List.range (lb.2.body.length + 1)).flatMap fun i =>
    (siteRefs f.name lb.2 i).filterMap (witnessOf g f.name lb.1 i)

/-- Keep the first witness of each key `(sym, call)`. -/
def firstOfEach (ws : List Witness) : List Witness :=
  ws.foldl (fun acc w => if acc.any (fun v => v.sym == w.sym && v.call == w.call) then acc else acc ++ [w]) []

/-- **The witness plan** of unit `g`: one designated reference for each
foreign pair, its first. -/
def planOf (g : Cfg.Unit) : List Witness := firstOfEach (candidates g)

/-- The context a pass's `prep` gives: the unit and its witness plan. -/
def UnitCtx.ofUnit (g : Cfg.Unit) : UnitCtx := { unit := g, plan := planOf g }

/-- **The check of a candidate** `f'` for `f`: it keeps every designated
reference of the plan that `f` holds. -/
def keepsPlan (plan : List Witness) (f f' : Func) : Bool :=
  plan.all fun w => !(w.holds f) || w.holds f'

end VerifiedCC.Compile.Opt
