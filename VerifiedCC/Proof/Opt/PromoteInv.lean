/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Opt.PromotePrivState
import VerifiedCC.Proof.Opt.PromoteRound
import VerifiedCC.Proof.Ssa.Value
import VerifiedCC.Compile.Opt.PromoteRw

/-!
# Slot promotion's invariant: its definition (M3-c-2)

docs/design/OPT.md, section 3.3 (M3). This file defines the invariant
of the input's executions that slot promotion's simulation (M3-c-2b)
keeps. It is one structure (the coordinator's DP2) with four projections.
Each activation is tracked (`Trk`) by three things:

* its point, the label and position the SSA value proof's `Ssa.adv`
  tracks (`Ssa.Pt`). A suspended caller's point is its call, and its
  code resumes after the call (`codesOf`'s offset 1);
* whether it runs the rewrite (`rw`: an activation of a function the
  pass rewrote and reported changed). Only such an activation owes the
  flow and claim facts, and its function is in SSA form of its
  non-floating temporaries (`Cfg.SsaIntF`, the pass's `needsSsa`);
* the temporaries of the rewritten activation: those of the rewrite
  before SSA construction (`rwFunc`), whose promoted temporaries are
  `promT`'s, unversioned.

The projections:

* `slot_private`: every promoted slot's instance is private
  (`Priv.Inv`, proved of every reachable state in
  `Proof/Opt/PromotePrivState.lean`, `Priv.owned_priv_start`);
* `slot_owned`: such an instance is exclusively its slot's. No other
  slot of any activation maps to it, no other activation's live list
  holds it (so no other `free` or return frees it), and its block is
  the units' own, not the loader's data (`Excl`: no `EnvOps.free` or
  `loaderWrite` reaches it);
* `flow_sound`: at a rewriting activation's point, each candidate's bits
  in the analysis's state there (`proj` of the block's start state
  folded over the instructions before the point, `stepC`) are true of
  the memory and of the rewritten temporaries (`CandOK`). A `live` bit
  means the current instance is a live object. A `det` bit means the
  current instance is a live object whose bytes at offset 0 are the
  encoding of a determinate value at the candidate's type (`SlotHolds`),
  and the candidate's temporary holds that value rounded (`roundVal`,
  what `roundExpr` computes). A load of those bytes reads that value
  back (`Proof.Opt.load_roundTrip`, `loadV_roundTrip`), given the
  load's own access facts;
* `claims_hold`: at a rewriting activation's point, every claimed
  temporary whose definition site is in scope there (`DefIn`: earlier
  in the block, a parameter of the block, or in a dominating block)
  holds a determinate value. An execution reaches the point only
  through that definition, so a claimed read in SSA form is of an
  assigned temporary.

Preserving `slot_owned`, `flow_sound` and `claims_hold`, and the
simulation, are M3-c-2b.
-/

namespace VerifiedCC.Proof.Opt.Promote

open VerifiedCC.C VerifiedCC.IR VerifiedCC.IR.Cfg
open VerifiedCC.Compile.Opt (selection Sel Cand candTab stepC claimed promT)
open VerifiedCC.Proof.Opt (proj SState Determ)
open VerifiedCC.Bridge (frameAct memOf)
open VerifiedCC.Proof.Opt.Priv (actsOf candSlots Owned)

/-- **The bytes of `b` at offset 0 are the encoding of the determinate
value `v` at type `t`**: an equation of bytes only. That the block is a
live object is `LiveObj`'s; bounds and the access's legality are the
load rule's, at the load. -/
def SlotHolds (m : Mem) (b : BlockId) (t : Sty) (v : Val) : Prop :=
  Determ v ∧ ∃ blk bs, m.blocks b = some blk ∧ Mem.encode (chunkOf t) v = some bs ∧
    Mem.getBytes blk 0 (chunkOf t).size = bs

/-- A live object block. -/
def LiveObj (m : Mem) (b : BlockId) : Prop := ∃ blk, m.blocks b = some blk ∧ blk.alive = true ∧ blk.isObject = true

/-- **Candidate `c`'s facts** in activation `a` at its bits `p`, with the
rewritten activation's temporaries `ρ'`. The `det` fact carries the
instance's own facts, so that it does not depend on the `live` bit (the
check compares the masks separately on an edge). -/
structure CandOK (m : Mem) (a : Cfg.Act) (ρ' : Cfg.Temps) (c : Cand) (p : SState) : Prop where
  live : p.live = true → ∃ b, a.slots c.slot = some b ∧ LiveObj m b
  det : p.det = true → ∃ b v, a.slots c.slot = some b ∧ LiveObj m b ∧ SlotHolds m b c.ty v ∧
    ρ' ⟨c.ty, promT (Compile.Ssa.modulus a.fn) c c.ty⟩ = Proof.Opt.roundVal c.ty v

/-- **The analysis's state is true at position `k` of block `l`** of
`a.fn`, the code `body`, `term` being the rest of that block: every
candidate's bits there (the block's start state folded over its first
`k` instructions) true of `m` and `ρ'`. -/
def FlowAt (m : Mem) (a : Cfg.Act) (ρ' : Cfg.Temps) (l : IR.Label) (k : Nat) (body : List Inst) (term : Term) : Prop :=
  ∃ blk, a.fn.block l = some blk ∧ body = blk.body.drop k ∧ term = blk.term ∧
    ∀ c ∈ (selection a.fn).cands,
      CandOK m a ρ' c (proj c.idx ((blk.body.take k).foldl
        (stepC (candTab (selection a.fn).cands) (selection a.fn).claims) ((selection a.fn).st l)))

/-- `x`'s definition site is in scope at position `i` of block `l`: an
instruction earlier in the block or in a dominating block
(`Ssa.Scope`), or a parameter of the block or of a dominating one. -/
def DefIn (f : Func) (x : ATemp) (l : IR.Label) (i : Nat) : Prop :=
  ∃ l' j, DefAt f x l' j ∧
    match j with
    | some j => Ssa.Scope f l' j l i
    | none => l' = l ∨ Dominates f l' l

/-- **Every claimed temporary in scope at position `i` of block `l`
holds a determinate value.** -/
def ClaimsAt (a : Cfg.Act) (l : IR.Label) (i : Nat) : Prop :=
  ∀ x, claimed (selection a.fn).claims x = true → DefIn a.fn x l i → Determ (a.temps x)

/-- An activation's tracking: its point (a suspended caller's is its
call), whether it runs the rewrite, and the rewritten activation's
temporaries. -/
structure Trk where
  pt : Ssa.Pt
  rw : Bool
  temps : Cfg.Temps

/-- The code each activation of a state runs, with the activation and
the offset of the code's start past its point (0 for the running
activation, 1 for a suspended caller, whose point is its call), in the
order of `actsOf`. -/
def codesOf : Cfg.State → List (Cfg.Act × List Inst × Term × Nat)
  | .run body term a stk _ => (a, body, term, 0) :: stk.map frameCode
  | .wait stk _ => stk.map frameCode
  | _ => []
where
  frameCode : Cfg.Frame → Cfg.Act × List Inst × Term × Nat
    | .internal _ body term a => (a, body, term, 1)
    | .pending _ _ _ _ _ body term a => (a, body, term, 1)

/-- One activation's flow and claim facts, if it runs the rewrite. -/
def ActFlow (m : Mem) (x : Cfg.Act × List Inst × Term × Nat) (t : Trk) : Prop :=
  t.rw = true → SsaIntF x.1.fn ∧ FlowAt m x.1 t.temps t.pt.1 (t.pt.2 + x.2.2.2) x.2.1 x.2.2.1 ∧
    ClaimsAt x.1 t.pt.1 (t.pt.2 + x.2.2.2)

/-- **The analysis's states and the claims are true** in `S`, with the
activations' tracking `ts`. -/
def FlowSound (S : Cfg.State) (ts : List Trk) : Prop :=
  (codesOf S).length = ts.length ∧ ∀ x ∈ (codesOf S).zip ts, ActFlow (memOf S) x.1 x.2

/-- No slot of `a` maps to `b`, and `a`'s live list does not hold it. -/
def FreeOf (b : BlockId) (a : Cfg.Act) : Prop := (∀ s, a.slots s ≠ some b) ∧ b ∉ a.live

/-- `b` is the instance of exactly one slot of `a`, a candidate. -/
def OwnedBy (b : BlockId) (a : Cfg.Act) : Prop :=
  ∃ s, s ∈ candSlots a.fn ∧ a.slots s = some b ∧ ∀ s', a.slots s' = some b → s' = s

/-- **`b` is exclusively one candidate's instance** in the activations
`L`, and its block is the units' own (no environment `free`, no loader
write). -/
def Excl (m : Mem) (b : BlockId) (L : List Cfg.Act) : Prop :=
  (∀ blk, m.blocks b = some blk → blk.owner = .unit ∧ blk.loaderData = none) ∧
    ∃ L₁ A L₂, L = L₁ ++ A :: L₂ ∧ OwnedBy b A ∧ ∀ a ∈ L₁ ++ L₂, FreeOf b a

/-- **Slot promotion's invariant** of the input's state `S`, with the
activations' tracking `ts`, above the symbols' blocks (`n₀`). -/
structure Inv (n₀ : Nat) (S : Cfg.State) (ts : List Trk) : Prop where
  slot_private : Priv.Inv n₀ S
  slot_owned : ∀ b, n₀ ≤ b → Owned b S → Excl (memOf S) b (actsOf S)
  flow_sound : FlowSound S ts

/-- `flow_sound`'s claim facts (`ActFlow`'s last component), as a
projection. -/
theorem Inv.claims_hold {n₀ : Nat} {S : Cfg.State} {ts : List Trk} (h : Inv n₀ S ts) :
    ∀ x ∈ (codesOf S).zip ts, x.2.rw = true → ClaimsAt x.1.1 x.2.pt.1 (x.2.pt.2 + x.1.2.2.2) :=
  fun x hx hr => (h.flow_sound.2 x hx hr).2.2

theorem codesOf_acts (S : Cfg.State) : (codesOf S).map (·.1) = actsOf S := by
  cases S with
  | run body term a stk m =>
    simp only [codesOf, actsOf, List.map_cons, List.map_map]
    congr 1
    apply List.map_congr_left
    intro fr _
    cases fr <;> rfl
  | wait stk m =>
    simp only [codesOf, actsOf, List.map_map]
    apply List.map_congr_left
    intro fr _
    cases fr <;> rfl
  | _ => rfl

/-- **At the start**, with no activation. -/
theorem inv_start {gs : List Cfg.Unit} {m₀ : Mem} (h : Proof.Opt.Start gs m₀) : Inv m₀.next (.wait [] m₀) [] :=
  ⟨Priv.inv_of_start h, fun _ _ hO => by obtain ⟨a, ha, -⟩ := hO; simp [actsOf] at ha,
    ⟨rfl, fun _ h => by simp [codesOf] at h⟩⟩

end VerifiedCC.Proof.Opt.Promote
