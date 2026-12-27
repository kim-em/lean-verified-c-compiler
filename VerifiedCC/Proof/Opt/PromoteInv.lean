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
keeps, for the pass's choice `En` of the functions it rewrote (by
unit). It is one structure (the coordinator's DP2). Each activation is
tracked (`Trk`) by three things, which `flow_sound` binds to it
(`ActFlow`):

* its point, the label and position the SSA value proof's `Ssa.adv`
  tracks (`Ssa.Pt`), in a block reachable from the entry (`CodeAt`). The
  running activation's code is the rest of the block from the point; a
  suspended caller's point is its call (with the frame's destination),
  and its code the rest after the call, as `Ssa.ActAt` and
  `Ssa.CallerAt` have it;
* whether it runs the rewrite (`rw`), exactly when `En` holds of its
  unit and function. Only such an activation owes the flow and claim
  facts, and its function is in SSA form of its non-floating
  temporaries (`Cfg.SsaIntF`, the pass's `needsSsa`);
* the temporaries of the rewritten activation: those of the rewrite
  before SSA construction (`rwFunc`), whose promoted temporaries are
  `promT`'s, unversioned. The invariant constrains only those cache
  entries (`CandOK.det`); that the record is the rewritten activation's
  temporaries is the simulation relation's (2b).

The fields:

* `slot_private`: every promoted slot's instance is private
  (`Priv.Inv`, proved of every reachable state in
  `Proof/Opt/PromotePrivState.lean`, `Priv.owned_priv_start`);
* `slot_inst`: a candidate slot's instance has its allocation's
  attributes (`SlotInst`: the slot's size, alignment and type, a
  writable object of the units' own, no loader mark), which with the
  candidate's checks give a replaced load's bounds, alignment and
  `NoVolHit`, and rule out `EnvOps.free` and `loaderWrite` on it;
* `live_below`: every live list holds blocks already allocated, so an
  allocation's new block is in none;
* `slot_owned`: a promoted instance is exclusively its slot's. No other
  slot of any activation maps to it, and no other activation's live
  list holds it, so no other `free` or return frees it (`Excl`);
* `flow_sound`: the tracking describes the activations, and at a
  rewriting activation's point each candidate's `live` and `det` bits
  in the analysis's state there (`proj` of the block's start state folded over the
  instructions executed, `stepC`; after the call for a suspended
  caller) are true of the memory and of the rewritten temporaries
  (`CandOK`). A `live` bit means the current instance is a live object.
  A `det` bit means the current instance is a live object whose bytes
  at offset 0 are the encoding of a determinate value at the
  candidate's type (`SlotHolds`), and the candidate's temporary holds
  that value rounded (`roundVal`, what `roundExpr` computes). A load of
  those bytes reads that value back (`Proof.Opt.load_roundTrip`,
  `loadV_roundTrip`), given the load's access facts (`slot_inst`).
  The `set` bit carries no fact here: it is a guard of replaceability
  only;
* `claims_hold` (a projection of `flow_sound`): at a rewriting
  activation's point, every claimed temporary whose definition site is
  in scope there (`DefIn`: earlier in the block, a parameter of the
  block, or in a dominating block) holds a determinate value. The point
  is reachable and the function in SSA form, so an execution reaches it
  only through that definition, and a claimed read is of an assigned
  temporary.

Preserving all but `slot_private`, and the simulation, are M3-c-2b.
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

/-- **A parameter candidate's facts at its function's entry**, after
the prologue: its instance a live object holding the encoding of a
determinate value at its type, and its temporary holding that value
rounded (what `CandOK`'s `det` asks, which with `LiveObj` gives its
`live`). -/
def ParOK (m : Mem) (a : Cfg.Act) (ρ' : Cfg.Temps) (c : Cand) : Prop :=
  ∃ b v, a.slots c.slot = some b ∧ LiveObj m b ∧ SlotHolds m b c.ty v ∧
    ρ' ⟨c.ty, promT (Compile.Ssa.modulus a.fn) c c.ty⟩ = Proof.Opt.roundVal c.ty v

/-- **The analysis's state is true at position `k` of block `l`** of
`a.fn`: for every candidate, the implications of its `live` and `det`
bits there (the block's start state folded over its first `k`
instructions; `CandOK`) true of `m` and `ρ'` (the `set` bit carries
none). -/
def FlowAt (m : Mem) (a : Cfg.Act) (ρ' : Cfg.Temps) (l : IR.Label) (k : Nat) : Prop :=
  ∃ blk, a.fn.block l = some blk ∧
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

/-- An activation of a state with its code: the running one (`dst =
none`), or a suspended caller, waiting at a call with destination `d`
(`dst = some d`). -/
structure Code where
  act : Cfg.Act
  body : List Inst
  term : Term
  dst : Option (Option ATemp)

/-- The activations of a state with their code, in the order of
`actsOf`. -/
def codesOf : Cfg.State → List Code
  | .run body term a stk _ => ⟨a, body, term, none⟩ :: stk.map frameCode
  | .wait stk _ => stk.map frameCode
  | _ => []
where
  frameCode : Cfg.Frame → Code
    | .internal d body term a => ⟨a, body, term, some d⟩
    | .pending _ _ _ _ d body term a => ⟨a, body, term, some d⟩

/-- **The code is at the point** `p` of a block reachable from the
entry: for the running activation, the rest of the block from position
`p.2`, at most its body's length; for a suspended caller, a call with
its destination at `p.2` (or, for a caller with no destination, a
`callMem`), and the rest of the block after it (as
`Ssa.ActAt` and `Ssa.CallerAt`). -/
def CodeAt (x : Code) (p : Ssa.Pt) : Prop :=
  (∃ ls, Path x.act.fn x.act.fn.entry ls p.1) ∧ ∃ blk, x.act.fn.block p.1 = some blk ∧ x.term = blk.term ∧
    match x.dst with
    | none => p.2 ≤ blk.body.length ∧ x.body = blk.body.drop p.2
    | some d => ((∃ f sig args, blk.body[p.2]? = some (.op (.call d f sig args))) ∨
        d = none ∧ ∃ y f sig n al args, blk.body[p.2]? = some (.callMem y f sig n al args)) ∧
      x.body = blk.body.drop (p.2 + 1)

/-- Where the analysis's state is read: the point itself for the running
activation, after the call for a suspended caller (the state its
resumption continues from). -/
def Code.flowPos (x : Code) (p : Ssa.Pt) : Nat := if x.dst.isSome then p.2 + 1 else p.2

/-- **One activation's tracking describes it**: its code is at its
point, it runs the rewrite exactly when the pass's choice `En` rewrote
its function (of its unit), and then its function is in SSA form, the
`live` and `det` bits' implications hold after the instructions it
executed (`FlowAt`), and the
claims in scope at its point (before a suspended caller's call) hold. -/
def ActFlow (En : Nat → Func → Bool) (m : Mem) (x : Code) (t : Trk) : Prop :=
  CodeAt x t.pt ∧ t.rw = En x.act.unit x.act.fn ∧
    (t.rw = true → SsaIntF x.act.fn ∧ FlowAt m x.act t.temps t.pt.1 (x.flowPos t.pt) ∧
      ClaimsAt x.act t.pt.1 t.pt.2)

/-- **The tracking describes the activations of `S`**, one record each,
in order. -/
def FlowSound (En : Nat → Func → Bool) (S : Cfg.State) (ts : List Trk) : Prop :=
  (codesOf S).length = ts.length ∧ ∀ x ∈ (codesOf S).zip ts, ActFlow En (memOf S) x.1 x.2

/-- **A candidate slot's instance has its allocation's attributes**: the
slot's declared size, alignment and type (`Cfg.AllocSlots`), a writable
object of the units' own (owner `.unit`), with no loader mark. With the
candidate's checks (`cand_spec`: its accesses of the slot's full size at
an alignment dividing the slot's, of a non-volatile type) this gives a
replaced load's bounds, alignment and `NoVolHit`. -/
def SlotInst (m : Mem) (a : Cfg.Act) (s : SlotId) (b : BlockId) : Prop :=
  ∃ d blk, a.fn.slotDecl s = some d ∧ m.blocks b = some blk ∧ blk.size = d.size ∧ blk.align = d.align ∧
    blk.ty = a.fn.tables.declTy a.unit d.type ∧ blk.kind = .object true ∧ blk.owner = .unit ∧
    blk.loaderData = none

/-- No slot of `a` maps to `b`, and `a`'s live list does not hold it. -/
def FreeOf (b : BlockId) (a : Cfg.Act) : Prop := (∀ s, a.slots s ≠ some b) ∧ b ∉ a.live

/-- `b` is the instance of exactly one slot of `a`, a candidate. -/
def OwnedBy (b : BlockId) (a : Cfg.Act) : Prop :=
  ∃ s, s ∈ candSlots a.fn ∧ a.slots s = some b ∧ ∀ s', a.slots s' = some b → s' = s

/-- **`b` is exclusively one candidate's instance** in the activations
`L`. -/
def Excl (b : BlockId) (L : List Cfg.Act) : Prop :=
  ∃ L₁ A L₂, L = L₁ ++ A :: L₂ ∧ OwnedBy b A ∧ ∀ a ∈ L₁ ++ L₂, FreeOf b a

/-- **Slot promotion's invariant** of the input's state `S`, with the
activations' tracking `ts`, above the symbols' blocks (`n₀`), for the
pass's choice `En` of rewritten functions. -/
structure Inv (En : Nat → Func → Bool) (n₀ : Nat) (S : Cfg.State) (ts : List Trk) : Prop where
  slot_private : Priv.Inv n₀ S
  slot_inst : ∀ a ∈ actsOf S, ∀ s ∈ candSlots a.fn, ∀ b, a.slots s = some b → SlotInst (memOf S) a s b
  live_below : ∀ a ∈ actsOf S, ∀ b ∈ a.live, b < (memOf S).next
  slot_owned : ∀ b, n₀ ≤ b → Owned b S → Excl b (actsOf S)
  flow_sound : FlowSound En S ts
  /-- The result objects' ids (`Act.tmps`, of `Inst.callMem`) are below
  `next`. -/
  tmps_below : ∀ a ∈ actsOf S, ∀ b ∈ a.tmps, b < (memOf S).next
  /-- No slot's instance is a result object. -/
  tmps_free : ∀ a ∈ actsOf S, ∀ b ∈ a.tmps, ∀ x ∈ actsOf S, ∀ s, x.slots s ≠ some b

/-- `flow_sound`'s claim facts, as a projection. -/
theorem Inv.claims_hold {En : Nat → Func → Bool} {n₀ : Nat} {S : Cfg.State} {ts : List Trk}
    (h : Inv En n₀ S ts) :
    ∀ x ∈ (codesOf S).zip ts, x.2.rw = true → ClaimsAt x.1.act x.2.pt.1 x.2.pt.2 :=
  fun x hx hr => ((h.flow_sound.2 x hx).2.2 hr).2.2

theorem codesOf_acts (S : Cfg.State) : (codesOf S).map (·.act) = actsOf S := by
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
theorem inv_start {En : Nat → Func → Bool} {gs : List Cfg.Unit} {m₀ : Mem} (h : Proof.Opt.Start gs m₀) :
    Inv En m₀.next (.wait [] m₀) [] :=
  ⟨Priv.inv_of_start h, fun _ ha => by simp [actsOf] at ha, fun _ ha => by simp [actsOf] at ha,
    fun _ _ hO => by obtain ⟨a, ha, -⟩ := hO; simp [actsOf] at ha,
    ⟨rfl, fun _ h => by simp [codesOf] at h⟩, fun _ ha => by simp [actsOf] at ha,
    fun _ ha => by simp [actsOf] at ha⟩

end VerifiedCC.Proof.Opt.Promote
