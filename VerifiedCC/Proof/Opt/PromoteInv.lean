/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Opt.PromotePrivState
import VerifiedCC.Proof.Opt.PromoteRound
import VerifiedCC.Compile.Opt.PromoteRw

/-!
# Slot promotion's invariant (M3-c-2)

docs/design/OPT.md, section 3.3 (M3). The invariant of the input's
executions that slot promotion's simulation (M3-c-2's second part) keeps,
one structure with three projections (the coordinator's DP2):

* `slot_private`: every promoted slot's instance is private
  (`Priv.Inv`, `Proof/Opt/PromotePrivState.lean`), proved of every
  reachable state (`Priv.inv_star`, `Priv.owned_priv_start`);
* `flow_sound`: at each activation's code, the analysis's state of each
  candidate (`proj`, the start state of the block folded over the
  instructions before, `stepC`) is true of the memory: a `live` bit means
  the current instance is a live block, a `det` bit means its bytes hold
  a determinate value at the candidate's type (`Holds`, as a store of
  it wrote them, which a load reads back rounded, `load_roundTrip`), and
  the rewritten activation's temporary of the candidate holds that value
  rounded (`roundVal`, what the rewrite's `roundExpr` computes);
* `claims_hold`: every claimed temporary holds a determinate value or
  has not been assigned (`.undef`; `claims_spec`'s step-indexed reading:
  a claimed read at a reachable point is of an assigned temporary).

The rewritten activations are given by their temporaries, one list in
the order of `actsOf`. The preservation of `flow_sound` and
`claims_hold`, and the simulation, are M3-c-2's second part.
-/

namespace VerifiedCC.Proof.Opt.Promote

open VerifiedCC.C VerifiedCC.IR VerifiedCC.IR.Cfg
open VerifiedCC.Compile.Opt (selection Sel Cand candTab stepC claimed promT)
open VerifiedCC.Proof.Opt (proj SState Determ)
open VerifiedCC.Bridge (frameAct memOf)
open VerifiedCC.Proof.Opt.Priv (actsOf)

/-- **The bytes of `b` hold the determinate value `v` at type `t`**, as a
store of it at offset 0 wrote them. -/
def Holds (m : Mem) (b : BlockId) (t : Sty) (v : Val) : Prop :=
  Determ v ∧ ∃ blk bs, m.blocks b = some blk ∧ Mem.encode (chunkOf t) v = some bs ∧
    Mem.getBytes blk 0 (chunkOf t).size = bs

/-- **Candidate `c`'s facts** in activation `a` at its bits `p`, with the
rewritten activation's temporaries `ρ'`. -/
structure CandOK (m : Mem) (a : Cfg.Act) (ρ' : Cfg.Temps) (c : Cand) (p : SState) : Prop where
  live : p.live = true → ∃ b blk, a.slots c.slot = some b ∧ m.blocks b = some blk ∧ blk.alive = true
  det : p.det = true → ∃ b v, a.slots c.slot = some b ∧ Holds m b c.ty v ∧
    ρ' ⟨c.ty, promT (Compile.Ssa.modulus a.fn) c c.ty⟩ = Proof.Opt.roundVal c.ty v

/-- **The analysis's state is true at the code `body`, `term`** of
`a.fn`: the rest of a block, every candidate's bits there (the block's
start state folded over the instructions before) true of `m`. -/
def FlowAt (m : Mem) (a : Cfg.Act) (ρ' : Cfg.Temps) (body : List Inst) (term : Term) : Prop :=
  ∃ l blk pre, a.fn.block l = some blk ∧ term = blk.term ∧ blk.body = pre ++ body ∧
    ∀ c ∈ (selection a.fn).cands,
      CandOK m a ρ' c (proj c.idx (pre.foldl (stepC (candTab (selection a.fn).cands) (selection a.fn).claims)
        ((selection a.fn).st l)))

/-- Every claimed temporary holds a determinate value, or has not been
assigned. -/
def ClaimsAt (a : Cfg.Act) : Prop :=
  ∀ x, claimed (selection a.fn).claims x = true → a.temps x = .undef ∨ Determ (a.temps x)

/-- The code each activation of a state runs, with the activation (the
order of `actsOf`). -/
def codesOf : Cfg.State → List (Cfg.Act × List Inst × Term)
  | .run body term a stk _ => (a, body, term) :: stk.map frameCode
  | .wait stk _ => stk.map frameCode
  | _ => []
where
  frameCode : Cfg.Frame → Cfg.Act × List Inst × Term
    | .internal _ body term a => (a, body, term)
    | .pending _ _ _ _ _ body term a => (a, body, term)

/-- **The analysis's states are true** in `S`, with the rewritten
activations' temporaries `ρs`. -/
def FlowSound (S : Cfg.State) (ρs : List Cfg.Temps) : Prop :=
  (codesOf S).length = ρs.length ∧ ∀ x ∈ (codesOf S).zip ρs, FlowAt (memOf S) x.1.1 x.2 x.1.2.1 x.1.2.2

/-- **Slot promotion's invariant** of the input's state `S`, with the
rewritten activations' temporaries `ρs`, above the symbols' blocks
(`n₀`). -/
structure Inv (n₀ : Nat) (S : Cfg.State) (ρs : List Cfg.Temps) : Prop where
  slot_private : Priv.Inv n₀ S
  flow_sound : FlowSound S ρs
  claims_hold : ∀ a ∈ actsOf S, ClaimsAt a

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
  ⟨Priv.inv_of_start h, ⟨rfl, fun _ h => by simp [codesOf] at h⟩, fun a ha => by simp [actsOf] at ha⟩

end VerifiedCC.Proof.Opt.Promote
