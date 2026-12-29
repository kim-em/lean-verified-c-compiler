/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.CStep.SimPlug
import VerifiedCC.IR.Instr.Sem

/-!
# The premises of the simulation at `bf := true`

docs/design/BITFIELDS.md, BF-4b-iv-c-2. The lowering's proof at
`bf := true` (where `Typed` types the bit-field accesses) takes two
premises over C's reachable states that it does not prove. Both are
temporary.

* **`BfVolSafe`** is the volatile condition of a bit-field access
  (`BfVolAt`). At each pointer the designator's operand settles to (in
  the same memory), wherever C resolves the accessed field there, either
  the bytes that hold it have no volatile bit (`NoVolHit`), or the access
  touches a volatile object (`C.BFTouch`), `RedUB.volBitField`'s side
  condition beyond the settled redex, its `BFRedex` and its resolution.
  Only the access's own pointers are asked: an unrelated volatile object
  does not falsify it (`BfSafeTests.bfVolCond_N`, beside
  `allPtr_fails_N`). It cannot be dropped
  now. A nonvolatile `s.f` that shares a byte with a volatile `s.v`
  meets neither disjunct (the §2 counterexample on #999). BF-5
  discharges it from the intake plus an invariant. Given the source
  invariant, it holds at a state whose memory has no object of a
  volatile type (`NoVolObjs`, `bfVolAt_vol_of_inv`), so along a run
  where every memory C reaches has none (`bfVolSafe_of_noVolObjs`);
  `C.hasVolatile` reads qualifiers and array elements, not members (the
  slice has no volatile member: `Slice.memberOk`, applied by
  `Slice.compOk`). `BfSafeTests` checks single memories.
* **`BfIndetSafe`**: the right operand of a bit-field `=` that C settles
  is no indeterminate value (`BfIndetAt`; ledger 236). *Witness argued,
  not proved:* it holds where, at every expression state C reaches,
  every value a bit-field `=`'s right operand settles to (by the
  same-memory paths `BfIndetAt` checks) is determinate, including values
  carried through copies and through the results of assignments, on
  every branch C may take (an initialiser does not by itself make a
  value determinate). The PR that
  drops `head_bfassign`'s `hni` after the `Red.bfAssignIndet` value
  change (#1843) deletes it outright.

At `bf := false` neither premise is asked (`correctAt`'s hypotheses are
`bf = true → …`), so the compiler's statement is unchanged.

The two state predicates quantify over the `RStar` paths of the current
full expression whose endpoint memory is the state's (intermediate steps
may write; `RStar` has no builtin contraction and no `ExprConflict`
check), so a consumer at a matched state reads them at the head it
catches up to. `BfIndetAt` reads the settlement of the right operand as
a separate `RStar` path of the operand.
-/

namespace VerifiedCC.Proof.Lower

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.Sem VerifiedCC.Proof.CStep

/-- **The volatile condition of an access to the bit-field `i` of `c`
through the designator `x` with operand `k`**, in memory `m`: at each
pointer `q` that `k` settles to in `m` (`RStar` to `.loc q fp`), at
every placement C resolves there (`C.BFAt`), the field's bytes have no
volatile bit, or the access touches a volatile object (`C.BFTouch`,
`RedUB.volBitField`'s side condition). -/
def BfVolCond (L : C.Linked) (a : C.Act) (m : C.Mem) (x : Ast.Expr) (c i : Nat) (k : C.RExpr) : Prop :=
  ∀ q fp bo b o, RStar L a k m (.loc q fp) m → C.BFAt (L.comps a.unit) m c i q bo b o →
    IR.NoVolHit m b (o + C.bfCoverOff bo) (C.bfCoverLen bo) ∨
      ∃ blk, m.blocks b = some blk ∧ C.BFTouch ⟨L, a⟩ x c i blk bo o

/-- **The volatile condition at a state**: at an expression state, every
candidate head reached by an `RStar` path of its full expression ending
in the state's memory (the reflexive path included, so the designator's
operand `k₀` may still need evaluation) whose first operand is a
bit-field designator `x.i` meets `BfVolCond` at `k₀`, which separately
quantifies over where `k₀` settles. It holds at every other state. -/
def BfVolAt (L : C.Linked) : C.State → Prop
  | .expr e _ _ a _ m => ∀ (K : C.RExpr → C.RExpr) op ty x c i bty k₀ ks, IsCtx K →
      RStar L a e m (K (.op op ty (.op (.bitField x c i) bty [k₀] :: ks))) m → BfVolCond L a m x c i k₀
  | _ => True

/-- **No indeterminate value stored to a bit-field** (ledger 236,
temporary): at an expression state, for every bit-field `=` reached by
an `RStar` path of its full expression ending in the state's memory, a
value its right operand settles to by an `RStar` path ending in that
memory is no indeterminate one (`C.bfIndetVal`). -/
def BfIndetAt (L : C.Linked) : C.State → Prop
  | .expr e _ _ a _ m => ∀ (K : C.RExpr → C.RExpr) rv ty x c i bty c₀ l₀ kl kr w fp, IsCtx K →
      RStar L a e m (K (.op (.assign (.mk (.bitField x c i) bty c₀ l₀) rv) ty [.op (.bitField x c i) bty [kl], kr])) m →
      RStar L a kr m (.val w fp) m → C.bfIndetVal w = false
  | _ => True

/-- Both conditions at every state C reaches from `s` (in the open
semantics with environment `E`). -/
def BfSafeFrom (L : C.Linked) (E : C.EnvSpec) (s : C.State × List C.Event) : Prop :=
  ∀ ls s', Star (C.openLTS L E) s ls s' → BfVolAt L s'.1 ∧ BfIndetAt L s'.1

/-- **The volatile premise** (temporary; BF-5 discharges it): every state
C reaches from the startup memory `m₀` meets `BfVolAt`. -/
def BfVolSafe (L : C.Linked) (E : C.EnvSpec) (m₀ : C.Mem) : Prop :=
  ∀ ls s, Star (C.openLTS L E) (.wait [] m₀, []) ls s → BfVolAt L s.1

/-- **The indeterminate-value premise** (temporary, ledger 236; witness
argued, not proved: it holds where, at every expression state C
reaches, every value a bit-field `=`'s right operand settles to is
determinate, including values carried through copies and assignment
results, on every branch). The PR that drops `head_bfassign`'s
`hni` after #1843 deletes it. -/
def BfIndetSafe (L : C.Linked) (E : C.EnvSpec) (m₀ : C.Mem) : Prop :=
  ∀ ls s, Star (C.openLTS L E) (.wait [] m₀, []) ls s → BfIndetAt L s.1

theorem BfSafeFrom.init {L : C.Linked} {E : C.EnvSpec} {m₀ : C.Mem} (hv : BfVolSafe L E m₀)
    (hi : BfIndetSafe L E m₀) : BfSafeFrom L E (.wait [] m₀, []) :=
  fun ls s h => ⟨hv ls s h, hi ls s h⟩

theorem BfSafeFrom.star {L : C.Linked} {E : C.EnvSpec} {s s' : C.State × List C.Event} {ls}
    (h : BfSafeFrom L E s) (hs : Star (C.openLTS L E) s ls s') : BfSafeFrom L E s' :=
  fun _ _ h' => h _ _ (hs.trans h')

theorem BfSafeFrom.here {L : C.Linked} {E : C.EnvSpec} {s : C.State × List C.Event}
    (h : BfSafeFrom L E s) : BfVolAt L s.1 ∧ BfIndetAt L s.1 :=
  h [] s (.refl _)

end VerifiedCC.Proof.Lower
