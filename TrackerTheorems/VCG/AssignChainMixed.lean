/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCLogic.AssignChain
import VerifiedCCLogic.AssignLv
import VerifiedCCLogic.IncAsg
import TrackerTheorems.VCG.AssignChainLt
import TrackerTheorems.VCG.FrameStore
import TrackerTheorems.VCG.RdAsgCmp
import TrackerTheorems.VCG.ReachStore

/-!
# A chained assignment whose head is an lvalue

`lhs = x₁ = … = xₖ = e;` (naugraph.c:272 and 426, `count[i] = bmin =
bmax = cnt;`): the tail `x₁ = … = e` a chain of `AsgChain`
(`AssignChain.lean`, variables of their own blocks `B`, every link
storing `bs`), and the head `lhs` an lvalue that `locVal` locates at
offset `off` of a block `b ∉ B` (`*(count + i)`), without side effects.
The evaluations of the outer assignment's two operands, the designator
`lhs` and the tail, are unsequenced, and the outer store follows the
value computations of both (C17 6.5.16p3): the head's location may be
computed before, between or after the tail's stores, and a tail store
left pending (`Red.defer`) may be lifted past the head's node
(`Red.pendLift`). These premises rule out the conflicts of 6.5p2 and
keep the head's evaluation fixed: no lvalue the head reads designates a
block of `B` (`LinkG.avoid`, `LoadsAvoid`), and the head's
subexpressions have the same values in every memory `M` with
`StoresIn B m M` (`LinkG.agree`, `ValsAgree`), so its forms are those
of the start memory (`PE.agree`) and its accesses are off `B`
(`red_PE_avoid`). The store itself is defined by the writable-slot
premise at the head's location (`LinkG.slot`, `SlotAt`).

* `LinkG`: the head's premises.
* `LinkG.red_val`, `LinkG.red_node`, `LinkG.red_exists`,
  `LinkG.not_redUB`, `LinkG.inert_node`: the head's node.
* `HdF`, `ChainForms.assignG`: the forms of `lhs = rhs` over the tail's
  (`ChainForms`), themselves a link's: `b :: B`, ending at the tail's
  end with the head's store, at `off`.
* `AsgChain.formsW`, `ChainForms.assignG`, `reach_assignChainG`: the
  statement.
* `reach_vcg_assignChainMixed`: over the frame, the tail's variables the
  frame's integer slots (`FrB.store`) and the head's block the
  environment's heap (`FrB.setMem_heap`).

The head's location is a literal block pointer (`.blk b off`). A store
through an ambiguous `malloc` result (`.amb`) is proved in the literal
view and lifted to the real state by `reach_of_view` (`AmbRun.lean`), as
for any store of the fragment (`ReachStore.lean`): for a pointer whose
ambiguity class is one the view selects (`inKc`), from a real state
already related to the view's by `SimR`.

*Scope*: every link stores `bs` (no conversion between links); the
head's value is not used (the chain is a statement).
-/

namespace VerifiedCC.Logic.VCG

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast
  TrackerTheorems.Run

/-! ### The head -/

/-- No access recorded in `r` is to a block of `B`. -/
def TAvoidB (B : List BlockId) (r : RExpr) : Prop := ∀ bx ∈ B, TAvoid bx r

/-- **The head of a chain**, `lhs`, over a tail storing into the blocks
`B` from `m`: located at offset `off` of block `b ∉ B`, a slot there,
not volatile, accessed with chunk `c` at alignment `al`, an integer type
other than `_Bool` or a pointer type; `bs` encodes `w` at `c`. No lvalue
it reads designates a block of `B` (`avoid`), and its subexpressions
have the same values in every memory `M` with `StoresIn B m M`, any
bytes stored into the blocks of `B` (`agree`). -/
structure LinkG (X : Ctx) (m : Mem) (B : List BlockId) (lhs : Ast.Expr) (b off : Nat) (c : Chunk) (al : Nat)
    (w : Val) (bs : List AByte) : Prop where
  loc : locVal X m lhs = some (.blk b off .whole)
  vol : volFree X lhs = true
  acc : accessOf X.L.target (X.L.enums X.act.unit) lhs.ty = some (c, al)
  slot : SlotAt m b off c.size al
  enc : Mem.encode c w = some bs
  len : bs.length = c.size
  ty : lhs.ty.quals.volatile = false ∧ ((∃ k, lhs.ty.ty = .int k ∧ k ≠ .bool) ∨ ∃ q, lhs.ty.ty = .pointer q)
  notB : b ∉ B
  avoid : ∀ bx ∈ B, LoadsAvoid X m bx lhs
  agree : ∀ M, StoresIn B m M → ∀ e₀, Sub e₀ lhs → ValsAgree X M m e₀

section
variable {X : Ctx} {m M : Mem} {B : List BlockId} {lhs rhs : Ast.Expr} {b off : Nat} {c : Chunk} {al : Nat}
  {w : Val} {bs : List AByte} {ty : QualType}

theorem LinkG.lhs_done (h : LinkG X m B lhs b off c al w bs) {kl : RExpr} (hk : PE X m lhs kl)
    (hd : kl.done.isSome) : ∃ fp, Reads fp ∧ kl = .loc (.blk b off .whole) fp := by
  obtain ⟨q, fp, hq, hf, rfl⟩ := hk.done_loc hd (by simp [h.loc])
  rw [h.loc] at hq; cases hq; exact ⟨fp, hf, rfl⟩

theorem LinkG.slotM (h : LinkG X m B lhs b off c al w bs) (hM : StoresIn B m M) : SlotAt M b off c.size al := by
  obtain ⟨blk, hb, h'⟩ := h.slot; exact ⟨blk, (hM.blocks h.notB).trans hb, h'⟩

/-- Reads off `B` and writes into `B` do not conflict, either way. -/
theorem not_conflict_avoidB {f g : Footprint} (hf : Reads f) (ha : ∀ t ∈ f, t.blk ∉ B) (hg : WritesIn B g) :
    ¬ Conflict f g ∧ ¬ Conflict g f := by
  constructor
  · rintro ⟨x, hx, y, hy, hs, hw⟩
    rcases hw with hw | hw
    · rw [hf x hx] at hw; cases hw
    · exact ha x hx (hs.2.2.1 ▸ hg y hy hw)
  · rintro ⟨y, hy, x, hx, hs, hw⟩
    rcases hw with hw | hw
    · exact ha x hx (hs.2.2.1.symm ▸ hg y hy hw)
    · rw [hf x hx] at hw; cases hw

theorem writesIn_reads_append {f g : Footprint} (hf : Reads f) (hg : WritesIn B g) : WritesIn B (f ++ g) := by
  intro x hx hw
  rcases List.mem_append.1 hx with hx | hx
  · rw [hf x hx] at hw; cases hw
  · exact hg x hx hw

/-- **The node with its operands evaluated has a step**, in a memory
where the head is a slot, when the tail's writes are into `B` and the
head's reads are off it. -/
theorem LinkG.red_exists (h : LinkG X m B lhs b off c al w bs) {fl f : Footprint} (hfl : Reads fl)
    (hal : ∀ t ∈ fl, t.blk ∉ B) (hf : WritesIn B f) {M₁ : Mem} (hs : SlotAt M₁ b off c.size al) :
    ∃ r' m', Red X (.op (.assign lhs rhs) ty [.loc (.blk b off .whole) fl, .val w f]) M₁ r' m' := by
  obtain ⟨h₁, h₂⟩ := not_conflict_avoidB hfl hal hf
  exact ⟨_, _, .assign h.ty.1 h.acc (noConflict_pair h₁ h₂) (store_slot hs h.enc)
    (not_writeClash_writesIn (writesIn_reads_append hfl hf) (by simpa [asgLTouch] using h.notB))⟩

/-- The steps of the node with its operands evaluated that make a value:
the store. -/
theorem LinkG.red_val (h : LinkG X m B lhs b off c al w bs) {kl k : RExpr} (hl : PE X m lhs kl)
    (hs : SlotAt M b off c.size al) (hv : k.done.isSome → ∃ f, k = .val w f) {v' : Val} {fp' : Footprint}
    {m' : Mem} (hred : Red X (.op (.assign lhs rhs) ty [kl, k]) M (.val v' fp') m') :
    ∃ fl f, Reads fl ∧ kl = .loc (.blk b off .whole) fl ∧ k = .val w f ∧ v' = w ∧ m' = setMem M b off bs ∧
      fp' = fl ++ f ++ [asgLTouch M lhs b off c] := by
  obtain ⟨htv, hty⟩ := h.ty
  have ha := h.acc
  cases hred
  all_goals first
    | (rcases hty with ⟨k, hk, -⟩ | ⟨q, hq⟩ <;> simp_all [Ast.Expr.ty]; done)
    | (cases hl; done)
    | skip
  have hst := ‹M.Store _ _ _ _ _ _ _›
  have hacc := ‹accessOf X.L.target (X.L.enums X.act.unit) _ = some _›
  rw [ha] at hacc
  simp only [Option.some.injEq, Prod.mk.injEq] at hacc
  obtain ⟨rfl, rfl⟩ := hacc
  obtain ⟨fl, hfl, hkl⟩ := h.lhs_done hl (by simp [RExpr.done])
  cases hkl
  obtain ⟨f, hf⟩ := hv (by simp [RExpr.done])
  cases hf
  obtain ⟨rfl, rfl, rfl⟩ := store_slot_inv hs h.enc hst
  exact ⟨_, _, hfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **The steps of the head's node**: a pending store of the tail lifted
past it, or the store, made or deferred. -/
theorem LinkG.red_node (h : LinkG X m B lhs b off c al w bs) {kl k : RExpr} (hl : PE X m lhs kl)
    (hs : SlotAt M b off c.size al) (hv : k.done.isSome → ∃ f, k = .val w f) {r' : RExpr} {m' : Mem}
    (hred : Red X (.op (.assign lhs rhs) ty [kl, k]) M r' m') :
    (∃ st k₀, k = .pend st k₀ ∧ r' = .pend st (.op (.assign lhs rhs) ty [kl, k₀]) ∧ m' = M) ∨
      ∃ fl f, Reads fl ∧ kl = .loc (.blk b off .whole) fl ∧ k = .val w f ∧
        ((r' = .val w (fl ++ f ++ [asgLTouch M lhs b off c]) ∧ m' = setMem M b off bs) ∨
          (r' = .pend (asgLPend b off bs) (.val w (fl ++ f ++ [asgLTouch M lhs b off c])) ∧ m' = M)) := by
  match r', hred with
  | .val v' fp', hred =>
    obtain ⟨fl, f, hfl, rfl, rfl, rfl, rfl, rfl⟩ := h.red_val hl hs hv hred
    exact .inr ⟨fl, f, hfl, rfl, rfl, .inl ⟨rfl, rfl⟩⟩
  | .pend st e, hred =>
    cases hred with
    | @defer n' ty' p f₀ ks m₀ v₀ fp₀ m₂ l₀ t₀ blk₁ blk₂ hsl hnc hin hlast hw hb₁ hb₂ hcm =>
      obtain ⟨fl, f, hfl, hkl, hk', rfl, rfl, rfl⟩ := h.red_val hl hs hv hin
      cases hkl; subst hk'
      obtain ⟨blk, hb, -⟩ := hs
      simp only [List.getLast?_append, List.getLast?_singleton, Option.some_or, Option.some.injEq] at hlast
      subst hlast
      simp only [asgLTouch] at hb₁ hb₂ ⊢
      rw [hb] at hb₁; have hbe := Option.some.inj hb₁; subst hbe
      rw [setMem_blocks_self hb] at hb₂
      have hbe := Option.some.inj hb₂; subst hbe
      refine .inr ⟨_, _, hfl, rfl, rfl, .inr ⟨?_, ?_⟩⟩
      · have := getBytes_setBytes_at blk off bs
        rw [h.len] at this
        simp [asgLPend, this, rmwNode]
      · rw [← h.len]; exact setMem_revert hb rfl
    | @pendLift n' ty' kids i st' k₀ m₀ hl' hki =>
      match i, hki with
      | 0, hki => simp at hki; subst hki; exact absurd hl PE.not_pend
      | 1, hki => simp at hki; subst hki; exact .inl ⟨_, _, rfl, rfl, rfl⟩
  | .src _, hred =>
    cases hred <;> first | (cases hl; done) | (simp_all [compoundLhs]; done) | skip
  | .loc _ _, hred =>
    cases hred <;> first | (cases hl; done) | (simp_all [compoundLhs, vmStride]; done) | skip
  | .op _ _ _, hred =>
    cases hred <;> first | (cases hl; done) | (simp_all [compoundLhs, vmStride]; done) | skip
  | .seqd _ _ _ _, hred =>
    cases hred <;> first | (cases hl; done) | (simp_all [compoundLhs, vmStride]; done) | skip
  | .hole _, hred =>
    cases hred <;> first | (cases hl; done) | (simp_all [compoundLhs, vmStride]; done) | skip

theorem TAvoidB.loc {fl : Footprint} {p : Ptr} (h : TAvoidB B (.loc p fl)) : ∀ t ∈ fl, t.blk ∉ B :=
  fun t ht hB => h _ hB t (by simpa [RExpr.touched] using ht) rfl

end

section
variable {L : Linked} {a : Act} {m M : Mem} {B : List BlockId} {lhs rhs : Ast.Expr} {b off : Nat} {c : Chunk}
  {al : Nat} {w : Val} {bs : List AByte} {ty : QualType}

/-- **The head's node is not undefined**: its right operand, once done,
is the value `w` with writes into `B`, its left operand's reads are off
`B`, and the head's location is a slot in the current memory `M`
(`hs`). -/
theorem LinkG.not_redUB (h : LinkG ⟨L, a⟩ m B lhs b off c al w bs) {kl k : RExpr} (hl : PE ⟨L, a⟩ m lhs kl)
    (hav : TAvoidB B kl) (hs : SlotAt M b off c.size al)
    (hv : k.done.isSome → ∃ f, k = .val w f ∧ WritesIn B f) :
    ¬ RedUB ⟨L, a⟩ (.op (.assign lhs rhs) ty [kl, k]) M := by
  obtain ⟨htv, hty⟩ := h.ty
  intro hu
  cases hu with
  | placed hrm hs' hn =>
    have hdl := hs'.1 kl (by simp)
    have hdk := hs'.1 k (by simp)
    obtain ⟨fl, hfl, rfl⟩ := h.lhs_done hl hdl
    obtain ⟨f, rfl, hf⟩ := hv hdk
    exact hn (h.red_exists hfl hav.loc hf (slotAt_revealMore hrm hs))
  | picked _ hrc =>
    obtain ⟨_, _, _, _, hrt, -⟩ := hrc
    simp [readTarget] at hrt
  | volObj hacc htv' hen hva hres hb₁ hvt hs₁ =>
    obtain ⟨p, f₁, v₀, f₂, rfl, rfl, he⟩ := accessed_assign hacc
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl, rfl⟩ := he
    obtain ⟨f₁', -, hkl⟩ := h.lhs_done hl (by simp [RExpr.done])
    cases hkl
    obtain ⟨rfl, rfl⟩ := resolve_at_inv (by simpa [Mem.norm] using hres)
    exact not_volTouch (by simpa using namedObj_volFree h.vol) (hs.nonvol hb₁) hvt
  | volCplxStore hvol => simp [htv] at hvol
  | nullptrAccess hn =>
    cases kl <;> cases k <;> simp only [NullptrRedex] at hn <;>
      (rcases hty with ⟨k, hk, -⟩ | ⟨q, hq⟩ <;> simp_all)
  | bitField _ hbf => cases hbf; cases hl
  | volBitField hba =>
    cases kl <;> cases k <;> first | (simp [bfAccessed] at hba; done) | (cases hl <;> simp_all [bfAccessed])
  | volAgg hacc _ _ htc =>
    obtain ⟨p, f₁, v₀, f₂, rfl, rfl, he⟩ := accessed_assign hacc
    simp only [Prod.mk.injEq] at he
    obtain ⟨-, rfl, -⟩ := he
    rcases hty with ⟨k, hk, -⟩ | ⟨q, hq⟩ <;> simp_all
  | earlyRead hl' => simp [compoundLhs] at hl'
  | earlyVolObj hl' => simp [compoundLhs] at hl'
  | volVa hva => simp [vaAccessed] at hva

/-- **The head's node is inert.** -/
theorem LinkG.inert_node (h : LinkG ⟨L, a⟩ m B lhs b off c al w bs) {kl k : RExpr} (hl : PE ⟨L, a⟩ m lhs kl)
    (hav : TAvoidB B kl) (hs : SlotAt M b off c.size al)
    (hv : k.done.isSome → ∃ f, k = .val w f ∧ WritesIn B f) :
    Inert L a M (.op (.assign lhs rhs) ty [kl, k]) := by
  obtain ⟨htv, hty⟩ := h.ty
  exact {
    notBuiltin := rfl
    notCall := by intros; simp
    notVol := by
      intro _ _ _ _ hv
      cases hv with
      | store hvol => simp [htv] at hvol
    notVolRedex := by cases kl <;> cases k <;> simp [VolRedex, htv]
    notAtomic := by intro _ _ _ _ _ h; cases h
    notAtomicVol := by intro _ _ _ _ _ h; cases h
    notAtomicRedex := by simp [AtomicRedex, AtomicNodeIn]
    notAtomicUBSome := by intro _ _ h; cases h
    notAgg := by
      intro _ _ _ he hagg
      cases he
      rcases hty with ⟨k, hk, -⟩ | ⟨q, hq⟩ <;> simp [AggNodeIn, *] at hagg
    notStmtExpr := by intros; simp
    notVolRMW := by intro _ _ _ _ _ _ _ h; cases h
    notVolRMWRedex := by simp [VolRMWRedex]
    notUB := h.not_redUB hl hav hs hv
    slice := fun hs' => by
      have hdl := hs'.1 kl (by simp)
      have hdk := hs'.1 k (by simp)
      obtain ⟨fl, hfl, rfl⟩ := h.lhs_done hl hdl
      obtain ⟨f, rfl, hf⟩ := hv hdk
      exact h.red_exists hfl hav.loc hf hs }

end

/-! ### The forms of the head over the tail -/

theorem touched_wrapP (P : List PendStore) (e : RExpr) : (wrapP P e).touched = e.touched := by
  induction P with
  | nil => rfl
  | cons st P ih => simp [RExpr.touched, ih]

/-- The forms of `lhs = rhs` over the forms `FB` of the tail `rhs`
(module documentation), an invariant of the forms the statement reaches:
at `node`, the head's operand partly evaluated in `m` with its accesses
off `B` (`TAvoidB`); at `fired` and `deferred`, the head's reads (`fl`)
are only required to be reads. -/
inductive HdF (X : Ctx) (m : Mem) (B : List BlockId) (lhs rhs : Ast.Expr) (ty : QualType) (cat : ValueCat)
    (loc : SrcPos) (b off : Nat) (bs : List AByte) (w : Val) (FB : RExpr → Mem → Prop) : RExpr → Mem → Prop
  | src {M} : FB (.src rhs) M → HdF X m B lhs rhs ty cat loc b off bs w FB (.src (.mk (.assign lhs rhs) ty cat loc)) M
  | node {P kl k M} : PE X m lhs kl → TAvoidB B kl → FB (wrapP P k) M →
      HdF X m B lhs rhs ty cat loc b off bs w FB (wrapP P (.op (.assign lhs rhs) ty [kl, k])) M
  | fired {P fl f g M} : FB (wrapP P (.val w f)) M → Reads fl → WritesIn [b] g →
      HdF X m B lhs rhs ty cat loc b off bs w FB (wrapP P (.val w (fl ++ f ++ g))) (setMem M b off bs)
  | deferred {P fl f g M} : FB (wrapP P (.val w f)) M → Reads fl → WritesIn [b] g →
      HdF X m B lhs rhs ty cat loc b off bs w FB (wrapP P (.pend (asgLPend b off bs) (.val w (fl ++ f ++ g)))) M

section
variable {L : Linked} {a : Act} {FB : RExpr → Mem → Prop} {μB : RExpr → Nat} {m : Mem} {B : List BlockId}
  {w : Val} {Mf : Mem} {lhs rhs : Ast.Expr} {ty : QualType} {cat : ValueCat} {loc : SrcPos} {b off : Nat}
  {c : Chunk} {al : Nat} {bs : List AByte}

theorem not_kidsConflict_hd {kl k : RExpr} (hr : Reads kl.touched) (hav : TAvoidB B kl)
    (hk : WritesIn B k.touched) : ¬ KidsConflict [kl, k] := by
  obtain ⟨h₁, h₂⟩ := not_conflict_avoidB hr (fun t ht hB => hav _ hB t ht rfl) hk
  rintro ⟨i, j, ki, kj, hij, hi, hj, hcf⟩
  match i, j, hi, hj with
  | 0, 1, hi, hj => simp at hi hj; subst hi hj; exact h₁ hcf
  | 1, 0, hi, hj => simp at hi hj; subst hi hj; exact h₂ hcf
  | 0, 0, _, _ => exact hij rfl
  | 1, 1, _, _ => exact hij rfl

theorem hd_nc (hB : ChainForms L a FB μB m B w Mf) (hW : ∀ {r M}, FB r M → WritesIn B r.touched)
    {r : RExpr} {M : Mem} (h : HdF ⟨L, a⟩ m B lhs rhs ty cat loc b off bs w FB r M) (hd : r.done = none) :
    ¬ ExprConflict r := by
  intro hc
  cases h with
  | src => exact not_exprConflict_src hc
  | @node P kl k M hl hav hF =>
    obtain ⟨n', ty', kids, r', e', hp, hc⟩ := exprConflict_wrapP hc
    rcases plug_pair hp with ⟨he, -⟩ | ⟨kl', hp', -⟩ | ⟨k', hp', -⟩
    · cases he
      have hk := hW hF; rw [touched_wrapP] at hk
      exact not_kidsConflict_hd hl.reads hav hk hc.of_unseq
    · exact hl.not_exprConflict ⟨n', ty', kids, _, _, hp', hc⟩
    · cases hdk : (wrapP P k).done with
      | none => exact hB.forms.nc hF hdk (exprConflict_wrapP_of ⟨n', ty', kids, _, _, hp', hc⟩)
      | some _ =>
        obtain ⟨-, f, rfl, -⟩ := hB.kid_done hF (by simp [hdk])
        cases (plug_val hp').1
  | fired => obtain ⟨_, _, _, _, _, hp, -⟩ := exprConflict_wrapP hc; cases (plug_val hp).1
  | deferred => exact not_exprConflict_pend (exprConflict_wrapP hc)

theorem hd_inert (hB : ChainForms L a FB μB m B w Mf) (ha : LinkG ⟨L, a⟩ m B lhs b off c al w bs)
    {r : RExpr} {M : Mem} (h : HdF ⟨L, a⟩ m B lhs rhs ty cat loc b off bs w FB r M)
    {r₀ x r' : RExpr} (hp : Plug r r₀ x r') : Inert L a M r₀ := by
  cases h with
  | src => obtain ⟨rfl, -⟩ := plug_src hp; exact inert_src (by intros; simp)
  | @node P kl k M hl hav hF =>
    rcases plug_wrapP hp with ⟨P₁, st, P₂, rfl, rfl, -⟩ | ⟨e', hp', -⟩
    · exact hB.forms.pend_inert hF _
    rcases plug_pair hp' with ⟨rfl, -⟩ | ⟨kl', hp'', -⟩ | ⟨k', hp'', -⟩
    · exact ha.inert_node hl hav (ha.slotM (hB.stores hF)) (hB.kid hF)
    · exact PE.inert_agree (ha.agree _ (hB.stores hF)) hl hp''
    · cases hdk : (wrapP P k).done with
      | none => exact hB.forms.inert hF hdk (plug_wrapP_in hp'')
      | some _ =>
        obtain ⟨-, f, rfl, -⟩ := hB.kid_done hF (by simp [hdk])
        obtain ⟨rfl, -⟩ := plug_val hp''; exact inert_val
  | @fired P fl f g M hF hfl hg =>
    rcases plug_wrapP hp with ⟨P₁, st, P₂, rfl, rfl, -⟩ | ⟨e', hp', -⟩
    · obtain ⟨blk, hb, hal⟩ := (hB.forms.pend_inert hF (.val .void [])).pend_alive
      have hne : st.blk ≠ b := fun he => ha.notB (he ▸ hB.kid_root hF (by simp))
      exact inert_pend_alive ⟨blk, by rw [setMem_blocks_ne hne]; exact hb, hal⟩
    · obtain ⟨rfl, -⟩ := plug_val hp'; exact inert_val
  | @deferred P fl f g M hF hfl hg =>
    rcases plug_wrapP hp with ⟨P₁, st, P₂, rfl, rfl, -⟩ | ⟨e', hp', -⟩
    · exact hB.forms.pend_inert hF _
    cases hp' with
    | here =>
      obtain ⟨blk, hb, hok, -⟩ := ha.slotM (hB.stores hF)
      exact inert_pend_alive ⟨blk, by simpa [asgLPend] using hb, hok.2.1⟩
    | pend hp'' => obtain ⟨rfl, -⟩ := plug_val hp''; exact inert_val

theorem hd_step (hB : ChainForms L a FB μB m B w Mf) (ha : LinkG ⟨L, a⟩ m B lhs b off c al w bs)
    {r : RExpr} {M : Mem} (h : HdF ⟨L, a⟩ m B lhs rhs ty cat loc b off bs w FB r M)
    {r₀ x r' : RExpr} {M' : Mem} (hp : Plug r r₀ x r') (hred : Red ⟨L, a⟩ r₀ M x M') :
    HdF ⟨L, a⟩ m B lhs rhs ty cat loc b off bs w FB r' M' ∧ lkW μB lhs rhs r' < lkW μB lhs rhs r := by
  cases h with
  | src hF =>
    obtain ⟨rfl, rfl⟩ := plug_src hp
    cases hred with
    | unfold hk =>
      simp [kidsOf] at hk; subst hk
      refine ⟨.node (P := []) (.src (good_of_locVal ha.loc)) (fun _ _ => TAvoid.src) hF, ?_⟩
      have := lkW_node (μB := μB) (lhs := lhs) (rhs := rhs) (P := []) (nd := .assign lhs rhs) (ty := ty)
        (kl := .src lhs) (k := .src rhs)
      simp only [wrapP_nil, List.length_nil] at this
      simp only [List.map, lkW_src, this]; omega
    | vmUnfold hk => simp [vmKids] at hk
  | @node P kl k M hl hav hF =>
    have hlen := hB.kid_len hF
    rcases plug_wrapP hp with ⟨P₁, st, P₂, rfl, rfl, rfl⟩ | ⟨e', hp', rfl⟩
    · obtain ⟨rfl, hF', hlt⟩ := hB.forms.pend_step hF hred
      have hlen' := hB.kid_len hF'
      refine ⟨by rw [← wrapP_append]; exact .node hl hav hF', ?_⟩
      rw [← wrapP_append, lkW_node, lkW_node]
      simp at hlen hlen' ⊢; omega
    rcases plug_pair hp' with ⟨rfl, rfl⟩ | ⟨kl', hp'', rfl⟩ | ⟨k', hp'', rfl⟩
    · rcases ha.red_node hl (ha.slotM (hB.stores hF)) (fun hd => (hB.kid hF hd).imp fun _ h => h.1) hred with
        ⟨st, k₀, rfl, rfl, rfl⟩ | ⟨fl, f, hfl, rfl, rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · have e₁ : wrapP P (.pend st k₀) = wrapP (P ++ [st]) k₀ := by simp [wrapP_append]
        rw [e₁] at hF hlen
        refine ⟨by rw [show wrapP P (.pend st (.op (.assign lhs rhs) ty [kl, k₀])) =
          wrapP (P ++ [st]) (.op (.assign lhs rhs) ty [kl, k₀]) by simp [wrapP_append]]; exact .node hl hav hF, ?_⟩
        rw [show wrapP P (.pend st (.op (.assign lhs rhs) ty [kl, k₀])) =
          wrapP (P ++ [st]) (.op (.assign lhs rhs) ty [kl, k₀]) by simp [wrapP_append], lkW_node, lkW_node, e₁]
        have hlen2 := hB.kid_len hF
        simp only [List.length_append, List.length_singleton] at hlen2 ⊢
        omega
      · refine ⟨.fired hF hfl (by simp [WritesIn, asgLTouch]), ?_⟩
        rw [lkW_val, lkW_node]; omega
      · refine ⟨.deferred hF hfl (by simp [WritesIn, asgLTouch]), ?_⟩
        rw [lkW_pend, lkW_node]; omega
    · have hag := ha.agree _ (hB.stores hF)
      have hM := hl.agree hag
      obtain ⟨e₀, he₀, back⟩ := plug_PE hp'' hM
      obtain ⟨rfl, hx, hw⟩ := red_PE he₀ hred
      have := plug_W hp'' hw
      refine ⟨.node ((back hx).agree fun e₁ hs => (hag e₁ hs).symm)
        (fun bx hbx => red_PE_avoid hM (hav bx hbx) ((ha.avoid bx hbx).agree hag) hp'' hred) hF, ?_⟩
      rw [lkW_node, lkW_node]; omega
    · cases hdk : (wrapP P k).done with
      | none =>
        obtain ⟨hF', hlt⟩ := hB.forms.step hF hdk (plug_wrapP_in hp'') hred
        have hlen' := hB.kid_len hF'
        refine ⟨.node hl hav hF', ?_⟩
        rw [lkW_node, lkW_node]; omega
      | some _ =>
        obtain ⟨-, f, rfl, -⟩ := hB.kid_done hF (by simp [hdk])
        obtain ⟨rfl, rfl⟩ := plug_val hp''; cases hred
  | @fired P fl f g M hF hfl hg =>
    rcases plug_wrapP hp with ⟨P₁, st, P₂, rfl, rfl, rfl⟩ | ⟨e', hp', rfl⟩
    · have hne : st.blk ≠ b := fun he => ha.notB (he ▸ hB.kid_root hF (by simp))
      obtain ⟨rfl, M'', hr', rfl⟩ := red_pend_setMem hred hne
      obtain ⟨-, hF', -⟩ := hB.forms.pend_step hF hr'
      refine ⟨by rw [← wrapP_append]; exact .fired hF' hfl hg, ?_⟩
      rw [← wrapP_append, lkW_val, lkW_val]; simp
    · obtain ⟨rfl, rfl⟩ := plug_val hp'; cases hred
  | @deferred P fl f g M hF hfl hg =>
    rcases plug_wrapP hp with ⟨P₁, st, P₂, rfl, rfl, rfl⟩ | ⟨e', hp', rfl⟩
    · obtain ⟨rfl, hF', -⟩ := hB.forms.pend_step hF hred
      refine ⟨by rw [← wrapP_append]; exact .deferred hF' hfl hg, ?_⟩
      rw [← wrapP_append, lkW_pend, lkW_pend]; simp
    cases hp' with
    | here =>
      cases hred with
      | pendFire hb hal =>
        obtain ⟨blk, hb', -⟩ := ha.slotM (hB.stores hF)
        simp only [asgLPend] at hb ⊢
        have e := hb'.symm.trans hb
        simp only [Option.some.injEq] at e; subst e
        have : M.update b (Mem.setBytes blk off bs) = setMem M b off bs := by simp [setMem, hb']
        rw [this]
        exact ⟨.fired hF hfl hg, by rw [lkW_val, lkW_pend]; omega⟩
    | pend hp'' => obtain ⟨rfl, rfl⟩ := plug_val hp''; cases hred

theorem hd_ex (hB : ChainForms L a FB μB m B w Mf) (ha : LinkG ⟨L, a⟩ m B lhs b off c al w bs)
    {r : RExpr} {M : Mem} (h : HdF ⟨L, a⟩ m B lhs rhs ty cat loc b off bs w FB r M)
    (hd : r.done = none) : ∃ r₀ x r' M', Plug r r₀ x r' ∧ Red ⟨L, a⟩ r₀ M x M' ∧ r₀.isBuiltin = false := by
  cases h with
  | src => exact ⟨_, _, _, _, .here, .unfold rfl, rfl⟩
  | @node P kl k M hl hav hF =>
    have hM := hl.agree (ha.agree _ (hB.stores hF))
    cases hdl : kl.done with
    | none =>
      obtain ⟨r₀, x, r', hp, ⟨e₀, he₀⟩, hred⟩ := exists_red hM hdl
      exact ⟨_, _, _, _, plug_wrapP_in (.kid (i := 0) rfl hp), hred, he₀.not_builtin⟩
    | some _ =>
      cases hdk : (wrapP P k).done with
      | none =>
        obtain ⟨r₀, x, r', M', hp, hred, hb⟩ := hB.forms.ex hF hdk
        rcases plug_wrapP hp with ⟨P₁, st, P₂, rfl, rfl, -⟩ | ⟨e', hp', -⟩
        · exact ⟨_, _, _, _, plug_wrapP_at P₁ st P₂ _ _, (red_pend_swap hred _).2, rfl⟩
        · exact ⟨_, _, _, _, plug_wrapP_in (.kid (i := 1) rfl hp'), hred, hb⟩
      | some _ =>
        obtain ⟨rfl, f, rfl, hf⟩ := hB.kid_done hF (by simp [hdk])
        obtain ⟨fl, hfl, rfl⟩ := ha.lhs_done hl (by simp [hdl])
        obtain ⟨r', m', hred⟩ := ha.red_exists (rhs := rhs) (ty := ty) hfl hav.loc hf (ha.slotM (hB.stores hF))
        exact ⟨_, _, _, _, .here, hred, rfl⟩
  | @fired P fl f g M hF hfl hg =>
    cases P with
    | nil => simp [RExpr.done] at hd
    | cons st P =>
      obtain ⟨blk, hb, hal⟩ := (hB.forms.pend_inert (P₁ := []) hF (.val .void [])).pend_alive
      have hne : st.blk ≠ b := fun he => ha.notB (he ▸ hB.kid_root hF (by simp))
      exact ⟨_, _, _, _, .here, .pendFire (by rw [setMem_blocks_ne hne]; exact hb) hal, rfl⟩
  | @deferred P fl f g M hF hfl hg =>
    obtain ⟨blk, hb, hok, -⟩ := ha.slotM (hB.stores hF)
    exact ⟨_, _, _, _, plug_wrapP_in .here, .pendFire (by simpa [asgLPend] using hb) hok.2.1, rfl⟩

end

section
variable {L : Linked} {a : Act} {FB : RExpr → Mem → Prop} {μB : RExpr → Nat} {m : Mem} {B : List BlockId}
  {w : Val} {Mf : Mem} {lhs rhs : Ast.Expr} {ty : QualType} {cat : ValueCat} {loc : SrcPos} {b off : Nat}
  {c : Chunk} {al : Nat} {bs : List AByte}

/-- **The forms of `lhs = rhs`** over the forms of the tail `rhs`, whose
accesses write only into `B` (`hW`): a link's forms, with `b :: B`,
ending at the tail's end with the head's store at `off`. -/
theorem _root_.VerifiedCC.Logic.ChainForms.assignG (hB : ChainForms L a FB μB m B w Mf) (hW : ∀ {r M}, FB r M → WritesIn B r.touched)
    (ha : LinkG ⟨L, a⟩ m B lhs b off c al w bs) :
    ChainForms L a (HdF ⟨L, a⟩ m B lhs rhs ty cat loc b off bs w FB) (lkW μB lhs rhs) m (b :: B) w
      (setMem Mf b off bs) where
  forms := {
    nc := fun h hd => hd_nc hB hW h hd
    inert := by intro _ _ h _ _ _ _ hp; exact hd_inert hB ha h hp
    inertRet := by
      intro _ _ h _ _ _ _ hp
      obtain ⟨_, hp'⟩ := plugRet_toPlug hp
      exact hd_inert hB ha h hp'
    step := by intro _ _ h _ _ _ _ _ hp hred; exact hd_step hB ha h hp hred
    ex := fun h hd => hd_ex hB ha h hd }
  stores := by
    intro r M h
    have hm : ∀ b' ∈ B, b' ∈ b :: B := fun _ h => List.mem_cons_of_mem _ h
    cases h with
    | src hF => exact (hB.stores hF).mono hm
    | node _ _ hF => exact (hB.stores hF).mono hm
    | fired hF _ _ => exact .set ((hB.stores hF).mono hm) (List.mem_cons_self ..)
    | deferred hF _ _ => exact (hB.stores hF).mono hm
  val := by
    intro r M h hd
    cases h with
    | src => simp [pendCore, RExpr.done] at hd
    | node =>
      rw [pendCore_wrapP (e := .op _ _ _) trivial] at hd ⊢; simp [RExpr.done] at hd
    | @fired P fl f g M hF hfl hg =>
      rw [pendCore_wrapP (e := .val _ _) trivial]
      obtain ⟨f', hf', hw⟩ := hB.val hF (by rw [pendCore_wrapP (e := .val _ _) trivial]; rfl)
      rw [pendCore_wrapP (e := .val _ _) trivial] at hf'; cases hf'
      exact ⟨_, rfl, (writesIn_reads_append hfl (hw.mono (fun _ h => List.mem_cons_of_mem _ h))).append
        (hg.mono (by simp))⟩
    | @deferred P fl f g M hF hfl hg =>
      rw [show wrapP P (.pend (asgLPend b off bs) (.val w (fl ++ f ++ g))) =
        wrapP (P ++ [asgLPend b off bs]) (.val w (fl ++ f ++ g)) by simp [wrapP_append],
        pendCore_wrapP (e := .val _ _) trivial]
      obtain ⟨f', hf', hw⟩ := hB.val hF (by rw [pendCore_wrapP (e := .val _ _) trivial]; rfl)
      rw [pendCore_wrapP (e := .val _ _) trivial] at hf'; cases hf'
      exact ⟨_, rfl, (writesIn_reads_append hfl (hw.mono (fun _ h => List.mem_cons_of_mem _ h))).append
        (hg.mono (by simp))⟩
  pends := by
    intro r M h st hst
    cases h with
    | src => simp [pendRoots] at hst
    | node _ _ hF =>
      rw [pendRoots_wrapP (e := .op _ _ _) trivial] at hst
      exact List.mem_cons_of_mem _ (hB.kid_root hF hst)
    | fired hF _ _ =>
      rw [pendRoots_wrapP (e := .val _ _) trivial] at hst
      exact List.mem_cons_of_mem _ (hB.kid_root hF hst)
    | deferred hF _ _ =>
      rw [pendRoots_wrapP', List.mem_append] at hst
      rcases hst with hst | hst
      · exact List.mem_cons_of_mem _ (hB.kid_root hF hst)
      · simp [pendRoots] at hst; subst hst; simp [asgLPend]
  len := by
    intro r M h
    cases h with
    | src => simp [pendRoots]
    | node _ _ hF =>
      rw [pendRoots_wrapP (e := .op _ _ _) trivial, lkW_node]
      have := hB.kid_len hF; omega
    | fired => rw [pendRoots_wrapP (e := .val _ _) trivial, lkW_val]; exact Nat.le_refl _
    | deferred => rw [pendRoots_wrapP', lkW_pend]; simp [pendRoots]
  fin := by
    intro r M h hd
    cases h with
    | src => simp [RExpr.done] at hd
    | node => have := (wrapP_done' hd).2; simp [RExpr.done] at this
    | @fired P fl f g M hF hfl hg =>
      obtain rfl := wrapP_done hd
      rw [hB.fin hF (by simp [RExpr.done])]
    | deferred => have := (wrapP_done' hd).2; simp [RExpr.done] at this

end

/-! ### The tail's accesses -/

section
variable {L : Linked} {a : Act} {m : Mem} {c : Chunk} {w : Val} {bs : List AByte}

/-- **The forms of a chain, their accesses writing only into its
blocks.** -/
theorem _root_.VerifiedCC.Logic.AsgChain.formsW {e : Ast.Expr} {B : List BlockId} (h : AsgChain ⟨L, a⟩ m c w bs e B) :
    ∃ F μ, ChainForms L a F μ m B w (setMems m B bs) ∧ F (.src e) m ∧ ∀ {r M}, F r M → WritesIn B r.touched := by
  induction h with
  | pure hg hw =>
    refine ⟨_, _, ChainForms.pure hg hw, ⟨rfl, .src hg⟩, ?_⟩
    rintro r M ⟨rfl, hr⟩ x hx hwr
    rw [hr.reads x hx] at hwr; cases hwr
  | @link lhs rhs ty cat loc b al B ha hbB hs _ ih =>
    obtain ⟨F, μ, hF, h0, hW⟩ := ih
    refine ⟨_, _, hF.assign (ty := ty) (cat := cat) (loc := loc) ha hbB hs, .src h0, ?_⟩
    have hm : ∀ b' ∈ B, b' ∈ b :: B := fun _ h => List.mem_cons_of_mem _ h
    intro r M hr
    cases hr with
    | src => intro x hx; simp [RExpr.touched] at hx
    | @node P kl k M hk hF' =>
      have h₁ := hW hF'; rw [touched_wrapP] at h₁
      rw [touched_wrapP]
      intro x hx hwr
      simp only [RExpr.touched, touchedList, List.append_nil, hk.touched, List.nil_append] at hx
      exact hm _ (h₁ x hx hwr)
    | @fired P f g M hF' hg =>
      have h₁ := hW hF'; rw [touched_wrapP] at h₁
      rw [touched_wrapP]
      exact (h₁.mono hm).append (hg.mono (by simp))
    | @deferred P f g M hF' hg =>
      have h₁ := hW hF'; rw [touched_wrapP] at h₁
      rw [touched_wrapP]
      exact (h₁.mono hm).append (hg.mono (by simp))

end

/-! ### The statement, over the frame -/

/-- `S` with the slots named `xs` holding `v`, the last first. -/
def updAll (S : List Scope) : List String → SV → List Scope
  | [], _ => S
  | x :: xs, v => upd (updAll S xs v) x v

theorem look_updAll_ne {S : List Scope} {xs : List String} {v : SV} {y : String} {s : Slot} (hy : y ∉ xs)
    (h : look S y = some s) : look (updAll S xs v) y = some s := by
  induction xs with
  | nil => exact h
  | cons x xs ih =>
    simp only [List.mem_cons, not_or] at hy
    exact look_upd_ne hy.1 (ih hy.2)

theorem setMems_blocks_notin {M : Mem} {B : List BlockId} {bs : List AByte} {b : BlockId} (hb : b ∉ B) :
    (setMems M B bs).blocks b = M.blocks b := by
  induction B with
  | nil => rfl
  | cons b' B ih =>
    simp only [List.mem_cons, not_or] at hb
    rw [setMems_cons, setMem_blocks_ne hb.1, ih hb.2]

section
variable {heap : Bool} {L : Linked} {m₀ : Mem} {A : Act} {S : List Scope} {M : Mem}

/-- **The frame after the tail's stores** into integer slots of the
frame, the slots named `xs` holding the value. -/
theorem FrB.storeAll (hF : FrB heap L m₀ A S M) {n : Nat} {sg : Bool} {al : Nat} (v : Int) :
    ∀ (xs : List (String × Slot)), (∀ p ∈ xs, look S p.1 = some p.2 ∧ p.2.lay = .int n sg al) →
      (xs.map (·.1)).Nodup →
      FrB heap L m₀ A (updAll S (xs.map (·.1)) (.int (wrapInt sg n v)))
        (setMems M (xs.map (·.2.b)) ((bytesOfInt n v).map VerifiedCC.C.AByte.int))
  | [], _, _ => hF
  | p :: xs, hxs, hnd => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    have ih := FrB.storeAll hF v xs (fun q hq => hxs q (List.mem_cons_of_mem _ hq)) hnd.2
    obtain ⟨hl, hlay⟩ := hxs p (List.mem_cons_self ..)
    have := ih.store (look_updAll_ne hnd.1 hl) hlay v
    simpa [updAll, storeMem_eq_setMem] using this

end

section
variable {heap : Bool} {L : Linked} {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop}
  {log : List Event} {m₀ : Mem} {A : Act} {S : List Scope} {M : Mem} {k : Cont} {stk : List Frame} {c : Chunk}
  {w : Val} {bs : List AByte} {lhs rhs : Ast.Expr} {B : List BlockId} {b off al : Nat}

/-- **`lhs = x₁ = … = xₖ = e;`** (module documentation), the blocks not
protected (`¬ K b`): in every allowed order of the stores, including a
tail store that fires after the head's, the statement ends in the memory
`setMem (setMems M B bs) b off bs`, where the continuation runs. -/
theorem reach_assignChainG (hIK : IKeep I K) (hch : AsgChain ⟨L, A⟩ M c w bs rhs B)
    (ha : LinkG ⟨L, A⟩ M B lhs b off c al w bs) (hKb : ∀ b' ∈ b :: B, ¬ K b') {ty : QualType} {cat : ValueCat}
    {loc : SrcPos} (hI : I (.stmt (.expr (.mk (.assign lhs rhs) ty cat loc)) k A stk M, log))
    (h : I (.stmt .null k A stk (setMem (setMems M B bs) b off bs), log) →
      Reach (openLTS L E) I W Q (.stmt .null k A stk (setMem (setMems M B bs) b off bs), log)) :
    Reach (openLTS L E) I W Q (.stmt (.expr (.mk (.assign lhs rhs) ty cat loc)) k A stk M, log) := by
  obtain ⟨F, μ, hC, h0, hW⟩ := hch.formsW
  have hC' := hC.assignG (ty := ty) (cat := cat) (loc := loc) (rhs := rhs) hW ha
  refine reach_formsStmt hIK hC'.forms (.src h0) (fun r M' hr hd => ?_) (fun r M' hr => (hC'.stores hr).kept hKb)
    hI ?_
  · obtain ⟨f, rfl⟩ := hC'.done_val hr hd; exact ⟨w, f, rfl⟩
  · intro r M' hr hd hI'
    obtain rfl := hC'.fin hr hd
    exact h hI'

/-- **`lhs = x₁ = … = xₖ = e;` over the frame**: the tail's variables the
frame's integer slots `xs` (distinct, of one layout), the head's block a
block of the environment's heap. The frame holds after the stores, the
slots `xs` holding the value wrapped to their cells, the head's store
made on both sides (`FrB.setMem_heap`); the continuation is given the
memory after the stores. -/
theorem reach_vcg_assignChainMixed (hIK : IKeep I K) (hF : FrB heap L m₀ A S M) {n : Nat} {sg : Bool}
    {al' : Nat} {v : Int} {xs : List (String × Slot)}
    (hxs : ∀ p ∈ xs, look S p.1 = some p.2 ∧ p.2.lay = .int n sg al') (hnd : (xs.map (·.1)).Nodup)
    (hbs : bs = (bytesOfInt n v).map VerifiedCC.C.AByte.int)
    (hch : AsgChain ⟨L, A⟩ M c (.int v) bs rhs (xs.map (·.2.b)))
    (ha : LinkG ⟨L, A⟩ M (xs.map (·.2.b)) lhs b off c al (.int v) bs) (hh : HeapBlock M b)
    (hKb : ∀ b' ∈ b :: xs.map (·.2.b), ¬ K b') (hK : ∀ b', K b' → b' < m₀.next) {ty : QualType}
    {cat : ValueCat} {loc : SrcPos} (hI : I (.stmt (.expr (.mk (.assign lhs rhs) ty cat loc)) k A stk M, log))
    (h : ∀ M', M' = setMem (setMems M (xs.map (·.2.b)) bs) b off bs →
      FrB heap L (setMem m₀ b off bs) A (updAll S (xs.map (·.1)) (.int (wrapInt sg n v))) M' →
      (∀ b', K b' → b' < (setMem m₀ b off bs).next) →
      I (.stmt .null k A stk M', log) → Reach (openLTS L E) I W Q (.stmt .null k A stk M', log)) :
    Reach (openLTS L E) I W Q (.stmt (.expr (.mk (.assign lhs rhs) ty cat loc)) k A stk M, log) := by
  refine reach_assignChainG hIK hch ha hKb hI fun hI' => h _ rfl ?_ (by rw [setMem_next]; exact hK) hI'
  have hT := hF.storeAll v xs hxs hnd
  rw [← hbs] at hT
  obtain ⟨blk, hb, hev⟩ := hh
  have hh' : HeapBlock (setMems M (xs.map (·.2.b)) bs) b :=
    ⟨blk, by rw [setMems_blocks_notin ha.notB]; exact hb, hev⟩
  exact hT.setMem_heap hh' (VCG.StoreOK.encode_int ha.enc) off
    (by subst hbs; amb_none)

end

end VerifiedCC.Logic.VCG
