/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCLogic.Comma
import VerifiedCCLogic.IncAsg

/-!
# Chained assignments `x₁ = x₂ = … = xₖ = e`

The right operand of each assignment but the last is the next assignment
(C17 6.5.16p3: an assignment expression has the value of its left
operand after the assignment). Assignment is unsequenced (`liftThrough`),
so a store the inner assignment leaves pending (`Red.defer`) may be lifted
past the outer node (`Red.pendLift`) and made before or after the outer
store, which may itself be deferred. The proof goes through the value
`Red.assign` gives the node (`LinkV.red_val`): the value stored.

* `ChainForms L a F μ m Q B w Mf`: `F` are the `Forms` of an evaluation
  from `m` with its choices replaced by some `g` with `Q g` that stores
  only into the blocks `B` (`StoresIn`), whose pendCore (`pendCore`,
  under its root pending stores `pendRoots`; `wrapP` rebuilds it) is,
  once done, the value `w` with writes in `B`, whose root pending stores
  are into `B`, and whose done forms end at `Mf` with choices `g`. A
  chain on its own takes `SameChoice m` (`m`'s own choices); one
  evaluated beside an operand that may commit an ambiguity class
  (`Mem.commitAdd`) takes a set containing the choices that operand may
  make.
* `ChainForms.pure`: a pure expression of value `w`, `B = []`, its
  values the same at every choice of `Q`.
* `ChainForms.assign`: from those of `rhs`, those of `lhs = rhs` (`LkF`)
  for a variable `lhs` of a block `b ∉ B` (`LinkV`), with `b :: B`: the
  outer node over the right operand's form with its root stores lifted
  out (`LkF.node`), the outer store made (`LkF.fired`) or deferred
  (`LkF.deferred`) under the right operand's pending stores. Modelled on
  `commaForms` (`Comma.lean`).
* `AsgChain`, `AsgChain.forms`, `AsgChain.exec`: a chain, its forms (by
  `ChainForms.assign` once per link), and the statement `x₁ = … = e;`,
  which makes the stores `setMems`. `AsgChain.formsQ`: the forms at a
  choice set `Q`, closed under a change of choices within it.

*Scope*: the left operands are variables; `w` is the value `e` gives,
not converted, and every link stores `bs`, the encoding of `w` at the
one chunk `c` all links share, so there is no conversion between links
(the chains of nauty.c:334, 872 and 880). Mixed-type chains, and left
operands other than variables, are a follow-up.
-/

namespace VerifiedCC.Logic

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.C

/-! ### Root pending stores -/

/-- `e` under the pending stores `P`, the first outermost. -/
def wrapP : List PendStore → RExpr → RExpr
  | [], e => e
  | st :: P, e => .pend st (wrapP P e)

/-- The pending stores at the root of `e`, outermost first. -/
def pendRoots : RExpr → List PendStore
  | .pend st e => st :: pendRoots e
  | _ => []

/-- `e` with its root pending stores removed. -/
def pendCore : RExpr → RExpr
  | .pend _ e => pendCore e
  | e => e

@[simp] theorem wrapP_nil (e : RExpr) : wrapP [] e = e := rfl
@[simp] theorem wrapP_cons (st : PendStore) (P : List PendStore) (e : RExpr) :
    wrapP (st :: P) e = .pend st (wrapP P e) := rfl

theorem wrapP_append (P Q : List PendStore) (e : RExpr) : wrapP (P ++ Q) e = wrapP P (wrapP Q e) := by
  induction P with
  | nil => rfl
  | cons st P ih => simp [ih]

theorem wrapP_pendRoots_pendCore : ∀ e : RExpr, wrapP (pendRoots e) (pendCore e) = e
  | .pend st e => by simp [pendRoots, pendCore, wrapP_pendRoots_pendCore e]
  | .src _ | .val _ _ | .loc _ _ | .op _ _ _ | .seqd _ _ _ _ | .hole _ => rfl

/-- An expression that is not a pending store. -/
def NotPend : RExpr → Prop
  | .pend _ _ => False
  | _ => True

theorem pendRoots_wrapP {P : List PendStore} {e : RExpr} (h : NotPend e) : pendRoots (wrapP P e) = P := by
  induction P with
  | nil => cases e <;> simp_all [NotPend, pendRoots]
  | cons st P ih => simp [pendRoots, ih]

theorem pendCore_wrapP {P : List PendStore} {e : RExpr} (h : NotPend e) : pendCore (wrapP P e) = e := by
  induction P with
  | nil => cases e <;> simp_all [NotPend, pendCore]
  | cons st P ih => simp [pendCore, ih]

theorem pendRoots_wrapP' (P : List PendStore) (e : RExpr) : pendRoots (wrapP P e) = P ++ pendRoots e := by
  induction P with
  | nil => rfl
  | cons st P ih => simp [pendRoots, ih]

theorem pendCore_wrapP' (P : List PendStore) (e : RExpr) : pendCore (wrapP P e) = pendCore e := by
  induction P with
  | nil => rfl
  | cons st P ih => simp [pendCore, ih]

theorem notPend_core : ∀ e : RExpr, NotPend (pendCore e)
  | .pend _ e => by simpa [pendCore] using notPend_core e
  | .src _ | .val _ _ | .loc _ _ | .op _ _ _ | .seqd _ _ _ _ | .hole _ => trivial

theorem wrapP_done {P : List PendStore} {e : RExpr} (h : (wrapP P e).done.isSome) : P = [] := by
  cases P with
  | nil => rfl
  | cons => simp [RExpr.done] at h

/-- **The positions of `e` under pending stores**: one of the stores, or
a position of `e`. -/
theorem plug_wrapP {P : List PendStore} {e r₀ x r' : RExpr} (h : Plug (wrapP P e) r₀ x r') :
    (∃ P₁ st P₂, P = P₁ ++ st :: P₂ ∧ r₀ = .pend st (wrapP P₂ e) ∧ r' = wrapP P₁ x) ∨
      (∃ e', Plug e r₀ x e' ∧ r' = wrapP P e') := by
  induction P generalizing r' with
  | nil => exact .inr ⟨_, h, rfl⟩
  | cons st P ih =>
    cases h with
    | here => exact .inl ⟨[], st, P, rfl, rfl, rfl⟩
    | pend hp =>
      rcases ih hp with ⟨P₁, st', P₂, rfl, rfl, rfl⟩ | ⟨e', hp', rfl⟩
      · exact .inl ⟨st :: P₁, st', P₂, rfl, rfl, rfl⟩
      · exact .inr ⟨e', hp', rfl⟩

theorem plug_wrapP_in {P : List PendStore} {e r₀ x e' : RExpr} (h : Plug e r₀ x e') :
    Plug (wrapP P e) r₀ x (wrapP P e') := by
  induction P with
  | nil => exact h
  | cons st P ih => exact .pend ih

theorem plug_wrapP_at (P₁ : List PendStore) (st : PendStore) (P₂ : List PendStore) (e x : RExpr) :
    Plug (wrapP (P₁ ++ st :: P₂) e) (.pend st (wrapP P₂ e)) x (wrapP P₁ x) := by
  induction P₁ with
  | nil => exact .here
  | cons st' P₁ ih => exact .pend ih

/-- A return position is a position. -/
theorem plugRet_toPlug {r r₀ x r' : RExpr} (h : PlugRet r r₀ x r') : ∃ r'', Plug r r₀ x r'' := by
  induction h with
  | here => exact ⟨_, .here⟩
  | kid hk _ ih => obtain ⟨_, hp⟩ := ih; exact ⟨_, .kid hk hp⟩
  | seqd _ ih => obtain ⟨_, hp⟩ := ih; exact ⟨_, .seqd hp⟩
  | pend _ ih => obtain ⟨_, hp⟩ := ih; exact ⟨_, .pend hp⟩

/-- No node of an expression under pending stores conflicts if none of
the expression's does. -/
theorem exprConflict_wrapP {P : List PendStore} {e : RExpr} (h : ExprConflict (wrapP P e)) : ExprConflict e := by
  obtain ⟨n, ty, kids, r', e', hp, hc⟩ := h
  rcases plug_wrapP hp with ⟨P₁, st, P₂, -, he, -⟩ | ⟨e'', hp', -⟩
  · cases he
  · exact ⟨n, ty, kids, _, _, hp', hc⟩

theorem exprConflict_wrapP_of {P : List PendStore} {e : RExpr} (h : ExprConflict e) : ExprConflict (wrapP P e) := by
  obtain ⟨n, ty, kids, r', e', hp, hc⟩ := h
  exact ⟨n, ty, kids, _, _, plug_wrapP_in hp, hc⟩

/-- A pending store into a live block is inert. -/
theorem inert_pend_alive {L : Linked} {a : Act} {M : Mem} {st : PendStore} {e : RExpr}
    (h : ∃ blk, M.blocks st.blk = some blk ∧ blk.alive = true) : Inert L a M (.pend st e) := by
  have hfire : ∀ m₁, (∃ blk, m₁.blocks st.blk = some blk ∧ blk.alive = true) →
      ∃ r' m', Red ⟨L, a⟩ (.pend st e) m₁ r' m' := by
    intro m₁ ⟨blk, hb, ha⟩
    exact ⟨_, _, .pendFire hb ha⟩
  have hrev : ∀ m₁, Mem.RevealMore M m₁ → ∃ blk, m₁.blocks st.blk = some blk ∧ blk.alive = true := by
    intro m₁ hrm
    obtain ⟨blk, hb, ha⟩ := h
    rcases (shapeLE_revealMore hrm st.blk).core with ⟨-, h₂⟩ | ⟨blk₁, blk', h₁, h₂, -, -, e3, -⟩
    · rw [hb] at h₂; cases h₂
    · rw [hb] at h₂; cases h₂; exact ⟨blk₁, h₁, by rw [e3]; exact ha⟩
  exact {
    notBuiltin := rfl
    notCall := by intros; simp
    notVol := by intro _ _ _ _ h; cases h
    notVolRedex := by simp [VolRedex]
    notAtomic := by intro _ _ _ _ _ h; cases h
    notAtomicVol := by intro _ _ _ _ _ h; cases h
    notAtomicRedex := by simp [AtomicRedex]
    notAtomicUBSome := by intro _ _ h; cases h
    notAgg := by intros; simp_all
    notStmtExpr := by intros; simp
    notVolRMW := by intro _ _ _ _ _ _ _ h; cases h
    notVolRMWRedex := by simp [VolRMWRedex]
    notUB := by
      intro hu
      cases hu with
      | placed hrm _ hn => exact hn (hfire _ (hrev _ hrm))
      | picked _ hrc => obtain ⟨_, _, _, _, hrt, -⟩ := hrc; simp [readTarget] at hrt
      | volObj hacc => simp [accessed] at hacc
      | nullptrAccess hn => simp [NullptrRedex] at hn
      | bitField _ hbf => cases hbf
      | volBitField hba => simp [bfAccessed] at hba
      | volAgg hacc => simp [accessed] at hacc
      | volVa hva => simp [vaAccessed] at hva
    slice := fun _ => hfire _ h }

/-! ### The outer node -/

/-- The writes of a footprint are into the blocks `B`. -/
def WritesIn (B : List BlockId) (fp : Footprint) : Prop := ∀ x ∈ fp, x.write = true → x.blk ∈ B

theorem WritesIn.append {B : List BlockId} {f g : Footprint} (hf : WritesIn B f) (hg : WritesIn B g) :
    WritesIn B (f ++ g) := by
  intro x hx hw; rcases List.mem_append.mp hx with h | h
  · exact hf x h hw
  · exact hg x h hw

theorem WritesIn.mono {B B' : List BlockId} {f : Footprint} (hf : WritesIn B f) (h : ∀ b ∈ B, b ∈ B') :
    WritesIn B' f :=
  fun x hx hw => h _ (hf x hx hw)

/-- **The left operand of a link**: a variable of block `b`, not
volatile, accessed with chunk `c` at alignment `al`, an integer type
other than `_Bool` or a pointer type; `bs` encodes `w` at `c`. -/
structure LinkV (X : Ctx) (lhs : Ast.Expr) (b : BlockId) (c : Chunk) (al : Nat) (w : Val) (bs : List AByte) :
    Prop where
  var : ∃ r t l, lhs = .mk (.var r) t .lvalue l ∧ refBlock X r = some b
  vol : volFree X lhs = true
  acc : accessOf X.L.target (X.L.enums X.act.unit) lhs.ty = some (c, al)
  enc : Mem.encode c w = some bs
  len : bs.length = c.size
  ty : lhs.ty.quals.volatile = false ∧ ((∃ k, lhs.ty.ty = .int k ∧ k ≠ .bool) ∨ ∃ q, lhs.ty.ty = .pointer q)

/-- The forms of the variable operand: not yet evaluated, or its location. -/
def VK (lhs : Ast.Expr) (b : BlockId) (kl : RExpr) : Prop := kl = .src lhs ∨ kl = .loc (.blk b 0 .whole) []

section
variable {X : Ctx} {lhs rhs : Ast.Expr} {b : BlockId} {c : Chunk} {al : Nat} {w : Val} {bs : List AByte}
  {ty : QualType} {M : Mem}

theorem LinkV.pe (h : LinkV X lhs b c al w bs) {kl : RExpr} (hk : VK lhs b kl) : PE X M lhs kl := by
  obtain ⟨r, t, l, rfl, hb⟩ := h.var
  rcases hk with rfl | rfl
  · exact .src (.inr (.inl ⟨r, t, l, rfl, by simp [hb]⟩))
  · exact .loc hb

theorem VK.touched {kl : RExpr} (hk : VK lhs b kl) : kl.touched = [] := by
  rcases hk with rfl | rfl <;> rfl

theorem VK.not_pend {kl : RExpr} (hk : VK lhs b kl) {st : PendStore} {e : RExpr} : kl ≠ .pend st e := by
  rcases hk with rfl | rfl <;> simp

theorem noConflict_nil_left {f : Footprint} : NoConflict [[], f] := by
  rintro i j f₁ f₂ hij h₁ h₂ ⟨x, hx, y, hy, -⟩
  match i, j, h₁, h₂ with
  | 0, _, h₁, _ => simp at h₁; subst h₁; simp at hx
  | 1, 0, _, h₂ => simp at h₂; subst h₂; simp at hy
  | 1, 1, _, _ => exact hij rfl

theorem not_writeClash_writesIn {B : List BlockId} {f : Footprint} (hf : WritesIn B f) {t : Touch} (ht : t.blk ∉ B) :
    ¬ WriteClash f t := by
  rintro ⟨x, hx, hw, -, hs⟩
  exact ht (hs.2.2.1 ▸ hf x hx hw)

/-- **The outer node with its operands evaluated has a step**, in a
memory where the variable is a slot, when the right operand's writes miss
its block. -/
theorem LinkV.red_exists (h : LinkV X lhs b c al w bs) {B : List BlockId} {f : Footprint} (hf : WritesIn B f)
    (hbB : b ∉ B) {M₁ : Mem} (hs : SlotAt M₁ b 0 c.size al) :
    ∃ r' m', Red X (.op (.assign lhs rhs) ty [.loc (.blk b 0 .whole) [], .val w f]) M₁ r' m' := by
  exact ⟨_, _, .assign h.ty.1 h.acc noConflict_nil_left (store_slot hs h.enc)
    (not_writeClash_writesIn (by simpa using hf) (by simpa [asgLTouch] using hbB))⟩

/-- The steps of the node with its operands evaluated that make a value:
the store. -/
theorem LinkV.red_val (h : LinkV X lhs b c al w bs) {kl k : RExpr} (hk : VK lhs b kl)
    (hs : SlotAt M b 0 c.size al) (hv : k.done.isSome → ∃ f, k = .val w f) {v' : Val} {fp' : Footprint} {m' : Mem}
    (hred : Red X (.op (.assign lhs rhs) ty [kl, k]) M (.val v' fp') m') :
    ∃ f, kl = .loc (.blk b 0 .whole) [] ∧ k = .val w f ∧ v' = w ∧ m' = setMem M b 0 bs ∧
      fp' = [] ++ f ++ [asgLTouch M lhs b 0 c] := by
  obtain ⟨htv, hty⟩ := h.ty
  have ha := h.acc
  cases hred
  all_goals first
    | (rcases hty with ⟨k, hk, -⟩ | ⟨q, hq⟩ <;> simp_all [Ast.Expr.ty]; done)
    | (rcases hk with hk | hk <;> cases hk; done)
    | skip
  have hst := ‹M.Store _ _ _ _ _ _ _›
  have hacc := ‹accessOf X.L.target (X.L.enums X.act.unit) _ = some _›
  rw [ha] at hacc
  simp only [Option.some.injEq, Prod.mk.injEq] at hacc
  obtain ⟨rfl, rfl⟩ := hacc
  rcases hk with hk | hk <;> cases hk
  obtain ⟨f, hf⟩ := hv (by simp [RExpr.done])
  cases hf
  obtain ⟨rfl, rfl, rfl⟩ := store_slot_inv hs h.enc hst
  exact ⟨_, rfl, rfl, rfl, rfl, by simp [asgLTouch]⟩

/-- **The steps of the outer node**: a pending store of the right
operand lifted past it, or the store, made or deferred. -/
theorem LinkV.red_node (h : LinkV X lhs b c al w bs) {kl k : RExpr} (hk : VK lhs b kl)
    (hs : SlotAt M b 0 c.size al) (hv : k.done.isSome → ∃ f, k = .val w f) {r' : RExpr} {m' : Mem}
    (hred : Red X (.op (.assign lhs rhs) ty [kl, k]) M r' m') :
    (∃ st k₀, k = .pend st k₀ ∧ r' = .pend st (.op (.assign lhs rhs) ty [kl, k₀]) ∧ m' = M) ∨
      ∃ f, kl = .loc (.blk b 0 .whole) [] ∧ k = .val w f ∧
        ((r' = .val w ([] ++ f ++ [asgLTouch M lhs b 0 c]) ∧ m' = setMem M b 0 bs) ∨
          (r' = .pend (asgLPend b 0 bs) (.val w ([] ++ f ++ [asgLTouch M lhs b 0 c])) ∧ m' = M)) := by
  match r', hred with
  | .val v' fp', hred =>
    obtain ⟨f, rfl, rfl, rfl, rfl, rfl⟩ := h.red_val hk hs hv hred
    exact .inr ⟨f, rfl, rfl, .inl ⟨rfl, rfl⟩⟩
  | .pend st e, hred =>
    cases hred with
    | @defer n' ty' p f₀ ks m₀ v₀ fp₀ m₂ l₀ t₀ blk₁ blk₂ hsl hnc hin hlast hw hb₁ hb₂ hcm =>
      obtain ⟨f, hkl, hk', rfl, rfl, rfl⟩ := h.red_val hk hs hv hin
      cases hkl; subst hk'
      obtain ⟨blk, hb, -⟩ := hs
      simp only [List.getLast?_append, List.getLast?_singleton, Option.some_or, Option.some.injEq] at hlast
      subst hlast
      simp only [asgLTouch] at hb₁ hb₂ ⊢
      rw [hb] at hb₁; have hbe := Option.some.inj hb₁; subst hbe
      rw [setMem_blocks_self hb] at hb₂
      have hbe := Option.some.inj hb₂; subst hbe
      refine .inr ⟨f, by simp, by simp, .inr ⟨?_, ?_⟩⟩
      · have := getBytes_setBytes_at blk 0 bs
        rw [h.len] at this
        simp [asgLPend, this, rmwNode]
      · rw [← h.len]; exact setMem_revert hb rfl
    | @pendLift n' ty' kids i st' k₀ m₀ hl hki =>
      match i, hki with
      | 0, hki => simp at hki; exact absurd hki hk.not_pend
      | 1, hki => simp at hki; subst hki; exact .inl ⟨_, _, rfl, rfl, rfl⟩
  | .src _, hred =>
    cases hred <;>
      first | (rcases hk with hk | hk <;> cases hk; done) | (simp_all [compoundLhs]; done) | skip
  | .loc _ _, hred =>
    cases hred <;>
      first | (rcases hk with hk | hk <;> cases hk; done) | (simp_all [compoundLhs]; done) | skip
  | .op _ _ _, hred =>
    cases hred <;>
      first | (rcases hk with hk | hk <;> cases hk; done) | (simp_all [compoundLhs]; done) | skip
  | .seqd _ _ _ _, hred =>
    cases hred <;>
      first | (rcases hk with hk | hk <;> cases hk; done) | (simp_all [compoundLhs]; done) | skip
  | .hole _, hred =>
    cases hred <;>
      first | (rcases hk with hk | hk <;> cases hk; done) | (simp_all [compoundLhs]; done) | skip

end

section
variable {L : Linked} {a : Act} {lhs rhs : Ast.Expr} {b : BlockId} {c : Chunk} {al : Nat} {w : Val}
  {bs : List AByte} {ty : QualType} {M : Mem}

/-- **The outer node is not undefined**: its right operand, once done, is
the value `w` with writes outside `b`. -/
theorem LinkV.not_redUB (h : LinkV ⟨L, a⟩ lhs b c al w bs) {kl k : RExpr} (hk : VK lhs b kl)
    (hs : SlotAt M b 0 c.size al) {B : List BlockId} (hbB : b ∉ B)
    (hv : k.done.isSome → ∃ f, k = .val w f ∧ WritesIn B f) :
    ¬ RedUB ⟨L, a⟩ (.op (.assign lhs rhs) ty [kl, k]) M := by
  obtain ⟨htv, hty⟩ := h.ty
  intro hu
  cases hu with
  | placed hrm hs' hn =>
    have hdl := hs'.1 kl (by simp)
    have hdk := hs'.1 k (by simp)
    rcases hk with rfl | rfl
    · simp [RExpr.done] at hdl
    obtain ⟨f, rfl, hf⟩ := hv hdk
    exact hn (h.red_exists hf hbB (slotAt_revealMore hrm hs))
  | picked _ hrc =>
    obtain ⟨_, _, _, _, hrt, -⟩ := hrc
    simp [readTarget] at hrt
  | volObj hacc htv' hen hva hres hb₁ hvt hs₁ =>
    obtain ⟨p, f₁, v₀, f₂, rfl, rfl, he⟩ := accessed_assign hacc
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl, rfl⟩ := he
    rcases hk with hk | hk <;> cases hk
    obtain ⟨rfl, rfl⟩ := resolve_at_inv (by simpa [Mem.norm] using hres)
    exact not_volTouch (by simpa using namedObj_volFree h.vol) (hs.nonvol hb₁) hvt
  | volCplxStore hvol => simp [htv] at hvol
  | nullptrAccess hn =>
    cases kl <;> cases k <;> simp only [NullptrRedex] at hn <;>
      (rcases hty with ⟨k, hk, -⟩ | ⟨q, hq⟩ <;> simp_all)
  | bitField _ hbf => cases hbf; rcases hk with hk | hk <;> cases hk
  | volBitField hba =>
    cases kl <;> cases k <;>
      first
        | (simp [bfAccessed] at hba; done)
        | (rcases hk with hk | hk <;> cases hk <;> simp_all [bfAccessed])
  | volAgg hacc _ _ htc =>
    obtain ⟨p, f₁, v₀, f₂, rfl, rfl, he⟩ := accessed_assign hacc
    simp only [Prod.mk.injEq] at he
    obtain ⟨-, rfl, -⟩ := he
    rcases hty with ⟨k, hk, -⟩ | ⟨q, hq⟩ <;> simp_all
  | earlyRead hl' => simp [compoundLhs] at hl'
  | earlyVolObj hl' => simp [compoundLhs] at hl'
  | volVa hva => simp [vaAccessed] at hva

/-- **The outer node is inert**. -/
theorem LinkV.inert_node (h : LinkV ⟨L, a⟩ lhs b c al w bs) {kl k : RExpr} (hk : VK lhs b kl)
    (hs : SlotAt M b 0 c.size al) {B : List BlockId} (hbB : b ∉ B)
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
    notUB := h.not_redUB hk hs hbB hv
    slice := fun hs' => by
      have hdl := hs'.1 kl (by simp)
      have hdk := hs'.1 k (by simp)
      rcases hk with rfl | rfl
      · simp [RExpr.done] at hdl
      obtain ⟨f, rfl, hf⟩ := hv hdk
      exact h.red_exists hf hbB hs }

end

/-! ### Root pending stores of the right operand -/

theorem wrapP_cons_done (P₁ : List PendStore) (st : PendStore) (P₂ : List PendStore) (e : RExpr) :
    (wrapP (P₁ ++ st :: P₂) e).done = none := by
  cases P₁ <;> simp [RExpr.done]

theorem wrapP_done' {P : List PendStore} {e : RExpr} (h : (wrapP P e).done.isSome) : P = [] ∧ e.done.isSome := by
  obtain rfl := wrapP_done h; exact ⟨rfl, h⟩

theorem pendCore_of_done {r : RExpr} (h : r.done.isSome) : pendCore r = r := by
  cases r <;> simp_all [RExpr.done, pendCore]

theorem pendRoots_of_done {r : RExpr} (h : r.done.isSome) : pendRoots r = [] := by
  cases r <;> simp_all [RExpr.done, pendRoots]

/-- A pending store fired over a store into another block: the store made
after it. -/
theorem red_pend_setMem {X : Ctx} {st : PendStore} {e r : RExpr} {M M' : Mem} {b : BlockId} {o : Nat}
    {bs : List AByte} (h : Red X (.pend st e) (setMem M b o bs) r M') (hne : st.blk ≠ b) :
    r = e ∧ ∃ M'', Red X (.pend st e) M e M'' ∧ M' = setMem M'' b o bs := by
  cases h with
  | pendFire hb ha =>
    rename_i blk
    rw [setMem_blocks_ne hne] at hb
    refine ⟨rfl, _, .pendFire hb ha, ?_⟩
    have e₁ : (setMem M b o bs).update st.blk (Mem.setBytes blk st.off st.bytes) =
        setMem (setMem M b o bs) st.blk st.off st.bytes := by
      simp [setMem.eq_def (setMem M b o bs), setMem_blocks_ne hne, hb]
    have e₂ : M.update st.blk (Mem.setBytes blk st.off st.bytes) = setMem M st.blk st.off st.bytes := by
      simp [setMem, hb]
    rw [e₁, e₂, setMem_comm (Ne.symm hne)]

section
variable {L : Linked} {a : Act}

/-- The block of an inert pending store is live. -/
theorem Inert.pend_alive {M : Mem} {st : PendStore} {e : RExpr} (h : Inert L a M (.pend st e)) :
    ∃ blk, M.blocks st.blk = some blk ∧ blk.alive = true := by
  obtain ⟨_, _, hr⟩ := h.slice trivial
  cases hr with
  | pendFire hb ha => exact ⟨_, hb, ha⟩

end

/-! ### Chain forms -/

/-- `M` is `m` after stores into the blocks `B`. -/
inductive StoresIn (B : List BlockId) (m : Mem) : Mem → Prop
  | refl : StoresIn B m m
  | set {M b off bs} : StoresIn B m M → b ∈ B → StoresIn B m (setMem M b off bs)

theorem StoresIn.blocks {B : List BlockId} {m M : Mem} (h : StoresIn B m M) {b' : BlockId} (hb : b' ∉ B) :
    M.blocks b' = m.blocks b' := by
  induction h with
  | refl => rfl
  | set _ hbB ih => rw [setMem_blocks_ne (fun he => hb (by rw [he]; exact hbB)), ih]

theorem StoresIn.mono {B B' : List BlockId} {m M : Mem} (h : StoresIn B m M) (hB : ∀ b ∈ B, b ∈ B') :
    StoresIn B' m M := by
  induction h with
  | refl => exact .refl
  | set _ hbB ih => exact .set ih (hB _ hbB)

/-- **The forms of a link of a chain**: `F`, of measure `μ`, are the
`Forms` of an evaluation from `m` whose memories differ from `m` only in
the blocks `B` and in their ambiguity choices, which are among `Q`;
whose cores, once done, are the value `w` with writes in `B`, whose root
pending stores are into `B` and fewer than the measure, and whose done
forms end at `Mf` with choices among `Q`. A chain alone makes no choice
(`SameChoice`); an operand beside it may (`AssignChainMixed.lean`). -/
structure ChainForms (L : Linked) (a : Act) (F : RExpr → Mem → Prop) (μ : RExpr → Nat) (m : Mem)
    (Q : (Nat → Option Bool) → Prop) (B : List BlockId) (w : Val) (Mf : Mem) : Prop where
  forms : Forms L a F μ
  stores : ∀ {r M}, F r M → ∃ g, Q g ∧ StoresIn B { m with ambChoice := g } M
  val : ∀ {r M}, F r M → (pendCore r).done.isSome → ∃ f, pendCore r = .val w f ∧ WritesIn B f
  pends : ∀ {r M}, F r M → ∀ st ∈ pendRoots r, st.blk ∈ B
  len : ∀ {r M}, F r M → (pendRoots r).length ≤ μ r
  fin : ∀ {r M}, F r M → r.done.isSome → ∃ g, Q g ∧ M = { Mf with ambChoice := g }

/-- **No choice made**: `m`'s own choices only. -/
abbrev SameChoice (m : Mem) : (Nat → Option Bool) → Prop := fun g => g = m.ambChoice

theorem setMem_withChoice (M : Mem) (g : Nat → Option Bool) (b : BlockId) (off : Nat) (bs : List AByte) :
    setMem { M with ambChoice := g } b off bs = { setMem M b off bs with ambChoice := g } := by
  unfold setMem; cases M.blocks b <;> rfl

theorem StoresIn.withChoice {B : List BlockId} {m M : Mem} (h : StoresIn B m M) (g : Nat → Option Bool) :
    StoresIn B { m with ambChoice := g } { M with ambChoice := g } := by
  induction h with
  | refl => exact .refl
  | set _ hb ih => rw [← setMem_withChoice]; exact .set ih hb

/-- With `SameChoice`, the memories are `m`'s with stores into `B`. -/
theorem ChainForms.stores_same {L : Linked} {a : Act} {F : RExpr → Mem → Prop} {μ : RExpr → Nat} {m : Mem}
    {B : List BlockId} {w : Val} {Mf : Mem} (hB : ChainForms L a F μ m (SameChoice m) B w Mf) {r : RExpr}
    {M : Mem} (h : F r M) : StoresIn B m M := by
  obtain ⟨g, rfl, h⟩ := hB.stores h; exact h

/-- With `SameChoice`, the done forms end at `Mf`. -/
theorem ChainForms.fin_same {L : Linked} {a : Act} {F : RExpr → Mem → Prop} {μ : RExpr → Nat} {m : Mem}
    {B : List BlockId} {w : Val} {Mf : Mem} (hB : ChainForms L a F μ m (SameChoice m) B w Mf)
    (hc : Mf.ambChoice = m.ambChoice) {r : RExpr} {M : Mem} (h : F r M) (hd : r.done.isSome) : M = Mf := by
  obtain ⟨g, rfl, rfl⟩ := hB.fin h hd; rw [← hc]

/-- The forms of `lhs = rhs` over the forms `FB` of `rhs` (module
documentation). -/
inductive LkF (lhs rhs : Ast.Expr) (ty : QualType) (cat : ValueCat) (loc : SrcPos) (b : BlockId) (bs : List AByte)
    (w : Val) (FB : RExpr → Mem → Prop) : RExpr → Mem → Prop
  | src {M} : FB (.src rhs) M → LkF lhs rhs ty cat loc b bs w FB (.src (.mk (.assign lhs rhs) ty cat loc)) M
  | node {P kl k M} : VK lhs b kl → FB (wrapP P k) M →
      LkF lhs rhs ty cat loc b bs w FB (wrapP P (.op (.assign lhs rhs) ty [kl, k])) M
  | fired {P f g M} : FB (wrapP P (.val w f)) M → WritesIn [b] g →
      LkF lhs rhs ty cat loc b bs w FB (wrapP P (.val w (f ++ g))) (setMem M b 0 bs)
  | deferred {P f g M} : FB (wrapP P (.val w f)) M → WritesIn [b] g →
      LkF lhs rhs ty cat loc b bs w FB (wrapP P (.pend (asgLPend b 0 bs) (.val w (f ++ g)))) M

/-- The work left. -/
def lkW (μB : RExpr → Nat) (lhs rhs : Ast.Expr) (r : RExpr) : Nat :=
  match pendCore r with
  | .src _ => 2 * μB (.src rhs) + W (.src lhs) + 5
  | .op _ _ [kl, k] => 2 * μB (wrapP (pendRoots r) k) - (pendRoots r).length + W kl + 4
  | _ => (pendRoots r).length

section
variable {L : Linked} {a : Act} {FB : RExpr → Mem → Prop} {μB : RExpr → Nat}

/-- The step of a pending store of the right operand's, lifted out. -/
theorem Forms.pend_step (hB : Forms L a FB μB) {P₁ P₂ : List PendStore} {st : PendStore} {ei eo x : RExpr}
    {M M' : Mem} (hF : FB (wrapP (P₁ ++ st :: P₂) ei) M) (hred : Red ⟨L, a⟩ (.pend st eo) M x M') :
    x = eo ∧ FB (wrapP (P₁ ++ P₂) ei) M' ∧ μB (wrapP (P₁ ++ P₂) ei) < μB (wrapP (P₁ ++ st :: P₂) ei) := by
  obtain ⟨rfl, hr'⟩ := red_pend_swap hred (wrapP P₂ ei)
  have := hB.step hF (wrapP_cons_done _ _ _ _) (plug_wrapP_at P₁ st P₂ ei _) hr'
  rw [← wrapP_append] at this
  exact ⟨rfl, this⟩

/-- A pending store of the right operand's, lifted out, is inert. -/
theorem Forms.pend_inert (hB : Forms L a FB μB) {P₁ P₂ : List PendStore} {st : PendStore} {ei : RExpr}
    {M : Mem} (hF : FB (wrapP (P₁ ++ st :: P₂) ei) M) (e : RExpr) : Inert L a M (.pend st e) :=
  (hB.inert hF (wrapP_cons_done _ _ _ _) (plug_wrapP_at P₁ st P₂ ei (.val .void []))).pend_swap e

end

section
variable {μB : RExpr → Nat} {lhs rhs : Ast.Expr}

theorem lkW_src {ty : QualType} {cat : ValueCat} {loc : SrcPos} :
    lkW μB lhs rhs (.src (.mk (.assign lhs rhs) ty cat loc)) = 2 * μB (.src rhs) + W (.src lhs) + 5 := by
  simp [lkW, pendCore]

theorem lkW_node {P : List PendStore} {nd : ExprNode} {ty : QualType} {kl k : RExpr} :
    lkW μB lhs rhs (wrapP P (.op nd ty [kl, k])) = 2 * μB (wrapP P k) - P.length + W kl + 4 := by
  simp [lkW, pendCore_wrapP (e := .op nd ty [kl, k]) trivial, pendRoots_wrapP (e := .op nd ty [kl, k]) trivial]

theorem lkW_val {P : List PendStore} {v : Val} {f : Footprint} :
    lkW μB lhs rhs (wrapP P (.val v f)) = P.length := by
  simp [lkW, pendCore_wrapP (e := .val v f) trivial, pendRoots_wrapP (e := .val v f) trivial]

theorem lkW_pend {P : List PendStore} {st : PendStore} {v : Val} {f : Footprint} :
    lkW μB lhs rhs (wrapP P (.pend st (.val v f))) = P.length + 1 := by
  rw [show wrapP P (.pend st (.val v f)) = wrapP (P ++ [st]) (.val v f) by simp [wrapP_append]]
  simp [lkW_val]

end

section
variable {L : Linked} {a : Act} {FB : RExpr → Mem → Prop} {μB : RExpr → Nat} {m : Mem}
  {Q : (Nat → Option Bool) → Prop} {B : List BlockId}
  {w : Val} {Mf : Mem} {lhs rhs : Ast.Expr} {ty : QualType} {cat : ValueCat} {loc : SrcPos} {b : BlockId}
  {c : Chunk} {al : Nat} {bs : List AByte}

theorem ChainForms.slot (hB : ChainForms L a FB μB m Q B w Mf) (hbB : b ∉ B) (hs : SlotAt m b 0 c.size al)
    {r : RExpr} {M : Mem} (hF : FB r M) : SlotAt M b 0 c.size al := by
  obtain ⟨blk, hb, h'⟩ := hs
  obtain ⟨g, -, hS⟩ := hB.stores hF
  exact ⟨blk, (hS.blocks hbB).trans hb, h'⟩

theorem ChainForms.kid (hB : ChainForms L a FB μB m Q B w Mf) {P : List PendStore} {k : RExpr} {M : Mem}
    (hF : FB (wrapP P k) M) (hd : k.done.isSome) : ∃ f, k = .val w f ∧ WritesIn B f := by
  have h := hB.val hF (by rw [pendCore_wrapP', pendCore_of_done hd]; exact hd)
  rwa [pendCore_wrapP', pendCore_of_done hd] at h

theorem ChainForms.kid_done (hB : ChainForms L a FB μB m Q B w Mf) {P : List PendStore} {k : RExpr} {M : Mem}
    (hF : FB (wrapP P k) M) (hd : (wrapP P k).done.isSome) : P = [] ∧ ∃ f, k = .val w f ∧ WritesIn B f := by
  obtain ⟨rfl, hd'⟩ := wrapP_done' hd
  exact ⟨rfl, hB.kid hF hd'⟩

theorem ChainForms.kid_root (hB : ChainForms L a FB μB m Q B w Mf) {P : List PendStore} {k : RExpr} {M : Mem}
    (hF : FB (wrapP P k) M) {st : PendStore} (hst : st ∈ P) : st.blk ∈ B :=
  hB.pends hF st (by rw [pendRoots_wrapP']; exact List.mem_append_left _ hst)

theorem ChainForms.kid_len (hB : ChainForms L a FB μB m Q B w Mf) {P : List PendStore} {k : RExpr} {M : Mem}
    (hF : FB (wrapP P k) M) : P.length ≤ μB (wrapP P k) := by
  have := hB.len hF; rw [pendRoots_wrapP'] at this; simp at this; omega

theorem VK.of_pe {X : Ctx} {M : Mem} {c : Chunk} {al : Nat} {bs : List AByte} (ha : LinkV X lhs b c al w bs)
    {kl : RExpr} (h : PE X M lhs kl) : VK lhs b kl := by
  obtain ⟨r, t, l, rfl, hb⟩ := ha.var
  rcases h.var_cases with rfl | ⟨b', hb', rfl⟩
  · exact .inl rfl
  · rw [hb] at hb'; cases hb'; exact .inr rfl

theorem not_kidsConflict_vk {kl k : RExpr} (hk : VK lhs b kl) : ¬ KidsConflict [kl, k] := by
  rintro ⟨i, j, ki, kj, hij, hi, hj, x, hx, y, hy, -⟩
  have ht := hk.touched
  match i, j, hi, hj with
  | 0, _, hi, _ => simp at hi; subst hi; simp [ht] at hx
  | 1, 0, _, hj => simp at hj; subst hj; simp [ht] at hy
  | 1, 1, _, _ => exact hij rfl

theorem lk_nc (hB : ChainForms L a FB μB m Q B w Mf) (ha : LinkV ⟨L, a⟩ lhs b c al w bs) {r : RExpr} {M : Mem}
    (h : LkF lhs rhs ty cat loc b bs w FB r M) (hd : r.done = none) : ¬ ExprConflict r := by
  intro hc
  cases h with
  | src => exact not_exprConflict_src hc
  | @node P kl k M hk hF =>
    obtain ⟨n', ty', kids, r', e', hp, hc⟩ := exprConflict_wrapP hc
    rcases plug_pair hp with ⟨he, -⟩ | ⟨kl', hp', -⟩ | ⟨k', hp', -⟩
    · cases he
      exact not_kidsConflict_vk hk hc.of_unseq
    · exact (ha.pe (M := M) hk).not_exprConflict ⟨n', ty', kids, _, _, hp', hc⟩
    · cases hdk : (wrapP P k).done with
      | none => exact hB.forms.nc hF hdk (exprConflict_wrapP_of ⟨n', ty', kids, _, _, hp', hc⟩)
      | some _ =>
        obtain ⟨-, f, rfl, -⟩ := hB.kid_done hF (by simp [hdk])
        cases (plug_val hp').1
  | fired => obtain ⟨_, _, _, _, _, hp, -⟩ := exprConflict_wrapP hc; cases (plug_val hp).1
  | deferred => exact not_exprConflict_pend (exprConflict_wrapP hc)

theorem lk_inert (hB : ChainForms L a FB μB m Q B w Mf) (ha : LinkV ⟨L, a⟩ lhs b c al w bs) (hbB : b ∉ B)
    (hs : SlotAt m b 0 c.size al) {r : RExpr} {M : Mem} (h : LkF lhs rhs ty cat loc b bs w FB r M)
    {r₀ x r' : RExpr} (hp : Plug r r₀ x r') : Inert L a M r₀ := by
  cases h with
  | src => obtain ⟨rfl, -⟩ := plug_src hp; exact inert_src (by intros; simp)
  | @node P kl k M hk hF =>
    rcases plug_wrapP hp with ⟨P₁, st, P₂, rfl, rfl, -⟩ | ⟨e', hp', -⟩
    · exact hB.forms.pend_inert hF _
    rcases plug_pair hp' with ⟨rfl, -⟩ | ⟨kl', hp'', -⟩ | ⟨k', hp'', -⟩
    · exact ha.inert_node hk (hB.slot hbB hs hF) hbB (hB.kid hF)
    · obtain ⟨_, he₀, -⟩ := plug_PE hp'' (ha.pe (M := M) hk); exact he₀.inert
    · cases hdk : (wrapP P k).done with
      | none => exact hB.forms.inert hF hdk (plug_wrapP_in hp'')
      | some _ =>
        obtain ⟨-, f, rfl, -⟩ := hB.kid_done hF (by simp [hdk])
        obtain ⟨rfl, -⟩ := plug_val hp''; exact inert_val
  | @fired P f g M hF hg =>
    rcases plug_wrapP hp with ⟨P₁, st, P₂, rfl, rfl, -⟩ | ⟨e', hp', -⟩
    · obtain ⟨blk, hb, hal⟩ := (hB.forms.pend_inert hF (.val .void [])).pend_alive
      have hne : st.blk ≠ b := fun he => hbB (he ▸ hB.kid_root hF (by simp))
      exact inert_pend_alive ⟨blk, by rw [setMem_blocks_ne hne]; exact hb, hal⟩
    · obtain ⟨rfl, -⟩ := plug_val hp'; exact inert_val
  | @deferred P f g M hF hg =>
    rcases plug_wrapP hp with ⟨P₁, st, P₂, rfl, rfl, -⟩ | ⟨e', hp', -⟩
    · exact hB.forms.pend_inert hF _
    cases hp' with
    | here =>
      obtain ⟨blk, hb, hok, -⟩ := hB.slot hbB hs hF
      exact inert_pend_alive ⟨blk, by simpa [asgLPend] using hb, hok.2.1⟩
    | pend hp'' => obtain ⟨rfl, -⟩ := plug_val hp''; exact inert_val

theorem lk_step (hB : ChainForms L a FB μB m Q B w Mf) (ha : LinkV ⟨L, a⟩ lhs b c al w bs) (hbB : b ∉ B)
    (hs : SlotAt m b 0 c.size al) {r : RExpr} {M : Mem} (h : LkF lhs rhs ty cat loc b bs w FB r M)
    {r₀ x r' : RExpr} {M' : Mem} (hp : Plug r r₀ x r') (hred : Red ⟨L, a⟩ r₀ M x M') :
    LkF lhs rhs ty cat loc b bs w FB r' M' ∧ lkW μB lhs rhs r' < lkW μB lhs rhs r := by
  cases h with
  | src hF =>
    obtain ⟨rfl, rfl⟩ := plug_src hp
    cases hred with
    | unfold hk =>
      simp [kidsOf] at hk; subst hk
      refine ⟨.node (P := []) (.inl rfl) hF, ?_⟩
      have := lkW_node (μB := μB) (lhs := lhs) (rhs := rhs) (P := []) (nd := .assign lhs rhs) (ty := ty)
        (kl := .src lhs) (k := .src rhs)
      simp only [wrapP_nil, List.length_nil] at this
      simp only [List.map, lkW_src, this]; omega
    | vmUnfold hk => simp [vmKids] at hk
  | @node P kl k M hk hF =>
    have hlen := hB.kid_len hF
    rcases plug_wrapP hp with ⟨P₁, st, P₂, rfl, rfl, rfl⟩ | ⟨e', hp', rfl⟩
    · obtain ⟨rfl, hF', hlt⟩ := hB.forms.pend_step hF hred
      have hlen' := hB.kid_len hF'
      refine ⟨by rw [← wrapP_append]; exact .node hk hF', ?_⟩
      rw [← wrapP_append, lkW_node, lkW_node]
      simp at hlen hlen' ⊢; omega
    rcases plug_pair hp' with ⟨rfl, rfl⟩ | ⟨kl', hp'', rfl⟩ | ⟨k', hp'', rfl⟩
    · rcases ha.red_node hk (hB.slot hbB hs hF) (fun hd => (hB.kid hF hd).imp fun _ h => h.1) hred with
        ⟨st, k₀, rfl, rfl, rfl⟩ | ⟨f, rfl, rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · have e₁ : wrapP P (.pend st k₀) = wrapP (P ++ [st]) k₀ := by simp [wrapP_append]
        rw [e₁] at hF hlen
        refine ⟨by rw [show wrapP P (.pend st (.op (.assign lhs rhs) ty [kl, k₀])) =
          wrapP (P ++ [st]) (.op (.assign lhs rhs) ty [kl, k₀]) by simp [wrapP_append]]; exact .node hk hF, ?_⟩
        rw [show wrapP P (.pend st (.op (.assign lhs rhs) ty [kl, k₀])) =
          wrapP (P ++ [st]) (.op (.assign lhs rhs) ty [kl, k₀]) by simp [wrapP_append], lkW_node, lkW_node, e₁]
        have hlen2 := hB.kid_len hF
        simp only [List.length_append, List.length_singleton] at hlen2 ⊢
        omega
      · simp only [List.nil_append]
        refine ⟨.fired hF (by simp [WritesIn, asgLTouch]), ?_⟩
        rw [lkW_val, lkW_node]; omega
      · simp only [List.nil_append]
        refine ⟨.deferred hF (by simp [WritesIn, asgLTouch]), ?_⟩
        rw [lkW_pend, lkW_node]; omega
    · obtain ⟨e₀, he₀, back⟩ := plug_PE hp'' (ha.pe (M := M) hk)
      obtain ⟨rfl, hx, hw⟩ := red_PE he₀ hred
      have := plug_W hp'' hw
      refine ⟨.node (VK.of_pe ha (back hx)) hF, ?_⟩
      rw [lkW_node, lkW_node]; omega
    · cases hdk : (wrapP P k).done with
      | none =>
        obtain ⟨hF', hlt⟩ := hB.forms.step hF hdk (plug_wrapP_in hp'') hred
        have hlen' := hB.kid_len hF'
        refine ⟨.node hk hF', ?_⟩
        rw [lkW_node, lkW_node]; omega
      | some _ =>
        obtain ⟨-, f, rfl, -⟩ := hB.kid_done hF (by simp [hdk])
        obtain ⟨rfl, rfl⟩ := plug_val hp''; cases hred
  | @fired P f g M hF hg =>
    rcases plug_wrapP hp with ⟨P₁, st, P₂, rfl, rfl, rfl⟩ | ⟨e', hp', rfl⟩
    · have hne : st.blk ≠ b := fun he => hbB (he ▸ hB.kid_root hF (by simp))
      obtain ⟨rfl, M'', hr', rfl⟩ := red_pend_setMem hred hne
      obtain ⟨-, hF', -⟩ := hB.forms.pend_step hF hr'
      refine ⟨by rw [← wrapP_append]; exact .fired hF' hg, ?_⟩
      rw [← wrapP_append, lkW_val, lkW_val]; simp
    · obtain ⟨rfl, rfl⟩ := plug_val hp'; cases hred
  | @deferred P f g M hF hg =>
    rcases plug_wrapP hp with ⟨P₁, st, P₂, rfl, rfl, rfl⟩ | ⟨e', hp', rfl⟩
    · obtain ⟨rfl, hF', -⟩ := hB.forms.pend_step hF hred
      refine ⟨by rw [← wrapP_append]; exact .deferred hF' hg, ?_⟩
      rw [← wrapP_append, lkW_pend, lkW_pend]; simp
    cases hp' with
    | here =>
      cases hred with
      | pendFire hb hal =>
        obtain ⟨blk, hb', -⟩ := hB.slot hbB hs hF
        simp only [asgLPend] at hb ⊢
        have e := hb'.symm.trans hb
        simp only [Option.some.injEq] at e; subst e
        have : M.update b (Mem.setBytes blk 0 bs) = setMem M b 0 bs := by simp [setMem, hb']
        rw [this]
        exact ⟨.fired hF hg, by rw [lkW_val, lkW_pend]; omega⟩
    | pend hp'' => obtain ⟨rfl, rfl⟩ := plug_val hp''; cases hred

theorem lk_ex (hB : ChainForms L a FB μB m Q B w Mf) (ha : LinkV ⟨L, a⟩ lhs b c al w bs) (hbB : b ∉ B)
    (hs : SlotAt m b 0 c.size al) {r : RExpr} {M : Mem} (h : LkF lhs rhs ty cat loc b bs w FB r M)
    (hd : r.done = none) : ∃ r₀ x r' M', Plug r r₀ x r' ∧ Red ⟨L, a⟩ r₀ M x M' ∧ r₀.isBuiltin = false := by
  cases h with
  | src => exact ⟨_, _, _, _, .here, .unfold rfl, rfl⟩
  | @node P kl k M hk hF =>
    have hl := ha.pe (M := M) hk
    cases hdl : kl.done with
    | none =>
      obtain ⟨r₀, x, r', hp, ⟨e₀, he₀⟩, hred⟩ := exists_red hl hdl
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
        rcases hk with rfl | rfl
        · simp [RExpr.done] at hdl
        obtain ⟨r', m', hred⟩ := ha.red_exists (rhs := rhs) (ty := ty) hf hbB (hB.slot hbB hs hF)
        exact ⟨_, _, _, _, .here, hred, rfl⟩
  | @fired P f g M hF hg =>
    cases P with
    | nil => simp [RExpr.done] at hd
    | cons st P =>
      obtain ⟨blk, hb, hal⟩ := (hB.forms.pend_inert (P₁ := []) hF (.val .void [])).pend_alive
      have hne : st.blk ≠ b := fun he => hbB (he ▸ hB.kid_root hF (by simp))
      exact ⟨_, _, _, _, .here, .pendFire (by rw [setMem_blocks_ne hne]; exact hb) hal, rfl⟩
  | @deferred P f g M hF hg =>
    obtain ⟨blk, hb, hok, -⟩ := hB.slot hbB hs hF
    exact ⟨_, _, _, _, plug_wrapP_in .here, .pendFire (by simpa [asgLPend] using hb) hok.2.1, rfl⟩

/-- **The forms of `lhs = rhs`** over the forms of `rhs` (module
documentation): the same conditions, with `b :: B`. -/
theorem ChainForms.assign (hB : ChainForms L a FB μB m Q B w Mf) (ha : LinkV ⟨L, a⟩ lhs b c al w bs)
    (hbB : b ∉ B) (hs : SlotAt m b 0 c.size al) :
    ChainForms L a (LkF lhs rhs ty cat loc b bs w FB) (lkW μB lhs rhs) m Q (b :: B) w (setMem Mf b 0 bs) where
  forms := {
    nc := fun h hd => lk_nc hB ha h hd
    inert := by intro _ _ h _ _ _ _ hp; exact lk_inert hB ha hbB hs h hp
    inertRet := by
      intro _ _ h _ _ _ _ hp
      obtain ⟨_, hp'⟩ := plugRet_toPlug hp
      exact lk_inert hB ha hbB hs h hp'
    step := by intro _ _ h _ _ _ _ _ hp hred; exact lk_step hB ha hbB hs h hp hred
    ex := fun h hd => lk_ex hB ha hbB hs h hd }
  stores := by
    intro r M h
    have hm : ∀ b' ∈ B, b' ∈ b :: B := fun _ h => List.mem_cons_of_mem _ h
    cases h with
    | src hF => obtain ⟨g, hg, hS⟩ := hB.stores hF; exact ⟨g, hg, hS.mono hm⟩
    | node _ hF => obtain ⟨g, hg, hS⟩ := hB.stores hF; exact ⟨g, hg, hS.mono hm⟩
    | fired hF _ =>
      obtain ⟨g, hg, hS⟩ := hB.stores hF; exact ⟨g, hg, .set (hS.mono hm) (List.mem_cons_self ..)⟩
    | deferred hF _ => obtain ⟨g, hg, hS⟩ := hB.stores hF; exact ⟨g, hg, hS.mono hm⟩
  val := by
    intro r M h hd
    cases h with
    | src => simp [pendCore, RExpr.done] at hd
    | node =>
      rw [pendCore_wrapP (e := .op _ _ _) trivial] at hd ⊢; simp [RExpr.done] at hd
    | @fired P f g M hF hg =>
      rw [pendCore_wrapP (e := .val _ _) trivial]
      obtain ⟨f', hf', hw⟩ := hB.val hF (by rw [pendCore_wrapP (e := .val _ _) trivial]; rfl)
      rw [pendCore_wrapP (e := .val _ _) trivial] at hf'; cases hf'
      exact ⟨_, rfl, (hw.mono (fun _ h => List.mem_cons_of_mem _ h)).append (hg.mono (by simp))⟩
    | @deferred P f g M hF hg =>
      rw [show wrapP P (.pend (asgLPend b 0 bs) (.val w (f ++ g))) =
        wrapP (P ++ [asgLPend b 0 bs]) (.val w (f ++ g)) by simp [wrapP_append], pendCore_wrapP (e := .val _ _) trivial]
      obtain ⟨f', hf', hw⟩ := hB.val hF (by rw [pendCore_wrapP (e := .val _ _) trivial]; rfl)
      rw [pendCore_wrapP (e := .val _ _) trivial] at hf'; cases hf'
      exact ⟨_, rfl, (hw.mono (fun _ h => List.mem_cons_of_mem _ h)).append (hg.mono (by simp))⟩
  pends := by
    intro r M h st hst
    cases h with
    | src => simp [pendRoots] at hst
    | node _ hF =>
      rw [pendRoots_wrapP (e := .op _ _ _) trivial] at hst
      exact List.mem_cons_of_mem _ (hB.kid_root hF hst)
    | fired hF _ =>
      rw [pendRoots_wrapP (e := .val _ _) trivial] at hst
      exact List.mem_cons_of_mem _ (hB.kid_root hF hst)
    | deferred hF _ =>
      rw [pendRoots_wrapP', List.mem_append] at hst
      rcases hst with hst | hst
      · exact List.mem_cons_of_mem _ (hB.kid_root hF hst)
      · simp [pendRoots] at hst; subst hst; simp [asgLPend]
  len := by
    intro r M h
    cases h with
    | src => simp [pendRoots]
    | node _ hF =>
      rw [pendRoots_wrapP (e := .op _ _ _) trivial, lkW_node]
      have := hB.kid_len hF; omega
    | fired => rw [pendRoots_wrapP (e := .val _ _) trivial, lkW_val]; exact Nat.le_refl _
    | deferred => rw [pendRoots_wrapP', lkW_pend]; simp [pendRoots]
  fin := by
    intro r M h hd
    cases h with
    | src => simp [RExpr.done] at hd
    | node => have := (wrapP_done' hd).2; simp [RExpr.done] at this
    | @fired P f g M hF hg =>
      obtain rfl := wrapP_done hd
      obtain ⟨g, hg, rfl⟩ := hB.fin hF (by simp [RExpr.done])
      exact ⟨g, hg, setMem_withChoice ..⟩
    | deferred => have := (wrapP_done' hd).2; simp [RExpr.done] at this

/-- The done forms of `lhs = rhs`: the value `w`. -/
theorem LkF.done_inv {r : RExpr} {M : Mem} (h : LkF lhs rhs ty cat loc b bs w FB r M) (hd : r.done.isSome) :
    ∃ f, r = .val w f := by
  cases h with
  | src => simp [RExpr.done] at hd
  | node => have := (wrapP_done' hd).2; simp [RExpr.done] at this
  | fired => obtain rfl := wrapP_done hd; exact ⟨_, rfl⟩
  | deferred => have := (wrapP_done' hd).2; simp [RExpr.done] at this

end

/-! ### The chain -/

/-- The forms of a pure expression `e` from `m`: its partial evaluations,
in `m` with any choices among `Q`, unchanged by the evaluation. -/
def PEF (X : Ctx) (m : Mem) (Q : (Nat → Option Bool) → Prop) (e : Ast.Expr) (r : RExpr) (M : Mem) : Prop :=
  ∃ g, Q g ∧ M = { m with ambChoice := g } ∧ PE X M e r

theorem PE.notPend {X : Ctx} {m : Mem} {e : Ast.Expr} {r : RExpr} (h : PE X m e r) : NotPend r := by
  cases h <;> trivial

theorem pendRoots_notPend {r : RExpr} (h : NotPend r) : pendRoots r = [] := by
  cases r <;> simp_all [NotPend, pendRoots]

theorem pendCore_notPend {r : RExpr} (h : NotPend r) : pendCore r = r := by
  cases r <;> simp_all [NotPend, pendCore]

section
variable {L : Linked} {a : Act} {m : Mem} {Q : (Nat → Option Bool) → Prop} {e : Ast.Expr} {w : Val}

/-- **The forms of a pure expression** whose value is `w`: no writes, no
pending stores. Its subexpressions have the same values in `m` with any
choices among `Q` (`hag`; for `SameChoice`, `m` itself). -/
theorem ChainForms.pure (hw : ∀ r, PE ⟨L, a⟩ m e r → r.done.isSome → ∃ f, r = .val w f)
    (hag : ∀ g, Q g → ∀ e₀, Sub e₀ e → ValsAgree ⟨L, a⟩ { m with ambChoice := g } m e₀) :
    ChainForms L a (PEF ⟨L, a⟩ m Q e) W m Q [] w m where
  forms := {
    nc := fun ⟨_, _, _, h⟩ _ => h.not_exprConflict
    inert := by
      rintro _ _ ⟨_, _, rfl, h⟩ _ _ _ _ hp
      obtain ⟨_, he₀, -⟩ := plug_PE hp h; exact he₀.inert
    inertRet := by
      rintro _ _ ⟨_, _, rfl, h⟩ _ _ _ _ hp
      obtain ⟨_, he₀⟩ := plugRet_PE hp h; exact he₀.inert
    step := by
      rintro _ _ ⟨g, hq, rfl, h⟩ _ _ _ _ _ hp hred
      obtain ⟨e₀, he₀, back⟩ := plug_PE hp h
      obtain ⟨rfl, hx, hw⟩ := red_PE he₀ hred
      exact ⟨⟨g, hq, rfl, back hx⟩, plug_W hp hw⟩
    ex := by
      rintro _ _ ⟨_, _, rfl, h⟩ hd
      obtain ⟨r₀, x, r', hp, ⟨e₀, he₀⟩, hred⟩ := exists_red h hd
      exact ⟨_, _, _, _, hp, hred, he₀.not_builtin⟩ }
  stores := by rintro _ _ ⟨g, hq, rfl, _⟩; exact ⟨g, hq, .refl⟩
  val := by
    rintro r _ ⟨g, hq, rfl, h⟩ hd
    rw [pendCore_notPend h.notPend] at hd ⊢
    obtain ⟨f, rfl⟩ := hw r (h.agree fun e₀ hs => (hag g hq e₀ hs).symm) hd
    have hr := h.reads
    exact ⟨f, rfl, fun x hx hwr => by simp [hr x hx] at hwr⟩
  pends := by rintro r _ ⟨_, _, _, h⟩ st hst; rw [pendRoots_notPend h.notPend] at hst; cases hst
  len := by rintro r _ ⟨_, _, _, h⟩; rw [pendRoots_notPend h.notPend]; exact Nat.zero_le _
  fin := by rintro _ _ ⟨g, hq, rfl, _⟩ _; exact ⟨g, hq, rfl⟩

/-- The pure forms are kept by a change to choices among `Q`. -/
theorem PEF.choice (hag : ∀ g, Q g → ∀ e₀, Sub e₀ e → ValsAgree ⟨L, a⟩ { m with ambChoice := g } m e₀)
    {r : RExpr} {M : Mem} (h : PEF ⟨L, a⟩ m Q e r M) {g : Nat → Option Bool} (hq : Q g) :
    PEF ⟨L, a⟩ m Q e r { M with ambChoice := g } := by
  obtain ⟨g₀, hq₀, rfl, hp⟩ := h
  exact ⟨g, hq, rfl, (hp.agree fun e₀ hs => (hag g₀ hq₀ e₀ hs).symm).agree (hag g hq)⟩

end

/-- The memory after the stores of `bs` at offset `0` of the blocks `B`,
the last first. -/
def setMems (m : Mem) (B : List BlockId) (bs : List AByte) : Mem :=
  match B with
  | [] => m
  | b :: B => setMem (setMems m B bs) b 0 bs

@[simp] theorem setMems_nil (m : Mem) (bs : List AByte) : setMems m [] bs = m := rfl
@[simp] theorem setMems_cons (m : Mem) (b : BlockId) (B : List BlockId) (bs : List AByte) :
    setMems m (b :: B) bs = setMem (setMems m B bs) b 0 bs := rfl

/-- **A chain of assignments** `x₁ = x₂ = … = xₖ = e` from `m`, its
blocks `B` (`x₁`'s first): `e` pure, its value `w`; each `xᵢ` a variable
of its own block, a slot in `m`, accessed with the chunk `c`, at which
`bs` encodes `w` (`LinkV`). Every link stores `bs`: there is no conversion
between links (module documentation, *Scope*). -/
inductive AsgChain (X : Ctx) (m : Mem) (c : Chunk) (w : Val) (bs : List AByte) : Ast.Expr → List BlockId → Prop
  | pure {e} : Good X m e → (∀ r, PE X m e r → r.done.isSome → ∃ f, r = .val w f) → AsgChain X m c w bs e []
  | link {lhs rhs ty cat loc b al B} : LinkV X lhs b c al w bs → b ∉ B → SlotAt m b 0 c.size al →
      AsgChain X m c w bs rhs B → AsgChain X m c w bs (.mk (.assign lhs rhs) ty cat loc) (b :: B)

section
variable {L : Linked} {a : Act} {m : Mem} {c : Chunk} {w : Val} {bs : List AByte}

/-- The innermost operand of a chain, an integer: its pure value. -/
theorem AsgChain.pureInt {e : Ast.Expr} {v : Int} (hg : Good ⟨L, a⟩ m e) (hv : pureVal ⟨L, a⟩ m e = some v) :
    AsgChain ⟨L, a⟩ m c (.int v) bs e [] :=
  .pure hg fun _ h hd => by
    obtain ⟨_, f, hv', -, rfl⟩ := h.done_val hd (by simp [hv])
    rw [hv] at hv'; cases hv'; exact ⟨f, rfl⟩

/-- The innermost operand of a chain, a pointer: its pure value. -/
theorem AsgChain.purePtr {e : Ast.Expr} {q : Ptr} (hg : Good ⟨L, a⟩ m e) (hq : ptrVal ⟨L, a⟩ m e = some q) :
    AsgChain ⟨L, a⟩ m c (.ptr q) bs e [] :=
  .pure hg fun _ h hd => by
    obtain ⟨_, f, hq', -, rfl⟩ := h.done_ptr hd (by simp [hq])
    rw [hq] at hq'; cases hq'; exact ⟨f, rfl⟩

/-- The innermost operand of a chain with blocks `B`. -/
def chainCore : Ast.Expr → List BlockId → Ast.Expr
  | .mk (.assign _ rhs) _ _ _, _ :: B => chainCore rhs B
  | e, _ => e

@[simp] theorem chainCore_nil (e : Ast.Expr) : chainCore e [] = e := by
  unfold chainCore; split <;> simp_all

theorem touched_wrapP (P : List PendStore) (e : RExpr) : (wrapP P e).touched = e.touched := by
  induction P with
  | nil => rfl
  | cons st P ih => simp [RExpr.touched, ih]

/-- **The forms of a chain**, from `m` with choices among `Q` (`m`'s own
among them, `hQ`) in which the innermost operand has `m`'s values
(`hag`): its accesses write only into its blocks, and a change to
choices among `Q` keeps them. -/
theorem AsgChain.formsQ {Q : (Nat → Option Bool) → Prop} {e : Ast.Expr} {B : List BlockId}
    (h : AsgChain ⟨L, a⟩ m c w bs e B) (hQ : Q m.ambChoice)
    (hag : ∀ g, Q g → ∀ e₀, Sub e₀ (chainCore e B) → ValsAgree ⟨L, a⟩ { m with ambChoice := g } m e₀) :
    ∃ F μ, ChainForms L a F μ m Q B w (setMems m B bs) ∧ F (.src e) m ∧
      (∀ {r M}, F r M → WritesIn B r.touched) ∧
      (∀ {r M g}, F r M → Q g → F r { M with ambChoice := g }) := by
  induction h with
  | @pure e hg hw =>
    simp only [chainCore_nil] at hag
    refine ⟨_, _, ChainForms.pure hw hag, ⟨_, hQ, rfl, .src hg⟩, ?_, fun hF hq => hF.choice hag hq⟩
    rintro r M ⟨_, _, rfl, hr⟩ x hx hwr
    rw [hr.reads x hx] at hwr; cases hwr
  | @link lhs rhs ty cat loc b al B ha hbB hs _ ih =>
    obtain ⟨F, μ, hF, h0, hW, hC⟩ := ih hag
    refine ⟨_, _, hF.assign (ty := ty) (cat := cat) (loc := loc) ha hbB hs, .src h0, ?_, ?_⟩
    · have hm : ∀ b' ∈ B, b' ∈ b :: B := fun _ h => List.mem_cons_of_mem _ h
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
    · intro r M g hr hq
      cases hr with
      | src hF' => exact .src (hC hF' hq)
      | node hk hF' => exact .node hk (hC hF' hq)
      | fired hF' hg => rw [← setMem_withChoice]; exact .fired (hC hF' hq) hg
      | deferred hF' hg => exact .deferred (hC hF' hq) hg

/-- **The forms of a chain**, no choice made. -/
theorem AsgChain.forms {e : Ast.Expr} {B : List BlockId} (h : AsgChain ⟨L, a⟩ m c w bs e B) :
    ∃ F μ, ChainForms L a F μ m (SameChoice m) B w (setMems m B bs) ∧ F (.src e) m := by
  obtain ⟨F, μ, hF, h0, -⟩ := h.formsQ (Q := SameChoice m) rfl fun g hg _ _ => by subst hg; exact ⟨rfl, rfl, rfl⟩
  exact ⟨F, μ, hF, h0⟩

theorem setMems_ambChoice (m : Mem) (B : List BlockId) (bs : List AByte) :
    (setMems m B bs).ambChoice = m.ambChoice := by
  induction B with
  | nil => rfl
  | cons b B ih => simp only [setMems_cons]; unfold setMem; split <;> simp [Mem.update, ih]

theorem ChainForms.done_val {F : RExpr → Mem → Prop} {μ : RExpr → Nat} {Q : (Nat → Option Bool) → Prop}
    {B : List BlockId} {Mf : Mem}
    (hF : ChainForms L a F μ m Q B w Mf) {r : RExpr} {M : Mem} (h : F r M) (hd : r.done.isSome) :
    ∃ f, r = .val w f := by
  obtain ⟨f, hf, -⟩ := hF.val h (by rw [pendCore_of_done hd]; exact hd)
  rw [pendCore_of_done hd] at hf
  exact ⟨f, hf⟩

/-- **A chain of assignments as an expression statement**: the stores of
`bs` into its blocks are made. -/
theorem AsgChain.exec {E : EnvSpec} {log : List Event} {Q : State → Prop} {e : Ast.Expr} {B : List BlockId}
    (h : AsgChain ⟨L, a⟩ m c w bs e B) {k : Cont} {stk : List Frame}
    (hk : Exec L E log Q (.stmt .null k a stk (setMems m B bs))) : Exec L E log Q (.stmt (.expr e) k a stk m) := by
  obtain ⟨F, μ, hF, h0⟩ := h.forms
  exact hF.forms.execStmt h0 fun r M hr hd => by
    obtain ⟨f, rfl⟩ := hF.done_val hr hd
    exact ⟨⟨w, f, rfl⟩, hF.fin_same (setMems_ambChoice m B bs) hr hd ▸ hk⟩

end

end VerifiedCC.Logic
