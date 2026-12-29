/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.VCG.PIncRd
import TrackerTheorems.VCG.ReachEngines
import TrackerTheorems.VCG.ReachPtrCompound
import TrackerTheorems.VCG.HeapIte

/-!
# `(x = (*I₁ op *I₂)) cmp R`, `I₁`, `I₂` pointer increments

naugraph.c:269 and 280, `if ((x = ((*set1++) & (*set2++))) != 0)`:
the comparison with a pure `R` (one `pureVal` evaluates: no
conditional, call, assignment or other side effect) of the assignment to an integer variable
`x` of the integer arithmetic of two reads `*I₁`, `*I₂` (`PIncRd.lean`),
each `Iᵢ` a `++`/`--` on its own pointer variable. Three stores: `I₁`'s,
`I₂`'s and the assignment's. Each is made at once or deferred once it is
produced (an increment's when its operand is read, the assignment's when
both operands are done), and a deferred one may be lifted through every
node above it (`Red.pendLift`) and made at any point after
(`Red.pendFire`), in any order with the others; the whole is done only
once all three are made. They are to distinct blocks (`b₁`, `b₂`, `x`'s
`bx`). The two integer objects the reads `*I₁`, `*I₂` load are in blocks
none of the three, and `R`'s loads avoid all three (the increments read
their own pointer slots only before their stores), so every order makes
the same memory, and every execution reaches the comparison of the
arithmetic's value `v` with `R`'s, the three stores made
(`reach_rdAsgCmp`). The tree is raw: no conversion above the reads, the
arithmetic or the assignment, so `v` is also the assignment's value, and
`x`'s new value when its store does not narrow `v`.

The forms are by level, each with the status of the three stores inside
it (`PSt`): the arithmetic (`AR`, over the reads' `RRd`), the assignment
(`AS`), the comparison (`CM`). Each read's arithmetic may commit its
pointer's class (an ambiguity's with no choice) to the upper block, at
its node's step (`PRd.mC`). The memory of a form at the top is the
initial memory with the commits of the reads past `pre` and the stores of
status `out` made (`RAC.ap`): the commits are each to the upper block or
nothing (`PRd.Src.mC_cases`), so they commute with each other
(`PRd.mC_comm`) and with the stores. A form's lemmas take the facts of
the memory (`RAC.Mf`), and a step changes at most one store's status
(`Adv3`).
-/

namespace VerifiedCC.Logic.VCG

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast
  TrackerTheorems.Run

/-! ### Footprints -/

/-- Every touch of `fp` is to a block `W` holds of, or a read of one `R`
holds of. -/
def TW (W R : BlockId → Prop) (fp : Footprint) : Prop := ∀ t ∈ fp, W t.blk ∨ (R t.blk ∧ t.write = false)

theorem TW.append {W R : BlockId → Prop} {f g : Footprint} (hf : TW W R f) (hg : TW W R g) : TW W R (f ++ g) := by
  intro t ht
  rcases List.mem_append.1 ht with ht | ht
  · exact hf t ht
  · exact hg t ht

theorem TW.mono {W R W' R' : BlockId → Prop} {f : Footprint} (h : TW W R f) (hw : ∀ b, W b → W' b)
    (hr : ∀ b, R b → R' b) : TW W' R' f := by
  intro t ht
  rcases h t ht with h | ⟨h, h'⟩
  · exact .inl (hw _ h)
  · exact .inr ⟨hr _ h, h'⟩

theorem TIn.tw {bw br : BlockId} {fp : Footprint} {W R : BlockId → Prop} (h : TIn bw br fp) (hw : W bw)
    (hr : R br) : TW W R fp := by
  intro t ht
  rcases h t ht with h | ⟨h, h'⟩
  · exact .inl (h ▸ hw)
  · exact .inr ⟨h ▸ hr, h'⟩

/-- Two footprints whose writes are each to blocks the other neither
reads nor writes do not conflict. -/
theorem not_conflict_tw {W R W' R' : BlockId → Prop} {f g : Footprint} (hf : TW W R f) (hg : TW W' R' g)
    (h₁ : ∀ b, W b → ¬ W' b ∧ ¬ R' b) (h₂ : ∀ b, W' b → ¬ R b) : ¬ Conflict f g := by
  rintro ⟨x, hx, y, hy, hs, hw⟩
  have e := hs.2.2.1
  rcases hf x hx with h | ⟨h, hxw⟩ <;> rcases hg y hy with h' | ⟨h', hyw⟩
  · exact (h₁ _ h).1 (e ▸ h')
  · exact (h₁ _ h).2 (e ▸ h')
  · exact h₂ _ h' (e ▸ h)
  · rw [hxw, hyw] at hw; simp at hw

theorem not_conflict_nil_left {g : Footprint} : ¬ Conflict [] g := by
  rintro ⟨x, hx, -⟩; cases hx

theorem not_conflict_nil_right {f : Footprint} : ¬ Conflict f [] := by
  rintro ⟨x, -, y, hy, -⟩; cases hy

/-- No write of `fp` clashes with a write to a block `fp` does not write. -/
theorem not_writeClash_of {fp : Footprint} {t : Touch} (h : ∀ x ∈ fp, x.write = true → x.blk ≠ t.blk) :
    ¬ WriteClash fp t := by
  rintro ⟨x, hx, hw, -, hs⟩
  exact h x hx hw hs.2.2.1

/-! ### The assignment's node, its right operand any integer value -/

/-- `lhs` is a non-volatile integer variable of block `b`, written with
chunk `.int n s` at alignment `al` (`Asg.var`). -/
def AsgX (X : Ctx) (lhs : Ast.Expr) (b n : Nat) (s : Bool) (al : Nat) : Prop :=
  ∃ r t l, lhs = .mk (.var r) t .lvalue l ∧ refBlock X r = some b ∧ intTy t = true ∧ declVol X r = false ∧
    accessOf X.L.target (X.L.enums X.act.unit) t = some (.int n s, al)

/-- The forms of the variable: its source or its cell. -/
abbrev XK (lhs : Ast.Expr) (b : BlockId) (k : RExpr) : Prop := k = .src lhs ∨ k = .loc (.blk b 0 .whole) []

section
variable {X : Ctx} {lhs : Ast.Expr} {b n : Nat} {s : Bool} {al : Nat}

theorem AsgX.pe (h : AsgX X lhs b n s al) {M : Mem} {k : RExpr} (hk : XK lhs b k) : PE X M lhs k := by
  obtain ⟨r, t, l, rfl, hb, -⟩ := h
  rcases hk with rfl | rfl
  · exact .src (.inr (.inl ⟨r, t, l, rfl, by simp [hb]⟩))
  · exact .loc hb

theorem AsgX.xk (h : AsgX X lhs b n s al) {M : Mem} {k : RExpr} (hk : PE X M lhs k) : XK lhs b k := by
  obtain ⟨r, t, l, rfl, hb, -⟩ := h
  rcases hk.var_cases with h | ⟨b', hb', h⟩
  · exact .inl h
  · rw [hb] at hb'; cases hb'; exact .inr h

theorem XK.touched {k : RExpr} (h : XK lhs b k) : k.touched = [] := by
  rcases h with rfl | rfl <;> rfl

theorem XK.not_pend {k : RExpr} (h : XK lhs b k) {st : PendStore} {e : RExpr} : k ≠ .pend st e := by
  rcases h with rfl | rfl <;> simp

/-- The steps of the node with its operands evaluated that make a
value: the store. -/
theorem AsgX.red_val (h : AsgX X lhs b n s al) {M : Mem} (hc : CellAt M b n al) {rhs : Ast.Expr} {ty : QualType}
    {kl : RExpr} (hl : XK lhs b kl) {v : Int} {f₂ : Footprint} {v' : Val} {fp' : Footprint} {M' : Mem}
    (hred : Red X (.op (.assign lhs rhs) ty [kl, .val (.int v) f₂]) M (.val v' fp') M') :
    v' = .int v ∧ M' = storeMem M b n v ∧ fp' = f₂ ++ [asgTouch lhs b n s] := by
  obtain ⟨r, t, l, rfl, hb, hit, hdv, ha⟩ := h
  obtain ⟨ik, htk, hkb, htv⟩ := intTy_ty hit
  cases hred
  all_goals first
    | (simp [Ast.Expr.ty, htv] at *; done)
    | (simp [Ast.Expr.ty, htk] at *; done)
    | (rcases hl with hl | hl <;> cases hl; done)
    | skip
  have hacc := ‹accessOf X.L.target (X.L.enums X.act.unit) (Expr.mk _ t _ _).ty = some _›
  have hst := ‹M.Store _ _ _ _ _ _ _›
  simp only [Ast.Expr.ty, ha, Option.some.injEq, Prod.mk.injEq] at hacc
  obtain ⟨rfl, rfl⟩ := hacc
  rcases hl with hl | hl
  · cases hl
  · cases hl
    obtain ⟨rfl, rfl, rfl⟩ := store_cell_inv hc hst
    refine ⟨rfl, rfl, ?_⟩
    simp [asgTouch, Chunk.size, MemberRepr, memberPath, touchKindAt, rootedLv]

/-- **The steps of the node**, its operands evaluated: the store, made or
deferred. -/
theorem AsgX.red_node (h : AsgX X lhs b n s al) {M : Mem} (hc : CellAt M b n al) {rhs : Ast.Expr} {ty : QualType}
    {kl : RExpr} (hl : XK lhs b kl) {v : Int} {f₂ : Footprint} {r' : RExpr} {M' : Mem}
    (hred : Red X (.op (.assign lhs rhs) ty [kl, .val (.int v) f₂]) M r' M') :
    (r' = .val (.int v) (f₂ ++ [asgTouch lhs b n s]) ∧ M' = storeMem M b n v) ∨
      (r' = .pend (asgPend b n v) (.val (.int v) (f₂ ++ [asgTouch lhs b n s])) ∧ M' = M) := by
  match r', hred with
  | .val v' fp', hred =>
    obtain ⟨rfl, rfl, rfl⟩ := h.red_val hc hl hred
    exact .inl ⟨rfl, rfl⟩
  | .pend st e, hred =>
    cases hred with
    | @defer n' ty' p f ks m₀ v₀ fp₀ m₂ l₀ t₀ blk₁ blk₂ hsl hnc hin hlast hw hb₁ hb₂ hcm =>
      obtain ⟨rfl, rfl, rfl⟩ := h.red_val hc hl hin
      simp at hlast
      subst hlast
      refine .inr ⟨?_, ?_⟩
      · obtain ⟨blk, hb, hok⟩ := hc
        simp only [asgTouch] at hb₁ hb₂ ⊢
        rw [hb] at hb₁; have hbe := Option.some.inj hb₁; subst hbe
        simp [storeMem, hb, Mem.update] at hb₂
        subst hb₂
        have hlen : ((bytesOfInt n v).map VerifiedCC.C.AByte.int).length = n := by simp [bytesOfInt]
        have := getBytes_setBytes blk ((bytesOfInt n v).map VerifiedCC.C.AByte.int)
        rw [hlen] at this
        simp [asgPend, this, rmwNode]
      · obtain ⟨blk, hb, hok⟩ := hc
        simp only [asgTouch] at hb₁ hb₂ ⊢
        rw [hb] at hb₁; have hbe := Option.some.inj hb₁; subst hbe
        have hb₂' := hb₂
        simp [storeMem, hb, Mem.update] at hb₂'
        subst hb₂'
        exact storeMem_revert hb
    | @pendLift _ _ _ i _ _ _ _ hk =>
      match i, hk with
      | 0, hk => simp at hk; exact absurd hk hl.not_pend
      | 1, hk => simp at hk
  | .src _, hred => cases hred
  | .loc _ _, hred =>
    cases hred <;> first | (rcases hl with hl | hl <;> cases hl; done) | (simp [compoundLhs] at *; done)
  | .op _ _ _, hred =>
    cases hred <;> first | (rcases hl with hl | hl <;> cases hl; done) | (simp [compoundLhs] at *; done)
  | .seqd _ _ _ _, hred =>
    cases hred <;> first | (rcases hl with hl | hl <;> cases hl; done) | (simp [compoundLhs, vmStride] at *; done)
  | .hole _, hred =>
    cases hred <;> first | (rcases hl with hl | hl <;> cases hl; done) | (simp [compoundLhs, vmStride] at *; done)

/-- The node's steps, its right operand pending: the store lifted. -/
theorem AsgX.red_kpend (h : AsgX X lhs b n s al) {rhs : Ast.Expr} {ty : QualType} {kl : RExpr} (hl : XK lhs b kl)
    {st : PendStore} {e r' : RExpr} {M M' : Mem}
    (hred : Red X (.op (.assign lhs rhs) ty [kl, .pend st e]) M r' M') :
    r' = .pend st (.op (.assign lhs rhs) ty [kl, e]) ∧ M' = M := by
  obtain ⟨r, t, l, rfl, hb, hit, hdv, ha⟩ := h
  cases hred
  case pendLift i _ _ _ hk =>
    match i, hk with
    | 0, hk => simp at hk; exact absurd hk hl.not_pend
    | 1, hk => simp at hk; obtain ⟨rfl, rfl⟩ := hk; exact ⟨rfl, rfl⟩
  all_goals first
    | (rcases hl with hl | hl <;> cases hl; done)
    | (cases ‹Red _ (.op _ _ _) _ (.val _ _) _›; done)
    | (cases ‹Red _ (.op _ _ _) _ (.val _ _) _› <;> simp_all; done)
    | (simp_all [compoundLhs]; done)

/-- Given a right operand that is not pending (`hkr`), a step of the node
means its left operand is the cell's location and its right one a
value. -/
theorem AsgX.red_np (h : AsgX X lhs b n s al) {rhs : Ast.Expr} {ty : QualType} {kl kr r' : RExpr} {M M' : Mem}
    (hl : XK lhs b kl) (hkr : ∀ st e, kr ≠ .pend st e)
    (hred : Red X (.op (.assign lhs rhs) ty [kl, kr]) M r' M') :
    kl = .loc (.blk b 0 .whole) [] ∧ ∃ w f₂, kr = .val w f₂ := by
  obtain ⟨r, t, l, rfl, hb, hit, hdv, ha⟩ := h
  cases hred
  case pendLift i _ _ _ hk =>
    match i, hk with
    | 0, hk => simp at hk; exact absurd hk hl.not_pend
    | 1, hk => simp at hk; exact absurd hk (hkr _ _)
  all_goals first
    | (rcases hl with hl | hl <;> cases hl; done)
    | (rcases hl with hl | hl <;> cases hl; exact ⟨rfl, _, _, rfl⟩)
    | (cases ‹Red _ (.op _ _ _) _ (.val _ _) _› <;>
        first
          | (rcases hl with hl | hl <;> cases hl; done)
          | (rcases hl with hl | hl <;> cases hl; exact ⟨rfl, _, _, rfl⟩)
          | (simp_all [compoundLhs]; done))
    | (simp_all [compoundLhs]; done)

/-- The node with its operands evaluated has a step, in a memory where
the variable's object is a cell, when the right operand does not write
the variable's block. -/
theorem AsgX.red_exists (h : AsgX X lhs b n s al) {M : Mem} (hc : CellAt M b n al) {rhs : Ast.Expr} {ty : QualType}
    {v : Int} {f₂ : Footprint} (hf : ∀ t ∈ f₂, t.write = true → t.blk ≠ b) :
    ∃ r' m', Red X (.op (.assign lhs rhs) ty [.loc (.blk b 0 .whole) [], .val (.int v) f₂]) M r' m' := by
  obtain ⟨r, t, l, rfl, hb, hit, hdv, ha⟩ := h
  obtain ⟨ik, htk, hkb, htv⟩ := intTy_ty hit
  refine ⟨_, _, .assign (by simpa [Ast.Expr.ty] using htv) (by simpa [Ast.Expr.ty] using ha) ?_ (store_cell hc v)
    (not_writeClash_of fun x hx hw => by simpa using hf x (by simpa using hx) hw)⟩
  exact noConflict_pair not_conflict_nil_left not_conflict_nil_right

/-- **The node is not undefined**, its right operand, once done, a value
not writing the variable's block. -/
theorem AsgX.not_redUB (h : AsgX X lhs b n s al) {M : Mem} (hc : CellAt M b n al) {rhs : Ast.Expr} {ty : QualType}
    {kl kr : RExpr} (hl : XK lhs b kl) {v : Int}
    (hkr : kr.done.isSome → ∃ f₂, kr = .val (.int v) f₂ ∧ ∀ t ∈ f₂, t.write = true → t.blk ≠ b) :
    ¬ RedUB X (.op (.assign lhs rhs) ty [kl, kr]) M := by
  have h' := h
  obtain ⟨r, t, l, rfl, hb, hit, hdv, ha⟩ := h
  obtain ⟨ik, htk, hkb, htv⟩ := intTy_ty hit
  intro hu
  cases hu with
  | placed hrm hs hn =>
    have hdl := hs.1 kl (by simp)
    obtain ⟨f₂, rfl, hf⟩ := hkr (hs.1 _ (by simp))
    rcases hl with rfl | rfl
    · simp [RExpr.done] at hdl
    · exact hn (h'.red_exists (cellAt_revealMore hrm hc) hf)
  | picked _ hrc =>
    obtain ⟨_, _, _, _, hrt, -⟩ := hrc
    simp [readTarget] at hrt
  | volObj hacc htv' hen hva hres hb₁ hvt hs =>
    rcases hl with rfl | rfl
    · simp [accessed] at hacc
    cases kr <;> simp only [accessed, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at hacc
    obtain ⟨rfl, rfl, rfl⟩ := hacc
    obtain ⟨hbe, rfl⟩ := resolve_blk_inv (by simpa [Mem.norm] using hres)
    subst hbe
    obtain ⟨blk, hbk, hok⟩ := hc
    rw [hbk] at hb₁; cases hb₁
    exact not_volTouch (by simpa using namedObj_var hdv) hok.2.2.2.2.2.2.1 hvt
  | volCplxStore hvol => simp [Ast.Expr.ty, htv] at hvol
  | nullptrAccess hn =>
    rcases hl with rfl | rfl <;> cases kr <;> simp [NullptrRedex, Ast.Expr.ty, htk] at hn
  | bitField _ hbf => cases hbf; rcases hl with hl | hl <;> cases hl
  | volBitField hba => rcases hl with rfl | rfl <;> simp [bfAccessed] at hba
  | volAgg hacc _ _ htc =>
    rcases hl with rfl | rfl
    · simp [accessed] at hacc
    cases kr <;> simp only [accessed, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at hacc
    obtain ⟨rfl, rfl, rfl⟩ := hacc
    simp [Ast.Expr.ty, htk] at htc
  | earlyRead hl' => simp [compoundLhs] at hl'
  | earlyVolObj hl' => simp [compoundLhs] at hl'
  | volVa hva => simp [vaAccessed] at hva

end

section
variable {L : Linked} {a : Act} {lhs : Ast.Expr} {b n : Nat} {s : Bool} {al : Nat}

/-- **The assignment's node is inert** (`AsgX.not_redUB`). -/
theorem AsgX.inert_node (h : AsgX ⟨L, a⟩ lhs b n s al) {M : Mem} (hc : CellAt M b n al) {rhs : Ast.Expr}
    {ty : QualType} {kl kr : RExpr} (hl : XK lhs b kl) {v : Int}
    (hkr : kr.done.isSome → ∃ f₂, kr = .val (.int v) f₂ ∧ ∀ t ∈ f₂, t.write = true → t.blk ≠ b) :
    Inert L a M (.op (.assign lhs rhs) ty [kl, kr]) := by
  have h' := h
  obtain ⟨r, t, l, rfl, hb, hit, hdv, ha⟩ := h
  obtain ⟨ik, htk, hkb, htv⟩ := intTy_ty hit
  exact {
    notBuiltin := rfl
    notCall := by intros; simp
    notVol := by
      intro _ _ _ _ hv
      cases hv with
      | store hvol => simp [Ast.Expr.ty, htv] at hvol
    notVolRedex := by
      rcases hl with rfl | rfl <;> cases kr <;> simp [VolRedex, Ast.Expr.ty, htv]
    notAtomic := by intro _ _ _ _ _ h; cases h
    notAtomicVol := by intro _ _ _ _ _ h; cases h
    notAtomicRedex := by simp [AtomicRedex, AtomicNodeIn]
    notAtomicUBSome := by intro _ _ h; cases h
    notAgg := by
      intro _ _ _ he hagg
      cases he
      simp [AggNodeIn, Ast.Expr.ty, htk] at hagg
    notStmtExpr := by intros; simp
    notVolRMW := by intro _ _ _ _ _ _ _ h; cases h
    notVolRMWRedex := by simp [VolRMWRedex]
    notUB := h'.not_redUB hc hl hkr
    slice := fun hs => by
      have hdl := hs.1 kl (by simp)
      obtain ⟨f₂, rfl, hf⟩ := hkr (hs.1 _ (by simp))
      rcases hl with rfl | rfl
      · simp [RExpr.done] at hdl
      · exact h'.red_exists hc hf }

/-- The assignment's pending store over any expression is inert. -/
theorem inert_asgPend {M : Mem} (hc : CellAt M b n al) {v : Int} {e : RExpr} :
    Inert L a M (.pend (asgPend b n v) e) := by
  have hfire : ∀ m₁, CellAt m₁ b n al → ∃ r' m', Red ⟨L, a⟩ (.pend (asgPend b n v) e) m₁ r' m' := by
    intro m₁ hc
    obtain ⟨blk, hb, hok⟩ := hc
    exact ⟨_, _, .pendFire (by simpa [asgPend] using hb) hok.2.1⟩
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
      | placed hrm _ hn => exact hn (hfire _ (cellAt_revealMore hrm hc))
      | picked _ hrc => obtain ⟨_, _, _, _, hrt, -⟩ := hrc; simp [readTarget] at hrt
      | volObj hacc => simp [accessed] at hacc
      | nullptrAccess hn => simp [NullptrRedex] at hn
      | bitField _ hbf => cases hbf
      | volBitField hba => simp [bfAccessed] at hba
      | volAgg hacc => simp [accessed] at hacc
      | volVa hva => simp [vaAccessed] at hva
    slice := fun _ => hfire _ hc }

/-- The assignment's pending store fires: the store made. -/
theorem red_asgPend {M : Mem} (hc : CellAt M b n al) {v : Int} {e r' : RExpr} {M' : Mem}
    (hred : Red ⟨L, a⟩ (.pend (asgPend b n v) e) M r' M') : r' = e ∧ M' = storeMem M b n v := by
  cases hred with
  | pendFire hb hal =>
    obtain ⟨blk, hb', hok⟩ := hc
    simp only [asgPend] at hb
    rw [hb'] at hb; cases hb
    exact ⟨rfl, by simp [storeMem, hb', asgPend]⟩

end

/-! ### The arithmetic node -/

section
variable {L : Linked} {a : Act} {M : Mem}

/-- **The arithmetic node is inert** when its operands, once values, are
integers whose arithmetic is defined, of footprints not conflicting. -/
theorem inert_arithRd {o : ArithOp} {kb : ArithKind} {A B : Ast.Expr} {fe : Bool} {ty : QualType} {k₀ k₁ : RExpr}
    (hv : ∀ f₁ f₂, k₀.done = some f₁ → k₁.done = some f₂ → ∃ x y s w r, k₀ = .val (.int x) f₁ ∧
      k₁ = .val (.int y) f₂ ∧ arithIntOf kb = some (s, w) ∧ intArith o s w x y = some r ∧ NoConflict [f₁, f₂]) :
    Inert L a M (.op (.arith o kb A B fe) ty [k₀, k₁]) := by
  have hex : ∀ m₀, (∀ k ∈ [k₀, k₁], k.done.isSome) →
      ∃ r' m', Red ⟨L, a⟩ (.op (.arith o kb A B fe) ty [k₀, k₁]) m₀ r' m' := by
    intro m₀ hd
    obtain ⟨f₁, hf₁⟩ := Option.isSome_iff_exists.mp (hd k₀ (by simp))
    obtain ⟨f₂, hf₂⟩ := Option.isSome_iff_exists.mp (hd k₁ (by simp))
    obtain ⟨x, y, s, w, r, rfl, rfl, hs, hr, hnc⟩ := hv f₁ f₂ hf₁ hf₂
    exact ⟨_, _, .arith hs hnc hr⟩
  exact {
    notBuiltin := rfl
    notCall := by intros; simp
    notVol := by intro _ _ _ _ hv; cases hv
    notVolRedex := by simp [VolRedex]
    notAtomic := by intro _ _ _ _ _ h; cases h
    notAtomicVol := by intro _ _ _ _ _ h; cases h
    notAtomicRedex := by simp [AtomicRedex, AtomicNodeIn]
    notAtomicUBSome := by intro _ _ h; cases h
    notAgg := by intro _ _ _ he hagg; cases he; simp [AggNodeIn] at hagg
    notStmtExpr := by intros; simp
    notVolRMW := by intro _ _ _ _ _ _ _ h; cases h
    notVolRMWRedex := by simp [VolRMWRedex]
    notUB := by
      intro hu
      cases hu with
      | placed hrm hs hn => exact hn (hex _ hs.1)
      | picked _ hrc => obtain ⟨_, _, _, _, hrt, -⟩ := hrc; simp [readTarget] at hrt
      | volObj hacc => simp [accessed] at hacc
      | nullptrAccess hn => simp [NullptrRedex] at hn
      | bitField _ hbf => cases hbf
      | volBitField hba => simp [bfAccessed] at hba
      | volAgg hacc => simp [accessed] at hacc
      | volVa hva => simp [vaAccessed] at hva
      | earlyRead hl => simp [compoundLhs] at hl
      | earlyVolObj hl => simp [compoundLhs] at hl
    slice := fun hs => hex _ hs.1 }

/-- **The arithmetic node's steps**: the arithmetic of its operands'
values, or the lift of a pending store of one of them. -/
theorem red_arithRd {X : Ctx} {o : ArithOp} {kb : ArithKind} {A B : Ast.Expr} {fe : Bool} {ty : QualType}
    {M M' : Mem} {k₁ k₂ r' : RExpr} {s : Bool} {w : Nat} (hk : arithIntOf kb = some (s, w))
    (hred : Red X (.op (.arith o kb A B fe) ty [k₁, k₂]) M r' M') :
    M' = M ∧ ((∃ x f₁ y f₂ r, k₁ = .val (.int x) f₁ ∧ k₂ = .val (.int y) f₂ ∧ intArith o s w x y = some r ∧
        r' = .val (.int r) (f₁ ++ f₂)) ∨
      (∃ st e, k₁ = .pend st e ∧ r' = .pend st (.op (.arith o kb A B fe) ty [e, k₂])) ∨
      (∃ st e, k₂ = .pend st e ∧ r' = .pend st (.op (.arith o kb A B fe) ty [k₁, e]))) := by
  cases hred with
  | arith hs hnc hr => rw [hk] at hs; cases hs; exact ⟨rfl, .inl ⟨_, _, _, _, _, rfl, rfl, hr, rfl⟩⟩
  | @pendLift _ _ _ i _ _ _ _ hi =>
    match i, hi with
    | 0, hi => simp at hi; subst hi; exact ⟨rfl, .inr (.inl ⟨_, _, rfl, rfl⟩)⟩
    | 1, hi => simp at hi; subst hi; exact ⟨rfl, .inr (.inr ⟨_, _, rfl, rfl⟩)⟩
  | _ => cases kb <;> simp_all [arithIntOf, arithFltOf, cplxArithOf, vmStride, storeLhs, compoundLhs]

end

/-! ### The syntax and premises -/

/-- `f M` if the status is `out`, `M` otherwise. -/
def cnd (s : PSt) (f : Mem → Mem) (M : Mem) : Mem := if s = .out then f M else M

theorem cnd_ind {P : Mem → Prop} {s : PSt} {f : Mem → Mem} {M : Mem} (h : P M) (hf : s = .out → P (f M)) :
    P (cnd s f M) := by
  unfold cnd
  split
  · exact hf ‹_›
  · exact h

theorem cnd_out {f : Mem → Mem} {M : Mem} : cnd .out f M = f M := by simp [cnd]

theorem cnd_not {s : PSt} {f : Mem → Mem} {M : Mem} (h : s ≠ .out) : cnd s f M = M := by simp [cnd, h]

theorem cnd_comm {s : PSt} {f g : Mem → Mem} (h : ∀ M, f (g M) = g (f M)) (M : Mem) :
    f (cnd s g M) = cnd s g (f M) := by
  unfold cnd
  split
  · exact h M
  · rfl

/-- `f M` if the status is not `pre`, `M` otherwise: a read's commit, made
at its pointer increment's (or decrement's) node step. -/
def cmt (s : PSt) (f : Mem → Mem) (M : Mem) : Mem := if s = .pre then M else f M

theorem cmt_pre {f : Mem → Mem} {M : Mem} : cmt .pre f M = M := by simp [cmt]

theorem cmt_not {s : PSt} {f : Mem → Mem} {M : Mem} (h : s ≠ .pre) : cmt s f M = f M := by simp [cmt, h]

theorem cmt_comm {s : PSt} {f g : Mem → Mem} (h : ∀ M, f (g M) = g (f M)) (M : Mem) :
    f (cmt s g M) = cmt s g (f M) := by
  unfold cmt
  split
  · rfl
  · exact h M

/-- The syntax and numbers of `(x = (*I₁ op *I₂)) cmp R`: the reads
`S₁`, `S₂` (`PRd`); the arithmetic `ob` of kind `kb`, of value `v`; the
assignment to `lhs`, the cell at block `bx` written with chunk
`.int nx sx` at alignment `alx`; the comparison with `R`, of value `y`. -/
structure RAC where
  S₁ : PRd
  S₂ : PRd
  ob : ArithOp
  kb : ArithKind
  feB : Bool
  tyB : QualType
  catB : ValueCat
  locB : SrcPos
  lhs : Ast.Expr
  tyA : QualType
  catA : ValueCat
  locA : SrcPos
  o : CmpOp
  kc : CmpKind
  R : Ast.Expr
  fe' : Bool
  ty : QualType
  cat : ValueCat
  loc : SrcPos
  bx : BlockId
  nx : Nat
  sx : Bool
  alx : Nat
  v : Int
  y : Int

namespace RAC
variable (S : RAC)

/-- The arithmetic's node. -/
abbrev nB : ExprNode := .arith S.ob S.kb S.S₁.Lc S.S₂.Lc S.feB
/-- `*I₁ op *I₂`. -/
abbrev B : Ast.Expr := .mk S.nB S.tyB S.catB S.locB
/-- The assignment's node. -/
abbrev nA : ExprNode := .assign S.lhs S.B
/-- `x = (*I₁ op *I₂)`. -/
abbrev A : Ast.Expr := .mk S.nA S.tyA S.catA S.locA
/-- The comparison's node. -/
abbrev nE : ExprNode := .cmp S.o S.kc S.A S.R S.fe'
/-- `(x = (*I₁ op *I₂)) cmp R`. -/
abbrev E : Ast.Expr := .mk S.nE S.ty S.cat S.loc
/-- The assignment's pending store. -/
abbrev aP : PendStore := asgPend S.bx S.nx S.v
/-- The memory after the assignment's store. -/
abbrev mA (M : Mem) : Mem := storeMem M S.bx S.nx S.v
/-- The comparison's value. -/
abbrev z : Int := cmpRes S.o S.v S.y

/-- The blocks written by the reads. -/
abbrev W₂ (b : BlockId) : Prop := b = S.S₁.bx ∨ b = S.S₂.bx
/-- The blocks written. -/
abbrev W₃ (b : BlockId) : Prop := S.W₂ b ∨ b = S.bx
/-- The blocks of the two integer objects `*I₁`, `*I₂` load (not the
increments' reads of their own pointer slots). -/
abbrev Rd (b : BlockId) : Prop := b = S.S₁.bo ∨ b = S.S₂.bo

/-- The memory after the reads' commits of status not `pre` (`PRd.mC`). -/
def apc (m : Mem) (s₁ s₂ : PSt) : Mem := cmt s₂ S.S₂.mC (cmt s₁ S.S₁.mC m)

/-- The memory after both reads' commits. -/
abbrev mC (m : Mem) : Mem := S.S₂.mC (S.S₁.mC m)

/-- The memory after the reads' commits of status not `pre` and the stores
of status `out`. -/
def ap (m : Mem) (s₁ s₂ sa : PSt) : Mem := cnd sa S.mA (cnd s₂ S.S₂.mS (cnd s₁ S.S₁.mS (S.apc m s₁ s₂)))

end RAC

/-- **The premises of `(x = (*I₁ op *I₂)) cmp R`** (module documentation),
in the memory `m` before the stores. -/
structure RAC.OK (L : Linked) (a : Act) (m : Mem) (S : RAC) : Prop where
  r₁ : S.S₁.OK L a
  r₂ : S.S₂.OK L a
  m₁ : S.S₁.Mf m .pre
  m₂ : S.S₂.Mf m .pre
  ar : ∃ s w, arithIntOf S.kb = some (s, w) ∧ intArith S.ob s w S.S₁.c S.S₂.c = some S.v
  asg : AsgX ⟨L, a⟩ S.lhs S.bx S.nx S.sx S.alx
  cell : CellAt m S.bx S.nx S.alx
  b₁₂ : S.S₁.bx ≠ S.S₂.bx
  b₁x : S.S₁.bx ≠ S.bx
  b₂x : S.S₂.bx ≠ S.bx
  o₁₂ : S.S₁.bo ≠ S.S₂.bx
  o₂₁ : S.S₂.bo ≠ S.S₁.bx
  o₁x : S.S₁.bo ≠ S.bx
  o₂x : S.S₂.bo ≠ S.bx
  kc : cmpIsInt S.kc
  rv : pureVal ⟨L, a⟩ m S.R = some S.y
  agR : ∀ s₁ s₂ sa e₀, Sub e₀ S.R → ValsAgree ⟨L, a⟩ (S.ap m s₁ s₂ sa) m e₀
  av₁ : LoadsAvoid ⟨L, a⟩ m S.S₁.bx S.R
  av₂ : LoadsAvoid ⟨L, a⟩ m S.S₂.bx S.R
  avx : LoadsAvoid ⟨L, a⟩ m S.bx S.R

/-- **The facts of a memory** the evaluation is in, the reads' stores of
status `s₁`, `s₂`. -/
structure RAC.Mf (S : RAC) (M : Mem) (s₁ s₂ : PSt) : Prop where
  r₁ : S.S₁.Mf M s₁
  r₂ : S.S₂.Mf M s₂
  cell : CellAt M S.bx S.nx S.alx

/-- `R`'s forms avoid the written blocks. -/
abbrev RAC.Av (S : RAC) (k : RExpr) : Prop := TAvoid S.S₁.bx k ∧ TAvoid S.S₂.bx k ∧ TAvoid S.bx k

/-- **How a step moves the three stores' statuses.** -/
abbrev RAC.Adv3 (S : RAC) (s₁ s₂ sa s₁' s₂' sa' : PSt) (M M' : Mem) : Prop :=
  (Adv S.S₁.mC S.S₁.mS s₁ s₁' M M' ∧ s₂' = s₂ ∧ sa' = sa) ∨
    (s₁' = s₁ ∧ Adv S.S₂.mC S.S₂.mS s₂ s₂' M M' ∧ sa' = sa) ∨ (s₁' = s₁ ∧ s₂' = s₂ ∧ Adv id S.mA sa sa' M M')

/-! ### The forms -/

section
variable (L : Linked) (a : Act) (m : Mem) (S : RAC)

/-- The forms of `*I₁ op *I₂`. -/
inductive AR : RExpr → PSt → PSt → Prop
  | src : AR (.src S.B) .pre .pre
  | node {k₁ k₂ s₁ s₂} : RRd S.S₁ k₁ s₁ → RRd S.S₂ k₂ s₂ → AR (.op S.nB S.tyB [k₁, k₂]) s₁ s₂
  | val {fp} : TW S.W₂ S.Rd fp → AR (.val (.int S.v) fp) .out .out
  | p₁ {k s₂} : AR k .out s₂ → AR (.pend S.S₁.iP k) .inn s₂
  | p₂ {k s₁} : AR k s₁ .out → AR (.pend S.S₂.iP k) s₁ .inn

/-- The forms of `x = (*I₁ op *I₂)`. -/
inductive AS : RExpr → PSt → PSt → PSt → Prop
  | src : AS (.src S.A) .pre .pre .pre
  | node {kl kr s₁ s₂} : XK S.lhs S.bx kl → AR S kr s₁ s₂ → AS (.op S.nA S.tyA [kl, kr]) s₁ s₂ .pre
  | val {fp} : TW S.W₃ S.Rd fp → AS (.val (.int S.v) fp) .out .out .out
  | p₁ {k s₂ sa} : AS k .out s₂ sa → AS (.pend S.S₁.iP k) .inn s₂ sa
  | p₂ {k s₁ sa} : AS k s₁ .out sa → AS (.pend S.S₂.iP k) s₁ .inn sa
  | pA {k s₁ s₂} : AS k s₁ s₂ .out → AS (.pend S.aP k) s₁ s₂ .inn

/-- The forms of `(x = (*I₁ op *I₂)) cmp R`. -/
inductive CM : RExpr → PSt → PSt → PSt → Prop
  | src : CM (.src S.E) .pre .pre .pre
  | node {kA kR s₁ s₂ sa} : AS S kA s₁ s₂ sa → PE ⟨L, a⟩ m S.R kR → S.Av kR →
      CM (.op S.nE S.ty [kA, kR]) s₁ s₂ sa
  | val {fp} : CM (.val (.int S.z) fp) .out .out .out
  | p₁ {k s₂ sa} : CM k .out s₂ sa → CM (.pend S.S₁.iP k) .inn s₂ sa
  | p₂ {k s₁ sa} : CM k s₁ .out sa → CM (.pend S.S₂.iP k) s₁ .inn sa
  | pA {k s₁ s₂} : CM k s₁ s₂ .out → CM (.pend S.aP k) s₁ s₂ .inn

end

/-! ### The work left -/

/-- In `*I₁ op *I₂`. -/
def arW (S : RAC) : RExpr → Nat
  | .src _ => ew S.S₁.lv + ew S.S₂.lv + 26
  | .op _ _ [k₁, k₂] => rrW 3 S.S₁.lv k₁ + rrW 3 S.S₂.lv k₂ + 1
  | .pend _ k => arW S k + 3
  | _ => 0

/-- In `x = (*I₁ op *I₂)`. -/
def asW (S : RAC) : RExpr → Nat
  | .src _ => ew S.lhs + ew S.S₁.lv + ew S.S₂.lv + 30
  | .op _ _ [kl, kr] => W kl + arW S kr + 3
  | .pend _ k => asW S k + 2
  | _ => 0

/-- In `(x = (*I₁ op *I₂)) cmp R`. -/
def cmW (S : RAC) : RExpr → Nat
  | .src _ => ew S.lhs + ew S.S₁.lv + ew S.S₂.lv + ew S.R + 32
  | .op _ _ [kA, kR] => asW S kA + W kR + 1
  | .pend _ k => cmW S k + 1
  | _ => 0

/-! ### Facts -/

section
variable {L : Linked} {a : Act} {m : Mem} {S : RAC}

theorem RAC.Mf.out₁ {M : Mem} {s₂ : PSt} (h : S.Mf M .inn s₂) : S.Mf M .out s₂ :=
  ⟨h.r₁.out (by decide), h.r₂, h.cell⟩

theorem RAC.Mf.out₂ {M : Mem} {s₁ : PSt} (h : S.Mf M s₁ .inn) : S.Mf M s₁ .out :=
  ⟨h.r₁, h.r₂.out (by decide), h.cell⟩

variable (hS : S.OK L a m)
include hS

theorem RAC.OK.nc₁₂ {f g : Footprint} (hf : TIn S.S₁.bx S.S₁.bo f) (hg : TIn S.S₂.bx S.S₂.bo g) :
    ¬ Conflict f g := by
  refine not_conflict_tw (W := (· = S.S₁.bx)) (R := (· = S.S₁.bo)) (W' := (· = S.S₂.bx)) (R' := (· = S.S₂.bo))
    (hf.tw rfl rfl) (hg.tw rfl rfl) ?_ ?_
  · rintro b rfl; exact ⟨hS.b₁₂, fun h => hS.o₂₁ h.symm⟩
  · rintro b rfl h; exact hS.o₁₂ h.symm

theorem RAC.OK.nc₂₁ {f g : Footprint} (hf : TIn S.S₂.bx S.S₂.bo f) (hg : TIn S.S₁.bx S.S₁.bo g) :
    ¬ Conflict f g := by
  refine not_conflict_tw (W := (· = S.S₂.bx)) (R := (· = S.S₂.bo)) (W' := (· = S.S₁.bx)) (R' := (· = S.S₁.bo))
    (hf.tw rfl rfl) (hg.tw rfl rfl) ?_ ?_
  · rintro b rfl; exact ⟨fun h => hS.b₁₂ h.symm, fun h => hS.o₁₂ h.symm⟩
  · rintro b rfl h; exact hS.o₂₁ h.symm

/-- The reads' written slots are not `x`'s. -/
theorem RAC.OK.w₂x {b : BlockId} (h : S.W₂ b) : b ≠ S.bx := by
  rcases h with rfl | rfl
  · exact hS.b₁x
  · exact hS.b₂x

/-- The blocks of the two loaded integer objects are none of the three
written. -/
theorem RAC.OK.rd_w₃ {b : BlockId} (hr : S.Rd b) (hw : S.W₃ b) : False := by
  rcases hr with rfl | rfl <;> rcases hw with (h | h) | h
  · exact hS.r₁.ne h
  · exact hS.o₁₂ h
  · exact hS.o₁x h
  · exact hS.o₂₁ h
  · exact hS.r₂.ne h
  · exact hS.o₂x h

end

/-! ### `*I₁ op *I₂` -/

section
variable {L : Linked} {a : Act} {m : Mem} {S : RAC}

theorem AR.touched {k : RExpr} {s₁ s₂ : PSt} (h : AR S k s₁ s₂) : TW S.W₂ S.Rd k.touched := by
  induction h with
  | src => intro t ht; cases ht
  | node h₁ h₂ =>
    simp only [RExpr.touched, touchedList, List.append_nil]
    exact (h₁.touched.tw (.inl rfl) (.inl rfl)).append (h₂.touched.tw (.inr rfl) (.inr rfl))
  | val hf => simpa [RExpr.touched] using hf
  | p₁ _ ih => simpa [RExpr.touched] using ih
  | p₂ _ ih => simpa [RExpr.touched] using ih

theorem AR.done {k : RExpr} {s₁ s₂ : PSt} (h : AR S k s₁ s₂) (hd : k.done.isSome) :
    s₁ = .out ∧ s₂ = .out ∧ ∃ fp, k = .val (.int S.v) fp ∧ TW S.W₂ S.Rd fp := by
  cases h with
  | val hf => exact ⟨rfl, rfl, _, rfl, hf⟩
  | _ => simp [RExpr.done] at hd

theorem AR.pend_inv {st : PendStore} {e : RExpr} {s₁ s₂ : PSt} (h : AR S (.pend st e) s₁ s₂) :
    (st = S.S₁.iP ∧ s₁ = .inn ∧ AR S e .out s₂) ∨ (st = S.S₂.iP ∧ s₂ = .inn ∧ AR S e s₁ .out) := by
  cases h with
  | p₁ hk => exact .inl ⟨rfl, rfl, hk⟩
  | p₂ hk => exact .inr ⟨rfl, rfl, hk⟩

variable (hS : S.OK L a m)
include hS

theorem AR.nc {k : RExpr} {s₁ s₂ : PSt} (h : AR S k s₁ s₂) : ¬ ExprConflict k := by
  induction h with
  | src => exact not_exprConflict_src
  | node h₁ h₂ =>
    exact not_exprConflict_two h₁.nc h₂.nc
      (not_kidsConflict_pair (hS.nc₁₂ h₁.touched h₂.touched) (hS.nc₂₁ h₂.touched h₁.touched))
  | val => exact not_exprConflict_val
  | p₁ _ ih => exact not_exprConflict_pend' ih
  | p₂ _ ih => exact not_exprConflict_pend' ih

theorem AR.inert {k r₀ x k' : RExpr} {s₁ s₂ : PSt} {M : Mem} (h : AR S k s₁ s₂) (hM : S.Mf M s₁ s₂)
    (hp : Plug k r₀ x k') : Inert L a M r₀ := by
  induction h generalizing r₀ x k' with
  | src => obtain ⟨rfl, -⟩ := plug_src hp; exact inert_src (by intros; simp)
  | node h₁ h₂ =>
    rcases plug_pair hp with ⟨rfl, -⟩ | ⟨_, hp', -⟩ | ⟨_, hp', -⟩
    · refine inert_arithRd fun f₁ f₂ hd₁ hd₂ => ?_
      obtain ⟨-, fp₁, rfl, hf₁⟩ := h₁.done (by simp [hd₁])
      obtain ⟨-, fp₂, rfl, hf₂⟩ := h₂.done (by simp [hd₂])
      simp [RExpr.done] at hd₁ hd₂; subst hd₁ hd₂
      obtain ⟨s, w, hs, hr⟩ := hS.ar
      exact ⟨_, _, s, w, _, rfl, rfl, hs, hr, noConflict_pair (hS.nc₁₂ hf₁ hf₂) (hS.nc₂₁ hf₂ hf₁)⟩
    · exact h₁.inert hS.r₁ hM.r₁ hp'
    · exact h₂.inert hS.r₂ hM.r₂ hp'
  | val => obtain ⟨rfl, -⟩ := plug_val hp; exact inert_val
  | p₁ _ ih =>
    cases hp with
    | here => exact inert_ptrPend (hM.r₁.slot (by decide))
    | pend hp' => exact ih hM.out₁ hp'
  | p₂ _ ih =>
    cases hp with
    | here => exact inert_ptrPend (hM.r₂.slot (by decide))
    | pend hp' => exact ih hM.out₂ hp'

theorem AR.inertRet {k r₀ x k' : RExpr} {s₁ s₂ : PSt} {M : Mem} (h : AR S k s₁ s₂) (hM : S.Mf M s₁ s₂)
    (hp : PlugRet k r₀ x k') : Inert L a M r₀ := by
  induction h generalizing r₀ x k' with
  | src => obtain ⟨rfl, -⟩ := plugRet_src hp; exact inert_src (by intros; simp)
  | node h₁ h₂ =>
    rcases plugRet_pair hp with rfl | ⟨_, hp'⟩ | ⟨_, hp'⟩
    · refine inert_arithRd fun f₁ f₂ hd₁ hd₂ => ?_
      obtain ⟨-, fp₁, rfl, hf₁⟩ := h₁.done (by simp [hd₁])
      obtain ⟨-, fp₂, rfl, hf₂⟩ := h₂.done (by simp [hd₂])
      simp [RExpr.done] at hd₁ hd₂; subst hd₁ hd₂
      obtain ⟨s, w, hs, hr⟩ := hS.ar
      exact ⟨_, _, s, w, _, rfl, rfl, hs, hr, noConflict_pair (hS.nc₁₂ hf₁ hf₂) (hS.nc₂₁ hf₂ hf₁)⟩
    · exact h₁.inertRet hS.r₁ hM.r₁ hp'
    · exact h₂.inertRet hS.r₂ hM.r₂ hp'
  | val => obtain ⟨rfl, -⟩ := plugRet_val hp; exact inert_val
  | p₁ _ ih =>
    cases hp with
    | here => exact inert_ptrPend (hM.r₁.slot (by decide))
    | pend hp' => exact ih hM.out₁ hp'
  | p₂ _ ih =>
    cases hp with
    | here => exact inert_ptrPend (hM.r₂.slot (by decide))
    | pend hp' => exact ih hM.out₂ hp'

/-- **The steps of `*I₁ op *I₂`.** -/
theorem AR.step {k r₀ x k' : RExpr} {s₁ s₂ : PSt} {M M' : Mem} (h : AR S k s₁ s₂) (hM : S.Mf M s₁ s₂)
    (hp : Plug k r₀ x k') (hred : Red ⟨L, a⟩ r₀ M x M') :
    ∃ s₁' s₂', AR S k' s₁' s₂' ∧ S.Adv3 s₁ s₂ .pre s₁' s₂' .pre M M' ∧ arW S k' < arW S k := by
  induction h generalizing r₀ x k' M' with
  | src =>
    obtain ⟨rfl, rfl⟩ := plug_src hp
    cases hred with
    | unfold hk' =>
      simp [kidsOf] at hk'; subst hk'
      exact ⟨_, _, .node .src .src, .inl ⟨.same, rfl, rfl⟩, by simp [arW, rrW]; omega⟩
    | vmUnfold hk' => simp [vmKids] at hk'
  | @node k₁ k₂ s₁ s₂ h₁ h₂ =>
    rcases plug_pair hp with ⟨rfl, rfl⟩ | ⟨k₁', hp', rfl⟩ | ⟨k₂', hp', rfl⟩
    · obtain ⟨s, w, hs, hr⟩ := hS.ar
      obtain ⟨rfl, hv | ⟨st, e, rfl, rfl⟩ | ⟨st, e, rfl, rfl⟩⟩ := red_arithRd hs hred
      · obtain ⟨x₁, f₁, x₂, f₂, r, rfl, rfl, hr', rfl⟩ := hv
        obtain ⟨rfl, fp₁, he₁, hf₁⟩ := h₁.done (by simp [RExpr.done])
        obtain ⟨rfl, fp₂, he₂, hf₂⟩ := h₂.done (by simp [RExpr.done])
        cases he₁; cases he₂
        rw [hr] at hr'; cases hr'
        exact ⟨_, _, .val ((hf₁.tw (.inl rfl) (.inl rfl)).append (hf₂.tw (.inr rfl) (.inr rfl))),
          .inl ⟨.same, rfl, rfl⟩, by simp [arW, rrW]⟩
      · obtain ⟨rfl, rfl, he⟩ := h₁.pend_inv
        exact ⟨_, _, .p₁ (.node he h₂), .inl ⟨.same, rfl, rfl⟩, by simp [arW, rrW]; omega⟩
      · obtain ⟨rfl, rfl, he⟩ := h₂.pend_inv
        exact ⟨_, _, .p₂ (.node h₁ he), .inl ⟨.same, rfl, rfl⟩, by simp [arW, rrW]; omega⟩
    · obtain ⟨s₁', h₁', hadv, hw⟩ := h₁.step hS.r₁ 3 hM.r₁ hp' hred
      exact ⟨_, _, .node h₁' h₂, .inl ⟨hadv, rfl, rfl⟩, by simp [arW]; omega⟩
    · obtain ⟨s₂', h₂', hadv, hw⟩ := h₂.step hS.r₂ 3 hM.r₂ hp' hred
      exact ⟨_, _, .node h₁ h₂', .inr (.inl ⟨rfl, hadv, rfl⟩), by simp [arW]; omega⟩
  | val => obtain ⟨rfl, -⟩ := plug_val hp; cases hred
  | @p₁ k s₂ hk ih =>
    cases hp with
    | here =>
      obtain ⟨rfl, rfl⟩ := red_ptrPend (hM.r₁.slot (by decide)) hred
      exact ⟨_, _, hk, .inl ⟨.fire, rfl, rfl⟩, by simp [arW]⟩
    | pend hp' =>
      obtain ⟨s₁', s₂', hk', hadv, hw⟩ := ih hM.out₁ hp' hred
      refine ⟨.inn, s₂', ?_, ?_, by simp [arW]; omega⟩
      · rcases hadv with ⟨ha, -, -⟩ | ⟨rfl, -, -⟩ | ⟨rfl, -, -⟩
        · obtain ⟨rfl, -⟩ := ha.out_inv; exact .p₁ hk'
        · exact .p₁ hk'
        · exact .p₁ hk'
      · rcases hadv with ⟨ha, rfl, -⟩ | ⟨-, ha, -⟩ | ⟨-, rfl, ha⟩
        · obtain ⟨-, rfl⟩ := ha.out_inv; exact .inl ⟨.same, rfl, rfl⟩
        · exact .inr (.inl ⟨rfl, ha, rfl⟩)
        · exact .inr (.inr ⟨rfl, rfl, ha⟩)
  | @p₂ k s₁ hk ih =>
    cases hp with
    | here =>
      obtain ⟨rfl, rfl⟩ := red_ptrPend (hM.r₂.slot (by decide)) hred
      exact ⟨_, _, hk, .inr (.inl ⟨rfl, .fire, rfl⟩), by simp [arW]⟩
    | pend hp' =>
      obtain ⟨s₁', s₂', hk', hadv, hw⟩ := ih hM.out₂ hp' hred
      refine ⟨s₁', .inn, ?_, ?_, by simp [arW]; omega⟩
      · rcases hadv with ⟨-, rfl, -⟩ | ⟨-, ha, -⟩ | ⟨-, rfl, -⟩
        · exact .p₂ hk'
        · obtain ⟨rfl, -⟩ := ha.out_inv; exact .p₂ hk'
        · exact .p₂ hk'
      · rcases hadv with ⟨ha, -, -⟩ | ⟨rfl, ha, -⟩ | ⟨rfl, -, ha⟩
        · exact .inl ⟨ha, rfl, rfl⟩
        · obtain ⟨-, rfl⟩ := ha.out_inv; exact .inl ⟨.same, rfl, rfl⟩
        · exact .inr (.inr ⟨rfl, rfl, ha⟩)

/-- `*I₁ op *I₂` not done has a step. -/
theorem AR.exists {k : RExpr} {s₁ s₂ : PSt} {M : Mem} (h : AR S k s₁ s₂) (hM : S.Mf M s₁ s₂)
    (hd : k.done = none) : ∃ r₀ x k' M', Plug k r₀ x k' ∧ Red ⟨L, a⟩ r₀ M x M' ∧ r₀.isBuiltin = false := by
  cases h with
  | src => exact ⟨_, _, _, _, .here, .unfold rfl, rfl⟩
  | @node k₁ k₂ s₁ s₂ h₁ h₂ =>
    cases hd₁ : k₁.done with
    | none =>
      obtain ⟨r₀, x', k', M', hp, hred, hb⟩ := h₁.exists hS.r₁ hM.r₁ hd₁
      exact ⟨_, _, _, _, .kid (i := 0) rfl hp, hred, hb⟩
    | some _ =>
      cases hd₂ : k₂.done with
      | none =>
        obtain ⟨r₀, x', k', M', hp, hred, hb⟩ := h₂.exists hS.r₂ hM.r₂ hd₂
        exact ⟨_, _, _, _, .kid (i := 1) rfl hp, hred, hb⟩
      | some _ =>
        obtain ⟨-, fp₁, rfl, hf₁⟩ := h₁.done (by simp [hd₁])
        obtain ⟨-, fp₂, rfl, hf₂⟩ := h₂.done (by simp [hd₂])
        obtain ⟨s, w, hs, hr⟩ := hS.ar
        exact ⟨_, _, _, _, .here, .arith hs (noConflict_pair (hS.nc₁₂ hf₁ hf₂) (hS.nc₂₁ hf₂ hf₁)) hr, rfl⟩
  | val => simp [RExpr.done] at hd
  | p₁ =>
    obtain ⟨blk, hb, hok, -⟩ := hM.r₁.slot (by decide)
    exact ⟨_, _, _, _, .here, .pendFire (by simpa [ptrIncPend] using hb) hok.2.1, rfl⟩
  | p₂ =>
    obtain ⟨blk, hb, hok, -⟩ := hM.r₂.slot (by decide)
    exact ⟨_, _, _, _, .here, .pendFire (by simpa [ptrIncPend] using hb) hok.2.1, rfl⟩

end

/-! ### `x = (*I₁ op *I₂)` -/

section
variable {L : Linked} {a : Act} {m : Mem} {S : RAC}

theorem RAC.Adv3.wrap₁ {s₂ sa s₁' s₂' sa' : PSt} {M M' : Mem} (h : S.Adv3 .out s₂ sa s₁' s₂' sa' M M') :
    s₁' = .out ∧ S.Adv3 .inn s₂ sa .inn s₂' sa' M M' := by
  rcases h with ⟨ha, rfl, rfl⟩ | ⟨rfl, ha, rfl⟩ | ⟨rfl, rfl, ha⟩
  · obtain ⟨rfl, rfl⟩ := ha.out_inv; exact ⟨rfl, .inl ⟨.same, rfl, rfl⟩⟩
  · exact ⟨rfl, .inr (.inl ⟨rfl, ha, rfl⟩)⟩
  · exact ⟨rfl, .inr (.inr ⟨rfl, rfl, ha⟩)⟩

theorem RAC.Adv3.wrap₂ {s₁ sa s₁' s₂' sa' : PSt} {M M' : Mem} (h : S.Adv3 s₁ .out sa s₁' s₂' sa' M M') :
    s₂' = .out ∧ S.Adv3 s₁ .inn sa s₁' .inn sa' M M' := by
  rcases h with ⟨ha, rfl, rfl⟩ | ⟨rfl, ha, rfl⟩ | ⟨rfl, rfl, ha⟩
  · exact ⟨rfl, .inl ⟨ha, rfl, rfl⟩⟩
  · obtain ⟨rfl, rfl⟩ := ha.out_inv; exact ⟨rfl, .inl ⟨.same, rfl, rfl⟩⟩
  · exact ⟨rfl, .inr (.inr ⟨rfl, rfl, ha⟩)⟩

theorem RAC.Adv3.wrapA {s₁ s₂ s₁' s₂' sa' : PSt} {M M' : Mem} (h : S.Adv3 s₁ s₂ .out s₁' s₂' sa' M M') :
    sa' = .out ∧ S.Adv3 s₁ s₂ .inn s₁' s₂' .inn M M' := by
  rcases h with ⟨ha, rfl, rfl⟩ | ⟨rfl, ha, rfl⟩ | ⟨rfl, rfl, ha⟩
  · exact ⟨rfl, .inl ⟨ha, rfl, rfl⟩⟩
  · exact ⟨rfl, .inr (.inl ⟨rfl, ha, rfl⟩)⟩
  · obtain ⟨rfl, rfl⟩ := ha.out_inv; exact ⟨rfl, .inl ⟨.same, rfl, rfl⟩⟩

theorem AS.touched {k : RExpr} {s₁ s₂ sa : PSt} (h : AS S k s₁ s₂ sa) : TW S.W₃ S.Rd k.touched := by
  induction h with
  | src => intro t ht; cases ht
  | node hk hr =>
    simp only [RExpr.touched, touchedList, List.append_nil, hk.touched, List.nil_append]
    exact hr.touched.mono (fun _ h => .inl h) (fun _ h => h)
  | val hf => simpa [RExpr.touched] using hf
  | p₁ _ ih => simpa [RExpr.touched] using ih
  | p₂ _ ih => simpa [RExpr.touched] using ih
  | pA _ ih => simpa [RExpr.touched] using ih

theorem AS.done {k : RExpr} {s₁ s₂ sa : PSt} (h : AS S k s₁ s₂ sa) (hd : k.done.isSome) :
    s₁ = .out ∧ s₂ = .out ∧ sa = .out ∧ ∃ fp, k = .val (.int S.v) fp ∧ TW S.W₃ S.Rd fp := by
  cases h with
  | val hf => exact ⟨rfl, rfl, rfl, _, rfl, hf⟩
  | _ => simp [RExpr.done] at hd

theorem AS.pend_inv {st : PendStore} {e : RExpr} {s₁ s₂ sa : PSt} (h : AS S (.pend st e) s₁ s₂ sa) :
    (st = S.S₁.iP ∧ s₁ = .inn ∧ AS S e .out s₂ sa) ∨ (st = S.S₂.iP ∧ s₂ = .inn ∧ AS S e s₁ .out sa) ∨
      (st = S.aP ∧ sa = .inn ∧ AS S e s₁ s₂ .out) := by
  cases h with
  | p₁ hk => exact .inl ⟨rfl, rfl, hk⟩
  | p₂ hk => exact .inr (.inl ⟨rfl, rfl, hk⟩)
  | pA hk => exact .inr (.inr ⟨rfl, rfl, hk⟩)

theorem XK.nc {lhs : Ast.Expr} {b : BlockId} {k : RExpr} (h : XK lhs b k) : ¬ ExprConflict k := by
  rcases h with rfl | rfl
  · exact not_exprConflict_src
  · exact not_exprConflict_loc

variable (hS : S.OK L a m)
include hS

/-- The right operand, once done, does not write `x`'s block. -/
theorem RAC.OK.ar_done {kr : RExpr} {s₁ s₂ : PSt} (hr : AR S kr s₁ s₂) (hd : kr.done.isSome) :
    ∃ f₂, kr = .val (.int S.v) f₂ ∧ ∀ t ∈ f₂, t.write = true → t.blk ≠ S.bx := by
  obtain ⟨-, -, fp, rfl, hf⟩ := hr.done hd
  refine ⟨fp, rfl, fun t ht hw => ?_⟩
  rcases hf t ht with h | ⟨-, h⟩
  · exact hS.w₂x h
  · rw [h] at hw; cases hw

theorem AS.nc {k : RExpr} {s₁ s₂ sa : PSt} (h : AS S k s₁ s₂ sa) : ¬ ExprConflict k := by
  induction h with
  | src => exact not_exprConflict_src
  | node hk hr =>
    exact not_exprConflict_two hk.nc (hr.nc hS)
      (not_kidsConflict_pair (by rw [hk.touched]; exact not_conflict_nil_left)
        (by rw [hk.touched]; exact not_conflict_nil_right))
  | val => exact not_exprConflict_val
  | p₁ _ ih => exact not_exprConflict_pend' ih
  | p₂ _ ih => exact not_exprConflict_pend' ih
  | pA _ ih => exact not_exprConflict_pend' ih

theorem AS.inert {k r₀ x k' : RExpr} {s₁ s₂ sa : PSt} {M : Mem} (h : AS S k s₁ s₂ sa) (hM : S.Mf M s₁ s₂)
    (hp : Plug k r₀ x k') : Inert L a M r₀ := by
  induction h generalizing r₀ x k' with
  | src => obtain ⟨rfl, -⟩ := plug_src hp; exact inert_src (by intros; simp)
  | node hk hr =>
    rcases plug_pair hp with ⟨rfl, -⟩ | ⟨_, hp', -⟩ | ⟨_, hp', -⟩
    · exact hS.asg.inert_node hM.cell hk (hS.ar_done hr)
    · obtain ⟨_, he₀, -⟩ := plug_PE hp' (hS.asg.pe (M := M) hk); exact he₀.inert
    · exact hr.inert hS hM hp'
  | val => obtain ⟨rfl, -⟩ := plug_val hp; exact inert_val
  | p₁ _ ih =>
    cases hp with
    | here => exact inert_ptrPend (hM.r₁.slot (by decide))
    | pend hp' => exact ih hM.out₁ hp'
  | p₂ _ ih =>
    cases hp with
    | here => exact inert_ptrPend (hM.r₂.slot (by decide))
    | pend hp' => exact ih hM.out₂ hp'
  | pA _ ih =>
    cases hp with
    | here => exact inert_asgPend hM.cell
    | pend hp' => exact ih hM hp'

theorem AS.inertRet {k r₀ x k' : RExpr} {s₁ s₂ sa : PSt} {M : Mem} (h : AS S k s₁ s₂ sa) (hM : S.Mf M s₁ s₂)
    (hp : PlugRet k r₀ x k') : Inert L a M r₀ := by
  induction h generalizing r₀ x k' with
  | src => obtain ⟨rfl, -⟩ := plugRet_src hp; exact inert_src (by intros; simp)
  | node hk hr =>
    rcases plugRet_pair hp with rfl | ⟨_, hp'⟩ | ⟨_, hp'⟩
    · exact hS.asg.inert_node hM.cell hk (hS.ar_done hr)
    · obtain ⟨_, he₀⟩ := plugRet_PE hp' (hS.asg.pe (M := M) hk); exact he₀.inert
    · exact hr.inertRet hS hM hp'
  | val => obtain ⟨rfl, -⟩ := plugRet_val hp; exact inert_val
  | p₁ _ ih =>
    cases hp with
    | here => exact inert_ptrPend (hM.r₁.slot (by decide))
    | pend hp' => exact ih hM.out₁ hp'
  | p₂ _ ih =>
    cases hp with
    | here => exact inert_ptrPend (hM.r₂.slot (by decide))
    | pend hp' => exact ih hM.out₂ hp'
  | pA _ ih =>
    cases hp with
    | here => exact inert_asgPend hM.cell
    | pend hp' => exact ih hM hp'

/-- **The steps of `x = (*I₁ op *I₂)`.** -/
theorem AS.step {k r₀ x k' : RExpr} {s₁ s₂ sa : PSt} {M M' : Mem} (h : AS S k s₁ s₂ sa) (hM : S.Mf M s₁ s₂)
    (hp : Plug k r₀ x k') (hred : Red ⟨L, a⟩ r₀ M x M') :
    ∃ s₁' s₂' sa', AS S k' s₁' s₂' sa' ∧ S.Adv3 s₁ s₂ sa s₁' s₂' sa' M M' ∧ asW S k' < asW S k := by
  induction h generalizing r₀ x k' M' with
  | src =>
    obtain ⟨rfl, rfl⟩ := plug_src hp
    cases hred with
    | unfold hk' =>
      simp [kidsOf] at hk'; subst hk'
      exact ⟨_, _, _, .node (.inl rfl) .src, .inl ⟨.same, rfl, rfl⟩, by simp [asW, arW, W]; omega⟩
    | vmUnfold hk' => simp [vmKids] at hk'
  | @node kl kr s₁ s₂ hk hr =>
    rcases plug_pair hp with ⟨rfl, rfl⟩ | ⟨kl', hp', rfl⟩ | ⟨kr', hp', rfl⟩
    · by_cases hpd : ∃ st e, kr = .pend st e
      · obtain ⟨st, e, rfl⟩ := hpd
        obtain ⟨rfl, rfl⟩ := hS.asg.red_kpend hk hred
        rcases hr.pend_inv with ⟨rfl, rfl, he⟩ | ⟨rfl, rfl, he⟩
        · exact ⟨_, _, _, .p₁ (.node hk he), .inl ⟨.same, rfl, rfl⟩, by simp [asW, arW]; omega⟩
        · exact ⟨_, _, _, .p₂ (.node hk he), .inl ⟨.same, rfl, rfl⟩, by simp [asW, arW]; omega⟩
      · have hnp : ∀ st e, kr ≠ .pend st e := fun st e he => hpd ⟨st, e, he⟩
        obtain ⟨rfl, w, f₂, rfl⟩ := hS.asg.red_np hk hnp hred
        obtain ⟨rfl, rfl, fp, he, hf⟩ := hr.done (by simp [RExpr.done])
        simp only [RExpr.val.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        have hf' : TW S.W₃ S.Rd (f₂ ++ [asgTouch S.lhs S.bx S.nx S.sx]) :=
          (hf.mono (fun _ h => .inl h) (fun _ h => h)).append (fun t ht => by
            simp at ht; subst ht; exact .inl (.inr rfl))
        rcases hS.asg.red_node hM.cell hk hred with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨_, _, _, .val hf', .inr (.inr ⟨rfl, rfl, .made⟩), by simp [asW, arW, W]⟩
        · exact ⟨_, _, _, .pA (.val hf'), .inr (.inr ⟨rfl, rfl, .defer⟩), by simp [asW, arW, W]⟩
    · obtain ⟨e₀, he₀, back⟩ := plug_PE hp' (hS.asg.pe (M := M) hk)
      obtain ⟨rfl, hx, hw⟩ := red_PE he₀ hred
      have := plug_W hp' hw
      exact ⟨_, _, _, .node (hS.asg.xk (back hx)) hr, .inl ⟨.same, rfl, rfl⟩, by simp [asW]; omega⟩
    · obtain ⟨s₁', s₂', hr', hadv, hw⟩ := hr.step hS hM hp' hred
      exact ⟨_, _, _, .node hk hr', hadv, by simp [asW]; omega⟩
  | val => obtain ⟨rfl, -⟩ := plug_val hp; cases hred
  | @p₁ k s₂ sa hk ih =>
    cases hp with
    | here =>
      obtain ⟨rfl, rfl⟩ := red_ptrPend (hM.r₁.slot (by decide)) hred
      exact ⟨_, _, _, hk, .inl ⟨.fire, rfl, rfl⟩, by simp [asW]⟩
    | pend hp' =>
      obtain ⟨s₁', s₂', sa', hk', hadv, hw⟩ := ih hM.out₁ hp' hred
      obtain ⟨rfl, hadv'⟩ := hadv.wrap₁
      exact ⟨_, _, _, .p₁ hk', hadv', by simp [asW]; omega⟩
  | @p₂ k s₁ sa hk ih =>
    cases hp with
    | here =>
      obtain ⟨rfl, rfl⟩ := red_ptrPend (hM.r₂.slot (by decide)) hred
      exact ⟨_, _, _, hk, .inr (.inl ⟨rfl, .fire, rfl⟩), by simp [asW]⟩
    | pend hp' =>
      obtain ⟨s₁', s₂', sa', hk', hadv, hw⟩ := ih hM.out₂ hp' hred
      obtain ⟨rfl, hadv'⟩ := hadv.wrap₂
      exact ⟨_, _, _, .p₂ hk', hadv', by simp [asW]; omega⟩
  | @pA k s₁ s₂ hk ih =>
    cases hp with
    | here =>
      obtain ⟨rfl, rfl⟩ := red_asgPend hM.cell hred
      exact ⟨_, _, _, hk, .inr (.inr ⟨rfl, rfl, .fire⟩), by simp [asW]⟩
    | pend hp' =>
      obtain ⟨s₁', s₂', sa', hk', hadv, hw⟩ := ih hM hp' hred
      obtain ⟨rfl, hadv'⟩ := hadv.wrapA
      exact ⟨_, _, _, .pA hk', hadv', by simp [asW]; omega⟩

/-- `x = (*I₁ op *I₂)` not done has a step. -/
theorem AS.exists {k : RExpr} {s₁ s₂ sa : PSt} {M : Mem} (h : AS S k s₁ s₂ sa) (hM : S.Mf M s₁ s₂)
    (hd : k.done = none) : ∃ r₀ x k' M', Plug k r₀ x k' ∧ Red ⟨L, a⟩ r₀ M x M' ∧ r₀.isBuiltin = false := by
  cases h with
  | src => exact ⟨_, _, _, _, .here, .unfold rfl, rfl⟩
  | @node kl kr s₁ s₂ hk hr =>
    rcases hk with rfl | rfl
    · obtain ⟨r₀, x', r', hp, ⟨e₀, he₀⟩, hred⟩ := exists_red (hS.asg.pe (M := M) (.inl rfl)) rfl
      exact ⟨_, _, _, _, .kid (i := 0) rfl hp, hred, he₀.not_builtin⟩
    · cases hdr : kr.done with
      | none =>
        obtain ⟨r₀, x', k', M', hp, hred, hb⟩ := hr.exists hS hM hdr
        exact ⟨_, _, _, _, .kid (i := 1) rfl hp, hred, hb⟩
      | some _ =>
        obtain ⟨f₂, rfl, hf⟩ := hS.ar_done hr (by simp [hdr])
        obtain ⟨r', m', hred⟩ := hS.asg.red_exists (rhs := S.B) (ty := S.tyA) hM.cell hf
        exact ⟨_, _, _, _, .here, hred, rfl⟩
  | val => simp [RExpr.done] at hd
  | p₁ =>
    obtain ⟨blk, hb, hok, -⟩ := hM.r₁.slot (by decide)
    exact ⟨_, _, _, _, .here, .pendFire (by simpa [ptrIncPend] using hb) hok.2.1, rfl⟩
  | p₂ =>
    obtain ⟨blk, hb, hok, -⟩ := hM.r₂.slot (by decide)
    exact ⟨_, _, _, _, .here, .pendFire (by simpa [ptrIncPend] using hb) hok.2.1, rfl⟩
  | pA =>
    obtain ⟨blk, hb, hok⟩ := hM.cell
    exact ⟨_, _, _, _, .here, .pendFire (by simpa [asgPend] using hb) hok.2.1, rfl⟩

end

/-! ### `(x = (*I₁ op *I₂)) cmp R` -/

section
variable {L : Linked} {a : Act} {m : Mem} {S : RAC}

theorem CM.done {k : RExpr} {s₁ s₂ sa : PSt} (h : CM L a m S k s₁ s₂ sa) (hd : k.done.isSome) :
    s₁ = .out ∧ s₂ = .out ∧ sa = .out ∧ ∃ fp, k = .val (.int S.z) fp := by
  cases h with
  | val => exact ⟨rfl, rfl, rfl, _, rfl⟩
  | _ => simp [RExpr.done] at hd

/-- The written blocks avoided by `R`'s reads. -/
theorem RAC.Av.not_w₃ {k : RExpr} (h : S.Av k) {t : Touch} (ht : t ∈ k.touched) : ¬ S.W₃ t.blk := by
  rintro ((e | e) | e)
  · exact h.1 t ht e
  · exact h.2.1 t ht e
  · exact h.2.2 t ht e

theorem not_conflict_w₃ {f g : Footprint} (hf : TW S.W₃ S.Rd f) (hg : Reads g) (hav : ∀ t ∈ g, ¬ S.W₃ t.blk) :
    ¬ Conflict f g ∧ ¬ Conflict g f := by
  constructor
  · rintro ⟨x, hx, y, hy, hs, hw⟩
    simp only [hg y hy, Bool.false_eq_true, or_false] at hw
    rcases hf x hx with h | ⟨-, h⟩
    · exact hav y hy (hs.2.2.1 ▸ h)
    · rw [h] at hw; cases hw
  · rintro ⟨y, hy, x, hx, hs, hw⟩
    simp only [hg y hy, Bool.false_eq_true, false_or] at hw
    rcases hf x hx with h | ⟨-, h⟩
    · exact hav y hy (hs.2.2.1 ▸ h)
    · rw [h] at hw; cases hw

theorem TAvoid.src' {bx : BlockId} {e : Ast.Expr} : TAvoid bx (.src e) := fun t ht => by cases ht

variable (hS : S.OK L a m)
include hS

theorem RAC.OK.r_done {kR : RExpr} (hR : PE ⟨L, a⟩ m S.R kR) {fp : Footprint} (hd : kR.done = some fp) :
    kR = .val (.int S.y) fp ∧ Reads fp := by
  obtain ⟨v, f, hv, hf, rfl⟩ := hR.done_val (by simp [hd]) (by simp [hS.rv])
  rw [hS.rv] at hv; cases hv
  simp [RExpr.done] at hd; subst hd; exact ⟨rfl, hf⟩

theorem CM.nc {k : RExpr} {s₁ s₂ sa : PSt} (h : CM L a m S k s₁ s₂ sa) : ¬ ExprConflict k := by
  induction h with
  | src => exact not_exprConflict_src
  | node hA hR hav =>
    obtain ⟨h₁, h₂⟩ := not_conflict_w₃ hA.touched hR.reads (fun t ht => hav.not_w₃ ht)
    exact not_exprConflict_two (hA.nc hS) hR.not_exprConflict (not_kidsConflict_pair h₁ h₂)
  | val => exact not_exprConflict_val
  | p₁ _ ih => exact not_exprConflict_pend' ih
  | p₂ _ ih => exact not_exprConflict_pend' ih
  | pA _ ih => exact not_exprConflict_pend' ih

theorem CM.inert {k r₀ x k' : RExpr} {s₁ s₂ sa : PSt} {M : Mem} (h : CM L a m S k s₁ s₂ sa) (hM : S.Mf M s₁ s₂)
    (hag : ∀ e₀, Sub e₀ S.R → ValsAgree ⟨L, a⟩ M m e₀) (hp : Plug k r₀ x k') : Inert L a M r₀ := by
  induction h generalizing r₀ x k' with
  | src => obtain ⟨rfl, -⟩ := plug_src hp; exact inert_src (by intros; simp)
  | @node kA kR s₁ s₂ sa hA hR hav =>
    rcases plug_pair hp with ⟨rfl, -⟩ | ⟨_, hp', -⟩ | ⟨_, hp', -⟩
    · refine inert_cmpV hS.kc fun f₁ f₂ hd₁ hd₂ => ?_
      obtain ⟨-, -, -, fp, rfl, hf⟩ := hA.done (by simp [hd₁])
      simp [RExpr.done] at hd₁; subst hd₁
      obtain ⟨rfl, hf₂⟩ := hS.r_done hR hd₂
      obtain ⟨h₁, h₂⟩ := not_conflict_w₃ hf hf₂ (fun t ht => hav.not_w₃ (by simpa [RExpr.touched] using ht))
      exact ⟨_, _, rfl, rfl, noConflict_pair h₁ h₂⟩
    · exact hA.inert hS hM hp'
    · obtain ⟨_, he₀, -⟩ := plug_PE hp' (hR.agree hag); exact he₀.inert
  | val => obtain ⟨rfl, -⟩ := plug_val hp; exact inert_val
  | p₁ _ ih =>
    cases hp with
    | here => exact inert_ptrPend (hM.r₁.slot (by decide))
    | pend hp' => exact ih hM.out₁ hp'
  | p₂ _ ih =>
    cases hp with
    | here => exact inert_ptrPend (hM.r₂.slot (by decide))
    | pend hp' => exact ih hM.out₂ hp'
  | pA _ ih =>
    cases hp with
    | here => exact inert_asgPend hM.cell
    | pend hp' => exact ih hM hp'

theorem CM.inertRet {k r₀ x k' : RExpr} {s₁ s₂ sa : PSt} {M : Mem} (h : CM L a m S k s₁ s₂ sa)
    (hM : S.Mf M s₁ s₂) (hag : ∀ e₀, Sub e₀ S.R → ValsAgree ⟨L, a⟩ M m e₀) (hp : PlugRet k r₀ x k') :
    Inert L a M r₀ := by
  induction h generalizing r₀ x k' with
  | src => obtain ⟨rfl, -⟩ := plugRet_src hp; exact inert_src (by intros; simp)
  | @node kA kR s₁ s₂ sa hA hR hav =>
    rcases plugRet_pair hp with rfl | ⟨_, hp'⟩ | ⟨_, hp'⟩
    · refine inert_cmpV hS.kc fun f₁ f₂ hd₁ hd₂ => ?_
      obtain ⟨-, -, -, fp, rfl, hf⟩ := hA.done (by simp [hd₁])
      simp [RExpr.done] at hd₁; subst hd₁
      obtain ⟨rfl, hf₂⟩ := hS.r_done hR hd₂
      obtain ⟨h₁, h₂⟩ := not_conflict_w₃ hf hf₂ (fun t ht => hav.not_w₃ (by simpa [RExpr.touched] using ht))
      exact ⟨_, _, rfl, rfl, noConflict_pair h₁ h₂⟩
    · exact hA.inertRet hS hM hp'
    · obtain ⟨_, he₀⟩ := plugRet_PE hp' (hR.agree hag); exact he₀.inert
  | val => obtain ⟨rfl, -⟩ := plugRet_val hp; exact inert_val
  | p₁ _ ih =>
    cases hp with
    | here => exact inert_ptrPend (hM.r₁.slot (by decide))
    | pend hp' => exact ih hM.out₁ hp'
  | p₂ _ ih =>
    cases hp with
    | here => exact inert_ptrPend (hM.r₂.slot (by decide))
    | pend hp' => exact ih hM.out₂ hp'
  | pA _ ih =>
    cases hp with
    | here => exact inert_asgPend hM.cell
    | pend hp' => exact ih hM hp'

/-- **The steps of `(x = (*I₁ op *I₂)) cmp R`.** -/
theorem CM.step {k r₀ x k' : RExpr} {s₁ s₂ sa : PSt} {M M' : Mem} (h : CM L a m S k s₁ s₂ sa)
    (hM : S.Mf M s₁ s₂) (hag : ∀ e₀, Sub e₀ S.R → ValsAgree ⟨L, a⟩ M m e₀) (hp : Plug k r₀ x k')
    (hred : Red ⟨L, a⟩ r₀ M x M') :
    ∃ s₁' s₂' sa', CM L a m S k' s₁' s₂' sa' ∧ S.Adv3 s₁ s₂ sa s₁' s₂' sa' M M' ∧ cmW S k' < cmW S k := by
  induction h generalizing r₀ x k' M' with
  | src =>
    obtain ⟨rfl, rfl⟩ := plug_src hp
    cases hred with
    | unfold hk' =>
      simp [kidsOf] at hk'; subst hk'
      exact ⟨_, _, _, .node .src (.src (.inl (by simp [hS.rv]))) ⟨TAvoid.src', TAvoid.src', TAvoid.src'⟩,
        .inl ⟨.same, rfl, rfl⟩, by simp [cmW, asW, W]; omega⟩
    | vmUnfold hk' => simp [vmKids] at hk'
  | @node kA kR s₁ s₂ sa hA hR hav =>
    rcases plug_pair hp with ⟨rfl, rfl⟩ | ⟨kA', hp', rfl⟩ | ⟨kR', hp', rfl⟩
    · cases hdA : kA.done with
      | none =>
        obtain ⟨st, e, rfl, rfl, rfl⟩ := red_cmpNode hS.kc hdA (fun _ _ he => by subst he; exact hR.not_pend) hred
        rcases hA.pend_inv with ⟨rfl, rfl, he⟩ | ⟨rfl, rfl, he⟩ | ⟨rfl, rfl, he⟩
        · exact ⟨_, _, _, .p₁ (.node he hR hav), .inl ⟨.same, rfl, rfl⟩, by simp [cmW, asW]; omega⟩
        · exact ⟨_, _, _, .p₂ (.node he hR hav), .inl ⟨.same, rfl, rfl⟩, by simp [cmW, asW]; omega⟩
        · exact ⟨_, _, _, .pA (.node he hR hav), .inl ⟨.same, rfl, rfl⟩, by simp [cmW, asW]; omega⟩
      | some _ =>
        obtain ⟨rfl, rfl, rfl, fp, rfl, -⟩ := hA.done (by simp [hdA])
        obtain ⟨rfl, y, fR, rfl, rfl⟩ := red_cmpV hS.kc (fun _ _ he => by subst he; exact hR.not_pend) hred
        obtain ⟨he, -⟩ := hS.r_done hR rfl
        cases he
        exact ⟨_, _, _, .val, .inl ⟨.same, rfl, rfl⟩, by simp [cmW, asW]⟩
    · obtain ⟨s₁', s₂', sa', hA', hadv, hw⟩ := hA.step hS hM hp' hred
      exact ⟨_, _, _, .node hA' hR hav, hadv, by simp [cmW]; omega⟩
    · obtain ⟨rfl, hR', h₁, hw⟩ := hR.step_agree hag hS.av₁ hav.1 hp' hred
      obtain ⟨-, -, h₂, -⟩ := hR.step_agree hag hS.av₂ hav.2.1 hp' hred
      obtain ⟨-, -, h₃, -⟩ := hR.step_agree hag hS.avx hav.2.2 hp' hred
      exact ⟨_, _, _, .node hA hR' ⟨h₁, h₂, h₃⟩, .inl ⟨.same, rfl, rfl⟩, by simp [cmW]; omega⟩
  | val => obtain ⟨rfl, -⟩ := plug_val hp; cases hred
  | @p₁ k s₂ sa hk ih =>
    cases hp with
    | here =>
      obtain ⟨rfl, rfl⟩ := red_ptrPend (hM.r₁.slot (by decide)) hred
      exact ⟨_, _, _, hk, .inl ⟨.fire, rfl, rfl⟩, by simp [cmW]⟩
    | pend hp' =>
      obtain ⟨s₁', s₂', sa', hk', hadv, hw⟩ := ih hM.out₁ hp' hred
      obtain ⟨rfl, hadv'⟩ := hadv.wrap₁
      exact ⟨_, _, _, .p₁ hk', hadv', by simp [cmW]; omega⟩
  | @p₂ k s₁ sa hk ih =>
    cases hp with
    | here =>
      obtain ⟨rfl, rfl⟩ := red_ptrPend (hM.r₂.slot (by decide)) hred
      exact ⟨_, _, _, hk, .inr (.inl ⟨rfl, .fire, rfl⟩), by simp [cmW]⟩
    | pend hp' =>
      obtain ⟨s₁', s₂', sa', hk', hadv, hw⟩ := ih hM.out₂ hp' hred
      obtain ⟨rfl, hadv'⟩ := hadv.wrap₂
      exact ⟨_, _, _, .p₂ hk', hadv', by simp [cmW]; omega⟩
  | @pA k s₁ s₂ hk ih =>
    cases hp with
    | here =>
      obtain ⟨rfl, rfl⟩ := red_asgPend hM.cell hred
      exact ⟨_, _, _, hk, .inr (.inr ⟨rfl, rfl, .fire⟩), by simp [cmW]⟩
    | pend hp' =>
      obtain ⟨s₁', s₂', sa', hk', hadv, hw⟩ := ih hM hp' hred
      obtain ⟨rfl, hadv'⟩ := hadv.wrapA
      exact ⟨_, _, _, .pA hk', hadv', by simp [cmW]; omega⟩

/-- `(x = (*I₁ op *I₂)) cmp R` not done has a step. -/
theorem CM.exists {k : RExpr} {s₁ s₂ sa : PSt} {M : Mem} (h : CM L a m S k s₁ s₂ sa) (hM : S.Mf M s₁ s₂)
    (hag : ∀ e₀, Sub e₀ S.R → ValsAgree ⟨L, a⟩ M m e₀) (hd : k.done = none) : ∃ r₀ x k' M', Plug k r₀ x k' ∧ Red ⟨L, a⟩ r₀ M x M' ∧ r₀.isBuiltin = false := by
  cases h with
  | src => exact ⟨_, _, _, _, .here, .unfold rfl, rfl⟩
  | @node kA kR s₁ s₂ sa hA hR hav =>
    cases hdA : kA.done with
    | none =>
      obtain ⟨r₀, x', k', M', hp, hred, hb⟩ := hA.exists hS hM hdA
      exact ⟨_, _, _, _, .kid (i := 0) rfl hp, hred, hb⟩
    | some _ =>
      obtain ⟨-, -, -, fp, rfl, hf⟩ := hA.done (by simp [hdA])
      cases hdR : kR.done with
      | none =>
        obtain ⟨r₀, x', r', hp, ⟨e₀, he₀⟩, hred⟩ := exists_red (hR.agree hag) hdR
        exact ⟨_, _, _, _, .kid (i := 1) rfl hp, hred, he₀.not_builtin⟩
      | some f =>
        obtain ⟨rfl, hf₂⟩ := hS.r_done hR hdR
        obtain ⟨h₁, h₂⟩ := not_conflict_w₃ hf hf₂ (fun t ht => hav.not_w₃ (by simpa [RExpr.touched] using ht))
        exact ⟨_, _, _, _, .here, .cmpInt hS.kc (noConflict_pair h₁ h₂), rfl⟩
  | val => simp [RExpr.done] at hd
  | p₁ =>
    obtain ⟨blk, hb, hok, -⟩ := hM.r₁.slot (by decide)
    exact ⟨_, _, _, _, .here, .pendFire (by simpa [ptrIncPend] using hb) hok.2.1, rfl⟩
  | p₂ =>
    obtain ⟨blk, hb, hok, -⟩ := hM.r₂.slot (by decide)
    exact ⟨_, _, _, _, .here, .pendFire (by simpa [ptrIncPend] using hb) hok.2.1, rfl⟩
  | pA =>
    obtain ⟨blk, hb, hok⟩ := hM.cell
    exact ⟨_, _, _, _, .here, .pendFire (by simpa [asgPend] using hb) hok.2.1, rfl⟩

end

/-! ### The memory and the forms of the whole -/

theorem next_commitAdd (M : Mem) (q : Ptr) (k : Int) : (M.commitAdd q k).next = M.next := by
  rw [commitAdd_eta]

/-- Memories of the same blocks and counter are kept. -/
theorem kept_of_blocks {K : BlockId → Prop} {M M' : Mem} (hb : M'.blocks = M.blocks) (hn : M'.next = M.next) :
    Kept K M M' :=
  ⟨fun b blk' h => .inr ⟨blk', by rw [← hb]; exact h, rfl, fun _ => rfl⟩, fun b blk h => ⟨blk, by rw [hb]; exact h⟩,
    by rw [hn]; exact Nat.le_refl _⟩

section
variable {L : Linked} {a : Act} {m : Mem} {S : RAC}

theorem RAC.ap_ind {P : Mem → Prop} {s₁ s₂ sa : PSt} (h₀ : P (S.apc m s₁ s₂))
    (h₁ : s₁ = .out → ∀ M, P M → P (S.S₁.mS M))
    (h₂ : s₂ = .out → ∀ M, P M → P (S.S₂.mS M)) (h₃ : sa = .out → ∀ M, P M → P (S.mA M)) :
    P (S.ap m s₁ s₂ sa) := by
  have p₁ : P (cnd s₁ S.S₁.mS (S.apc m s₁ s₂)) := cnd_ind h₀ fun e => h₁ e _ h₀
  have p₂ : P (cnd s₂ S.S₂.mS (cnd s₁ S.S₁.mS (S.apc m s₁ s₂))) := cnd_ind p₁ fun e => h₂ e _ p₁
  exact cnd_ind p₂ fun e => h₃ e _ p₂

theorem RAC.apc_blocks {s₁ s₂ : PSt} : (S.apc m s₁ s₂).blocks = m.blocks := by
  unfold RAC.apc cmt
  split <;> split <;> simp only [PRd.mC, blocks_commitAdd]

theorem RAC.mA_eq (M : Mem) : S.mA M = setMem M S.bx 0 ((bytesOfInt S.nx S.v).map VerifiedCC.C.AByte.int) :=
  storeMem_eq_setMem _ _ _ _

theorem RAC.ap_pre : S.ap m .pre .pre .pre = m := by simp [RAC.ap, RAC.apc, cnd, cmt]

/-- A block none of the three stores writes is the same in every memory
some of them make. This gives `RAC.OK.agR` for a direct read of a
variable there (`va_rdVar`); a read through a pointer needs agreement of
the pointer's value too (`*p₁` changes with `p₁`'s store). -/
theorem RAC.ap_blocks_ne {b : BlockId} (h₁ : b ≠ S.S₁.bx) (h₂ : b ≠ S.S₂.bx) (hx : b ≠ S.bx) {s₁ s₂ sa : PSt} :
    (S.ap m s₁ s₂ sa).blocks b = m.blocks b :=
  RAC.ap_ind (P := fun M => M.blocks b = m.blocks b) (by rw [RAC.apc_blocks])
    (fun _ M h => (setMem_blocks_ne h₁).trans h) (fun _ M h => (setMem_blocks_ne h₂).trans h)
    (fun _ M h => by rw [RAC.mA_eq]; exact (setMem_blocks_ne hx).trans h)

/-- A read's facts survive a store to a block other than its loaded
object's, and other than its pointer slot's while its status is not
`out`. -/
theorem PRd.Mf.setMem {R₀ : PRd} {s : PSt} {M : Mem} (h : R₀.Mf M s) {b off : Nat} {bs : List AByte}
    (hbo : R₀.bo ≠ b) (hbx : s ≠ .out → R₀.bx ≠ b) : R₀.Mf (setMem M b off bs) s where
  cell := by rw [cellValAt_setMem_ne hbo]; exact h.cell
  slot := fun e => slotAt_setMem (h.slot e)
  pc := fun e => by
    rw [ptrCellAt_setMem_ne (hbx (by rw [e]; decide))]; exact h.pc e
  src := fun e => (h.src e).setMem hbo _ _
  loc := fun e => (h.loc e).setMem _ _ _

/-- A read's facts survive the other read's commit, made or not. -/
theorem PRd.Mf.cmt_other {R₀ R₁ : PRd} {s : PSt} {M : Mem} (h : R₀.Mf M s) (h₁ : R₁.Src M) (s' : PSt) :
    R₀.Mf (cmt s' R₁.mC M) s := by
  unfold cmt; split
  · exact h
  · rcases h₁.mC_cases with e | ⟨-, e⟩ <;> rw [e]
    · exact h
    · exact h.commit_true _

/-- A read's facts after its own commit, made at its node's step. -/
theorem PRd.Mf.cmt_self {R₀ : PRd} {M : Mem} (h : R₀.Mf M .pre) (s : PSt) : R₀.Mf (cmt s R₀.mC M) s := by
  unfold cmt; split
  · subst ‹s = .pre›; exact h
  · exact h.commit ‹_›

/-- **A read's commit**, its pointer facts holding, is a commit to the
second block or nothing (`PRd.Src.mC_cases`). -/
theorem PRd.Src.mC_eq {R₀ : PRd} {M : Mem} (h : R₀.Src M) :
    R₀.mC M = if 0 < R₀.k then M.commit R₀.q true else M := by
  split
  · rename_i hk; simp [PRd.mC, Mem.commitAdd, show R₀.k ≠ 0 by omega, hk]
  · rcases h.mC_cases with e | ⟨hk, -⟩
    · exact e
    · contradiction

/-- **The two reads' commits commute** in a memory both reads' pointer
facts hold in (`PRd.Src.mC_eq`, from `PRd.Src.mC_cases`; two commits to
the second block commute, `commit_true_comm`). -/
theorem PRd.mC_comm {R₁ R₂ : PRd} {M : Mem} (h₁ : R₁.Src M) (h₂ : R₂.Src M) :
    R₁.mC (R₂.mC M) = R₂.mC (R₁.mC M) := by
  have h₁' : R₁.Src (R₂.mC M) := h₁.commitAdd_true (by rcases h₂.mC_cases with e | ⟨-, e⟩ <;> simp [e])
  have h₂' : R₂.Src (R₁.mC M) := h₂.commitAdd_true (by rcases h₁.mC_cases with e | ⟨-, e⟩ <;> simp [e])
  rw [h₁'.mC_eq, h₂'.mC_eq, h₁.mC_eq, h₂.mC_eq]
  split <;> split <;> simp only [commit_true_comm]

/-- A read's commit and a store are made in either order. -/
theorem PRd.mC_setMem (R₀ : PRd) (M : Mem) (b : BlockId) (off : Nat) (bs : List AByte) :
    R₀.mC (setMem M b off bs) = setMem (R₀.mC M) b off bs := commitAdd_setMem _ _ _ _ _

variable (hS : S.OK L a m)
include hS

/-- **The facts of the memory of a form.** -/
theorem RAC.OK.mf {s₁ s₂ sa : PSt} : S.Mf (S.ap m s₁ s₂ sa) s₁ s₂ := by
  have hY₂ : S.S₂.Mf (cmt s₁ S.S₁.mC m) .pre := hS.m₂.cmt_other (hS.m₁.src rfl) s₁
  have hY₁ : S.S₁.Mf (cmt s₁ S.S₁.mC m) s₁ := hS.m₁.cmt_self s₁
  have hb₁ : S.S₁.Mf (S.apc m s₁ s₂) s₁ := hY₁.cmt_other (hY₂.src rfl) s₂
  have hb₂ : S.S₂.Mf (S.apc m s₁ s₂) s₂ := hY₂.cmt_self s₂
  refine ⟨?_, ?_, ?_⟩
  · refine RAC.ap_ind (P := fun M => S.S₁.Mf M s₁) hb₁ ?_ ?_ ?_
    · intro e M hM; subst e; exact PRd.Mf.setMem hM hS.r₁.ne (fun h => absurd rfl h)
    · intro _ M hM; exact PRd.Mf.setMem hM hS.o₁₂ (fun _ => hS.b₁₂)
    · intro _ M hM; rw [RAC.mA_eq]; exact PRd.Mf.setMem hM hS.o₁x (fun _ => hS.b₁x)
  · refine RAC.ap_ind (P := fun M => S.S₂.Mf M s₂) hb₂ ?_ ?_ ?_
    · intro _ M hM; exact PRd.Mf.setMem hM hS.o₂₁ (fun _ h => hS.b₁₂ h.symm)
    · intro e M hM; subst e; exact PRd.Mf.setMem hM hS.r₂.ne (fun h => absurd rfl h)
    · intro _ M hM; rw [RAC.mA_eq]; exact PRd.Mf.setMem hM hS.o₂x (fun _ => hS.b₂x)
  · have hc : CellAt (S.apc m s₁ s₂) S.bx S.nx S.alx := by
      unfold RAC.apc cmt
      split <;> split <;> (try simp only [PRd.mC, cellAt_commitAdd]) <;> exact hS.cell
    exact RAC.ap_ind (P := fun M => CellAt M S.bx S.nx S.alx) hc (fun _ _ h => cellAt_setMem h)
      (fun _ _ h => cellAt_setMem h) (fun _ _ h => cellAt_storeMem h)

theorem RAC.OK.c₁₂ (M : Mem) : S.S₁.mS (S.S₂.mS M) = S.S₂.mS (S.S₁.mS M) := setMem_comm hS.b₁₂.symm

theorem RAC.OK.c₁x (M : Mem) : S.S₁.mS (S.mA M) = S.mA (S.S₁.mS M) := by
  rw [RAC.mA_eq, RAC.mA_eq]; exact setMem_comm hS.b₁x.symm

theorem RAC.OK.c₂x (M : Mem) : S.S₂.mS (S.mA M) = S.mA (S.S₂.mS M) := by
  rw [RAC.mA_eq, RAC.mA_eq]; exact setMem_comm hS.b₂x.symm

omit hS in
/-- A read's commit and the stores of status `out` are made in either order. -/
theorem RAC.mC_stores (R₀ : PRd) (s₁ s₂ sa : PSt) (M : Mem) :
    R₀.mC (cnd sa S.mA (cnd s₂ S.S₂.mS (cnd s₁ S.S₁.mS M))) =
      cnd sa S.mA (cnd s₂ S.S₂.mS (cnd s₁ S.S₁.mS (R₀.mC M))) := by
  rw [cnd_comm (f := R₀.mC) (g := S.mA) (fun M => by rw [RAC.mA_eq, RAC.mA_eq]; exact R₀.mC_setMem _ _ _ _),
    cnd_comm (f := R₀.mC) (g := S.S₂.mS) (fun M => R₀.mC_setMem _ _ _ _),
    cnd_comm (f := R₀.mC) (g := S.S₁.mS) (fun M => R₀.mC_setMem _ _ _ _)]

/-- **A step's memory is the form's after it.** -/
theorem RAC.OK.ap_adv {s₁ s₂ sa s₁' s₂' sa' : PSt} {M' : Mem}
    (h : S.Adv3 s₁ s₂ sa s₁' s₂' sa' (S.ap m s₁ s₂ sa) M') : M' = S.ap m s₁' s₂' sa' := by
  have hc : ∀ s₂, S.S₁.mC (cmt s₂ S.S₂.mC m) = cmt s₂ S.S₂.mC (S.S₁.mC m) := by
    intro s₂; unfold cmt; split
    · rfl
    · exact PRd.mC_comm (hS.m₁.src rfl) (hS.m₂.src rfl)
  rcases h with ⟨ha, rfl, rfl⟩ | ⟨rfl, ha, rfl⟩ | ⟨rfl, rfl, ha⟩
  · cases ha with
    | same => rfl
    | defer =>
      simp only [RAC.ap, RAC.apc, cmt_pre, cmt_not (show PSt.inn ≠ .pre by decide)]
      rw [RAC.mC_stores, hc]
      simp only [cnd_not (show PSt.pre ≠ .out by decide), cnd_not (show PSt.inn ≠ .out by decide)]
    | made =>
      simp only [RAC.ap, RAC.apc, cmt_pre, cmt_not (show PSt.out ≠ .pre by decide)]
      rw [RAC.mC_stores, hc]
      simp only [cnd_out, cnd_not (show PSt.pre ≠ .out by decide)]
      rw [cnd_comm (f := S.S₁.mS) (g := S.mA) hS.c₁x, cnd_comm (f := S.S₁.mS) (g := S.S₂.mS) hS.c₁₂]
    | fire =>
      simp only [RAC.ap, RAC.apc, cmt_not (show PSt.inn ≠ .pre by decide),
        cmt_not (show PSt.out ≠ .pre by decide), cnd_out, cnd_not (show PSt.inn ≠ .out by decide)]
      rw [cnd_comm (f := S.S₁.mS) (g := S.mA) hS.c₁x, cnd_comm (f := S.S₁.mS) (g := S.S₂.mS) hS.c₁₂]
  · cases ha with
    | same => rfl
    | defer =>
      simp only [RAC.ap, RAC.apc, cmt_pre, cmt_not (show PSt.inn ≠ .pre by decide)]
      rw [RAC.mC_stores]
      simp only [cnd_not (show PSt.pre ≠ .out by decide), cnd_not (show PSt.inn ≠ .out by decide)]
    | made =>
      simp only [RAC.ap, RAC.apc, cmt_pre, cmt_not (show PSt.out ≠ .pre by decide)]
      rw [RAC.mC_stores]
      simp only [cnd_out, cnd_not (show PSt.pre ≠ .out by decide)]
      rw [cnd_comm (f := S.S₂.mS) (g := S.mA) hS.c₂x]
    | fire =>
      simp only [RAC.ap, RAC.apc, cmt_not (show PSt.inn ≠ .pre by decide),
        cmt_not (show PSt.out ≠ .pre by decide), cnd_out, cnd_not (show PSt.inn ≠ .out by decide)]
      rw [cnd_comm (f := S.S₂.mS) (g := S.mA) hS.c₂x]
  · cases ha with
    | same => rfl
    | defer => simp [RAC.ap, cnd]
    | made => simp [RAC.ap, cnd]
    | fire => simp [RAC.ap, cnd]

/-- The forms with their memories. -/
abbrev RAC.F (L : Linked) (a : Act) (m : Mem) (S : RAC) (r : RExpr) (M : Mem) : Prop :=
  ∃ s₁ s₂ sa, CM L a m S r s₁ s₂ sa ∧ M = S.ap m s₁ s₂ sa

/-- **The forms of `(x = (*I₁ op *I₂)) cmp R`.** -/
theorem RAC.OK.forms : Forms L a (RAC.F L a m S) (cmW S) where
  nc := fun ⟨_, _, _, h, _⟩ _ => h.nc hS
  inert := by
    rintro r M ⟨s₁, s₂, sa, h, rfl⟩ - r₀ x r' hp
    exact h.inert hS hS.mf (hS.agR s₁ s₂ sa) hp
  inertRet := by
    rintro r M ⟨s₁, s₂, sa, h, rfl⟩ - r₀ x r' hp
    exact h.inertRet hS hS.mf (hS.agR s₁ s₂ sa) hp
  step := by
    rintro r M ⟨s₁, s₂, sa, h, rfl⟩ - r₀ x r' M' hp hred
    obtain ⟨s₁', s₂', sa', h', hadv, hw⟩ := h.step hS hS.mf (hS.agR s₁ s₂ sa) hp hred
    exact ⟨⟨_, _, _, h', hS.ap_adv hadv⟩, hw⟩
  ex := by
    rintro r M ⟨s₁, s₂, sa, h, rfl⟩ hd
    exact h.exists hS hS.mf (hS.agR s₁ s₂ sa) hd

omit hS in
theorem RAC.OK.kept {K : BlockId → Prop} (hK₁ : ¬ K S.S₁.bx) (hK₂ : ¬ K S.S₂.bx) (hKx : ¬ K S.bx)
    {s₁ s₂ sa : PSt} : Kept K m (S.ap m s₁ s₂ sa) :=
  RAC.ap_ind (P := Kept K m) (kept_of_blocks RAC.apc_blocks (by
      unfold RAC.apc cmt; split <;> split <;> simp only [PRd.mC, next_commitAdd]))
    (fun _ _ h => h.trans (Kept.setMem hK₁ _ _))
    (fun _ _ h => h.trans (Kept.setMem hK₂ _ _)) (fun _ _ h => h.trans (Kept.storeMem hKx _ _))

end

/-! ### Reach rules -/

section
variable {L : Linked} {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop} {log : List Event}
  {a : Act} {m : Mem} {S : RAC}

/-- **`(x = (*I₁ op *I₂)) cmp R` evaluates silently** to `cmpRes o v y`,
the comparison of the arithmetic's value `v` with `R`'s, the three stores
made, into blocks not protected. `v` is the assignment's value as the tree
has no conversion above the arithmetic; it is `x`'s new value when the
store does not narrow it (`wrapInt sx nx v = v`). -/
theorem reach_rdAsgCmp (hIK : IKeep I K) (hS : S.OK L a m) {ec : ExprCont} {k : Cont} {stk : List Frame}
    (hc : NotAsm ec) (hK₁ : ¬ K S.S₁.bx) (hK₂ : ¬ K S.S₂.bx) (hKx : ¬ K S.bx)
    (hI : I (.expr (.src S.E) ec k a stk m, log))
    (hk : ∀ fp, I (.expr (.val (.int S.z) fp) ec k a stk (S.ap m .out .out .out), log) →
      Reach (openLTS L E) I W Q (.expr (.val (.int S.z) fp) ec k a stk (S.ap m .out .out .out), log)) :
    Reach (openLTS L E) I W Q (.expr (.src S.E) ec k a stk m, log) :=
  reach_forms hIK hS.forms hc ⟨_, _, _, .src, RAC.ap_pre.symm⟩
    (fun _ _ ⟨_, _, _, _, hM⟩ => by rw [hM]; exact RAC.OK.kept hK₁ hK₂ hKx) hI
    (fun r M ⟨s₁, s₂, sa, h, hM⟩ hd hI' => by
      obtain ⟨rfl, rfl, rfl, fp, rfl⟩ := h.done hd
      subst hM
      exact hk fp hI')

/-- **`if ((x = (*I₁ op *I₂)) cmp R) t else e`**, the stores into blocks
not protected. -/
theorem reach_iteRdAsgCmp (hIK : IKeep I K) (hS : S.OK L a m) {t e : Stmt} {k : Cont} {stk : List Frame}
    (hK₁ : ¬ K S.S₁.bx) (hK₂ : ¬ K S.S₂.bx) (hKx : ¬ K S.bx) (hI : I (.stmt (.ite S.E t e) k a stk m, log))
    (hk : I (.stmt (if S.z ≠ 0 then t else e) k a stk (S.ap m .out .out .out), log) →
      Reach (openLTS L E) I W Q (.stmt (if S.z ≠ 0 then t else e) k a stk (S.ap m .out .out .out), log)) :
    Reach (openLTS L E) I W Q (.stmt (.ite S.E t e) k a stk m, log) :=
  Only.reachSame hIK ⟨.iteS, by intro l s hs; cases hs <;> simp_all⟩ rfl rfl hI fun hI₀ =>
    reach_rdAsgCmp hIK hS notAsm_ite hK₁ hK₂ hKx hI₀ fun _ hI₁ => Only.reachSame hIK only_iteV rfl rfl hI₁ hk

end

/-! ### Over the frame -/

theorem lookL_updL_ne {σ : List Slot} {x y : String} {v : SV} {s : Slot} (hxy : y ≠ x) (h : lookL σ y = some s) :
    lookL (updL σ x v) y = some s := by
  unfold lookL updL at *
  induction σ with
  | nil => cases h
  | cons u σ ih =>
    by_cases hu : u.x = y
    · simp only [List.find?_cons, hu, beq_self_eq_true, Option.some.injEq] at h
      subst h
      simp [hu, hxy]
    · have hb : (u.x == y) = false := by simpa using hu
      simp only [List.find?_cons, hb] at h
      by_cases hx : u.x = x <;> simp [hx, hu, ih h, Ne.symm hxy]

theorem look_upd_ne {S : List Scope} {x y : String} {v : SV} {s : Slot} (hxy : y ≠ x) (h : look S y = some s) :
    look (upd S x v) y = some s := by
  unfold look at *; rw [flat_upd]; exact lookL_updL_ne hxy h

section
variable {L : Linked} {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop} {log : List Event}
  {heap : Bool} {m₀ : Mem} {A : Act} {Sc : List Scope} {M : Mem} {k : Cont} {stk : List Frame}

/-- **The variable of a read `*p++`, `p` a pointer slot.** -/
theorem FrB.prdVar (hF : FrB heap L m₀ A Sc M) {x : String} {s : Slot} (hl : look Sc x = some s) {t : QualType}
    (hlo : LayOK L A t .ptr) (hvt : t.quals.volatile = false) (l : SrcPos) :
    ∃ rr t' l', Ast.Expr.mk (.var (.local x)) t .lvalue l = .mk (.var rr) t' .lvalue l' ∧
      VerifiedCC.Logic.refBlock ⟨L, A⟩ rr = some s.b ∧ declVol ⟨L, A⟩ rr = false ∧ t'.quals.volatile = false ∧
      accessOf L.target (L.enums A.unit) t' = some (.ptr, 8) := by
  obtain ⟨hs, rfl⟩ := lookL_mem hl
  have hok := hF.base.slots s (by simpa [flat] using hs)
  exact ⟨.local s.x, t, l, rfl, hok.loc, hok.vol, hvt, hlo.2⟩

/-- A pointer slot's facts before `*p++`: the slot's cell, a `SlotAt` cell, holds the pointer `q`. -/
theorem FrB.prdMf (hF : FrB heap L m₀ A Sc M) {x : String} {s : Slot} (hl : look Sc x = some s) (hlay : s.lay = .ptr)
    {R₀ : PRd} (hb : R₀.bx = s.b) (hal : R₀.al = 8) (hv : s.v = .ptr R₀.q)
    (hc : cellValAt M R₀.bo R₀.off R₀.n R₀.sg R₀.alR = some R₀.c) (hp : R₀.Src M) :
    R₀.Mf M .pre := by
  obtain ⟨hs, rfl⟩ := lookL_mem hl
  have hva := (hF.base.slots s (by simpa [flat] using hs)).val
  rw [hlay, hv] at hva
  exact ⟨hc, fun _ => by rw [hb, hal]; exact hva.2, fun _ => by rw [hb, hal]; exact hva.1, fun _ => hp,
    fun h => absurd rfl h⟩

/-- **The frame after an arithmetic's commit**, made at both ends. -/
theorem FrB.commitAdd (hF : FrB heap L m₀ A Sc M) (q : Ptr) (k : Int) :
    FrB heap L (m₀.commitAdd q k) A Sc (M.commitAdd q k) := by
  unfold Mem.commitAdd; split
  · exact hF
  · exact hF.commit _ _

/-- A choice made stays made through an arithmetic's commit. -/
theorem ambChoice_commitAdd_some {M : Mem} {q : Ptr} {k : Int} {i : Nat} {v : Bool} (h : M.ambChoice i = some v) :
    (M.commitAdd q k).ambChoice i = some v := by
  unfold Mem.commitAdd; split
  · exact h
  · cases q with
    | amb b₁ b₂ j s =>
      simp only [Mem.commit, Mem.choiceOf]
      by_cases hj : M.ambChoice (M.ambRep j) = none
      · have hi : i ≠ M.ambRep j := fun he => by rw [he, hj] at h; cases h
        simp [hj, hi, h]
      · simp only [hj, ↓reduceIte]; exact h
    | _ => exact h

theorem choiceOf_commitAdd_of_ne_none {M : Mem} {q : Ptr} {k : Int} {i : Nat} (h : M.choiceOf i ≠ none) :
    (M.commitAdd q k).choiceOf i = M.choiceOf i := by
  unfold Mem.commitAdd; split
  · rfl
  · exact choiceOf_commit_of_ne_none h

/-- Two arithmetic's commits change only choices. -/
theorem commitAdd₂_eta (M : Mem) (p q : Ptr) (k l : Int) :
    (M.commitAdd p k).commitAdd q l = { M with ambChoice := ((M.commitAdd p k).commitAdd q l).ambChoice } := by
  have e₁ := commitAdd_eta M p k
  have e₂ := commitAdd_eta (M.commitAdd p k) q l
  rw [e₂]
  congr 1 <;> rw [e₁]

/-- A read of a block pointer commits nothing. -/
theorem PRd.mC_blk {R₀ : PRd} {b o : Nat} {sb : PtrSub} (h : R₀.q = .blk b o sb) (M : Mem) : R₀.mC M = M := by
  show M.commitAdd R₀.q R₀.k = M
  rw [h]; unfold Mem.commitAdd; split <;> rfl

/-- Reads of block pointers commit nothing. -/
theorem RAC.mC_blk {S : RAC} {b₁ o₁ b₂ o₂ : Nat} {t₁ t₂ : PtrSub} (h₁ : S.S₁.q = .blk b₁ o₁ t₁)
    (h₂ : S.S₂.q = .blk b₂ o₂ t₂) (M : Mem) : S.mC M = M := by
  show S.S₂.mC (S.S₁.mC M) = M
  rw [PRd.mC_blk h₁, PRd.mC_blk h₂]

/-- Reads of increments commit to the second block. -/
theorem RAC.mC_up {S : RAC} (h₁ : 0 < S.S₁.k) (h₂ : 0 < S.S₂.k) (M : Mem) :
    S.mC M = (M.commit S.S₁.q true).commit S.S₂.q true := by
  simp [RAC.mC, PRd.mC, Mem.commitAdd, show S.S₁.k ≠ 0 by omega, show S.S₂.k ≠ 0 by omega, h₁, h₂]

/-- **Both reads' commits keep a real memory of the run** (`HInv`): each
commits its class to the second block or nothing (`PRd.Src.mC_cases`).
The premise (`h₁`, `h₂`): for every ambiguous operand, committed already
or not, its exact source pointer is some cell's of `E`. -/
theorem RAC.hInv {S : RAC} {m₀ M : Mem} {E : List HCell} (hI : HInv m₀ E M)
    (h₁ : ∀ b₁ b₂ j s, S.S₁.q = .amb b₁ b₂ j s → ∃ c ∈ E, c.q = S.S₁.q)
    (h₂ : ∀ b₁ b₂ j s, S.S₂.q = .amb b₁ b₂ j s → ∃ c ∈ E, c.q = S.S₂.q) (hp₁ : S.S₁.Src M) (hp₂ : S.S₂.Src M) :
    HInv m₀ E (S.mC M) := by
  have hc : ∀ {M' : Mem} {p : Ptr}, HInv m₀ E M' → (∀ b₁ b₂ j s, p = .amb b₁ b₂ j s → ∃ c ∈ E, c.q = p) →
      HInv m₀ E (M'.commit p true) := by
    intro M' p hI' hp
    cases hq : p with
    | amb b₁ b₂ j s =>
      obtain ⟨c, hcE, hcq⟩ := hp _ _ _ _ hq
      rw [← hq, ← hcq]; exact hI'.commit hcE
    | _ => exact hI'
  have hI₁ : HInv m₀ E (S.S₁.mC M) := by
    rcases hp₁.mC_cases with e | ⟨-, e⟩ <;> rw [e]
    · exact hI
    · exact hc hI h₁
  have hp₂' : S.S₂.Src (S.S₁.mC M) := hp₂.commitAdd_true (by rcases hp₁.mC_cases with e | ⟨-, e⟩ <;> simp [e])
  show HInv m₀ E (S.S₂.mC (S.S₁.mC M))
  rcases hp₂'.mC_cases with e | ⟨-, e⟩ <;> rw [e]
  · exact hI₁
  · exact hc hI₁ h₂

/-- **`if ((x = (*p₁++ op *p₂++)) cmp R) tS else eS`**, `p₁`, `p₂` pointer
slots, `x` an integer slot (naugraph.c:269/280's `if ((x = ((*set1++) &
(*set2++))) != 0)`): the branch the comparison picks, the frame holding
after the three stores. The two objects read are in blocks other than the
three slots' (`ho₁₂`, `ho₂₁`, `ho₁x`, `ho₂x`). The reads' facts are the
caller's (`PRd.OK`, the cells read `hc₁`, `hc₂`, the pointers' facts
`hp₁`, `hp₂`: each a literal, or an ambiguity, `PRd.Src`); `R`'s,
`RAC.OK`'s, its values agreeing in each memory some of the reads' commits
and the three stores make (`hag`).

The tree has no conversion above the reads, the arithmetic or the
assignment, so the value compared is the arithmetic's `v`; `hwx` makes it
the value `x`'s store keeps (no narrowing). Trees needing an integer
promotion of the reads, an assignment conversion or a conversion of the
comparison's left operand are not covered.

The rule holds under either frame mode (`FrB heap`). Of the blocks read it
asks the cells read (`hc₁`, `hc₂`) and the pointers' facts (`hp₁`, `hp₂`) in
the current memory, and their disjointness from the three slots written
(`ho₁₂`, `ho₂₁`, `ho₁x`, `ho₂x`); no ownership and no bound against the
entry memory's `next`. Two ways to meet those premises for `refine`'s
`workset` (`set1`'s block):
- reused, from an earlier call (DYNALLOC1's reuse case): a heap block below
  the entry memory's `next`, so `b₁ < m₀.next` and `HeapBlock M b₁` both
  hold. Its clearing and the bits set in it before the test (lines 255-257)
  are kept by `FrB.setMem_heap` or `FrB.setMemS_lt`, each with
  `StoreOK.ints` (it is shared, so `FrB.setMem_lt`, for private blocks, does
  not apply); either updates the baseline `m₀` with the memory.
- allocated in this call (line 198, DYNALLOC1's growth case): a block of the
  environment's heap at or past the entry `next`, which only the heap frame
  (`heap = true`, `KeepsH`) admits. Its earlier stores are kept by
  `FrB.setMem_heap` with `StoreOK.ints` (the baseline's write is a no-op
  there, the block being absent from it).
Each increment's arithmetic commits its pointer's class, if an
ambiguity's with no choice, to the second block (`PRd.mC`, `Red.ptrIncDec`'s
`Mem.commitAdd`): the frame after is over the memory and the entry memory
with both commits (`RAC.mC`, `FrB.commitAdd`). The continuation gets:
- `KeptOut [s₁.b, s₂.b, sx.b] (S.mC M) M'`: every block below `M.next` but
  the three slots', `workset` and the graph among them, is as it was, and
  so is every field of the committed memory but its blocks, `next` and
  `clock` (the ambiguity state, the external-call record), so facts about
  the words at the pointers' new offsets carry over to the loop's next test;
- the commits as one change of choices `f` at both ends, keeping every
  choice made (for `HInv`, `RAC.hInv`);
- each pointer's class with no choice in `M` committed to the second block
  in `M'`. -/
theorem reach_vcg_iteRdAsgCmp (hIK : IKeep I K) (hF : FrB heap L m₀ A Sc M) {S : RAC}
    {x₁ x₂ x : String} {s₁ s₂ sx : Slot} (hl₁ : look Sc x₁ = some s₁) (hl₂ : look Sc x₂ = some s₂)
    (hlx : look Sc x = some sx) (h₁₂ : x₁ ≠ x₂) (h₁x : x₁ ≠ x) (h₂x : x₂ ≠ x)
    (hlay₁ : s₁.lay = .ptr) (hlay₂ : s₂.lay = .ptr) {n : Nat} {sg : Bool} {al : Nat}
    (hlayx : sx.lay = .int n sg al) {tx : QualType} {lx : SrcPos} (hlox : LayOK L A tx (.int n sg al))
    (hlhs : S.lhs = .mk (.var (.local x)) tx .lvalue lx) (hbx : S.bx = sx.b) (hnx : S.nx = n) (hsx : S.sx = sg)
    (halx : S.alx = al)
    (hr₁ : S.S₁.OK L A) (hr₂ : S.S₂.OK L A) (hb₁ : S.S₁.bx = s₁.b) (hb₂ : S.S₂.bx = s₂.b)
    (hal₁ : S.S₁.al = 8) (hal₂ : S.S₂.al = 8) (hv₁ : s₁.v = .ptr S.S₁.q) (hv₂ : s₂.v = .ptr S.S₂.q)
    (hc₁ : cellValAt M S.S₁.bo S.S₁.off S.S₁.n S.S₁.sg S.S₁.alR = some S.S₁.c)
    (hc₂ : cellValAt M S.S₂.bo S.S₂.off S.S₂.n S.S₂.sg S.S₂.alR = some S.S₂.c)
    (hp₁ : S.S₁.Src M) (hp₂ : S.S₂.Src M)
    (ho₁₂ : S.S₁.bo ≠ s₂.b) (ho₂₁ : S.S₂.bo ≠ s₁.b) (ho₁x : S.S₁.bo ≠ sx.b) (ho₂x : S.S₂.bo ≠ sx.b)
    (har : ∃ s w, arithIntOf S.kb = some (s, w) ∧ intArith S.ob s w S.S₁.c S.S₂.c = some S.v)
    (hwx : wrapInt sg n S.v = S.v)
    (hkc : cmpIsInt S.kc) (hR : pureVal ⟨L, A⟩ M S.R = some S.y)
    (hag : ∀ t₁ t₂ ta e₀, Sub e₀ S.R → ValsAgree ⟨L, A⟩ (S.ap M t₁ t₂ ta) M e₀)
    (hav₁ : LoadsAvoid ⟨L, A⟩ M S.S₁.bx S.R) (hav₂ : LoadsAvoid ⟨L, A⟩ M S.S₂.bx S.R)
    (havx : LoadsAvoid ⟨L, A⟩ M S.bx S.R) (hK : ∀ b, K b → b < m₀.next) {tS eS : Stmt}
    (hI : I (.stmt (.ite S.E tS eS) k A stk M, log))
    (h : ∀ M', FrB heap L (S.mC m₀) A (upd (upd (upd Sc x₁ (.ptr S.S₁.q')) x₂ (.ptr S.S₂.q')) x (.int S.v)) M' →
      KeptOut [s₁.b, s₂.b, sx.b] (S.mC M) M' →
      (∃ f, S.mC M = { M with ambChoice := f } ∧ S.mC m₀ = { m₀ with ambChoice := f } ∧
        ∀ i v, M.ambChoice i = some v → f i = some v) →
      (∀ b₁ b₂ j s, (S.S₁.q = .amb b₁ b₂ j s ∨ S.S₂.q = .amb b₁ b₂ j s) → M.choiceOf j = none →
        M'.choiceOf j = some true) →
      I (.stmt (if S.z ≠ 0 then tS else eS) k A stk M', log) →
      Reach (openLTS L E) I W Q (.stmt (if S.z ≠ 0 then tS else eS) k A stk M', log)) :
    Reach (openLTS L E) I W Q (.stmt (.ite S.E tS eS) k A stk M, log) := by
  have hS : S.OK L A M := {
    r₁ := hr₁, r₂ := hr₂
    m₁ := hF.prdMf hl₁ hlay₁ hb₁ hal₁ hv₁ hc₁ hp₁
    m₂ := hF.prdMf hl₂ hlay₂ hb₂ hal₂ hv₂ hc₂ hp₂
    ar := har
    asg := by
      obtain ⟨hs, rfl⟩ := lookL_mem hlx
      have hok := hF.base.slots sx (by simpa [flat] using hs)
      rw [hlhs, hbx, hnx, hsx, halx]
      exact ⟨_, _, _, rfl, hok.loc, hlox.1, hok.vol, hlox.2⟩
    cell := by
      obtain ⟨hs, -⟩ := lookL_mem hlx
      have hva := (hF.base.slots sx (by simpa [flat] using hs)).val
      rw [hlayx] at hva
      rw [hbx, hnx, halx]; exact hva.cellAt
    b₁₂ := by rw [hb₁, hb₂]; exact (hF.b_ne hl₁ hl₂ h₁₂).symm
    b₁x := by rw [hb₁, hbx]; exact (hF.b_ne hl₁ hlx h₁x).symm
    b₂x := by rw [hb₂, hbx]; exact (hF.b_ne hl₂ hlx h₂x).symm
    o₁₂ := by rw [hb₂]; exact ho₁₂
    o₂₁ := by rw [hb₁]; exact ho₂₁
    o₁x := by rw [hbx]; exact ho₁x
    o₂x := by rw [hbx]; exact ho₂x
    kc := hkc, rv := hR, agR := hag, av₁ := hav₁, av₂ := hav₂, avx := havx }
  have hF₀ : FrB heap L (S.mC m₀) A Sc (S.mC M) := (hF.commitAdd S.S₁.q S.S₁.k).commitAdd S.S₂.q S.S₂.k
  have hq₁ : ∃ o, S.S₁.q' = .blk S.S₁.bo o .whole := by
    obtain ⟨_, _, -, -, -, -, -, -, -, -, -, e, -⟩ := hp₁; exact ⟨_, e⟩
  have hq₂ : ∃ o, S.S₂.q' = .blk S.S₂.bo o .whole := by
    obtain ⟨_, _, -, -, -, -, -, -, -, -, -, e, -⟩ := hp₂; exact ⟨_, e⟩
  have f₁ := hF₀.storePtr hl₁ hlay₁ S.S₁.q' (by obtain ⟨_, e⟩ := hq₁; rw [e]; amb_none)
  have f₂ := f₁.storePtr (look_upd_ne (Ne.symm h₁₂) hl₂) hlay₂ S.S₂.q' (by obtain ⟨_, e⟩ := hq₂; rw [e]; amb_none)
  have f₃ := f₂.store (look_upd_ne (Ne.symm h₂x) (look_upd_ne (Ne.symm h₁x) hlx)) hlayx S.v
  have e : S.ap M .out .out .out = VerifiedCC.Logic.storeMem (storePtrMem (storePtrMem (S.mC M) s₁.b 0 S.S₁.q')
      s₂.b 0 S.S₂.q') sx.b n S.v := by
    simp only [RAC.ap, RAC.apc, cnd_out, cmt_not (show PSt.out ≠ .pre by decide), RAC.mA, PRd.mS, hb₁, hb₂, hbx, hnx]
  rw [hwx] at f₃
  have ko : KeptOut [s₁.b, s₂.b, sx.b] (S.mC M) (S.ap M .out .out .out) := by
    rw [e]
    exact ((keptOut_setMem _ s₁.b 0 _).trans (keptOut_setMem _ s₂.b 0 _) (by simp)).trans
      (keptOut_storeMem _ sx.b n S.v) (by simp)
  have hf : ∃ f, S.mC M = { M with ambChoice := f } ∧ S.mC m₀ = { m₀ with ambChoice := f } ∧
      ∀ i v, M.ambChoice i = some v → f i = some v := by
    refine ⟨(S.mC M).ambChoice, commitAdd₂_eta _ _ _ _ _, ?_, fun i v hv =>
      ambChoice_commitAdd_some (ambChoice_commitAdd_some hv)⟩
    show (m₀.commitAdd S.S₁.q S.S₁.k).commitAdd S.S₂.q S.S₂.k = _
    rw [commitAdd₂_eta m₀]
    exact congrArg (fun f => { m₀ with ambChoice := f }) hF₀.choice.1.symm
  have hch : ∀ b₁ b₂ j s, (S.S₁.q = .amb b₁ b₂ j s ∨ S.S₂.q = .amb b₁ b₂ j s) → M.choiceOf j = none →
      (S.ap M .out .out .out).choiceOf j = some true := by
    intro b₁ b₂ j s hq hj
    rw [e]
    simp only [VerifiedCC.Logic.storeMem_eq_setMem, setMem_choiceOf]
    show (S.S₂.mC (S.S₁.mC M)).choiceOf j = some true
    have hp₂' : S.S₂.Src (S.S₁.mC M) := hp₂.commitAdd_true (by rcases hp₁.mC_cases with e | ⟨-, e⟩ <;> simp [e])
    have last : (S.S₁.mC M).choiceOf j = none → S.S₂.q = .amb b₁ b₂ j s →
        (S.S₂.mC (S.S₁.mC M)).choiceOf j = some true := by
      intro hj' hq₂
      obtain ⟨-, -, hk, -⟩ := hp₂'.amb_none hq₂ hj'
      have : S.S₂.mC (S.S₁.mC M) = (S.S₁.mC M).commit S.S₂.q true := by
        simp [PRd.mC, Mem.commitAdd, show S.S₂.k ≠ 0 by omega, hk]
      rw [this, hq₂]; exact choiceOf_commit_none hj'
    have keep : (S.S₁.mC M).choiceOf j = some true → (S.S₂.mC (S.S₁.mC M)).choiceOf j = some true := fun h' => by
      rw [choiceOf_commitAdd_of_ne_none (by rw [h']; simp)]; exact h'
    rcases hq with hq₁' | hq₂'
    · obtain ⟨-, -, hk, -⟩ := hp₁.amb_none hq₁' hj
      apply keep
      have : S.S₁.mC M = M.commit S.S₁.q true := by
        simp [PRd.mC, Mem.commitAdd, show S.S₁.k ≠ 0 by omega, hk]
      rw [this, hq₁']; exact choiceOf_commit_none hj
    · rcases hp₁.mC_cases with e₁ | ⟨-, e₁⟩
      · exact last (by rw [e₁]; exact hj) hq₂'
      · rcases choiceOf_commit_true (m := M) S.S₁.q j with e₂ | e₂
        · exact last (by rw [e₁, e₂]; exact hj) hq₂'
        · exact keep (by rw [e₁, e₂])
  exact reach_iteRdAsgCmp hIK hS (hb₁ ▸ hF.notK hK hl₁) (hb₂ ▸ hF.notK hK hl₂) (hbx ▸ hF.notK hK hlx) hI
    (h _ (e ▸ f₃) ko hf hch)

end

end VerifiedCC.Logic.VCG
