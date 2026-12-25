/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Backend.X64.Select

/-!
# The tiler is correct, over any sound rules

docs/design/SSA.md 6.3. The tiler (`Backend/X64/Select.lean`) runs the
code of the rule it picks, on the operands it tiled the holes into; so
its correctness follows from the rules' own proofs, for any list `opt`
of optional rules (each carries its proofs), with no proof per tile:

* `selExpr_shape`: whether or not the expression evaluates, the tile's
  result is an immediate, a temporary's register or one of its scratch
  registers, and the scratch index only grows; so the holes' operands
  are of the tiler's shape (`Rules.Shaped`), which the rules' register
  discipline (`Rule.ScratchSsa`) is stated for;
* `exprTile`: where the flat semantics evaluates the expression, the
  tile runs without touching memory to registers holding its value,
  writing no register but its own scratch registers (`TileOK`), from
  the holes' tiles (by induction on the expression's size, `ExprSound`
  of the rule, and `ScratchSsa`'s writes for the frame);
* `selInstr_flat`: for an instruction other than a call, where the flat
  semantics runs it by `FAct.instr` (never a volatile access, `FAct.vinstr`'s), its tile runs to the same memory with the
  registers holding the new temporaries (`InstrSound`, and
  `ScratchSsa`'s writes: only scratch registers and the destination).

Owner: lane D.
-/

namespace VerifiedCC.Backend.X64.Select

open VerifiedCC.IR VerifiedCC.Sem VerifiedCC.Bridge VerifiedCC.Backend.X64.Mx Rules

/-! ### Shape -/

theorem HoleShaped.mono {k k' : Nat} {b : Bound} {o : Oper} (h : HoleShaped k b o) (hk : k ≤ k') :
    HoleShaped k' b o := by
  cases b with
  | expr t e r =>
    cases r
    · obtain ⟨x, rfl, hx⟩ := holeShaped_expr.1 h; exact holeShaped_expr.2 ⟨x, rfl, hx.mono hk⟩
    · obtain ⟨x, rfl, hx⟩ := holeShaped_reg.1 h; exact holeShaped_reg.2 ⟨x, rfl, hx.mono hk⟩
  | addr p =>
    obtain ⟨ad, rfl, hx⟩ := holeShaped_addr.1 h
    refine holeShaped_addr.2 ⟨ad, rfl, ?_⟩
    unfold AddrShaped at hx ⊢
    split
    · simpa using hx
    · simpa using hx
    · rename_i h1 h2
      split at hx
      · exact absurd rfl (h1 _)
      · exact absurd rfl (h2 _)
      · obtain ⟨r, rfl, hr⟩ := hx; exact ⟨r, rfl, hr.mono hk⟩
  | temp => cases o <;> exact h
  | const => cases o <;> exact h

/-- What the tiler's shape needs of a tile: its result and index. -/
def TileShape (x : Tile) (k : Nat) : Prop := ResOK x.2.2 x.2.1 ∧ k ≤ x.2.2

theorem toReg_shape {x : Tile} {k : Nat} (h : TileShape x k) :
    ResOK (toReg x).2.2 (.reg (toReg x).2.1) ∧ k ≤ (toReg x).2.2 := by
  obtain ⟨is, o, k'⟩ := x
  obtain ⟨ho, hk⟩ := h
  cases o with
  | reg r => exact ⟨ho, hk⟩
  | imm v => exact ⟨.inr ⟨k', by simp [toReg], rfl⟩, by simp [toReg] at hk ⊢; omega⟩
  | mem => exact ho.elim

/-- A hole's tile is of the tiler's shape. -/
theorem tileHole_shape (T : ETiler) (b : Bound)
    (hT : ∀ t (e : Expr t) k, sizeOf e ≤ b.size → TileShape (T t e k) k) (k : Nat) :
    HoleShaped (tileHole T b k).2.2 b (tileHole T b k).2.1 ∧ k ≤ (tileHole T b k).2.2 := by
  cases b with
  | expr t e r =>
    cases r
    · obtain ⟨h1, h2⟩ := hT t e k (Nat.le_refl _)
      exact ⟨holeShaped_expr.2 ⟨_, rfl, h1⟩, h2⟩
    · obtain ⟨h1, h2⟩ := toReg_shape (hT t e k (Nat.le_refl _))
      exact ⟨holeShaped_reg.2 ⟨_, rfl, h1⟩, h2⟩
  | addr p =>
    cases p with
    | sym g => exact ⟨holeShaped_addr.2 ⟨_, rfl, rfl⟩, Nat.le_refl _⟩
    | slot s => exact ⟨holeShaped_addr.2 ⟨_, rfl, rfl⟩, Nat.le_refl _⟩
    | _ =>
      obtain ⟨h1, h2⟩ := toReg_shape (hT _ _ k (Nat.le_refl _))
      exact ⟨holeShaped_addr.2 ⟨_, rfl, _, rfl, h1⟩, h2⟩
  | temp t x => exact ⟨holeShaped_temp.2 rfl, Nat.le_refl _⟩
  | const w s v => exact ⟨holeShaped_const.2 rfl, Nat.le_refl _⟩

theorem forall2_mono_shaped {k k' : Nat} (hk : k ≤ k') :
    ∀ {l : List Bound} {os : Operands}, Forall2 (HoleShaped k) l os → Forall2 (HoleShaped k') l os
  | [], [], _ => trivial
  | _ :: _, _ :: _, ⟨h, hs⟩ => ⟨HoleShaped.mono h hk, forall2_mono_shaped hk hs⟩

/-- The holes' tiles are of the tiler's shape. -/
theorem tileHoles_shape (T : ETiler) :
    ∀ (l : List Bound), (∀ b ∈ l, ∀ t (e : Expr t) k, sizeOf e ≤ b.size → TileShape (T t e k) k) → ∀ k,
      Forall2 (HoleShaped (tileHoles T l k).2.2) l (tileHoles T l k).2.1 ∧ k ≤ (tileHoles T l k).2.2
  | [], _, k => ⟨trivial, Nat.le_refl _⟩
  | b :: l, hT, k => by
    have h₁ := tileHole_shape T b (hT b (List.mem_cons_self ..)) k
    have h₂ := tileHoles_shape T l (fun b' hb' => hT b' (List.mem_cons_of_mem _ hb')) (tileHole T b k).2.2
    simp only [tileHoles, tileHolesR] at h₂ ⊢
    exact ⟨⟨HoleShaped.mono h₁.1 h₂.2, h₂.1⟩, Nat.le_trans h₁.2 h₂.2⟩

theorem shaped_resOK {k : Nat} {l : List Bound} {os : Operands} (hs : Forall2 (HoleShaped k) l os) {r : VReg}
    (hr : Oper.opnd (.reg r) ∈ os) : ResOK k (.reg r) := by
  induction l generalizing os with
  | nil => cases os <;> simp_all [Forall2]
  | cons b l ih =>
    cases os with
    | nil => simp at hr
    | cons o os =>
      obtain ⟨h1, h2⟩ := hs
      rcases List.mem_cons.1 hr with rfl | hr
      · cases b with
        | expr t e r' =>
          cases r'
          · obtain ⟨x, hx, h⟩ := holeShaped_expr.1 h1; cases hx; exact h
          · obtain ⟨x, hx, h⟩ := holeShaped_reg.1 h1; cases hx; exact h
        | addr => obtain ⟨_, hx, _⟩ := holeShaped_addr.1 h1; cases hx
        | temp t x => cases holeShaped_temp.1 h1; exact .inl ⟨_, x, rfl⟩
        | const => cases holeShaped_const.1 h1
      · exact ih h2 hr

/-- An expression rule's result, for operands of the tiler's shape. -/
theorem outOK_resOK {k k' : Nat} {l : List Bound} {os : Operands} {is : List Mx.Instr} {out : Out}
    (hs : Forall2 (HoleShaped k) l os) (hk : k ≤ k') (h : OutOK k k' os .none is out) : ResOK k' out.toOpnd := by
  cases out with
  | opnd o =>
    cases o with
    | imm => trivial
    | reg r =>
      rcases h with h | ⟨⟨j, _, hj, rfl⟩, _⟩
      · exact (shaped_resOK hs h).mono hk
      · exact .inr ⟨j, hj, rfl⟩
    | mem => exact h.elim
  | dest r => exact absurd h.1 (by simp)
  | none => trivial

theorem matchTop_matchE {p : Pat} {t : Sty} {e : Expr t} {m : Match} (h : p.matchTop e = some m) :
    p.matchE e = some m := by
  unfold Pat.matchTop at h; split at h
  · cases h
  · exact h

/-- Whether or not the expression evaluates, its tile is of the tiler's shape. -/
theorem selExpr_shape (opt : List Rule) : ∀ (n : Nat) {t : Sty} (e : Expr t), sizeOf e < n → ∀ k,
    TileShape (selExpr opt e k) k
  | 0, _, _, h, _ => absurd h (Nat.not_lt_zero _)
  | n + 1, t, e, hn, k => by
    obtain ⟨s, hsig⟩ := sigOf_expr_table e
    rw [selExpr_eq (hs := hsig)]
    let p := pick opt e s hsig
    have hholes := tileHoles_shape (ET opt) p.m.holes (fun b hb t' e' k' he' =>
      selExpr_shape opt n e' (by have := Pick.hole_lt p hb he'; omega) k') k
    obtain ⟨⟨ih, os, k₁⟩, hh⟩ : ∃ x, tileHoles (ET opt) p.m.holes k = x := ⟨_, rfl⟩
    rw [hh] at hholes
    obtain ⟨hs, hk₁⟩ := hholes
    have hss := p.rule.scratch_ssa p.m (matchE_binds (matchTop_matchE p.hmatch)) k₁ os hs .none
      (destFor_expr (matchTop_matchE p.hmatch))
    show TileShape (let (ih, os, k₁) := tileHoles (ET opt) (pick opt e s hsig).m.holes k
      let (ic, out, k₂) := p.rule.code p.m os .none k₁
      (ih ++ ic.map (·.val), out.toOpnd, k₂)) k
    rw [hh]
    exact ⟨outOK_resOK hs hss.le hss.out, Nat.le_trans hk₁ hss.le⟩

/-! ### Frames from writes -/

variable {P : List Mx.Unit} {FL : FlatLayout} {R : Nat → Bool}

theorem Res.bind_eq_ok {α β : Type} {x : Res α} {f : α → Res β} {b : β} :
    (x >>= f) = .ok b ↔ ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x <;> simp [bind]

/-- An instruction writes only its definitions. -/
theorem exec_frame {a : Act} {m : FMem} {i : Mx.Instr} {ρ : Regs} {m' : FMem}
    (h : exec P FL R a m i = .ok (ρ, m')) : ∀ r, r ∉ i.defs → ρ r = a.regs r := by
  intro r hr
  cases i with
  | mov w d s | alu _ w d _ s | shift _ w d _ s | setcc w _ d _ s =>
    simp only [exec, Res.bind_eq_ok, Res.pure_eq, Res.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨v, -, rfl, -⟩ := h
    exact Regs.setW_other _ _ _ (by simpa [Instr.defs] using hr)
  | movx e w d s =>
    simp only [exec, Res.bind_eq_ok, Res.pure_eq, Res.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨v, -, rfl, -⟩ := h
    exact Regs.set_other _ _ (by simpa [Instr.defs] using hr)
  | fbin _ _ d _ _ | fcvt _ _ d _ =>
    simp only [exec, Res.pure_eq, Res.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    exact Regs.set_other _ _ (by simpa [Instr.defs] using hr)
  | fneg _ d _ | itof _ _ _ d _ =>
    simp only [exec, Res.bind_eq_ok, Res.pure_eq, Res.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨v, -, rfl, -⟩ := h
    exact Regs.set_other _ _ (by simpa [Instr.defs] using hr)
  | ftoi _ _ _ d _ | fsetcc _ _ d _ _ | ftest _ d _ =>
    simp only [exec, Res.bind_eq_ok, Res.pure_eq, Res.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨v, -, rfl, -⟩ := h
    exact Regs.setW_other _ _ _ (by simpa [Instr.defs] using hr)
  | lea d x =>
    simp only [exec, Res.bind_eq_ok, Res.pure_eq, Res.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨v, -, rfl, -⟩ := h
    exact Regs.set_other _ _ (by simpa [Instr.defs] using hr)
  | neg w d x | not w d x =>
    simp only [exec, Res.pure_eq, Res.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    exact Regs.setW_other _ _ _ (by simpa [Instr.defs] using hr)
  | store w x s =>
    simp only [exec, Res.bind_eq_ok, Res.pure_eq, Res.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨_, -, _, -, _, -, rfl, -⟩ := h
    rfl
  | div sg w q r' x y =>
    simp only [exec] at h
    split at h
    · cases h
    split at h
    · cases h
    simp only [Res.pure_eq, Res.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    simp only [Instr.defs, List.mem_append] at hr
    cases q <;> cases r' <;> simp_all [Regs.setW_other]
  | call => simp [exec] at h
  | callInd => simp [exec] at h
  | vload => simp [exec] at h
  | vstore => simp [exec] at h
  | aload w d x =>
    simp only [exec, Res.bind_eq_ok, Res.pure_eq, Res.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨v, -, rfl, -⟩ := h
    exact Regs.setW_other _ _ _ (by simpa [Instr.defs] using hr)
  | astore =>
    simp only [exec, Res.bind_eq_ok, Res.pure_eq, Res.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨_, -, _, -, rfl, -⟩ := h
    rfl
  | alock =>
    simp only [exec, Res.bind_eq_ok, Res.pure_eq, Res.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨_, -, _, -, _, -, rfl, -⟩ := h
    rfl
  | axchg w d x s | axadd _ w d x s =>
    simp only [exec, Res.bind_eq_ok, Res.pure_eq, Res.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨_, -, _, -, _, -, rfl, -⟩ := h
    exact Regs.setW_other _ _ _ (by simpa [Instr.defs] using hr)
  | afence =>
    simp only [exec, Res.pure_eq, Res.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    rfl
  | dynAlloc => simp [exec] at h
  | alloca => simp [exec] at h
  | release => simp [exec] at h

/-- A run writes only its instructions' definitions. -/
theorem execs_frame : ∀ {a : Act} {m : FMem} {is : List Mx.Instr} {ρ : Regs} {m' : FMem},
    execs P FL R a m is = .ok (ρ, m') → ∀ r, (∀ i ∈ is, r ∉ i.defs) → ρ r = a.regs r
  | a, m, [], ρ, m', h, r, _ => by simp only [execs, Res.ok.injEq, Prod.mk.injEq] at h; rw [← h.1]
  | a, m, i :: is, ρ, m', h, r, hr => by
    simp only [execs] at h
    split at h
    · rename_i ρ₁ m₁ he
      have := execs_frame h r fun i' hi' => hr i' (List.mem_cons_of_mem _ hi')
      rw [this]
      exact exec_frame he r (hr i (List.mem_cons_self ..))
    · cases h
    · cases h

theorem writesOK_defs {k k' : Nat} {d : Dest} :
    ∀ {is : List Mx.Instr}, WritesOK k k' d is → ∀ i ∈ is, ∀ r ∈ i.defs, InScratch k k' r ∨ d = .reg r
  | [], _ => fun _ h => nomatch h
  | [i], h => fun i' hi' r hr => by
    simp only [List.mem_singleton] at hi'; subst hi'; exact h r hr
  | i :: j :: is, h => fun i' hi' r hr => by
    rcases List.mem_cons.1 hi' with rfl | hi'
    · exact .inl (h.1 r hr)
    · exact writesOK_defs h.2 i' hi' r hr

/-- A run of code writing only scratch registers in `[k, k')` keeps the rest. -/
theorem execs_frame_scratch {a : Act} {m : FMem} {is : List Mx.Instr} {ρ : Regs} {m' : FMem} {k k' : Nat}
    (h : execs P FL R a m is = .ok (ρ, m')) (hw : WritesOK k k' .none is) : Frame k k' a.regs ρ := by
  intro r hr
  refine execs_frame h r fun i hi hd => ?_
  rcases writesOK_defs hw i hi r hd with ⟨j, h1, h2, rfl⟩ | h
  · exact hr j h1 h2 rfl
  · cases h

theorem writesOK_dest {k k' : Nat} {d : Dest} {a : Act} {m : FMem} {is : List Mx.Instr} {ρ : Regs} {m' : FMem}
    (h : execs P FL R a m is = .ok (ρ, m')) (hw : WritesOK k k' d is) :
    ∀ r, (∀ j, k ≤ j → j < k' → r ≠ tmpReg j) → d ≠ .reg r → ρ r = a.regs r := by
  intro r hr hd
  refine execs_frame h r fun i hi hdef => ?_
  rcases writesOK_defs hw i hi r hdef with ⟨j, h1, h2, rfl⟩ | h
  · exact hr j h1 h2 rfl
  · exact hd h

/-! ### The holes run -/

/-- A tiler correct for the expressions no larger than `n`. -/
def TilerOK (P : List Mx.Unit) (FL : FlatLayout) (R : Nat → Bool) (T : ETiler) (n : Nat) : Prop :=
  ∀ t (e : Expr t), sizeOf e ≤ n → ∀ (fa : Cfg.FAct) (a : Act) (m : FMem) (v : BitVec t.width) k,
    ActRel fa a → fa.eval FL e = some v → TileOK P FL R a m (T t e k) k (width t) (toW v)

/-- A hole's tile runs, and its operand holds the hole's flat value in
every later register file that keeps the tile's registers. -/
theorem tileHole_ok (T : ETiler) (b : Bound) (hT : TilerOK P FL R T b.size) {fa : Cfg.FAct} {a : Act}
    {m : FMem} (h : ActRel fa a) (hd : b.Defined FL fa) (k : Nat) :
    ∃ ρ', execs P FL R a m (tileHole T b k).1 = .ok (ρ', m) ∧ Frame k (tileHole T b k).2.2 a.regs ρ' ∧
      k ≤ (tileHole T b k).2.2 ∧ ∀ k'' ρ'', (tileHole T b k).2.2 ≤ k'' → Frame (tileHole T b k).2.2 k'' ρ' ρ'' →
        HoleHolds FL fa { a with regs := ρ'' } b (tileHole T b k).2.1 := by
  cases b with
  | expr t e r =>
    obtain ⟨v, hv⟩ := hd
    have hT' := hT t e (Nat.le_refl _) fa a m v k h hv
    cases r
    · obtain ⟨ρ', he, hval, hf, hr, hk⟩ := hT'
      refine ⟨ρ', he, hf, hk, fun k'' ρ'' _ hf' => ?_⟩
      intro v' hv'
      rw [hv] at hv'; cases hv'
      show low (width t) (opVal ρ'' (T t e k).2.1) = toW v
      rw [hr.stable hf']; exact hval
    · obtain ⟨ρ', he, hval, hf, hr, hk⟩ := toReg_ok hT'
      refine ⟨ρ', he, hf, hk, fun k'' ρ'' _ hf' => ?_⟩
      intro v' hv'
      rw [hv] at hv'; cases hv'
      show low (width t) (opVal ρ'' (toRegT (T t e k)).2.1) = toW v
      rw [hr.stable hf']; exact hval
  | addr p =>
    obtain ⟨v, hv⟩ := hd
    have hreg : ∀ (q : Expr .ptr), sizeOf q ≤ (Bound.addr p).size → fa.eval FL q = some v →
        tileHole T (.addr q) k = ((toReg (T .ptr q k)).1, .addr { base := .reg (toReg (T .ptr q k)).2.1 },
          (toReg (T .ptr q k)).2.2) →
        ∃ ρ', execs P FL R a m (tileHole T (.addr q) k).1 = .ok (ρ', m) ∧
          Frame k (tileHole T (.addr q) k).2.2 a.regs ρ' ∧ k ≤ (tileHole T (.addr q) k).2.2 ∧
          ∀ k'' ρ'', (tileHole T (.addr q) k).2.2 ≤ k'' → Frame (tileHole T (.addr q) k).2.2 k'' ρ' ρ'' →
            HoleHolds FL fa { a with regs := ρ'' } (.addr q) (tileHole T (.addr q) k).2.1 := by
      intro q hsz hq hs
      obtain ⟨ρ', he, hval, hf, hr, hk⟩ := toReg_ok (hT _ q hsz fa a m v k h hq)
      rw [hs]
      refine ⟨ρ', he, hf, hk, fun k'' ρ'' _ hf' v' hv' => addrOf_plain _ _ _ ?_⟩
      rw [hq] at hv'; cases hv'
      have : ρ'' (toReg (T _ q k)).2.1 = v := (hr.stable hf').trans ((low_b64 _).symm.trans hval)
      simp [baseVal, this]
    cases p with
    | temp x => exact hreg _ (Nat.le_refl _) hv rfl
    | null => exact hreg _ (Nat.le_refl _) hv rfl
    | sym g =>
      refine ⟨a.regs, rfl, .refl _ _ _, Nat.le_refl _, fun _ _ _ _ v' hv' => addrOf_plain _ _ _ ?_⟩
      rw [hv] at hv'; cases hv'
      simp only [Cfg.FAct.eval, Expr.feval, Cfg.FAct.symAddr] at hv
      simp only [baseVal, h.unit, hv]
    | slot sl =>
      refine ⟨a.regs, rfl, .refl _ _ _, Nat.le_refl _, fun _ _ _ _ v' hv' => addrOf_plain _ _ _ ?_⟩
      rw [hv] at hv'; cases hv'
      simp only [Cfg.FAct.eval, Expr.feval, h.slots, Cfg.slotAddrAt] at hv
      simp only [baseVal, h.base, h.frame]
      rw [← hv]; simp [Option.map_map, Function.comp_def]
  | temp => exact ⟨a.regs, rfl, .refl _ _ _, Nat.le_refl _, fun _ _ _ _ => trivial⟩
  | const => exact ⟨a.regs, rfl, .refl _ _ _, Nat.le_refl _, fun _ _ _ _ => trivial⟩

theorem tileHoles_cons (T : ETiler) (b : Bound) (l : List Bound) (k : Nat) :
    tileHoles T (b :: l) k =
      ((tileHole T b k).1 ++ (tileHoles T l (tileHole T b k).2.2).1,
        (tileHole T b k).2.1 :: (tileHoles T l (tileHole T b k).2.2).2.1,
        (tileHoles T l (tileHole T b k).2.2).2.2) := rfl

/-- The holes' tiles run, and every operand holds its hole's flat value
in every later register file that keeps the tiles' registers. -/
theorem tileHoles_ok (T : ETiler) {fa : Cfg.FAct} :
    ∀ (l : List Bound), (∀ b ∈ l, TilerOK P FL R T b.size) → (∀ b ∈ l, b.Defined FL fa) →
      ∀ {a : Act} {m : FMem}, ActRel fa a → ∀ k,
      ∃ ρ', execs P FL R a m (tileHoles T l k).1 = .ok (ρ', m) ∧ Frame k (tileHoles T l k).2.2 a.regs ρ' ∧
        k ≤ (tileHoles T l k).2.2 ∧ ∀ k'' ρ'', (tileHoles T l k).2.2 ≤ k'' →
          Frame (tileHoles T l k).2.2 k'' ρ' ρ'' → Forall2 (HoleHolds FL fa { a with regs := ρ'' }) l (tileHoles T l k).2.1
  | [], _, _, a, m, _, k => ⟨a.regs, rfl, .refl _ _ _, Nat.le_refl _, fun _ _ _ _ => trivial⟩
  | b :: l, hT, hd, a, m, h, k => by
    obtain ⟨ρ₁, he₁, hf₁, hk₁, hh₁⟩ :=
      tileHole_ok T b (hT b (List.mem_cons_self ..)) (m := m) h (hd b (List.mem_cons_self ..)) k
    have h₁ : ActRel fa { a with regs := ρ₁ } := h.withRegs (hf₁.regsHold h.regs)
    obtain ⟨ρ₂, he₂, hf₂, hk₂, hh₂⟩ := tileHoles_ok T l (fun b' hb' => hT b' (List.mem_cons_of_mem _ hb'))
      (fun b' hb' => hd b' (List.mem_cons_of_mem _ hb')) (m := m) h₁ (tileHole T b k).2.2
    rw [tileHoles_cons]
    refine ⟨ρ₂, by rw [execs_append he₁]; exact he₂, hf₁.trans hf₂ hk₁ hk₂, Nat.le_trans hk₁ hk₂,
      fun k'' ρ'' hk'' hf' => ⟨hh₁ k'' ρ'' (Nat.le_trans hk₂ hk'') (hf₂.trans hf' hk₂ hk''), hh₂ k'' ρ'' hk'' hf'⟩⟩

/-! ### Expressions -/

/-- Where the flat semantics evaluates an expression, its tile runs to
registers holding the value (`TileOK`), for any optional rules. -/
theorem exprTile_lt (opt : List Rule) : ∀ (n : Nat) {t : Sty} (e : Expr t), sizeOf e < n →
    ∀ (fa : Cfg.FAct) (a : Act) (m : FMem) (v : BitVec t.width) k,
    ActRel fa a → fa.eval FL e = some v → TileOK P FL R a m (selExpr opt e k) k (width t) (toW v)
  | 0, _, _, h, _, _, _, _, _, _, _ => absurd h (Nat.not_lt_zero _)
  | n + 1, t, e, hn, fa, a, m, v, k, h, hv => by
    obtain ⟨s, hsig⟩ := sigOf_expr_table e
    rw [selExpr_eq (hs := hsig)]
    let p := pick opt e s hsig
    have hT : ∀ b ∈ p.m.holes, TilerOK P FL R (ET opt) b.size := fun b hb t' e' he' fa' a' m' v' k' h' hv' =>
      exprTile_lt opt n e' (by have := Pick.hole_lt p hb he'; omega) fa' a' m' v' k' h' hv'
    have hshape := tileHoles_shape (ET opt) p.m.holes (fun b hb t' e' k' he' =>
      selExpr_shape opt (n + 1) e' (by have := Pick.hole_lt p hb he'; omega) k') k
    have hrun := tileHoles_ok (ET opt) p.m.holes hT (matchE_defined (matchTop_matchE p.hmatch) hv) (m := m) h k
    obtain ⟨⟨ih, os, k₁⟩, hx⟩ : ∃ x, tileHoles (ET opt) p.m.holes k = x := ⟨_, rfl⟩
    rw [hx] at hshape hrun
    obtain ⟨hs, -⟩ := hshape
    obtain ⟨ρ₁, he₁, hf₁, hk₁, hh₁⟩ := hrun
    dsimp only at hs he₁ hf₁ hk₁ hh₁
    have h₁ : ActRel fa { a with regs := ρ₁ } := h.withRegs (hf₁.regsHold h.regs)
    have hss := p.rule.scratch_ssa p.m (matchE_binds (matchTop_matchE p.hmatch)) k₁ os hs .none
      (destFor_expr (matchTop_matchE p.hmatch))
    obtain ⟨ρ, o, he, ho, hval⟩ := p.rule.sound.1 t e p.m (matchTop_matchE p.hmatch) p.acc k₁ os hs P FL R fa
      { a with regs := ρ₁ } m h₁ (hh₁ k₁ ρ₁ (Nat.le_refl _) (.refl _ _ _)) v hv
    have hf₂ : Frame k₁ (p.rule.code p.m os .none k₁).2.2 ρ₁ ρ := execs_frame_scratch he hss.writes
    show TileOK P FL R a m (let (ih, os, k₁) := tileHoles (ET opt) (pick opt e s hsig).m.holes k
      let (ic, out, k₂) := p.rule.code p.m os .none k₁
      (ih ++ ic.map (·.val), out.toOpnd, k₂)) k (width t) (toW v)
    rw [hx]
    have hres := outOK_resOK hs hss.le hss.out
    rw [ho] at hres
    refine ⟨ρ, by rw [execs_append he₁]; exact he, ?_, hf₁.trans hf₂ hk₁ hss.le, ?_, Nat.le_trans hk₁ hss.le⟩
    · show low (width t) (opVal ρ (p.rule.code p.m os .none k₁).2.1.toOpnd) = toW v
      rw [ho]; exact hval
    · show ResOK _ (p.rule.code p.m os .none k₁).2.1.toOpnd
      rw [ho]; exact hres

theorem exprTile (opt : List Rule) {m : FMem} {fa : Cfg.FAct} {a : Act} (h : ActRel fa a) {t : Sty} {e : Expr t}
    {v : BitVec t.width} (he : fa.eval FL e = some v) (k : Nat) :
    TileOK P FL R a m (selExpr opt e k) k (width t) (toW v) :=
  exprTile_lt opt _ e (Nat.lt_succ_self _) fa a m v k h he

theorem tilerOK (opt : List Rule) (n : Nat) : TilerOK P FL R (ET opt) n :=
  fun _ _ _ _ _ _ _ _ h he => exprTile opt h he _

/-- A pointer expression's tile leaves its value in a register, or an
immediate operand. -/
theorem ptrTile (opt : List Rule) {m : FMem} {fa : Cfg.FAct} {a : Act} (h : ActRel fa a) {e : Expr .ptr} {v : BitVec 64}
    (he : fa.eval FL e = some v) (k : Nat) :
    ∃ ρ', execs P FL R a m (selExpr opt e k).1 = .ok (ρ', m) ∧ opVal ρ' (selExpr opt e k).2.1 = v ∧
      Frame k (selExpr opt e k).2.2 a.regs ρ' ∧ ResOK (selExpr opt e k).2.2 (selExpr opt e k).2.1 ∧
      k ≤ (selExpr opt e k).2.2 := by
  obtain ⟨ρ', h1, h2, h3, h4, h5⟩ := exprTile (P := P) (R := R) (m := m) opt h he k
  exact ⟨ρ', h1, (low_b64 _).symm.trans h2, h3, h4, h5⟩

/-! ### Instructions -/

theorem FTemps.get_set_other (env : FTemps) {t t' : Sty} (x : Temp t) (y : Temp t') (v : BitVec t.width)
    (h : (⟨t', y⟩ : ATemp) ≠ ⟨t, x⟩) : (env.set x v).get y = env.get y := by
  simp only [FTemps.get, FTemps.set]
  split
  · rename_i hh
    obtain ⟨rfl, hi⟩ := hh
    exfalso; apply h
    cases x; cases y; simp at hi; subst hi; rfl
  · rfl

/-- The flat step writes only the instruction's destination. -/
theorem instr_temps {fa : Cfg.FAct} {W : Nat → Bool} {mem : FMem} {i : IR.Instr} {temps : FTemps} {mem' : FMem}
    (hi : fa.instr FL R W mem i = some (temps, mem')) :
    temps = match instrDst i with
      | some ⟨_, x⟩ => fa.temps.set x (temps.get x)
      | none => fa.temps := by
  cases i
  case afence | asfence =>
    simp only [Cfg.FAct.instr, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hi
    obtain ⟨rfl, -⟩ := hi; rfl
  case armw =>
    simp only [Cfg.FAct.instr, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq, Prod.mk.injEq] at hi
    obtain ⟨_, -, _, -, _, -, _, -, rfl, -⟩ := hi
    simp only [instrDst, FTemps.get_set_same]
  case vaEnd =>
    simp only [Cfg.FAct.instr, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hi
    obtain ⟨rfl, -⟩ := hi; rfl
  case vaStart =>
    simp only [Cfg.FAct.instr, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.ite_none_right_eq_some, Option.some.injEq, Prod.mk.injEq] at hi
    obtain ⟨_, -, _, -, _, -, -, _, -, rfl, -⟩ := hi; rfl
  case vaCopy =>
    simp only [Cfg.FAct.instr, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.ite_none_right_eq_some, Option.some.injEq, Prod.mk.injEq] at hi
    obtain ⟨_, -, _, -, -, _, -, _, -, rfl, -⟩ := hi; rfl
  case vaArg =>
    simp only [Cfg.FAct.instr, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.ite_none_right_eq_some, Option.some.injEq, Prod.mk.injEq] at hi
    obtain ⟨_, -, -, _, -, _, -, _, -, _, -, rfl, -⟩ := hi
    simp only [instrDst, FTemps.get_set_same]
  case bfload =>
    simp only [Cfg.FAct.instr, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.ite_none_right_eq_some, Option.some.injEq, Prod.mk.injEq] at hi
    obtain ⟨_, -, -, _, -, rfl, -⟩ := hi
    simp only [instrDst, FTemps.get_set_same]
  case bfstore =>
    simp only [Cfg.FAct.instr, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.ite_none_right_eq_some, Option.some.injEq, Prod.mk.injEq] at hi
    obtain ⟨_, -, _, -, -, _, -, _, -, rfl, -⟩ := hi; rfl
  all_goals
    simp only [Cfg.FAct.instr, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq, Prod.mk.injEq] at hi
  all_goals first
    | (obtain ⟨_, -, rfl, -⟩ := hi; simp only [instrDst, FTemps.get_set_same])
    | (obtain ⟨_, -, _, -, rfl, -⟩ := hi; simp only [instrDst, FTemps.get_set_same])
    | (obtain ⟨_, -, _, -, _, -, rfl, -⟩ := hi; simp only [instrDst])
    | (obtain ⟨_, -, _, -, _, -, _, -, rfl, -⟩ := hi; simp only [instrDst])
    | skip
  all_goals (try (obtain ⟨_, -, _, -, hi⟩ := hi; split at hi; · cases hi
                  obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj hi)))
  all_goals (try (obtain ⟨_, -, _, -, _, -, hi⟩ := hi; split at hi; · cases hi
                  obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj hi)))
  all_goals (try simp only [instrDst])
  all_goals (try simp [FTemps.get, FTemps.set])
  all_goals cases hi

/-- After an instruction's tile: the temporaries' registers hold the new
flat temporaries, from registers that held the old ones, where the tile
wrote only scratch registers and the destination, and the destination
holds its new value. -/
theorem regsHold_instr {fa : Cfg.FAct} {i : IR.Instr} {temps : FTemps} {ρ₀ ρ : Regs}
    (hρ₀ : RegsHold (ofFTemps fa.temps) ρ₀)
    (hT : temps = match instrDst i with
      | some ⟨_, x⟩ => fa.temps.set x (temps.get x)
      | none => fa.temps)
    (hf : ∀ t (y : Temp t), destOf i ≠ .reg (tempReg y) → ρ (tempReg y) = ρ₀ (tempReg y))
    (hd : DestHolds temps ρ (instrDst i)) : RegsHold (ofFTemps temps) ρ := by
  intro t' y
  unfold destOf at hf
  split at hT
  · rename_i t x hdst
    rw [hdst] at hf hd
    by_cases he : (⟨t', y⟩ : ATemp) = ⟨t, x⟩
    · obtain ⟨rfl, hxy⟩ := Sigma.mk.inj he
      cases eq_of_heq hxy
      exact hd
    · have hne : tempReg x ≠ tempReg y := fun h' => he (tempReg_inj h').symm
      rw [hf t' y (by simpa using hne)]
      rw [hT]
      show low (width t') (ρ₀ (tempReg y)) = toW ((fa.temps.set x _).get y)
      rw [FTemps.get_set_other _ _ _ _ he]
      exact hρ₀ t' y
  · rename_i hdst
    rw [hdst] at hf
    rw [hf t' y (by simp), hT]
    exact hρ₀ t' y

/-- Where the flat semantics runs a straight-line instruction, its tile
runs to the same memory, with the registers holding the new temporaries. -/
theorem tileInstr_flat (opt : List Rule) {m : FMem} {fa : Cfg.FAct} {a : Act} (h : ActRel fa a) (i : IR.Instr)
    (hs : Legal i) (hva : i.isVa = false) {temps : FTemps} {m' : FMem}
    (hi : fa.instr FL R (fun x => !writable P FL a.heap x) m i = some (temps, m')) (k : Nat) :
    ∃ ρ', execs P FL R a m (tileInstr opt i k).1 = .ok (ρ', m') ∧ RegsHold (ofFTemps temps) ρ' := by
  unfold tileInstr
  split
  · rename_i s hsig
    dsimp only
    generalize ipick opt i s hsig = p
    have hrun := tileHoles_ok (P := P) (R := R) (ET opt) p.m.holes (fun _ _ => tilerOK opt _)
      (matchI_defined p.hmatch hi) (m := m) h k
    have hshape := tileHoles_shape (ET opt) p.m.holes (fun _ _ _ e k _ =>
      selExpr_shape opt _ e (Nat.lt_succ_self _) k) k
    obtain ⟨⟨ih, os, k₁⟩, hx⟩ : ∃ x, tileHoles (ET opt) p.m.holes k = x := ⟨_, rfl⟩
    rw [hx] at hshape hrun ⊢
    obtain ⟨hsh, -⟩ := hshape
    obtain ⟨ρ₁, he₁, hf₁, -, hh₁⟩ := hrun
    dsimp only at hsh he₁ hf₁ hh₁ ⊢
    have h₁ : ActRel fa { a with regs := ρ₁ } := h.withRegs (hf₁.regsHold h.regs)
    obtain ⟨ρ, he, hd⟩ := p.rule.sound.2 i p.m p.hmatch p.acc hs k₁ os hsh P FL R fa { a with regs := ρ₁ } m h₁
      (hh₁ k₁ ρ₁ (Nat.le_refl _) (.refl _ _ _)) temps m' hi
    have hss := p.rule.scratch_ssa p.m (matchI_binds p.hmatch) k₁ os hsh (destOf i) (matchI_destFor p.hmatch)
    refine ⟨ρ, by rw [execs_append he₁]; exact he, regsHold_instr (hf₁.regsHold h.regs) (instr_temps hi)
      (fun t y hne => writesOK_dest he hss.writes _ (fun j _ _ => tempReg_ne_tmpReg y j) hne) hd⟩
  · rename_i f hsig
    cases i <;> simp only [sigOf, reduceCtorEq] at hsig
    -- The dynamic pointer operations are not `Legal` (until PR 5); the
    -- varargs builtins are `selInstr`'s own.
    all_goals first | (simp [Legal, ScaleLegal] at hs; done) | (simp [IR.Instr.isVa] at hva; done) |
      simp [Cfg.FAct.instr] at hi

/-! ### `va_start` -/

/-- A pointer's `?a` hole is tiled as `selAddr` tiles it. -/
theorem tileHole_addr (T : ETiler) (p : Expr .ptr) (k : Nat) :
    tileHole T (.addr p) k = ((selAddr T p k).1, .addr (selAddr T p k).2.1, (selAddr T p k).2.2) := by
  cases p <;> rfl

theorem touches_split (P : Nat → Bool) {x n k : Nat} (h : Flat.touches P x (n + k) = false) :
    Flat.touches P x n = false ∧ Flat.touches P (x + n) k = false := by
  simp only [Flat.touches, List.any_eq_false, List.mem_range] at h ⊢
  exact ⟨fun i hi => h i (by omega), fun i hi => by rw [Nat.add_assoc]; exact h (n + i) (by omega)⟩

/-- **A store splits**: a program store of `bs ++ cs` that succeeds is
the store of `bs`, then the store of `cs` after it (each checked against
the same reserved and unwritable bytes, a part of the whole's). -/
theorem storeBytes_append {R W : Nat → Bool} {m m' : FMem} {x : Nat} {bs cs : List (BitVec 8)}
    (h : Cfg.storeBytes R W m x (bs ++ cs) = some m') :
    ∃ m₁, Cfg.storeBytes R W m x bs = some m₁ ∧ Cfg.storeBytes R W m₁ (x + bs.length) cs = some m' := by
  unfold Cfg.storeBytes at h ⊢
  by_cases ht : (Flat.touches R x (bs ++ cs).length || Flat.touches W x (bs ++ cs).length) = true
  · rw [ite_eq_left ht] at h; cases h
  rw [ite_eq_right ht] at h
  simp only [Bool.or_eq_true, not_or, Bool.not_eq_true, List.length_append] at ht
  obtain ⟨hr1, hr2⟩ := touches_split R ht.1
  obtain ⟨hw1, hw2⟩ := touches_split W ht.2
  unfold Flat.writeBytes at h
  by_cases hall : ((List.range (bs ++ cs).length).all fun i => (m (x + i)).isSome) = true
  · rw [ite_eq_left hall] at h
    cases h
    simp only [List.all_eq_true, List.mem_range, List.length_append] at hall
    refine ⟨fun j => if x ≤ j ∧ j < x + bs.length then bs[j - x]? else m j, ?_, ?_⟩
    · simp only [hr1, hw1, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
      unfold Flat.writeBytes
      rw [ite_eq_left (by simp only [List.all_eq_true, List.mem_range]; exact fun i hi => hall i (by omega))]
    · simp only [hr2, hw2, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
      unfold Flat.writeBytes
      rw [ite_eq_left]
      · congr 1
        funext j
        by_cases h1 : x ≤ j ∧ j < x + bs.length
        · have : ¬ (x + bs.length ≤ j ∧ j < x + bs.length + cs.length) := by omega
          rw [ite_eq_right this]; dsimp only
          rw [ite_eq_left h1, ite_eq_left (by simp only [List.length_append]; omega),
            List.getElem?_append_left (by omega)]
        · by_cases h2 : x + bs.length ≤ j ∧ j < x + bs.length + cs.length
          · rw [ite_eq_left h2, ite_eq_left (by simp only [List.length_append]; omega),
              List.getElem?_append_right (by omega)]
            congr 1; omega
          · rw [ite_eq_right h2]; dsimp only
            rw [ite_eq_right h1, ite_eq_right (by simp only [List.length_append]; omega)]
      · simp only [List.all_eq_true, List.mem_range]
        intro i hi
        have : ¬ (x ≤ x + bs.length + i ∧ x + bs.length + i < x + bs.length) := by omega
        rw [ite_eq_right this]
        have := hall (bs.length + i) (by omega)
        rwa [← Nat.add_assoc] at this
  · rw [ite_eq_right hall] at h; cases h

/-- An address `n` bytes up: the address modulo `2 ^ 64`. -/
theorem addrOf_disp_add (FL : FlatLayout) (a : Act) (x : Addr) (n : Int) (h0 : 0 ≤ n) {p : Nat}
    (h : addrOf FL a x = some p) (hn : p + n.toNat < 2 ^ 64) :
    addrOf FL a { x with disp := x.disp + n } = some (p + n.toNat) := by
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le h0
  unfold addrOf at h ⊢
  obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp h
  simp only [hb, Option.map_some, Option.some.injEq, Int.toNat_natCast] at hn ⊢
  rw [BitVec.ofInt_add, ← BitVec.add_assoc, BitVec.toNat_add, BitVec.ofInt_natCast, BitVec.toNat_ofNat,
    Nat.add_mod_mod]
  exact Nat.mod_eq_of_lt hn

/-- The 32-bit store of an immediate writes its low four bytes. -/
theorem bytesOf_b32_ofNat (n : Nat) : Mx.bytesOf .b32 (BitVec.ofNat 64 n) = Flat.bytesOf (BitVec.ofNat 32 n) 4 :=
  bytesOf_low (.int .b32 false) _ (BitVec.ofNat 32 n) (by
    simp only [low, toW, Bits.n]; exact BitVec.setWidth_ofNat_of_le (by decide) n)

theorem bytesOf_b64 (v : BitVec 64) : Mx.bytesOf .b64 v = Flat.bytesOf v 8 :=
  bytesOf_low .ptr v v (low_b64 v)

/-- **`va_start`'s code**, where the flat `va_start` runs: the address's
code, then the four fields' stores in order, write the flat store's
bytes (`Cfg.fvaListBytes`; the object does not wrap, so each field's
address modulo `2 ^ 64` is its address), through the scratch registers
of the two `lea`s. -/
theorem vaStart_flat (opt : List Rule) {m : FMem} {fa : Cfg.FAct} {a : Act} (h : ActRel fa a) (p : Expr .ptr)
    {temps : FTemps} {m' : FMem}
    (hi : fa.instr FL R (fun x => !writable P FL a.heap x) m (.vaStart p) = some (temps, m')) (k : Nat) :
    ∃ ρ', execs P FL R a m (selInstr opt fa.fn.va (.vaStart p) k).1 = .ok (ρ', m') ∧
      RegsHold (ofFTemps temps) ρ' := by
  simp only [Cfg.FAct.instr, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.ite_none_right_eq_some, Option.some.injEq, Prod.mk.injEq] at hi
  obtain ⟨⟨gp, fp, o⟩, hva, r, hr, v, hv, hwrap, m₁, hst, rfl, rfl⟩ := hi
  rw [selInstr_vaStart, hva]
  dsimp only
  obtain ⟨ρ₁, he₁, hf₁, hk₁, hh₁⟩ := tileHole_ok (P := P) (R := R) (ET opt) (.addr p) (tilerOK opt _)
    (m := m) h ⟨v, hv⟩ k
  rw [tileHole_addr] at he₁ hf₁ hk₁ hh₁
  dsimp only at he₁ hf₁ hk₁ hh₁
  generalize hsa : selAddr (ET opt) p k = sa at he₁ hf₁ hk₁ hh₁ ⊢
  obtain ⟨ia, ad, k₁⟩ := sa
  dsimp only at he₁ hf₁ hk₁ hh₁ ⊢
  -- The fields' bytes, one store each.
  have hbytes : Cfg.fvaListBytes gp fp (fa.base + o) (fa.base - r) =
      Mx.bytesOf .b32 (BitVec.ofNat 64 gp) ++ (Mx.bytesOf .b32 (BitVec.ofNat 64 fp) ++
        (Mx.bytesOf .b64 (BitVec.ofNat 64 (fa.base + o)) ++ Mx.bytesOf .b64 (BitVec.ofNat 64 (fa.base - r)))) := by
    simp only [Cfg.fvaListBytes, bytesOf_b32_ofNat, bytesOf_b64, List.append_assoc]
  rw [hbytes] at hst
  obtain ⟨n₁, hs₁, hst⟩ := storeBytes_append hst
  obtain ⟨n₂, hs₂, hst⟩ := storeBytes_append hst
  obtain ⟨n₃, hs₃, hs₄⟩ := storeBytes_append hst
  have l32 : ∀ x : BitVec 64, (Mx.bytesOf .b32 x).length = 4 := fun _ => by simp [Mx.bytesOf]; rfl
  have l64 : ∀ x : BitVec 64, (Mx.bytesOf .b64 x).length = 8 := fun _ => by simp [Mx.bytesOf]; rfl
  simp only [l32, l64, Nat.add_assoc, Nat.reduceAdd] at hs₂ hs₃ hs₄
  -- The registers after each `lea`.
  let t₁ := tmpReg k₁
  let t₂ := tmpReg (k₁ + 1)
  let A₁ : BitVec 64 := BitVec.ofNat 64 (fa.base + o)
  let A₂ : BitVec 64 := BitVec.ofNat 64 (fa.base - r)
  let ρ₂ := ρ₁.set t₁ A₁
  let ρ₃ := ρ₂.set t₂ A₂
  have hf₂ : Frame k₁ (k₁ + 2) ρ₁ ρ₃ := by
    intro x hx
    simp only [ρ₃, ρ₂, Regs.set, t₁, t₂]
    rw [ite_eq_right (hx (k₁ + 1) (by omega) (by omega)), ite_eq_right (hx k₁ (Nat.le_refl _) (by omega))]
  have hf₁₂ : Frame k₁ (k₁ + 2) ρ₁ ρ₂ := by
    intro x hx
    simp only [ρ₂, Regs.set, t₁]
    rw [ite_eq_right (hx k₁ (Nat.le_refl _) (by omega))]
  have hA : ∀ ρ'', Frame k₁ (k₁ + 2) ρ₁ ρ'' → addrOf FL { a with regs := ρ'' } ad = some v.toNat :=
    fun ρ'' hf => hh₁ (k₁ + 2) ρ'' (by omega) hf v hv
  have hregs : RegsHold (ofFTemps fa.temps) ρ₃ :=
    (hf₁.trans hf₂ hk₁ (by omega)).regsHold h.regs
  refine ⟨ρ₃, ?_, hregs⟩
  have ht12 : t₂ ≠ t₁ := fun he => by have := tmpReg_inj he; omega
  have hlea₁ : addrOf FL { a with regs := ρ₁ } { base := .inArgs, disp := o } = some A₁.toNat := by
    simp [addrOf, baseVal, h.base, A₁, BitVec.ofNat_add]
  have hlea₂ : addrOf FL { a with regs := ρ₂ } { base := .regSave } = some A₂.toNat := by
    simp [addrOf, baseVal, h.base, h.frame, hr, A₂]
  have e1 : exec P FL R { a with regs := ρ₁ } m (.store .b32 ad (.imm (BitVec.ofNat 64 gp))) = .ok (ρ₁, n₁) := by
    simp only [exec, readOp, Res.ok_bind, hA ρ₁ (.refl _ _ _), Res.ofOption_some, storeBytes_ok hs₁, Res.pure_eq]
  have e2 : exec P FL R { a with regs := ρ₁ } n₁ (.store .b32 { ad with disp := ad.disp + 4 }
      (.imm (BitVec.ofNat 64 fp))) = .ok (ρ₁, n₂) := by
    simp only [exec, readOp, Res.ok_bind, addrOf_disp_add FL _ ad 4 (by decide) (hA ρ₁ (.refl _ _ _)) (by simp only [Int.reduceToNat]; omega), Int.reduceToNat,
      Res.ofOption_some, storeBytes_ok hs₂, Res.pure_eq]
  have e3 : exec P FL R { a with regs := ρ₁ } n₂ (.lea t₁ { base := .inArgs, disp := o }) = .ok (ρ₂, n₂) := by
    simp only [exec, hlea₁, Res.ofOption_some, Res.ok_bind, Res.pure_eq, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    rfl
  have e4 : exec P FL R { a with regs := ρ₂ } n₂ (.store .b64 { ad with disp := ad.disp + 8 } (.reg t₁)) =
      .ok (ρ₂, n₃) := by
    have : ρ₂ t₁ = BitVec.ofNat 64 (fa.base + o) := by simp [ρ₂, A₁, Regs.set]
    simp only [exec, readOp, Res.ok_bind, addrOf_disp_add FL _ ad 8 (by decide) (hA ρ₂ hf₁₂) (by simp only [Int.reduceToNat]; omega), Int.reduceToNat,
      Res.ofOption_some, this, storeBytes_ok hs₃, Res.pure_eq]
  have e5 : exec P FL R { a with regs := ρ₂ } n₃ (.lea t₂ { base := .regSave }) = .ok (ρ₃, n₃) := by
    simp only [exec, hlea₂, Res.ofOption_some, Res.ok_bind, Res.pure_eq, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    rfl
  have e6 : exec P FL R { a with regs := ρ₃ } n₃ (.store .b64 { ad with disp := ad.disp + 16 } (.reg t₂)) =
      .ok (ρ₃, m₁) := by
    have : ρ₃ t₂ = BitVec.ofNat 64 (fa.base - r) := by simp [ρ₃, A₂, Regs.set]
    simp only [exec, readOp, Res.ok_bind, addrOf_disp_add FL _ ad 16 (by decide) (hA ρ₃ hf₂) (by simp only [Int.reduceToNat]; omega), Int.reduceToNat,
      Res.ofOption_some, this, storeBytes_ok hs₄, Res.pure_eq]
  rw [execs_append he₁]
  simp only [vaStartCode, execs]
  rw [e1]; dsimp only; rw [e2]; dsimp only; rw [e3]; dsimp only; rw [e4]; dsimp only; rw [e5]; dsimp only
  rw [e6]

/-! ### `va_arg` -/

/-- A load contains the loads of its parts. -/
theorem loadBytes_part {R : Nat → Bool} {m : FMem} {x n : Nat} {bs : List (BitVec 8)}
    (h : Cfg.loadBytes R m x n = some bs) {i j : Nat} (hij : i + j ≤ n) :
    Cfg.loadBytes R m (x + i) j = some ((bs.drop i).take j) := by
  unfold Cfg.loadBytes at h ⊢
  by_cases ht : Flat.touches R x n = true
  · rw [ite_eq_left ht] at h; cases h
  rw [ite_eq_right ht] at h
  rw [ite_eq_right]
  · unfold Flat.readBytes at h ⊢
    obtain ⟨hl, hall⟩ := (mapM_eq_some_iff _ _ _).1 h
    simp only [List.length_range] at hl
    refine (mapM_eq_some_iff _ _ _).2 ⟨by simp only [List.length_take, List.length_drop, List.length_range]; omega,
      fun l hl' => ?_⟩
    simp only [List.length_range] at hl'
    have := hall (i + l) (by simp only [List.length_range]; omega)
    simp only [List.getElem_range, List.getElem_take, List.getElem_drop] at this ⊢
    rw [Nat.add_assoc]; exact this
  · simp only [Flat.touches, List.any_eq_true, List.mem_range, not_exists, not_and, Bool.not_eq_true] at ht ⊢
    intro l hl
    rw [Nat.add_assoc]; exact ht (i + l) (by omega)

theorem execs_cons_ok {a : Act} {m m₁ : FMem} {i : Mx.Instr} {is : List Mx.Instr} {ρ : Regs}
    (h : exec P FL R a m i = .ok (ρ, m₁)) :
    execs P FL R a m (i :: is) = execs P FL R { a with regs := ρ } m₁ is := by
  simp only [execs, h]

theorem Frame.set_in {k K j : Nat} {ρ ρ' : Regs} (h : Frame k K ρ ρ') (hk : k ≤ j) (hj : j < K) (v : BitVec 64) :
    Frame k K ρ (ρ'.set (tmpReg j) v) := by
  intro r hr
  rw [Regs.set_other _ _ (hr j hk hj)]
  exact h r hr

theorem set_tmp_same (ρ : Regs) (i : Nat) (v : BitVec 64) : ρ.set (tmpReg i) v (tmpReg i) = v := by
  simp [Regs.set]

theorem set_tmp_other (ρ : Regs) {i j : Nat} (v : BitVec 64) (h : i ≠ j) :
    ρ.set (tmpReg i) v (tmpReg j) = ρ (tmpReg j) :=
  Regs.set_other _ _ fun e => h (tmpReg_inj e).symm

/-- An eightbyte's bytes, loaded into a register and stored back. -/
theorem bytesOf_ofBytes_b64 {B : List (BitVec 8)} (h : B.length = 8) : Mx.bytesOf .b64 (Mx.ofBytes B) = B := by
  rw [bytesOf_b64]; exact Bridge.bytesOf_ofBytes (n := 8) h

/-- **`va_copy`'s code**, where the flat `va_copy` runs: the two
addresses' code, then the source's three eightbytes loaded (parts of the
flat 24-byte read; neither object wraps, so each eightbyte's address
modulo `2 ^ 64` is its address), then stored in order, which is the flat
store of the 24 bytes read. -/
theorem vaCopy_flat (opt : List Rule) {m : FMem} {fa : Cfg.FAct} {a : Act} (h : ActRel fa a) (d s : Expr .ptr)
    {temps : FTemps} {m' : FMem}
    (hi : fa.instr FL R (fun x => !writable P FL a.heap x) m (.vaCopy d s) = some (temps, m')) (k : Nat) :
    ∃ ρ', execs P FL R a m (selInstr opt fa.fn.va (.vaCopy d s) k).1 = .ok (ρ', m') ∧
      RegsHold (ofFTemps temps) ρ' := by
  simp only [Cfg.FAct.instr, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.ite_none_right_eq_some, Option.some.injEq, Prod.mk.injEq] at hi
  obtain ⟨vd, hvd, vs, hvs, ⟨hwd, hws⟩, bs, hbs, m₁, hst, rfl, rfl⟩ := hi
  rw [selInstr_vaCopy]
  obtain ⟨ρ₁, he₁, hf₁, hk₁, hh₁⟩ := tileHole_ok (P := P) (R := R) (ET opt) (.addr d) (tilerOK opt _)
    (m := m) h ⟨vd, hvd⟩ k
  rw [tileHole_addr] at he₁ hf₁ hk₁ hh₁
  dsimp only at he₁ hf₁ hk₁ hh₁
  generalize hsa : selAddr (ET opt) d k = sa at he₁ hf₁ hk₁ hh₁ ⊢
  obtain ⟨cd, ad, k₁⟩ := sa
  dsimp only at he₁ hf₁ hk₁ hh₁ ⊢
  have h₁ : ActRel fa { a with regs := ρ₁ } := h.withRegs (hf₁.regsHold h.regs)
  obtain ⟨ρ₂, he₂, hf₂, hk₂, hh₂⟩ := tileHole_ok (P := P) (R := R) (ET opt) (.addr s) (tilerOK opt _)
    (m := m) h₁ ⟨vs, hvs⟩ k₁
  rw [tileHole_addr] at he₂ hf₂ hk₂ hh₂
  dsimp only at he₂ hf₂ hk₂ hh₂
  generalize hsb : selAddr (ET opt) s k₁ = sb at he₂ hf₂ hk₂ hh₂ ⊢
  obtain ⟨cs, as, k₂⟩ := sb
  dsimp only at he₂ hf₂ hk₂ hh₂ ⊢
  have hAd : ∀ ρ'', Frame k₂ (k₂ + 3) ρ₂ ρ'' → addrOf FL { a with regs := ρ'' } ad = some vd.toNat :=
    fun ρ'' hf => hh₁ (k₂ + 3) ρ'' (by omega) (hf₂.trans hf hk₂ (by omega)) vd hvd
  have hAs : ∀ ρ'', Frame k₂ (k₂ + 3) ρ₂ ρ'' → addrOf FL { a with regs := ρ'' } as = some vs.toNat :=
    fun ρ'' hf => hh₂ (k₂ + 3) ρ'' (by omega) hf vs hvs
  -- The three eightbytes read, and written.
  have hl := loadBytes_length hbs
  have hB0 : Cfg.loadBytes R m vs.toNat 8 = some (bs.take 8) := by
    simpa using loadBytes_part hbs (i := 0) (j := 8) (by omega)
  have hB1 := loadBytes_part hbs (i := 8) (j := 8) (by omega)
  have hB2 := loadBytes_part hbs (i := 16) (j := 8) (by omega)
  have hsplit : bs = bs.take 8 ++ ((bs.drop 8).take 8 ++ (bs.drop 16).take 8) := by
    apply List.ext_getElem (by simp; omega)
    intro i h1 h2
    simp only [List.getElem_append, List.getElem_take, List.getElem_drop, List.length_take, List.length_drop]
    split
    · rfl
    · split
      · congr 1; omega
      · congr 1; simp at h2 ⊢; omega
  generalize bs.take 8 = B0 at hB0 hsplit
  generalize (bs.drop 8).take 8 = B1 at hB1 hsplit
  generalize (bs.drop 16).take 8 = B2 at hB2 hsplit
  have l0 := loadBytes_length hB0
  have l1 := loadBytes_length hB1
  have l2 := loadBytes_length hB2
  rw [hsplit] at hst
  obtain ⟨n₁, hs₁, hst⟩ := storeBytes_append hst
  obtain ⟨n₂, hs₂, hs₃⟩ := storeBytes_append hst
  simp only [l0, l1, Nat.add_assoc, Nat.reduceAdd] at hs₂ hs₃
  -- The registers after each load.
  let ρ₃ := ρ₂.set (tmpReg k₂) (Mx.ofBytes B0)
  let ρ₄ := ρ₃.set (tmpReg (k₂ + 1)) (Mx.ofBytes B1)
  let ρ₅ := ρ₄.set (tmpReg (k₂ + 2)) (Mx.ofBytes B2)
  have F₂ : Frame k₂ (k₂ + 3) ρ₂ ρ₂ := .refl _ _ _
  have F₃ : Frame k₂ (k₂ + 3) ρ₂ ρ₃ := F₂.set_in (by omega) (by omega) _
  have F₄ : Frame k₂ (k₂ + 3) ρ₂ ρ₄ := F₃.set_in (by omega) (by omega) _
  have F₅ : Frame k₂ (k₂ + 3) ρ₂ ρ₅ := F₄.set_in (by omega) (by omega) _
  have b64 : Bits.b64.bytes = 8 := rfl
  have e1 : exec P FL R { a with regs := ρ₂ } m (.mov .b64 (tmpReg k₂) (.mem as)) = .ok (ρ₃, m) := by
    simp only [exec, readOp, Res.ok_bind, hAs ρ₂ F₂, Res.ofOption_some, b64, loadBytes_ok hB0, Res.pure_eq,
      low_b64, setW_b64]
    rfl
  have e2 : exec P FL R { a with regs := ρ₃ } m
      (.mov .b64 (tmpReg (k₂ + 1)) (.mem { as with disp := as.disp + 8 })) = .ok (ρ₄, m) := by
    simp only [exec, readOp, Res.ok_bind, addrOf_disp_add FL _ as 8 (by decide) (hAs ρ₃ F₃)
      (by simp only [Int.reduceToNat]; omega), Int.reduceToNat, Res.ofOption_some, b64, loadBytes_ok hB1,
      Res.pure_eq, low_b64, setW_b64]
    rfl
  have e3 : exec P FL R { a with regs := ρ₄ } m
      (.mov .b64 (tmpReg (k₂ + 2)) (.mem { as with disp := as.disp + 16 })) = .ok (ρ₅, m) := by
    simp only [exec, readOp, Res.ok_bind, addrOf_disp_add FL _ as 16 (by decide) (hAs ρ₄ F₄)
      (by simp only [Int.reduceToNat]; omega), Int.reduceToNat, Res.ofOption_some, b64, loadBytes_ok hB2,
      Res.pure_eq, low_b64, setW_b64]
    rfl
  have r0 : ρ₅ (tmpReg k₂) = Mx.ofBytes B0 := by
    simp (disch := omega) only [ρ₅, ρ₄, ρ₃, set_tmp_same, set_tmp_other]
  have r1 : ρ₅ (tmpReg (k₂ + 1)) = Mx.ofBytes B1 := by
    simp (disch := omega) only [ρ₅, ρ₄, set_tmp_same, set_tmp_other]
  have r2 : ρ₅ (tmpReg (k₂ + 2)) = Mx.ofBytes B2 := by
    simp (disch := omega) only [ρ₅, set_tmp_same]
  have e4 : exec P FL R { a with regs := ρ₅ } m (.store .b64 ad (.reg (tmpReg k₂))) = .ok (ρ₅, n₁) := by
    simp only [exec, readOp, Res.ok_bind, hAd ρ₅ F₅, Res.ofOption_some, r0, bytesOf_ofBytes_b64 l0,
      storeBytes_ok hs₁, Res.pure_eq]
  have e5 : exec P FL R { a with regs := ρ₅ } n₁
      (.store .b64 { ad with disp := ad.disp + 8 } (.reg (tmpReg (k₂ + 1)))) = .ok (ρ₅, n₂) := by
    simp only [exec, readOp, Res.ok_bind, addrOf_disp_add FL _ ad 8 (by decide) (hAd ρ₅ F₅)
      (by simp only [Int.reduceToNat]; omega), Int.reduceToNat, Res.ofOption_some, r1, bytesOf_ofBytes_b64 l1,
      storeBytes_ok hs₂, Res.pure_eq]
  have e6 : exec P FL R { a with regs := ρ₅ } n₂
      (.store .b64 { ad with disp := ad.disp + 16 } (.reg (tmpReg (k₂ + 2)))) = .ok (ρ₅, m₁) := by
    simp only [exec, readOp, Res.ok_bind, addrOf_disp_add FL _ ad 16 (by decide) (hAd ρ₅ F₅)
      (by simp only [Int.reduceToNat]; omega), Int.reduceToNat, Res.ofOption_some, r2, bytesOf_ofBytes_b64 l2,
      storeBytes_ok hs₃, Res.pure_eq]
  refine ⟨ρ₅, ?_, (hf₁.trans (hf₂.trans F₅ hk₂ (by omega)) hk₁ (by omega)).regsHold h.regs⟩
  rw [List.append_assoc, execs_append he₁, execs_append he₂]
  simp only [vaCopyCode]
  rw [execs_cons_ok e1, execs_cons_ok e2, execs_cons_ok e3, execs_cons_ok e4, execs_cons_ok e5, execs_cons_ok e6]
  rfl

/-- **`va_arg`'s code**, where the flat `va_arg` runs: the address's
code, then `vaArgCode`. Its three loads are parts of the flat 24-byte
read (the object does not wrap, so each field's address modulo `2 ^ 64`
is its address); the mask arithmetic gives the flat source address and
the two fields' new values, whichever way the offset compares with its
limit; the two stores are the flat step's, in order; and the destination
is written last, after the stores' addresses are read. -/
theorem vaArg_flat (opt : List Rule) {m : FMem} {fa : Cfg.FAct} {a : Act} (h : ActRel fa a) {t : Sty}
    (x : Temp t) (p : Expr .ptr) (fn : Bool) {temps : FTemps} {m' : FMem}
    (hi : fa.instr FL R (fun x => !writable P FL a.heap x) m (.vaArg x p fn) = some (temps, m')) (k : Nat) :
    ∃ ρ', execs P FL R a m (selInstr opt fa.fn.va (.vaArg x p fn) k).1 = .ok (ρ', m') ∧
      RegsHold (ofFTemps temps) ρ' := by
  simp only [Cfg.FAct.instr, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.ite_none_right_eq_some, Option.some.injEq, Prod.mk.injEq] at hi
  obtain ⟨v, hv, hwrap, hd, hhd, bs, hbs, m₁, hs₁, m₂, hs₂, rfl, rfl⟩ := hi
  rw [selInstr_vaArg]
  obtain ⟨ρ₁, he₁, hf₁, hk₁, hh₁⟩ := tileHole_ok (P := P) (R := R) (ET opt) (.addr p) (tilerOK opt _)
    (m := m) h ⟨v, hv⟩ k
  rw [tileHole_addr] at he₁ hf₁ hk₁ hh₁
  dsimp only at he₁ hf₁ hk₁ hh₁
  generalize hsa : selAddr (ET opt) p k = sa at he₁ hf₁ hk₁ hh₁ ⊢
  obtain ⟨ia, ad, k₁⟩ := sa
  dsimp only at he₁ hf₁ hk₁ hh₁ ⊢
  have hA : ∀ ρ'', Frame k₁ (k₁ + 15) ρ₁ ρ'' → addrOf FL { a with regs := ρ'' } ad = some v.toNat :=
    fun ρ'' hf => hh₁ (k₁ + 15) ρ'' (by omega) hf v hv
  -- The class: the offset member, its limit and step, and the shift.
  unfold vaArgCode
  dsimp only
  simp only [Cfg.fvaArgStep] at hbs hs₁ hs₂
  generalize t.isFlt = sse at hbs hs₁ hs₂ ⊢
  have hoffI : (if sse = true then (4 : Int) else 0) = ((if sse = true then 4 else 0 : Nat) : Int) := by
    cases sse <;> rfl
  have hlim : (if sse = true then (160 : BitVec 64) else 40) = BitVec.ofNat 64 (if sse = true then 160 else 40) := by
    cases sse <;> rfl
  have hsh : (1 : BitVec 64) <<< shiftMask .b64 (if sse = true then 4 else 3) =
      BitVec.ofNat 64 (if sse = true then 16 else 8) := by
    cases sse <;> decide
  have hsh0 : (0 : BitVec 64) <<< shiftMask .b64 (if sse = true then 4 else 3) = 0 := by cases sse <;> decide
  have hoffN : (if sse = true then 4 else 0 : Nat) ≤ 4 := by cases sse <;> decide
  have hlimN : (if sse = true then 160 else 40 : Nat) ≤ 160 := by cases sse <;> decide
  have hstepN : (if sse = true then 16 else 8 : Nat) ≤ 16 := by cases sse <;> decide
  rw [hoffI, hlim]
  generalize (if sse = true then 4 else 0 : Nat) = offN at hoffN hbs hs₁ hs₂ ⊢
  generalize (if sse = true then 160 else 40 : Nat) = limN at hlimN hbs hs₁ hs₂ ⊢
  generalize (if sse = true then 16 else 8 : Nat) = stepN at hstepN hsh hbs hs₁ hs₂ ⊢
  -- The fields' bytes, parts of the 24 bytes read.
  have hGb := loadBytes_part hhd (i := offN) (j := 4) (by omega)
  have hOb := loadBytes_part hhd (i := 8) (j := 8) (by omega)
  have hRb := loadBytes_part hhd (i := 16) (j := 8) (by omega)
  generalize List.take 4 (List.drop offN hd) = Gb at hGb hbs hs₁ hs₂
  generalize List.take 8 (List.drop 8 hd) = Ob at hOb hbs hs₁ hs₂
  generalize List.take 8 (List.drop 16 hd) = Rb at hRb hbs hs₁ hs₂
  generalize (if sse = true then (4 : BitVec 64) else 3) = shv at hsh hsh0 ⊢
  -- The fields' values.
  have hGv : low .b32 (Mx.ofBytes Gb) = Flat.ofBytes 32 Gb := low_ofBytes (.int .b32 false) Gb
  have hOv : Mx.ofBytes Ob = Flat.ofBytes 64 Ob := rfl
  have hRv : Mx.ofBytes Rb = Flat.ofBytes 64 Rb := rfl
  generalize Flat.ofBytes 32 Gb = G at hbs hs₁ hs₂ hGv
  generalize Flat.ofBytes 64 Ob = O at hbs hs₁ hs₂ hOv
  generalize Flat.ofBytes 64 Rb = Rr at hbs hs₁ hs₂ hRv
  have hG32 : G.toNat < 2 ^ 32 := G.isLt
  -- The registers after each instruction (scratch `k₁ + j` written by the `j`th).
  let C : BitVec 64 := if decide (G.toNat ≤ limN) then 1 else 0
  let S : BitVec 64 := ((Rr + G.setWidth 64 - O) &&& -C) + O
  let C8 : BitVec 64 := C <<< shiftMask .b64 shv
  let N8 : BitVec 64 := (C ^^^ 1) <<< 3
  let ρ₂ := ρ₁.set (tmpReg k₁) (G.setWidth 64)
  let ρ₃ := ρ₂.set (tmpReg (k₁ + 1)) O
  let ρ₄ := ρ₃.set (tmpReg (k₁ + 2)) Rr
  let ρ₅ := ρ₄.set (tmpReg (k₁ + 3)) C
  let ρ₆ := ρ₅.set (tmpReg (k₁ + 4)) (-C)
  let ρ₇ := ρ₆.set (tmpReg (k₁ + 5)) (Rr + G.setWidth 64)
  let ρ₈ := ρ₇.set (tmpReg (k₁ + 6)) (Rr + G.setWidth 64 - O)
  let ρ₉ := ρ₈.set (tmpReg (k₁ + 7)) ((Rr + G.setWidth 64 - O) &&& -C)
  let ρ₁₀ := ρ₉.set (tmpReg (k₁ + 8)) S
  let ρ₁₁ := ρ₁₀.set (tmpReg (k₁ + 9)) ((low (width t) (Mx.ofBytes bs)).setWidth 64)
  let ρ₁₂ := ρ₁₁.set (tmpReg (k₁ + 10)) C8
  let G' : BitVec 64 := (low .b32 (G.setWidth 64) + low .b32 C8).setWidth 64
  let ρ₁₃ := ρ₁₂.set (tmpReg (k₁ + 11)) G'
  let ρ₁₄ := ρ₁₃.set (tmpReg (k₁ + 12)) (C ^^^ 1)
  let ρ₁₅ := ρ₁₄.set (tmpReg (k₁ + 13)) N8
  let ρ₁₆ := ρ₁₅.set (tmpReg (k₁ + 14)) (O + N8)
  have F₁ : Frame k₁ (k₁ + 15) ρ₁ ρ₁ := .refl _ _ _
  have F₂ : Frame k₁ (k₁ + 15) ρ₁ ρ₂ := F₁.set_in (by omega) (by omega) _
  have F₃ : Frame k₁ (k₁ + 15) ρ₁ ρ₃ := F₂.set_in (by omega) (by omega) _
  have F₄ : Frame k₁ (k₁ + 15) ρ₁ ρ₄ := F₃.set_in (by omega) (by omega) _
  have F₅ : Frame k₁ (k₁ + 15) ρ₁ ρ₅ := F₄.set_in (by omega) (by omega) _
  have F₆ : Frame k₁ (k₁ + 15) ρ₁ ρ₆ := F₅.set_in (by omega) (by omega) _
  have F₇ : Frame k₁ (k₁ + 15) ρ₁ ρ₇ := F₆.set_in (by omega) (by omega) _
  have F₈ : Frame k₁ (k₁ + 15) ρ₁ ρ₈ := F₇.set_in (by omega) (by omega) _
  have F₉ : Frame k₁ (k₁ + 15) ρ₁ ρ₉ := F₈.set_in (by omega) (by omega) _
  have F₁₀ : Frame k₁ (k₁ + 15) ρ₁ ρ₁₀ := F₉.set_in (by omega) (by omega) _
  have F₁₁ : Frame k₁ (k₁ + 15) ρ₁ ρ₁₁ := F₁₀.set_in (by omega) (by omega) _
  have F₁₂ : Frame k₁ (k₁ + 15) ρ₁ ρ₁₂ := F₁₁.set_in (by omega) (by omega) _
  have F₁₃ : Frame k₁ (k₁ + 15) ρ₁ ρ₁₃ := F₁₂.set_in (by omega) (by omega) _
  have F₁₄ : Frame k₁ (k₁ + 15) ρ₁ ρ₁₄ := F₁₃.set_in (by omega) (by omega) _
  have F₁₅ : Frame k₁ (k₁ + 15) ρ₁ ρ₁₅ := F₁₄.set_in (by omega) (by omega) _
  have F₁₆ : Frame k₁ (k₁ + 15) ρ₁ ρ₁₆ := F₁₅.set_in (by omega) (by omega) _
  -- The fields' addresses.
  have hAo : ∀ ρ'', Frame k₁ (k₁ + 15) ρ₁ ρ'' →
      addrOf FL { a with regs := ρ'' } { base := ad.base, index := ad.index, disp := ad.disp + (offN : Int) } =
        some (v.toNat + offN) := fun ρ'' hf => by
    have := addrOf_disp_add FL _ ad offN (by omega) (hA ρ'' hf) (by simp only [Int.toNat_natCast]; omega)
    simpa only [Int.toNat_natCast] using this
  have hA8 : ∀ ρ'', Frame k₁ (k₁ + 15) ρ₁ ρ'' →
      addrOf FL { a with regs := ρ'' } { base := ad.base, index := ad.index, disp := ad.disp + 8 } =
        some (v.toNat + 8) := fun ρ'' hf =>
    addrOf_disp_add FL _ ad 8 (by decide) (hA ρ'' hf) (by simp only [Int.reduceToNat]; omega)
  have hA16 : ∀ ρ'', Frame k₁ (k₁ + 15) ρ₁ ρ'' →
      addrOf FL { a with regs := ρ'' } { base := ad.base, index := ad.index, disp := ad.disp + 16 } =
        some (v.toNat + 16) := fun ρ'' hf =>
    addrOf_disp_add FL _ ad 16 (by decide) (hA ρ'' hf) (by simp only [Int.reduceToNat]; omega)
  have b32 : Bits.b32.bytes = 4 := rfl
  have b64 : Bits.b64.bytes = 8 := rfl
  -- Each instruction's step.
  have e1 : exec P FL R { a with regs := ρ₁ } m
      (.mov .b32 (tmpReg k₁) (.mem { base := ad.base, index := ad.index, disp := ad.disp + (offN : Int) })) =
      .ok (ρ₂, m) := by
    simp only [exec, readOp, Res.ok_bind, hAo ρ₁ F₁, Res.ofOption_some, b32, loadBytes_ok hGb, Res.pure_eq, hGv]
    rfl
  have e2 : exec P FL R { a with regs := ρ₂ } m
      (.mov .b64 (tmpReg (k₁ + 1)) (.mem { base := ad.base, index := ad.index, disp := ad.disp + 8 })) =
      .ok (ρ₃, m) := by
    simp only [exec, readOp, Res.ok_bind, hA8 ρ₂ F₂, Res.ofOption_some, b64, loadBytes_ok hOb, Res.pure_eq, hOv,
      low_b64, setW_b64]
    rfl
  have e3 : exec P FL R { a with regs := ρ₃ } m
      (.mov .b64 (tmpReg (k₁ + 2)) (.mem { base := ad.base, index := ad.index, disp := ad.disp + 16 })) =
      .ok (ρ₄, m) := by
    simp only [exec, readOp, Res.ok_bind, hA16 ρ₃ F₃, Res.ofOption_some, b64, loadBytes_ok hRb, Res.pure_eq, hRv,
      low_b64, setW_b64]
    rfl
  have e4 : exec P FL R { a with regs := ρ₄ } m
      (.setcc .b64 .be (tmpReg (k₁ + 3)) (tmpReg k₁) (.imm (BitVec.ofNat 64 limN))) = .ok (ρ₅, m) := by
    have l : ρ₄ (tmpReg k₁) = G.setWidth 64 := by
      simp (disch := omega) only [ρ₄, ρ₃, ρ₂, set_tmp_same, set_tmp_other]
    have hcb : Cond.eval (w := .b64) .be (low .b64 (G.setWidth 64)) (low .b64 (BitVec.ofNat 64 limN)) =
        decide (G.toNat ≤ limN) := by
      show decide ((G.setWidth 64).toNat ≤ (BitVec.ofNat 64 limN).toNat) = _
      rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    have hc : (if decide (G.toNat ≤ limN) = true then (1 : BitVec Bits.b32.n) else 0).setWidth 64 = C := by
      simp only [C]; split <;> rfl
    simp only [exec, readOp, Res.ok_bind, Res.pure_eq, l, Regs.setW, hcb, hc]
    rfl
  have e5 : exec P FL R { a with regs := ρ₅ } m (.neg .b64 (tmpReg (k₁ + 4)) (tmpReg (k₁ + 3))) = .ok (ρ₆, m) := by
    have l : ρ₅ (tmpReg (k₁ + 3)) = C := by
      simp (disch := omega) only [ρ₅, set_tmp_same]
    simp only [exec, Res.pure_eq, l, low_b64]
    rfl
  have e6 : exec P FL R { a with regs := ρ₆ } m (.alu .add .b64 (tmpReg (k₁ + 5)) (tmpReg (k₁ + 2)) (.reg (tmpReg k₁))) =
      .ok (ρ₇, m) := by
    have l1 : ρ₆ (tmpReg (k₁ + 2)) = Rr := by
      simp (disch := omega) only [ρ₆, ρ₅, ρ₄, set_tmp_same, set_tmp_other]
    have l2 : ρ₆ (tmpReg k₁) = G.setWidth 64 := by
      simp (disch := omega) only [ρ₆, ρ₅, ρ₄, ρ₃, ρ₂, set_tmp_same, set_tmp_other]
    simp only [exec, readOp, Res.ok_bind, Res.pure_eq, l1, l2, low_b64, Alu.eval]
    rfl
  have e7 : exec P FL R { a with regs := ρ₇ } m
      (.alu .sub .b64 (tmpReg (k₁ + 6)) (tmpReg (k₁ + 5)) (.reg (tmpReg (k₁ + 1)))) = .ok (ρ₈, m) := by
    have l1 : ρ₇ (tmpReg (k₁ + 5)) = Rr + G.setWidth 64 := by
      simp (disch := omega) only [ρ₇, set_tmp_same]
    have l2 : ρ₇ (tmpReg (k₁ + 1)) = O := by
      simp (disch := omega) only [ρ₇, ρ₆, ρ₅, ρ₄, ρ₃, set_tmp_same, set_tmp_other]
    simp only [exec, readOp, Res.ok_bind, Res.pure_eq, l1, l2, low_b64, Alu.eval]
    rfl
  have e8 : exec P FL R { a with regs := ρ₈ } m
      (.alu .and .b64 (tmpReg (k₁ + 7)) (tmpReg (k₁ + 6)) (.reg (tmpReg (k₁ + 4)))) = .ok (ρ₉, m) := by
    have l1 : ρ₈ (tmpReg (k₁ + 6)) = Rr + G.setWidth 64 - O := by
      simp (disch := omega) only [ρ₈, set_tmp_same]
    have l2 : ρ₈ (tmpReg (k₁ + 4)) = -C := by
      simp (disch := omega) only [ρ₈, ρ₇, ρ₆, set_tmp_same, set_tmp_other]
    simp only [exec, readOp, Res.ok_bind, Res.pure_eq, l1, l2, low_b64, Alu.eval]
    rfl
  have e9 : exec P FL R { a with regs := ρ₉ } m
      (.alu .add .b64 (tmpReg (k₁ + 8)) (tmpReg (k₁ + 7)) (.reg (tmpReg (k₁ + 1)))) = .ok (ρ₁₀, m) := by
    have l1 : ρ₉ (tmpReg (k₁ + 7)) = (Rr + G.setWidth 64 - O) &&& -C := by
      simp (disch := omega) only [ρ₉, set_tmp_same]
    have l2 : ρ₉ (tmpReg (k₁ + 1)) = O := by
      simp (disch := omega) only [ρ₉, ρ₈, ρ₇, ρ₆, ρ₅, ρ₄, ρ₃, set_tmp_same, set_tmp_other]
    simp only [exec, readOp, Res.ok_bind, Res.pure_eq, l1, l2, low_b64, Alu.eval]
    rfl
  -- The source address: `reg_save_area + gp_offset` (or `fp_offset`) in range, else `overflow_arg_area`.
  have hsrc : (if decide (G.toNat ≤ limN) = true then (Rr + BitVec.ofNat 64 G.toNat).toNat else O.toNat) =
      S.toNat := by
    simp only [S, C]
    by_cases hin : G.toNat ≤ limN
    · have h1 : (-1 : BitVec 64) = BitVec.allOnes 64 := by decide
      simp only [hin, decide_true, ↓reduceIte, h1, BitVec.and_allOnes, BitVec.sub_add_cancel, BitVec.ofNat_toNat]
    · simp [hin]
  rw [hsrc, ← width_bytes] at hbs
  have e10 : exec P FL R { a with regs := ρ₁₀ } m
      (.mov (width t) (tmpReg (k₁ + 9)) (.mem { base := .reg (tmpReg (k₁ + 8)) })) = .ok (ρ₁₁, m) := by
    have l : ρ₁₀ (tmpReg (k₁ + 8)) = S := by
      simp (disch := omega) only [ρ₁₀, set_tmp_same]
    have hAs : addrOf FL { a with regs := ρ₁₀ } { base := .reg (tmpReg (k₁ + 8)) } = some S.toNat :=
      addrOf_plain FL _ _ (by simp only [baseVal, l])
    simp only [exec, readOp, Res.ok_bind, hAs, Res.ofOption_some, loadBytes_ok hbs, Res.pure_eq]
    rfl
  have e11 : exec P FL R { a with regs := ρ₁₁ } m (.shift .shl .b64 (tmpReg (k₁ + 10)) (tmpReg (k₁ + 3)) (.imm shv)) =
      .ok (ρ₁₂, m) := by
    have l : ρ₁₁ (tmpReg (k₁ + 3)) = C := by
      simp (disch := omega) only [ρ₁₁, ρ₁₀, ρ₉, ρ₈, ρ₇, ρ₆, ρ₅, set_tmp_same, set_tmp_other]
    simp only [exec, readOp, Res.ok_bind, Res.pure_eq, l, low_b64, ShiftOp.eval]
    rfl
  have e12 : exec P FL R { a with regs := ρ₁₂ } m
      (.alu .add .b32 (tmpReg (k₁ + 11)) (tmpReg k₁) (.reg (tmpReg (k₁ + 10)))) = .ok (ρ₁₃, m) := by
    have l1 : ρ₁₂ (tmpReg k₁) = G.setWidth 64 := by
      simp (disch := omega) only [ρ₁₂, ρ₁₁, ρ₁₀, ρ₉, ρ₈, ρ₇, ρ₆, ρ₅, ρ₄, ρ₃, ρ₂, set_tmp_same, set_tmp_other]
    have l2 : ρ₁₂ (tmpReg (k₁ + 10)) = C8 := by
      simp (disch := omega) only [ρ₁₂, set_tmp_same]
    simp only [exec, readOp, Res.ok_bind, Res.pure_eq, l1, l2, Alu.eval]
    rfl
  -- The offset's new value: moved past the argument in range, else its own.
  have hb1 : Mx.bytesOf .b32 G' =
      Flat.bytesOf (BitVec.ofNat 32 (if decide (G.toNat ≤ limN) = true then G.toNat + stepN else G.toNat)) 4 := by
    refine bytesOf_low (.int .b32 false) G' _ ?_
    simp only [G', C8, C]
    by_cases hin : G.toNat ≤ limN
    · simp only [hin, decide_true, ↓reduceIte, hsh]
      show ((((G.setWidth 64).setWidth 32 + (BitVec.ofNat 64 stepN).setWidth 32 : BitVec 32)).setWidth 64).setWidth 32 =
        BitVec.ofNat 32 (G.toNat + stepN)
      apply BitVec.eq_of_toNat_eq
      simp
    · simp only [hin, decide_false, Bool.false_eq_true, ↓reduceIte, hsh0]
      show ((((G.setWidth 64).setWidth 32 + (0 : BitVec 64).setWidth 32 : BitVec 32)).setWidth 64).setWidth 32 =
        BitVec.ofNat 32 G.toNat
      simp
  have e13 : exec P FL R { a with regs := ρ₁₃ } m
      (.store .b32 { base := ad.base, index := ad.index, disp := ad.disp + (offN : Int) } (.reg (tmpReg (k₁ + 11)))) =
      .ok (ρ₁₃, m₁) := by
    have l : ρ₁₃ (tmpReg (k₁ + 11)) = G' := by
      simp (disch := omega) only [ρ₁₃, set_tmp_same]
    rw [← hb1] at hs₁
    simp only [exec, readOp, Res.ok_bind, l, hAo ρ₁₃ F₁₃, Res.ofOption_some, storeBytes_ok hs₁, Res.pure_eq]
  have e14 : exec P FL R { a with regs := ρ₁₃ } m₁ (.alu .xor .b64 (tmpReg (k₁ + 12)) (tmpReg (k₁ + 3)) (.imm 1)) =
      .ok (ρ₁₄, m₁) := by
    have l : ρ₁₃ (tmpReg (k₁ + 3)) = C := by
      simp (disch := omega) only [ρ₁₃, ρ₁₂, ρ₁₁, ρ₁₀, ρ₉, ρ₈, ρ₇, ρ₆, ρ₅, set_tmp_same, set_tmp_other]
    simp only [exec, readOp, Res.ok_bind, Res.pure_eq, l, low_b64, Alu.eval]
    rfl
  have e15 : exec P FL R { a with regs := ρ₁₄ } m₁ (.shift .shl .b64 (tmpReg (k₁ + 13)) (tmpReg (k₁ + 12)) (.imm 3)) =
      .ok (ρ₁₅, m₁) := by
    have l : ρ₁₄ (tmpReg (k₁ + 12)) = C ^^^ 1 := by
      simp (disch := omega) only [ρ₁₄, set_tmp_same]
    have h3 : shiftMask .b64 3 = 3 := by decide
    simp only [exec, readOp, Res.ok_bind, Res.pure_eq, l, low_b64, ShiftOp.eval, h3]
    rfl
  have e16 : exec P FL R { a with regs := ρ₁₅ } m₁
      (.alu .add .b64 (tmpReg (k₁ + 14)) (tmpReg (k₁ + 1)) (.reg (tmpReg (k₁ + 13)))) = .ok (ρ₁₆, m₁) := by
    have l1 : ρ₁₅ (tmpReg (k₁ + 1)) = O := by
      simp (disch := omega) only [ρ₁₅, ρ₁₄, ρ₁₃, ρ₁₂, ρ₁₁, ρ₁₀, ρ₉, ρ₈, ρ₇, ρ₆, ρ₅, ρ₄, ρ₃, set_tmp_same,
        set_tmp_other]
    have l2 : ρ₁₅ (tmpReg (k₁ + 13)) = N8 := by
      simp (disch := omega) only [ρ₁₅, set_tmp_same]
    simp only [exec, readOp, Res.ok_bind, Res.pure_eq, l1, l2, low_b64, Alu.eval]
    rfl
  -- `overflow_arg_area`'s new value: its own in range, else moved past the argument.
  have hb2 : Mx.bytesOf .b64 (O + N8) =
      Flat.bytesOf (if decide (G.toNat ≤ limN) = true then O else O + 8) 8 := by
    rw [bytesOf_b64]
    congr 1
    simp only [N8, C]
    by_cases hin : G.toNat ≤ limN
    · simp [hin]
    · have : (((0 : BitVec 64) ^^^ 1) <<< 3) = 8 := by decide
      simp only [hin, decide_false, Bool.false_eq_true, ↓reduceIte, this]
  have e17 : exec P FL R { a with regs := ρ₁₆ } m₁
      (.store .b64 { base := ad.base, index := ad.index, disp := ad.disp + 8 } (.reg (tmpReg (k₁ + 14)))) =
      .ok (ρ₁₆, m₂) := by
    have l : ρ₁₆ (tmpReg (k₁ + 14)) = O + N8 := by
      simp (disch := omega) only [ρ₁₆, set_tmp_same]
    rw [← hb2] at hs₂
    simp only [exec, readOp, Res.ok_bind, l, hA8 ρ₁₆ F₁₆, Res.ofOption_some, storeBytes_ok hs₂, Res.pure_eq]
  have l9 : ρ₁₆ (tmpReg (k₁ + 9)) = (low (width t) (Mx.ofBytes bs)).setWidth 64 := by
    simp (disch := omega) only [ρ₁₆, ρ₁₅, ρ₁₄, ρ₁₃, ρ₁₂, ρ₁₁, set_tmp_same, set_tmp_other]
  have e18 : exec P FL R { a with regs := ρ₁₆ } m₂ (.mov (width t) (tempReg x) (.reg (tmpReg (k₁ + 9)))) =
      .ok (ρ₁₆.setW (width t) (tempReg x) (toW (Flat.ofBytes t.width bs)), m₂) := by
    simp only [exec, readOp, Res.ok_bind, Res.pure_eq, l9]
    rw [show low (width t) ((low (width t) (Mx.ofBytes bs)).setWidth 64) = low (width t) (Mx.ofBytes bs) from
      setWidth_setWidth_64 (Bits.n_le _) _, low_ofBytes]
  refine ⟨ρ₁₆.setW (width t) (tempReg x) (toW (Flat.ofBytes t.width bs)), ?_,
    RegsHold.setFlat ((hf₁.trans F₁₆ hk₁ (by omega)).regsHold h.regs) x _⟩
  rw [execs_append he₁]
  rw [execs_cons_ok e1, execs_cons_ok e2, execs_cons_ok e3, execs_cons_ok e4, execs_cons_ok e5, execs_cons_ok e6,
    execs_cons_ok e7, execs_cons_ok e8, execs_cons_ok e9, execs_cons_ok e10, execs_cons_ok e11, execs_cons_ok e12,
    execs_cons_ok e13, execs_cons_ok e14, execs_cons_ok e15, execs_cons_ok e16, execs_cons_ok e17,
    execs_cons_ok e18]
  rfl

/-- Every instruction that `FAct.instr` runs (not a call, not a volatile
access): the flat result is the tile's, in the activation's function
(`va_start`'s code is given the function's variadic offsets). -/
theorem selInstr_flat (opt : List Rule) {m : FMem} {fa : Cfg.FAct} {a : Act} (h : ActRel fa a) (i : IR.Instr)
    (hs : Legal i) {temps : FTemps} {m' : FMem}
    (hi : fa.instr FL R (fun x => !writable P FL a.heap x) m i = some (temps, m')) (k : Nat) :
    ∃ ρ', execs P FL R a m (selInstr opt fa.fn.va i k).1 = .ok (ρ', m') ∧ RegsHold (ofFTemps temps) ρ' := by
  cases i with
  | call | vload | vstore => simp [Cfg.FAct.instr] at hi
  | vaStart p => exact vaStart_flat opt h p hi k
  | vaArg x p fn => exact vaArg_flat opt h x p fn hi k
  | vaEnd p =>
    simp only [Cfg.FAct.instr, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hi
    obtain ⟨rfl, rfl⟩ := hi
    exact ⟨a.regs, rfl, h.regs⟩
  | vaCopy d s => exact vaCopy_flat opt h d s hi k
  | aload | astore | armw | afence | asfence => exact hs.elim
  | _ => rw [selInstr_tile opt _ (fun _ _ _ _ h => by cases h) rfl rfl rfl]; exact tileInstr_flat opt h _ hs rfl hi k

/-- A straight-line instruction's tile is never empty (but for milestone
9's dynamic pointer arithmetic, refused by `ShapeExtra` until its PR 5,
and the bit-field accesses, refused until BF-2 (docs/design/BITFIELDS.md),
whose rule emits no code; the varargs builtins and the atomic operations
are `selInstr`'s own). -/
theorem tileInstr_ne_nil (opt : List Rule) (i : IR.Instr) (hi : ∀ dst f sig args, i ≠ .call dst f sig args)
    (hv : Cfg.isVol i = false) (hd : i.isDyn = false) (ha : i.isAtomic = false) (hbf : i.isBf = false)
    (hva : i.isVa = false)
    (k : Nat) :
    (tileInstr opt i k).1 ≠ [] := by
  unfold tileInstr
  split
  · rename_i s hsig
    dsimp only
    generalize ipick opt i s hsig = p
    intro he
    exact p.rule.code_ne_nil (matchI_instr p.hmatch) _ _ _ _
      (List.map_eq_nil_iff.1 (List.append_eq_nil_iff.1 he).2)
  · rename_i f hsig
    cases i <;> simp only [sigOf, reduceCtorEq] at hsig
    all_goals first
      | exact absurd rfl (hi _ _ _ _)
      | (simp [IR.Instr.isDyn] at hd; done)
      | (simp [IR.Instr.isAtomic] at ha; done)
      | (simp [IR.Instr.isBf] at hbf; done)
      | (simp [IR.Instr.isVa] at hva; done)
      | cases hv

/-- The code of an instruction other than an atomic operation (whose
step is `Select.item_atom`'s) is never empty (but for milestone 9's
dynamic pointer arithmetic and the bit-field accesses, as
`tileInstr_ne_nil`, `va_end`, which has no code, and
`va_start` in a function that is not variadic, where the flat
`va_start` is undefined). -/
theorem selInstr_ne_nil (opt : List Rule) (va : VaOffs) (i : IR.Instr) (hd : i.isDyn = false)
    (ha : i.isAtomic = false) (hbf : i.isBf = false) (hvs : ∀ p, i = .vaStart p → va.isSome = true)
    (hve : ∀ p, i ≠ .vaEnd p)
    (k : Nat) :
    (selInstr opt va i k).1 ≠ [] := by
  cases i with
  | call dst f sig args =>
    cases f
    · rw [selInstr_direct]; exact List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
    · rw [selInstr_indirect]; exact List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
  | vload => rw [selInstr_vload]; exact List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
  | vstore => rw [selInstr_vstore]; exact List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
  | ptrAddDyn | ptrDiffDyn => simp [IR.Instr.isDyn] at hd
  | aload | astore | armw | afence | asfence => simp [IR.Instr.isAtomic] at ha
  | bfload | bfstore => simp [IR.Instr.isBf] at hbf
  | vaArg => rw [selInstr_vaArg]; exact List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
  | vaStart p =>
    obtain ⟨⟨gp, fp, o⟩, hv⟩ := Option.isSome_iff_exists.mp (hvs p rfl)
    rw [selInstr_vaStart, hv]
    exact List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
  | vaEnd p => exact absurd rfl (hve p)
  | vaCopy => rw [selInstr_vaCopy]; exact List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
  | _ => rw [selInstr_tile opt va (fun _ _ _ _ h => by cases h) rfl rfl rfl]
         exact tileInstr_ne_nil opt _ (fun _ _ _ _ h => by cases h) rfl hd ha hbf rfl k

end VerifiedCC.Backend.X64.Select
