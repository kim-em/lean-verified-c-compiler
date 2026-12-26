/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Opt.PromoteEntry

/-!
# Slot promotion's invariant: the claims through a step (M3-c-2b)

docs/design/OPT.md, section 3.3 (M3). `ClaimsAt` (`Proof/Opt/PromoteInv.lean`):
at an activation's point, every claimed temporary whose definition site
is in scope (`DefIn`) holds a determinate value. A step keeps it
(`Proof.Opt.claims_spec`'s justification of each claim, with SSA form
of the non-floating temporaries, `Cfg.SsaIntF`):

* at a function's entry no claimed temporary is in scope: the entry
  block has no parameters (`Cfg.FuncOk`) and the temp entry parameter is
  never claimed (`claimsAt_entry`);
* an instruction changes only its destinations, which come into scope
  after it (`claimsAt_next`); a claimed destination's value is
  determinate (`claims_new_op`): a `set` of a certified expression, a
  replaced load of a candidate whose `det` bit holds (`CandOK`), a
  pointer instruction's result;
* an edge brings its target's parameters into scope, a claimed one
  given a certified argument (`edgeDetOk`); a definition in scope at the
  target in a block other than the target, dominating it, was in scope
  at the end of the source (`claimsAt_edge`).

A claimed temporary read at a reachable point has its definition in
scope there (`defIn_of_use`: its site is in a block, `claims_temps`,
and dominates the use).
-/

namespace VerifiedCC.Proof.Opt.Promote

open VerifiedCC.C VerifiedCC.IR VerifiedCC.IR.Cfg
open VerifiedCC.Compile.Opt (selection Sel Cand candTab stepC claimed promT detE Claims selOk)
open VerifiedCC.Proof.Opt (proj SState Determ step1)

theorem selection_claimed {f : Func} {x : ATemp} (h : claimed (selection f).claims x = true) :
    selOk f (selection f) Compile.Opt.parPm = true := by
  unfold selection at h ⊢
  simp only at h ⊢
  split at h
  · next h' => rw [ite_eq_left_iff.mpr (fun h2 => absurd h' h2)]; exact h'
  · simp [claimed] at h

theorem claimed_facts {f : Func} {x : ATemp} (h : claimed (selection f).claims x = true) :
    x.1.isFlt = false ∧ (∃ lb ∈ f.blocks, x ∈ lb.2.params ∨ ∃ i ∈ lb.2.body, x ∈ i.defs) ∧ f.resParam ≠ some x :=
  Proof.Opt.claims_temps (selection_claimed h) h

/-- **A claimed temporary read at a reachable point has its definition
in scope there.** -/
theorem defIn_of_use {f : Func} (hs : SsaIntF f) {l : IR.Label} (hr : Reachable f l) {x : ATemp}
    (hx : claimed (selection f).claims x = true) {i : Nat} (hu : UseAt f x l i) : DefIn f x l i := by
  obtain ⟨hnf, ⟨lb, hlb, hd⟩, -⟩ := claimed_facts hx
  have hblk := Func.block_of_mem hs.ok.labels hlb
  rcases hd with hp | ⟨ins, hins, hxd⟩
  · have hdef : DefAt f x lb.1 none := ⟨lb.2, hblk, .inl hp⟩
    rcases hs.dom x l i lb.1 none hnf hr hu hdef with ⟨e, -⟩ | ⟨-, hdom⟩
    · exact ⟨lb.1, none, hdef, .inl e⟩
    · exact ⟨lb.1, none, hdef, .inr hdom⟩
  · obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hins
    have hdef : DefAt f x lb.1 (some j) := ⟨lb.2, hblk, ins, hj, hxd⟩
    rcases hs.dom x l i lb.1 (some j) hnf hr hu hdef with ⟨e, hb⟩ | ⟨hne, hdom⟩
    · exact ⟨lb.1, some j, hdef, .inl ⟨e, hb⟩⟩
    · exact ⟨lb.1, some j, hdef, .inr ⟨hne, hdom⟩⟩

/-- The claimed temporaries an expression reads at a point where the
claims hold are determinate. -/
theorem claims_expr {a : Cfg.Act} (hs : SsaIntF a.fn) {l : IR.Label} (hr : Reachable a.fn l) {i : Nat}
    (hC : ClaimsAt a l i) {t : Sty} (e : Expr t) (hu : ∀ y ∈ exprVars e, UseAt a.fn y l i) :
    ∀ x : Temp t, e = .temp x → claimed (selection a.fn).claims ⟨t, x⟩ = true → Determ (a.temps ⟨t, x⟩) := by
  intro x hx hc
  subst hx
  exact hC _ hc (defIn_of_use hs hr hc (hu _ (by simp [exprVars])))

/-! ### The entry -/

/-- **No claimed temporary is in scope at a function's entry.** -/
theorem claimsAt_entry {a : Cfg.Act} (hok : FuncOk a.fn) : ClaimsAt a a.fn.entry 0 := by
  intro x hx ⟨l', j, hdef, hsc⟩
  have hl' : l' = a.fn.entry := by
    cases j with
    | some j =>
      rcases hsc with ⟨_, hj⟩ | ⟨hne, hd⟩
      · exact absurd hj (Nat.not_lt_zero _)
      · exact absurd (List.mem_singleton.mp (hd _ .refl)) hne
    | none =>
      rcases hsc with e | hd
      · exact e
      · exact List.mem_singleton.mp (hd _ .refl)
  subst hl'
  cases j with
  | some j =>
    rcases hsc with ⟨_, hj⟩ | ⟨hne, _⟩
    · exact absurd hj (Nat.not_lt_zero _)
    · exact absurd rfl hne
  | none =>
    obtain ⟨b, hb, hp | ⟨-, hr⟩⟩ := hdef
    · obtain ⟨b', hb', hnil⟩ := hok.entry
      rw [hb] at hb'; cases hb'
      rw [hnil] at hp; cases hp
    · exact absurd hr (claimed_facts hx).2.2

/-! ### An instruction -/

/-- **An instruction keeps the claims**, given that it changes only its
destinations and gives a claimed one a determinate value. -/
theorem claimsAt_next {a a' : Cfg.Act} (hf : a'.fn = a.fn) {l : IR.Label} {blk : Cfg.Block}
    (hb : a.fn.block l = some blk) {i : Nat} {ins : Inst} (hi : blk.body[i]? = some ins) (h : ClaimsAt a l i)
    (hfr : ∀ y, y ∉ ins.defs → a'.temps y = a.temps y)
    (hnew : ∀ x ∈ ins.defs, claimed (selection a.fn).claims x = true → Determ (a'.temps x)) :
    ClaimsAt a' l (i + 1) := by
  unfold ClaimsAt
  rw [hf]
  intro x hx hd
  by_cases hxd : x ∈ ins.defs
  · exact hnew x hxd hx
  · rw [hfr x hxd]
    refine h x hx ?_
    obtain ⟨l', j, hdef, hsc⟩ := hd
    refine ⟨l', j, hdef, ?_⟩
    cases j with
    | none => exact hsc
    | some j =>
      rcases hsc with ⟨rfl, hj⟩ | ⟨hne, hdom⟩
      · refine .inl ⟨rfl, ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
        · exact hj
        · obtain ⟨b', hb', ins', hi', hx'⟩ := hdef
          rw [hb] at hb'; cases hb'
          rw [hi] at hi'; cases hi'
          exact absurd hx' hxd
      · exact .inr ⟨hne, hdom⟩

theorem split_at {α : Type} {l : List α} {i : Nat} {x : α} (h : l[i]? = some x) :
    l = l.take i ++ x :: l.drop (i + 1) := by
  conv => lhs; rw [← List.take_append_drop i l]
  rw [List.drop_eq_getElem_cons (List.getElem?_eq_some_iff.mp h).1]
  congr 2
  exact (List.getElem?_eq_some_iff.mp h).2

theorem determ_roundVal {t : Sty} {v : Val} (h : Determ v) : Determ (Proof.Opt.roundVal t v) := by
  rcases h with ⟨n, rfl⟩ | h
  · cases t <;> simp [Proof.Opt.roundVal, Determ]
  · cases t <;> rcases h with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp [Proof.Opt.roundVal, Determ]

theorem accessTy_nf {d : SlotDecl} {t : Sty} (h : Compile.Opt.accessTy d t = true) : t.isFlt = false := by
  cases t <;> simp_all [Compile.Opt.accessTy, Sty.isFlt]

section
variable {gs : List Cfg.Unit}

/-- **A claimed destination's value is determinate**, after an
instruction at a point where the claims and the candidates' facts hold. -/
theorem claims_new_op {a : Cfg.Act} (hs : SsaIntF a.fn) {l : IR.Label} (hr : Reachable a.fn l) {blk : Cfg.Block}
    (hb : a.fn.block l = some blk) {i : Nat} {ins : IR.Instr} (hi : blk.body[i]? = some (.op ins))
    {m m' : Mem} {ρ' : Cfg.Temps} (hI : InstrStep (a.ctx gs) a.temps ins m ρ' m') (hC : ClaimsAt a l i)
    {ρt : Cfg.Temps} (hF : FlowAt m a ρt l i) :
    ∀ x ∈ (Inst.op ins).defs, claimed (selection a.fn).claims x = true → Determ (ρ' x) := by
  intro x hx hc
  have hsel := selection_claimed hc
  have hlb : (l, blk) ∈ a.fn.blocks := Func.block_mem hb
  have hok := (Proof.Opt.claims_spec hsel (l, blk) hlb).2 _ _ _ (split_at hi)
  have huse : ∀ y ∈ (Inst.op ins).uses, UseAt a.fn y l i := fun y hy => ⟨blk, hb, .inl ⟨_, hi, hy⟩⟩
  cases hI with
  | @set t x' e v m₀ he =>
    simp only [Inst.defs, instrDef, Option.toList_some, List.mem_singleton] at hx
    subst hx
    simp only [Compile.Opt.defOk, hc, Bool.not_true, Bool.false_or] at hok
    rw [Proof.Ssa.set_eq]
    exact Proof.Opt.eval_determ e (claims_expr hs hr hC e fun y hy => huse y (by simpa [Inst.uses, instrUses] using hy))
      hok he
  | @load t x' p al ch m₀ q b off m₁ v hp hL _ =>
    simp only [Inst.defs, instrDef, Option.toList_some, List.mem_singleton] at hx
    subst hx
    rw [Proof.Ssa.set_eq]
    cases p with
    | slot s =>
      simp only [Compile.Opt.defOk, hc, Bool.not_true, Bool.false_or] at hok
      unfold Compile.Opt.replaceable at hok
      split at hok
      · next c hCs =>
        simp only [Bool.and_eq_true] at hok
        obtain ⟨hmem, rfl⟩ := Proof.Opt.candTab_get hCs
        obtain ⟨blk', hb', hF⟩ := hF
        rw [hb] at hb'; cases hb'
        obtain ⟨b₀, v₀, hb₀, -, ⟨hdv, bk, bs, hbk, he, hg⟩, -⟩ := (hF c hmem).det hok.2
        obtain ⟨b₁, hb₁, rfl⟩ := eval_slot hp
        have hb₁' : a.slots c.slot = some b₁ := hb₁
        rw [hb₀] at hb₁'; cases hb₁'
        -- The load is the candidate's access, at its type.
        have hin : Inst.op (.load x' (.slot c.slot) al ch) ∈ blk.body := List.mem_of_getElem? hi
        rcases (Proof.Opt.occ_spec hsel hCs (l, blk) hlb).2 _ hin with h0 | ⟨ins', al', he', hacc, -⟩
        · simp [Compile.Opt.instCount, Compile.Opt.instrCount, Compile.Opt.slotCount] at h0
        · cases he'
          simp only [Compile.Opt.access, true_and] at hacc
          split at hacc
          · next hk =>
            simp only [Option.some.injEq, Prod.mk.injEq] at hacc
            obtain ⟨rfl, rfl⟩ := hacc
            have hnf := accessTy_nf (Proof.Opt.cand_specP hsel hCs).2.2.2.2.2.2
            have hq : ∀ b₁ b₂ i s, (Ptr.blk b₀ 0 .whole) ≠ .amb b₁ b₂ i s := fun _ _ _ _ e => by cases e
            refine determ_roundVal (t := c.ty) (v := v₀) hdv |> fun hd => ?_
            rcases hk with rfl | rfl
            · obtain ⟨rfl, rfl⟩ := load_slot_at hL
              rw [(Proof.Opt.load_roundTrip hnf hdv he hq hbk hg hL).2]; exact hd
            · obtain ⟨m₂, v₁, hl₀⟩ := Mem.LoadV.toLoad hL
              obtain ⟨rfl, rfl⟩ := load_slot_at hl₀
              rw [(Proof.Opt.loadV_roundTrip hnf hdv he hq hbk hg hL).2]; exact hd
          · cases hacc
      · cases hok
    | _ => simp [Compile.Opt.defOk, Inst.defs, instrDef, hc] at hok
  | _ =>
    (simp only [Inst.defs, instrDef, Option.toList_some, Option.toList_none, List.mem_singleton,
      List.not_mem_nil] at hx) <;> subst hx <;>
    first
    | (simp [Proof.Ssa.set_eq, Determ]; done)
    | simp [Compile.Opt.defOk, Inst.defs, instrDef, hc] at hok

/-! ### An edge -/

theorem mapM_zip {α β γ : Type} {f : β → Option γ} :
    ∀ {es : List β} {ps : List α} {vs : List γ}, es.mapM f = some vs →
      ∀ p v, (p, v) ∈ ps.zip vs → ∃ e, (p, e) ∈ ps.zip es ∧ f e = some v
  | [], ps, vs, h, p, v, hm => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h; simp at hm
  | e :: es, ps, vs, h, p, v, hm => by
    simp only [List.mapM_cons, Option.pure_def, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.some.injEq] at h
    obtain ⟨w, hw, ws, hws, rfl⟩ := h
    cases ps with
    | nil => simp at hm
    | cons p' ps =>
      simp only [List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at hm ⊢
      rcases hm with ⟨rfl, rfl⟩ | hm
      · exact ⟨e, .inl ⟨rfl, rfl⟩, hw⟩
      · obtain ⟨e', h1, h2⟩ := mapM_zip hws p v hm
        exact ⟨e', .inr h1, h2⟩

theorem edge_uses {t : Term} {e : Edge} (he : e ∈ t.edges) {y : ATemp} (hy : y ∈ e.uses) : y ∈ t.uses := by
  cases t with
  | jump e' => simp only [Term.edges, List.mem_singleton] at he; subst he; exact hy
  | branch c t f =>
    simp only [Term.edges, List.mem_cons, List.not_mem_nil, or_false] at he
    simp only [Term.uses, List.mem_append]
    rcases he with rfl | rfl
    · exact .inl (.inr hy)
    · exact .inr hy
  | ret => simp [Term.edges] at he
  | trap => simp [Term.edges] at he

/-- **An edge keeps the claims**: its target's claimed parameters are
given certified arguments, and a claimed definition in scope at the
target outside it (in a block strictly dominating it) was in scope at
the end of the source. -/
theorem claimsAt_edge {a a' : Cfg.Act} (hs : SsaIntF a.fn) {l : IR.Label} (hr : Reachable a.fn l) {blk : Cfg.Block}
    (hb : a.fn.block l = some blk) (hC : ClaimsAt a l blk.body.length) {e : Edge} (he : e ∈ blk.term.edges)
    {blk' : Cfg.Block} (hT : Cfg.Take instrSem gs a e blk' a') : ClaimsAt a' e.target 0 := by
  obtain ⟨hb', vs, hvs, hlen, rfl⟩ := hT
  intro x hx hd
  change claimed (selection a.fn).claims x = true at hx
  change DefIn a.fn x e.target 0 at hd
  change Determ (a.temps.setAll (blk'.params.zip vs) x)
  have hsucc : Succ a.fn l e.target := ⟨blk, hb, e, he, rfl⟩
  have hfst : (blk'.params.zip vs).map (·.1) = blk'.params := List.map_fst_zip (Nat.le_of_eq hlen)
  by_cases hxp : x ∈ blk'.params
  · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hxp
    have hkv : k < vs.length := hlen ▸ hk
    have hmem : (blk'.params[k], vs[k]) ∈ blk'.params.zip vs := by
      have : (blk'.params.zip vs)[k]'(by simp only [List.length_zip]; exact Nat.lt_min.mpr ⟨hk, hkv⟩) = (blk'.params[k], vs[k]) := by
        simp [List.getElem_zip]
      rw [← this]; exact List.getElem_mem _
    rw [Proof.Ssa.setAll_mem (by rw [hfst]; exact hs.params _ _ hb') hmem]
    obtain ⟨arg, hpa, hev⟩ := mapM_zip hvs _ _ hmem
    have hed := (Proof.Opt.claims_spec (selection_claimed hx) (l, blk) (Func.block_mem hb)).1 e he
    unfold Compile.Opt.edgeDetOk at hed
    rw [Func.index_get, hb'] at hed
    simp only [Bool.and_eq_true, List.all_eq_true] at hed
    have hd' := hed.2 _ hpa
    simp only [hx, Bool.not_true, Bool.false_or] at hd'
    have harg := (List.of_mem_zip hpa).2
    exact Proof.Opt.eval_determ arg.2 (claims_expr hs hr hC arg.2 fun y hy =>
      ⟨blk, hb, .inr ⟨rfl, edge_uses he (List.mem_flatMap.mpr ⟨arg, harg, hy⟩)⟩⟩) hd' hev
  · rw [Proof.Ssa.setAll_not_mem (by rw [hfst]; exact hxp)]
    refine hC x hx ?_
    obtain ⟨l', j, hdef, hsc⟩ := hd
    have hfa := claimed_facts hx
    cases j with
    | none =>
      have hne : l' ≠ e.target := by
        rintro rfl
        obtain ⟨b, hb2, hp | ⟨-, hr'⟩⟩ := hdef
        · rw [hb'] at hb2; cases hb2; exact hxp hp
        · exact hfa.2.2 hr'
      have hdom : Dominates a.fn l' e.target := by
        rcases hsc with h | h
        · exact absurd h hne
        · exact h
      exact ⟨l', none, hdef, .inr (Proof.Ssa.dom_succ hsucc hdom hne)⟩
    | some j =>
      rcases hsc with ⟨_, hj⟩ | ⟨hne, hdom⟩
      · exact absurd hj (Nat.not_lt_zero _)
      · refine ⟨l', some j, hdef, ?_⟩
        by_cases hl : l' = l
        · subst hl
          obtain ⟨b2, hb2, ins, hi, -⟩ := hdef
          rw [hb] at hb2; cases hb2
          exact .inl ⟨rfl, (List.getElem?_eq_some_iff.mp hi).1⟩
        · exact .inr ⟨hl, Proof.Ssa.dom_succ hsucc hdom hne⟩

end

end VerifiedCC.Proof.Opt.Promote
