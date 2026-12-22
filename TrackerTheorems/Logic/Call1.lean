/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Logic.FnDecay
import TrackerTheorems.Logic.Nodes

/-!
# A direct call with one pure argument, up to the call

`f(e)` for a function designator `f` (a variable, decayed: `FnF`) and a
pure argument `e` (`PE`), as it is evaluated (`Call1`), up to the call
ready to be made (`ready1`): every execution from its source reaches it
(`exec_call1`), with the memory unchanged.
-/

namespace VerifiedCC.Logic

open VerifiedCC.C LeanCFrontend LeanCFrontend.Ast

/-- The decayed designator `f` of the variable `r`. -/
abbrev decayE (r : VarRef) (t : QualType) (lv : SrcPos) (pT : QualType) (lf : SrcPos) : Ast.Expr :=
  .mk (.conv .functionDecay (.mk (.var r) t .lvalue lv) false false []) pT .rvalue lf

/-- The call `f(e)`. -/
abbrev call1E (r : VarRef) (t : QualType) (lv : SrcPos) (pT : QualType) (lf : SrcPos) (e : Ast.Expr) (fty : FunType)
    (gen : Bool) (ty : QualType) (cat : ValueCat) (l : SrcPos) : Ast.Expr :=
  .mk (.call (decayE r t lv pT lf) #[e] fty gen) ty cat l

/-- The call ready to be made: `f`'s block `bf`, the argument's value `x`. -/
abbrev ready1 (r : VarRef) (t : QualType) (lv : SrcPos) (pT : QualType) (lf : SrcPos) (e : Ast.Expr) (fty : FunType)
    (gen : Bool) (ty : QualType) (bf : BlockId) (x : Int) (fpa : Footprint) : RExpr :=
  .op (.call (decayE r t lv pT lf) #[e] fty gen) ty [.val (.ptr (.blk bf 0 .whole)) [], .val (.int x) fpa]

/-! ### Calls -/

theorem valsOf_done {kids : List RExpr} {vs : List Val} {fps : List Footprint} (h : valsOf kids = some (vs, fps)) :
    ∀ k ∈ kids, k.done.isSome := by
  induction kids generalizing vs fps with
  | nil => simp
  | cons k ks ih =>
    cases k <;> simp [valsOf] at h
    obtain ⟨vs', fps', h', -⟩ := h
    intro k hk
    simp at hk; rcases hk with rfl | hk
    · simp [RExpr.done]
    · exact ih h' k hk

/-- The call of a call step: a call node whose operands are values. -/
theorem callStep_plug {L : Linked} {E : EnvSpec} {log : List Event} {r : RExpr} {c : ExprCont} {k : Cont} {a : Act}
    {stk : List Frame} {m : Mem} {l : Option Event} {s : State} (h : CallStep L E log r c k a stk m l s) :
    ∃ fn args fty gen ty kids x e', Plug r (.op (.call fn args fty gen) ty kids) x e' ∧
      (∀ kd ∈ kids, kd.done.isSome) ∧ True := by
  cases h <;> exact ⟨_, _, _, _, _, _, _, _, ‹Plug _ _ _ _›, valsOf_done ‹valsOf _ = _›, trivial⟩

section
variable (X : Ctx) (m : Mem) (r : VarRef) (t : QualType) (lv : SrcPos) (pT : QualType) (lf : SrcPos) (e : Ast.Expr)
  (fty : FunType) (gen : Bool) (ty : QualType) (cat : ValueCat) (l : SrcPos) (bf : BlockId)

/-- **The call `f(e)` as it is evaluated in `m`**, before the call. -/
inductive Call1 : RExpr → Prop
  | src : Call1 (.src (call1E r t lv pT lf e fty gen ty cat l))
  | op {kf ka} : FnF X m (.mk (.var r) t .lvalue lv) false false pT .rvalue lf bf kf → PE X m e ka →
      Call1 (.op (.call (decayE r t lv pT lf) #[e] fty gen) ty [kf, ka])
end

section
variable {X : Ctx} {m m' : Mem} {r : VarRef} {t : QualType} {lv : SrcPos} {pT : QualType} {lf : SrcPos}
  {e : Ast.Expr} {fty : FunType} {gen : Bool} {ty : QualType} {cat : ValueCat} {l : SrcPos} {bf : BlockId}

theorem Call1.step {L : Linked} {a : Act} {k r₀ x k' : RExpr}
    (h : Call1 ⟨L, a⟩ m r t lv pT lf e fty gen ty cat l bf k)
    (hb : refBlock ⟨L, a⟩ r = some bf) (hg : (pureVal ⟨L, a⟩ m e).isSome)
    (hp : Plug k r₀ x k') (hi : Inert L a m r₀) (hr : Red ⟨L, a⟩ r₀ m x m') :
    m' = m ∧ Call1 ⟨L, a⟩ m r t lv pT lf e fty gen ty cat l bf k' ∧ μ k' < μ k := by
  cases h with
  | src =>
    obtain ⟨rfl, rfl⟩ := plug_src hp
    obtain ⟨rfl, rfl⟩ := red_call_src hr
    refine ⟨rfl, .op .src (.src (.inl hg)), ?_⟩
    simp [μ, μl, esz, esz_eq_ew hg]
  | op hf ha =>
    rcases plug_pair hp with ⟨rfl, rfl⟩ | ⟨k₁, hp₁, rfl⟩ | ⟨k₁, hp₁, rfl⟩
    · exact absurd rfl (hi.notCall _ _ _ _ _ _)
    · obtain ⟨rfl, hf', hlt⟩ := hf.step hb hp₁ hr
      exact ⟨rfl, .op hf' ha, by simp only [μ, μl]; omega⟩
    · obtain ⟨rfl, ha', hlt⟩ := pe_plug_red ha hp₁ hr
      exact ⟨rfl, .op hf ha', by simp only [μ, μl]; omega⟩

theorem Call1.redexes {L : Linked} {a : Act} {k : RExpr} (h : Call1 ⟨L, a⟩ m r t lv pT lf e fty gen ty cat l bf k) :
    Redexes L a m k := by
  cases h with
  | src => exact .src (by intros; simp)
  | op hf ha =>
    refine .op (.inr ⟨_, _, _, _, _, _, rfl, fun i st r => ?_⟩) (fun k hk => ?_)
    · match i with
      | 0 => simpa using hf.not_pend
      | 1 => simp; rintro rfl; exact ha.not_pend
      | _ + 2 => simp
    · simp at hk; rcases hk with rfl | rfl
      · exact hf.redexes
      · exact .pe ha

theorem Call1.reads {k : RExpr} (h : Call1 X m r t lv pT lf e fty gen ty cat l bf k) : Reads k.touched := by
  cases h with
  | src => exact reads_nil
  | op hf ha => simpa [RExpr.touched, touchedList] using reads_append hf.reads ha.reads

theorem Call1.rmwOpen {k : RExpr} (h : Call1 X m r t lv pT lf e fty gen ty cat l bf k) : k.rmwOpen = false := by
  cases h with
  | src => rfl
  | op hf ha => simp [RExpr.rmwOpen, heldRead, rmwOpenList, hf.rmwOpen, ha.rmwOpen]

theorem Call1.done {k : RExpr} (h : Call1 X m r t lv pT lf e fty gen ty cat l bf k) : k.done = none := by
  cases h <;> rfl

theorem Call1.not_pend {k : RExpr} (h : Call1 X m r t lv pT lf e fty gen ty cat l bf k) : ∀ st r, k ≠ .pend st r := by
  cases h <;> simp

theorem Call1.not_loc {k : RExpr} (h : Call1 X m r t lv pT lf e fty gen ty cat l bf k) : ∀ p fp, k ≠ .loc p fp := by
  cases h <;> simp

theorem Call1.not_val {k : RExpr} (h : Call1 X m r t lv pT lf e fty gen ty cat l bf k) : ∀ v fp, k ≠ .val v fp := by
  cases h <;> simp

theorem Call1.alike {k : RExpr} (hm : ReadsAlike X m' m) (h : Call1 X m r t lv pT lf e fty gen ty cat l bf k) :
    Call1 X m' r t lv pT lf e fty gen ty cat l bf k := by
  cases h with
  | src => exact .src
  | op hf ha => exact .op (hf.alike hm) (ha.alike hm)

theorem Call1.not_plugRet_hole {k y k' : RExpr} {fp : Footprint} (h : Call1 X m r t lv pT lf e fty gen ty cat l bf k)
    (hp : PlugRet k (.hole fp) y k') : False := by
  cases h with
  | src => cases (plugRet_src hp).1
  | op hf ha =>
    rcases plugRet_pair_eq hp with ⟨he, -⟩ | ⟨k₁, hp₁, -⟩ | ⟨k₁, hp₁, -⟩
    · cases he
    · exact hf.not_plugRet_hole hp₁
    · obtain ⟨e₀, he₀⟩ := plugRet_PE hp₁ ha; cases he₀

/-- A call with its operands done is the call node itself, ready. -/
theorem Call1.call_pos {k x k' : RExpr} {fn args fty' gen' ty' kids}
    (h : Call1 X m r t lv pT lf e fty gen ty cat l bf k) {v : Int} (hv : pureVal X m e = some v)
    (hp : Plug k (.op (.call fn args fty' gen') ty' kids) x k') (hd : ∀ kd ∈ kids, kd.done.isSome) :
    k' = x ∧ ∃ fpa, Reads fpa ∧ k = ready1 r t lv pT lf e fty gen ty bf v fpa := by
  cases h with
  | src => cases (plug_src hp).1
  | @op kf ka hf ha =>
    rcases plug_pair hp with ⟨he, rfl⟩ | ⟨k₁, hp₁, -⟩ | ⟨k₁, hp₁, -⟩
    · cases he
      have hdf := hd kf (by simp); have hda := hd ka (by simp)
      obtain ⟨ff, hff⟩ := Option.isSome_iff_exists.mp hdf
      obtain ⟨rfl, rfl⟩ := hf.done hff
      obtain ⟨v', fpa, hv', hra, rfl⟩ := ha.done_val hda (by simp [hv])
      rw [hv] at hv'; cases hv'
      exact ⟨rfl, fpa, hra, rfl⟩
    · exact (hf.not_plug_call hp₁).elim
    · obtain ⟨e₀, he₀, -⟩ := plug_PE hp₁ ha; cases he₀

/-- The call not yet ready has a step. -/
theorem Call1.progress {k : RExpr} (h : Call1 X m r t lv pT lf e fty gen ty cat l bf k) {v : Int}
    (hv : pureVal X m e = some v) :
    (∃ r₀ x k', Plug k r₀ x k' ∧ r₀.isBuiltin = false ∧ Red X r₀ m x m) ∨
      ∃ fpa, Reads fpa ∧ k = ready1 r t lv pT lf e fty gen ty bf v fpa := by
  cases h with
  | src => exact .inl ⟨_, _, _, .here, rfl, .unfold rfl⟩
  | @op kf ka hf ha =>
    cases hdf : kf.done with
    | none =>
      obtain ⟨r₀, x, k', hp, hb, hr⟩ := hf.progress hdf
      exact .inl ⟨r₀, x, _, .kid (i := 0) rfl hp, hb, hr⟩
    | some ff =>
      obtain ⟨rfl, rfl⟩ := hf.done hdf
      cases hda : ka.done with
      | none =>
        obtain ⟨r₀, x, k', hp, ⟨e₀, he₀⟩, hr⟩ := exists_red ha hda
        exact .inl ⟨r₀, x, _, .kid (i := 1) rfl hp, he₀.not_builtin, hr⟩
      | some fa =>
        obtain ⟨v', fpa, hv', hra, rfl⟩ := ha.done_val (by simp [hda]) (by simp [hv])
        rw [hv] at hv'; cases hv'
        exact .inr ⟨fpa, hra, rfl⟩
end

/-- **Up to the call**: from the call's state in any form, every execution
reaches the call ready to be made, its argument's value `v`, the memory
unchanged. -/
theorem exec_call1 {L : Linked} {E : EnvSpec} {log : List Event} {a : Act} {m : Mem} {r : VarRef} {t : QualType}
    {lv : SrcPos} {pT : QualType} {lf : SrcPos} {e : Ast.Expr} {fty : FunType} {gen : Bool} {ty : QualType}
    {cat : ValueCat} {l : SrcPos} {bf : BlockId} {c : ExprCont} {kk : Cont} {stk : List Frame} {v : Int}
    (hc : NotAsm c) (hb : refBlock ⟨L, a⟩ r = some bf) (hv : pureVal ⟨L, a⟩ m e = some v) :
    ∀ k, Call1 ⟨L, a⟩ m r t lv pT lf e fty gen ty cat l bf k →
      Exec L E log (fun s => ∃ fpa, Reads fpa ∧ s = .expr (ready1 r t lv pT lf e fty gen ty bf v fpa) c kk a stk m)
        (.expr k c kk a stk m) := by
  intro k
  induction hμ : μ k using Nat.strongRecOn generalizing k with
  | _ n ih =>
    intro hk
    by_cases hrd : ∃ fpa, Reads fpa ∧ k = ready1 r t lv pT lf e fty gen ty bf v fpa
    · obtain ⟨fpa, hfa, rfl⟩ := hrd
      exact .done ⟨fpa, hfa, rfl⟩
    have hx := hk.redexes
    have hnc := not_exprConflict_of_reads hk.reads
    have hcs : ∀ fn args fty' gen' ty' kids x e', Plug k (.op (.call fn args fty' gen') ty' kids) x e' →
        (∀ kd ∈ kids, kd.done.isSome) → k.rmwOpen = false → ∃ l s, CallStep L E log k c kk a stk m l s := by
      intro fn args fty' gen' ty' kids x e' hp hd _
      obtain ⟨-, fpa, hfa, he⟩ := hk.call_pos hv hp hd
      exact absurd ⟨fpa, hfa, he⟩ hrd
    have hpre : PreOK L E log k a m := by
      refine ⟨fun _ _ _ _ _ kids _ _ _ _ _ _ _ _ _ _ _ hp hvs => ?_, fun _ _ _ _ _ kids _ _ _ _ _ _ _ _ hp hvs => ?_⟩ <;>
      · obtain ⟨-, fpa, hfa, he⟩ := hk.call_pos hv hp (valsOf_done hvs)
        exact absurd ⟨fpa, hfa, he⟩ hrd
    have hcls := fun {l s} (hs : Step L E log (.expr k c kk a stk m) l s) =>
      step_callsP hpre hx.plug hx.plugRet hnc hk.done hc hcs hs
    rcases hk.progress hv with ⟨r₀, x, k', hp₀, hbi, hr₀⟩ | ⟨fpa, hfa, he⟩
    · refine .step ⟨_, .exprStep hnc (by unfold PlugRed; simp only [hbi]; exact hp₀) hr₀⟩ (fun l s hs => ?_)
        fun s hs => ?_
      · rcases hcls hs with ⟨hl, -⟩ | hcs'
        · exact hl
        · exfalso
          obtain ⟨fn, args, fty', gen', ty', kids, x, e', hp, hd, -⟩ := callStep_plug hcs'
          obtain ⟨-, fpa, hfa, he⟩ := hk.call_pos hv hp hd
          exact hrd ⟨fpa, hfa, he⟩
      · rcases hcls hs with ⟨-, r₁, x₁, k₁, m₁, hp₁, hi₁, hr₁, rfl⟩ | hcs'
        · obtain ⟨rfl, hk', hlt⟩ := hk.step hb (by simp [hv]) hp₁ hi₁ hr₁
          exact ih _ (hμ ▸ hlt) k₁ rfl hk'
        · exfalso
          obtain ⟨fn, args, fty', gen', ty', kids, x, e', hp, hd, -⟩ := callStep_plug hcs'
          obtain ⟨-, fpa, hfa, he⟩ := hk.call_pos hv hp hd
          exact hrd ⟨fpa, hfa, he⟩
    · exact absurd ⟨fpa, hfa, he⟩ hrd

/-! ### The call ready to be made -/

section
variable {L : Linked} {E : EnvSpec} {log : List Event} {a : Act} {m : Mem} {r : VarRef} {t : QualType}
  {lv : SrcPos} {pT : QualType} {lf : SrcPos} {e : Ast.Expr} {fty : FunType} {gen : Bool} {ty : QualType}
  {bf : BlockId} {v : Int} {fpa : Footprint} {c : ExprCont} {kk : Cont} {stk : List Frame}

theorem ready1_plug {r₀ x r' : RExpr} (hp : Plug (ready1 r t lv pT lf e fty gen ty bf v fpa) r₀ x r') :
    (r₀ = ready1 r t lv pT lf e fty gen ty bf v fpa ∧ r' = x) ∨ ∃ w fp, r₀ = .val w fp := by
  rcases plug_pair hp with ⟨rfl, rfl⟩ | ⟨k₁, hp₁, -⟩ | ⟨k₁, hp₁, -⟩
  · exact .inl ⟨rfl, rfl⟩
  · obtain ⟨rfl, -⟩ := plug_val hp₁; exact .inr ⟨_, _, rfl⟩
  · obtain ⟨rfl, -⟩ := plug_val hp₁; exact .inr ⟨_, _, rfl⟩

theorem ready1_redexes : Redexes L a m (ready1 r t lv pT lf e fty gen ty bf v fpa) :=
  .op (.inr ⟨_, _, _, _, _, _, rfl, fun i st r => by
      match i with
      | 0 => simp
      | 1 => simp
      | _ + 2 => simp⟩)
    (fun k hk => by simp at hk; rcases hk with rfl | rfl <;> exact .val)

theorem ready1_reads (hfa : Reads fpa) : Reads (ready1 r t lv pT lf e fty gen ty bf v fpa).touched := by
  simpa [RExpr.touched, touchedList] using reads_append reads_nil hfa

/-- An empty footprint and any other do not conflict. -/
theorem noConflict_nil_pair {f : Footprint} : NoConflict [[], f] := by
  rintro i j f₁ f₂ hij hi hj ⟨x, hx, y, hy, -⟩
  match i, j, hi, hj with
  | 0, _, hi, _ => simp at hi; subst hi; simp at hx
  | _, 0, _, hj => simp at hj; subst hj; simp at hy
  | 1, 1, _, _ => exact hij rfl
  | i + 2, _, hi, _ => simp at hi
  | _, j + 2, _, hj => simp at hj

/-- The ready call has no conflict, whatever its argument's footprint:
its designator's is empty. -/
theorem ready1_nc : ¬ ExprConflict (ready1 r t lv pT lf e fty gen ty bf v fpa) := by
  rintro ⟨n, ty', kids, r', e', hp, hc⟩
  rcases ready1_plug hp with ⟨he, -⟩ | ⟨w, fp, he⟩
  · cases he
    obtain ⟨i, j, ki, kj, hij, hi, hj, x, hx, y, hy, -⟩ := hc.of_unseq
    match i, j, hi, hj with
    | 0, _, hi, _ => simp at hi; subst hi; simp [RExpr.touched] at hx
    | _, 0, _, hj => simp at hj; subst hj; simp [RExpr.touched] at hy
    | 1, 1, _, _ => exact hij rfl
    | i + 2, _, hi, _ => simp at hi
    | _, j + 2, _, hj => simp at hj
  · cases he

/-- **The steps of a call ready to be made** are its call steps. -/
theorem step_ready1 [E.PreTrue] (hc : NotAsm c)
    (hcs : ∃ l s, CallStep L E log (ready1 r t lv pT lf e fty gen ty bf v fpa) c kk a stk m l s)
    {l : Option Event} {s : State} (hs : Step L E log (.expr (ready1 r t lv pT lf e fty gen ty bf v fpa) c kk a stk m) l s) :
    CallStep L E log (ready1 r t lv pT lf e fty gen ty bf v fpa) c kk a stk m l s := by
  have hx := ready1_redexes (L := L) (a := a) (m := m) (r := r) (t := t) (lv := lv) (pT := pT) (lf := lf) (e := e)
    (fty := fty) (gen := gen) (ty := ty) (bf := bf) (v := v) (fpa := fpa)
  rcases step_calls hx.plug hx.plugRet ready1_nc rfl hc
      (fun _ _ _ _ _ _ _ _ _ _ _ => hcs) hs with ⟨-, r₀, x, r', m', hp, hi, hr, -⟩ | h
  · rcases ready1_plug hp with ⟨rfl, -⟩ | ⟨w, fp, rfl⟩
    · exact absurd rfl (hi.notCall _ _ _ _ _ _)
    · cases hr
  · exact h

/-- A call step of the ready call gives a step. -/
theorem step_of_ready1 [E.PreTrue] {l : Option Event} {s : State}
    (hcs : CallStep L E log (ready1 r t lv pT lf e fty gen ty bf v fpa) c kk a stk m l s) :
    Step L E log (.expr (ready1 r t lv pT lf e fty gen ty bf v fpa) c kk a stk m) l s :=
  .call ready1_nc hcs (by simp [RExpr.rmwOpen, heldRead, rmwOpenList])
end

end VerifiedCC.Logic
