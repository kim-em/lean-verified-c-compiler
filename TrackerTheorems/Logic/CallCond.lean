/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Logic.Call1
import TrackerTheorems.Logic.CallArg

/-!
# A direct call whose one argument is a conditional of pure operands

`f(c ? t : e)` for a function designator `f` (`FnF`) and pure integer
operands `c`, `t` and `e`. C17 6.5.15p4 evaluates the condition, then
the branch it picks, and the result is that branch's value. `CondF` is
the conditional as it is evaluated, and `Call1K` is the call. Every
execution from the call's source reaches the call ready to be made, its
argument the picked branch's value, with the memory unchanged
(`exec_call1Cond`).
-/

namespace VerifiedCC.Logic

open VerifiedCC.C LeanCFrontend LeanCFrontend.Ast

/-! ### The conditional -/

section
variable (X : Ctx) (m : Mem) (c t e : Ast.Expr) (ty : QualType) (cat : ValueCat) (loc : SrcPos) (bc : Bool) (z : Int)

/-- **`c ? t : e` as it is evaluated in `m`**, given the condition's
truth `bc` and the picked branch's value `z`: the condition partly
evaluated, then the picked branch partly evaluated, then the value. -/
inductive CondF : RExpr → Prop
  | src : CondF (.src (.mk (.cond c t e) ty cat loc))
  | cnd {k} : PE X m c k → CondF (.op (.cond c t e) ty [k])
  | br {fp k} : Reads fp → PE X m (if bc then t else e) k → CondF (.seqd (.cond c t e) ty fp k)
  | val {fp} : Reads fp → CondF (.val (.int z) fp)
end

/-- The operands of `c ? t : e` of type `ty`: the condition's value has
truth `bc`, the picked branch has the value `z`, and the type is an
integer type. -/
structure CondOK (X : Ctx) (m : Mem) (c t e : Ast.Expr) (ty : QualType) (bc : Bool) (z : Int) : Prop where
  cv : ∃ x, pureVal X m c = some x ∧ bc = (x != 0)
  bv : pureVal X m (if bc then t else e) = some z
  int : ∃ k, ty.ty = .int k

section
variable {X : Ctx} {m m' : Mem} {c t e : Ast.Expr} {ty : QualType} {cat : ValueCat} {loc : SrcPos} {bc : Bool}
  {z : Int}

theorem CondOK.alike (h : CondOK X m c t e ty bc z) (hm : ReadsAlike X m' m) : CondOK X m' c t e ty bc z :=
  ⟨by rw [pureVal_alike hm]; exact h.cv, by rw [pureVal_alike hm]; exact h.bv, h.int⟩

theorem not_arrIn_int {cs : Array Composite} {k : IntKind} : ¬ ArrIn cs (.int k) := nofun

theorem CondF.step {r₀ x k k' : RExpr} (h : CondF X m c t e ty cat loc bc z k) (hok : CondOK X m c t e ty bc z)
    (hp : Plug k r₀ x k') (hr : Red X r₀ m x m') : m' = m ∧ CondF X m c t e ty cat loc bc z k' ∧ μ k' < μ k := by
  obtain ⟨cv, hcv, rfl⟩ := hok.cv
  cases h with
  | src =>
    obtain ⟨rfl, rfl⟩ := plug_src hp
    obtain ⟨rfl, rfl⟩ := red_cond_src hr
    exact ⟨rfl, .cnd (.src (good_of_pureVal hcv)), by simp [μ, μl, esz]⟩
  | cnd hk =>
    rcases plug_single hp with ⟨rfl, rfl⟩ | ⟨k₁, hp₁, rfl⟩
    · obtain ⟨v, fp, bb, rfl, hb, rfl, rfl⟩ := red_cond_op (fun st r he => by subst he; exact hk.not_pend) hr
      obtain ⟨y, f, hy, hf, he⟩ := hk.done_val (by simp [RExpr.done]) (by simp [hcv])
      cases he; rw [hcv] at hy; cases hy
      simp only [truth, Option.some.injEq] at hb; subst hb
      refine ⟨rfl, .br (reads_settle hf) (.src (good_of_pureVal hok.bv)), ?_⟩
      by_cases h0 : cv = 0 <;> simp [μ, μl, h0] <;> omega
    · obtain ⟨rfl, hk', hlt⟩ := pe_plug_red hk hp₁ hr
      exact ⟨rfl, .cnd hk', by simp only [μ, μl]; omega⟩
  | br hf hk =>
    rcases plug_seqd_inv hp with ⟨rfl, rfl⟩ | ⟨k₁, hp₁, rfl⟩
    · obtain ⟨v, fp', g, rfl, hg, rfl, rfl⟩ := red_cond_seqd (fun st r he => by subst he; exact hk.not_pend) hr
      obtain ⟨y, f, hy, hf', he⟩ := hk.done_val (by simp [RExpr.done]) (by rw [hok.bv]; rfl)
      cases he; rw [hok.bv] at hy; cases hy
      obtain ⟨ki, hki⟩ := hok.int
      rw [hki] at hg
      rcases hg with ⟨ha, -⟩ | ⟨-, rfl⟩
      · exact absurd ha not_arrIn_int
      · exact ⟨rfl, .val (by simpa using reads_append hf hf'), by simp [μ]⟩
    · obtain ⟨rfl, hk', hlt⟩ := pe_plug_red hk hp₁ hr
      exact ⟨rfl, .br hf hk', by simp only [μ]; omega⟩
  | val => obtain ⟨rfl, rfl⟩ := plug_val hp; cases hr

theorem CondF.redexes {L : Linked} {a : Act} {k : RExpr} (h : CondF ⟨L, a⟩ m c t e ty cat loc bc z k)
    (hok : CondOK ⟨L, a⟩ m c t e ty bc z) : Redexes L a m k := by
  obtain ⟨cv, hcv, rfl⟩ := hok.cv
  cases h with
  | src => exact .src (by intros; simp)
  | cnd hk =>
    refine .op (.inl (inert_cond_op (fun st r he => by subst he; exact hk.not_pend) (hk.int_of_pureVal hcv)
      (fun p fp he => by subst he; exact hk.not_loc (by simp [hcv])))) (fun k hk' => ?_)
    simp at hk'; subst hk'; exact .pe hk
  | br _ hk =>
    exact .seqd (.inl (inert_cond_seqd (fun st r he => by subst he; exact hk.not_pend)
      (fun p fp he => by subst he; exact hk.not_loc (by rw [hok.bv]; rfl)))) (.pe hk)
  | val => exact .val

theorem CondF.reads {k : RExpr} (h : CondF X m c t e ty cat loc bc z k) : Reads k.touched := by
  cases h with
  | src => exact reads_nil
  | cnd hk => simpa [RExpr.touched, touchedList] using hk.reads
  | br hf hk => simpa [RExpr.touched] using reads_append hf hk.reads
  | val hf => exact hf

theorem CondF.not_pend {k : RExpr} (h : CondF X m c t e ty cat loc bc z k) : ∀ st r, k ≠ .pend st r := by
  cases h <;> simp

theorem CondF.done {k : RExpr} {fp : Footprint} (h : CondF X m c t e ty cat loc bc z k) (hd : k.done = some fp) :
    k = .val (.int z) fp ∧ Reads fp := by
  cases h with
  | val hf => simp [RExpr.done] at hd; subst hd; exact ⟨rfl, hf⟩
  | _ => simp [RExpr.done] at hd

theorem CondF.not_plug_call {k x k' : RExpr} {fn : Ast.Expr} {args : Array Ast.Expr} {fty : FunType} {gen : Bool}
    {ty' : QualType} {kids : List RExpr} (h : CondF X m c t e ty cat loc bc z k)
    (hp : Plug k (.op (.call fn args fty gen) ty' kids) x k') : False := by
  cases h with
  | src => cases (plug_src hp).1
  | cnd hk =>
    rcases plug_single hp with ⟨he, -⟩ | ⟨k₁, hp₁, -⟩
    · cases he
    · obtain ⟨e₀, he₀, -⟩ := plug_PE hp₁ hk; cases he₀
  | br _ hk =>
    rcases plug_seqd_inv hp with ⟨he, -⟩ | ⟨k₁, hp₁, -⟩
    · cases he
    · obtain ⟨e₀, he₀, -⟩ := plug_PE hp₁ hk; cases he₀
  | val => cases (plug_val hp).1

theorem CondF.progress {k : RExpr} (h : CondF X m c t e ty cat loc bc z k) (hok : CondOK X m c t e ty bc z)
    (hd : k.done = none) : ∃ r₀ x k', Plug k r₀ x k' ∧ r₀.isBuiltin = false ∧ Red X r₀ m x m := by
  obtain ⟨cv, hcv, rfl⟩ := hok.cv
  cases h with
  | src => exact ⟨_, _, _, .here, rfl, .unfold rfl⟩
  | @cnd k hk =>
    cases hdk : k.done with
    | none =>
      obtain ⟨r₀, x, k', hp, ⟨e₀, he₀⟩, hr⟩ := exists_red hk hdk
      exact ⟨r₀, x, _, .kid (i := 0) rfl hp, he₀.not_builtin, hr⟩
    | some _ =>
      obtain ⟨y, fp, -, -, rfl⟩ := hk.done_val (by simp [hdk]) (by simp [hcv])
      exact ⟨_, _, _, .here, rfl, .condL (b := y != 0) rfl⟩
  | @br fp k _ hk =>
    cases hdk : k.done with
    | none =>
      obtain ⟨r₀, x, k', hp, ⟨e₀, he₀⟩, hr⟩ := exists_red hk hdk
      exact ⟨r₀, x, _, .seqd hp, he₀.not_builtin, hr⟩
    | some _ =>
      obtain ⟨y, fp', -, -, rfl⟩ := hk.done_val (by simp [hdk]) (by rw [hok.bv]; rfl)
      obtain ⟨ki, hki⟩ := hok.int
      exact ⟨_, _, _, .here, rfl, .valR (.inl ⟨c, t, e, rfl⟩) (.inr ⟨(fun ha => by rw [hki] at ha; cases ha), rfl⟩)⟩
  | val => simp [RExpr.done] at hd
end

/-! ### The call -/

section
variable (X : Ctx) (m : Mem) (r : VarRef) (tf : QualType) (lv : SrcPos) (pT : QualType) (lf : SrcPos)
  (c t e : Ast.Expr) (ty : QualType) (cat : ValueCat) (loc : SrcPos) (fty : FunType) (gen : Bool) (tyf : QualType)
  (catf : ValueCat) (l : SrcPos) (bf : BlockId) (bc : Bool) (z : Int)

/-- **The call `f(c ? t : e)` as it is evaluated in `m`**, before the
call. -/
inductive Call1K : RExpr → Prop
  | src : Call1K (.src (call1E r tf lv pT lf (.mk (.cond c t e) ty cat loc) fty gen tyf catf l))
  | op {kf kc} : FnF X m (.mk (.var r) tf .lvalue lv) false false pT .rvalue lf bf kf →
      CondF X m c t e ty cat loc bc z kc →
      Call1K (.op (.call (decayE r tf lv pT lf) #[.mk (.cond c t e) ty cat loc] fty gen) tyf [kf, kc])
end

section
variable {X : Ctx} {m m' : Mem} {r : VarRef} {tf : QualType} {lv : SrcPos} {pT : QualType} {lf : SrcPos}
  {c t e : Ast.Expr} {ty : QualType} {cat : ValueCat} {loc : SrcPos} {fty : FunType} {gen : Bool} {tyf : QualType}
  {catf : ValueCat} {l : SrcPos} {bf : BlockId} {bc : Bool} {z : Int}

theorem Call1K.step {L : Linked} {a : Act} {k r₀ x k' : RExpr}
    (h : Call1K ⟨L, a⟩ m r tf lv pT lf c t e ty cat loc fty gen tyf catf l bf bc z k)
    (hb : refBlock ⟨L, a⟩ r = some bf) (hok : CondOK ⟨L, a⟩ m c t e ty bc z)
    (hp : Plug k r₀ x k') (hi : Inert L a m r₀) (hr : Red ⟨L, a⟩ r₀ m x m') :
    m' = m ∧ Call1K ⟨L, a⟩ m r tf lv pT lf c t e ty cat loc fty gen tyf catf l bf bc z k' ∧ μc k' < μc k := by
  cases h with
  | src =>
    obtain ⟨rfl, rfl⟩ := plug_src hp
    obtain ⟨rfl, rfl⟩ := red_call_src hr
    exact ⟨rfl, .op .src .src, by simp [μc, μ, μl, esz]⟩
  | op hf hk =>
    rcases plug_pair hp with ⟨rfl, rfl⟩ | ⟨k₁, hp₁, rfl⟩ | ⟨k₁, hp₁, rfl⟩
    · exact absurd rfl (hi.notCall _ _ _ _ _ _)
    · obtain ⟨rfl, hf', hlt⟩ := hf.step hb hp₁ hr
      exact ⟨rfl, .op hf' hk, by simp only [μc, μ, μl]; omega⟩
    · obtain ⟨rfl, hk', hlt⟩ := hk.step hok hp₁ hr
      exact ⟨rfl, .op hf hk', by simp only [μc, μ, μl]; omega⟩

theorem Call1K.redexes {L : Linked} {a : Act} {k : RExpr}
    (h : Call1K ⟨L, a⟩ m r tf lv pT lf c t e ty cat loc fty gen tyf catf l bf bc z k)
    (hok : CondOK ⟨L, a⟩ m c t e ty bc z) : Redexes L a m k := by
  cases h with
  | src => exact .src (by intros; simp)
  | op hf hk =>
    refine .op (.inr ⟨_, _, _, _, _, _, rfl, fun i st r => ?_⟩) (fun k hk' => ?_)
    · match i with
      | 0 => simpa using hf.not_pend
      | 1 => simpa using hk.not_pend st r
      | _ + 2 => simp
    · simp at hk'; rcases hk' with rfl | rfl
      · exact hf.redexes
      · exact hk.redexes hok

theorem Call1K.reads {k : RExpr} (h : Call1K X m r tf lv pT lf c t e ty cat loc fty gen tyf catf l bf bc z k) :
    Reads k.touched := by
  cases h with
  | src => exact reads_nil
  | op hf hk => simpa [RExpr.touched, touchedList] using reads_append hf.reads hk.reads

/-- A call with its operands done is the call node itself, ready. -/
theorem Call1K.call_pos {k x k' : RExpr} {fn args fty' gen' ty' kids}
    (h : Call1K X m r tf lv pT lf c t e ty cat loc fty gen tyf catf l bf bc z k)
    (hp : Plug k (.op (.call fn args fty' gen') ty' kids) x k') (hd : ∀ kd ∈ kids, kd.done.isSome) :
    ∃ fpa, Reads fpa ∧ k = ready1 r tf lv pT lf (.mk (.cond c t e) ty cat loc) fty gen tyf bf z fpa := by
  cases h with
  | src => cases (plug_src hp).1
  | @op kf kc hf hk =>
    rcases plug_pair hp with ⟨he, -⟩ | ⟨k₁, hp₁, -⟩ | ⟨k₁, hp₁, -⟩
    · cases he
      obtain ⟨ff, hff⟩ := Option.isSome_iff_exists.mp (hd kf (by simp))
      obtain ⟨rfl, rfl⟩ := hf.done hff
      obtain ⟨fc, hfc⟩ := Option.isSome_iff_exists.mp (hd kc (by simp))
      obtain ⟨rfl, hrc⟩ := hk.done hfc
      exact ⟨fc, hrc, rfl⟩
    · exact (hf.not_plug_call hp₁).elim
    · exact (hk.not_plug_call hp₁).elim

/-- The call not yet ready has a step. -/
theorem Call1K.progress {k : RExpr} (h : Call1K X m r tf lv pT lf c t e ty cat loc fty gen tyf catf l bf bc z k)
    (hok : CondOK X m c t e ty bc z) :
    (∃ r₀ x k', Plug k r₀ x k' ∧ r₀.isBuiltin = false ∧ Red X r₀ m x m) ∨
      ∃ fpa, Reads fpa ∧ k = ready1 r tf lv pT lf (.mk (.cond c t e) ty cat loc) fty gen tyf bf z fpa := by
  cases h with
  | src => exact .inl ⟨_, _, _, .here, rfl, .unfold rfl⟩
  | @op kf kc hf hk =>
    cases hdf : kf.done with
    | none =>
      obtain ⟨r₀, x, k', hp, hb, hr⟩ := hf.progress hdf
      exact .inl ⟨r₀, x, _, .kid (i := 0) rfl hp, hb, hr⟩
    | some ff =>
      obtain ⟨rfl, rfl⟩ := hf.done hdf
      cases hdc : kc.done with
      | none =>
        obtain ⟨r₀, x, k', hp, hb, hr⟩ := hk.progress hok hdc
        exact .inl ⟨r₀, x, _, .kid (i := 1) rfl hp, hb, hr⟩
      | some fc =>
        obtain ⟨rfl, hrc⟩ := hk.done hdc
        exact .inr ⟨fc, hrc, rfl⟩
end

/-- **Up to the call `f(c ? t : e)`**: from the call in any form, in a
continuation not in an `asm`, with `f` resolving to the block `bf` and
the operands as `CondOK` says, every execution reaches the call ready
to be made, its argument the picked branch's value `z`, the memory
unchanged. -/
theorem exec_call1Cond {L : Linked} {E : EnvSpec} [E.PreTrue] {log : List Event} {a : Act} {m : Mem} {r : VarRef}
    {tf : QualType} {lv : SrcPos} {pT : QualType} {lf : SrcPos} {c t e : Ast.Expr} {ty : QualType} {cat : ValueCat}
    {loc : SrcPos} {fty : FunType} {gen : Bool} {tyf : QualType} {catf : ValueCat} {l : SrcPos} {bf : BlockId}
    {bc : Bool} {z : Int} {cc : ExprCont} {kk : Cont} {stk : List Frame}
    (hc : NotAsm cc) (hb : refBlock ⟨L, a⟩ r = some bf) (hok : CondOK ⟨L, a⟩ m c t e ty bc z) :
    ∀ k, Call1K ⟨L, a⟩ m r tf lv pT lf c t e ty cat loc fty gen tyf catf l bf bc z k →
      Exec L E log (fun s => ∃ fpa, Reads fpa ∧
          s = .expr (ready1 r tf lv pT lf (.mk (.cond c t e) ty cat loc) fty gen tyf bf z fpa) cc kk a stk m)
        (.expr k cc kk a stk m) := by
  intro k
  induction hμ : μc k using Nat.strongRecOn generalizing k with
  | _ n ih =>
    intro hk
    by_cases hrd : ∃ fpa, Reads fpa ∧ k = ready1 r tf lv pT lf (.mk (.cond c t e) ty cat loc) fty gen tyf bf z fpa
    · obtain ⟨fpa, hfa, rfl⟩ := hrd
      exact .done ⟨fpa, hfa, rfl⟩
    have hx := hk.redexes hok
    have hnc := not_exprConflict_of_reads hk.reads
    have hdn : k.done = none := by cases hk <;> rfl
    have hcs : ∀ fn args fty' gen' ty' kids x e', Plug k (.op (.call fn args fty' gen') ty' kids) x e' →
        (∀ kd ∈ kids, kd.done.isSome) → k.rmwOpen = false → ∃ l s, CallStep L E log k cc kk a stk m l s :=
      fun _ _ _ _ _ _ _ _ hp hd _ => absurd (hk.call_pos hp hd) hrd
    have hcls := fun {l s} (hs : Step L E log (.expr k cc kk a stk m) l s) =>
      step_calls hx.plug hx.plugRet hnc hdn hc hcs hs
    have hnot : ∀ {l s}, CallStep L E log k cc kk a stk m l s → False := fun hcs' => by
      obtain ⟨fn, args, fty', gen', ty', kids, x, e', hp, hd, -⟩ := callStep_plug hcs'
      exact hrd (hk.call_pos hp hd)
    rcases hk.progress hok with ⟨r₀, x, k', hp₀, hbi, hr₀⟩ | hdone
    · refine .step ⟨_, .exprStep hnc (by unfold PlugRed; simp only [hbi]; exact hp₀) hr₀⟩ (fun l s hs => ?_)
        fun s hs => ?_
      · rcases hcls hs with ⟨hl, -⟩ | hcs'
        · exact hl
        · exact (hnot hcs').elim
      · rcases hcls hs with ⟨-, r₁, x₁, k₁, m₁, hp₁, hi₁, hr₁, rfl⟩ | hcs'
        · obtain ⟨rfl, hk', hlt⟩ := hk.step hb hok hp₁ hi₁ hr₁
          exact ih _ (hμ ▸ hlt) k₁ rfl hk'
        · exact (hnot hcs').elim
    · exact absurd hdone hrd

end VerifiedCC.Logic
