/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Logic.Shape
import TrackerTheorems.Logic.Measure

/-!
# A function designator

The function designator of a direct call, `f` decayed to a pointer
(C17 6.3.2.1p4), as it is evaluated (`FnF`): the source, the decay node
with the name not yet resolved or resolved, and the pointer.
-/

namespace VerifiedCC.Logic

open VerifiedCC.C LeanCFrontend LeanCFrontend.Ast

/-- The forms of the designator `fe` (the decay of the variable `v`) as
it is evaluated, `v` designating the block `b`. -/
inductive FnF (X : Ctx) (m : Mem) (v : Ast.Expr) (cst fe : Bool) (pT : QualType) (cat : ValueCat) (l : SrcPos)
    (b : BlockId) : RExpr → Prop
  | src : FnF X m v cst fe pT cat l b (.src (.mk (.conv .functionDecay v cst fe []) pT cat l))
  | op {k} : PE X m v k → FnF X m v cst fe pT cat l b (.op (.conv .functionDecay v cst fe []) pT [k])
  | val : FnF X m v cst fe pT cat l b (.val (.ptr (.blk b 0 .whole)) [])

section
variable {X : Ctx} {m m' : Mem} {r : VarRef} {t : QualType} {lv : SrcPos} {cst fe : Bool} {pT : QualType}
  {cat : ValueCat} {l : SrcPos} {b : BlockId}

theorem red_decay_src {x : RExpr}
    (h : Red X (.src (.mk (.conv .functionDecay (.mk (.var r) t .lvalue lv) cst fe []) pT cat l)) m x m') :
    x = .op (.conv .functionDecay (.mk (.var r) t .lvalue lv) cst fe []) pT [.src (.mk (.var r) t .lvalue lv)] ∧ m' = m := by
  cases h <;> simp_all [kidsOf, vmKids]

theorem red_decay_op {k x : RExpr} (hk : PE X m (.mk (.var r) t .lvalue lv) k)
    (h : Red X (.op (.conv .functionDecay (.mk (.var r) t .lvalue lv) cst fe []) pT [k]) m x m') :
    ∃ b', refBlock X r = some b' ∧ k = .loc (.blk b' 0 .whole) [] ∧ x = .val (.ptr (.blk b' 0 .whole)) [] ∧ m' = m := by
  rcases hk.var_cases with rfl | ⟨b', hb, rfl⟩
  · cases h with
    | pendLift _ hi => rcases List.getElem?_eq_some_iff.mp hi with ⟨hlt, hget⟩; simp at hlt; subst hlt; simp at hget
  · cases h with
    | funDecay => exact ⟨b', hb, rfl, rfl, rfl⟩
    | defer => simp_all [storeLhs]
    | pendLift _ hi => rcases List.getElem?_eq_some_iff.mp hi with ⟨hlt, hget⟩; simp at hlt; subst hlt; simp at hget
end

/-! ### Sources -/

namespace Redexes

theorem src {L : Linked} {a : Act} {m : Mem} {e : Ast.Expr}
    (he : ∀ xs body v ty cat loc, e ≠ .mk (.stmtExpr xs body v) ty cat loc) : Redexes L a m (.src e) where
  plug r₀ x r' h := by obtain ⟨rfl, -⟩ := plug_src h; exact .inl (inert_src he)
  plugRet r₀ x r' h := by obtain ⟨rfl, -⟩ := plugRet_src h; exact .inl (inert_src he)

end Redexes

/-! ### The decay node -/

section
variable {L : Linked} {a : Act} {m : Mem} {r : VarRef} {t : QualType} {lv : SrcPos} {cst fe : Bool} {pT : QualType}
  {cat : ValueCat} {l : SrcPos} {b : BlockId}

/-- The decay node, its operand the designator partly evaluated. -/
theorem inert_decay_op {k : RExpr} (hk : PE ⟨L, a⟩ m (.mk (.var r) t .lvalue lv) k) :
    Inert L a m (.op (.conv .functionDecay (.mk (.var r) t .lvalue lv) cst fe []) pT [k]) where
  notBuiltin := rfl
  notCall := by intros; simp
  notVol := by intro _ _ _ _ h; cases h
  notVolRedex := by simp [VolRedex]
  notAtomic := by intro _ _ _ _ _ h; cases h
  notAtomicVol := by intro _ _ _ _ _ h; cases h
  notAtomicRedex := by simp [AtomicRedex, AtomicNodeIn]
  notAtomicUBSome := by intro _ _ h; cases h
  notAgg := by intro _ _ _ h; cases h; simp [AggNodeIn]
  notStmtExpr := by intros; simp
  notVolRMW := by intro _ _ _ _ _ _ _ h; cases h
  notVolRMWRedex := by simp [VolRMWRedex]
  notUB := by
    have hred : ∀ m₁, RedInSlice L.target (L.enums a.unit) (.op (.conv .functionDecay (.mk (.var r) t .lvalue lv) cst fe []) pT [k]) →
        ∃ r' m', Red ⟨L, a⟩ (.op (.conv .functionDecay (.mk (.var r) t .lvalue lv) cst fe []) pT [k]) m₁ r' m' := by
      intro m₁ hs
      simp only [RedInSlice, List.mem_singleton, forall_eq] at hs
      obtain ⟨b', -, rfl⟩ := hk.var_done hs.1
      exact ⟨_, _, .funDecay⟩
    intro h
    cases h with
    | placed _ hs hn => exact hn (hred _ hs)
    | picked _ _ _ hs hn => exact hn (hred _ hs)
    | bitField _ hbf => cases hbf
    | _ => simp_all [NullptrRedex, accessed, bfAccessed, vaAccessed]
  slice hs := by
    simp only [RedInSlice, List.mem_singleton, forall_eq] at hs
    obtain ⟨b', -, rfl⟩ := hk.var_done hs.1
    exact ⟨_, _, .funDecay⟩

/-- The designator's redexes. -/
theorem FnF.redexes {k : RExpr} (h : FnF ⟨L, a⟩ m (.mk (.var r) t .lvalue lv) cst fe pT cat l b k) :
    Redexes L a m k := by
  cases h with
  | src => exact .src (by intros; simp)
  | op hk => exact .op (.inl (inert_decay_op hk)) (by intro k' hk'; simp at hk'; subst hk'; exact .pe hk)
  | val => exact .val
end

section
variable {X : Ctx} {m m' : Mem} {r : VarRef} {t : QualType} {lv : SrcPos} {cst fe : Bool} {pT : QualType}
  {cat : ValueCat} {l : SrcPos} {b : BlockId}

/-- **A step of the designator**: the memory stays, the form is kept and
the work decreases. -/
theorem FnF.step {k r₀ x k' : RExpr} (h : FnF X m (.mk (.var r) t .lvalue lv) cst fe pT cat l b k)
    (hb : refBlock X r = some b) (hp : Plug k r₀ x k') (hr : Red X r₀ m x m') :
    m' = m ∧ FnF X m (.mk (.var r) t .lvalue lv) cst fe pT cat l b k' ∧ μ k' < μ k := by
  cases h with
  | src =>
    obtain ⟨rfl, rfl⟩ := plug_src hp
    obtain ⟨rfl, rfl⟩ := red_decay_src hr
    exact ⟨rfl, .op (.src (.inr (.inl ⟨_, _, _, rfl, by simp [hb]⟩))), by simp [μ, μl, esz]⟩
  | op hk =>
    rcases plug_single hp with ⟨rfl, rfl⟩ | ⟨k₁, hp₁, rfl⟩
    · obtain ⟨b', hb', rfl, rfl, rfl⟩ := red_decay_op hk hr
      rw [hb] at hb'; cases hb'
      exact ⟨rfl, .val, by simp [μ]⟩
    · obtain ⟨rfl, hk', hlt⟩ := pe_plug_red hk hp₁ hr
      exact ⟨rfl, .op hk', by simp only [μ, μl]; omega⟩
  | val => obtain ⟨rfl, rfl⟩ := plug_val hp; cases hr

/-- A step exists for a designator not yet a value. -/
theorem FnF.progress {k : RExpr} (h : FnF X m (.mk (.var r) t .lvalue lv) cst fe pT cat l b k)
    (hd : k.done = none) :
    ∃ r₀ x k', Plug k r₀ x k' ∧ r₀.isBuiltin = false ∧ Red X r₀ m x m := by
  cases h with
  | src => exact ⟨_, _, _, .here, rfl, .unfold (es := [_]) rfl⟩
  | @op k₁ hk =>
    cases hd₁ : k₁.done with
    | none =>
      obtain ⟨r₀, x, k', hp, ⟨e₀, he₀⟩, hr⟩ := exists_red hk hd₁
      exact ⟨r₀, x, _, .kid (i := 0) rfl hp, he₀.not_builtin, hr⟩
    | some _ =>
      obtain ⟨b', -, rfl⟩ := hk.var_done (by simp [hd₁])
      exact ⟨_, _, _, .here, rfl, .funDecay⟩
  | val => simp [RExpr.done] at hd

theorem FnF.reads {k : RExpr} (h : FnF X m (.mk (.var r) t .lvalue lv) cst fe pT cat l b k) : Reads k.touched := by
  cases h with
  | src => exact reads_nil
  | op hk => simpa [RExpr.touched, touchedList] using hk.reads
  | val => exact reads_nil

theorem FnF.alike {k : RExpr} (hm : ReadsAlike X m' m) (h : FnF X m (.mk (.var r) t .lvalue lv) cst fe pT cat l b k) :
    FnF X m' (.mk (.var r) t .lvalue lv) cst fe pT cat l b k := by
  cases h with
  | src => exact .src
  | op hk => exact .op (hk.alike hm)
  | val => exact .val

theorem FnF.done {k : RExpr} {fp : Footprint} (h : FnF X m (.mk (.var r) t .lvalue lv) cst fe pT cat l b k)
    (hd : k.done = some fp) : k = .val (.ptr (.blk b 0 .whole)) [] ∧ fp = [] := by
  cases h <;> simp_all [RExpr.done]

theorem FnF.not_pend {k : RExpr} {st : PendStore} {e : RExpr}
    (h : FnF X m (.mk (.var r) t .lvalue lv) cst fe pT cat l b k) : k ≠ .pend st e := by
  cases h <;> simp

theorem FnF.rmwOpen {k : RExpr} (h : FnF X m (.mk (.var r) t .lvalue lv) cst fe pT cat l b k) : k.rmwOpen = false := by
  cases h with
  | src => rfl
  | op hk =>
    rcases hk.var_cases with rfl | ⟨_, _, rfl⟩ <;> simp [RExpr.rmwOpen, heldRead, rmwOpenList]
  | val => rfl

/-- No call is in the designator. -/
theorem FnF.not_plug_call {k x k' : RExpr} {fn args fty gen ty kids}
    (h : FnF X m (.mk (.var r) t .lvalue lv) cst fe pT cat l b k) (hp : Plug k (.op (.call fn args fty gen) ty kids) x k') :
    False := by
  cases h with
  | src => cases (plug_src hp).1
  | op hk =>
    rcases plug_single hp with ⟨h, -⟩ | ⟨k₁, hp₁, -⟩
    · cases h
    · obtain ⟨e₀, he₀, -⟩ := plug_PE hp₁ hk; cases he₀
  | val => cases (plug_val hp).1

/-- No call is in progress in the designator. -/
theorem FnF.not_plugRet_hole {k y k' : RExpr} {fp : Footprint}
    (h : FnF X m (.mk (.var r) t .lvalue lv) cst fe pT cat l b k) (hp : PlugRet k (.hole fp) y k') : False := by
  cases h with
  | src => cases (plugRet_src hp).1
  | op hk =>
    rcases plugRet_single_eq hp with ⟨h, -⟩ | ⟨k₁, hp₁, -⟩
    · cases h
    · obtain ⟨e₀, he₀⟩ := plugRet_PE hp₁ hk; cases he₀
  | val => cases (plugRet_val hp).1
end

end VerifiedCC.Logic
