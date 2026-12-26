/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCLogic.Pure

/-!
# The accesses of a pure expression, and its values in another memory

Two facts about a partly evaluated pure expression (`PE`) that an
operand evaluated beside a side effect needs (`VerifiedCCLogic/IncAsg.lean`):

* **Its accesses avoid a block it does not read.** The footprint of a
  pure expression's evaluation (`RExpr.touched`) gains an access only at
  a read, `Red.load`, of the location of an lvalue it converts
  (`red_PE_touched`). So when no lvalue converted in `e` (`Sub`: a
  subexpression through the operands the evaluation descends into)
  designates block `bx` (`LoadsAvoid`), no access of `e`'s evaluation
  is to `bx` (`TAvoid`, kept by every step, `red_PE_avoid`): a write to
  `bx` unsequenced with it is no conflict (C17 6.5p2).
* **Its forms are those of another memory** in which every subexpression
  has the same values (`PE.agree`, `ValsAgree`): `PE` depends on the
  memory only through them.
-/

namespace VerifiedCC.Logic

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.C

/-- `k` is an operand of `e`, one the evaluation of a pure expression
descends into. -/
inductive Kid : Ast.Expr → Ast.Expr → Prop
  | conv {k e cst fe rp ty cat loc} : Kid e (.mk (.conv k e cst fe rp) ty cat loc)
  | arith₁ {o k a b fe ty cat loc} : Kid a (.mk (.arith o k a b fe) ty cat loc)
  | arith₂ {o k a b fe ty cat loc} : Kid b (.mk (.arith o k a b fe) ty cat loc)
  | cmp₁ {o k a b fe ty cat loc} : Kid a (.mk (.cmp o k a b fe) ty cat loc)
  | cmp₂ {o k a b fe ty cat loc} : Kid b (.mk (.cmp o k a b fe) ty cat loc)
  | ptrAdd₁ {a i sz sub ty cat loc} : Kid a (.mk (.ptrAdd a i sz sub) ty cat loc)
  | ptrAdd₂ {a i sz sub ty cat loc} : Kid i (.mk (.ptrAdd a i sz sub) ty cat loc)
  | deref {p sb ty cat loc} : Kid p (.mk (.deref p sb) ty cat loc)
  | unary {o k a ty cat loc} : Kid a (.mk (.unary o k a) ty cat loc)
  | logNot {a ty cat loc} : Kid a (.mk (.logNot a) ty cat loc)
  | ptrDiff₁ {a b sz ty cat loc} : Kid a (.mk (.ptrDiff a b sz) ty cat loc)
  | ptrDiff₂ {a b sz ty cat loc} : Kid b (.mk (.ptrDiff a b sz) ty cat loc)
  | member {a c i ty cat loc} : Kid a (.mk (.member a c i) ty cat loc)
  | addrOf {a ty cat loc} : Kid a (.mk (.addrOf a) ty cat loc)

/-- `e₀` is `e` or a subexpression of it through operands (`Kid`). -/
inductive Sub : Ast.Expr → Ast.Expr → Prop
  | refl {e} : Sub e e
  | kid {e₀ k e} : Sub e₀ k → Kid k e → Sub e₀ e

/-- **A position of a partly evaluated expression** is a partly
evaluated subexpression (`plug_PE`), of a subexpression (`Sub`). -/
theorem plug_PE_sub {X : Ctx} {m : Mem} {r r₀ x r' : RExpr} (hp : Plug r r₀ x r') :
    ∀ {e}, PE X m e r → ∃ e₀, Sub e₀ e ∧ PE X m e₀ r₀ := by
  induction hp with
  | here => intro e he; exact ⟨e, .refl, he⟩
  | @kid n ty kids i k r₀ x k' hk _ ih =>
    intro e he
    cases he with
    | load _ hk₀ =>
      match i, hk with
      | 0, hk => simp at hk; subst hk; obtain ⟨e₀, h1, h2⟩ := ih hk₀; exact ⟨e₀, .kid h1 .conv, h2⟩
    | conv _ _ hk₀ =>
      match i, hk with
      | 0, hk => simp at hk; subst hk; obtain ⟨e₀, h1, h2⟩ := ih hk₀; exact ⟨e₀, .kid h1 .conv, h2⟩
    | arith _ ha hb =>
      match i, hk with
      | 0, hk => simp at hk; subst hk; obtain ⟨e₀, h1, h2⟩ := ih ha; exact ⟨e₀, .kid h1 .arith₁, h2⟩
      | 1, hk => simp at hk; subst hk; obtain ⟨e₀, h1, h2⟩ := ih hb; exact ⟨e₀, .kid h1 .arith₂, h2⟩
    | cmp _ ha hb =>
      match i, hk with
      | 0, hk => simp at hk; subst hk; obtain ⟨e₀, h1, h2⟩ := ih ha; exact ⟨e₀, .kid h1 .cmp₁, h2⟩
      | 1, hk => simp at hk; subst hk; obtain ⟨e₀, h1, h2⟩ := ih hb; exact ⟨e₀, .kid h1 .cmp₂, h2⟩
    | decay _ hk₀ =>
      match i, hk with
      | 0, hk => simp at hk; subst hk; obtain ⟨e₀, h1, h2⟩ := ih hk₀; exact ⟨e₀, .kid h1 .conv, h2⟩
    | deref _ hk₀ =>
      match i, hk with
      | 0, hk => simp at hk; subst hk; obtain ⟨e₀, h1, h2⟩ := ih hk₀; exact ⟨e₀, .kid h1 .deref, h2⟩
    | dload _ hk₀ =>
      match i, hk with
      | 0, hk => simp at hk; subst hk; obtain ⟨e₀, h1, h2⟩ := ih hk₀; exact ⟨e₀, .kid h1 .conv, h2⟩
    | pload _ hk₀ =>
      match i, hk with
      | 0, hk => simp at hk; subst hk; obtain ⟨e₀, h1, h2⟩ := ih hk₀; exact ⟨e₀, .kid h1 .conv, h2⟩
    | unary _ hk₀ =>
      match i, hk with
      | 0, hk => simp at hk; subst hk; obtain ⟨e₀, h1, h2⟩ := ih hk₀; exact ⟨e₀, .kid h1 .unary, h2⟩
    | logNot _ hk₀ =>
      match i, hk with
      | 0, hk => simp at hk; subst hk; obtain ⟨e₀, h1, h2⟩ := ih hk₀; exact ⟨e₀, .kid h1 .logNot, h2⟩
    | ptrAdd _ ha hb =>
      match i, hk with
      | 0, hk => simp at hk; subst hk; obtain ⟨e₀, h1, h2⟩ := ih ha; exact ⟨e₀, .kid h1 .ptrAdd₁, h2⟩
      | 1, hk => simp at hk; subst hk; obtain ⟨e₀, h1, h2⟩ := ih hb; exact ⟨e₀, .kid h1 .ptrAdd₂, h2⟩
    | ptrDiff _ ha hb =>
      match i, hk with
      | 0, hk => simp at hk; subst hk; obtain ⟨e₀, h1, h2⟩ := ih ha; exact ⟨e₀, .kid h1 .ptrDiff₁, h2⟩
      | 1, hk => simp at hk; subst hk; obtain ⟨e₀, h1, h2⟩ := ih hb; exact ⟨e₀, .kid h1 .ptrDiff₂, h2⟩
    | member _ hk₀ =>
      match i, hk with
      | 0, hk => simp at hk; subst hk; obtain ⟨e₀, h1, h2⟩ := ih hk₀; exact ⟨e₀, .kid h1 .member, h2⟩
    | mload _ hk₀ =>
      match i, hk with
      | 0, hk => simp at hk; subst hk; obtain ⟨e₀, h1, h2⟩ := ih hk₀; exact ⟨e₀, .kid h1 .conv, h2⟩
    | mpload _ hk₀ =>
      match i, hk with
      | 0, hk => simp at hk; subst hk; obtain ⟨e₀, h1, h2⟩ := ih hk₀; exact ⟨e₀, .kid h1 .conv, h2⟩
    | addrOf _ hk₀ =>
      match i, hk with
      | 0, hk => simp at hk; subst hk; obtain ⟨e₀, h1, h2⟩ := ih hk₀; exact ⟨e₀, .kid h1 .addrOf, h2⟩
    | pconv _ hk₀ =>
      match i, hk with
      | 0, hk => simp at hk; subst hk; obtain ⟨e₀, h1, h2⟩ := ih hk₀; exact ⟨e₀, .kid h1 .conv, h2⟩
    | pcast _ hk₀ =>
      match i, hk with
      | 0, hk => simp at hk; subst hk; obtain ⟨e₀, h1, h2⟩ := ih hk₀; exact ⟨e₀, .kid h1 .conv, h2⟩
    | pnull _ hk₀ =>
      match i, hk with
      | 0, hk => simp at hk; subst hk; obtain ⟨e₀, h1, h2⟩ := ih hk₀; exact ⟨e₀, .kid h1 .conv, h2⟩
  | seqd => intro e he; cases he
  | pend => intro e he; cases he

/-! ### Values in another memory -/

/-- `e` has the same values in `m'` as in `m`. -/
def ValsAgree (X : Ctx) (m' m : Mem) (e : Ast.Expr) : Prop :=
  pureVal X m' e = pureVal X m e ∧ ptrVal X m' e = ptrVal X m e ∧ locVal X m' e = locVal X m e

/-- **A partly evaluated expression stays one** in a memory where each of
its subexpressions has the same values. -/
theorem PE.agree {X : Ctx} {m' m : Mem} {e : Ast.Expr} {r : RExpr} (hp : PE X m e r)
    (h : ∀ e₀, Sub e₀ e → ValsAgree X m' m e₀) : PE X m' e r := by
  induction hp with
  | src hg =>
    obtain ⟨hv, hq, hl⟩ := h _ .refl
    refine .src ?_
    rcases hg with hg | hg | hg | ⟨p, sb, t, l, rfl, hg⟩ | ⟨a, c, i, t, l, rfl, hg⟩ | hg
    · exact .inl (by rw [hv]; exact hg)
    · exact .inr (.inl hg)
    · exact .inr (.inr (.inl (by rw [hq]; exact hg)))
    · exact .inr (.inr (.inr (.inl ⟨p, sb, t, l, rfl, by rw [(h p (.kid .refl .deref)).2.1]; exact hg⟩)))
    · exact .inr (.inr (.inr (.inr (.inl ⟨a, c, i, t, l, rfl, by rw [hl]; exact hg⟩))))
    · exact .inr (.inr (.inr (.inr (.inr hg))))
  | val hp hr => exact .val (by rw [(h _ .refl).1]; exact hp) hr
  | loc hb => exact .loc hb
  | sloc hb => exact .sloc hb
  | load hp _ ih => exact .load (by rw [(h _ .refl).1]; exact hp) (ih fun e₀ hs => h e₀ (.kid hs .conv))
  | pload hp _ ih => exact .pload (by rw [(h _ .refl).2.1]; exact hp) (ih fun e₀ hs => h e₀ (.kid hs .conv))
  | arith hp _ _ iha ihb =>
    exact .arith (by rw [(h _ .refl).1]; exact hp) (iha fun e₀ hs => h e₀ (.kid hs .arith₁))
      (ihb fun e₀ hs => h e₀ (.kid hs .arith₂))
  | cmp hp _ _ iha ihb =>
    exact .cmp (by rw [(h _ .refl).1]; exact hp) (iha fun e₀ hs => h e₀ (.kid hs .cmp₁))
      (ihb fun e₀ hs => h e₀ (.kid hs .cmp₂))
  | conv hk hp _ ih => exact .conv hk (by rw [(h _ .refl).1]; exact hp) (ih fun e₀ hs => h e₀ (.kid hs .conv))
  | ptr hp hr => exact .ptr (by rw [(h _ .refl).2.1]; exact hp) hr
  | decay hp _ ih => exact .decay (by rw [(h _ .refl).2.1]; exact hp) (ih fun e₀ hs => h e₀ (.kid hs .conv))
  | ptrAdd hp _ _ iha ihb =>
    exact .ptrAdd (by rw [(h _ .refl).2.1]; exact hp) (iha fun e₀ hs => h e₀ (.kid hs .ptrAdd₁))
      (ihb fun e₀ hs => h e₀ (.kid hs .ptrAdd₂))
  | dloc hp hr => exact .dloc (by rw [(h _ (.kid .refl .deref)).2.1]; exact hp) hr
  | deref hp _ ih =>
    exact .deref (by rw [(h _ (.kid .refl .deref)).2.1]; exact hp) (ih fun e₀ hs => h e₀ (.kid hs .deref))
  | dload hp _ ih => exact .dload (by rw [(h _ .refl).1]; exact hp) (ih fun e₀ hs => h e₀ (.kid hs .conv))
  | unary hp _ ih => exact .unary (by rw [(h _ .refl).1]; exact hp) (ih fun e₀ hs => h e₀ (.kid hs .unary))
  | logNot hp _ ih => exact .logNot (by rw [(h _ .refl).1]; exact hp) (ih fun e₀ hs => h e₀ (.kid hs .logNot))
  | ptrDiff hp _ _ iha ihb =>
    exact .ptrDiff (by rw [(h _ .refl).1]; exact hp) (iha fun e₀ hs => h e₀ (.kid hs .ptrDiff₁))
      (ihb fun e₀ hs => h e₀ (.kid hs .ptrDiff₂))
  | mloc hp hr => exact .mloc (by rw [(h _ .refl).2.2]; exact hp) hr
  | member hp _ ih => exact .member (by rw [(h _ .refl).2.2]; exact hp) (ih fun e₀ hs => h e₀ (.kid hs .member))
  | mload hp _ ih => exact .mload (by rw [(h _ .refl).1]; exact hp) (ih fun e₀ hs => h e₀ (.kid hs .conv))
  | mpload hp _ ih => exact .mpload (by rw [(h _ .refl).2.1]; exact hp) (ih fun e₀ hs => h e₀ (.kid hs .conv))
  | addrOf hp _ ih => exact .addrOf (by rw [(h _ .refl).2.1]; exact hp) (ih fun e₀ hs => h e₀ (.kid hs .addrOf))
  | pconv hp _ ih => exact .pconv (by rw [(h _ .refl).2.1]; exact hp) (ih fun e₀ hs => h e₀ (.kid hs .conv))
  | pcast hp _ ih => exact .pcast (by rw [(h _ .refl).2.1]; exact hp) (ih fun e₀ hs => h e₀ (.kid hs .conv))
  | pnull hp _ ih => exact .pnull (by rw [(h _ .refl).2.1]; exact hp) (ih fun e₀ hs => h e₀ (.kid hs .conv))

/-! ### Accesses -/

/-- No access recorded in `r` is to block `bx`. -/
def TAvoid (bx : BlockId) (r : RExpr) : Prop := ∀ t ∈ r.touched, t.blk ≠ bx

/-- Pointer `p` may designate an object of block `b`: its provenance,
or one of the two of an ambiguous integer-to-pointer conversion. -/
def PtrIn : Ptr → BlockId → Prop
  | .blk b' _ _, b => b' = b
  | .amb b₁ b₂ _ _, b => b₁ = b ∨ b₂ = b
  | .addr _, _ => False

/-- No lvalue `e` converts (reads) may designate an object of block `bx`. -/
def LoadsAvoid (X : Ctx) (m : Mem) (bx : BlockId) (e : Ast.Expr) : Prop :=
  ∀ s cst fe rp ty cat loc, Sub (.mk (.conv .lvalue s cst fe rp) ty cat loc) e → ∀ p, locVal X m s = some p →
    ¬ PtrIn p bx

theorem resolve_norm_in {m : Mem} {p : Ptr} {n al b off : Nat} (h : m.Resolve (m.norm p) n al b off) :
    PtrIn p b := by
  cases p with
  | blk b' off' => cases h; rfl
  | addr a => cases h
  | amb b₁ b₂ i =>
    simp only [Mem.norm] at h
    split at h
    · cases h; exact .inl rfl
    · cases h; exact .inr rfl
    · split at h
      · split at h
        · cases h; exact .inr rfl
        · cases h; exact .inr rfl
      · cases h; exact .inl rfl

theorem load_in {m m' : Mem} {c : Chunk} {al : Nat} {p : Ptr} {b off : Nat} {v : Val}
    (h : m.Load c al p b off m' v) : PtrIn p b := by
  cases h; exact resolve_norm_in ‹_›

theorem loadV_in {m m' : Mem} {c : Chunk} {al : Nat} {p : Ptr} {b off : Nat} {v : Val}
    (h : m.LoadV c al p b off m' v) : PtrIn p b := by
  obtain ⟨_, _, h⟩ := h.toLoad; exact load_in h

theorem touchedList_eq (ks : List RExpr) : touchedList ks = (ks.map RExpr.touched).flatten := by
  induction ks with
  | nil => rfl
  | cons k ks ih => simp [touchedList, ih]

theorem mem_touchedList {ks : List RExpr} {t : Touch} : t ∈ touchedList ks ↔ ∃ k ∈ ks, t ∈ k.touched := by
  rw [touchedList_eq]; simp only [List.mem_flatten, List.mem_map]
  constructor
  · rintro ⟨l, ⟨k, hk, rfl⟩, ht⟩; exact ⟨k, hk, ht⟩
  · rintro ⟨k, hk, ht⟩; exact ⟨_, ⟨k, hk, rfl⟩, ht⟩

theorem touchedList_src (es : List Ast.Expr) : touchedList (es.map RExpr.src) = [] := by
  induction es with
  | nil => rfl
  | cons e es ih => simp [touchedList, RExpr.touched, ih]

/-- A position's accesses are among the whole's. -/
theorem plug_touched_sub {r r₀ x r' : RExpr} (hp : Plug r r₀ x r') : ∀ t ∈ r₀.touched, t ∈ r.touched := by
  induction hp with
  | here => exact fun _ h => h
  | kid hk _ ih =>
    intro t ht
    simp only [RExpr.touched]
    exact mem_touchedList.2 ⟨_, List.mem_of_getElem? hk, ih t ht⟩
  | seqd _ ih => intro t ht; simp only [RExpr.touched]; exact List.mem_append_right _ (ih t ht)
  | pend _ ih => intro t ht; simp only [RExpr.touched]; exact ih t ht

/-- Putting `x` back: the accesses are the whole's and `x`'s. -/
theorem plug_touched {r r₀ x r' : RExpr} (hp : Plug r r₀ x r') : ∀ t ∈ r'.touched, t ∈ r.touched ∨ t ∈ x.touched := by
  induction hp with
  | here => exact fun _ h => .inr h
  | @kid n ty kids i k r₀ x k' hk _ ih =>
    intro t ht
    simp only [RExpr.touched] at ht ⊢
    obtain ⟨k₁, hk₁, ht₁⟩ := mem_touchedList.1 ht
    rcases List.mem_or_eq_of_mem_set hk₁ with h | rfl
    · exact .inl (mem_touchedList.2 ⟨k₁, h, ht₁⟩)
    · rcases ih t ht₁ with h | h
      · exact .inl (mem_touchedList.2 ⟨k, List.mem_of_getElem? hk, h⟩)
      · exact .inr h
  | seqd _ ih =>
    intro t ht
    simp only [RExpr.touched, List.mem_append] at ht ⊢
    rcases ht with h | h
    · exact .inl (.inl h)
    · rcases ih t h with h | h
      · exact .inl (.inr h)
      · exact .inr h
  | pend _ ih => intro t ht; simp only [RExpr.touched] at ht ⊢; exact ih t ht

theorem loadV_blk {m m' : Mem} {c : Chunk} {al : Nat} {b off b' off' : Nat} {v : Val}
    (h : m.LoadV c al (.blk b off .whole) b' off' m' v) : b' = b := by
  obtain ⟨_, _, h⟩ := h.toLoad
  cases h
  exact (resolve_at_inv (by simpa [Mem.norm] using ‹Mem.Resolve _ _ _ _ _ _›)).1

theorem PE.not_bitField {X : Ctx} {m : Mem} {e : Ast.Expr} {x : Ast.Expr} {c : CompositeId} {i : Nat}
    {ty : QualType} {ks : List RExpr} (h : PE X m e (.op (.bitField x c i) ty ks)) : False := by
  cases h

/-- **The accesses a step of a partly evaluated expression adds**: one
read, of an object the lvalue it converts may designate. -/
theorem red_PE_touched {X : Ctx} {m : Mem} {e : Ast.Expr} {r : RExpr} (h : PE X m e r) {x : RExpr} {m' : Mem}
    (hr : Red X r m x m') : ∀ t ∈ x.touched, t ∈ r.touched ∨
      ∃ s cst fe rp ty cat loc p, e = .mk (.conv .lvalue s cst fe rp) ty cat loc ∧ locVal X m s = some p ∧
        PtrIn p t.blk := by
  intro t ht
  have hx := (red_PE h hr).2.1
  cases h with
  | src hg =>
    cases hr <;> simp_all [RExpr.touched, touchedList_src, Good, pureVal, ptrVal, locVal]
  | _ =>
    cases hr <;> (try exact (PE.not_pend hx).elim) <;> (try cases hx) <;>
      simp_all [RExpr.touched, touchedList, intConvKind]
    all_goals first
      | exact (PE.not_bitField ‹_›).elim
      | (rcases ht with ht | rfl
         · exact .inl ht
         · exact .inr ⟨_, (PE.loc_inv ‹PE _ _ _ (.loc _ _)› (by intros; simp)).1, by first | exact loadV_in ‹_› | exact load_in ‹_›⟩)

/-- **A step keeps the accesses off `bx`**, when no lvalue the
expression reads designates `bx`. -/
theorem red_PE_avoid {X : Ctx} {m : Mem} {e : Ast.Expr} {r : RExpr} {bx : BlockId} (h : PE X m e r)
    (ha : TAvoid bx r) (hl : LoadsAvoid X m bx e) {r₀ x r' : RExpr} {m' : Mem} (hp : Plug r r₀ x r')
    (hr : Red X r₀ m x m') : TAvoid bx r' := by
  obtain ⟨e₀, hs, h₀⟩ := plug_PE_sub hp h
  intro t ht
  rcases plug_touched hp t ht with h₁ | h₁
  · exact ha t h₁
  · rcases red_PE_touched h₀ hr t h₁ with h₂ | ⟨s, cst, fe, rp, ty, cat, loc, q, rfl, hq, hin⟩
    · exact ha t (plug_touched_sub hp t h₂)
    · intro hb; rw [hb] at hin; exact hl s cst fe rp ty cat loc hs q hq hin

end VerifiedCC.Logic
