/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Logic.CallHeap

/-!
# A call through any function designator

`CallN` (`TrackerTheorems/Logic/CallN.lean`) is a call whose designator is
a function's name, decayed. Here the designator is one of the following
forms whose value is the pointer `.blk bg 0 .whole` to the callee's block
`bg` (`FnG`). These are not all pure expressions: a conditional that
selects a function, say, is outside `ptrVal` and so not covered.

* the decay (C17 6.3.2.1p4) of an lvalue of function type that
  designates `bg` (`locVal`): the name `f`, or `*p` for a pointer `p`
  to the function, as in nauty's `(*dispatch.refine)(…)` and
  `(*refproc)(…)`, the pointer read from a member of a static structure
  or from a parameter;
* a pointer rvalue that `ptrVal` evaluates to it, as in `refproc(…)`.

`CallG` is the call as it is evaluated, its arguments pure (`PEs`, as
`CallN`'s); the call ready to be made is `readyG` (the
designator's value with the footprint of its reads). The call rules
are in `TrackerTheorems/VCG/CallSpec.lean`.
-/

namespace VerifiedCC.Logic.VCG

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast

/-- An lvalue a decay may designate a function by: a name or `*p`. -/
def FnLv (v : Ast.Expr) : Prop :=
  (∃ r t l, v = .mk (.var r) t .lvalue l) ∨ ∃ p sb t l, v = .mk (.deref p sb) t .lvalue l

/-- **The forms of the designator `f`, as it is evaluated, whose value is
the pointer to the block `bg`** (module documentation). -/
inductive FnG (X : Ctx) (m : Mem) (bg : BlockId) : Ast.Expr → RExpr → Prop
  /-- The decay of a name or of `*p`, not started. -/
  | dsrc {v cst fe rp pT cat l} : FnLv v → locVal X m v = some (.blk bg 0 .whole) → PE X m v (.src v) →
      FnG X m bg (.mk (.conv .functionDecay v cst fe rp) pT cat l) (.src (.mk (.conv .functionDecay v cst fe rp) pT cat l))
  /-- The decay, its operand partly evaluated. -/
  | dop {v cst fe rp pT cat l k} : FnLv v → locVal X m v = some (.blk bg 0 .whole) → PE X m v k →
      FnG X m bg (.mk (.conv .functionDecay v cst fe rp) pT cat l) (.op (.conv .functionDecay v cst fe rp) pT [k])
  /-- The pointer, with a footprint of reads. -/
  | val {f fp} : Reads fp → FnG X m bg f (.val (.ptr (.blk bg 0 .whole)) fp)
  /-- A pointer rvalue, partly evaluated. -/
  | ptr {f k} : ptrVal X m f = some (.blk bg 0 .whole) → PE X m f k → FnG X m bg f k

section
variable {X : Ctx} {m m' : Mem} {bg : BlockId} {v : Ast.Expr} {cst fe : Bool} {rp : List ConvKind} {pT : QualType}
  {cat : ValueCat} {l : SrcPos}

theorem FnLv.not_slit (h : FnLv v) : ∀ s t l, v ≠ .mk (.stringLit s) t .lvalue l := by
  rcases h with ⟨r, t, l, rfl⟩ | ⟨p, sb, t, l, rfl⟩ <;> intros <;> simp

/-- An lvalue `FnLv` partly evaluated is no value. -/
theorem FnLv.not_val (h : FnLv v) {k : RExpr} (hk : PE X m v k) {w : Val} {fp : Footprint} : k ≠ .val w fp := by
  rintro rfl
  rcases h with ⟨r, t, l', rfl⟩ | ⟨p, sb, t, l', rfl⟩
  · cases hk with
    | val hv => simp [pureVal] at hv
    | ptr hp => simp [ptrVal] at hp
  · cases hk with
    | val hv => simp [pureVal] at hv
    | ptr hp => simp [ptrVal] at hp

theorem red_gdecay_src {x : RExpr}
    (h : Red X (.src (.mk (.conv .functionDecay v cst fe rp) pT cat l)) m x m') :
    x = .op (.conv .functionDecay v cst fe rp) pT [.src v] ∧ m' = m := by
  cases h <;> simp_all [kidsOf, vmKids]

theorem red_gdecay_op {k x : RExpr} (hv : FnLv v) (hk : PE X m v k)
    (h : Red X (.op (.conv .functionDecay v cst fe rp) pT [k]) m x m') :
    ∃ p fp, k = .loc p fp ∧ x = .val (.ptr p) fp ∧ m' = m := by
  cases h with
  | funDecay => exact ⟨_, _, rfl, rfl, rfl⟩
  | conv => exact absurd rfl (hv.not_val hk)
  | defer => simp_all [storeLhs]
  | pendLift _ hi =>
    rcases List.getElem?_eq_some_iff.mp hi with ⟨hlt, hget⟩; simp at hlt; subst hlt; simp at hget; subst hget
    exact absurd hk (fun h => by cases h)

/-- A designator done is the pointer, with a footprint of reads. -/
theorem FnG.done {f : Ast.Expr} {k : RExpr} {fp : Footprint} (h : FnG X m bg f k) (hd : k.done = some fp) :
    k = .val (.ptr (.blk bg 0 .whole)) fp ∧ Reads fp := by
  cases h with
  | dsrc => simp [RExpr.done] at hd
  | dop => simp [RExpr.done] at hd
  | val hf => simp [RExpr.done] at hd; subst hd; exact ⟨rfl, hf⟩
  | ptr hp hk =>
    obtain ⟨q, fp', hq, hf, rfl⟩ := hk.done_ptr (by simp [hd]) (by simp [hp])
    rw [hp] at hq; cases hq
    simp [RExpr.done] at hd; subst hd; exact ⟨rfl, hf⟩

/-- **A step of the designator**: the memory stays, the form is kept and
the work decreases. -/
theorem FnG.step {f : Ast.Expr} {k r₀ x k' : RExpr} (h : FnG X m bg f k) (hp : Plug k r₀ x k')
    (hr : Red X r₀ m x m') : m' = m ∧ FnG X m bg f k' ∧ μ k' < μ k := by
  cases h with
  | dsrc hv hl hs =>
    obtain ⟨rfl, rfl⟩ := plug_src hp
    obtain ⟨rfl, rfl⟩ := red_gdecay_src hr
    refine ⟨rfl, .dop hv hl hs, ?_⟩
    simp [μ, μl, esz]
  | dop hv hl hk =>
    rcases plug_single hp with ⟨rfl, rfl⟩ | ⟨k₁, hp₁, rfl⟩
    · obtain ⟨p, fp, rfl, rfl, rfl⟩ := red_gdecay_op hv hk hr
      obtain ⟨hl', hf⟩ := hk.loc_inv hv.not_slit
      rw [hl] at hl'; cases hl'
      exact ⟨rfl, .val hf, by simp [μ]⟩
    · obtain ⟨rfl, hk', hlt⟩ := pe_plug_red hk hp₁ hr
      exact ⟨rfl, .dop hv hl hk', by simp only [μ, μl]; omega⟩
  | val => obtain ⟨rfl, rfl⟩ := plug_val hp; cases hr
  | ptr hpv hk =>
    obtain ⟨rfl, hk', hlt⟩ := pe_plug_red hk hp hr
    exact ⟨rfl, .ptr hpv hk', by rw [hk.μ_eq, hk'.μ_eq] at *; exact hlt⟩

/-- A step exists for a designator not yet a value. -/
theorem FnG.progress {f : Ast.Expr} {k : RExpr} (h : FnG X m bg f k) (hd : k.done = none) :
    ∃ r₀ x k', Plug k r₀ x k' ∧ r₀.isBuiltin = false ∧ Red X r₀ m x m := by
  cases h with
  | dsrc => exact ⟨_, _, _, .here, rfl, .unfold (es := [_]) rfl⟩
  | @dop v cst fe rp pT cat l k₁ hv hl hk =>
    cases hd₁ : k₁.done with
    | none =>
      obtain ⟨r₀, x, k', hp, ⟨e₀, he₀⟩, hr⟩ := exists_red hk hd₁
      exact ⟨r₀, x, _, .kid (i := 0) rfl hp, he₀.not_builtin, hr⟩
    | some _ =>
      obtain ⟨q, fp, -, -, rfl⟩ := hk.done_loc (by simp [hd₁]) (by simp [hl])
      exact ⟨_, _, _, .here, rfl, .funDecay⟩
  | val => simp [RExpr.done] at hd
  | ptr hpv hk =>
    obtain ⟨r₀, x, k', hp, ⟨e₀, he₀⟩, hr⟩ := exists_red hk hd
    exact ⟨r₀, x, k', hp, he₀.not_builtin, hr⟩

theorem FnG.reads {f : Ast.Expr} {k : RExpr} (h : FnG X m bg f k) : Reads k.touched := by
  cases h with
  | dsrc => exact reads_nil
  | dop _ _ hk => simpa [RExpr.touched, touchedList] using hk.reads
  | val hf => simpa [RExpr.touched] using hf
  | ptr _ hk => exact hk.reads

theorem FnG.alike {f : Ast.Expr} {k : RExpr} (hm : ReadsAlike X m' m) (h : FnG X m bg f k) : FnG X m' bg f k := by
  cases h with
  | dsrc hv hl hs => exact .dsrc hv (by rw [(vals_liveEq_all (X := X) hm).2.1]; exact hl) (hs.alike hm)
  | dop hv hl hk => exact .dop hv (by rw [(vals_liveEq_all (X := X) hm).2.1]; exact hl) (hk.alike hm)
  | val hf => exact .val hf
  | ptr hp hk => exact .ptr (by rw [ptrVal_alike hm]; exact hp) (hk.alike hm)

/-- **The designator in another memory** where its subexpressions have the same values. -/
theorem FnG.agree {f : Ast.Expr} {k : RExpr} (h : FnG X m bg f k) (hag : ∀ e₀, Sub e₀ f → ValsAgree X m' m e₀) :
    FnG X m' bg f k := by
  cases h with
  | dsrc hv hl hs =>
    exact .dsrc hv (by rw [(hag _ (.kid .refl .conv)).2.2]; exact hl) (hs.agree fun e₀ he => hag e₀ (.kid he .conv))
  | dop hv hl hk =>
    exact .dop hv (by rw [(hag _ (.kid .refl .conv)).2.2]; exact hl) (hk.agree fun e₀ he => hag e₀ (.kid he .conv))
  | val hf => exact .val hf
  | ptr hp hk => exact .ptr (by rw [(hag _ .refl).2.1]; exact hp) (hk.agree hag)

theorem FnG.not_pend {f : Ast.Expr} {k : RExpr} {st : PendStore} {e : RExpr} (h : FnG X m bg f k) : k ≠ .pend st e := by
  cases h with
  | ptr _ hk => rintro rfl; exact hk.not_pend
  | _ => simp

theorem FnG.rmwOpen {f : Ast.Expr} {k : RExpr} (h : FnG X m bg f k) : k.rmwOpen = false := by
  cases h with
  | dsrc => rfl
  | @dop v cst fe rp pT cat l k hv _ hk =>
    rcases hv with ⟨r, t, l', rfl⟩ | ⟨p, sb, t, l', rfl⟩
    · rcases hk.var_cases with rfl | ⟨_, _, rfl⟩ <;> simp [RExpr.rmwOpen, heldRead, rmwOpenList]
    · rcases hk.deref_cases with rfl | ⟨kp, rfl, hkp⟩ | ⟨_, _, -, -, rfl⟩
      · simp [RExpr.rmwOpen, heldRead, rmwOpenList]
      · simp [RExpr.rmwOpen, heldRead, rmwOpenList, hkp.rmwOpen]
      · simp [RExpr.rmwOpen, heldRead, rmwOpenList]
  | val => rfl
  | ptr _ hk => exact hk.rmwOpen

/-- No call is in the designator. -/
theorem FnG.not_plug_call {f : Ast.Expr} {k x k' : RExpr} {fn args fty gen ty kids} (h : FnG X m bg f k)
    (hp : Plug k (.op (.call fn args fty gen) ty kids) x k') : False := by
  cases h with
  | dsrc => cases (plug_src hp).1
  | dop _ _ hk =>
    rcases plug_single hp with ⟨h, -⟩ | ⟨k₁, hp₁, -⟩
    · cases h
    · obtain ⟨e₀, he₀, -⟩ := plug_PE hp₁ hk; cases he₀
  | val => cases (plug_val hp).1
  | ptr _ hk => obtain ⟨e₀, he₀, -⟩ := plug_PE hp hk; cases he₀

/-- No call is in progress in the designator. -/
theorem FnG.not_plugRet_hole {f : Ast.Expr} {k y k' : RExpr} {fp : Footprint} (h : FnG X m bg f k)
    (hp : PlugRet k (.hole fp) y k') : False := by
  cases h with
  | dsrc => cases (plugRet_src hp).1
  | dop _ _ hk =>
    rcases plugRet_single_eq hp with ⟨h, -⟩ | ⟨k₁, hp₁, -⟩
    · cases h
    · obtain ⟨e₀, he₀⟩ := plugRet_PE hp₁ hk; cases he₀
  | val => cases (plugRet_val hp).1
  | ptr _ hk => obtain ⟨e₀, he₀⟩ := plugRet_PE hp hk; cases he₀
end

section
variable {L : Linked} {a : Act} {m : Mem} {bg : BlockId} {v : Ast.Expr} {cst fe : Bool} {rp : List ConvKind}
  {pT : QualType} {cat : ValueCat} {l : SrcPos}

/-- The decay node, its operand a name or `*p` partly evaluated. -/
theorem inert_gdecay_op {k : RExpr} (hl : (locVal ⟨L, a⟩ m v).isSome) (hk : PE ⟨L, a⟩ m v k) :
    Inert L a m (.op (.conv .functionDecay v cst fe rp) pT [k]) where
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
    have hred : ∀ m₁, RedInSlice L.target (L.enums a.unit) (.op (.conv .functionDecay v cst fe rp) pT [k]) →
        ∃ r' m', Red ⟨L, a⟩ (.op (.conv .functionDecay v cst fe rp) pT [k]) m₁ r' m' := by
      intro m₁ hs
      simp only [RedInSlice, List.mem_singleton, forall_eq] at hs
      obtain ⟨q, fp, -, -, rfl⟩ := hk.done_loc hs.1 hl
      exact ⟨_, _, .funDecay⟩
    intro h
    cases h with
    | placed _ hs hn => exact hn (hred _ hs)
    | picked _ _ _ hs hn => exact hn (hred _ hs)
    | bitField _ hbf => cases hbf
    | _ => simp_all [NullptrRedex, accessed, bfAccessed, vaAccessed]
  slice hs := by
    simp only [RedInSlice, List.mem_singleton, forall_eq] at hs
    obtain ⟨q, fp, -, -, rfl⟩ := hk.done_loc hs.1 hl
    exact ⟨_, _, .funDecay⟩

/-- The designator's redexes. -/
theorem FnG.redexes {f : Ast.Expr} {k : RExpr} (h : FnG ⟨L, a⟩ m bg f k) : Redexes L a m k := by
  cases h with
  | dsrc => exact .src (by intros; simp)
  | dop hv hl hk =>
    exact .op (.inl (inert_gdecay_op (by simp [hl]) hk)) (by intro k' hk'; simp at hk'; subst hk'; exact .pe hk)
  | val => exact .val
  | ptr _ hk => exact .pe hk
end

/-! ### The designator, not started -/

section
variable {X : Ctx} {m : Mem} {bg : BlockId} {cst fe : Bool} {rp : List ConvKind} {pT : QualType} {cat : ValueCat}
  {l : SrcPos}

/-- A function's name, decayed, designating `bg`. -/
theorem FnG.src_var {r : VarRef} {t : QualType} {lv : SrcPos} (hb : refBlock X r = some bg) :
    FnG X m bg (.mk (.conv .functionDecay (.mk (.var r) t .lvalue lv) cst fe rp) pT cat l)
      (.src (.mk (.conv .functionDecay (.mk (.var r) t .lvalue lv) cst fe rp) pT cat l)) :=
  .dsrc (.inl ⟨_, _, _, rfl⟩) (by simp [locVal, hb]) (.src (.inr (.inl ⟨_, _, _, rfl, by simp [hb]⟩)))

/-- `*p`, decayed, `p` a pointer to `bg`. -/
theorem FnG.src_deref {p : Ast.Expr} {sb : Bool} {t : QualType} {lv : SrcPos}
    (hp : ptrVal X m p = some (.blk bg 0 .whole)) :
    FnG X m bg (.mk (.conv .functionDecay (.mk (.deref p sb) t .lvalue lv) cst fe rp) pT cat l)
      (.src (.mk (.conv .functionDecay (.mk (.deref p sb) t .lvalue lv) cst fe rp) pT cat l)) :=
  .dsrc (.inr ⟨_, _, _, _, rfl⟩) (by simp [locVal, hp]) (.src (.inr (.inr (.inr (.inl ⟨_, _, _, _, rfl, by simp [hp]⟩)))))

/-- A pointer rvalue to `bg`. -/
theorem FnG.src_ptr {f : Ast.Expr} (hp : ptrVal X m f = some (.blk bg 0 .whole)) : FnG X m bg f (.src f) :=
  .ptr hp (.src (.inr (.inr (.inl (by simp [hp])))))
end

/-! ### The call, as it is evaluated -/

/-- The call `f(e₁, …, eₙ)`. -/
abbrev callGE (f : Ast.Expr) (es : Array Ast.Expr) (fty : FunType) (gen : Bool) (ty : QualType) (cat : ValueCat)
    (l : SrcPos) : Ast.Expr :=
  .mk (.call f es fty gen) ty cat l

/-- The call ready to be made: the designator the pointer to `bg`, with
the footprint `fpf` of its reads, the arguments `kas` evaluated. -/
abbrev readyG (f : Ast.Expr) (es : Array Ast.Expr) (fty : FunType) (gen : Bool) (ty : QualType) (bg : BlockId)
    (fpf : Footprint) (kas : List RExpr) : RExpr :=
  .op (.call f es fty gen) ty (.val (.ptr (.blk bg 0 .whole)) fpf :: kas)

section
variable (X : Ctx) (m : Mem) (f : Ast.Expr) (es : Array Ast.Expr) (fty : FunType) (gen : Bool) (ty : QualType)
  (cat : ValueCat) (l : SrcPos) (bg : BlockId)

/-- **The call `f(e₁, …, eₙ)` as it is evaluated in `m`**, before the
call, `f` designating `bg`. -/
inductive CallG : RExpr → Prop
  | src : CallG (.src (callGE f es fty gen ty cat l))
  | op {kf kas} : FnG X m bg f kf → PEs X m es.toList kas → CallG (.op (.call f es fty gen) ty (kf :: kas))
end

section
variable {X : Ctx} {m m' : Mem} {f : Ast.Expr} {es : Array Ast.Expr} {fty : FunType} {gen : Bool} {ty : QualType}
  {cat : ValueCat} {l : SrcPos} {bg : BlockId} {vs : List Val}

theorem CallG.step {L : Linked} {a : Act} {k r₀ x k' : RExpr} (h : CallG ⟨L, a⟩ m f es fty gen ty cat l bg k)
    (hfs : FnG ⟨L, a⟩ m bg f (.src f)) (hv : argVals ⟨L, a⟩ m es.toList = some vs)
    (hp : Plug k r₀ x k') (hi : Inert L a m r₀) (hr : Red ⟨L, a⟩ r₀ m x m') :
    m' = m ∧ CallG ⟨L, a⟩ m f es fty gen ty cat l bg k' ∧ μ k' < μ k := by
  cases h with
  | src =>
    obtain ⟨rfl, rfl⟩ := plug_src hp
    obtain ⟨rfl, rfl⟩ := red_call_src hr
    refine ⟨rfl, .op hfs (PEs.src hv), ?_⟩
    simp only [List.map_cons, μ, μl, esz]
    rw [μl_src hv]; omega
  | @op kf kas hf ha =>
    rcases plug_op hp with ⟨rfl, rfl⟩ | ⟨i, k₁, k₁', hk, hp₁, rfl⟩
    · exact absurd rfl (hi.notCall _ _ _ _ _ _)
    · cases i with
      | zero =>
        simp at hk; subst hk
        obtain ⟨rfl, hf', hlt⟩ := hf.step hp₁ hr
        exact ⟨rfl, .op hf' ha, by simp only [List.set_cons_zero, μ, μl]; omega⟩
      | succ i =>
        simp at hk
        obtain ⟨e, he, hpe⟩ := ha.get hk
        obtain ⟨rfl, hpe', hlt⟩ := pe_plug_red hpe hp₁ hr
        refine ⟨rfl, .op hf (ha.set he hpe'), ?_⟩
        have := μl_set hk hlt
        simp only [List.set_cons_succ, μ, μl]; omega

theorem CallG.redexes {L : Linked} {a : Act} {k : RExpr} (h : CallG ⟨L, a⟩ m f es fty gen ty cat l bg k) :
    Redexes L a m k := by
  cases h with
  | src => exact .src (by intros; simp)
  | @op kf kas hf ha =>
    refine .op (.inr ⟨_, _, _, _, _, _, rfl, fun i st r' => ?_⟩) (fun k hk => ?_)
    · cases i with
      | zero => simpa using hf.not_pend
      | succ i =>
        simp only [List.getElem?_cons_succ]
        intro hk
        obtain ⟨e, -, hpe⟩ := ha.get hk
        exact hpe.not_pend
    · simp at hk; rcases hk with rfl | hk
      · exact hf.redexes
      · obtain ⟨e, hpe⟩ := ha.mem hk
        exact .pe hpe

theorem CallG.reads {k : RExpr} (h : CallG X m f es fty gen ty cat l bg k) : Reads k.touched := by
  cases h with
  | src => exact reads_nil
  | op hf ha => simpa [RExpr.touched, touchedList] using reads_append hf.reads ha.reads

theorem CallG.rmwOpen {k : RExpr} (h : CallG X m f es fty gen ty cat l bg k) : k.rmwOpen = false := by
  cases h with
  | src => rfl
  | op hf ha => simp [RExpr.rmwOpen, heldRead_call, rmwOpenList, hf.rmwOpen, ha.rmwOpen]

theorem CallG.done {k : RExpr} (h : CallG X m f es fty gen ty cat l bg k) : k.done = none := by
  cases h <;> rfl

theorem CallG.alike {k : RExpr} (hm : ReadsAlike X m' m) (h : CallG X m f es fty gen ty cat l bg k) :
    CallG X m' f es fty gen ty cat l bg k := by
  cases h with
  | src => exact .src
  | op hf ha => exact .op (hf.alike hm) (ha.alike hm)

/-- **The call in another memory** where the subexpressions of the designator and of the
arguments have the same values. -/
theorem CallG.agree {k : RExpr} (h : CallG X m f es fty gen ty cat l bg k)
    (hf : ∀ e₀, Sub e₀ f → ValsAgree X m' m e₀) (ha : ∀ e ∈ es.toList, ∀ e₀, Sub e₀ e → ValsAgree X m' m e₀) :
    CallG X m' f es fty gen ty cat l bg k := by
  cases h with
  | src => exact .src
  | op hfg has => exact .op (hfg.agree hf) (has.agree ha)

theorem CallG.not_plugRet_hole {k y k' : RExpr} {fp : Footprint} (h : CallG X m f es fty gen ty cat l bg k)
    (hp : PlugRet k (.hole fp) y k') : False := by
  cases h with
  | src => cases (plugRet_src hp).1
  | op hf ha =>
    rcases plugRet_op hp with ⟨he, -⟩ | ⟨i, k₁, k₁', hk, hp₁, -⟩
    · cases he
    · cases i with
      | zero => simp at hk; subst hk; exact hf.not_plugRet_hole hp₁
      | succ i =>
        simp at hk
        obtain ⟨e, -, hpe⟩ := ha.get hk
        obtain ⟨e₀, he₀⟩ := plugRet_PE hp₁ hpe; cases he₀

/-- A call with its operands done is the call node itself, ready. -/
theorem CallG.call_pos {k x k' : RExpr} {fn args fty' gen' ty' kids}
    (h : CallG X m f es fty gen ty cat l bg k) (hv : argVals X m es.toList = some vs)
    (hp : Plug k (.op (.call fn args fty' gen') ty' kids) x k') (hd : ∀ kd ∈ kids, kd.done.isSome) :
    k' = x ∧ ∃ fpf kas, Reads fpf ∧ ArgVals kas vs ∧ k = readyG f es fty gen ty bg fpf kas := by
  cases h with
  | src => cases (plug_src hp).1
  | @op kf kas hf ha =>
    rcases plug_op hp with ⟨he, rfl⟩ | ⟨i, k₁, k₁', hk, hp₁, -⟩
    · cases he
      have hdf := hd kf (by simp)
      obtain ⟨ff, hff⟩ := Option.isSome_iff_exists.mp hdf
      obtain ⟨rfl, hrf⟩ := hf.done hff
      exact ⟨rfl, ff, kas, hrf, ha.done_vals hv fun k hk => hd k (by simp [hk]), rfl⟩
    · cases i with
      | zero => simp at hk; subst hk; exact (hf.not_plug_call hp₁).elim
      | succ i =>
        simp at hk
        obtain ⟨e, -, hpe⟩ := ha.get hk
        obtain ⟨e₀, he₀, -⟩ := plug_PE hp₁ hpe; cases he₀

/-- The call not yet ready has a step. -/
theorem CallG.progress {k : RExpr} (h : CallG X m f es fty gen ty cat l bg k)
    (hv : argVals X m es.toList = some vs) :
    (∃ r₀ x k', Plug k r₀ x k' ∧ r₀.isBuiltin = false ∧ Red X r₀ m x m) ∨
      ∃ fpf kas, Reads fpf ∧ ArgVals kas vs ∧ k = readyG f es fty gen ty bg fpf kas := by
  cases h with
  | src => exact .inl ⟨_, _, _, .here, rfl, .unfold rfl⟩
  | @op kf kas hf ha =>
    cases hdf : kf.done with
    | none =>
      obtain ⟨r₀, x, k', hp, hb, hr⟩ := hf.progress hdf
      exact .inl ⟨r₀, x, _, .kid (i := 0) rfl hp, hb, hr⟩
    | some ff =>
      obtain ⟨rfl, hrf⟩ := hf.done hdf
      rcases ha.progress hv with ⟨i, k₁, r₀, x, k', hi, hp, hb, hr⟩ | hav
      · exact .inl ⟨r₀, x, _, .kid (i := i + 1) (by simpa using hi) hp, hb, hr⟩
      · exact .inr ⟨ff, kas, hrf, hav, rfl⟩
end

/-! ### The call ready to be made -/

section
variable {L : Linked} {E : EnvSpec} {log : List Event} {a : Act} {m : Mem} {f : Ast.Expr} {es : Array Ast.Expr}
  {fty : FunType} {gen : Bool} {ty : QualType} {bg : BlockId} {fpf : Footprint} {vs : List Val} {kas : List RExpr}
  {c : ExprCont} {kk : Cont} {stk : List Frame}

theorem readyG_plug (hav : ArgVals kas vs) {r₀ x r' : RExpr} (hp : Plug (readyG f es fty gen ty bg fpf kas) r₀ x r') :
    (r₀ = readyG f es fty gen ty bg fpf kas ∧ r' = x) ∨ ∃ w fp, r₀ = .val w fp := by
  rcases plug_op hp with ⟨rfl, rfl⟩ | ⟨i, k₁, k₁', hk, hp₁, -⟩
  · exact .inl ⟨rfl, rfl⟩
  · cases i with
    | zero => simp at hk; subst hk; obtain ⟨rfl, -⟩ := plug_val hp₁; exact .inr ⟨_, _, rfl⟩
    | succ i =>
      simp at hk
      obtain ⟨w, fp, rfl⟩ := hav.mem (List.mem_of_getElem? hk)
      obtain ⟨rfl, -⟩ := plug_val hp₁; exact .inr ⟨_, _, rfl⟩

theorem readyG_redexes (hav : ArgVals kas vs) : Redexes L a m (readyG f es fty gen ty bg fpf kas) :=
  .op (.inr ⟨_, _, _, _, _, _, rfl, fun i st r' => by
      cases i with
      | zero => simp
      | succ i =>
        simp only [List.getElem?_cons_succ]
        intro hk
        obtain ⟨w, fp, he⟩ := hav.mem (List.mem_of_getElem? hk)
        cases he⟩)
    (fun k hk => by
      simp at hk; rcases hk with rfl | hk
      · exact .val
      · obtain ⟨w, fp, rfl⟩ := hav.mem hk; exact .val)

theorem readyG_reads (hf : Reads fpf) (hav : ArgVals kas vs) : Reads (readyG f es fty gen ty bg fpf kas).touched := by
  simpa [RExpr.touched, touchedList] using reads_append hf hav.reads

theorem readyG_rmwOpen (hav : ArgVals kas vs) : (readyG f es fty gen ty bg fpf kas).rmwOpen = false := by
  simp [RExpr.rmwOpen, heldRead_call, rmwOpenList, hav.rmwOpen]

/-- **The steps of a call ready to be made** are its call steps, as
`step_readyN`. -/
theorem step_readyG (hpre : PreOK L E log (readyG f es fty gen ty bg fpf kas) a m) (hc : NotAsm c) (hf : Reads fpf) (hav : ArgVals kas vs)
    (hcs : ∃ l s, CallStep L E log (readyG f es fty gen ty bg fpf kas) c kk a stk m l s)
    {l : Option Event} {s : State} (hs : Step L E log (.expr (readyG f es fty gen ty bg fpf kas) c kk a stk m) l s) :
    CallStep L E log (readyG f es fty gen ty bg fpf kas) c kk a stk m l s := by
  have hx := readyG_redexes (L := L) (a := a) (m := m) (f := f) (es := es) (fty := fty) (gen := gen) (ty := ty)
    (bg := bg) (fpf := fpf) hav
  rcases step_callsP hpre hx.plug hx.plugRet (not_exprConflict_of_reads (readyG_reads hf hav)) rfl hc
      (fun _ _ _ _ _ _ _ _ _ _ _ => hcs) hs with ⟨-, r₀, x, r', m', hp, hi, hr, -⟩ | h
  · rcases readyG_plug hav hp with ⟨rfl, -⟩ | ⟨w, fp, rfl⟩
    · exact absurd rfl (hi.notCall _ _ _ _ _ _)
    · cases hr
  · exact h

/-- A call step of the ready call gives a step. -/
theorem step_of_readyG (hf : Reads fpf) (hav : ArgVals kas vs) {l : Option Event} {s : State}
    (hcs : CallStep L E log (readyG f es fty gen ty bg fpf kas) c kk a stk m l s) :
    Step L E log (.expr (readyG f es fty gen ty bg fpf kas) c kk a stk m) l s :=
  .call (not_exprConflict_of_reads (readyG_reads hf hav)) hcs (readyG_rmwOpen hav)
end

end VerifiedCC.Logic.VCG
