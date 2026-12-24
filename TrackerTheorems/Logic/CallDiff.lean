/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Logic.CallArg
import TrackerTheorems.Logic.Frame
import VerifiedCCLogic.PtrStmt

/-!
# The difference of a call's pointer result and a pure pointer

`g(e₁, …, eₙ) - q`, a pointer subtraction (C11 6.5.6p9, `Red.ptrDiff`)
whose left operand is a call of a function of the units returning a
pointer (`CallV` of a pointer value) and whose right operand `q` is pure
(`ptrVal`), both pointers to the live object `bk` (an element of it or
one past its last, C17 6.5.6p9: `find`'s miss returns `table + 12`), at
the offsets `o₁` and `o₂`, with a positive element size `sz` dividing
`o₁ - o₂` and the quotient representable in the result's type: every
execution makes the call and reaches the value `(o₁ - o₂) / sz`
(`exec_diffCall`), in a sound memory that keeps the
caller's but for placement constraints (`KeepsP`: the callee may compare
pointers, `CalleeSpecP`). Its forms as it is evaluated are `DiffC`.

`exec_initDiffCall` is the declaration of an integer local with it as
initialiser, `long at = find(table, end, v) - table;`.
-/

namespace VerifiedCC.Logic

open VerifiedCC.C LeanCFrontend LeanCFrontend.Ast

/-! ### The pointer-difference node -/

section
variable {X : Ctx} {m m' : Mem} {a b : Ast.Expr} {sz : Nat} {ty : QualType} {cat : ValueCat} {loc : SrcPos}
  {x : RExpr}

theorem red_ptrDiff_src (h : Red X (.src (.mk (.ptrDiff a b sz) ty cat loc)) m x m') :
    x = .op (.ptrDiff a b sz) ty [.src a, .src b] ∧ m' = m := by
  cases h with
  | unfold hk => simp [kidsOf] at hk; subst hk; exact ⟨rfl, rfl⟩
  | _ => simp_all [vmKids]

/-- Two pointers with the same block are of the same object
(`SameObj.blk`, which checks the block live), in the memory as it is, at
their offsets (any offsets: one past the end is a valid C operand). -/
theorem sameObj_blk_inv {b₁ b₂ : BlockId} {o₁ o₂ o₁' o₂' : Nat} {bk : BlockId}
    (h : m.SameObj (.blk b₁ o₁ .whole) (.blk b₂ o₂ .whole) m' bk o₁' o₂') : b₂ = b₁ ∧ m' = m ∧ bk = b₁ ∧ o₁' = o₁ ∧ o₂' = o₂ := by
  cases h; exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- **The steps of a pointer difference** whose operands, once values,
are pointers with the block `bk`, at the offsets `o₁` and `o₂`: its value
`(o₁ - o₂) / sz`, the memory unchanged. -/
theorem red_ptrDiff_blk {k₁ k₂ : RExpr} {bk : BlockId} {o₁ o₂ : Nat}
    (h₁ : ∀ st r, k₁ ≠ .pend st r) (h₂ : ∀ st r, k₂ ≠ .pend st r)
    (hv₁ : ∀ v f, k₁ = .val v f → v = .ptr (.blk bk o₁ .whole)) (hv₂ : ∀ v f, k₂ = .val v f → v = .ptr (.blk bk o₂ .whole))
    (h : Red X (.op (.ptrDiff a b sz) ty [k₁, k₂]) m x m') :
    ∃ f₁ f₂, k₁ = .val (.ptr (.blk bk o₁ .whole)) f₁ ∧ k₂ = .val (.ptr (.blk bk o₂ .whole)) f₂ ∧
      x = .val (.int (((o₁ : Int) - o₂) / sz)) (f₁ ++ f₂) ∧ m' = m := by
  cases h with
  | ptrDiff _ hs =>
    cases hv₁ _ _ rfl; cases hv₂ _ _ rfl
    obtain ⟨-, rfl, rfl, rfl, rfl⟩ := sameObj_blk_inv hs
    exact ⟨_, _, rfl, rfl, rfl, rfl⟩
  | @pendLift _ _ _ i _ _ _ _ hi =>
    match i, hi with
    | 0, hi => simp at hi; exact (h₁ _ _ hi).elim
    | 1, hi => simp at hi; exact (h₂ _ _ hi).elim
  | _ => simp_all [vmStride, storeLhs, compoundLhs]
end

theorem isLiveObject_revealMore {m m' : Mem} (h : Mem.RevealMore m m') {b : BlockId} (hl : m.isLiveObject b) :
    m'.isLiveObject b := by
  obtain ⟨blk, hb, hal, hob⟩ := hl
  rcases shapeOf_eq (shapeOf_revealMore h b) with ⟨-, h₂⟩ | ⟨blk₁, blk', h₁, h₂, -, -, e3, e4, -, -⟩
  · rw [hb] at h₂; cases h₂
  · rw [hb] at h₂; cases h₂
    exact ⟨blk₁, h₁, by rw [e3]; exact hal, by simpa [Block.isObject, e4] using hob⟩

/-- **The node of `a - b` over pointers** with the block `bk`, a live
object (the offsets any, one past the end included), at offsets whose
difference is a multiple of `sz` and whose quotient fits
the node's integer type, its operands values once done, is inert. -/
theorem inert_ptrDiff_blk {L : Linked} {a₀ : Act} {m : Mem} {a b : Ast.Expr} {sz : Nat} {ty : QualType}
    {k₁ k₂ : RExpr} {bk : BlockId} {o₁ o₂ : Nat} {ik : IntKind}
    (h₁ : ∀ st r, k₁ ≠ .pend st r) (h₂ : ∀ st r, k₂ ≠ .pend st r)
    (hv : ∀ f₁ f₂, k₁.done = some f₁ → k₂.done = some f₂ →
      k₁ = .val (.ptr (.blk bk o₁ .whole)) f₁ ∧ k₂ = .val (.ptr (.blk bk o₂ .whole)) f₂ ∧ NoConflict [f₁, f₂])
    (hl : m.isLiveObject bk) (hsz : 0 < sz) (hmod : ((o₁ : Int) - o₂) % (sz : Int) = 0) (hk : ty.ty = .int ik)
    (hr : InRange L.target ik (((o₁ : Int) - o₂) / sz)) :
    Inert L a₀ m (.op (.ptrDiff a b sz) ty [k₁, k₂]) where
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
    have hred : ∀ m₁, Mem.RevealMore m m₁ → RedInSlice L.target (L.enums a₀.unit) (.op (.ptrDiff a b sz) ty [k₁, k₂]) →
        ∃ r' m', Red ⟨L, a₀⟩ (.op (.ptrDiff a b sz) ty [k₁, k₂]) m₁ r' m' := by
      intro m₁ hm hs
      simp only [RedInSlice, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq] at hs
      obtain ⟨⟨hd₁, hd₂⟩, -⟩ := hs
      obtain ⟨f₁, hf₁⟩ := Option.isSome_iff_exists.mp hd₁
      obtain ⟨f₂, hf₂⟩ := Option.isSome_iff_exists.mp hd₂
      obtain ⟨rfl, rfl, hnc⟩ := hv f₁ f₂ hf₁ hf₂
      exact ⟨_, _, .ptrDiff hnc (.blk (isLiveObject_revealMore hm hl)) hsz hmod hk hr⟩
    intro h
    cases h with
    | placed hm hs hn => exact hn (hred _ hm hs)
    | picked _ hrc => obtain ⟨_, _, _, _, hrt, -⟩ := hrc; simp [readTarget] at hrt
    | bitField _ hbf => cases hbf
    | _ => simp_all [NullptrRedex, accessed, bfAccessed, vaAccessed, compoundLhs]
  slice hs := by
    simp only [RedInSlice, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hs
    obtain ⟨⟨hd₁, hd₂⟩, -⟩ := hs
    obtain ⟨f₁, hf₁⟩ := Option.isSome_iff_exists.mp hd₁
    obtain ⟨f₂, hf₂⟩ := Option.isSome_iff_exists.mp hd₂
    obtain ⟨rfl, rfl, hnc⟩ := hv f₁ f₂ hf₁ hf₂
    exact ⟨_, _, .ptrDiff hnc (.blk hl) hsz hmod hk hr⟩

/-! ### `g(e₁, …, eₙ) - q` -/

/-- The pointer difference `g(e₁, …, eₙ) - q`. -/
abbrev diffCE (rg : VarRef) (tg : QualType) (lvg : SrcPos) (pTg : QualType) (lfg : SrcPos) (es : Array Ast.Expr)
    (ftyg : FunType) (geng : Bool) (tyg : QualType) (catg : ValueCat) (lg : SrcPos) (q : Ast.Expr) (sz : Nat)
    (ty : QualType) (cat : ValueCat) (loc : SrcPos) : Ast.Expr :=
  .mk (.ptrDiff (callNE rg tg lvg pTg lfg es ftyg geng tyg catg lg) q sz) ty cat loc

section
variable (X : Ctx) (m : Mem)
  (rg : VarRef) (tg : QualType) (lvg : SrcPos) (pTg : QualType) (lfg : SrcPos) (es : Array Ast.Expr)
  (ftyg : FunType) (geng : Bool) (tyg : QualType) (catg : ValueCat) (lg : SrcPos) (bg : BlockId)
  (q : Ast.Expr) (sz : Nat) (ty : QualType) (cat : ValueCat) (loc : SrcPos) (bk : BlockId) (o₁ o₂ : Nat)

/-- **`g(e₁, …, eₙ) - q` as it is evaluated in `m`**, `g` returning the
pointer `bk + o₁`: the operands partly evaluated (`CallV`, `PE`), or
its value. -/
inductive DiffC : RExpr → Prop
  | src : DiffC (.src (diffCE rg tg lvg pTg lfg es ftyg geng tyg catg lg q sz ty cat loc))
  | op {kg kq} : CallV X m rg tg lvg pTg lfg es ftyg geng tyg catg lg bg (.ptr (.blk bk o₁ .whole)) kg → PE X m q kq →
      DiffC (.op (.ptrDiff (callNE rg tg lvg pTg lfg es ftyg geng tyg catg lg) q sz) ty [kg, kq])
  | val {fp} : Reads fp → DiffC (.val (.int (((o₁ : Int) - o₂) / sz)) fp)
end

section
variable {X : Ctx} {m m' : Mem}
  {rg : VarRef} {tg : QualType} {lvg : SrcPos} {pTg : QualType} {lfg : SrcPos} {es : Array Ast.Expr}
  {ftyg : FunType} {geng : Bool} {tyg : QualType} {catg : ValueCat} {lg : SrcPos} {bg : BlockId}
  {q : Ast.Expr} {sz : Nat} {ty : QualType} {cat : ValueCat} {loc : SrcPos} {bk : BlockId} {o₁ o₂ : Nat}
  {vs : List Val} {ik : IntKind}

theorem PE.ptr_of_ptrVal {e : Ast.Expr} {k : RExpr} {p : Ptr} (h : PE X m e k) (hp : ptrVal X m e = some p) :
    ∀ v f, k = .val v f → v = .ptr p := by
  rintro v f rfl
  obtain ⟨p', f', hp', -, he⟩ := h.done_ptr (by simp [RExpr.done]) (by simp [hp])
  rw [hp] at hp'; cases hp'; cases he; rfl

theorem CallV.ptr_val {k : RExpr} {w : Ptr} (h : CallV X m rg tg lvg pTg lfg es ftyg geng tyg catg lg bg (.ptr w) k) :
    ∀ v f, k = .val v f → v = .ptr w := by
  intro v f he
  cases h with
  | call hc => cases hc <;> cases he
  | val => cases he; rfl

theorem DiffC.step {L : Linked} {a : Act} {k r₀ x' k' : RExpr}
    (h : DiffC ⟨L, a⟩ m rg tg lvg pTg lfg es ftyg geng tyg catg lg bg q sz ty cat loc bk o₁ o₂ k)
    (hbg : refBlock ⟨L, a⟩ rg = some bg) (hv : argVals ⟨L, a⟩ m es.toList = some vs)
    (hq : ptrVal ⟨L, a⟩ m q = some (.blk bk o₂ .whole))
    (hp : Plug k r₀ x' k') (hi : Inert L a m r₀) (hr : Red ⟨L, a⟩ r₀ m x' m') :
    m' = m ∧ DiffC ⟨L, a⟩ m rg tg lvg pTg lfg es ftyg geng tyg catg lg bg q sz ty cat loc bk o₁ o₂ k' ∧
      μ k' < μ k := by
  cases h with
  | src =>
    obtain ⟨rfl, rfl⟩ := plug_src hp
    obtain ⟨rfl, rfl⟩ := red_ptrDiff_src hr
    exact ⟨rfl, .op (.call .src) (.src (good_of_ptrVal hq)), by simp [μ, μl, esz]⟩
  | @op kg kq hg hpe =>
    rcases plug_pair hp with ⟨rfl, rfl⟩ | ⟨k₁, hp₁, rfl⟩ | ⟨k₁, hp₁, rfl⟩
    · obtain ⟨f₁, f₂, rfl, rfl, rfl, rfl⟩ := red_ptrDiff_blk hg.not_pend
        (fun st r h => by subst h; exact hpe.not_pend) hg.ptr_val (hpe.ptr_of_ptrVal hq) hr
      obtain ⟨-, hf₁⟩ := hg.done (fp := f₁) rfl
      exact ⟨rfl, .val (reads_append hf₁ (hpe.reads)), by simp [μ]⟩
    · obtain ⟨rfl, hg', hlt⟩ := hg.step hbg hv hp₁ hi hr
      exact ⟨rfl, .op hg' hpe, by simp only [μ, μl]; omega⟩
    · obtain ⟨rfl, hpe', hlt⟩ := pe_plug_red hpe hp₁ hr
      exact ⟨rfl, .op hg hpe', by simp only [μ, μl]; omega⟩
  | val =>
    obtain ⟨rfl, rfl⟩ := plug_val hp
    cases hr

theorem DiffC.inert_node {L : Linked} {a : Act} {kg kq : RExpr}
    (hg : CallV ⟨L, a⟩ m rg tg lvg pTg lfg es ftyg geng tyg catg lg bg (.ptr (.blk bk o₁ .whole)) kg)
    (hpe : PE ⟨L, a⟩ m q kq) (hq : ptrVal ⟨L, a⟩ m q = some (.blk bk o₂ .whole)) (hl : m.isLiveObject bk) (hsz : 0 < sz)
    (hmod : ((o₁ : Int) - o₂) % (sz : Int) = 0) (hk : ty.ty = .int ik)
    (hr : InRange L.target ik (((o₁ : Int) - o₂) / sz)) :
    Inert L a m (.op (.ptrDiff (callNE rg tg lvg pTg lfg es ftyg geng tyg catg lg) q sz) ty [kg, kq]) := by
  refine inert_ptrDiff_blk hg.not_pend (fun st r h => by subst h; exact hpe.not_pend) ?_ hl hsz hmod hk hr
  intro f₁ f₂ hd₁ hd₂
  obtain ⟨rfl, hf₁⟩ := hg.done hd₁
  obtain ⟨p', f', hp', hf₂, rfl⟩ := hpe.done_ptr (by simp [hd₂]) (by simp [hq])
  rw [hq] at hp'; cases hp'
  simp [RExpr.done] at hd₂; subst hd₂
  exact ⟨rfl, rfl, noConflict_reads (by simp [hf₁, hf₂])⟩

theorem DiffC.redexes {L : Linked} {a : Act} {k : RExpr}
    (h : DiffC ⟨L, a⟩ m rg tg lvg pTg lfg es ftyg geng tyg catg lg bg q sz ty cat loc bk o₁ o₂ k)
    (hq : ptrVal ⟨L, a⟩ m q = some (.blk bk o₂ .whole)) (hl : m.isLiveObject bk) (hsz : 0 < sz)
    (hmod : ((o₁ : Int) - o₂) % (sz : Int) = 0) (hk : ty.ty = .int ik)
    (hr : InRange L.target ik (((o₁ : Int) - o₂) / sz)) :
    Redexes L a m k := by
  cases h with
  | src => exact .src (by intros; simp)
  | @op kg kq hg hpe =>
    refine .op (.inl (DiffC.inert_node hg hpe hq hl hsz hmod hk hr)) (fun k hk => ?_)
    simp at hk; rcases hk with rfl | rfl
    · exact hg.redexes
    · exact .pe hpe
  | val => exact .val

theorem DiffC.reads {k : RExpr}
    (h : DiffC X m rg tg lvg pTg lfg es ftyg geng tyg catg lg bg q sz ty cat loc bk o₁ o₂ k) : Reads k.touched := by
  cases h with
  | src => exact reads_nil
  | op hg hpe => simpa [RExpr.touched, touchedList] using reads_append hg.reads hpe.reads
  | val hf => exact hf

theorem DiffC.rmwOpen {k : RExpr}
    (h : DiffC X m rg tg lvg pTg lfg es ftyg geng tyg catg lg bg q sz ty cat loc bk o₁ o₂ k) : k.rmwOpen = false := by
  cases h with
  | src => rfl
  | op hg hpe => simp [RExpr.rmwOpen, heldRead, rmwOpenList, hpe.rmwOpen, hg.rmwOpen]
  | val => rfl

theorem DiffC.alike {k : RExpr} (hm : ReadsAlike X m' m)
    (h : DiffC X m rg tg lvg pTg lfg es ftyg geng tyg catg lg bg q sz ty cat loc bk o₁ o₂ k) :
    DiffC X m' rg tg lvg pTg lfg es ftyg geng tyg catg lg bg q sz ty cat loc bk o₁ o₂ k := by
  cases h with
  | src => exact .src
  | op hg hpe => exact .op (hg.alike hm) (hpe.alike hm)
  | val hf => exact .val hf

/-- A call node with its operands done in `g(…) - q` is the call of `g`,
ready. -/
theorem DiffC.call_pos {k y k' : RExpr} {fn args fty' gen' ty' kids}
    (h : DiffC X m rg tg lvg pTg lfg es ftyg geng tyg catg lg bg q sz ty cat loc bk o₁ o₂ k)
    (hv : argVals X m es.toList = some vs)
    (hp : Plug k (.op (.call fn args fty' gen') ty' kids) y k') (hd : ∀ kd ∈ kids, kd.done.isSome) :
    ∃ kq kas, PE X m q kq ∧ ArgVals kas vs ∧
      RExpr.op (.call fn args fty' gen') ty' kids = readyN rg tg lvg pTg lfg es ftyg geng tyg bg kas ∧
      k = .op (.ptrDiff (callNE rg tg lvg pTg lfg es ftyg geng tyg catg lg) q sz) ty
        [readyN rg tg lvg pTg lfg es ftyg geng tyg bg kas, kq] ∧
      k' = .op (.ptrDiff (callNE rg tg lvg pTg lfg es ftyg geng tyg catg lg) q sz) ty [y, kq] := by
  cases h with
  | src => cases (plug_src hp).1
  | @op kg kq hg hpe =>
    rcases plug_pair hp with ⟨he, rfl⟩ | ⟨k₁, hp₁, rfl⟩ | ⟨k₁, hp₁, -⟩
    · cases he
    · obtain ⟨rfl, kas, hav, rfl⟩ := hg.call_pos hv hp₁ hd
      rcases readyN_plug hav hp₁ with ⟨he, -⟩ | ⟨_, _, he⟩
      · exact ⟨kq, kas, hpe, hav, he, rfl, rfl⟩
      · cases he
    · obtain ⟨e₀, he₀, -⟩ := plug_PE hp₁ hpe; cases he₀
  | val => cases (plug_val hp).1

/-- The difference not done has a step, or a ready call of `g`. -/
theorem DiffC.progress {L : Linked} {a : Act} {k : RExpr}
    (h : DiffC ⟨L, a⟩ m rg tg lvg pTg lfg es ftyg geng tyg catg lg bg q sz ty cat loc bk o₁ o₂ k)
    (hv : argVals ⟨L, a⟩ m es.toList = some vs) (hq : ptrVal ⟨L, a⟩ m q = some (.blk bk o₂ .whole))
    (hl : m.isLiveObject bk) (hsz : 0 < sz) (hmod : ((o₁ : Int) - o₂) % (sz : Int) = 0) (hk : ty.ty = .int ik)
    (hr : InRange L.target ik (((o₁ : Int) - o₂) / sz)) (hd : k.done = none) :
    (∃ r₀ x' k', Plug k r₀ x' k' ∧ r₀.isBuiltin = false ∧ Red ⟨L, a⟩ r₀ m x' m) ∨
      ∃ kas y k', ArgVals kas vs ∧ Plug k (readyN rg tg lvg pTg lfg es ftyg geng tyg bg kas) y k' := by
  cases h with
  | src => exact .inl ⟨_, _, _, .here, rfl, .unfold rfl⟩
  | @op kg kq hg hpe =>
    cases hdg : kg.done with
    | none =>
      rcases hg.progress hv hdg with ⟨r₀, x', k', hp, hb, hr'⟩ | ⟨kas, hav, rfl⟩
      · exact .inl ⟨r₀, x', _, .kid (i := 0) rfl hp, hb, hr'⟩
      · exact .inr ⟨kas, .hole [], _, hav, .kid (i := 0) rfl .here⟩
    | some fg =>
      obtain ⟨rfl, hf₁⟩ := hg.done hdg
      cases hdq : kq.done with
      | none =>
        obtain ⟨r₀, x', k', hp, ⟨e₀, he₀⟩, hr'⟩ := exists_red hpe hdq
        exact .inl ⟨r₀, x', _, .kid (i := 1) rfl hp, he₀.not_builtin, hr'⟩
      | some fq =>
        obtain ⟨p', f₂, hp', hf₂, rfl⟩ := hpe.done_ptr (by simp [hdq]) (by simp [hq])
        rw [hq] at hp'; cases hp'
        exact .inl ⟨_, _, _, .here, rfl,
          .ptrDiff (noConflict_reads (by simp [hf₁, hf₂])) (.blk hl) hsz hmod hk hr⟩
  | val => simp [RExpr.done] at hd
end

/-- **`g(e₁, …, eₙ) - q` reaches its value**: for `g` meeting
`CalleeSpecP` with its arguments' values `vs` and its result the pointer
`bk + o₁`, and a pure `q` of value `bk + o₂` (`ptrVal`), `bk` a live
object of the caller's memory `m₀` (`MemOK`; the caller's variables'
blocks below `m₀.next`), the element size `sz` positive, the offsets'
difference a multiple of `sz` whose quotient fits the node's integer
type (the lemma's premises are of the block; C's, that each pointer is
to an element of the object or one past its last, are the caller's to
meet: the sample's miss has `o₁` the block's size), every execution makes the
call of `g` and reaches the value `(o₁ - o₂) / sz`, in a sound memory
`M` that keeps `m₀` but for placement constraints (`KeepsP`). -/
theorem exec_diffCall {L : Linked} {E : EnvSpec} [E.PreTrue] {log : List Event} {a : Act} {I : Mem → Prop}
    {rg : VarRef} {tg : QualType} {lvg : SrcPos} {pTg : QualType} {lfg : SrcPos} {es : Array Ast.Expr}
    {ftyg : FunType} {geng : Bool} {tyg : QualType} {catg : ValueCat} {lg : SrcPos} {bg : BlockId}
    {q : Ast.Expr} {sz : Nat} {ty : QualType} {cat : ValueCat} {loc : SrcPos} {bk : BlockId} {o₁ o₂ : Nat}
    {ik : IntKind} {vs : List Val} {c : ExprCont} {kk : Cont} {stk : List Frame} {m₀ : Mem}
    (hc : NotAsm c) (hs : CalleeSpecP L E log a I bg es ftyg vs (.ptr (.blk bk o₁ .whole)))
    (hI : ∀ M, KeepsP m₀ M → MemOK M → I M)
    (hok₀ : MemOK m₀)
    (hbg : refBlock ⟨L, a⟩ rg = some bg) (hv : argVals ⟨L, a⟩ m₀ es.toList = some vs)
    (hq : ptrVal ⟨L, a⟩ m₀ q = some (.blk bk o₂ .whole)) (hbk : bk < m₀.next) (hl : m₀.isLiveObject bk)
    (hsz : 0 < sz) (hmod : ((o₁ : Int) - o₂) % (sz : Int) = 0) (hk : ty.ty = .int ik)
    (hr : InRange L.target ik (((o₁ : Int) - o₂) / sz)) :
    Exec L E log (fun s => ∃ M fp, KeepsP m₀ M ∧ MemOK M ∧
        s = .expr (.val (.int (((o₁ : Int) - o₂) / sz)) fp) c kk a stk M)
      (.expr (.src (diffCE rg tg lvg pTg lfg es ftyg geng tyg catg lg q sz ty cat loc)) c kk a stk m₀) := by
  have hRA : ∀ {M}, KeepsP m₀ M → ReadsAlike ⟨L, a⟩ M m₀ := fun hk => KeepsP.liveAlike hok₀.fresh hk
  have hpv : ∀ {M}, KeepsP m₀ M → argVals ⟨L, a⟩ M es.toList = some vs := fun hk => by
    rw [argVals_alike (hRA hk)]; exact hv
  have hpq : ∀ {M}, KeepsP m₀ M → ptrVal ⟨L, a⟩ M q = some (.blk bk o₂ .whole) := fun hk => by
    rw [ptrVal_alike (hRA hk)]; exact hq
  have hlv : ∀ {M}, KeepsP m₀ M → M.isLiveObject bk := fun hk => by
    unfold Mem.isLiveObject; rw [KeepsP.old hk hbk]; exact hl
  have hkids : ∀ {kas : List RExpr}, ArgVals kas vs → ∀ kd ∈ RExpr.val (.ptr (.blk bg 0 .whole)) [] :: kas, kd.done.isSome := by
    intro kas hav kd hkd; simp at hkd; rcases hkd with rfl | hkd
    · simp [RExpr.done]
    · exact hav.done kd hkd
  refine exec_calls (L := L) (E := E) (log := log) (c := c) (k := kk) (a := a) (stk := stk)
    (fun M k => (KeepsP m₀ M ∧ MemOK M) ∧
      DiffC ⟨L, a⟩ M rg tg lvg pTg lfg es ftyg geng tyg catg lg bg q sz ty cat loc bk o₁ o₂ k)
    μ hc ?_ ?_ ?_ ?_ ?_ m₀ _ ⟨⟨KeepsP.refl hok₀.fresh, hok₀⟩, .src⟩
  · rintro M k ⟨⟨hk', hok⟩, h⟩ hd
    cases h with
    | val => exact .done ⟨M, _, hk', hok, rfl⟩
    | _ => simp [RExpr.done] at hd
  · rintro M k ⟨⟨hk', hok⟩, h⟩ hd
    have hrd := h.redexes (hpq hk') (hlv hk') hsz hmod hk hr
    refine ⟨hrd.plug, hrd.plugRet, not_exprConflict_of_reads h.reads, ?_⟩
    intro fn args fty' gen' ty' kids y e' hp hkd' _
    obtain ⟨kq, kas, -, hav, he, -, -⟩ := h.call_pos (hpv hk') hp hkd'
    rw [he] at hp
    obtain ⟨s, hs'⟩ := hs.step hok (hI M hk' hok) hp hav
    exact ⟨none, s, hs'⟩
  · rintro M k ⟨⟨hk', hok⟩, h⟩ hd
    rcases h.progress (hpv hk') (hpq hk') (hlv hk') hsz hmod hk hr hd with ⟨r₀, y, r', hp, hb, hred⟩ |
      ⟨kas, y, r', hav, hp⟩
    · exact step_of_red (not_exprConflict_of_reads h.reads) hb hp hred
    · obtain ⟨s, hs'⟩ := hs.step hok (hI M hk' hok) hp hav
      exact ⟨s, .call (not_exprConflict_of_reads h.reads) hs' h.rmwOpen⟩
  · rintro M k ⟨⟨hk', hok⟩, h⟩ hd r₀ y r' m' hp hin hred
    obtain ⟨rfl, h', hlt⟩ := h.step hbg (hpv hk') (hpq hk') hp hin hred
    exact ⟨⟨⟨hk', hok⟩, h'⟩, hlt⟩
  · rintro M k ⟨⟨hk', hok⟩, h⟩ hd l' s hcs'
    cases h with
    | src =>
      exfalso
      obtain ⟨fn, args, fty', gen', ty', kids, y, e', hp, -, -⟩ := callStep_plug hcs'
      cases (plug_src hp).1
    | val => simp [RExpr.done] at hd
    | @op kg kq hg hpe =>
      have hd' := DiffC.op (sz := sz) (ty := ty) (cat := cat) (loc := loc) (o₂ := o₂) hg hpe
      refine hs.exec hok (hI M hk' hok) (fun fn args fty' gen' ty' kids y e' hp hkd' => ?_)
        (fun fn gen' ty' kas f e' hav hp hfr => ?_) hcs'
      · obtain ⟨kq', kas, -, hav, he, -, -⟩ := hd'.call_pos (hpv hk') hp hkd'
        exact ⟨_, _, _, kas, hav, he⟩
      · obtain ⟨kq', kas', hpq', hav', he, he₂, rfl⟩ := hd'.call_pos (hpv hk') hp (hkids hav)
        cases he
        cases he₂
        refine ⟨⟨f, _, .kid (i := 0) rfl .here⟩, fun M₂ fp e'' hk₂ hok₂ hpr => ?_⟩
        rcases plugRet_pair_eq hpr with ⟨he, -⟩ | ⟨k₁, hpr₁, rfl⟩ | ⟨k₂, hpr₂, -⟩
        · cases he
        · obtain ⟨he, rfl⟩ := plugRet_hole hpr₁
          cases he
          have hra : ReadsAlike ⟨L, a⟩ M₂ M := KeepsP.liveAlike hok.fresh hk₂
          refine .done (.inr ⟨M₂, _, rfl, ⟨⟨KeepsP.trans hk' hk₂, hok₂⟩,
            .op (.val (reads_settleCall hfr)) (hpe.alike hra)⟩, ?_⟩)
          simp [μ, μl]
        · obtain ⟨e₀, he₀⟩ := plugRet_PE hpr₂ hpe; cases he₀

/-- **`long at = g(e₁, …, eₙ) - q;`**: the declaration of a
non-volatile integer local `x` (`IntVar`) whose object is the cell `b`
of the caller's memory, initialised by a difference as in
`exec_diffCall`: every execution makes the call and stores the value
`(o₁ - o₂) / sz` in the cell, in a sound memory `M` that keeps the
caller's but for placement constraints (`storeMem M b n _`), and goes on from there. -/
theorem exec_initDiffCall {L : Linked} {E : EnvSpec} [E.PreTrue] {log : List Event} {Q : State → Prop} {a : Act}
    {I : Mem → Prop} {x : String} {rg : VarRef} {tg : QualType} {lvg : SrcPos} {pTg : QualType} {lfg : SrcPos}
    {es : Array Ast.Expr} {ftyg : FunType} {geng : Bool} {tyg : QualType} {catg : ValueCat} {lg : SrcPos}
    {bg : BlockId} {q : Ast.Expr} {sz : Nat} {ty : QualType} {cat : ValueCat} {loc : SrcPos} {bk : BlockId}
    {o₁ o₂ : Nat} {ik : IntKind} {vs : List Val} {k : Cont} {stk : List Frame} {m₀ : Mem} {b : BlockId}
    {lv : LocalVar} {n : Nat} {sg : Bool}
    (hs : CalleeSpecP L E log a I bg es ftyg vs (.ptr (.blk bk o₁ .whole))) (hI : ∀ M, KeepsP m₀ M → MemOK M → I M)
    (hok₀ : MemOK m₀)
    (hb : a.locals x = some b) (hlv : a.localVar x = some lv) (hiv : IntVar L.target lv n sg)
    (hcb : CellAt m₀ b n n) (hbl : b < m₀.next)
    (hbg : refBlock ⟨L, a⟩ rg = some bg) (hv : argVals ⟨L, a⟩ m₀ es.toList = some vs)
    (hq : ptrVal ⟨L, a⟩ m₀ q = some (.blk bk o₂ .whole)) (hbk : bk < m₀.next) (hl : m₀.isLiveObject bk)
    (hsz : 0 < sz) (hmod : ((o₁ : Int) - o₂) % (sz : Int) = 0) (hk : ty.ty = .int ik)
    (hr : InRange L.target ik (((o₁ : Int) - o₂) / sz))
    (h : ∀ M, KeepsP m₀ M → MemOK M →
      Exec L E log Q (.stmt .null k a stk (storeMem M b n (((o₁ : Int) - o₂) / sz)))) :
    Exec L E log Q (.stmt (.init x #[.store #[] (diffCE rg tg lvg pTg lfg es ftyg geng tyg catg lg q sz ty cat loc)])
      k a stk m₀) := by
  refine exec_initEnter hb hlv hiv.not_comp (hiv.no_bf _ _)
    ((exec_diffCall notAsm_init hs hI hok₀ hbg hv hq hbk hl hsz hmod hk hr).bind ?_)
  rintro _ ⟨M, fp, hk', hok, rfl⟩
  obtain ⟨blk, hblk, hcok⟩ := hcb
  exact exec_initValInt (s := sg) hiv.not_comp (hiv.access _) hiv.not_vol ⟨blk, by rw [KeepsP.old hk' hbl]; exact hblk, readOK_of_cellOK hcok⟩
    (h M hk' hok)

end VerifiedCC.Logic
