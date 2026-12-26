/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCLogic.IncCmp
import VerifiedCCLogic.AssignLv
import VerifiedCCLogic.PEAvoid

/-!
# An assignment through `*(O + I)`, `I` an increment

`*(out + len++) = R` (`out[len++] = letters[place]`): an assignment
whose left operand designates the object `O + I` points to, for `O` a
pointer expression without side effects (a `PE`), `I` a prefix or
postfix `++`/`--` on an integer variable (as `exec_incDec`'s, `Inc`),
and `R` an integer right operand without side effects. The operands of
the assignment, and those of the pointer addition, are unsequenced
(C17 6.5p1, 6.5.16p3); the store of `I` may be made at once or deferred
(`Red.defer`), a deferred one staying pending past the pointer addition,
the indirection and the assignment (`Red.pendLift`, 6.5p1: the value
computations of `+`, `*` and `=` need not wait for an operand's side
effect), and the assignment's own store may be deferred too. Every order
gives the same result (`exec_asgInc`): the value of `R`, with `I`'s
variable updated and `R`'s value stored in the object at `q`, the value
of `O` advanced by `I`'s value (6.5.6p8).

The orders are defined (6.5p2) when no access of `O` or `R` is to `I`'s
variable (`LoadsAvoid`: no lvalue they read may designate its object),
and the assignment's object is not `I`'s variable. While `I`'s store is
pending or made, `O` and `R` evaluate in the memory before or after it:
their values must agree there (`ValsAgree`), as they do when no lvalue
they read is the variable.

The forms of the evaluation are by level: `I`'s (`IF`), those of `O + I`
(`PF`, with `I`'s value known `PV`), of `*(O + I)` (`DF`, `LV`), and of
the assignment (`AF`). A level's form with `I`'s store pending carries
the store over it (`.pend (incPend …) _`); one with the store made is in
the memory after it.
-/

namespace VerifiedCC.Logic

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.C

/-- The writes of `fp` are to block `bx`. -/
def WAt (bx : BlockId) (fp : Footprint) : Prop := ∀ t ∈ fp, t.write = true → t.blk = bx

section
variable {bx : BlockId}

theorem wat_reads {fp : Footprint} (h : Reads fp) : WAt bx fp := by
  intro t ht hw; rw [h t ht] at hw; cases hw

theorem wat_append {f g : Footprint} (hf : WAt bx f) (hg : WAt bx g) : WAt bx (f ++ g) := by
  intro t ht hw
  rcases List.mem_append.1 ht with ht | ht
  · exact hf t ht hw
  · exact hg t ht hw

theorem wat_nil : WAt bx [] := fun _ h => by cases h

theorem wat_of_last {fp : Footprint} {t : Touch} (hl : fp.getLast? = some t) (ht : t.blk = bx)
    (hr : Reads fp.dropLast) : WAt bx fp := by
  obtain ⟨l, rfl⟩ : ∃ l, fp = l ++ [t] := by
    rw [List.getLast?_eq_some_iff] at hl
    exact hl
  intro y hy hw
  rcases List.mem_append.1 hy with hy | hy
  · have : y ∈ (l ++ [t]).dropLast := by simpa using hy
    rw [hr y this] at hw; cases hw
  · simp at hy; subst hy; exact ht

/-- **Reads off `bx` conflict with no writes to `bx`**, either way. -/
theorem not_conflict_avoid {f g : Footprint} (hf : Reads f) (ha : ∀ t ∈ f, t.blk ≠ bx) (hg : WAt bx g) :
    ¬ Conflict f g ∧ ¬ Conflict g f := by
  constructor
  · rintro ⟨x, hx, y, hy, hs, hw⟩
    rcases hw with hw | hw
    · rw [hf x hx] at hw; cases hw
    · exact ha x hx (hs.2.2.1.trans (hg y hy hw))
  · rintro ⟨x, hx, y, hy, hs, hw⟩
    rcases hw with hw | hw
    · exact ha y hy (hs.2.2.1.symm.trans (hg x hx hw))
    · rw [hf y hy] at hw; cases hw

theorem noConflict_pair {f g : Footprint} (h₁ : ¬ Conflict f g) (h₂ : ¬ Conflict g f) : NoConflict [f, g] := by
  intro i j f₁ f₂ hij hi hj hc
  match i, j, hi, hj with
  | 0, 0, _, _ => exact hij rfl
  | 0, 1, hi, hj => simp at hi hj; subst hi; subst hj; exact h₁ hc
  | 1, 0, hi, hj => simp at hi hj; subst hi; subst hj; exact h₂ hc
  | 1, 1, _, _ => exact hij rfl

theorem not_kidsConflict_pair {n : ExprNode} {k₁ k₂ : RExpr} (h₁ : ¬ Conflict k₁.touched k₂.touched)
    (h₂ : ¬ Conflict k₂.touched k₁.touched) : ¬ KidsConflict (unseqKids n [k₁, k₂]) := by
  intro hc
  obtain ⟨i, j, ki, kj, hij, hi, hj, hcf⟩ := hc.of_unseq
  match i, j, hi, hj with
  | 0, 0, _, _ => exact hij rfl
  | 0, 1, hi, hj => simp at hi hj; subst hi; subst hj; exact h₁ hcf
  | 1, 0, hi, hj => simp at hi hj; subst hi; subst hj; exact h₂ hcf
  | 1, 1, _, _ => exact hij rfl

theorem not_kidsConflict_one {n : ExprNode} {k : RExpr} : ¬ KidsConflict (unseqKids n [k]) := by
  intro hc
  obtain ⟨i, j, ki, kj, hij, hi, hj, -⟩ := hc.of_unseq
  match i, j, hi, hj with
  | 0, 0, _, _ => exact hij rfl

/-- A write to an object of another block clashes with no write of `fp`. -/
theorem not_writeClash_wat {fp : Footprint} {t : Touch} (h : WAt bx fp) (ht : t.blk ≠ bx) : ¬ WriteClash fp t := by
  rintro ⟨y, hy, hw, -, hs⟩
  exact ht (hs.2.2.1.symm.trans (h y hy hw))

end

/-! ### Conflicts and positions of nodes -/

theorem not_exprConflict_pend' {st : PendStore} {e : RExpr} (h : ¬ ExprConflict e) : ¬ ExprConflict (.pend st e) := by
  rintro ⟨n', ty', kids, r', e', hp, hc⟩
  cases hp with
  | pend hp => exact h ⟨n', ty', kids, _, _, hp, hc⟩

theorem not_exprConflict_one {n : ExprNode} {ty : QualType} {k : RExpr} (h : ¬ ExprConflict k) :
    ¬ ExprConflict (.op n ty [k]) := by
  rintro ⟨n', ty', kids, r', e', hp, hc⟩
  rcases plug_single hp with ⟨he, -⟩ | ⟨k', hp', -⟩
  · cases he; exact not_kidsConflict_one hc
  · exact h ⟨n', ty', kids, _, _, hp', hc⟩

theorem not_exprConflict_two {n : ExprNode} {ty : QualType} {k₁ k₂ : RExpr} (h₁ : ¬ ExprConflict k₁)
    (h₂ : ¬ ExprConflict k₂) (hk : ¬ KidsConflict (unseqKids n [k₁, k₂])) : ¬ ExprConflict (.op n ty [k₁, k₂]) := by
  rintro ⟨n', ty', kids, r', e', hp, hc⟩
  rcases plug_pair hp with ⟨he, -⟩ | ⟨k', hp', -⟩ | ⟨k', hp', -⟩
  · cases he; exact hk hc
  · exact h₁ ⟨n', ty', kids, _, _, hp', hc⟩
  · exact h₂ ⟨n', ty', kids, _, _, hp', hc⟩

theorem not_exprConflict_loc {p : Ptr} {fp : Footprint} : ¬ ExprConflict (.loc p fp) := by
  rintro ⟨_, _, _, _, _, hp, -⟩; cases (plug_loc hp).1

theorem inert_loc {L : Linked} {a : Act} {m : Mem} {p : Ptr} {fp : Footprint} : Inert L a m (.loc p fp) where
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
    | placed _ hs => simp [RedInSlice] at hs
    | picked _ hrc => obtain ⟨_, _, _, _, hrt, -⟩ := hrc; simp [readTarget] at hrt
    | volObj hacc => simp [accessed] at hacc
    | nullptrAccess hn => simp [NullptrRedex] at hn
    | bitField _ hbf => cases hbf
    | volBitField hba => simp [bfAccessed] at hba
    | volAgg hacc => simp [accessed] at hacc
    | volVa hva => simp [vaAccessed] at hva
  slice := by intro hs; simp [RedInSlice] at hs

/-! ### Memories -/

theorem update_comm {m : Mem} {b₁ b₂ : BlockId} {x y : Block} (hne : b₁ ≠ b₂) :
    (m.update b₁ x).update b₂ y = (m.update b₂ y).update b₁ x := by
  simp only [Mem.update, Mem.mk.injEq]
  refine ⟨?_, by simp⟩
  funext b
  by_cases h₁ : b = b₁ <;> by_cases h₂ : b = b₂
  · exact absurd (h₁.symm.trans h₂) hne
  · simp [h₁, hne]
  · simp [h₂, Ne.symm hne]
  · simp [h₁, h₂]

theorem setMem_comm {m : Mem} {b₁ b₂ : BlockId} {o₁ o₂ : Nat} {bs₁ bs₂ : List AByte} (hne : b₁ ≠ b₂) :
    setMem (setMem m b₁ o₁ bs₁) b₂ o₂ bs₂ = setMem (setMem m b₂ o₂ bs₂) b₁ o₁ bs₁ := by
  have e₁ : (setMem m b₁ o₁ bs₁).blocks b₂ = m.blocks b₂ := setMem_blocks_ne (Ne.symm hne)
  have e₂ : (setMem m b₂ o₂ bs₂).blocks b₁ = m.blocks b₁ := setMem_blocks_ne hne
  rw [setMem.eq_def (setMem m b₁ o₁ bs₁), e₁, setMem.eq_def (setMem m b₂ o₂ bs₂), e₂]
  cases h₂ : m.blocks b₂ <;> cases h₁ : m.blocks b₁ <;> simp only [setMem, h₁, h₂]
  exact update_comm hne

/-! ### Pure operands in an agreeing memory -/

theorem Sub.trans {e₀ k e : Ast.Expr} (h₁ : Sub e₀ k) (h₂ : Sub k e) : Sub e₀ e := by
  induction h₂ with
  | refl => exact h₁
  | kid _ hk ih => exact .kid ih hk

theorem ValsAgree.symm {X : Ctx} {m' m : Mem} {e : Ast.Expr} (h : ValsAgree X m' m e) : ValsAgree X m m' e :=
  ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩

theorem valsAgree_refl {X : Ctx} {m : Mem} (e : Ast.Expr) : ValsAgree X m m e := ⟨rfl, rfl, rfl⟩

theorem LoadsAvoid.agree {X : Ctx} {m' m : Mem} {bx : BlockId} {e : Ast.Expr} (h : LoadsAvoid X m bx e)
    (hag : ∀ e₀, Sub e₀ e → ValsAgree X m' m e₀) : LoadsAvoid X m' bx e := by
  intro s cst fe rp ty cat loc hs p hp
  rw [(hag s (Sub.trans (.kid .refl .conv) hs)).2.2] at hp
  exact h s cst fe rp ty cat loc hs p hp

theorem TAvoid.src {bx : BlockId} {e : Ast.Expr} : TAvoid bx (.src e) := fun _ h => by cases h

section
variable {X : Ctx} {M m : Mem} {bx : BlockId} {e : Ast.Expr}

/-- **A step of a pure operand** evaluated in a memory `M` where its
values are those of `m`: the memory is kept, the form is one in `m`, its
accesses still avoid `bx`, and it has less work left. -/
theorem PE.step_agree (hag : ∀ e₀, Sub e₀ e → ValsAgree X M m e₀) (hav : LoadsAvoid X m bx e) {k : RExpr}
    (h : PE X m e k) (ha : TAvoid bx k) {r₀ x k' : RExpr} {M' : Mem} (hp : Plug k r₀ x k')
    (hred : Red X r₀ M x M') : M' = M ∧ PE X m e k' ∧ TAvoid bx k' ∧ W k' < W k := by
  have hM := h.agree hag
  obtain ⟨e₀, he₀, back⟩ := plug_PE hp hM
  obtain ⟨rfl, hx, hw⟩ := red_PE he₀ hred
  exact ⟨rfl, (back hx).agree fun e₁ hs => (hag e₁ hs).symm, red_PE_avoid hM ha (hav.agree hag) hp hred,
    plug_W hp hw⟩

theorem PE.inert_agree {L : Linked} {a : Act} {M m : Mem} {e : Ast.Expr}
    (hag : ∀ e₀, Sub e₀ e → ValsAgree ⟨L, a⟩ M m e₀) {k : RExpr} (h : PE ⟨L, a⟩ m e k) {r₀ x k' : RExpr}
    (hp : Plug k r₀ x k') : Inert L a M r₀ := by
  obtain ⟨_, he₀, -⟩ := plug_PE hp (h.agree hag); exact he₀.inert

theorem PE.inertRet_agree {L : Linked} {a : Act} {M m : Mem} {e : Ast.Expr}
    (hag : ∀ e₀, Sub e₀ e → ValsAgree ⟨L, a⟩ M m e₀) {k : RExpr} (h : PE ⟨L, a⟩ m e k) {r₀ x k' : RExpr}
    (hp : PlugRet k r₀ x k') : Inert L a M r₀ := by
  obtain ⟨_, he₀⟩ := plugRet_PE hp (h.agree hag); exact he₀.inert

/-- The accesses of a pure operand's forms are reads, off `bx`: they
conflict with no writes to `bx`. -/
theorem PE.not_conflict {k : RExpr} (h : PE X m e k) (ha : TAvoid bx k) {g : Footprint} (hg : WAt bx g) :
    ¬ Conflict k.touched g ∧ ¬ Conflict g k.touched :=
  not_conflict_avoid h.reads ha hg

end

/-! ### The shape of the evaluation -/

/-- The syntax of `*(O + I) = R` and the numbers of its evaluation: `I`
is `.incDec pre inc lv k ct fe` on the variable `lv` whose cell, at
block `bx`, holds `x` (`Inc`, with `s`, `al`, `kl`, `r` as there); `O`'s
value points at offset `o0` of block `bo`, and the object assigned is at
offset `off`; `c`, `alA` are its access, `w` the value stored, `bs` its
bytes. -/
structure IAS where
  O : Ast.Expr
  R : Ast.Expr
  lv : Ast.Expr
  pre : Bool
  inc : Bool
  k : ArithKind
  ct : QualType
  fe : Bool
  tyI : QualType
  catI : ValueCat
  locI : SrcPos
  sz : Nat
  sub : Bool
  tP : QualType
  catP : ValueCat
  locP : SrcPos
  sb : Bool
  tL : QualType
  lL : SrcPos
  ty : QualType
  cat : ValueCat
  loc : SrcPos
  bx : BlockId
  n : Nat
  s : Bool
  al : Nat
  x : Int
  r : Int
  kl : IntKind
  bo : BlockId
  o0 : Nat
  off : Nat
  c : Chunk
  alA : Nat
  w : Val
  bs : List AByte

namespace IAS
variable (S : IAS)

/-- `I`. -/
abbrev I : Ast.Expr := .mk (.incDec S.pre S.inc S.lv S.k S.ct S.fe) S.tyI S.catI S.locI
/-- `O + I`. -/
abbrev P : Ast.Expr := .mk (.ptrAdd S.O S.I S.sz S.sub) S.tP S.catP S.locP
/-- `*(O + I)`. -/
abbrev Lx : Ast.Expr := .mk (.deref S.P S.sb) S.tL .lvalue S.lL
/-- `*(O + I) = R`. -/
abbrev A : Ast.Expr := .mk (.assign S.Lx S.R) S.ty S.cat S.loc
/-- `I`'s value. -/
abbrev vI (T : Target) : Int := incVal T S.pre S.kl S.x S.r
/-- The value `I` stores. -/
abbrev wI (T : Target) : Int := convInt T S.kl S.r
/-- `I`'s pending store. -/
abbrev iP (T : Target) : PendStore := incPend S.bx S.n (S.wI T)
/-- The assignment's pending store. -/
abbrev aP : PendStore := asgLPend S.bo S.off S.bs
/-- The object assigned. -/
abbrev q : Ptr := .blk S.bo S.off .whole
/-- The memory after `I`'s store. -/
abbrev mS (T : Target) (m : Mem) : Mem := storeMem m S.bx S.n (S.wI T)

end IAS

/-- **The premises of `*(O + I) = R`** (module documentation). -/
structure IAS.OK (L : Linked) (a : Act) (m : Mem) (S : IAS) : Prop where
  inc : Inc ⟨L, a⟩ m S.lv S.inc S.k S.ct S.bx S.n S.s S.al S.x S.r S.kl
  ptr : ptrVal ⟨L, a⟩ m S.O = some (.blk S.bo S.o0 .whole)
  add : addPtr m (.blk S.bo S.o0 .whole) ((if S.sub then -S.vI L.target else S.vI L.target) * S.sz) = some S.q
  ne : S.bo ≠ S.bx
  vol : volFree ⟨L, a⟩ S.Lx = true
  acc : accessOf L.target (L.enums a.unit) S.tL = some (S.c, S.alA)
  slot : SlotAt m S.bo S.off S.c.size S.alA
  enc : Mem.encode S.c S.w = some S.bs
  val : AsgVal ⟨L, a⟩ m S.Lx S.R S.c S.w
  agO : ∀ e₀, Sub e₀ S.O → ValsAgree ⟨L, a⟩ (S.mS L.target m) m e₀
  agR : ∀ e₀, Sub e₀ S.R → ValsAgree ⟨L, a⟩ (S.mS L.target m) m e₀
  avO : LoadsAvoid ⟨L, a⟩ m S.bx S.O
  avR : LoadsAvoid ⟨L, a⟩ m S.bx S.R

/-! ### Values in a memory with the same blocks

`pureVal`, `ptrVal` and `locVal` read only a memory's blocks: a memory
that differs from another in its choices (`Mem.commit`) gives every
expression the same values (`valsAgree_of_blocks`). -/

section BlocksOnly
variable {m' m : Mem} (h : m'.blocks = m.blocks)
include h

theorem vlaExact_blocks (T : Target) (P : Program) (a : Act) (t : CType) : vlaExact T P a m' t = vlaExact T P a m t := by
  fun_induction vlaExact T P a m t <;> simp_all [vlaExact, boundVal]

theorem decayExtent_blocks (L : Linked) (a : Act) (e : Expr) : decayExtent L a m' e = decayExtent L a m e := by
  simp only [decayExtent, vlaExact_blocks h]

theorem addPtr_blocks (p : Ptr) (k : Int) : addPtr m' p k = addPtr m p k := by
  cases p <;> simp [addPtr, h]

theorem cellValAt_blocks (b : BlockId) (off n : Nat) (s : Bool) (al : Nat) : cellValAt m' b off n s al = cellValAt m b off n s al := by
  simp [cellValAt, h]

theorem cellVal_blocks (b : BlockId) (n : Nat) (s : Bool) (al : Nat) : cellVal m' b n s al = cellVal m b n s al := by
  simp [cellVal, h]

theorem ptrCellAt_blocks (b : BlockId) (off al : Nat) : ptrCellAt m' b off al = ptrCellAt m b off al := by
  simp [ptrCellAt, h]

theorem readVal_blocks (X : Ctx) (r : VarRef) (t : QualType) : readVal X m' r t = readVal X m r t := by
  simp only [readVal, cellVal_blocks h]

theorem readPtr_blocks (X : Ctx) (r : VarRef) (t : QualType) : readPtr X m' r t = readPtr X m r t := by
  simp only [readPtr, ptrCellAt_blocks h]

theorem memberPtr_blocks (X : Ctx) (c : CompositeId) (i : Nat) (p : Ptr) : memberPtr X m' c i p = memberPtr X m c i p := by
  cases p <;> simp only [memberPtr, addPtr_blocks h]

theorem decayPtr_blocks (X : Ctx) (e : Ast.Expr) : decayPtr X m' e = decayPtr X m e := by
  unfold decayPtr; split <;> simp only [decayExtent_blocks h, h, memberPtr_blocks h]

theorem castPtr_blocks (X : Ctx) (src dst : CType) (p : Ptr) : castPtr X m' src dst p = castPtr X m src dst p := by
  simp only [castPtr, h]

theorem ptrDiffVal_blocks (T : Target) (k : IntKind) (sz : Nat) (p q : Ptr) : ptrDiffVal T m' k sz p q = ptrDiffVal T m k sz p q := by
  unfold ptrDiffVal liveObjB; rw [h]

theorem valsAgree_of_blocks (X : Ctx) (e : Ast.Expr) : ValsAgree X m' m e := by
  suffices H : (∀ e, pureVal X m' e = pureVal X m e) ∧ (∀ e, locVal X m' e = locVal X m e) ∧
      (∀ e, ptrVal X m' e = ptrVal X m e) from ⟨H.1 e, H.2.2 e, H.2.1 e⟩
  apply pureVal.mutual_induct X m
  all_goals intros
  all_goals (try simp only [pureVal, ptrVal, readVal_blocks h, readPtr_blocks h, cellValAt_blocks h,
    ptrCellAt_blocks h, addPtr_blocks h, decayPtr_blocks h, castPtr_blocks h, ptrDiffVal_blocks h,
    memberPtr_blocks h, *])
  all_goals (try simp only [locVal, memberPtr_blocks h, *])
  all_goals simp

end BlocksOnly

/-- **`p` is fixed at offset `off` of `b`** in `m`: memory reads it as the
literal `.blk b off .whole`, and pointer arithmetic or an access through it
records no choice (`Mem.commitAdd`). It is the literal pointer, or an
ambiguous one (`Ptr.amb`, `malloc`'s) whose choice is already made, for its
second block. -/
def PtrFixed (m : Mem) (p : Ptr) (b : BlockId) (off : Nat) : Prop :=
  p = .blk b off .whole ∨ ∃ b₁ i, p = .amb b₁ b i .whole ∧ off = 0 ∧ m.choiceOf i = some true

namespace PtrFixed
variable {m M : Mem} {p : Ptr} {b : BlockId} {off : Nat}

theorem blk (b : BlockId) (off : Nat) : PtrFixed m (.blk b off .whole) b off := .inl rfl

theorem norm (h : PtrFixed m p b off) : m.norm p = .blk b off .whole := by
  rcases h with rfl | ⟨b₁, i, rfl, rfl, hc⟩
  · rfl
  · simp [Mem.norm, hc]

theorem commitAdd (h : PtrFixed m p b off) (k : Int) : m.commitAdd p k = m := by
  rcases h with rfl | ⟨b₁, i, rfl, rfl, hc⟩
  · unfold Mem.commitAdd; split <;> simp [Mem.commit]
  · unfold Mem.commitAdd; split <;> simp [Mem.commit, hc]

/-- A memory with `m`'s choices has `p` fixed alike. -/
theorem of_choices (h : PtrFixed m p b off) (hc : M.ambChoice = m.ambChoice) (hr : M.ambRep = m.ambRep) :
    PtrFixed M p b off := by
  rcases h with rfl | ⟨b₁, i, rfl, rfl, h⟩
  · exact .inl rfl
  · exact .inr ⟨b₁, i, rfl, rfl, by simpa [Mem.choiceOf, hc, hr] using h⟩

end PtrFixed

/-- Revealing addresses keeps the choices. -/
theorem revealMore_choices {m M : Mem} (h : Mem.RevealMore m M) : M.ambChoice = m.ambChoice ∧ M.ambRep = m.ambRep := by
  induction h with
  | refl => exact ⟨rfl, rfl⟩
  | step hr _ ih =>
    cases hr with
    | known => exact ih
    | fresh => exact ih
  | dead hr _ ih =>
    cases hr with
    | fresh => exact ih
    | _ => exact ih

theorem storeMem_choices (m : Mem) (b : BlockId) (n : Nat) (v : Int) :
    (storeMem m b n v).ambChoice = m.ambChoice ∧ (storeMem m b n v).ambRep = m.ambRep := by
  unfold storeMem; split <;> exact ⟨rfl, rfl⟩

/-- **The premises of `*(O + I)`**, those of `IAS.OK` the levels up to the
indirection use (`IF`, `PF`, `DF`, and the read of `*(O + I)`,
`TrackerTheorems/Logic/IncCall1.lean`): an lvalue `*(O + I)` read rather
than assigned meets them too (`TrackerTheorems/VCG/IncIdx.lean`). -/
structure IAS.PtrOK (L : Linked) (a : Act) (m : Mem) (S : IAS) : Prop where
  inc : Inc ⟨L, a⟩ m S.lv S.inc S.k S.ct S.bx S.n S.s S.al S.x S.r S.kl
  ptr : ∃ p, ptrVal ⟨L, a⟩ m S.O = some p ∧ PtrFixed m p S.bo S.o0
  add : addPtr m (.blk S.bo S.o0 .whole) ((if S.sub then -S.vI L.target else S.vI L.target) * S.sz) = some S.q
  ne : S.bo ≠ S.bx
  vol : volFree ⟨L, a⟩ S.Lx = true
  agO : ∀ e₀, Sub e₀ S.O → ValsAgree ⟨L, a⟩ (S.mS L.target m) m e₀
  avO : LoadsAvoid ⟨L, a⟩ m S.bx S.O

theorem IAS.OK.toPtrOK {L : Linked} {a : Act} {m : Mem} {S : IAS} (hS : S.OK L a m) : S.PtrOK L a m :=
  ⟨hS.inc, ⟨_, hS.ptr, .blk _ _⟩, hS.add, hS.ne, hS.vol, hS.agO, hS.avO⟩

instance {L : Linked} {a : Act} {m : Mem} {S : IAS} : CoeOut (S.OK L a m) (S.PtrOK L a m) := ⟨IAS.OK.toPtrOK⟩

/-! ### The forms -/

section
variable (L : Linked) (a : Act) (m : Mem) (S : IAS)

/-- The forms of `I`, before its store. -/
inductive IF : RExpr → Prop
  | src : IF (.src S.I)
  | node {kl} : PE ⟨L, a⟩ m S.lv kl → IF (.op (.incDec S.pre S.inc S.lv S.k S.ct S.fe) S.tyI [kl])
  | pend {fp} : WAt S.bx fp → IF (.pend (S.iP L.target) (.val (.int (S.vI L.target)) fp))

/-- The forms of `O + I` with `I`'s value known. -/
inductive PV : RExpr → Prop
  | node {kO fp} : PE ⟨L, a⟩ m S.O kO → TAvoid S.bx kO → WAt S.bx fp →
      PV (.op (.ptrAdd S.O S.I S.sz S.sub) S.tP [kO, .val (.int (S.vI L.target)) fp])
  | val {fp} : WAt S.bx fp → PV (.val (.ptr S.q) fp)

/-- The forms of `O + I`, in the memory before `I`'s store or after it. -/
inductive PF : RExpr → Mem → Prop
  | src : PF (.src S.P) m
  | node {kO kI} : PE ⟨L, a⟩ m S.O kO → TAvoid S.bx kO → IF L a m S kI →
      PF (.op (.ptrAdd S.O S.I S.sz S.sub) S.tP [kO, kI]) m
  | vd {k} : PV L a m S k → PF k (S.mS L.target m)
  | vp {k} : PV L a m S k → PF (.pend (S.iP L.target) k) m

/-- The forms of `*(O + I)` with `I`'s value known. -/
inductive LV : RExpr → Prop
  | node {k} : PV L a m S k → LV (.op (.deref S.P S.sb) S.tL [k])
  | loc {fp} : WAt S.bx fp → LV (.loc S.q fp)

/-- The forms of `*(O + I)`. -/
inductive DF : RExpr → Mem → Prop
  | src : DF (.src S.Lx) m
  | node {k M} : PF L a m S k M → DF (.op (.deref S.P S.sb) S.tL [k]) M
  | vd {k} : LV L a m S k → DF k (S.mS L.target m)
  | vp {k} : LV L a m S k → DF (.pend (S.iP L.target) k) m

/-- The forms of `*(O + I) = R`. -/
inductive AF : RExpr → Mem → Prop
  | src : AF (.src S.A) m
  | node {kL kR M} : DF L a m S kL M → PE ⟨L, a⟩ m S.R kR → TAvoid S.bx kR →
      AF (.op (.assign S.Lx S.R) S.ty [kL, kR]) M
  | vp {kL kR} : LV L a m S kL → PE ⟨L, a⟩ m S.R kR → TAvoid S.bx kR →
      AF (.pend (S.iP L.target) (.op (.assign S.Lx S.R) S.ty [kL, kR])) m
  | done {fp} : AF (.val S.w fp) (setMem (S.mS L.target m) S.bo S.off S.bs)
  | pA {fp} : AF (.pend S.aP (.val S.w fp)) (S.mS L.target m)
  | pI {fp} : AF (.pend (S.iP L.target) (.val S.w fp)) (setMem m S.bo S.off S.bs)
  | pIA {fp} : AF (.pend (S.iP L.target) (.pend S.aP (.val S.w fp))) m

end

/-! ### The work left -/

/-- In `O + I`. -/
def pW (O lv : Ast.Expr) : RExpr → Nat
  | .src _ => ew O + 2 * (ew lv + 3) + 3
  | .op _ _ [kO, kI] => W kO + 2 * incW lv kI + 2
  | .pend _ k => pW O lv k + 1
  | _ => 0

/-- In `*(O + I)`. -/
def dW (O lv : Ast.Expr) : RExpr → Nat
  | .src _ => 2 * (ew O + 2 * (ew lv + 3) + 3) + 2
  | .op _ _ [k] => 2 * pW O lv k + 1
  | .pend _ k => dW O lv k + 1
  | _ => 0

/-- In `*(O + I) = R`. -/
def aW (O lv R : Ast.Expr) : RExpr → Nat
  | .src _ => 2 * (2 * (ew O + 2 * (ew lv + 3) + 3) + 2) + ew R + 3
  | .op _ _ [kL, kR] => 2 * dW O lv kL + W kR + 2
  | .pend _ k => aW O lv R k + 1
  | _ => 0

/-! ### `I` -/

/-- **The steps of the node of `I`**, with the writes of its accesses:
to its variable's block. -/
theorem Inc.red_node_wat {X : Ctx} {m : Mem} {lhs : Ast.Expr} {inc : Bool} {k : ArithKind} {ct : QualType}
    {b n : Nat} {s : Bool} {al : Nat} {x r : Int} {kl : IntKind}
    (h : Inc X m lhs inc k ct b n s al x r kl) {pre fe : Bool} {ty : QualType} {kk : RExpr}
    (hl : PE X m lhs kk) {r' : RExpr} {m' : Mem} (hred : Red X (.op (.incDec pre inc lhs k ct fe) ty [kk]) m r' m') :
    (∃ fp, WAt b fp ∧ r' = .val (.int (incVal X.L.target pre kl x r)) fp ∧
        m' = storeMem m b n (convInt X.L.target kl r)) ∨
      (∃ fp, WAt b fp ∧ r' = .pend (incPend b n (convInt X.L.target kl r)) (.val (.int (incVal X.L.target pre kl x r)) fp) ∧
        m' = m) := by
  have hwp : ∀ st v fp, r' = .pend st (.val v fp) → WAt b fp := by
    intro st v fp he
    subst he
    generalize hr' : RExpr.pend st (.val v fp) = r'' at hred
    cases hred
    all_goals first | (cases hr'; done) | skip
    case defer =>
      simp only [RExpr.pend.injEq, RExpr.val.injEq] at hr'
      obtain ⟨-, -, rfl⟩ := hr'
      obtain ⟨-, -, hlast, hr⟩ := h.red_val hl ‹Red _ _ _ (.val _ _) _›; exact wat_of_last hlast rfl hr
    all_goals exact absurd (getElem_singleton_pend ‹_›) (fun he => by subst he; exact hl.not_pend)
  rcases h.red_node hl hred with ⟨fp, rfl, rfl⟩ | ⟨fp, rfl, rfl⟩
  · obtain ⟨-, -, hlast, hr⟩ := h.red_val hl hred
    exact .inl ⟨fp, wat_of_last hlast rfl hr, rfl, rfl⟩
  · exact .inr ⟨fp, hwp _ _ _ rfl, rfl, rfl⟩

section
variable {L : Linked} {a : Act} {m : Mem} {S : IAS}

theorem IF.not_done {k : RExpr} (h : IF L a m S k) : k.done = none := by cases h <;> rfl

theorem IF.wat {k : RExpr} (h : IF L a m S k) : WAt S.bx k.touched := by
  cases h with
  | src => exact wat_nil
  | node hl => simpa [RExpr.touched, touchedList] using wat_reads (bx := S.bx) hl.reads
  | pend hf => simpa [RExpr.touched] using hf

theorem IF.nc {k : RExpr} (h : IF L a m S k) : ¬ ExprConflict k := by
  cases h with
  | src => exact not_exprConflict_src
  | node hl => exact not_exprConflict_single hl
  | pend => exact not_exprConflict_pend

theorem IF.not_loc {k : RExpr} (h : IF L a m S k) : ∀ p fp, k ≠ .loc p fp := by
  intro p fp he; cases h <;> cases he

theorem IF.not_pendLift {k : RExpr} (h : IF L a m S k) {st : PendStore} {e : RExpr} (he : k = .pend st e) :
    st = S.iP L.target ∧ ∃ fp, e = .val (.int (S.vI L.target)) fp ∧ WAt S.bx fp := by
  cases h <;> cases he; exact ⟨rfl, _, rfl, ‹_›⟩

variable (hS : S.PtrOK L a m)
include hS

theorem IF.inert {k r₀ x k' : RExpr} (h : IF L a m S k) (hp : Plug k r₀ x k') : Inert L a m r₀ := by
  cases h with
  | src => obtain ⟨rfl, -⟩ := plug_src hp; exact inert_src (by intros; simp)
  | node hl =>
    rcases plug_single hp with ⟨rfl, -⟩ | ⟨_, hp', -⟩
    · exact hS.inc.inert_node hl
    · obtain ⟨_, he₀, -⟩ := plug_PE hp' hl; exact he₀.inert
  | pend =>
    cases hp with
    | here => exact hS.inc.inert_pend
    | pend hp' => obtain ⟨rfl, -⟩ := plug_val hp'; exact inert_val

theorem IF.inertRet {k r₀ x k' : RExpr} (h : IF L a m S k) (hp : PlugRet k r₀ x k') : Inert L a m r₀ := by
  cases h with
  | src => obtain ⟨rfl, -⟩ := plugRet_src hp; exact inert_src (by intros; simp)
  | node hl =>
    rcases plugRet_single hp with rfl | ⟨_, hp'⟩
    · exact hS.inc.inert_node hl
    · obtain ⟨_, he₀⟩ := plugRet_PE hp' hl; exact he₀.inert
  | pend =>
    cases hp with
    | here => exact hS.inc.inert_pend
    | pend hp' => obtain ⟨rfl, -⟩ := plugRet_val hp'; exact inert_val

/-- **The steps of `I`**: to another of its forms, with less work left,
or to its value, the store made. -/
theorem IF.step {k r₀ x k' : RExpr} {m' : Mem} (h : IF L a m S k) (hp : Plug k r₀ x k')
    (hred : Red ⟨L, a⟩ r₀ m x m') :
    (m' = m ∧ IF L a m S k' ∧ incW S.lv k' < incW S.lv k) ∨
      (∃ fp, k' = .val (.int (S.vI L.target)) fp ∧ WAt S.bx fp ∧ m' = S.mS L.target m) := by
  cases h with
  | src =>
    obtain ⟨rfl, rfl⟩ := plug_src hp
    cases hred with
    | unfold hk' =>
      simp [kidsOf] at hk'; subst hk'
      have hl : Good ⟨L, a⟩ m S.lv := by
        obtain ⟨rr, t, l, he, hb, -⟩ := hS.inc.var
        rw [he]; exact .inr (.inl ⟨rr, t, l, rfl, by simp [hb]⟩)
      exact .inl ⟨rfl, .node (.src hl), by simp [incW, Wl, W]⟩
    | vmUnfold hk' => simp [vmKids] at hk'
  | @node kk hl =>
    rcases plug_single hp with ⟨rfl, rfl⟩ | ⟨kk', hp'', rfl⟩
    · rcases hS.inc.red_node_wat hl hred with ⟨fp, hf, rfl, rfl⟩ | ⟨fp, hf, rfl, rfl⟩
      · exact .inr ⟨fp, rfl, hf, rfl⟩
      · exact .inl ⟨rfl, .pend hf, by simp [incW]⟩
    · obtain ⟨e₀, he₀, back⟩ := plug_PE hp'' hl
      obtain ⟨rfl, hx, hw⟩ := red_PE he₀ hred
      have := plug_W hp'' hw
      exact .inl ⟨rfl, .node (back hx), by simp [incW, Wl]; omega⟩
  | @pend fp hf =>
    cases hp with
    | here =>
      obtain ⟨rfl, rfl⟩ := hS.inc.red_pend hred
      exact .inr ⟨fp, rfl, hf, rfl⟩
    | pend hp'' => obtain ⟨rfl, -⟩ := plug_val hp''; cases hred

/-- `I` has a step. -/
theorem IF.exists {k : RExpr} (h : IF L a m S k) :
    ∃ r₀ x k' m', Plug k r₀ x k' ∧ Red ⟨L, a⟩ r₀ m x m' ∧ r₀.isBuiltin = false := by
  obtain ⟨blk, hb, hok⟩ := cellAt_of_cellVal hS.inc.cell
  cases h with
  | src => exact ⟨_, _, _, _, .here, .unfold rfl, rfl⟩
  | @node kk hl =>
    cases hdl : kk.done with
    | none =>
      obtain ⟨r₀, x', r', hp, ⟨e₀, he₀⟩, hred⟩ := exists_red hl hdl
      exact ⟨_, _, _, _, .kid (i := 0) rfl hp, hred, he₀.not_builtin⟩
    | some _ =>
      obtain ⟨r', m'', hred⟩ := hS.inc.red_exists (pre := S.pre) (fe := S.fe) (ty := S.tyI) hl (by simp [hdl])
        hS.inc.cell
      exact ⟨_, _, _, _, .here, hred, rfl⟩
  | pend => exact ⟨_, _, _, _, .here, .pendFire (by simpa [incPend] using hb) hok.2.1, rfl⟩

end

/-! ### `O + I` -/

section
variable {L : Linked} {a : Act} {m : Mem} {S : IAS}

/-- The value of `O`, once evaluated. -/
theorem IAS.PtrOK.o_done (hS : S.PtrOK L a m) {kO : RExpr} (hO : PE ⟨L, a⟩ m S.O kO) (hd : kO.done.isSome) :
    ∃ p fp, Reads fp ∧ kO = .val (.ptr p) fp ∧ PtrFixed m p S.bo S.o0 := by
  obtain ⟨p, hp, hfx⟩ := hS.ptr
  obtain ⟨q, fp, hq, hf, rfl⟩ := hO.done_ptr hd (by simp [hp])
  rw [hp] at hq; cases hq; exact ⟨_, fp, hf, rfl, hfx⟩

/-- **The pointer addition is inert** in a memory `M` that has `O`'s
block as `m` has it, when `I`'s operand, once a value, is `I`'s value. -/
theorem IAS.PtrOK.inert_ptrAdd (hS : S.PtrOK L a m) {M : Mem} (hsh : shapeOf M S.bo = shapeOf m S.bo)
    (hch : M.ambChoice = m.ambChoice ∧ M.ambRep = m.ambRep) {kO kI : RExpr}
    (hO : PE ⟨L, a⟩ m S.O kO) (htO : TAvoid S.bx kO)
    (hI : kI.done.isSome → ∃ fp, kI = .val (.int (S.vI L.target)) fp ∧ WAt S.bx fp) :
    Inert L a M (.op (.ptrAdd S.O S.I S.sz S.sub) S.tP [kO, kI]) := by
  have hex : ∀ M₁, CellsLE M₁ M → M₁.ambChoice = M.ambChoice ∧ M₁.ambRep = M.ambRep → (∀ k ∈ [kO, kI], k.done.isSome) →
      ∃ r' m', Red ⟨L, a⟩ (.op (.ptrAdd S.O S.I S.sz S.sub) S.tP [kO, kI]) M₁ r' m' := by
    intro M₁ hce hc₁ hd
    obtain ⟨p, f₁, hf₁, rfl, hfx⟩ := hS.o_done hO (hd kO (by simp))
    obtain ⟨f₂, rfl, hf₂⟩ := hI (hd kI (by simp))
    have hc := not_conflict_avoid hf₁ (fun t ht => htO t (by simpa [RExpr.touched] using ht)) hf₂
    refine ⟨_, _, .ptrAdd (p' := S.q) (noConflict_pair hc.1 hc.2) ?_⟩
    rw [(hfx.of_choices (hc₁.1.trans hch.1) (hc₁.2.trans hch.2)).norm]
    exact ptrAdd_of_addPtr ((hce S.bo).trans (.of_eq hsh)) hS.add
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
      | placed hrm hs hn => exact hn (hex _ (cellsLE_revealMore hrm) (revealMore_choices hrm) hs.1)
      | picked _ hrc => obtain ⟨_, _, _, _, hrt, -⟩ := hrc; simp [readTarget] at hrt
      | volObj hacc => simp [accessed] at hacc
      | nullptrAccess hn => simp [NullptrRedex] at hn
      | bitField _ hbf => cases hbf
      | volBitField hba => simp [bfAccessed] at hba
      | volAgg hacc => simp [accessed] at hacc
      | volVa hva => simp [vaAccessed] at hva
      | earlyRead hl => simp [compoundLhs] at hl
      | earlyVolObj hl => simp [compoundLhs] at hl
    slice := fun hs => hex _ (cellsLE_refl M) ⟨rfl, rfl⟩ hs.1 }

/-- The memories `O`, `R` and `I`'s value forms are evaluated in: before
`I`'s store or after it. -/
def IAS.InM (T : Target) (m M : Mem) (S : IAS) : Prop := M = m ∨ M = S.mS T m

theorem IAS.PtrOK.agOM (hS : S.PtrOK L a m) {M : Mem} (hM : S.InM L.target m M) :
    ∀ e₀, Sub e₀ S.O → ValsAgree ⟨L, a⟩ M m e₀ := by
  rcases hM with rfl | rfl
  · exact fun e₀ _ => valsAgree_refl e₀
  · exact hS.agO

theorem IAS.OK.agRM (hS : S.OK L a m) {M : Mem} (hM : S.InM L.target m M) :
    ∀ e₀, Sub e₀ S.R → ValsAgree ⟨L, a⟩ M m e₀ := by
  rcases hM with rfl | rfl
  · exact fun e₀ _ => valsAgree_refl e₀
  · exact hS.agR

theorem IAS.PtrOK.shape (hS : S.PtrOK L a m) {M : Mem} (hM : S.InM L.target m M) : shapeOf M S.bo = shapeOf m S.bo := by
  rcases hM with rfl | rfl
  · rfl
  · exact shapeOf_of_blocks (storeMem_blocks_ne hS.ne)

theorem IAS.InM.choices {T : Target} {M : Mem} (hM : S.InM T m M) : M.ambChoice = m.ambChoice ∧ M.ambRep = m.ambRep := by
  rcases hM with rfl | rfl
  · exact ⟨rfl, rfl⟩
  · exact storeMem_choices _ _ _ _

theorem PV.not_done_node {k : RExpr} (h : PV L a m S k) (hd : k.done = none) :
    ∃ kO fp, k = .op (.ptrAdd S.O S.I S.sz S.sub) S.tP [kO, .val (.int (S.vI L.target)) fp] ∧
      PE ⟨L, a⟩ m S.O kO ∧ TAvoid S.bx kO ∧ WAt S.bx fp := by
  cases h with
  | node hO ht hf => exact ⟨_, _, rfl, hO, ht, hf⟩
  | val => simp [RExpr.done] at hd

theorem PV.wat {k : RExpr} (h : PV L a m S k) : WAt S.bx k.touched := by
  cases h with
  | node hO _ hf => simpa [RExpr.touched, touchedList] using wat_append (wat_reads (bx := S.bx) hO.reads) hf
  | val hf => simpa [RExpr.touched] using hf

theorem PV.nc {k : RExpr} (h : PV L a m S k) : ¬ ExprConflict k := by
  cases h with
  | node hO ht hf =>
    have hc := hO.not_conflict ht (show WAt S.bx (RExpr.val (.int (S.vI L.target)) _).touched from hf)
    exact not_exprConflict_two hO.not_exprConflict not_exprConflict_val (not_kidsConflict_pair hc.1 hc.2)
  | val => exact not_exprConflict_val

theorem PV.not_pend {k : RExpr} (h : PV L a m S k) {st : PendStore} {e : RExpr} : k ≠ .pend st e := by
  cases h <;> simp

variable (hS : S.PtrOK L a m)
include hS

theorem PV.inert {M : Mem} (hM : S.InM L.target m M) {k r₀ x k' : RExpr} (h : PV L a m S k)
    (hp : Plug k r₀ x k') : Inert L a M r₀ := by
  cases h with
  | node hO ht hf =>
    rcases plug_pair hp with ⟨rfl, -⟩ | ⟨_, hp', -⟩ | ⟨_, hp', -⟩
    · exact hS.inert_ptrAdd (hS.shape hM) hM.choices hO ht (fun _ => ⟨_, rfl, hf⟩)
    · exact hO.inert_agree (hS.agOM hM) hp'
    · obtain ⟨rfl, -⟩ := plug_val hp'; exact inert_val
  | val => obtain ⟨rfl, -⟩ := plug_val hp; exact inert_val

theorem PV.inertRet {M : Mem} (hM : S.InM L.target m M) {k r₀ x k' : RExpr} (h : PV L a m S k)
    (hp : PlugRet k r₀ x k') : Inert L a M r₀ := by
  cases h with
  | node hO ht hf =>
    rcases plugRet_pair hp with rfl | ⟨_, hp'⟩ | ⟨_, hp'⟩
    · exact hS.inert_ptrAdd (hS.shape hM) hM.choices hO ht (fun _ => ⟨_, rfl, hf⟩)
    · exact hO.inertRet_agree (hS.agOM hM) hp'
    · obtain ⟨rfl, -⟩ := plugRet_val hp'; exact inert_val
  | val => obtain ⟨rfl, -⟩ := plugRet_val hp; exact inert_val

/-- The pointer addition's step, its operands evaluated: `q`. -/
theorem IAS.PtrOK.red_ptrAdd {M : Mem} (hM : S.InM L.target m M) {kO kI : RExpr} (hO : PE ⟨L, a⟩ m S.O kO)
    {fp : Footprint} (hf : WAt S.bx fp) (hkI : kI = .val (.int (S.vI L.target)) fp) {r' : RExpr} {M' : Mem}
    (hred : Red ⟨L, a⟩ (.op (.ptrAdd S.O S.I S.sz S.sub) S.tP [kO, kI]) M r' M') :
    M' = M ∧ ∃ fp', r' = .val (.ptr S.q) fp' ∧ WAt S.bx fp' := by
  subst hkI
  obtain ⟨b', off', _, blk, he, -, -, -, -, -, -, hq⟩ := addPtr_some hS.add
  cases he
  cases hred
  case ptrAdd =>
    obtain ⟨hq', hf₁⟩ := hO.ptr_inv
    obtain ⟨p, hp, hfx⟩ := hS.ptr
    rw [hp] at hq'; cases hq'
    have hfx' := hfx.of_choices hM.choices.1 hM.choices.2
    have hpa := ‹M.PtrAdd _ _ _›
    rw [hfx'.norm] at hpa
    have := ptrAdd_blk_inv hpa
    subst this
    refine ⟨hfx'.commitAdd _, _, ?_, wat_append (wat_reads hf₁) hf⟩
    rw [hq]
  case pendLift i _ _ _ hk =>
    match i, hk with
    | 0, hk => simp at hk; subst hk; exact hO.not_pend.elim
    | 1, hk => simp at hk
  all_goals simp_all [storeLhs, compoundLhs, vmStride]

/-- **The steps of `O + I` with `I`'s value known**: the memory is kept. -/
theorem PV.step {M : Mem} (hM : S.InM L.target m M) {k r₀ x k' : RExpr} {M' : Mem} (h : PV L a m S k)
    (hp : Plug k r₀ x k') (hred : Red ⟨L, a⟩ r₀ M x M') : M' = M ∧ PV L a m S k' ∧ pW S.O S.lv k' < pW S.O S.lv k := by
  cases h with
  | node hO ht hf =>
    rcases plug_pair hp with ⟨rfl, rfl⟩ | ⟨kO', hp', rfl⟩ | ⟨_, hp', rfl⟩
    · obtain ⟨rfl, fp', rfl, hf'⟩ := hS.red_ptrAdd hM hO hf rfl hred
      exact ⟨rfl, .val hf', by simp [pW]⟩
    · obtain ⟨rfl, hO', ht', hw⟩ := hO.step_agree (hS.agOM hM) hS.avO ht hp' hred
      exact ⟨rfl, .node hO' ht' hf, by simp [pW, incW]; omega⟩
    · obtain ⟨rfl, -⟩ := plug_val hp'; cases hred
  | val => obtain ⟨rfl, -⟩ := plug_val hp; cases hred

theorem PV.exists {M : Mem} (hM : S.InM L.target m M) {k : RExpr} (h : PV L a m S k) (hd : k.done = none) :
    ∃ r₀ x k' M', Plug k r₀ x k' ∧ Red ⟨L, a⟩ r₀ M x M' ∧ r₀.isBuiltin = false := by
  obtain ⟨kO, fp, rfl, hO, ht, hf⟩ := h.not_done_node hd
  have hO' := hO.agree (hS.agOM hM)
  cases hdO : kO.done with
  | none =>
    obtain ⟨r₀, x', r', hp, ⟨e₀, he₀⟩, hred⟩ := exists_red hO' hdO
    exact ⟨_, _, _, _, .kid (i := 0) rfl hp, hred, he₀.not_builtin⟩
  | some _ =>
    obtain ⟨r', M', hred⟩ := (hS.inert_ptrAdd (hS.shape hM) hM.choices hO ht (fun _ => ⟨_, rfl, hf⟩)).slice
      ⟨by intro k hk; simp at hk; rcases hk with rfl | rfl; · rw [hdO]; rfl
          · rfl, by simp [NodeInSlice]⟩
    exact ⟨_, _, _, _, .here, hred, rfl⟩

/-! #### `O + I` -/

omit hS in
theorem PF.inM {k : RExpr} {M : Mem} (h : PF L a m S k M) : S.InM L.target m M := by
  cases h
  · exact .inl rfl
  · exact .inl rfl
  · exact .inr rfl
  · exact .inl rfl

omit hS in
theorem PF.wat {k : RExpr} {M : Mem} (h : PF L a m S k M) : WAt S.bx k.touched := by
  cases h with
  | src => exact wat_nil
  | node hO _ hI => simpa [RExpr.touched, touchedList] using wat_append (wat_reads (bx := S.bx) hO.reads) hI.wat
  | vd hv => exact hv.wat
  | vp hv => simpa [RExpr.touched] using hv.wat

omit hS in
theorem PF.nc {k : RExpr} {M : Mem} (h : PF L a m S k M) : ¬ ExprConflict k := by
  cases h with
  | src => exact not_exprConflict_src
  | node hO ht hI =>
    have hc := hO.not_conflict ht hI.wat
    exact not_exprConflict_two hO.not_exprConflict hI.nc (not_kidsConflict_pair hc.1 hc.2)
  | vd hv => exact hv.nc
  | vp hv => exact not_exprConflict_pend' hv.nc

theorem PF.inert {k r₀ x k' : RExpr} {M : Mem} (h : PF L a m S k M) (hp : Plug k r₀ x k') : Inert L a M r₀ := by
  cases h with
  | src => obtain ⟨rfl, -⟩ := plug_src hp; exact inert_src (by intros; simp)
  | node hO ht hI =>
    rcases plug_pair hp with ⟨rfl, -⟩ | ⟨_, hp', -⟩ | ⟨_, hp', -⟩
    · exact hS.inert_ptrAdd rfl ⟨rfl, rfl⟩ hO ht (fun hd => by rw [hI.not_done] at hd; cases hd)
    · obtain ⟨_, he₀, -⟩ := plug_PE hp' hO; exact he₀.inert
    · exact hI.inert hS hp'
  | vd hv => exact hv.inert hS (.inr rfl) hp
  | vp hv =>
    cases hp with
    | here => exact hS.inc.inert_pend
    | pend hp' => exact hv.inert hS (.inl rfl) hp'

theorem PF.inertRet {k r₀ x k' : RExpr} {M : Mem} (h : PF L a m S k M) (hp : PlugRet k r₀ x k') :
    Inert L a M r₀ := by
  cases h with
  | src => obtain ⟨rfl, -⟩ := plugRet_src hp; exact inert_src (by intros; simp)
  | node hO ht hI =>
    rcases plugRet_pair hp with rfl | ⟨_, hp'⟩ | ⟨_, hp'⟩
    · exact hS.inert_ptrAdd rfl ⟨rfl, rfl⟩ hO ht (fun hd => by rw [hI.not_done] at hd; cases hd)
    · obtain ⟨_, he₀⟩ := plugRet_PE hp' hO; exact he₀.inert
    · exact hI.inertRet hS hp'
  | vd hv => exact hv.inertRet hS (.inr rfl) hp
  | vp hv =>
    cases hp with
    | here => exact hS.inc.inert_pend
    | pend hp' => exact hv.inertRet hS (.inl rfl) hp'

/-- **The steps of `O + I`.** -/
theorem PF.step {k r₀ x k' : RExpr} {M M' : Mem} (h : PF L a m S k M) (hp : Plug k r₀ x k')
    (hred : Red ⟨L, a⟩ r₀ M x M') : PF L a m S k' M' ∧ pW S.O S.lv k' < pW S.O S.lv k := by
  cases h with
  | src =>
    obtain ⟨rfl, rfl⟩ := plug_src hp
    cases hred with
    | unfold hk' =>
      simp [kidsOf] at hk'; subst hk'
      exact ⟨.node (.src (good_of_ptrVal hS.ptr.choose_spec.1)) TAvoid.src .src, by simp [pW, W, incW] <;> omega⟩
    | vmUnfold hk' => simp [vmKids] at hk'
  | @node kO kI hO ht hI =>
    rcases plug_pair hp with ⟨rfl, rfl⟩ | ⟨kO', hp', rfl⟩ | ⟨kI', hp', rfl⟩
    · cases hred
      case pendLift i _ _ _ hk =>
        match i, hk with
        | 0, hk => simp at hk; subst hk; exact hO.not_pend.elim
        | 1, hk =>
          simp at hk; subst hk
          obtain ⟨rfl, fp, rfl, hf⟩ := hI.not_pendLift rfl
          exact ⟨by simpa using PF.vp (.node hO ht hf), by simp [pW, incW]⟩
      all_goals first
        | (simp_all [storeLhs, compoundLhs, vmStride]; done)
        | (cases hI; done)
        | skip
    · obtain ⟨rfl, hO', ht', hw⟩ := hO.step_agree (fun e₀ _ => valsAgree_refl e₀) hS.avO ht hp' hred
      exact ⟨.node hO' ht' hI, by simp [pW]; omega⟩
    · rcases hI.step hS hp' hred with ⟨rfl, hI', hw⟩ | ⟨fp, rfl, hf, rfl⟩
      · exact ⟨.node hO ht hI', by simp [pW]; omega⟩
      · refine ⟨.vd (.node hO ht hf), ?_⟩
        cases hI <;> simp [pW, incW]
  | vd hv =>
    obtain ⟨rfl, hv', hw⟩ := hv.step hS (.inr rfl) hp hred
    exact ⟨.vd hv', hw⟩
  | vp hv =>
    cases hp with
    | here =>
      obtain ⟨rfl, rfl⟩ := hS.inc.red_pend hred
      exact ⟨.vd hv, by simp [pW]⟩
    | pend hp' =>
      obtain ⟨rfl, hv', hw⟩ := hv.step hS (.inl rfl) hp' hred
      exact ⟨.vp hv', by simp [pW]; omega⟩

theorem PF.exists {k : RExpr} {M : Mem} (h : PF L a m S k M) (hd : k.done = none) :
    ∃ r₀ x k' M', Plug k r₀ x k' ∧ Red ⟨L, a⟩ r₀ M x M' ∧ r₀.isBuiltin = false := by
  obtain ⟨blk, hb, hok⟩ := cellAt_of_cellVal hS.inc.cell
  cases h with
  | src => exact ⟨_, _, _, _, .here, .unfold rfl, rfl⟩
  | @node kO kI hO ht hI =>
    cases hdO : kO.done with
    | none =>
      obtain ⟨r₀, x', r', hp, ⟨e₀, he₀⟩, hred⟩ := exists_red hO hdO
      exact ⟨_, _, _, _, .kid (i := 0) rfl hp, hred, he₀.not_builtin⟩
    | some _ =>
      obtain ⟨r₀, x', k', M', hp, hred, hb⟩ := hI.exists hS
      exact ⟨_, _, _, _, .kid (i := 1) rfl hp, hred, hb⟩
  | vd hv => exact hv.exists hS (.inr rfl) hd
  | vp hv => exact ⟨_, _, _, _, .here, .pendFire (by simpa [incPend] using hb) hok.2.1, rfl⟩

end

/-! ### `*(O + I)` -/

section
variable {L : Linked} {a : Act} {m : Mem} {S : IAS}

/-- **The indirection is inert** when its operand, once a value, is `q`. -/
theorem inert_derefQ {M : Mem} {k : RExpr} (hk : k.done.isSome → ∃ fp, k = .val (.ptr S.q) fp) :
    Inert L a M (.op (.deref S.P S.sb) S.tL [k]) := by
  have hex : ∀ M₁, (∀ k' ∈ [k], k'.done.isSome) → ∃ r' m', Red ⟨L, a⟩ (.op (.deref S.P S.sb) S.tL [k]) M₁ r' m' := by
    intro M₁ hd
    obtain ⟨fp, rfl⟩ := hk (hd k (by simp))
    exact ⟨_, _, .deref⟩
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
    slice := fun hs => hex _ hs.1 }

theorem PV.done_q {k : RExpr} (h : PV L a m S k) (hd : k.done.isSome) : ∃ fp, k = .val (.ptr S.q) fp ∧ WAt S.bx fp := by
  cases h with
  | node => simp [RExpr.done] at hd
  | val hf => exact ⟨_, rfl, hf⟩

theorem PF.done_q {k : RExpr} {M : Mem} (h : PF L a m S k M) (hd : k.done.isSome) :
    ∃ fp, k = .val (.ptr S.q) fp ∧ WAt S.bx fp ∧ M = S.mS L.target m := by
  cases h with
  | src => simp [RExpr.done] at hd
  | node => simp [RExpr.done] at hd
  | vd hv => obtain ⟨fp, rfl, hf⟩ := hv.done_q hd; exact ⟨fp, rfl, hf, rfl⟩
  | vp => simp [RExpr.done] at hd

theorem LV.wat {k : RExpr} (h : LV L a m S k) : WAt S.bx k.touched := by
  cases h with
  | node hv => simpa [RExpr.touched, touchedList] using hv.wat
  | loc hf => simpa [RExpr.touched] using hf

theorem LV.nc {k : RExpr} (h : LV L a m S k) : ¬ ExprConflict k := by
  cases h with
  | node hv => exact not_exprConflict_one hv.nc
  | loc => exact not_exprConflict_loc

theorem LV.not_pend {k : RExpr} (h : LV L a m S k) {st : PendStore} {e : RExpr} : k ≠ .pend st e := by
  cases h <;> simp

theorem LV.done_q {k : RExpr} (h : LV L a m S k) (hd : k.done.isSome) : ∃ fp, k = .loc S.q fp ∧ WAt S.bx fp := by
  cases h with
  | node => simp [RExpr.done] at hd
  | loc hf => exact ⟨_, rfl, hf⟩

theorem DF.inM {k : RExpr} {M : Mem} (h : DF L a m S k M) : S.InM L.target m M := by
  cases h with
  | src => exact .inl rfl
  | node hk => exact hk.inM
  | vd => exact .inr rfl
  | vp => exact .inl rfl

theorem DF.wat {k : RExpr} {M : Mem} (h : DF L a m S k M) : WAt S.bx k.touched := by
  cases h with
  | src => exact wat_nil
  | node hk => simpa [RExpr.touched, touchedList] using hk.wat
  | vd hv => exact hv.wat
  | vp hv => simpa [RExpr.touched] using hv.wat

theorem DF.nc {k : RExpr} {M : Mem} (h : DF L a m S k M) : ¬ ExprConflict k := by
  cases h with
  | src => exact not_exprConflict_src
  | node hk => exact not_exprConflict_one hk.nc
  | vd hv => exact hv.nc
  | vp hv => exact not_exprConflict_pend' hv.nc

theorem DF.done_q {k : RExpr} {M : Mem} (h : DF L a m S k M) (hd : k.done.isSome) :
    ∃ fp, k = .loc S.q fp ∧ WAt S.bx fp ∧ M = S.mS L.target m := by
  cases h with
  | src => simp [RExpr.done] at hd
  | node => simp [RExpr.done] at hd
  | vd hv => obtain ⟨fp, rfl, hf⟩ := hv.done_q hd; exact ⟨fp, rfl, hf, rfl⟩
  | vp => simp [RExpr.done] at hd

theorem DF.not_val {k : RExpr} {M : Mem} (h : DF L a m S k M) : ∀ v fp, k ≠ .val v fp := by
  intro v fp he
  cases h with
  | src => cases he
  | node => cases he
  | vd hv => cases hv <;> cases he
  | vp => cases he

variable (hS : S.PtrOK L a m)
include hS

theorem LV.inert {M : Mem} (hM : S.InM L.target m M) {k r₀ x k' : RExpr} (h : LV L a m S k)
    (hp : Plug k r₀ x k') : Inert L a M r₀ := by
  cases h with
  | node hv =>
    rcases plug_single hp with ⟨rfl, -⟩ | ⟨_, hp', -⟩
    · exact inert_derefQ fun hd => (hv.done_q hd).imp fun _ h => h.1
    · exact hv.inert hS hM hp'
  | loc => obtain ⟨rfl, -⟩ := plug_loc hp; exact inert_loc

theorem LV.inertRet {M : Mem} (hM : S.InM L.target m M) {k r₀ x k' : RExpr} (h : LV L a m S k)
    (hp : PlugRet k r₀ x k') : Inert L a M r₀ := by
  cases h with
  | node hv =>
    rcases plugRet_single hp with rfl | ⟨_, hp'⟩
    · exact inert_derefQ fun hd => (hv.done_q hd).imp fun _ h => h.1
    · exact hv.inertRet hS hM hp'
  | loc => obtain ⟨rfl, -⟩ := plugRet_loc hp; exact inert_loc

omit hS in
/-- The indirection's step, its operand a value: the object `q`. -/
theorem red_derefQ {M M' : Mem} {k r' : RExpr} (hk : ∀ st e, k ≠ .pend st e)
    (hq : k.done.isSome → ∃ fp, k = .val (.ptr S.q) fp ∧ WAt S.bx fp)
    (hred : Red ⟨L, a⟩ (.op (.deref S.P S.sb) S.tL [k]) M r' M') :
    M' = M ∧ ∃ fp, k = .val (.ptr S.q) fp ∧ r' = .loc S.q fp ∧ WAt S.bx fp := by
  cases hred
  case deref => obtain ⟨_, he, hf⟩ := hq rfl; cases he; exact ⟨rfl, _, rfl, rfl, hf⟩
  case pendLift i _ _ _ hk' =>
    match i, hk' with
    | 0, hk' => simp at hk'; exact (hk _ _ hk').elim
  all_goals simp_all [storeLhs]

theorem LV.step {M : Mem} (hM : S.InM L.target m M) {k r₀ x k' : RExpr} {M' : Mem} (h : LV L a m S k)
    (hp : Plug k r₀ x k') (hred : Red ⟨L, a⟩ r₀ M x M') :
    M' = M ∧ LV L a m S k' ∧ dW S.O S.lv k' < dW S.O S.lv k := by
  cases h with
  | node hv =>
    rcases plug_single hp with ⟨rfl, rfl⟩ | ⟨k₁, hp', rfl⟩
    · obtain ⟨rfl, fp, rfl, rfl, hf⟩ := red_derefQ (fun _ _ => hv.not_pend) (hv.done_q) hred
      exact ⟨rfl, .loc hf, by simp [dW]⟩
    · obtain ⟨rfl, hv', hw⟩ := hv.step hS hM hp' hred
      exact ⟨rfl, .node hv', by simp [dW]; omega⟩
  | loc => obtain ⟨rfl, -⟩ := plug_loc hp; cases hred

theorem LV.exists {M : Mem} (hM : S.InM L.target m M) {k : RExpr} (h : LV L a m S k) (hd : k.done = none) :
    ∃ r₀ x k' M', Plug k r₀ x k' ∧ Red ⟨L, a⟩ r₀ M x M' ∧ r₀.isBuiltin = false := by
  cases h with
  | @node k₁ hv =>
    cases hd₁ : k₁.done with
    | none =>
      obtain ⟨r₀, x', k', M', hp, hred, hb⟩ := hv.exists hS hM hd₁
      exact ⟨_, _, _, _, .kid (i := 0) rfl hp, hred, hb⟩
    | some _ =>
      obtain ⟨fp, rfl, -⟩ := hv.done_q (by simp [hd₁])
      exact ⟨_, _, _, _, .here, .deref, rfl⟩
  | loc => simp [RExpr.done] at hd

theorem DF.inert {k r₀ x k' : RExpr} {M : Mem} (h : DF L a m S k M) (hp : Plug k r₀ x k') : Inert L a M r₀ := by
  cases h with
  | src => obtain ⟨rfl, -⟩ := plug_src hp; exact inert_src (by intros; simp)
  | node hk =>
    rcases plug_single hp with ⟨rfl, -⟩ | ⟨_, hp', -⟩
    · exact inert_derefQ fun hd => (hk.done_q hd).imp fun _ h => h.1
    · exact hk.inert hS hp'
  | vd hv => exact hv.inert hS (.inr rfl) hp
  | vp hv =>
    cases hp with
    | here => exact hS.inc.inert_pend
    | pend hp' => exact hv.inert hS (.inl rfl) hp'

theorem DF.inertRet {k r₀ x k' : RExpr} {M : Mem} (h : DF L a m S k M) (hp : PlugRet k r₀ x k') :
    Inert L a M r₀ := by
  cases h with
  | src => obtain ⟨rfl, -⟩ := plugRet_src hp; exact inert_src (by intros; simp)
  | node hk =>
    rcases plugRet_single hp with rfl | ⟨_, hp'⟩
    · exact inert_derefQ fun hd => (hk.done_q hd).imp fun _ h => h.1
    · exact hk.inertRet hS hp'
  | vd hv => exact hv.inertRet hS (.inr rfl) hp
  | vp hv =>
    cases hp with
    | here => exact hS.inc.inert_pend
    | pend hp' => exact hv.inertRet hS (.inl rfl) hp'

/-- **The steps of `*(O + I)`.** -/
theorem DF.step {k r₀ x k' : RExpr} {M M' : Mem} (h : DF L a m S k M) (hp : Plug k r₀ x k')
    (hred : Red ⟨L, a⟩ r₀ M x M') : DF L a m S k' M' ∧ dW S.O S.lv k' < dW S.O S.lv k := by
  cases h with
  | src =>
    obtain ⟨rfl, rfl⟩ := plug_src hp
    cases hred with
    | unfold hk' =>
      simp [kidsOf] at hk'; subst hk'
      exact ⟨.node .src, by simp [dW, pW]⟩
    | vmUnfold hk' => simp [vmKids] at hk'
  | @node k₁ M₁ hk =>
    rcases plug_single hp with ⟨rfl, rfl⟩ | ⟨k₂, hp', rfl⟩
    · by_cases hpe : ∃ st e, k₁ = .pend st e
      · obtain ⟨st, e, rfl⟩ := hpe
        cases hk with
        | vp hv =>
          cases hred
          case pendLift i _ _ _ hk' =>
            match i, hk' with
            | 0, hk' =>
              simp at hk'; obtain ⟨rfl, rfl⟩ := hk'
              exact ⟨by simpa using DF.vp (.node hv), by simp [dW, pW]; omega⟩
          all_goals simp_all [storeLhs, compoundLhs, vmStride]
        | vd hv => exact (hv.not_pend rfl).elim
      · obtain ⟨rfl, fp, rfl, rfl, hf⟩ := red_derefQ (fun st e he => hpe ⟨st, e, he⟩)
          (fun hd => (hk.done_q hd).imp fun _ h => ⟨h.1, h.2.1⟩) hred
        obtain ⟨-, -, -, rfl⟩ := hk.done_q rfl
        exact ⟨.vd (.loc hf), by simp [dW]⟩
    · obtain ⟨hk', hw⟩ := hk.step hS hp' hred
      exact ⟨.node hk', by simp [dW]; omega⟩
  | vd hv =>
    obtain ⟨rfl, hv', hw⟩ := hv.step hS (.inr rfl) hp hred
    exact ⟨.vd hv', hw⟩
  | vp hv =>
    cases hp with
    | here =>
      obtain ⟨rfl, rfl⟩ := hS.inc.red_pend hred
      exact ⟨.vd hv, by simp [dW]⟩
    | pend hp' =>
      obtain ⟨rfl, hv', hw⟩ := hv.step hS (.inl rfl) hp' hred
      exact ⟨.vp hv', by simp [dW]; omega⟩

theorem DF.exists {k : RExpr} {M : Mem} (h : DF L a m S k M) (hd : k.done = none) :
    ∃ r₀ x k' M', Plug k r₀ x k' ∧ Red ⟨L, a⟩ r₀ M x M' ∧ r₀.isBuiltin = false := by
  obtain ⟨blk, hb, hok⟩ := cellAt_of_cellVal hS.inc.cell
  cases h with
  | src => exact ⟨_, _, _, _, .here, .unfold rfl, rfl⟩
  | @node k₁ M₁ hk =>
    cases hd₁ : k₁.done with
    | none =>
      obtain ⟨r₀, x', k', M', hp, hred, hb⟩ := hk.exists hS hd₁
      exact ⟨_, _, _, _, .kid (i := 0) rfl hp, hred, hb⟩
    | some _ =>
      obtain ⟨fp, rfl, -⟩ := hk.done_q (by simp [hd₁])
      exact ⟨_, _, _, _, .here, .deref, rfl⟩
  | vd hv => exact hv.exists hS (.inr rfl) hd
  | vp hv => exact ⟨_, _, _, _, .here, .pendFire (by simpa [incPend] using hb) hok.2.1, rfl⟩

end

/-! ### The assignment -/

section
variable {L : Linked} {a : Act} {m : Mem} {S : IAS}

theorem IAS.OK.slotM (hS : S.OK L a m) {M : Mem} (hM : S.InM L.target m M) : SlotAt M S.bo S.off S.c.size S.alA := by
  rcases hM with rfl | rfl
  · exact hS.slot
  · exact slotAt_storeMem hS.slot

/-- The left operand's type: a non-volatile integer type other than
`_Bool`, or a pointer type. -/
theorem IAS.OK.ty (hS : S.OK L a m) :
    S.tL.quals.volatile = false ∧ ((∃ k, S.tL.ty = .int k ∧ k ≠ .bool) ∨ ∃ q, S.tL.ty = .pointer q) := by
  rcases hS.val with ⟨n, s, v, -, -, ht, -⟩ | ⟨q, -, -, ht, -⟩
  · obtain ⟨k, hk, hb, hv⟩ := intTy_ty ht; exact ⟨hv, .inl ⟨k, hk, hb⟩⟩
  · obtain ⟨q', hq, hv⟩ := ptrTy_ty ht; exact ⟨hv, .inr ⟨q', hq⟩⟩

theorem IAS.OK.len (hS : S.OK L a m) : S.bs.length = S.c.size := by
  have he := hS.enc
  rcases hS.val with ⟨n, s, v, hc, hw, -⟩ | ⟨q, hc, hw, -⟩ <;> rw [hc] at he ⊢ <;> rw [hw] at he
  · exact encode_length he (.inl ⟨n, s, v, rfl, rfl⟩)
  · exact encode_length he (.inr ⟨q, rfl, rfl⟩)

theorem IAS.OK.rhs_good (hS : S.OK L a m) : Good ⟨L, a⟩ m S.R := by
  rcases hS.val with ⟨n, s, v, -, -, -, hr⟩ | ⟨q, -, -, -, hr⟩
  · exact .inl (by simp [hr])
  · exact .inr (.inr (.inl (by simp [hr])))

theorem IAS.OK.rhs_done (hS : S.OK L a m) {kr : RExpr} (hk : PE ⟨L, a⟩ m S.R kr) (hd : kr.done.isSome) :
    ∃ fp, Reads fp ∧ kr = .val S.w fp := by
  rcases hS.val with ⟨n, s, v, -, hw, -, hr⟩ | ⟨q, -, hw, -, hr⟩
  · obtain ⟨x, fp, hx, hf, rfl⟩ := hk.done_val hd (by simp [hr])
    rw [hr] at hx; cases hx; exact ⟨fp, hf, by rw [hw]⟩
  · obtain ⟨x, fp, hx, hf, rfl⟩ := hk.done_ptr hd (by simp [hr])
    rw [hr] at hx; cases hx; exact ⟨fp, hf, by rw [hw]⟩

/-- The assignment's step that makes a value: the store. -/
theorem IAS.OK.red_asgVal (hS : S.OK L a m) {M : Mem} (hsl : SlotAt M S.bo S.off S.c.size S.alA)
    {w : Val} (hw : S.w = w) {R : Ast.Expr} {f₁ f₂ : Footprint} {v' : Val} {fp' : Footprint} {M' : Mem}
    (hred : Red ⟨L, a⟩ (.op (.assign S.Lx R) S.ty [.loc S.q f₁, .val w f₂]) M (.val v' fp') M') :
    v' = w ∧ M' = setMem M S.bo S.off S.bs ∧ fp'.getLast? = some (asgLTouch M S.Lx S.bo S.off S.c) := by
  obtain ⟨htv, hty⟩ := hS.ty
  have ha := hS.acc
  cases hred
  all_goals first
    | (rcases hty with ⟨k, hk, -⟩ | ⟨q, hq⟩ <;> simp_all [Ast.Expr.ty]; done)
    | skip
  have hacc := ‹accessOf L.target (L.enums a.unit) _ = some _›
  have hst := ‹M.Store _ _ _ _ _ _ _›
  simp only [Ast.Expr.ty] at hacc
  rw [ha] at hacc
  simp only [Option.some.injEq, Prod.mk.injEq] at hacc
  obtain ⟨rfl, rfl⟩ := hacc
  obtain ⟨rfl, rfl, rfl⟩ := store_slot_inv hsl (hw ▸ hS.enc) hst
  exact ⟨rfl, rfl, by simp [asgLTouch]⟩

/-- **The assignment's steps**, its operands evaluated: the store, made
or deferred. -/
theorem IAS.OK.red_asg (hS : S.OK L a m) {M : Mem} (hsl : SlotAt M S.bo S.off S.c.size S.alA)
    {w : Val} (hw : S.w = w) {R : Ast.Expr} {f₁ f₂ : Footprint} {r' : RExpr} {M' : Mem}
    (hred : Red ⟨L, a⟩ (.op (.assign S.Lx R) S.ty [.loc S.q f₁, .val w f₂]) M r' M') :
    (∃ fp, r' = .val w fp ∧ M' = setMem M S.bo S.off S.bs) ∨
      (∃ fp, r' = .pend S.aP (.val w fp) ∧ M' = M) := by
  match r', hred with
  | .val v' fp', hred =>
    obtain ⟨rfl, rfl, -⟩ := hS.red_asgVal hsl hw hred
    exact .inl ⟨fp', rfl, rfl⟩
  | .pend st e, hred =>
    cases hred with
    | @defer n' ty' p f ks m₀ v₀ fp₀ m₂ l₀ t₀ blk₁ blk₂ hsl' hnc hin hlast hww hb₁ hb₂ hcm =>
      obtain ⟨rfl, rfl, hl'⟩ := hS.red_asgVal hsl hw hin
      rw [hl'] at hlast
      cases hlast
      obtain ⟨blk, hb, -⟩ := hsl
      have hlen := hS.len
      simp only [asgLTouch] at hb₁ hb₂ ⊢
      rw [hb] at hb₁; have hbe := Option.some.inj hb₁; subst hbe
      rw [setMem_blocks_self hb] at hb₂
      have hbe := Option.some.inj hb₂; subst hbe
      refine .inr ⟨fp₀, ?_, ?_⟩
      · have := getBytes_setBytes_at blk S.off S.bs
        rw [hlen] at this
        simp [asgLPend, this, rmwNode]
      · rw [← hlen]; exact setMem_revert hb rfl
    | pendLift _ hk =>
      rename_i i _ _
      match i, hk with
      | 0, hk => simp at hk
      | 1, hk => simp at hk
  | .src _, hred => cases hred
  | .loc _ _, hred => cases hred <;> simp_all [compoundLhs, vmStride]
  | .op _ _ _, hred => cases hred <;> simp_all [compoundLhs]
  | .seqd _ _ _ _, hred => cases hred
  | .hole _, hred => cases hred

theorem bfAccessed_assign {l r : Ast.Expr} {ty : QualType} {k kr : RExpr}
    {y : Ast.Expr × CompositeId × Nat × QualType × Ptr} (h : bfAccessed (.op (.assign l r) ty [k, kr]) = some y) :
    ∃ x c i bty ks, k = .op (.bitField x c i) bty ks := by
  unfold bfAccessed at h
  split at h
  all_goals first | (cases h; done) | skip
  all_goals (rename_i heq; simp only [RExpr.op.injEq, List.cons.injEq] at heq)
  all_goals simp_all

/-- **The assignment is inert** in a memory where its object is a slot,
when its operands, once evaluated, are `q` and `w`, and the left one's
writes are to `I`'s variable only, not the object assigned. The right
operand's syntax `R` is any (`inert_asg` is used with `S.R` and, by
`TrackerTheorems/Logic/IncAsgCall.lean`, with a call). -/
theorem IAS.OK.inert_asgR (hS : S.OK L a m) {M : Mem} (hsl : SlotAt M S.bo S.off S.c.size S.alA) {R : Ast.Expr}
    {kL kR : RExpr} (hL : kL.done.isSome → ∃ fp, kL = .loc S.q fp ∧ WAt S.bx fp)
    (hLb : ∀ x c i t ks, kL ≠ .op (.bitField x c i) t ks)
    (hR : kR.done.isSome → ∃ fp, Reads fp ∧ kR = .val S.w fp) (htR : TAvoid S.bx kR) :
    Inert L a M (.op (.assign S.Lx R) S.ty [kL, kR]) := by
  obtain ⟨htv, hty⟩ := hS.ty
  have hex : ∀ M₁, SlotAt M₁ S.bo S.off S.c.size S.alA → (∀ k ∈ [kL, kR], k.done.isSome) →
      ∃ r' m', Red ⟨L, a⟩ (.op (.assign S.Lx R) S.ty [kL, kR]) M₁ r' m' := by
    intro M₁ hs hd
    obtain ⟨f₁, rfl, hf₁⟩ := hL (hd kL (by simp))
    obtain ⟨f₂, hf₂, rfl⟩ := hR (hd kR (by simp))
    have hc := not_conflict_avoid hf₂ (fun t ht => htR t (by simpa [RExpr.touched] using ht)) hf₁
    refine ⟨_, _, .assign htv hS.acc (noConflict_pair hc.2 hc.1) (store_slot hs hS.enc) ?_⟩
    exact not_writeClash_wat (wat_append hf₁ (wat_reads hf₂)) hS.ne
  exact {
    notBuiltin := rfl
    notCall := by intros; simp
    notVol := by
      intro _ _ _ _ hv
      cases hv with
      | store hvol => simp [htv, Ast.Expr.ty] at hvol
    notVolRedex := by cases kL <;> cases kR <;> simp [VolRedex, htv, Ast.Expr.ty]
    notAtomic := by intro _ _ _ _ _ h; cases h
    notAtomicVol := by intro _ _ _ _ _ h; cases h
    notAtomicRedex := by simp [AtomicRedex, AtomicNodeIn]
    notAtomicUBSome := by intro _ _ h; cases h
    notAgg := by
      intro _ _ _ he hagg
      cases he
      rcases hty with ⟨k, hk, -⟩ | ⟨q, hq⟩ <;> simp [AggNodeIn, Ast.Expr.ty, *] at hagg
    notStmtExpr := by intros; simp
    notVolRMW := by intro _ _ _ _ _ _ _ h; cases h
    notVolRMWRedex := by simp [VolRMWRedex]
    notUB := by
      intro hu
      cases hu with
      | placed hrm hs hn => exact hn (hex _ (slotAt_revealMore hrm hsl) hs.1)
      | picked _ hrc =>
        obtain ⟨_, _, _, _, hrt, -⟩ := hrc
        simp [readTarget] at hrt
      | volObj hacc htv' hen hva hres hb₁ hvt hs =>
        obtain ⟨p, f₁, v₀, f₂, rfl, rfl, he⟩ := accessed_assign hacc
        simp only [Prod.mk.injEq] at he
        obtain ⟨rfl, rfl, rfl⟩ := he
        obtain ⟨f₁', hkl, -⟩ := hL (by simp [RExpr.done])
        cases hkl
        obtain ⟨rfl, rfl⟩ := resolve_at_inv (by simpa [Mem.norm] using hres)
        exact not_volTouch (by simpa using namedObj_volFree hS.vol) (hsl.nonvol hb₁) hvt
      | volCplxStore hvol => simp [htv, Ast.Expr.ty] at hvol
      | nullptrAccess hn =>
        cases kL <;> cases kR <;> simp only [NullptrRedex] at hn <;>
          (rcases hty with ⟨k, hk, -⟩ | ⟨q, hq⟩ <;> simp_all [IAS.Lx, Ast.Expr.ty])
      | bitField _ hbf => cases hbf; exact hLb _ _ _ _ _ rfl
      | volBitField hba =>
        obtain ⟨x, c, i, t, ks, rfl⟩ := bfAccessed_assign hba
        exact hLb _ _ _ _ _ rfl
      | volAgg hacc _ _ htc =>
        obtain ⟨p, f₁, v₀, f₂, rfl, rfl, he⟩ := accessed_assign hacc
        simp only [Prod.mk.injEq] at he
        obtain ⟨-, rfl, -⟩ := he
        rcases hty with ⟨k, hk, -⟩ | ⟨q, hq⟩ <;> simp_all [IAS.Lx, Ast.Expr.ty]
      | earlyRead hl' => simp [compoundLhs] at hl'
      | earlyVolObj hl' => simp [compoundLhs] at hl'
      | volVa hva => simp [vaAccessed] at hva
    slice := fun hs => hex _ hsl hs.1 }

theorem IAS.OK.inert_asg (hS : S.OK L a m) {M : Mem} (hsl : SlotAt M S.bo S.off S.c.size S.alA) {kL kR : RExpr}
    (hL : kL.done.isSome → ∃ fp, kL = .loc S.q fp ∧ WAt S.bx fp)
    (hLb : ∀ x c i t ks, kL ≠ .op (.bitField x c i) t ks)
    (hR : PE ⟨L, a⟩ m S.R kR) (htR : TAvoid S.bx kR) :
    Inert L a M (.op (.assign S.Lx S.R) S.ty [kL, kR]) :=
  hS.inert_asgR hsl hL hLb (hS.rhs_done hR) htR

/-- A pending store of the assignment over its value is inert, in a
memory where its object is a slot. -/
theorem inert_pendA {M : Mem} (hsl : SlotAt M S.bo S.off S.c.size S.alA) {fp : Footprint} :
    Inert L a M (.pend S.aP (.val S.w fp)) := by
  have hfire : ∀ m₁, SlotAt m₁ S.bo S.off S.c.size S.alA →
      ∃ r' m', Red ⟨L, a⟩ (.pend S.aP (.val S.w fp)) m₁ r' m' := by
    intro m₁ hs
    obtain ⟨blk, hb, hok, -⟩ := hs
    exact ⟨_, _, .pendFire (by simpa [asgLPend] using hb) hok.2.1⟩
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
      | placed hrm _ hn => exact hn (hfire _ (slotAt_revealMore hrm hsl))
      | picked _ hrc => obtain ⟨_, _, _, _, hrt, -⟩ := hrc; simp [readTarget] at hrt
      | volObj hacc => simp [accessed] at hacc
      | nullptrAccess hn => simp [NullptrRedex] at hn
      | bitField _ hbf => cases hbf
      | volBitField hba => simp [bfAccessed] at hba
      | volAgg hacc => simp [accessed] at hacc
      | volVa hva => simp [vaAccessed] at hva
    slice := fun _ => hfire _ hsl }

theorem red_pendA {M : Mem} (hsl : SlotAt M S.bo S.off S.c.size S.alA) {e r' : RExpr} {M' : Mem}
    (hred : Red ⟨L, a⟩ (.pend S.aP e) M r' M') : r' = e ∧ M' = setMem M S.bo S.off S.bs := by
  cases hred with
  | pendFire hb hal =>
    obtain ⟨blk, hb', -⟩ := hsl
    simp only [asgLPend] at hb
    rw [hb'] at hb; cases hb
    exact ⟨rfl, by simp [setMem, hb', asgLPend]⟩

/-- `I`'s variable, after the assignment's store. -/
theorem IAS.OK.incA (hS : S.OK L a m) :
    Inc ⟨L, a⟩ (setMem m S.bo S.off S.bs) S.lv S.inc S.k S.ct S.bx S.n S.s S.al S.x S.r S.kl :=
  ⟨hS.inc.var, by rw [cellVal_setMem_ne hS.ne.symm]; exact hS.inc.cell, hS.inc.arith⟩

/-- The two stores, in either order. -/
theorem IAS.OK.stores (hS : S.OK L a m) :
    storeMem (setMem m S.bo S.off S.bs) S.bx S.n (S.wI L.target) = setMem (S.mS L.target m) S.bo S.off S.bs := by
  simp only [IAS.mS, storeMem_eq_setMem]
  exact setMem_comm hS.ne

end

/-! ### `*(O + I) = R` -/

section
variable {L : Linked} {a : Act} {m : Mem} {S : IAS}

theorem DF.not_bitField {k : RExpr} {M : Mem} (h : DF L a m S k M) :
    ∀ x c i t ks, k ≠ .op (.bitField x c i) t ks := by
  intro x c i t ks he
  cases h with
  | src => cases he
  | node => cases he
  | vd hv => cases hv with
    | node => cases he
    | loc => cases he
  | vp => cases he

theorem LV.not_bitField {k : RExpr} (h : LV L a m S k) : ∀ x c i t ks, k ≠ .op (.bitField x c i) t ks := by
  intro x c i t ks he; cases h <;> cases he

theorem AF.nc {k : RExpr} {M : Mem} (h : AF L a m S k M) : ¬ ExprConflict k := by
  cases h with
  | src => exact not_exprConflict_src
  | node hL hR htR =>
    have hc := not_conflict_avoid (bx := S.bx) hR.reads htR hL.wat
    exact not_exprConflict_two hL.nc hR.not_exprConflict (not_kidsConflict_pair hc.2 hc.1)
  | vp hL hR htR =>
    have hc := not_conflict_avoid (bx := S.bx) hR.reads htR hL.wat
    exact not_exprConflict_pend' (not_exprConflict_two hL.nc hR.not_exprConflict (not_kidsConflict_pair hc.2 hc.1))
  | done => exact not_exprConflict_val
  | pA => exact not_exprConflict_pend
  | pI => exact not_exprConflict_pend
  | pIA => exact not_exprConflict_pend' not_exprConflict_pend

variable (hS : S.OK L a m)
include hS

theorem AF.inert {k r₀ x k' : RExpr} {M : Mem} (h : AF L a m S k M) (hp : Plug k r₀ x k') : Inert L a M r₀ := by
  cases h with
  | src => obtain ⟨rfl, -⟩ := plug_src hp; exact inert_src (by intros; simp)
  | node hL hR htR =>
    rcases plug_pair hp with ⟨rfl, -⟩ | ⟨_, hp', -⟩ | ⟨_, hp', -⟩
    · exact hS.inert_asg (hS.slotM hL.inM) (fun hd => (hL.done_q hd).imp fun _ h => ⟨h.1, h.2.1⟩)
        hL.not_bitField hR htR
    · exact hL.inert hS hp'
    · exact hR.inert_agree (hS.agRM hL.inM) hp'
  | vp hL hR htR =>
    cases hp with
    | here => exact hS.inc.inert_pend
    | pend hp =>
      rcases plug_pair hp with ⟨rfl, -⟩ | ⟨_, hp', -⟩ | ⟨_, hp', -⟩
      · exact hS.inert_asg hS.slot (fun hd => hL.done_q hd) hL.not_bitField hR htR
      · exact hL.inert hS (.inl rfl) hp'
      · obtain ⟨_, he₀, -⟩ := plug_PE hp' hR; exact he₀.inert
  | done => obtain ⟨rfl, -⟩ := plug_val hp; exact inert_val
  | pA =>
    cases hp with
    | here => exact inert_pendA (hS.slotM (.inr rfl))
    | pend hp' => obtain ⟨rfl, -⟩ := plug_val hp'; exact inert_val
  | pI =>
    cases hp with
    | here => exact hS.incA.inert_pend
    | pend hp' => obtain ⟨rfl, -⟩ := plug_val hp'; exact inert_val
  | pIA =>
    cases hp with
    | here => exact hS.inc.inert_pend
    | pend hp' =>
      cases hp' with
      | here => exact inert_pendA hS.slot
      | pend hp'' => obtain ⟨rfl, -⟩ := plug_val hp''; exact inert_val

theorem AF.inertRet {k r₀ x k' : RExpr} {M : Mem} (h : AF L a m S k M) (hp : PlugRet k r₀ x k') :
    Inert L a M r₀ := by
  cases h with
  | src => obtain ⟨rfl, -⟩ := plugRet_src hp; exact inert_src (by intros; simp)
  | node hL hR htR =>
    rcases plugRet_pair hp with rfl | ⟨_, hp'⟩ | ⟨_, hp'⟩
    · exact hS.inert_asg (hS.slotM hL.inM) (fun hd => (hL.done_q hd).imp fun _ h => ⟨h.1, h.2.1⟩)
        hL.not_bitField hR htR
    · exact hL.inertRet hS hp'
    · exact hR.inertRet_agree (hS.agRM hL.inM) hp'
  | vp hL hR htR =>
    cases hp with
    | here => exact hS.inc.inert_pend
    | pend hp =>
      rcases plugRet_pair hp with rfl | ⟨_, hp'⟩ | ⟨_, hp'⟩
      · exact hS.inert_asg hS.slot (fun hd => hL.done_q hd) hL.not_bitField hR htR
      · exact hL.inertRet hS (.inl rfl) hp'
      · obtain ⟨_, he₀⟩ := plugRet_PE hp' hR; exact he₀.inert
  | done => obtain ⟨rfl, -⟩ := plugRet_val hp; exact inert_val
  | pA =>
    cases hp with
    | here => exact inert_pendA (hS.slotM (.inr rfl))
    | pend hp' => obtain ⟨rfl, -⟩ := plugRet_val hp'; exact inert_val
  | pI =>
    cases hp with
    | here => exact hS.incA.inert_pend
    | pend hp' => obtain ⟨rfl, -⟩ := plugRet_val hp'; exact inert_val
  | pIA =>
    cases hp with
    | here => exact hS.inc.inert_pend
    | pend hp' =>
      cases hp' with
      | here => exact inert_pendA hS.slot
      | pend hp'' => obtain ⟨rfl, -⟩ := plugRet_val hp''; exact inert_val

/-- **The steps of `*(O + I) = R`.** -/
theorem AF.step {k r₀ x k' : RExpr} {M M' : Mem} (h : AF L a m S k M) (hp : Plug k r₀ x k')
    (hred : Red ⟨L, a⟩ r₀ M x M') : AF L a m S k' M' ∧ aW S.O S.lv S.R k' < aW S.O S.lv S.R k := by
  cases h with
  | src =>
    obtain ⟨rfl, rfl⟩ := plug_src hp
    cases hred with
    | unfold hk' =>
      simp [kidsOf] at hk'; subst hk'
      exact ⟨.node .src (.src hS.rhs_good) TAvoid.src, by simp [aW, dW, W]⟩
    | vmUnfold hk' => simp [vmKids] at hk'
  | @node kL kR M₁ hL hR htR =>
    rcases plug_pair hp with ⟨rfl, rfl⟩ | ⟨kL', hp', rfl⟩ | ⟨kR', hp', rfl⟩
    · by_cases hdone : kL.done.isSome ∧ kR.done.isSome
      · obtain ⟨f₁, rfl, hf₁, rfl⟩ := hL.done_q hdone.1
        obtain ⟨f₂, hf₂, rfl⟩ := hS.rhs_done hR hdone.2
        rcases hS.red_asg (hS.slotM (.inr rfl)) rfl hred with ⟨fp, rfl, rfl⟩ | ⟨fp, rfl, rfl⟩
        · exact ⟨.done, by simp [aW]⟩
        · exact ⟨.pA, by simp [aW]⟩
      · cases hred
        case pendLift i _ _ _ hk =>
          match i, hk with
          | 0, hk =>
            simp at hk; subst hk
            cases hL with
            | vp hv => exact ⟨by simpa using AF.vp hv hR htR, by simp [aW, dW]; omega⟩
            | vd hv => exact (hv.not_pend rfl).elim
          | 1, hk => simp at hk; subst hk; exact hR.not_pend.elim
        all_goals first
          | (simp_all [RExpr.done, compoundLhs]; done)
          | (exact (hL.not_bitField _ _ _ _ _ rfl).elim)
          | (cases ‹Red _ (.op _ _ _) _ (.val _ _) _› <;> simp_all [RExpr.done]; done)
    · obtain ⟨hL', hw⟩ := hL.step hS hp' hred
      exact ⟨.node hL' hR htR, by simp [aW]; omega⟩
    · obtain ⟨rfl, hR', htR', hw⟩ := hR.step_agree (hS.agRM hL.inM) hS.avR htR hp' hred
      exact ⟨.node hL hR' htR', by simp [aW]; omega⟩
  | @vp kL kR hL hR htR =>
    cases hp with
    | here =>
      obtain ⟨rfl, rfl⟩ := hS.inc.red_pend hred
      exact ⟨.node (.vd hL) hR htR, by simp [aW]⟩
    | pend hp =>
      rcases plug_pair hp with ⟨rfl, rfl⟩ | ⟨kL', hp', rfl⟩ | ⟨kR', hp', rfl⟩
      · by_cases hdone : kL.done.isSome ∧ kR.done.isSome
        · obtain ⟨f₁, rfl, hf₁⟩ := hL.done_q hdone.1
          obtain ⟨f₂, hf₂, rfl⟩ := hS.rhs_done hR hdone.2
          rcases hS.red_asg hS.slot rfl hred with ⟨fp, rfl, rfl⟩ | ⟨fp, rfl, rfl⟩
          · exact ⟨.pI, by simp [aW]⟩
          · exact ⟨.pIA, by simp [aW]⟩
        · cases hred
          case pendLift i _ _ _ hk =>
            match i, hk with
            | 0, hk => simp at hk; subst hk; exact (hL.not_pend rfl).elim
            | 1, hk => simp at hk; subst hk; exact hR.not_pend.elim
          all_goals first
            | (simp_all [RExpr.done, compoundLhs]; done)
            | (exact (hL.not_bitField _ _ _ _ _ rfl).elim)
            | (cases ‹Red _ (.op _ _ _) _ (.val _ _) _› <;> simp_all [RExpr.done]; done)
      · obtain ⟨rfl, hL', hw⟩ := hL.step hS (.inl rfl) hp' hred
        exact ⟨.vp hL' hR htR, by simp [aW]; omega⟩
      · obtain ⟨rfl, hR', htR', hw⟩ := hR.step_agree (fun e₀ _ => valsAgree_refl e₀) hS.avR htR hp' hred
        exact ⟨.vp hL hR' htR', by simp [aW]; omega⟩
  | done => obtain ⟨rfl, -⟩ := plug_val hp; cases hred
  | pA =>
    cases hp with
    | here =>
      obtain ⟨rfl, rfl⟩ := red_pendA (hS.slotM (.inr rfl)) hred
      exact ⟨.done, by simp [aW]⟩
    | pend hp' => obtain ⟨rfl, -⟩ := plug_val hp'; cases hred
  | pI =>
    cases hp with
    | here =>
      obtain ⟨rfl, rfl⟩ := hS.incA.red_pend hred
      rw [hS.stores]
      exact ⟨.done, by simp [aW]⟩
    | pend hp' => obtain ⟨rfl, -⟩ := plug_val hp'; cases hred
  | pIA =>
    cases hp with
    | here =>
      obtain ⟨rfl, rfl⟩ := hS.inc.red_pend hred
      exact ⟨.pA, by simp [aW]⟩
    | pend hp' =>
      cases hp' with
      | here =>
        obtain ⟨rfl, rfl⟩ := red_pendA hS.slot hred
        exact ⟨.pI, by simp [aW]⟩
      | pend hp'' => obtain ⟨rfl, -⟩ := plug_val hp''; cases hred

theorem AF.exists {k : RExpr} {M : Mem} (h : AF L a m S k M) (hd : k.done = none) :
    ∃ r₀ x k' M', Plug k r₀ x k' ∧ Red ⟨L, a⟩ r₀ M x M' ∧ r₀.isBuiltin = false := by
  obtain ⟨blk, hb, hok⟩ := cellAt_of_cellVal hS.inc.cell
  cases h with
  | src => exact ⟨_, _, _, _, .here, .unfold rfl, rfl⟩
  | @node kL kR M₁ hL hR htR =>
    cases hdL : kL.done with
    | none =>
      obtain ⟨r₀, x', k', M', hp, hred, hb⟩ := hL.exists hS hdL
      exact ⟨_, _, _, _, .kid (i := 0) rfl hp, hred, hb⟩
    | some _ =>
      cases hdR : kR.done with
      | none =>
        obtain ⟨r₀, x', r', hp, ⟨e₀, he₀⟩, hred⟩ := exists_red (hR.agree (hS.agRM hL.inM)) hdR
        exact ⟨_, _, _, _, .kid (i := 1) rfl hp, hred, he₀.not_builtin⟩
      | some _ =>
        have hin : Inert L a M (.op (.assign S.Lx S.R) S.ty [kL, kR]) :=
          hS.inert_asg (hS.slotM hL.inM) (fun hd => (hL.done_q hd).imp fun _ h => ⟨h.1, h.2.1⟩) hL.not_bitField hR htR
        obtain ⟨r', M', hred⟩ := hin.slice
          ⟨by
            intro k hk; simp at hk
            rcases hk with rfl | rfl
            · rw [hdL]; rfl
            · rw [hdR]; rfl, by simp [NodeInSlice, Ast.Expr.ty, hS.ty.1, hS.acc]⟩
        exact ⟨_, _, _, _, .here, hred, rfl⟩
  | vp => exact ⟨_, _, _, _, .here, .pendFire (by simpa [incPend] using hb) hok.2.1, rfl⟩
  | done => simp [RExpr.done] at hd
  | pA =>
    obtain ⟨blk', hb', hok', -⟩ := hS.slotM (.inr rfl)
    exact ⟨_, _, _, _, .here, .pendFire (by simpa [asgLPend] using hb') hok'.2.1, rfl⟩
  | pI =>
    obtain ⟨blk', hb', hok'⟩ := cellAt_of_cellVal hS.incA.cell
    exact ⟨_, _, _, _, .here, .pendFire (by simpa [incPend] using hb') hok'.2.1, rfl⟩
  | pIA => exact ⟨_, _, _, _, .here, .pendFire (by simpa [incPend] using hb) hok.2.1, rfl⟩

end

section
variable {L : Linked} {E : EnvSpec} {log : List Event} {a : Act} {m : Mem} {S : IAS}

/-- **`*(O + I) = R` evaluates silently** to `R`'s value `w`, with `I`'s
store made and `w`'s bytes written at `q` (module documentation). -/
theorem exec_asgInc (hS : S.OK L a m) {ec : ExprCont} {k : Cont} {stk : List Frame} (hc : NotAsm ec) :
    Exec L E log (fun st => ∃ fp, st = .expr (.val S.w fp) ec k a stk (setMem (S.mS L.target m) S.bo S.off S.bs))
      (.expr (.src S.A) ec k a stk m) := by
  suffices key : ∀ r M, AF L a m S r M →
      Exec L E log (fun st => ∃ fp, st = .expr (.val S.w fp) ec k a stk (setMem (S.mS L.target m) S.bo S.off S.bs))
        (.expr r ec k a stk M) from key _ _ .src
  intro r
  induction hw : aW S.O S.lv S.R r using Nat.strongRecOn generalizing r with
  | ind n ih =>
    intro M h
    cases hd : r.done with
    | some _ =>
      cases h with
      | done => exact .done ⟨_, rfl⟩
      | _ => simp [RExpr.done] at hd
    | none =>
      have hstep : ∀ {l st}, Step L E log (.expr r ec k a stk M) l st →
          l = none ∧ ∃ r' M', st = .expr r' ec k a stk M' ∧ AF L a m S r' M' ∧
            aW S.O S.lv S.R r' < aW S.O S.lv S.R r := by
        intro l st hs
        obtain ⟨rfl, r₀, x, r', M', hp, hred, rfl⟩ := step_inert (fun _ _ _ hp => h.inert hS hp)
          (fun _ _ _ hp => h.inertRet hS hp) h.nc hd hc hs
        obtain ⟨h', hw'⟩ := h.step hS hp hred
        exact ⟨rfl, r', M', rfl, h', hw'⟩
      obtain ⟨r₀, x, k', M', hp, hred, hb⟩ := h.exists hS hd
      refine .step (step_of_red h.nc hb hp hred) (fun l st hs => (hstep hs).1) ?_
      intro st hs
      obtain ⟨-, r', M', rfl, h', hw'⟩ := hstep hs
      exact ih _ (hw ▸ hw') r' rfl M' h'

variable {Q : State → Prop}

/-- **The statement `*(O + I) = R;`** (`out[len++] = letters[place];`). -/
theorem exec_asgIncStmt {k : Cont} {stk : List Frame} (hS : S.OK L a m)
    (h : Exec L E log Q (.stmt .null k a stk (setMem (S.mS L.target m) S.bo S.off S.bs))) :
    Exec L E log Q (.stmt (.expr S.A) k a stk m) :=
  only_exprS.exec <| (exec_asgInc hS notAsm_discard).bind fun _ ⟨_, he⟩ => he ▸ only_discardV.exec h

end

end VerifiedCC.Logic
