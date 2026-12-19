/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.C.Step
import VerifiedCCLogic.Cells

/-!
# Pure scalar expressions

The expressions the generic evaluation theorem (`exec_pure`,
`VerifiedCCLogic/ExprStep.lean`) covers, and the invariant it is proved
by.

* `pureVal X m e`: the value of a pure scalar expression `e`: an integer
  constant, the read of a local or global integer object (`readVal`, a
  cell, `cellVal`, of a variable declared without `volatile`), or an
  integer arithmetic operation, comparison or conversion between
  integer types other than `_Bool` (`intConvKind`, `intTy`) of such, whose operands have integer
  types; `none` if `e` is of no such form or an operation
  in it is undefined (`intArith`).
* `PE X m e r`: an invariant of the runtime expressions `r` that the
  evaluation of `e` reaches, in any order: each subexpression not yet
  started (`.src`), evaluated (`.val` of its value, with some footprint
  of reads only; `PE` keeps only that property of the footprint, not
  which reads it has), a variable designated (`.loc` of its cell), or a
  node with its operands so. It may also hold of trees no evaluation
  reaches.
* `W r`: the work left, which every step decreases.
-/

namespace VerifiedCC.Logic

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.C

/-! ### Variables -/

/-- The block a variable designates (`Red.localVar`, `Red.globalVar`). -/
def refBlock (X : Ctx) : VarRef → Option BlockId
  | .local x => X.act.locals x
  | .global s none => X.L.resolve X.act.unit s
  | .global _ (some _) => none

/-- The variable's declaration is `volatile`-qualified, as `namedObj`
reads it: the activation's local or parameter, or the unit's global. -/
def declVol (X : Ctx) : VarRef → Bool
  | .local x => (X.act.localVar x).any (·.type.quals.volatile)
  | .global s _ => match X.L.units[X.act.unit]? with
    | some P => (P.globals.toList.find? (·.symbol == s)).any (·.type.quals.volatile)
    | none => true

/-- A type is an integer type of the frontend's `.int k` other than
`_Bool` (so not an enumerated type), with no qualifier that changes its
accesses (`volatile`). -/
def intTy (t : QualType) : Bool :=
  match t.ty with
  | .int k => k != .bool && !t.quals.volatile
  | _ => false

/-- The value read from the variable `r`, through an lvalue of type `t`:
its cell's (`cellVal`), at the chunk and alignment of `t`. -/
def readVal (X : Ctx) (m : Mem) (r : VarRef) (t : QualType) : Option Int :=
  if intTy t && !declVol X r then
    match refBlock X r, accessOf X.L.target t with
    | some b, some (.int n s, al) => cellVal m b n s al
    | _, _ => none
  else none

theorem readVal_eq {X : Ctx} {m : Mem} {r : VarRef} {t : QualType} {b : BlockId} {n : Nat} {s : Bool} {al : Nat}
    (ht : intTy t = true) (hd : declVol X r = false) (hb : refBlock X r = some b)
    (ha : accessOf X.L.target t = some (.int n s, al)) : readVal X m r t = cellVal m b n s al := by
  simp [readVal, ht, hd, hb, ha]

/-! ### Integer arithmetic within bounds -/

theorem intArith_add_signed {w : Nat} {x y : Int} (h : FitsSigned w (x + y)) : intArith .add true w x y = some (x + y) := by
  simp [intArith, checkS, h]

theorem intArith_sub_signed {w : Nat} {x y : Int} (h : FitsSigned w (x - y)) : intArith .sub true w x y = some (x - y) := by
  simp [intArith, checkS, h]

theorem intArith_mul_signed {w : Nat} {x y : Int} (h : FitsSigned w (x * y)) : intArith .mul true w x y = some (x * y) := by
  simp [intArith, checkS, h]

theorem intArith_add_unsigned {w : Nat} {x y : Int} : intArith .add false w x y = some ((x + y) % 2 ^ w) := by
  simp [intArith, wrapU]

theorem intArith_sub_unsigned {w : Nat} {x y : Int} : intArith .sub false w x y = some ((x - y) % 2 ^ w) := by
  simp [intArith, wrapU]

theorem intArith_mul_unsigned {w : Nat} {x y : Int} : intArith .mul false w x y = some ((x * y) % 2 ^ w) := by
  simp [intArith, wrapU]

theorem intArith_div_unsigned {w : Nat} {x y : Int} (hy : y ≠ 0) : intArith .div false w x y = some (x / y) := by
  simp [intArith, hy]

theorem intArith_rem_unsigned {w : Nat} {x y : Int} (hy : y ≠ 0) : intArith .rem false w x y = some (x % y) := by
  simp [intArith, hy]

theorem intArith_div_signed {w : Nat} {x y : Int} (hy : y ≠ 0) (h : FitsSigned w (x.tdiv y)) :
    intArith .div true w x y = some (x.tdiv y) := by
  simp [intArith, checkS, hy, h]

theorem intArith_rem_signed {w : Nat} {x y : Int} (hy : y ≠ 0) (h : FitsSigned w (x.tdiv y)) :
    intArith .rem true w x y = some (x.tmod y) := by
  simp [intArith, hy, h]

/-! ### Integer conversions within range -/

theorem wrapU_of_lt {w : Nat} {x : Int} (h0 : 0 ≤ x) (h1 : x < 2 ^ w) : wrapU w x = x :=
  Int.emod_eq_of_lt h0 h1

theorem wrapS_of_fits {w : Nat} {x : Int} (hw : 0 < w) (h0 : -2 ^ (w - 1) ≤ x) (h1 : x < 2 ^ (w - 1)) :
    wrapS w x = x := by
  unfold wrapS
  rw [BitVec.toInt_ofInt]
  have e : (2:Int) ^ w = 2 * 2 ^ (w - 1) := by
    rw [← Int.pow_succ']; congr 1; omega
  apply Int.bmod_eq_of_le
  · push_cast; rw [e]; omega
  · push_cast; rw [e]; omega

/-- A conversion to an unsigned type keeps a value in its range. -/
theorem convInt_unsigned {T : Target} {k : IntKind} {x : Int} (hb : k ≠ .bool) (hs : T.isSigned k = false)
    (h0 : 0 ≤ x) (h1 : x < 2 ^ T.intWidth k) : convInt T k x = x := by
  simp [convInt, hb, hs, wrapU_of_lt h0 h1]

/-- A conversion to a signed type keeps a value in its range. -/
theorem convInt_signed {T : Target} {k : IntKind} {x : Int} (hb : k ≠ .bool) (hs : T.isSigned k = true)
    (hw : 0 < T.intWidth k) (h0 : -2 ^ (T.intWidth k - 1) ≤ x) (h1 : x < 2 ^ (T.intWidth k - 1)) :
    convInt T k x = x := by
  simp [convInt, hb, hs, wrapS_of_fits hw h0 h1]

/-! ### Pure expressions -/

/-- The conversions between integer types other than `_Bool` and the
enumerated types (`intTy`)
that `pureVal` evaluates: every kind `Conv.int` takes (the integer promotions, the usual arithmetic
conversions, the default argument promotions, conversion as if by
assignment, and casts). -/
def intConvKind : ConvKind → Bool
  | .intPromotion | .usualArith | .defaultArgPromotion | .assign | .cast => true
  | _ => false

/-- **The value of a pure scalar expression** (module documentation). -/
def pureVal (X : Ctx) (m : Mem) : Ast.Expr → Option Int
  | .mk (.intConst v) _ _ _ => some v
  | .mk (.conv .lvalue (.mk (.var r) t .lvalue _) _ _) _ _ _ => readVal X m r t
  | .mk (.conv k e _ _) ty _ _ =>
    if intConvKind k && intTy e.ty then
      match ty.ty with
      | .int k₂ => (pureVal X m e).map (convInt X.L.target k₂)
      | _ => none
    else none
  | .mk (.arith o k a b _) _ _ _ =>
    if intTy a.ty && intTy b.ty then
      match arithIntOf k, pureVal X m a, pureVal X m b with
      | some (s, w), some x, some y => intArith o s w x y
      | _, _, _ => none
    else none
  | .mk (.cmp o k a b _) _ _ _ =>
    if cmpIsInt k && intTy a.ty && intTy b.ty then
      match pureVal X m a, pureVal X m b with
      | some x, some y => some (if cmpNum o x y then 1 else 0)
      | _, _ => none
    else none
  | _ => none

/-- The work left in a source expression. -/
def ew : Ast.Expr → Nat
  | .mk (.conv _ e _ _) _ _ _ => ew e + 2
  | .mk (.arith _ _ a b _) _ _ _ => ew a + ew b + 2
  | .mk (.cmp _ _ a b _) _ _ _ => ew a + ew b + 2
  | _ => 1

mutual
/-- The work left in a runtime expression. -/
def W : RExpr → Nat
  | .src e => ew e
  | .op _ _ kids => Wl kids + 1
  | .seqd _ _ _ e => W e + 1
  | .pend _ e => W e + 1
  | _ => 0

def Wl : List RExpr → Nat
  | [] => 0
  | k :: ks => W k + Wl ks
end

/-- A footprint of reads only. -/
def Reads (fp : Footprint) : Prop := ∀ t ∈ fp, t.write = false

/-- A subexpression the evaluation reaches is well defined: an rvalue
with a value, or a variable designator that resolves to a block (whose
cell need not hold a value: the left operand of an assignment is not
read; a read is `readVal`/`cellVal`). -/
def Good (X : Ctx) (m : Mem) (e : Ast.Expr) : Prop :=
  (pureVal X m e).isSome ∨ ∃ r t l, e = .mk (.var r) t .lvalue l ∧ (refBlock X r).isSome

/-- **`r` is `e` partly evaluated** (module documentation). -/
inductive PE (X : Ctx) (m : Mem) : Ast.Expr → RExpr → Prop
  | src {e} : Good X m e → PE X m e (.src e)
  | val {e v fp} : pureVal X m e = some v → Reads fp → PE X m e (.val (.int v) fp)
  | loc {r t l b} : refBlock X r = some b → PE X m (.mk (.var r) t .lvalue l) (.loc (.blk b 0) [])
  | load {r t l cst fe ty cat loc k} : (pureVal X m (.mk (.conv .lvalue (.mk (.var r) t .lvalue l) cst fe) ty cat loc)).isSome →
      PE X m (.mk (.var r) t .lvalue l) k →
      PE X m (.mk (.conv .lvalue (.mk (.var r) t .lvalue l) cst fe) ty cat loc)
        (.op (.conv .lvalue (.mk (.var r) t .lvalue l) cst fe) ty [k])
  | arith {o k a b fe ty cat loc ka kb} : (pureVal X m (.mk (.arith o k a b fe) ty cat loc)).isSome →
      PE X m a ka → PE X m b kb → PE X m (.mk (.arith o k a b fe) ty cat loc) (.op (.arith o k a b fe) ty [ka, kb])
  | cmp {o k a b fe ty cat loc ka kb} : (pureVal X m (.mk (.cmp o k a b fe) ty cat loc)).isSome →
      PE X m a ka → PE X m b kb → PE X m (.mk (.cmp o k a b fe) ty cat loc) (.op (.cmp o k a b fe) ty [ka, kb])
  | conv {k e cst fe ty cat loc ke} : intConvKind k = true → (pureVal X m (.mk (.conv k e cst fe) ty cat loc)).isSome →
      PE X m e ke → PE X m (.mk (.conv k e cst fe) ty cat loc) (.op (.conv k e cst fe) ty [ke])

/-! ### The shapes of pure expressions -/

theorem readVal_some {X : Ctx} {m : Mem} {r : VarRef} {t : QualType} {v : Int} (h : readVal X m r t = some v) :
    intTy t = true ∧ declVol X r = false ∧ ∃ b n s al, refBlock X r = some b ∧
      accessOf X.L.target t = some (.int n s, al) ∧ cellVal m b n s al = some v := by
  unfold readVal at h
  split at h
  · rename_i hc
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
    split at h
    · rename_i b n s al hb ha
      exact ⟨hc.1, hc.2, b, n, s, al, hb, ha, h⟩
    · cases h
  · cases h

/-- The forms of a pure expression with a value. -/
theorem pureVal_cases {X : Ctx} {m : Mem} {e : Ast.Expr} {v : Int} (h : pureVal X m e = some v) :
    (∃ ty cat loc, e = .mk (.intConst v) ty cat loc) ∨
    (∃ r t l cst fe ty cat loc, e = .mk (.conv .lvalue (.mk (.var r) t .lvalue l) cst fe) ty cat loc ∧
      readVal X m r t = some v) ∨
    (∃ o k a b fe ty cat loc s w x y, e = .mk (.arith o k a b fe) ty cat loc ∧ intTy a.ty = true ∧
      intTy b.ty = true ∧ arithIntOf k = some (s, w) ∧ pureVal X m a = some x ∧ pureVal X m b = some y ∧
      intArith o s w x y = some v) ∨
    (∃ o k a b fe ty cat loc x y, e = .mk (.cmp o k a b fe) ty cat loc ∧ cmpIsInt k = true ∧ intTy a.ty = true ∧
      intTy b.ty = true ∧ pureVal X m a = some x ∧ pureVal X m b = some y ∧
      v = if cmpNum o x y then 1 else 0) ∨
    (∃ k e₁ cst fe ty cat loc k₂ x, e = .mk (.conv k e₁ cst fe) ty cat loc ∧ intConvKind k = true ∧
      intTy e₁.ty = true ∧ ty.ty = .int k₂ ∧ pureVal X m e₁ = some x ∧ v = convInt X.L.target k₂ x) := by
  unfold pureVal at h
  split at h
  · cases h; exact .inl ⟨_, _, _, rfl⟩
  · exact .inr (.inl ⟨_, _, _, _, _, _, _, _, rfl, h⟩)
  · rename_i k e₁ cst fe ty cat loc _
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true] at hc
      split at h
      · rename_i k₂ hk₂
        obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp h
        exact .inr (.inr (.inr (.inr ⟨k, e₁, cst, fe, ty, cat, loc, k₂, x, rfl, hc.1, hc.2, hk₂, hx, rfl⟩)))
      · cases h
    · cases h
  · rename_i o k a b fe ty cat loc
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true] at hc
      split at h
      · rename_i s w x y hk hx hy
        exact .inr (.inr (.inl ⟨o, k, a, b, fe, ty, cat, loc, s, w, x, y, rfl, hc.1, hc.2, hk, hx, hy, h⟩))
      · cases h
    · cases h
  · rename_i o k a b fe ty cat loc
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true] at hc
      split at h
      · rename_i x y hx hy
        cases h
        exact .inr (.inr (.inr (.inl ⟨o, k, a, b, fe, ty, cat, loc, x, y, rfl, hc.1.1, hc.1.2, hc.2, hx, hy, rfl⟩)))
      · cases h
    · cases h
  · cases h

theorem isSome_iff {o : Option Int} : o.isSome ↔ ∃ v, o = some v := by
  cases o <;> simp

/-! ### Positions in a partly evaluated expression -/

theorem Wl_set {kids : List RExpr} {i : Nat} {k k' : RExpr} (hk : kids[i]? = some k) (h : W k' < W k) :
    Wl (kids.set i k') < Wl kids := by
  induction kids generalizing i with
  | nil => simp at hk
  | cons x xs ih =>
    cases i with
    | zero => simp at hk; subst hk; simp [Wl]; omega
    | succ i => simp at hk; have := ih hk; simp [Wl]; omega

/-- A step at a position decreases the work of the whole. -/
theorem plug_W {r r₀ x r' : RExpr} (hp : Plug r r₀ x r') (h : W x < W r₀) : W r' < W r := by
  induction hp with
  | here => exact h
  | kid hk _ ih => simp only [W]; have := Wl_set hk (ih h); omega
  | seqd _ ih => simp only [W]; have := ih h; omega
  | pend _ ih => simp only [W]; have := ih h; omega

/-- **A position of a partly evaluated expression** is a partly
evaluated subexpression, and putting one back gives a partly evaluated
expression. -/
theorem plug_PE {X : Ctx} {m : Mem} {r r₀ x r' : RExpr} (hp : Plug r r₀ x r') :
    ∀ {e}, PE X m e r → ∃ e₀, PE X m e₀ r₀ ∧ (PE X m e₀ x → PE X m e r') := by
  induction hp with
  | here => intro e he; exact ⟨e, he, id⟩
  | @kid n ty kids i k r₀ x k' hk _ ih =>
    intro e he
    cases he with
    | load hv hk₀ =>
      match i, hk with
      | 0, hk =>
        simp at hk; subst hk
        obtain ⟨e₀, h1, h2⟩ := ih hk₀
        exact ⟨e₀, h1, fun hx => by simpa using PE.load hv (h2 hx)⟩
    | conv hk₁ hv hk₀ =>
      match i, hk with
      | 0, hk =>
        simp at hk; subst hk
        obtain ⟨e₀, h1, h2⟩ := ih hk₀
        exact ⟨e₀, h1, fun hx => by simpa using PE.conv hk₁ hv (h2 hx)⟩
    | arith hv ha hb =>
      match i, hk with
      | 0, hk =>
        simp at hk; subst hk
        obtain ⟨e₀, h1, h2⟩ := ih ha
        exact ⟨e₀, h1, fun hx => by simpa using PE.arith hv (h2 hx) hb⟩
      | 1, hk =>
        simp at hk; subst hk
        obtain ⟨e₀, h1, h2⟩ := ih hb
        exact ⟨e₀, h1, fun hx => by simpa using PE.arith hv ha (h2 hx)⟩
    | cmp hv ha hb =>
      match i, hk with
      | 0, hk =>
        simp at hk; subst hk
        obtain ⟨e₀, h1, h2⟩ := ih ha
        exact ⟨e₀, h1, fun hx => by simpa using PE.cmp hv (h2 hx) hb⟩
      | 1, hk =>
        simp at hk; subst hk
        obtain ⟨e₀, h1, h2⟩ := ih hb
        exact ⟨e₀, h1, fun hx => by simpa using PE.cmp hv ha (h2 hx)⟩
  | seqd => intro e he; cases he
  | pend => intro e he; cases he

/-! ### Steps of the redexes -/

theorem reads_nil : Reads [] := fun _ h => by cases h

theorem reads_append {f g : Footprint} (hf : Reads f) (hg : Reads g) : Reads (f ++ g) := by
  intro t ht
  rcases List.mem_append.mp ht with h | h
  · exact hf t h
  · exact hg t h

theorem good_of_pureVal {X : Ctx} {m : Mem} {e : Ast.Expr} {v : Int} (h : pureVal X m e = some v) : Good X m e :=
  .inl (by simp [h])

/-- The steps of a source expression not yet started. -/
theorem red_src {X : Ctx} {m : Mem} {e : Ast.Expr} (hg : Good X m e) {r' : RExpr} {m' : Mem}
    (hr : Red X (.src e) m r' m') : m' = m ∧ PE X m e r' ∧ W r' < ew e := by
  rcases hg with hv | ⟨r, t, l, rfl, hb⟩
  · obtain ⟨v, hv⟩ := isSome_iff.mp hv
    rcases pureVal_cases hv with ⟨ty, cat, loc, rfl⟩ | ⟨r, t, l, cst, fe, ty, cat, loc, rfl, hrv⟩ |
      ⟨o, k, a, b, fe, ty, cat, loc, s, w, x, y, rfl, hta, htb, hk, hx, hy, hxy⟩ |
      ⟨o, k, a, b, fe, ty, cat, loc, x, y, rfl, hk, hta, htb, hx, hy, rfl⟩ |
      ⟨k, e₁, cst, fe, ty, cat, loc, k₂, x, rfl, hk, hte, htk, hx, rfl⟩
    · cases hr <;> simp_all [kidsOf, vmKids]
      exact ⟨.val hv reads_nil, by simp [W, ew]⟩
    · cases hr <;> simp_all [kidsOf, vmKids]
      rename_i es h; subst h
      obtain ⟨-, -, b, -, -, -, hb, -⟩ := readVal_some hrv
      exact ⟨.load (by simp [hv]) (.src (.inr ⟨_, _, _, rfl, by simp [hb]⟩)), by simp [W, Wl, ew]⟩
    · cases hr <;> simp_all [kidsOf, vmKids]
      rename_i es h; subst h
      exact ⟨.arith (by simp [hv]) (.src (good_of_pureVal hx)) (.src (good_of_pureVal hy)), by simp [W, Wl, ew]⟩
    · cases hr <;> simp_all [kidsOf, vmKids]
      rename_i es h; subst h
      exact ⟨.cmp (by simp [hv]) (.src (good_of_pureVal hx)) (.src (good_of_pureVal hy)), by simp [W, Wl, ew]⟩
    · cases hr <;> simp_all [kidsOf, vmKids]
      rename_i es h; subst h
      exact ⟨.conv hk (by simp [hv]) (.src (good_of_pureVal hx)), by simp [W, Wl, ew]⟩
  · cases r with
    | «local» x =>
      cases hr <;> simp_all [kidsOf, vmKids, refBlock]
      rename_i b hb
      exact ⟨.loc (by simp [refBlock, hb]), by simp [W, ew]⟩
    | global s n =>
      cases n with
      | none =>
        cases hr <;> simp_all [kidsOf, vmKids, refBlock]
        rename_i b hb
        exact ⟨.loc (by simp [refBlock, hb]), by simp [W, ew]⟩
      | some n => simp [refBlock] at hb

/-- The designator operand of a read. -/
theorem PE.var_cases {X : Ctx} {m : Mem} {r : VarRef} {t : QualType} {l : SrcPos} {k : RExpr}
    (h : PE X m (.mk (.var r) t .lvalue l) k) :
    k = .src (.mk (.var r) t .lvalue l) ∨ ∃ b, refBlock X r = some b ∧ k = .loc (.blk b 0) [] := by
  cases h with
  | src => exact .inl rfl
  | val hv => simp [pureVal] at hv
  | loc hb => exact .inr ⟨_, hb, rfl⟩

theorem intTy_ty {t : QualType} (h : intTy t = true) : ∃ k, t.ty = .int k ∧ k ≠ .bool ∧ t.quals.volatile = false := by
  unfold intTy at h
  split at h
  · rename_i k hk; simp at h; exact ⟨k, hk, fun he => absurd h.1 (by subst he; decide), h.2⟩
  · cases h

theorem PE.not_pend {X : Ctx} {m : Mem} {e : Ast.Expr} {st : PendStore} {r : RExpr} (h : PE X m e (.pend st r)) :
    False := by cases h

theorem getElem_pair_pend {X : Ctx} {m : Mem} {a b : Ast.Expr} {ka kb r : RExpr} {i : Nat} {st : PendStore}
    (ha : PE X m a ka) (hb : PE X m b kb) (h : [ka, kb][i]? = some (.pend st r)) : False := by
  match i, h with
  | 0, h => simp at h; subst h; exact ha.not_pend
  | 1, h => simp at h; subst h; exact hb.not_pend

theorem getElem_singleton_pend {k r : RExpr} {i : Nat} {st : PendStore} (h : [k][i]? = some (.pend st r)) :
    k = .pend st r := by
  cases i <;> simp at h; exact h

/-- The steps of a node. -/
theorem red_op {X : Ctx} {m : Mem} {e : Ast.Expr} {n : ExprNode} {ty : QualType} {kids : List RExpr}
    (h : PE X m e (.op n ty kids)) {r' : RExpr} {m' : Mem} (hr : Red X (.op n ty kids) m r' m') :
    m' = m ∧ PE X m e r' ∧ W r' < W (.op n ty kids) := by
  cases h with
  | @load r t l cst fe ty cat loc k hv hk =>
    obtain ⟨v, hv⟩ := isSome_iff.mp hv
    have hrv : readVal _ _ _ _ = some v := hv
    obtain ⟨hit, -, b', n, s, al, hb', ha, hc⟩ := readVal_some hrv
    obtain ⟨ik, htk, -, htv⟩ := intTy_ty hit
    rcases hk.var_cases with rfl | ⟨b, hb, rfl⟩
    · cases hr <;> simp_all [liftThrough]
      rename_i h; cases (getElem_singleton_pend h)
    · rw [hb] at hb'; cases hb'
      cases hr
      case load =>
        have ha'' : accessOf X.L.target t = _ := ‹accessOf X.L.target _ = some _›
        rw [ha] at ha''; cases ha''
        obtain ⟨rfl, rfl, rfl, rfl⟩ := loadV_cell_inv hc ‹m.LoadV _ _ _ _ _ _ _›
        refine ⟨rfl, .val hv ?_, by simp [W]⟩
        intro t ht; simp at ht; subst ht; rfl
      all_goals simp_all [storeLhs, liftThrough, Ast.Expr.ty]
      rename_i h; cases (getElem_singleton_pend h)
  | @arith o k a b fe ty cat loc ka kb hv ha hb =>
    obtain ⟨v, hv⟩ := isSome_iff.mp hv
    rcases pureVal_cases hv with ⟨_, _, _, h⟩ | ⟨_, _, _, _, _, _, _, _, h, -⟩ |
      ⟨o', k', a', b', fe', ty', cat', loc', s, w, x, y, h, hta, htb, hk, hx, hy, hxy⟩ | ⟨_, _, _, _, _, _, _, _, _, _, h, -⟩ |
      ⟨_, _, _, _, _, _, _, _, _, h, -⟩ <;>
      cases h
    cases hr
    case arith =>
      cases ha with | val hx' hfa => cases hb with | val hy' hfb =>
      rw [hx] at hx'; cases hx'; rw [hy] at hy'; cases hy'
      rename_i hk' _ hxy'
      have hk'' : arithIntOf k = _ := ‹arithIntOf k = some (_, _)›
      rw [hk] at hk''; cases hk''
      rw [hxy] at hxy'; cases hxy'
      exact ⟨rfl, .val hv (reads_append hfa hfb), by simp [W, Wl]⟩
    case farith => rename_i h _ _; cases k <;> simp_all [arithIntOf, arithFltOf]
    case carith => rename_i h _ _; cases k <;> simp_all [arithIntOf, cplxArithOf]
    all_goals simp_all [storeLhs, compoundLhs, liftThrough, vmStride, Ast.Expr.ty]
    exact (getElem_pair_pend ha hb ‹_›).elim
  | @cmp o k a b fe ty cat loc ka kb hv ha hb =>
    obtain ⟨v, hv⟩ := isSome_iff.mp hv
    rcases pureVal_cases hv with ⟨_, _, _, h⟩ | ⟨_, _, _, _, _, _, _, _, h, -⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, _, _, h, -⟩ | ⟨o', k', a', b', fe', ty', cat', loc', x, y, h, hk, hta, htb, hx, hy, hxy⟩ |
      ⟨_, _, _, _, _, _, _, _, _, h, -⟩ <;>
      cases h
    subst hxy
    obtain ⟨ia, hia, -, -⟩ := intTy_ty hta
    obtain ⟨ib, hib, -, -⟩ := intTy_ty htb
    cases hr
    case cmpInt =>
      cases ha with | val hx' hfa => cases hb with | val hy' hfb =>
      rw [hx] at hx'; cases hx'; rw [hy] at hy'; cases hy'
      exact ⟨rfl, .val hv (reads_append hfa hfb), by simp [W, Wl]⟩
    case cmpFlt => cases k <;> simp_all [cmpIsInt, cmpFltOf]
    case cmpCplx => cases k <;> simp_all [cmpIsInt, cmpCplxOf]
    all_goals simp_all [storeLhs, compoundLhs, liftThrough, vmStride, Ast.Expr.ty, cmpIsInt]
    exact (getElem_pair_pend ha hb ‹_›).elim
  | @conv k e₁ cst fe ty cat loc ke hk₁ hv hk =>
    obtain ⟨v, hv⟩ := isSome_iff.mp hv
    rcases pureVal_cases hv with ⟨_, _, _, h⟩ | ⟨_, _, _, _, _, _, _, _, h, -⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, _, _, h, -⟩ | ⟨_, _, _, _, _, _, _, _, _, _, h, -⟩ |
      ⟨k', e', cst', fe', ty', cat', loc', k₂, x, h, -, hte, htk, hx, hvx⟩ <;>
      cases h
    · simp [intConvKind] at hk₁
    subst hvx
    obtain ⟨ie, hie, -, -⟩ := intTy_ty hte
    cases hr
    case conv =>
      cases hk with | val hx' hf =>
      rw [hx] at hx'; cases hx'
      rename_i hc
      cases hc <;> simp_all [Ast.Expr.ty, intConvKind]
      exact ⟨.val hv hf, by simp [W, Wl]⟩
    case convEnumFlt => simp_all [enumFltConvTys]
    all_goals simp_all [Ast.Expr.ty, intConvKind]
    all_goals first
      | (rename_i h; have := getElem_singleton_pend h; subst this; exact hk.not_pend.elim)
      | (cases hk <;> simp_all [pureVal]; done)

/-- **The steps of a partly evaluated subexpression**: each leaves the
memory as it is, keeps the invariant and decreases the work. -/
theorem red_PE {X : Ctx} {m : Mem} {e : Ast.Expr} {r : RExpr} (h : PE X m e r) {r' : RExpr} {m' : Mem}
    (hr : Red X r m r' m') : m' = m ∧ PE X m e r' ∧ W r' < W r := by
  cases h with
  | src hg => exact red_src hg hr
  | val => cases hr
  | loc => cases hr
  | load hv hk => exact red_op (.load hv hk) hr
  | arith hv ha hb => exact red_op (.arith hv ha hb) hr
  | cmp hv ha hb => exact red_op (.cmp hv ha hb) hr
  | conv hk hv he => exact red_op (.conv hk hv he) hr

/-! ### Memories with the same cells -/

/-- Two memories whose cells read alike (`cellVal`): a memory and one
with more addresses revealed (`cellVal_revealMore`). -/
def CellsEq (m₁ m : Mem) : Prop := ∀ b n s al, cellVal m₁ b n s al = cellVal m b n s al

theorem readVal_cellsEq {X : Ctx} {m₁ m : Mem} (h : CellsEq m₁ m) (r : VarRef) (t : QualType) :
    readVal X m₁ r t = readVal X m r t := by
  unfold readVal; split
  · split
    · rename_i b n s al _ _; exact h b n s al
    · rfl
  · rfl

theorem pureVal_cellsEq {X : Ctx} {m₁ m : Mem} (h : CellsEq m₁ m) (e : Ast.Expr) : pureVal X m₁ e = pureVal X m e := by
  fun_induction pureVal X m e <;> simp_all [pureVal, readVal_cellsEq h]

/-! ### Progress -/

theorem conflict_reads {f g : Footprint} (hf : Reads f) (hg : Reads g) : ¬ Conflict f g := by
  rintro ⟨x, hx, y, hy, -, hw⟩
  rcases hw with hw | hw
  · simp [hf x hx] at hw
  · simp [hg y hy] at hw

theorem noConflict_reads {fs : List Footprint} (h : ∀ f ∈ fs, Reads f) : NoConflict fs :=
  fun _ _ _ _ _ hi hj => conflict_reads (h _ (List.mem_of_getElem? hi)) (h _ (List.mem_of_getElem? hj))

theorem not_writeClash_reads {fp : Footprint} (hf : Reads fp) (t : Touch) : ¬ WriteClash fp t := by
  rintro ⟨x, hx, hw, -⟩; simp [hf x hx] at hw

theorem PE.var_done {X : Ctx} {m : Mem} {r : VarRef} {t : QualType} {l : SrcPos} {k : RExpr}
    (h : PE X m (.mk (.var r) t .lvalue l) k) (hd : k.done.isSome) : ∃ b, refBlock X r = some b ∧ k = .loc (.blk b 0) [] := by
  rcases h.var_cases with rfl | h
  · simp [RExpr.done] at hd
  · exact h

theorem PE.done_val {X : Ctx} {m : Mem} {e : Ast.Expr} {k : RExpr} (h : PE X m e k) (hd : k.done.isSome)
    (hv : (pureVal X m e).isSome) : ∃ v fp, pureVal X m e = some v ∧ Reads fp ∧ k = .val (.int v) fp := by
  cases h with
  | val hv' hf => exact ⟨_, _, hv', hf, rfl⟩
  | loc => simp [pureVal] at hv
  | _ => simp [RExpr.done] at hd

/-- **A redex of the slice in a partly evaluated expression has a step**,
also in a memory with the same cells (one with more addresses revealed). -/
theorem progress_slice {X : Ctx} {m₁ m : Mem} (hce : CellsEq m₁ m) {e : Ast.Expr} {r : RExpr} (h : PE X m e r)
    (hs : RedInSlice X.L.target r) : ∃ r' m', Red X r m₁ r' m' := by
  cases h with
  | src => simp [RedInSlice] at hs
  | val => simp [RedInSlice] at hs
  | loc => simp [RedInSlice] at hs
  | @load r t l cst fe ty cat loc k hv hk =>
    obtain ⟨v, hv⟩ := isSome_iff.mp hv
    have hrv : readVal _ _ _ _ = some v := hv
    obtain ⟨hit, -, b', n, s, al, hb', ha, hc⟩ := readVal_some hrv
    obtain ⟨ik, htk, -, htv⟩ := intTy_ty hit
    obtain ⟨b, hb, rfl⟩ := hk.var_done (hs.1 _ (by simp))
    rw [hb] at hb'; cases hb'
    rw [← hce] at hc
    exact ⟨_, _, .load htv ha (loadV_cell hc) (not_writeClash_reads reads_nil _)⟩
  | arith hv ha hb =>
    obtain ⟨v, hv'⟩ := isSome_iff.mp hv
    rcases pureVal_cases hv' with ⟨_, _, _, h⟩ | ⟨_, _, _, _, _, _, _, _, h, -⟩ |
      ⟨o', k', a', b', fe', ty', cat', loc', s, w, x, y, h, hta, htb, hk, hx, hy, hxy⟩ | ⟨_, _, _, _, _, _, _, _, _, _, h, -⟩ |
      ⟨_, _, _, _, _, _, _, _, _, h, -⟩ <;>
      cases h
    obtain ⟨x', fa, hx', hfa, rfl⟩ := ha.done_val (hs.1 _ (by simp)) (by simp [hx])
    obtain ⟨y', fb, hy', hfb, rfl⟩ := hb.done_val (hs.1 _ (by simp)) (by simp [hy])
    rw [hx] at hx'; cases hx'; rw [hy] at hy'; cases hy'
    exact ⟨_, _, .arith hk (noConflict_reads (by simp [hfa, hfb])) hxy⟩
  | cmp hv ha hb =>
    obtain ⟨v, hv'⟩ := isSome_iff.mp hv
    rcases pureVal_cases hv' with ⟨_, _, _, h⟩ | ⟨_, _, _, _, _, _, _, _, h, -⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, _, _, h, -⟩ | ⟨o', k', a', b', fe', ty', cat', loc', x, y, h, hk, hta, htb, hx, hy, hxy⟩ |
      ⟨_, _, _, _, _, _, _, _, _, h, -⟩ <;>
      cases h
    obtain ⟨x', fa, hx', hfa, rfl⟩ := ha.done_val (hs.1 _ (by simp)) (by simp [hx])
    obtain ⟨y', fb, hy', hfb, rfl⟩ := hb.done_val (hs.1 _ (by simp)) (by simp [hy])
    exact ⟨_, _, .cmpInt hk (noConflict_reads (by simp [hfa, hfb]))⟩
  | @conv k e₁ cst fe ty cat loc ke hk₁ hv he =>
    obtain ⟨v, hv'⟩ := isSome_iff.mp hv
    rcases pureVal_cases hv' with ⟨_, _, _, h⟩ | ⟨_, _, _, _, _, _, _, _, h, -⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, _, _, h, -⟩ | ⟨_, _, _, _, _, _, _, _, _, _, h, -⟩ |
      ⟨k', e', cst', fe', ty', cat', loc', k₂, x, h, -, hte, htk, hx, hvx⟩ <;> cases h
    · simp [intConvKind] at hk₁
    obtain ⟨x', fx, hx', hfx, rfl⟩ := he.done_val (hs.1 _ (by simp)) (by simp [hx])
    obtain ⟨ie, hie, -, -⟩ := intTy_ty hte
    exact ⟨_, _, .conv (.int (by revert hk₁; cases k <;> simp [intConvKind]) hie htk)⟩

theorem cellsEq_refl (m : Mem) : CellsEq m m := fun _ _ _ _ => rfl

theorem isSome_iff' {α} {o : Option α} : o.isSome ↔ ∃ v, o = some v := by
  cases o <;> simp

/-- A source expression with a value, or a variable to designate, has a
step. -/
theorem src_red {X : Ctx} {m : Mem} {e : Ast.Expr} (hg : Good X m e) : ∃ r', Red X (.src e) m r' m := by
  rcases hg with hv | ⟨r, t, l, rfl, hb⟩
  · obtain ⟨v, hv⟩ := isSome_iff.mp hv
    rcases pureVal_cases hv with ⟨ty, cat, loc, rfl⟩ | ⟨r, t, l, cst, fe, ty, cat, loc, rfl, -⟩ |
      ⟨o, k, a, b, fe, ty, cat, loc, -, -, -, -, rfl, -⟩ | ⟨o, k, a, b, fe, ty, cat, loc, -, -, rfl, -⟩ |
      ⟨k, e₁, cst, fe, ty, cat, loc, -, -, rfl, -⟩
    · exact ⟨_, .intConst⟩
    · exact ⟨_, .unfold rfl⟩
    · exact ⟨_, .unfold rfl⟩
    · exact ⟨_, .unfold rfl⟩
    · exact ⟨_, .unfold rfl⟩
  · obtain ⟨b, hb⟩ := isSome_iff'.mp hb
    cases r with
    | «local» x => exact ⟨_, .localVar hb⟩
    | global s n =>
      cases n with
      | none => exact ⟨_, .globalVar hb⟩
      | some _ => simp [refBlock] at hb

/-- A partly evaluated node is one of the slice's. -/
theorem PE.slice {X : Ctx} {m : Mem} {e : Ast.Expr} {n : ExprNode} {ty : QualType} {kids : List RExpr}
    (h : PE X m e (.op n ty kids)) : NodeInSlice X.L.target n ty := by
  cases h with
  | load hv hk =>
    obtain ⟨v, hv⟩ := isSome_iff.mp hv
    obtain ⟨hit, -, -, n, s, al, -, ha, -⟩ := readVal_some (show readVal _ _ _ _ = some v from hv)
    obtain ⟨_, _, _, htv⟩ := intTy_ty hit
    exact ⟨by simpa [Ast.Expr.ty] using htv, by simp [Ast.Expr.ty, ha]⟩
  | arith hv ha hb =>
    obtain ⟨v, hv⟩ := isSome_iff.mp hv
    rcases pureVal_cases hv with ⟨_, _, _, h⟩ | ⟨_, _, _, _, _, _, _, _, h, -⟩ |
      ⟨_, _, _, _, _, _, _, _, s, w, _, _, h, -, -, hk, -⟩ | ⟨_, _, _, _, _, _, _, _, _, _, h, -⟩ |
      ⟨_, _, _, _, _, _, _, _, _, h, -⟩ <;> cases h
    exact .inl (by simp [hk])
  | cmp hv ha hb =>
    obtain ⟨v, hv⟩ := isSome_iff.mp hv
    rcases pureVal_cases hv with ⟨_, _, _, h⟩ | ⟨_, _, _, _, _, _, _, _, h, -⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, _, _, h, -⟩ | ⟨_, _, _, _, _, _, _, _, _, _, h, hk, -⟩ |
      ⟨_, _, _, _, _, _, _, _, _, h, -⟩ <;> cases h
    exact .inl hk
  | @conv k e₁ cst fe ty cat loc ke hk₁ hv he =>
    obtain ⟨v, hv⟩ := isSome_iff.mp hv
    rcases pureVal_cases hv with ⟨_, _, _, h⟩ | ⟨_, _, _, _, _, _, _, _, h, -⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, _, _, h, -⟩ | ⟨_, _, _, _, _, _, _, _, _, _, h, -⟩ |
      ⟨k', e', cst', fe', ty', cat', loc', k₂, x, h, -, hte, htk, hx, hvx⟩ <;> cases h
    · simp [intConvKind] at hk₁
    obtain ⟨ie, hie, -, -⟩ := intTy_ty hte
    revert hk₁; cases k <;> simp [intConvKind, NodeInSlice, ConvInSlice, hie, htk]

theorem PE.not_builtin {X : Ctx} {m : Mem} {e : Ast.Expr} {r : RExpr} (h : PE X m e r) : r.isBuiltin = false := by
  cases h <;> rfl

/-- **A partly evaluated expression that is not done has a redex with a
step**, one that leaves the memory as it is. -/
theorem exists_red {X : Ctx} {m : Mem} {e : Ast.Expr} {r : RExpr} (h : PE X m e r) (hd : r.done = none) :
    ∃ r₀ x r', Plug r r₀ x r' ∧ (∃ e₀, PE X m e₀ r₀) ∧ Red X r₀ m x m := by
  induction h with
  | src hg => obtain ⟨r', hr⟩ := src_red hg; exact ⟨_, _, _, .here, ⟨_, .src hg⟩, hr⟩
  | val => simp [RExpr.done] at hd
  | loc => simp [RExpr.done] at hd
  | @load r t l cst fe ty cat loc k hv hk ih =>
    cases hdk : k.done with
    | none =>
      obtain ⟨r₀, x, r', hp, he₀, hr⟩ := ih hdk
      exact ⟨r₀, x, _, .kid (i := 0) rfl hp, he₀, hr⟩
    | some fp =>
      have hpe := PE.load hv hk
      obtain ⟨r', m', hr⟩ := progress_slice (cellsEq_refl m) hpe
        ⟨fun k' hk' => by simp at hk'; subst hk'; simp [hdk], hpe.slice⟩
      obtain ⟨rfl, -⟩ := red_PE hpe hr
      exact ⟨_, _, _, .here, ⟨_, hpe⟩, hr⟩
  | @conv k e₁ cst fe ty cat loc ke hk₁ hv hk ih =>
    cases hdk : ke.done with
    | none =>
      obtain ⟨r₀, x, r', hp, he₀, hr⟩ := ih hdk
      exact ⟨r₀, x, _, .kid (i := 0) rfl hp, he₀, hr⟩
    | some fp =>
      have hpe := PE.conv hk₁ hv hk
      obtain ⟨r', m', hr⟩ := progress_slice (cellsEq_refl m) hpe
        ⟨fun k' hk' => by simp at hk'; subst hk'; simp [hdk], hpe.slice⟩
      obtain ⟨rfl, -⟩ := red_PE hpe hr
      exact ⟨_, _, _, .here, ⟨_, hpe⟩, hr⟩
  | @arith o k a b fe ty cat loc ka kb hv ha hb iha ihb =>
    cases hda : ka.done with
    | none =>
      obtain ⟨r₀, x, r', hp, he₀, hr⟩ := iha hda
      exact ⟨r₀, x, _, .kid (i := 0) rfl hp, he₀, hr⟩
    | some fa =>
      cases hdb : kb.done with
      | none =>
        obtain ⟨r₀, x, r', hp, he₀, hr⟩ := ihb hdb
        exact ⟨r₀, x, _, .kid (i := 1) rfl hp, he₀, hr⟩
      | some fb =>
        have hpe := PE.arith hv ha hb
        obtain ⟨r', m', hr⟩ := progress_slice (cellsEq_refl m) hpe
          ⟨fun k' hk' => by simp at hk'; rcases hk' with rfl | rfl <;> simp [hda, hdb], hpe.slice⟩
        obtain ⟨rfl, -⟩ := red_PE hpe hr
        exact ⟨_, _, _, .here, ⟨_, hpe⟩, hr⟩
  | @cmp o k a b fe ty cat loc ka kb hv ha hb iha ihb =>
    cases hda : ka.done with
    | none =>
      obtain ⟨r₀, x, r', hp, he₀, hr⟩ := iha hda
      exact ⟨r₀, x, _, .kid (i := 0) rfl hp, he₀, hr⟩
    | some fa =>
      cases hdb : kb.done with
      | none =>
        obtain ⟨r₀, x, r', hp, he₀, hr⟩ := ihb hdb
        exact ⟨r₀, x, _, .kid (i := 1) rfl hp, he₀, hr⟩
      | some fb =>
        have hpe := PE.cmp hv ha hb
        obtain ⟨r', m', hr⟩ := progress_slice (cellsEq_refl m) hpe
          ⟨fun k' hk' => by simp at hk'; rcases hk' with rfl | rfl <;> simp [hda, hdb], hpe.slice⟩
        obtain ⟨rfl, -⟩ := red_PE hpe hr
        exact ⟨_, _, _, .here, ⟨_, hpe⟩, hr⟩

/-! ### No conflicts: a partly evaluated expression has only read -/

theorem PE.reads {X : Ctx} {m : Mem} {e : Ast.Expr} {r : RExpr} (h : PE X m e r) : Reads r.touched := by
  induction h with
  | src => exact reads_nil
  | val _ hf => exact hf
  | loc => exact reads_nil
  | load _ _ ih => simpa [RExpr.touched, touchedList] using ih
  | conv _ _ _ ih => simpa [RExpr.touched, touchedList] using ih
  | arith _ _ _ iha ihb => simpa [RExpr.touched, touchedList] using reads_append iha ihb
  | cmp _ _ _ iha ihb => simpa [RExpr.touched, touchedList] using reads_append iha ihb

theorem PE.kids_reads {X : Ctx} {m : Mem} {e : Ast.Expr} {n : ExprNode} {ty : QualType} {kids : List RExpr}
    (h : PE X m e (.op n ty kids)) : ∀ k ∈ kids, Reads k.touched := by
  cases h with
  | load _ hk => intro k h; simp at h; subst h; exact hk.reads
  | conv _ _ hk => intro k h; simp at h; subst h; exact hk.reads
  | arith _ ha hb =>
    intro k h; simp at h; rcases h with rfl | rfl
    · exact ha.reads
    · exact hb.reads
  | cmp _ ha hb =>
    intro k h; simp at h; rcases h with rfl | rfl
    · exact ha.reads
    · exact hb.reads

theorem PE.not_exprConflict {X : Ctx} {m : Mem} {e : Ast.Expr} {r : RExpr} (h : PE X m e r) : ¬ ExprConflict r := by
  rintro ⟨n, ty, kids, r', e', hp, hc⟩
  obtain ⟨e₀, he₀, -⟩ := plug_PE hp h
  obtain ⟨i, j, ki, kj, -, hi, hj, hcf⟩ := hc.of_unseq
  exact conflict_reads (he₀.kids_reads _ (List.mem_of_getElem? hi)) (he₀.kids_reads _ (List.mem_of_getElem? hj)) hcf

/-! ### No undefined behaviour -/

theorem cellsEq_revealMore {m m₁ : Mem} (h : Mem.RevealMore m m₁) : CellsEq m₁ m :=
  fun b n s al => cellVal_revealMore h b n s al

/-- An access touches no volatile object when its lvalue names none
declared `volatile` and its block has no volatile bytes. -/
theorem not_volTouch {X : Ctx} {e : Option Ast.Expr} {blk : Block} {off n : Nat}
    (he : ∀ t v p loc, e.bind (namedObj X) = some (t, v, p, loc) → v = false) (hb : blk.volatile = []) :
    ¬ VolTouch X e blk off n := by
  unfold VolTouch
  split
  · rename_i t v p loc hn
    have hv := he t v p loc hn
    split
    · split
      · simp [hv, VolHitIn, hb]
      · simp [VolHit, hb]
    · simp [VolHit, hb]
  · simp [VolHit, hb]

theorem namedObj_var {X : Ctx} {r : VarRef} {t : QualType} {c : ValueCat} {l : SrcPos} (hd : declVol X r = false) :
    ∀ t' v p loc, namedObj X (.mk (.var r) t c l) = some (t', v, p, loc) → v = false := by
  intro t' v p loc h
  cases r with
  | «local» x =>
    simp only [declVol, Option.any_eq_false_iff_get] at hd
    simp only [namedObj, Option.map_eq_some_iff] at h
    obtain ⟨lv, hlv, he⟩ := h
    cases he
    simpa [hlv] using hd
  | global s n =>
    cases n with
    | some _ => simp [namedObj] at h
    | none =>
    simp only [declVol] at hd
    unfold namedObj at h
    split at h
    · rename_i P hP
      simp only [hP] at hd
      obtain ⟨g, hg, he⟩ := Option.map_eq_some_iff.mp h
      cases he
      simpa [hg] using hd
    · cases h

/-- The facts of a partly evaluated conversion: integer types on both
sides, an operand with a value. -/
theorem conv_facts {X : Ctx} {m : Mem} {k : ConvKind} {e₁ : Ast.Expr} {cst fe : Bool} {ty : QualType} {cat : ValueCat}
    {loc : SrcPos} (hk : intConvKind k = true) (hv : (pureVal X m (.mk (.conv k e₁ cst fe) ty cat loc)).isSome) :
    (∃ ie, e₁.ty.ty = .int ie) ∧ (∃ k₂, ty.ty = .int k₂) ∧ (pureVal X m e₁).isSome := by
  obtain ⟨v, hv⟩ := isSome_iff.mp hv
  rcases pureVal_cases hv with ⟨_, _, _, h⟩ | ⟨_, _, _, _, _, _, _, _, h, -⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, _, _, h, -⟩ | ⟨_, _, _, _, _, _, _, _, _, _, h, -⟩ |
      ⟨k', e', cst', fe', ty', cat', loc', k₂, x, h, -, hte, htk, hx, -⟩ <;> cases h
  · simp [intConvKind] at hk
  obtain ⟨ie, hie, -, -⟩ := intTy_ty hte
  exact ⟨⟨ie, hie⟩, ⟨k₂, htk⟩, by simp [hx]⟩

/-- A partly evaluated operand with a value is no designator. -/
theorem PE.not_loc {X : Ctx} {m : Mem} {e : Ast.Expr} {p : Ptr} {fp : Footprint} (h : PE X m e (.loc p fp))
    (hv : (pureVal X m e).isSome) : False := by
  cases h; simp [pureVal] at hv

/-- The access a partly evaluated redex makes: a cell's read. -/
theorem PE.accessed_eq {X : Ctx} {m : Mem} {e : Ast.Expr} {r : RExpr} (h : PE X m e r) {p : Ptr} {t : QualType}
    {e' : Option Ast.Expr} (ha : accessed r = some (p, t, e')) :
    ∃ rr ll b v, e' = some (.mk (.var rr) t .lvalue ll) ∧ p = .blk b 0 ∧ refBlock X rr = some b ∧
      readVal X m rr t = some v := by
  cases h with
  | load hpv hk =>
    obtain ⟨v, hpv⟩ := isSome_iff.mp hpv
    rcases hk.var_cases with rfl | ⟨b, hb, rfl⟩
    · simp [accessed] at ha
    · simp only [accessed, Option.some.injEq, Prod.mk.injEq] at ha
      obtain ⟨rfl, rfl, rfl⟩ := ha
      exact ⟨_, _, b, v, rfl, rfl, hb, hpv⟩
  | @conv k _ _ _ _ _ _ _ hk₁ => revert ha hk₁; cases k <;> simp [accessed, intConvKind]
  | _ => simp [accessed] at ha

/-- **A partly evaluated redex is not undefined** (`RedUB`). -/
theorem PE.not_redUB {X : Ctx} {m : Mem} {e : Ast.Expr} {r : RExpr} (h : PE X m e r) : ¬ RedUB X r m := by
  intro hu
  cases hu with
  | placed hrm hs hn => exact hn (progress_slice (cellsEq_revealMore hrm) h hs)
  | picked hrm hrc hpk hs hn =>
    obtain ⟨t, p, s, al, hrt, ha, hres⟩ := hrc
    cases h with
    | load hv hk =>
      obtain ⟨v, hv⟩ := isSome_iff.mp hv
      obtain ⟨-, -, b', n, s', al', hb', -, hc⟩ := readVal_some (show readVal _ _ _ _ = some v from hv)
      rcases hk.var_cases with rfl | ⟨b'', hb'', rfl⟩
      · simp [readTarget] at hrt
      rw [hb'] at hb''; cases hb''
      simp only [readTarget, Option.some.injEq, Prod.mk.injEq] at hrt
      obtain ⟨-, rfl⟩ := hrt
      obtain ⟨hbe, rfl⟩ := resolve_blk_inv (by simpa [Mem.norm] using hres)
      subst hbe
      rw [← cellVal_revealMore hrm] at hc
      obtain ⟨blk, ints, hblk, hok, -, -⟩ := cellVal_some hc
      obtain ⟨x', hx'⟩ := cellVal_byte hc hblk hok.1
      cases hpk with
      | mk hb₀ _ _ hu => rw [hblk] at hb₀; cases hb₀; rw [hx'] at hu; cases hu
    | @conv k _ _ _ _ _ _ _ hk₁ => revert hrt hk₁; cases k <;> simp [readTarget, intConvKind]
    | _ => simp [readTarget] at hrt
  | volObj hacc htv hen hva hres hb hvt hs =>
    obtain ⟨rr, ll, b', v, rfl, rfl, hb', hrv⟩ := h.accessed_eq hacc
    obtain ⟨-, hdv, b'', n, s, al, hb'', -, hc⟩ := readVal_some hrv
    rw [hb'] at hb''; cases hb''
    obtain ⟨hbe, rfl⟩ := resolve_blk_inv (by simpa [Mem.norm] using hres)
    subst hbe
    exact not_volTouch (by simpa using namedObj_var hdv) (cellVal_nonvol hc hb) hvt
  | volCplxLoad hv =>
    cases h with
    | load hpv =>
      obtain ⟨v, hpv⟩ := isSome_iff.mp hpv
      obtain ⟨hit, -⟩ := readVal_some (show readVal _ _ _ _ = some v from hpv)
      obtain ⟨_, _, _, htv⟩ := intTy_ty hit
      simp [Ast.Expr.ty, htv] at hv
    | conv hk₁ => simp [intConvKind] at hk₁
  | nullptrAccess hn =>
    cases h with
    | load hpv hk =>
      obtain ⟨v, hpv⟩ := isSome_iff.mp hpv
      obtain ⟨hit, -⟩ := readVal_some (show readVal _ _ _ _ = some v from hpv)
      obtain ⟨_, htk, _⟩ := intTy_ty hit
      rcases hk.var_cases with rfl | ⟨_, _, rfl⟩ <;> simp [NullptrRedex, Ast.Expr.ty, htk] at hn
    | @conv k e₁ cst fe ty cat loc ke hk₁ hv =>
      obtain ⟨⟨ie, hie⟩, -, -⟩ := conv_facts hk₁ hv
      revert hn hk₁; cases k <;> simp [NullptrRedex, intConvKind]
    | _ => simp [NullptrRedex] at hn
  | bitField _ hb _ =>
    cases h with
    | load _ hk => cases hb; cases hk
    | conv _ _ hk => cases hb; cases hk
    | _ => cases hb
  | earlyRead hl => cases h <;> simp [compoundLhs] at hl
  | earlyVolObj hl => cases h <;> simp [compoundLhs] at hl
  | enumFlt hk hen =>
    cases h with
    | load => simp at hk
    | conv hk₁ hv =>
      obtain ⟨⟨ie, hie⟩, ⟨k₂, htk⟩, -⟩ := conv_facts hk₁ hv
      simp [enumFltConvTys, hie, htk] at hen
  | volBitField hba =>
    cases h with
    | load _ hk => rcases hk.var_cases with rfl | ⟨_, _, rfl⟩ <;> simp [bfAccessed] at hba
    | @conv k _ _ _ _ _ _ _ hk₁ => revert hba hk₁; cases k <;> simp [bfAccessed, intConvKind]
    | _ => simp [bfAccessed] at hba
  | volVa hva =>
    cases h with
    | load _ hk => rcases hk.var_cases with rfl | ⟨_, _, rfl⟩ <;> simp [vaAccessed] at hva
    | @conv k _ _ _ _ _ _ _ hk₁ => revert hva hk₁; cases k <;> simp [vaAccessed, intConvKind]
    | _ => simp [vaAccessed] at hva
  | volAgg hacc _ _ htc =>
    obtain ⟨rr, ll, b', v, rfl, rfl, hb', hrv⟩ := h.accessed_eq hacc
    obtain ⟨hit, -⟩ := readVal_some hrv
    obtain ⟨_, htk, _⟩ := intTy_ty hit
    rw [htk] at htc; cases htc
  | ptrToIntRange =>
    cases h with
    | conv hk₁ => simp [intConvKind] at hk₁
  | _ => cases h <;> done

end VerifiedCC.Logic
