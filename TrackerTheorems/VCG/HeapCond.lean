/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.VCG.HeapAssign

/-!
# Heap conditions with `&&`, `||` and `!`

A condition built with `&&`, `||` and `!` from leaves of the fragment
(`HCond`), each leaf passing the syntactic filter `hleaf` (`condPure`, a check of
the leaf's root that recurses only through `!`, and a result not of
pointer type; whether a leaf has a value is left to `condVal`),
reading through the pointer cells `E`: nauty's
`hint >= 0 && ptn[hint] > level && (hint == 0 || ptn[hint-1] <= level)`.
Given a value `condVal` gives it in the view (each leaf it evaluates
then has an integer `pureVal` there), it runs to that value
(`reach_heap_condI`), in a real memory of the run (`HInv`), evaluating
the second operand of `&&` and `||` only when the first does not decide
(C17 6.5.13p4, 6.5.14p4): `ptn[hint]` is not read when `hint < 0`.

`HCE` is `CE` (`VerifiedCCLogic/Cond.lean`) over the view: its pure
parts are real trees related (`RRel`) to partly evaluated trees of the
view (`PE`), its logical nodes are the real tree's own. Every redex
position of it is inert in a real memory of the run (`HCE.inert_at`;
at a pure part, `RRel.inert` of `HeapAssign.lean`), so its steps are
ordinary `Red` steps (`step_inert`): at a pure part those of the view
(`hred`), at a logical node those of `CE`, which do not read the memory
(an operand's truth is that of an integer).

* `hleaf`, `HCond`, and the values `condVal_logAndH`, `condVal_logOrH`,
  `condVal_logNotH`.
* `HCE`, `plug_HCE`, `HCE.inert_at`, `HCE.red`, `hstepC`,
  `hstepC_exists`, `reach_heap_condI`, `reach_heap_testC`.
* The statement rules `reach_vcg_iteToC`, `reach_vcg_whileToC`,
  `reach_vcg_forToC`, and the end of a `do` body's test, `reach_vcg_doTo`
  (a condition of `HFrag`, as `reach_vcg_whileTo`) and `reach_vcg_doToC`.
  Their continuations also get the moved entry memory's table keeping
  each raw choice of the entry memory (`FrB.heapInv_raw`).

Not covered: leaves that are pointer comparisons (`p == q`, `q < t`) or
pointers (`p && p->next`), whose truth or outcome in the view is that of
the literal pointer, not of the real (possibly ambiguous) one.
-/
open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast
  TrackerTheorems.Run

namespace VerifiedCC.Logic.VCG

/-! ### Conditions -/

/-- **A leaf of a heap condition**, a syntactic filter: `condPure`, which
checks the root (not a pointer comparison, `&&` or `||`) and recurses
only through `!` (whose operand must be of integer type), and a result
type that is not a pointer, so that its value as a condition and as an
operand of `!`, `&&` or `||` is its pure value, if any (`hleaf_condVal`,
`hleaf_opVal`). The filter does not look below the root otherwise: a
nested pointer comparison passes it, and then has no pure value. -/
def hleaf (e : Ast.Expr) : Bool :=
  condPure e && match e.ty.ty with
    | .pointer _ => false
    | _ => true

/-- **A heap condition**: leaves of the fragment (`HFrag`, `hleaf`) under
`&&`, `||` and `!`. -/
inductive HCond : Ast.Expr → Prop
  | frag {e} : HFrag e → hleaf e = true → HCond e
  | logAnd {a b ty cat loc} : HCond a → HCond b → HCond (.mk (.logAnd a b) ty cat loc)
  | logOr {a b ty cat loc} : HCond a → HCond b → HCond (.mk (.logOr a b) ty cat loc)
  | logNot {a ty cat loc} : HCond a → HCond (.mk (.logNot a) ty cat loc)

theorem opTruth_none_ptr (m : Mem) (t : QualType) (c : Option Int) : opTruth m t c none = c := by
  cases c with
  | some => rfl
  | none => simp only [opTruth]; split <;> rfl

theorem hleaf_condVal {X : Ctx} {m : Mem} {e : Ast.Expr} (h : hleaf e = true) : condVal X m e = pureVal X m e :=
  condVal_eq_pureVal (by simp only [hleaf, Bool.and_eq_true] at h; exact h.1)

theorem hleaf_opVal {X : Ctx} {m : Mem} {e : Ast.Expr} (h : hleaf e = true) : opVal X m e = pureVal X m e := by
  simp only [opVal, hleaf_condVal h]
  cases hp : pureVal X m e with
  | some => rfl
  | none =>
    simp only [hleaf, Bool.and_eq_true] at h
    simp only [opTruth]
    split
    · rename_i q hq; rw [hq] at h; simp at h
    · rfl

/-- **An operand's integer is its value as a condition**, for a heap
condition: the integer that is tested against zero is `condVal`'s. -/
theorem HCond.opVal_eq {X : Ctx} {m : Mem} {e : Ast.Expr} (h : HCond e) : opVal X m e = condVal X m e := by
  cases h with
  | frag _ hl => rw [hleaf_opVal hl, hleaf_condVal hl]
  | _ => simp only [opVal, ptrVal, opTruth_none_ptr]

/-- **`a && b` with `b` a heap condition** and `a` with a value as a
condition: 0 if `a` is, else the truth of `b` (not looked at when `a`
is 0). -/
theorem condVal_logAndH {X : Ctx} {m : Mem} {a b : Ast.Expr} {ty : QualType} {cat : ValueCat} {loc : SrcPos}
    (hb : HCond b) {x : Int} (hx : condVal X m a = some x) :
    condVal X m (.mk (.logAnd a b) ty cat loc) =
      if x = 0 then some 0 else (condVal X m b).map fun y => if y = 0 then 0 else 1 := by
  have eb := hb.opVal_eq (X := X) (m := m)
  simp only [opVal] at eb
  simp only [condVal, hx, opTruth_some, eb]

/-- **`a || b` with `b` a heap condition** and `a` with a value as a
condition: 1 if `a` is not 0, else the truth of `b` (not looked at when
`a` is not 0). -/
theorem condVal_logOrH {X : Ctx} {m : Mem} {a b : Ast.Expr} {ty : QualType} {cat : ValueCat} {loc : SrcPos}
    (hb : HCond b) {x : Int} (hx : condVal X m a = some x) :
    condVal X m (.mk (.logOr a b) ty cat loc) =
      if x = 0 then (condVal X m b).map (fun y => if y = 0 then 0 else 1) else some 1 := by
  have eb := hb.opVal_eq (X := X) (m := m)
  simp only [opVal] at eb
  simp only [condVal, hx, opTruth_some, eb]

/-- **`!a`**, `a` with a value as a condition. -/
theorem condVal_logNotH {X : Ctx} {m : Mem} {a : Ast.Expr} {ty : QualType} {cat : ValueCat} {loc : SrcPos}
    {x : Int} (hx : condVal X m a = some x) :
    condVal X m (.mk (.logNot a) ty cat loc) = some (if x = 0 then 1 else 0) := by
  simp only [condVal, hx, opTruth_some, Option.map_some]

/-! ### Partly evaluated heap conditions -/

section
variable {E : List HCell}

mutual
theorem RRel.Wc_eq : ∀ {r r' : RExpr}, RRel E r r' → Wc r = Wc r'
  | _, _, .src _ => rfl
  | _, _, .val _ => rfl
  | _, _, .ptr _ => rfl
  | _, _, .loc _ => rfl
  | _, _, @RRel.op _ n _ _ _ _ h => by cases n <;> simp only [Wc, RRels.Wcl_eq h]

theorem RRels.Wcl_eq : ∀ {ks ks' : List RExpr}, RRels E ks ks' → Wcl ks = Wcl ks'
  | _, _, .nil => rfl
  | _, _, .cons h hs => by simp only [Wcl, RRel.Wc_eq h, RRels.Wcl_eq hs]
end

end

/-- A position a call returns into is a position. -/
theorem plugRet_plug {r r₀ x r' : RExpr} (h : PlugRet r r₀ x r') : ∃ r'', Plug r r₀ x r'' := by
  induction h with
  | here => exact ⟨_, .here⟩
  | kid hk _ ih => obtain ⟨_, hp⟩ := ih; exact ⟨_, .kid hk hp⟩
  | seqd _ ih => obtain ⟨_, hp⟩ := ih; exact ⟨_, .seqd hp⟩
  | pend _ ih => obtain ⟨_, hp⟩ := ih; exact ⟨_, .pend hp⟩

/-- **`r` is the heap condition `e` partly evaluated**, against the view
`V`: a real tree related to a partly evaluated pure expression of the
view (`pure`), or, as in `CE`, the condition not started, its value, or
`!`, `&&` and `||` with their first operand running, or with it done and
not deciding and the second running (`andR`, `orR`). -/
inductive HCE (E : List HCell) (X : Ctx) (V : Mem) : Ast.Expr → RExpr → Prop
  | pure {e r rv} : (pureVal X V e).isSome → PE X V e rv → RRel E r rv → HCE E X V e r
  | src {e} : HCond e → (condVal X V e).isSome → HCE E X V e (.src e)
  | val {e v fp} : condVal X V e = some v → Reads fp → HCE E X V e (.val (.int v) fp)
  | logNot {a ty cat loc ka} : (condVal X V (.mk (.logNot a) ty cat loc)).isSome → HCE E X V a ka →
      HCE E X V (.mk (.logNot a) ty cat loc) (.op (.logNot a) ty [ka])
  | logAnd {a b ty cat loc ka} : HCond b → (condVal X V (.mk (.logAnd a b) ty cat loc)).isSome → HCE E X V a ka →
      HCE E X V (.mk (.logAnd a b) ty cat loc) (.op (.logAnd a b) ty [ka])
  | logOr {a b ty cat loc ka} : HCond b → (condVal X V (.mk (.logOr a b) ty cat loc)).isSome → HCE E X V a ka →
      HCE E X V (.mk (.logOr a b) ty cat loc) (.op (.logOr a b) ty [ka])
  | andR {a b ty cat loc fp kb} {x : Int} : (condVal X V (.mk (.logAnd a b) ty cat loc)).isSome →
      opVal X V a = some x → x ≠ 0 → Reads fp → HCE E X V b kb →
      HCE E X V (.mk (.logAnd a b) ty cat loc) (.seqd (.logAnd a b) ty fp kb)
  | orR {a b ty cat loc fp kb} : (condVal X V (.mk (.logOr a b) ty cat loc)).isSome →
      opVal X V a = some 0 → Reads fp → HCE E X V b kb →
      HCE E X V (.mk (.logOr a b) ty cat loc) (.seqd (.logOr a b) ty fp kb)

section
variable {E : List HCell} {X : Ctx} {V : Mem}

/-- An operand of a heap condition with a truth, not started. -/
theorem HCE.src_op {a : Ast.Expr} (hc : HCond a) {x : Int} (h : opVal X V a = some x) : HCE E X V a (.src a) :=
  .src hc (by rw [← hc.opVal_eq, h]; rfl)

/-- **A done heap condition is its value.** -/
theorem HCE.done_val {e : Ast.Expr} {k : RExpr} (h : HCE E X V e k) (hd : k.done.isSome) :
    ∃ v fp, condVal X V e = some v ∧ Reads fp ∧ k = .val (.int v) fp := by
  cases h with
  | pure hv hp hrel =>
    obtain ⟨v, fp, hv', hf, rfl⟩ := hp.done_val (hrel.done_of hd) hv
    cases hrel with
    | val _ => exact ⟨v, fp, condVal_of_pureVal hv', hf, rfl⟩
  | val hv hf => exact ⟨_, _, hv, hf, rfl⟩
  | _ => simp [RExpr.done] at hd

/-- **A done operand** is an integer whose truth, in any memory, is the
operand's. -/
theorem HCE.done_truth {e : Ast.Expr} {k : RExpr} (h : HCE E X V e k) (hd : k.done.isSome) {x : Int}
    (hx : opVal X V e = some x) (m : Mem) : ∃ w fp, k = .val w fp ∧ Reads fp ∧ truth m w = some (x != 0) := by
  cases h with
  | pure hv hp hrel =>
    obtain ⟨v, fp, hv', hf, rfl⟩ := hp.done_val (hrel.done_of hd) hv
    obtain rfl := opVal_of_condVal (condVal_of_pureVal hv') hx
    cases hrel with
    | val _ => exact ⟨_, _, rfl, hf, rfl⟩
  | val hv hf =>
    obtain rfl := opVal_of_condVal hv hx
    exact ⟨_, _, rfl, hf, rfl⟩
  | _ => simp [RExpr.done] at hd

theorem HCE.val_truth {e : Ast.Expr} {v : Val} {fp : Footprint} (h : HCE E X V e (.val v fp)) {x : Int}
    (hx : opVal X V e = some x) (m : Mem) : Reads fp ∧ truth m v = some (x != 0) := by
  obtain ⟨w, fp', he, hf, ht⟩ := h.done_truth (by simp [RExpr.done]) hx m
  cases he
  exact ⟨hf, ht⟩

theorem HCE.not_pend {e : Ast.Expr} {st : PendStore} {r : RExpr} (h : HCE E X V e (.pend st r)) : False := by
  cases h with
  | pure _ _ hrel => cases hrel

theorem HCE.not_pend' {e : Ast.Expr} {k r : RExpr} {i : Nat} {st : PendStore} (h : HCE E X V e k)
    (hi : [k][i]? = some (.pend st r)) : False := by
  have := getElem_singleton_pend hi; subst this; exact h.not_pend

theorem HCE.reads {e : Ast.Expr} {r : RExpr} (h : HCE E X V e r) : Reads r.touched := by
  induction h with
  | pure _ hp hrel => rw [hrel.touched_eq]; exact hp.reads
  | src => exact reads_nil
  | val _ hf => exact hf
  | logNot _ _ ih => simpa [RExpr.touched, touchedList] using ih
  | logAnd _ _ _ ih => simpa [RExpr.touched, touchedList] using ih
  | logOr _ _ _ ih => simpa [RExpr.touched, touchedList] using ih
  | andR _ _ _ hf _ ih => simpa [RExpr.touched] using reads_append hf ih
  | orR _ _ hf _ ih => simpa [RExpr.touched] using reads_append hf ih

/-- **A position of a partly evaluated heap condition**: a position
strictly inside a pure part, related to a position of the view's
partly evaluated tree, where a step of the view, mirrored by a real one,
gives a partly evaluated heap condition of less work; or a partly
evaluated heap condition, whose replacement by another gives one. -/
theorem plug_HCE {r r₀ x r' : RExpr} (hp : Plug r r₀ x r') :
    ∀ {e}, HCE E X V e r →
      (∃ rv₀ e₀, RRel E r₀ rv₀ ∧ PE X V e₀ rv₀ ∧
        ∀ xv, RRel E x xv → Red X rv₀ V xv V → HCE E X V e r' ∧ Wc x < Wc r₀) ∨
      (∃ e₀, HCE E X V e₀ r₀ ∧ (HCE E X V e₀ x → HCE E X V e r')) := by
  have pureCase : ∀ {e r r₀ x r' rv}, Plug r r₀ x r' → (pureVal X V e).isSome → PE X V e rv → RRel E r rv →
      ∃ rv₀ e₀, RRel E r₀ rv₀ ∧ PE X V e₀ rv₀ ∧
        ∀ xv, RRel E x xv → Red X rv₀ V xv V → HCE E X V e r' ∧ Wc x < Wc r₀ := by
    intro e r r₀ x r' rv hp hv hpe hrel
    obtain ⟨rv₀, h₀, ex, back⟩ := hrel.plugE hp
    obtain ⟨_, hpa⟩ := ex rv₀
    obtain ⟨e₀, he₀, -⟩ := plug_PE hpa hpe
    refine ⟨rv₀, e₀, h₀, he₀, fun xv hx hrv => ?_⟩
    obtain ⟨rv', hpb, hr'⟩ := back hx
    obtain ⟨e₁, he₁, bk⟩ := plug_PE hpb hpe
    obtain ⟨-, hx₁, hw⟩ := red_PE he₁ hrv
    refine ⟨.pure hv (bk hx₁) hr', ?_⟩
    rw [hx.Wc_eq, h₀.Wc_eq, hx₁.wc, he₁.wc]; exact hw
  induction hp with
  | here => intro e he; exact .inr ⟨e, he, id⟩
  | @kid n ty kids i k r₀ x k' hk hp' ih =>
    intro e he
    cases he with
    | pure hv hpe hrel => exact .inl (pureCase (.kid hk hp') hv hpe hrel)
    | logNot hs hk₀ =>
      match i, hk with
      | 0, hk =>
        simp at hk; subst hk
        rcases ih hk₀ with ⟨rv₀, e₀, h₀, he₀, back⟩ | ⟨e₀, h₀, back⟩
        · exact .inl ⟨rv₀, e₀, h₀, he₀, fun xv hx hrv => by
            obtain ⟨h1, h2⟩ := back xv hx hrv; exact ⟨by simpa using HCE.logNot hs h1, h2⟩⟩
        · exact .inr ⟨e₀, h₀, fun hx => by simpa using HCE.logNot hs (back hx)⟩
    | logAnd hb hs hk₀ =>
      match i, hk with
      | 0, hk =>
        simp at hk; subst hk
        rcases ih hk₀ with ⟨rv₀, e₀, h₀, he₀, back⟩ | ⟨e₀, h₀, back⟩
        · exact .inl ⟨rv₀, e₀, h₀, he₀, fun xv hx hrv => by
            obtain ⟨h1, h2⟩ := back xv hx hrv; exact ⟨by simpa using HCE.logAnd hb hs h1, h2⟩⟩
        · exact .inr ⟨e₀, h₀, fun hx => by simpa using HCE.logAnd hb hs (back hx)⟩
    | logOr hb hs hk₀ =>
      match i, hk with
      | 0, hk =>
        simp at hk; subst hk
        rcases ih hk₀ with ⟨rv₀, e₀, h₀, he₀, back⟩ | ⟨e₀, h₀, back⟩
        · exact .inl ⟨rv₀, e₀, h₀, he₀, fun xv hx hrv => by
            obtain ⟨h1, h2⟩ := back xv hx hrv; exact ⟨by simpa using HCE.logOr hb hs h1, h2⟩⟩
        · exact .inr ⟨e₀, h₀, fun hx => by simpa using HCE.logOr hb hs (back hx)⟩
  | seqd hp' ih =>
    intro e he
    cases he with
    | pure hv hpe hrel => exact .inl (pureCase (.seqd hp') hv hpe hrel)
    | andR hs hx h0 hf hk₀ =>
      rcases ih hk₀ with ⟨rv₀, e₀, h₀, he₀, back⟩ | ⟨e₀, h₀, back⟩
      · exact .inl ⟨rv₀, e₀, h₀, he₀, fun xv hx' hrv => by
          obtain ⟨h1, h2⟩ := back xv hx' hrv; exact ⟨.andR hs hx h0 hf h1, h2⟩⟩
      · exact .inr ⟨e₀, h₀, fun hx' => .andR hs hx h0 hf (back hx')⟩
    | orR hs hx hf hk₀ =>
      rcases ih hk₀ with ⟨rv₀, e₀, h₀, he₀, back⟩ | ⟨e₀, h₀, back⟩
      · exact .inl ⟨rv₀, e₀, h₀, he₀, fun xv hx' hrv => by
          obtain ⟨h1, h2⟩ := back xv hx' hrv; exact ⟨.orR hs hx hf h1, h2⟩⟩
      · exact .inr ⟨e₀, h₀, fun hx' => .orR hs hx hf (back hx')⟩
  | pend hp' =>
    intro e he
    cases he with
    | pure hv hpe hrel => exact .inl (pureCase (.pend hp') hv hpe hrel)

end

section
variable {L : Linked} {a : Act} {m₀ m : Mem} {E : List HCell}

/-- **A redex of the slice in a partly evaluated heap condition has a
step** in a memory `m₁` forward of the view's source (`HFwd`): a pure
part by `hfwd`, a logical node with its operand done by its truth, which
does not read the memory. -/
theorem progress_HCE (hE : HCells m₀ E) {m₁ : Mem} (hF : HFwd m₀ E m₁) {e : Ast.Expr} {r : RExpr}
    (h : HCE E ⟨L, a⟩ (hview m₀ E) e r) (hs : RedInSlice L.target (L.enums a.unit) r) :
    ∃ r' m', Red ⟨L, a⟩ r m₁ r' m' := by
  cases h with
  | pure _ hp hrel => exact hfwd hE hF hp hrel hs
  | src => simp [RedInSlice] at hs
  | val => simp [RedInSlice] at hs
  | logNot hv hk =>
    obtain ⟨v, hv⟩ := isSome_iff.mp hv
    obtain ⟨x, hx, -⟩ := condVal_logNot_inv hv
    obtain ⟨w, fp, rfl, -, ht⟩ := hk.done_truth (hs.1 _ (by simp)) hx m₁
    exact ⟨_, _, .logNot ht⟩
  | logAnd _ hv hk =>
    obtain ⟨v, hv⟩ := isSome_iff.mp hv
    obtain ⟨x, hx, -⟩ := condVal_logAnd_inv hv
    obtain ⟨w, fp, rfl, -, ht⟩ := hk.done_truth (hs.1 _ (by simp)) hx m₁
    exact ⟨_, _, .logAndL ht⟩
  | logOr _ hv hk =>
    obtain ⟨v, hv⟩ := isSome_iff.mp hv
    obtain ⟨x, hx, -⟩ := condVal_logOr_inv hv
    obtain ⟨w, fp, rfl, -, ht⟩ := hk.done_truth (hs.1 _ (by simp)) hx m₁
    exact ⟨_, _, .logOrL ht⟩
  | andR hv hx hx0 _ hk =>
    obtain ⟨v, hv⟩ := isSome_iff.mp hv
    obtain ⟨x', hx', -, h1⟩ := condVal_logAnd_inv hv
    rw [hx] at hx'; cases hx'
    obtain ⟨y, hy, -⟩ := h1 hx0
    obtain ⟨w, fp, rfl, -, ht⟩ := hk.done_truth hs hy m₁
    exact ⟨_, _, .logR (.inl ⟨_, _, rfl⟩) ht⟩
  | orR hv hx _ hk =>
    obtain ⟨v, hv⟩ := isSome_iff.mp hv
    obtain ⟨x', hx', -, h1⟩ := condVal_logOr_inv hv
    rw [hx] at hx'; cases hx'
    obtain ⟨y, hy, -⟩ := h1 rfl
    obtain ⟨w, fp, rfl, -, ht⟩ := hk.done_truth hs hy m₁
    exact ⟨_, _, .logR (.inr ⟨_, _, rfl⟩) ht⟩

/-- **A partly evaluated heap condition is inert** at its root, in a
real memory of the run. -/
theorem HCE.inert (hE : HCells m₀ E) (hI : HInv m₀ E m) {e : Ast.Expr} {r : RExpr}
    (h : HCE E ⟨L, a⟩ (hview m₀ E) e r) : Inert L a m r := by
  have hpr : ∀ m₁, Mem.RevealMore m m₁ → RedInSlice L.target (L.enums a.unit) r → ∃ r' m', Red ⟨L, a⟩ r m₁ r' m' :=
    fun m₁ hrm hs => progress_HCE hE ((hI.hfwd hE).revealMore hrm) h hs
  have hsl : RedInSlice L.target (L.enums a.unit) r → ∃ r' m', Red ⟨L, a⟩ r m r' m' :=
    fun hs => progress_HCE hE (hI.hfwd hE) h hs
  have hub : ¬ RedUB ⟨L, a⟩ r m := by
    intro hu
    cases h with
    | pure _ hp hrel => exact hnot_redUB hE hI hp hrel hu
    | src hc hs =>
      cases hc with
      | frag hf hl =>
        have hv : (pureVal ⟨L, a⟩ (hview m₀ E) e).isSome := by rw [← hleaf_condVal hl]; exact hs
        exact hnot_redUB hE hI (.src (.inl hv)) (.src hf) hu
      | _ =>
        cases hu
        all_goals first
          | exact ‹¬ ∃ _ _, _› (hpr _ ‹_› ‹_›)
          | (cases ‹BFRedex _ _ _›; done)
          | simp_all [RedReadsPick, readTarget, accessed, vaAccessed]
    | _ =>
      cases hu
      all_goals first
        | exact ‹¬ ∃ _ _, _› (hpr _ ‹_› ‹_›)
        | (cases ‹BFRedex _ _ _›; done)
        | simp_all [RedReadsPick, readTarget, accessed, NullptrRedex, vaAccessed]
  cases h with
  | pure _ hp hrel => exact hrel.inert hE hI hp
  | src hc hs =>
    cases hc with
    | frag hf hl =>
      have hv : (pureVal ⟨L, a⟩ (hview m₀ E) e).isSome := by rw [← hleaf_condVal hl]; exact hs
      exact RRel.inert hE hI (.src hf) (.src (.inl hv))
    | _ =>
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hub, hsl⟩
      all_goals first
        | rfl
        | (intro _ _ _ _ _ _ he; cases he; done)
        | (intro _ _ _ _ hv; cases hv; done)
        | (intro _ _ _ _ _ hv; cases hv; done)
        | (intro _ _ _ _ _ _ hv; cases hv; done)
        | (intro _ _ _ _ _ _ _ hv; cases hv; done)
        | (intro _ _ hv; cases hv; done)
        | (intro _ _ _ he; cases he; done)
        | simp [VolRedex, AtomicRedex, VolRMWRedex]
  | _ =>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hub, hsl⟩
    all_goals first
      | rfl
      | (intro _ _ _ _ _ _ he; cases he; done)
      | (intro _ _ _ _ hv; cases hv; done)
      | (intro _ _ _ _ _ hv; cases hv; done)
      | (intro _ _ _ _ _ _ hv; cases hv; done)
      | (intro _ _ _ _ _ _ _ hv; cases hv; done)
      | (intro _ _ hv; cases hv; done)
      | (intro _ _ _ he; cases he; simp [AggNodeIn]; done)
      | (intro _ _ _ he; cases he; done)
      | simp [VolRedex, AtomicRedex, AtomicNodeIn, VolRMWRedex]

/-- Every redex position of a partly evaluated heap condition is inert. -/
theorem HCE.inert_at (hE : HCells m₀ E) (hI : HInv m₀ E m) {e : Ast.Expr} {r : RExpr}
    (h : HCE E ⟨L, a⟩ (hview m₀ E) e r) {r₀ x r' : RExpr} (hp : Plug r r₀ x r') : Inert L a m r₀ := by
  rcases plug_HCE hp h with ⟨rv₀, e₀, h₀, he₀, -⟩ | ⟨e₀, h₀, -⟩
  · exact h₀.inert hE hI he₀
  · exact h₀.inert hE hI

end

/-! ### Steps -/

section
variable {L : Linked} {a : Act} {m₀ m : Mem} {E : List HCell}

theorem MStep.hinv (hI : HInv m₀ E m) {m' : Mem} (h : MStep E m m') : HInv m₀ E m' := by
  rcases h with rfl | ⟨c, hc, rfl⟩
  · exact hI
  · exact hI.commit hc

/-- A pure part's step at the root: the view's (`hred`). -/
theorem HCE.red_pure (hE : HCells m₀ E) (hI : HInv m₀ E m) {e : Ast.Expr} {r rv : RExpr}
    (hv : (pureVal ⟨L, a⟩ (hview m₀ E) e).isSome) (hpe : PE ⟨L, a⟩ (hview m₀ E) e rv) (hrel : RRel E r rv)
    {x : RExpr} {m' : Mem} (hr : Red ⟨L, a⟩ r m x m') :
    HInv m₀ E m' ∧ HCE E ⟨L, a⟩ (hview m₀ E) e x ∧ Wc x < Wc r := by
  obtain ⟨xv, hrv, hx, hm⟩ := hred hE hI hpe hrel hr
  obtain ⟨-, hx₁, hw⟩ := red_PE hpe hrv
  refine ⟨hm.hinv hI, .pure hv hx₁ hx, ?_⟩
  rw [hx.Wc_eq, hrel.Wc_eq, hx₁.wc, hpe.wc]; exact hw

/-- **The step of a partly evaluated heap condition at its root**: in a
real memory of the run, to a partly evaluated heap condition of less
work. -/
theorem HCE.red (hE : HCells m₀ E) (hI : HInv m₀ E m) {e : Ast.Expr} {r : RExpr}
    (h : HCE E ⟨L, a⟩ (hview m₀ E) e r) {x : RExpr} {m' : Mem} (hr : Red ⟨L, a⟩ r m x m') :
    HInv m₀ E m' ∧ HCE E ⟨L, a⟩ (hview m₀ E) e x ∧ Wc x < Wc r := by
  cases h with
  | pure hv hpe hrel => exact HCE.red_pure hE hI hv hpe hrel hr
  | src hc hs =>
    obtain ⟨v, hv⟩ := isSome_iff.mp hs
    cases hc with
    | frag hf hl =>
      have hv : (pureVal ⟨L, a⟩ (hview m₀ E) e).isSome := by rw [← hleaf_condVal hl]; exact hs
      exact HCE.red_pure hE hI hv (.src (.inl hv)) (.src hf) hr
    | logNot hca =>
      obtain ⟨x, hx, -⟩ := condVal_logNot_inv hv
      cases hr with
      | unfold hk =>
        simp only [kidsOf, Option.some.injEq] at hk; subst hk
        exact ⟨hI, .logNot hs (HCE.src_op hca hx), by simp [Wc, Wcl, cw]⟩
      | _ => simp_all [vmKids]
    | logAnd hca hcb =>
      obtain ⟨x, hx, -⟩ := condVal_logAnd_inv hv
      cases hr with
      | unfold hk =>
        simp only [kidsOf, Option.some.injEq] at hk; subst hk
        exact ⟨hI, .logAnd hcb hs (HCE.src_op hca hx), by simp [Wc, Wcl, cw]⟩
      | _ => simp_all [vmKids]
    | logOr hca hcb =>
      obtain ⟨x, hx, -⟩ := condVal_logOr_inv hv
      cases hr with
      | unfold hk =>
        simp only [kidsOf, Option.some.injEq] at hk; subst hk
        exact ⟨hI, .logOr hcb hs (HCE.src_op hca hx), by simp [Wc, Wcl, cw]⟩
      | _ => simp_all [vmKids]
  | val => cases hr
  | logNot hs hk =>
    obtain ⟨v, hv⟩ := isSome_iff.mp hs
    obtain ⟨x, hx, rfl⟩ := condVal_logNot_inv hv
    cases hr
    case logNot ht =>
      obtain ⟨hf, ht'⟩ := hk.val_truth hx m
      rw [ht'] at ht; cases ht
      refine ⟨hI, .val (by rw [hv]; by_cases h0 : x = 0 <;> simp [h0]) hf, by simp [Wc]⟩
    case pendLift => exact (hk.not_pend' ‹_›).elim
    all_goals simp_all [storeLhs, Ast.Expr.ty]
  | logAnd hb hs hk =>
    obtain ⟨v, hv⟩ := isSome_iff.mp hs
    obtain ⟨x, hx, h0, h1⟩ := condVal_logAnd_inv hv
    cases hr
    case logAndL ht =>
      obtain ⟨hf, ht'⟩ := hk.val_truth hx m
      rw [ht'] at ht; cases ht
      by_cases hx0 : x = 0
      · subst hx0
        exact ⟨hI, .val (by rw [hv, h0 rfl]) (reads_settle hf), by simp [Wc, Wcl]⟩
      · obtain ⟨y, hy, -⟩ := h1 hx0
        simp only [hx0, bne_iff_ne, ne_eq, not_false_eq_true, ↓reduceIte]
        exact ⟨hI, .andR hs hx hx0 (reads_settle hf) (HCE.src_op hb hy), by simp [Wc, Wcl]⟩
    all_goals simp_all [storeLhs, liftThrough, Ast.Expr.ty]
  | logOr hb hs hk =>
    obtain ⟨v, hv⟩ := isSome_iff.mp hs
    obtain ⟨x, hx, h0, h1⟩ := condVal_logOr_inv hv
    cases hr
    case logOrL ht =>
      obtain ⟨hf, ht'⟩ := hk.val_truth hx m
      rw [ht'] at ht; cases ht
      by_cases hx0 : x = 0
      · subst hx0
        obtain ⟨y, hy, -⟩ := h1 rfl
        simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
        exact ⟨hI, .orR hs hx (reads_settle hf) (HCE.src_op hb hy), by simp [Wc, Wcl]⟩
      · simp only [hx0, bne_iff_ne, ne_eq, not_false_eq_true, ↓reduceIte]
        exact ⟨hI, .val (by rw [hv, h0 hx0]) (reads_settle hf), by simp [Wc, Wcl]⟩
    all_goals simp_all [storeLhs, liftThrough, Ast.Expr.ty]
  | andR hs hx hx0 hf hk =>
    obtain ⟨v, hv⟩ := isSome_iff.mp hs
    obtain ⟨x', hx', -, h1⟩ := condVal_logAnd_inv hv
    rw [hx] at hx'; cases hx'
    obtain ⟨y, hy, rfl⟩ := h1 hx0
    cases hr
    case logR ht =>
      obtain ⟨hf', ht'⟩ := hk.val_truth hy m
      rw [ht'] at ht; cases ht
      refine ⟨hI, .val (by rw [hv]; by_cases h0 : y = 0 <;> simp [h0]) (reads_append hf hf'), by simp [Wc]⟩
    case pendLiftSeqd => exact hk.not_pend.elim
    all_goals simp_all
  | orR hs hx hf hk =>
    obtain ⟨v, hv⟩ := isSome_iff.mp hs
    obtain ⟨x', hx', -, h1⟩ := condVal_logOr_inv hv
    rw [hx] at hx'; cases hx'
    obtain ⟨y, hy, rfl⟩ := h1 rfl
    cases hr
    case logR ht =>
      obtain ⟨hf', ht'⟩ := hk.val_truth hy m
      rw [ht'] at ht; cases ht
      refine ⟨hI, .val (by rw [hv]; by_cases h0 : y = 0 <;> simp [h0]) (reads_append hf hf'), by simp [Wc]⟩
    case pendLiftSeqd => exact hk.not_pend.elim
    all_goals simp_all

/-- A step at a position of a partly evaluated heap condition. -/
theorem plug_red_HCE (hE : HCells m₀ E) (hI : HInv m₀ E m) {e : Ast.Expr} {r r₀ x r' : RExpr}
    (h : HCE E ⟨L, a⟩ (hview m₀ E) e r) (hp : Plug r r₀ x r') {m' : Mem} (hr : Red ⟨L, a⟩ r₀ m x m') :
    HInv m₀ E m' ∧ HCE E ⟨L, a⟩ (hview m₀ E) e r' ∧ Wc r' < Wc r := by
  rcases plug_HCE hp h with ⟨rv₀, e₀, h₀, he₀, back⟩ | ⟨e₀, h₀, back⟩
  · obtain ⟨xv, hrv, hx, hm⟩ := hred hE hI he₀ h₀ hr
    obtain ⟨h1, h2⟩ := back xv hx hrv
    exact ⟨hm.hinv hI, h1, plug_Wc hp h2⟩
  · obtain ⟨hI', hx, hw⟩ := h₀.red hE hI hr
    exact ⟨hI', back hx, plug_Wc hp hw⟩

theorem HCE.not_exprConflict {X : Ctx} {V : Mem} {e : Ast.Expr} {r : RExpr} (h : HCE E X V e r) :
    ¬ ExprConflict r := by
  rintro ⟨n, ty, kids, r', e', hp, hc⟩
  have single : ∀ {k : RExpr}, Reads k.touched → kids = [k] → False := by
    intro k hk he; subst he
    obtain ⟨i, j, ki, kj, -, hi, hj, hcf⟩ := hc.of_unseq
    have hr : ∀ k' ∈ [k], Reads k'.touched := by intro k' h; simp at h; subst h; exact hk
    exact conflict_reads (hr _ (List.mem_of_getElem? hi)) (hr _ (List.mem_of_getElem? hj)) hcf
  rcases plug_HCE hp h with ⟨rv₀, e₀, h₀, he₀, -⟩ | ⟨e₀, h₀, -⟩
  · exact he₀.not_exprConflict (h₀.exprConflict ⟨n, ty, kids, _, _, .here (r' := .op n ty kids), hc⟩)
  · cases h₀ with
    | pure _ hpe hrel =>
      exact hpe.not_exprConflict (hrel.exprConflict ⟨n, ty, kids, _, _, .here (r' := .op n ty kids), hc⟩)
    | logNot _ hk => exact single hk.reads rfl
    | logAnd _ _ hk => exact single hk.reads rfl
    | logOr _ _ hk => exact single hk.reads rfl

end

section
variable {L : Linked} {a : Act} {m₀ m : Mem} {E : List HCell}

/-- **A partly evaluated heap condition that is not done has a redex
with a step**, in a real memory of the run. -/
theorem exists_red_HCE (hE : HCells m₀ E) (hI : HInv m₀ E m) {e : Ast.Expr} {r : RExpr}
    (h : HCE E ⟨L, a⟩ (hview m₀ E) e r) (hd : r.done = none) :
    ∃ r₀ x r' m', Plug r r₀ x r' ∧ Red ⟨L, a⟩ r₀ m x m' := by
  induction h with
  | pure _ hp hrel =>
    obtain ⟨r₀, x, r', m', hpl, -, hr⟩ := hrel.exists_red hE hI hp hd
    exact ⟨r₀, x, r', m', hpl, hr⟩
  | @src e hc hs =>
    cases hc with
    | frag hf hl =>
      have hv : (pureVal ⟨L, a⟩ (hview m₀ E) e).isSome := by rw [← hleaf_condVal hl]; exact hs
      obtain ⟨r₀, x, r', m', hpl, -, hr⟩ := RRel.exists_red hE hI (.src hf) (.src (.inl hv)) hd
      exact ⟨r₀, x, r', m', hpl, hr⟩
    | _ => exact ⟨_, _, _, _, .here, .unfold rfl⟩
  | val => simp [RExpr.done] at hd
  | @logNot a' ty cat loc ka hv hk ih =>
    cases hdk : ka.done with
    | none =>
      obtain ⟨r₀, x, r', m', hpl, hr⟩ := ih hdk
      exact ⟨r₀, x, _, _, .kid (i := 0) rfl hpl, hr⟩
    | some fp =>
      obtain ⟨r', m', hr⟩ := progress_HCE hE (hI.hfwd hE) (.logNot hv hk)
        ⟨by intro k hk; simp at hk; subst hk; simp [hdk], by simp [NodeInSlice]⟩
      exact ⟨_, _, _, _, .here, hr⟩
  | @logAnd a' b ty cat loc ka hb hv hk ih =>
    cases hdk : ka.done with
    | none =>
      obtain ⟨r₀, x, r', m', hpl, hr⟩ := ih hdk
      exact ⟨r₀, x, _, _, .kid (i := 0) rfl hpl, hr⟩
    | some fp =>
      obtain ⟨r', m', hr⟩ := progress_HCE hE (hI.hfwd hE) (.logAnd hb hv hk)
        ⟨by intro k hk; simp at hk; subst hk; simp [hdk], by simp [NodeInSlice]⟩
      exact ⟨_, _, _, _, .here, hr⟩
  | @logOr a' b ty cat loc ka hb hv hk ih =>
    cases hdk : ka.done with
    | none =>
      obtain ⟨r₀, x, r', m', hpl, hr⟩ := ih hdk
      exact ⟨r₀, x, _, _, .kid (i := 0) rfl hpl, hr⟩
    | some fp =>
      obtain ⟨r', m', hr⟩ := progress_HCE hE (hI.hfwd hE) (.logOr hb hv hk)
        ⟨by intro k hk; simp at hk; subst hk; simp [hdk], by simp [NodeInSlice]⟩
      exact ⟨_, _, _, _, .here, hr⟩
  | andR hv hx hx0 hf hk ih =>
    cases hdk : RExpr.done _ with
    | none =>
      obtain ⟨r₀, x, r', m', hpl, hr⟩ := ih hdk
      exact ⟨r₀, x, _, _, .seqd hpl, hr⟩
    | some fp =>
      obtain ⟨r', m', hr⟩ := progress_HCE hE (hI.hfwd hE) (.andR hv hx hx0 hf hk) (by simp [RedInSlice, hdk])
      exact ⟨_, _, _, _, .here, hr⟩
  | orR hv hx hf hk ih =>
    cases hdk : RExpr.done _ with
    | none =>
      obtain ⟨r₀, x, r', m', hpl, hr⟩ := ih hdk
      exact ⟨r₀, x, _, _, .seqd hpl, hr⟩
    | some fp =>
      obtain ⟨r', m', hr⟩ := progress_HCE hE (hI.hfwd hE) (.orR hv hx hf hk) (by simp [RedInSlice, hdk])
      exact ⟨_, _, _, _, .here, hr⟩

variable {E' : EnvSpec} {log : List Event}

/-- **The steps of the real run of a heap condition**: silent, to a
partly evaluated heap condition of less work, in a real memory of the
run. -/
theorem hstepC (hE : HCells m₀ E) (hI : HInv m₀ E m) {e : Ast.Expr} {r : RExpr}
    (h : HCE E ⟨L, a⟩ (hview m₀ E) e r) (hd : r.done = none)
    {c : ExprCont} {k : Cont} {stk : List Frame} (hc : NotAsm c) {l : Option Event} {s : State}
    (hs : Step L E' log (.expr r c k a stk m) l s) :
    l = none ∧ ∃ r' m', s = .expr r' c k a stk m' ∧ HInv m₀ E m' ∧ HCE E ⟨L, a⟩ (hview m₀ E) e r' ∧ Wc r' < Wc r := by
  obtain ⟨rfl, r₀, x, r', m', hp, hr, rfl⟩ :=
    step_inert (fun _ _ _ hp => h.inert_at hE hI hp)
      (fun _ _ _ hp => by obtain ⟨_, hp'⟩ := plugRet_plug hp; exact h.inert_at hE hI hp')
      h.not_exprConflict hd hc hs
  obtain ⟨hI', hx, hw⟩ := plug_red_HCE hE hI h hp hr
  exact ⟨rfl, r', m', rfl, hI', hx, hw⟩

/-- **The real run of a heap condition has a step.** -/
theorem hstepC_exists (hE : HCells m₀ E) (hI : HInv m₀ E m) {e : Ast.Expr} {r : RExpr}
    (h : HCE E ⟨L, a⟩ (hview m₀ E) e r) (hd : r.done = none) {c : ExprCont} {k : Cont} {stk : List Frame} :
    ∃ s, Step L E' log (.expr r c k a stk m) none s := by
  obtain ⟨r₀, x, r', m', hp, hr⟩ := exists_red_HCE hE hI h hd
  refine ⟨.expr r' c k a stk m', .exprStep (e' := r') h.not_exprConflict ?_ hr⟩
  unfold PlugRed; simp only [(h.inert_at hE hI hp).notBuiltin, Bool.false_eq_true, ↓reduceIte]; exact hp

end

/-! ### The Reach rules -/

section
variable {L : Linked} {E' : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop} {log : List Event}

/-- **A heap condition through heap pointers**, with the real memory it
ends in: it runs to the value `condVal` gives it in the view, silently,
in a real memory of the run (`HInv`). -/
theorem reach_heap_condI (hIK : IKeep I K) {e : Ast.Expr} {c : ExprCont} {k : Cont} {a : Act} {stk : List Frame}
    {M : Mem} (hc : NotAsm c) {E : List HCell} (hE : HCells M E) (hf : HCond e) {x : Int}
    (hv : condVal ⟨L, a⟩ (hview M E) e = some x) (hI : I (.expr (.src e) c k a stk M, log))
    (hk : ∀ M' fp, HInv M E M' → Reads fp → I (.expr (.val (.int x) fp) c k a stk M', log) →
      Reach (openLTS L E') I W Q (.expr (.val (.int x) fp) c k a stk M', log)) :
    Reach (openLTS L E') I W Q (.expr (.src e) c k a stk M, log) := by
  refine reach_exprInv hIK (s₀ := .expr (.src e) c k a stk M) rfl
    (fun r m' => HInv M E m' ∧ HCE E ⟨L, a⟩ (hview M E) e r) Wc
    ?_ ?_ ?_ hI ?_ _ M ⟨.refl M E, .src hf (by simp [hv])⟩
  · rintro r m' ⟨hI', -⟩; exact Kept.of_blocks hI'.blocks (Nat.le_of_eq hI'.next.symm)
  · rintro r m' ⟨hI', h⟩ hd; exact hstepC_exists hE hI' h hd
  · rintro r m' ⟨hI', h⟩ hd l s hs
    obtain ⟨hl, r', m'', rfl, hI'', h', hw⟩ := hstepC hE hI' h hd hc hs
    exact ⟨hl, r', m'', rfl, ⟨hI'', h'⟩, hw⟩
  · rintro r m' ⟨hI', h⟩ hd hI''
    obtain ⟨v, fp, hv', hfp, rfl⟩ := h.done_val hd
    rw [hv] at hv'; cases hv'
    exact hk m' fp hI' hfp hI''

/-- **A heap condition's test** (as `reach_heap_test`): from a state
whose only successor evaluates `e`, to the value's only successor
`s' M'`, in a real memory of the run. -/
theorem reach_heap_testC (hIK : IKeep I K) {e : Ast.Expr} {cn : ExprCont} {k : Cont} {a : Act} {stk : List Frame}
    {M : Mem} {s : State} {s' : Mem → State} {x : Int} (hc : NotAsm cn) {E : List HCell} (hE : HCells M E)
    (hf : HCond e) (hv : condVal ⟨L, a⟩ (hview M E) e = some x)
    (h₀ : Only L E' log s (.expr (.src e) cn k a stk M)) (hs : memOf s = some M)
    (hV : ∀ fp M', Only L E' log (.expr (.val (.int x) fp) cn k a stk M') (s' M'))
    (h₁ : ∀ M', memOf (s' M') = some M') (hI : I (s, log))
    (hk : ∀ M', HInv M E M' → I (s' M', log) → Reach (openLTS L E') I W Q (s' M', log)) :
    Reach (openLTS L E') I W Q (s, log) := by
  refine Only.reachSame hIK h₀ hs rfl hI fun hI₀ => reach_heap_condI hIK hc hE hf hv hI₀ ?_
  intro M' fp hI' _ hI₁
  exact Only.reachSame hIK (hV fp M') rfl (h₁ M') hI₁ (hk M' hI')

end

/-! ### Statement rules -/

section
variable {L : Linked} {heap : Bool} {E' : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop}
  {log : List Event} {m₀ : Mem} {A : Act} {S : List Scope} {M : Mem} {k : Cont} {stk : List Frame}

/-- **`if (c) t else f`** with `c` a heap condition (`HCond`) reading
through the heap pointer cells `E` (targetcell's
`hint >= 0 && ptn[hint] > level && ...`): `reach_vcg_iteTo` with `&&`,
`||` and `!`. -/
theorem reach_vcg_iteToC (hIK : IKeep I K) (hF : FrB heap L m₀ A S M) {cnd : Ast.Expr} {t f : Stmt} {E : List HCell}
    (hE : HCells M E) (hf : HCond cnd) {x : Int} (hv : condVal ⟨L, A⟩ (hview M E) cnd = some x)
    (hI : I (.stmt (.ite cnd t f) k A stk M, log))
    (h : ∀ m₀' M', FrB heap L m₀' A S M' → HeapFrame m₀ m₀' [] → m₀'.next = m₀.next → HeapFrame M M' [] →
      M'.blocks = M.blocks → (∃ f, M' = { M with ambChoice := f } ∧ m₀' = { m₀ with ambChoice := f } ∧
        ∀ i v, m₀.ambChoice i = some v → f i = some v) → ChoicesFromL M M' E → HCells M' E →
      I (.stmt (if x ≠ 0 then t else f) k A stk M', log) →
      Reach (openLTS L E') I W Q (.stmt (if x ≠ 0 then t else f) k A stk M', log)) :
    Reach (openLTS L E') I W Q (.stmt (.ite cnd t f) k A stk M, log) := by
  refine reach_heap_testC hIK (s' := fun M' => .stmt (if x ≠ 0 then t else f) k A stk M') notAsm_ite hE hf hv
    ⟨.iteS, by intro l s hs; cases hs <;> simp_all⟩ rfl (fun _ _ => only_iteV) (fun _ => rfl) hI ?_
  intro M' hI' hI''
  obtain ⟨m₀', hF', hm, hn, hq⟩ := hF.heapInv hI'
  have hq := hF.heapInv_raw hI' hq
  exact h m₀' M' hF' hm hn hI'.frame hI'.blocks hq hI'.choices (hI'.cells hE) hI''

/-- **A `while` loop's test** with a heap condition (`reach_vcg_whileTo`
with `&&`, `||` and `!`). -/
theorem reach_vcg_whileToC (hIK : IKeep I K) (hF : FrB heap L m₀ A S M) {cnd : Ast.Expr} {body : Stmt} {E : List HCell}
    (hE : HCells M E) (hf : HCond cnd) {x : Int} (hv : condVal ⟨L, A⟩ (hview M E) cnd = some x)
    (hI : I (.stmt (.while cnd body) k A stk M, log))
    (ht : ∀ m₀' M', FrB heap L m₀' A S M' → HeapFrame m₀ m₀' [] → m₀'.next = m₀.next → HeapFrame M M' [] →
      M'.blocks = M.blocks → (∃ f, M' = { M with ambChoice := f } ∧ m₀' = { m₀ with ambChoice := f } ∧
        ∀ i v, m₀.ambChoice i = some v → f i = some v) → ChoicesFromL M M' E → HCells M' E → x ≠ 0 →
      I (.stmt body (.loopWhile cnd body k) A stk M', log) →
      Reach (openLTS L E') I W Q (.stmt body (.loopWhile cnd body k) A stk M', log))
    (hf' : ∀ m₀' M', FrB heap L m₀' A S M' → HeapFrame m₀ m₀' [] → m₀'.next = m₀.next → HeapFrame M M' [] →
      M'.blocks = M.blocks → (∃ f, M' = { M with ambChoice := f } ∧ m₀' = { m₀ with ambChoice := f } ∧
        ∀ i v, m₀.ambChoice i = some v → f i = some v) → ChoicesFromL M M' E → HCells M' E → x = 0 →
      I (.stmt .null k A stk M', log) → Reach (openLTS L E') I W Q (.stmt .null k A stk M', log)) :
    Reach (openLTS L E') I W Q (.stmt (.while cnd body) k A stk M, log) := by
  refine reach_heap_testC hIK
    (s' := fun M' => if x ≠ 0 then .stmt body (.loopWhile cnd body k) A stk M' else .stmt .null k A stk M')
    notAsm_whileCond hE hf hv only_whileS rfl (fun _ _ => only_whileV) (fun _ => by split <;> rfl) hI ?_
  intro M' hI' hI''
  obtain ⟨m₀', hF', hm, hn, hq⟩ := hF.heapInv hI'
  have hq := hF.heapInv_raw hI' hq
  by_cases hx : x = 0
  · simp only [hx, ne_eq, not_true_eq_false, ↓reduceIte] at hI'' ⊢
    exact hf' m₀' M' hF' hm hn hI'.frame hI'.blocks hq hI'.choices (hI'.cells hE) hx hI''
  · simp only [hx, ne_eq, not_false_eq_true, ↓reduceIte] at hI'' ⊢
    exact ht m₀' M' hF' hm hn hI'.frame hI'.blocks hq hI'.choices (hI'.cells hE) hx hI''

/-- **A `for` loop's test** with a heap condition (targetcell's
`i < n && ptn[i] <= level`): `reach_vcg_forTo` with `&&`, `||` and `!`. -/
theorem reach_vcg_forToC (hIK : IKeep I K) (hF : FrB heap L m₀ A S M) {cnd : Ast.Expr} {st : Option Ast.Expr}
    {body : Stmt} {i : ForInit} {E : List HCell}
    (hE : HCells M E) (hf : HCond cnd) {x : Int} (hv : condVal ⟨L, A⟩ (hview M E) cnd = some x)
    (hI : I (.stmt (.for (some cnd) st body i) k A stk M, log))
    (ht : ∀ m₀' M', FrB heap L m₀' A S M' → HeapFrame m₀ m₀' [] → m₀'.next = m₀.next → HeapFrame M M' [] →
      M'.blocks = M.blocks → (∃ f, M' = { M with ambChoice := f } ∧ m₀' = { m₀ with ambChoice := f } ∧
        ∀ i v, m₀.ambChoice i = some v → f i = some v) → ChoicesFromL M M' E → HCells M' E → x ≠ 0 →
      I (.stmt body (.loopFor (some cnd) st body i k) A stk M', log) →
      Reach (openLTS L E') I W Q (.stmt body (.loopFor (some cnd) st body i k) A stk M', log))
    (hf' : ∀ m₀' M', FrB heap L m₀' A S M' → HeapFrame m₀ m₀' [] → m₀'.next = m₀.next → HeapFrame M M' [] →
      M'.blocks = M.blocks → (∃ f, M' = { M with ambChoice := f } ∧ m₀' = { m₀ with ambChoice := f } ∧
        ∀ i v, m₀.ambChoice i = some v → f i = some v) → ChoicesFromL M M' E → HCells M' E → x = 0 →
      I (.stmt .null k A stk M', log) → Reach (openLTS L E') I W Q (.stmt .null k A stk M', log)) :
    Reach (openLTS L E') I W Q (.stmt (.for (some cnd) st body i) k A stk M, log) := by
  refine reach_heap_testC hIK
    (s' := fun M' => if x ≠ 0 then .stmt body (.loopFor (some cnd) st body i k) A stk M' else .stmt .null k A stk M')
    notAsm_forCond hE hf hv only_forS rfl (fun _ _ => only_forV) (fun _ => by split <;> rfl) hI ?_
  intro M' hI' hI''
  obtain ⟨m₀', hF', hm, hn, hq⟩ := hF.heapInv hI'
  have hq := hF.heapInv_raw hI' hq
  by_cases hx : x = 0
  · simp only [hx, ne_eq, not_true_eq_false, ↓reduceIte] at hI'' ⊢
    exact hf' m₀' M' hF' hm hn hI'.frame hI'.blocks hq hI'.choices (hI'.cells hE) hx hI''
  · simp only [hx, ne_eq, not_false_eq_true, ↓reduceIte] at hI'' ⊢
    exact ht m₀' M' hF' hm hn hI'.frame hI'.blocks hq hI'.choices (hI'.cells hE) hx hI''

/-- **The test at the end of a `do` body** with the condition reading
through the heap pointer cells `E` (bestcell's
`do { .. } while (ptn[i] > level);`): the view twin of `reach_nullDo`,
with `reach_vcg_whileTo`'s frame. The body's first run needs no test
(`reach_doWhile`). -/
theorem reach_vcg_doTo (hIK : IKeep I K) (hF : FrB heap L m₀ A S M) {cnd : Ast.Expr} {body : Stmt} {E : List HCell}
    (hE : HCells M E) (hf : HFrag cnd) {x : Int} (hv : pureVal ⟨L, A⟩ (hview M E) cnd = some x)
    (hI : I (.stmt .null (.loopDo body cnd k) A stk M, log))
    (ht : ∀ m₀' M', FrB heap L m₀' A S M' → HeapFrame m₀ m₀' [] → m₀'.next = m₀.next → HeapFrame M M' [] →
      M'.blocks = M.blocks → (∃ f, M' = { M with ambChoice := f } ∧ m₀' = { m₀ with ambChoice := f } ∧
        ∀ i v, m₀.ambChoice i = some v → f i = some v) → ChoicesFromL M M' E → HCells M' E → x ≠ 0 →
      I (.stmt (.doWhile body cnd) k A stk M', log) →
      Reach (openLTS L E') I W Q (.stmt (.doWhile body cnd) k A stk M', log))
    (hf' : ∀ m₀' M', FrB heap L m₀' A S M' → HeapFrame m₀ m₀' [] → m₀'.next = m₀.next → HeapFrame M M' [] →
      M'.blocks = M.blocks → (∃ f, M' = { M with ambChoice := f } ∧ m₀' = { m₀ with ambChoice := f } ∧
        ∀ i v, m₀.ambChoice i = some v → f i = some v) → ChoicesFromL M M' E → HCells M' E → x = 0 →
      I (.stmt .null k A stk M', log) → Reach (openLTS L E') I W Q (.stmt .null k A stk M', log)) :
    Reach (openLTS L E') I W Q (.stmt .null (.loopDo body cnd k) A stk M, log) := by
  refine reach_heap_test hIK
    (s' := fun M' => if x ≠ 0 then .stmt (.doWhile body cnd) k A stk M' else .stmt .null k A stk M')
    notAsm_doCond hE hf hv only_nullDo rfl (fun _ _ => only_doV) (fun _ => by split <;> rfl) hI ?_
  intro M' hI' hI''
  obtain ⟨m₀', hF', hm, hn, hq⟩ := hF.heapInv hI'
  have hq := hF.heapInv_raw hI' hq
  by_cases hx : x = 0
  · simp only [hx, ne_eq, not_true_eq_false, ↓reduceIte] at hI'' ⊢
    exact hf' m₀' M' hF' hm hn hI'.frame hI'.blocks hq hI'.choices (hI'.cells hE) hx hI''
  · simp only [hx, ne_eq, not_false_eq_true, ↓reduceIte] at hI'' ⊢
    exact ht m₀' M' hF' hm hn hI'.frame hI'.blocks hq hI'.choices (hI'.cells hE) hx hI''

/-- **The test at the end of a `do` body** with a heap condition
(`reach_vcg_doTo` with `&&`, `||` and `!`). -/
theorem reach_vcg_doToC (hIK : IKeep I K) (hF : FrB heap L m₀ A S M) {cnd : Ast.Expr} {body : Stmt} {E : List HCell}
    (hE : HCells M E) (hf : HCond cnd) {x : Int} (hv : condVal ⟨L, A⟩ (hview M E) cnd = some x)
    (hI : I (.stmt .null (.loopDo body cnd k) A stk M, log))
    (ht : ∀ m₀' M', FrB heap L m₀' A S M' → HeapFrame m₀ m₀' [] → m₀'.next = m₀.next → HeapFrame M M' [] →
      M'.blocks = M.blocks → (∃ f, M' = { M with ambChoice := f } ∧ m₀' = { m₀ with ambChoice := f } ∧
        ∀ i v, m₀.ambChoice i = some v → f i = some v) → ChoicesFromL M M' E → HCells M' E → x ≠ 0 →
      I (.stmt (.doWhile body cnd) k A stk M', log) →
      Reach (openLTS L E') I W Q (.stmt (.doWhile body cnd) k A stk M', log))
    (hf' : ∀ m₀' M', FrB heap L m₀' A S M' → HeapFrame m₀ m₀' [] → m₀'.next = m₀.next → HeapFrame M M' [] →
      M'.blocks = M.blocks → (∃ f, M' = { M with ambChoice := f } ∧ m₀' = { m₀ with ambChoice := f } ∧
        ∀ i v, m₀.ambChoice i = some v → f i = some v) → ChoicesFromL M M' E → HCells M' E → x = 0 →
      I (.stmt .null k A stk M', log) → Reach (openLTS L E') I W Q (.stmt .null k A stk M', log)) :
    Reach (openLTS L E') I W Q (.stmt .null (.loopDo body cnd k) A stk M, log) := by
  refine reach_heap_testC hIK
    (s' := fun M' => if x ≠ 0 then .stmt (.doWhile body cnd) k A stk M' else .stmt .null k A stk M')
    notAsm_doCond hE hf hv only_nullDo rfl (fun _ _ => only_doV) (fun _ => by split <;> rfl) hI ?_
  intro M' hI' hI''
  obtain ⟨m₀', hF', hm, hn, hq⟩ := hF.heapInv hI'
  have hq := hF.heapInv_raw hI' hq
  by_cases hx : x = 0
  · simp only [hx, ne_eq, not_true_eq_false, ↓reduceIte] at hI'' ⊢
    exact hf' m₀' M' hF' hm hn hI'.frame hI'.blocks hq hI'.choices (hI'.cells hE) hx hI''
  · simp only [hx, ne_eq, not_false_eq_true, ↓reduceIte] at hI'' ⊢
    exact ht m₀' M' hF' hm hn hI'.frame hI'.blocks hq hI'.choices (hI'.cells hE) hx hI''

end

end VerifiedCC.Logic.VCG
