/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.ExprStep
import VerifiedCC.Proof.Lower.SimVoid
import VerifiedCC.Proof.Lower.BitOps

/-!
# Step lemmas: a node's own instruction, continued

The nodes whose instruction may change the memory (a load commits the
read, a pointer comparison records its outcome, a conversion between
pointers and integers exposes or bumps, a store writes): C catches up on
the operands, with its memory unchanged, then takes the node's redex,
from the memory before the instruction to the one after it (`CUm`). The
lowered step supplies the facts that C's rule needs (the C rule is
constructed, not inverted, so that a nondeterministic rule, as
`Red.ptrEq`, takes the lowered outcome); a premise of the C rule the
lowered step does not give (no conflict between the operands' accesses,
no clash of a store with an unsettled write) is decided, and its failure
makes the redex undefined.

Here: loads (`step_load`), `-`/`~` (`step_unary`), integer comparisons
(`step_cmpInt`), pointer comparisons (`step_ptrEq`, `step_ptrRel`),
integer to pointer (`step_intToPtr`) and assignment (`step_assign`).

Owner: lane A (`Lower.correct`).
-/

namespace VerifiedCC.Proof.Lower

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.IR VerifiedCC.Compile VerifiedCC.Compile.Lower
open VerifiedCC.Proof.CStep VerifiedCC.Frontend

section
variable {L : C.Linked} {a : C.Act} {G : Cfg.Ctx} {ρ ρ' : Cfg.Temps} {m m' : C.Mem}

/-- C evaluates `k` from memory `m` to a value of the lowered result `r`
in memory `m'`, or goes wrong on the way. -/
def CUm (L : C.Linked) (a : C.Act) (G : Cfg.Ctx) (ρ : Cfg.Temps) (k : C.RExpr) (m m' : C.Mem) (r : Option AExpr) :
    Prop :=
  (∃ v fp, RStarB L a k m (.val v fp) m' ∧ ValR G ρ v r) ∨ Wrongs L a k m

theorem CUm.of_cu {k : C.RExpr} {r : Option AExpr} : CU L a G ρ k m r → CUm L a G ρ k m m r
  | .inl ⟨v, fp, hs, hv⟩ => .inl ⟨v, fp, hs.toB, hv⟩
  | .inr hw => .inr hw

/-- A redex step to a value of the result. -/
theorem CUm.red {x : C.RExpr} {v : C.Val} {fp : C.Footprint} {r : Option AExpr}
    (hs : C.Red ⟨L, a⟩ x m (.val v fp) m') (hv : ValR G ρ v r) : CUm L a G ρ x m m' r :=
  .inl ⟨v, fp, RStarB.red hs, hv⟩

theorem CUm.wrong {x : C.RExpr} {r : Option AExpr} (hs : C.RedInSlice L.target (L.enums a.unit) x)
    (hn : ¬ ∃ r' m'', C.Red ⟨L, a⟩ x m r' m'') : CUm L a G ρ x m m' r :=
  .inr (Wrongs.of_nored hs hn)

theorem CUm.pre {k k₁ : C.RExpr} {r : Option AExpr} (h : RStar L a k m k₁ m) :
    CUm L a G ρ k₁ m m' r → CUm L a G ρ k m m' r
  | .inl ⟨v, fp, hs, hv⟩ => .inl ⟨v, fp, hs.pre h, hv⟩
  | .inr hw => .inr (hw.pre h)

/-- A node with one operand, once the operand is a value. -/
theorem CUm.op1 {n ty k r₁ r} (hk : CU L a G ρ k m r₁)
    (h : ∀ v fp, ValR G ρ v r₁ → CUm L a G ρ (.op n ty [.val v fp]) m m' r) : CUm L a G ρ (.op n ty [k]) m m' r := by
  rcases hk with ⟨v, fp, hs, hv⟩ | hw
  · exact CUm.pre (hs.ctx (isCtx_one n ty)) (h v fp hv)
  · exact .inr (hw.ctx (isCtx_one n ty))

/-- A node with one designator operand, once it is a location. -/
theorem CUm.op1L {n ty k p r} (hk : CUL L a G ρ k m p)
    (h : ∀ q fp, p.eval G ρ = some (.ptr q) → CUm L a G ρ (.op n ty [.loc q fp]) m m' r) :
    CUm L a G ρ (.op n ty [k]) m m' r := by
  rcases hk with ⟨q, fp, hs, hq⟩ | hw
  · exact CUm.pre (hs.ctx (isCtx_one n ty)) (h q fp hq)
  · exact .inr (hw.ctx (isCtx_one n ty))

/-- Two operands, once both are values. -/
theorem CUm.op2 {n ty ka kb ra rb r} (ha : CU L a G ρ ka m ra) (hb : CU L a G ρ kb m rb)
    (h : ∀ x fx y fy, ValR G ρ x ra → ValR G ρ y rb → CUm L a G ρ (.op n ty [.val x fx, .val y fy]) m m' r) :
    CUm L a G ρ (.op n ty [ka, kb]) m m' r := by
  rcases ha with ⟨x, fx, hsa, hx⟩ | hw
  · rcases hb with ⟨y, fy, hsb, hy⟩ | hw
    · exact CUm.pre ((hsa.ctx (isCtx_two_left n ty kb)).trans (hsb.ctx (isCtx_two_right n ty _))) (h x fx y fy hx hy)
    · exact .inr (Wrongs.pre (hsa.ctx (isCtx_two_left n ty kb)) (hw.ctx (isCtx_two_right n ty _)))
  · exact .inr (hw.ctx (isCtx_two_left n ty kb))

/-- A designator and a value. -/
theorem CUm.op2L {n ty ka kb pa rb r} (ha : CUL L a G ρ ka m pa) (hb : CU L a G ρ kb m rb)
    (h : ∀ q fx y fy, pa.eval G ρ = some (.ptr q) → ValR G ρ y rb →
      CUm L a G ρ (.op n ty [.loc q fx, .val y fy]) m m' r) :
    CUm L a G ρ (.op n ty [ka, kb]) m m' r := by
  rcases ha with ⟨q, fx, hsa, hq⟩ | hw
  · rcases hb with ⟨y, fy, hsb, hy⟩ | hw
    · exact CUm.pre ((hsa.ctx (isCtx_two_left n ty kb)).trans (hsb.ctx (isCtx_two_right n ty _))) (h q fx y fy hq hy)
    · exact .inr (Wrongs.pre (hsa.ctx (isCtx_two_left n ty kb)) (hw.ctx (isCtx_two_right n ty _)))
  · exact .inr (hw.ctx (isCtx_two_left n ty kb))

theorem CUL.agree {k : C.RExpr} {p : Expr .ptr} {hi : Nat} (h : CUL L a G ρ k m p) (hr : ReadsBelow hi p)
    (ha : AgreeBelow hi ρ ρ') : CUL L a G ρ' k m p := by
  rcases h with ⟨q, fp, hs, hq⟩ | hw
  · exact .inl ⟨q, fp, hs, by rw [← eval_agree ha _ hr]; exact hq⟩
  · exact .inr hw

theorem valR_set {t : Sty} {x : Nat} {v : C.Val} (ht : TyOK t v) :
    ValR G (ρ.set ⟨t, ⟨x⟩⟩ v) v (some ⟨t, .temp ⟨x⟩⟩) := ⟨eval_temp_set, ht⟩

/-! ### Loads -/

/-- A load whose read clashes with an unsettled write in its
designator's footprint has no step (C17 6.5p2, `Red.load`): undefined.
`hl` is any load of the designator, which locates the object. -/
theorem CUm.loadClash {cf fe : Bool} {rp} {e : Ast.Expr} {ty : QualType} {q : C.Ptr} {fp : C.Footprint}
    {c c' : C.Chunk} {al al' : Nat} {b : C.BlockId} {off : Nat} {m₁ : C.Mem} {v : C.Val} {r : Option AExpr}
    (hv : e.ty.quals.volatile = false) (hacc : C.accessOf L.target (L.enums a.unit) e.ty = some (c, al))
    (hl : m.Load c' al' q b off m₁ v) (hc : C.WriteClash fp ⟨false, b, off, c.size, false, false, C.MemberRepr m b off e, C.touchKindAt m b off c e⟩) :
    CUm L a G ρ (.op (.conv .lvalue e cf fe rp) ty [.loc q fp]) m m' r := by
  refine CUm.wrong ⟨fun k hk => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hk; subst hk; rfl,
    hv, by rw [hacc]; rfl⟩ ?_
  refine Red.noStep_of_imm (by simp [C.RExpr.done]) (by simp) (fun r' m'' hr hnp => ?_)
  cases hr with
  | defer => exact hnp _ _ rfl
  | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
  | load _ hacc' hl' hwc' =>
    rw [hacc] at hacc'; cases hacc'
    obtain ⟨_, _, hl'⟩ := hl'.toLoad
    cases hl with
    | mk hres _ _ => cases hl' with
      | mk hres' _ _ => obtain ⟨rfl, rfl⟩ := resolve_det hres hres'; exact hwc' hc
  | loadNullptr _ ht => simp [C.accessOf, C.chunkOf, ht] at hacc
  | loadAgg _ _ hcomp => simp [C.accessOf, C.chunkOf, hcomp] at hacc

/-- **A load**: the lowered `load` of the address is C's lvalue
conversion. -/
theorem step_load {cf fe : Bool} {rp} {e : Ast.Expr} {ty : QualType} {k : C.RExpr} {t : Sty} {n₁ al : Nat} {pa : Expr .ptr}
    (hv : e.ty.quals.volatile = false) (hacc : C.accessOf L.target (L.enums a.unit) e.ty = some (Cfg.chunkOf t, al))
    (hk : CUL L a G ρ k m pa) (hr : ReadsBelow n₁ pa)
    (h : InstrStep G ρ (.load (⟨n₁⟩ : Temp t) pa al (readKind L.target (L.enums a.unit) e.ty)) m ρ' m') :
    CUm L a G ρ' (.op (.conv .lvalue e cf fe rp) ty [k]) m m' (some ⟨t, .temp ⟨n₁⟩⟩) := by
  cases h with
  | @load _ _ _ _ _ _ q b off _ v hp hl =>
    replace hl := loadAt_readKind hacc hl
    have hag : AgreeBelow n₁ ρ (ρ.set ⟨t, ⟨n₁⟩⟩ v) := agree_set (Nat.le_refl _) _
    refine CUm.op1L (CUL.agree hk hr hag) fun q' fp hq => ?_
    rw [← eval_agree hag _ hr, hp] at hq; cases hq
    by_cases hc : C.WriteClash fp ⟨false, b, off, (Cfg.chunkOf t).size, false, false, C.MemberRepr m b off e, C.touchKindAt m b off (Cfg.chunkOf t) e⟩
    · obtain ⟨_, _, hl'⟩ := hl.toLoad
      exact CUm.loadClash hv hacc hl' hc
    · exact CUm.red (.load hv hacc hl hc) (valR_set (loadV_tyOK hl))

/-- **An `entry` load** (`C.EntryRead`, the read `C.volEntry` makes of a
volatile parameter's bound value): the lowered `load` of kind `entry`
reads as C's lvalue conversion does, `Mem.LoadV` at the access's chunk
(`IR.LoadAt`), with no event. -/
theorem step_loadEntry {cf fe : Bool} {rp} {e : Ast.Expr} {ty : QualType} {k : C.RExpr} {t : Sty} {n₁ al : Nat} {pa : Expr .ptr}
    (hv : e.ty.quals.volatile = false) (hacc : C.accessOf L.target (L.enums a.unit) e.ty = some (Cfg.chunkOf t, al))
    (hk : CUL L a G ρ k m pa) (hr : ReadsBelow n₁ pa)
    (h : InstrStep G ρ (.load (⟨n₁⟩ : Temp t) pa al .entry) m ρ' m') :
    CUm L a G ρ' (.op (.conv .lvalue e cf fe rp) ty [k]) m m' (some ⟨t, .temp ⟨n₁⟩⟩) := by
  cases h with
  | @load _ _ _ _ _ _ q b off _ v hp hl =>
    have hl : m.LoadV (Cfg.chunkOf t) al q b off m' v := hl
    have hag : AgreeBelow n₁ ρ (ρ.set ⟨t, ⟨n₁⟩⟩ v) := agree_set (Nat.le_refl _) _
    refine CUm.op1L (CUL.agree hk hr hag) fun q' fp hq => ?_
    rw [← eval_agree hag _ hr, hp] at hq; cases hq
    by_cases hc : C.WriteClash fp ⟨false, b, off, (Cfg.chunkOf t).size, false, false, C.MemberRepr m b off e, C.touchKindAt m b off (Cfg.chunkOf t) e⟩
    · obtain ⟨_, _, hl'⟩ := hl.toLoad
      exact CUm.loadClash hv hacc hl' hc
    · exact CUm.red (.load hv hacc hl hc) (valR_set (loadV_tyOK hl))

/-- A value read at the `fnPtr` chunk is a pointer or not an integer
(`Decode.fnWhole`, `fnInts`, `fnIndet`). -/
theorem load_fn_tyOK {m m' : C.Mem} {al : Nat} {q : C.Ptr} {b off : Nat} {v : C.Val}
    (h : m.Load .fnPtr al q b off m' v) : TyOK .ptr v := by
  intro z hz
  cases h with
  | mk _ _ hd =>
    cases hd with
    | fnWhole => cases hz
    | fnInts => cases hz
    | fnIndet => cases hz
    | indet _ h₂ => exact absurd rfl h₂

/-- And so is one a `LoadV` reads there, a pick's included (#839). -/
theorem loadV_fn_tyOK {m m' : C.Mem} {al : Nat} {q : C.Ptr} {b off : Nat} {v : C.Val}
    (h : m.LoadV .fnPtr al q b off m' v) : TyOK .ptr v := by
  rcases C.Mem.loadV_cases h with ⟨h, -⟩ | ⟨s, _, _, x, hc, -, -, -, -, -, rfl⟩ | h
  · exact load_fn_tyOK h
  · cases hc
  · obtain ⟨_, _, _, _, -, -, -, -, hl⟩ := h
    exact load_fn_tyOK hl

/-- **A load of a pointer to a function** (fn-ptr F3a): the marked
`load` (`readKind`) reads at `IR.fnChunk`, C's `fnPtr` chunk. -/
theorem step_loadFn {cf fe : Bool} {rp} {e : Ast.Expr} {ty : QualType} {k : C.RExpr} {n₁ al : Nat} {pa : Expr .ptr}
    (hv : e.ty.quals.volatile = false) (hacc : C.accessOf L.target (L.enums a.unit) e.ty = some (.fnPtr, al))
    (hk : CUL L a G ρ k m pa) (hr : ReadsBelow n₁ pa)
    (h : InstrStep G ρ (.load (⟨n₁⟩ : Temp .ptr) pa al (readKind L.target (L.enums a.unit) e.ty)) m ρ' m') :
    CUm L a G ρ' (.op (.conv .lvalue e cf fe rp) ty [k]) m m' (some ⟨.ptr, .temp ⟨n₁⟩⟩) := by
  have hrk : readKind L.target (L.enums a.unit) e.ty = .fnPtr := by unfold readKind; rw [hacc]
  cases h with
  | @load _ _ _ _ _ _ q b off _ v hp hl =>
    rw [hrk] at hl
    have hlv : m.LoadV .fnPtr al q b off _ v := hl
    have hag : AgreeBelow n₁ ρ (ρ.set ⟨.ptr, ⟨n₁⟩⟩ v) := agree_set (Nat.le_refl _) _
    refine CUm.op1L (CUL.agree hk hr hag) fun q' fp hq => ?_
    rw [← eval_agree hag _ hr, hp] at hq; cases hq
    by_cases hc : C.WriteClash fp ⟨false, b, off, C.Chunk.fnPtr.size, false, false, C.MemberRepr m b off e, C.touchKindAt m b off .fnPtr e⟩
    · obtain ⟨_, _, hl'⟩ := hlv.toLoad
      exact CUm.loadClash hv hacc hl' hc
    · exact CUm.red (.load hv hacc hlv hc) (valR_set (loadV_fn_tyOK hlv))

/-! ### `-` and `~` -/

/-- **`-e`, `~e`**: the lowered `set` is C's `Red.unary`. -/
theorem step_unary {op : UnaryArith} {ak : ArithKind} {e : Ast.Expr} {ty : QualType} {k : C.RExpr} {w s}
    {v : Expr (.int w s)} {n₁ : Nat} (hka : KindR ak (.int w s)) (hk : CU L a G ρ k m (some ⟨.int w s, v⟩))
    (hr : ReadsBelow n₁ v)
    (h : InstrStep G ρ (.set (⟨n₁⟩ : Temp (.int w s)) (.un (match op with | .neg => .neg | .bitNot => .not) v)) m ρ' m') :
    m' = m ∧ CUm L a G ρ' (.op (.unary op ak e) ty [k]) m m (some ⟨.int w s, .temp ⟨n₁⟩⟩) := by
  cases h with
  | @set _ _ _ val _ he =>
    refine ⟨rfl, ?_⟩
    have hag : AgreeBelow n₁ ρ (ρ.set ⟨.int w s, ⟨n₁⟩⟩ val) := agree_set (Nat.le_refl _) _
    refine CUm.op1 (hk.agree (.some hr) hag) fun x fp hx => ?_
    have h₁ := hx.1
    rw [← eval_agree hag _ hr] at h₁
    simp only [Expr.eval, h₁] at he
    cases x with
    | int xi =>
      simp only [IR.asInt, Option.map_eq_some_iff] at he
      obtain ⟨z, hz, rfl⟩ := he
      have hop : (match op with | .neg => IntUn.neg | .bitNot => .not).op = op := by cases op <;> rfl
      rw [hop] at hz
      exact CUm.red (.unary (kindR_arith hka) hz) (valR_set (TyOK.int (intFits_intUnary hz)))
    | _ => simp [IR.asInt] at he

/-! ### Byte swaps and bit counts -/

theorem nis_bitExpr {nm : String} {fe : Bool} {b : Builtin} {e : Ast.Expr} {ty : QualType} {w s} {v : Expr (.int w s)} {r : AExpr}
    (hb : BitOps.bitExpr? b v = some r) : C.NodeInSlice L.target (L.enums a.unit) (.builtin b ⟨[e]⟩ nm fe) ty := by
  obtain ⟨-, -, hw⟩ := Proof.Lower.BitOps.bitExpr?_ty hb
  cases b <;> simp [BitOps.widthOf] at hw <;> simp [C.NodeInSlice, C.bitWidthOk] <;> omega

/-- **A byte swap or bit count**: the lowered `set` is C's `Red.builtin`,
or C's builtin is undefined (`clz` and `ctz` of zero). -/
theorem step_builtin {nm : String} {fe : Bool} {b : Builtin} {e : Ast.Expr} {ty : QualType} {k : C.RExpr} {w s}
    {v : Expr (.int w s)} {r : AExpr} {n₁ : Nat} (hb : BitOps.bitExpr? b v = some r)
    (hk : CU L a G ρ k m (some ⟨.int w s, v⟩)) (hr : ReadsBelow n₁ v)
    (h : InstrStep G ρ (.set (⟨n₁⟩ : Temp r.1) r.2) m ρ' m') :
    m' = m ∧ CUm L a G ρ' (.op (.builtin b ⟨[e]⟩ nm fe) ty [k]) m m (some ⟨r.1, .temp ⟨n₁⟩⟩) := by
  cases h with
  | @set _ _ _ val _ he =>
    refine ⟨rfl, ?_⟩
    have hag : AgreeBelow n₁ ρ (ρ.set ⟨r.1, ⟨n₁⟩⟩ val) := agree_set (Nat.le_refl _) _
    refine CUm.op1 (hk.agree (.some hr) hag) fun x fp hx => ?_
    have h₁ := hx.1
    rw [← eval_agree hag _ hr] at h₁
    obtain ⟨xi, hxi⟩ := Proof.Lower.BitOps.bitExpr_int hb he
    rw [h₁] at hxi; cases hxi
    obtain ⟨z, w', s', h1, hz, hfit, hspec⟩ := Proof.Lower.BitOps.eval_bitExpr hb h₁
    rw [hz] at he; cases he
    have hn := nis_bitExpr (L := L) (a := a) (e := e) (ty := ty) (nm := nm) (fe := fe) hb
    cases hbb : C.bitBuiltin b xi with
    | some z' =>
      obtain rfl := hspec z' hbb
      exact CUm.red (.builtin hbb) (valR_set (by rw [h1]; exact TyOK.int hfit))
    | none =>
      refine CUm.wrong (inSlice1 rfl hn) ?_
      rintro ⟨r', m'', hred⟩
      cases hred with
      | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
      | builtin h' => rw [hbb] at h'; cases h'

/-- A byte swap or bit count whose lowered `set` has no step: C's
operand is not an integer, so C's builtin has no step. -/
theorem stuck_builtin {nm : String} {fe : Bool} {b : Builtin} {e : Ast.Expr} {ty : QualType} {k : C.RExpr} {w s}
    {v : Expr (.int w s)} {r : AExpr} {n₁ : Nat} (hb : BitOps.bitExpr? b v = some r)
    (hk : CU L a G ρ k m (some ⟨.int w s, v⟩))
    (hst : ¬ ∃ ρ' m', InstrStep G ρ (.set (⟨n₁⟩ : Temp r.1) r.2) m ρ' m') :
    Wrongs L a (.op (.builtin b ⟨[e]⟩ nm fe) ty [k]) m := by
  rcases hk with ⟨x, fp, hs, hx⟩ | hw
  · refine ⟨fun x => x, _, m, IsCtx.id, hs.ctx (isCtx_one _ _), .inl (.inl ⟨inSlice1 rfl (nis_bitExpr hb), ?_⟩)⟩
    rintro ⟨r', m', hred⟩
    cases hred with
    | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
    | builtin _ =>
      obtain ⟨z, -, -, -, hz, -, -⟩ := Proof.Lower.BitOps.eval_bitExpr hb hx.1
      exact hst ⟨_, _, .set hz⟩
    | fltBuiltin hf _ =>
      cases b <;> first | (simp [C.fltBuiltinOp] at hf; done) | (simp [Compile.BitOps.bitExpr?, Compile.BitOps.widthOf] at hb; done)
    | vaStart | vaEnd => simp [BitOps.bitExpr?, BitOps.widthOf] at hb
  · exact hw.ctx (isCtx_one _ _)

/-! ### Comparisons -/

/-- **An integer comparison**: the lowered `set` is C's `Red.cmpInt`,
unless the operands' accesses conflict (undefined). -/
theorem step_cmpInt {fe : Bool} {op : CmpOp} {ck : CmpKind} {x y : Ast.Expr} {ty : QualType} {ka kb : C.RExpr} {w s}
    {ea eb : Expr (.int w s)} {n₂ : Nat} (hck : C.cmpIsInt ck = true) (hn : C.NodeInSlice L.target (L.enums a.unit) (.cmp op ck x y fe) ty)
    (ha : CU L a G ρ ka m (some ⟨.int w s, ea⟩)) (hb : CU L a G ρ kb m (some ⟨.int w s, eb⟩))
    (hra : ReadsBelow n₂ ea) (hrb : ReadsBelow n₂ eb)
    (h : InstrStep G ρ (.set (⟨n₂⟩ : Temp .cint) (.cmp (cmpOf op) ea eb)) m ρ' m') :
    m' = m ∧ CUm L a G ρ' (.op (.cmp op ck x y fe) ty [ka, kb]) m m (some ⟨.cint, .temp ⟨n₂⟩⟩) := by
  cases h with
  | @set _ _ _ val _ he =>
    refine ⟨rfl, ?_⟩
    have hag : AgreeBelow n₂ ρ (ρ.set ⟨.cint, ⟨n₂⟩⟩ val) := agree_set (Nat.le_refl _) _
    refine CUm.op2 (ha.agree (.some hra) hag) (hb.agree (.some hrb) hag) fun xv fx yv fy hx hy => ?_
    have hx' := hx.1; have hy' := hy.1
    rw [← eval_agree hag _ hra] at hx'
    rw [← eval_agree hag _ hrb] at hy'
    simp only [Expr.eval, hx', hy'] at he
    cases xv with
    | int xi =>
      cases yv with
      | int yi =>
        simp only [IR.asInt, Option.some.injEq] at he
        subst he
        by_cases hnc : C.NoConflict [fx, fy]
        · have hop : (cmpOf op).op = op := by cases op <;> rfl
          rw [hop]
          exact CUm.red (.cmpInt hck hnc) (valR_set (TyOK.int (intFits_ite _ _ _)))
        · refine CUm.wrong (inSlice2 rfl rfl hn) ?_
          rintro ⟨r', m'', hr⟩
          cases hr with
          | vmStride hk => simp [C.vmStride] at hk
          | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
          | cmpInt _ hnc' => exact hnc hnc'
          | cmpFlt hf => cases ck <;> simp [C.cmpIsInt] at hck <;> simp [C.cmpFltOf] at hf
          | cmpCplx _ hf => cases ck <;> simp [C.cmpIsInt] at hck <;> simp [C.cmpCplxOf] at hf
          | cmpNullptr => simp [C.cmpIsInt] at hck
      | _ => simp [IR.asInt] at he
    | _ => simp [IR.asInt] at he

theorem cmpOf_op (op : CmpOp) : (cmpOf op).op = op := by cases op <;> rfl

/-- **Pointer equality**: the lowered `ptrCmp` is C's `Red.ptrEq` with
the lowered outcome, unless the operands' accesses conflict. -/
theorem step_ptrEq {fe : Bool} {op : CmpOp} {x y : Ast.Expr} {ty : QualType} {ka kb : C.RExpr} {pa pb : Expr .ptr} {n₂ : Nat}
    (hop : op = .eq ∨ op = .ne) (hn : C.NodeInSlice L.target (L.enums a.unit) (.cmp op .pointer x y fe) ty)
    (ha : CU L a G ρ ka m (some ⟨.ptr, pa⟩)) (hb : CU L a G ρ kb m (some ⟨.ptr, pb⟩))
    (hra : ReadsBelow n₂ pa) (hrb : ReadsBelow n₂ pb)
    (h : InstrStep G ρ (.ptrCmp ⟨n₂⟩ (cmpOf op) pa pb) m ρ' m') :
    CUm L a G ρ' (.op (.cmp op .pointer x y fe) ty [ka, kb]) m m' (some ⟨.cint, .temp ⟨n₂⟩⟩) := by
  cases h with
  | @ptrEq _ _ _ _ _ pv qv r _ hp hq he =>
    have hag : AgreeBelow n₂ ρ (ρ.set ⟨.cint, ⟨n₂⟩⟩ (.int (if r = (cmpOf op == .eq) then 1 else 0))) :=
      agree_set (Nat.le_refl _) _
    refine CUm.op2 (ha.agree (.some hra) hag) (hb.agree (.some hrb) hag) fun xv fx yv fy hx hy => ?_
    have hx' := hx.1; have hy' := hy.1
    rw [← eval_agree hag _ hra, hp] at hx'; cases hx'
    rw [← eval_agree hag _ hrb, hq] at hy'; cases hy'
    have hb' : (cmpOf op == .eq) = (op == .eq) := by cases op <;> rfl
    rw [hb']
    by_cases hnc : C.NoConflict [fx, fy]
    · exact CUm.red (.ptrEq hop hnc he) (valR_set (TyOK.int (intFits_ite _ _ _)))
    · refine CUm.wrong (inSlice2 rfl rfl hn) ?_
      rintro ⟨r', m'', hr⟩
      cases hr with
      | vmStride hk => simp [C.vmStride] at hk
      | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
      | ptrEq _ hnc' => exact hnc hnc'
      | ptrRel _ hnc' => exact hnc hnc'
      | cmpFlt hf => simp [C.cmpFltOf] at hf
      | cmpCplx _ hf => simp [C.cmpCplxOf] at hf
      | cmpNullptr _ _ _ _ _ _ hnc' => exact hnc hnc'
  | ptrRel hop' =>
    exfalso
    rcases hop with rfl | rfl <;> simp [cmpOf] at hop'

/-- **A relational pointer comparison**: the lowered `ptrCmp` is C's
`Red.ptrRel`, unless the operands' accesses conflict. -/
theorem step_ptrRel {fe : Bool} {op : CmpOp} {x y : Ast.Expr} {ty : QualType} {ka kb : C.RExpr} {pa pb : Expr .ptr} {n₂ : Nat}
    (hop : op = .lt ∨ op = .gt ∨ op = .le ∨ op = .ge) (hn : C.NodeInSlice L.target (L.enums a.unit) (.cmp op .pointer x y fe) ty)
    (ha : CU L a G ρ ka m (some ⟨.ptr, pa⟩)) (hb : CU L a G ρ kb m (some ⟨.ptr, pb⟩))
    (hra : ReadsBelow n₂ pa) (hrb : ReadsBelow n₂ pb)
    (h : InstrStep G ρ (.ptrCmp ⟨n₂⟩ (cmpOf op) pa pb) m ρ' m') :
    CUm L a G ρ' (.op (.cmp op .pointer x y fe) ty [ka, kb]) m m' (some ⟨.cint, .temp ⟨n₂⟩⟩) := by
  cases h with
  | ptrEq hop' =>
    exfalso
    rcases hop with rfl | rfl | rfl | rfl <;> simp [cmpOf] at hop'
  | @ptrRel _ _ _ _ _ pv qv _ _ o₁ o₂ _ hp hq he =>
    have hag : AgreeBelow n₂ ρ (ρ.set ⟨.cint, ⟨n₂⟩⟩
        (.int (if C.cmpNum (cmpOf op).op (o₁ : Int) (o₂ : Int) then 1 else 0))) := agree_set (Nat.le_refl _) _
    refine CUm.op2 (ha.agree (.some hra) hag) (hb.agree (.some hrb) hag) fun xv fx yv fy hx hy => ?_
    have hx' := hx.1; have hy' := hy.1
    rw [← eval_agree hag _ hra, hp] at hx'; cases hx'
    rw [← eval_agree hag _ hrb, hq] at hy'; cases hy'
    rw [cmpOf_op]
    by_cases hnc : C.NoConflict [fx, fy]
    · exact CUm.red (.ptrRel hop hnc he) (valR_set (TyOK.int (intFits_ite _ _ _)))
    · refine CUm.wrong (inSlice2 rfl rfl hn) ?_
      rintro ⟨r', m'', hr⟩
      cases hr with
      | vmStride hk => simp [C.vmStride] at hk
      | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
      | ptrEq _ hnc' => exact hnc hnc'
      | ptrRel _ hnc' => exact hnc hnc'
      | cmpFlt hf => simp [C.cmpFltOf] at hf
      | cmpCplx _ hf => simp [C.cmpCplxOf] at hf
      | cmpNullptr _ _ _ _ _ _ hnc' => exact hnc hnc'

/-! ### Integer to pointer -/

/-- **An integer to pointer conversion** to a pointer to an object type:
the lowered `intToPtr` is C's `Conv.intToPtr`. -/
theorem step_intToPtr {cf fe : Bool} {rp} {e : Ast.Expr} {ty : QualType} {k : C.RExpr} {w s} {v : Expr (.int w s)} {n₁ : Nat}
    {q : QualType} (hty : ty.ty = .pointer q) (hq : ∀ f, q.ty ≠ .function f)
    (hk : CU L a G ρ k m (some ⟨.int w s, v⟩)) (hr : ReadsBelow n₁ v)
    (h : InstrStep G ρ (.intToPtr ⟨n₁⟩ v) m ρ' m') :
    CUm L a G ρ' (.op (.conv .intToPointer e cf fe rp) ty [k]) m m' (some ⟨.ptr, .temp ⟨n₁⟩⟩) := by
  cases h with
  | @intToPtr _ _ _ _ _ z p he hp =>
    have hag : AgreeBelow n₁ ρ (ρ.set ⟨.ptr, ⟨n₁⟩⟩ (.ptr p)) := agree_set (Nat.le_refl _) _
    refine CUm.op1 (hk.agree (.some hr) hag) fun x fp hx => ?_
    have h₁ := hx.1
    rw [← eval_agree hag _ hr, he] at h₁; cases h₁
    exact CUm.red (.conv (.intToPtr hty hq hp)) (valR_set fun _ h => by cases h)

/-! ### Assignment -/

/-- **An assignment**: the lowered `store` is C's `Red.assign`, unless
the operands' accesses conflict or the store clashes with an unsettled
write (undefined). The value is the stored one. -/
theorem step_assign {lv rv : Ast.Expr} {ty : QualType} {kl kr : C.RExpr} {t : Sty} {pa : Expr .ptr} {v : Expr t}
    {al : Nat} {c : C.Chunk} (hv : lv.ty.quals.volatile = false) (hacc : C.accessOf L.target (L.enums a.unit) lv.ty = some (c, al))
    (hcr : ChunkR c t) (hkl : CUL L a G ρ kl m pa) (hkr : CU L a G ρ kr m (some ⟨t, v⟩))
    (h : InstrStep G ρ (.store pa v al) m ρ' m') :
    ρ' = ρ ∧ CUm L a G ρ (.op (.assign lv rv) ty [kl, kr]) m m' (some ⟨t, v⟩) := by
  cases h with
  | @store _ _ _ _ _ q x b off _ hp he hst =>
    refine ⟨rfl, CUm.op2L hkl hkr fun q' fx y fy hq hy => ?_⟩
    rw [hp] at hq; cases hq
    have hy' := hy.1
    rw [he] at hy'; cases hy'
    have hn : C.NodeInSlice L.target (L.enums a.unit) (.assign lv rv) ty := ⟨hv, by rw [hacc]; rfl⟩
    by_cases hc : C.NoConflict [fx, fy] ∧ ¬ C.WriteClash (fx ++ fy) ⟨true, b, off, c.size, false, false, C.MemberRepr m b off lv, C.touchKindAt m b off c lv⟩
    · exact CUm.red (.assign hv hacc hc.1 (hcr.store_iff.2 hst) hc.2) ⟨he, hy.2⟩
    · refine CUm.wrong ⟨fun k hk => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hk; rcases hk with rfl | rfl <;> rfl, hn⟩ ?_
      refine Red.noStep_of_imm (by simp [C.RExpr.done]) (by simp) (fun r' m'' hr hnp => ?_)
      cases hr with
      | defer => exact hnp _ _ rfl
      | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
      | compoundRead _ _ _ hd => simp [C.RExpr.done] at hd
      | assign _ hacc' hnc' hst' hwc' =>
        rw [hacc] at hacc'; cases hacc'
        obtain ⟨rfl, rfl⟩ := store_resolve hst hst'
        exact hc ⟨hnc', hwc'⟩
      | assignNullptr _ ht => simp [C.accessOf, C.chunkOf, ht] at hacc
      | assignAgg _ _ hcomp => simp [C.accessOf, C.chunkOf, hcomp] at hacc

/-! ### The lowered `ite` of `&&`, `||` and `?:`

From a ready state (`MRAt.logAndReady`, `MRAt.logOrReady`,
`MRAt.condVoidReady`, `MRAt.condValReady`), the lowered `ite` branches on the
truth value `b` of the condition (`Lc.Step.ite`), and C takes the node's
first rule (`Red.logAndL`, `Red.logOrL`, `Red.condL`) with the same `b`,
in the same memory; the match continues with the chosen branch. -/

theorem ready_truth {w : C.Val} {cv : (w : Bits) × (s : Bool) × Expr (.int w s)} {v : C.Val} {b : Bool}
    (hr : Ready G ρ m w cv) (hv : cv.2.2.eval G ρ = some v) (hb : C.truth m v = some b) : C.truth m w = some b := by
  obtain ⟨z, b', hz, ht, hw⟩ := hr
  rw [hz] at hv; cases hv
  rw [ht] at hb; cases hb
  exact hw

section Ite
variable {fl : Bool} {X : ECtx} {m₀ : C.Mem} {x y : Ast.Expr} {ty : QualType} {w : C.Val} {fp : C.Footprint} {n n₂ n₃ : Nat}
  {cv : (w : Bits) × (s : Bool) × Expr (.int w s)} {cb : List St} {vb : AExpr} {sb : St} {v : C.Val} {b : Bool}

/-- **`a && b` from its ready state**: C's `Red.logAndL`; when true, the
second operand runs (`MRAt.logRight`), when false the value 0 is set. -/
theorem ite_logAnd (hr : Ready G ρ m w cv) (hn : n ≤ n₂) (hy : LowRAt X fl y (n₂ + 1) cb (some vb) n₃)
    (hsb : TruthRAt ⟨n₂⟩ fl vb sb) (hv : cv.2.2.eval G ρ = some v) (hb : C.truth m v = some b) :
    C.Red ⟨L, a⟩ (.op (.logAnd x y) ty [.val w fp]) m
        (if b then .seqd (.logAnd x y) ty fp.settle (.src y) else .val (.int 0) fp.settle) m ∧
      MRAt X G ρ m₀ fl (if b then .seqd (.logAnd x y) ty fp.settle (.src y) else .val (.int 0) fp.settle) n
        (if b then cb ++ [sb] else [.instr (.set (⟨n₂⟩ : Temp .cint) (constOf .b32 true 0))])
        (some ⟨.cint, .temp ⟨n₂⟩⟩) n₃ := by
  refine ⟨.logAndL (ready_truth hr hv hb), ?_⟩
  have := (lowR_temps hy).1
  cases b
  · exact .valSet rfl (TyOK.int (intFits_zero _ _)) hn (by omega)
  · exact .logRight (.inl ⟨_, _, rfl⟩) hn (.src hy) hsb

/-- **`a || b` from its ready state**: C's `Red.logOrL`; when true the
value 1 is set, when false the second operand runs. -/
theorem ite_logOr (hr : Ready G ρ m w cv) (hn : n ≤ n₂) (hy : LowRAt X fl y (n₂ + 1) cb (some vb) n₃)
    (hsb : TruthRAt ⟨n₂⟩ fl vb sb) (hv : cv.2.2.eval G ρ = some v) (hb : C.truth m v = some b) :
    C.Red ⟨L, a⟩ (.op (.logOr x y) ty [.val w fp]) m
        (if b then .val (.int 1) fp.settle else .seqd (.logOr x y) ty fp.settle (.src y)) m ∧
      MRAt X G ρ m₀ fl (if b then .val (.int 1) fp.settle else .seqd (.logOr x y) ty fp.settle (.src y)) n
        (if b then [.instr (.set (⟨n₂⟩ : Temp .cint) (constOf .b32 true 1))] else cb ++ [sb])
        (some ⟨.cint, .temp ⟨n₂⟩⟩) n₃ := by
  refine ⟨.logOrL (ready_truth hr hv hb), ?_⟩
  have := (lowR_temps hy).1
  cases b
  · exact .logRight (.inr ⟨_, _, rfl⟩) hn (.src hy) hsb
  · exact .valSet rfl (TyOK.int (intFits_one _ _)) hn (by omega)

/-- **A `void` `?:` from its ready state**: C's `Red.condL`; the chosen
operand runs (`MRAt.condVoidRight`; it has no lowered result by `Typed`,
`condVoid_branch`). -/
theorem ite_condVoid {am mem bf : Bool} {vo : Bool} {Y : Typed.Ctx} {c : Ast.Expr} {cc : ValueCat} {l : SrcPos} {ca cb' : List St}
    {ra rb : Option AExpr} {n₄ : Nat} (hsrc : SrcTAt Y ⟨fl, vo, false, am, mem⟩ (.mk (.cond c x y) ty cc l) bf) (hvt : ty.ty = .void)
    (hr : Ready G ρ m w cv) (hn : n ≤ n₂) (hx : LowRAt X fl x n₂ ca ra n₃) (hy : LowRAt X fl y n₃ cb' rb n₄)
    (hv : cv.2.2.eval G ρ = some v) (hb : C.truth m v = some b) :
    C.Red ⟨L, a⟩ (.op (.cond c x y) ty [.val w fp]) m (.seqd (.cond c x y) ty fp.settle (.src (if b then x else y))) m ∧
      MRAt X G ρ m₀ fl (.seqd (.cond c x y) ty fp.settle (.src (if b then x else y))) n (if b then ca else cb') none n₄ := by
  refine ⟨.condL (ready_truth hr hv hb), ?_⟩
  have h₃ := (lowR_temps hx).1
  have h₄ := (lowR_temps hy).1
  cases b
  · have := condVoid_branch hsrc hvt false hy; subst this
    exact .condVoidRight hvt (by omega) (Nat.le_refl _) (.src hy)
  · have := condVoid_branch hsrc hvt true hx; subst this
    exact .condVoidRight hvt hn (by omega) (.src hx)

/-- **A `?:` with a value from its ready state**: C's `Red.condL`; the
chosen operand runs and its result is copied into the node's temporary
(`MRAt.condValRight`). -/
theorem ite_condVal {c : Ast.Expr} {t : Sty} {ca cb' : List St} {ea eb : Expr t} {n₄ : Nat} (hvt : ty.ty ≠ .void)
    (hr : Ready G ρ m w cv) (hn : n ≤ n₂) (hx : LowRAt X fl x (n₂ + 1) ca (some ⟨t, ea⟩) n₃)
    (hy : LowRAt X fl y n₃ cb' (some ⟨t, eb⟩) n₄) (hv : cv.2.2.eval G ρ = some v) (hb : C.truth m v = some b) :
    C.Red ⟨L, a⟩ (.op (.cond c x y) ty [.val w fp]) m (.seqd (.cond c x y) ty fp.settle (.src (if b then x else y))) m ∧
      MRAt X G ρ m₀ fl (.seqd (.cond c x y) ty fp.settle (.src (if b then x else y))) n
        (if b then ca ++ [.instr (.set (⟨n₂⟩ : Temp t) ea)] else cb' ++ [.instr (.set (⟨n₂⟩ : Temp t) eb)])
        (some ⟨t, .temp ⟨n₂⟩⟩) n₄ := by
  refine ⟨.condL (ready_truth hr hv hb), ?_⟩
  have h₃ := (lowR_temps hx).1
  have h₄ := (lowR_temps hy).1
  cases b
  · exact .condValRight hvt hn (by omega) (Nat.le_refl _) (.src hy)
  · exact .condValRight hvt hn (by omega) h₄ (.src hx)

end Ite

/-! ### The typing facts of runtime expressions are kept by C's steps -/

/-- A compound literal is not typed (the intake refuses it). -/
theorem not_srcT_compoundLit {am mem bf : Bool} {fl vl vo : Bool} {Y : Typed.Ctx} {x s ty c l} :
    ¬ SrcTAt Y ⟨fl, vo, vl, am, mem⟩ (.mk (.compoundLit x s) ty c l) bf := by
  cases fl <;> simp [SrcTAt, AggSrcT, Typed.expr, Typed.lvalue, Typed.callee, Typed.node', Typed.fltNode, Typed.bfLvalue]

/-- A redex step keeps `TR`: the operands of an unfolded node are typed
(`srcT_kids`), and so are the operands a sequenced operator evaluates
later (`srcT_seqRest`). -/
theorem red_TR {am mem bf : Bool} {fl vl vo : Bool} {Y : Typed.Ctx} {X : C.Ctx} {r r' : C.RExpr} {m m' : C.Mem} (h : C.Red X r m r' m')
    (hr : TRAt Y ⟨fl, vo, vl, am, mem⟩ r bf) : TRAt Y ⟨fl, vo, vl, am, mem⟩ r' bf := by
  induction h with
  | @unfold n ty cat loc es _ hk =>
    have hs := tr_src hr
    exact .op ⟨cat, loc, hs⟩ fun k hk' => by
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 hk'
      exact .src (srcT_kids hs hk e he)
  | @vmUnfold n ty cat loc es _ hk =>
    have hs := tr_src hr
    exact .op ⟨cat, loc, hs⟩ fun k hk' => by
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 hk'
      exact .src (srcT_vmKids_kids hs hk e he)
  | @vmStride n _ sz _ _ _ _ _ hk =>
    obtain ⟨⟨c, l, hs⟩, -⟩ := tr_op hr
    have hsz : sz ∈ Progress.seqRest n := by cases n <;> simp [C.vmStride] at hk <;> simp [Progress.seqRest, hk]
    refine .op ⟨c, l, hs⟩ fun k hk' => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk'
    rcases hk' with rfl | rfl | rfl
    · exact .val
    · exact .val
    · exact .src (srcT_seqRest hs _ hsz)
  | vmCompoundStride =>
    obtain ⟨⟨c, l, hs⟩, hks⟩ := tr_op hr
    refine .op ⟨c, l, hs⟩ fun k hk' => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk'
    rcases hk' with rfl | rfl | rfl
    · exact hks _ (by simp)
    · exact hks _ (by simp)
    · exact .src (srcT_seqRest hs _ (by simp [Progress.seqRest]))
  | vmIncDecStride =>
    obtain ⟨⟨c, l, hs⟩, hks⟩ := tr_op hr
    refine .op ⟨c, l, hs⟩ fun k hk' => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk'
    rcases hk' with rfl | rfl
    · exact hks _ (by simp)
    · exact .src (srcT_seqRest hs _ (by simp [Progress.seqRest]))
  | vmCompoundStrideHeld =>
    obtain ⟨⟨c, l, hs⟩, -⟩ := tr_op hr
    refine .op ⟨c, l, hs⟩ fun k hk' => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk'
    rcases hk' with rfl | rfl | rfl | rfl
    · exact .loc
    · exact .val
    · exact .val
    · exact .src (srcT_seqRest hs _ (by simp [Progress.seqRest]))
  | vmCompoundDrop =>
    obtain ⟨hn, hks⟩ := tr_op hr
    refine .op hn fun x hx => hks x ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
    rcases hx with h | h | h <;> simp [h]
  | vmCompoundHeld _ _ _ _ ih =>
    obtain ⟨hn, -⟩ := tr_op hr
    exact ih (.op hn fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact .loc
      · exact .val
      · exact .val)
  | vlaBoundL =>
    obtain ⟨⟨c, l, hs⟩, -⟩ := tr_op hr
    exact .seqd ⟨c, l, hs⟩ (.src (srcT_seqRest hs _ (by simp [Progress.seqRest])))
  | vlaBoundR | vmPtrCompound | vmPtrIncDec => exact .val
  | allocaUnfold hb => cases hb; exact absurd (tr_src hr) not_srcT_alloca
  | logAndL =>
    obtain ⟨⟨c, l, hs⟩, -⟩ := tr_op hr
    split
    · exact .seqd ⟨c, l, hs⟩ (.src (srcT_seqRest hs _ (by simp [Progress.seqRest])))
    · exact .val
  | logOrL =>
    obtain ⟨⟨c, l, hs⟩, -⟩ := tr_op hr
    split
    · exact .val
    · exact .seqd ⟨c, l, hs⟩ (.src (srcT_seqRest hs _ (by simp [Progress.seqRest])))
  | @condL c t e _ _ _ _ b _ =>
    obtain ⟨⟨c', l, hs⟩, -⟩ := tr_op hr
    exact .seqd ⟨c', l, hs⟩ (.src (srcT_seqRest hs _ (by cases b <;> simp [Progress.seqRest])))
  | commaL =>
    obtain ⟨⟨c, l, hs⟩, -⟩ := tr_op hr
    exact .seqd ⟨c, l, hs⟩ (.src (srcT_seqRest hs _ (by simp [Progress.seqRest])))
  | localVar | globalVar | stringLit | deref | member | complexPartLoc => exact .loc
  | complexConst | complexPartVal | builtinComplex | carith | cneg | cmpCplx => exact .val
  | intConst | sizeofType | alignofType | floatConst | load | arrayDecay | funDecay | conv | unary | fneg | builtin | overflow
  | memcpy | memcpyZero | logNot | arith | farith | cmpInt | cmpFlt | ptrEq | ptrRel | ptrAdd
  | ptrDiff | logR | valR | addrOf | assign | compound | ptrCompound | incDec | ptrIncDec | fcompound | fincDec
  | intPtrAdd | loadNullptr | assignNullptr | cmpNullptr =>
    exact .val
  | litStart | litStartAgg => exact absurd (tr_src hr) not_srcT_compoundLit
  | litPick | litZero | litZeroAgg | litString | litDone | litHold | litStore =>
    obtain ⟨⟨c, l, hs⟩, -⟩ := tr_op hr; exact absurd hs not_srcT_compoundLit
  | litEval => cases hr with | seqd hs => obtain ⟨c, l, hs⟩ := hs; exact absurd hs not_srcT_compoundLit
  | litPickBF | litZeroBF | litStoreBF | litBFIndet =>
    obtain ⟨⟨c, l, hs⟩, -⟩ := tr_op hr; exact absurd hs not_srcT_compoundLit
  | vaStart | vaEnd | vaCopy | vaArgReg | vaArgOvf | vaArgSse | vaArgSseOvf => exact .val
  | bfLoad | bfAssign | bfAssignIndet | bfCompound | bfFCompound | bfIncDec => exact .val
  | vlaSizeof | vmPtrAdd | vmPtrDiff => exact .val
  | loadAgg | assignAgg | memberVal | memberValAgg | castAgg => exact .val
  | defer => exact .pend (fun _ h => by cases h) .val
  | pendFire => cases hr with | pend _ h => exact h
  | pendLift _ hi =>
    obtain ⟨hn, hk⟩ := tr_op hr
    cases hk _ (List.mem_of_getElem? hi) with
    | pend _ h =>
      refine .pend (fun _ h => by cases h) (.op hn fun x hx => ?_)
      rcases List.mem_or_eq_of_mem_set hx with hx | rfl
      · exact hk x hx
      · exact h
  | pendLiftSeqd =>
    cases hr with | seqd hn h => cases h with | pend _ h => exact .pend (fun _ h => by cases h) (.seqd hn h)
  | compoundRead =>
    obtain ⟨hn, hk⟩ := tr_op hr
    refine .op hn fun x hx => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact .loc
    · exact hk _ (by simp)
    · exact .val
  | compoundDrop =>
    obtain ⟨hn, hk⟩ := tr_op hr
    refine .op hn fun x hx => hk x ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
    rcases hx with h | h <;> simp [h]
  | compoundHeld _ _ _ _ _ ih =>
    obtain ⟨hn, -⟩ := tr_op hr
    exact ih (.op hn fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact .loc
      · exact .val)
  | convQualImplicit => exact .val
  | objectSize | overflowP | fltBuiltin => exact .val

/-- A redex step of a typed redex never leaves an unevaluated
expression: a pending store's expression, the result of `Red.pendFire`,
is not one (`TR.pend`). -/
theorem red_ne_src {am mem bf : Bool} {fl vl vo : Bool} {Y : Typed.Ctx} {X : C.Ctx} {r r' : C.RExpr} {m m' : C.Mem} (h : C.Red X r m r' m')
    (hr : TRAt Y ⟨fl, vo, vl, am, mem⟩ r bf) : ∀ e₀, r' ≠ .src e₀ := by
  induction h with
  | pendFire => cases hr with | pend hn _ => exact hn
  | compoundHeld _ _ _ _ _ ih =>
    obtain ⟨hn, -⟩ := tr_op hr
    exact ih (.op hn fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact .loc
      · exact .val)
  | _ => intro e₀ he; (try split at he) <;> cases he

/-- `TR` of an expression gives it of the redex at a position, and back
for the expression with the redex replaced by one with `TR`. -/
theorem plug_TR {am mem bf : Bool} {fl vl vo : Bool} {Y : Typed.Ctx} {e r r' e' : C.RExpr} (h : C.Plug e r r' e') (he : TRAt Y ⟨fl, vo, vl, am, mem⟩ e bf) :
    TRAt Y ⟨fl, vo, vl, am, mem⟩ r bf ∧ (TRAt Y ⟨fl, vo, vl, am, mem⟩ r' bf → (∀ e₀, r' ≠ .src e₀) → TRAt Y ⟨fl, vo, vl, am, mem⟩ e' bf) := by
  induction h with
  | here => exact ⟨he, fun h _ => h⟩
  | kid hk _ ih =>
    cases he with
    | op hn hkids =>
      obtain ⟨h₁, h₂⟩ := ih (hkids _ (List.mem_of_getElem? hk))
      refine ⟨h₁, fun h' hn' => .op hn fun x hx => ?_⟩
      rcases List.mem_or_eq_of_mem_set hx with hx | rfl
      · exact hkids x hx
      · exact h₂ h' hn'
  | seqd _ ih =>
    cases he with
    | seqd hn hr =>
      obtain ⟨h₁, h₂⟩ := ih hr
      exact ⟨h₁, fun h' hn' => .seqd hn (h₂ h' hn')⟩
  | pend hp ih =>
    cases he with
    | pend _ hr =>
      obtain ⟨h₁, h₂⟩ := ih hr
      refine ⟨h₁, fun h' hn' => .pend ?_ (h₂ h' hn')⟩
      cases hp with
      | here => exact hn'
      | _ => intro _ h; cases h

theorem plugRet_TR {am mem bf : Bool} {fl vl vo : Bool} {Y : Typed.Ctx} {e r r' e' : C.RExpr} (h : C.PlugRet e r r' e') (he : TRAt Y ⟨fl, vo, vl, am, mem⟩ e bf) :
    TRAt Y ⟨fl, vo, vl, am, mem⟩ r bf ∧ (TRAt Y ⟨fl, vo, vl, am, mem⟩ r' bf → (∀ e₀, r' ≠ .src e₀) → TRAt Y ⟨fl, vo, vl, am, mem⟩ e' bf) := by
  induction h with
  | here => exact ⟨he, fun h _ => h⟩
  | kid hk _ ih =>
    cases he with
    | op hn hkids =>
      obtain ⟨h₁, h₂⟩ := ih (hkids _ (List.mem_of_getElem? hk))
      refine ⟨h₁, fun h' hn' => .op hn fun x hx => ?_⟩
      rcases List.mem_or_eq_of_mem_set hx with hx | rfl
      · exact hkids x hx
      · exact h₂ h' hn'
  | seqd _ ih =>
    cases he with
    | seqd hn hr =>
      obtain ⟨h₁, h₂⟩ := ih hr
      exact ⟨h₁, fun h' hn' => .seqd hn (h₂ h' hn')⟩
  | pend hp ih =>
    cases he with
    | pend _ hr =>
      obtain ⟨h₁, h₂⟩ := ih hr
      refine ⟨h₁, fun h' hn' => .pend ?_ (h₂ h' hn')⟩
      cases hp with
      | here => exact hn'
      | _ => intro _ h; cases h

/-- **C's redex steps keep `TR`.** -/
theorem RStepA.tr {am mem bf : Bool} {fl vl vo : Bool} {Y : Typed.Ctx} {k k' : C.RExpr} {m m' : C.Mem} (h : RStepA L a k m k' m')
    (hk : TRAt Y ⟨fl, vo, vl, am, mem⟩ k bf) :
    TRAt Y ⟨fl, vo, vl, am, mem⟩ k' bf := by
  obtain ⟨r, r', hp, hr⟩ := h
  unfold C.PlugRed at hp
  split at hp
  · obtain ⟨h₁, h₂⟩ := plugRet_TR hp hk
    exact h₂ (red_TR hr h₁) (red_ne_src hr h₁)
  · obtain ⟨h₁, h₂⟩ := plug_TR hp hk
    exact h₂ (red_TR hr h₁) (red_ne_src hr h₁)

theorem RStep.tr {am mem bf : Bool} {fl vl vo : Bool} {Y : Typed.Ctx} {k k' : C.RExpr} {m m' : C.Mem} (h : RStep L a k m k' m')
    (hk : TRAt Y ⟨fl, vo, vl, am, mem⟩ k bf) :
    TRAt Y ⟨fl, vo, vl, am, mem⟩ k' bf :=
  RStepA.tr (RStep.toA h) hk

theorem RStar.tr {am mem bf : Bool} {fl vl vo : Bool} {Y : Typed.Ctx} {k k' : C.RExpr} {m m' : C.Mem} (h : RStar L a k m k' m')
    (hk : TRAt Y ⟨fl, vo, vl, am, mem⟩ k bf) :
    TRAt Y ⟨fl, vo, vl, am, mem⟩ k' bf := by
  induction h with
  | refl => exact hk
  | step hs _ ih => exact ih (RStep.tr hs hk)

theorem RStarB.tr {am mem bf : Bool} {fl vl vo : Bool} {Y : Typed.Ctx} {k k' : C.RExpr} {m m' : C.Mem} (h : RStarB L a k m k' m')
    (hk : TRAt Y ⟨fl, vo, vl, am, mem⟩ k bf) :
    TRAt Y ⟨fl, vo, vl, am, mem⟩ k' bf := by
  obtain ⟨_, _, hs, ⟨rfl, rfl⟩ | ht⟩ := h
  · exact RStar.tr hs hk
  · exact RStepA.tr ht (RStar.tr hs hk)

end

end VerifiedCC.Proof.Lower
