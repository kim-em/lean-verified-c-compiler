/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.AtomPins
import VerifiedCC.Proof.Lower.RvalueAt
import VerifiedCC.Proof.Lower.IntKinds
import VerifiedCC.Proof.Lower.GotoPaths
import VerifiedCC.Proof.Lower.GotoLabels
import VerifiedCC.Frontend.TypedFacts
import VerifiedCC.Proof.Progress.StmtExpr

/-!
# The lowering of `Typed` statements, functions and units succeeds

The success half of `Lower.total` (`docs/design/COMPILER-ARCH.md`,
*Lowering*, *Totality*): the statements' and functions' cases of
`total` and `lower_succeeds` (`Total.lean`), whose premises are the
slice at the lowering's flag (`Slice.InSliceAt`), `Bounds`, `Names`,
`TypedAt` at the same flag and `Scoped`. A statement here lowers from
every state with `OutOk` (`Succ`), with the typing facts of `TypedAt`
and the local premises of `stmt_succ`: `Typed.stmt` at the flag, a
compatible statement context (`SCompat`), the return facts (`RetOk`),
the jump facts (`JumpOk`, `Typed.jumps`), and its labels' numbering
(`LabAt`) and resolution. `DepthOk` qualifies the result's
`Stmt.check`.
A floating store of an initialiser
(`succ_initStoreT`), a floating test (`CondOk`) and a floating result
(`RetOk`) are the flag's own cases.

Owner: lane A.
-/

namespace VerifiedCC.Proof.Lower

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.IR VerifiedCC.Compile VerifiedCC.Compile.Lower
open VerifiedCC.Frontend
open VerifiedCC.Frontend.Slice (Ty)

variable {vo am : Bool}

/-! ### Monadic lists -/

theorem succ_mapM {α β : Type} {f : α → LM β} :
    ∀ {l : List α}, (∀ a ∈ l, Succ (f a) (fun _ => True)) → Succ (l.mapM f) (fun _ => True)
  | [], _ => Succ.pure trivial
  | a :: l, h => by
    rw [List.mapM_cons]
    exact Succ.bind (h a (by simp)) fun _ _ =>
      Succ.bind (succ_mapM fun b hb => h b (by simp [hb])) fun _ _ => Succ.pure trivial

theorem succ_forM {α : Type} {f : α → LM PUnit} :
    ∀ {l : List α}, (∀ a ∈ l, Succ (f a) (fun _ => True)) → Succ (l.forM f) (fun _ => True)
  | [], _ => Succ.pure trivial
  | a :: l, h => by
    simp only [List.forM]
    exact Succ.bind (h a (by simp)) fun _ _ => succ_forM fun b hb => h b (by simp [hb])

/-! ### Statement contexts -/

/-- The statement context of the lowering agrees with the typing
context. -/
structure SCompat (X : SCtx) (Y : Typed.Ctx) : Prop where
  E : Compat X.E Y
  T : Y.T = Target.x86_64_linux
  vars : X.vars = Y.vars

theorem succ_exprStmt {X : SCtx} {Y : Typed.Ctx} {fl : Bool} (hc : SCompat X Y) {e : Ast.Expr}
    (h : Typed.expr Y e fl false vo am = true) : Succ (exprStmt X e fl) StOk := by
  unfold exprStmt
  rw [typed_memStmt? h]
  exact Succ.bind (succ_sub' (rvalue_succ hc.E e h)) fun _ hr => Succ.pure hr.2

theorem succ_stepStmt {X : SCtx} {Y : Typed.Ctx} {fl : Bool} (hc : SCompat X Y) {e : Ast.Expr}
    (h : Typed.expr Y e fl false vo am = true) : Succ (stepStmt X e fl) StOk := by
  unfold stepStmt
  exact Succ.bind (succ_sub' (rvalue_succ hc.E e h)) fun _ hr => Succ.pure hr.2

/-- The controlling expression of an `if` or a loop (C17 6.8.4.1p1,
6.8.5p2): of a scalar type of the slice, or, with the flag, of a
floating type. A `switch`'s selector is an integer (6.8.4.2p1,
`succ_switchVal`). -/
def CondOk (Y : Typed.Ctx) (fl vo am : Bool) (c : Ast.Expr) : Prop :=
  Typed.expr Y c fl false vo am = true ∧ (Typed.isScalar Y.P.enums c vo = true ∨ (fl = true ∧ Typed.isFlt c = true))

/-- The typing facts of an `if` or a loop with its controlling
expression, at either flag. -/
theorem condOk_of {Y : Typed.Ctx} {fl : Bool} {c : Ast.Expr} {P : Prop}
    (h0 : fl = false → (Typed.expr Y c false false vo am = true ∧ Typed.isScalar Y.P.enums c vo = true) ∧ P)
    (h1 : fl = true → (Typed.expr Y c true false vo am = true ∧ (Typed.isScalar Y.P.enums c vo || Typed.isFlt c) = true) ∧ P) :
    CondOk Y fl vo am c ∧ P := by
  cases fl
  · obtain ⟨⟨h, hs⟩, hp⟩ := h0 rfl; exact ⟨⟨h, .inl hs⟩, hp⟩
  · obtain ⟨⟨h, hs⟩, hp⟩ := h1 rfl
    rcases Bool.or_eq_true_iff.mp hs with hs | hs
    · exact ⟨⟨h, .inl hs⟩, hp⟩
    · exact ⟨⟨h, .inr ⟨rfl, hs⟩⟩, hp⟩

theorem succ_condStmt {X : SCtx} {Y : Typed.Ctx} {fl : Bool} (hc : SCompat X Y) {c : Ast.Expr}
    (h : CondOk Y fl vo am c) : Succ (condStmt X c fl) (fun r => StOk r.1) := by
  obtain ⟨h, hs | ⟨rfl, hf⟩⟩ := h
  · obtain ⟨τ, hτ⟩ := scalarAt_of hs
    unfold condStmt
    exact Succ.mono (succ_sub' (P := fun _ => True) (Succ.bindValAt (rvalue_succ hc.E c h) hτ fun v hv =>
      succ_condOf (hv ▸ sty_scalar τ))) fun _ h => h.2
  · obtain ⟨k, hk⟩ := isFlt_of hf
    unfold condStmt
    exact Succ.mono (succ_sub' (P := fun _ => True) (Succ.bindF (rvalue_succT hc.E c h) hk fun _ =>
      succ_condOfT _)) fun _ h => h.2

theorem succ_loopTest {X : SCtx} {Y : Typed.Ctx} {fl : Bool} (hc : SCompat X Y) {c : Ast.Expr}
    (h : CondOk Y fl vo am c) :
    Succ (loopTest X c fl)
      (fun r => (∀ r' d, 0 < d → r.check r' d = true) ∧ r.binders = [] ∧ r.jumpFree = true ∧ r.isStatic = true) := by
  unfold loopTest
  refine Succ.bind (succ_condStmt hc h) fun ⟨sc, w, sg, ec⟩ hr => Succ.pure ⟨fun r' d hd => ?_, ?_, ?_, ?_⟩
  · show (sc.check r' d && (true && decide (0 < d))) = true
    rw [hr.1]; simp [hd]
  · show sc.binders ++ ([] ++ []) = []
    rw [hr.2.1]; rfl
  · show (sc.jumpFree && (true && true)) = true
    rw [hr.2.2.1]; rfl
  · show (sc.isStatic && (true && true)) = true
    rw [hr.2.2.2]; rfl

theorem stOk_zeroBody (base : Expr .ptr) (wd k : Nat) (w : Bits) (i : Temp .offset) (p : Temp .ptr) :
    StOk (.loop (zeroBody base wd k w i p)) :=
  ⟨fun _ _ => by simp [Lc.Stmt.check, zeroBody, Instr.sigOk], rfl, rfl, rfl⟩

theorem succ_zeroLoop (base : Expr .ptr) {wd : Nat} (hb : (bitsOf (8 * wd)).isSome = true) (k : Nat) :
    Succ (zeroLoop base wd k) (fun _ => True) := by
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hb
  unfold zeroLoop
  rw [hw]
  dsimp only
  split
  · exact succ_emitI _
  exact Succ.bind (succ_fresh _) fun _ _ => Succ.bind (succ_fresh _) fun _ _ =>
    Succ.bind (succ_emitI _) fun _ _ => succ_emit _ (stOk_zeroBody ..)

theorem pieceLen_bits (n : Nat) : (bitsOf (8 * pieceLen n)).isSome = true := by
  unfold pieceLen; split <;> (try split) <;> (try split) <;> rfl

theorem succ_strStores (s : SlotId) : ∀ (N : Nat) (off : Nat) (bs : List (BitVec 8)), bs.length ≤ N →
    Succ (strStores s off bs) (fun _ => True)
  | 0, off, bs, hl => by
    have hb : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hb; rw [strStores]; exact Succ.pure trivial
  | N + 1, off, bs, hl => by
    rw [strStores]
    split
    · exact Succ.pure trivial
    rename_i hb
    dsimp only
    rw [pieceLen_take]
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (pieceLen_bits bs.length)
    rw [hw]
    have hlt : (bs.drop (pieceLen bs.length)).length ≤ N := by
      have := pieceLen_pos bs.length
      have : bs.length ≠ 0 := by simpa using hb
      simp only [List.length_drop]; omega
    exact Succ.bind (succ_offsetAddr _ _) fun _ _ => Succ.bind (succ_emitI _) fun _ _ =>
      succ_strStores s N _ _ hlt

/-- The scalar types of the slice have sizes the lowering stores zeros
of. -/
theorem scalarSize_slice {es : Array LeanCFrontend.Ast.EnumInfo} {q : QualType} {τ : Ty} (h : Slice.QualType.slice? es q = some τ) :
    ∃ wd, C.scalarSize Target.x86_64_linux es q.ty = some wd ∧ (bitsOf (8 * wd)).isSome = true := by
  obtain ⟨t, qs, w, rfl, -, ht⟩ := slice_ty h
  rcases ctype_slice ht with ⟨k, hk, rfl | ⟨e, rfl, hes⟩, rfl⟩ | ⟨q', τ', rfl, rfl⟩
  · cases k <;> simp [Slice.intKindOk] at hk <;> exact ⟨_, rfl, rfl⟩
  · refine ⟨(Target.x86_64_linux.intLayout k).size, by
      simp [C.scalarSize, QualType.ty, Frontend.Slice.enumSliceKind?_enumKind hes], ?_⟩
    cases k <;> simp [Slice.intKindOk] at hk <;> rfl
  · exact ⟨8, rfl, rfl⟩

/-- A zero initialisation's shape exists for an object with a size, and
its stores have a width. -/
theorem zeroShape_ok {T : Target} {es : Array LeanCFrontend.Ast.EnumInfo} {cs : Array Composite} {q : QualType} {n : Nat}
    (h : C.objSize T cs es q.ty = some n) :
    ∃ k wd, zeroShape T cs es q = some (k, wd) ∧ (bitsOf (8 * wd)).isSome = true := by
  unfold zeroShape
  simp only
  split
  · rename_i n' wd' hel
    split
    · rename_i hb; exact ⟨_, _, rfl, hb⟩
    · rw [h]; exact ⟨_, _, rfl, rfl⟩
  · rw [h]; exact ⟨_, _, rfl, rfl⟩

theorem zeroShape_bits {T : Target} {es : Array LeanCFrontend.Ast.EnumInfo} {cs : Array Composite} {q : QualType} {k wd : Nat}
    (h : zeroShape T cs es q = some (k, wd)) : (bitsOf (8 * wd)).isSome = true := by
  unfold zeroShape at h
  simp only at h
  split at h
  · split at h
    · cases h; assumption
    · obtain ⟨_, _, he⟩ := Option.map_eq_some_iff.1 h; cases he; rfl
  · obtain ⟨_, _, he⟩ := Option.map_eq_some_iff.1 h; cases he; rfl

theorem zeroAt_bits {T : Target} {es : Array LeanCFrontend.Ast.EnumInfo} {cs : Array Composite} {ty : QualType} {i : InitStep} {off k wd : Nat}
    (h : zeroAt T cs es ty i = some (off, k, wd)) : (bitsOf (8 * wd)).isSome = true := by
  cases i with
  | store _ _ => simp [zeroAt] at h
  | string _ _ _ => simp [zeroAt] at h
  | zero path =>
    simp only [zeroAt] at h
    split at h
    · cases h
    · split at h
      · rename_i o sty _
        obtain ⟨⟨k', e'⟩, hz, he⟩ := Option.map_eq_some_iff.1 h
        cases he
        exact zeroShape_bits hz
      · cases h

/-- The groups of `initGroups`: a step of the list, or a run of zeros of
elements of a store width. -/
theorem initGroups_mem {T : Target} {es : Array LeanCFrontend.Ast.EnumInfo} {cs : Array Composite} {ty : QualType} :
    ∀ {l : List InitStep} {g : InitGroup}, g ∈ initGroups T cs es ty l →
      (∃ i ∈ l, g = .one i) ∨ ∃ off wd k, g = .run off wd k ∧ (bitsOf (8 * wd)).isSome = true
  | [], _, h => by simp [initGroups] at h
  | i :: rest, g, h => by
    have ih : ∀ g ∈ initGroups T cs es ty rest,
        (∃ j ∈ i :: rest, g = .one j) ∨ ∃ off wd k, g = .run off wd k ∧ (bitsOf (8 * wd)).isSome = true :=
      fun g hg => (initGroups_mem hg).imp (fun ⟨j, hj, e⟩ => ⟨j, List.mem_cons_of_mem _ hj, e⟩) id
    have hone : ∀ g ∈ InitGroup.one i :: initGroups T cs es ty rest,
        (∃ j ∈ i :: rest, g = .one j) ∨ ∃ off wd k, g = .run off wd k ∧ (bitsOf (8 * wd)).isSome = true := by
      intro g hg
      rcases List.mem_cons.1 hg with rfl | hg
      · exact .inl ⟨i, List.mem_cons_self .., rfl⟩
      · exact ih g hg
    simp only [initGroups] at h
    revert h
    generalize initGroups T cs es ty rest = gs at ih hone
    unfold groupCons
    split
    · rename_i off k wd off' wd' K gs' hz
      split
      · intro h
        rcases List.mem_cons.1 h with rfl | h
        · exact .inr ⟨_, _, _, rfl, zeroAt_bits hz⟩
        · exact ih g (List.mem_cons_of_mem _ h)
      · exact hone g
    · rename_i off k wd j gs' hz
      split
      · split
        · intro h
          rcases List.mem_cons.1 h with rfl | h
          · exact .inr ⟨_, _, _, rfl, zeroAt_bits hz⟩
          · exact ih g (List.mem_cons_of_mem _ h)
        · exact hone g
      · exact hone g
    · exact hone g

/-! ### An `_Atomic` subobject's initialisation (A5-4b-ii-b)

The explicit `.store` initialisation of an automatic object or its
subobject (a file-scope initialiser takes the static path). `Typed.initStep`
at `atom` views an `_Atomic` subobject at its non-atomic type
(`Typed.atomView`, `atomBase`), unless it is a volatile atomic
destination (`Typed.atomVolInit`): `atomView` then returns the atomic
type itself, which neither view recogniser accepts. The lowering stores
at the same non-atomic type, at the alignment recorded in the atomic
type: its size (`Typed.fits`) passes the `atomicScalarOk` guard that the
size and alignment share, so that alignment exists. -/

/-- A view whose outer type is not `_Atomic` is the non-atomic view,
and obtaining one from an `_Atomic` outer type forces `x = true`. -/
theorem atomView_base {x : Bool} {q : QualType} (h : (Typed.atomView x q).ty.isAtomic = false) :
    Typed.atomBase q = Typed.atomView x q ∧ (q.ty.isAtomic = true → x = true) := by
  cases x
  · simp only [Typed.atomView, Bool.false_eq_true, ↓reduceIte] at h ⊢
    exact ⟨by rw [Typed.atomBase, qual_nonAtomic h], fun h' => by simp_all⟩
  · simp [Typed.atomView]

/-- An atomic type with a size has the atomic type's alignment. -/
theorem alignOf_of_objSize_atomic {T : Target} {cs : Array Composite} {es : Array EnumInfo} {b : CType} {sz al n : Nat}
    (h : C.objSize T cs es (.atomic b sz al) = some n) : C.alignOf T es (.atomic b sz al) = some al := by
  simp only [C.objSize, C.scalarSize] at h
  split at h <;> simp_all [C.alignOf, C.scalarAlign]

/-- The lowering's alignment of a subobject viewed at a type whose outer
constructor is not `_Atomic` (`hna`) that has an alignment (`ha`), and a
size: for an `_Atomic` subobject, the one the atomic type records. -/
theorem succ_alignOfQ_view {T : Target} {cs : Array Composite} {es : Array EnumInfo} {x : Bool} {q : QualType}
    (hna : (Typed.atomView x q).ty.isAtomic = false) (ha : (C.alignOf T es (Typed.atomView x q).ty).isSome = true)
    (hs : (C.objSize T cs es q.ty).isSome = true) : Succ (alignOfQ T es q) (fun _ => True) := by
  unfold alignOfQ
  cases hq : q.ty.isAtomic
  · obtain ⟨hb, -⟩ := atomView_base hna
    rw [← hb, Typed.atomBase, qual_nonAtomic hq] at ha
    obtain ⟨a, h⟩ := Option.isSome_iff_exists.mp ha
    rw [h]; exact Succ.pure trivial
  · obtain ⟨t, qs, w⟩ := q
    cases t <;> simp [CType.isAtomic, QualType.ty] at hq
    obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp hs
    simp only [QualType.ty] at hn ⊢
    rw [alignOf_of_objSize_atomic hn]; exact Succ.pure trivial

/-- A store of a scalar or floating value, with the flag. -/
theorem succ_initStoreT {X : SCtx} {Y : Typed.Ctx} (hc : SCompat X Y) {s : SlotId} {ty : QualType} {path e}
    (h : Typed.initStep Y ty (.store path e) true false vo am = true) : Succ (initStep X s ty (.store path e) true) StOk := by
  simp only [Typed.initStep] at h
  rw [initStep, hc.E.T, hc.E.P, Program.view_composites, Program.view_enums]
  rw [hc.T] at h
  split at h
  · rename_i off sty hsub
    rw [hsub]
    simp only [Typed.sameVal, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨hs, he⟩, hts, htf⟩, hfit⟩, -⟩ := h
    dsimp only
    have hsz : (C.objSize Target.x86_64_linux Y.P.composites Y.P.enums sty.ty).isSome = true := by
      unfold Typed.fits at hfit; rw [hc.T] at hfit; split at hfit <;> simp_all
    -- An `_Atomic` subobject at its non-atomic view, not a volatile atomic destination.
    have hview : ∀ {x : Bool}, (Typed.atomView x sty).ty.isAtomic = false → x = (am && !Typed.atomVolInit Y ty path sty) →
        (sty.ty.isAtomic && (sty.quals.volatile || C.volAbove Y.P.composites ty path.toList)) = false := by
      intro x hna hxe
      cases hq : sty.ty.isAtomic
      · rfl
      · have := (atomView_base hna).2 hq
        subst hxe
        simp only [Bool.and_eq_true, Bool.not_eq_true', Typed.atomVolInit, hq, Bool.true_and] at this
        simp_all
    rcases hs with hs | hf
    · obtain ⟨τ, hτ⟩ := Option.isSome_iff_exists.mp hs
      have hna := notAtomic_of_sliceAt (vo := vo) hτ
      obtain ⟨hb, hx⟩ := atomView_base hna
      rw [if_neg (by rw [hview hna rfl]; decide)]
      rw [show QualType.mk sty.ty.nonAtomic sty.quals sty.written = _ from hb]
      refine Succ.bind (succ_styOfAt rfl rfl hτ) fun t ht => ?_
      refine Succ.bind (succ_alignOfQ_view hna (alignOf_sliceAt hτ) hsz) fun _ _ => ?_
      subst ht
      refine Succ.bind (succ_sub' (P := fun _ => True) (Succ.bindS (rvalue_succT hc.E e he) (hts.trans hτ) fun _ =>
        Succ.bind (succ_asTy rfl) fun _ _ => Succ.bind (succ_offsetAddr _ _) fun _ _ =>
          succ_initI _ _ _ _ _ (fun hvol => by
            cases hq : sty.ty.isAtomic
            · have hv' : Typed.atomView (am && !Typed.atomVolInit Y ty path sty) sty = sty := by
                rw [← hb, Typed.atomBase, qual_nonAtomic hq]
              exact volOk_sliceAt rfl (hv' ▸ hτ) hvol
            · exfalso
              have := hx hq
              simp [Typed.atomVolInit, hq, hvol] at this))) fun _ hr => ?_
      exact Succ.pure hr.2
    · obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp hf
      have hna := notAtomic_of_flt hk
      obtain ⟨hb, -⟩ := atomView_base hna
      rw [if_neg (by rw [hview hna rfl]; decide)]
      rw [show QualType.mk sty.ty.nonAtomic sty.quals sty.written = _ from hb]
      refine Succ.bind (succ_styOfF rfl hk) fun t ht => ?_
      refine Succ.bind (succ_alignOfQ_view hna (by
        obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp (flt_sty (es := Y.P.enums) hk).2.1
        rw [ha]; rfl) hsz) fun _ _ => ?_
      subst ht
      refine Succ.bind (succ_sub' (P := fun _ => True) (Succ.bindF (rvalue_succT hc.E e he)
        ((fltKind_beq.mp htf).trans hk) fun _ =>
        Succ.bind (succ_asTy rfl) fun _ _ => Succ.bind (succ_offsetAddr _ _) fun _ _ =>
          -- A floating view is not volatile (`flt?`), nor, then, the subobject.
          succ_initI _ _ _ _ _ fun hv => absurd hv (by
            have h1 := flt_notVolatile (t := Typed.atomView (am && !Typed.atomVolInit Y ty path sty) sty) (by rw [hk]; rfl)
            have h2 : (Typed.atomView (am && !Typed.atomVolInit Y ty path sty) sty).quals = sty.quals := by
              unfold Typed.atomView; split <;> rfl
            rw [h2] at h1; rw [h1]; decide))) fun _ hr => ?_
      exact Succ.pure hr.2
  · cases h

theorem succ_initStep {X : SCtx} {Y : Typed.Ctx} {fl : Bool} (hc : SCompat X Y) {s : SlotId} {ty : QualType}
    {st : InitStep} (h : Typed.initStep Y ty st fl false vo am = true) : Succ (initStep X s ty st fl) StOk := by
  cases st with
  | store path e =>
    cases fl
    case true => exact succ_initStoreT hc h
    simp only [Typed.initStep] at h
    rw [initStep, hc.E.T, hc.E.P, Program.view_composites, Program.view_enums]
    rw [hc.T] at h
    split at h
    · rename_i off sty hsub
      rw [hsub]
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨⟨⟨hs, he⟩, hte⟩, hfit⟩, -⟩ := h
      obtain ⟨τ, hτ⟩ := Option.isSome_iff_exists.mp hs
      dsimp only
      -- An `_Atomic` subobject at its non-atomic view, not a volatile atomic destination.
      have hna := notAtomic_of_sliceAt (vo := vo) hτ
      obtain ⟨hb, hx⟩ := atomView_base hna
      have hsz : (C.objSize Target.x86_64_linux Y.P.composites Y.P.enums sty.ty).isSome = true := by
        unfold Typed.fits at hfit; rw [hc.T] at hfit; split at hfit <;> simp_all
      rw [if_neg (by
        intro h'
        simp only [Bool.and_eq_true] at h'
        have := hx h'.1
        simp only [Bool.and_eq_true, Bool.not_eq_true', Typed.atomVolInit, h'.1, Bool.true_and] at this
        simp_all)]
      rw [show QualType.mk sty.ty.nonAtomic sty.quals sty.written = _ from hb]
      refine Succ.bind (succ_styOfAt rfl rfl hτ) fun t ht => ?_
      refine Succ.bind (succ_alignOfQ_view hna (alignOf_sliceAt hτ) hsz) fun _ _ => ?_
      subst ht
      refine Succ.bind (succ_sub' (P := fun _ => True) (Succ.bindValAt (rvalue_succ hc.E e he) ((tyOf_eq e vo).symm.trans (hte.trans hτ)) fun v hv =>
        Succ.bind (succ_asTy hv) fun _ _ => Succ.bind (succ_offsetAddr _ _) fun _ _ =>
          succ_initI _ _ _ _ _ (fun hvol => by
            cases hq : sty.ty.isAtomic
            · have hv' : Typed.atomView (am && !Typed.atomVolInit Y ty path sty) sty = sty := by
                rw [← hb, Typed.atomBase, qual_nonAtomic hq]
              exact volOk_sliceAt rfl (hv' ▸ hτ) hvol
            · exfalso
              have := hx hq
              simp [Typed.atomVolInit, hq, hvol] at this))) fun _ hr => ?_
      exact Succ.pure hr.2
    · cases h
  | zero path =>
    simp only [Typed.initStep] at h
    rw [initStep, hc.E.T, hc.E.P, Program.view_composites, Program.view_enums]
    rw [hc.T] at h
    split at h
    · rename_i off sty hsub
      rw [hsub]
      dsimp only
      simp only [Bool.and_eq_true] at h
      replace h := h.1.1
      unfold Typed.fits at h
      rw [hc.T] at h
      split at h
      · rename_i n N hn _
        obtain ⟨k, wd, hz, hb⟩ := zeroShape_ok hn
        rw [hz]
        exact Succ.bind (succ_sub' (P := fun _ => True) (Succ.bind (succ_offsetAddr _ _) fun _ _ =>
          succ_zeroLoop _ hb _)) fun _ hr =>
          Succ.pure hr.2
      · cases h
    · cases h
  | string path units count =>
    obtain ⟨off, sty, k, qs, al, n, hsub, hsty, hk, -, -, -, -, -⟩ := Typed.strStep_facts h
    rw [initStep, hc.E.T, hc.E.P, Program.view_composites, Program.view_enums]
    rw [hc.T] at hsub
    rw [hsub]
    dsimp only
    rw [hsty]
    simp only [strArr?]
    have hw : (bitsOf (8 * C.unitSize Target.x86_64_linux k)).isSome = true := by
      cases k <;> simp [Slice.intKindOk] at hk <;> rfl
    refine Succ.bind (succ_sub' (P := fun _ => True) (Succ.bind (succ_strStores s _ _ _ (Nat.le_refl _)) fun _ _ => ?_))
      fun _ hr => Succ.pure hr.2
    split
    · exact Succ.bind (succ_offsetAddr _ _) fun _ _ => succ_zeroLoop _ hw _
    · exact Succ.pure trivial

theorem varTy_some {Y : Typed.Ctx} {x : String} {ty : QualType} (h : Y.varTy x = some ty) :
    ∃ lv, Y.vars.find? (·.name == x) = some lv ∧ lv.type = ty := by
  unfold Typed.Ctx.varTy at h
  cases h' : Y.vars.find? (·.name == x) with
  | none => rw [h'] at h; cases h
  | some lv => rw [h'] at h; cases h; exact ⟨lv, rfl, rfl⟩

theorem SCompat.loopBody {X : SCtx} {Y : Typed.Ctx} (hc : SCompat X Y) : SCompat X.loopBody Y :=
  ⟨hc.E, hc.T, hc.vars⟩

theorem seqList_check (r : Option Sty) (d : Nat) :
    ∀ l : List Lc.Stmt, (seqList l).check r d = l.all (·.check r d)
  | [] => rfl
  | [st] => by simp [seqList]
  | st :: st' :: l => by
    show (st.check r d && (seqList (st' :: l)).check r d) = _
    rw [seqList_check r d (st' :: l)]; simp

theorem seqList_binders : ∀ l : List Lc.Stmt, (seqList l).binders = l.flatMap (·.binders)
  | [] => rfl
  | [st] => by simp [seqList]
  | st :: st' :: l => by
    show st.binders ++ (seqList (st' :: l)).binders = _
    rw [seqList_binders (st' :: l)]; simp

theorem seqList_jumpFree : ∀ l : List Lc.Stmt, (seqList l).jumpFree = l.all (·.jumpFree)
  | [] => rfl
  | [st] => by simp [seqList]
  | st :: st' :: l => by
    show (st.jumpFree && (seqList (st' :: l)).jumpFree) = _
    rw [seqList_jumpFree (st' :: l)]; simp

theorem seqList_isStatic : ∀ l : List Lc.Stmt, (seqList l).isStatic = l.all (·.isStatic)
  | [] => rfl
  | [st] => by simp [seqList]
  | st :: st' :: l => by
    show (st.isStatic && (seqList (st' :: l)).isStatic) = _
    rw [seqList_isStatic (st' :: l)]; simp

theorem StOk.check {st : Lc.Stmt} (h : StOk st) (r : Option Sty) (d : Nat) : st.check r d = true := h.1 r d

theorem succ_mapM_all {α β : Type} {f : α → LM β} {R : β → Prop} :
    ∀ {l : List α}, (∀ a ∈ l, Succ (f a) R) → Succ (l.mapM f) (fun bs => ∀ b ∈ bs, R b)
  | [], _ => Succ.pure (by simp)
  | a :: l, h => by
    rw [List.mapM_cons]
    exact Succ.bind (h a (by simp)) fun b hb =>
      Succ.bind (succ_mapM_all fun c hc => h c (by simp [hc])) fun bs hbs => Succ.pure (by
        intro x hx; simp at hx; exact hx.elim (fun e => e ▸ hb) (fun hx => hbs x hx))

theorem succ_mapM_filterMap {α β : Type} {f : α → LM β} {g : α → Option β} :
    ∀ {l : List α}, (∀ a ∈ l, Succ (f a) (fun b => g a = some b)) → Succ (l.mapM f) (· = l.filterMap g)
  | [], _ => Succ.pure rfl
  | a :: l, h => by
    rw [List.mapM_cons]
    exact Succ.bind (h a (by simp)) fun b hb =>
      Succ.bind (succ_mapM_filterMap fun c hc => h c (by simp [hc])) fun bs hbs => Succ.pure (by
        simp [List.filterMap_cons, hb, hbs])

/-- The lowered result type agrees with the C one where the slice
recognises it: a result type of the first slice (`slice?`), `void`,
and, with the flag, a floating result type that `flt?` recognises; and
the result is no structure or union (so `Typed.retMem` holds of no
return, `typed_retMem_of_notComp`). -/
def RetOk (es : Array EnumInfo) (vo fl : Bool) (ret : QualType) (sret : Option Sty) : Prop :=
  (∀ τ, Slice.QualType.sliceAt? es vo ret = some τ → sret = some (sty τ)) ∧ (Slice.isVoidTy ret = true → sret = none) ∧
    (fl = true → ∀ k, Slice.QualType.flt? ret = some k → sret = some (.flt (fmtOf k))) ∧
    ∀ k, ret.ty ≠ .composite k

/-- The return facts of a definition whose result is returned in memory
(`C.retInMem`, `Lower.funcMem`): its lowered result is the pointer to the
result object (`Lower.entryType`), and its result type has a size, the
bytes `Lower.retMem` copies. -/
def RetMemOk (Y : Typed.Ctx) (ret : QualType) (sret : Option Sty) : Prop :=
  C.retInMem Y.T Y.P.composites Y.P.enums ret.ty = true ∧ (C.objSize Y.T Y.P.composites Y.P.enums ret.ty).isSome ∧ sret = some .ptr

/-- The return facts of either lowering of a definition: `RetOk` for
`Lower.funcScalar`, `RetMemOk` for `Lower.funcMem`. -/
def RetKind (Y : Typed.Ctx) (vo fl : Bool) (ret : QualType) (sret : Option Sty) : Prop :=
  RetOk Y.P.enums vo fl ret sret ∨ RetMemOk Y ret sret

/-- The `exit`s of `break` and `continue` in the context `X` leave only
enclosing `block`s, `loop`s and `switch`es at depth `d`. -/
def DepthOk (X : SCtx) (d : Nat) : Prop := (∀ n, X.brk = some n → n < d) ∧ ∀ n, X.cont = some n → n < d

/-- `break` and `continue` have a target in the context `X` where the
statement is inside a loop or `switch` (`Typed.jumps`'s `brk`), or a
loop (its `cont`). -/
def JumpOk (X : SCtx) (brk cont : Bool) : Prop :=
  (brk = true → X.brk.isSome = true) ∧ (cont = true → X.cont.isSome = true)

theorem depthOk_loopBody (X : SCtx) (d : Nat) : DepthOk X.loopBody (d + 1 + 1) :=
  ⟨fun n h => by cases h; omega, fun n h => by cases h; omega⟩

theorem jumpOk_loopBody (X : SCtx) : JumpOk X.loopBody true true := ⟨fun _ => rfl, fun _ => rfl⟩

theorem depthOk_switchBody {X : SCtx} {d : Nat} (h : DepthOk X d) : DepthOk X.switchBody (d + 1) := by
  refine ⟨fun n hn => by cases hn; omega, fun n hn => ?_⟩
  simp only [SCtx.switchBody, Option.map_eq_some_iff] at hn
  obtain ⟨m, hm, rfl⟩ := hn
  have := h.2 m hm; omega

theorem jumpOk_switchBody {X : SCtx} {brk cont : Bool} (h : JumpOk X brk cont) : JumpOk X.switchBody true cont :=
  ⟨fun _ => rfl, fun hc => by simp [SCtx.switchBody, h.2 hc]⟩

theorem SCompat.shift {X : SCtx} {Y : Typed.Ctx} (hc : SCompat X Y) (k : Nat) : SCompat (X.shift k) Y :=
  ⟨hc.E, hc.T, hc.vars⟩

theorem SCompat.switchBody {X : SCtx} {Y : Typed.Ctx} (hc : SCompat X Y) : SCompat X.switchBody Y :=
  ⟨hc.E, hc.T, hc.vars⟩

theorem seqList_labels : ∀ l : List Lc.Stmt, (seqList l).labels = l.flatMap (·.labels)
  | [] => rfl
  | [st] => by simp [seqList]
  | st :: st' :: l => by
    show st.labels ++ (seqList (st' :: l)).labels = _
    rw [seqList_labels (st' :: l)]; simp

theorem seqList_gotoFree : ∀ l : List Lc.Stmt, gotoFree (seqList l) = l.all gotoFree
  | [] => rfl
  | [st] => by simp [seqList]
  | st :: st' :: l => by
    show (gotoFree st && gotoFree (seqList (st' :: l))) = _
    rw [seqList_gotoFree (st' :: l)]; simp

theorem seqList_caseRanges : ∀ l : List Lc.Stmt, caseRangesLc (seqList l) = l.flatMap caseRangesLc
  | [] => rfl
  | [st] => by simp [seqList]
  | st :: st' :: l => by
    show caseRangesLc st ++ caseRangesLc (seqList (st' :: l)) = _
    rw [seqList_caseRanges (st' :: l)]; simp

/-- Every label number in `ls` is that of a name in `ns` (`lab`). -/
def GotoOkL (lab : String → Option Nat) (ns : List String) (ls : List Nat) : Prop :=
  ∀ l ∈ ls, ∃ x ∈ ns, lab x = some l

theorem GotoOkL.nil {lab : String → Option Nat} {ns : List String} : GotoOkL lab ns [] := by
  intro l h; cases h

theorem GotoOkL.append {lab : String → Option Nat} {ns : List String} {a b : List Nat}
    (ha : GotoOkL lab ns a) (hb : GotoOkL lab ns b) : GotoOkL lab ns (a ++ b) := by
  intro l h
  rcases List.mem_append.1 h with h | h
  · exact ha l h
  · exact hb l h

theorem GotoOkL.mono {lab : String → Option Nat} {ns ns' : List String} {a : List Nat}
    (h : GotoOkL lab ns a) (hs : ns ⊆ ns') : GotoOkL lab ns' a := by
  intro l hl; obtain ⟨x, hx, e⟩ := h l hl; exact ⟨x, hs hx, e⟩

theorem gotoTargets_jf : ∀ {st : Lc.Stmt}, st.jumpFree = true → gotoTargets st = []
  | .skip, _ | .instr _, _ | .exit _, _ | .ret _, _ | .trap, _ => rfl
  | .dynAlloc .., _ | .dynFree _, _ | .alloca .., _  | .callMem .., _  | .endFull, _ => rfl
  | .dynExit _ b, h => by simp only [Lc.Stmt.jumpFree] at h; simp [gotoTargets, gotoTargets_jf h]
  | .seq a b, h | .ite _ a b, h => by
    simp only [Lc.Stmt.jumpFree, Bool.and_eq_true] at h
    simp [gotoTargets, gotoTargets_jf h.1, gotoTargets_jf h.2]
  | .block b, h | .loop b, h | .scope _ b, h => by
    simp only [Lc.Stmt.jumpFree] at h; simp [gotoTargets, gotoTargets_jf h]
  | .label .., h | .case .., h | .dflt .., h | .goto .., h | .switch .., h => by simp [Lc.Stmt.jumpFree] at h

theorem seqList_gotoTargets : ∀ l : List Lc.Stmt, gotoTargets (seqList l) = l.flatMap gotoTargets
  | [] => rfl
  | [st] => by simp [seqList]
  | st :: st' :: l => by
    show gotoTargets st ++ gotoTargets (seqList (st' :: l)) = _
    rw [seqList_gotoTargets (st' :: l)]; simp

/-- A lowered statement: it passes `Stmt.check` at every depth where its
`exit`s leave only enclosing constructs, its scopes bind the slots of the
source's blocks' objects, in order, its labels are numbered from
`X.lb` in order, each `goto`'s target number is `X.lab` of a name among
the source's `goto` operands (`GotoOkL`; that the named label exists in
the function is `Typed.labelsOk`'s, used by `func_ok`), and its
`case` labels (outside nested
`switch`es) are the source's. -/
def SOk (sret : Option Sty) (X : SCtx) (s : Ast.Stmt) (st : Lc.Stmt) : Prop :=
  (∀ d, DepthOk X d → st.check sret d = true) ∧ st.binders = (Typed.blockVars s).filterMap X.E.slotOf ∧
    st.labels = List.range' X.lb (nlabels s) ∧ GotoOkL X.lab (Typed.gotoNames s) (gotoTargets st) ∧
    caseRangesLc st = Typed.caseRanges s ∧ st.isStatic = true

/-- A statement with no labels, emitted as the lowering of expressions. -/
theorem SOk.of_stOk {sret : Option Sty} {X : SCtx} {s : Ast.Stmt} {st : Lc.Stmt} (h : StOk st)
    (hb : Typed.blockVars s = []) (hn : nlabels s = 0) (hcr : Typed.caseRanges s = []) : SOk sret X s st :=
  ⟨fun d _ => h.check _ d, by rw [h.2.1, hb]; rfl, by rw [jumpFree_labels h.2.2.1, hn]; rfl,
    by rw [gotoTargets_jf h.2.2.1]; exact GotoOkL.nil, by rw [jumpFree_caseRanges h.2.2.1, hcr], h.2.2.2⟩

/-- The controlling expression of a `switch` of an integer type `k` is
lowered to code and a value of `k`'s lowered type. -/
theorem succ_switchVal {X : SCtx} {Y : Typed.Ctx} {fl : Bool} (hc : SCompat X Y) {e : Ast.Expr}
    (h : Typed.expr Y e fl false vo am = true) {k : IntKind} (hk : Slice.QualType.sliceAt? Y.P.enums vo e.ty = some (.int k)) :
    Succ (switchVal X e fl) (fun r => StOk r.1 ∧ r.2.1 = kbits k ∧ r.2.2.1 = Target.x86_64_linux.isSigned k) := by
  unfold switchVal
  exact Succ.mono (succ_sub' (P := fun r => r.1 = kbits k ∧ r.2.1 = Target.x86_64_linux.isSigned k)
    (Succ.bindValAt (rvalue_succ hc.E e h) hk fun ⟨t, x⟩ hv => by
      simp only [sty] at hv
      subst hv
      exact Succ.pure ⟨rfl, rfl⟩)) fun _ h => ⟨h.2, h.1⟩

mutual
/-- The statements of a statement expression at statement position
(`seStmtOk`) have no label, no `case` and no jump. -/
theorem seOk_facts : ∀ {s : Ast.Stmt}, seStmtOk s = true →
    labs s = [] ∧ nlabels s = 0 ∧ Typed.caseRanges s = [] ∧ ∀ b c, Typed.jumps b c s = true
  | .expr _, _ | .null, _ => by simp [labs, nlabels, Typed.caseRanges, Typed.jumps]
  | .block xs body, h => by
    obtain ⟨ss⟩ := body
    simp only [seStmtOk, seStmtsOk, Bool.and_eq_true] at h
    obtain ⟨h₁, h₂, h₃, h₄⟩ := seListOk_facts h.2
    simp [labs, labsArr, nlabels, nlabelsArr, Typed.caseRanges, Typed.caseRangesArr, Typed.jumps, Typed.jumpsArr,
      h₁, h₂, h₃, h₄]
  | .ite _ t e, h => by
    simp only [seStmtOk, Bool.and_eq_true] at h
    obtain ⟨h₁, h₂, h₃, h₄⟩ := seOk_facts h.1
    obtain ⟨h₁', h₂', h₃', h₄'⟩ := seOk_facts h.2
    simp [labs, nlabels, Typed.caseRanges, Typed.jumps, h₁, h₂, h₃, h₄, h₁', h₂', h₃', h₄']
  | .while _ b, h | .doWhile b _, h | .for _ _ b _, h => by
    simp only [seStmtOk] at h
    obtain ⟨h₁, h₂, h₃, h₄⟩ := seOk_facts h
    simp [labs, nlabels, Typed.caseRanges, Typed.jumps, h₁, h₂, h₃, h₄]
  | .init .., h | .switch .., h | .case .., h | .default _, h | .label .., h | .goto _, h | .computedGoto _, h
  | .break, h | .continue, h | .ret _, h | .vlaBound .., h | .vlaAlloc .., h | .vlaFree _, h | .vlaExit .., h
  | .vmDecl _, h | .vmStatic .., h | .asm .., h | .pragma _, h => by simp [seStmtOk] at h

theorem seListOk_facts : ∀ {ss : List Ast.Stmt}, seStmtListOk ss = true →
    labsList ss = [] ∧ nlabelsList ss = 0 ∧ Typed.caseRangesList ss = [] ∧ ∀ b c, Typed.jumpsList b c ss = true
  | [], _ => by simp [labsList, nlabelsList, Typed.caseRangesList, Typed.jumpsList]
  | s :: ss, h => by
    simp only [seStmtListOk, Bool.and_eq_true] at h
    obtain ⟨h₁, h₂, h₃, h₄⟩ := seOk_facts h.1
    obtain ⟨h₁', h₂', h₃', h₄'⟩ := seListOk_facts h.2
    simp [labsList, nlabelsList, Typed.caseRangesList, Typed.jumpsList, h₁, h₂, h₃, h₄, h₁', h₂', h₃', h₄']
end

/-- `seListOk_facts` for an array. -/
theorem seArrOk_facts {ss : Array Ast.Stmt} (h : seStmtsOk ss = true) :
    labsArr ss = [] ∧ nlabelsArr ss = 0 ∧ Typed.caseRangesArr ss = [] ∧ (∀ b c, Typed.jumpsArr b c ss = true) ∧
      Typed.blockVarsArr ss = [] ∧ Typed.gotoNamesArr ss = [] := by
  obtain ⟨ss⟩ := ss
  simp only [seStmtsOk] at h
  obtain ⟨h₁, h₂, h₃, h₄⟩ := seListOk_facts h
  exact ⟨h₁, h₂, h₃, fun b c => h₄ b c, by simpa [Typed.blockVarsArr] using Progress.seStmtListOk_blockVars h,
    by simpa [Typed.gotoNamesArr] using Progress.seStmtListOk_gotoNames h⟩

/-- The operand of a typed `return e;` of a function whose result is no
structure or union is of a slice or floating type, so no structure or
union either (`Lower.retMem` is not taken). -/
theorem ret_notComp_of_typed {Y : Typed.Ctx} {ret : QualType} {e : Ast.Expr} {fl vo : Bool}
    (h : Typed.stmt Y ret (.ret (some e)) fl false vo am = true) (hr : ∀ k, ret.ty ≠ .composite k) :
    ∀ k, e.ty.ty ≠ .composite k := by
  intro k hk
  have h1 : Slice.QualType.sliceAt? Y.P.enums vo e.ty = none := sliceAt_comp hk
  have h2 : Slice.QualType.flt? e.ty = none := by
    revert hk; generalize e.ty = q; obtain ⟨t, q, a⟩ := q
    intro hk; simp only [QualType.ty] at hk; subst hk; rfl
  cases fl
  · obtain ⟨-, hs, hte⟩ : Typed.expr Y e false false vo am = true ∧
        (Slice.QualType.sliceAt? Y.P.enums vo ret).isSome = true ∧ Typed.tyOf Y.P.enums e vo = Slice.QualType.sliceAt? Y.P.enums vo ret := by
      cases vo <;> simp only [Typed.stmt, C.typed_retMem_of_notComp hr, Bool.or_false, Bool.and_eq_true,
        and_assoc, beq_iff_eq] at h <;> exact h
    rw [← hte, tyOf_eq, h1] at hs; cases hs
  · obtain ⟨-, hs, hts, htf⟩ : Typed.expr Y e true false vo am = true ∧
        ((Slice.QualType.sliceAt? Y.P.enums vo ret).isSome = true ∨ (Slice.QualType.flt? ret).isSome = true) ∧
        Slice.QualType.sliceAt? Y.P.enums vo e.ty = Slice.QualType.sliceAt? Y.P.enums vo ret ∧
        (Slice.QualType.flt? e.ty == Slice.QualType.flt? ret) = true := by
      cases vo <;> simp only [Typed.stmt, C.typed_retMem_of_notComp hr, Bool.or_false, Typed.sameVal,
        Bool.and_eq_true, Bool.or_eq_true, and_assoc, beq_iff_eq] at h <;> exact h
    have he' : Slice.QualType.sliceAt? Y.P.enums vo ret = none := hts.symm.trans h1
    have hf' : Slice.QualType.flt? ret = none := by
      rw [h2] at htf; revert htf; cases Slice.QualType.flt? ret <;> simp
    simp [he', hf'] at hs

/-- A typed `return e;` of a function whose result type is a
`.composite` returns the value of an automatic object (`Typed.retMem`):
the other arm needs a result type of the slices. For a union, or a
structure of at most 16 bytes, `Typed.retMem` needs `C.retInMem`, which
fails, so such a return is not typed at all. -/
theorem typed_retMem_of_comp {Y : Typed.Ctx} {ret : QualType} {e : Ast.Expr} {fl vo am : Bool}
    (h : Typed.stmt Y ret (.ret (some e)) fl false vo am = true) {k : Nat} (hk : ret.ty = .composite k) :
    Typed.retMem Y ret e = true := by
  have h1 : Slice.QualType.sliceAt? Y.P.enums vo ret = none := sliceAt_comp hk
  have h2 : Slice.QualType.flt? ret = none := by
    revert hk; obtain ⟨t, q, a⟩ := ret; intro hk; simp only [QualType.ty] at hk; subst hk; rfl
  cases fl
  · have : (Typed.expr Y e false false vo am && (Slice.QualType.sliceAt? Y.P.enums vo ret).isSome &&
        Typed.tyOf Y.P.enums e vo == Slice.QualType.sliceAt? Y.P.enums vo ret || Typed.retMem Y ret e) = true := by
      cases vo <;> simp only [Typed.stmt] at h <;> exact h
    simpa [h1] using this
  · have : (Typed.expr Y e true false vo am && ((Slice.QualType.sliceAt? Y.P.enums vo ret).isSome || (Slice.QualType.flt? ret).isSome) &&
        Typed.sameVal Y.P.enums e.ty ret vo || Typed.retMem Y ret e) = true := by
      cases vo <;> simp only [Typed.stmt] at h <;> exact h
    simpa [h1, h2] using this

/-- The form `Typed.retMem` admits: the lvalue conversion of the name of
an object of the function not declared volatile, of the result's type. -/
theorem retMem_shape {Y : Typed.Ctx} {ret : QualType} {e : Ast.Expr} (h : Typed.retMem Y ret e = true) :
    ∃ v xt xc xl fc fe rp ty c l, e = .mk (.conv .lvalue (.mk (.var (.local v)) xt xc xl) fc fe rp) ty c l ∧
      (Y.varTy v).isSome = true ∧ xt.quals.volatile = false ∧ ty.ty = ret.ty := by
  unfold Typed.retMem at h
  split at h
  · simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at h
    obtain ⟨⟨⟨⟨-, hv⟩, hx⟩, -⟩, ht⟩ := h
    exact ⟨_, _, _, _, _, _, _, _, _, _, rfl, by
      obtain ⟨vt, hvt, -⟩ := (Option.any_eq_true _ _).1 hv; rw [hvt]; rfl, hx, ht⟩
  · cases h

mutual
/-- **Statements**: lowering a `Typed` statement of a function of either
kind of result (`RetKind`) succeeds, with a well-formed result. -/
theorem stmt_succ {Y : Typed.Ctx} {ret : QualType} {sret : Option Sty} {fl : Bool} (hr : RetKind Y vo fl ret sret) :
    ∀ (X : SCtx) (st : Ast.Stmt) (brk cont : Bool), SCompat X Y → JumpOk X brk cont → Typed.stmt Y ret st fl false vo am = true →
      Typed.jumps brk cont st = true → LabAt X (labs st) → (∀ x ∈ Typed.gotoNames st, (X.lab x).isSome) →
      Succ (stmt X st fl) (SOk sret X st)
  | X, .expr e, brk, cont, hc, hl, h, _, hla, hgo => by
    rw [stmt]
    split
    · rename_i body hv
      rw [Progress.typed_stmt_expr_some hv, Bool.and_eq_true] at h
      obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := seArrOk_facts h.1
      rw [if_pos h.1]
      exact Succ.mono (stmts_succ hr X body brk cont hc hl h.2 (h₄ _ _) (by rw [h₁]; intro i x hx; simp at hx)
          (by rw [h₆]; intro x hx; cases hx))
        fun r ⟨k₁, k₂, k₃, k₄, k₅, k₆⟩ => ⟨k₁, by rw [k₂, h₅]; simp [Typed.blockVars], by rw [k₃, h₂]; simp [nlabels],
          by rw [h₆] at k₄; simpa [Typed.gotoNames] using k₄, by rw [k₅, h₃]; simp [Typed.caseRanges], k₆⟩
    · rename_i hv
      rw [Progress.typed_stmt_expr_none hv] at h
      exact Succ.mono (succ_exprStmt hc h) fun r h' => SOk.of_stOk h' rfl rfl rfl
  | X, .init x steps, _, _, hc, _, h, _, hla, hgo => by
    simp only [Typed.stmt] at h
    split at h
    · rename_i ty hty
      obtain ⟨sl, hs⟩ := Option.isSome_iff_exists.mp (hc.E.slot x (by rw [hty]; rfl))
      obtain ⟨lv, hlv, hlt⟩ := varTy_some hty
      rw [stmt, hs]
      dsimp only
      rw [hc.vars, hlv]
      dsimp only
      subst hlt
      simp only [List.all_eq_true] at h
      have hpre : Succ (initPreL X sl lv.type) (fun ss => ∀ b ∈ ss, StOk b) := by
        unfold initPreL
        split
        · rename_i hco
          have h0 := h (.zero #[]) (by simp [C.initPre, hco])
          replace h0 : Typed.initStep Y lv.type (.zero #[]) false false vo am = true := by cases fl <;> exact h0
          exact Succ.bind (succ_initStep hc h0) fun b hb =>
            Succ.pure (by simpa using hb)
        · exact Succ.pure (by simp)
      have hgs : Succ ((initGroups X.E.T X.E.P.composites X.E.P.enums lv.type steps.toList).mapM (initGroup X sl lv.type · fl))
          (fun ss => ∀ b ∈ ss, StOk b) := by
        refine succ_mapM_all fun g hg => ?_
        rcases initGroups_mem hg with ⟨i, hi, rfl⟩ | ⟨off, wd, k, rfl, hb⟩
        · exact succ_initStep hc (h i (by simp [C.initPre, hi]))
        · rw [initGroup]
          exact Succ.bind (succ_sub' (P := fun _ => True) (Succ.bind (succ_offsetAddr _ _) fun _ _ =>
            succ_zeroLoop _ hb _)) fun _ hr => Succ.pure hr.2
      refine Succ.bind hpre fun pre hpre' => Succ.bind hgs fun ss' hss' => ?_
      have hss : ∀ st ∈ pre ++ ss', StOk st := fun st hst =>
        (List.mem_append.1 hst).elim (hpre' st) (hss' st)
      exact Succ.pure (SOk.of_stOk (stOk_seqList hss) rfl rfl rfl)
    · cases h
  | X, .block xs body, brk, cont, hc, hl, h, hj, hla, hgo => by
    simp only [Typed.stmt, Bool.and_eq_true, List.all_eq_true] at h
    obtain ⟨hxs, hb⟩ := h
    rw [stmt]
    refine Succ.bind (succ_mapM_filterMap (g := X.E.slotOf) fun x hx => ?_) fun ss hss =>
      Succ.bind (stmts_succ hr X body brk cont hc hl hb (by simpa [Typed.jumps] using hj)
        (by simpa [labs] using hla) (by simpa [Typed.gotoNames] using hgo)) fun b hb' =>
        Succ.pure ⟨fun d hd => hb'.1 d hd, ?_, ?_, by simpa [Typed.gotoNames, gotoTargets] using hb'.2.2.2.1, ?_,
          hb'.2.2.2.2.2⟩
    · obtain ⟨sl, hs⟩ := Option.isSome_iff_exists.mp (hc.E.slot x (hxs x hx))
      rw [hs]; exact Succ.pure rfl
    · show ss ++ b.binders = _
      rw [hss, hb'.2.1]; simp [Typed.blockVars]
    · show b.labels = _
      rw [hb'.2.2.1]; obtain ⟨l⟩ := body; rfl
    · show caseRangesLc b = _
      rw [hb'.2.2.2.2.1]; obtain ⟨l⟩ := body; rfl
  | X, .ite c t e, brk, cont, hc, hl, h, hj, hla, hgo => by
    obtain ⟨hcc, ht, he⟩ := condOk_of (Y := Y) (fl := fl) (c := c) (P := Typed.stmt Y ret t fl false vo am = true ∧ Typed.stmt Y ret e fl false vo am = true)
      (fun h0 => by subst h0; simpa [Typed.stmt, and_assoc] using h)
      (fun h1 => by subst h1; simpa [Typed.stmt, and_assoc] using h)
    simp only [Typed.jumps, Bool.and_eq_true] at hj
    rw [stmt]
    refine Succ.bind (succ_condStmt hc hcc) fun ⟨sc, _, _, _⟩ hsc => ?_
    have hla' : LabAt X (labs t ++ labs e) := by simpa [labs] using hla
    have hlae : LabAt (X.shift (nlabels t)) (labs e) := by rw [nlabels_eq]; exact hla'.append_right
    refine Succ.bind (stmt_succ hr X t brk cont hc hl ht hj.1 hla'.append_left
        (fun x hx => hgo x (by simp [Typed.gotoNames, hx]))) fun t' ht' =>
      Succ.bind (stmt_succ hr (X.shift (nlabels t)) e brk cont (hc.shift _) hl he hj.2 hlae
        (fun x hx => hgo x (by simp [Typed.gotoNames, hx]))) fun e' he' =>
        Succ.pure ⟨fun d hd => ?_, ?_, ?_, ?_, ?_, ?_⟩
    · show (sc.check sret d && (t'.check sret d && e'.check sret d)) = true
      rw [hsc.check, ht'.1 d hd, he'.1 d hd]; rfl
    · show sc.binders ++ (t'.binders ++ e'.binders) = _
      rw [hsc.2.1, ht'.2.1, he'.2.1]; simp [Typed.blockVars]; rfl
    · show sc.labels ++ (t'.labels ++ e'.labels) = _
      rw [jumpFree_labels hsc.2.2.1, ht'.2.2.1, he'.2.2.1]
      simp only [SCtx.shift, List.nil_append, nlabels]
      exact List.range'_append_1
    · show GotoOkL X.lab _ (gotoTargets sc ++ (gotoTargets t' ++ gotoTargets e'))
      rw [gotoTargets_jf hsc.2.2.1]
      exact GotoOkL.nil.append ((ht'.2.2.2.1.mono (by simp [Typed.gotoNames])).append
        (he'.2.2.2.1.mono (by simp [Typed.gotoNames])))
    · show caseRangesLc sc ++ (caseRangesLc t' ++ caseRangesLc e') = _
      rw [jumpFree_caseRanges hsc.2.2.1, ht'.2.2.2.2.1, he'.2.2.2.2.1]; rfl
    · show (sc.isStatic && (t'.isStatic && e'.isStatic)) = true
      rw [hsc.2.2.2, ht'.2.2.2.2.2, he'.2.2.2.2.2]; rfl
  | X, .while c b, _, _, hc, _, h, hj, hla, hgo => by
    obtain ⟨hcc, hb⟩ := condOk_of (Y := Y) (fl := fl) (c := c) (P := Typed.stmt Y ret b fl false vo am = true)
      (fun h0 => by subst h0; simpa [Typed.stmt, and_assoc] using h)
      (fun h1 => by subst h1; simpa [Typed.stmt, and_assoc] using h)
    rw [stmt]
    simp only [Typed.jumps] at hj
    refine Succ.bind (succ_loopTest hc hcc) fun test ht =>
      Succ.bind (stmt_succ hr X.loopBody b true true hc.loopBody (jumpOk_loopBody X) hb hj
        (by simpa [labs] using hla) (by simpa [Typed.gotoNames] using hgo)) fun b' hb' =>
        Succ.pure ⟨fun d _ => ?_, ?_, ?_, ?_, ?_, ?_⟩
    · show (test.check sret (d + 1) && b'.check sret (d + 1 + 1)) = true
      rw [ht.1 _ _ (by omega), hb'.1 _ (depthOk_loopBody X d)]; rfl
    · show test.binders ++ b'.binders = _
      rw [ht.2.1, hb'.2.1]; simp [Typed.blockVars]; rfl
    · show test.labels ++ b'.labels = _
      rw [jumpFree_labels ht.2.2.1, hb'.2.2.1]; rfl
    · show GotoOkL X.lab _ (gotoTargets test ++ gotoTargets b')
      rw [gotoTargets_jf ht.2.2.1]; simpa [Typed.gotoNames] using hb'.2.2.2.1
    · show caseRangesLc test ++ caseRangesLc b' = _
      rw [jumpFree_caseRanges ht.2.2.1, hb'.2.2.2.2.1]; rfl
    · show (test.isStatic && b'.isStatic) = true
      rw [ht.2.2.2, hb'.2.2.2.2.2]; rfl
  | X, .doWhile b c, _, _, hc, _, h, hj, hla, hgo => by
    obtain ⟨hcc, hb⟩ := condOk_of (Y := Y) (fl := fl) (c := c) (P := Typed.stmt Y ret b fl false vo am = true)
      (fun h0 => by subst h0; simpa [Typed.stmt, and_assoc] using h)
      (fun h1 => by subst h1; simpa [Typed.stmt, and_assoc] using h)
    simp only [Typed.jumps] at hj
    rw [stmt]
    refine Succ.bind (stmt_succ hr X.loopBody b true true hc.loopBody (jumpOk_loopBody X) hb hj
        (by simpa [labs] using hla) (by simpa [Typed.gotoNames] using hgo)) fun b' hb' =>
      Succ.bind (succ_loopTest hc hcc) fun test ht => Succ.pure ⟨fun d _ => ?_, ?_, ?_, ?_, ?_, ?_⟩
    · show (b'.check sret (d + 1 + 1) && test.check sret (d + 1)) = true
      rw [ht.1 _ _ (by omega), hb'.1 _ (depthOk_loopBody X d)]; rfl
    · show b'.binders ++ test.binders = _
      rw [ht.2.1, hb'.2.1]; simp [Typed.blockVars]; rfl
    · show b'.labels ++ test.labels = _
      rw [jumpFree_labels ht.2.2.1, hb'.2.2.1]; simp only [List.append_nil, nlabels]; rfl
    · show GotoOkL X.lab _ (gotoTargets b' ++ gotoTargets test)
      rw [gotoTargets_jf ht.2.2.1]; simpa [Typed.gotoNames] using hb'.2.2.2.1
    · show caseRangesLc b' ++ caseRangesLc test = _
      rw [jumpFree_caseRanges ht.2.2.1, hb'.2.2.2.2.1]; simp [Typed.caseRanges]
    · show (b'.isStatic && test.isStatic) = true
      rw [ht.2.2.2, hb'.2.2.2.2.2]; rfl
  | X, .for c step b i, _, _, hc, _, h, hj, hla, hgo => by
    have hb : Typed.stmt Y ret b fl false vo am = true := by
      cases fl <;> simp only [Progress.typed_stmt_for_false, Progress.typed_stmt_for_true, Bool.and_eq_true] at h <;> exact h.2
    simp only [Typed.jumps] at hj
    have key : ∀ (T S : LM Lc.Stmt),
        Succ T (fun r => (∀ r' d, 0 < d → r.check r' d = true) ∧ r.binders = [] ∧ r.jumpFree = true ∧
          r.isStatic = true) →
        Succ S StOk →
        Succ (do
            let test ← T
            let b' ← stmt X.loopBody b fl
            let st ← S
            pure (Lc.Stmt.loop (.seq test (.seq (.block b') st)))) (SOk sret X (.for c step b i)) :=
      fun T S htest hstep =>
        Succ.bind htest fun test ht =>
          Succ.bind (stmt_succ hr X.loopBody b true true hc.loopBody (jumpOk_loopBody X) hb hj
            (by simpa [labs] using hla) (by simpa [Typed.gotoNames] using hgo)) fun b' hb' =>
            Succ.bind hstep fun st hs => Succ.pure ⟨fun d _ => by
              show (test.check sret (d + 1) && (b'.check sret (d + 1 + 1) && st.check sret (d + 1))) = true
              rw [ht.1 _ _ (by omega), hb'.1 _ (depthOk_loopBody X d), hs.1]; rfl, by
              show test.binders ++ (b'.binders ++ st.binders) = _
              rw [ht.2.1, hb'.2.1, hs.2.1]; simp [Typed.blockVars]; rfl, by
              show test.labels ++ (b'.labels ++ st.labels) = _
              rw [jumpFree_labels ht.2.2.1, hb'.2.2.1, jumpFree_labels hs.2.2.1]
              simp only [List.append_nil, List.nil_append, nlabels]; rfl, by
              show GotoOkL X.lab _ (gotoTargets test ++ (gotoTargets b' ++ gotoTargets st))
              rw [gotoTargets_jf ht.2.2.1, gotoTargets_jf hs.2.2.1]; simpa [Typed.gotoNames] using hb'.2.2.2.1, by
              show caseRangesLc test ++ (caseRangesLc b' ++ caseRangesLc st) = _
              rw [jumpFree_caseRanges ht.2.2.1, hb'.2.2.2.2.1, jumpFree_caseRanges hs.2.2.1]; simp [Typed.caseRanges], by
              show (test.isStatic && (b'.isStatic && st.isStatic)) = true
              rw [ht.2.2.2, hb'.2.2.2.2.2, hs.2.2.2]; rfl⟩
    have hskip : Succ (pure Lc.Stmt.skip : LM Lc.Stmt) StOk := Succ.pure ⟨fun _ _ => rfl, rfl, rfl, rfl⟩
    have hskip' : Succ (pure Lc.Stmt.skip : LM Lc.Stmt)
        (fun r => (∀ r' d, 0 < d → r.check r' d = true) ∧ r.binders = [] ∧ r.jumpFree = true ∧
          r.isStatic = true) :=
      Succ.pure ⟨fun _ _ _ => rfl, rfl, rfl, rfl⟩
    have hst : ∀ e, step = some e → Typed.expr Y e fl false vo am = true := by
      rintro e rfl; cases fl <;> simp only [Progress.typed_stmt_for_false, Progress.typed_stmt_for_true, Bool.and_eq_true] at h <;> exact h.1.2
    cases c with
    | some c =>
      obtain ⟨hcc, -⟩ := condOk_of (Y := Y) (fl := fl) (c := c) (P := True)
        (fun h0 => by subst h0; simp only [Progress.typed_stmt_for_false, Progress.typed_stmt_for_true, Bool.and_eq_true] at h; exact ⟨h.1.1, trivial⟩)
        (fun h1 => by subst h1; simp only [Progress.typed_stmt_for_false, Progress.typed_stmt_for_true, Bool.and_eq_true] at h; exact ⟨h.1.1, trivial⟩)
      cases step with
      | some e => rw [stmt.eq_def]; exact key _ _ (succ_loopTest hc hcc) (succ_stepStmt hc (hst e rfl))
      | none => rw [stmt.eq_def]; exact key _ _ (succ_loopTest hc hcc) hskip
    | none =>
      cases step with
      | some e => rw [stmt.eq_def]; exact key _ _ hskip' (succ_stepStmt hc (hst e rfl))
      | none => rw [stmt.eq_def]; exact key _ _ hskip' hskip
  | X, .break, brk, _, _, hl, _, hj, hla, hgo => by
    simp only [Typed.jumps] at hj
    obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp (hl.1 hj)
    rw [stmt, hn]
    exact Succ.pure ⟨fun d hd => by simpa [Lc.Stmt.check] using hd.1 n hn, by simp [Typed.blockVars]; rfl,
      rfl, GotoOkL.nil, rfl, rfl⟩
  | X, .continue, _, cont, _, hl, _, hj, hla, hgo => by
    simp only [Typed.jumps] at hj
    obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp (hl.2 hj)
    rw [stmt, hn]
    exact Succ.pure ⟨fun d hd => by simpa [Lc.Stmt.check] using hd.2 n hn, by simp [Typed.blockVars]; rfl,
      rfl, GotoOkL.nil, rfl, rfl⟩
  | X, .ret (some e), _, _, hc, _, h, _, hla, hgo => by
    rcases hr with hr | ⟨hm, hsz, hsr⟩
    rotate_left
    · -- A result returned in memory: `return x;` (`Typed.retMem`), lowered
      -- by `Lower.retMem`.
      obtain ⟨k, hk⟩ : ∃ k, ret.ty = .composite k := by
        revert hm; cases ret.ty <;> simp [C.retInMem]
      obtain ⟨v, xt, xc, xl, fc, fe, rp, ty, c, l, rfl, hv, hxv, hty⟩ := retMem_shape (typed_retMem_of_comp h hk)
      obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp hsz
      obtain ⟨sl, hsl⟩ := Option.isSome_iff_exists.mp (hc.E.slot v hv)
      have hn' : C.objSize X.E.T X.E.P.composites X.E.P.enums ty.ty = some n := by
        rw [hc.E.T, hc.E.P, hty, ← hc.T]; exact hn
      rw [stmt]
      simp only [Ast.Expr.ty, hty, hk]
      unfold retMem
      simp only [Ast.Expr.ty, hxv, Bool.false_eq_true, ↓reduceIte, ← hty, hn']
      refine Succ.bind (succ_sub' (P := fun b => b = .slot sl) ?_) fun ⟨s, b⟩ ⟨hb, hst⟩ =>
        Succ.pure ⟨fun d _ => ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [lvalue, lvalueNode, hsl]; exact Succ.pure rfl
      · simp only [Lc.Stmt.check, Bool.and_eq_true, hst.check, hsr]
        exact ⟨trivial, rfl, rfl⟩
      · show s.binders ++ ([] ++ []) = _
        rw [hst.2.1]; simp [Typed.blockVars]
      · show s.labels ++ ([] ++ []) = _
        rw [jumpFree_labels hst.2.2.1]; rfl
      · show GotoOkL X.lab _ (gotoTargets s ++ ([] ++ []))
        rw [gotoTargets_jf hst.2.2.1]; exact GotoOkL.nil
      · show caseRangesLc s ++ ([] ++ []) = _
        rw [jumpFree_caseRanges hst.2.2.1]; rfl
      · show (s.isStatic && (true && true)) = true
        rw [hst.2.2.2]; rfl
    -- The value has the lowered result type: of a slice type, or, with the
    -- flag, of a floating type.
    have hsucc : Succ (rvalue X.E e fl) (fun r => ∃ v', r = some v' ∧ some v'.1 = sret) := by
      cases fl
      · obtain ⟨he, hs, hte⟩ : Typed.expr Y e false false vo am = true ∧
            (Slice.QualType.sliceAt? Y.P.enums vo ret).isSome = true ∧ Typed.tyOf Y.P.enums e vo = Slice.QualType.sliceAt? Y.P.enums vo ret := by
          cases vo <;> simp only [Typed.stmt, C.typed_retMem_of_notComp hr.2.2.2, Bool.or_false, Bool.and_eq_true,
            and_assoc, beq_iff_eq] at h <;> exact h
        obtain ⟨τ, hτ⟩ := Option.isSome_iff_exists.mp hs
        exact Succ.mono (rvalue_succ hc.E e he) fun r hv => by
          obtain ⟨v', rfl, hv'⟩ := hv τ ((tyOf_eq e vo).symm.trans (hte.trans hτ))
          exact ⟨v', rfl, by rw [hv', hr.1 τ hτ]⟩
      · obtain ⟨he, hs, hts, htf⟩ : Typed.expr Y e true false vo am = true ∧
            ((Slice.QualType.sliceAt? Y.P.enums vo ret).isSome = true ∨ (Slice.QualType.flt? ret).isSome = true) ∧
            Slice.QualType.sliceAt? Y.P.enums vo e.ty = Slice.QualType.sliceAt? Y.P.enums vo ret ∧
            (Slice.QualType.flt? e.ty == Slice.QualType.flt? ret) = true := by
          cases vo <;> simp only [Typed.stmt, C.typed_retMem_of_notComp hr.2.2.2, Bool.or_false, Typed.sameVal,
            Bool.and_eq_true, Bool.or_eq_true, and_assoc, beq_iff_eq] at h <;> exact h
        rcases hs with hs | hf
        · obtain ⟨τ, hτ⟩ := Option.isSome_iff_exists.mp hs
          exact Succ.mono (rvalue_succ hc.E e he) fun r hv => by
            obtain ⟨v', rfl, hv'⟩ := hv τ (hts.trans hτ)
            exact ⟨v', rfl, by rw [hv', hr.1 τ hτ]⟩
        · obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp hf
          exact Succ.mono (rvalue_succT hc.E e he) fun r hv => by
            obtain ⟨v', rfl, hv'⟩ := hv.2 k ((fltKind_beq.mp htf).trans hk)
            rw [(flt_sty ((fltKind_beq.mp htf).trans hk)).1] at hv'
            exact ⟨v', rfl, by rw [← hv', hr.2.2.1 rfl k hk]⟩
    have hnc := ret_notComp_of_typed h hr.2.2.2
    rw [stmt]
    split
    · exact absurd ‹_› (hnc _)
    refine Succ.bind (succ_sub' hsucc) fun ⟨s, v⟩ ⟨hv, hst⟩ =>
      Succ.pure ⟨fun d _ => ?_, ?_, ?_, ?_, ?_, ?_⟩
    · obtain ⟨v', rfl, hv'⟩ := hv
      show (s.check sret d && (some v'.1 == sret)) = true
      rw [hst.check, hv']; simp
    · show s.binders ++ [] = _
      rw [hst.2.1]; simp [Typed.blockVars]
    · show s.labels ++ [] = _
      rw [jumpFree_labels hst.2.2.1]; rfl
    · show GotoOkL X.lab _ (gotoTargets s ++ [])
      rw [gotoTargets_jf hst.2.2.1]; exact GotoOkL.nil
    · show caseRangesLc s ++ [] = _
      rw [jumpFree_caseRanges hst.2.2.1]; rfl
    · show (s.isStatic && true) = true
      rw [hst.2.2.2]; rfl
  | X, .ret none, _, _, _, _, h, _, hla, hgo => by
    simp only [Typed.stmt] at h
    rw [stmt]
    rcases hr with hr | ⟨hm, -, -⟩
    · exact Succ.pure ⟨fun d _ => by show (none == sret) = true; rw [hr.2.1 h]; rfl, by simp [Typed.blockVars]; rfl,
        rfl, GotoOkL.nil, rfl, rfl⟩
    · -- `void` is no structure returned in memory.
      revert h hm; obtain ⟨t, q, a⟩ := ret
      cases t <;> simp [Slice.isVoidTy, C.retInMem, QualType.ty]
  | X, .null, _, _, _, _, _, _, hla, hgo => by
    rw [stmt]; exact Succ.pure ⟨fun _ _ => rfl, by simp [Typed.blockVars]; rfl, rfl, GotoOkL.nil, rfl, rfl⟩
  | X, .switch e b, brk, cont, hc, hl, h, hj, hla, hgo => by
    simp only [Typed.stmt, Bool.and_eq_true, List.all_eq_true] at h
    obtain ⟨⟨⟨he, hint⟩, hb⟩, hcases⟩ := h
    simp only [Typed.jumps] at hj
    obtain ⟨k, hk⟩ : ∃ k, Slice.QualType.sliceAt? Y.P.enums vo e.ty = some (.int k) := intTyAt_of hint
    have hkok : Slice.intKindOk k = true := by
      obtain ⟨t, qs, w, -, ⟨k', hk', -, h2⟩ | ⟨_, _, _, h2⟩⟩ := sliceAt_shape hk
      · cases h2; exact hk'
      · cases h2
    rw [stmt]
    refine Succ.bind (succ_switchVal hc he hk) fun ⟨sc, w, sg, ev⟩ ⟨hsc, hw, hsg⟩ => ?_
    refine Succ.bind (stmt_succ hr X.switchBody b true cont hc.switchBody (jumpOk_switchBody hl) hb hj
        (by simpa [labs] using hla) (by simpa [Typed.gotoNames] using hgo))
      fun b' hb' => Succ.pure ⟨fun d hd => ?_, ?_, ?_, ?_, ?_, ?_⟩
    · show (sc.check sret d && (b'.check sret (d + 1) &&
          b'.caseCands.all fun c => Lc.caseFits w sg c.2.caseRange.1 && Lc.caseFits w sg c.2.caseRange.2)) = true
      rw [hsc.check, hb'.1 _ (depthOk_switchBody hd)]
      simp only [Bool.true_and, List.all_eq_true, Bool.and_eq_true]
      intro c hcm
      obtain ⟨hcm, hcase⟩ := List.mem_filter.mp hcm
      have hr' := mem_cands_caseRanges hcm hcase
      rw [hb'.2.2.2.2.1] at hr'
      obtain ⟨h1, h2⟩ := hcases _ hr'
      have hk0 := hk
      cases vo <;> simp only [Slice.QualType.sliceAt?] at hk0 <;>
        simp only [Typed.constOk, hk0, decide_eq_true_eq] at h1 h2 <;>
      · dsimp only at hw hsg
        subst hw; subst hsg
        exact ⟨caseFits_of_intFits (intFits_of_inRange hkok h1), caseFits_of_intFits (intFits_of_inRange hkok h2)⟩
    · show sc.binders ++ b'.binders = _
      rw [hsc.2.1, hb'.2.1]; simp [Typed.blockVars]; rfl
    · show sc.labels ++ b'.labels = _
      rw [jumpFree_labels hsc.2.2.1, hb'.2.2.1]; rfl
    · show GotoOkL X.lab _ (gotoTargets sc ++ gotoTargets b')
      rw [gotoTargets_jf hsc.2.2.1]; simpa [Typed.gotoNames] using hb'.2.2.2.1
    · show caseRangesLc sc ++ [] = _
      rw [jumpFree_caseRanges hsc.2.2.1]; rfl
    · show (sc.isStatic && b'.isStatic) = true
      rw [hsc.2.2.2, hb'.2.2.2.2.2]; rfl
  | X, .case lo hi t, brk, cont, hc, hl, h, hj, hla, hgo => by
    simp only [Typed.stmt] at h
    simp only [Typed.jumps] at hj
    rw [stmt]
    refine Succ.bind (stmt_succ hr (X.shift 1) t brk cont (hc.shift 1) hl h hj
        (LabAt.cons (by simpa [labs] using hla)) (by simpa [Typed.gotoNames] using hgo)) fun t' ht' =>
      Succ.pure ⟨fun d hd => ht'.1 d hd, ?_, ?_, by simpa [Typed.gotoNames, gotoTargets] using ht'.2.2.2.1, ?_,
        ht'.2.2.2.2.2⟩
    · show t'.binders = _
      rw [ht'.2.1]; rfl
    · show X.lb :: t'.labels = _
      rw [ht'.2.2.1]; simp only [SCtx.shift, nlabels]; rw [List.range'_succ]
    · show (lo, hi) :: caseRangesLc t' = _
      rw [ht'.2.2.2.2.1]; rfl
  | X, .default t, brk, cont, hc, hl, h, hj, hla, hgo => by
    simp only [Typed.stmt] at h
    simp only [Typed.jumps] at hj
    rw [stmt]
    refine Succ.bind (stmt_succ hr (X.shift 1) t brk cont (hc.shift 1) hl h hj
        (LabAt.cons (by simpa [labs] using hla)) (by simpa [Typed.gotoNames] using hgo)) fun t' ht' =>
      Succ.pure ⟨fun d hd => ht'.1 d hd, ?_, ?_, by simpa [Typed.gotoNames, gotoTargets] using ht'.2.2.2.1, ?_,
        ht'.2.2.2.2.2⟩
    · show t'.binders = _
      rw [ht'.2.1]; rfl
    · show X.lb :: t'.labels = _
      rw [ht'.2.2.1]; simp only [SCtx.shift, nlabels]; rw [List.range'_succ]
    · show caseRangesLc t' = _
      rw [ht'.2.2.2.2.1]; rfl
  | X, .label x t, brk, cont, hc, hl, h, hj, hla, hgo => by
    simp only [Typed.stmt] at h
    simp only [Typed.jumps] at hj
    have hla' : LabAt X (some x :: labs t) := by simpa [labs] using hla
    rw [stmt]; simp only [hla'.head, ↓reduceIte]
    refine Succ.bind (stmt_succ hr (X.shift 1) t brk cont (hc.shift 1) hl h hj hla'.cons
        (by simpa [Typed.gotoNames] using hgo)) fun t' ht' =>
      Succ.pure ⟨fun d hd => ht'.1 d hd, ?_, ?_, by simpa [Typed.gotoNames, gotoTargets] using ht'.2.2.2.1, ?_,
        ht'.2.2.2.2.2⟩
    · show t'.binders = _
      rw [ht'.2.1]; rfl
    · show X.lb :: t'.labels = _
      rw [ht'.2.2.1]; simp only [SCtx.shift, nlabels]; rw [List.range'_succ]
    · show caseRangesLc t' = _
      rw [ht'.2.2.2.2.1]; rfl
  | _, .vlaBound .., _, _, _, _, h, _, _, _ | _, .vlaAlloc .., _, _, _, _, h, _, _, _
  | _, .vlaFree _, _, _, _, _, h, _, _, _ | _, .vlaExit .., _, _, _, _, h, _, _, _
  | _, .vmDecl _, _, _, _, _, h, _, _, _ | _, .vmStatic .., _, _, _, _, h, _, _, _
  | _, .asm .., _, _, _, _, h, _, _, _ | _, .pragma _, _, _, _, _, h, _, _, _
  | _, .computedGoto _, _, _, _, _, h, _, _, _ => by simp [Typed.stmt] at h
  | X, .goto x, _, _, _, _, _, _, _, hgo => by
    obtain ⟨l, hl⟩ := Option.isSome_iff_exists.mp (hgo x (by simp [Typed.gotoNames]))
    rw [stmt, hl]
    exact Succ.pure ⟨fun _ _ => rfl, by simp [Typed.blockVars]; rfl, rfl,
      fun l' hl' => ⟨x, by simp [Typed.gotoNames], by simp [gotoTargets] at hl'; rw [hl', hl]⟩, rfl, rfl⟩
  termination_by _ st _ _ _ _ _ _ _ _ => sizeOf st
  decreasing_by all_goals first | exact Frontend.Stmt.voidStmtExpr?_sizeOf ‹_› | decreasing_tactic

theorem stmts_succ {Y : Typed.Ctx} {ret : QualType} {sret : Option Sty} {fl : Bool} (hr : RetKind Y vo fl ret sret) :
    ∀ (X : SCtx) (ss : Array Ast.Stmt) (brk cont : Bool), SCompat X Y → JumpOk X brk cont →
      Typed.stmts Y ret ss fl false vo am = true → Typed.jumpsArr brk cont ss = true → LabAt X (labsArr ss) →
      (∀ x ∈ Typed.gotoNamesArr ss, (X.lab x).isSome) →
      Succ (stmts X ss fl) (fun st => (∀ d, DepthOk X d → st.check sret d = true) ∧
        st.binders = (Typed.blockVarsArr ss).filterMap X.E.slotOf ∧
        st.labels = List.range' X.lb (nlabelsArr ss) ∧ GotoOkL X.lab (Typed.gotoNamesArr ss) (gotoTargets st) ∧
        caseRangesLc st = Typed.caseRangesArr ss ∧ st.isStatic = true)
  | X, ⟨ss⟩, brk, cont, hc, hl, h, hj, hla, hgo => by
    rw [stmts]
    simp only [Typed.stmts] at h
    simp only [Typed.jumpsArr] at hj
    refine Succ.bind (stmtList_succ hr X ss brk cont hc hl h hj (by simpa [labsArr] using hla)
      (by simpa [Typed.gotoNamesArr] using hgo)) fun l hl => Succ.pure ⟨fun d hd => ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [seqList_check]; simp only [List.all_eq_true]; exact fun st hst => hl.1 st hst d hd
    · rw [seqList_binders, hl.2.1]; rfl
    · rw [seqList_labels, hl.2.2.1]; rfl
    · rw [seqList_gotoTargets]
      intro l' hl'
      obtain ⟨st, hst, hl'⟩ := List.mem_flatMap.1 hl'
      simpa [Typed.gotoNamesArr] using hl.2.2.2.1 st hst l' hl'
    · rw [seqList_caseRanges, hl.2.2.2.2.1]; rfl
    · rw [seqList_isStatic]; exact List.all_eq_true.2 hl.2.2.2.2.2
  termination_by _ ss _ _ _ _ _ _ _ _ => sizeOf ss

theorem stmtList_succ {Y : Typed.Ctx} {ret : QualType} {sret : Option Sty} {fl : Bool} (hr : RetKind Y vo fl ret sret) :
    ∀ (X : SCtx) (ss : List Ast.Stmt) (brk cont : Bool), SCompat X Y → JumpOk X brk cont →
      Typed.stmtList Y ret ss fl false vo am = true → Typed.jumpsList brk cont ss = true → LabAt X (labsList ss) →
      (∀ x ∈ Typed.gotoNamesList ss, (X.lab x).isSome) →
      Succ (stmtList X ss fl) (fun l => (∀ st ∈ l, ∀ d, DepthOk X d → st.check sret d = true) ∧
        l.flatMap (·.binders) = (Typed.blockVarsList ss).filterMap X.E.slotOf ∧
        l.flatMap (·.labels) = List.range' X.lb (nlabelsList ss) ∧
        (∀ st ∈ l, GotoOkL X.lab (Typed.gotoNamesList ss) (gotoTargets st)) ∧
        l.flatMap caseRangesLc = Typed.caseRangesList ss ∧ ∀ st ∈ l, st.isStatic = true)
  | X, [], _, _, _, _, _, _, _, _ => by
    rw [stmtList]
    exact Succ.pure ⟨by simp, by simp [Typed.blockVarsList], by simp [nlabelsList], by simp,
      by simp [Typed.caseRangesList], by simp⟩
  | X, st :: ss, brk, cont, hc, hl, h, hj, hla, hgo => by
    simp only [Typed.stmtList, Bool.and_eq_true] at h
    simp only [Typed.jumpsList, Bool.and_eq_true] at hj
    have hla' : LabAt X (labs st ++ labsList ss) := by simpa [labsList] using hla
    have hlas : LabAt (X.shift (nlabels st)) (labsList ss) := by rw [nlabels_eq]; exact hla'.append_right
    rw [stmtList]
    exact Succ.bind (stmt_succ hr X st brk cont hc hl h.1 hj.1 hla'.append_left
        (fun x hx => hgo x (by simp [Typed.gotoNamesList, hx]))) fun s hs =>
      Succ.bind (stmtList_succ hr (X.shift (nlabels st)) ss brk cont (hc.shift _) hl h.2 hj.2 hlas
        (fun x hx => hgo x (by simp [Typed.gotoNamesList, hx]))) fun l hl =>
      Succ.pure ⟨by
        intro x hx; simp at hx; exact hx.elim (fun e => e ▸ hs.1) (fun hx => hl.1 x hx), by
        simp [Typed.blockVarsList, hs.2.1, hl.2.1]; rfl, by
        simp only [List.flatMap_cons, hs.2.2.1, hl.2.2.1, SCtx.shift, nlabelsList]
        exact List.range'_append_1, by
        intro x hx; simp only [List.mem_cons] at hx
        rcases hx with rfl | hx
        · exact hs.2.2.2.1.mono (by simp [Typed.gotoNamesList])
        · exact (hl.2.2.2.1 x hx).mono (by simp [Typed.gotoNamesList]), by
        simp only [List.flatMap_cons, hs.2.2.2.2.1, hl.2.2.2.2.1, Typed.caseRangesList], by
        intro x hx; simp only [List.mem_cons] at hx
        exact hx.elim (fun e => e ▸ hs.2.2.2.2.2) (hl.2.2.2.2.2 x)⟩
  termination_by _ ss _ _ _ _ _ _ _ _ => sizeOf ss
end

end VerifiedCC.Proof.Lower
