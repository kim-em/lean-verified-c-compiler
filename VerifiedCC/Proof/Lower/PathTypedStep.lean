/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.PathTypedRed
import VerifiedCC.Proof.Progress.Inv
import VerifiedCC.Proof.Lower.SEStep

/-!
# `PathTyped` along every C step

`StatePT` holds along every C step (`statePT_step`): the expression
steps by `pt_red` in their contexts; the statement steps because every
statement, expression and initialisation step a state takes up is a
part of one it held (a statement's parts, a path's frames to a jump's
target, `seek`, `keptPart`, `Enter`); a call's body by `BodiesPT`; a
return to the frame's own unit and body (the suspended activation's).
The progress invariant is used for the active definition at a `goto`,
to exclude temporary contexts and the `asm` contexts and frames, outside
the slice, and to exclude `internalMemVol` (`no_internalMem`). The
transitional `AutoNoVol` of the units dismisses the three other volatile
entries (labels 17–19).
-/

namespace VerifiedCC.Proof.Lower

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Proof.CStep

variable {L : C.Linked} {u : Nat} {B : FunctionBody}

/-! ### The parts of a statement -/

theorem stmtList_pt : ∀ {ss : List Stmt}, SrcPT L u B (stmtListMems ss) (stmtListRefs ss) (stmtListReads ss) ↔ ∀ s ∈ ss, StmtPT L u B s
  | [] => by simp [stmtListMems, stmtListRefs, stmtListReads, SrcPT]
  | s :: ss => by
    simp only [stmtListMems, stmtListRefs, stmtListReads, SrcPT.append_iff, stmtList_pt, List.forall_mem_cons, StmtPT]

theorem stmtArr_pt {body : Array Stmt} :
    SrcPT L u B (stmtArrMems body) (stmtArrRefs body) (stmtArrReads body) ↔ ∀ s ∈ body.toList, StmtPT L u B s := by
  rcases body with ⟨ss⟩; simp only [stmtArrMems, stmtArrRefs, stmtArrReads]; exact stmtList_pt

theorem stepList_pt : ∀ {sts : List InitStep},
    SrcPT L u B (stepListMems sts) (stepListRefs sts) (stepListReads sts) ↔ ∀ st ∈ sts, StepPT L u B st
  | [] => by simp [stepListMems, stepListRefs, stepListReads, SrcPT]
  | .store _ e :: sts => by
    simp only [stepListMems, stepListRefs, stepListReads, SrcPT.append_iff, stepList_pt, List.forall_mem_cons, StepPT, ExprPT]
  | .zero _ :: sts | .string .. :: sts => by
    simp only [stepListMems, stepListRefs, stepListReads, stepList_pt, List.forall_mem_cons, StepPT, true_and]

theorem stepArr_pt {steps : Array InitStep} :
    SrcPT L u B (stepArrMems steps) (stepArrRefs steps) (stepArrReads steps) ↔ ∀ st ∈ steps.toList, StepPT L u B st := by
  rcases steps with ⟨sts⟩; simp only [stepArrMems, stepArrRefs, stepArrReads]; exact stepList_pt

theorem optPT_some {e} : OptPT L u B (some e) ↔ ExprPT L u B e := by simp only [OptPT, optMems, optRefs, optReads, ExprPT]
theorem optPT_none : OptPT L u B none := by simp [OptPT, optMems, optRefs, optReads, SrcPT]

macro "stmt_pt" : tactic => `(tactic| simp only [StmtPT, ExprPT, OptPT, stmtMems, stmtRefs, stmtReads, SrcPT.append_iff])

theorem stmtPT_null : StmtPT L u B .null := by simp [StmtPT, stmtMems, stmtRefs, stmtReads, SrcPT]
theorem stmtPT_goto {l} : StmtPT L u B (.goto l) := by simp [StmtPT, stmtMems, stmtRefs, stmtReads, SrcPT]
theorem stmtPT_ite {c t e} : StmtPT L u B (.ite c t e) ↔ (ExprPT L u B c ∧ StmtPT L u B t) ∧ StmtPT L u B e := by stmt_pt
theorem stmtPT_while {c b} : StmtPT L u B (.while c b) ↔ ExprPT L u B c ∧ StmtPT L u B b := by stmt_pt
theorem stmtPT_switch {c b} : StmtPT L u B (.switch c b) ↔ ExprPT L u B c ∧ StmtPT L u B b := by stmt_pt
theorem stmtPT_doWhile {b c} : StmtPT L u B (.doWhile b c) ↔ StmtPT L u B b ∧ ExprPT L u B c := by stmt_pt
theorem stmtPT_for {c st b i} : StmtPT L u B (.for c st b i) ↔ (OptPT L u B c ∧ OptPT L u B st) ∧ StmtPT L u B b := by
  stmt_pt
theorem stmtPT_label {l b} : StmtPT L u B (.label l b) ↔ StmtPT L u B b := by stmt_pt
theorem stmtPT_case {lo hi b} : StmtPT L u B (.case lo hi b) ↔ StmtPT L u B b := by stmt_pt
theorem stmtPT_default {b} : StmtPT L u B (.default b) ↔ StmtPT L u B b := by stmt_pt
theorem stmtPT_expr {e} : StmtPT L u B (.expr e) ↔ ExprPT L u B e := by stmt_pt
theorem stmtPT_ret {e} : StmtPT L u B (.ret e) ↔ OptPT L u B e := by stmt_pt
theorem stmtPT_block {xs body} : StmtPT L u B (.block xs body) ↔ ∀ s ∈ body.toList, StmtPT L u B s := by
  simp only [StmtPT, stmtMems, stmtRefs, stmtReads]; exact stmtArr_pt
theorem stmtPT_init {x steps} : StmtPT L u B (.init x steps) ↔ ∀ st ∈ steps.toList, StepPT L u B st := by
  simp only [StmtPT, stmtMems, stmtRefs, stmtReads]; exact stepArr_pt

theorem exprPT_of_arr {args : Array Ast.Expr} {e} (h : SrcPT L u B (exprArrMems args) (exprArrRefs args) (exprArrReads args))
    (he : e ∈ args.toList) : ExprPT L u B e :=
  h.mono (exprArr_sub he).1 (exprArr_sub he).2.1 (exprArr_sub he).2.2

/-- A statement expression's parts. -/
theorem exprPT_stmtExpr {xs body v ty c l} (h : ExprPT L u B ⟨.stmtExpr xs body v, ty, c, l⟩) :
    (∀ s ∈ body.toList, StmtPT L u B s) ∧ OptPT L u B v := by
  have h := exprPT_mk.1 h
  simp only [nodeMems, nodeRefs, nodeReads, SrcPT.append_iff] at h
  exact ⟨stmtArr_pt.1 h.1, h.2⟩

/-- **`StmtPT` of the entry statement `volEntry body`** of a definition
with no volatile parameter (`hasVolParam = false`): its generated prefix
is empty, so it is the body in a block. -/
theorem stmtPT_volEntry {body : FunctionBody} (h : StmtPT L u B body.body) (hv : hasVolParam body = false) :
    StmtPT L u B (volEntry body) := by
  simp only [volEntry]
  refine stmtPT_block.2 fun s hs => ?_
  simp only [Array.toList_push, List.mem_append, List.mem_singleton,
    List.mem_filterMap] at hs
  rcases hs with ⟨p, hp, hp'⟩ | rfl
  · split at hp'
    · rename_i hpv
      simp only [hasVolParam, List.any_eq_false, Bool.not_eq_true] at hv
      rw [hv p hp] at hpv; cases hpv
    · cases hp'
  · exact h

/-- **`StmtPT` of the statement a definition runs** (the one `Step`'s
`goto` rules seek in), for a definition with no volatile parameter: its
body. -/
theorem stmtPT_entry {body : FunctionBody} (h : StmtPT L u B body.body) (hv : hasVolParam body = false) :
    StmtPT L u B (if hasVolParam body then volEntry body else body.body) := by
  rw [hv]; exact h

/-! ### Paths to a jump's target -/

/-- The frames of a path into a statement, and its target, have `SrcPT`. -/
def PPT (L : C.Linked) (u : Nat) (B : FunctionBody) : List PathFrame → Stmt → Prop
  | [], t => StmtPT L u B t
  | .seq rest :: fs, t => (∀ s ∈ rest, StmtPT L u B s) ∧ PPT L u B fs t
  | .block _ :: fs, t => PPT L u B fs t
  | .loopWhile c b :: fs, t => StmtPT L u B (.while c b) ∧ PPT L u B fs t
  | .loopDo b c :: fs, t => StmtPT L u B (.doWhile b c) ∧ PPT L u B fs t
  | .loopFor c st b i :: fs, t => StmtPT L u B (.for c st b i) ∧ PPT L u B fs t
  | .endSwitch :: fs, t => PPT L u B fs t

mutual
theorem seek_ppt : ∀ {J : JumpTo} (s : Stmt) {fs : List PathFrame} {t : Stmt},
    StmtPT L u B s → seek J s = some (fs, t) → PPT L u B fs t
  | _, .label _ s, _, _, hj, h | _, .case _ _ s, _, _, hj, h | _, .default s, _, _, hj, h => by
    simp only [seek] at h
    split at h
    · cases h; exact hj
    · first
        | exact seek_ppt s (stmtPT_label.1 hj) h
        | exact seek_ppt s (stmtPT_case.1 hj) h
        | exact seek_ppt s (stmtPT_default.1 hj) h
  | _, .block xs ⟨ss⟩, _, _, hj, h => by
    simp only [seek, seekArr, Option.map_eq_some_iff] at h
    obtain ⟨⟨fs', t'⟩, h', he⟩ := h
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact (seekList_ppt ss (stmtPT_block.1 hj) h' : PPT L u B fs' t')
  | J, .ite _ t e, _, _, hj, h => by
    have hj := stmtPT_ite.1 hj
    simp only [seek] at h
    cases ht : seek J t with
    | some p => rw [ht] at h; cases h; exact seek_ppt t hj.1.2 ht
    | none => rw [ht] at h; exact seek_ppt e hj.2 h
  | _, .while _ b, _, _, hj, h => by
    simp only [seek, Option.map_eq_some_iff] at h
    obtain ⟨⟨fs', t'⟩, h', he⟩ := h
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact ⟨hj, (seek_ppt b (stmtPT_while.1 hj).2 h' : PPT L u B fs' t')⟩
  | _, .doWhile b _, _, _, hj, h => by
    simp only [seek, Option.map_eq_some_iff] at h
    obtain ⟨⟨fs', t'⟩, h', he⟩ := h
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact ⟨hj, (seek_ppt b (stmtPT_doWhile.1 hj).1 h' : PPT L u B fs' t')⟩
  | _, .for _ _ b _, _, _, hj, h => by
    simp only [seek, Option.map_eq_some_iff] at h
    obtain ⟨⟨fs', t'⟩, h', he⟩ := h
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact ⟨hj, (seek_ppt b (stmtPT_for.1 hj).2 h' : PPT L u B fs' t')⟩
  | _, .switch _ b, _, _, hj, h => by
    simp only [seek] at h
    split at h
    · simp only [Option.map_eq_some_iff] at h
      obtain ⟨⟨fs', t'⟩, h', he⟩ := h
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      exact (seek_ppt b (stmtPT_switch.1 hj).2 h' : PPT L u B fs' t')
    · cases h
  | _, .expr _, _, _, _, h | _, .init _ _, _, _, _, h | _, .goto _, _, _, _, h
  | _, .break, _, _, _, h | _, .continue, _, _, _, h | _, .ret _, _, _, _, h
  | _, .null, _, _, _, h | _, .vlaBound .., _, _, _, h | _, .vlaAlloc .., _, _, _, h
  | _, .vlaFree _, _, _, _, h | _, .vlaExit .., _, _, _, h | _, .vmDecl _, _, _, _, h
  | _, .vmStatic .., _, _, _, h | _, .asm .., _, _, _, h | _, .computedGoto _, _, _, _, h
  | _, .pragma _, _, _, _, h => by simp [seek] at h

theorem seekList_ppt : ∀ {J : JumpTo} (ss : List Stmt) {fs : List PathFrame} {t : Stmt},
    (∀ s ∈ ss, StmtPT L u B s) → seekList J ss = some (fs, t) → PPT L u B fs t
  | _, [], _, _, _, h => by simp [seekList] at h
  | _, s :: ss, _, _, hj, h => by
    simp only [seekList] at h
    split at h
    · rename_i fs' t' hs
      cases h
      exact ⟨fun s' hs' => hj s' (List.mem_cons_of_mem _ hs'), seek_ppt s (hj s (List.mem_cons_self ..)) hs⟩
    · exact seekList_ppt ss (fun s' hs' => hj s' (List.mem_cons_of_mem _ hs')) h
end

theorem selectCase_ppt {n : Int} {body t : Stmt} {fs : List PathFrame}
    (hj : StmtPT L u B body) (h : selectCase n body = some (fs, t)) : PPT L u B fs t := by
  unfold selectCase at h
  cases hc : seek (.case n) body with
  | some p => rw [hc] at h; cases h; exact seek_ppt body hj hc
  | none => rw [hc] at h; exact seek_ppt body hj h

/-! ### Activations and continuations -/

theorem allocLocals_unit {a m xs a' m' bs} (h : AllocLocals L a m xs a' m' bs) : a'.unit = a.unit := by
  induction h with
  | nil => rfl
  | cons _ _ _ _ ih => exact ih

theorem enter_unit {a m fs k a' m' k'} (h : Enter L a m fs k a' m' k') : a'.unit = a.unit := by
  induction h with
  | nil => rfl
  | seq _ ih | loopWhile _ ih | loopDo _ ih | loopFor _ ih | endSwitch _ ih => exact ih
  | block ha _ ih => exact ih.trans (allocLocals_unit ha)

theorem bindParams_unit {a m ps vs a' m' bs} (h : BindParams L a m ps vs a' m' bs) : a'.unit = a.unit := by
  induction h <;> first | rfl | (rename_i ih; exact ih)

theorem allocLocals_body {a m xs a' m' bs} (h : AllocLocals L a m xs a' m' bs) : a'.body = a.body := by
  induction h with
  | nil => rfl
  | cons _ _ _ _ ih => exact ih

theorem enter_body {a m fs k a' m' k'} (h : Enter L a m fs k a' m' k') : a'.body = a.body := by
  induction h with
  | nil => rfl
  | seq _ ih | loopWhile _ ih | loopDo _ ih | loopFor _ ih | endSwitch _ ih => exact ih
  | block ha _ ih => exact ih.trans (allocLocals_body ha)

theorem bindParams_body {a m ps vs a' m' bs} (h : BindParams L a m ps vs a' m' bs) : a'.body = a.body := by
  induction h <;> first | rfl | (rename_i ih; exact ih)

/-- Entering a path keeps `KPT`, and the target has `StmtPT`. -/
theorem enter_kpt {a m fs k a' m' k'} (h : Enter L a m fs k a' m' k') :
    ∀ {t : Stmt}, PPT L u B fs t → KPT L u B k → KPT L u B k' ∧ StmtPT L u B t := by
  induction h with
  | nil => exact fun hp hk => ⟨hk, hp⟩
  | seq _ ih => exact fun hp hk => ih hp.2 ⟨hp.1, hk⟩
  | loopWhile _ ih | loopDo _ ih | loopFor _ ih => exact fun hp hk => ih hp.2 ⟨hp.1, hk⟩
  | endSwitch _ ih => exact fun hp hk => ih hp hk
  | block _ _ ih => exact fun hp hk => ih hp hk

/-- The kept part of a path keeps `KPT`, and the rest of the path `PPT`. -/
theorem keptPart_kpt {a : Act} {keep : List BlockId} : ∀ {fs : List PathFrame} {k : Cont} {t : Stmt},
    PPT L u B fs t → KPT L u B k → KPT L u B (keptPart a keep fs k).1 ∧ PPT L u B (keptPart a keep fs k).2 t
  | [], _, _, hp, hk => ⟨hk, hp⟩
  | .seq rest :: fs, k, _, hp, hk => keptPart_kpt (fs := fs) (k := .seq rest k) hp.2 ⟨hp.1, hk⟩
  | .loopWhile c b :: fs, k, _, hp, hk => keptPart_kpt (fs := fs) (k := .loopWhile c b k) hp.2 ⟨hp.1, hk⟩
  | .loopDo b c :: fs, k, _, hp, hk => keptPart_kpt (fs := fs) (k := .loopDo b c k) hp.2 ⟨hp.1, hk⟩
  | .loopFor c st b _ :: fs, k, _, hp, hk => keptPart_kpt (fs := fs) (k := .loopFor c st b _ k) hp.2 ⟨hp.1, hk⟩
  | .endSwitch :: fs, k, _, hp, hk => keptPart_kpt (fs := fs) (k := .endSwitch k) hp hk
  | .block xs :: fs, k, _, hp, hk => by
    simp only [keptPart]
    cases keptOf a keep xs with
    | none => exact ⟨hk, hp⟩
    | some bs => exact keptPart_kpt (fs := fs) (k := .endBlock bs k) hp hk

theorem keptPart_eq_kpt {a : Act} {keep fs k t k₁ rest} (hkp : keptPart a keep fs k = (k₁, rest))
    (hp : PPT L u B fs t) (hk : KPT L u B k) : KPT L u B k₁ ∧ PPT L u B rest t := by
  have := keptPart_kpt (a := a) (keep := keep) hp hk
  rw [hkp] at this; exact this

theorem KPT.breakOut : ∀ {k k' : Cont} {bs : List BlockId}, KPT L u B k → k.breakOut = some (bs, k') → KPT L u B k'
  | .stop, _, _, _, h => by simp [Cont.breakOut] at h
  | .seq _ k, _, _, hk, h | .initRest _ _ _ k, _, _, hk, h | .initSlots _ _ _ k, _, _, hk, h =>
    KPT.breakOut (k := k) hk.2 (by simpa [Cont.breakOut] using h)
  | .endBlock _ k, _, _, hk, h => by
    simp only [Cont.breakOut, Option.map_eq_some_iff] at h
    obtain ⟨⟨bs', k''⟩, h', he⟩ := h
    simp only [Prod.mk.injEq] at he; obtain ⟨-, rfl⟩ := he
    exact KPT.breakOut (k := k) hk h'
  | .stmtExpr _ _ _ _ _ k, _, _, hk, h => by
    simp only [Cont.breakOut, Option.map_eq_some_iff] at h
    obtain ⟨⟨bs', k''⟩, h', he⟩ := h
    simp only [Prod.mk.injEq] at he; obtain ⟨-, rfl⟩ := he
    exact KPT.breakOut (k := k) hk.2.2.2.2 h'
  | .loopWhile .., _, _, hk, h | .loopDo .., _, _, hk, h | .loopFor .., _, _, hk, h => by
    simp only [Cont.breakOut, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h; exact hk.2
  | .endSwitch _, _, _, hk, h => by
    simp only [Cont.breakOut, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h; exact hk

theorem KPT.continueAt : ∀ {k k' : Cont} {bs : List BlockId}, KPT L u B k → k.continueAt = some (bs, k') →
    KPT L u B k'
  | .stop, _, _, _, h => by simp [Cont.continueAt] at h
  | .seq _ k, _, _, hk, h | .initRest _ _ _ k, _, _, hk, h | .initSlots _ _ _ k, _, _, hk, h =>
    KPT.continueAt (k := k) hk.2 (by simpa [Cont.continueAt] using h)
  | .endSwitch k, _, _, hk, h => KPT.continueAt (k := k) hk (by simpa [Cont.continueAt] using h)
  | .endBlock _ k, _, _, hk, h => by
    simp only [Cont.continueAt, Option.map_eq_some_iff] at h
    obtain ⟨⟨bs', k''⟩, h', he⟩ := h
    simp only [Prod.mk.injEq] at he; obtain ⟨-, rfl⟩ := he
    exact KPT.continueAt (k := k) hk h'
  | .stmtExpr _ _ _ _ _ k, _, _, hk, h => by
    simp only [Cont.continueAt, Option.map_eq_some_iff] at h
    obtain ⟨⟨bs', k''⟩, h', he⟩ := h
    simp only [Prod.mk.injEq] at he; obtain ⟨-, rfl⟩ := he
    exact KPT.continueAt (k := k) hk.2.2.2.2 h'
  | .loopWhile .., _, _, hk, h | .loopDo .., _, _, hk, h | .loopFor .., _, _, hk, h => by
    simp only [Cont.continueAt, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h; exact hk

theorem KPT.base {k : Cont} (h : KPT L u B k) : KPT L u B k.base := by
  induction k with
  | stop => exact h
  | endBlock bs k ih =>
    cases k with
    | stop => exact h
    | _ => exact ih h
  | seq _ k ih | loopWhile _ _ k ih | loopDo _ _ k ih | loopFor _ _ _ _ k ih | initRest _ _ _ k ih
  | initSlots _ _ _ k ih => exact ih h.2
  | endSwitch k ih => exact ih h
  | stmtExpr _ _ _ _ _ k ih => exact ih h.2.2.2.2

theorem KPT.addBase {b : BlockId} {k : Cont} (h : KPT L u B k) : KPT L u B (k.addBase b) := by
  induction k with
  | stop => exact h
  | endBlock bs k ih =>
    cases k with
    | stop => exact h
    | _ => exact ih h
  | seq _ k ih | loopWhile _ _ k ih | loopDo _ _ k ih | loopFor _ _ _ _ k ih | initRest _ _ _ k ih
  | initSlots _ _ _ k ih => exact ⟨h.1, ih h.2⟩
  | endSwitch k ih => exact ih h
  | stmtExpr _ _ _ _ _ k ih => exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, ih h.2.2.2.2⟩

/-- A `goto` inside statement expressions: the frame it continues in,
and the path to its target there. -/
theorem KPT.seekIn {l : String} : ∀ {k : Cont} {fs : List PathFrame} {t : Stmt} {f : Cont}, KPT L u B k →
    k.seekIn l = some (fs, t, f) → KPT L u B f ∧ PPT L u B fs t
  | .stop, _, _, _, _, h => by simp [Cont.seekIn] at h
  | .seq _ k, _, _, _, hk, h | .initRest _ _ _ k, _, _, _, hk, h | .initSlots _ _ _ k, _, _, _, hk, h
  | .loopWhile _ _ k, _, _, _, hk, h | .loopDo _ _ k, _, _, _, hk, h | .loopFor _ _ _ _ k, _, _, _, hk, h =>
    KPT.seekIn (k := k) hk.2 (by simpa [Cont.seekIn] using h)
  | .endBlock _ k, _, _, _, hk, h | .endSwitch k, _, _, _, hk, h =>
    KPT.seekIn (k := k) hk (by simpa [Cont.seekIn] using h)
  | .stmtExpr _ _ body _ _ k, _, _, _, hk, h => by
    simp only [Cont.seekIn] at h
    split at h
    · rename_i fs' t' hs
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact ⟨hk, seekList_ppt body hk.2.1 hs⟩
    · exact KPT.seekIn (k := k) hk.2.2.2.2 h

/-! ### Frames -/

theorem framePT_recordEv {stk : List C.Frame} (h : ∀ f ∈ stk, FramePT L f) (ev) :
    ∀ f ∈ recordEv stk ev, FramePT L f := by
  induction stk with
  | nil => simp [recordEv]
  | cons f stk ih =>
    rcases f with ⟨⟩ | ⟨⟩ | ⟨⟩ <;>
      simp only [recordEv, List.mem_cons, forall_eq_or_imp] at h ⊢
    · exact ⟨h.1, ih h.2⟩
    · exact ⟨h.1, h.2⟩
    · exact ⟨trivial, h.2⟩

theorem framePT_foldl {stk : List C.Frame} (h : ∀ f ∈ stk, FramePT L f) (evs : List C.Event) :
    ∀ f ∈ evs.foldl recordEv stk, FramePT L f := by
  induction evs generalizing stk with
  | nil => exact h
  | cons ev evs ih => exact ih (framePT_recordEv h ev)

/-! ### Calls -/

/-- A temporary added to an expression context keeps its `CPT`. -/
theorem cpt_addTmp {u : Nat} {B : FunctionBody} {b : C.BlockId} {c : C.ExprCont} (h : CPT L u B c) : CPT L u B (c.addTmp b) := by
  cases c <;> simp_all [C.ExprCont.addTmp, CPT]

/-- A block added to a continuation's base keeps its `KPT`. -/
theorem kpt_addBase {u : Nat} {B : FunctionBody} {b : C.BlockId} {k : C.Cont} (h : KPT L u B k) : KPT L u B (k.addBase b) := by
  induction k with
  | endBlock bs k ih => cases k <;> simp_all [C.Cont.addBase, KPT]
  | _ => simp_all [C.Cont.addBase, KPT]

/-- A call suspends its caller with a hole at the call's position, and
enters a body that has `StmtPT` (`BodiesPT`). -/
theorem pt_call {fl vo : Bool} {E log e c k} {a : C.Act} {stk m l s} (h : CallStep L E log e c k a stk m l s)
    (hB : BodiesPT L) (hAN : ∀ P ∈ L.units, Progress.AutoNoVol L.target P)
    (hi : Progress.SInvAt ⟨fl, vo, false⟩ L (.expr e c k a stk m)) (he : RPT L a.unit a.body e) (hc : CPT L a.unit a.body c) (hk : KPT L a.unit a.body k)
    (hf : ∀ f ∈ stk, FramePT L f) : StatePT L s := by
  cases h with
  | internal hp _ _ _ _ _ _ hdef _ _ _ _ _ _ hbp =>
    have hu := bindParams_unit hbp
    have hb := bindParams_body hbp
    refine ⟨?_, trivial, ?_⟩
    · rw [hu, hb]; exact hB _ _ _ _ hdef
    · simp only [List.mem_cons, forall_eq_or_imp]
      exact ⟨⟨pt_plug hp (fun _ => rpt_hole) he, hc, hk⟩, hf⟩
  | internalVol hp _ _ _ _ _ _ hdef _ _ _ _ _ _ hbp =>
    have hu := bindParams_unit hbp
    have hb := bindParams_body hbp
    refine ⟨?_, trivial, ?_⟩
    -- vol := false: generalised by c-2a-iii-2d (label 17)
    · rw [hu, hb]; exact stmtPT_volEntry (hB _ _ _ _ hdef) (Progress.def_noVolParam hAN hdef)
    · simp only [List.mem_cons, forall_eq_or_imp]
      exact ⟨⟨pt_plug hp (fun _ => rpt_hole) he, hc, hk⟩, hf⟩
  | internalMem hp _ _ _ _ _ _ hdef _ _ _ _ _ _ _ _ _ hbp =>
    have hu := bindParams_unit hbp
    have hb := bindParams_body hbp
    refine ⟨?_, trivial, ?_⟩
    · rw [hu, hb]; exact hB _ _ _ _ hdef
    · simp only [List.mem_cons, forall_eq_or_imp]
      exact ⟨⟨pt_plug hp (fun _ => rpt_hole) he, cpt_addTmp hc, kpt_addBase hk⟩, hf⟩
  -- No slice state calls a function whose result is in memory internally (`no_internalMem`).
  -- Depends on Q5: if the Quake lane admits internal memory-result calls (#1544), this case
  -- needs the `volEntry` handling, which is c-2a-iii-2d's, with labels 17–19.
  | internalMemVol hp _ _ _ _ _ _ _ _ hcmp _ _ _ hr => exact (no_internalMem hi hp hcmp hr).elim
  | internalVa hp _ _ _ _ _ _ hdef _ _ _ _ _ hbp =>
    have hu := bindParams_unit hbp
    have hb := bindParams_body hbp
    refine ⟨?_, trivial, ?_⟩
    · show StmtPT L _ _ _
      rw [hu, hb]
      split
      -- vol := false: generalised by c-2a-iii-2d (label 19)
      · exact stmtPT_volEntry (hB _ _ _ _ hdef) (Progress.def_noVolParam hAN hdef)
      · exact hB _ _ _ _ hdef
    · simp only [List.mem_cons, forall_eq_or_imp]
      exact ⟨⟨pt_plug hp (fun _ => rpt_hole) he, hc, hk⟩, hf⟩
  | external hp =>
    simp only [StatePT, List.mem_cons, forall_eq_or_imp]
    exact ⟨⟨pt_plug hp (fun _ => rpt_hole) he, hc, hk⟩, hf⟩
  | externalMem hp =>
    simp only [StatePT, List.mem_cons, forall_eq_or_imp]
    exact ⟨⟨pt_plug hp (fun _ => rpt_hole) he, cpt_addTmp hc, kpt_addBase hk⟩, hf⟩
  | placeRefused | placeMemRefused => trivial

/-! ### Every step -/

/-- **`StatePT` along every C step.** -/
theorem statePT_step {fl vo : Bool} {E log s l s'} (h : C.Step L E log s l s') (hB : BodiesPT L)
    (hAN : ∀ P ∈ L.units, Progress.AutoNoVol L.target P)
    (hi : Progress.SInvAt ⟨fl, vo, false⟩ L s) (hs : StatePT L s) : StatePT L s' := by
  cases h
  -- Statements.
  case nullSeq => exact ⟨hs.2.1.1 _ (List.mem_cons_self ..), ⟨fun s hs' => hs.2.1.1 s (List.mem_cons_of_mem _ hs'),
      hs.2.1.2⟩, hs.2.2⟩
  case nullSeqEnd | nullEnd | nullSwitch | initNil | initSlotsNil =>
    first
      | exact ⟨stmtPT_null, hs.2.1.2, hs.2.2⟩
      | exact ⟨stmtPT_null, hs.2.1, hs.2.2⟩
  case nullWhile | nullFor => exact ⟨hs.2.1.1, hs.2.1.2, hs.2.2⟩
  case nullDo =>
    exact ⟨rpt_src.2 (stmtPT_doWhile.1 hs.2.1.1).2, hs.2.1.1, hs.2.1.2, hs.2.2⟩
  case nullForStep =>
    exact ⟨rpt_src.2 (optPT_some.1 (stmtPT_for.1 hs.2.1.1).1.2), hs.2.1.1, hs.2.1.2, hs.2.2⟩
  case nullStop => exact ⟨trivial, hs.2.2⟩
  case exprS => exact ⟨rpt_src.2 (stmtPT_expr.1 hs.1), trivial, hs.2⟩
  case block ha =>
    simp only [StatePT, allocLocals_unit ha, allocLocals_body ha] at hs ⊢
    exact ⟨stmtPT_null, ⟨stmtPT_block.1 hs.1, hs.2.1⟩, hs.2.2⟩
  case initS | initAgg => exact ⟨stmtPT_null, ⟨stmtPT_init.1 hs.1, hs.2.1⟩, hs.2.2⟩
  case initStore | initStoreBF =>
    have hst := hs.2.1.1 _ (List.mem_cons_self ..)
    exact ⟨rpt_src.2 hst, trivial, ⟨fun st h => hs.2.1.1 st (List.mem_cons_of_mem _ h), hs.2.1.2⟩, hs.2.2⟩
  case initZero | initZeroVol | initString | initZeroBF =>
    first
      | exact ⟨stmtPT_null, ⟨fun st h => hs.2.1.1 st (List.mem_cons_of_mem _ h), hs.2.1.2⟩, hs.2.2⟩
      | exact ⟨stmtPT_null, ⟨fun st h => hs.2.1.1 st (List.mem_cons_of_mem _ h), hs.2.1.2⟩,
          framePT_recordEv hs.2.2 _⟩
  case initZeroSplit =>
    refine ⟨stmtPT_null, ⟨fun st h => ?_, hs.2.1.2⟩, hs.2.2⟩
    rcases List.mem_append.1 h with h | h
    · obtain ⟨_, -, rfl⟩ := List.mem_map.1 h; trivial
    · exact hs.2.1.1 st (List.mem_cons_of_mem _ h)
  case initSlotsSplit =>
    refine ⟨stmtPT_null, ⟨fun st h => ?_, hs.2.1.2⟩, hs.2.2⟩
    rcases List.mem_append.1 h with h | h
    · obtain ⟨_, -, rfl⟩ := List.mem_map.1 h; trivial
    · exact hs.2.1.1 st (List.mem_cons_of_mem _ h)
  case initEarly hsplit _ _ _ =>
    have hall : ∀ st ∈ _ :: _ :: _, StepPT L _ _ st := hs.2.1.1
    rw [hsplit] at hall
    refine ⟨rpt_src.2 (hall _ (List.mem_append_right _ (List.mem_cons_self ..)) : StepPT L _ _ (.store _ _)),
      ⟨fun sl hsl => ?_, hall _ (List.mem_append_right _ (List.mem_cons_self ..))⟩, hs.2.1.2, hs.2.2⟩
    simp only [List.mem_append, List.mem_map] at hsl
    rcases hsl with ⟨st, hst, rfl⟩ | ⟨st, hst, rfl⟩
    · exact hall st (List.mem_append_left _ hst)
    · exact hall st (List.mem_append_right _ (List.mem_cons_of_mem _ hst))
  case initSlotsEarly hsplit _ _ _ =>
    have hall : ∀ sl ∈ _ :: _ :: _, SlotPT L _ _ sl := hs.2.1.1
    rw [hsplit] at hall
    have he : SlotPT L _ _ (.step (.store _ _)) := hall _ (List.mem_append_right _ (List.mem_cons_self ..))
    refine ⟨rpt_src.2 he, ⟨fun sl hsl => ?_, he⟩, hs.2.1.2, hs.2.2⟩
    rcases List.mem_append.1 hsl with hsl | hsl
    · exact hall sl (List.mem_append_left _ hsl)
    · exact hall sl (List.mem_append_right _ (List.mem_cons_of_mem _ hsl))
  case initHoldV =>
    refine ⟨stmtPT_null, ⟨fun sl hsl => ?_, hs.2.2.1⟩, hs.2.2.2⟩
    rcases List.mem_append.1 hsl with hsl | hsl
    · exact hs.2.1.1 sl (List.mem_append_left _ hsl)
    · rcases List.mem_cons.1 hsl with rfl | hsl
      · exact hs.2.1.2
      · exact hs.2.1.1 sl (List.mem_append_right _ hsl)
  case initSlotsStep =>
    exact ⟨stmtPT_null, ⟨fun st h => by
      simp only [List.mem_singleton] at h; subst h; exact hs.2.1.1 _ (List.mem_cons_self ..),
      fun sl h => hs.2.1.1 sl (List.mem_cons_of_mem _ h), hs.2.1.2⟩, hs.2.2⟩
  case initSlotsHeld | initSlotsHeldBF =>
    exact ⟨rpt_val, trivial, ⟨fun sl h => hs.2.1.1 sl (List.mem_cons_of_mem _ h), hs.2.1.2⟩, hs.2.2⟩
  case iteS =>
    have h := stmtPT_ite.1 hs.1
    exact ⟨rpt_src.2 h.1.1, ⟨h.1.2, h.2⟩, hs.2⟩
  case whileS => exact ⟨rpt_src.2 (stmtPT_while.1 hs.1).1, hs.1, hs.2⟩
  case switchS => exact ⟨rpt_src.2 (stmtPT_switch.1 hs.1).1, (stmtPT_switch.1 hs.1).2, hs.2⟩
  case forS => exact ⟨rpt_src.2 (optPT_some.1 (stmtPT_for.1 hs.1).1.1), hs.1, hs.2⟩
  case doS => exact ⟨(stmtPT_doWhile.1 hs.1).1, ⟨hs.1, hs.2.1⟩, hs.2.2⟩
  case forNone => exact ⟨(stmtPT_for.1 hs.1).2, ⟨hs.1, hs.2.1⟩, hs.2.2⟩
  case breakS hb => exact ⟨stmtPT_null, hs.2.1.breakOut hb, hs.2.2⟩
  case continueS hb => exact ⟨stmtPT_null, hs.2.1.continueAt hb, hs.2.2⟩
  case retNone => exact ⟨hs.2.1, hs.2.2⟩
  case retSome => exact ⟨rpt_src.2 (optPT_some.1 (stmtPT_ret.1 hs.1)), trivial, hs.2⟩
  case labelS => exact ⟨stmtPT_label.1 hs.1, hs.2⟩
  case caseS => exact ⟨stmtPT_case.1 hs.1, hs.2⟩
  case defaultS => exact ⟨stmtPT_default.1 hs.1, hs.2⟩
  case vlaBoundS | vlaAllocS =>
    have he : ExprPT L _ _ _ := hs.1
    exact ⟨rpt_src.2 he, trivial, hs.2⟩
  case vlaExitS => exact ⟨hs.1, hs.2.1, hs.2.2⟩
  case gotoLeave =>
    obtain ⟨sym, hdef⟩ := hi.2.1.defn
    -- No volatile parameter (`AutoNoVol`, `def_noVolParam`), as the calls' entries above;
    -- generalised by c-2a-iii-2d.
    have hp := seek_ppt _ (stmtPT_entry (hB _ _ _ _ hdef) (Progress.def_noVolParam hAN hdef)) ‹seek _ _ = _›
    exact ⟨stmtPT_goto, (keptPart_eq_kpt ‹keptPart _ _ _ _ = _› hp hs.2.1.base).1, hs.2.2⟩
  case gotoS =>
    obtain ⟨sym, hdef⟩ := hi.2.1.defn
    -- No volatile parameter (`AutoNoVol`, `def_noVolParam`), as the calls' entries above;
    -- generalised by c-2a-iii-2d.
    have hp := seek_ppt _ (stmtPT_entry (hB _ _ _ _ hdef) (Progress.def_noVolParam hAN hdef)) ‹seek _ _ = _›
    have := keptPart_eq_kpt ‹keptPart _ _ _ _ = _› hp hs.2.1.base
    have hen := ‹Enter _ _ _ _ _ _ _ _›
    simp only [StatePT, enter_unit hen, enter_body hen]
    obtain ⟨hk', ht⟩ := enter_kpt hen this.2 this.1
    exact ⟨ht, hk', hs.2.2⟩
  case gotoInLeave =>
    obtain ⟨hk, hp⟩ := hs.2.1.seekIn ‹Cont.seekIn _ _ = _›
    exact ⟨stmtPT_goto, (keptPart_eq_kpt ‹keptPart _ _ _ _ = _› hp hk).1, hs.2.2⟩
  case gotoInS =>
    obtain ⟨hk, hp⟩ := hs.2.1.seekIn ‹Cont.seekIn _ _ = _›
    have := keptPart_eq_kpt ‹keptPart _ _ _ _ = _› hp hk
    have hen := ‹Enter _ _ _ _ _ _ _ _›
    simp only [StatePT, enter_unit hen, enter_body hen]
    obtain ⟨hk', ht⟩ := enter_kpt hen this.2 this.1
    exact ⟨ht, hk', hs.2.2⟩
  -- Expression contexts.
  case discardV | discardL | initBFV | initBFIndet | initV | initAggV | initIndet | initNullptr | pragmaS
    | vlaBoundV | vmDeclS | vmStaticS | vlaFreeS | switchSkip =>
    first
      | exact ⟨stmtPT_null, hs.2.2.1, hs.2.2.2⟩
      | exact ⟨stmtPT_null, hs.2.1, hs.2.2⟩
  case initVol => exact ⟨stmtPT_null, hs.2.2.1, framePT_recordEv hs.2.2.2 _⟩
  case vlaAllocV => exact ⟨stmtPT_null, hs.2.2.1, hs.2.2.2⟩
  case iteV =>
    split
    · exact ⟨hs.2.1.1, hs.2.2.1, hs.2.2.2⟩
    · exact ⟨hs.2.1.2, hs.2.2.1, hs.2.2.2⟩
  case whileV =>
    split
    · exact ⟨(stmtPT_while.1 hs.2.1).2, ⟨hs.2.1, hs.2.2.1⟩, hs.2.2.2⟩
    · exact ⟨stmtPT_null, hs.2.2.1, hs.2.2.2⟩
  case doV =>
    split
    · exact ⟨hs.2.1, hs.2.2.1, hs.2.2.2⟩
    · exact ⟨stmtPT_null, hs.2.2.1, hs.2.2.2⟩
  case forV =>
    split
    · exact ⟨(stmtPT_for.1 hs.2.1).2, ⟨hs.2.1, hs.2.2.1⟩, hs.2.2.2⟩
    · exact ⟨stmtPT_null, hs.2.2.1, hs.2.2.2⟩
  case forStepV => exact ⟨hs.2.1, hs.2.2.1, hs.2.2.2⟩
  case switchV hsel hen =>
    have hu := enter_unit hen
    simp only [StatePT, hu, enter_body hen]
    obtain ⟨hk', ht⟩ := enter_kpt hen (selectCase_ppt hs.2.1 hsel) hs.2.2.1
    exact ⟨ht, hk', hs.2.2.2⟩
  case retV => exact ⟨hs.2.2.1, hs.2.2.2⟩
  -- Expression steps.
  case exprStep hp hr => exact ⟨pt_plugRed hp (pt_red hr) hs.1, hs.2⟩
  case alloca hp _ =>
    exact ⟨pt_plugRet hp (fun _ => rpt_val) hs.1, hs.2.1, hs.2.2.1.addBase, hs.2.2.2⟩
  case call => exact pt_call ‹CallStep _ _ _ _ _ _ _ _ _ _ _› hB hAN hi hs.1 hs.2.1 hs.2.2.1 hs.2.2.2
  case vol hp hv => exact ⟨pt_plug hp (fun _ => pt_volStep hv) hs.1, hs.2.1, hs.2.2.1, framePT_recordEv hs.2.2.2 _⟩
  case atomic hp _ ha _ _ => exact ⟨pt_plugRet hp (fun _ => pt_atomicStep ha) hs.1, hs.2⟩
  case atomicVol hp hv _ =>
    exact ⟨pt_plugRet hp (fun _ => pt_atomicVolStep hv) hs.1, hs.2.1, hs.2.2.1, framePT_recordEv hs.2.2.2 _⟩
  case volRMW hp hv _ _ =>
    exact ⟨pt_plug hp.plug (fun _ => pt_volRMW hv) hs.1, hs.2.1, hs.2.2.1, framePT_foldl hs.2.2.2 _⟩
  -- Statement expressions.
  case stmtExprS hp ha _ =>
    have hsrc := rpt_src.1 (RPT.of_plug hp hs.1)
    obtain ⟨hbody, hv⟩ := exprPT_stmtExpr hsrc
    simp only [StatePT, allocLocals_unit ha, allocLocals_body ha]
    exact ⟨stmtPT_null, ⟨hbody, hv, hbody, pt_plug hp (fun _ => rpt_hole) hs.1, hs.2.1, hs.2.2.1⟩, hs.2.2.2⟩
  case stmtExprEnd =>
    exact ⟨rpt_src.2 (optPT_some.1 hs.2.1.1), trivial, hs.2.1, hs.2.2⟩
  case stmtExprVal | stmtExprLoc | stmtExprVoid =>
    have hp := ‹Plug _ _ _ _›
    first
      | exact ⟨pt_plug hp (fun _ => rpt_val) hs.2.2.1.2.2.1, hs.2.2.1.2.2.2.1, hs.2.2.1.2.2.2.2, hs.2.2.2⟩
      | exact ⟨pt_plug hp (fun _ => rpt_loc) hs.2.2.1.2.2.1, hs.2.2.1.2.2.2.1, hs.2.2.1.2.2.2.2, hs.2.2.2⟩
      | exact ⟨pt_plug hp (fun _ => rpt_val) hs.2.1.2.2.1, hs.2.1.2.2.2.1, hs.2.1.2.2.2.2, hs.2.2⟩
  -- Returns.
  case retInternal | retInternalMem | retInternalMemMissing =>
    have hp := ‹PlugRet _ _ _ _›
    simp only [StatePT, FramePT, List.mem_cons, forall_eq_or_imp] at hs ⊢
    exact ⟨pt_plugRet hp (fun _ => rpt_val) hs.2.1.1, hs.2.1.2.1, hs.2.1.2.2, hs.2.2⟩
  case extRet =>
    have hp := ‹PlugRet _ _ _ _›
    simp only [StatePT, FramePT, List.mem_cons, forall_eq_or_imp] at hs ⊢
    exact ⟨pt_plugRet hp (fun _ => rpt_val) hs.1.1, hs.1.2.1, hs.1.2.2, hs.2⟩
  case retOut | retOutMem | retOutMemMissing => exact framePT_recordEv hs.2 _
  -- Calls in.
  case callIn ht _ _ _ _ hbp _ | callInVol ht _ _ _ _ hbp _ =>
    obtain ⟨_, _, _, -, -, -, -, -, hdef, -⟩ := ht
    have hu := bindParams_unit hbp
    have hb := bindParams_body hbp
    refine ⟨?_, trivial, framePT_recordEv hs _⟩
    rw [hu, hb]
    first
      | exact hB _ _ _ _ hdef
      -- vol := false: generalised by c-2a-iii-2d (label 18)
      | exact stmtPT_volEntry (hB _ _ _ _ hdef) (Progress.def_noVolParam hAN hdef)
  case envIdle | asmIdle => exact hs
  case envStep =>
    simp only [StatePT, FramePT, List.mem_cons, forall_eq_or_imp] at hs ⊢
    exact hs
  case emitCons => exact hs
  case emitNil => exact hs
  -- Inline assembly: outside the slice.
  case asmS hj =>
    refine ⟨rpt_src.2 ?_, trivial, hs.2⟩
    have hh : StmtPT L _ _ (.asm _ _ _) := hs.1
    simp only [StmtPT, stmtMems, stmtRefs, stmtReads, SrcPT.append_iff] at hh
    rcases List.mem_append.1 (List.mem_of_getElem? hj) with he | he
    · exact exprPT_of_arr hh.1 he
    · exact exprPT_of_arr hh.2 he
  case asmNext | asmEnter =>
    simp [Progress.SInvAt, Progress.GoodCAt, Progress.RetMemAt] at hi
  case asmS0 =>
    simp only [StatePT, FramePT, List.mem_cons, forall_eq_or_imp]
    exact ⟨trivial, framePT_recordEv hs.2.2 _⟩
  case asmRet | asmStep =>
    exact (hi.2.2 _ (List.mem_cons_self ..)).elim
  -- No slice state has temporaries (`GoodCAt`).
  case tmpsEnd =>
    obtain ⟨-, -, P, B, -, -, -, -, hc, -⟩ := hi
    rcases hc with hc | hc <;> simp [Progress.GoodCAt, Progress.RetMemAt] at hc
  all_goals first
    | trivial
    | exact hs

end VerifiedCC.Proof.Lower
