/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.SimStmtExpr
import VerifiedCC.Proof.Lower.SwitchEnter
import VerifiedCC.Proof.Lower.GotoLabels
import VerifiedCC.Proof.Progress.Goto

/-!
# Step lemmas: labels and `goto`

A label: both go on with the labelled statement (`label_run`).

`goto l`: the lowered `goto` jumps to the lowering of C's target, along
related paths (`lowS_seek`). Its continuation's base is the parameters'
scope, as C's is the parameters' block (`lowK_base`, from C's invariant
`GoodK`); the instances of a scope are the blocks of the objects of the
block it lowers (`SlotR`), so `Lc.keptOf` is `C.keptOf` (`keptOf_eq`)
and `Lc.keptPart` keeps the lowering of what `C.keptPart` keeps, with the
same rest of the path (`keptR`). Then both leave the same blocks, or both
enter the rest of the path (`enterR`, `enterR_c`), as `goto_run` shows.

Owner: lane B.
-/

namespace VerifiedCC.Proof.Lower

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.IR VerifiedCC.Compile VerifiedCC.Compile.Lower
open VerifiedCC.Sem VerifiedCC.C.Mem VerifiedCC.Proof.CStep

variable {ps : List Program} [Profiles ps] {us : List Lc.Unit} {E : C.EnvSpec} {fl : Bool} {log : List C.Event}

/-- **A label**: both go on with the labelled statement. -/
theorem label_run {EM : EMatch} {log i S K a' stk' m' lb t k a stk m l t' P X n₀ b n₁ lN L B}
    (hA : ActRAt fl ps us P a a') (hX : X.E = (funcCtx Target.x86_64_linux P a.body).E)
    (hV : X.vars = funcVars a.body) (ht : LowSAt fl X t n₀ b n₁) (hk : LowKAt fl X k L B)
    (hc : cfg S K = (.label lN b :: L, B)) (hm : MemEq m m') (hstk : StkRAt EM ps us fl stk stk')
    (hd : DstChain a'.fn.sig.ret stk') (hn : ¬ Stutter S K) (h : Lc.Step us E log (.stmt S K a' stk' m') l t') :
    ReachAt fl EM ps us E i (.stmt (.label lb t) k a stk m, log) l t' := by
  obtain ⟨rfl, hK⟩ := head_of_cfg hn hc
  cases h
  exact reach_step .labelS (.stmt (i := meas b K) hA hX hV (.run ht hk (by rw [cfg, hK]) hm) (Nat.le_refl _) hstk hd)

/-- The base of a continuation is that of its boundary. -/
theorem base_kflat : ∀ K : Lc.Cont, K.base = (kflat K).2.base
  | .seq _ k => by rw [Lc.Cont.base, base_kflat k]; rfl
  | .stop | .block _ | .loop _ _ | .scope _ _ => rfl

theorem lowK_stop {X L B} (h : LowKAt fl X .stop L B) : B = .stop := by
  cases h; rfl

/-- **The base of a lowered continuation**: the parameters' scope, as C's
is the parameters' block. -/
theorem lowK_base {X k L B} (h : LowKAt fl X k L B) {bs : List Nat} (hk : k.base = .endBlock bs .stop) :
    B.base = .scope bs .stop := by
  induction h generalizing bs with
  | stop => simp [C.Cont.base] at hk
  | seq _ _ ih => exact ih hk
  | @endBlock X' bs₀ k K hk' ih =>
    cases k with
    | stop =>
      simp only [C.Cont.base, C.Cont.endBlock.injEq, and_true] at hk; subst hk
      have h₁ : K.base = .stop := by rw [base_kflat, lowK_stop hk']; rfl
      simp only [Lc.Cont.base, h₁]
    | _ =>
      have h₁ : K.base = .scope bs .stop := by rw [base_kflat]; exact ih hk
      simp only [Lc.Cont.base, h₁]
  | @loopWhile _ _ _ _ _ _ _ _ _ K K₀ _ _ _ hK₀ ih | @loopDo _ _ _ _ _ _ _ _ _ K K₀ _ _ _ hK₀ ih
  | @loopForTest _ _ _ _ _ _ _ _ _ _ _ _ K K₀ _ _ _ _ _ hK₀ ih
  | @loopForNone _ _ _ _ _ _ _ _ _ K K₀ _ _ _ _ hK₀ ih =>
    show K₀.base = _
    rw [base_kflat K₀, hK₀]; show K.base = _; rw [base_kflat]; exact ih hk
  | @endSwitch _ _ K _ ih =>
    show K.base = _
    rw [base_kflat]; exact ih hk
  | stmtExpr _ ih => exact ih hk

/-- The instances of the slots of a block's lowered scope are the blocks
of its objects. -/
theorem keptOf_eq {slotOf : String → Option SlotId} {a : C.Act} {a' : Lc.Act} (hr : SlotR slotOf a'.slots a.locals)
    (keep : List Nat) :
    ∀ {xs : List String} {ss : List SlotId}, xs.map slotOf = ss.map some → Lc.keptOf a' keep ss = C.keptOf a keep xs
  | [], [], _ => rfl
  | [], _ :: _, h | _ :: _, [], h => by cases h
  | x :: xs, s :: ss, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    have ih := keptOf_eq hr keep h.2
    simp only [Lc.keptOf, C.keptOf, List.mapM_cons] at ih ⊢
    rw [hr x s h.1, ih]
    cases a.locals x <;> rfl

/-- **What the lowered `goto` keeps** is the lowering of what C's keeps,
with the same rest of the path. -/
theorem keptR {X : SCtx} {fs : List C.PathFrame} {fs' : List Lc.PathFrame} {Y : SCtx} (hp : PathRAt fl X fs fs' Y) :
    ∀ {a : C.Act} {a' : Lc.Act} {keep : List Nat} {k : C.Cont} {K : Lc.Cont} {k₁ : C.Cont}
      {rest : List C.PathFrame},
      SlotR X.E.slotOf a'.slots a.locals → LowKAt fl X k (kflat K).1 (kflat K).2 →
      C.keptPart a keep fs k = (k₁, rest) →
      ∃ K₁ rest' X₁, Lc.keptPart a' keep fs' K = (K₁, rest') ∧ LowKAt fl X₁ k₁ (kflat K₁).1 (kflat K₁).2 ∧
        PathRAt fl X₁ rest rest' Y ∧ X₁.E = X.E ∧ X₁.vars = X.vars := by
  induction hp with
  | nil =>
    intro a a' keep k K k₁ rest _ hk h
    simp only [C.keptPart, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨K, [], _, rfl, hk, .nil, rfl, rfl⟩
  | @last X₀ _ _ _ _ ih =>
    intro a a' keep k K k₁ rest hr hk h
    have hk' : LowKAt fl X₀ (.seq [] k) (kflat K).1 (kflat K).2 := by
      simpa using LowKAt.seq (LowSLAt.nil (n := 0)) hk
    exact ih hr hk' h
  | @seq X₀ rest₀ _ st sts _ _ _ _ hsl _ ih =>
    intro a a' keep k K k₁ rest hr hk h
    have hk' : LowKAt fl X₀ (.seq rest₀ k) (kflat (.seq (seqList (st :: sts)) K)).1
        (kflat (.seq (seqList (st :: sts)) K)).2 := by
      simp only [kflat, flatS_seqList]; exact .seq hsl hk
    exact ih hr hk' h
  | @block X₀ xs ss fs₀ fs₀' _ hxs hp ih =>
    intro a a' keep k K k₁ rest hr hk h
    simp only [C.keptPart] at h
    have he := keptOf_eq hr keep hxs
    cases hkb : C.keptOf a keep xs with
    | none =>
      rw [hkb] at h
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨K, .scope ss :: fs₀', X₀, ?_, hk, .block hxs hp, rfl, rfl⟩
      simp only [Lc.keptPart, he, hkb]
    | some bs =>
      rw [hkb] at h
      obtain ⟨K₁, rest', X₁, h₁, h₂⟩ := ih (K := .scope bs K) hr (.endBlock hk) h
      exact ⟨K₁, rest', X₁, by simp only [Lc.keptPart, he, hkb]; exact h₁, h₂⟩
  | loopWhile ht hb _ ih =>
    intro a a' keep k K k₁ rest hr hk h
    obtain ⟨K₁, rest', X₁, h₁, h₂, h₃, h₄, h₅⟩ := ih (K := .block (.loop _ K)) hr (.loopWhile hk ht hb rfl) h
    exact ⟨K₁, rest', X₁, h₁, h₂, h₃, h₄, h₅⟩
  | @loopDo _ _ _ _ b _ test _ _ _ _ hb ht _ ih =>
    intro a a' keep k K k₁ rest hr hk h
    obtain ⟨K₁, rest', X₁, h₁, h₂, h₃, h₄, h₅⟩ :=
      ih (K := .block (.seq test (.loop (.seq (.block b) test) K))) hr (.loopDo hk hb ht (by simp [kflat])) h
    exact ⟨K₁, rest', X₁, h₁, h₂, h₃, h₄, h₅⟩
  | @loopForTest _ _ _ _ _ test _ b _ st _ _ _ _ _ ht hb hs _ ih =>
    intro a a' keep k K k₁ rest hr hk h
    obtain ⟨K₁, rest', X₁, h₁, h₂, h₃, h₄, h₅⟩ :=
      ih (K := .block (.seq st (.loop (.seq test (.seq (.block b) st)) K))) hr (.loopForTest hk ht hb hs (by simp [kflat])) h
    exact ⟨K₁, rest', X₁, h₁, h₂, h₃, h₄, h₅⟩
  | @loopForNone _ _ _ _ b _ st _ _ _ _ _ hb hs _ ih =>
    intro a a' keep k K k₁ rest hr hk h
    obtain ⟨K₁, rest', X₁, h₁, h₂, h₃, h₄, h₅⟩ :=
      ih (K := .block (.seq st (.loop (.seq .skip (.seq (.block b) st)) K))) hr (.loopForNone hk hb hs (by simp [kflat])) h
    exact ⟨K₁, rest', X₁, h₁, h₂, h₃, h₄, h₅⟩
  | switch _ ih =>
    intro a a' keep k K k₁ rest hr hk h
    obtain ⟨K₁, rest', X₁, h₁, h₂, h₃, h₄, h₅⟩ := ih (K := .block K) hr (.endSwitch hk) h
    exact ⟨K₁, rest', X₁, h₁, h₂, h₃, h₄, h₅⟩

/-- **`goto`**: the lowered `goto` leaves the blocks C's leaves, or enters
the scopes of the blocks C's enters, or both are undefined. -/
theorem goto_run {vo : Bool} (hS : SettingAt fl vo ps us) {EM : EMatch} {log i S K a' stk' m' lb k a stk m l t' P X lN path L B}
    (hA : ActRAt fl ps us P a a') (hX : X.E = (funcCtx Target.x86_64_linux P a.body).E)
    (hV : X.vars = funcVars a.body) (hl : X.lab lb = some lN) (hk : LowKAt fl X k L B)
    (hc : cfg S K = (.goto lN path :: L, B)) (hm : MemEq m m') (hstk : StkRAt EM ps us fl stk stk')
    (hd : DstChain a'.fn.sig.ret stk') (hinv : InvAt fl vo ps (.stmt (.goto lb) k a stk m)) (hn : ¬ Stutter S K)
    (h : Lc.Step us E log (.stmt S K a' stk' m') l t') :
    ReachAt fl EM ps us E i (.stmt (.goto lb) k a stk m, log) l t' := by
  obtain ⟨rfl, hK⟩ := head_of_cfg hn hc
  have hk' : LowKAt fl X k (kflat K).1 (kflat K).2 := by rw [hK]; exact hk
  obtain ⟨hmo, hact, P₀, B₀, hP, hg, hkg⟩ := hinv.sinv
  have hkG : Progress.GoodKAt ⟨fl, vo, false⟩ P₀ a B₀ k := by
    rcases hkg with hkg | ⟨-, hs⟩
    · exact hkg
    · cases hs
  -- C's target, and the lowered one.
  obtain ⟨⟨fs, t⟩, hseek⟩ := Option.isSome_iff_exists.1 (Progress.seek_label _ hg.goto_label)
  -- The intake's definitions have no volatile parameter (`Progress.def_noVolParam`, of
  -- `SettingAt.autoNoVol`), so the
  -- body is entered by itself, not by `C.volEntry` (`LowEntryAt.noVol`).
  -- vol := false: generalised by c-2a-iii-2d
  obtain ⟨_, hdef⟩ := hact.defn
  have hnv := Progress.def_noVolParam hS.autoNoVol hdef
  obtain ⟨_, Sb, nn, hlow, hsk⟩ := func_body_seek hA.fn hnv
  -- C's `goto` rules seek in the statement the function runs (`Progress.entryS`), its body here.
  have hseekE : C.seek (.label lb) (Progress.entryS a.body) = some (fs, t) := by
    rw [Progress.entryS_of_noVol hnv]; exact hseek
  have hxl : (funcCtx Target.x86_64_linux P a.body).lab lb = some lN := by
    show (funcCtx Target.x86_64_linux P a.body).E.lab lb = some lN
    rw [← hX]; exact hl
  have hsr := lowS_seek (swJ_label (X := funcCtx Target.x86_64_linux P a.body) (L := labs a.body.body) rfl hxl)
    hlow rfl
  rw [← hsk] at hsr
  rw [hseek] at hsr
  cases hls : Lc.seek (.label lN) a'.fn.body with
  | none => rw [hls] at hsr; exact hsr.elim
  | some q =>
  obtain ⟨fs', t₀⟩ := q
  rw [hls] at hsr
  obtain ⟨Y, n₁, n₂, hp, ht⟩ := hsr
  -- The bases, and the kept parts.
  obtain ⟨bs, hbase, -, -⟩ := Progress.GoodKAt.base hkG
  have hKb : K.base = .scope bs .stop := by rw [base_kflat]; exact lowK_base hk' hbase
  have hsc : k.scopes = K.scopes := by rw [lowK_scopes hk', ← scopes_kflat]
  cases hkp : C.keptPart a k.scopes fs k.base with
  | mk k₁ rest =>
  have hk₀ : LowKAt fl (funcCtx Target.x86_64_linux P a.body) (.endBlock bs .stop)
      (kflat (.scope bs .stop)).1 (kflat (.scope bs .stop)).2 := .endBlock (.stop rfl rfl)
  rw [hbase] at hkp
  obtain ⟨K₁, rest', X₁, hkp', hk₁, hp₁, hE₁, hV₁⟩ := keptR hp hA.slots hk₀ hkp
  rw [← hbase] at hkp
  rw [← hKb, hsc] at hkp'
  have hsc₁ : k₁.scopes = K₁.scopes := by rw [lowK_scopes hk₁, ← scopes_kflat]
  have hX₁ : X₁.E = X.E := by rw [hE₁, hX]
  have hok : SlotsOK (srcL ps).target ((srcL ps).comps a.unit) ((srcL ps).enums a.unit) X₁.E.slotOf a'.fn.slots a := by
    rw [hS.units.target, hE₁, CStep.comps_of_unit hA.prog, CStep.enums_of_unit hA.prog]; exact hA.ok
  have hr : SlotR X₁.E.slotOf a'.slots a.locals := by rw [hE₁]; exact hA.slots
  have hsz := Progress.goto_sized hS.units hmo hact hP hkG hseekE hkp
  cases h with
  | gotoLeave hs' hkp'' hleave =>
    rw [hls] at hs'; cases hs'
    rw [hkp'] at hkp''; cases hkp''
    rw [← hsc, ← hsc₁] at hleave ⊢
    exact reach_step (.gotoLeave hseekE hkp hleave)
      (.stmt (X := X₁) (i := meas (.goto lN path) K₁) hA (hX₁.trans hX) (by rw [hV₁]; try rfl)
        (.run (LowSAt.goto (path := path) (n := 0) (by show X₁.E.lab lb = _; rw [hX₁]; exact hl)) hk₁ (by simp [cfg, flatS])
          (hm.freeAll _).2) (Nat.le_refl _) hstk hd)
  | @gotoS _ _ _ _ _ _ _ _ _ _ a₂' _ _ hs' hkp'' hall hen =>
    rw [hls] at hs'; cases hs'
    rw [hkp'] at hkp''; cases hkp''
    rw [← hsc, ← hsc₁] at hall
    obtain ⟨a₂, m₂, k₂, heC, hr₂, hfn, hbd, hu, hm₂, hk₂⟩ :=
      enterR (L := srcL ps) hp₁ ⟨hA.declTy, hok⟩ hr (fun xs h y hy => (hsz xs h y hy).imp fun _ h => h.1) hm hk₁ hen
    have ha₂ := lc_enter_act hen
    have hA₂ : ActRAt fl ps us P a₂ a₂' := by
      rw [ha₂]
      exact hA.alloc (by rw [← hE₁]; exact hr₂) hfn hbd hu (enter_va heC) (C.enter_resDest heC)
    have hd₂ : DstChain a₂'.fn.sig.ret stk' := by rw [ha₂]; exact hd
    exact reach_step (.gotoS hseekE hkp hall heC)
      (.stmt hA₂ (by rw [(PathRAt.ctx hp₁).1, hE₁, hbd]) (by rw [(PathRAt.ctx hp₁).2.1, hV₁, hbd]; try rfl)
        (.run ht hk₂ rfl hm₂) (Nat.le_refl _) hstk hd₂)
  | gotoUB hs' hkp'' hall _ hno =>
    rw [hls] at hs'; cases hs'
    rw [hkp'] at hkp''; cases hkp''
    rw [← hsc, ← hsc₁] at hall
    have hnoC : ¬ ∃ a₂ m₂ k₂, C.Enter (srcL ps) a m rest k₁ a₂ m₂ k₂ := by
      rintro ⟨a₂, m₂, k₂, heC⟩
      exact hno (enterR_c (K := K₁) hp₁ ⟨hA.declTy, hok⟩ hm heC)
    exact reach_wrong (.gotoUB hseekE hkp hall hsz hnoC)

end VerifiedCC.Proof.Lower
