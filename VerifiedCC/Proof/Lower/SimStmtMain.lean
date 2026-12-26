/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.SimStmtBlock
import VerifiedCC.Proof.Lower.SimStmtGoto
import VerifiedCC.Proof.Lower.SimRetMem

import VerifiedCC.Proof.Lower.VlaTyped
import VerifiedCC.Proof.Lower.MemLv
/-!
# The statement step lemmas

**`stmt_reach`**: every step of the target from a state matched to a C
statement is matched (`Reach`), by recursion on C's measure (`CMeas`)
through C's silent statement steps and the expression match's hand-offs
(`StmtIH`), from the step lemmas of `SimStmt*.lean`, of the expression
match (`ExprFacts`), of calls (`CallH`) and of the start of a zero
initialisation (`ZeroH`).

Owner: lane A (`Lower.correct`).
-/

namespace VerifiedCC.Proof.Lower

variable {mem : Bool}

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.IR VerifiedCC.Compile VerifiedCC.Compile.Lower
open VerifiedCC.Sem VerifiedCC.C.Mem VerifiedCC.Proof.CStep

variable {ps : List Program} [Profiles ps] {us : List Lc.Unit} {E : C.EnvSpec} {fl : Bool}

/-- **The start of a zero initialisation**: C zero-initialises the
subobject (`C.Step.initZero`); for the lowered code of the step and its
run see `OffR`, `ZeroL` and `ZeroRunS`. -/
def ZeroSubHAt (F : Progress.Flags) (ps : List Program) [Profiles ps] (us : List Lc.Unit) (E : C.EnvSpec) : Prop :=
  ∀ {log : List C.Event} {a' : Lc.Act} {X : SCtx} {P s b ty path rest k a stk m m' off sty kk es co base n n₁ cs n₂},
    ActRAt F.fl ps us P a a' → X.E = (funcCtx Target.x86_64_linux P a.body).E → (a'.ctx us).slot s = some b →
    InvAt F ps (.stmt .null (.initRest b ty (.zero path :: rest) k) a stk m) → MemEq m m' →
    C.subobject X.E.T X.E.P.composites X.E.P.enums ty path.toList = some (off, sty) → ZeroSize X.E.T X.E.P.composites X.E.P.enums sty kk es →
    OffR (.slot s) off n co base n₁ → ZeroL base es kk n₁ cs n₂ →
    ∃ m₂, C.Step (srcL ps) E log (.stmt .null (.initRest b ty (.zero path :: rest) k) a stk m) none
      (.stmt .null (.initRest b ty rest k) a stk m₂) ∧
      ∀ code B S K, cfg S K = (co ++ cs ++ code, B) → ∃ N, ZeroRunS (a'.ctx us) (code, B) m₂ N S K a'.temps m'

/-- `ZeroSubHAt` without the floats slice. -/
abbrev ZeroSubH := ZeroSubHAt ⟨false, false, false, false, false⟩

/-- **The start of the initialisation of a structure or union**: C
zeroes the whole object (`C.Step.initAgg`), and the lowered zeroing of it
(`C.initPre`) runs to C's memory (`ZeroRunS`). -/
def ZeroAggHAt (F : Progress.Flags) (ps : List Program) [Profiles ps] (us : List Lc.Unit) (E : C.EnvSpec) : Prop :=
  ∀ {log : List C.Event} {a' : Lc.Act} {X : SCtx} {P s b x lv steps k a stk m m' kk es co base n n₁ cs n₂},
    ActRAt F.fl ps us P a a' → X.E = (funcCtx Target.x86_64_linux P a.body).E → X.vars = funcVars a.body →
    (a'.ctx us).slot s = some b → a.locals x = some b → X.vars.find? (·.name == x) = some lv →
    InvAt F ps (.stmt (.init x steps) k a stk m) → C.holdsComp lv.type.ty = true → MemEq m m' →
    ZeroSize X.E.T X.E.P.composites X.E.P.enums lv.type kk es → OffR (.slot s) 0 n co base n₁ → ZeroL base es kk n₁ cs n₂ →
    ∃ m₂, C.Step (srcL ps) E log (.stmt (.init x steps) k a stk m) none
      (.stmt .null (.initRest b lv.type steps.toList k) a stk m₂) ∧
      ∀ code B S K, cfg S K = (co ++ cs ++ code, B) → ∃ N, ZeroRunS (a'.ctx us) (code, B) m₂ N S K a'.temps m'

/-- `ZeroAggHAt` without the floats slice. -/
abbrev ZeroAggH := ZeroAggHAt ⟨false, false, false, false, false⟩

/-- **The start of a run of zero initialisations** of adjacent subobjects
lowered as one loop (`LowIs.zrun`): C zero-initialises each subobject of
the run (`C.Step.initZero`, one step each), and the lowered loop runs to
C's memory (`ZeroRunS`). -/
def ZeroRunHAt (F : Progress.Flags) (ps : List Program) [Profiles ps] (us : List Lc.Unit) (E : C.EnvSpec) : Prop :=
  ∀ {log : List C.Event} {a' : Lc.Act} {X : SCtx}
    {P s b ty path zs rest k a stk m m' off sty kk es K co base n n₁ cs n₂},
    ActRAt F.fl ps us P a a' → X.E = (funcCtx Target.x86_64_linux P a.body).E → (a'.ctx us).slot s = some b →
    InvAt F ps (.stmt .null (.initRest b ty (.zero path :: (zs ++ rest)) k) a stk m) → MemEq m m' →
    C.subobject X.E.T X.E.P.composites X.E.P.enums ty path.toList = some (off, sty) → ZeroSize X.E.T X.E.P.composites X.E.P.enums sty kk es →
    ZRun X ty (off + kk * es) es zs K → OffR (.slot s) off n co base n₁ → ZeroL base es (kk + K) n₁ cs n₂ →
    ∃ m₂, Plus (C.openLTS (srcL ps) E) (.stmt .null (.initRest b ty (.zero path :: (zs ++ rest)) k) a stk m, log) []
        (.stmt .null (.initRest b ty rest k) a stk m₂, log) ∧
      InvAt F ps (.stmt .null (.initRest b ty rest k) a stk m₂) ∧
      ∀ code B S K, cfg S K = (co ++ cs ++ code, B) → ∃ N, ZeroRunS (a'.ctx us) (code, B) m₂ N S K a'.temps m'

/-- `ZeroRunHAt` without the floats slice. -/
abbrev ZeroRunH := ZeroRunHAt ⟨false, false, false, false, false⟩

/-- **The start of a string step** (the strings slice): C initialises the
array from the literal's units (`C.Step.initString`); for the lowered
code of the step and its run see `StrSt`, `StrFill` and `ZeroRunS`. -/
def StrHAt (F : Progress.Flags) (ps : List Program) [Profiles ps] (us : List Lc.Unit) (E : C.EnvSpec) : Prop :=
  ∀ {log : List C.Event} {a' : Lc.Act} {X : SCtx}
    {P s b ty path units count rest k a stk m m' off sty kk N n cs n₁ cf n₂},
    ActRAt F.fl ps us P a a' → X.E = (funcCtx Target.x86_64_linux P a.body).E → (a'.ctx us).slot s = some b →
    InvAt F ps (.stmt .null (.initRest b ty (.string path units count :: rest) k) a stk m) → MemEq m m' →
    C.subobject X.E.T X.E.P.composites X.E.P.enums ty path.toList = some (off, sty) → strArr? sty.ty = some (kk, N) →
    StrSt s off (strData (C.unitSize X.E.T kk) units count) n cs n₁ →
    StrFill s (off + count * C.unitSize X.E.T kk) (C.unitSize X.E.T kk) count N n₁ cf n₂ →
    ∃ m₂, C.Step (srcL ps) E log (.stmt .null (.initRest b ty (.string path units count :: rest) k) a stk m) none
      (.stmt .null (.initRest b ty rest k) a stk m₂) ∧
      ∀ code B S K, cfg S K = (cs ++ cf ++ code, B) → ∃ N, ZeroRunS (a'.ctx us) (code, B) m₂ N S K a'.temps m'

/-- `StrHAt` without the floats slice. -/
abbrev StrH := StrHAt ⟨false, false, false, false, false⟩

/-- The zero initialisations: of a subobject, the whole-object prefill
(see `ZeroAggH` and `C.holdsComp`), and of a run of adjacent
subobjects; and the
string steps, whose lowering ends in a zero fill when elements remain
after the copied units (C17 6.7.9p21). -/
def ZeroHAt (F : Progress.Flags) (ps : List Program) [Profiles ps] (us : List Lc.Unit) (E : C.EnvSpec) : Prop :=
  ZeroSubHAt F ps us E ∧ ZeroAggHAt F ps us E ∧ ZeroRunHAt F ps us E ∧ StrHAt F ps us E

/-- `ZeroHAt` without the floats slice. -/
abbrev ZeroH := ZeroHAt ⟨false, false, false, false, false⟩

theorem zeroL_atoms {base : Expr .ptr} {es : Nat} {kk n cs n'} (h : ZeroL base es kk n cs n') : Atoms cs := by
  cases h <;> rfl

theorem strSt_atoms {s : SlotId} {off bs n cs n'} (h : StrSt s off bs n cs n') : Atoms cs := by
  induction h with
  | nil => exact .nil
  | cons _ _ ho _ ih => exact ((offR_atoms ho).append (.instr _)).append ih

theorem strFill_atoms {s : SlotId} {o w count N n cs n'} (h : StrFill s o w count N n cs n') : Atoms cs := by
  cases h with
  | none => exact .nil
  | some _ ho hz => exact (offR_atoms ho).append (zeroL_atoms hz)

/-- A silent C step first: what the target step reaches, from any index. -/
theorem Reach.prepend_step {EM : EMatch} {i i' : Nat} {log : List C.Event} {s₀ s : C.State} {l t'}
    (h : C.Step (srcL ps) E log s₀ none s) (hr : ReachAt fl EM ps us E i' (s, log) l t') :
    ReachAt fl EM ps us E i (s₀, log) l t' := by
  rcases hr with hb | ⟨i'', s', hp | ⟨hp, -⟩, hr⟩
  · exact .inl (SilentBad.prepend (cstar1 h) hb)
  · exact .inr ⟨i'', s', .inl (by simpa using (cstar1 h).trans_plus hp), hr⟩
  · have hp' : Plus (C.openLTS (srcL ps) E) (s₀, log) ((none : Option C.Event).toList ++ l.toList) s' :=
      Plus.step (L := C.openLTS (srcL ps) E) (s' := (s, log)) ⟨h, by simp⟩ hp
    exact .inr ⟨i'', s', .inl (by simpa using hp'), hr⟩

theorem plus_trans_star {σ ε : Type} {L : LTS σ ε} {a b c : σ} {t₁ t₂ : List ε}
    (h₁ : Plus L a t₁ b) (h₂ : Star L b t₂ c) : Plus L a (t₁ ++ t₂) c := by
  cases h₁ with
  | step hs hr => rw [List.append_assoc]; exact Plus.step hs (hr.trans h₂)

/-- Silent C steps first, at least one: what the target step reaches,
from any index. -/
theorem Reach.prepend_plus {EM : EMatch} {i i' : Nat} {log : List C.Event} {s₀ s : C.State} {l t'}
    (h : Plus (C.openLTS (srcL ps) E) (s₀, log) [] (s, log)) (hr : ReachAt fl EM ps us E i' (s, log) l t') :
    ReachAt fl EM ps us E i (s₀, log) l t' := by
  rcases hr with hb | ⟨i'', s', hp | ⟨hp, -⟩, hr⟩
  · exact .inl (SilentBad.prepend h.star hb)
  · exact .inr ⟨i'', s', .inl (by simpa using h.star.trans_plus hp), hr⟩
  · exact .inr ⟨i'', s', .inl (by simpa using plus_trans_star h hp), hr⟩

/-- C's silent step to a statement state of smaller measure that matches
the target state with any index. -/
theorem StmtIHAt.via_any {am : Bool} {vo : Bool} {EM : EMatch} {n : Nat} (IH : StmtIHAt ⟨fl, vo, false, am, mem⟩ EM ps us E n) (hS : SettingAt ⟨fl, vo, false, am, mem⟩ ps us)
    {log i i' S K a' stk' m' s₀ s k a stk m l t'}
    (hst : C.Step (srcL ps) E log s₀ none (.stmt s k a stk m)) (hlt : CMeas (.stmt s k a stk m) < n)
    (hms : MSAt EM ps us fl i' (.stmt S K a' stk' m') (.stmt s k a stk m)) (hinv : InvAt ⟨fl, vo, false, am, mem⟩ ps s₀)
    (hlr : LcRes (.stmt S K a' stk' m')) (h : Lc.Step us E log (.stmt S K a' stk' m') l t') : ReachAt fl EM ps us E i (s₀, log) l t' :=
  Reach.prepend_step hst (IH hlt hms (InvAt.cstep hS.units hS.objs (SettingAt.novol hS) hst hinv) hlr h)

/-- `StmtIHAt.via_any` without the floats slice. -/
theorem StmtIH.via_any {EM : EMatch} {n : Nat} (IH : StmtIH EM ps us E n) (hS : Setting ps us)
    {log i i' S K a' stk' m' s₀ s k a stk m l t'}
    (hst : C.Step (srcL ps) E log s₀ none (.stmt s k a stk m)) (hlt : CMeas (.stmt s k a stk m) < n)
    (hms : MS EM ps us i' (.stmt S K a' stk' m') (.stmt s k a stk m)) (hinv : Inv ps s₀)
    (hlr : LcRes (.stmt S K a' stk' m')) (h : Lc.Step us E log (.stmt S K a' stk' m') l t') : Reach EM ps us E i (s₀, log) l t' :=
  StmtIHAt.via_any IH hS hst hlt hms hinv hlr h

/-- The remaining initialisation steps, in the slot whose instance is the
object's block. -/
theorem init_case {am : Bool} {vo : Bool} (F : ExprFactsAt fl am) (hS : SettingAt ⟨fl, vo, false, am, mem⟩ ps us) (hcall : CallHAt ⟨fl, vo, false, am, mem⟩ (F.EM ps us) ps us E) (hZ : ZeroHAt ⟨fl, vo, false, am, mem⟩ ps us E)
    {n : Nat} (IH : StmtIHAt ⟨fl, vo, false, am, mem⟩ (F.EM ps us) ps us E n)
    {log i S K a' stk' m' b ty steps k a stk m l t' P X s n₀ sts n₁ L B}
    (hA : ActRAt fl ps us P a a') (hX : X.E = (funcCtx Target.x86_64_linux P a.body).E) (hV : X.vars = funcVars a.body)
    (hb : (a'.ctx us).slot s = some b) (his : LowIsAt fl X s ty steps n₀ sts n₁) (hk : LowKAt fl X k L B)
    (hc : cfg S K = (sts.flatMap flatS ++ L, B)) (hm : MemEq m m') (hi : meas S K ≤ i)
    (hstk : StkRAt (F.EM ps us) ps us fl stk stk') (hd : DstChain a'.fn stk')
    (hlt : CMeas (.stmt .null (.initRest b ty steps k) a stk m) ≤ n)
    (hinv : InvAt ⟨fl, vo, false, am, mem⟩ ps (.stmt .null (.initRest b ty steps k) a stk m))
    (hlr : LcRes (.stmt S K a' stk' m')) (h : Lc.Step us E log (.stmt S K a' stk' m') l t')
    -- atom: generalised by A5-4b (`initStore_init`)
    (ham : am = false) :
    ReachAt fl (F.EM ps us) ps us E i (.stmt .null (.initRest b ty steps k) a stk m, log) l t' := by
  cases his with
  | nil => exact initNil_init hS IH hA hX hV hk (by simpa using hc) hm hi hstk hd hlt hinv hlr h
  | cons hI his' =>
    cases hI with
    | store hsub ht hal hl ho _ => exact initStore_init F hS hcall IH hA hX hV hb hsub ht hal hl ho his' hk hc hm hi hstk hd hlt hinv hlr h ham
    | @zero _ _ _ _ _ _ co _ _ cs _ hsub hz ho hzr =>
      obtain ⟨m₂, hst, hrun⟩ := hZ.1 (log := log) hA hX hb hinv hm hsub hz ho hzr
      have hat : Atoms (co ++ cs) := (offR_atoms ho).append (zeroL_atoms hzr)
      obtain ⟨N, hrun⟩ := hrun _ _ S K (by rw [List.flatMap_cons, hat.seqList] at hc; simpa using hc)
      refine IH.via_any hS hst ?_ (.stmt hA hX hV (.zeroS hb his' hk hrun (Nat.le_refl _)) hrun.meas_le hstk hd)
        hinv hlr h
      simp only [CMeas, kMeas] at hlt ⊢; simp at hlt ⊢; omega
    | @string _ _ _ _ _ _ _ _ cs _ cf _ hsub hka hst hf =>
      obtain ⟨m₂, hst', hrun⟩ := hZ.2.2.2 (log := log) hA hX hb hinv hm hsub hka hst hf
      have hat : Atoms (cs ++ cf) := (strSt_atoms hst).append (strFill_atoms hf)
      obtain ⟨N, hrun⟩ := hrun _ _ S K (by rw [List.flatMap_cons, hat.seqList] at hc; simpa using hc)
      refine IH.via_any hS hst' ?_ (.stmt hA hX hV (.zeroS hb his' hk hrun (Nat.le_refl _)) hrun.meas_le hstk hd)
        hinv hlr h
      simp only [CMeas, kMeas] at hlt ⊢; simp at hlt ⊢; omega
  | @zrun _ _ _ _ _ _ _ _ _ co _ _ cs _ _ _ _ hsub hz hzs ho hzr his' =>
    obtain ⟨m₂, hpl, hinv₂, hrun⟩ := hZ.2.2.1 (log := log) hA hX hb hinv hm hsub hz hzs ho hzr
    have hat : Atoms (co ++ cs) := (offR_atoms ho).append (zeroL_atoms hzr)
    obtain ⟨N, hrun⟩ := hrun _ _ S K (by rw [List.flatMap_cons, hat.seqList] at hc; simpa using hc)
    refine Reach.prepend_plus hpl (IH ?_ (.stmt hA hX hV (.zeroS hb his' hk hrun (Nat.le_refl _)) hrun.meas_le hstk hd)
      hinv₂ hlr h)
    simp only [CMeas, kMeas] at hlt ⊢; simp at hlt ⊢; omega

/-- **The declaration of an initialised object**, a structure or union
or not (`C.Step.initAgg`, `C.Step.initS`). -/
theorem init_any_run {am : Bool} {vo : Bool} {EM : EMatch} (hS : SettingAt ⟨fl, vo, false, am, mem⟩ ps us) (hZ : ZeroHAt ⟨fl, vo, false, am, mem⟩ ps us E) {n : Nat} (IH : StmtIHAt ⟨fl, vo, false, am, mem⟩ EM ps us E n)
    {log i S K a' stk' m' x steps k a stk m l t' P X n₀ s lv sts n₁ L B}
    (hA : ActRAt fl ps us P a a') (hX : X.E = (funcCtx Target.x86_64_linux P a.body).E) (hV : X.vars = funcVars a.body)
    (hsl : X.E.slotOf x = some s) (hlv : X.vars.find? (·.name == x) = some lv)
    (his : LowIsAt fl X s lv.type (C.initPre lv.type steps) n₀ sts n₁) (hk : LowKAt fl X k L B)
    (hc : cfg S K = (flatS (seqList sts) ++ L, B)) (hm : MemEq m m') (hi : meas S K ≤ i)
    (hstk : StkRAt EM ps us fl stk stk') (hd : DstChain a'.fn stk')
    (hlt : CMeas (.stmt (.init x steps) k a stk m) ≤ n) (hinv : InvAt ⟨fl, vo, false, am, mem⟩ ps (.stmt (.init x steps) k a stk m))
    (hlr : LcRes (.stmt S K a' stk' m')) (h : Lc.Step us E log (.stmt S K a' stk' m') l t') :
    ReachAt fl EM ps us E i (.stmt (.init x steps) k a stk m, log) l t' := by
  cases hco : C.holdsComp lv.type.ty with
  | false =>
    have hpre : C.initPre lv.type steps = steps.toList := by simp [C.initPre, hco]
    rw [hpre] at his
    exact init_run hS IH hA hX hV hsl hlv hco his hk hc hm hi hstk hd hlt hinv hlr h
  | true =>
    obtain ⟨-, -, P₀, B₀, -, hg, hgk⟩ := hinv.sinv
    replace hgk := hgk.resolve_right (by rintro ⟨-, h⟩; cases h)
    obtain ⟨hx, ty, hty, -⟩ := hg.init
    obtain ⟨b, -, hb⟩ := hgk.bound x hx
    have hslot : (a'.ctx us).slot s = some b := by
      show a'.slots s = some b
      rw [hA.slots x s (by rw [← hX]; exact hsl), hb]
    have hpre : C.initPre lv.type steps = .zero #[] :: steps.toList := by simp [C.initPre, hco]
    rw [hpre] at his
    generalize hl : steps.toList = l at his
    cases his with
    | zrun hne => simp at hne
    | cons hI his' =>
      subst hl
      cases hI with
      | @zero _ _ off sty kk es co base _ cs _ hsub hz ho hzr =>
        simp only [C.subobject, Option.some.injEq, Prod.mk.injEq] at hsub
        obtain ⟨rfl, rfl⟩ := hsub
        obtain ⟨m₂, hst, hrun⟩ := hZ.2.1 (log := log) hA hX hV hslot hb hlv hinv hco hm hz ho hzr
        have hat : Atoms (co ++ cs) := (offR_atoms ho).append (zeroL_atoms hzr)
        rw [flatS_seqList, List.flatMap_cons, hat.seqList] at hc
        obtain ⟨N, hrun⟩ := hrun _ _ S K (by simpa using hc)
        refine IH.via_any hS hst ?_ (.stmt hA hX hV (.zeroS hslot his' hk hrun (Nat.le_refl _)) hrun.meas_le hstk hd)
          hinv hlr h
        have := cmeas_initS x steps b lv.type k a stk m₂
        have e : CMeas (.stmt (.init x steps) k a stk m₂) = CMeas (.stmt (.init x steps) k a stk m) := rfl
        omega

/-- **A statement expression at statement position**
(`Frontend.Stmt.voidStmtExpr?`), lowered as its statements: C starts it
silently, with no change of memory (`sePre_run`), to its statements
before its frame, at the same target state; or goes wrong on the way. -/
theorem stmtExpr_run {am : Bool} {vo : Bool} {EM : EMatch} (hS : SettingAt ⟨fl, vo, false, am, mem⟩ ps us) {n : Nat} (IH : StmtIHAt ⟨fl, vo, false, am, mem⟩ EM ps us E n)
    {log i S K a' stk' m' e k a stk m l t' P X body n₀ sts n₁ L B}
    (hA : ActRAt fl ps us P a a') (hX : X.E = (funcCtx Target.x86_64_linux P a.body).E) (hV : X.vars = funcVars a.body)
    (hv : Frontend.Stmt.voidStmtExpr? (.expr e) = some body) (hl : LowSLAt fl X body.toList n₀ sts n₁)
    (hk : LowKAt fl X k L B) (hc : cfg S K = (flatS (seqList sts) ++ L, B)) (hm : MemEq m m') (hi : meas S K ≤ i)
    (hstk : StkRAt EM ps us fl stk stk') (hd : DstChain a'.fn stk')
    (hle : CMeas (.stmt (.expr e) k a stk m) ≤ n) (hinv : InvAt ⟨fl, vo, false, am, mem⟩ ps (.stmt (.expr e) k a stk m))
    (hlr : LcRes (.stmt S K a' stk' m')) (h : Lc.Step us E log (.stmt S K a' stk' m') l t') :
    ReachAt fl EM ps us E i (.stmt (.expr e) k a stk m, log) l t' := by
  have h₀ := cstep_star1 (L := srcL ps) (E := E) (log := log) (C.Step.exprS (e := e) (k := k) (a := a) (stk := stk) (m := m))
  rcases sePre_run (L := srcL ps) (E := E) (k := k) (a := a) (stk := stk) (m := m) (log := log) hv 7
      (by simp [seRank]) .src with ⟨e', -, hst⟩ | ⟨s₂, h₂, hb⟩
  · have hs := h₀.trans hst
    refine Reach.prepend (by simpa using hs) (IH ?_ (.stmt hA hX hV (.run (LowSAt.null (n := 0)) (.seq hl (.stmtExpr hk)) ?_ hm)
      hi hstk hd) (InvAt.star hS.units hS.objs hS.novol hs hinv) hlr h)
    · have := Frontend.Stmt.voidStmtExpr?_sizeOf hv
      obtain ⟨bl⟩ := body
      simp only [CMeas, kMeas, Array.mk.sizeOf_spec, Stmt.expr.sizeOf_spec, Stmt.null.sizeOf_spec] at hle this ⊢
      omega
    · rw [hc, flatS_seqList]; simp [flatS]
  · exact .inl ⟨s₂, by simpa using h₀.trans h₂, hb⟩

/-- **The start of a call returned in memory at statement position**
(`LowSAt.callMem`): C starts the full expression (`Step.exprS`), which the
match of a call returned in memory relates (`MSAt.memExpr` at
`MemMRAt.src`, no temporary yet) to the same target state, whose step is
`memExpr_step`'s. -/
theorem callMem_start {vo : Bool} {EM : EMatch} (hS : SettingAt ⟨fl, vo, false, false, mem⟩ ps us)
    {log i S K a' stk' m' e k a stk m l t' P X n fn args fty code p n₁ L B}
    (hA : ActRAt fl ps us P a a') (hX : X.E = (funcCtx Target.x86_64_linux P a.body).E) (hV : X.vars = funcVars a.body)
    (hms : memStmt? X.E e = some (.call fn args fty)) (hmc : MemCallAt X.E fl fn args fty n code p n₁)
    (hk : LowKAt fl X k L B) (hc : cfg S K = (flatS (seqList (code ++ [.endFull])) ++ L, B))
    (hm : MemEq m m') (hi : meas S K ≤ i) (hstk : StkRAt EM ps us fl stk stk') (hd : DstChain a'.fn stk')
    (hinv : InvAt ⟨fl, vo, false, false, mem⟩ ps (.stmt (.expr e) k a stk m)) (hns : NoStutter S K) (hlr : LcRes (.stmt S K a' stk' m'))
    (h : Lc.Step us E log (.stmt S K a' stk' m') l t') :
    ReachAt fl EM ps us E i (.stmt (.expr e) k a stk m, log) l t' := by
  obtain ⟨gen, ty, c₀, l₀, rfl, hrm⟩ := memStmt?_call hms
  have hat : Atoms (code ++ [.endFull]) := by
    cases hmc with
    | mk _ _ hcal hargs =>
      exact (((calleeR_atoms hcal).append (lowArgs_atoms hargs)).append (by simp [Atoms, flatS])).append
        (by simp [Atoms, flatS])
  rw [hat.seqList] at hc
  have hst : C.Step (srcL ps) E log (.stmt (.expr (.mk (.call fn args fty gen) ty c₀ l₀)) k a stk m) none
      (.expr (.src (.mk (.call fn args fty gen) ty c₀ l₀)) .discard k a stk m) := .exprS
  have hinv' := InvAt.cstep hS.units hS.objs (SettingAt.novol hS) hst hinv
  have ha' : { a' with tmps := [] } = a' := by
    have ht := hA.tmps
    cases a'
    simp only at ht
    simp [ht]
  have hA' : ActRAt fl ps us P a { a' with tmps := [] } := by rw [ha']; exact hA
  refine Reach.prepend (cstar1 hst) ?_
  have h₀ := memExpr_step (bs := []) (W := .top) (post := []) hS hA' hA.tmps hX hV (.src hmc (memCall_cf hmc) hrm)
    .top (.inl rfl) (.inl ⟨rfl, rfl, fun _ _ h => nomatch h⟩) hk (by rw [hc]; simp) hm hi hstk hd hinv' hns hlr.1 h
  simpa [C.Cont.addBases] using h₀

/-- **The start of `x = f(args);`** with a result returned in memory
(`LowSAt.assignMem`): C enters the full expression (`Step.exprS`) and
unfolds the assignment (`C.Red.unfold`) while the target does not step,
to the match of its destination (`MSAt.memLv`), whose step is the
target's (`memLv_step`). C's assignment operands are unsequenced; the
simulation evaluates the left one first, as the lowering does. -/
theorem assignMem_start {vo : Bool} {EM : EMatch} (hS : SettingAt ⟨fl, vo, false, false, mem⟩ ps us)
    {log i S K a' stk' m' e k a stk m l t' P X lv kk fn args fty n cl aa n₁ code p n₂ sz L B}
    (hA : ActRAt fl ps us P a a') (hX : X.E = (funcCtx Target.x86_64_linux P a.body).E) (hV : X.vars = funcVars a.body)
    (hms : memStmt? X.E e = some (.assign lv kk fn args fty)) (hvol : lv.ty.quals.volatile = false) (hne : noEffect lv = true)
    (hcp : AggCopy X.E kk sz) (hll : LowLAt X.E fl lv n cl aa n₁) (hmc : MemCallAt X.E fl fn args fty n₁ code p n₂)
    (hk : LowKAt fl X k L B)
    (hc : cfg S K = (flatS (seqList (cl ++ code ++
      [.instr (.copy aa (.temp p) sz (aggPad X.E.T X.E.P.composites X.E.P.enums kk sz)), .endFull])) ++ L, B))
    (hm : MemEq m m') (hi : meas S K ≤ i) (hstk : StkRAt EM ps us fl stk stk') (hd : DstChain a'.fn stk')
    (hinv : InvAt ⟨fl, vo, false, false, mem⟩ ps (.stmt (.expr e) k a stk m)) (hns : NoStutter S K) (hlr : LcRes (.stmt S K a' stk' m'))
    (h : Lc.Step us E log (.stmt S K a' stk' m') l t') :
    ReachAt fl EM ps us E i (.stmt (.expr e) k a stk m, log) l t' := by
  obtain ⟨gen, rty, rc, rl, ty, c₀, l₀, rfl, hrm⟩ := memStmt?_assignE hms
  have hkk : lv.ty.ty = .composite kk := memStmt?_assign hms
  have hat : Atoms (cl ++ code ++
      [.instr (.copy aa (.temp p) sz (aggPad X.E.T X.E.P.composites X.E.P.enums kk sz)), .endFull]) := by
    cases hmc with
    | mk _ _ hcal hargs =>
      exact ((lowL_atoms hll).append (((calleeR_atoms hcal).append (lowArgs_atoms hargs)).append
        (by simp [Atoms, flatS]))).append (by simp [Atoms, flatS])
  rw [hat.seqList] at hc
  have hst : C.Step (srcL ps) E log (.stmt (.expr (.mk (.assign lv (.mk (.call fn args fty gen) rty rc rl)) ty c₀ l₀)) k a stk m)
      none (.expr (.src (.mk (.assign lv (.mk (.call fn args fty gen) rty rc rl)) ty c₀ l₀)) .discard k a stk m) := .exprS
  have hinv₁ := InvAt.cstep hS.units hS.objs (SettingAt.novol hS) hst hinv
  refine Reach.prepend (cstar1 hst) ?_
  rcases (RStep.red (L := srcL ps) (a := a) (m := m) (C.Red.unfold (n := .assign lv (.mk (.call fn args fty gen) rty rc rl))
      (ty := ty) (cat := c₀) (loc := l₀) rfl)).plus (E := E) (c := .discard) (k := k) (stk := stk) (log := log) with hp | hb
  rotate_left
  · exact .inl hb
  have hinv₂ := InvAt.star hS.units hS.objs (SettingAt.novol hS) hp.star hinv₁
  obtain ⟨p'⟩ := p
  have hp₂ : n₂ = p' + 1 := by cases hmc; rfl
  subst hp₂
  refine ReachAt.pre hp.star ?_
  exact memLv_step hS hA hX hV (.src hll) (lowL_cf hll hne) (.src hne) (.src hmc (memCall_cf hmc) hrm) hkk hvol hcp hk
    (by rw [hc]; simp) hm hi hstk hd hinv₂ hns hlr.1 h

/-- **The statement step lemmas**, for the C states of every measure. -/
theorem stmt_reach {am : Bool} {vo : Bool} (F : ExprFactsAt fl am)
    -- atom: generalised by A5-4b (`initStore_init`)
    (ham : am = false) (hS : SettingAt ⟨fl, vo, false, am, mem⟩ ps us) (hcall : CallHAt ⟨fl, vo, false, am, mem⟩ (F.EM ps us) ps us E) (hZ : ZeroHAt ⟨fl, vo, false, am, mem⟩ ps us E) :
    ∀ n, StmtIHAt ⟨fl, vo, false, am, mem⟩ (F.EM ps us) ps us E n := by
  intro n
  induction n with
  | zero => intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ hlt; exact absurd hlt (Nat.not_lt_zero _)
  | succ n ih =>
    intro log i S K a' stk' m' s k a stk m l t' hlt hms hinv hlr h
    have hle : CMeas (.stmt s k a stk m) ≤ n := Nat.lt_succ_iff.1 hlt
    by_cases hst : Stutter S K
    · exact (stmt_stutter hms hlr h hst).2
    cases hms with
    | stmt hA hX hV hs hi hstk hd =>
      cases hs with
      | run hl hk hc hm =>
        cases hl with
        | expr _ hl => exact expr_run F hS hcall ih hA hX hV hl hk hc hm hi hstk hd hle hinv hlr h
        | callMem hms hmc => subst ham; exact callMem_start hS hA hX hV hms hmc hk hc hm hi hstk hd hinv hst hlr h
        | assignMem hms hvol hne hcp hll hmc =>
          subst ham; exact assignMem_start hS hA hX hV hms hvol hne hcp hll hmc hk hc hm hi hstk hd hinv hst hlr h
        | stmtExpr hv _ hl => exact stmtExpr_run hS ih hA hX hV hv hl hk hc hm hi hstk hd hle hinv hlr h
        | init hsl hlv his => exact init_any_run hS hZ ih hA hX hV hsl hlv his hk hc hm hi hstk hd hle hinv hlr h
        | block hxs hb => exact block_run hS hA hX hV hxs hb hk (by simpa [flatS] using hc) hm hstk hd hst hinv h
        | ite hcs ht he => exact ite_run F hS hcall ih hA hX hV hcs ht he hk hc hm hi hstk hd hle hinv hlr h
        | «while» ht hb => exact while_run F hS hA hX hV ht hb hk (by simpa [flatS] using hc) hm hstk hd hinv hst h
        | doWhile hb ht => exact doWhile_run hA hX hV hb ht hk (by simpa [flatS] using hc) hm hstk hd hst h
        | forTest ht hb hs =>
          exact forTest_run F hS hA hX hV ht hb hs hk (by simpa [flatS] using hc) hm hstk hd hinv hst h
        | forNone hb hs => exact forNone_run hA hX hV hb hs hk (by simpa [flatS] using hc) hm hstk hd hst h
        | brk hb => exact brk_run hA hX hV hb hk (by simpa [flatS] using hc) hm hstk hd hst h
        | cont hb => exact cont_run hA hX hV hb hk (by simpa [flatS] using hc) hm hstk hd hst h
        | retSome hnc hl => exact retSome_run F hS hcall ih hA hX hV hnc hl hk hc hm hi hstk hd hle hinv hlr h
        | retMem hty _ hsz hl => exact retMem_run hS hS.units hA hX hty hsz hl hk hc hm hstk hd hinv hst h
        | retNone => exact retNone_run hA hk (by simpa [flatS] using hc) hm hstk hd hst h
        | null => exact null_run hS ih hA hX hV hk (by simpa [flatS] using hc) hm hi hstk hd hle hinv hst hlr h
        | switch hv hb => exact switch_run F hS hcall ih hA hX hV hv hb hk hc hm hi hstk hd hle hinv hlr h
        | case ht => exact case_run hA hX hV ht hk (by simpa [flatS] using hc) hm hstk hd hst h
        | dflt ht => exact dflt_run hA hX hV ht hk (by simpa [flatS] using hc) hm hstk hd hst h
        | label hl ht => exact label_run hA hX hV ht hk (by simpa [flatS] using hc) hm hstk hd hst h
        | goto hl => exact goto_run hS hA hX hV hl hk (by simpa [flatS] using hc) hm hstk hd hinv hst h
        | vlaBound _ _ _ | vmDecl | vmStatic =>
          obtain ⟨-, -, _, _, -, hg, -⟩ := hinv.sinv
          exact (typed_not_vlaStmt hg.1 trivial).elim
      | ahead hk hlk hc hm => exact null_ahead F hS hcall ih hA hX hV hk hlk hc hm hi hstk hd hle hinv hst hlr h
      | enter hs hk hc hm => exact enter_run hA hX hV hs hk hc hm hi hstk hd hst h
      | init hb his hk hc hm => exact init_case F hS hcall hZ ih hA hX hV hb his hk hc hm hi hstk hd hle hinv hlr h ham
      | zero hb his hk hc hz =>
        cases hz with
        | done hm => exact init_case F hS hcall hZ ih hA hX hV hb his hk (by simpa using hc) hm hi hstk hd hle hinv hlr h ham
        | step hnc hva hat hex hall =>
          exact zero_instr hA hX hV hb his hk hc (.step hnc hva hat hex hall) hi hstk hd hst hlr.1 h
      | zeroS hb his hk hz hN =>
        cases hz with
        | done hc hm hmN => exact init_case F hS hcall hZ ih hA hX hV hb his hk hc hm (by omega) hstk hd hle hinv hlr h ham
        | step _ _ hform hnext => exact (zeroS_next hA hX hV hb his hk rfl hform hnext hN hstk hd hlr.1 h).2

/-- **The statements' steps**, from the step lemmas of calls (`CallHAt`)
and of the start of a zero initialisation (`ZeroHAt`):
`stmtFacts_stmt_of_call` (InitString.lean) supplies the second, and
`stmtAt_reach` (StmtAt.lean) the first, by `call_reach`. -/
theorem stmtFacts_stmt {am : Bool} (F : ExprFactsAt fl am)
    -- atom: generalised by A5-4b (`initStore_init`)
    (ham : am = false) (hcall : ∀ {vo mem : Bool} {ps us} [Profiles ps], SettingAt ⟨fl, vo, false, am, mem⟩ ps us → ∀ {E}, CallHAt ⟨fl, vo, false, am, mem⟩ (F.EM ps us) ps us E)
    (hZ : ∀ {vo mem : Bool} {ps us} [Profiles ps], SettingAt ⟨fl, vo, false, am, mem⟩ ps us → ∀ {E}, ZeroHAt ⟨fl, vo, false, am, mem⟩ ps us E) :
    ∀ {vo mem : Bool} {ps us} [Profiles ps], SettingAt ⟨fl, vo, false, am, mem⟩ ps us →
      ∀ {E log i S K a' stk' m' s k a stk m l t'},
      MSAt (F.EM ps us) ps us fl i (.stmt S K a' stk' m') (.stmt s k a stk m) → InvAt ⟨fl, vo, false, am, mem⟩ ps (.stmt s k a stk m) →
      LcRes (.stmt S K a' stk' m') →
      Lc.Step us E log (.stmt S K a' stk' m') l t' → ReachAt fl (F.EM ps us) ps us E i (.stmt s k a stk m, log) l t' :=
  by
  intro vo mem ps us _ hS E log i S K a' stk' m' s k a stk m l t' hms hinv hlr h
  exact stmt_reach F ham hS (hcall hS) (hZ hS) _ (Nat.lt_succ_self _) hms hinv hlr h

end VerifiedCC.Proof.Lower
