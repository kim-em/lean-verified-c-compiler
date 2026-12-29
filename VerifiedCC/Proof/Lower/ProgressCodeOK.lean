/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.ExprMatch
import VerifiedCC.Proof.Lower.GotoLabels

/-!
# The code of the expression match is `CodeOK`

The lowered code of expressions is instructions and conditionals only
(`Plain`: `lowR_plain`, `mr_plain`); the code after it (`FullR`,
`DecR`, `LowK`, `LowS`) has its `exit`s leave enclosing constructs of the
boundary and its `scope`s allocate declared slots (`AllOK`), so the
first statement of the code the expression match runs, if any, is
`StOK` (`exprMatch_codeOK`, the `codeOK` of `ExprFacts`).

Owner: lane A (`Lower.correct`).
-/

namespace VerifiedCC.Proof.Lower

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.IR VerifiedCC.Compile VerifiedCC.Compile.Lower
open VerifiedCC.C.Mem

/-! ### Code of instructions and conditionals -/

/-- An instruction, a conditional or a trap. -/
def PlainSt : St → Prop
  | .instr _ | .ite .. | .trap => True
  | _ => False

/-- Code of instructions, conditionals and traps. -/
def Plain (code : List St) : Prop := ∀ st ∈ code, PlainSt st

theorem Plain.nil : Plain [] := by simp [Plain]

theorem Plain.append {a b : List St} (ha : Plain a) (hb : Plain b) : Plain (a ++ b) := by
  intro st h; rcases List.mem_append.1 h with h | h
  · exact ha st h
  · exact hb st h

theorem Plain.cons {st : St} {code : List St} (h : PlainSt st) (hc : Plain code) : Plain (st :: code) := by
  intro st' h'; rcases List.mem_cons.1 h' with rfl | h'
  · exact h
  · exact hc st' h'

theorem Plain.instr (i : Instr) : Plain [.instr i] := Plain.cons trivial Plain.nil

theorem Plain.ite {w s} (c : Expr (.int w s)) (a b : St) : Plain [.ite c a b] := Plain.cons trivial Plain.nil

theorem Plain.allOK {fn code B} (h : Plain code) : AllOK fn code B := by
  intro st hs
  have := h st hs
  cases st <;> first | trivial | exact this.elim

theorem Plain.flatMap {code : List St} (h : Plain code) : code.flatMap flatS = code := by
  induction code with
  | nil => rfl
  | cons st code ih =>
    have h₁ := h st (List.mem_cons_self ..)
    have h₂ := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
    rw [List.flatMap_cons, h₂]
    cases st <;> first | rfl | exact h₁.elim

theorem Plain.seqFlat {code : List St} (h : Plain code) : flatS (seqList code) = code := by
  rw [flatS_seqList]; exact h.flatMap

theorem Plain.seqPlain {code : List St} (h : Plain code) : Plain (flatS (seqList code)) := by
  rw [h.seqFlat]; exact h

theorem condR_plain {fl v n cc cv n'} (h : CondRAt fl v n cc cv n') : Plain cc := by
  cases h
  · exact Plain.nil
  · exact Plain.instr _
  · exact Plain.nil

theorem truthR_plain {fl x v st} (h : TruthRAt x fl v st) : PlainSt st := by
  cases h <;> trivial

theorem fltConvR_plain {v t n st} (h : FltConvR v t n st) : PlainSt st := by
  cases h <;> trivial

theorem ptrAddR_plain {p sc v sub n c x n'} (h : PtrAddR p sc v sub n c x n') : Plain c := by
  cases h <;> exact Plain.cons trivial (Plain.cons trivial (by first | exact Plain.instr _ | exact Plain.nil))

theorem offR_plain {base off n c a n'} (h : OffR base off n c a n') : Plain c := by
  cases h
  · exact Plain.nil
  · exact Plain.instr _

theorem ptrTail_plain {G ρ vp sc i sub code x} (h : PtrTail G ρ vp sc i sub code x) : Plain code := by
  cases h
  · exact Plain.instr _
  · exact Plain.cons trivial (Plain.instr _)

theorem setsFrom_plain : ∀ (n : Nat) (es : List AExpr), Plain (Overflow.setsFrom n es)
  | _, [] => Plain.nil
  | n, ⟨_, _⟩ :: es => Plain.cons trivial (setsFrom_plain (n + 1) es)

theorem ovfCode_plain {n es wk sk rk ep al} : Plain (Overflow.code n es wk sk rk ep al) :=
  Plain.append (setsFrom_plain n es) (Plain.instr _)

/-- The tactic closing each case of the code of an expression. -/
syntax "plain_tac" : tactic
set_option hygiene false in
macro_rules
  | `(tactic| plain_tac) => `(tactic| (intros; (try simp only [] at *); repeat (first
      | assumption | exact Plain.nil | exact Plain.instr _ | exact Plain.ite _ _ _
      | exact lowR_plain ‹_› | exact lowL_plain ‹_› | exact calleeR_plain ‹_› | exact lowArgs_plain ‹_› | exact condR_plain ‹_› | exact ptrAddR_plain ‹_› | exact offR_plain ‹_› | exact ptrTail_plain ‹_› | exact ovfCode_plain | exact setsFrom_plain _ _
      | exact Plain.cons (truthR_plain ‹_›) Plain.nil | exact Plain.cons (fltConvR_plain ‹_›) Plain.nil
      | refine Plain.cons (fltConvR_plain ‹_›) ?_
      | apply Plain.append | refine Plain.cons (by trivial) ?_)))

theorem lowR_plain {X : ECtx} {fl : Bool} {e n code r n'} (h : LowRAt X fl e n code r n') : Plain code := by
  apply LowRAt.rec (motive_1 := fun _ _ _ code _ _ _ => Plain code) (motive_2 := fun _ _ _ code _ _ _ => Plain code)
    (motive_3 := fun _ _ _ code _ _ _ => Plain code) (motive_4 := fun _ _ _ code _ _ _ => Plain code) (t := h)
  all_goals plain_tac

theorem lowL_plain {X : ECtx} {fl : Bool} {e n code a n'} (h : LowLAt X fl e n code a n') : Plain code := by
  apply LowLAt.rec (motive_1 := fun _ _ _ code _ _ _ => Plain code) (motive_2 := fun _ _ _ code _ _ _ => Plain code)
    (motive_3 := fun _ _ _ code _ _ _ => Plain code) (motive_4 := fun _ _ _ code _ _ _ => Plain code) (t := h)
  all_goals plain_tac

theorem calleeR_plain {X : ECtx} {fl : Bool} {e n code c n'} (h : CalleeRAt X fl e n code c n') : Plain code := by
  apply CalleeRAt.rec (motive_1 := fun _ _ _ code _ _ _ => Plain code) (motive_2 := fun _ _ _ code _ _ _ => Plain code)
    (motive_3 := fun _ _ _ code _ _ _ => Plain code) (motive_4 := fun _ _ _ code _ _ _ => Plain code) (t := h)
  all_goals plain_tac

theorem lowArgs_plain {X : ECtx} {fl : Bool} {es n code vs n'} (h : LowArgsAt X fl es n code vs n') : Plain code := by
  apply LowArgsAt.rec (motive_1 := fun _ _ _ code _ _ _ => Plain code) (motive_2 := fun _ _ _ code _ _ _ => Plain code)
    (motive_3 := fun _ _ _ code _ _ _ => Plain code) (motive_4 := fun _ _ _ code _ _ _ => Plain code) (t := h)
  all_goals plain_tac


section
variable {X : ECtx} {G : Cfg.Ctx} {ρ : Cfg.Temps} {m : C.Mem}

/-- `set`s are plain code. -/
theorem SetsTo.plain {t : Sty} {x : Nat} {v : C.Val} {ρ' : Cfg.Temps} {code : List St} (h : SetsTo G ρ' code t x v) :
    Plain code := by
  induction h with
  | last => exact Plain.cons trivial Plain.nil
  | cons _ _ ih => exact Plain.cons trivial ih

theorem mr_plain {fl : Bool} {e n code r n'} (h : MRAt X G ρ m fl e n code r n') : Plain code := by
  apply MRAt.rec (motive_1 := fun _ _ _ code _ _ _ => Plain code) (motive_2 := fun _ _ _ code _ _ _ => Plain code)
    (motive_3 := fun _ _ _ code _ _ _ => Plain code) (motive_4 := fun _ _ _ code _ _ _ => Plain code) (t := h)
  all_goals first | (intros; exact SetsTo.plain ‹_›) | plain_tac

theorem ml_plain {fl : Bool} {e n code p n'} (h : MLAt X G ρ m fl e n code p n') : Plain code := by
  apply MLAt.rec (motive_1 := fun _ _ _ code _ _ _ => Plain code) (motive_2 := fun _ _ _ code _ _ _ => Plain code)
    (motive_3 := fun _ _ _ code _ _ _ => Plain code) (motive_4 := fun _ _ _ code _ _ _ => Plain code) (t := h)
  all_goals first | (intros; exact SetsTo.plain ‹_›) | plain_tac

end

variable {fl : Bool}

theorem condS_plain {X : SCtx} {c n sc cv n'} (h : CondSAt fl X c n sc cv n') : Plain (flatS sc) := by
  cases h with
  | mk hl hc => exact Plain.seqPlain ((lowR_plain hl).append (condR_plain hc))

theorem testS_plain {X : SCtx} {c n t n'} (h : TestSAt fl X c n t n') : Plain (flatS t) := by
  cases h with
  | mk hc => exact (condS_plain hc).append (Plain.ite _ _ _)

theorem lowStep_plain {X : SCtx} {s n st n'} (h : LowStepAt fl X s n st n') : Plain (flatS st) := by
  cases h with
  | some hl => rw [(lowR_plain hl).seqFlat]; exact lowR_plain hl
  | none => exact Plain.nil

theorem strSt_plain {s : SlotId} {off bs n cs n'} (h : StrSt s off bs n cs n') : Plain cs := by
  induction h with
  | nil => exact Plain.nil
  | cons _ _ ho _ ih => exact ((offR_plain ho).append (Plain.instr _)).append ih

/-- The lowered code of an initialisation step: instructions, and the
loop of a zero initialisation (`ZeroL`), whose `exit` leaves it. -/
theorem lowI_allOK {fn B} {X : SCtx} {s ty i n st n'} (h : LowIAt fl X s ty i n st n') : AllOK fn (flatS st) B := by
  cases h with
  | store _ _ _ hl ho => exact (Plain.seqPlain (((lowR_plain hl).append (offR_plain ho)).append (Plain.instr _))).allOK
  | zero _ _ ho hz =>
    rw [flatS_seqList, List.flatMap_append, (offR_plain ho).flatMap]
    cases hz
    · exact (offR_plain ho).allOK.append (AllOK.cons trivial AllOK.nil)
    · exact (offR_plain ho).allOK.append (AllOK.cons (by trivial) (AllOK.cons (by trivial) AllOK.nil))
  | string _ _ hs hf =>
    rw [flatS_seqList, List.flatMap_append, (strSt_plain hs).flatMap]
    cases hf with
    | none => simpa using (strSt_plain hs).allOK
    | some _ ho hz =>
      rw [List.flatMap_append, (offR_plain ho).flatMap]
      refine (strSt_plain hs).allOK.append ?_
      generalize hkk : (_ : Nat) - (_ : Nat) = kk at hz
      cases hz
      · exact (offR_plain ho).allOK.append (AllOK.cons trivial AllOK.nil)
      · exact (offR_plain ho).allOK.append (AllOK.cons (by trivial) (AllOK.cons (by trivial) AllOK.nil))

/-- The lowered code of a zero initialisation, of any number of elements. -/
theorem zero_allOK {fn B} {s : SlotId} {off n co base n₁ es kk cs n₂}
    (ho : OffR (.slot s) off n co base n₁) (hz : ZeroL base es kk n₁ cs n₂) :
    AllOK fn (flatS (seqList (co ++ cs))) B := by
  rw [flatS_seqList, List.flatMap_append, (offR_plain ho).flatMap]
  cases hz
  · exact (offR_plain ho).allOK.append (AllOK.cons trivial AllOK.nil)
  · exact (offR_plain ho).allOK.append (AllOK.cons (by trivial) (AllOK.cons (by trivial) AllOK.nil))

theorem lowIs_allOK {fn B} {X : SCtx} {s ty steps n sts n'} (h : LowIsAt fl X s ty steps n sts n') :
    AllOK fn (sts.flatMap flatS) B := by
  induction h with
  | nil => exact AllOK.nil
  | cons hi _ ih => rw [List.flatMap_cons]; exact (lowI_allOK hi).append ih
  | zrun _ _ _ _ ho hz _ ih =>
    rw [List.flatMap_cons]
    exact (zero_allOK ho hz).append ih

/-! ### Statements and continuations -/

/-- The slots of the objects of a lowering context are declared in the
function. -/
def SlotsDecl (fn : Lc.Func) (E : ECtx) : Prop :=
  (∀ x s, E.slotOf x = some s → (slotDecl fn.slots s).isSome) ∧
  -- Every label the context numbers is found in the function body, along
  -- a path whose scopes are declared.
  ∀ x l, E.lab x = some l → ∃ fs t, Lc.seek (.label l) fn.body = some (fs, t) ∧
    ∀ ss, Lc.PathFrame.scope ss ∈ fs → ∀ s ∈ ss, (slotDecl fn.slots s).isSome

/-- The `break` and `continue` depths of a context leave enclosing
constructs of the boundary `B`, and its objects' slots are declared. -/
structure CtxOK (fn : Lc.Func) (X : SCtx) (B : Lc.Cont) : Prop where
  brk : ∀ d, X.brk = some d → (B.exitOut d).isSome
  cont : ∀ d, X.cont = some d → (B.exitOut d).isSome
  slots : SlotsDecl fn X.E

theorem LowKAt.ctxOK {fl fn X k L B} (h : LowKAt fl X k L B) (hs : SlotsDecl fn X.E) : CtxOK fn X B where
  brk d hd := by obtain ⟨_, _, _, _, _, h, _⟩ := lowK_break h hd; rw [h]; rfl
  cont d hd := by obtain ⟨_, _, _, _, _, h, _⟩ := lowK_continue h hd; rw [h]; rfl
  slots := hs

/-- The `scope`s on the path of a `switch` jump in a lowered body have
declared slots: they are the body's blocks' (`lowS_selectCase`). -/
theorem switch_stOK {fn : Lc.Func} {X : SCtx} {body n b n' B} {w s} (x : Expr (.int w s))
    (h : LowSAt fl X.switchBody body n b n') (hs : SlotsDecl fn X.E) : StOK fn B (.switch x b) := by
  intro v fs t hsel ss hss sl hsl
  have hr := lowS_selectCase h v
  rw [hsel] at hr
  cases hc : C.selectCase v body with
  | none => rw [hc] at hr; exact hr.elim
  | some p =>
    rw [hc] at hr
    obtain ⟨Y, _, _, hp, _⟩ := hr
    obtain ⟨xs, hx⟩ := hp.scopes ss hss
    have : some sl ∈ xs.map X.switchBody.E.slotOf := by rw [hx]; exact List.mem_map_of_mem hsl
    obtain ⟨y, -, hy⟩ := List.mem_map.1 this
    exact hs.1 y sl hy

theorem allOK_plain_tail {fn B} {P : List St} (hp : Plain P) (T : List St) (hT : ∀ t ∈ T, flatS t = [t] ∧ StOK fn B t) :
    AllOK fn (flatS (seqList (P ++ T))) B := by
  rw [flatS_seqList, List.flatMap_append, hp.flatMap]
  refine hp.allOK.append ?_
  intro st hst
  obtain ⟨t, ht, hst⟩ := List.mem_flatMap.1 hst
  rw [(hT t ht).1] at hst
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hst
  subst hst; exact (hT _ ht).2

mutual
theorem lowS_allOK {fn X s n S₀ n' B} (h : LowSAt fl X s n S₀ n') (hc : CtxOK fn X B) : AllOK fn (flatS S₀) B :=
  match h with
  | .expr _ hl => by rw [(lowR_plain hl).seqFlat]; exact (lowR_plain hl).allOK
  | .callMem _ hl => by
    cases hl with
    | mk _ _ hc ha _ _ _ _ =>
      simpa only [List.append_assoc, List.cons_append, List.nil_append] using
        allOK_plain_tail (fn := fn) (B := B) ((calleeR_plain hc).append (lowArgs_plain ha)) [_, .endFull]
          (by simp [flatS, StOK])
  | .assignMem _ _ _ _ hll hl => by
    cases hl with
    | mk _ _ hc ha _ _ _ _ =>
      simpa only [List.append_assoc, List.cons_append, List.nil_append] using
        allOK_plain_tail (fn := fn) (B := B) (((lowL_plain hll).append (calleeR_plain hc)).append (lowArgs_plain ha))
          [_, .instr _, .endFull] (by simp [flatS, StOK])
  | .stmtExpr _ _ hl => by rw [flatS_seqList]; exact lowSL_allOK hc hl
  | .init _ _ hi => by rw [flatS_seqList]; exact lowIs_allOK hi
  | .block (xs := xs) (ss := ss) hx _ => by
    refine AllOK.cons (fun s hs => ?_) AllOK.nil
    have : some s ∈ xs.toList.map X.E.slotOf := by rw [hx]; exact List.mem_map_of_mem hs
    obtain ⟨x, -, hx'⟩ := List.mem_map.1 this
    exact hc.slots.1 x s hx'
  | .ite hc' _ _ => ((condS_plain hc').append (Plain.ite _ _ _)).allOK
  | .while .. | .doWhile .. | .forTest .. | .forNone .. => AllOK.cons (by trivial) AllOK.nil
  | .brk hk => AllOK.cons (hc.brk _ hk) AllOK.nil
  | .cont hk => AllOK.cons (hc.cont _ hk) AllOK.nil
  | .retSome _ hl => by
    show AllOK fn (flatS (seqList _) ++ [_]) B
    rw [(lowR_plain hl).seqFlat]; exact (lowR_plain hl).allOK.append (AllOK.cons (by trivial) AllOK.nil)
  | .retMem _ _ _ hl => by
    show AllOK fn (flatS (seqList _) ++ ([_] ++ [_])) B
    rw [(lowL_plain hl).seqFlat]
    exact (lowL_plain hl).allOK.append (AllOK.cons (by trivial) (AllOK.cons (by trivial) AllOK.nil))
  | .retNone => AllOK.cons (by trivial) AllOK.nil
  | .null => AllOK.nil
  | .switch hv hb => by
    cases hv with
    | mk hl =>
      show AllOK fn (flatS (seqList _) ++ [_]) B
      rw [(lowR_plain hl).seqFlat]
      exact (lowR_plain hl).allOK.append (AllOK.cons (switch_stOK _ hb hc.slots) AllOK.nil)
  | .case .. | .dflt .. | .label .. => AllOK.cons trivial AllOK.nil
  | .goto hl => AllOK.cons (hc.slots.2 _ _ hl) AllOK.nil
  | .vlaBound hl _ _ => by
    rw [((lowR_plain hl).append (Plain.instr _)).seqFlat]; exact ((lowR_plain hl).append (Plain.instr _)).allOK
  | .vmDecl | .vmStatic => AllOK.nil

theorem lowSL_allOK {fn X B} (hc : CtxOK fn X B) :
    ∀ {ss n sts n'}, LowSLAt fl X ss n sts n' → AllOK fn (sts.flatMap flatS) B
  | _, _, _, _, .nil => AllOK.nil
  | _, _, _, _, .cons hs hss => by rw [List.flatMap_cons]; exact (lowS_allOK hs hc).append (lowSL_allOK hc hss)
end

theorem lowK_allOK {fn X k L B} (h : LowKAt fl X k L B) (hs : SlotsDecl fn X.E) : AllOK fn L B := by
  induction h with
  | stop => exact AllOK.nil
  | seq hsl hk ih => exact (lowSL_allOK ((LowKAt.seq hsl hk).ctxOK hs) hsl).append (ih hs)
  | endBlock | loopWhile | loopDo | loopForTest | loopForNone | endSwitch => exact AllOK.nil
  | stmtExpr _ ih => exact ih hs

/-- What the lowered code runs after C has ended a loop's body
(`StR.ahead`). -/
theorem lowK_block_allOK {fn X k L B} (h : LowKAt fl X k L B) (hs : SlotsDecl fn X.E) :
    L = [] → ∀ K₀, B = .block K₀ → AllOK fn (kflat K₀).1 (kflat K₀).2 := by
  induction h with
  | stop => intro _ _ h; cases h
  | seq _ _ ih =>
    intro hL K₀ hB
    exact ih hs (List.append_eq_nil_iff.1 hL).2 K₀ hB
  | endBlock => intro _ _ h; cases h
  | stmtExpr _ ih => exact ih hs
  | loopWhile _ _ _ hK₀ => intro _ K₀ h; cases h; rw [hK₀]; exact AllOK.nil
  | loopDo _ _ ht hK₀ =>
    intro _ K₀ h; cases h; rw [hK₀]; exact (testS_plain ht).allOK
  | loopForTest _ _ _ hst hK₀ | loopForNone _ _ hst hK₀ =>
    intro _ K₀ h; cases h; rw [hK₀]; exact (lowStep_plain hst).allOK
  | endSwitch hk => intro _ K₀ h; cases h; exact lowK_allOK hk hs

/-! ### The expression match -/

theorem fullR_allOK {fn G rt X c k r n tail B} (h : FullRAt fl G rt X c k r n tail B) (hs : SlotsDecl fn X.E) :
    AllOK fn tail B := by
  cases h with
  | discard hk => exact lowK_allOK hk hs
  | ite hc _ _ hk => exact (((condR_plain hc).append (Plain.ite _ _ _)).allOK).append (lowK_allOK hk hs)
  | whileCond _ hc =>
    exact (condR_plain hc).allOK.append (AllOK.cons (by trivial) (AllOK.cons (by trivial) AllOK.nil))
  | doCond _ _ hc => exact (condR_plain hc).allOK.append (AllOK.cons (by trivial) AllOK.nil)
  | forCond _ hc _ hst =>
    exact ((condR_plain hc).allOK.append (AllOK.cons (by trivial) (AllOK.cons (by trivial) AllOK.nil))).append
      (lowStep_plain hst).allOK
  | forStep => exact AllOK.nil
  | ret _ _ hk => exact AllOK.cons (by trivial) (lowK_allOK hk hs)
  | init _ _ _ ho hi hk _ =>
    exact ((offR_plain ho).append (Plain.instr _)).allOK.append ((lowIs_allOK hi).append (lowK_allOK hk hs))
  | switchCond hb hk => exact AllOK.cons (switch_stOK _ hb hs) (lowK_allOK hk hs)

theorem decR_allOK {fn X c k t code B} (h : DecRAt fl X c k t code B) : AllOK fn code B := by
  have hx : ∀ {K : Lc.Cont} {b : St}, AllOK fn ((if t then [] else [.exit 0]) : List St) (.loop b K) := by
    intro K b; cases t
    · exact AllOK.cons rfl AllOK.nil
    · exact AllOK.nil
  cases h with
  | whileCond => exact hx.append (AllOK.cons (by trivial) AllOK.nil)
  | doCond => exact hx
  | forCond _ _ _ hst => exact (hx.append (AllOK.cons (by trivial) AllOK.nil)).append (lowStep_plain hst).allOK

theorem AllOK.of_append {fn a b B} (h : AllOK fn (a ++ b) B) : AllOK fn b B :=
  fun st hs => h st (List.mem_append_right _ hs)

theorem fullM_allOK {fn us X e c k m code B a'} (h : FullMAt fl us X e c k m code B a') (hs : SlotsDecl fn X.E) :
    AllOK fn code B := by
  rcases h with ⟨_, _, _, _, _, hm, rfl, hf⟩ | ⟨_, _, _, _, _, hd⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, hf⟩
  · exact (mr_plain hm).allOK.append (fullR_allOK hf hs)
  · exact decR_allOK hd
  · exact (fullR_allOK hf hs).of_append

/-- The slots of a related activation's objects are declared. -/
theorem ActRAt.slotsDecl {ps us P a a'} (hA : ActRAt fl ps us P a a') {X : SCtx}
    (hX : X.E = (funcCtx Target.x86_64_linux P a.body).E) : SlotsDecl a'.fn X.E := by
  have hsl : ∀ x s, X.E.slotOf x = some s → (slotDecl a'.fn.slots s).isSome := by
    intro x s hx
    rw [hX] at hx
    obtain ⟨lv, hlv, hp⟩ := findIdx?_getElem hx
    have hf : (funcVars a.body).find? (·.name == x) ≠ none := by
      intro hn
      rw [List.find?_eq_none] at hn
      exact hn lv (List.mem_of_getElem? hlv) hp
    obtain ⟨lv', hlv'⟩ := Option.ne_none_iff_exists'.1 hf
    obtain ⟨d, hd, -⟩ := hA.ok.2 x s lv' hx hlv'
    rw [hd]; rfl
  refine ⟨hsl, fun x l hxl => ?_⟩
  rw [hX] at hxl
  obtain ⟨s₀, _, Sb, nn, hlow, hls₀, hsk⟩ := func_body_seekS hA.fn
  have hx : x ∈ Frontend.Typed.labelNames a.body.body := by
    rw [labelNames_eq]
    have hxl' : (labs a.body.body).idxOf? (some x) = some l := hxl
    unfold List.idxOf? at hxl'
    obtain ⟨hlt, he, -⟩ := List.findIdx?_eq_some_iff_getElem.mp hxl'
    simp only [beq_iff_eq] at he
    exact List.mem_filterMap.2 ⟨some x, he ▸ List.getElem_mem hlt, rfl⟩
  have hc := c_seek_label s₀ (by rw [labelNames_eq, hls₀, ← labelNames_eq]; exact hx)
  have hs := lowS_seek (swJ_label (X := funcCtx Target.x86_64_linux P a.body) (L := labs a.body.body) rfl hxl)
    hlow rfl
  cases hcs : C.seek (.label x) s₀ with
  | none => rw [hcs] at hc; cases hc
  | some p =>
    rw [hcs] at hs
    cases hls : Lc.seek (.label l) Sb with
    | none => rw [hls] at hs; exact hs.elim
    | some q₀ =>
      rw [hls] at hs
      obtain ⟨Y, -, -, hp, -⟩ := hs
      have hk := hsk (.label l)
      simp only [seekScopes, hls, Option.map_some] at hk
      obtain ⟨q, hq, hqs⟩ := Option.map_eq_some_iff.1 hk
      refine ⟨q.1, q.2, by rw [hq], fun ss hss s hs' => ?_⟩
      rw [mem_pathScopes, hqs, ← mem_pathScopes] at hss
      obtain ⟨xs, hxs⟩ := hp.scopes ss hss
      have : some s ∈ xs.map (funcCtx Target.x86_64_linux P a.body).E.slotOf := by
        rw [hxs]; exact List.mem_map_of_mem hs'
      obtain ⟨y, -, hy⟩ := List.mem_map.1 this
      exact hsl y s (by rw [hX]; exact hy)

theorem zeroRun_plain {G : Cfg.Ctx} {ρ mL rem mC} (h : ZeroRun G ρ mL rem mC) : Plain rem := by
  induction h with
  | done => exact Plain.nil
  | step _ _ _ _ _ ih =>
    obtain ⟨ρ', mL', hst⟩ := ‹∃ ρ' mL', _›
    exact Plain.cons trivial (ih ρ' mL' hst)

/-- **The code a statement match runs** has its `exit`s and `scope`s
`StOK`; or the match is of the loop of a zero initialisation still to
run (`StR.zeroS`), which has a step. -/
theorem StRAt.allOK {fn G ρ X i s k m S K m'} (h : StRAt fl G ρ X i s k m S K m') (hs : SlotsDecl fn X.E) :
    AllOK fn (cfg S K).1 (cfg S K).2 ∨
      ∀ (us : List Lc.Unit) (E : C.EnvSpec) (log : List C.Event) (a : Lc.Act) (stk : List Lc.Frame),
        a.ctx us = G → a.temps = ρ → ∃ l t, Lc.Step us E log (.stmt S K a stk m') l t := by
  cases h with
  | run hS hk hc _ => left; rw [hc]; exact (lowS_allOK hS (hk.ctxOK hs)).append (lowK_allOK hk hs)
  | ahead hk _ hc _ => left; rw [hc]; exact lowK_block_allOK hk hs rfl _ rfl
  | enter _ hk hc _ => left; rw [hc]; exact AllOK.cons (by trivial) (lowK_block_allOK hk hs rfl _ rfl)
  | init _ hi hk hc _ => left; rw [hc]; exact (lowIs_allOK hi).append (lowK_allOK hk hs)
  | zero _ hi hk hc hz =>
    left; rw [hc]; exact ((zeroRun_plain hz).allOK.append (lowIs_allOK hi)).append (lowK_allOK hk hs)
  | zeroS _ hi hk hz _ =>
    cases hz with
    | done hc _ _ => left; rw [hc]; exact (lowIs_allOK hi).append (lowK_allOK hk hs)
    | step _ hex _ _ => right; exact hex

/-- **The expression match's code is `CodeOK`** (the `codeOK` of
`ExprFacts`): its first statement, if any, is `StOK`. -/
theorem exprMatch_codeOK {ps us P X e c k a m mL code B a'} (hA : ActRAt fl ps us P a a')
    (hX : X.E = (funcCtx Target.x86_64_linux P a.body).E) (h : (exprMatchAt fl us).cur X e c k a m mL code B a') :
    CodeOK a'.fn code B := by
  rcases h with ⟨hf, -⟩ | hm | hv
  · exact (fullM_allOK hf (hA.slotsDecl hX)).codeOK
  · obtain ⟨i, rest, rfl, -⟩ := hm.head
    exact codeOK_instr
  · obtain ⟨i, rest, rfl, -⟩ := hv.head
    exact codeOK_instr

end VerifiedCC.Proof.Lower
