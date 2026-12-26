/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.CodeStmt

/-!
# The targets of a `switch` in a statement and in its lowering

A `switch` jumps to a `case` or `default` label of its body (`C.seek`,
`Lc.seek`, `selectCase`). In a lowered statement (`LowSAt`) the jump finds
the lowering of the label C's jump finds, or neither finds one
(`lowS_seek`, `lowS_selectCase`): the lowered code of expressions and
initialisers has no labels (`JFree`), and the frames of the two paths
correspond (`PathRAt`): the rest of a compound statement to the `seq` of
the rest's lowering (none for its last statement), a block to the
`scope` of its objects' slots, a loop's body to the `loop` and `block`
(and the `seq` of the test or step after the body) of its lowering.

Owner: lane A (`Lower.correct`).
-/

namespace VerifiedCC.Proof.Lower

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.IR VerifiedCC.Compile VerifiedCC.Compile.Lower

/-! ### Code with no jump and no label -/

/-- Every statement of the code has no jump and no label. -/
def JFree (code : List St) : Prop := code.all (·.jumpFree) = true

theorem JFree.nil : JFree [] := rfl

theorem JFree.append {a b : List St} (ha : JFree a) (hb : JFree b) : JFree (a ++ b) := by
  simp only [JFree, List.all_append, Bool.and_eq_true] at *; exact ⟨ha, hb⟩

theorem JFree.instr (i : Instr) : JFree [.instr i] := rfl

theorem JFree.endFull : JFree [.endFull] := rfl

theorem JFree.ite {w s} (c : Expr (.int w s)) {a b : St} (ha : a.jumpFree = true) (hb : b.jumpFree = true) :
    JFree [.ite c a b] := by
  simp [JFree, Lc.Stmt.jumpFree, ha, hb]

theorem jumpFree_seqList : ∀ l : List St, (seqList l).jumpFree = l.all (·.jumpFree)
  | [] => rfl
  | [s] => by simp [seqList]
  | s :: t :: l => by
    show (Lc.Stmt.seq s (seqList (t :: l))).jumpFree = _
    rw [Lc.Stmt.jumpFree, jumpFree_seqList (t :: l)]; simp

theorem JFree.seqJF {l : List St} (h : JFree l) : (seqList l).jumpFree = true := by
  rw [jumpFree_seqList]; exact h

theorem condR_jf {fl v n cc cv n'} (h : CondRAt fl v n cc cv n') : JFree cc := by
  cases h <;> rfl

theorem truthR_jf {fl x v st} (h : TruthRAt x fl v st) : JFree [st] := by
  cases h <;> rfl

theorem fltConvR_jf {v t n st} (h : FltConvR v t n st) : JFree [st] := by
  cases h <;> rfl

theorem ptrAddR_jf {p sc v sub n c x n'} (h : PtrAddR p sc v sub n c x n') : JFree c := by
  cases h <;> rfl

theorem offR_jf {base off n c a n'} (h : OffR base off n c a n') : JFree c := by
  cases h <;> rfl

theorem setsFrom_jf : ∀ (n : Nat) (es : List AExpr), JFree (Overflow.setsFrom n es)
  | _, [] => .nil
  | n, ⟨_, _⟩ :: es => (JFree.instr _).append (setsFrom_jf (n + 1) es)

theorem ovfCode_jf (n : Nat) (es : List AExpr) (wk sk rk ep al) : JFree (Overflow.code n es wk sk rk ep al) :=
  (setsFrom_jf n es).append (.instr _)

mutual
theorem lowR_jf {fl : Bool} {X : ECtx} {e n code r n'} : LowRAt X fl e n code r n' → JFree code
  | .intConst _ | .sizeofType _ | .alignofType _ => .nil
  | .load h _ _ _ _ => (lowL_jf h).append (.instr _)
  | .arrayDecay h | .funDecay h => lowL_jf h
  | .toVoid h | .nullPtr h _ | .nullKeep h | .ptrPtr h => lowR_jf h
  | .ptrToInt h _ => (lowR_jf h).append (.instr _)
  | .intToPtr h => (lowR_jf h).append (.instr _)
  | .convInt _ h _ => (lowR_jf h).append (.instr _)
  | .convPtr _ h _ => lowR_jf h
  | .unary h _ => (lowR_jf h).append (.instr _)
  | .builtin h _ => (lowR_jf h).append (.instr _)
  | .vaStart h | .vaEnd h => (lowR_jf h).append (.instr _)
  | .vaArg _ _ h => (lowR_jf h).append (.instr _)
  | .unreachable => .nil
  | .trap => rfl
  | .overflow _ ha _ _ _ => (lowArgs_jf ha).append (ovfCode_jf _ _ _ _ _ _ _)
  | .memcpyLen _ => .nil
  | .memcpy _ ha => (lowArgs_jf ha).append (.instr _)
  | .vaCopy ha => (lowArgs_jf ha).append (.instr _)
  | .logNot h hc => ((lowR_jf h).append (condR_jf hc)).append (.instr _)
  | .toBool h hc => ((lowR_jf h).append (condR_jf hc)).append (.instr _)
  | .arith ha hb _ _ => ((lowR_jf ha).append (lowR_jf hb)).append (.instr _)
  | .cmpPtr ha hb => ((lowR_jf ha).append (lowR_jf hb)).append (.instr _)
  | .cmpInt _ ha hb => ((lowR_jf ha).append (lowR_jf hb)).append (.instr _)
  | .ptrAdd ha hb hx => ((lowR_jf ha).append (lowR_jf hb)).append (ptrAddR_jf hx)
  | .ptrDiff ha hb _ => ((lowR_jf ha).append (lowR_jf hb)).append (.instr _)
  | .logAnd ha hc hb ht =>
    ((lowR_jf ha).append (condR_jf hc)).append (.ite _ ((lowR_jf hb).append (truthR_jf ht)).seqJF rfl)
  | .logOr ha hc hb ht =>
    ((lowR_jf ha).append (condR_jf hc)).append (.ite _ rfl ((lowR_jf hb).append (truthR_jf ht)).seqJF)
  | .condVoid _ hc hct ha hb =>
    ((lowR_jf hc).append (condR_jf hct)).append (.ite _ (lowR_jf ha).seqJF (lowR_jf hb).seqJF)
  | .condVal _ hc hct _ ha hb =>
    ((lowR_jf hc).append (condR_jf hct)).append
      (.ite _ ((lowR_jf ha).append (.instr _)).seqJF ((lowR_jf hb).append (.instr _)).seqJF)
  | .comma ha hb => (lowR_jf ha).append (lowR_jf hb)
  | .addrOf h => lowL_jf h
  | .assign hl _ hr _ _ => ((lowL_jf hl).append (lowR_jf hr)).append (.instr _)
  | .assignAgg _ _ hl he _ => ((lowL_jf hl).append (lowL_jf he)).append (.instr _)
  | .compound hl hr _ _ _ _ _ => ((lowL_jf hl).append (lowR_jf hr)).append rfl
  | .ptrCompound hl hr _ hx =>
    ((((lowL_jf hl).append (lowR_jf hr)).append (.instr _)).append (ptrAddR_jf hx)).append (.instr _)
  | .incDec hl _ _ _ _ => (lowL_jf hl).append rfl
  | .ptrIncDec hl _ => (lowL_jf hl).append rfl
  | .vload h _ _ _ _ => (lowL_jf h).append (.instr _)
  | .vassign hl _ hr _ _ _ => ((lowL_jf hl).append (lowR_jf hr)).append (.instr _)
  | .vcompound hl hr _ _ _ _ _ _ => ((lowL_jf hl).append (lowR_jf hr)).append rfl
  | .vptrCompound hl hr _ hx _ _ =>
    ((((lowL_jf hl).append (lowR_jf hr)).append (.instr _)).append (ptrAddR_jf hx)).append (.instr _)
  | .vincDec hl _ _ _ _ _ => (lowL_jf hl).append rfl
  | .vptrIncDec hl _ _ _ => (lowL_jf hl).append rfl
  | .aload h _ _ => (lowL_jf h).append (.instr _)
  | .astore hl _ _ hr | .axchg hl _ hr => ((lowL_jf hl).append (lowR_jf hr)).append (.instr _)
  | .armwOld _ _ _ _ _ _ hl hr | .armwNew _ _ _ _ _ _ hl hr _ => ((lowL_jf hl).append (lowR_jf hr)).append rfl
  | .afence | .asfence => rfl
  | .bfload h _ => (lowL_jf h).append (.instr _)
  | .bfassign hl _ hr => ((lowL_jf hl).append (lowR_jf hr)).append rfl
  | .bfcompound hl _ hr _ _ _ => ((lowL_jf hl).append (lowR_jf hr)).append rfl
  | .bfincDec hl _ _ _ => (lowL_jf hl).append rfl
  | .vlaSizeof h => lowR_jf h
  | .vlaBoundExpr hs _ _ hr => ((lowR_jf hs).append (.instr _)).append (lowR_jf hr)
  | .vmPtrAdd hp hi hs => (((lowR_jf hp).append (lowR_jf hi)).append (lowR_jf hs)).append (.instr _)
  | .vmPtrDiff ha hb hs _ => (((lowR_jf ha).append (lowR_jf hb)).append (lowR_jf hs)).append (.instr _)
  | .vmPtrCompound _ hl hi hs _ => (((lowL_jf hl).append (lowR_jf hi)).append (lowR_jf hs)).append rfl
  | .vmPtrIncDec _ hl hs _ => ((lowL_jf hl).append (lowR_jf hs)).append rfl
  | .callVoid hc ha _ _ => ((calleeR_jf hc).append (lowArgs_jf ha)).append (.instr _)
  | .callVal hc ha _ _ => ((calleeR_jf hc).append (lowArgs_jf ha)).append (.instr _)
  | .fconst32 _ | .fconst64 _ => .nil
  | .fltConv _ h _ _ hst => (lowR_jf h).append (fltConvR_jf hst)
  | .fneg h _ => (lowR_jf h).append (.instr _)
  | .farith ha hb _ _ => ((lowR_jf ha).append (lowR_jf hb)).append (.instr _)
  | .fcmp _ ha hb _ => ((lowR_jf ha).append (lowR_jf hb)).append (.instr _)
  | .fcompound hl hr _ _ _ _ _ _ hy hz => by
    refine ((lowL_jf hl).append (lowR_jf hr)).append ?_
    cases hy <;> cases hz <;> rfl
  | .fincDec hl _ _ _ _ => (lowL_jf hl).append rfl
theorem lowL_jf {fl : Bool} {X : ECtx} {e n code a n'} : LowLAt X fl e n code a n' → JFree code
  | .local _ | .global _ | .str _ _ => .nil
  | .deref h => lowR_jf h
  | .member h _ => (lowL_jf h).append (.instr _)
theorem calleeR_jf {fl : Bool} {X : ECtx} {e n code c n'} : CalleeRAt X fl e n code c n' → JFree code
  | .direct _ _ => .nil
  | .indirect _ h => lowR_jf h
theorem lowArgs_jf {fl : Bool} {X : ECtx} {es n code vs n'} : LowArgsAt X fl es n code vs n' → JFree code
  | .nil => .nil
  | .cons h hs => (lowR_jf h).append (lowArgs_jf hs)
end

theorem zeroL_jf {base : Expr .ptr} {es : Nat} {k n cs n'} (h : ZeroL base es k n cs n') : JFree cs := by
  cases h <;> rfl

theorem strSt_jf {s : SlotId} {off bs n cs n'} (h : StrSt s off bs n cs n') : JFree cs := by
  induction h with
  | nil => exact .nil
  | cons _ _ ho _ ih => exact ((offR_jf ho).append (.instr _)).append ih

theorem strFill_jf {s : SlotId} {o w count N n cs n'} (h : StrFill s o w count N n cs n') : JFree cs := by
  cases h with
  | none => exact .nil
  | some _ ho hz => exact (offR_jf ho).append (zeroL_jf hz)

theorem lowI_jf {fl : Bool} {X : SCtx} {s ty i n st n'} (h : LowIAt fl X s ty i n st n') : st.jumpFree = true := by
  cases h with
  | store _ _ _ hl ho => exact (((lowR_jf hl).append (offR_jf ho)).append (.instr _)).seqJF
  | zero _ _ ho hz => exact ((offR_jf ho).append (zeroL_jf hz)).seqJF
  | string _ _ hs hf => exact ((strSt_jf hs).append (strFill_jf hf)).seqJF

theorem memCall_jf {fl : Bool} {X : ECtx} {fn args fty n code p n'} (h : MemCallAt X fl fn args fty n code p n') :
    JFree code := by
  cases h with
  | mk _ _ hc ha _ _ _ _ => exact ((calleeR_jf hc).append (lowArgs_jf ha)).append rfl

/-- The code of `f(args);` (`LowSAt.callMem`). -/
theorem callMemS_jf {fl : Bool} {X : ECtx} {fn args fty n code p n'} (h : MemCallAt X fl fn args fty n code p n') :
    JFree (code ++ [.endFull]) := (memCall_jf h).append .endFull

/-- The code of `x = f(args);` (`LowSAt.assignMem`): the destination's,
the call's, the `copy`, then `endFull`. -/
theorem assignMemS_jf {fl : Bool} {X : ECtx} {lv n cl a n₁ fn args fty code p n' i} (hl : LowLAt X fl lv n cl a n₁)
    (h : MemCallAt X fl fn args fty n₁ code p n') : JFree (cl ++ code ++ [.instr i, .endFull]) :=
  ((lowL_jf hl).append (memCall_jf h)).append rfl

theorem lowIs_jf {fl : Bool} {X : SCtx} {s ty steps n sts n'} (h : LowIsAt fl X s ty steps n sts n') : JFree sts := by
  induction h with
  | nil => exact .nil
  | cons hi _ ih =>
    simp only [JFree, List.all_cons, lowI_jf hi, Bool.true_and]; exact ih
  | zrun _ _ _ _ ho hz _ ih =>
    simp only [JFree, List.all_cons, ((offR_jf ho).append (zeroL_jf hz)).seqJF, Bool.true_and]; exact ih

theorem condS_jf {fl : Bool} {X : SCtx} {c n sc cv n'} (h : CondSAt fl X c n sc cv n') : sc.jumpFree = true := by
  cases h with
  | mk hl hc => exact ((lowR_jf hl).append (condR_jf hc)).seqJF

theorem testS_jf {fl : Bool} {X : SCtx} {c n t n'} (h : TestSAt fl X c n t n') : t.jumpFree = true := by
  cases h with
  | mk hc => simp [Lc.Stmt.jumpFree, condS_jf hc]

theorem lowStep_jf {fl : Bool} {X : SCtx} {s n st n'} (h : LowStepAt fl X s n st n') : st.jumpFree = true := by
  cases h with
  | some hl => exact (lowR_jf hl).seqJF
  | none => rfl

theorem swV_jf {fl : Bool} {X : SCtx} {e n sc v n'} (h : SwVAt fl X e n sc v n') : sc.jumpFree = true := by
  cases h with
  | mk hl => exact (lowR_jf hl).seqJF

/-- A jump finds no target in a statement with no label. -/
theorem seek_jf (J : Lc.JumpTo) : ∀ {st : St}, st.jumpFree = true → Lc.seek J st = none
  | .skip, _ | .instr _, _ | .exit _, _ | .ret _, _ | .trap, _ | .dynAlloc .., _ | .dynFree _, _ | .dynExit .., _
  | .alloca .., _  | .callMem .., _  | .endFull, _ => rfl
  | .seq a b, h => by
    simp only [Lc.Stmt.jumpFree, Bool.and_eq_true] at h
    simp [Lc.seek, seek_jf J h.1, seek_jf J h.2]
  | .ite _ a b, h => by
    simp only [Lc.Stmt.jumpFree, Bool.and_eq_true] at h
    simp [Lc.seek, seek_jf J h.1, seek_jf J h.2]
  | .block b, h | .loop b, h | .scope _ b, h => by
    simp only [Lc.Stmt.jumpFree] at h; simp [Lc.seek, seek_jf J h]
  | .label .., h | .case .., h | .dflt .., h | .goto .., h | .switch .., h => by simp [Lc.Stmt.jumpFree] at h

/-! ### The `goto` paths of the lowered body (`setPaths`) -/

/-- `setPaths` leaves a statement with no jump unchanged. -/
theorem setPaths_id_of_jf (B : St) : ∀ {st : St}, st.jumpFree = true → setPaths B st = st
  | .skip, _ | .instr _, _ | .exit _, _ | .ret _, _ | .trap, _ | .dynAlloc .., _ | .dynFree _, _ | .alloca .., _  | .callMem .., _  | .endFull, _ => rfl
  | .seq a b, h | .ite _ a b, h => by
    simp only [Lc.Stmt.jumpFree, Bool.and_eq_true] at h
    simp [setPaths, setPaths_id_of_jf B h.1, setPaths_id_of_jf B h.2]
  | .block b, h | .loop b, h | .scope _ b, h | .dynExit _ b, h => by
    simp only [Lc.Stmt.jumpFree] at h; simp [setPaths, setPaths_id_of_jf B h]
  | .label .., h | .case .., h | .dflt .., h | .goto .., h | .switch .., h => by simp [Lc.Stmt.jumpFree] at h

theorem setPaths_seqList_map (B : St) : ∀ l : List St, setPaths B (seqList l) = seqList (l.map (setPaths B))
  | [] => rfl
  | [_] => rfl
  | st :: st' :: l => by
    show Lc.Stmt.seq (setPaths B st) (setPaths B (seqList (st' :: l))) = _
    rw [setPaths_seqList_map B (st' :: l)]; rfl

theorem setPaths_seqList_jf (B : St) {l : List St} (h : JFree l) : setPaths B (seqList l) = seqList l :=
  setPaths_id_of_jf B h.seqJF

/-- The lowering of a statement is still one once its `goto`s' paths are
set (`LowSAt.goto` takes any path). -/
theorem lowS_setPaths (B : St) {fl : Bool} {X : SCtx} {s : Stmt} {n : Nat} {S : St} {n' : Nat}
    (h : LowSAt fl X s n S n') : LowSAt fl X s n (setPaths B S) n' := by
  apply LowSAt.rec
    (motive_1 := fun X s n S n' _ => LowSAt fl X s n (setPaths B S) n')
    (motive_2 := fun _ _ _ _ _ _ => True)
    (motive_3 := fun X ss n sts n' _ => LowSLAt fl X ss n (sts.map (setPaths B)) n') (t := h)
  case expr => intro X e n code r n₁ hm hl; rw [setPaths_seqList_jf B (lowR_jf hl)]; exact .expr hm hl
  case callMem =>
    intro X e fn args fty n code p n₁ hm hl; rw [setPaths_seqList_jf B (callMemS_jf hl)]; exact .callMem hm hl
  case assignMem =>
    intro X e lv k fn args fty n cl a n₁ code p n₂ sz hm hv hne hc hll hl
    rw [setPaths_seqList_jf B (assignMemS_jf hll hl)]; exact .assignMem hm hv hne hc hll hl
  case init =>
    intro X x steps n s lv sts n₁ h1 h2 hi; rw [setPaths_seqList_jf B (lowIs_jf hi)]; exact .init h1 h2 hi
  case block =>
    intro X xs body n ss sts n₁ hxs _ ih
    simp only [setPaths, setPaths_seqList_map]; exact .block hxs ih
  case stmtExpr =>
    intro X e body n sts n₁ hv hok _ ih
    rw [setPaths_seqList_map]; exact .stmtExpr hv hok ih
  case ite =>
    intro X c t e n sc cv n₁ st n₂ se n₃ hc _ _ iht ihe
    simp only [setPaths, setPaths_id_of_jf B (condS_jf hc)]; exact .ite hc iht ihe
  case «while» =>
    intro X c body n test n₁ b n₂ ht _ ih
    simp only [setPaths, setPaths_id_of_jf B (testS_jf ht)]; exact .while ht ih
  case doWhile =>
    intro X body c n b n₁ test n₂ _ ht ih
    simp only [setPaths, setPaths_id_of_jf B (testS_jf ht)]; exact .doWhile ih ht
  case forTest =>
    intro X c step body n test n₁ b n₂ st n₃ _ ht _ hs ih _
    simp only [setPaths, setPaths_id_of_jf B (testS_jf ht), setPaths_id_of_jf B (lowStep_jf hs)]
    exact .forTest ht ih hs
  case forNone =>
    intro X step body n b n₂ st n₃ _ _ hs ih _
    simp only [setPaths, setPaths_id_of_jf B (lowStep_jf hs)]; exact .forNone ih hs
  case brk => intro X k n h; exact .brk h
  case cont => intro X k n h; exact .cont h
  case retSome =>
    intro X e n code r n₁ hk hl
    simp only [setPaths, setPaths_seqList_jf B (lowR_jf hl)]; exact .retSome hk hl
  case retMem =>
    intro X v xt xc xl fc fe rp ty c l k n code a n₁ m hk hv hm hl
    simp only [setPaths, setPaths_seqList_jf B (lowL_jf hl)]; exact .retMem hk hv hm hl
  case retNone => intro X n; exact .retNone
  case null => intro X n; exact .null
  case switch =>
    intro X e body n sc v n₁ b n₂ hv _ ih
    simp only [setPaths, setPaths_id_of_jf B (swV_jf hv)]; exact .switch hv ih
  case case => intro X lo hi t n b n₁ l _ ih; exact .case ih
  case dflt => intro X t n b n₁ l _ ih; exact .dflt ih
  case label => intro X lb t n b n₁ l hl _ ih; exact .label hl ih
  case goto => intro X lb n l path hl; exact .goto hl
  case vlaBound =>
    intro X x sz n cs w sg e n₁ sl al hl hsl hal
    rw [setPaths_seqList_jf B ((lowR_jf hl).append (.instr _))]; exact .vlaBound hl hsl hal
  case vmDecl => intro X x n; exact .vmDecl
  case vmStatic => intro X g t n; exact .vmStatic
  case some => intros; trivial
  case none => intros; trivial
  case nil => intro X n; exact .nil
  case cons => intro X s ss n st n₁ sts n₂ _ _ ih ihs; exact .cons ih ihs

/-! ### The paths of a `switch`'s jumps -/

/-- The jumps of a `switch`, in C and in `Lc`: to the `case` label whose
range holds `v`, to the `default` label. -/
inductive SwJ (lab : String → Option Nat) : C.JumpTo → Lc.JumpTo → Prop
  | case (v : Int) : SwJ lab (.case v) (.case v)
  | dflt : SwJ lab .dflt .dflt
  /-- A `goto`'s: the label named `x`, at its number `l`, which no other
  label has (`lab`, the function's numbering). -/
  | label {x : String} {l : Nat} : lab x = some l → (∀ y, lab y = some l → y = x) →
      SwJ lab (.label x) (.label l)

/-- `PathRAt fl X fs fs' Y`: the frames `fs` of a path into a C statement
lowered in the context `X`, and the frames `fs'` of the path into its
lowering, to a target lowered in the context `Y`. -/
inductive PathRAt (fl : Bool) : SCtx → List C.PathFrame → List Lc.PathFrame → SCtx → Prop
  | nil {X} : PathRAt fl X [] [] X
  /-- The rest of a compound statement after its last statement: no
  `seq` in the lowering (`seqList`). -/
  | last {X fs fs' Y} : PathRAt fl X fs fs' Y → PathRAt fl X (.seq [] :: fs) fs' Y
  /-- The rest of a compound statement, lowered to `st :: sts`. -/
  | seq {X rest n st sts n₁ fs fs' Y} : LowSLAt fl X rest n (st :: sts) n₁ → PathRAt fl X fs fs' Y →
      PathRAt fl X (.seq rest :: fs) (.seq (seqList (st :: sts)) :: fs') Y
  /-- A block: the `scope` of its objects' slots. -/
  | block {X xs ss fs fs' Y} : xs.map X.E.slotOf = ss.map some → PathRAt fl X fs fs' Y →
      PathRAt fl X (.block xs :: fs) (.scope ss :: fs') Y
  | loopWhile {X c body n test n₁ b n₂ fs fs' Y} : TestSAt fl X c n test n₁ → LowSAt fl X.loopBody body n₁ b n₂ →
      PathRAt fl X.loopBody fs fs' Y →
      PathRAt fl X (.loopWhile c body :: fs) (.loop (.seq test (.block b)) :: .block :: fs') Y
  | loopDo {X body c n b n₁ test n₂ fs fs' Y} : LowSAt fl X.loopBody body n b n₁ → TestSAt fl X c n₁ test n₂ →
      PathRAt fl X.loopBody fs fs' Y →
      PathRAt fl X (.loopDo body c :: fs) (.loop (.seq (.block b) test) :: .seq test :: .block :: fs') Y
  | loopForTest {X c step body n test n₁ b n₂ st n₃ fs fs' Y fi} : TestSAt fl X c n test n₁ →
      LowSAt fl X.loopBody body n₁ b n₂ → LowStepAt fl X step n₂ st n₃ → PathRAt fl X.loopBody fs fs' Y →
      PathRAt fl X (.loopFor (some c) step body fi :: fs) (.loop (.seq test (.seq (.block b) st)) :: .seq st :: .block :: fs') Y
  | loopForNone {X step body n b n₂ st n₃ fs fs' Y fi} : LowSAt fl X.loopBody body n b n₂ →
      LowStepAt fl X step n₂ st n₃ → PathRAt fl X.loopBody fs fs' Y →
      PathRAt fl X (.loopFor none step body fi :: fs) (.loop (.seq .skip (.seq (.block b) st)) :: .seq st :: .block :: fs') Y
  /-- A nested `switch`, which only a `goto` enters: its body counts as a
  `block` in `Lc`. -/
  | switch {X fs fs' Y} : PathRAt fl X.switchBody fs fs' Y → PathRAt fl X (.endSwitch :: fs) (.block :: fs') Y

abbrev PathR := PathRAt false

variable {fl : Bool}

/-- The context of the target has the objects and variables of the
context of the statement. -/
theorem PathRAt.ctx {X fs fs' Y} (h : PathRAt fl X fs fs' Y) : Y.E = X.E ∧ Y.vars = X.vars ∧ Y.lab = X.lab := by
  induction h with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | last _ ih | seq _ _ ih | block _ _ ih | switch _ ih => exact ih
  | loopWhile _ _ _ ih | loopDo _ _ _ ih | loopForTest _ _ _ _ ih | loopForNone _ _ _ ih => exact ih

/-- The `scope`s of the lowered path are those of the C path's blocks. -/
theorem PathRAt.scopes {X fs fs' Y} (h : PathRAt fl X fs fs' Y) :
    ∀ ss, Lc.PathFrame.scope ss ∈ fs' → ∃ xs : List String, xs.map X.E.slotOf = ss.map some := by
  induction h with
  | nil => intro ss h; cases h
  | last _ ih => exact ih
  | seq _ _ ih =>
    intro ss h; rcases List.mem_cons.1 h with h | h
    · cases h
    · exact ih ss h
  | @block _ xs ss₀ _ _ _ hx _ ih =>
    intro ss h; rcases List.mem_cons.1 h with h | h
    · cases h; exact ⟨xs, hx⟩
    · exact ih ss h
  | loopWhile _ _ _ ih =>
    intro ss h
    simp only [List.mem_cons, reduceCtorEq, false_or] at h
    exact ih ss h
  | loopDo _ _ _ ih | loopForTest _ _ _ _ ih | loopForNone _ _ _ ih | switch _ ih =>
    intro ss h
    simp only [List.mem_cons, reduceCtorEq, false_or] at h
    exact ih ss h

/-- What C's and `Lc`'s jumps find in a statement and in its lowering:
neither a target, or both, the lowering of C's, along related paths. -/
def SeekRAt (fl : Bool) (X : SCtx) : Option (List C.PathFrame × Stmt) → Option (List Lc.PathFrame × St) → Prop
  | none, none => True
  | some p, some q => ∃ Y n n', PathRAt fl X p.1 q.1 Y ∧ LowSAt fl Y p.2 n q.2 n'
  | _, _ => False

abbrev SeekR := SeekRAt false

theorem SeekRAt.orElse {X : SCtx} {o₁ o₂ : Option (List C.PathFrame × Stmt)} {o₁' o₂' : Option (List Lc.PathFrame × St)}
    (h₁ : SeekRAt fl X o₁ o₁') (h₂ : SeekRAt fl X o₂ o₂') : SeekRAt fl X (o₁.orElse fun _ => o₂) (o₁'.orElse fun _ => o₂') := by
  cases o₁ <;> cases o₁' <;> simp_all [SeekRAt, Option.orElse]

theorem SeekRAt.map {X X₁ : SCtx} {f : List C.PathFrame → List C.PathFrame} {g : List Lc.PathFrame → List Lc.PathFrame}
    (hf : ∀ fs fs' Y, PathRAt fl X₁ fs fs' Y → PathRAt fl X (f fs) (g fs') Y) :
    ∀ {o o'}, SeekRAt fl X₁ o o' → SeekRAt fl X (o.map fun p => (f p.1, p.2)) (o'.map fun p => (g p.1, p.2))
  | none, none, _ => trivial
  | some _, some _, ⟨Y, n, n', hp, hl⟩ => ⟨Y, n, n', hf _ _ _ hp, hl⟩
  | none, some _, h | some _, none, h => h.elim

/-! ### The jumps in a statement and in its lowering -/

theorem SwJ.hits_case {lab J J'} (h : SwJ lab J J') (lo hi : Int) (t : Stmt) (l : Nat) (b : St) :
    J.hits (.case lo hi t) = J'.hits (.case l lo hi b) := by
  cases h <;> rfl

theorem SwJ.hits_dflt {lab J J'} (h : SwJ lab J J') (t : Stmt) (l : Nat) (b : St) :
    J.hits (.default t) = J'.hits (.dflt l b) := by
  cases h <;> rfl

theorem SwJ.hits_label {lab J J'} (h : SwJ lab J J') {x : String} {l : Nat} (hx : lab x = some l) (t : Stmt) (b : St) :
    J.hits (.label x t) = J'.hits (.label l b) := by
  cases h with
  | case | dflt => rfl
  | @label y k hy hu =>
    simp only [C.JumpTo.hits, Lc.JumpTo.hits]
    by_cases e : y = x
    · subst e; rw [hx] at hy; cases hy; simp
    · have : l ≠ k := fun h' => e (hu x (h' ▸ hx)).symm
      have h1 : (y == x) = false := by simpa using e
      have h2 : (k == l) = false := by simpa using Ne.symm this
      rw [h1, h2]

theorem lc_seek_seq_left {J : Lc.JumpTo} {a b : St} (h : Lc.seek J a = none) : Lc.seek J (.seq a b) = Lc.seek J b := by
  simp [Lc.seek, h]

theorem lc_seek_seq_right {J : Lc.JumpTo} {a b : St} (h : Lc.seek J b = none) :
    Lc.seek J (.seq a b) = (Lc.seek J a).map fun p => (.seq b :: p.1, p.2) := by
  simp only [Lc.seek]
  cases Lc.seek J a <;> simp [h]

theorem lc_seek_block {J : Lc.JumpTo} {b : St} : Lc.seek J (.block b) = (Lc.seek J b).map fun p => (.block :: p.1, p.2) := by
  simp only [Lc.seek]

theorem lc_seek_loop {J : Lc.JumpTo} {b : St} :
    Lc.seek J (.loop b) = (Lc.seek J b).map fun p => (.loop b :: p.1, p.2) := by
  simp only [Lc.seek]

theorem lc_seek_scope {J : Lc.JumpTo} {ss : List SlotId} {b : St} :
    Lc.seek J (.scope ss b) = (Lc.seek J b).map fun p => (.scope ss :: p.1, p.2) := by
  simp only [Lc.seek]

theorem c_seekArr {J : C.JumpTo} (body : Array Stmt) : C.seekArr J body = C.seekList J body.toList := by
  cases body; simp [C.seekArr]

mutual
/-- A jump finds no target in the statements of a statement expression at
statement position (`seStmtOk`: they have no label). -/
theorem seek_seOk (J : C.JumpTo) : ∀ {s : Stmt}, Frontend.seStmtOk s = true → C.seek J s = none
  | .expr _, _ | .null, _ => by simp [C.seek]
  | .block xs body, h => by
    obtain ⟨ss⟩ := body
    simp only [Frontend.seStmtOk, Frontend.seStmtsOk, Bool.and_eq_true] at h
    simp [C.seek, C.seekArr, seekList_seOk J h.2]
  | .ite _ t e, h => by
    simp only [Frontend.seStmtOk, Bool.and_eq_true] at h
    simp [C.seek, seek_seOk J h.1, seek_seOk J h.2]
  | .while _ b, h | .doWhile b _, h | .for _ _ b _, h => by
    simp only [Frontend.seStmtOk] at h; simp [C.seek, seek_seOk J h]
  | .init .., h | .switch .., h | .case .., h | .default _, h | .label .., h | .goto _, h | .computedGoto _, h
  | .break, h | .continue, h | .ret _, h | .vlaBound .., h | .vlaAlloc .., h | .vlaFree _, h | .vlaExit .., h
  | .vmDecl _, h | .vmStatic .., h | .asm .., h | .pragma _, h => by simp [Frontend.seStmtOk] at h

theorem seekList_seOk (J : C.JumpTo) : ∀ {ss : List Stmt}, Frontend.seStmtListOk ss = true → C.seekList J ss = none
  | [], _ => rfl
  | s :: ss, h => by
    simp only [Frontend.seStmtListOk, Bool.and_eq_true] at h
    simp [C.seekList, seek_seOk J h.1, seekList_seOk J h.2]
end

/-- **The jumps of a `switch` in a lowered statement** find the lowering
of the target C's jumps find, along related paths, or neither finds
one. -/
theorem lowS_seek {J : C.JumpTo} {J' : Lc.JumpTo} {X₀ : SCtx} (hJ : SwJ X₀.lab J J') {X : SCtx} {s : Stmt} {n : Nat} {S : St} {n' : Nat}
    (h : LowSAt fl X s n S n') (hX : X.lab = X₀.lab) : SeekRAt fl X (C.seek J s) (Lc.seek J' S) := by
  revert hX
  apply LowSAt.rec
    (motive_1 := fun X s _ S _ _ => X.lab = X₀.lab → SeekRAt fl X (C.seek J s) (Lc.seek J' S))
    (motive_2 := fun _ _ _ _ _ _ => True)
    (motive_3 := fun X ss _ sts _ _ => X.lab = X₀.lab → SeekRAt fl X (C.seekList J ss) (Lc.seek J' (seqList sts))) (t := h)
  case expr =>
    intro X e n code r n₁ _ hl _
    rw [seek_jf J' (lowR_jf hl).seqJF]; cases hJ <;> simp [C.seek, SeekRAt]
  case callMem =>
    intro X e fn args fty n code p n₁ _ hl _
    rw [seek_jf J' (callMemS_jf hl).seqJF]; cases hJ <;> simp [C.seek, SeekRAt]
  case assignMem =>
    intro X e lv k fn args fty n cl a n₁ code p n₂ sz _ _ _ _ hll hl _
    rw [seek_jf J' (assignMemS_jf hll hl).seqJF]; cases hJ <;> simp [C.seek, SeekRAt]
  case init =>
    intro X x steps n s lv sts n₁ _ _ hi _
    rw [seek_jf J' (lowIs_jf hi).seqJF]; cases hJ <;> simp [C.seek, SeekRAt]
  case block =>
    intro X xs body n ss sts n₁ hxs _ ih hX
    simp only [C.seek, c_seekArr, lc_seek_scope]
    exact (ih hX).map fun _ _ _ hp => .block hxs hp
  case stmtExpr =>
    intro X e body n sts n₁ _ hok _ ih hX
    obtain ⟨ss⟩ := body
    have hc : C.seekList J ss = none := seekList_seOk J (by simpa [Frontend.seStmtsOk] using hok)
    have := ih hX
    simp only [hc] at this
    simp only [C.seek]
    revert this; cases Lc.seek J' (seqList sts) <;> simp [SeekRAt]
  case ite =>
    intro X c t e n sc cv n₁ st n₂ se n₃ hc _ _ iht ihe hX
    rw [lc_seek_seq_left (seek_jf J' (condS_jf hc))]
    simp only [C.seek, Lc.seek]
    exact (iht hX).orElse (ihe hX)
  case «while» =>
    intro X c body n test n₁ b n₂ ht _ ih hX
    simp only [C.seek, lc_seek_loop, lc_seek_seq_left (seek_jf J' (testS_jf ht)), lc_seek_block, Option.map_map]
    exact (ih hX).map fun _ _ _ hp => .loopWhile ht ‹_› hp
  case doWhile =>
    intro X body c n b n₁ test n₂ hb ht ih hX
    simp only [C.seek, lc_seek_loop, lc_seek_seq_right (seek_jf J' (testS_jf ht)), lc_seek_block, Option.map_map]
    exact (ih hX).map fun _ _ _ hp => .loopDo hb ht hp
  case forTest =>
    intro X c step body n test n₁ b n₂ st n₃ _ ht hb hs ih _ hX
    simp only [C.seek, lc_seek_loop, lc_seek_seq_left (seek_jf J' (testS_jf ht)),
      lc_seek_seq_right (seek_jf J' (lowStep_jf hs)), lc_seek_block, Option.map_map]
    exact (ih hX).map fun _ _ _ hp => .loopForTest ht hb hs hp
  case forNone =>
    intro X step body n b n₂ st n₃ _ hb hs ih _ hX
    simp only [C.seek, lc_seek_loop, lc_seek_seq_left (J := J') (a := .skip) rfl,
      lc_seek_seq_right (seek_jf J' (lowStep_jf hs)), lc_seek_block, Option.map_map]
    exact (ih hX).map fun _ _ _ hp => .loopForNone hb hs hp
  case brk => intros; cases hJ <;> simp [C.seek, Lc.seek, SeekRAt]
  case cont => intros; cases hJ <;> simp [C.seek, Lc.seek, SeekRAt]
  case retSome =>
    intro X e n code r n₁ _ hl _
    rw [lc_seek_seq_left (seek_jf J' (lowR_jf hl).seqJF)]
    cases hJ <;> simp [C.seek, Lc.seek, SeekRAt]
  case retMem =>
    intro X v xt xc xl fc fe rp ty c l k n code a n₁ m _ _ _ hl _
    rw [lc_seek_seq_left (seek_jf J' (lowL_jf hl).seqJF)]
    cases hJ <;> simp [C.seek, Lc.seek, SeekRAt]
  case retNone => intros; cases hJ <;> simp [C.seek, Lc.seek, SeekRAt]
  case null => intros; cases hJ <;> simp [C.seek, Lc.seek, SeekRAt]
  case switch =>
    intro X e body n sc v n₁ b n₂ hv _ ih hX
    rw [lc_seek_seq_left (seek_jf J' (swV_jf hv))]
    cases hJ with
    | case | dflt => simp [C.seek, Lc.seek, SeekRAt]
    | label hx hu =>
      simp only [C.seek, Lc.seek]
      exact (ih hX).map fun _ _ _ hp => .switch hp
  case case =>
    intro X lo hi t n b n₁ l ht ih hX
    simp only [C.seek, Lc.seek, hJ.hits_case lo hi t l b]
    split
    · exact ⟨X, _, _, .nil, .case ht⟩
    · exact ih hX
  case dflt =>
    intro X t n b n₁ l ht ih hX
    simp only [C.seek, Lc.seek, hJ.hits_dflt t l b]
    split
    · exact ⟨X, _, _, .nil, .dflt ht⟩
    · exact ih hX
  case label =>
    intro X lb t n b n₁ l hl ht ih hX
    simp only [C.seek, Lc.seek, hJ.hits_label (hX ▸ hl) t b]
    split
    · exact ⟨X, _, _, .nil, .label hl ht⟩
    · exact ih hX
  case goto => intros; cases hJ <;> simp [C.seek, Lc.seek, SeekRAt]
  case vlaBound =>
    intro X x sz n cs w sg e n₁ sl al hl _ _ _
    rw [seek_jf J' ((lowR_jf hl).append (.instr _)).seqJF]; cases hJ <;> simp [C.seek, SeekRAt]
  case vmDecl => intros; cases hJ <;> simp [C.seek, Lc.seek, SeekRAt]
  case vmStatic => intros; cases hJ <;> simp [C.seek, Lc.seek, SeekRAt]
  case some => intros; trivial
  case none => intros; trivial
  case nil => intros; cases hJ <;> simp [C.seekList, seqList, Lc.seek, SeekRAt]
  case cons =>
    intro X s ss n st n₁ sts n₂ hs hss ih ihs hX
    have ih := ih hX
    have ihs := ihs hX
    cases hss with
    | nil =>
      simp only [seqList, C.seekList] at ihs ⊢
      rcases hc : C.seek J s with _ | ⟨fs, t⟩ <;> rcases hl : Lc.seek J' st with _ | ⟨fs', t'⟩ <;>
        rw [hc, hl] at ih <;> dsimp only at ih ⊢
      · trivial
      · exact ih.elim
      · exact ih.elim
      · obtain ⟨Y, n, n', hp, hl'⟩ := ih; exact ⟨Y, n, n', .last hp, hl'⟩
    | @cons _ s' ss' _ st' _ sts' _ hs' hss' =>
      show SeekRAt fl X (C.seekList J (s :: s' :: ss')) (Lc.seek J' (.seq st (seqList (st' :: sts'))))
      simp only [C.seekList, Lc.seek]
      rcases hc : C.seek J s with _ | ⟨fs, t⟩ <;> rcases hl : Lc.seek J' st with _ | ⟨fs', t'⟩ <;>
        rw [hc, hl] at ih <;> dsimp only at ih ⊢
      · exact ihs
      · exact ih.elim
      · exact ih.elim
      · obtain ⟨Y, n, n', hp, hl'⟩ := ih; exact ⟨Y, n, n', .seq (.cons hs' hss') hp, hl'⟩

/-- **A `switch` on `n`** jumps in the lowered body to the lowering of
C's target, along related paths, or neither has a target. -/
theorem lowS_selectCase {X : SCtx} {body : Stmt} {n₀ : Nat} {b : St} {n₁ : Nat} (h : LowSAt fl X body n₀ b n₁) (n : Int) :
    SeekRAt fl X (C.selectCase n body) (Lc.selectCase n b) :=
  (lowS_seek (X₀ := X) (.case n) h rfl).orElse (lowS_seek (X₀ := X) .dflt h rfl)

end VerifiedCC.Proof.Lower
