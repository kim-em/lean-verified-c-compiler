/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.C.SemTestsR1

/-!
# Regression tests of the C semantics: the second review of PR 10

Definitions-only tests, like `SemTests.lean` and `SemTestsR1.lean` (whose
fixtures they reuse), one or more per finding of the review;
`scripts/mutation-check.sh` checks that each rejects its mutation
(docs/design/MUTATIONS.md, *PR 10 review 2, C semantics*):

* short-circuit sequence points (C11 6.5.13p4, 6.5.14p4):
  `and_short_circuit_settles`, `or_short_circuit_settles` (`Red.logAndL`,
  `Red.logOrL`);
* the read of compound assignment (6.5.16.2p3, 6.5p2):
  `compound_read_conflict_ub`, `ptr_compound_read_conflict_ub`
  (`Red.compound`, `Red.ptrCompound`);
* callbacks whose parameters cannot be placed: `callIn_ub_has_event`
  (`Step.callInUB`);
* typed static initialisers (6.6p9): `static_init_ops_ub`
  (`InitExprsOK`); a name only the typed form keeps (issue #922):
  `typed_only_ref_block`, `typed_only_misaligned_ub`,
  `typed_only_aligned_steps` (`usedSyms`);
* invalid indirection before array decay (6.5.3.2p4):
  `null_array_decay_ub`, `addr_deref_null_ok` (`Red.arrayDecay`);
* K&R parameters on entry (6.9.1p10): `knr_bool_entry` (`entryVal`,
  `BindParams`);
* K&R definitions against prototypes (6.7.6.3p15): `knr_proto_unlinkable`
  (`Linked.WF.knrProto`);
* external calls against the definition's type (6.2.7p2, 6.5.2.2p9):
  `ext_call_def_type_ok` (`ExtCallOK`);
* callbacks into K&R definitions: `callIn_knr_ok` (`CallInTarget`);
* out-of-range placements at pointer-to-integer conversions (6.3.2.3p6):
  `ptrToInt_high_placement_ub` (`RedUB`, `Step.exprUBSome`);
* an external incomplete array (6.7.6.2p4; #1207) is a declared type
  (`extern_array_declType`, `DeclTypeOK`); when no unit defines it and
  no declaration sizes it, the environment's block has a free positive
  size of whole elements (`extern_array_env_block`,
  `extern_array_env_partial`, `InitBlock.objEnv`), which the statements
  take from the image (`Correctness.ImageMem`);
* internal-linkage references (6.9p3): `static_fn_undefined_unlinkable`
  (`Linked.WF.localDef`);
* impossible reads are no violation: `impossible_read_not_envbad`
  (`EnvViolation`);
* contracts and divergence: `exit_contract_no_idle` (`Step.envIdle`,
  `Contract.diverge`);
* contracts and observable I/O: `putchar_output_checked`
  (`EnvOp.output`).
-/

namespace VerifiedCC.C.SemTestsR2

open LeanCFrontend LeanCFrontend.Ast
open VerifiedCC.C.SemTests VerifiedCC.C.SemTestsR1

-- The trace before a step: the tests hold after any.
variable (log : List Event)

/-! ### Short-circuit sequence points: `x = (x++ && 1)` with `x` 0 -/

def andNode : ExprNode := .logAnd (ex (.intConst 0)) (ex (.intConst 1))

def orNode : ExprNode := .logOr (ex (.intConst 1)) (ex (.intConst 1))

/-- `x++ && 1` with `x` 0: the right operand is skipped, and the sequence
point after the left one (C11 6.5.13p4) still settles its accesses, so
the assignment to `x` does not clash with the increment. -/
theorem and_short_circuit_settles (m m' : Mem) (r : RExpr) :
    Red ctxA (.op andNode intTy [.val (.int 0) [⟨false, 0, 0, 4, false, false, false, .plain⟩, ⟨true, 0, 0, 4, false, false, false, .plain⟩]]) m r m' →
      r = .val (.int 0) [⟨false, 0, 0, 4, true, false, false, .plain⟩, ⟨true, 0, 0, 4, true, false, false, .plain⟩] := by
  intro h
  cases h with
  | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
  | logAndL ht => simp [truth] at ht; subst ht; rfl

/-- The same for `x++ || 1` with `x` 1 (6.5.14p4). -/
theorem or_short_circuit_settles (m m' : Mem) (r : RExpr) :
    Red ctxA (.op orNode intTy [.val (.int 1) [⟨false, 0, 0, 4, false, false, false, .plain⟩, ⟨true, 0, 0, 4, false, false, false, .plain⟩]]) m r m' →
      r = .val (.int 1) [⟨false, 0, 0, 4, true, false, false, .plain⟩, ⟨true, 0, 0, 4, true, false, false, .plain⟩] := by
  intro h
  cases h with
  | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
  | logOrL ht => simp [truth] at ht; subst ht; rfl

/-! ### The read of compound assignment: `x += (x = 3, 4)` -/

def lx : Ast.Expr := ex (.var (.local "x"))

def compNode : ExprNode := .compoundAssign .add (.signed 32) lx (ex (.intConst 0)) intTy .usualArith .assign false

/-- The right operand's write of `x` is settled by its comma, but the
read of `x` that `+=` makes is unsequenced with it (C11 6.5p2,
6.5.16.2p3): undefined. -/
theorem compound_read_conflict_ub (m' : Mem) (r' : RExpr) :
    ¬ Red ctxA (.op compNode intTy [.loc (.blk 0 0) [], .val (.int 4) [⟨true, 0, 0, 4, true, false, false, .plain⟩]]) intObj r' m' := by
  refine VerifiedCC.C.noStep_of_imm (by simp [RExpr.done]) (by simp) (fun r' m' h hnp => ?_) _ _
  cases h with
  | defer => exact hnp _ _ rfl
  | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
  | compoundRead _ _ _ hd => simp [RExpr.done] at hd
  | compound _ hacc hnc hl =>
    have : accessOf ctxA.L.target lx.ty = some (.int 4 true, 4) := rfl
    rw [this] at hacc; cases hacc
    obtain ⟨_, _, hl⟩ := hl.toLoad
    cases hl with
    | mk hr _ _ =>
      cases hr with
      | blk => exact hnc.2 (by unfold Conflict Touch.Same; decide)
  | fcompound _ _ _ _ _ _ ha => cases ha

def lp : Ast.Expr := .mk (.var (.local "p")) ptrTy .lvalue default

def ptrCompNode : ExprNode := .ptrCompoundAssign lp (ex (.intConst 0)) 4 false

/-- The same for `p += (p = q, 1)` on a pointer. -/
theorem ptr_compound_read_conflict_ub (m' : Mem) (r' : RExpr) :
    ¬ Red ctxA (.op ptrCompNode ptrTy [.loc (.blk 0 0) [], .val (.int 1) [⟨true, 0, 0, 8, true, false, false, .plain⟩]]) intObj r' m' := by
  refine VerifiedCC.C.noStep_of_imm (by simp [RExpr.done]) (by simp) (fun r' m' h hnp => ?_) _ _
  cases h with
  | defer => exact hnp _ _ rfl
  | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
  | compoundRead _ _ _ hd => simp [RExpr.done] at hd
  | ptrCompound _ _ hnc hl =>
    cases hl with
    | mk hr _ _ =>
      cases hr with
      | blk => exact hnc.2 (by unfold Conflict Touch.Same; decide)

/-! ### Callbacks whose parameters cannot be placed -/

/-- Every step from `.wait` to `.wrong` has its event (PLAN.md, *The
correctness theorems*: undefined behaviour after the trace prefix that
includes it); see the proof's cases. -/
theorem callIn_ub_has_event (L : Linked) (E : EnvSpec) (stk : List Frame) (m : Mem) (l : Option Event)
    (h : Step L E log (.wait stk m) l .wrong) :
    (∃ f args ops lo top, l = some (.callIn f args ops lo top)) ∨ (∃ r ops, l = some (.extRet r ops)) ∨
      (∃ outs ops, l = some (.asmRet outs ops none)) ∨ ∃ ev ops, l = some ev ∧ envRespOps ev = some ops := by
  cases h with
  | callInUB => exact .inl ⟨_, _, _, _, _, rfl⟩
  | extRetNoreturnUB => exact .inr (.inl ⟨_, _, rfl⟩)
  | asmStoreUB | asmRetVolUB => exact .inr (.inr (.inl ⟨_, _, rfl⟩))
  | envPlaceUB h => exact .inr (.inr (.inr ⟨_, _, rfl, h⟩))

/-! ### Typed static initialisers: `int a[2]; int *p = (a + 3) - 2;` -/

def arrTy : QualType := .mk (.array intTy (.fixed 2)) {} none

def aVar : Ast.Expr := .mk (.var (.global "a")) arrTy .lvalue default

def decayA : Ast.Expr := .mk (.conv .arrayDecay aVar false false []) ptrTy .rvalue default

def plus3 : ExprNode := .ptrAdd decayA (ex (.intConst 3)) 4 false

def minus2 : ExprNode := .ptrAdd (.mk plus3 ptrTy .rvalue default) (ex (.intConst 2)) 4 true

/-- The frontend's initialiser: the typed expression, and its flattened
relocation `a + 4`, which is within `a`. -/
def pInitA : GlobalInit := { typed := .scalar (.mk minus2 ptrTy .rvalue default), flat := #[.addr "a" 4] }

def gA : GlobalVar := { gv "a" .external .tentative with type := arrTy }

def gPA : GlobalVar := { gv "p" .external .definition with type := ptrTy, align := 8, init := some pInitA }

def unitPA : Program where
  target := "x86_64-linux"
  composites := #[]
  enums := #[]
  strings := #[]
  globals := #[gA, gPA]
  functions := #[]

def LPA : Linked := { target := T, profile := fun _ => VerifiedCC.C.Profile.base, units := [unitPA] }

/-- `a + 3` is outside `a` (C11 6.5.6p8), so the initialiser is undefined
(6.6p9), in any memory in which `a` (block 0) is its 8-byte object,
although the flattened address `a + 4` is within it. -/
theorem static_init_ops_ub (m : Mem) (hb : m.blocks 0 = some (blk0 (fxInts 2) 8 4 (.object true) .unit none false)) :
    ¬ InitExprsOK LPA m := by
  intro h
  have hd : LPA.objDefs ⟨none, "p"⟩ = [(0, gPA)] := rfl
  have hres : LPA.resolve 0 "a" = some 0 := by decide
  refine h ⟨none, "p"⟩ (by decide) (0, gPA) (by rw [hd]; exact List.mem_singleton_self _) pInitA rfl _
    (List.mem_singleton_self _) ⟨_, _, _, .hole [], _,
      .step .here (.unfold rfl)
        (.step (.kid (i := 0) rfl .here) (.unfold rfl)
          (.step (.kid (i := 0) rfl (.kid (i := 0) rfl .here)) (.unfold rfl)
            (.step (.kid (i := 0) rfl (.kid (i := 0) rfl (.kid (i := 0) rfl .here))) (.globalVar hres)
              (.step (.kid (i := 0) rfl (.kid (i := 0) rfl .here))
                (.arrayDecay rfl (.blk hb rfl rfl (by decide) (aligned_of _ _ _ 0 4 hb (Nat.dvd_refl 4)
                  (Nat.dvd_zero 4))))
                (.step (.kid (i := 0) rfl (.kid (i := 1) rfl .here)) .intConst .refl))))),
      .kid (i := 0) rfl .here, .inl ⟨⟨by simp [RExpr.done], trivial⟩, ?_⟩⟩
  rintro ⟨r', m', hr⟩
  cases hr with
  | vmStride hk => simp [vmStride, plus3] at hk
  | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
  | ptrAdd _ hp =>
    cases hp with
    | blk hb' _ _ _ _ hle =>
      rw [hb] at hb'; cases hb'
      exact absurd hle (by decide)

/-! ### A name only a typed initialiser keeps (issue #922)

`int a[2]` only declared (defined by foreign code), `int b;` and
`int *p = (int *)((char *)a + 1) ? &b : 0;`, as the frontend elaborates
them: the typed initialiser keeps the condition,
which names `a`, and the flattened one is the address of `b` alone.
`usedSyms` counts the typed reference, so `a`, only declared (defined by
foreign code), is a symbol of the program with a block, and
`InitExprsOK` evaluates the condition. -/

def charPtrTy : QualType := .mk (.pointer charQT) {} none

/-- `(int *)((char *)a + k)`. -/
def castA (k : Nat) : Ast.Expr :=
  .mk (.conv .pointerToPointer
    (.mk (.ptrAdd (.mk (.conv .pointerToPointer decayA true false []) charPtrTy .rvalue default) (ex (.intConst k)) 1 false)
      charPtrTy .rvalue default) true false []) ptrTy .rvalue default

def addrB : Ast.Expr := .mk (.addrOf (.mk (.var (.global "b")) intTy .lvalue default)) ptrTy .rvalue default

def nullP : Ast.Expr := .mk (.conv .nullToPointer (ex (.intConst 0)) false false []) ptrTy .rvalue default

/-- `(int *)((char *)a + k) ? &b : 0`. -/
def condA (k : Nat) : Ast.Expr := .mk (.cond (castA k) addrB nullP) ptrTy .rvalue default

def pCondInit (k : Nat) : GlobalInit := { typed := .scalar (condA k), flat := #[.addr "b" 0] }

def gPCond (k : Nat) : GlobalVar :=
  { gv "p" .external .definition with type := ptrTy, align := 8, init := some (pCondInit k) }

/-- The unit, with `a` of status `st`: declared only (`.declaration`), or
defined (`.tentative`, the control). -/
def unitCond (st : DefStatus) (k : Nat) : Program where
  target := "x86_64-linux"
  composites := #[]
  enums := #[]
  strings := #[]
  globals := #[{ gv "a" .external st with type := arrTy }, gv "b" .external .tentative, gPCond k]
  functions := #[]

def LCond (st : DefStatus) (k : Nat) : Linked :=
  { target := T, profile := fun _ => VerifiedCC.C.Profile.base, units := [unitCond st k] }

/-- **The declared-only `a` has a block** (#922), the first symbol, as
the defined one has: the typed initialiser's reference is a use. -/
theorem typed_only_ref_block :
    "a" ∈ usedSyms (unitCond .declaration 1) ∧
      (LCond .declaration 1).syms = [⟨none, "a"⟩, ⟨none, "b"⟩, ⟨none, "p"⟩] ∧
      (LCond .declaration 1).resolve 0 "a" = some 0 ∧ (LCond .tentative 1).resolve 0 "a" = some 0 := by
  decide

/-- The condition's evaluation up to the conversion back to `int *`, from
a memory in which `a` is block 0, an 8-byte object aligned to 4: the
operand is `a`'s address plus `k` bytes, for `k ≤ 8`; `rest` continues. -/
theorem condA_reaches (st : DefStatus) (k : Nat) (hk : k ≤ 8) (m : Mem)
    (hb : m.blocks 0 = some (blk0 (fxInts 2) 8 4 (.object true) .unit none false)) {e₂ : RExpr} {m₂ : Mem}
    (rest : RedStar (staticCtx (LCond st k) 0)
      (.op (.cond (castA k) addrB nullP) ptrTy
        [.op (.conv .pointerToPointer (.mk (.ptrAdd (.mk (.conv .pointerToPointer decayA true false []) charPtrTy .rvalue default)
          (ex (.intConst k)) 1 false) charPtrTy .rvalue default) true false []) ptrTy [.val (.ptr (.blk 0 k)) []]])
      (m.commitAdd (.blk 0 0) ((if false = true then -(k : Int) else k) * 1)) e₂ m₂) :
    RedStar (staticCtx (LCond st k) 0) (.src (condA k)) m e₂ m₂ := by
  have hres : (LCond st k).resolve 0 "a" = some 0 := by
    cases st <;> rfl
  exact .step .here (.unfold rfl)
    (.step (.kid (i := 0) rfl .here) (.unfold rfl)
      (.step (.kid (i := 0) rfl (.kid (i := 0) rfl .here)) (.unfold rfl)
        (.step (.kid (i := 0) rfl (.kid (i := 0) rfl (.kid (i := 0) rfl .here))) (.unfold rfl)
          (.step (.kid (i := 0) rfl (.kid (i := 0) rfl (.kid (i := 0) rfl (.kid (i := 0) rfl .here)))) (.unfold rfl)
            (.step (.kid (i := 0) rfl (.kid (i := 0) rfl (.kid (i := 0) rfl (.kid (i := 0) rfl
                (.kid (i := 0) rfl .here))))) (.globalVar hres)
              (.step (.kid (i := 0) rfl (.kid (i := 0) rfl (.kid (i := 0) rfl (.kid (i := 0) rfl .here))))
                (.arrayDecay rfl (.blk hb rfl rfl (Nat.zero_le _) (aligned_of _ _ _ 0 4 hb (Nat.dvd_refl 4)
                  (Nat.dvd_zero 4))))
                (.step (.kid (i := 0) rfl (.kid (i := 0) rfl (.kid (i := 0) rfl .here)))
                  (.conv (.ptrToPtr rfl (.inr (.inr (aligned_of _ _ _ 0 1 hb (Nat.one_dvd _) (Nat.one_dvd _))))))
                  (.step (.kid (i := 0) rfl (.kid (i := 0) rfl (.kid (i := 1) rfl .here))) .intConst
                    (.step (.kid (i := 0) rfl (.kid (i := 0) rfl .here))
                      (.ptrAdd (VerifiedCC.C.SemTestsR1.noConflict_empty _ (by simp))
                        (.blk hb rfl rfl (by simp [blk0]) (by simp) (by simp [blk0]; omega)))
                      (by simpa using rest))))))))))

theorem commitAdd_blk (m : Mem) (k : Int) : m.commitAdd (.blk 0 0) k = m := by
  unfold Mem.commitAdd Mem.commit; split <;> rfl

/-- **`int *p = (int *)((char *)a + 1) ? &b : 0;` is undefined at
startup** (C17 6.3.2.3p7, 6.6p9) when `a` is only declared, as when it
is defined: in a memory with a placement, where `a` is block 0, an
8-byte object aligned to 4, the conversion of `a`'s address plus one
byte to `int *` is misaligned and has no step. Before #922, `a` had no
block when only declared, and the evaluation stopped at `a` without
undefined behaviour. -/
theorem typed_only_misaligned_ub (st : DefStatus) (m : Mem)
    (hb : m.blocks 0 = some (blk0 (fxInts 2) 8 4 (.object true) .unit none false)) (hpl : ∃ pl, Mem.Placement m pl) :
    ¬ InitExprsOK (LCond st 1) m := by
  intro h
  have hd : (LCond st 1).objDefs ⟨none, "p"⟩ = [(0, gPCond 1)] := by cases st <;> rfl
  have hp : ⟨none, "p"⟩ ∈ (LCond st 1).syms := by cases st <;> decide
  refine h ⟨none, "p"⟩ hp (0, gPCond 1) (by rw [hd]; exact List.mem_singleton_self _) (pCondInit 1) rfl (condA 1)
    (List.mem_singleton_self _) ⟨_, _, _, .val .void [], _, condA_reaches st 1 (by decide) m hb .refl,
      .kid (i := 0) rfl .here, .inl ⟨⟨by simp [RExpr.done], ⟨_, rfl⟩, ⟨_, rfl⟩⟩, ?_⟩⟩
  rintro ⟨r', m', hr⟩
  obtain ⟨pl, hpl⟩ := hpl
  rw [commitAdd_blk] at hr
  cases hr with
  | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
  | conv hc =>
    cases hc with
    | ptrToPtr hdst hal =>
      cases hdst
      rcases hal with hv | hv | hal
      · cases hv
      · exact absurd hv (by decide)
      have h1 := hal pl hpl
      have h0 := (hpl.1.1 0 _ hb).1
      simp only [Mem.norm, Mem.locOf, blk0] at h1 h0
      simp only [ptrAlign, rowAlign, objAlign, scalarAlign, intTy, QualType.ty, QualType.quals, Option.orElse,
        Option.getD] at h1
      have hal4 : max 0 ((staticCtx (LCond st 1) 0).L.target.intLayout IntKind.int).align = 4 := rfl
      rw [hal4] at h1
      omega
    | _ => first | contradiction | simp_all [cplxArithOf, cmpCplxOf, fltFmt]
  | _ => first | contradiction | simp_all

/-- **The control**: `(int *)((char *)a + 4)`, aligned, has its step,
to `a`'s second element, whether `a` is declared only or defined, and
the condition is then taken. -/
theorem typed_only_aligned_steps (st : DefStatus) (m : Mem)
    (hb : m.blocks 0 = some (blk0 (fxInts 2) 8 4 (.object true) .unit none false)) :
    RedStar (staticCtx (LCond st 4) 0) (.src (condA 4)) m
      (.op (.cond (castA 4) addrB nullP) ptrTy [.val (.ptr (.blk 0 4)) []]) m :=
  condA_reaches st 4 (by decide) m hb (by
    rw [commitAdd_blk]
    exact .step (.kid (i := 0) rfl .here)
      (.conv (.ptrToPtr rfl (.inr (.inr (aligned_of _ _ _ 4 4 hb (Nat.dvd_refl 4) (Nat.dvd_refl 4)))))) .refl)

/-! ### Invalid indirection before array decay: `int (*p)[2] = 0; int *q = *p;` -/

def derefNull : Ast.Expr := .mk (.deref (ex (.intConst 0)) false) arrTy .lvalue default

def decayNode : ExprNode := .conv .arrayDecay derefNull false false []

/-- The decay of `*p` with `p` null has no step, and is in the slice, so
it is undefined (C11 6.5.3.2p4), although no load follows. -/
theorem null_array_decay_ub (m : Mem) :
    RedInSlice T (.op decayNode ptrTy [.loc (.addr 0) []]) ∧
      ¬ ∃ r' m', Red ctxA (.op decayNode ptrTy [.loc (.addr 0) []]) m r' m' := by
  refine ⟨⟨by simp [RExpr.done], trivial⟩, ?_⟩
  rintro ⟨_, _, h₀⟩
  refine VerifiedCC.C.noStep_of_imm (by simp [RExpr.done]) (by simp) (fun r' m' h hnp => ?_) _ _ h₀
  cases h with
  | defer => exact hnp _ _ rfl
  | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
  | arrayDecay _ hr => cases hr

/-- `&*p` with `p` null is still defined (C11 6.5.3.2p3): no decay, no
indirection. -/
theorem addr_deref_null_ok (m : Mem) :
    Red ctxA (.op (.addrOf derefNull) ptrTy [.loc (.addr 0) []]) m (.val (.ptr (.addr 0)) []) m := .addrOf

/-! ### K&R parameters on entry: `int f(b) _Bool b; { return b; }` called with 2 -/

def boolTy : QualType := .mk (.int .bool) {} none

def boolParam : Param := ⟨{ name := "b", type := boolTy, align := 1, loc := default }, intTy, false, none⟩

/-- The promoted argument 2 is converted to `_Bool` on entry (C11
6.9.1p10, 6.3.1.2): `b` holds 1, a value its type can be read with. -/
theorem knr_bool_entry (a a' : Act) (m m' : Mem) (bs : List BlockId)
    (h : BindParams L2 a m [boolParam] [.int 2] a' m' bs) :
    ∃ blk, m'.blocks (m.alloc 1 1 (L2.declTy a.unit boolParam.var.type) (.object true) .unit false).2 = some blk ∧ blk.contents 0 = .int 1 := by
  cases h with
  | consFlt _ _ _ _ hty => cases hty
  | cons hn hacc _ hs hrest =>
    cases hrest
    have : accessOf L2.target boolParam.var.type = some (.bool, 1) := rfl
    rw [this] at hacc; cases hacc
    cases hn
    cases hs with
    | @mk blk _ hr hb henc =>
      cases hr with
      | blk =>
        cases henc
        refine ⟨Mem.setBytes blk 0 ((bytesOfInt 1 (convInt L2.target .bool 2)).map .int), ?_, ?_⟩
        · simp only [Mem.update]
          split
          · rfl
          · exact absurd rfl ‹_›
        · simp only [Mem.setBytes]
          split
          · decide
          · rename_i hn; exact absurd (by decide) hn

/-! ### K&R definitions against prototypes: `int f(int);` and
`int f(a, b) int a, b; { ... }` -/

def protoF : FunctionDecl := { fd "f" .external .none none with type := .mk intTy [intTy] false true }

def knrBody : FunctionBody := { addBody with knr := true }

def knrF : FunctionDecl := { fd "f" .external .external (some knrBody) with type := .mk intTy [] false false }

def unitKP : Program where
  target := "x86_64-linux"
  composites := #[]
  enums := #[]
  strings := #[]
  globals := #[]
  functions := #[protoF]

def unitKD : Program where
  target := "x86_64-linux"
  composites := #[]
  enums := #[]
  strings := #[]
  globals := #[]
  functions := #[knrF]

def LK : Linked := { target := T, profile := fun _ => VerifiedCC.C.Profile.base, units := [unitKP, unitKD] }

/-- The prototype has one parameter and the definition two (C11
6.7.6.3p15): the units do not link, though `funCompat` alone accepts the
two types. -/
theorem knr_proto_unlinkable : funCompat protoF.type knrF.type = true ∧ ¬ LK.WF := by
  refine ⟨by decide, fun hwf => ?_⟩
  have hdef : LK.funDefs ⟨none, "f"⟩ = [(1, knrF, knrBody)] := rfl
  have hdecl : LK.funDecls ⟨none, "f"⟩ = [(0, protoF), (1, knrF)] := rfl
  have := hwf.knrProto ⟨none, "f"⟩ (by decide) _ (by rw [hdef]; exact List.mem_singleton_self _)
    (by first | exact .inl rfl | rfl) (0, protoF)
    (by rw [hdecl]; simp) rfl
  obtain ⟨R, -, -, h⟩ := this.2.1
  revert h
  simp only [protoF, knrBody, addBody, param, intTy]
  intro h; exact absurd h (by rw [Bool.not_eq_true]; rfl)

/-! ### External calls against the definition's type -/

def pa2 : QualType := .mk (.pointer arrTy) {} none

def pa3 : QualType := .mk (.pointer (.mk (.array intTy (.fixed 3)) {} none)) {} none

def paInc : QualType := .mk (.pointer (.mk (.array intTy .incomplete) {} none)) {} none

def unitG : Program where
  target := "x86_64-linux"
  composites := #[]
  enums := #[]
  strings := #[]
  globals := #[]
  functions := #[{ fd "g" .external .none none with type := .mk intTy [pa2] false true }]

def LG : Linked := { target := T, profile := fun _ => VerifiedCC.C.Profile.base, units := [unitG] }

/-- The environment defines `int g(int (*)[])`. -/
def gSpec : EnvSpec :=
  { contract := fun f => if f = "g" then { type := some (0, .mk intTy [paInc] false true) } else Contract.any }

/-- `int g(int (*)[2]);` in the unit, and a call through
`int (*)(int (*)[3])`: both are compatible with the definition, though
not with each other (C11 6.2.7p2, 6.5.2.2p9), so the call matches. -/
theorem ext_call_def_type_ok (p : Ptr) :
    ExtCallOK LG gSpec Mem.empty 0 "g" (.mk intTy [pa3] false true) [pa3.ty] [.ptr p] 0 (.mk intTy [paInc] false true)
      false ∧
      funCompat (.mk intTy [pa2] false true) (.mk intTy [pa3] false true) = false := by
  refine ⟨⟨⟨by decide, rfl, by decide, fun h' t' ht => ?_, fun d hd => ?_⟩, by first | trivial | (intro d hd; simp [Mem.empty] at hd), ?_,
    fun _ => ?_⟩, by decide⟩
  rotate_left 2
  · exact Linked.compatTy_none (by decide)
  · exact .cons (.inl (Linked.compatTy_none (by decide))) .nil
  · simp [gSpec] at ht; exact ⟨ht.1, ht.2, by simp [gSpec]⟩
  · have : LG.funDecls ⟨none, "g"⟩ = [(0, { fd "g" .external .none none with type := .mk intTy [pa2] false true })] :=
      rfl
    rw [this, List.mem_singleton] at hd; subst hd; exact Linked.compatTy_none (by decide)

/-! ### Callbacks into K&R definitions: `int h() { return 7; }` -/

/-- As the frontend elaborates `int h() { ... }`: no prototype, no
parameters, and `knr = false` (an empty identifier list is not a K&R
parameter list). -/
def hBody : FunctionBody := { params := #[], locals := #[], knr := false, body := .ret (some (ex (.intConst 7))) }

def hF : FunctionDecl := { fd "h" .external .external (some hBody) with type := .mk intTy [] false false }

def unitH : Program where
  target := "x86_64-linux"
  composites := #[]
  enums := #[]
  strings := #[]
  globals := #[]
  functions := #[hF]

def LH : Linked := { target := T, profile := fun _ => VerifiedCC.C.Profile.base, units := [unitH] }

/-- `h`, exported, shared at 64. -/
def hMem : Mem := mem1 (blk0 .untyped 1 1 (.function (some 0) "h") .unit (some 64) true)

/-- A foreign caller with the prototype `int h(void);` may call the K&R
definition: it is a target of the environment's calls. -/
theorem callIn_knr_ok : CallInTarget LH hMem 64 0 hF hBody := ⟨0, _, "h", rfl, rfl, rfl, by first | rfl | trivial, rfl, rfl, rfl⟩

/-! ### Pointer-to-integer conversion of an unrevealed object -/

def ptrToIntNode : ExprNode := .conv .pointerToInt (.mk (.intConst 0) ptrTy .rvalue default) false false []

/-- `(int)&x` with `x` not yet placed: the placement at `2 ^ 32` is
consistent, and gives an address `int` cannot represent (C11 6.3.2.3p6),
so the conversion may be undefined. -/
theorem ptrToInt_high_placement_ub (E : EnvSpec) (c : ExprCont) (k : Cont) (stk : List Frame) :
    Step L2 E log (.expr (.op ptrToIntNode intTy [.val (.ptr (.blk 0 0)) []]) c k actA stk intObj) none .wrong := by
  refine .exprUBSome (r' := .hole []) (e' := .hole []) .here (.ptrToIntRange (k := .int) rfl ⟨_, rfl, rfl⟩
    (.blk (a := 4294967296) rfl (by decide)
      (.mk (.fresh rfl rfl rfl ⟨by decide, by decide, by decide, fun b' _ _ hne hb _ _ => ?_,
        ⟨_, placement_one _ 4294967296 (by decide) (by decide) (by decide) (by simp [blk0]), rfl⟩⟩) rfl))
    (by decide))
  simp [intObj, mem1, hne] at hb

/-! ### External incomplete arrays: `int a[]` is a declared type, of whole elements when no unit defines it -/

def gAI : GlobalVar := { gv "a" .external .declaration with type := .mk (.array intTy .incomplete) {} none }

def unitAI : Program where
  target := "x86_64-linux"
  composites := #[]
  enums := #[]
  strings := #[]
  globals := #[gAI]
  functions := #[]

/-- **An array of unknown length of elements of positive size is a declared type of
the semantics** (`DeclTypeOK`, `incElemSize`; C17 6.7.6.2p4, #1207): its
extent is its definition's (`InitBlock.objUnit`). -/
theorem extern_array_declType : DeclTypeOK T #[] gAI.type.ty := by
  unfold DeclTypeOK; decide

/-- `a` declared `int a[]` and used, defined by no unit. -/
def unitAIUsed : Program :=
  { unitAI with functions := #[mainFd { mainRet0 with body := .expr (.mk (.var (.global "a")) gAI.type .lvalue default) }] }

def LAIEnv : Linked := { target := T, profile := fun _ => VerifiedCC.C.Profile.base, units := [unitAIUsed] }

/-- The environment's `a` of `n` bytes, of the incomplete declaration's
type. -/
def envAI (n : Nat) : Block := blk0 (LAIEnv.declTy 0 gAI.type) n gAI.align (.object true) .env none true

/-- **No unit defines it and no declaration sizes it: a block of whole
elements** (#1207, ledger 193 a): its size is free in the semantics
(`InitBlock.objEnv`; the statements take it from the image's symbol,
`Correctness.ImageMem`), here 12 bytes, three `int`s, of the
declaration's type, whose elements are those that fit
(`Layout.Sub.famElem`). -/
theorem extern_array_env_block : InitBlock LAIEnv ⟨none, "a"⟩ (envAI 12) := by
  have ho : LAIEnv.objDecls ⟨none, "a"⟩ = [(0, gAI)] := rfl
  refine .objEnv (u := 0) (g := gAI) (by rw [ho]; exact List.mem_cons_self) rfl ?_ ?_ rfl ?_ rfl rfl (by decide)
    ⟨(0, gAI), by rw [ho]; exact List.mem_cons_self, rfl, .inr ⟨.inr ⟨unitAIUsed, rfl, by decide⟩, by decide, ?_⟩⟩
  · intro d hd n hn; rw [ho, List.mem_singleton] at hd; subst hd; cases hn
  · intro d hd _ e he; rw [ho, List.mem_singleton] at hd; subst hd; cases he; decide
  · intro d hd; rw [ho, List.mem_singleton] at hd; subst hd; exact Nat.dvd_refl _
  · intro d hd; rw [ho, List.mem_singleton] at hd; subst hd; rfl

/-- **A partial element is no startup block**: six bytes do not hold a
whole number of `int`s (`InitBlock.objEnv`; C17 6.2.5p20), so the
image's symbol must hold whole elements (`Open.declsFit` (f)). -/
theorem extern_array_env_partial : ¬ InitBlock LAIEnv ⟨none, "a"⟩ (envAI 6) := by
  intro h
  cases h with
  | objEnv _ _ _ hdiv =>
    have := hdiv (0, gAI) List.mem_cons_self (.inr ⟨unitAIUsed, rfl, by decide⟩) 4 rfl
    revert this; decide
  | objUnit h => cases h
  | fnUnit h => cases h
  | fnEnv h => exact h rfl

/-! ### Two declarations of an environment object: `a` declared (not
defined) as `int a[]` in one unit and as `int a[2]` in another

Startup gives the environment's `a` the type of a declaration with a
size, whichever unit's it is (`InitBlock.objEnv`: never an incomplete
declaration's type). Both orders of
the units, so that taking the first declaration fails one of them. -/

def gAC : GlobalVar := { gv "a" .external .declaration with type := .mk (.array intTy (.fixed 2)) {} none }

def unitAC : Program := { unitAI with globals := #[gAC] }

/-- The incomplete declaration's unit first, and the complete one's. -/
def LIC : Linked := { target := T, profile := fun _ => VerifiedCC.C.Profile.base, units := [unitAI, unitAC] }
def LCI : Linked := { target := T, profile := fun _ => VerifiedCC.C.Profile.base, units := [unitAC, unitAI] }

/-- The environment's eight-byte `a`, of declared type `ty`. -/
def envA (ty : DeclTy) : Block := blk0 ty 8 gAC.align (.object true) .env none true

theorem objEnv_two {L : Linked} {u u' : Nat} (hd : L.objDecls ⟨none, "a"⟩ = [(u, gAI), (u', gAC)] ∨
      L.objDecls ⟨none, "a"⟩ = [(u', gAC), (u, gAI)]) (hdef : L.objDefs ⟨none, "a"⟩ = [])
    (ht : L.target = T) (hcu : L.comps u = #[]) (hcu' : L.comps u' = #[]) (heu' : L.enums u' = #[]) :
    InitBlock L ⟨none, "a"⟩ (envA (L.declTy u' gAC.type)) := by
  have hmem : ∀ d, d ∈ L.objDecls ⟨none, "a"⟩ ↔ d = (u, gAI) ∨ d = (u', gAC) := by
    intro d; rcases hd with hd | hd <;> rw [hd] <;> simp [or_comm]
  refine .objEnv (u := u') (g := gAC) ((hmem _).2 (.inr rfl)) hdef ?_ ?_ rfl ?_ (by rcases hd with hd | hd <;> rw [hd] <;> rfl) rfl (Nat.succ_pos 7)
    ⟨(u', gAC), (hmem _).2 (.inr rfl), rfl, .inl ?_⟩
  · intro d hd' n hn
    rcases (hmem d).1 hd' with rfl | rfl
    · cases hn
    · rw [ht, hcu'] at hn; cases hn; rfl
  · intro d hd' _ e he
    rcases (hmem d).1 hd' with rfl | rfl
    · rw [ht, hcu] at he; cases he; exact ⟨2, rfl⟩
    · rw [ht, hcu'] at he; cases he
  · intro d hd'; rcases (hmem d).1 hd' with rfl | rfl <;> exact Nat.dvd_refl _
  · rw [ht, hcu', heu']; rfl

/-- **The complete declaration's type, in either order**: in `LIC` it is
the second declaration's (unit 1), in `LCI` the first's (unit 0). -/
theorem objEnv_complete_either_order :
    InitBlock LIC ⟨none, "a"⟩ (envA (LIC.declTy 1 gAC.type)) ∧
      InitBlock LCI ⟨none, "a"⟩ (envA (LCI.declTy 0 gAC.type)) :=
  ⟨objEnv_two (u := 0) (u' := 1) (.inl rfl) rfl rfl rfl rfl rfl,
    objEnv_two (u := 1) (u' := 0) (.inr rfl) rfl rfl rfl rfl rfl⟩

/-- `int a[2]` declared and used (`main` evaluates `a`) in unit 1, and
`int a[]` declared but unused in unit 0. -/
def unitACUsed : Program :=
  { unitAC with functions := #[mainFd { mainRet0 with body := .expr (.mk (.var (.global "a")) gAC.type .lvalue default) }] }

def LUse : Linked := { target := T, profile := fun _ => VerifiedCC.C.Profile.base, units := [unitAI, unitACUsed] }

/-- **A used sized declaration beside an unused incomplete one** (#1107):
`a` is a symbol of the program, only through unit 1's use, so it needs a
startup block; that block exists, of the sized declaration's size and
type (`InitBlock.objEnv`, whose declared-type premise has a witness
whenever a declaration of an object no unit defines is used). -/
theorem objEnv_used_sized :
    (⟨none, "a"⟩ : Sym) ∈ LUse.syms ∧ (usedSyms unitAI).contains "a" = false ∧
      InitBlock LUse ⟨none, "a"⟩ (envA (LUse.declTy 1 gAC.type)) :=
  ⟨by decide, by decide, objEnv_two (u := 0) (u' := 1) (.inl rfl) rfl rfl rfl rfl rfl⟩

/-- **Every startup block of `LUse`'s `a` has the sized declaration's
eight bytes** (`InitBlock.objEnv`'s size premise): a four-byte block of
the right type is no startup block. -/
theorem objEnv_used_size_eight (blk : Block) (h : InitBlock LUse ⟨none, "a"⟩ blk) : blk.size = 8 := by
  cases h with
  | fnUnit hd' => cases hd'
  | fnEnv hd' => exact absurd rfl hd'
  | objUnit hd' => cases hd'
  | objEnv _ _ hsz =>
    have hds : LUse.objDecls ⟨none, "a"⟩ = [(0, gAI), (1, gAC)] := rfl
    exact hsz (1, gAC) (by rw [hds]; simp) 8 rfl

/-- **And not the incomplete declaration's type, in either order**. -/
theorem objEnv_incomplete_neither_order :
    ¬ InitBlock LIC ⟨none, "a"⟩ (envA (LIC.declTy 0 gAI.type)) ∧
      ¬ InitBlock LCI ⟨none, "a"⟩ (envA (LCI.declTy 1 gAI.type)) := by
  constructor
  · intro h
    cases h with
    | fnUnit hd' => cases hd'
    | fnEnv hd' => exact hd' rfl
    | objUnit hd' => cases hd'
    | objEnv _ _ _ _ _ _ _ _ _ hsel =>
      obtain ⟨d, hd, hty, hs⟩ := hsel
      have hds : LIC.objDecls ⟨none, "a"⟩ = [(0, gAI), (1, gAC)] := rfl
      rw [hds] at hd
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl
      · rcases hs with hs | ⟨-, -, hall⟩
        · exact absurd hs (by decide)
        · exact absurd (hall (1, gAC) (by rw [hds]; simp)) (by decide)
      · simp [envA, blk0, Linked.declTy, gAI, gAC] at hty
  · intro h
    cases h with
    | fnUnit hd' => cases hd'
    | fnEnv hd' => exact hd' rfl
    | objUnit hd' => cases hd'
    | objEnv _ _ _ _ _ _ _ _ _ hsel =>
      obtain ⟨d, hd, hty, hs⟩ := hsel
      have hds : LCI.objDecls ⟨none, "a"⟩ = [(0, gAC), (1, gAI)] := rfl
      rw [hds] at hd
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl
      · simp [envA, blk0, Linked.declTy, gAI, gAC] at hty
      · rcases hs with hs | ⟨-, -, hall⟩
        · exact absurd hs (by decide)
        · exact absurd (hall (0, gAC) (by rw [hds]; simp)) (by decide)

/-! ### Internal-linkage references: `static int f(void); int main(void) { return f(); }` -/

def sF : FunctionDecl := { fd "f" .internal .none none with type := .mk intTy [] false true }

def callSF : ExprNode := .call (ex (.var (.global "f"))) #[] (.mk intTy [] false true) false

def unitSF : Program where
  target := "x86_64-linux"
  composites := #[]
  enums := #[]
  strings := #[]
  globals := #[]
  functions := #[sF, mainFd { mainRet0 with body := .ret (some (ex callSF)) }]

def LSF : Linked := { target := T, profile := fun _ => VerifiedCC.C.Profile.base, units := [unitSF] }

/-- `f` has internal linkage and no definition in its unit (C11 6.9p3):
the units do not link, so the environment cannot supply it. -/
theorem static_fn_undefined_unlinkable : ¬ LSF.WF := by
  intro hwf
  have := hwf.localDef ⟨some 0, "f"⟩ (by decide) rfl
  exact absurd this (by decide)

/-! ### Impossible reads are no violation -/

/-- A contract that allows nothing. -/
def noneSpec : EnvSpec := { contract := fun _ => { allowed := fun _ _ _ _ _ _ _ => False } }

/-- The environment returns from `f` after reading 5 at 16, where the
units' shared object holds 0: the response is impossible, so it is not a
contract violation, although the contract forbids every response. The
result has the shape of `f`'s `int` (`RetShape`), so only the read makes
the response impossible. -/
theorem impossible_read_not_envbad :
    ¬ EnvViolation L2 noneSpec log [.pending "f" [] [] intTy (.hole []) .discard .stop actA] sharedUnitObj
      (.extRet (some (.mk 32 0)) [.read 16 5]) := by
  have hread : ∀ m₁, ¬ Mem.ReadOK sharedUnitObj 16 5 m₁ := by
    rintro m₁ ⟨b, blk, base, m₂, ⟨hb, -⟩, -, hv, -⟩
    by_cases h0 : b = 0
    · subst h0
      simp only [sharedUnitObj, mem1, ↓reduceIte, Option.some.injEq] at hb
      subst hb
      simp [blk0, Mem.intByte] at hv
    · simp [sharedUnitObj, mem1, h0] at hb
  rintro ⟨-, hbad | ⟨m₁, hops, -⟩⟩
  · cases hbad with
    | readBad hn => exact hn 0 _ 16 ⟨rfl, rfl, rfl, rfl, rfl, by decide, by decide⟩
    | read hr => exact hread _ hr
  · cases hops with
    | read hr => exact hread _ hr

/-! ### Contracts and divergence -/

/-- `exit` terminates with status 0, and may not compute forever. -/
def exitSpec : EnvSpec :=
  { contract := fun f => if f = "exit" then { allowed := fun _ _ _ _ _ _ ev => ev = .exit 0 [], diverge := fun _ _ _ _ => False }
      else Contract.any }

/-- During the `exit` that returning from `main` is, even though its
contract forbids divergence, the environment's only silent step is to
compute on with the call still pending (`envIdle`), never a contract
violation (`envWrong`): computing for a while before responding breaks
no contract, and computing for ever is the silent divergence of the
infinite execution, which permits only a target that diverges silently
too (PR 21's second review; `SemTestsR4.forbidden_idle_immediate_return`). -/
theorem exit_contract_no_idle (r : AbiVal) (a : Act) (m : Mem) (s' : State)
    (h : Step L2 exitSpec log (.wait [exitFrame r a] m) none s') : s' = .wait [exitFrame r a] m := by
  cases h with
  | envIdle => rfl

/-- The environment may compute for a while during `exit` (before it
terminates, as its contract asks): the silent step needs no permission
of the contract (`Step.envIdle`). -/
theorem exit_idle_stays (r : AbiVal) (a : Act) (m : Mem) :
    Step L2 exitSpec log (.wait [exitFrame r a] m) none (.wait [exitFrame r a] m) := .envIdle

/-! ### Contracts and observable I/O -/

/-- `putchar('A')` writes `A` to standard output and returns it. -/
def putcharSpec : EnvSpec :=
  { contract := fun f => if f = "putchar" then
      { allowed := fun _ _ _ _ _ _ ev => ev = .extRet (some (.mk 32 65)) [.output 1 65] } else Contract.any }

def putcharFrame (k : Cont) : Frame := .pending "putchar" [.mk 32 65] [] intTy (.hole []) .discard k actA

/-- A response that returns the right value but writes another byte is a
contract violation; the response that writes `A` is accepted. -/
theorem putchar_output_checked (k : Cont) (m : Mem) (hb : ¬ RetBreach log m) :
    (∀ s', Step L2 putcharSpec log (.wait [putcharFrame k] m) (some (.extRet (some (.mk 32 65)) [.output 1 66])) s' →
      s' = .envWrong) ∧
    ∃ s', Step L2 putcharSpec log (.wait [putcharFrame k] m) (some (.extRet (some (.mk 32 65)) [.output 1 65])) s' ∧
      s' ≠ .envWrong := by
  refine ⟨fun s' h => ?_, ⟨_, .extRet (by simp [putcharSpec]) (.output .nil) (.val (.int (k := .int) (n := 4)
    (by decide) rfl rfl)) .here hb, fun h => by cases h⟩⟩
  cases h with
  | extRet hal | extRetNoreturnUB hal => simp [putcharSpec] at hal
  | envBad => rfl
  | asmBad h => simp [AsmViolation] at h
  | envPlaceUB _ hc => simp [ContractOK, putcharFrame, putcharSpec] at hc

/-- No ABI value is one of a bit-field width type (`IntKind.bits`): it is
no parameter or result type (`OfAbi.int`), even at a width of a scalar. -/
theorem ofAbi_bits_none (m m' : Mem) (a : AbiVal) (r : Val) :
    ¬ OfAbi Target.x86_64_linux #[] #[] m (.int (.bits false 32)) a m' r := by
  intro h
  cases h <;> simp_all [IntKind.isBits]

/-! ### A call's operands are kept in its hole: `x += add(40, x = 2)` -/

/-- The write of `x = 2`, `x` the `int` at block 0. -/
def wX : Touch := ⟨true, 0, 0, 4, false, false, false, .plain⟩

/-- `x += add(40, x = 2)` with the call's operands evaluated (the second
argument's footprint is `x`'s write). -/
def compCallE : RExpr :=
  .op compNode intTy [.loc (.blk 0 0) [], .op callNodeI intTy [.val (.ptr (.blk 2 0)) [], .val (.int 40) [], .val (.int 2) [wX]]]

/-- No conflict yet: only one operand has touched anything. -/
theorem compCallE_no_conflict : ¬ ExprConflict compCallE := by
  rintro ⟨n', ty', kids', r', e', hp, i, j, ki, kj, hij, hi, hj, hc⟩
  replace hi := unseqKids_getElem? hi; replace hj := unseqKids_getElem? hj
  cases hp with
  | here =>
    rcases i with _ | _ | i <;> rcases j with _ | _ | j <;> simp at hi hj <;> subst hi hj <;>
      first | exact hij rfl | (obtain ⟨x, hx, y, hy, hs, -⟩ := hc; simp [RExpr.touched, touchedList] at hx hy)
  | @kid _ _ _ i' _ _ _ _ hk hp' =>
    rcases i' with _ | _ | i' <;> simp at hk <;> subst hk
    · cases hp'
    · cases hp' with
      | here =>
        rcases i with _ | _ | _ | i <;> rcases j with _ | _ | _ | j <;> simp at hi hj <;> subst hi hj <;>
          first | exact hij rfl | (obtain ⟨x, hx, y, hy, -⟩ := hc; simp [RExpr.touched] at hx hy)
      | @kid _ _ _ i'' _ _ _ _ hk' hp'' =>
        rcases i'' with _ | _ | _ | i'' <;> simp at hk' <;> subst hk' <;> cases hp''

/-- **Entering the callee saves the operands' accesses in the caller's
hole** (`CallStep.internal`): `x += add(40, x = 2)` steps into `add` with
the caller suspended as `x += [hole]`, the hole holding the write of `x`,
which the return then settles as the call's (`Step.retInternal`,
`SemTestsCompoundCall.assign_call_compound_ok`). -/
theorem call_entry_saves_arg_fp (E : EnvSpec) (c : ExprCont) (k : Cont) (stk : List Frame) :
    ∃ a' m' bs, Step L2 E log (.expr compCallE c k actA stk mC) none
      (.stmt addBody.body (.endBlock bs .stop) a'
        (.internal (.op compNode intTy [.loc (.blk 0 0) [], .hole [wX]]) c k actA :: stk) m') := by
  have h₁ := small_alloc mC 4 4 (L2.declTy 1 (param "a").var.type) mC_small (by decide) (by decide) (by decide)
  have hs₁ : Mem.Initialise (mC.alloc 4 4 (L2.declTy 1 (param "a").var.type) (.object true) .unit false).1 (.int 4 true) 4 (.blk 5 0) (.int (convInt T .int 40)) 5 0 m1 :=
    .mk (.blk rfl rfl rfl (by decide) (aligned_of _ _ _ 0 4 rfl (Nat.dvd_refl 4) (Nat.dvd_zero 4))) rfl rfl
  have h₂ := small_alloc m1 4 4 (L2.declTy 1 (param "b").var.type) (small_store _ _ _ _ _ _ _ _ h₁ hs₁) (by decide) (by decide) (by decide)
  have hs₂ : Mem.Initialise (m1.alloc 4 4 (L2.declTy 1 (param "b").var.type) (.object true) .unit false).1 (.int 4 true) 4 (.blk 6 0) (.int (convInt T .int 2)) 6 0 m2 :=
    .mk (.blk rfl rfl rfl (by decide) (aligned_of _ _ _ 0 4 rfl (Nat.dvd_refl 4) (Nat.dvd_zero 4))) rfl rfl
  refine ⟨_, _, _, .call compCallE_no_conflict (.internal (p := .blk 2 0) (b := 2) (u := 1) (sym := "add") (fty := addTyI) (ty := intTy)
    (fn := ex (.var (.global "add"))) (args := #[ex (.intConst 40), ex (.intConst 2)]) (kids := [.val (.ptr (.blk 2 0)) [], .val (.int 40) [], .val (.int 2) [wX]])
    (fps := [[], [], [wX]])
    (.kid (i := 1) (k := .op callNodeI intTy [.val (.ptr (.blk 2 0)) [], .val (.int 40) [], .val (.int 2) [wX]])
      rfl .here) rfl ?_ rfl rfl rfl rfl rfl rfl
    (Linked.compatTy_none (by decide))
    (.cons (.inl (Linked.compatTy_none rfl)) (.cons (.inl (Linked.compatTy_none rfl)) .nil)) (by simp [Passable, Val.Indet]) rfl
    (.cons (v := .int 40) rfl rfl ⟨_, small_consistent _ h₁⟩ hs₁
      (.cons (v := .int 2) rfl rfl ⟨_, small_consistent _ h₂⟩ hs₂ .nil))) rfl⟩
  rintro (_ | _ | _ | i) (_ | _ | _ | j) a b hne hi hj ⟨x, hx, y, hy, -⟩ <;> simp_all

end VerifiedCC.C.SemTestsR2
