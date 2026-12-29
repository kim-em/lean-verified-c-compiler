/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.AtomPins
import VerifiedCC.Proof.Lower.MatchExpr
import VerifiedCC.Proof.Lower.Expr
import VerifiedCC.Proof.Lower.IntKinds
import VerifiedCC.Proof.CStep.SimPlug
import VerifiedCC.Proof.Progress.Inv

/-!
# The C semantics catches up on operands with no lowered code

An operand whose lowering emits no code (a constant, a local or global
designator, a decay, `&`, `*`, a conversion that keeps its value, a
comma of such) is evaluated by the lowered code at no step, while C
evaluates it by redex steps. `MRAt.catchUp₀` (and `MLAt.catchUp₀`): from a
match `MRAt … fl k n [] r n'`, C reaches by redex steps, with its memory
unchanged, a value related to the lowered result (`CU`), or reaches an
undefined redex (`Wrongs`). This holds at either flag: with the floats
slice's (`fl = true`), a floating constant is code-free too, and C
evaluates it to its bit pattern (`fconst_cu`, `Red.floatConst`). The
floating nodes with an instruction of their own (the conversions, `-`,
the arithmetic operators, the comparisons, compound assignment and
`++`/`--`) always have code. A comma of a floating type has none when
neither operand has any, as without the flag, and C catches up on it
through its operands.

The facts this uses: the lowered activation's slots and symbols are the
C activation's objects (`AtomR`), C's expression satisfies the
expression invariant at the same `bf` as the typing (`Progress.GRAt`;
`Progress.GR` at `bf := false`): every node has a rule (`NodeOK`), and at
`bf := true` a bit-field designator, which has no redex of its own, is
admitted only as the designator operand of its access (`GRAt.bfd`,
`BfKids`), so the inversions of a node (`ge_node`, `gr_op`, `kid1`) ask
that it is no bit-field designator; and its source parts have the typing facts of `Typed`
at the flags `fl` (floats), `vl` (`vla`) and `vo` (`vol`) (`TRAt`,
`SrcTAt`; for the range of an integer constant). `TR` and `SrcT` are
the instances at `fl`, `vl` and `vo` all `false`. The catch-up on an
operand with no code left (`LowRAt.catchUp`, `LowLAt.catchUp`,
`MRAt.catchUp`, `MLAt.catchUp`) holds at any flags `F` (the atomic
accesses always have code), in particular at either flag `va` (VLA PR
2c-i).
`sizeof` of a variable length array type has no code of its own, and
is typed only at `va = true`. As a source node, C unfolds it
(`Red.vmUnfold`) and catches up on its size operand; as a runtime node
in mid-evaluation it already has its operand, which catches up, and
`Red.vlaSizeof` gives the value (`cu_vlaSizeof`). Once a VLA type
name's bound is stored, its `rest` catches up as a comma's second
operand does, and `Red.vlaBoundR` gives its value (`CU.vlaBoundR`, VLA
PR 2c-ii-a). The other variably modified nodes always have code. The public theorems wrap the private
`*₀` proofs at `⟨fl, vo, va, am, mem⟩`.

Owner: lane A (`Lower.correct`).
-/

namespace VerifiedCC.Proof.Lower

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.IR VerifiedCC.Compile VerifiedCC.Compile.Lower
open VerifiedCC.Frontend VerifiedCC.Proof.CStep VerifiedCC.Proof.Progress

/-! ### Typing facts of runtime expressions -/

/-- The right operand of a structure assignment (`Typed.aggAssignOk`) or
of the return of a result in memory (`Typed.retMem`):
the lvalue conversion, of a structure or union type, of a designator
with the typing facts of `Typed.lvalue`. It has no value of a slice
type (`Typed.expr` does not hold of it); C reads it whole
(`C.Red.loadAgg`). At `bf := true` (docs/design/BITFIELDS.md, BF-4b-ii)
the designator is typed at `bf`. -/
def AggSrcT (Y : Typed.Ctx) (F : Progress.Flags) (e : Ast.Expr) (bf : Bool) : Prop :=
  ∃ e' cf fe rp rty c l k, e = .mk (.conv .lvalue e' cf fe rp) rty c l ∧ rty.ty = .composite k ∧
    Typed.lvalue Y e' F.fl F.va F.vo F.am bf = true

/-- A source expression with the typing facts of `Typed` (at the flags
`F`: `fl`, the floats slice's with `true`, `vl`, `vla`, `vo` and `am`;
and the trailing `bf`), as a value, a designator, a
callee or the aggregate operand of a structure assignment or of the
return of a result in memory (`AggSrcT`). At `bf := true`
(docs/design/BITFIELDS.md, BF-4b-ii) `Typed` is read at `bf`, and a
bit-field designator, the operand of a bit-field access, is typed by
`Typed.bfLvalue`. -/
def SrcTAt (Y : Typed.Ctx) (F : Progress.Flags) (e : Ast.Expr) (bf : Bool) : Prop :=
  Typed.expr Y e F.fl F.va F.vo F.am bf = true ∨ Typed.lvalue Y e F.fl F.va F.vo F.am bf = true ∨ Typed.callee Y e = true ∨
    AggSrcT Y F e bf ∨ (bf = true ∧ Typed.bfLvalue Y e F.fl F.va F.vo F.am = true)

/-- **The typing facts of an expression that is no bit-field
designator** (`isBfDesig`): `SrcTAt`'s first four forms, since only a
bit-field designator is a `Typed.bfLvalue`. -/
theorem SrcTAt.nbf {Y : Typed.Ctx} {F : Progress.Flags} {e : Ast.Expr} {bf : Bool} (h : SrcTAt Y F e bf)
    (hb : isBfDesig e = false) :
    Typed.expr Y e F.fl F.va F.vo F.am bf = true ∨ Typed.lvalue Y e F.fl F.va F.vo F.am bf = true ∨
      Typed.callee Y e = true ∨ AggSrcT Y F e bf := by
  rcases h with h | h | h | h | ⟨-, h⟩
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr h))
  · obtain ⟨n, ty, c, l⟩ := e
    cases n <;> simp_all [isBfDesig, Typed.bfLvalue]

/-- The typing facts at `fl`, `vl` and `vo` all `false`. -/
abbrev SrcT (Y : Typed.Ctx) (e : Ast.Expr) : Prop := SrcTAt Y ⟨false, false, false, false, false⟩ e false

theorem argList_kids {am bf mem : Bool} {fl vl vo : Bool} {Y : Typed.Ctx} :
    ∀ {es : List Ast.Expr} {qs}, Typed.argList Y es qs fl vl vo am bf = true → ∀ e ∈ es, SrcTAt Y ⟨fl, vo, vl, am, mem⟩ e bf
  | [], _, _ => by simp
  | e :: es, q :: qs, h => by
    cases fl <;> cases vl <;> cases vo <;> simp only [Typed.argList, Bool.and_eq_true] at h <;> intro x hx <;>
      rcases List.mem_cons.1 hx with rfl | hx
    all_goals first | exact .inl h.1.1.1 | exact argList_kids h.2 x hx
  | _ :: _, [], h => by cases fl <;> cases vl <;> cases vo <;> simp [Typed.argList] at h

theorem callee_kid {cf fe fl vl vo am bf : Bool} {rp} {Y : Typed.Ctx} {k e ty c l}
    (h : Typed.callee Y (.mk (.conv k e cf fe rp) ty c l) = true) : Typed.lvalue Y e fl vl vo am bf = true := by
  unfold Typed.callee at h
  split at h
  · next heq => cases heq; simpa [Typed.lvalue] using h
  · cases h

/-- A builtin that unfolds evaluates its arguments, except an overflow
predicate (builtins2), which does not evaluate its third. -/
theorem builtinKids_eq {b : Builtin} {args : Array Ast.Expr} {es : List Ast.Expr}
    (h : C.builtinKids b args = some es) : es = args.toList ∨ ∃ o s w, b = .overflowP o s w := by
  cases b <;> simp [C.builtinKids] at h ⊢ <;> first | exact h.symm | exact h.2.symm

/-- At `vla := false`, no node that `Red.vmUnfold` unfolds (`C.vmKids`:
`vlaSizeof`, `vmPtrAdd`, `vmPtrDiff`, `vmPtrCompoundAssign`,
`vmPtrIncDec`) is typed. -/
theorem not_srcT_vm {am bf mem : Bool} {fl vo : Bool} {Y : Typed.Ctx} {n ty c l es} (hk : C.vmKids n = some es) :
    ¬ SrcTAt Y ⟨fl, vo, false, am, mem⟩ (.mk n ty c l) bf := by
  cases n <;> simp [C.vmKids] at hk <;> cases fl <;> cases vo <;> cases bf <;>
    simp [SrcTAt, AggSrcT, Typed.expr, Typed.node', Typed.nodeF, Typed.lvalue, Typed.callee, Typed.bfLvalue]

/-- The `vmKids` operands of a typed node that `Red.vmUnfold` unfolds
are typed. The root node is typed only at `vla := true`
(`not_srcT_vm`); its operands are typed at the root's flags. -/
theorem srcT_vmKids_kids {am bf mem : Bool} {fl vl vo : Bool} {Y : Typed.Ctx} {n ty c l es} (h : SrcTAt Y ⟨fl, vo, vl, am, mem⟩ (.mk n ty c l) bf)
    (hk : C.vmKids n = some es) : ∀ e ∈ es, SrcTAt Y ⟨fl, vo, vl, am, mem⟩ e bf := by
  cases vl
  · exact absurd h (not_srcT_vm hk)
  have he : Typed.node' Y ty n fl true vo am bf = true := by
    rcases h with h | h | h | h | ⟨-, h⟩
    · cases fl
      · exact h
      · simp only [Typed.expr] at h
        split at h
        · cases n <;> simp [C.vmKids] at hk <;> simp_all [Typed.fltNode]
        · exact h
    · cases n <;> simp [C.vmKids] at hk <;> simp [Typed.lvalue] at h
    · cases n <;> simp [C.vmKids] at hk <;> simp [Typed.callee] at h
    · obtain ⟨_, _, _, _, _, _, _, _, he, -⟩ := h; cases he; simp [C.vmKids] at hk
    · cases n <;> simp [C.vmKids] at hk <;> simp [Typed.bfLvalue] at h
  cases n <;> simp only [C.vmKids, Option.some.injEq, reduceCtorEq] at hk <;> subst hk <;>
    simp only [Typed.node', Bool.and_eq_true, and_assoc] at he <;>
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] <;>
    simp [SrcTAt, he]

/-- At `vla := false`, no `vlaBoundExpr` is typed (`SrcTAt`). -/
theorem not_srcT_vlaBound {am mem bf : Bool} {fl vo : Bool} {Y : Typed.Ctx} {x s r ty c l} :
    ¬ SrcTAt Y ⟨fl, vo, false, am, mem⟩ (.mk (.vlaBoundExpr x s r) ty c l) bf := by
  cases fl <;> cases vo <;> cases bf <;>
    simp [SrcTAt, AggSrcT, Typed.expr, Typed.node', Typed.nodeF, Typed.lvalue, Typed.callee, Typed.bfLvalue]

/-- `__builtin_alloca` (`IsAlloca`, `Red.allocaUnfold`) is not typed:
`Typed` has no case for it until milestone 9 admits it. -/
theorem not_srcT_alloca {am bf mem : Bool} {fl vl vo : Bool} {Y : Typed.Ctx} {args nm fe ty c l} :
    ¬ SrcTAt Y ⟨fl, vo, vl, am, mem⟩ (.mk (.builtin (.alloca none none) args nm fe) ty c l) bf := by
  rcases args with ⟨_ | ⟨e, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩⟩ <;> cases fl <;> cases vl <;> cases vo <;> cases bf <;>
    simp [SrcTAt, AggSrcT, Typed.expr, Typed.nodeF, Typed.node', Typed.lvalue, Typed.callee, Typed.bitBuiltinOk, Typed.bfLvalue,
      show (Builtin.alloca none none == Builtin.unreachable) = false from rfl,
      show (Builtin.alloca none none == Builtin.trap) = false from rfl]

/-- The designator of a bit-field access at `bf := true` (an lvalue, or
a bit-field designator, `Typed.bfLvalue`) is typed. -/
theorem srcT_lv {am mem fl vl vo : Bool} {Y : Typed.Ctx} {e}
    (h : Typed.lvalue Y e fl vl vo am true = true ∨ Typed.bfLvalue Y e fl vl vo am = true) : SrcTAt Y ⟨fl, vo, vl, am, mem⟩ e true := by
  rcases h with h | h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inr (.inr ⟨rfl, h⟩)))

/-- The operands of a node with the typing facts of the slice are typed. -/
theorem node'_kids {am bf mem : Bool} {fl vl vo : Bool} {Y : Typed.Ctx} {n ty es} (h : Typed.node' Y ty n fl vl vo am bf = true)
    (hk : C.kidsOf n = some es) : ∀ e ∈ es, SrcTAt Y ⟨fl, vo, vl, am, mem⟩ e bf := by
  cases n <;> simp only [C.kidsOf, Option.some.injEq, reduceCtorEq] at hk <;> (try subst hk)
  case call =>
    cases vl
    · simp only [Typed.node', Bool.and_eq_true] at h
      intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · rcases Bool.or_eq_true_iff.mp h.1.1.1.1.1 with h' | h'
        · exact .inr (.inr (.inl h'))
        · exact .inl (Bool.and_eq_true_iff.mp h').1
      · exact argList_kids h.1.2 x hx
    · simp only [Typed.node', Bool.and_eq_true] at h
      intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · exact .inr (.inr (.inl h.1.1.1.1.1))
      · exact argList_kids h.1.2 x hx
  case cmp k _ _ _ =>
    unfold Typed.node' at h
    cases k <;> cases vl <;> simp_all [SrcTAt]
  case assign l r =>
    cases vl <;> cases bf <;> simp only [Typed.node', Bool.and_eq_true, Bool.or_eq_true] at h <;>
    · intro x hx
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
      rcases hx with rfl | rfl
      · first | exact .inr (.inl h.1) | exact srcT_lv h.1
      · rcases h.2 with h2 | h2
        · exact .inl h2.1.1.2
        · obtain ⟨k, e, cf, fe, rp, rty, c, lc, rfl, -, -, -, hr, -, -, he, -⟩ := aggAssignOk_spec h2
          exact .inr (.inr (.inr (.inl ⟨e, cf, fe, rp, rty, c, lc, k, rfl, hr, he⟩)))
  case conv ck e _ _ _ =>
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    subst hx
    cases ck <;> cases vl <;> cases bf <;> simp only [Typed.node', Bool.and_eq_true, Bool.or_eq_true] at h <;>
      first | exact .inr (.inl h.1.1) | exact srcT_lv h.1.1 | exact .inr (.inl h.1) | exact .inl h.1 | exact .inl h |
        exact .inr (.inl h) | simp_all [SrcTAt]
  case compoundAssign l r _ _ _ =>
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    cases vl <;> cases bf <;> simp only [Typed.node', Bool.and_eq_true, Bool.or_eq_true] at h <;> rcases hx with rfl | rfl <;>
      first | exact .inr (.inl h.1.1.1.1.1.1.1.1.2) | exact srcT_lv h.1.1.1.1.1.1.1.1.2 | exact .inl h.1.1.1.1.1.2
  case incDec l _ _ _ =>
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    subst hx
    cases vl <;> cases bf <;> simp only [Typed.node', Bool.and_eq_true, Bool.or_eq_true] at h <;>
      first | exact .inr (.inl h.1.1.1.1.1.2) | exact srcT_lv h.1.1.1.1.1.2
  case builtin b args _ _ =>
    rcases builtinKids_eq hk with rfl | ⟨o, sg, w, rfl⟩
    case inr =>
      rcases args with ⟨_ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩⟩ <;> simp_all [Typed.node', Typed.bitBuiltinOk, C.builtinKids]
    rcases args with ⟨_ | ⟨e, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩⟩
    · simp
    · by_cases hva : b = .vaStart ∨ b = .vaEnd
      · rcases hva with rfl | rfl <;>
        · simp only [Typed.node', Bool.and_eq_true] at h
          intro x hx; simp at hx; subst hx; exact .inl h.1.1
      · rw [node'_bit (not_or.1 hva)] at h
        simp only [Bool.and_eq_true] at h
        intro x hx; simp at hx; subst hx; exact .inl h.1
    · cases b
      case vaCopy =>
        simp only [Typed.node', Bool.and_eq_true] at h
        intro x hx
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl
        · exact .inl h.1.1.1.1
        · exact .inl h.1.1.2
      all_goals simp [Typed.node'] at h
    · cases b
      case overflow =>
        simp only [Typed.node', Bool.and_eq_true, and_assoc] at h
        intro x hx
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl
        · exact .inl h.1
        · exact .inl h.2.1
        · exact .inl h.2.2.1
      case memcpy =>
        simp only [Typed.node', Bool.and_eq_true, and_assoc] at h
        intro x hx
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl | rfl
        · exact .inl h.1
        · exact .inl h.2.1
        · exact .inl h.2.2.1
      all_goals simp [Typed.node'] at h
    · simp [Typed.node'] at h
  case atomicLoad obj o b =>
    cases b <;> simp only [C.kidsOf, Option.some.injEq, reduceCtorEq] at hk
    subst hk
    cases am <;> simp only [Typed.node', Bool.and_eq_true, Bool.false_eq_true] at h
    intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; subst hx; exact .inr (.inl h.1.1.1)
  case atomicStore obj v o b =>
    cases b <;> simp only [C.kidsOf, Option.some.injEq, reduceCtorEq] at hk
    subst hk
    cases am <;> simp only [Typed.node', Bool.and_eq_true, Bool.false_eq_true] at h
    intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact .inr (.inl h.1.1.1.1.1)
    · exact .inl h.1.1.2
  case atomicExchange obj v o b =>
    cases b <;> simp only [C.kidsOf, Option.some.injEq, reduceCtorEq] at hk
    subst hk
    cases am <;> simp only [Typed.node', Bool.and_eq_true, Bool.false_eq_true] at h
    intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact .inr (.inl h.1.1.1.1)
    · exact .inl h.1.1.2
  case atomicRMW op obj v o b =>
    rcases op with ⟨op, k, ct, c₁, c₂, _ | _⟩ | _ <;> cases am <;>
      simp only [Typed.node', Bool.and_eq_true, Bool.false_eq_true] at h
    intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact .inr (.inl h.1.1.1.1.1.1.1.1.1.1.1.1.2)
    · exact .inl h.1.1.1.1.2
  case atomicCompareExchange =>
    rename_i b _
    cases b <;> simp only [C.kidsOf, Option.some.injEq, reduceCtorEq] at hk
    subst hk; cases am <;> simp [Typed.node'] at h
  all_goals cases vl <;> cases bf
  all_goals first
    | (((rename_i k _; cases k) <;> simp_all [Typed.node', SrcTAt]) <;> done)
    | (((rename_i k _ _ _; cases k) <;> simp_all [Typed.node', SrcTAt]) <;> done)
    | (((rename_i k _ _ _ _; cases k) <;> simp_all [Typed.node', SrcTAt]) <;> done)
    | simp_all [Typed.node', SrcTAt]

/-- The operands of a node with the typing facts of the floats slice
are typed with the flag. -/
theorem nodeF_kids {Y : Typed.Ctx} {vl vo am bf mem : Bool} {n ty es} (h : Typed.nodeF Y ty n vl vo am bf = true)
    (hk : C.kidsOf n = some es) : ∀ e ∈ es, SrcTAt Y ⟨true, vo, vl, am, mem⟩ e bf := by
  cases n <;> simp only [C.kidsOf, Option.some.injEq, reduceCtorEq] at hk <;> (try subst hk)
  all_goals first
    | (((rename_i k _ _ _; cases k) <;> simp_all [Typed.nodeF, SrcTAt]) <;> done)
    | (((rename_i k _ _ _ _; cases k) <;> simp_all [Typed.nodeF, SrcTAt]) <;> done)
    | (((rename_i o k _; cases o) <;> simp_all [Typed.nodeF, SrcTAt]) <;> done)
    | simp_all [Typed.nodeF, SrcTAt]

/-- The operands of a typed node are typed. -/
theorem srcT_kids {am bf mem : Bool} {fl vl vo : Bool} {Y : Typed.Ctx} {n ty c l es} (h : SrcTAt Y ⟨fl, vo, vl, am, mem⟩ (.mk n ty c l) bf)
    (hk : C.kidsOf n = some es) : ∀ e ∈ es, SrcTAt Y ⟨fl, vo, vl, am, mem⟩ e bf := by
  rcases h with h | h | h | h | ⟨rfl, h⟩
  · cases fl
    · exact node'_kids h hk
    · simp only [Typed.expr] at h
      split at h
      · exact nodeF_kids h hk
      · exact node'_kids h hk
  · cases n <;> simp only [C.kidsOf, Option.some.injEq, reduceCtorEq] at hk <;> (try subst hk) <;> cases vl <;> cases bf <;>
      simp_all [Typed.lvalue, SrcTAt]
  · cases n <;> simp only [C.kidsOf, Option.some.injEq, reduceCtorEq] at hk <;> (try subst hk) <;>
      first
        | exact fun x hx => by simp at hx; subst hx; exact .inr (.inl (callee_kid h))
        | simp_all [Typed.callee]
  · obtain ⟨e', cf, fe, rp, rty, c', l', k, he, -, hl⟩ := h
    cases he
    simp only [C.kidsOf, Option.some.injEq] at hk
    subst hk
    intro x hx; simp at hx; subst hx; exact .inr (.inl hl)
  · cases n <;> simp only [Typed.bfLvalue, Bool.false_eq_true] at h
    simp only [C.kidsOf, Option.some.injEq] at hk
    subst hk
    simp only [Bool.and_eq_true] at h
    intro x hx; simp at hx; subst hx; exact .inr (.inl h.1.1.1.1.1)

set_option maxHeartbeats 1000000 in
private theorem srcT_seqRest_at {am bf mem : Bool} (vl : Bool) {fl vo : Bool} {Y : Typed.Ctx} {n ty c l}
    (h : SrcTAt Y ⟨fl, vo, vl, am, mem⟩ (.mk n ty c l) bf) : ∀ e ∈ seqRest n, SrcTAt Y ⟨fl, vo, vl, am, mem⟩ e bf := by
  cases n
  all_goals first | (intro e he; simp [seqRest] at he; done) | skip
  all_goals simp only [seqRest, List.not_mem_nil, false_imp_iff, imp_true_iff, List.mem_cons, forall_eq_or_imp]
  all_goals rcases h with h | h | h | h | ⟨-, h⟩
  all_goals first
    | (simp [Typed.bfLvalue] at h; done)
    | (cases fl <;> cases vl <;> cases vo <;>
        simp_all [Typed.expr, Typed.nodeF, Typed.node', Typed.lvalue, Typed.callee, SrcTAt, AggSrcT] <;>
        split at h <;> simp_all)

/-- The operands a typed sequenced operator evaluates later are typed. -/
theorem srcT_seqRest {am bf mem : Bool} {fl vl vo : Bool} {Y : Typed.Ctx} {n ty c l} (h : SrcTAt Y ⟨fl, vo, vl, am, mem⟩ (.mk n ty c l) bf) :
    ∀ e ∈ seqRest n, SrcTAt Y ⟨fl, vo, vl, am, mem⟩ e bf :=
  srcT_seqRest_at vl h

/-- Every source part of a runtime expression is typed (at the flags
`F` and the trailing `bf`, docs/design/BITFIELDS.md, BF-4b-ii). -/
inductive TRAt (Y : Typed.Ctx) (F : Progress.Flags) : C.RExpr → Bool → Prop
  | src {e bf} : SrcTAt Y F e bf → TRAt Y F (.src e) bf
  | val {v fp bf} : TRAt Y F (.val v fp) bf
  | loc {p fp bf} : TRAt Y F (.loc p fp) bf
  | hole {fp bf} : TRAt Y F (.hole fp) bf
  | op {n ty kids bf} : (∃ c l, SrcTAt Y F (.mk n ty c l) bf) → (∀ k ∈ kids, TRAt Y F k bf) → TRAt Y F (.op n ty kids) bf
  | seqd {n ty fp r bf} : (∃ c l, SrcTAt Y F (.mk n ty c l) bf) → TRAt Y F r bf → TRAt Y F (.seqd n ty fp r) bf
  | pend {st r bf} : (∀ e₀, r ≠ .src e₀) → TRAt Y F r bf → TRAt Y F (.pend st r) bf

/-- The typing facts at `fl`, `vl` and `vo` all `false`. -/
abbrev TR (Y : Typed.Ctx) (r : C.RExpr) : Prop := TRAt Y ⟨false, false, false, false, false⟩ r false

/-! ### Catching up -/

/-- The lowered activation's slots and symbols are the C activation's
locals and the blocks of its unit's globals. -/
structure AtomR (X : ECtx) (G : Cfg.Ctx) (L : C.Linked) (a : C.Act) : Prop where
  T : X.T = Target.x86_64_linux
  LT : L.target = Target.x86_64_linux
  /-- The unit's enum table is the lowered program's. -/
  enums : L.enums a.unit = X.P.enums
  /-- The lowered context's variadic frame is the C activation's. -/
  va : G.va = a.va
  slot : ∀ x s, X.slotOf x = some s → G.slot s = a.locals x
  sym : ∀ g ln, X.P.linkage g = some ln → G.sym (refOf g ln) = L.resolve a.unit g
  /-- A string literal of the unit, whose symbol it does not declare, is
  its read-only global (`Lower.strGlobal`), the literal's block
  (`C.Linked.strBlock`). -/
  str : ∀ s, (X.P.linkage s).isNone = true → X.P.strings.any (·.symbol == s) = true →
    G.sym ⟨s, true⟩ = L.strBlock a.unit s
  /-- The lowered context's entry-read test is the activation's body's
  (`Lower.entryAtOf`): a load's kind is `entry` exactly at C's entry
  reads (`convKind_entry_iff`). -/
  entry : ∀ x t, X.entryAt x t = entryAtOf a.body x t

/-- **An `entry` load reads a volatile parameter** of the activation, by
name, through its type with `volatile` removed (`convKind`'s shape, with
`AtomR.entry`; its marker is `convKind_entry_marked`). -/
theorem convKind_entry_param {X : ECtx} {G : Cfg.Ctx} {L : C.Linked} {a : C.Act} (hA : AtomR X G L a) {e : Ast.Expr}
    {cst : Bool} (h : convKind X e cst = .entry) :
    ∃ x t c l, e = .mk (.var (.local x)) t c l ∧ ∃ p ∈ a.body.params.toList, p.var.name = x ∧
      p.var.type.quals.volatile = true ∧ t = .mk p.var.type.ty { p.var.type.quals with volatile := false } p.var.type.written := by
  unfold convKind at h
  split at h
  · split at h
    · rename_i hc
      simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at hc
      rw [hA.entry] at hc
      simp only [entryAtOf, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hc
      obtain ⟨-, p, hp, ⟨hn, hv⟩, rfl⟩ := hc
      exact ⟨_, _, _, _, rfl, p, hp, hn, hv, rfl⟩
    · exact absurd h (readKind_ne_entry _ _ _)
  · exact absurd h (readKind_ne_entry _ _ _)

/-- **A load's kind is `entry` exactly at C's entry reads**
(`Lower.convKind`, `C.EntryRead`): with the lowered context's entry-read
test the activation's (`AtomR.entry`), an lvalue conversion of `e` with
`fromCast` flag `cf` is lowered to an `entry` load iff C's read of it is
`C.EntryRead`, the read `C.volEntry` makes of a volatile parameter's
bound value. Both test the entry-only marker (`cf`, which only
`C.paramRead` sets) and the shape (a volatile parameter by name, through
its type with `volatile` removed). -/
theorem convKind_entry_iff {X : ECtx} {G : Cfg.Ctx} {L : C.Linked} {a : C.Act} (hA : AtomR X G L a) {e : Ast.Expr}
    {cf fe : Bool} {rp : List ConvKind} {ty : QualType} {q : C.Ptr} {fp : C.Footprint} :
    convKind X e cf = .entry ↔ C.EntryRead ⟨L, a⟩ (.op (.conv .lvalue e cf fe rp) ty [.loc q fp]) := by
  constructor
  · intro h
    obtain rfl := convKind_entry_marked h
    obtain ⟨x, _, _, _, rfl, p, hp, hn, hv, rfl⟩ := convKind_entry_param hA h
    exact ⟨p, hp, hn, hv, rfl⟩
  · intro hE
    unfold C.EntryRead at hE
    split at hE
    · rename_i x t _ _ _ _ _ _ _ he
      simp only [C.RExpr.op.injEq, ExprNode.conv.injEq] at he
      obtain ⟨⟨-, rfl, rfl, -⟩, -⟩ := he
      obtain ⟨p, hp, hn, hv, rfl⟩ := hE
      have hc : entryAtOf a.body x (.mk p.var.type.ty { p.var.type.quals with volatile := false } p.var.type.written) = true := by
        simp only [entryAtOf, List.any_eq_true, Bool.and_eq_true, beq_iff_eq]
        exact ⟨p, hp, ⟨hn, hv⟩, rfl⟩
      simp only [convKind, hA.entry, hc, Bool.and_true]; rfl
    · exact hE.elim

section
variable {L : C.Linked} {a : C.Act} {G : Cfg.Ctx} {ρ : Cfg.Temps} {m : C.Mem} {vo : Bool}

/-- C reaches an undefined redex, or a stuck structure or union node
(`AggStuck`), by redex steps. -/
def Wrongs (L : C.Linked) (a : C.Act) (k : C.RExpr) (m : C.Mem) : Prop :=
  ∃ K r m₁, IsCtx K ∧ RStar L a k m (K r) m₁ ∧ (C.RedWrong ⟨L, a⟩ r m₁ ∨ AggStuck ⟨L, a⟩ r m₁)

/-- C evaluates `k` to a value of the lowered result `r`, with no change
of memory, or goes wrong on the way. -/
def CU (L : C.Linked) (a : C.Act) (G : Cfg.Ctx) (ρ : Cfg.Temps) (k : C.RExpr) (m : C.Mem) (r : Option AExpr) : Prop :=
  (∃ v fp, RStar L a k m (.val v fp) m ∧ ValR G ρ v r) ∨ Wrongs L a k m

/-- The same for a designator, of lowered address `p`. -/
def CUL (L : C.Linked) (a : C.Act) (G : Cfg.Ctx) (ρ : Cfg.Temps) (k : C.RExpr) (m : C.Mem) (p : Expr .ptr) : Prop :=
  (∃ q fp, RStar L a k m (.loc q fp) m ∧ p.eval G ρ = some (.ptr q)) ∨ Wrongs L a k m

theorem Wrongs.ctx {K' : C.RExpr → C.RExpr} (hK : IsCtx K') {k : C.RExpr} :
    Wrongs L a k m → Wrongs L a (K' k) m
  | ⟨K, r, m₁, hK₀, hs, hw⟩ => ⟨fun x => K' (K x), r, m₁, hK.comp hK₀, hs.ctx hK, hw⟩

theorem Wrongs.pre {k k₁ : C.RExpr} (h : RStar L a k m k₁ m) : Wrongs L a k₁ m → Wrongs L a k m
  | ⟨K, r, m₁, hK, hs, hw⟩ => ⟨K, r, m₁, hK, h.trans hs, hw⟩

theorem CU.pre {k k₁ : C.RExpr} {r : Option AExpr} (h : RStar L a k m k₁ m) : CU L a G ρ k₁ m r → CU L a G ρ k m r
  | .inl ⟨v, fp, hs, hv⟩ => .inl ⟨v, fp, h.trans hs, hv⟩
  | .inr hw => .inr (hw.pre h)

theorem CUL.pre {k k₁ : C.RExpr} {p : Expr .ptr} (h : RStar L a k m k₁ m) :
    CUL L a G ρ k₁ m p → CUL L a G ρ k m p
  | .inl ⟨q, fp, hs, hq⟩ => .inl ⟨q, fp, h.trans hs, hq⟩
  | .inr hw => .inr (hw.pre h)

theorem isCtx_one (n : ExprNode) (ty : QualType) : IsCtx (fun x => C.RExpr.op n ty [x]) := by
  have := IsCtx.kid n ty (kids := [C.RExpr.hole []]) (i := 0) (by simp)
  simpa using this

/-- A node with one operand, once the operand is a value. -/
theorem CU.op1 {n ty k r₁ r} (hk : CU L a G ρ k m r₁)
    (h : ∀ v fp, ValR G ρ v r₁ → CU L a G ρ (.op n ty [.val v fp]) m r) : CU L a G ρ (.op n ty [k]) m r := by
  rcases hk with ⟨v, fp, hs, hv⟩ | hw
  · exact CU.pre (hs.ctx (isCtx_one n ty)) (h v fp hv)
  · exact .inr (hw.ctx (isCtx_one n ty))

/-- A node with one designator operand, once it is a location. -/
theorem CU.op1L {n ty k p r} (hk : CUL L a G ρ k m p)
    (h : ∀ q fp, p.eval G ρ = some (.ptr q) → CU L a G ρ (.op n ty [.loc q fp]) m r) :
    CU L a G ρ (.op n ty [k]) m r := by
  rcases hk with ⟨q, fp, hs, hq⟩ | hw
  · exact CU.pre (hs.ctx (isCtx_one n ty)) (h q fp hq)
  · exact .inr (hw.ctx (isCtx_one n ty))

theorem CUL.op1 {n ty k r₁ p} (hk : CU L a G ρ k m r₁)
    (h : ∀ v fp, ValR G ρ v r₁ → CUL L a G ρ (.op n ty [.val v fp]) m p) : CUL L a G ρ (.op n ty [k]) m p := by
  rcases hk with ⟨v, fp, hs, hv⟩ | hw
  · exact CUL.pre (hs.ctx (isCtx_one n ty)) (h v fp hv)
  · exact .inr (hw.ctx (isCtx_one n ty))

/-- A redex of the slice: either it has no step (undefined), or each of
its steps gives a value of `r`, keeping the memory. -/
theorem CU.of_red {x : C.RExpr} {r : Option AExpr} (hs : C.RedInSlice L.target (L.enums a.unit) x)
    (h : ∀ r' m', C.Red ⟨L, a⟩ x m r' m' → m' = m ∧ ∃ v fp, r' = .val v fp ∧ ValR G ρ v r)
    (hb : x.isBuiltin = false := by first | rfl | simp_all [VerifiedCC.C.RExpr.isBuiltin]) : CU L a G ρ x m r := by
  by_cases hr : ∃ r' m', C.Red ⟨L, a⟩ x m r' m'
  · obtain ⟨r', m', hr⟩ := hr
    obtain ⟨rfl, v, fp, rfl, hv⟩ := h r' m' hr
    exact .inl ⟨v, fp, .single (RStep.red hr hb), hv⟩
  · exact .inr ⟨fun x => x, x, m, IsCtx.id, .refl, .inl (.inl ⟨hs, hr⟩)⟩

theorem CUL.of_red {x : C.RExpr} {p : Expr .ptr} (hs : C.RedInSlice L.target (L.enums a.unit) x)
    (h : ∀ r' m', C.Red ⟨L, a⟩ x m r' m' → m' = m ∧ ∃ q fp, r' = .loc q fp ∧ p.eval G ρ = some (.ptr q))
    (hb : x.isBuiltin = false := by first | rfl | simp_all [VerifiedCC.C.RExpr.isBuiltin]) : CUL L a G ρ x m p := by
  by_cases hr : ∃ r' m', C.Red ⟨L, a⟩ x m r' m'
  · obtain ⟨r', m', hr⟩ := hr
    obtain ⟨rfl, q, fp, rfl, hq⟩ := h r' m' hr
    exact .inl ⟨q, fp, .single (RStep.red hr hb), hq⟩
  · exact .inr ⟨fun x => x, x, m, IsCtx.id, .refl, .inl (.inl ⟨hs, hr⟩)⟩

theorem inSlice1 {n ty} {k : C.RExpr} (hk : k.done.isSome) (hn : C.NodeInSlice L.target (L.enums a.unit) n ty) :
    C.RedInSlice L.target (L.enums a.unit) (.op n ty [k]) := ⟨by simpa using hk, hn⟩

/-- The redex of a node with one value operand. -/
theorem CU.node1 {n ty k r₁ r} (hn : C.NodeInSlice L.target (L.enums a.unit) n ty) (hk : CU L a G ρ k m r₁)
    (h : ∀ v fp r' m', ValR G ρ v r₁ → C.Red ⟨L, a⟩ (.op n ty [.val v fp]) m r' m' →
      m' = m ∧ ∃ v' fp', r' = .val v' fp' ∧ ValR G ρ v' r)
    (hb : ∀ ks, (C.RExpr.op n ty ks).isBuiltin = false := by intro; rfl) :
    CU L a G ρ (.op n ty [k]) m r :=
  CU.op1 hk fun v fp hv => CU.of_red (inSlice1 rfl hn) (fun r' m' hr => h v fp r' m' hv hr) (hb _)

theorem CU.node1L {n ty k p r} (hn : C.NodeInSlice L.target (L.enums a.unit) n ty) (hk : CUL L a G ρ k m p)
    (h : ∀ q fp r' m', p.eval G ρ = some (.ptr q) → C.Red ⟨L, a⟩ (.op n ty [.loc q fp]) m r' m' →
      m' = m ∧ ∃ v' fp', r' = .val v' fp' ∧ ValR G ρ v' r)
    (hb : ∀ ks, (C.RExpr.op n ty ks).isBuiltin = false := by intro; rfl) :
    CU L a G ρ (.op n ty [k]) m r :=
  CU.op1L hk fun q fp hq => CU.of_red (inSlice1 rfl hn) (fun r' m' hr => h q fp r' m' hq hr) (hb _)

theorem CUL.node1 {n ty k r₁ p} (hn : C.NodeInSlice L.target (L.enums a.unit) n ty) (hk : CU L a G ρ k m r₁)
    (h : ∀ v fp r' m', ValR G ρ v r₁ → C.Red ⟨L, a⟩ (.op n ty [.val v fp]) m r' m' →
      m' = m ∧ ∃ q fp', r' = .loc q fp' ∧ p.eval G ρ = some (.ptr q))
    (hb : ∀ ks, (C.RExpr.op n ty ks).isBuiltin = false := by intro; rfl) :
    CUL L a G ρ (.op n ty [k]) m p :=
  CUL.op1 hk fun v fp hv => CUL.of_red (inSlice1 rfl hn) (fun r' m' hr => h v fp r' m' hv hr) (hb _)

/-- What a non-lvalue adds to its value's footprint (`C.TmpFp`) exists. -/
theorem tmpFp_exists (cs : Array Composite) (t : CType) : ∃ g, C.TmpFp cs t g :=
  (Classical.em (C.ArrIn cs t)).elim (fun h => ⟨_, .inl ⟨h, rfl⟩⟩) (fun h => ⟨_, .inr ⟨h, rfl⟩⟩)

/-- The value of a sequenced operator's last operand is its value. -/
theorem CU.seqd {nd ty fp k r₁ r} (hnd : (∃ c t e, nd = .cond c t e) ∨ ∃ a b, nd = .comma a b)
    (hk : CU L a G ρ k m r₁) (hv : ∀ v, ValR G ρ v r₁ → ValR G ρ v r) : CU L a G ρ (.seqd nd ty fp k) m r := by
  rcases hk with ⟨v, fp', hs, hv'⟩ | hw
  · obtain ⟨g, hg⟩ := tmpFp_exists (L.comps a.unit) ty.ty
    exact .inl ⟨v, fp ++ fp' ++ g, (hs.ctx (IsCtx.seqd nd ty fp)).trans (.single (RStep.red (C.Red.valR hnd hg))),
      hv v hv'⟩
  · exact .inr (hw.ctx (IsCtx.seqd nd ty fp))

/-- The value of a VLA type name's bound expression, once the bound is
stored, is that of its `rest` (`Red.vlaBoundR`), as for a comma. -/
theorem CU.vlaBoundR {x sz rest ty fp k r} (hk : CU L a G ρ k m r) :
    CU L a G ρ (.seqd (.vlaBoundExpr x sz rest) ty fp k) m r := by
  rcases hk with ⟨v, fp', hs, hv'⟩ | hw
  · obtain ⟨g, hg⟩ := tmpFp_exists (L.comps a.unit) ty.ty
    exact .inl ⟨v, fp ++ fp' ++ g, (hs.ctx (IsCtx.seqd _ ty fp)).trans (.single (RStep.red (C.Red.vlaBoundR hg))), hv'⟩
  · exact .inr (hw.ctx (IsCtx.seqd _ ty fp))

/-! ### The nodes -/

theorem valR_ptr {p : Expr .ptr} {q : C.Ptr} (h : p.eval G ρ = some (.ptr q)) : ValR G ρ (.ptr q) (some ⟨.ptr, p⟩) :=
  ⟨h, fun z h => by cases h⟩

theorem cu_arrayDecay {cf fe : Bool} {rp} {e ty k p} (hn : C.NodeInSlice L.target (L.enums a.unit) (.conv .arrayDecay e cf fe rp) ty)
    (hk : CUL L a G ρ k m p) : CU L a G ρ (.op (.conv .arrayDecay e cf fe rp) ty [k]) m (some ⟨.ptr, p⟩) :=
  CU.node1L hn hk fun _ _ _ _ hq hr => by
    cases hr with
    | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
    | defer hs => cases hs
    | _ => exact ⟨rfl, _, _, rfl, valR_ptr hq⟩

theorem cu_funDecay {cf fe : Bool} {rp} {e ty k p} (hn : C.NodeInSlice L.target (L.enums a.unit) (.conv .functionDecay e cf fe rp) ty)
    (hk : CUL L a G ρ k m p) : CU L a G ρ (.op (.conv .functionDecay e cf fe rp) ty [k]) m (some ⟨.ptr, p⟩) :=
  CU.node1L hn hk fun _ _ _ _ hq hr => by
    cases hr with
    | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
    | defer hs => cases hs
    | _ => exact ⟨rfl, _, _, rfl, valR_ptr hq⟩

theorem cu_addrOf {e ty k p} (hn : C.NodeInSlice L.target (L.enums a.unit) (.addrOf e) ty)
    (hk : CUL L a G ρ k m p) : CU L a G ρ (.op (.addrOf e) ty [k]) m (some ⟨.ptr, p⟩) :=
  CU.node1L hn hk fun _ _ _ _ hq hr => by
    cases hr with
    | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
    | defer hs => cases hs
    | _ => exact ⟨rfl, _, _, rfl, valR_ptr hq⟩

theorem cu_deref {sb : Bool} {e ty k p} (hn : C.NodeInSlice L.target (L.enums a.unit) (.deref e sb) ty)
    (hk : CU L a G ρ k m (some ⟨.ptr, p⟩)) : CUL L a G ρ (.op (.deref e sb) ty [k]) m p :=
  CUL.node1 hn hk fun _ _ _ _ hv hr => by
    cases hr with
    | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
    | _ => exact ⟨rfl, _, _, rfl, hv.1⟩

theorem cu_toVoid {cf fe : Bool} {rp} {e ty k r₁} (hn : C.NodeInSlice L.target (L.enums a.unit) (.conv .toVoid e cf fe rp) ty)
    (hk : CU L a G ρ k m r₁) : CU L a G ρ (.op (.conv .toVoid e cf fe rp) ty [k]) m none :=
  CU.node1 hn hk fun _ _ _ _ _ hr => by
    cases hr with
    | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
    | conv hc => cases hc <;> first | exact ⟨rfl, _, _, rfl, .inl rfl⟩ | simp_all

theorem cu_nullPtr {cf fe : Bool} {rp} {e ty k r₁} (hn : C.NodeInSlice L.target (L.enums a.unit) (.conv .nullToPointer e cf fe rp) ty)
    (hk : CU L a G ρ k m r₁) (hr₁ : ∀ p, r₁ ≠ some ⟨.ptr, p⟩) :
    CU L a G ρ (.op (.conv .nullToPointer e cf fe rp) ty [k]) m (some ⟨.ptr, .null⟩) := by
  have hnp : ∀ v, ValR G ρ v r₁ → ∀ p, v ≠ .ptr p := by
    intro v hv
    match r₁, hv with
    | none, hv => exact fun p h => by rcases hv with hv | ⟨_, hv⟩ <;> rw [hv] at h <;> cases h
    | some ⟨.int _ _, _⟩, hv => exact hv.2.1
    | some ⟨.ptr, p⟩, _ => exact absurd rfl (hr₁ p)
    | some ⟨.flt _, _⟩, hv => exact hv.2.1
  refine CU.node1 hn hk fun v _ _ _ hv hr => ?_
  cases hr with
  | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
  | conv hc =>
    cases hc with
    | nullInt => exact ⟨rfl, _, _, rfl, rfl, fun z h => by cases h⟩
    | nullPtr => exact absurd rfl (hnp _ hv _)
    | _ => simp_all

theorem cu_nullKeep {cf fe : Bool} {rp} {e ty k p} (hn : C.NodeInSlice L.target (L.enums a.unit) (.conv .nullToPointer e cf fe rp) ty)
    (hk : CU L a G ρ k m (some ⟨.ptr, p⟩)) :
    CU L a G ρ (.op (.conv .nullToPointer e cf fe rp) ty [k]) m (some ⟨.ptr, p⟩) :=
  CU.node1 hn hk fun _ _ _ _ hv hr => by
    cases hr with
    | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
    | conv hc =>
      cases hc with
      | nullInt => exact absurd rfl (hv.2 0)
      | nullPtr => exact ⟨rfl, _, _, rfl, hv⟩
      | _ => simp_all

theorem cu_ptrPtr {cf fe : Bool} {rp} {e ty k p} (hn : C.NodeInSlice L.target (L.enums a.unit) (.conv .pointerToPointer e cf fe rp) ty)
    (hk : CU L a G ρ k m (some ⟨.ptr, p⟩)) :
    CU L a G ρ (.op (.conv .pointerToPointer e cf fe rp) ty [k]) m (some ⟨.ptr, p⟩) :=
  CU.node1 hn hk fun _ _ _ _ hv hr => by
    cases hr with
    | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
    | conv hc =>
      cases hc with
      | ptrToPtr => exact ⟨rfl, _, _, rfl, hv⟩
      | _ => simp_all
    | convQualImplicit => exact ⟨rfl, _, _, rfl, hv⟩

theorem cu_comma {x y ty k r₁ r} (hk : CU L a G ρ k m r₁) (hy : CU L a G ρ (.src y) m r) :
    CU L a G ρ (.op (.comma x y) ty [k]) m r :=
  CU.op1 hk fun v fp _ =>
    CU.pre (.single (RStep.red (C.Red.commaL (k := .val v fp) rfl))) (CU.seqd (.inr ⟨x, y, rfl⟩) hy fun _ h => h)

/-- A unit's program's enum table is the unit's (`C.Linked.enums`). -/
theorem prog_enums (L : C.Linked) (u : Nat) : (L.prog u).enums = L.enums u := by
  unfold C.Linked.prog C.Linked.enums; cases L.units[u]? <;> rfl

/-- A type of pointer form is a pointer type. -/
theorem ptr_of_styOf {es : Array EnumInfo} {T : Target} {t : CType} (hs : styOf? es T t = some .ptr) : ∃ q, t = .pointer q := by
  revert hs; cases t <;> intro hs <;> simp [styOf?] at hs
  · rename_i k₂; cases k₂ <;> simp at hs <;> (rename_i h; cases h)
  · rename_i e; revert hs; cases Frontend.Slice.enumSliceKind? es e <;> simp <;> (rename_i k; cases bitsOf (T.intWidth k) <;> simp)
  · exact ⟨_, rfl⟩

theorem convPtr_cast {es : Array EnumInfo} {cf fe : Bool} {rp} {ck e ty} {T : Target}
    (hck : ck = .intPromotion ∨ ck = .usualArith ∨ ck = .defaultArgPromotion ∨ ck = .assign ∨ ck = .cast)
    (hn : C.NodeInSlice L.target (L.enums a.unit) (.conv ck e cf fe rp) ty) (hs : styOf? es T ty.ty = some .ptr) : ck = .cast := by
  obtain ⟨q, hq⟩ := ptr_of_styOf hs
  rcases hck with rfl | rfl | rfl | rfl | rfl <;>
    simp [C.NodeInSlice, C.ConvInSlice, C.CplxConvInSlice, C.IsCplx, C.IsFlt, C.IsInt64, C.IsWideInt, C.IsBoolEnum, C.intKindIn, C.CastSame, hq] at hn ⊢

/-- A cast of a pointer to its own type keeps the value (`C.Conv.castPtr`). -/
theorem cu_castPtr {cf fe : Bool} {rp} {e ty k p} (hn : C.NodeInSlice L.target (L.enums a.unit) (.conv .cast e cf fe rp) ty)
    (hq : ∃ q, ty.ty = .pointer q) (hk : CU L a G ρ k m (some ⟨.ptr, p⟩)) :
    CU L a G ρ (.op (.conv .cast e cf fe rp) ty [k]) m (some ⟨.ptr, p⟩) :=
  CU.node1 hn hk fun _ _ _ _ hv hr => by
    obtain ⟨q, hq⟩ := hq
    cases hr with
    | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
    | conv hc =>
      cases hc with
      | castPtr => exact ⟨rfl, _, _, rfl, hv⟩
      | _ => simp_all [C.intKindIn]
    | castAgg _ hty => rw [hq] at hty; cases hty

/-! ### Inversions -/

/-- A node is no bit-field designator, or `bf` is `false`. -/
macro "bf_nb_tac" : tactic => `(tactic| first | (intro _ _ _ _ h; cases h; done) | (intro h; cases h; done))

theorem ge_node {bf : Bool} {nd ty c l es} (hg : GEAt L a bf (.mk nd ty c l)) (hk : C.kidsOf nd = some es)
    (hnb : bf = true → ∀ x c i, nd ≠ .bitField x c i := by bf_nb_tac) :
    NodeOK L.target (L.comps a.unit) (L.enums a.unit) nd ty ∧ (∀ e ∈ es, GEAt L a bf e) ∧ ∀ e ∈ seqRest nd, GEAt L a bf e := by
  cases hg with
  | localVar => simp [C.kidsOf] at hk
  | floatConst => simp [C.kidsOf] at hk
  | globalVar => simp [C.kidsOf] at hk
  | stringLit => simp [C.kidsOf] at hk
  | intConst => simp [C.kidsOf] at hk
  | sizeofType => simp [C.kidsOf] at hk
  | alignofType => simp [C.kidsOf] at hk
  | node hk' hn hes hseq => rw [hk] at hk'; cases hk'; exact ⟨hn, hes, hseq⟩
  | vm hk' => cases nd <;> simp [C.vmKids, C.kidsOf] at hk hk'
  | bitField hb => exact absurd rfl (hnb hb _ _ _)

/-- The operands of a variably modified node (`C.vmKids`) satisfy the
invariant at the node's `bf` (`GEAt.vm`). -/
theorem ge_vm {bf : Bool} {nd ty c l es} (hg : GEAt L a bf (.mk nd ty c l)) (hk : C.vmKids nd = some es) : ∀ e ∈ es, GEAt L a bf e := by
  cases hg with
  | node hk' => cases nd <;> simp [C.vmKids, C.kidsOf] at hk hk'
  | vm hk' _ hes => rw [hk] at hk'; cases hk'; exact hes
  | _ => simp [C.vmKids] at hk

/-- The operands of a volatile access a source node unfolds to are of
its shape (`GEAt.node`, `VolKids`). -/
theorem ge_node_vol {bf : Bool} {nd ty c l es} (hg : GEAt L a bf (.mk nd ty c l)) (hk : C.kidsOf nd = some es) :
    VolOK L.target (L.enums a.unit) nd ty → VolKids nd (es.map .src) := by
  cases hg with
  | node hk' _ _ _ hv => rw [hk] at hk'; cases hk'; exact hv
  | vm hk' => cases nd <;> simp [C.vmKids, C.kidsOf] at hk hk'
  | bitField => intro h; simp [VolOK] at h
  | _ => simp [C.kidsOf] at hk

theorem nodeOK_slice {T : Target} {cs : Array Ast.Composite} {es : Array Ast.EnumInfo} {n ty} (h : NodeOK T cs es n ty)
    (hn : ∀ f args fty gen, n ≠ .call f args fty gen) (ht : ∀ nm fe, n ≠ .builtin .trap ⟨[]⟩ nm fe)
    (hag : ¬ AggOK T cs es n ty := by simp [AggOK]) (hvo : ¬ VolOK T es n ty := by simp [VolOK])
    (hat : ¬ AtomOK T es n := by simp [AtomOK]) :
    C.NodeInSlice T es n ty :=
  h.resolve_right fun h' => h'.elim (fun ⟨f, args, fty, g, he, _⟩ => hn f args fty g he) fun h' =>
    h'.elim (fun ⟨nm, fe, he⟩ => ht nm fe he) fun h' => h'.elim hag fun h' => h'.elim hvo hat

/-- Only an lvalue conversion or an assignment is a volatile access
(`VolOK`). -/
theorem not_volOK_conv {T : Target} {es : Array LeanCFrontend.Ast.EnumInfo} {ck e cf fe rp ty} (h : ck ≠ .lvalue) : ¬ VolOK T es (.conv ck e cf fe rp) ty := by
  cases ck <;> simp_all [VolOK]

/-- Only an lvalue conversion or an assignment is a structure or union
node (`AggOK`). -/
theorem not_aggOK_conv {T : Target} {es : Array LeanCFrontend.Ast.EnumInfo} {cs : Array Ast.Composite} {ck e cf fe rp ty} (h : ck ≠ .lvalue) :
    ¬ AggOK T cs es (.conv ck e cf fe rp) ty := by
  cases ck <;> simp_all [AggOK]

/-- Only an lvalue conversion is the right operand of a structure
assignment (`AggSrcT`). -/
theorem not_aggSrcT_conv {am bf mem : Bool} {Y : Typed.Ctx} {fl vl vo : Bool} {ck e cf fe rp ty c l} (h : ck ≠ .lvalue) :
    ¬ AggSrcT Y ⟨fl, vo, vl, am, mem⟩ (.mk (.conv ck e cf fe rp) ty c l) bf := by
  rintro ⟨_, _, _, _, _, _, _, _, he, -⟩
  simp only [Ast.Expr.mk.injEq, ExprNode.conv.injEq] at he
  exact h he.1.1

theorem gr_op {bf : Bool} {n ty kids} (h : GRAt L a bf (.op n ty kids))
    (hnb : bf = true → ∀ x c i, n ≠ .bitField x c i := by bf_nb_tac) :
    NodeOK L.target (L.comps a.unit) (L.enums a.unit) n ty ∧ (∀ e ∈ seqRest n, GEAt L a bf e) ∧ ∀ k ∈ kids, GRAt L a bf k := by
  cases h with
  | op h₁ h₂ h₃ => exact ⟨h₁, h₂, h₃⟩
  | bfd hb => exact absurd rfl (hnb hb _ _ _)

/-- The operands of a node are `GRAt`, a bit-field designator's too. -/
theorem gr_kid' {bf : Bool} {n ty kids k} (h : GRAt L a bf (.op n ty kids)) (hk : k ∈ kids) : GRAt L a bf k := by
  cases h with
  | op _ _ h₃ => exact h₃ k hk
  | bfd _ _ _ h => simp at hk; subst hk; exact h

theorem gr_seqd {bf : Bool} {n ty fp r} (h : GRAt L a bf (.seqd n ty fp r)) : GRAt L a bf r := by
  cases h with
  | seqd _ h => exact h

theorem gr_src {bf : Bool} {e} (h : GRAt L a bf (.src e)) : GEAt L a bf e := by
  cases h with
  | src h => exact h

theorem tr_op {am bf mem : Bool} {fl vl vo : Bool} {Y : Typed.Ctx} {n ty kids} (h : TRAt Y ⟨fl, vo, vl, am, mem⟩ (.op n ty kids) bf) :
    (∃ c l, SrcTAt Y ⟨fl, vo, vl, am, mem⟩ (.mk n ty c l) bf) ∧ ∀ k ∈ kids, TRAt Y ⟨fl, vo, vl, am, mem⟩ k bf := by
  cases h with
  | op h₁ h₂ => exact ⟨h₁, h₂⟩

/-- A bit-field designator has no typing at `bf := false`
(docs/design/BITFIELDS.md, BF-4b-ii): not a value, no `Typed.lvalue`
(`typed_lvalue_bf`), no callee. -/
theorem not_srcT_bitField {am mem : Bool} {fl vl vo : Bool} {Y : Typed.Ctx} {x c i bty c₀ l₀} :
    ¬ SrcTAt Y ⟨fl, vo, vl, am, mem⟩ (.mk (.bitField x c i) bty c₀ l₀) false := by
  rintro (h | h | h | h | ⟨⟨⟩, -⟩)
  · cases fl <;> cases vl <;> simp [Typed.expr, Typed.node', Typed.fltNode, Typed.nodeF] at h
  · simp [typed_lvalue_bf (by simp [isBfDesig] : isBfDesig (.mk (.bitField x c i) bty c₀ l₀) = true)] at h
  · simp [Typed.callee] at h
  · obtain ⟨_, _, _, _, _, _, _, _, he, -⟩ := h; cases he

/-- So the match of a bit-field access, whose first operand is its
bit-field designator unfolded (`MRAt.bfload` ..), has no typing at
`bf := false`. -/
theorem not_tr_bfKid {am mem : Bool} {fl vl vo : Bool} {Y : Typed.Ctx} {nd ty x c i bty ks rest}
    (h : TRAt Y ⟨fl, vo, vl, am, mem⟩ (.op nd ty (.op (.bitField x c i) bty ks :: rest)) false) : False := by
  obtain ⟨⟨_, _, h⟩, -⟩ := tr_op ((tr_op h).2 _ (List.Mem.head _))
  exact not_srcT_bitField h

theorem tr_seqd {am mem bf : Bool} {fl vl vo : Bool} {Y : Typed.Ctx} {n ty fp r} (h : TRAt Y ⟨fl, vo, vl, am, mem⟩ (.seqd n ty fp r) bf) : TRAt Y ⟨fl, vo, vl, am, mem⟩ r bf := by
  cases h with
  | seqd _ h => exact h

theorem tr_src {am bf mem : Bool} {fl vl vo : Bool} {Y : Typed.Ctx} {e} (h : TRAt Y ⟨fl, vo, vl, am, mem⟩ (.src e) bf) : SrcTAt Y ⟨fl, vo, vl, am, mem⟩ e bf := by
  cases h with
  | src h => exact h

/-- The lowered type of a type with the flag, if not floating, is the
one without it. -/
theorem styOf?_unflag {es : Array EnumInfo} {fl : Bool} {T : Target} {c : CType} {t : Sty} (h : styOf? es T c fl = some t)
    (ht : ∀ f, t ≠ .flt f) : styOf? es T c = some t := by
  cases fl
  · exact h
  · by_cases hc : ∃ k, c = .float k
    · obtain ⟨k, rfl⟩ := hc
      obtain ⟨f, rfl⟩ := styOf_float h
      exact absurd rfl (ht f)
    · rw [← styOf?_true (fun k hk => hc ⟨k, hk⟩)]; exact h

/-- A type of floating lowered type is a floating type of that format. -/
theorem styOf_flt_inv {es : Array EnumInfo} {T : Target} {c : CType} {f : C.FFmt} (h : styOf? es T c true = some (.flt f)) :
    ∃ k, c = .float k ∧ C.fltFmt T k = some f := by
  cases c with
  | float k =>
    simp only [styOf?, Option.map_eq_some_iff, Sty.flt.injEq] at h
    obtain ⟨f', hf, rfl⟩ := h
    exact ⟨k, rfl, hf⟩
  | int k =>
    exfalso
    cases k <;> simp only [styOf?, Option.map_eq_some_iff, reduceCtorEq, and_false, exists_false] at h
    split at h <;> cases h
  | enum e =>
    exfalso
    simp only [styOf?, Option.bind_eq_some_iff, Option.map_eq_some_iff, reduceCtorEq, and_false, exists_false] at h
  | _ => simp [styOf?] at h

/-- A floating constant whose type lowers to its format: C evaluates it
to its bit pattern, the lowered constant's value (`Red.floatConst`). -/
theorem fconst_cu {es : Array EnumInfo} (hT : L.target = Target.x86_64_linux) {f : C.FFmt} {T : Target} (hT' : T = Target.x86_64_linux)
    {n : FloatBits} {b : BitVec f.bits} {ty c l} (hs : styOf? es T ty.ty true = some (.flt f))
    (hv : C.fltConst f n = some (fltVal f b)) :
    CU L a G ρ (.src (.mk (.floatConst n) ty c l)) m (some ⟨.flt f, .fconst b⟩) := by
  obtain ⟨k, hk, hf⟩ := styOf_flt_inv hs
  rw [hT'] at hf
  refine .inl ⟨_, _, .single (RStep.red (C.Red.floatConst hk (by rw [hT]; exact hf) hv)), rfl, ?_⟩
  cases f <;> simp [TyOK, fltVal]

/-- An integer constant of an integer type, in range: its lowered constant
has its value. -/
private theorem intConst_valR₀ {am bf mem : Bool} {fl va : Bool} {Y : Typed.Ctx} {T : Target} (hT : T = Target.x86_64_linux) {v ty c l w s}
    (hs' : styOf? Y.P.enums T ty.ty fl = some (.int w s)) (ht : SrcTAt Y ⟨fl, vo, va, am, mem⟩ (.mk (.intConst v) ty c l) bf) :
    ValR G ρ (.int v) (some ⟨.int w s, constOf w s v⟩) := by
  have hs := styOf?_unflag hs' (fun _ h => by cases h)
  have h : Typed.qIsIntTy Y.P.enums ty vo = true ∧ Typed.constOk Y.P.enums ty v vo = true := by
    rcases ht with h | h | h | h | ⟨-, h⟩ <;> cases fl <;> cases va <;>
      simp_all [Typed.expr, Typed.fltNode, Typed.node', Typed.lvalue, Typed.callee, AggSrcT, Typed.bfLvalue]
  obtain ⟨k, hk⟩ := sliceAt_intTy h.1
  have hr : C.InRange Target.x86_64_linux k v := by
    have := h.2; cases vo <;>
      simp only [Typed.constOk, Slice.QualType.sliceAt?] at this hk <;> simp only [hk, decide_eq_true_eq] at this <;> exact this
  have hok : Slice.intKindOk k = true := by
    obtain ⟨_, _, _, -, ⟨_, hk', -, h'⟩ | ⟨_, _, -, h'⟩⟩ := sliceAt_shape hk <;> cases h'; exact hk'
  have h2 := styOf?_sliceAt hk
  subst hT
  rw [hs] at h2
  simp only [sty, Option.some.injEq, Sty.int.injEq] at h2
  obtain ⟨rfl, rfl⟩ := h2
  have hf := intFits_of_inRange hok hr
  refine ⟨?_, TyOK.int hf⟩
  simp only [constOf, Expr.eval, Option.some.injEq, C.Val.int.injEq]
  exact constVal_ofInt hf

/-- The frontend's `sizeofType` node, whose operand type has a constant
size (C17 6.5.3.4p2): an integer constant (`intConst_valR₀`). -/
private theorem sizeofType_valR₀ {am bf mem : Bool} {fl va : Bool} {Y : Typed.Ctx} {T : Target} (hT : T = Target.x86_64_linux) {t v e ty c l w s}
    (hs : styOf? Y.P.enums T ty.ty fl = some (.int w s)) (ht : SrcTAt Y ⟨fl, vo, va, am, mem⟩ (.mk (.sizeofType t v e) ty c l) bf) :
    ValR G ρ (.int v) (some ⟨.int w s, constOf w s v⟩) :=
  intConst_valR₀ (Y := Y) (va := va) (am := am) (mem := mem) (bf := bf) (c := c) (l := l) hT hs (.inl (by
    rcases ht with h | h | h | h | ⟨-, h⟩
    · cases fl <;> cases va <;> simp only [Typed.expr, Typed.fltNode, Typed.node', Bool.and_eq_true, Bool.false_eq_true,
        ite_false] at h <;>
      simp only [Typed.expr, Typed.fltNode, Typed.node', Bool.and_eq_true, Bool.false_eq_true, ite_false] <;>
      exact h
    · simp [Typed.lvalue] at h
    · simp [Typed.callee] at h
    · simp [AggSrcT] at h
    · simp [Typed.bfLvalue] at h))

/-- `_Alignof` of a type: an integer constant (`intConst_valR₀`). -/
private theorem alignofType_valR₀ {am bf mem : Bool} {fl va : Bool} {Y : Typed.Ctx} {T : Target} (hT : T = Target.x86_64_linux) {t v e ty c l w s}
    (hs : styOf? Y.P.enums T ty.ty fl = some (.int w s)) (ht : SrcTAt Y ⟨fl, vo, va, am, mem⟩ (.mk (.alignofType t v e) ty c l) bf) :
    ValR G ρ (.int v) (some ⟨.int w s, constOf w s v⟩) :=
  intConst_valR₀ (Y := Y) (va := va) (am := am) (mem := mem) (bf := bf) (c := c) (l := l) hT hs (.inl (by
    rcases ht with h | h | h | h | ⟨-, h⟩
    · cases fl <;> cases va <;> simp only [Typed.expr, Typed.fltNode, Typed.node', Bool.and_eq_true, Bool.false_eq_true,
        ite_false] at h <;>
      simp only [Typed.expr, Typed.fltNode, Typed.node', Bool.and_eq_true, Bool.false_eq_true, ite_false] <;>
      exact h
    · simp [Typed.lvalue] at h
    · simp [Typed.callee] at h
    · simp [AggSrcT] at h
    · simp [Typed.bfLvalue] at h))

/-- `intConst_valR₀` over any flags. -/
theorem intConst_valR {F : Progress.Flags} {bf : Bool} {Y : Typed.Ctx} {T : Target} (hT : T = Target.x86_64_linux) {v ty c l w s}
    (hs' : styOf? Y.P.enums T ty.ty F.fl = some (.int w s)) (ht : SrcTAt Y F (.mk (.intConst v) ty c l) bf) : ValR G ρ (.int v) (some ⟨.int w s, constOf w s v⟩) := by
  obtain ⟨fl, vo, va, am, mem⟩ := F; exact intConst_valR₀ hT hs' ht

/-- `sizeofType_valR₀` over any flags. -/
theorem sizeofType_valR {F : Progress.Flags} {bf : Bool} {Y : Typed.Ctx} {T : Target} (hT : T = Target.x86_64_linux) {t v e ty c l w s}
    (hs : styOf? Y.P.enums T ty.ty F.fl = some (.int w s)) (ht : SrcTAt Y F (.mk (.sizeofType t v e) ty c l) bf) : ValR G ρ (.int v) (some ⟨.int w s, constOf w s v⟩) := by
  obtain ⟨fl, vo, va, am, mem⟩ := F; exact sizeofType_valR₀ hT hs ht

/-- `alignofType_valR₀` over any flags. -/
theorem alignofType_valR {F : Progress.Flags} {bf : Bool} {Y : Typed.Ctx} {T : Target} (hT : T = Target.x86_64_linux) {t v e ty c l w s}
    (hs : styOf? Y.P.enums T ty.ty F.fl = some (.int w s)) (ht : SrcTAt Y F (.mk (.alignofType t v e) ty c l) bf) : ValR G ρ (.int v) (some ⟨.int w s, constOf w s v⟩) := by
  obtain ⟨fl, vo, va, am, mem⟩ := F; exact alignofType_valR₀ hT hs ht

/-- The size of `__builtin_memcpy`, as a `size_t` (`Slice.memcpyLen?`). -/
theorem memcpyLen_valR {v : Int} (h0 : 0 ≤ v) (h1 : v ≤ 4096) :
    ValR G ρ (.int v) (some ⟨.int .b64 false, constOf .b64 false v⟩) := by
  have hf : Sty.IntFits .b64 false v := by
    simp only [Sty.IntFits, Bits.n]; exact ⟨h0, by omega⟩
  refine ⟨?_, TyOK.int hf⟩
  simp only [constOf, Expr.eval, Option.some.injEq, C.Val.int.injEq]
  exact constVal_ofInt hf

theorem unfold_cu {nd ty c l es r} (hk : C.kidsOf nd = some es) (h : CU L a G ρ (.op nd ty (es.map .src)) m r) :
    CU L a G ρ (.src (.mk nd ty c l)) m r :=
  CU.pre (.single (RStep.red (C.Red.unfold hk))) h

theorem unfold_cul {nd ty c l es p} (hk : C.kidsOf nd = some es) (h : CUL L a G ρ (.op nd ty (es.map .src)) m p) :
    CUL L a G ρ (.src (.mk nd ty c l)) m p :=
  CUL.pre (.single (RStep.red (C.Red.unfold hk))) h

/-- **`sizeof` of a variable length array type**: C catches up on its
size operand, and the node's value is the operand's (`Red.vlaSizeof`). -/
theorem cu_vlaSizeof {t : QualType} {e : Ast.Expr} {ty : QualType} {k : C.RExpr} {r : Option AExpr}
    (hk : CU L a G ρ k m r) : CU L a G ρ (.op (.vlaSizeof t e) ty [k]) m r :=
  CU.node1 trivial hk fun v fp r' m' hv hr => by
    cases hr with
    | vlaSizeof => exact ⟨rfl, v, fp, rfl, hv⟩
    | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)

/-! ### Catching up on source operands -/

section
variable {X : ECtx} {Y : Typed.Ctx} {va am bf mem : Bool}

mutual
/-- A source operand whose lowering emits no code. -/
private theorem LowRAt.catchUp₀ (hA : AtomR X G L a) (hE : X.P.enums = Y.P.enums) :
    ∀ {fl e n code r n'}, LowRAt X fl e n code r n' → code = [] → GEAt L a bf e → SrcTAt Y ⟨fl, vo, va, am, mem⟩ e bf → CU L a G ρ (.src e) m r
  | _, _, _, _, _, _, .intConst hs, _, _, ht =>
    .inl ⟨_, _, .single (RStep.red C.Red.intConst), intConst_valR₀ hA.T (hE ▸ hs) ht⟩
  | _, _, _, _, _, _, .sizeofType hs, _, _, ht =>
    .inl ⟨_, _, .single (RStep.red C.Red.sizeofType), sizeofType_valR₀ hA.T (hE ▸ hs) ht⟩
  | _, _, _, _, _, _, .alignofType hs, _, _, ht =>
    .inl ⟨_, _, .single (RStep.red C.Red.alignofType), alignofType_valR₀ hA.T (hE ▸ hs) ht⟩
  | _, _, _, _, _, _, .arrayDecay (e := e) (cf := cf) (fe := fe) h, hc, hg, ht => by
    have hk : C.kidsOf (.conv .arrayDecay e cf fe []) = some [e] := rfl
    obtain ⟨hn, hes, -⟩ := ge_node hg hk
    exact unfold_cu hk (cu_arrayDecay (nodeOK_slice hn (fun _ _ _ _ h => by cases h) (fun _ _ h => by cases h))
      (LowLAt.catchUp₀ hA hE h hc (hes _ (by simp)) (srcT_kids ht hk _ (by simp))))
  | _, _, _, _, _, _, .funDecay (e := e) (cf := cf) (fe := fe) h, hc, hg, ht => by
    have hk : C.kidsOf (.conv .functionDecay e cf fe []) = some [e] := rfl
    obtain ⟨hn, hes, -⟩ := ge_node hg hk
    exact unfold_cu hk (cu_funDecay (nodeOK_slice hn (fun _ _ _ _ h => by cases h) (fun _ _ h => by cases h))
      (LowLAt.catchUp₀ hA hE h hc (hes _ (by simp)) (srcT_kids ht hk _ (by simp))))
  | _, _, _, _, _, _, .addrOf (e := e) h, hc, hg, ht => by
    have hk : C.kidsOf (.addrOf e) = some [e] := rfl
    obtain ⟨hn, hes, -⟩ := ge_node hg hk
    exact unfold_cu hk (cu_addrOf (nodeOK_slice hn (fun _ _ _ _ h => by cases h) (fun _ _ h => by cases h))
      (LowLAt.catchUp₀ hA hE h hc (hes _ (by simp)) (srcT_kids ht hk _ (by simp))))
  | _, _, _, _, _, _, .toVoid (e := e) (cf := cf) (fe := fe) h, hc, hg, ht => by
    have hk : C.kidsOf (.conv .toVoid e cf fe []) = some [e] := rfl
    obtain ⟨hn, hes, -⟩ := ge_node hg hk
    exact unfold_cu hk (cu_toVoid (nodeOK_slice hn (fun _ _ _ _ h => by cases h) (fun _ _ h => by cases h))
      (LowRAt.catchUp₀ hA hE h hc (hes _ (by simp)) (srcT_kids ht hk _ (by simp))))
  | _, _, _, _, _, _, .nullPtr (e := e) (cf := cf) (fe := fe) h hr, hc, hg, ht => by
    have hk : C.kidsOf (.conv .nullToPointer e cf fe []) = some [e] := rfl
    obtain ⟨hn, hes, -⟩ := ge_node hg hk
    exact unfold_cu hk (cu_nullPtr (nodeOK_slice hn (fun _ _ _ _ h => by cases h) (fun _ _ h => by cases h))
      (LowRAt.catchUp₀ hA hE h hc (hes _ (by simp)) (srcT_kids ht hk _ (by simp))) hr)
  | _, _, _, _, _, _, .nullKeep (e := e) (cf := cf) (fe := fe) h, hc, hg, ht => by
    have hk : C.kidsOf (.conv .nullToPointer e cf fe []) = some [e] := rfl
    obtain ⟨hn, hes, -⟩ := ge_node hg hk
    exact unfold_cu hk (cu_nullKeep (nodeOK_slice hn (fun _ _ _ _ h => by cases h) (fun _ _ h => by cases h))
      (LowRAt.catchUp₀ hA hE h hc (hes _ (by simp)) (srcT_kids ht hk _ (by simp))))
  | _, _, _, _, _, _, .ptrPtr (e := e) (cf := cf) (fe := fe) h, hc, hg, ht => by
    have hk : C.kidsOf (.conv .pointerToPointer e cf fe []) = some [e] := rfl
    obtain ⟨hn, hes, -⟩ := ge_node hg hk
    exact unfold_cu hk (cu_ptrPtr (nodeOK_slice hn (fun _ _ _ _ h => by cases h) (fun _ _ h => by cases h))
      (LowRAt.catchUp₀ hA hE h hc (hes _ (by simp)) (srcT_kids ht hk _ (by simp))))
  | _, _, _, _, _, _, .convPtr (k := ck) (e := e) (cf := cf) (fe := fe) hck h hs, hc, hg, ht => by
    have hk : C.kidsOf (.conv ck e cf fe []) = some [e] := rfl
    obtain ⟨hn, hes, -⟩ := ge_node hg hk
    have hn' := nodeOK_slice hn (fun _ _ _ _ h => by cases h) (fun _ _ h => by cases h)
      (not_aggOK_conv (by rcases hck with rfl | rfl | rfl | rfl | rfl <;> simp))
      (not_volOK_conv (by rcases hck with rfl | rfl | rfl | rfl | rfl <;> simp))
    have hs := styOf?_unflag hs (fun _ h => by cases h)
    obtain rfl := convPtr_cast hck hn' hs
    exact unfold_cu hk (cu_castPtr hn' (ptr_of_styOf hs) (LowRAt.catchUp₀ hA hE h hc (hes _ (by simp)) (srcT_kids ht hk _ (by simp))))
  | _, _, _, _, _, _, .comma (a := x) (b := y) ha hb, hc, hg, ht => by
    have hk : C.kidsOf (.comma x y) = some [x] := rfl
    obtain ⟨-, hes, hseq⟩ := ge_node hg hk
    obtain ⟨hca, hcb⟩ := nil_of_append_nil hc
    exact unfold_cu hk (cu_comma (LowRAt.catchUp₀ hA hE ha hca (hes _ (by simp)) (srcT_kids ht hk _ (by simp)))
      (LowRAt.catchUp₀ hA hE hb hcb (hseq _ (by simp [seqRest])) (srcT_seqRest ht _ (by simp [seqRest]))))
  | _, _, _, _, _, _, .unreachable (nm := nm) (fe := fe), _, _, _ => by
    have hk : C.kidsOf (.builtin .unreachable ⟨[]⟩ nm fe) = some [] := rfl
    exact unfold_cu hk
      (.inr ⟨fun x => x, _, _, IsCtx.id, .refl, .inl (.inl ⟨⟨by simp, trivial⟩, fun ⟨_, _, h⟩ => by
        cases h with
        | pendLift _ hi => simp at hi⟩)⟩)
  | _, _, _, _, _, _, .fconst32 hs, _, _, _ => fconst_cu hA.LT hA.T hs rfl
  | _, _, _, _, _, _, .fconst64 hs, _, _, _ => fconst_cu hA.LT hA.T hs rfl
  | _, _, _, _, _, _, .fltConv .., hc, _, _ | _, _, _, _, _, _, .fneg .., hc, _, _
  | _, _, _, _, _, _, .farith .., hc, _, _ | _, _, _, _, _, _, .fcmp .., hc, _, _
  | _, _, _, _, _, _, .fcompound .., hc, _, _ | _, _, _, _, _, _, .fincDec .., hc, _, _
  | _, _, _, _, _, _, .load .., hc, _, _ | _, _, _, _, _, _, .ptrToInt .., hc, _, _
  | _, _, _, _, _, _, .intToPtr .., hc, _, _ | _, _, _, _, _, _, .convInt .., hc, _, _
  | _, _, _, _, _, _, .unary .., hc, _, _ | _, _, _, _, _, _, .logNot .., hc, _, _
  | _, _, _, _, _, _, .toBool .., hc, _, _ | _, _, _, _, _, _, .builtin .., hc, _, _
  | _, _, _, _, _, _, .arith .., hc, _, _ | _, _, _, _, _, _, .cmpPtr .., hc, _, _
  | _, _, _, _, _, _, .cmpInt .., hc, _, _ | _, _, _, _, _, _, .ptrDiff .., hc, _, _
  | _, _, _, _, _, _, .logAnd .., hc, _, _ | _, _, _, _, _, _, .logOr .., hc, _, _
  | _, _, _, _, _, _, .condVoid .., hc, _, _ | _, _, _, _, _, _, .condVal .., hc, _, _
  | _, _, _, _, _, _, .assign .., hc, _, _ | _, _, _, _, _, _, .compound .., hc, _, _
  | _, _, _, _, _, _, .ptrCompound .., hc, _, _ | _, _, _, _, _, _, .incDec .., hc, _, _
  | _, _, _, _, _, _, .ptrIncDec .., hc, _, _ | _, _, _, _, _, _, .callVoid .., hc, _, _
  | _, _, _, _, _, _, .vload .., hc, _, _ | _, _, _, _, _, _, .vassign .., hc, _, _
  | _, _, _, _, _, _, .vcompound .., hc, _, _ | _, _, _, _, _, _, .vptrCompound .., hc, _, _
  | _, _, _, _, _, _, .vincDec .., hc, _, _ | _, _, _, _, _, _, .vptrIncDec .., hc, _, _
  | _, _, _, _, _, _, .callVal .., hc, _, _ | _, _, _, _, _, _, .trap, hc, _, _
  | _, _, _, _, _, _, .assignAgg .., hc, _, _ => by simp at hc
  | _, _, _, _, _, _, .aload .., hc, _, _ | _, _, _, _, _, _, .astore .., hc, _, _
  | _, _, _, _, _, _, .axchg .., hc, _, _ | _, _, _, _, _, _, .armwOld .., hc, _, _
  | _, _, _, _, _, _, .armwNew .., hc, _, _ | _, _, _, _, _, _, .afence, hc, _, _
  | _, _, _, _, _, _, .asfence, hc, _, _ => by simp at hc
  | _, _, _, _, _, _, .bfload .., hc, _, _ | _, _, _, _, _, _, .bfassign .., hc, _, _
  | _, _, _, _, _, _, .bfcompound .., hc, _, _ | _, _, _, _, _, _, .bfincDec .., hc, _, _ => by simp at hc
  | _, _, _, _, _, _, .ptrAdd _ _ hx, hc, _, _ => by cases hx <;> simp at hc
  -- `sizeof` of a variable length array type: no code of its own; C
  -- unfolds it (`Red.vmUnfold`) and catches up on its size operand.
  | _, _, _, _, _, _, .vlaSizeof (t := t) (sz := sz) h, hc, hg, ht => by
    have hk : C.vmKids (.vlaSizeof t sz) = some [sz] := rfl
    exact CU.pre (.single (RStep.red (C.Red.vmUnfold hk))) (cu_vlaSizeof
      (LowRAt.catchUp₀ hA hE h hc (ge_vm hg hk _ (by simp)) (srcT_vmKids_kids ht hk _ (by simp))))
  | _, _, _, _, _, _, .vmPtrAdd .., hc, _, _ | _, _, _, _, _, _, .vmPtrDiff .., hc, _, _
  | _, _, _, _, _, _, .vmPtrCompound .., hc, _, _ | _, _, _, _, _, _, .vmPtrIncDec .., hc, _, _
  | _, _, _, _, _, _, .vlaBoundExpr .., hc, _, _ => by simp at hc
  | _, _, _, _, _, _, .overflow .., hc, _, _ => by simp [Overflow.code] at hc
  | _, _, _, _, _, _, .memcpy .., hc, _, _ => by simp at hc
  | _, _, _, _, _, _, .vaStart .., hc, _, _ | _, _, _, _, _, _, .vaEnd .., hc, _, _
  | _, _, _, _, _, _, .vaCopy .., hc, _, _
  | _, _, _, _, _, _, .vaArg .., hc, _, _ => by simp at hc
  | _, _, _, _, _, _, .memcpyLen (e := e) (v := v) hv, _, hg, _ => by
    obtain ⟨hsl, h0, h1⟩ := memcpyLen_spec hv
    have hvr := memcpyLen_valR (G := G) (ρ := ρ) h0 h1
    obtain ⟨nd, ty, c, l⟩ := e
    change Frontend.Slice.QualType.slice? X.P.enums ty = _ at hsl
    obtain ⟨-, hsh⟩ := memcpyLen_shape hv
    rcases hsh with rfl | ⟨t, n, e, rfl, rfl⟩ | ⟨k, ity, ic, il, cf, fe, rp, rfl, hkk⟩
    · exact .inl ⟨_, _, .single (RStep.red C.Red.intConst), hvr⟩
    · exact .inl ⟨_, _, .single (RStep.red C.Red.sizeofType), hvr⟩
    · have hk : C.kidsOf (.conv k (.mk (.intConst v) ity ic il) cf fe []) = some [.mk (.intConst v) ity ic il] := rfl
      obtain ⟨hn, -, -⟩ := ge_node hg hk
      refine unfold_cu hk (CU.node1 (nodeOK_slice hn (fun _ _ _ _ h => by cases h) (fun _ _ h => by cases h)
          (not_aggOK_conv (by rcases hkk with rfl | rfl <;> simp)) (not_volOK_conv (by rcases hkk with rfl | rfl <;> simp)))
        (.inl ⟨_, _, .single (RStep.red C.Red.intConst), hvr⟩) fun w fp r' m' hw hr => ?_)
      obtain rfl : w = .int v := Option.some.inj (hw.1.symm.trans hvr.1)
      obtain ⟨t, qs, wr, rfl, -, hct⟩ := slice_ty hsl
      cases hr with
      | conv hc =>
        cases hc with
        | int _ _ hdst =>
          refine ⟨rfl, _, _, rfl, ?_⟩
          simp only [QualType.ty] at hdst
          have hk₂ : C.intKindIn (L.enums a.unit) t = some .ulong := by
            rcases ctype_slice hct with ⟨k', -, (rfl | ⟨e', rfl, he'⟩), hτ⟩ | ⟨_, _, -, hτ⟩
            · cases hτ; rfl
            · cases hτ; rw [hA.enums]; simp [C.intKindIn, Frontend.Slice.enumSliceKind?_enumKind he']
            · cases hτ
          have hk₂' := hk₂.symm.trans ((prog_enums L a.unit).symm ▸ hdst)
          cases hk₂'
          have : C.convInt L.target .ulong v = v := by
            have hs : Target.x86_64_linux.isSigned .ulong = false := rfl
            have hw : Target.x86_64_linux.intWidth .ulong = 64 := rfl
            rw [hA.LT]
            simp only [C.convInt, hs, hw, C.wrapU, reduceCtorEq, ite_false, Bool.false_eq_true]
            exact Int.emod_eq_of_lt h0 (by omega)
          rw [this]; exact hvr
        | intToFlt _ _ _ hdst | fltToFlt _ _ _ hdst | wideToFlt _ _ _ hdst =>
          simp only [QualType.ty] at hdst; subst hdst; simp [Frontend.Slice.CType.slice?] at hct
        | fltToInt _ _ _ _ _ _ hf | fltToWide _ _ _ _ _ hf => revert hf; cases ‹C.FFmt› <;> simp [C.fltToInt]
        | intToCplx _ _ _ hdst | fltToCplx _ _ _ hdst | wideToCplx _ _ _ hdst =>
          simp only [QualType.ty] at hdst; subst hdst; simp [Frontend.Slice.CType.slice?] at hct
        | cplxToCplx _ _ _ _ _ hre | cplxToFlt _ _ _ _ _ hre | cplxToInt _ _ _ _ _ _ hre
        | cplxToWide _ _ _ _ _ hre => simp [C.cplxRe] at hre
        | toBoolEnum _ _ hd hek =>
          simp only [QualType.ty] at hd; subst hd
          rcases ctype_slice hct with ⟨_, -, (h | ⟨_, h, he'⟩), hτ⟩ | ⟨_, _, h, -⟩ <;> cases h
          cases hτ
          have h' := Frontend.Slice.enumSliceKind?_enumKind he'
          rw [← hA.enums] at h'
          rw [prog_enums] at hek
          exact absurd (h'.symm.trans hek) (by simp)
        | _ => rcases hkk with h | h <;> cases h
      | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
      | _ => simp_all

/-- A source designator whose lowering emits no code. -/
private theorem LowLAt.catchUp₀ (hA : AtomR X G L a) (hE : X.P.enums = Y.P.enums) :
    ∀ {fl e n code p n'}, LowLAt X fl e n code p n' → code = [] → GEAt L a bf e → SrcTAt Y ⟨fl, vo, va, am, mem⟩ e bf → CUL L a G ρ (.src e) m p
  | _, _, _, _, _, _, .local hs, _, hg, _ => by
    cases hg with
    | localVar hb =>
      obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 hb
      refine .inl ⟨_, _, .single (RStep.red (C.Red.localVar hb)), ?_⟩
      simp [Expr.eval, hA.slot _ _ hs, hb]
    | node hk => simp [C.kidsOf] at hk
    | vm hk => simp [C.vmKids] at hk
  | _, _, _, _, _, _, .global hl, _, hg, _ => by
    cases hg with
    | globalVar hb =>
      obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 hb
      refine .inl ⟨_, _, .single (RStep.red (C.Red.globalVar hb)), ?_⟩
      simp [Expr.eval, hA.sym _ _ hl, hb]
    | node hk => simp [C.kidsOf] at hk
    | vm hk => simp [C.vmKids] at hk
  | _, _, _, _, _, _, .str hn hs, _, hg, _ => by
    cases hg with
    | stringLit hb =>
      obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 hb
      refine .inl ⟨_, _, .single (RStep.red (C.Red.stringLit hb)), ?_⟩
      simp [Expr.eval, hA.str _ hn hs, hb]
    | node hk => simp [C.kidsOf] at hk
    | vm hk => simp [C.vmKids] at hk
  | _, _, _, _, _, _, .deref (e := e) (sb := sb) h, hc, hg, ht => by
    have hk : C.kidsOf (.deref e sb) = some [e] := rfl
    obtain ⟨hn, hes, -⟩ := ge_node hg hk
    exact unfold_cul hk (cu_deref (nodeOK_slice hn (fun _ _ _ _ h => by cases h) (fun _ _ h => by cases h))
      (LowRAt.catchUp₀ hA hE h hc (hes _ (by simp)) (srcT_kids ht hk _ (by simp))))
  | _, _, _, _, _, _, .member .., hc, _, _ => by simp at hc
end

/-- `LowRAt.catchUp₀` over any flags. -/
theorem LowRAt.catchUp {F : Progress.Flags} {bf : Bool} (hA : AtomR X G L a) (hE : X.P.enums = Y.P.enums) {e n code r n'}
    (h : LowRAt X F.fl e n code r n') (hc : code = []) (hg : GEAt L a bf e) (ht : SrcTAt Y F e bf) : CU L a G ρ (.src e) m r := by
  obtain ⟨fl, vo, va, am, mem⟩ := F; exact LowRAt.catchUp₀ hA hE h hc hg ht

/-- `LowLAt.catchUp₀` over any flags. -/
theorem LowLAt.catchUp {F : Progress.Flags} {bf : Bool} (hA : AtomR X G L a) (hE : X.P.enums = Y.P.enums) {e n code p n'}
    (h : LowLAt X F.fl e n code p n') (hc : code = []) (hg : GEAt L a bf e) (ht : SrcTAt Y F e bf) : CUL L a G ρ (.src e) m p := by
  obtain ⟨fl, vo, va, am, mem⟩ := F; exact LowLAt.catchUp₀ hA hE h hc hg ht

end

/-! ### Catching up on operands in mid-evaluation -/

section
variable {X : ECtx} {Y : Typed.Ctx} {m₀ : C.Mem} {va am bf mem : Bool}

private theorem kid1₀ {am bf mem : Bool} {vo va : Bool} {fl : Bool} {n ty k} (hg : GRAt L a bf (.op n ty [k])) (ht : TRAt Y ⟨fl, vo, va, am, mem⟩ (.op n ty [k]) bf)
    (hnb : bf = true → ∀ x c i, n ≠ .bitField x c i := by bf_nb_tac) :
    NodeOK L.target (L.comps a.unit) (L.enums a.unit) n ty ∧ GRAt L a bf k ∧ TRAt Y ⟨fl, vo, va, am, mem⟩ k bf :=
  ⟨(gr_op hg hnb).1, gr_kid' hg (by simp), (tr_op ht).2 k (by simp)⟩

set_option maxHeartbeats 400000 in
mutual
/-- An operand whose remaining lowered code is empty: C catches up. -/
private theorem MRAt.catchUp₀ (hA : AtomR X G L a) (hE : X.P.enums = Y.P.enums) :
    ∀ {fl k n code r n'}, MRAt X G ρ m₀ fl k n code r n' → code = [] → GRAt L a bf k → TRAt Y ⟨fl, vo, va, am, mem⟩ k bf → CU L a G ρ k m r
  | _, _, _, _, _, _, .src h, hc, hg, ht => LowRAt.catchUp₀ hA hE h hc (gr_src hg) (tr_src ht)
  | _, _, _, _, _, _, .val hv _ _, _, _, _ => .inl ⟨_, _, .refl, hv⟩
  | _, _, _, _, _, _, .trap, hc, _, _ => by simp at hc
  | _, _, _, _, _, _, .arrayDecay h, hc, hg, ht => by
    obtain ⟨hn, hg', ht'⟩ := kid1₀ hg ht
    exact cu_arrayDecay (nodeOK_slice hn (fun _ _ _ _ h => by cases h) (fun _ _ h => by cases h)) (MLAt.catchUp₀ hA hE h hc hg' ht')
  | _, _, _, _, _, _, .funDecay h, hc, hg, ht => by
    obtain ⟨hn, hg', ht'⟩ := kid1₀ hg ht
    exact cu_funDecay (nodeOK_slice hn (fun _ _ _ _ h => by cases h) (fun _ _ h => by cases h)) (MLAt.catchUp₀ hA hE h hc hg' ht')
  | _, _, _, _, _, _, .addrOf h, hc, hg, ht => by
    obtain ⟨hn, hg', ht'⟩ := kid1₀ hg ht
    exact cu_addrOf (nodeOK_slice hn (fun _ _ _ _ h => by cases h) (fun _ _ h => by cases h)) (MLAt.catchUp₀ hA hE h hc hg' ht')
  | _, _, _, _, _, _, .toVoid h, hc, hg, ht => by
    obtain ⟨hn, hg', ht'⟩ := kid1₀ hg ht
    exact cu_toVoid (nodeOK_slice hn (fun _ _ _ _ h => by cases h) (fun _ _ h => by cases h)) (MRAt.catchUp₀ hA hE h hc hg' ht')
  | _, _, _, _, _, _, .nullPtr h hr, hc, hg, ht => by
    obtain ⟨hn, hg', ht'⟩ := kid1₀ hg ht
    exact cu_nullPtr (nodeOK_slice hn (fun _ _ _ _ h => by cases h) (fun _ _ h => by cases h)) (MRAt.catchUp₀ hA hE h hc hg' ht') hr
  | _, _, _, _, _, _, .nullKeep h, hc, hg, ht => by
    obtain ⟨hn, hg', ht'⟩ := kid1₀ hg ht
    exact cu_nullKeep (nodeOK_slice hn (fun _ _ _ _ h => by cases h) (fun _ _ h => by cases h)) (MRAt.catchUp₀ hA hE h hc hg' ht')
  | _, _, _, _, _, _, .ptrPtr h, hc, hg, ht => by
    obtain ⟨hn, hg', ht'⟩ := kid1₀ hg ht
    exact cu_ptrPtr (nodeOK_slice hn (fun _ _ _ _ h => by cases h) (fun _ _ h => by cases h)) (MRAt.catchUp₀ hA hE h hc hg' ht')
  | _, _, _, _, _, _, .convPtr hck h hs, hc, hg, ht => by
    obtain ⟨hn, hg', ht'⟩ := kid1₀ hg ht
    have hn' := nodeOK_slice hn (fun _ _ _ _ h => by cases h) (fun _ _ h => by cases h)
      (not_aggOK_conv (by rcases hck with rfl | rfl | rfl | rfl | rfl <;> simp))
      (not_volOK_conv (by rcases hck with rfl | rfl | rfl | rfl | rfl <;> simp))
    have hs := styOf?_unflag hs (fun _ h => by cases h)
    obtain rfl := convPtr_cast hck hn' hs
    exact cu_castPtr hn' (ptr_of_styOf hs) (MRAt.catchUp₀ hA hE h hc hg' ht')
  | _, _, _, _, _, _, .comma (b := y) ha hb, hc, hg, ht => by
    obtain ⟨hca, hcb⟩ := nil_of_append_nil hc
    obtain ⟨-, hg', ht'⟩ := kid1₀ hg ht
    obtain ⟨⟨c, l, hst⟩, -⟩ := tr_op ht
    exact cu_comma (MRAt.catchUp₀ hA hE ha hca hg' ht')
      (LowRAt.catchUp₀ hA hE hb hcb ((gr_op hg).2.1 y (by simp [seqRest])) (srcT_seqRest hst y (by simp [seqRest])))
  | _, _, _, _, _, _, .commaRight _ hb, hc, hg, ht =>
    CU.seqd (.inr ⟨_, _, rfl⟩) (MRAt.catchUp₀ hA hE hb hc (gr_seqd hg) (tr_seqd ht)) fun _ h => h
  | _, _, _, _, _, _, .condVoidRight _ _ _ hb, hc, hg, ht =>
    CU.seqd (.inl ⟨_, _, _, rfl⟩) (MRAt.catchUp₀ hA hE hb hc (gr_seqd hg) (tr_seqd ht)) fun _ h => h
  | _, _, _, _, _, _, .valSet .., hc, _, _ | _, _, _, _, _, _, .load .., hc, _, _
  | _, _, _, _, _, _, .ptrToInt .., hc, _, _ | _, _, _, _, _, _, .intToPtr .., hc, _, _
  | _, _, _, _, _, _, .convInt .., hc, _, _ | _, _, _, _, _, _, .unary .., hc, _, _
  | _, _, _, _, _, _, .builtin .., hc, _, _
  | _, _, _, _, _, _, .logNot .., hc, _, _ | _, _, _, _, _, _, .logNotReady .., hc, _, _
  | _, _, _, _, _, _, .toBool .., hc, _, _ | _, _, _, _, _, _, .toBoolReady .., hc, _, _
  | _, _, _, _, _, _, .arith .., hc, _, _ | _, _, _, _, _, _, .cmpPtr .., hc, _, _
  | _, _, _, _, _, _, .cmpInt .., hc, _, _ | _, _, _, _, _, _, .ptrDiff .., hc, _, _
  | _, _, _, _, _, _, .logAnd .., hc, _, _ | _, _, _, _, _, _, .logAndReady .., hc, _, _
  | _, _, _, _, _, _, .logOr .., hc, _, _ | _, _, _, _, _, _, .logOrReady .., hc, _, _
  | _, _, _, _, _, _, .logRight .., hc, _, _
  | _, _, _, _, _, _, .condVoid .., hc, _, _ | _, _, _, _, _, _, .condVoidReady .., hc, _, _
  | _, _, _, _, _, _, .condVal .., hc, _, _ | _, _, _, _, _, _, .condValReady .., hc, _, _
  | _, _, _, _, _, _, .condValRight .., hc, _, _
  | _, _, _, _, _, _, .assign .., hc, _, _ | _, _, _, _, _, _, .compound .., hc, _, _
  | _, _, _, _, _, _, .vload .., hc, _, _ | _, _, _, _, _, _, .vassign .., hc, _, _
  | _, _, _, _, _, _, .aload .., hc, _, _ | _, _, _, _, _, _, .astore .., hc, _, _
  | _, _, _, _, _, _, .axchg .., hc, _, _ | _, _, _, _, _, _, .armwOld .., hc, _, _
  | _, _, _, _, _, _, .armwNew .., hc, _, _ | _, _, _, _, _, _, .afence, hc, _, _
  | _, _, _, _, _, _, .asfence, hc, _, _
  | _, _, _, _, _, _, .ptrCompound .., hc, _, _ | _, _, _, _, _, _, .incDec .., hc, _, _
  | _, _, _, _, _, _, .ptrIncDec .., hc, _, _ | _, _, _, _, _, _, .callVoid .., hc, _, _
  | _, _, _, _, _, _, .callVal .., hc, _, _ | _, _, _, _, _, _, .ovfTail .., hc, _, _
  | _, _, _, _, _, _, .armwOldArm .., hc, _, _ | _, _, _, _, _, _, .armwNewArm .., hc, _, _ => by simp at hc
  | _, _, _, _, _, _, .valSets hs .., hc, _, _ => by subst hc; cases hs
  | _, _, _, _, _, _, .valBfRead .., hc, _, _ => by cases hc
  | _, _, _, _, _, _, .bfload .., hc, _, _ | _, _, _, _, _, _, .bfassign .., hc, _, _
  | _, _, _, _, _, _, .bfcompound .., hc, _, _ | _, _, _, _, _, _, .bfincDec .., hc, _, _ => by simp at hc
  | _, _, _, _, _, _, .memcpy .., hc, _, _ => by simp at hc
  | _, _, _, _, _, _, .vaStart .., hc, _, _ | _, _, _, _, _, _, .vaEnd .., hc, _, _
  | _, _, _, _, _, _, .vaCopy .., hc, _, _
  | _, _, _, _, _, _, .vaArg .., hc, _, _ => by simp at hc
  | _, _, _, _, _, _, .assignAgg .., hc, _, _ | _, _, _, _, _, _, .assignAggOp .., hc, _, _ => by simp at hc
  | _, _, _, _, _, _, .fltConv .., hc, _, _ | _, _, _, _, _, _, .fneg .., hc, _, _
  | _, _, _, _, _, _, .farith .., hc, _, _ | _, _, _, _, _, _, .fcmp .., hc, _, _
  | _, _, _, _, _, _, .fcompound .., hc, _, _ | _, _, _, _, _, _, .fincDec .., hc, _, _ => by simp at hc
  | _, _, _, _, _, _, .overflow .., hc, _, _ => by simp [Overflow.code] at hc
  | _, _, _, _, _, _, .ptrAdd _ _ _ hx _, hc, _, _ => by cases hx <;> simp at hc
  | _, _, _, _, _, _, .ptrAddTail _ _ _ hx _ _ _, hc, _, _ => by cases hx <;> simp at hc
  | _, _, _, _, _, _, .vmPtrAdd .., hc, _, _ | _, _, _, _, _, _, .vmPtrAddSz .., hc, _, _
  | _, _, _, _, _, _, .vmPtrDiff .., hc, _, _ | _, _, _, _, _, _, .vmPtrDiffSz .., hc, _, _
  | _, _, _, _, _, _, .vmPtrCompound .., hc, _, _ | _, _, _, _, _, _, .vmPtrCompoundSz .., hc, _, _
  | _, _, _, _, _, _, .vmPtrIncDec .., hc, _, _ | _, _, _, _, _, _, .vmPtrIncDecSz .., hc, _, _
  | _, _, _, _, _, _, .vlaBound .., hc, _, _ => by simp at hc
  | _, _, _, _, _, _, .vlaBoundRight _ hb, hc, hg, ht =>
    CU.vlaBoundR (MRAt.catchUp₀ hA hE hb hc (gr_seqd hg) (tr_seqd ht))
  | _, _, _, _, _, _, .vlaSizeof h, hc, hg, ht => by
    obtain ⟨-, hg', ht'⟩ := kid1₀ hg ht
    exact cu_vlaSizeof (MRAt.catchUp₀ hA hE h hc hg' ht')

/-- A designator whose remaining lowered code is empty: C catches up. -/
private theorem MLAt.catchUp₀ (hA : AtomR X G L a) (hE : X.P.enums = Y.P.enums) :
    ∀ {fl k n code p n'}, MLAt X G ρ m₀ fl k n code p n' → code = [] → GRAt L a bf k → TRAt Y ⟨fl, vo, va, am, mem⟩ k bf → CUL L a G ρ k m p
  | _, _, _, _, _, _, .src h, hc, hg, ht => LowLAt.catchUp₀ hA hE h hc (gr_src hg) (tr_src ht)
  | _, _, _, _, _, _, .loc hp _ _, _, _, _ => .inl ⟨_, _, .refl, hp⟩
  | _, _, _, _, _, _, .deref h, hc, hg, ht => by
    obtain ⟨hn, hg', ht'⟩ := kid1₀ hg ht
    exact cu_deref (nodeOK_slice hn (fun _ _ _ _ h => by cases h) (fun _ _ h => by cases h)) (MRAt.catchUp₀ hA hE h hc hg' ht')
  | _, _, _, _, _, _, .member .., hc, _, _ => by simp at hc
end


/-- `kid1₀` over any flags. -/
theorem kid1 {F : Progress.Flags} {bf : Bool} {n ty k} (hg : GRAt L a bf (.op n ty [k])) (ht : TRAt Y F (.op n ty [k]) bf)
    (hnb : bf = true → ∀ x c i, n ≠ .bitField x c i := by bf_nb_tac) :
    NodeOK L.target (L.comps a.unit) (L.enums a.unit) n ty ∧ GRAt L a bf k ∧ TRAt Y F k bf := by
  obtain ⟨fl, vo, va, am, mem⟩ := F; exact kid1₀ hg ht hnb

/-- `MRAt.catchUp₀` over any flags. -/
theorem MRAt.catchUp {F : Progress.Flags} {bf : Bool} (hA : AtomR X G L a) (hE : X.P.enums = Y.P.enums) {k n code r n'}
    (h : MRAt X G ρ m₀ F.fl k n code r n') (hc : code = []) (hg : GRAt L a bf k) (ht : TRAt Y F k bf) : CU L a G ρ k m r := by
  obtain ⟨fl, vo, va, am, mem⟩ := F; exact MRAt.catchUp₀ hA hE h hc hg ht

/-- `MLAt.catchUp₀` over any flags. -/
theorem MLAt.catchUp {F : Progress.Flags} {bf : Bool} (hA : AtomR X G L a) (hE : X.P.enums = Y.P.enums) {k n code p n'}
    (h : MLAt X G ρ m₀ F.fl k n code p n') (hc : code = []) (hg : GRAt L a bf k) (ht : TRAt Y F k bf) : CUL L a G ρ k m p := by
  obtain ⟨fl, vo, va, am, mem⟩ := F; exact MLAt.catchUp₀ hA hE h hc hg ht

end

end


/-! ### Catching up, as steps of C's states -/

section
variable {L : C.Linked} {E : C.EnvSpec} {a : C.Act} {G : Cfg.Ctx} {ρ : Cfg.Temps} {m : C.Mem}

/-- An operand C catches up on, at an evaluable position `K`: the
expression state silently reaches the state with its value there, or
silently goes wrong. -/
theorem CU.run {K : C.RExpr → C.RExpr} (hK : IsCtx K) {k : C.RExpr} {r : Option AExpr} {c : C.ExprCont}
    {kk : C.Cont} {stk : List C.Frame} {log : List C.Event} (h : CU L a G ρ k m r) :
    (∃ v fp, ValR G ρ v r ∧
      VerifiedCC.Sem.Star (C.openLTS L E) (.expr (K k) c kk a stk m, log) [] (.expr (K (.val v fp)) c kk a stk m, log)) ∨
    VerifiedCC.Sem.SilentBad (C.openLTS L E) (.expr (K k) c kk a stk m, log) := by
  rcases h with ⟨v, fp, hs, hv⟩ | ⟨K', r', m₁, hK', hs, hw⟩
  · rcases (hs.ctx hK).star (E := E) (c := c) (k := kk) (stk := stk) (log := log) with h | h
    · exact .inl ⟨v, fp, hv, h⟩
    · exact .inr h
  · exact .inr (silentBad_of_redWrong (hK.comp hK') (hs.ctx hK) hw)

/-- The same for a designator. -/
theorem CUL.run {K : C.RExpr → C.RExpr} (hK : IsCtx K) {k : C.RExpr} {p : Expr .ptr} {c : C.ExprCont}
    {kk : C.Cont} {stk : List C.Frame} {log : List C.Event} (h : CUL L a G ρ k m p) :
    (∃ q fp, p.eval G ρ = some (.ptr q) ∧
      VerifiedCC.Sem.Star (C.openLTS L E) (.expr (K k) c kk a stk m, log) [] (.expr (K (.loc q fp)) c kk a stk m, log)) ∨
    VerifiedCC.Sem.SilentBad (C.openLTS L E) (.expr (K k) c kk a stk m, log) := by
  rcases h with ⟨q, fp, hs, hq⟩ | ⟨K', r', m₁, hK', hs, hw⟩
  · rcases (hs.ctx hK).star (E := E) (c := c) (k := kk) (stk := stk) (log := log) with h | h
    · exact .inl ⟨q, fp, hq, h⟩
    · exact .inr h
  · exact .inr (silentBad_of_redWrong (hK.comp hK') (hs.ctx hK) hw)

end

end VerifiedCC.Proof.Lower
