/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.NautyCanonIO.Program
import TrackerTheorems.VCG.HeapOp
import TrackerTheorems.VCG.FreeFrame

/-!
# `&&` and `||` with an operand reading through heap pointers, on nauty's conditions

The conditions of four nauty statements, as the frontend gives them
(`TrackerTheorems.NautyCanonIO.nauty`, `naugraph`, the programs the nauty
theorems are about), each with one operand reading through a pointer cell
(`HCells`: a cell holding a pointer to a live block, a `malloc`'d one or
not) and one pure operand:

* nauty.c:771 (`othernode0`), `eqlev_first == level - 1 && code == firstcode[level]`:
  the right operand reads through the static `firstcode`, which `DYNALLOC1`
  sets to `malloc`'s pointer, possibly ambiguous (`b771`);
* nauty.c:975 (`processnode`), `code != 0 && level > stats->maxlevel`: the
  right operand reads a member through the static pointer `stats`
  (`b975`), which holds the address of the caller's `statsblk` (an
  automatic object of `canonio`'s, not a heap block). Its value in the
  view is a premise here (a077's member reads);
* naugraph.c:239 (`refine`), `ISELEMENT(active,cell1) || c2-cell1 >= cell2-c1`,
  `ISELEMENT` the multi-word `ISELEMENT0`: the left operand reads through
  the parameter `active` and the table `bit` (`a239`);
* naugraph.c:396 (`refine1`), the same with `ISELEMENT1` (`a396`).

Each `condAt` finds the condition by its function's symbol and its source
line, and `cond*_eq` checks the operand reading through the heap pointer,
node by node, the source positions and the other operand left free.
`hfrag*` puts it in the engine's fragment (`HFrag`), and `op*` composes
the operator's rule: `andPureHeap` is `reach_vcg_andG` of
`OpReach.vcg_pure` and `OpReach.heap`, `orHeapPure` is `reach_vcg_orG` of
`OpReach.vcg_heap` and `OpReach.pure`. The operand C may skip (C17
6.5.13p4, 6.5.14p4) is asked for only when it is evaluated. The
`*_skip` regressions run each operator with the skipped operand
unconstrained, for any other operand of the pinned shape whose value
skips it (a left operand of value `0` for `&&`, a heap read true in the
view for `||`); `cond*_eq` specializes them to the pinned conditions.

`firstcode_amb` states, on the memory, conditions under which the
right operand of nauty.c:771 has no value there (`pureVal` is `none`:
`firstcode`'s cell holds a raw ambiguous pointer whose class has no
choice yet, so the addition `firstcode + level` has no pointer) and has
one in the view; its docstring lists the conditions on the cell and the array, the
theorem's other premises being that `firstcode` resolves, is not
`volatile`, the layouts of `short` and `short *`, and that `level` and
`code` read. It is not a claim about a particular run of nauty.
`comma771_amb` runs `(0, code == firstcode[level])` under the same
conditions by `OpReach.commaHeap`, the right operand of a comma reading
through the ambiguous cell.
-/

namespace VerifiedCC.Logic.VCG.Examples.HeapOpEx

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast TrackerTheorems.Run

/-! ### The operator rules with a pure operand and a heap operand -/

section
variable {L : Linked} {E' : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop} {a : Act}

/-- **`A && B`, `A` pure and `B` reading through the cells `E`**, over the
frame: `0` when `A` is `0`, the memory unchanged; otherwise `B`'s truth
in the view, in a real memory of the run (`HInv`). The trace is
unchanged. `B`'s cells and value are asked for only when `A` is not `0`:
a skipped `B` (C17 6.5.13p4) needs neither. -/
theorem andPureHeap (hIK : IKeep I K) {A B : Ast.Expr} {ty : QualType} {cat : ValueCat} {l : SrcPos}
    {E : List HCell} (hf : HFrag B) {Pre : Mem → List Event → Prop}
    (hA : ∀ M log, Pre M log → (pureVal ⟨L, a⟩ M A).isSome)
    (hB : ∀ M log x, Pre M log → pureVal ⟨L, a⟩ M A = some x → x ≠ 0 →
      HCells M E ∧ (pureVal ⟨L, a⟩ (hview M E) B).isSome) :
    OpReach L E' I W Q a (.mk (.logAnd A B) ty cat l) (fun M log => (∃ m₀' S', FrB true L m₀' a S' M) ∧ Pre M log)
      fun r ps M' log' => ps = [] ∧ (∃ m₀' S', FrB true L m₀' a S' M') ∧ ∃ M x, Pre M log' ∧
        pureVal ⟨L, a⟩ M A = some x ∧ ((x = 0 ∧ M' = M ∧ r = 0) ∨
          (x ≠ 0 ∧ HInv M E M' ∧ ∃ y, pureVal ⟨L, a⟩ (hview M E) B = some y ∧ r = if y ≠ 0 then 1 else 0)) := by
  refine (reach_vcg_andG (ty := ty) (cat := cat) (l := l)
    (PB := fun M log y ps MB log' => ps = [] ∧ (∃ m₀' S', FrB true L m₀' a S' MB) ∧ HInv M E MB ∧ log' = log ∧
      pureVal ⟨L, a⟩ (hview M E) B = some y)
    hIK (OpReach.vcg_pure hIK hA) (fun _ _ _ _ h => ⟨h.1, h.2.1⟩) (fun z M log hPA hz => ?_)
    (fun _ _ _ _ _ _ h => ⟨h.1, h.2.1⟩)).mono ?_
  · obtain ⟨-, ⟨m₀', S', hF⟩, hpre, hx⟩ := hPA
    refine (OpReach.heap (E := E) (Pre := fun M' log' => M' = M ∧ log' = log) hIK hf fun M' log' h => ?_).mono ?_
    · obtain ⟨rfl, rfl⟩ := h; exact hB _ _ _ hpre hx hz
    · rintro y ps MB log' ⟨rfl, M₀, ⟨rfl, rfl⟩, hI, hy⟩
      obtain ⟨m₀'', hF', -⟩ := hF.heapInv hI
      exact ⟨rfl, ⟨m₀'', S', hF'⟩, hI, rfl, hy⟩
  · rintro r ps M' log' ⟨rfl, hF, (⟨⟨-, -, hpre, hx⟩, rfl⟩ | ⟨z, M₁, log₁, y, ⟨-, -, hpre, hx⟩, hz, hPB, rfl⟩)⟩
    · exact ⟨rfl, hF, M', 0, hpre, hx, .inl ⟨rfl, rfl, rfl⟩⟩
    · obtain ⟨-, -, hI, rfl, hy⟩ := hPB
      exact ⟨rfl, hF, M₁, z, hpre, hx, .inr ⟨hz, hI, y, hy, rfl⟩⟩

/-- **`A || B`, `A` reading through the cells `E` and `B` pure**, over the
frame: `1` when `A` is true in the view; otherwise `B`'s truth in the real
memory of the run `A` ends in. The trace is unchanged. `B`'s value is
asked for only when `A` is `0` in the view: a skipped `B` (C17 6.5.14p4)
needs none. -/
theorem orHeapPure (hIK : IKeep I K) {A B : Ast.Expr} {ty : QualType} {cat : ValueCat} {l : SrcPos}
    {E : List HCell} (hf : HFrag A) {Pre : Mem → List Event → Prop}
    (hA : ∀ M log, Pre M log → HCells M E ∧ (pureVal ⟨L, a⟩ (hview M E) A).isSome)
    (hB : ∀ M log M', Pre M log → HInv M E M' → pureVal ⟨L, a⟩ (hview M E) A = some 0 →
      (pureVal ⟨L, a⟩ M' B).isSome) :
    OpReach L E' I W Q a (.mk (.logOr A B) ty cat l) (fun M log => (∃ m₀' S', FrB true L m₀' a S' M) ∧ Pre M log)
      fun r ps M' log' => ps = [] ∧ (∃ m₀' S', FrB true L m₀' a S' M') ∧ ∃ M x, Pre M log' ∧ HInv M E M' ∧
        pureVal ⟨L, a⟩ (hview M E) A = some x ∧ ((x ≠ 0 ∧ r = 1) ∨
          (x = 0 ∧ ∃ y, pureVal ⟨L, a⟩ M' B = some y ∧ r = if y ≠ 0 then 1 else 0)) := by
  refine (reach_vcg_orG (ty := ty) (cat := cat) (l := l)
    (PB := fun M log y ps MB log' => ps = [] ∧ (∃ m₀' S', FrB true L m₀' a S' MB) ∧ MB = M ∧ log' = log ∧
      pureVal ⟨L, a⟩ M B = some y)
    hIK (OpReach.vcg_heap hIK hf hA) (fun _ _ _ _ h => ⟨h.1, h.2.1⟩) (fun M log hPA => ?_)
    (fun _ _ _ _ _ _ h => ⟨h.1, h.2.1⟩)).mono ?_
  · obtain ⟨-, hF, M₀, hpre, hI, hx⟩ := hPA
    refine (OpReach.pure (Pre := fun M' log' => M' = M ∧ log' = log) hIK fun M' log' h => ?_).mono ?_
    · obtain ⟨rfl, rfl⟩ := h; exact hB _ _ _ hpre hI hx
    · rintro y ps MB log' ⟨rfl, ⟨rfl, rfl⟩, hy⟩
      exact ⟨rfl, hF, rfl, rfl, hy⟩
  · rintro r ps M' log' ⟨rfl, hF, (⟨z, ⟨-, -, M₀, hpre, hI, hx⟩, hz, rfl⟩ | ⟨M₁, log₁, y, ⟨-, -, M₀, hpre, hI, hx⟩, hPB, rfl⟩)⟩
    · exact ⟨rfl, hF, M₀, z, hpre, hI, hx, .inl ⟨hz, rfl⟩⟩
    · obtain ⟨-, -, rfl, rfl, hy⟩ := hPB
      exact ⟨rfl, hF, M₀, 0, hpre, hI, hx, .inr ⟨rfl, y, hy, rfl⟩⟩

end

/-! ### The conditions as the frontend gives them -/

mutual
/-- The condition of the first `if`, in source order, whose condition is at
source line `line` (of any file), in the statement and the statements
nested in it as statements: not into expressions, so an `if` in a GNU
statement expression is not searched. -/
def condIn (line : Nat) : Stmt → Option Ast.Expr
  | .ite c t e => if c.loc.line = line then some c else (condIn line t).orElse fun _ => condIn line e
  | .block _ ⟨ss⟩ => condInList line ss
  | .while _ b => condIn line b
  | .doWhile b _ => condIn line b
  | .for _ _ b _ => condIn line b
  | .switch _ b => condIn line b
  | .case _ _ s => condIn line s
  | .default s => condIn line s
  | .label _ s => condIn line s
  | .vlaExit _ s => condIn line s
  | _ => none

/-- `condIn` over a list of statements, the first match. -/
def condInList (line : Nat) : List Stmt → Option Ast.Expr
  | [] => none
  | s :: ss => (condIn line s).orElse fun _ => condInList line ss
end

/-- The condition of the first `if` (`condIn`: statements only, not
statement expressions) whose condition is at source line `line`, in the
body of the first function of the program `p` with symbol `f` and a
body. -/
def condAt (p : Ast.Program) (f : String) (line : Nat) : Option Ast.Expr :=
  match p.functions.find? (fun d => d.symbol = f && d.body.isSome) with
  | some d => match d.body with
    | some b => condIn line b.body
    | none => none
  | none => none

/-- `int`. -/
abbrev tI : QualType := .mk (.int .int) {} none
/-- `short`. -/
abbrev tS : QualType := .mk (.int .short) {} none
/-- `short *`. -/
abbrev tPS : QualType := .mk (.pointer tS) {} none
/-- `set` (`setword`, `unsigned long`, as `set`). -/
abbrev tSet : QualType := .mk (.int .ulong) {} (some "set")
/-- `set *`. -/
abbrev tPSet : QualType := .mk (.pointer tSet) {} none
/-- `const setword`. -/
abbrev tCW : QualType := .mk (.int .ulong) { const := true } (some "setword")
/-- `setword`. -/
abbrev tW : QualType := .mk (.int .ulong) {} (some "setword")
/-- `unsigned long`. -/
abbrev tUL : QualType := .mk (.int .ulong) {} none
/-- `statsblk *`. -/
abbrev tPStats : QualType := .mk (.pointer (.mk (.composite 39) {} (some "statsblk"))) {} none
/-- `statsblk`. -/
abbrev tStats : QualType := .mk (.composite 39) {} (some "statsblk")

/-- A read of the variable `r` of type `t`. -/
abbrev rd (r : VarRef) (t : QualType) (l l' : SrcPos) : Ast.Expr :=
  .mk (.conv .lvalue (.mk (.var r) t .lvalue l) false false []) t .rvalue l'

/-! ### nauty.c:771 -/

/-- `code == firstcode[level]`. -/
abbrev b771 (l₁ l₂ l₃ l₄ l₅ l₆ l₇ l₈ l₉ l₁₀ l₁₁ l₁₂ : SrcPos) : Ast.Expr :=
  .mk (.cmp .eq (.signed 32)
    (.mk (.conv .intPromotion (rd (.local "code") tS l₁ l₂) false false []) tI .rvalue l₃)
    (.mk (.conv .intPromotion (.mk (.conv .lvalue (.mk (.deref (.mk (.ptrAdd
        (rd (.global "firstcode" none) tPS l₄ l₅) (rd (.local "level") tI l₆ l₇) 2 false) tPS .rvalue l₈) true)
        tS .lvalue l₉) false false []) tS .rvalue l₁₀) false false []) tI .rvalue l₁₁) false) tI .rvalue l₁₂

/-- nauty.c:771's condition. -/
def cond771 : Option Ast.Expr := condAt TrackerTheorems.NautyCanonIO.nauty "othernode0" 771

set_option maxRecDepth 200000 in
/-- **nauty.c:771's condition is `A && code == firstcode[level]`.** -/
theorem cond771_eq : ∃ (A : Ast.Expr) (ty : QualType) (cat : ValueCat) (l l₁ l₂ l₃ l₄ l₅ l₆ l₇ l₈ l₉ l₁₀ l₁₁ l₁₂ : SrcPos),
    cond771 = some (.mk (.logAnd A (b771 l₁ l₂ l₃ l₄ l₅ l₆ l₇ l₈ l₉ l₁₀ l₁₁ l₁₂)) ty cat l) :=
  ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩

theorem hfrag771 (l₁ l₂ l₃ l₄ l₅ l₆ l₇ l₈ l₉ l₁₀ l₁₁ l₁₂ : SrcPos) :
    HFrag (b771 l₁ l₂ l₃ l₄ l₅ l₆ l₇ l₈ l₉ l₁₀ l₁₁ l₁₂) :=
  .cmp (.conv (.inr (.inr ⟨rfl, .short, rfl⟩)) (.conv (.inl rfl) .var))
    (.conv (.inr (.inr ⟨rfl, .short, rfl⟩)) (.conv (.inl rfl) (.deref (.ptrAdd (.conv (.inl rfl) .var)
      (.conv (.inl rfl) .var)))))

section
variable {L : Linked} {E' : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop} {a : Act}

/-- **nauty.c:771's `&&`** over the frame, `code == firstcode[level]` read
through the cells `E`. -/
theorem op771 (hIK : IKeep I K) {A : Ast.Expr} {ty : QualType} {cat : ValueCat}
    {l l₁ l₂ l₃ l₄ l₅ l₆ l₇ l₈ l₉ l₁₀ l₁₁ l₁₂ : SrcPos} {E : List HCell} {Pre : Mem → List Event → Prop}
    (hA : ∀ M log, Pre M log → (pureVal ⟨L, a⟩ M A).isSome)
    (hB : ∀ M log x, Pre M log → pureVal ⟨L, a⟩ M A = some x → x ≠ 0 → HCells M E ∧
      (pureVal ⟨L, a⟩ (hview M E) (b771 l₁ l₂ l₃ l₄ l₅ l₆ l₇ l₈ l₉ l₁₀ l₁₁ l₁₂)).isSome) :
    OpReach L E' I W Q a (.mk (.logAnd A (b771 l₁ l₂ l₃ l₄ l₅ l₆ l₇ l₈ l₉ l₁₀ l₁₁ l₁₂)) ty cat l)
      (fun M log => (∃ m₀' S', FrB true L m₀' a S' M) ∧ Pre M log)
      fun r ps M' log' => ps = [] ∧ (∃ m₀' S', FrB true L m₀' a S' M') ∧ ∃ M x, Pre M log' ∧
        pureVal ⟨L, a⟩ M A = some x ∧ ((x = 0 ∧ M' = M ∧ r = 0) ∨
          (x ≠ 0 ∧ HInv M E M' ∧ ∃ y, pureVal ⟨L, a⟩ (hview M E) (b771 l₁ l₂ l₃ l₄ l₅ l₆ l₇ l₈ l₉ l₁₀ l₁₁ l₁₂) = some y ∧
            r = if y ≠ 0 then 1 else 0)) :=
  andPureHeap hIK (hfrag771 _ _ _ _ _ _ _ _ _ _ _ _) hA hB

/-- **nauty.c:771 with `firstcode[level]` skipped**: for any left operand
`A` of value `0` in a memory `M₀` (at nauty.c:771, `cond771_eq`'s, there
`eqlev_first == level - 1`), the `&&` is `0` and the memory is
unchanged, with no premise on `firstcode` or its cells (`E` is `[]`):
the element need not have been written (C17 6.5.13p4). -/
theorem op771_skip (hIK : IKeep I K) {A : Ast.Expr} {ty : QualType} {cat : ValueCat}
    {l l₁ l₂ l₃ l₄ l₅ l₆ l₇ l₈ l₉ l₁₀ l₁₁ l₁₂ : SrcPos} {M₀ : Mem} {log₀ : List Event}
    (hA : pureVal ⟨L, a⟩ M₀ A = some 0) :
    OpReach L E' I W Q a (.mk (.logAnd A (b771 l₁ l₂ l₃ l₄ l₅ l₆ l₇ l₈ l₉ l₁₀ l₁₁ l₁₂)) ty cat l)
      (fun M log => (∃ m₀' S', FrB true L m₀' a S' M) ∧ M = M₀ ∧ log = log₀)
      fun r ps M' log' => ps = [] ∧ M' = M₀ ∧ log' = log₀ ∧ r = 0 := by
  refine (op771 (E := []) (Pre := fun M log => M = M₀ ∧ log = log₀) hIK
    (fun M log h => by obtain ⟨rfl, rfl⟩ := h; simp [hA])
    (fun M log x h hx hz => by obtain ⟨rfl, rfl⟩ := h; rw [hA] at hx; cases hx; exact absurd rfl hz)).mono ?_
  rintro r ps M' log' ⟨rfl, -, M, x, ⟨rfl, rfl⟩, hx, (⟨-, rfl, rfl⟩ | ⟨hz, -⟩)⟩
  · exact ⟨rfl, rfl, rfl, rfl⟩
  · rw [hA] at hx; cases hx; exact absurd rfl hz

end

/-- `ptrVal` of an addition to a pointer `ptrVal` gives as a raw ambiguous
one, its class not committed to the upper block, is `none` (`addPtr`
refuses it). -/
theorem ptrVal_ptrAdd_amb {X : Ctx} {m : Mem} {p i : Ast.Expr} {b₁ b₂ : BlockId} {j : Nat} {s : PtrSub}
    {sz : Nat} {sub : Bool} {ty : QualType} {cat : ValueCat} {l : SrcPos} (h : VerifiedCC.Logic.ptrVal X m p = some (.amb b₁ b₂ j s))
    (hc : m.choiceOf j ≠ some true) :
    VerifiedCC.Logic.ptrVal X m (.mk (.ptrAdd p i sz sub) ty cat l) = none := by
  simp only [VerifiedCC.Logic.ptrVal, h]
  cases pureVal X m i <;> simp [addPtr, hc]

/-- `pureVal` of a read through a pointer whose `ptrVal` is `none` is `none`. -/
theorem pureVal_deref_none {X : Ctx} {m : Mem} {p : Ast.Expr} {sb : Bool} {t ty : QualType} {cat : ValueCat}
    {l l' : SrcPos} {f₁ f₂ : Bool} {rp : List ConvKind} (h : VerifiedCC.Logic.ptrVal X m p = none) :
    pureVal X m (.mk (.conv .lvalue (.mk (.deref p sb) t .lvalue l) f₁ f₂ rp) ty cat l') = none := by
  simp only [pureVal, h]
  split <;> rfl

/-- `pureVal` of an integer promotion of an operand whose `pureVal` is
`none` is `none`. -/
theorem pureVal_prom_none {X : Ctx} {m : Mem} {e : Ast.Expr} {ty : QualType} {cat : ValueCat} {l : SrcPos}
    {f₁ f₂ : Bool} {rp : List ConvKind} (h : pureVal X m e = none) :
    pureVal X m (.mk (.conv .intPromotion e f₁ f₂ rp) ty cat l) = none := by
  simp only [pureVal, h]
  split
  · split <;> rfl
  · rfl

/-- `pureVal` of a comparison whose right operand's `pureVal` is `none`
is `none`. -/
theorem pureVal_cmp_none {X : Ctx} {m : Mem} {o : CmpOp} {k : CmpKind} {a b : Ast.Expr} {fe : Bool} {ty : QualType}
    {cat : ValueCat} {l : SrcPos} (h : pureVal X m b = none) :
    pureVal X m (.mk (.cmp o k a b fe) ty cat l) = none := by
  simp only [pureVal, h]
  cases pureVal X m a <;> simp

/-- **nauty.c:771 with `firstcode`'s cell holding an ambiguous pointer**,
the conditions stated on the memory, not on a run of nauty: the cell
holds the raw `.amb b₁ b₂ i .whole`, `b₁ ≠ b₂`, its class has no choice
yet, `b₂` is a
live object with an initialized `short` `v` at element `k` (no other
element need be written), `level` reads `k` and `code` reads `cv`,
`firstcode` resolves to `bf` and is not `volatile`, and `short` and
`short *` have the 2- and 8-byte layouts. Nothing is asked of `b₁`. The right operand has no value in the memory (`ptrVal` of the
addition is `none`: `addPtr` refuses the raw ambiguous pointer); the
cell is a heap pointer cell (`HCells`), and in the view the operand
compares `code` with `v`. -/
theorem firstcode_amb {L : Linked} {A : Act} {M : Mem} {bf b₁ b₂ : BlockId} {i : Nat}
    (hres : L.resolve A.unit "firstcode" = some bf) (hd : declVol ⟨L, A⟩ (.global "firstcode" none) = false)
    (hap : accessOf L.target (L.enums A.unit) tPS = some (.ptr, 8))
    (has : accessOf L.target (L.enums A.unit) tS = some (.int 2 true, 2))
    (hq : ptrCellAt M bf 0 8 = some (.amb b₁ b₂ i .whole)) (hne : b₁ ≠ b₂)
    (hch : M.choiceOf i = none)
    {blk : Block} (hb : M.blocks b₂ = some blk) (hal : blk.alive = true) (hobj : blk.isObject = true)
    {k : Nat} (hsz : 2 * k + 2 ≤ blk.size) {v : Int} (hval : cellValAt M b₂ (2 * k) 2 true 2 = some v) {cv : Int}
    (hlev : readVal ⟨L, A⟩ M (.local "level") tI = some k) (hcode : readVal ⟨L, A⟩ M (.local "code") tS = some cv)
    (l₁ l₂ l₃ l₄ l₅ l₆ l₇ l₈ l₉ l₁₀ l₁₁ l₁₂ : SrcPos) :
    HCells M [⟨bf, 0, .amb b₁ b₂ i .whole, b₂, 0⟩] ∧
      pureVal ⟨L, A⟩ M (b771 l₁ l₂ l₃ l₄ l₅ l₆ l₇ l₈ l₉ l₁₀ l₁₁ l₁₂) = none ∧
      pureVal ⟨L, A⟩ (hview M [⟨bf, 0, .amb b₁ b₂ i .whole, b₂, 0⟩]) (b771 l₁ l₂ l₃ l₄ l₅ l₆ l₇ l₈ l₉ l₁₀ l₁₁ l₁₂) =
        some (if cmpNum .eq (convInt L.target .int cv) (convInt L.target .int v) then 1 else 0) := by
  have ha₂ : M.aliveB b₂ = true := by simp only [Mem.aliveB, hb]; exact hal
  have hs₂ : 0 < M.blockSize b₂ := by simp only [Mem.blockSize, hb]; omega
  have hto : PtrTo M (.amb b₁ b₂ i .whole) b₂ 0 := by
    exact .inr ⟨rfl, b₁, i, hne, rfl, hch⟩
  have hE : HCells M [⟨bf, 0, .amb b₁ b₂ i .whole, b₂, 0⟩] := by
    intro c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    subst hc
    exact ⟨hq, hto, ha₂, hs₂⟩
  have hE' : ∀ c ∈ [(⟨bf, 0, .amb b₁ b₂ i .whole, b₂, 0⟩ : HCell)], ptrCellAt M c.sb c.so 8 = some c.q :=
    fun c hc => (hE c hc).1
  have hD : HDisj [(⟨bf, 0, .amb b₁ b₂ i .whole, b₂, 0⟩ : HCell)] := by
    intro c hc d hd _ _ _
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc hd
    subst hc hd; exact ⟨rfl, rfl⟩
  have hvol : volFree ⟨L, A⟩ (.mk (.deref (.mk (.ptrAdd (rd (.global "firstcode" none) tPS l₄ l₅)
      (rd (.local "level") tI l₆ l₇) 2 false) tPS .rvalue l₈) true) tS .lvalue l₉) = true := by
    simp [volFree, namedObj, ptrObj, rd]
  have hpm : VerifiedCC.Logic.ptrVal ⟨L, A⟩ M (rd (.global "firstcode" none) tPS l₄ l₅) =
      some (.amb b₁ b₂ i .whole) := ptrv_static hres rfl hd hap hq
  have hpv : VerifiedCC.Logic.ptrVal ⟨L, A⟩ (hview M [⟨bf, 0, .amb b₁ b₂ i .whole, b₂, 0⟩])
      (rd (.global "firstcode" none) tPS l₄ l₅) = some (.blk b₂ 0 .whole) :=
    ptrv_static hres rfl hd hap (ptrCellAt_hview_lit hD (c := ⟨bf, 0, .amb b₁ b₂ i .whole, b₂, 0⟩) (by simp) hq)
  have hi : pureVal ⟨L, A⟩ (hview M [⟨bf, 0, .amb b₁ b₂ i .whole, b₂, 0⟩]) (rd (.local "level") tI l₆ l₇) =
      some (k : Int) := by
    simp only [pureVal]; exact readVal_to_hview hE' hlev
  have hc : pureVal ⟨L, A⟩ (hview M [⟨bf, 0, .amb b₁ b₂ i .whole, b₂, 0⟩]) (rd (.local "code") tS l₁ l₂) =
      some cv := by
    simp only [pureVal]; exact readVal_to_hview hE' hcode
  have hbv : (hview M [⟨bf, 0, .amb b₁ b₂ i .whole, b₂, 0⟩]).blocks b₂ =
      some (wblk [⟨bf, 0, .amb b₁ b₂ i .whole, b₂, 0⟩] b₂ blk) := by rw [hview_blocks, hb]; rfl
  have hpa := ptrVal_ptrAdd (sz := 2) (pt := tPS) (cat := .rvalue) (l := l₈) hpv hi hbv hal hobj
    (Nat.zero_le _) (by omega) (by change ((0 : Nat) : Int) + (k : Int) * 2 ≤ (blk.size : Int); omega)
  have e : (((0 : Nat) : Int) + (k : Int) * ((2 : Nat) : Int)).toNat = 2 * k := by omega
  rw [e] at hpa
  have hx := pureVal_derefInt (f₁ := false) (f₂ := false) (rp := []) (ty := tS) (cat := .rvalue) (l' := l₁₀)
    (sb := true) (l := l₉) rfl hvol hpa has
  rw [cellValAt_to_hview hE' hval] at hx
  refine ⟨hE, ?_, ?_⟩
  · exact pureVal_cmp_none (pureVal_prom_none (pureVal_deref_none (ptrVal_ptrAdd_amb hpm (by simp [hch]))))
  · simp only [pureVal, Ast.Expr.ty] at hx hc ⊢
    simp only [hx, hc]
    rfl

/-- **`(0, code == firstcode[level])` by `OpReach.commaHeap`**, `firstcode`'s cell holding a
raw ambiguous pointer whose class has no choice yet (`firstcode_amb`'s conditions): `pureVal` of
the right operand is `none` in the memory, so `OpReach.commaPure` does not apply; the comma's value is
the right operand's in the view, at a memory `HInv` allows from `M`, with no store pending. -/
theorem comma771_amb {E' : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop} (hIK : IKeep I K)
    {L : Linked} {A : Act} {M : Mem} {bf b₁ b₂ : BlockId} {i : Nat}
    (hres : L.resolve A.unit "firstcode" = some bf) (hd : declVol ⟨L, A⟩ (.global "firstcode" none) = false)
    (hap : accessOf L.target (L.enums A.unit) tPS = some (.ptr, 8))
    (has : accessOf L.target (L.enums A.unit) tS = some (.int 2 true, 2))
    (hq : ptrCellAt M bf 0 8 = some (.amb b₁ b₂ i .whole)) (hne : b₁ ≠ b₂)
    (hch : M.choiceOf i = none)
    {blk : Block} (hb : M.blocks b₂ = some blk) (hal : blk.alive = true) (hobj : blk.isObject = true)
    {k : Nat} (hsz : 2 * k + 2 ≤ blk.size) {v : Int} (hval : cellValAt M b₂ (2 * k) 2 true 2 = some v) {cv : Int}
    (hlev : readVal ⟨L, A⟩ M (.local "level") tI = some k) (hcode : readVal ⟨L, A⟩ M (.local "code") tS = some cv)
    {l₀ l₁ l₂ l₃ l₄ l₅ l₆ l₇ l₈ l₉ l₁₀ l₁₁ l₁₂ lc : SrcPos} {ty : QualType} {cat : ValueCat} {log₀ : List Event} :
    OpReach L E' I W Q A (.mk (.comma (.mk (.intConst 0) tI .rvalue l₀) (b771 l₁ l₂ l₃ l₄ l₅ l₆ l₇ l₈ l₉ l₁₀ l₁₁ l₁₂))
        ty cat lc)
      (fun M' log => M' = M ∧ log = log₀)
      fun r ps M' log' => ps = [] ∧ HInv M [⟨bf, 0, .amb b₁ b₂ i .whole, b₂, 0⟩] M' ∧ log' = log₀ ∧
        r = if cmpNum .eq (convInt L.target .int cv) (convInt L.target .int v) then 1 else 0 := by
  obtain ⟨hE, -, hv⟩ := firstcode_amb hres hd hap has hq hne hch hb hal hobj hsz hval hlev hcode
    l₁ l₂ l₃ l₄ l₅ l₆ l₇ l₈ l₉ l₁₀ l₁₁ l₁₂
  have h0 : pureVal ⟨L, A⟩ M (.mk (.intConst 0) tI .rvalue l₀) = some 0 := rfl
  exact OpReach.commaHeap hIK (peForms (m := M)) ⟨rfl, .src (good_of_pureVal h0)⟩
    (fun r M' h hd => by
      obtain ⟨rfl, hpe⟩ := h
      obtain ⟨_, fp, -, -, rfl⟩ := hpe.done_val hd (by rw [h0]; rfl)
      exact ⟨rfl, _, _, rfl⟩)
    (fun r M' h => h.1 ▸ Kept.refl _) (Kept.refl _) hE (hfrag771 _ _ _ _ _ _ _ _ _ _ _ _) hv

/-! ### nauty.c:975 -/

/-- `level > stats->maxlevel`. -/
abbrev b975 (l₁ l₂ l₃ l₄ l₅ l₆ l₇ l₈ : SrcPos) : Ast.Expr :=
  .mk (.cmp .gt (.signed 32) (rd (.local "level") tI l₁ l₂)
    (.mk (.conv .lvalue (.mk (.member (.mk (.deref (rd (.global "stats" none) tPStats l₃ l₄) false) tStats .lvalue l₅)
      39 7) tI .lvalue l₆) false false []) tI .rvalue l₇) false) tI .rvalue l₈

/-- nauty.c:975's condition. -/
def cond975 : Option Ast.Expr := condAt TrackerTheorems.NautyCanonIO.nauty "processnode" 975

set_option maxRecDepth 200000 in
/-- **nauty.c:975's condition is `A && level > stats->maxlevel`.** -/
theorem cond975_eq : ∃ (A : Ast.Expr) (ty : QualType) (cat : ValueCat) (l l₁ l₂ l₃ l₄ l₅ l₆ l₇ l₈ : SrcPos),
    cond975 = some (.mk (.logAnd A (b975 l₁ l₂ l₃ l₄ l₅ l₆ l₇ l₈)) ty cat l) :=
  ⟨_, _, _, _, _, _, _, _, _, _, _, _, rfl⟩

theorem hfrag975 (l₁ l₂ l₃ l₄ l₅ l₆ l₇ l₈ : SrcPos) : HFrag (b975 l₁ l₂ l₃ l₄ l₅ l₆ l₇ l₈) :=
  .cmp (.conv (.inl rfl) .var) (.conv (.inl rfl) (.member (.deref (.conv (.inl rfl) .var))))

section
variable {L : Linked} {E' : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop} {a : Act}

/-- **nauty.c:975's `&&`** over the frame, `level > stats->maxlevel` read
through the cells `E`; its cells and value in the view (`hB`) are a
premise only when the left operand is not `0`. -/
theorem op975 (hIK : IKeep I K) {A : Ast.Expr} {ty : QualType} {cat : ValueCat}
    {l l₁ l₂ l₃ l₄ l₅ l₆ l₇ l₈ : SrcPos} {E : List HCell} {Pre : Mem → List Event → Prop}
    (hA : ∀ M log, Pre M log → (pureVal ⟨L, a⟩ M A).isSome)
    (hB : ∀ M log x, Pre M log → pureVal ⟨L, a⟩ M A = some x → x ≠ 0 →
      HCells M E ∧ (pureVal ⟨L, a⟩ (hview M E) (b975 l₁ l₂ l₃ l₄ l₅ l₆ l₇ l₈)).isSome) :
    OpReach L E' I W Q a (.mk (.logAnd A (b975 l₁ l₂ l₃ l₄ l₅ l₆ l₇ l₈)) ty cat l)
      (fun M log => (∃ m₀' S', FrB true L m₀' a S' M) ∧ Pre M log)
      fun r ps M' log' => ps = [] ∧ (∃ m₀' S', FrB true L m₀' a S' M') ∧ ∃ M x, Pre M log' ∧
        pureVal ⟨L, a⟩ M A = some x ∧ ((x = 0 ∧ M' = M ∧ r = 0) ∨
          (x ≠ 0 ∧ HInv M E M' ∧ ∃ y, pureVal ⟨L, a⟩ (hview M E) (b975 l₁ l₂ l₃ l₄ l₅ l₆ l₇ l₈) = some y ∧
            r = if y ≠ 0 then 1 else 0)) :=
  andPureHeap hIK (hfrag975 _ _ _ _ _ _ _ _) hA hB


/-- **nauty.c:975 with `stats->maxlevel` skipped**: for any left operand
`A` of value `0` in a memory `M₀` (at nauty.c:975, `code != 0`), the
`&&` is `0` and the memory is unchanged, with no premise on `stats` or
its cells (`E` is `[]`, C17 6.5.13p4). -/
theorem op975_skip (hIK : IKeep I K) {A : Ast.Expr} {ty : QualType} {cat : ValueCat}
    {l l₁ l₂ l₃ l₄ l₅ l₆ l₇ l₈ : SrcPos} {M₀ : Mem} {log₀ : List Event}
    (hA : pureVal ⟨L, a⟩ M₀ A = some 0) :
    OpReach L E' I W Q a (.mk (.logAnd A (b975 l₁ l₂ l₃ l₄ l₅ l₆ l₇ l₈)) ty cat l)
      (fun M log => (∃ m₀' S', FrB true L m₀' a S' M) ∧ M = M₀ ∧ log = log₀)
      fun r ps M' log' => ps = [] ∧ M' = M₀ ∧ log' = log₀ ∧ r = 0 := by
  refine (op975 (E := []) (Pre := fun M log => M = M₀ ∧ log = log₀) hIK
    (fun M log h => by obtain ⟨rfl, rfl⟩ := h; simp [hA])
    (fun M log x h hx hz => by obtain ⟨rfl, rfl⟩ := h; rw [hA] at hx; cases hx; exact absurd rfl hz)).mono ?_
  rintro r ps M' log' ⟨rfl, -, M, x, ⟨rfl, rfl⟩, hx, (⟨-, rfl, rfl⟩ | ⟨hz, -⟩)⟩
  · exact ⟨rfl, rfl, rfl, rfl⟩
  · rw [hA] at hx; cases hx; exact absurd rfl hz

end

/-! ### naugraph.c:239 and :396 -/

/-- `ISELEMENT0(active,cell1)`, multi-word:
`(active[cell1 >> 6] & bit[cell1 & 63]) != 0`. -/
abbrev a239 (l₁ l₂ l₃ l₄ l₅ l₆ l₇ l₈ l₉ l₁₀ l₁₁ l₁₂ l₁₃ l₁₄ l₁₅ l₁₆ l₁₇ l₁₈ l₁₉ l₂₀ l₂₁ l₂₂ : SrcPos) : Ast.Expr :=
  .mk (.cmp .ne (.unsigned 64)
    (.mk (.arith .bitAnd (.unsigned 64)
      (.mk (.conv .lvalue (.mk (.deref (.mk (.ptrAdd (rd (.local "active") tPSet l₁ l₂)
          (.mk (.arith .shr (.signed 32) (rd (.local "cell1") tI l₃ l₄) (.mk (.intConst 6) tI .rvalue l₅) false)
            tI .rvalue l₆) 8 false) tPSet .rvalue l₇) true) tSet .lvalue l₈) false false []) tSet .rvalue l₉)
      (.mk (.conv .lvalue (.mk (.deref (.mk (.ptrAdd
          (.mk (.conv .arrayDecay (.mk (.var (.global "bit" none)) (.mk (.array tCW (.fixed 64)) {} none) .lvalue l₁₀)
            false false []) (.mk (.pointer tCW) {} none) .rvalue l₁₁)
          (.mk (.arith .bitAnd (.signed 32) (rd (.local "cell1") tI l₁₂ l₁₃) (.mk (.intConst 63) tI .rvalue l₁₄) false)
            tI .rvalue l₁₅) 8 false) (.mk (.pointer tCW) {} none) .rvalue l₁₆) true) tCW .lvalue l₁₇) false false [])
        tW .rvalue l₁₈) false) tUL .rvalue l₁₉)
    (.mk (.conv .usualArith (.mk (.intConst 0) tI .rvalue l₂₀) false false []) tUL .rvalue l₂₁) false) tI .rvalue l₂₂

/-- `ISELEMENT1(active,cell1)`: `(*active & bit[cell1]) != 0`. -/
abbrev a396 (l₁ l₂ l₃ l₄ l₅ l₆ l₇ l₈ l₉ l₁₀ l₁₁ l₁₂ l₁₃ l₁₄ l₁₅ : SrcPos) : Ast.Expr :=
  .mk (.cmp .ne (.unsigned 64)
    (.mk (.arith .bitAnd (.unsigned 64)
      (.mk (.conv .lvalue (.mk (.deref (rd (.local "active") tPSet l₁ l₂) false) tSet .lvalue l₃) false false [])
        tSet .rvalue l₄)
      (.mk (.conv .lvalue (.mk (.deref (.mk (.ptrAdd
          (.mk (.conv .arrayDecay (.mk (.var (.global "bit" none)) (.mk (.array tCW (.fixed 64)) {} none) .lvalue l₅)
            false false []) (.mk (.pointer tCW) {} none) .rvalue l₆)
          (rd (.local "cell1") tI l₇ l₈) 8 false) (.mk (.pointer tCW) {} none) .rvalue l₉) true) tCW .lvalue l₁₀)
        false false []) tW .rvalue l₁₁) false) tUL .rvalue l₁₂)
    (.mk (.conv .usualArith (.mk (.intConst 0) tI .rvalue l₁₃) false false []) tUL .rvalue l₁₄) false) tI .rvalue l₁₅

/-- naugraph.c:239's condition. -/
def cond239 : Option Ast.Expr := condAt TrackerTheorems.NautyCanonIO.naugraph "refine" 239

/-- naugraph.c:396's condition. -/
def cond396 : Option Ast.Expr := condAt TrackerTheorems.NautyCanonIO.naugraph "refine1" 396

set_option maxRecDepth 200000 in
/-- **naugraph.c:239's condition is `ISELEMENT(active,cell1) || B`.** -/
theorem cond239_eq : ∃ (B : Ast.Expr) (ty : QualType) (cat : ValueCat)
    (l l₁ l₂ l₃ l₄ l₅ l₆ l₇ l₈ l₉ l₁₀ l₁₁ l₁₂ l₁₃ l₁₄ l₁₅ l₁₆ l₁₇ l₁₈ l₁₉ l₂₀ l₂₁ l₂₂ : SrcPos),
    cond239 = some (.mk (.logOr (a239 l₁ l₂ l₃ l₄ l₅ l₆ l₇ l₈ l₉ l₁₀ l₁₁ l₁₂ l₁₃ l₁₄ l₁₅ l₁₆ l₁₇ l₁₈ l₁₉ l₂₀ l₂₁ l₂₂) B)
      ty cat l) :=
  ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩

set_option maxRecDepth 200000 in
/-- **naugraph.c:396's condition is `ISELEMENT1(active,cell1) || B`.** -/
theorem cond396_eq : ∃ (B : Ast.Expr) (ty : QualType) (cat : ValueCat)
    (l l₁ l₂ l₃ l₄ l₅ l₆ l₇ l₈ l₉ l₁₀ l₁₁ l₁₂ l₁₃ l₁₄ l₁₅ : SrcPos),
    cond396 = some (.mk (.logOr (a396 l₁ l₂ l₃ l₄ l₅ l₆ l₇ l₈ l₉ l₁₀ l₁₁ l₁₂ l₁₃ l₁₄ l₁₅) B) ty cat l) :=
  ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩

theorem hfrag239 (l₁ l₂ l₃ l₄ l₅ l₆ l₇ l₈ l₉ l₁₀ l₁₁ l₁₂ l₁₃ l₁₄ l₁₅ l₁₆ l₁₇ l₁₈ l₁₉ l₂₀ l₂₁ l₂₂ : SrcPos) :
    HFrag (a239 l₁ l₂ l₃ l₄ l₅ l₆ l₇ l₈ l₉ l₁₀ l₁₁ l₁₂ l₁₃ l₁₄ l₁₅ l₁₆ l₁₇ l₁₈ l₁₉ l₂₀ l₂₁ l₂₂) := by
  have hx : HFrag (.mk (.conv .lvalue (.mk (.deref (.mk (.ptrAdd (rd (.local "active") tPSet l₁ l₂)
      (.mk (.arith .shr (.signed 32) (rd (.local "cell1") tI l₃ l₄) (.mk (.intConst 6) tI .rvalue l₅) false)
        tI .rvalue l₆) 8 false) tPSet .rvalue l₇) true) tSet .lvalue l₈) false false []) tSet .rvalue l₉) :=
    .conv (.inl rfl) (.deref (.ptrAdd (.conv (.inl rfl) .var) (.arith (.conv (.inl rfl) .var) .intConst)))
  have hy : HFrag (.mk (.conv .lvalue (.mk (.deref (.mk (.ptrAdd
      (.mk (.conv .arrayDecay (.mk (.var (.global "bit" none)) (.mk (.array tCW (.fixed 64)) {} none) .lvalue l₁₀)
        false false []) (.mk (.pointer tCW) {} none) .rvalue l₁₁)
      (.mk (.arith .bitAnd (.signed 32) (rd (.local "cell1") tI l₁₂ l₁₃) (.mk (.intConst 63) tI .rvalue l₁₄) false)
        tI .rvalue l₁₅) 8 false) (.mk (.pointer tCW) {} none) .rvalue l₁₆) true) tCW .lvalue l₁₇) false false [])
      tW .rvalue l₁₈) :=
    .conv (.inl rfl) (.deref (.ptrAdd (.conv (.inr (.inl rfl)) .var) (.arith (.conv (.inl rfl) .var) .intConst)))
  exact .cmp (.arith hx hy) (.conv (.inr (.inr ⟨rfl, .int, rfl⟩)) .intConst)

theorem hfrag396 (l₁ l₂ l₃ l₄ l₅ l₆ l₇ l₈ l₉ l₁₀ l₁₁ l₁₂ l₁₃ l₁₄ l₁₅ : SrcPos) :
    HFrag (a396 l₁ l₂ l₃ l₄ l₅ l₆ l₇ l₈ l₉ l₁₀ l₁₁ l₁₂ l₁₃ l₁₄ l₁₅) :=
  .cmp (.arith (.conv (.inl rfl) (.deref (.conv (.inl rfl) .var)))
    (.conv (.inl rfl) (.deref (.ptrAdd (.conv (.inr (.inl rfl)) .var) (.conv (.inl rfl) .var)))))
    (.conv (.inr (.inr ⟨rfl, .int, rfl⟩)) .intConst)

section
variable {L : Linked} {E' : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop} {a : Act}

/-- **naugraph.c:239's `||`** over the frame, `ISELEMENT(active,cell1)`
read through the cells `E`. -/
theorem op239 (hIK : IKeep I K) {B : Ast.Expr} {ty : QualType} {cat : ValueCat}
    {l l₁ l₂ l₃ l₄ l₅ l₆ l₇ l₈ l₉ l₁₀ l₁₁ l₁₂ l₁₃ l₁₄ l₁₅ l₁₆ l₁₇ l₁₈ l₁₉ l₂₀ l₂₁ l₂₂ : SrcPos} {E : List HCell}
    {Pre : Mem → List Event → Prop}
    (hA : ∀ M log, Pre M log → HCells M E ∧ (pureVal ⟨L, a⟩ (hview M E)
      (a239 l₁ l₂ l₃ l₄ l₅ l₆ l₇ l₈ l₉ l₁₀ l₁₁ l₁₂ l₁₃ l₁₄ l₁₅ l₁₆ l₁₇ l₁₈ l₁₉ l₂₀ l₂₁ l₂₂)).isSome)
    (hB : ∀ M log M', Pre M log → HInv M E M' → pureVal ⟨L, a⟩ (hview M E)
      (a239 l₁ l₂ l₃ l₄ l₅ l₆ l₇ l₈ l₉ l₁₀ l₁₁ l₁₂ l₁₃ l₁₄ l₁₅ l₁₆ l₁₇ l₁₈ l₁₉ l₂₀ l₂₁ l₂₂) = some 0 →
      (pureVal ⟨L, a⟩ M' B).isSome) :
    OpReach L E' I W Q a
      (.mk (.logOr (a239 l₁ l₂ l₃ l₄ l₅ l₆ l₇ l₈ l₉ l₁₀ l₁₁ l₁₂ l₁₃ l₁₄ l₁₅ l₁₆ l₁₇ l₁₈ l₁₉ l₂₀ l₂₁ l₂₂) B) ty cat l)
      (fun M log => (∃ m₀' S', FrB true L m₀' a S' M) ∧ Pre M log)
      fun r ps M' log' => ps = [] ∧ (∃ m₀' S', FrB true L m₀' a S' M') ∧ ∃ M x, Pre M log' ∧ HInv M E M' ∧
        pureVal ⟨L, a⟩ (hview M E)
          (a239 l₁ l₂ l₃ l₄ l₅ l₆ l₇ l₈ l₉ l₁₀ l₁₁ l₁₂ l₁₃ l₁₄ l₁₅ l₁₆ l₁₇ l₁₈ l₁₉ l₂₀ l₂₁ l₂₂) = some x ∧
        ((x ≠ 0 ∧ r = 1) ∨ (x = 0 ∧ ∃ y, pureVal ⟨L, a⟩ M' B = some y ∧ r = if y ≠ 0 then 1 else 0)) :=
  orHeapPure hIK (hfrag239 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) hA hB

/-- **naugraph.c:396's `||`** over the frame, `ISELEMENT1(active,cell1)`
read through the cells `E`. -/
theorem op396 (hIK : IKeep I K) {B : Ast.Expr} {ty : QualType} {cat : ValueCat}
    {l l₁ l₂ l₃ l₄ l₅ l₆ l₇ l₈ l₉ l₁₀ l₁₁ l₁₂ l₁₃ l₁₄ l₁₅ : SrcPos} {E : List HCell}
    {Pre : Mem → List Event → Prop}
    (hA : ∀ M log, Pre M log → HCells M E ∧ (pureVal ⟨L, a⟩ (hview M E)
      (a396 l₁ l₂ l₃ l₄ l₅ l₆ l₇ l₈ l₉ l₁₀ l₁₁ l₁₂ l₁₃ l₁₄ l₁₅)).isSome)
    (hB : ∀ M log M', Pre M log → HInv M E M' → pureVal ⟨L, a⟩ (hview M E)
      (a396 l₁ l₂ l₃ l₄ l₅ l₆ l₇ l₈ l₉ l₁₀ l₁₁ l₁₂ l₁₃ l₁₄ l₁₅) = some 0 → (pureVal ⟨L, a⟩ M' B).isSome) :
    OpReach L E' I W Q a (.mk (.logOr (a396 l₁ l₂ l₃ l₄ l₅ l₆ l₇ l₈ l₉ l₁₀ l₁₁ l₁₂ l₁₃ l₁₄ l₁₅) B) ty cat l)
      (fun M log => (∃ m₀' S', FrB true L m₀' a S' M) ∧ Pre M log)
      fun r ps M' log' => ps = [] ∧ (∃ m₀' S', FrB true L m₀' a S' M') ∧ ∃ M x, Pre M log' ∧ HInv M E M' ∧
        pureVal ⟨L, a⟩ (hview M E) (a396 l₁ l₂ l₃ l₄ l₅ l₆ l₇ l₈ l₉ l₁₀ l₁₁ l₁₂ l₁₃ l₁₄ l₁₅) = some x ∧
        ((x ≠ 0 ∧ r = 1) ∨ (x = 0 ∧ ∃ y, pureVal ⟨L, a⟩ M' B = some y ∧ r = if y ≠ 0 then 1 else 0)) :=
  orHeapPure hIK (hfrag396 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) hA hB


/-- **naugraph.c:239 with the right operand skipped**: from a memory
`M₀` whose cells `E` are heap pointer cells and where `ISELEMENT0(active,cell1)` is true in
the view, the `||` is `1` in a memory `HInv` allows, with no premise on
the right operand `B` (C17 6.5.14p4). -/
theorem op239_skip (hIK : IKeep I K) {B : Ast.Expr} {ty : QualType} {cat : ValueCat}
    {l l₁ l₂ l₃ l₄ l₅ l₆ l₇ l₈ l₉ l₁₀ l₁₁ l₁₂ l₁₃ l₁₄ l₁₅ l₁₆ l₁₇ l₁₈ l₁₉ l₂₀ l₂₁ l₂₂ : SrcPos} {E : List HCell} {M₀ : Mem} {log₀ : List Event} {x : Int}
    (hE : HCells M₀ E) (hx : pureVal ⟨L, a⟩ (hview M₀ E) (a239 l₁ l₂ l₃ l₄ l₅ l₆ l₇ l₈ l₉ l₁₀ l₁₁ l₁₂ l₁₃ l₁₄ l₁₅ l₁₆ l₁₇ l₁₈ l₁₉ l₂₀ l₂₁ l₂₂) = some x) (hx0 : x ≠ 0) :
    OpReach L E' I W Q a (.mk (.logOr (a239 l₁ l₂ l₃ l₄ l₅ l₆ l₇ l₈ l₉ l₁₀ l₁₁ l₁₂ l₁₃ l₁₄ l₁₅ l₁₆ l₁₇ l₁₈ l₁₉ l₂₀ l₂₁ l₂₂) B) ty cat l)
      (fun M log => (∃ m₀' S', FrB true L m₀' a S' M) ∧ M = M₀ ∧ log = log₀)
      fun r ps M' log' => ps = [] ∧ HInv M₀ E M' ∧ log' = log₀ ∧ r = 1 := by
  refine (op239 (E := E) (Pre := fun M log => M = M₀ ∧ log = log₀) hIK
    (fun M log h => by obtain ⟨rfl, rfl⟩ := h; exact ⟨hE, by simp [hx]⟩)
    (fun M log M' h _ h0 => by obtain ⟨rfl, rfl⟩ := h; rw [hx] at h0; cases h0; exact absurd rfl hx0)).mono ?_
  rintro r ps M' log' ⟨rfl, -, M, y, ⟨rfl, rfl⟩, hI, hy, (⟨-, rfl⟩ | ⟨rfl, -⟩)⟩
  · exact ⟨rfl, hI, rfl, rfl⟩
  · rw [hx] at hy; cases hy; exact absurd rfl hx0

/-- **naugraph.c:396 with the right operand skipped**: from a memory
`M₀` whose cells `E` are heap pointer cells and where `ISELEMENT1(active,cell1)` is true in
the view, the `||` is `1` in a memory `HInv` allows, with no premise on
the right operand `B` (C17 6.5.14p4). -/
theorem op396_skip (hIK : IKeep I K) {B : Ast.Expr} {ty : QualType} {cat : ValueCat}
    {l l₁ l₂ l₃ l₄ l₅ l₆ l₇ l₈ l₉ l₁₀ l₁₁ l₁₂ l₁₃ l₁₄ l₁₅ : SrcPos} {E : List HCell} {M₀ : Mem} {log₀ : List Event} {x : Int}
    (hE : HCells M₀ E) (hx : pureVal ⟨L, a⟩ (hview M₀ E) (a396 l₁ l₂ l₃ l₄ l₅ l₆ l₇ l₈ l₉ l₁₀ l₁₁ l₁₂ l₁₃ l₁₄ l₁₅) = some x) (hx0 : x ≠ 0) :
    OpReach L E' I W Q a (.mk (.logOr (a396 l₁ l₂ l₃ l₄ l₅ l₆ l₇ l₈ l₉ l₁₀ l₁₁ l₁₂ l₁₃ l₁₄ l₁₅) B) ty cat l)
      (fun M log => (∃ m₀' S', FrB true L m₀' a S' M) ∧ M = M₀ ∧ log = log₀)
      fun r ps M' log' => ps = [] ∧ HInv M₀ E M' ∧ log' = log₀ ∧ r = 1 := by
  refine (op396 (E := E) (Pre := fun M log => M = M₀ ∧ log = log₀) hIK
    (fun M log h => by obtain ⟨rfl, rfl⟩ := h; exact ⟨hE, by simp [hx]⟩)
    (fun M log M' h _ h0 => by obtain ⟨rfl, rfl⟩ := h; rw [hx] at h0; cases h0; exact absurd rfl hx0)).mono ?_
  rintro r ps M' log' ⟨rfl, -, M, y, ⟨rfl, rfl⟩, hI, hy, (⟨-, rfl⟩ | ⟨rfl, -⟩)⟩
  · exact ⟨rfl, hI, rfl, rfl⟩
  · rw [hx] at hy; cases hy; exact absurd rfl hx0

end

end VerifiedCC.Logic.VCG.Examples.HeapOpEx
