/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.VCG.AmbUp
import TrackerTheorems.NautyCanon.Program
import TrackerTheorems.VCG.LeafFrag
import TrackerTheorems.VCG.Tactic

/-!
# A `malloc` result moved up, at nauty's recorded statements

For `VCG/AmbUp.lean`. The trees are those of the checked-in program
(`TrackerTheorems/NautyCanon/Program.lean`): `stmtsAt P f n` lists the
expression statements and `for` loops of `f`'s body in `P` at line `n`,
`condsAt P f n` the conditions of its `if`s there, `argAt P f n k` the
argument at zero-based index `k` of each call that is itself an
expression statement there (not a call nested in an assignment, a
`return` or a condition); each tie below is `rfl`.

* nauty.c:429, :442 and :477, `EMPTYSET(active, m)` (twice) and
  `EMPTYSET(fixedpts, m)`:
  `es_ = (setword*)active + m` on an uncommitted ambiguity
  (`reach_vcg_assignAmbUp`); the loop test `es_ > (setword*)active`
  against the committed one (`cv_ptrRelAmbR`, by `c_val`), and the loop
  entered and left on it (`reach_vcg_forC`).
* nauty.c:488, `worktop = workspace + k` (`reach_vcg_assignAmbUpStatic`).
* nauty.c:985, :998, :1046 (`fmptr += 2*M`), `reach_vcg_ptrCompoundStatic`
  on a committed ambiguity; the `then` arms at :983, :996, :1044
  (`fmptr -= 2*M`), the same rule on the literal `fmptr` at `worktop`.
* nauty.c:983, :996, :1044, `fmptr == worktop` (`cv_ptrEqAmbL`, by `c_val`).
* the call arguments `fmptr + M` (nauty.c:984, :997, :1045) and
  `fmptr - M` (nauty.c:686, :820, :844).
* Negative fixtures: an uncommitted ambiguity, or one committed to its
  lower block, is not moved by `addPtr`, compared relationally, or
  compared for equality with a pointer into a block; an ambiguity
  committed up does not move below its block's start. Its comparison
  with null is `eqOutcome`'s: unequal by `ptrEqVal` when both candidates
  are live and non-null, else, committed up, by its literal.

The `EMPTYSET` loop is covered at its first statement and its test at
entry and exit; its body `*--es_ = 0` on the literal `es_` is
`reach_vcg_asgPIncHeap`'s (`Examples/HeapWrap.lean`).
-/

namespace VerifiedCC.Logic.VCG.Examples.AmbUpEx

open VerifiedCC VerifiedCC.C VerifiedCC.Logic VerifiedCC.Logic.VCG LeanCFrontend LeanCFrontend.Ast
  TrackerTheorems.Run

/-! ### The record -/

set_option maxRecDepth 200000

mutual
/-- The expression statements and `for` loops (by their condition's
line) of `s` at line `n`. Only the statement forms on the paths to the
statements here are entered. -/
def stmtsS (n : Nat) : Stmt → List Stmt
  | .block _ ⟨ss⟩ => stmtsL n ss
  | s@(.expr e) => if e.loc.line == n then [s] else []
  | s@(.for c _ b _) => (if c.map (·.loc.line) == some n then [s] else []) ++ stmtsS n b
  | .ite _ t e => stmtsS n t ++ stmtsS n e
  | .while _ b => stmtsS n b
  | .doWhile b _ => stmtsS n b
  | .label _ s => stmtsS n s
  | .case _ _ s => stmtsS n s
  | .default s => stmtsS n s
  | .switch _ s => stmtsS n s
  | _ => []
/-- `stmtsS` over a statement list. -/
def stmtsL (n : Nat) : List Stmt → List Stmt
  | [] => []
  | s :: ss => stmtsS n s ++ stmtsL n ss
end

mutual
/-- The conditions of the `if` statements of `s` at line `n`. -/
def condsS (n : Nat) : Stmt → List Ast.Expr
  | .block _ ⟨ss⟩ => condsL n ss
  | .ite c t e => (if c.loc.line == n then [c] else []) ++ condsS n t ++ condsS n e
  | .for _ _ b _ => condsS n b
  | .while _ b => condsS n b
  | .doWhile b _ => condsS n b
  | .label _ s => condsS n s
  | .case _ _ s => condsS n s
  | .default s => condsS n s
  | .switch _ s => condsS n s
  | _ => []
/-- `condsS` over a statement list. -/
def condsL (n : Nat) : List Stmt → List Ast.Expr
  | [] => []
  | s :: ss => condsS n s ++ condsL n ss
end

/-- `f`'s statements at line `n` in `P`. -/
def stmtsAt (P : Program) (f : String) (n : Nat) : List Stmt :=
  match defBody? P f with
  | some b => stmtsS n b.body
  | none => []

/-- `f`'s `if` conditions at line `n` in `P`. -/
def condsAt (P : Program) (f : String) (n : Nat) : List Ast.Expr :=
  match defBody? P f with
  | some b => condsS n b.body
  | none => []

/-- The argument at zero-based index `k` of each call that is an
expression statement at line `n` of `f` in `P` (a nested call is not
seen). -/
def argAt (P : Program) (f : String) (n k : Nat) : List Ast.Expr :=
  (stmtsAt P f n).filterMap fun
    | .expr (.mk (.call _ args _ _) _ _ _) => args[k]?
    | _ => none

/-- nauty.c. -/
abbrev nyP : Program := TrackerTheorems.NautyCanon.nauty

/-- A position in nauty.c. -/
abbrev nc (l c o : Nat) : SrcPos := { file := "cache/nauty/unpacked/nauty2_9_3/nauty.c", line := l, col := c, offset := o }

/-- `int`. -/
abbrev tI : QualType := .mk (.int .int) {} none
/-- `unsigned long`. -/
abbrev tUL : QualType := .mk (.int .ulong) {} none
/-- `setword`. -/
abbrev tSW : QualType := .mk (.int .ulong) {} (some "setword")
/-- `set`. -/
abbrev tSt : QualType := .mk (.int .ulong) {} (some "set")
/-- `setword *`. -/
abbrev tSWP : QualType := .mk (.pointer tSW) {} none
/-- `set *`. -/
abbrev tStP : QualType := .mk (.pointer tSt) {} none
/-- `const set *`. -/
abbrev tCStP : QualType := .mk (.pointer (.mk (.int .ulong) { const := true } (some "set"))) {} none

/-- A static of the unit. -/
abbrev gl (s : String) : VarRef := .global s none

/-- The variable `r` as an lvalue. -/
abbrev lv (r : VarRef) (t : QualType) (l : SrcPos) : Ast.Expr := .mk (.var r) t .lvalue l

/-- The value of the variable `r`, its two nodes at `l`. -/
abbrev rd (r : VarRef) (t : QualType) (l : SrcPos) : Ast.Expr :=
  .mk (.conv .lvalue (lv r t l) false false []) t .rvalue l

/-! #### `EMPTYSET` (nauty.c:429, :442, :477) -/

/-- The positions of an `EMPTYSET` expansion: the first statement's
(`i`), the test's (`c`), the body's (`b`). -/
structure EsPos where
  i₁ : SrcPos
  i₂ : SrcPos
  i₃ : SrcPos
  i₄ : SrcPos
  i₅ : SrcPos
  c₁ : SrcPos
  c₂ : SrcPos
  c₃ : SrcPos
  b₁ : SrcPos
  b₂ : SrcPos
  b₃ : SrcPos
  b₄ : SrcPos
  b₅ : SrcPos

/-- `(setword*)act`. -/
abbrev castAct (act : String) (l : SrcPos) : Ast.Expr :=
  .mk (.conv .cast (rd (gl act) tStP l) true false []) tSWP .rvalue l

/-- `es_ = (setword*)act + m`. -/
abbrev esInit (x act : String) (p : EsPos) : Ast.Expr :=
  .mk (.assign (lv (.local x) tSWP p.i₁) (upR (castAct act p.i₂) (rd (gl "m") tI p.i₃) 8 tSWP .rvalue p.i₄))
    tSWP .rvalue p.i₅

/-- `es_ > (setword*)act`. -/
abbrev esCond (x act : String) (p : EsPos) : Ast.Expr :=
  .mk (.cmp .gt .pointer (rd (.local x) tSWP p.c₁) (castAct act p.c₂) false) tI .rvalue p.c₃

/-- `*--es_ = 0`. -/
abbrev esBody (x : String) (p : EsPos) : Ast.Expr :=
  .mk (.assign (.mk (.deref (.mk (.ptrIncDec true false (lv (.local x) tSWP p.b₁) 8) tSWP .rvalue p.b₂) false) tSW
    .lvalue p.b₃) (.mk (.conv .assign (.mk (.intConst 0) tI .rvalue p.b₄) false false []) tSW .rvalue p.b₄)) tUL .rvalue p.b₅

/-- The expansion: its first statement, the loop (its body the statement
`*--es_ = 0;`), the body again (inside the loop). -/
abbrev esStmts (x act : String) (p : EsPos) : List Stmt :=
  [.expr (esInit x act p), .for (some (esCond x act p)) none (.expr (esBody x p)) .expr, .expr (esBody x p)]

/-- nauty.c:429's positions. -/
abbrev p429 : EsPos := ⟨nc 429 29 9935, nc 429 46 9952, nc 429 55 9961, nc 429 53 9959, nc 429 33 9939,
  nc 429 59 9965, nc 429 76 9982, nc 429 63 9969,
  nc 429 89 9995, nc 429 87 9993, nc 429 86 9992, nc 429 93 9999, nc 429 92 9998⟩

/-- nauty.c:477's positions. -/
abbrev p477 : EsPos := ⟨nc 477 25 11526, nc 477 42 11543, nc 477 53 11554, nc 477 51 11552, nc 477 29 11530,
  nc 477 57 11558, nc 477 74 11575, nc 477 61 11562,
  nc 477 89 11590, nc 477 87 11588, nc 477 86 11587, nc 477 93 11594, nc 477 92 11593⟩

theorem stmts429 : stmtsAt nyP "nauty" 429 = esStmts "es_" "active" p429 := by rfl

/-- nauty.c:442's positions (`EMPTYSET(active, m)` on the `active_arg == NULL` path). -/
abbrev p442 : EsPos := ⟨nc 442 33 10403, nc 442 50 10420, nc 442 59 10429, nc 442 57 10427, nc 442 37 10407,
  nc 442 63 10433, nc 442 80 10450, nc 442 67 10437,
  nc 442 93 10463, nc 442 91 10461, nc 442 90 10460, nc 442 97 10467, nc 442 96 10466⟩

theorem stmts442 : stmtsAt nyP "nauty" 442 = esStmts "es_.0" "active" p442 := by rfl
theorem stmts477 : stmtsAt nyP "nauty" 477 = esStmts "es_.1" "fixedpts" p477 := by rfl

/-! #### `worktop = workspace + k` (nauty.c:488) -/

/-- `worksize - worksize % (2*m)`. -/
abbrev k488 : Ast.Expr :=
  .mk (.arith .sub (.signed 32) (rd (.local "worksize") tI (nc 488 28 11804))
    (.mk (.arith .rem (.signed 32) (rd (.local "worksize") tI (nc 488 39 11815))
      (.mk (.arith .mul (.signed 32) (.mk (.intConst 2) tI .rvalue (nc 488 51 11827)) (rd (gl "m") tI (nc 488 55 11831))
        false) tI .rvalue (nc 488 53 11829)) false) tI .rvalue (nc 488 48 11824)) false) tI .rvalue (nc 488 37 11813)

/-- `worktop = workspace + k`. -/
abbrev w488 : Ast.Expr :=
  .mk (.assign (lv (gl "worktop") tStP (nc 488 5 11781))
    (upR (rd (gl "workspace") tStP (nc 488 15 11791)) k488 8 tStP .rvalue (nc 488 25 11801))) tStP .rvalue (nc 488 13 11789)

theorem stmts488 : stmtsAt nyP "nauty" 488 = [.expr w488] := by rfl

/-! #### `fmptr += 2*M`, `fmptr -= 2*M` (processnode) -/

/-- `2*M`, its nodes at `l₂ l₃ l₄`. -/
abbrev twoM (l₂ l₃ l₄ : SrcPos) : Ast.Expr :=
  .mk (.arith .mul (.signed 32) (.mk (.intConst 2) tI .rvalue l₂) (rd (gl "m") tI l₃) false) tI .rvalue l₄

/-- `fmptr += 2*M` (`-=` if `sub`). -/
abbrev fmCpd (sub : Bool) (l₁ l₂ l₃ l₄ l₅ : SrcPos) : Ast.Expr :=
  .mk (.ptrCompoundAssign (lv (gl "fmptr") tStP l₁) (twoM l₂ l₃ l₄) 8 sub) tStP .rvalue l₅

/-- `fmptr == worktop`. -/
abbrev fmEq (l₁ l₂ l₃ : SrcPos) : Ast.Expr :=
  .mk (.cmp .eq .pointer (rd (gl "fmptr") tStP l₁) (rd (gl "worktop") tStP l₂) false) tI .rvalue l₃

theorem stmts985 : stmtsAt nyP "processnode" 985 =
    [.expr (fmCpd false (nc 985 9 23532) (nc 985 18 23541) (nc 985 22 23545) (nc 985 20 23543) (nc 985 15 23538))] := by
  rfl
theorem stmts998 : stmtsAt nyP "processnode" 998 =
    [.expr (fmCpd false (nc 998 9 24105) (nc 998 18 24114) (nc 998 22 24118) (nc 998 20 24116) (nc 998 15 24111))] := by
  rfl
theorem stmts1046 : stmtsAt nyP "processnode" 1046 =
    [.expr (fmCpd false (nc 1046 9 25804) (nc 1046 18 25813) (nc 1046 22 25817) (nc 1046 20 25815)
      (nc 1046 15 25810))] := by
  rfl
theorem stmts983 : stmtsAt nyP "processnode" 983 =
    [.expr (fmCpd true (nc 983 31 23464) (nc 983 40 23473) (nc 983 44 23477) (nc 983 42 23475) (nc 983 37 23470))] := by
  rfl
theorem stmts996 : stmtsAt nyP "processnode" 996 =
    [.expr (fmCpd true (nc 996 31 24037) (nc 996 40 24046) (nc 996 44 24050) (nc 996 42 24048) (nc 996 37 24043))] := by
  rfl
theorem stmts1044 : stmtsAt nyP "processnode" 1044 =
    [.expr (fmCpd true (nc 1044 31 25724) (nc 1044 40 25733) (nc 1044 44 25737) (nc 1044 42 25735)
      (nc 1044 37 25730))] := by
  rfl

theorem conds983 : condsAt nyP "processnode" 983 = [fmEq (nc 983 13 23446) (nc 983 22 23455) (nc 983 19 23452)] := by
  rfl
theorem conds996 : condsAt nyP "processnode" 996 = [fmEq (nc 996 13 24019) (nc 996 22 24028) (nc 996 19 24025)] := by
  rfl
theorem conds1044 : condsAt nyP "processnode" 1044 =
    [fmEq (nc 1044 13 25706) (nc 1044 22 25715) (nc 1044 19 25712)] := by
  rfl

/-! #### `fmptr + M`, `fmptr - M` (call arguments) -/

/-- `fmptr + M` (`-` if `sub`). -/
abbrev fmM (sub : Bool) (l₁ l₂ l₃ : SrcPos) : Ast.Expr :=
  .mk (.ptrAdd (rd (gl "fmptr") tStP l₁) (rd (gl "m") tI l₂) 8 sub) tStP .rvalue l₃

/-- `fmptr - M`, converted to `const set *`. -/
abbrev fmMc (l₁ l₂ l₃ : SrcPos) : Ast.Expr :=
  .mk (.conv .pointerToPointer (fmM true l₁ l₂ l₃) false false []) tCStP .rvalue l₃

theorem args984 : argAt nyP "processnode" 984 2 = [fmM false (nc 984 31 23510) (nc 984 37 23516) (nc 984 36 23515)] := by
  rfl
theorem args997 : argAt nyP "processnode" 997 2 = [fmM false (nc 997 31 24083) (nc 997 37 24089) (nc 997 36 24088)] := by
  rfl
theorem args1045 : argAt nyP "processnode" 1045 4 =
    [fmM false (nc 1045 43 25782) (nc 1045 49 25788) (nc 1045 48 25787)] := by
  rfl
theorem args686 : argAt nyP "firstpathnode0" 686 1 = [fmMc (nc 686 34 16876) (nc 686 40 16882) (nc 686 39 16881)] := by
  rfl
theorem args820 : argAt nyP "othernode0" 820 1 = [fmMc (nc 820 26 20364) (nc 820 32 20370) (nc 820 31 20369)] := by
  rfl
theorem args844 : argAt nyP "othernode0" 844 1 = [fmMc (nc 844 30 20975) (nc 844 36 20981) (nc 844 35 20980)] := by
  rfl

/-! ### Values -/

section
variable {L : Linked} {A : Act} {M : Mem}

theorem pv_castAct {act : String} {l : SrcPos} {p : Ptr} (h : readPtr ⟨L, A⟩ M (gl act) tStP = some p) :
    ptrVal ⟨L, A⟩ M (castAct act l) = some p := by
  simp only [ptrVal, h]; rfl

theorem pv_rd {r : VarRef} {t : QualType} {l : SrcPos} {p : Ptr} (h : readPtr ⟨L, A⟩ M r t = some p) :
    ptrVal ⟨L, A⟩ M (rd r t l) = some p := by
  simp [ptrVal, h]

theorem v_rd {r : VarRef} {t : QualType} {l : SrcPos} {v : Int} (h : readVal ⟨L, A⟩ M r t = some v) :
    pureVal ⟨L, A⟩ M (rd r t l) = some v := by
  simp [pureVal, h]

theorem v_twoM {l₂ l₃ l₄ : SrcPos} (h : readVal ⟨L, A⟩ M (gl "m") tI = some 2) :
    pureVal ⟨L, A⟩ M (twoM l₂ l₃ l₄) = some 4 := by
  simp only [pureVal, h]; rfl

/-- `worksize - worksize % (2*m)` at `worksize = 101`, `m = 2`: 100. -/
theorem v_k488 (hw : readVal ⟨L, A⟩ M (.local "worksize") tI = some 101) (hm : readVal ⟨L, A⟩ M (gl "m") tI = some 2) :
    pureVal ⟨L, A⟩ M k488 = some 100 := by
  simp only [pureVal, hw, hm]; rfl

/-- At `worksize = 4` (nauty's own `defltwork` path sets `worksize` to
`2*m` words, whatever the retained allocation's capacity), `m = 2`: 4. -/
theorem v_k488d (hw : readVal ⟨L, A⟩ M (.local "worksize") tI = some 4) (hm : readVal ⟨L, A⟩ M (gl "m") tI = some 2) :
    pureVal ⟨L, A⟩ M k488 = some 4 := by
  simp only [pureVal, hw, hm]; rfl

end

/-! ### `EMPTYSET` -/

section
variable {L : Linked} {heap : Bool} {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop}
  {log : List Event} {m₀ : Mem} {A : Act} {S : List Scope} {M : Mem} {k : Cont} {stk : List Frame}

/-- **`es_ = (setword*)active + m;`, `active` an uncommitted ambiguity**
(nauty.c:429, :442, :477; `stmts429`, `stmts442`, `stmts477`), `m = 2`: the class is
committed to the upper block `b₂`, of at least two words, and `es_`
holds the pointer two words into it. -/
theorem reach_esInit (hIK : IKeep I K) (hF : FrB heap L m₀ A S M) {x act : String} {p : EsPos} {s : Slot}
    (hl : look S x = some s) (hlay : s.lay = .ptr) (hlo : LayOK L A tSWP .ptr) {b₁ b₂ : BlockId} {j : Nat}
    {ps : PtrSub} (ha : readPtr ⟨L, A⟩ M (gl act) tStP = some (.amb b₁ b₂ j ps)) (hj : M.choiceOf j = none)
    (hm : readVal ⟨L, A⟩ M (gl "m") tI = some 2) {blk : Block} (hb : M.blocks b₂ = some blk)
    (hal : blk.alive = true) (hob : blk.isObject = true) (hsz : 16 ≤ blk.size) (hK : ∀ b, K b → b < m₀.next)
    (hI : I (.stmt (.expr (esInit x act p)) k A stk M, log))
    (h : ∀ M', FrB heap L (m₀.commit (.amb b₁ b₂ j ps) true) A (upd S x (.ptr (.blk b₂ 16 ps))) M' →
      M'.choiceOf j = some true → I (.stmt .null k A stk M', log) →
      Reach (openLTS L E) I W Q (.stmt .null k A stk M', log)) :
    Reach (openLTS L E) I W Q (.stmt (.expr (esInit x act p)) k A stk M, log) :=
  reach_vcg_assignAmbUp (y := 2) (sz := 8) hIK hF hl hlay hlo (pv_castAct ha) hj (v_rd hm) hb hal hob (by decide)
    (by push_cast; omega) hK hI fun M' hF' _ hc hI' => h M' hF' hc hI'

/-- **The loop test `es_ > (setword*)active`** with `active` the committed
class and `es_` at byte `o` of `b₂`: true at `o = 16` (entry, `m = 2`),
false at `o = 0` (after two words cleared). -/
theorem cv_esCond {x act : String} {p : EsPos} {s : Slot} (hF : FrB heap L m₀ A S M) (hl : look S x = some s)
    (hlay : s.lay = .ptr) (hlo : LayOK L A tSWP .ptr) {b₁ b₂ : BlockId} {j : Nat} {ps : PtrSub} {o : Nat}
    (hv : s.v = .ptr (.blk b₂ o ps)) (ha : readPtr ⟨L, A⟩ M (gl act) tStP = some (.amb b₁ b₂ j ps))
    (hc : M.choiceOf j = some true) (hlive : M.isLiveObject b₂) :
    condVal ⟨L, A⟩ M (esCond x act p) = some (if 0 < o then 1 else 0) := by
  rw [cv_ptrRelAmbR (by simp) (hF.ptrVal hl hlay hv hlo) (pv_castAct ha) hc hlive]
  simp [cmpNum]

/-- `c_val` gives the test from the operands' values and the choice. -/
example {x act : String} {p : EsPos} {b₁ b₂ : BlockId} {j : Nat} {ps : PtrSub}
    (hx : ptrVal ⟨L, A⟩ M (rd (.local x) tSWP p.c₁) = some (.blk b₂ 16 ps))
    (ha : ptrVal ⟨L, A⟩ M (castAct act p.c₂) = some (.amb b₁ b₂ j ps))
    (hc : M.choiceOf j = some true) (hlive : M.isLiveObject b₂) :
    condVal ⟨L, A⟩ M (esCond x act p) = some 1 := by
  c_val

example {x act : String} {p : EsPos} {b₁ b₂ : BlockId} {j : Nat} {ps : PtrSub}
    (hx : ptrVal ⟨L, A⟩ M (rd (.local x) tSWP p.c₁) = some (.blk b₂ 0 ps))
    (ha : ptrVal ⟨L, A⟩ M (castAct act p.c₂) = some (.amb b₁ b₂ j ps))
    (hc : M.choiceOf j = some true) (hlive : M.isLiveObject b₂) :
    condVal ⟨L, A⟩ M (esCond x act p) = some 0 := by
  c_val

/-- **The loop entered** at `es_` 16 bytes into `b₂`, on a heap frame. -/
example (hIK : IKeep I K) (hF : FrB true L m₀ A S M) {x act : String} {p : EsPos} {s : Slot}
    (hl : look S x = some s) (hlay : s.lay = .ptr) (hlo : LayOK L A tSWP .ptr) {b₁ b₂ : BlockId} {j : Nat}
    {ps : PtrSub} (hv : s.v = .ptr (.blk b₂ 16 ps)) (ha : readPtr ⟨L, A⟩ M (gl act) tStP = some (.amb b₁ b₂ j ps))
    (hc : M.choiceOf j = some true) (hlive : M.isLiveObject b₂) (hK : ∀ b, K b → b < m₀.next)
    (hI : I (.stmt (.for (some (esCond x act p)) none (.expr (esBody x p)) .expr) k A stk M, log))
    (ht : ∀ cs M', FrB true L (addCons m₀ cs) A S M' →
      I (.stmt (.expr (esBody x p)) (.loopFor (some (esCond x act p)) none (.expr (esBody x p)) .expr k) A stk M', log) →
      Reach (openLTS L E) I W Q
        (.stmt (.expr (esBody x p)) (.loopFor (some (esCond x act p)) none (.expr (esBody x p)) .expr k) A stk M', log)) :
    Reach (openLTS L E) I W Q (.stmt (.for (some (esCond x act p)) none (.expr (esBody x p)) .expr) k A stk M, log) :=
  reach_vcg_forC hIK hF (cv_esCond hF hl hlay hlo hv ha hc hlive) hK hI (fun cs M' hF' _ _ hI' => ht cs M' hF' hI')
    fun _ _ _ _ h0 _ => absurd h0 (by decide)

/-- **The loop left** at `es_` at `b₂`'s start, on a heap frame. -/
example (hIK : IKeep I K) (hF : FrB true L m₀ A S M) {x act : String} {p : EsPos} {s : Slot}
    (hl : look S x = some s) (hlay : s.lay = .ptr) (hlo : LayOK L A tSWP .ptr) {b₁ b₂ : BlockId} {j : Nat}
    {ps : PtrSub} (hv : s.v = .ptr (.blk b₂ 0 ps)) (ha : readPtr ⟨L, A⟩ M (gl act) tStP = some (.amb b₁ b₂ j ps))
    (hc : M.choiceOf j = some true) (hlive : M.isLiveObject b₂) (hK : ∀ b, K b → b < m₀.next)
    (hI : I (.stmt (.for (some (esCond x act p)) none (.expr (esBody x p)) .expr) k A stk M, log))
    (hf : ∀ cs M', FrB true L (addCons m₀ cs) A S M' → I (.stmt .null k A stk M', log) →
      Reach (openLTS L E) I W Q (.stmt .null k A stk M', log)) :
    Reach (openLTS L E) I W Q (.stmt (.for (some (esCond x act p)) none (.expr (esBody x p)) .expr) k A stk M, log) :=
  reach_vcg_forC hIK hF (cv_esCond hF hl hlay hlo hv ha hc hlive) hK hI
    (fun _ _ _ _ hx _ => absurd (by decide) hx) fun cs M' hF' _ _ hI' => hf cs M' hF' hI'

/-! ### `worktop = workspace + k` -/

/-- **`worktop = workspace + k;`, `workspace` an uncommitted ambiguity**
(nauty.c:488, `stmts488`), the caller-supplied workspace (`ws_arg`) of
`worksize = 101` words, `m = 2`, so `k = 100`: the class committed,
`worktop` 800 bytes into `workspace`'s block. -/
theorem reach_w488 (hIK : IKeep I K) (hF : FrB heap L m₀ A S M) {b : BlockId}
    (hres : L.resolve A.unit "worktop" = some b) (hdv : declVol ⟨L, A⟩ (gl "worktop") = false)
    (hacc : accessOf L.target (L.enums A.unit) tStP = some (.ptr, 8)) (hs : SlotAt M b 0 8 8) (hb0 : b < m₀.next)
    (hsh : ∀ blk, M.blocks b = some blk → blk.shared = false) {b₁ b₂ : BlockId} {j : Nat} {ps : PtrSub}
    (ha : readPtr ⟨L, A⟩ M (gl "workspace") tStP = some (.amb b₁ b₂ j ps)) (hj : M.choiceOf j = none)
    (hw : readVal ⟨L, A⟩ M (.local "worksize") tI = some 101) (hm : readVal ⟨L, A⟩ M (gl "m") tI = some 2)
    {blk : Block} (hb : M.blocks b₂ = some blk) (hal : blk.alive = true) (hob : blk.isObject = true)
    (hsz : 800 ≤ blk.size) (hKb : ¬ K b) (hK : ∀ b, K b → b < m₀.next)
    (hI : I (.stmt (.expr w488) k A stk M, log))
    (h : ∀ M', FrB heap L (storePtrMem (m₀.commit (.amb b₁ b₂ j ps) true) b 0 (.blk b₂ 800 ps)) A S M' →
      M'.choiceOf j = some true → I (.stmt .null k A stk M', log) →
      Reach (openLTS L E) I W Q (.stmt .null k A stk M', log)) :
    Reach (openLTS L E) I W Q (.stmt (.expr w488) k A stk M, log) :=
  reach_vcg_assignAmbUpStatic (y := 100) (sz := 8) hIK hF hres hdv rfl hacc hs hb0 hsh (pv_rd ha) hj
    (v_k488 hw hm) hb hal hob (by decide) (by push_cast; omega) hKb hK hI fun hF' _ hc hI' => h _ hF' hc hI'

/-- **The same on nauty's own workspace**, the exact-capacity case:
`defltwork` allocated at nauty.c:355 for this call's `2*m` words (a
block retained from an earlier, larger call would be bigger, and
`worktop` inside it), `worksize = 2*m`, `m = 2`, so `k = 4`: `worktop`
32 bytes into the 32-byte block, one past its end (C17 6.5.6p8). -/
theorem reach_w488d (hIK : IKeep I K) (hF : FrB heap L m₀ A S M) {b : BlockId}
    (hres : L.resolve A.unit "worktop" = some b) (hdv : declVol ⟨L, A⟩ (gl "worktop") = false)
    (hacc : accessOf L.target (L.enums A.unit) tStP = some (.ptr, 8)) (hs : SlotAt M b 0 8 8) (hb0 : b < m₀.next)
    (hsh : ∀ blk, M.blocks b = some blk → blk.shared = false) {b₁ b₂ : BlockId} {j : Nat} {ps : PtrSub}
    (ha : readPtr ⟨L, A⟩ M (gl "workspace") tStP = some (.amb b₁ b₂ j ps)) (hj : M.choiceOf j = none)
    (hw : readVal ⟨L, A⟩ M (.local "worksize") tI = some 4) (hm : readVal ⟨L, A⟩ M (gl "m") tI = some 2)
    {blk : Block} (hb : M.blocks b₂ = some blk) (hal : blk.alive = true) (hob : blk.isObject = true)
    (hsz : blk.size = 32) (hKb : ¬ K b) (hK : ∀ b, K b → b < m₀.next)
    (hI : I (.stmt (.expr w488) k A stk M, log))
    (h : ∀ M', FrB heap L (storePtrMem (m₀.commit (.amb b₁ b₂ j ps) true) b 0 (.blk b₂ 32 ps)) A S M' →
      M'.choiceOf j = some true → I (.stmt .null k A stk M', log) →
      Reach (openLTS L E) I W Q (.stmt .null k A stk M', log)) :
    Reach (openLTS L E) I W Q (.stmt (.expr w488) k A stk M, log) :=
  reach_vcg_assignAmbUpStatic (y := 4) (sz := 8) hIK hF hres hdv rfl hacc hs hb0 hsh (pv_rd ha) hj
    (v_k488d hw hm) hb hal hob (by decide) (by push_cast; omega) hKb hK hI fun hF' _ hc hI' => h _ hF' hc hI'

/-- **The exact-capacity case with the frame facts**
(`reach_vcg_assignAmbUpStaticF`, `malloc`'s whole-object ambiguity):
after the statement, `worktop`'s cell points one past the end of the
32-byte block (`PtrToAt` at offset 32, the block's size kept by the
`HeapFrame`), and the entry side is a call's frame writing only
`worktop`'s block; every export is passed on, the memories at offset
32. -/
theorem reach_w488dF (hIK : IKeep I K) (hF : FrB heap L m₀ A S M) (hf₀ : VerifiedCC.Logic.Mem.Fresh m₀)
    {b : BlockId}
    (hres : L.resolve A.unit "worktop" = some b) (hdv : declVol ⟨L, A⟩ (gl "worktop") = false)
    (hacc : accessOf L.target (L.enums A.unit) tStP = some (.ptr, 8)) (hs : SlotAt M b 0 8 8) (hb0 : b < m₀.next)
    (hsh : ∀ blk, M.blocks b = some blk → blk.shared = false) {b₁ b₂ : BlockId} {j : Nat}
    (ha : readPtr ⟨L, A⟩ M (gl "workspace") tStP = some (.amb b₁ b₂ j .whole)) (hj : M.choiceOf j = none)
    (hw : readVal ⟨L, A⟩ M (.local "worksize") tI = some 4) (hm : readVal ⟨L, A⟩ M (gl "m") tI = some 2)
    {blk : Block} (hb : M.blocks b₂ = some blk) (hal : blk.alive = true) (hob : blk.isObject = true)
    (hsz : blk.size = 32) (hKb : ¬ K b) (hK : ∀ b, K b → b < m₀.next)
    (hI : I (.stmt (.expr w488) k A stk M, log))
    (h : ∀ m₀' M', m₀' = storePtrMem (m₀.commit (.amb b₁ b₂ j .whole) true) b 0 (.blk b₂ 32 .whole) →
      M' = storePtrMem (M.commit (.amb b₁ b₂ j .whole) true) b 0 (.blk b₂ 32 .whole) →
      FrB heap L m₀' A S M' → M'.choiceOf j = some true → PtrToAt M' b 0 b₂ 32 →
      M'.blockSize b₂ = 32 → HeapFrame m₀ m₀' [b] → HeapFrame M M' [b] →
      (∃ cs, VerifiedCC.Logic.KeepsOn m₀ m₀' [b] cs) → m₀'.next = m₀.next → M'.next = M.next →
      I (.stmt .null k A stk M', log) → Reach (openLTS L E) I W Q (.stmt .null k A stk M', log)) :
    Reach (openLTS L E) I W Q (.stmt (.expr w488) k A stk M, log) :=
  reach_vcg_assignAmbUpStaticF (y := 4) (sz := 8) hIK hF hf₀ hres hdv rfl hacc hs hb0 hsh (pv_rd ha) hj
    (v_k488d hw hm) hb hal hob (by decide) (by push_cast; omega) hKb hK hI
    fun m₀' M' e₀ e hF' _ hc hm hM hC hn hn' hp hI' =>
      h m₀' M' e₀ e hF' hc hp (by rw [hM.size]; simp [Mem.blockSize, hb, hsz]) hm hM hC hn hn' hI'

end

/-! ### `fmptr` on the committed class -/

section
variable {L : Linked} {heap : Bool} {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop}
  {log : List Event} {m₀ : Mem} {A : Act} {S : List Scope} {M : Mem} {k : Cont} {stk : List Frame}

/-- **`fmptr += 2*M;` with `fmptr` the committed class** (nauty.c:985,
:998, :1046; `stmts985`, …), `M = 2`: `fmptr` 32 bytes into `b₂`. -/
theorem reach_fmUp (hIK : IKeep I K) (hF : FrB heap L m₀ A S M) {b : BlockId} {l₁ l₂ l₃ l₄ l₅ : SrcPos}
    (hres : L.resolve A.unit "fmptr" = some b) (hdv : declVol ⟨L, A⟩ (gl "fmptr") = false)
    (hacc : accessOf L.target (L.enums A.unit) tStP = some (.ptr, 8)) {b₁ b₂ : BlockId} {j : Nat} {ps : PtrSub}
    (hcl : ptrCellAt M b 0 8 = some (.amb b₁ b₂ j ps)) (hc : M.choiceOf j = some true) (hs : SlotAt M b 0 8 8)
    (hb0 : b < m₀.next) (hsh : ∀ blk, M.blocks b = some blk → blk.shared = false)
    (hm : readVal ⟨L, A⟩ M (gl "m") tI = some 2) {blk : Block} (hb : M.blocks b₂ = some blk) (hal : blk.alive = true)
    (hob : blk.isObject = true) (hsz : 32 ≤ blk.size) (hKb : ¬ K b) (hK : ∀ b, K b → b < m₀.next)
    (hI : I (.stmt (.expr (fmCpd false l₁ l₂ l₃ l₄ l₅)) k A stk M, log))
    (h : ∀ M', FrB heap L (storePtrMem m₀ b 0 (.blk b₂ 32 ps)) A S M' → I (.stmt .null k A stk M', log) →
      Reach (openLTS L E) I W Q (.stmt .null k A stk M', log)) :
    Reach (openLTS L E) I W Q (.stmt (.expr (fmCpd false l₁ l₂ l₃ l₄ l₅)) k A stk M, log) := by
  have hadd : addPtr M (.amb b₁ b₂ j ps) (cpdBy false 4 8) = some (.blk b₂ ((((0 : Nat) : Int) + cpdBy false 4 8).toNat) ps) := by
    rw [addPtr_amb, ite_eq_left hc]
    simp only [addPtr, hb, cpdBy]
    rw [ite_eq_left (by refine ⟨hal, hob, Nat.zero_le _, ?_, ?_⟩ <;> simp <;> omega)]
  exact reach_vcg_ptrCompoundStatic hIK hF hres hdv rfl hacc hcl (litC_amb_true hc) hs hb0 hsh (v_twoM hm) hadd hKb hK
    hI fun hF' _ hI' => h _ hF' hI'

/-- **`fmptr -= 2*M;` on the literal `fmptr` at `worktop`** (the `then`
arms at nauty.c:983, :996, :1044; `stmts983`, …), 32 bytes into `b₂`,
`M = 2`: `fmptr` back at `b₂`'s start. -/
theorem reach_fmDown (hIK : IKeep I K) (hF : FrB heap L m₀ A S M) {b : BlockId} {l₁ l₂ l₃ l₄ l₅ : SrcPos}
    (hres : L.resolve A.unit "fmptr" = some b) (hdv : declVol ⟨L, A⟩ (gl "fmptr") = false)
    (hacc : accessOf L.target (L.enums A.unit) tStP = some (.ptr, 8)) {b₂ : BlockId} {ps : PtrSub}
    (hcl : ptrCellAt M b 0 8 = some (.blk b₂ 32 ps)) (hs : SlotAt M b 0 8 8)
    (hb0 : b < m₀.next) (hsh : ∀ blk, M.blocks b = some blk → blk.shared = false)
    (hm : readVal ⟨L, A⟩ M (gl "m") tI = some 2) {blk : Block} (hb : M.blocks b₂ = some blk) (hal : blk.alive = true)
    (hob : blk.isObject = true) (hsz : 32 ≤ blk.size) (hKb : ¬ K b) (hK : ∀ b, K b → b < m₀.next)
    (hI : I (.stmt (.expr (fmCpd true l₁ l₂ l₃ l₄ l₅)) k A stk M, log))
    (h : ∀ M', FrB heap L (storePtrMem m₀ b 0 (.blk b₂ 0 ps)) A S M' → I (.stmt .null k A stk M', log) →
      Reach (openLTS L E) I W Q (.stmt .null k A stk M', log)) :
    Reach (openLTS L E) I W Q (.stmt (.expr (fmCpd true l₁ l₂ l₃ l₄ l₅)) k A stk M, log) := by
  have hadd : addPtr M (.blk b₂ 32 ps) (cpdBy true 4 8) =
      some (.blk b₂ ((((32 : Nat) : Int) + cpdBy true 4 8).toNat) ps) := by
    simp only [addPtr, hb, cpdBy]
    rw [ite_eq_left (by refine ⟨hal, hob, hsz, ?_, ?_⟩ <;> simp <;> omega)]
  exact reach_vcg_ptrCompoundStatic hIK hF hres hdv rfl hacc hcl rfl hs hb0 hsh (v_twoM hm) hadd hKb hK
    hI fun hF' _ hI' => h _ hF' hI'

/-- **`fmptr == worktop`** (nauty.c:983, :996, :1044; `conds983`, …) with
`fmptr` the committed class and `worktop` at byte `o` of `b₂`: true just
when `o = 0`. -/
theorem cv_fmEq {l₁ l₂ l₃ : SrcPos} {b₁ b₂ : BlockId} {j : Nat} {ps ps' : PtrSub} {o : Nat}
    (hf : readPtr ⟨L, A⟩ M (gl "fmptr") tStP = some (.amb b₁ b₂ j ps))
    (hw : readPtr ⟨L, A⟩ M (gl "worktop") tStP = some (.blk b₂ o ps')) (hc : M.choiceOf j = some true)
    (hal : M.isAlive b₂) :
    condVal ⟨L, A⟩ M (fmEq l₁ l₂ l₃) = some (if 0 = o then 1 else 0) :=
  cv_ptrEqAmbL (pv_rd hf) hc (pv_rd hw) hal

/-- By `c_val`: `worktop` 800 bytes on, unequal. -/
example {l₁ l₂ l₃ : SrcPos} {b₁ b₂ : BlockId} {j : Nat} {ps ps' : PtrSub}
    (hf : ptrVal ⟨L, A⟩ M (rd (gl "fmptr") tStP l₁) = some (.amb b₁ b₂ j ps))
    (hw : ptrVal ⟨L, A⟩ M (rd (gl "worktop") tStP l₂) = some (.blk b₂ 800 ps')) (hc : M.choiceOf j = some true)
    (hal : M.isAlive b₂) :
    condVal ⟨L, A⟩ M (fmEq l₁ l₂ l₃) = some 0 := by
  c_val

/-- **The argument `fmptr + M`** (nauty.c:984, :997, :1045; `args984`, …)
with `fmptr` the committed class, `M = 2`: 16 bytes into `b₂`. -/
theorem pv_fmUp {l₁ l₂ l₃ : SrcPos} {b₁ b₂ : BlockId} {j : Nat} {ps : PtrSub}
    (hf : readPtr ⟨L, A⟩ M (gl "fmptr") tStP = some (.amb b₁ b₂ j ps)) (hc : M.choiceOf j = some true)
    (hm : readVal ⟨L, A⟩ M (gl "m") tI = some 2) {blk : Block} (hb : M.blocks b₂ = some blk) (hal : blk.alive = true)
    (hob : blk.isObject = true) (hsz : 16 ≤ blk.size) :
    ptrVal ⟨L, A⟩ M (fmM false l₁ l₂ l₃) = some (.blk b₂ 16 ps) := by
  simp only [ptrVal, hf, v_rd hm]
  rw [addPtr_amb, ite_eq_left hc]
  simp only [addPtr, hb]
  rw [ite_eq_left (by refine ⟨hal, hob, Nat.zero_le _, ?_, ?_⟩ <;> simp <;> omega)]
  rfl

/-- **The argument `fmptr - M`** (nauty.c:686, :820, :844; `args686`, …)
once `fmptr` has moved to the literal 32 bytes into `b₂`: 16 bytes into
it, as a `const set *`. -/
theorem pv_fmDown {l₁ l₂ l₃ : SrcPos} {b₂ : BlockId} {ps : PtrSub}
    (hf : readPtr ⟨L, A⟩ M (gl "fmptr") tStP = some (.blk b₂ 32 ps))
    (hm : readVal ⟨L, A⟩ M (gl "m") tI = some 2) {blk : Block} (hb : M.blocks b₂ = some blk) (hal : blk.alive = true)
    (hob : blk.isObject = true) (hsz : 32 ≤ blk.size) :
    ptrVal ⟨L, A⟩ M (fmMc l₁ l₂ l₃) = some (.blk b₂ 16 ps) := by
  have hp : ptrVal ⟨L, A⟩ M (fmM true l₁ l₂ l₃) = some (.blk b₂ 16 ps) := by
    simp only [ptrVal, hf, v_rd hm, ↓reduceIte, addPtr, hb]
    rw [ite_eq_left (by refine ⟨hal, hob, by omega, ?_, ?_⟩ <;> simp <;> omega)]
    rfl
  show (match ptrVal ⟨L, A⟩ M (fmM true l₁ l₂ l₃) with
    | some p => castPtr ⟨L, A⟩ M tStP.ty tCStP.ty p
    | none => none) = _
  rw [hp]; rfl

end

/-! ### The automation -/

section
variable {L : Linked} {heap : Bool} {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop}
  {log : List Event} {m₀ : Mem} {A : Act} {S : List Scope} {M : Mem} {k : Cont} {stk : List Frame}

/-- **`fmptr += 2*M;` by `c_vcg`**, `fmptr`'s cell the committed class:
`c_side` gives the literal (`hlit`) from the choice. -/
example (hT : L.target = Target.x86_64_linux) (hIK : IKeep I K) (hF : FrB heap L m₀ A S M) {b : BlockId}
    {l₁ l₂ l₃ l₄ l₅ : SrcPos} (hres : L.resolve A.unit "fmptr" = some b) (hdv : declVol ⟨L, A⟩ (gl "fmptr") = false)
    {b₁ b₂ : BlockId} {j : Nat} {ps : PtrSub} (hcl : ptrCellAt M b 0 8 = some (.amb b₁ b₂ j ps))
    (hc : M.choiceOf j = some true) (hs : SlotAt M b 0 8 8) (hb0 : b < m₀.next)
    (hsh : ∀ blk, M.blocks b = some blk → blk.shared = false) (hy : pureVal ⟨L, A⟩ M (twoM l₂ l₃ l₄) = some 4)
    (hadd : addPtr M (.amb b₁ b₂ j ps) (cpdBy false 4 8) = some (.blk b₂ 32 ps)) (hKb : ¬ K b)
    (hK : ∀ b, K b → b < m₀.next) (hI : I (.stmt (.expr (fmCpd false l₁ l₂ l₃ l₄ l₅)) k A stk M, log))
    (hk : ∀ m₀' M', FrB heap L m₀' A S M' → ptrCellAt M' b 0 8 = some (.blk b₂ 32 ps) →
      I (.stmt .null k A stk M', log) → Reach (openLTS L E) I W Q (.stmt .null k A stk M', log)) :
    Reach (openLTS L E) I W Q (.stmt (.expr (fmCpd false l₁ l₂ l₃ l₄ l₅)) k A stk M, log) := by
  c_vcg
  case hadd => exact hadd
  exact hk _ _ ‹_› (by rw [ptrCellAt_storePtrMem hs.readAt]; rfl) ‹_›

end

section
variable {L : Linked} {heap : Bool} {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop}
  {log : List Event} {m₀ : Mem} {A : Act} {S : List Scope} {M : Mem} {k : Cont} {stk : List Frame}

/-- **`es_ = (setword*)active + m;` by `c_vcg`** (`reach_vcg_assignAmbUp`
through its `c_stmt` registration). -/
example (hT : L.target = Target.x86_64_linux) (hIK : IKeep I K) (hF : FrB heap L m₀ A S M) {x act : String}
    {p : EsPos} {s : Slot} (hl : look S x = some s) (hlay : s.lay = .ptr) (hlo : LayOK L A tSWP .ptr)
    {b₁ b₂ : BlockId} {j : Nat} {ps : PtrSub}
    (hq : ptrVal ⟨L, A⟩ M (castAct act p.i₂) = some (.amb b₁ b₂ j ps)) (hj : M.choiceOf j = none)
    (hy : pureVal ⟨L, A⟩ M (rd (gl "m") tI p.i₃) = some 2) {blk : Block} (hb : M.blocks b₂ = some blk)
    (hal : blk.alive = true) (hob : blk.isObject = true) (hsz : 16 ≤ blk.size) (hK : ∀ b, K b → b < m₀.next)
    (hI : I (.stmt (.expr (esInit x act p)) k A stk M, log))
    (h : ∀ M', FrB heap L (m₀.commit (.amb b₁ b₂ j ps) true) A (upd S x (.ptr (.blk b₂ 16 ps))) M' →
      M'.choiceOf j = some true → I (.stmt .null k A stk M', log) →
      Reach (openLTS L E) I W Q (.stmt .null k A stk M', log)) :
    Reach (openLTS L E) I W Q (.stmt (.expr (esInit x act p)) k A stk M, log) := by
  c_vcg
  all_goals first | exact h _ ‹_› ‹_› ‹_› | omega

/-- **`worktop = workspace + k;` by `c_vcg`** (`reach_vcg_assignAmbUpStatic`
through its `c_stmt` registration), the 800-byte case. -/
example (hT : L.target = Target.x86_64_linux) (hIK : IKeep I K) (hF : FrB heap L m₀ A S M) {b : BlockId}
    (hres : L.resolve A.unit "worktop" = some b) (hdv : declVol ⟨L, A⟩ (gl "worktop") = false)
    (hs : SlotAt M b 0 8 8) (hb0 : b < m₀.next)
    (hsh : ∀ blk, M.blocks b = some blk → blk.shared = false) {b₁ b₂ : BlockId} {j : Nat} {ps : PtrSub}
    (hq : ptrVal ⟨L, A⟩ M (rd (gl "workspace") tStP (nc 488 15 11791)) = some (.amb b₁ b₂ j ps))
    (hj : M.choiceOf j = none) (hy : pureVal ⟨L, A⟩ M k488 = some 100)
    {blk : Block} (hb : M.blocks b₂ = some blk) (hal : blk.alive = true) (hob : blk.isObject = true)
    (hsz : 800 ≤ blk.size) (hKb : ¬ K b) (hK : ∀ b, K b → b < m₀.next)
    (hI : I (.stmt (.expr w488) k A stk M, log))
    (h : ∀ M', FrB heap L (storePtrMem (m₀.commit (.amb b₁ b₂ j ps) true) b 0 (.blk b₂ 800 ps)) A S M' →
      M'.choiceOf j = some true → I (.stmt .null k A stk M', log) →
      Reach (openLTS L E) I W Q (.stmt .null k A stk M', log)) :
    Reach (openLTS L E) I W Q (.stmt (.expr w488) k A stk M, log) := by
  c_vcg
  all_goals first | exact h _ ‹_› ‹_› ‹_› | exact h _ ‹_› (by rw [VerifiedCC.Logic.setMem_choiceOf]; assumption) ‹_›

end

section
variable {X : Ctx} {m : Mem} {a b : Ast.Expr} {fe : Bool} {ty : QualType} {cat : ValueCat} {loc : SrcPos}
  {b₁ b₁' bk : BlockId} {j j' : Nat} {s₁ s₂ : PtrSub}

/-! Each `c_val` rule of `AmbUp.lean` by `c_val`. -/

example (ha : ptrVal X m a = some (.amb b₁ bk j s₁)) (hc : m.choiceOf j = some true)
    (hb : ptrVal X m b = some (.blk bk 8 s₂)) (hl : m.isLiveObject bk) :
    condVal X m (.mk (.cmp .lt .pointer a b fe) ty cat loc) = some 1 := by c_val
example (ha : ptrVal X m a = some (.amb b₁ bk j s₁)) (hc : m.choiceOf j = some true)
    (hb : ptrVal X m b = some (.amb b₁' bk j' s₂)) (hc' : m.choiceOf j' = some true) (hl : m.isLiveObject bk) :
    condVal X m (.mk (.cmp .gt .pointer a b fe) ty cat loc) = some 0 := by c_val
example (ha : ptrVal X m a = some (.blk bk 0 s₁)) (hb : ptrVal X m b = some (.amb b₁ bk j s₂))
    (hc : m.choiceOf j = some true) (hal : m.isAlive bk) :
    condVal X m (.mk (.cmp .eq .pointer a b fe) ty cat loc) = some 1 := by c_val
example (ha : ptrVal X m a = some (.amb b₁ bk j s₁)) (hc : m.choiceOf j = some true)
    (hb : ptrVal X m b = some (.amb b₁' bk j' s₂)) (hc' : m.choiceOf j' = some true) (hal : m.isAlive bk) :
    condVal X m (.mk (.cmp .eq .pointer a b fe) ty cat loc) = some 1 := by c_val
example (ha : ptrVal X m a = some (.amb b₁ bk j s₁)) (hc : m.choiceOf j = some true)
    (hb : ptrVal X m b = some (.blk bk 16 s₂)) (hal : m.isAlive bk) :
    condVal X m (.mk (.cmp .ne .pointer a b fe) ty cat loc) = some 1 := by c_val
example (ha : ptrVal X m a = some (.blk bk 0 s₁)) (hb : ptrVal X m b = some (.amb b₁ bk j s₂))
    (hc : m.choiceOf j = some true) (hal : m.isAlive bk) :
    condVal X m (.mk (.cmp .ne .pointer a b fe) ty cat loc) = some 0 := by c_val
example (ha : ptrVal X m a = some (.amb b₁ bk j s₁)) (hc : m.choiceOf j = some true)
    (hb : ptrVal X m b = some (.amb b₁' bk j' s₂)) (hc' : m.choiceOf j' = some true) (hal : m.isAlive bk) :
    condVal X m (.mk (.cmp .ne .pointer a b fe) ty cat loc) = some 0 := by c_val

/-! Null against the committed class, `ambNonNullB` false, in both orders. -/

example (ha : ptrVal X m a = some (.amb b₁ bk j s₁)) (hc : m.choiceOf j = some true)
    (hb : ptrVal X m b = some (.addr 0)) (hn : ambNonNullB m b₁ bk = false) (hal : m.isAlive bk)
    (hnn : nonNullB m bk 0 = true) :
    condVal X m (.mk (.cmp .eq .pointer a b fe) ty cat loc) = some 0 := by c_val
example (ha : ptrVal X m a = some (.addr 0)) (hb : ptrVal X m b = some (.amb b₁ bk j s₂))
    (hc : m.choiceOf j = some true) (hn : ambNonNullB m b₁ bk = false) (hal : m.isAlive bk)
    (hnn : nonNullB m bk 0 = true) :
    condVal X m (.mk (.cmp .eq .pointer a b fe) ty cat loc) = some 0 := by c_val
example (ha : ptrVal X m a = some (.amb b₁ bk j s₁)) (hc : m.choiceOf j = some true)
    (hb : ptrVal X m b = some (.addr 0)) (hn : ambNonNullB m b₁ bk = false) (hal : m.isAlive bk)
    (hnn : nonNullB m bk 0 = true) :
    condVal X m (.mk (.cmp .ne .pointer a b fe) ty cat loc) = some 1 := by c_val
example (ha : ptrVal X m a = some (.addr 0)) (hb : ptrVal X m b = some (.amb b₁ bk j s₂))
    (hc : m.choiceOf j = some true) (hn : ambNonNullB m b₁ bk = false) (hal : m.isAlive bk)
    (hnn : nonNullB m bk 0 = true) :
    condVal X m (.mk (.cmp .ne .pointer a b fe) ty cat loc) = some 1 := by c_val

/-! `eqOutcome` on two operands neither an ambiguity is `ptrEqVal`,
definitionally. -/

example (b₁ o₁ b₂ o₂ : Nat) (s₁ s₂ : PtrSub) :
    eqOutcome m (.blk b₁ o₁ s₁) (.blk b₂ o₂ s₂) = ptrEqVal m (.blk b₁ o₁ s₁) (.blk b₂ o₂ s₂) := rfl
example (b o : Nat) (s : PtrSub) : eqOutcome m (.blk b o s) (.addr 0) = ptrEqVal m (.blk b o s) (.addr 0) := rfl
example (b o : Nat) (s : PtrSub) : eqOutcome m (.addr 0) (.blk b o s) = ptrEqVal m (.addr 0) (.blk b o s) := rfl

end

/-! ### Negative fixtures: no move, relational comparison, or equality
with a pointer into a block, on an uncommitted or lower-committed class;
null comparisons -/

section
variable {X : Ctx} {m : Mem} {b₁ b₂ : BlockId} {j : Nat} {ps : PtrSub}

/-- The pure layer moves no ambiguity whose class is not committed up. -/
theorem addPtr_amb_none (hc : m.choiceOf j ≠ some true) (k : Int) : addPtr m (.amb b₁ b₂ j ps) k = none := by
  rw [addPtr_amb, ite_eq_right hc]

/-- Its literal is itself. -/
theorem litC_amb_none (hc : m.choiceOf j ≠ some true) : litC m (.amb b₁ b₂ j ps) = .amb b₁ b₂ j ps := by
  simp [litC, hc]

example (hc : m.choiceOf j = none) : addPtr m (.amb b₁ b₂ j ps) 16 = none := addPtr_amb_none (by simp [hc]) _
example (hc : m.choiceOf j = some false) : addPtr m (.amb b₁ b₂ j ps) 16 = none := addPtr_amb_none (by simp [hc]) _

/-- No relational comparison with such an ambiguity. -/
theorem ptrRelVal_amb_none (hc : m.choiceOf j ≠ some true) (o : CmpOp) (q : Option Ptr) :
    ptrRelVal m o (some (litC m (.amb b₁ b₂ j ps))) q = none := by
  rw [litC_amb_none hc]; simp [ptrRelVal]

/-- No equality outcome with a pointer into a block. -/
theorem eqOutcome_amb_none (hc : m.choiceOf j ≠ some true) (b o : Nat) (s : PtrSub) :
    eqOutcome m (.amb b₁ b₂ j ps) (.blk b o s) = none := by
  simp [eqOutcome_eq, eqFall, ptrEqVal, litC_amb_none hc]

/-- An ambiguity committed up moves as its literal: not below its
block's start. -/
example (hc : m.choiceOf j = some true) : addPtr m (.amb b₁ b₂ j ps) (-8) = none := by
  rw [addPtr_amb, ite_eq_left hc]
  simp only [addPtr]
  split
  · rw [ite_eq_right (by omega)]
  · rfl

/-- Nor past its block's end, nor into a dead block. -/
example (hc : m.choiceOf j = some true) {blk : Block} (hb : m.blocks b₂ = some blk) (hsz : blk.size = 16) :
    addPtr m (.amb b₁ b₂ j ps) 17 = none := by
  rw [addPtr_amb, ite_eq_left hc]
  simp only [addPtr, hb]
  rw [ite_eq_right (by omega)]
example (hc : m.choiceOf j = some true) {blk : Block} (hb : m.blocks b₂ = some blk) (hal : blk.alive = false) :
    addPtr m (.amb b₁ b₂ j ps) 8 = none := by
  rw [addPtr_amb, ite_eq_left hc]
  simp only [addPtr, hb]
  rw [ite_eq_right (by simp [hal])]

/-- Null: unequal by `ptrEqVal` when both candidates are live and
non-null (`ambNonNullB`), whatever the choice; in either order. -/
example (hn : ambNonNullB m b₁ b₂ = true) : eqOutcome m (.amb b₁ b₂ j ps) (.addr 0) = some false := by
  simp [eqOutcome_eq, eqFall, ptrEqVal, hn]
example (hn : ambNonNullB m b₁ b₂ = true) : eqOutcome m (.addr 0) (.amb b₁ b₂ j ps) = some false := by
  simp [eqOutcome_eq, eqFall, ptrEqVal, hn]

/-- Null, the lower candidate not live and non-null (`ambNonNullB`
false), the class committed up: unequal by the literal; in either order. -/
example (hn : ambNonNullB m b₁ b₂ = false) (hc : m.choiceOf j = some true) (hal : m.aliveB b₂ = true)
    (hnn : nonNullB m b₂ 0 = true) : eqOutcome m (.amb b₁ b₂ j ps) (.addr 0) = some false := by
  simp [eqOutcome_eq, eqFall, ptrEqVal, hn, litC_amb_true hc, hal, hnn]
example (hn : ambNonNullB m b₁ b₂ = false) (hc : m.choiceOf j = some true) (hal : m.aliveB b₂ = true)
    (hnn : nonNullB m b₂ 0 = true) : eqOutcome m (.addr 0) (.amb b₁ b₂ j ps) = some false := by
  simp [eqOutcome_eq, eqFall, ptrEqVal, hn, litC_amb_true hc, hal, hnn]

/-- Uncommitted, the same: no outcome. -/
example (hn : ambNonNullB m b₁ b₂ = false) (hc : m.choiceOf j = none) :
    eqOutcome m (.amb b₁ b₂ j ps) (.addr 0) = none := by
  have hl : litC m (.amb b₁ b₂ j ps) = .amb b₁ b₂ j ps := litC_amb_none (by simp [hc])
  simp [eqOutcome_eq, eqFall, hl, ptrEqVal, hn]

variable {L : Linked} {A : Act} {M : Mem}

/-- `EMPTYSET`'s test against an uncommitted or lower-committed `active`
has no value. -/
example {x act : String} {p : EsPos} {q : Ptr} (hx : readPtr ⟨L, A⟩ M (.local x) tSWP = some q)
    (ha : readPtr ⟨L, A⟩ M (gl act) tStP = some (.amb b₁ b₂ j ps)) (hc : M.choiceOf j ≠ some true) :
    condVal ⟨L, A⟩ M (esCond x act p) = none := by
  have e : ptrRelVal M .gt (some (litC M q)) (some (litC M (.amb b₁ b₂ j ps))) = none := by
    rw [litC_amb_none hc]; unfold ptrRelVal; split <;> simp_all
  simpa [condVal, pv_rd hx, pv_castAct ha] using e

/-- Nor `fmptr == worktop`, `worktop` into a block. -/
example {l₁ l₂ l₃ : SrcPos} {b o : Nat} {s : PtrSub}
    (hf : readPtr ⟨L, A⟩ M (gl "fmptr") tStP = some (.amb b₁ b₂ j ps))
    (hw : readPtr ⟨L, A⟩ M (gl "worktop") tStP = some (.blk b o s)) (hc : M.choiceOf j ≠ some true) :
    condVal ⟨L, A⟩ M (fmEq l₁ l₂ l₃) = none := by
  simp [condVal, pv_rd hf, pv_rd hw, eqOutcome_amb_none hc]

/-- Nor `fmptr + M`. -/
example {l₁ l₂ l₃ : SrcPos} {y : Int} (hf : readPtr ⟨L, A⟩ M (gl "fmptr") tStP = some (.amb b₁ b₂ j ps))
    (hm : readVal ⟨L, A⟩ M (gl "m") tI = some y) (hc : M.choiceOf j ≠ some true) :
    ptrVal ⟨L, A⟩ M (fmM false l₁ l₂ l₃) = none := by
  simp only [ptrVal, hf, v_rd hm, addPtr_amb_none hc]

end

end VerifiedCC.Logic.VCG.Examples.AmbUpEx
