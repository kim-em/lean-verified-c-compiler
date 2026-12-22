/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Heapsort.PrintBody

/-!
# The parts of `sift`'s definition

The definition of `sift` in the frozen AST (`program`),

    static void sift(int i, int n) {
      for (;;) {
        int c = 2 * i + 1;
        struct rec t = { 0, 0 };
        if (c >= n)
          return;
        if (c + 1 < n && heap[c + 1].key > heap[c].key)
          c++;
        if (heap[i].key >= heap[c].key)
          return;
        t = heap[i];
        heap[i] = heap[c];
        heap[c] = t;
        i = c;
      }
    }

and its parts, named, with their shapes, proved by evaluation
(`siftBody_body`). The frontend gives `heap[k]` as `*(heap + k)`: the
decay of the array `heap` (`static struct rec heap[5000]`, entry 10 of
the unit's composites, `struct rec`), pointer arithmetic of 8-byte
elements, and the indirection (`heapE`); a member access `heap[k].key`
reads member 0 of entry 10 (`keyE`). Each structure assignment `l = r`
is an assignment whose right operand is the lvalue conversion of `r`, of
the structure type (C17 6.5.16.1p2, 6.3.2.1p2). The initialiser
`{ 0, 0 }` is two stores of `0` converted to `unsigned int`, one into
each member (C17 6.7.9p17).
-/

namespace TrackerTheorems.Heapsort

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.Logic

/-! ### Types -/

/-- `struct rec`, entry 10 of the unit's composites. -/
abbrev tRec : QualType := .mk (.composite 10) {} none
/-- `struct rec *`. -/
abbrev tPRec : QualType := .mk (.pointer tRec) {} none
/-- `struct rec[5000]`, `heap`'s type. -/
abbrev tHeap : QualType := .mk (.array tRec (.fixed 5000)) {} none
/-- `sift`'s type, `void (int, int)`, with a prototype. -/
abbrev siftFty : FunType := .mk tVoid [tInt, tInt] false true

/-! ### Expressions -/

/-- The `int` constant `k`. -/
abbrev cI (k : Int) (l : SrcPos) : Expr := .mk (.intConst k) tInt .rvalue l
/-- The `int` variable `x`, an lvalue. -/
abbrev lvI (x : String) (l : SrcPos) : Expr := .mk (.var (.local x)) tInt .lvalue l
/-- The rvalue of the `int` variable `x`. -/
abbrev rdI (x : String) (l₁ l₂ : SrcPos) : Expr := .mk (.conv .lvalue (lvI x l₁) false false []) tInt .rvalue l₂
/-- `e + 1`, `int`. -/
abbrev plus1 (e : Expr) (l₁ l₂ : SrcPos) : Expr := .mk (.arith .add (.signed 32) e (cI 1 l₁) false) tInt .rvalue l₂

/-- The global `heap`, an lvalue of type `struct rec[5000]`. -/
abbrev heapV (l : SrcPos) : Expr := .mk (.var (.global "heap" none)) tHeap .lvalue l

/-- `heap`, decayed to a pointer to its first record (C17 6.3.2.1p3). -/
abbrev heapD (l₀ l₁ : SrcPos) : Expr := .mk (.conv .arrayDecay (heapV l₀) false false []) tPRec .rvalue l₁

/-- `heap + k`, the pointer `k` records in (scale 8, C17 6.5.6p8). -/
abbrev heapAdd (k : Expr) (l : List SrcPos) : Expr := .mk (.ptrAdd (heapD l[0]! l[1]!) k 8 false) tPRec .rvalue l[2]!

/-- `heap[k]`, an lvalue of type `struct rec`: the frontend's
`*(heap + k)`. -/
abbrev heapE (k : Expr) (l : List SrcPos) : Expr := .mk (.deref (heapAdd k l) true) tRec .lvalue l[3]!

/-- `heap[k].key`, read (member 0). -/
abbrev keyE (k : Expr) (l : List SrcPos) : Expr :=
  .mk (.conv .lvalue (.mk (.member (heapE k l) 10 0) tUInt .lvalue l[4]!) false false []) tUInt .rvalue l[5]!

/-- The rvalue of the structure `r`, by lvalue conversion. -/
abbrev rdRec (r : Expr) (l : SrcPos) : Expr := .mk (.conv .lvalue r false false []) tRec .rvalue l

/-- The structure assignment `l = r`. -/
abbrev asgRec (lhs r : Expr) (l₁ l₂ : SrcPos) : Expr := .mk (.assign lhs (rdRec r l₁)) tRec .rvalue l₂

/-- The local `t`, an lvalue of type `struct rec`. -/
abbrev lvT (l : SrcPos) : Expr := .mk (.var (.local "t")) tRec .lvalue l

/-- `struct rec t = { 0, 0 };`. -/
abbrev initT (l : List SrcPos) : Stmt :=
  .init "t" #[.store #[.member 10 0] (.mk (.conv .assign (cI 0 l[0]!) false false []) tUInt .rvalue l[1]!),
    .store #[.member 10 1] (.mk (.conv .assign (cI 0 l[2]!) false false []) tUInt .rvalue l[3]!)]

/-! ### `sift`'s statements -/

/-- `2 * i`. -/
abbrev dblI (l : List SrcPos) : Expr :=
  .mk (.arith .mul (.signed 32) (cI 2 l[0]!) (rdI "i" l[1]! l[2]!) false) tInt .rvalue l[3]!

/-- `2 * i + 1`, `c`'s initializer. -/
abbrev initCE (l : List SrcPos) : Expr := .mk (.arith .add (.signed 32) (dblI l) (cI 1 l[4]!) false) tInt .rvalue l[5]!

/-- `int c = 2 * i + 1;`. -/
abbrev initC (l : List SrcPos) : Stmt := .init "c" #[.store #[] (initCE l)]

/-- `c >= n`. -/
abbrev geCN (l : List SrcPos) : Expr :=
  .mk (.cmp .ge (.signed 32) (rdI "c" l[0]! l[1]!) (rdI "n" l[2]! l[3]!) false) tInt .rvalue l[4]!

/-- `c + 1 < n`, `rightE`'s left operand. -/
abbrev ltC1N (l : List SrcPos) : Expr :=
  .mk (.cmp .lt (.signed 32) (plus1 (rdI "c" l[0]! l[1]!) l[2]! l[3]!) (rdI "n" l[4]! l[5]!) false) tInt .rvalue l[6]!

/-- `heap[c + 1].key > heap[c].key`, `rightE`'s right operand. -/
abbrev gtKeys (l lr lc : List SrcPos) : Expr :=
  .mk (.cmp .gt (.unsigned 32) (keyE (plus1 (rdI "c" l[7]! l[8]!) l[9]! l[10]!) lr) (keyE (rdI "c" l[11]! l[12]!) lc)
    false) tInt .rvalue l[13]!

/-- `c + 1 < n && heap[c + 1].key > heap[c].key`. -/
abbrev rightE (l lr lc : List SrcPos) : Expr := .mk (.logAnd (ltC1N l) (gtKeys l lr lc)) tInt .rvalue l[14]!

/-- `c++`. -/
abbrev incC (l₁ l₂ : SrcPos) : Expr := .mk (.incDec false true (lvI "c" l₁) (.signed 32) tInt false) tInt .rvalue l₂

/-- `heap[i].key >= heap[c].key`. -/
abbrev geKeys (li lc : List SrcPos) (l : List SrcPos) : Expr :=
  .mk (.cmp .ge (.unsigned 32) (keyE (rdI "i" l[0]! l[1]!) li) (keyE (rdI "c" l[2]! l[3]!) lc) false) tInt .rvalue l[4]!

/-- `i = c`. -/
abbrev asgIC (l : List SrcPos) : Expr := .mk (.assign (lvI "i" l[0]!) (rdI "c" l[1]! l[2]!)) tInt .rvalue l[3]!

/-- The loop body's statements after `c` has its final value: the test
of the keys, the exchange, and `i = c`. -/
abbrev siftTail (lk li' lc' la lh₁ lb lh₂ lh₃ ld lh₄ le : List SrcPos) : List Stmt :=
  [.ite (geKeys li' lc' lk) (.ret none) .null,
    .expr (asgRec (lvT la[0]!) (heapE (rdI "i" la[1]! la[2]!) lh₁) la[3]! la[4]!),
    .expr (asgRec (heapE (rdI "i" lb[0]! lb[1]!) lh₂) (heapE (rdI "c" lb[2]! lb[3]!) lh₃) lb[4]! lb[5]!),
    .expr (asgRec (heapE (rdI "c" ld[0]! ld[1]!) lh₄) (lvT ld[2]!) ld[3]! ld[4]!),
    .expr (asgIC le)]

/-- **The loop body of `sift`**, a block declaring `c` and `t`. -/
abbrev siftLoopBody (lc lt lg l₁ lr lr' : List SrcPos) (l₂ l₃ : SrcPos) (lk li' lc' : List SrcPos)
    (la lh₁ lb lh₂ lh₃ ld lh₄ le : List SrcPos) : Stmt :=
  .block #["c", "t"] ⟨[initC lc, initT lt, .ite (geCN lg) (.ret none) .null,
    .ite (rightE l₁ lr lr') (.expr (incC l₂ l₃)) .null] ++ siftTail lk li' lc' la lh₁ lb lh₂ lh₃ ld lh₄ le⟩

/-- `sift`'s declaration. -/
def siftDecl : FunctionDecl := (program.functions.toList.find? (·.symbol == "sift")).get!

/-- `sift`'s body. -/
def siftBody : FunctionBody := siftDecl.body.get!

theorem siftDecl_body : siftDecl.body = some siftBody := by rfl

/-- **`sift`'s body**: the `for (;;)` loop, in a block with no
declarations. -/
theorem siftBody_body : ∃ (lc lt lg l₁ lr lr' : List SrcPos) (l₂ l₃ : SrcPos) (lk li' lc' : List SrcPos)
    (la lh₁ lb lh₂ lh₃ ld lh₄ le : List SrcPos),
    siftBody.body = .block #[] #[.for none none
      (siftLoopBody lc lt lg l₁ lr lr' l₂ l₃ lk li' lc' la lh₁ lb lh₂ lh₃ ld lh₄ le) .none] :=
  ⟨[_, _, _, _, _, _], [_, _, _, _], [_, _, _, _, _], [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _],
    [_, _, _, _, _, _], [_, _, _, _, _, _], _, _, [_, _, _, _, _], [_, _, _, _, _, _], [_, _, _, _, _, _],
    [_, _, _, _, _], [_, _, _, _], [_, _, _, _, _, _], [_, _, _, _], [_, _, _, _], [_, _, _, _, _], [_, _, _, _],
    [_, _, _, _], rfl⟩

end TrackerTheorems.Heapsort
