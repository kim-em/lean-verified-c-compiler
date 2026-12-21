/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Heapsort.MainSpec
import TrackerTheorems.Logic.CallN

/-!
# The parts of `main`'s definition

The definition of `main` in the frozen AST (`program`),

    int main(void) {
      unsigned long seed = 2463534242UL, serials = 0, sum = 0;
      int i, n;
      for (i = 0; i < N; i++) {
        seed = (seed * 1103515245UL + 12345UL) & 0x7fffffffUL;
        heap[i].key = (unsigned)(seed >> 16) % 1000u;
        heap[i].serial = (unsigned)i;
      }
      for (i = N / 2 - 1; i >= 0; i--)
        sift(i, N);
      for (n = N - 1; n > 0; n--) {
        struct rec t = { 0, 0 };
        t = heap[0];
        heap[0] = heap[n];
        heap[n] = t;
        sift(0, n);
      }
      for (i = 0; i < N; i++) {
        if (i > 0 && heap[i - 1].key > heap[i].key)
          return 1;
        serials += heap[i].serial;
        sum = (sum * 31u + heap[i].key) & 0xffffffffUL;
      }
      for (i = 0; i < 10; i++) {
        print_uint(heap[i * (N / 10)].key);
        putchar(i == 9 ? '\n' : ' ');
      }
      print_uint(serials);
      putchar(' ');
      print_uint(sum);
      putchar('\n');
      return 0;
    }

with `N` 5000, and its parts, named, with their shapes, proved by
evaluation (`mainBody_body`). Each `for` loop is in its own block, its
first clause an expression statement before the loop (C17 6.8.5.3p1).
The constants `0` of `serials` and `sum` are `int`s converted as if by
assignment (C17 6.7.9p11); `31u` and the keys and serials added are
converted to `unsigned long` by the usual arithmetic conversions (C17
6.3.1.8p1), and `print_uint`'s argument as if by assignment (C17
6.5.2.2p7). `N / 2 - 1`, `N - 1` and `N / 10` are left as the
frontend gives them, operations on `int` constants. The frontend gives
a function's two `return`s (the explicit one, then the implicit
`return 0` of C17 5.1.2.2.3p1) as two statements.
-/

namespace TrackerTheorems.Heapsort

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.Logic

/-! ### Expressions -/

/-- The `unsigned int` constant `k`. -/
abbrev cU (k : Int) (l : SrcPos) : Expr := .mk (.intConst k) tUInt .rvalue l
/-- The `unsigned long` constant `k`. -/
abbrev cUL (k : Int) (l : SrcPos) : Expr := .mk (.intConst k) tULong .rvalue l
/-- `0`, converted to `unsigned long`. -/
abbrev cUL0 (l₁ l₂ : SrcPos) : Expr := .mk (.conv .assign (cI 0 l₁) false false []) tULong .rvalue l₂
/-- The `unsigned long` variable `x`, an lvalue. -/
abbrev lvUL (x : String) (l : SrcPos) : Expr := .mk (.var (.local x)) tULong .lvalue l
/-- The rvalue of the `unsigned long` variable `x`. -/
abbrev rdUL (x : String) (l₁ l₂ : SrcPos) : Expr := .mk (.conv .lvalue (lvUL x l₁) false false []) tULong .rvalue l₂

/-- `x = e`, for the `int` variable `x`. -/
abbrev asgI (x : String) (e : Expr) (l₁ l₂ : SrcPos) : Expr := .mk (.assign (lvI x l₁) e) tInt .rvalue l₂
/-- `x op n`, for the `int` variable `x` and the `int` constant `n`. -/
abbrev cmpI (op : CmpOp) (x : String) (n : Int) (l : List SrcPos) : Expr :=
  .mk (.cmp op (.signed 32) (rdI x l[0]! l[1]!) (cI n l[2]!) false) tInt .rvalue l[3]!
/-- `x++` (`inc`) or `x--`, for the `int` variable `x`. -/
abbrev incI (x : String) (inc : Bool) (l₁ l₂ : SrcPos) : Expr :=
  .mk (.incDec false inc (lvI x l₁) (.signed 32) tInt false) tInt .rvalue l₂
/-- `p op q`, two `int` constants, an `int`. -/
abbrev arC (op : ArithOp) (p q : Int) (l₁ l₂ l₃ : SrcPos) : Expr :=
  .mk (.arith op (.signed 32) (cI p l₁) (cI q l₂) false) tInt .rvalue l₃

/-- `heap[k].key` (`i = 0`) or `heap[k].serial` (`i = 1`), an lvalue. -/
abbrev memH (k : Expr) (i : Nat) (lh : List SrcPos) (l : SrcPos) : Expr :=
  .mk (.member (heapE k lh) 10 i) tUInt .lvalue l
/-- `heap[k].serial`, read (member 1). -/
abbrev serE (k : Expr) (l : List SrcPos) : Expr :=
  .mk (.conv .lvalue (memH k 1 l l[4]!) false false []) tUInt .rvalue l[5]!
/-- `e` converted to `unsigned long` by the usual arithmetic
conversions. -/
abbrev toUL (e : Expr) (l : SrcPos) : Expr := .mk (.conv .usualArith e false false []) tULong .rvalue l

/-- The call `sift(e₁, e₂)`. -/
abbrev siftCall (sT : QualType) (sP : QualType) (e₁ e₂ : Expr) (l : List SrcPos) : Expr :=
  callNE (.global "sift" none) sT l[0]! sP l[1]! #[e₁, e₂] siftFty false tVoid .rvalue l[2]!
/-- `print_uint(e)`. -/
abbrev puCall (puT puP : QualType) (e : Expr) (l : List SrcPos) : Expr :=
  call1E (.global "print_uint" none) puT l[0]! puP l[1]! e puFty false tVoid .rvalue l[2]!
/-- `putchar(e)`. -/
abbrev pcCall (pcT pcP : QualType) (e : Expr) (l : List SrcPos) : Expr :=
  call1E (.global "putchar" none) pcT l[0]! pcP l[1]! e pcFty false tInt .rvalue l[2]!

/-! ### The fill loop -/

/-- `(seed * 1103515245UL + 12345UL) & 0x7fffffffUL`. -/
abbrev seedRhs (l : List SrcPos) : Expr :=
  .mk (.arith .bitAnd (.unsigned 64)
    (.mk (.arith .add (.unsigned 64)
      (.mk (.arith .mul (.unsigned 64) (rdUL "seed" l[1]! l[2]!) (cUL 1103515245 l[3]!) false) tULong .rvalue l[4]!)
      (cUL 12345 l[5]!) false) tULong .rvalue l[6]!)
    (cUL 2147483647 l[7]!) false) tULong .rvalue l[8]!

/-- `seed = (seed * 1103515245UL + 12345UL) & 0x7fffffffUL`. -/
abbrev seedStep (l : List SrcPos) : Expr := .mk (.assign (lvUL "seed" l[0]!) (seedRhs l)) tULong .rvalue l[9]!

/-- `(unsigned)(seed >> 16) % 1000u`. -/
abbrev keyRhs (l : List SrcPos) : Expr :=
  .mk (.arith .rem (.unsigned 32)
    (.mk (.conv .cast (.mk (.arith .shr (.unsigned 64) (rdUL "seed" l[3]! l[4]!) (cI 16 l[5]!) false) tULong .rvalue
      l[6]!) true false []) tUInt .rvalue l[7]!)
    (cU 1000 l[8]!) false) tUInt .rvalue l[9]!

/-- `heap[i].key = (unsigned)(seed >> 16) % 1000u`. -/
abbrev keyAsg (lh l : List SrcPos) : Expr :=
  .mk (.assign (memH (rdI "i" l[0]! l[1]!) 0 lh l[2]!) (keyRhs l)) tUInt .rvalue l[10]!

/-- `(unsigned)i`. -/
abbrev serRhs (l : List SrcPos) : Expr := .mk (.conv .cast (rdI "i" l[3]! l[4]!) true false []) tUInt .rvalue l[5]!

/-- `heap[i].serial = (unsigned)i`. -/
abbrev serAsg (lh l : List SrcPos) : Expr :=
  .mk (.assign (memH (rdI "i" l[0]! l[1]!) 1 lh l[2]!) (serRhs l)) tUInt .rvalue l[6]!

/-- **The fill loop**: `for (i = 0; i < N; i++) { ... }`, after its
`i = 0`. -/
abbrev fillFor (lc ls lh₁ lk lh₂ lsr : List SrcPos) (l₁ l₂ : SrcPos) : Stmt :=
  .for (some (cmpI .lt "i" 5000 lc)) (some (incI "i" true l₁ l₂))
    (.block #[] #[.expr (seedStep ls), .expr (keyAsg lh₁ lk), .expr (serAsg lh₂ lsr)]) .expr

/-! ### The build loop -/

/-- `i = N / 2 - 1`. -/
abbrev buildInit (l : List SrcPos) : Expr :=
  asgI "i" (.mk (.arith .sub (.signed 32) (arC .div 5000 2 l[1]! l[2]! l[3]!) (cI 1 l[4]!) false) tInt .rvalue l[5]!)
    l[0]! l[6]!

/-- **The build loop**: `for (i = N / 2 - 1; i >= 0; i--) sift(i, N);`,
after its first clause. -/
abbrev buildFor (sT sP : QualType) (lc : List SrcPos) (l₁ l₂ : SrcPos) (la ls : List SrcPos) : Stmt :=
  .for (some (cmpI .ge "i" 0 lc)) (some (incI "i" false l₁ l₂))
    (.expr (siftCall sT sP (rdI "i" la[0]! la[1]!) (cI 5000 la[2]!) ls)) .expr

/-! ### The sort loop -/

/-- `n = N - 1`. -/
abbrev sortInit (l : List SrcPos) : Expr := asgI "n" (arC .sub 5000 1 l[1]! l[2]! l[3]!) l[0]! l[4]!

/-- **The sort loop's body**, a block declaring `t`: `struct rec t = {
0, 0 }; t = heap[0]; heap[0] = heap[n]; heap[n] = t; sift(0, n);`. -/
abbrev sortBody (sT sP : QualType) (lt la lh₁ lb lh₂ lh₃ ld lh₄ ls ls' : List SrcPos) : Stmt :=
  .block #["t"] #[initT lt,
    .expr (asgRec (lvT la[0]!) (heapE (cI 0 la[1]!) lh₁) la[2]! la[3]!),
    .expr (asgRec (heapE (cI 0 lb[0]!) lh₂) (heapE (rdI "n" lb[1]! lb[2]!) lh₃) lb[3]! lb[4]!),
    .expr (asgRec (heapE (rdI "n" ld[0]! ld[1]!) lh₄) (lvT ld[2]!) ld[3]! ld[4]!),
    .expr (siftCall sT sP (cI 0 ls[0]!) (rdI "n" ls[1]! ls[2]!) ls')]

/-- **The sort loop**: `for (n = N - 1; n > 0; n--) { ... }`, after its
first clause. -/
abbrev sortFor (sT sP : QualType) (lc : List SrcPos) (l₁ l₂ : SrcPos)
    (lt la lh₁ lb lh₂ lh₃ ld lh₄ ls ls' : List SrcPos) : Stmt :=
  .for (some (cmpI .gt "n" 0 lc)) (some (incI "n" false l₁ l₂)) (sortBody sT sP lt la lh₁ lb lh₂ lh₃ ld lh₄ ls ls') .expr

/-! ### The check loop -/

/-- `i > 0 && heap[i - 1].key > heap[i].key`. -/
abbrev chkE (l lh₁ lh₂ : List SrcPos) : Expr :=
  .mk (.logAnd (cmpI .gt "i" 0 [l[0]!, l[1]!, l[2]!, l[3]!])
    (.mk (.cmp .gt (.unsigned 32)
      (keyE (.mk (.arith .sub (.signed 32) (rdI "i" l[4]! l[5]!) (cI 1 l[6]!) false) tInt .rvalue l[7]!) lh₁)
      (keyE (rdI "i" l[8]! l[9]!) lh₂) false) tInt .rvalue l[10]!)) tInt .rvalue l[11]!

/-- `serials += heap[i].serial`, computed in `unsigned long`. -/
abbrev serAdd (l lh : List SrcPos) : Expr :=
  .mk (.compoundAssign .add (.unsigned 64) (lvUL "serials" l[0]!) (toUL (serE (rdI "i" l[1]! l[2]!) lh) l[3]!) tULong
    .usualArith .assign false) tULong .rvalue l[4]!

/-- `(sum * 31u + heap[i].key) & 0xffffffffUL`. -/
abbrev sumRhs (l lh : List SrcPos) : Expr :=
  .mk (.arith .bitAnd (.unsigned 64)
    (.mk (.arith .add (.unsigned 64)
      (.mk (.arith .mul (.unsigned 64) (rdUL "sum" l[1]! l[2]!) (toUL (cU 31 l[3]!) l[4]!) false) tULong .rvalue l[5]!)
      (toUL (keyE (rdI "i" l[6]! l[7]!) lh) l[8]!) false) tULong .rvalue l[9]!)
    (cUL 4294967295 l[10]!) false) tULong .rvalue l[11]!

/-- `sum = (sum * 31u + heap[i].key) & 0xffffffffUL`. -/
abbrev sumStep (l lh : List SrcPos) : Expr := .mk (.assign (lvUL "sum" l[0]!) (sumRhs l lh)) tULong .rvalue l[12]!

/-- **The check loop**: `for (i = 0; i < N; i++) { ... }`, after its
`i = 0`. -/
abbrev checkFor (lc : List SrcPos) (l₁ l₂ : SrcPos) (lk lh₁ lh₂ : List SrcPos) (lr : SrcPos)
    (la lh₃ lm lh₄ : List SrcPos) : Stmt :=
  .for (some (cmpI .lt "i" 5000 lc)) (some (incI "i" true l₁ l₂))
    (.block #[] #[.ite (chkE lk lh₁ lh₂) (.ret (some (cI 1 lr))) .null, .expr (serAdd la lh₃),
      .expr (sumStep lm lh₄)]) .expr

/-! ### The print loop -/

/-- `i * (N / 10)`. -/
abbrev idxP (l : List SrcPos) : Expr :=
  .mk (.arith .mul (.signed 32) (rdI "i" l[0]! l[1]!) (arC .div 5000 10 l[2]! l[3]! l[4]!) false) tInt .rvalue l[5]!

/-- `i == 9 ? '\n' : ' '`. -/
abbrev sepE (l : List SrcPos) : Expr :=
  .mk (.cond (cmpI .eq "i" 9 [l[0]!, l[1]!, l[2]!, l[3]!]) (cI 10 l[4]!) (cI 32 l[5]!)) tInt .rvalue l[6]!

/-- **The print loop**: `for (i = 0; i < 10; i++) { ... }`, after its
`i = 0`. -/
abbrev printFor (puT puP pcT pcP : QualType) (lc : List SrcPos) (l₁ l₂ : SrcPos) (lx lh : List SrcPos) (lv : SrcPos)
    (lp ls lq : List SrcPos) : Stmt :=
  .for (some (cmpI .lt "i" 10 lc)) (some (incI "i" true l₁ l₂))
    (.block #[] #[.expr (puCall puT puP (.mk (.conv .assign (keyE (idxP lx) lh) false false []) tULong .rvalue lv) lp),
      .expr (pcCall pcT pcP (sepE ls) lq)]) .expr

/-! ### The body -/

/-- **`main`'s body** (module documentation): the declarations, the five
loops, each in its own block after its first clause, the calls after
them, and the two `return 0`s. -/
theorem mainBody_body : ∃ (sT sP puT puP pcT pcP : QualType) (lS : List SrcPos)
    (f₀ fc fs fh₁ fk fh₂ fsr : List SrcPos) (f₁ f₂ : SrcPos)
    (b₀ bc : List SrcPos) (b₁ b₂ : SrcPos) (ba bs : List SrcPos)
    (s₀ sc : List SrcPos) (s₁ s₂ : SrcPos) (st sa sh₁ sb sh₂ sh₃ sd sh₄ ss ss' : List SrcPos)
    (c₀ cc : List SrcPos) (c₁ c₂ : SrcPos) (ck ch₁ ch₂ : List SrcPos) (cr : SrcPos) (ca ch₃ cm ch₄ : List SrcPos)
    (p₀ pc : List SrcPos) (p₁ p₂ : SrcPos) (px ph : List SrcPos) (pv : SrcPos) (pp ps pq : List SrcPos)
    (lE : List SrcPos) (e₁ e₂ e₃ e₄ : List SrcPos),
    mainBody.body = .block #["seed", "serials", "sum", "i", "n"] #[
      .init "seed" #[.store #[] (cUL 2463534242 lS[0]!)],
      .init "serials" #[.store #[] (cUL0 lS[1]! lS[2]!)],
      .init "sum" #[.store #[] (cUL0 lS[3]! lS[4]!)],
      .init "i" #[], .init "n" #[],
      .block #[] #[.expr (asgI "i" (cI 0 f₀[1]!) f₀[0]! f₀[2]!), fillFor fc fs fh₁ fk fh₂ fsr f₁ f₂],
      .block #[] #[.expr (buildInit b₀), buildFor sT sP bc b₁ b₂ ba bs],
      .block #[] #[.expr (sortInit s₀), sortFor sT sP sc s₁ s₂ st sa sh₁ sb sh₂ sh₃ sd sh₄ ss ss'],
      .block #[] #[.expr (asgI "i" (cI 0 c₀[1]!) c₀[0]! c₀[2]!), checkFor cc c₁ c₂ ck ch₁ ch₂ cr ca ch₃ cm ch₄],
      .block #[] #[.expr (asgI "i" (cI 0 p₀[1]!) p₀[0]! p₀[2]!), printFor puT puP pcT pcP pc p₁ p₂ px ph pv pp ps pq],
      .expr (puCall puT puP (rdUL "serials" lE[0]! lE[1]!) e₁),
      .expr (pcCall pcT pcP (cI 32 lE[2]!) e₂),
      .expr (puCall puT puP (rdUL "sum" lE[3]! lE[4]!) e₃),
      .expr (pcCall pcT pcP (cI 10 lE[5]!) e₄),
      .ret (some (cI 0 lE[6]!)), .ret (some (cI 0 lE[7]!))] :=
  ⟨_, _, _, _, _, _, [_, _, _, _, _],
    [_, _, _], [_, _, _, _], [_, _, _, _, _, _, _, _, _, _], [_, _, _, _], [_, _, _, _, _, _, _, _, _, _, _],
    [_, _, _, _], [_, _, _, _, _, _, _], _, _,
    [_, _, _, _, _, _, _], [_, _, _, _], _, _, [_, _, _], [_, _, _],
    [_, _, _, _, _], [_, _, _, _], _, _, [_, _, _, _], [_, _, _, _], [_, _, _, _], [_, _, _, _, _],
    [_, _, _, _], [_, _, _, _], [_, _, _, _, _], [_, _, _, _], [_, _, _], [_, _, _],
    [_, _, _], [_, _, _, _], _, _, [_, _, _, _, _, _, _, _, _, _, _, _], [_, _, _, _, _, _], [_, _, _, _, _, _], _,
    [_, _, _, _, _], [_, _, _, _, _, _], [_, _, _, _, _, _, _, _, _, _, _, _, _], [_, _, _, _, _, _],
    [_, _, _], [_, _, _, _], _, _, [_, _, _, _, _, _], [_, _, _, _, _, _], _, [_, _, _], [_, _, _, _, _, _, _],
    [_, _, _],
    [_, _, _, _, _, _, _, _], [_, _, _], [_, _, _], [_, _, _], [_, _, _], rfl⟩

end TrackerTheorems.Heapsort
