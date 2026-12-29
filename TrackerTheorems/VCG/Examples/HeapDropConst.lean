/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.VCG.HeapAssign

/-!
# A cast that removes `const` from a pointer, then pointer arithmetic

nauty's bestcell (naugraph.c:576) computes `gp = GRAPHROW(g,lab[workperm[v1]],m);`
with `g` a `const graph *`; the macro expands to `(set*)(g) + (m)*(size_t)(v)`
(`GRAPHROW0`), an explicit pointer-to-pointer conversion that removes the
`const` qualifier from the pointee, then a pointer addition (the frozen
AST's `.pointerToPointer` conversion and eight-byte stride). The two
pointer types have the same representation and alignment requirements
(C17 6.2.5p28); the conversion is an object-pointer conversion, undefined
when the pointer is not aligned for the destination and otherwise
converting back gives the original pointer (6.3.2.3p7), and the model's
`Conv.ptrToPtr` keeps the `Ptr` itself, by its alignment disjunct. A null
operand converts to a null pointer (6.3.2.3p4). The heap view's fragment
takes the conversion by `HConv`'s `qualsOnly` case (same pointee type,
same GNU alignment), and the view's value is what `castPtr` keeps.

* `dropAdd`: an AST node `(T *)(a) + (i)`, a `.conv .pointerToPointer` to
  `tD`, then a pointer addition scaled by the caller's `sz`.
* `hfrag_dropAdd`: it is in the fragment when `a` and `i` are and the
  conversion is `qualsOnly`; `qualsOnly_dropConst` instantiates it for
  `const unsigned long *` to `unsigned long *` (the tracked build's
  `setword`).
* `ptrVal_dropAdd`: the pure value is `castPtr` of `a`'s pointer, moved
  by `n * sz` bytes.
* `fixDropConst`: `x = (set*)(g) + (j);` for a local pointer slot `x`
  (`gp` the intended instance) and a local `g`, through the heap pointer
  cells (`reach_vcg_assignHPtr`): when the view reads `g` as `pv`,
  `castPtr` keeps it (`castPtr_dropConst_blk`: a block pointer of a live
  block aligned for `unsigned long`, at a multiple of its alignment, as
  the view literal of a successful positive-size allocation is), and
  moving it succeeds, the slot holds a pointer related to the result.
* `castPtr_dropConst_amb`, `castPtr_dropConst_off`: where `castPtr` fails,
  the pure evaluation of the cast fails and the `PE`-based rule
  (`reach_vcg_assignHPtr`) is unavailable: an ambiguous pointer when the
  destination asks an alignment above 1, and a block pointer at an
  offset that is not a multiple of it.

These are illustrative trees: the source variable's name (`g`) is fixed,
one position is shared, and the destination, the types and remaining
positions are parameters. The frozen tree's instance is the consumer's work.
-/

namespace VerifiedCC.Logic.VCG.Examples.HeapDropConstEx

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast
  TrackerTheorems.Run

/-- `x` read as an rvalue. -/
abbrev rd (x : String) (t : QualType) (l : SrcPos) : Ast.Expr :=
  .mk (.conv .lvalue (.mk (.var (.local x)) t .lvalue l) false false []) t .rvalue l

/-- `(T *)(a) + (i)`: an explicit `.conv .pointerToPointer` of `a` to
`tD`, then `+ i` scaled by the caller's `sz` bytes. -/
abbrev dropAdd (a : Ast.Expr) (tD : QualType) (i : Ast.Expr) (sz : Nat) (ty : QualType) (l : SrcPos) : Ast.Expr :=
  .mk (.ptrAdd (.mk (.conv .pointerToPointer a true false []) tD .rvalue l) i sz false) ty .rvalue l

theorem hfrag_dropAdd {a i : Ast.Expr} {tD ty : QualType} {sz : Nat} {l : SrcPos} {q : QualType}
    (hq : tD.ty = .pointer q) (hc : qualsOnly a.ty.ty tD.ty = true) (ha : HFrag a) (hi : HFrag i) :
    HFrag (dropAdd a tD i sz ty l) :=
  .ptrAdd (.conv (.inr (.inr (.inr (.inr (.inr ⟨rfl, q, hq, .inr (.inr hc)⟩))))) ha) hi

/-- **The value of `(T *)(a) + (i)`**: where `castPtr` keeps `a`'s
pointer as `p'`, `p'` moved by `n * sz` bytes. (Where `castPtr` refuses
the pointer, `ptrVal`'s definition gives `none`.) -/
theorem ptrVal_dropAdd {X : Ctx} {m : Mem} {a i : Ast.Expr} {tD ty : QualType} {sz : Nat} {l : SrcPos}
    {p p' : Ptr} (hp : VerifiedCC.Logic.ptrVal X m a = some p) (hc : castPtr X m a.ty.ty tD.ty p = some p')
    {n : Int} (hn : pureVal X m i = some n) :
    VerifiedCC.Logic.ptrVal X m (dropAdd a tD i sz ty l) = addPtr m p' (n * sz) := by
  simp [VerifiedCC.Logic.ptrVal, hp, hc, hn]

/-- `const unsigned long`, the tracked build's `const setword`. -/
abbrev tCW : QualType := .mk (.int .ulong) { const := true } none
/-- A pointer to `const unsigned long` (`const graph *`). -/
abbrev tCWP : QualType := .mk (.pointer tCW) {} none
/-- `unsigned long`. -/
abbrev tW : QualType := .mk (.int .ulong) {} none
/-- A pointer to `unsigned long` (`set *`). -/
abbrev tWP : QualType := .mk (.pointer tW) {} none

/-- Removing `const` from `const unsigned long *` is `qualsOnly`, and
does not only add qualifiers or start from `void *`. -/
theorem qualsOnly_dropConst : qualsOnly tCWP.ty tWP.ty = true := by decide
theorem not_addsQuals_dropConst : addsQuals tCWP.ty tW = false := by decide
theorem not_fromVoid_dropConst : fromVoidPtr tCWP.ty = false := by decide

/-- **`castPtr` keeps a block pointer** of a live block aligned for the
destination, at a multiple of its alignment (`castPtr_aligned`): the view
literal of a successful positive-size allocation, whose alignment C17
7.22.3p1 guarantees, or one a heap cell supplies. Whether the real run
holds that literal or an ambiguity is the model's choice of pointer
representation, which the view relates (`LeafRel`). -/
theorem castPtr_dropConst_blk {X : Ctx} {m : Mem} {b : BlockId} {off : Nat} {blk : Block}
    (hb : m.blocks b = some blk) (hal : blk.alive = true)
    (hoff : ptrAlign X.L.target (X.L.prog X.act.unit) tW ∣ off)
    (hba : BlkAligned blk (ptrAlign X.L.target (X.L.prog X.act.unit) tW)) :
    castPtr X m tCWP.ty tWP.ty (.blk b off .whole) = some (.blk b off .whole) :=
  castPtr_aligned hb hal hoff hba

/-- **No value for an ambiguous pointer** when the destination asks an
alignment above 1: `castPtr` refuses it, so `ptrVal` of the cast is
`none`: the pure evaluation fails and the `PE`-based rule is unavailable.
(The semantics may still step the conversion, `Conv.ptrToPtr` by
`Mem.Aligned`, when the upper block has a fixed aligned address.) -/
theorem castPtr_dropConst_amb {X : Ctx} {m : Mem} (h1 : ptrAlign X.L.target (X.L.prog X.act.unit) tW ≠ 1)
    (b₁ b₂ : BlockId) (i : Nat) (s : PtrSub) :
    castPtr X m tCWP.ty tWP.ty (.amb b₁ b₂ i s) = none := by
  show castPtr X m (.pointer tCW) (.pointer tW) _ = none
  have ha : addsQuals (.pointer tCW) tW = false := not_addsQuals_dropConst
  have hv : fromVoidPtr (.pointer tCW) = false := not_fromVoid_dropConst
  simp [castPtr, ha, hv, h1]

/-- **No value for a misaligned offset**: `castPtr` refuses a block
pointer at an offset that is not a multiple of the destination's
alignment. -/
theorem castPtr_dropConst_off {X : Ctx} {m : Mem} {b : BlockId} {off : Nat}
    (hoff : ¬ ptrAlign X.L.target (X.L.prog X.act.unit) tW ∣ off) (s : PtrSub) :
    castPtr X m tCWP.ty tWP.ty (.blk b off s) = none := by
  show castPtr X m (.pointer tCW) (.pointer tW) _ = none
  have ha : addsQuals (.pointer tCW) tW = false := not_addsQuals_dropConst
  have hv : fromVoidPtr (.pointer tCW) = false := not_fromVoid_dropConst
  simp only [castPtr, ha, hv]
  split <;> simp_all <;> split <;> rfl

section
variable {L : Linked} {E' : EnvSpec} {I : State × List Event → Prop} {K : BlockId → Prop} {W Q : State × List Event → Prop}
  {log : List Event} {m₀ : Mem} {A : Act} {S : List Scope} {M : Mem} {k : Cont} {stk : List Frame} {heap : Bool}

/-- **`x = (set*)(g) + (j);`** (`gp` the intended `x`) with `g` a pointer
to `const unsigned long` (naugraph.c:576's `GRAPHROW` expanded) through the heap pointer cells `E`: when the view
reads `g` as `pv`, `castPtr` keeps it, and moving it by `n` words gives
`pv'`, the continuation is given the slot holding a pointer related to
`pv'` (`LeafRel`), at a real memory of the run. -/
theorem fixDropConst (hIK : IKeep I K) (hF : FrB heap L m₀ A S M) {x : String} {sl : Slot}
    (hl : look S x = some sl) (hlay : sl.lay = .ptr) {t : QualType} {lx : SrcPos} (hlo : LayOK L A t .ptr)
    {ty : QualType} {l : SrcPos} {j : Ast.Expr} (hj : HFrag j)
    {E : List HCell} (hE : HCells M E) {pv pv' : Ptr} {n : Int}
    (hg : VerifiedCC.Logic.ptrVal ⟨L, A⟩ (hview M E) (rd "g" tCWP l) = some pv)
    (hc : castPtr ⟨L, A⟩ (hview M E) tCWP.ty tWP.ty pv = some pv)
    (hn : pureVal ⟨L, A⟩ (hview M E) j = some n)
    (hadd : addPtr (hview M E) pv (n * 8) = some pv')
    {ty' : QualType} {cat : ValueCat} {loc : SrcPos} (hK : ∀ b, K b → b < m₀.next)
    (hI : I (.stmt (.expr (.mk (.assign (.mk (.var (.local x)) t .lvalue lx)
      (dropAdd (rd "g" tCWP l) tWP j 8 ty l)) ty' cat loc)) k A stk M, log))
    (h : ∀ m₀' M₁ q, FrB heap L m₀' A S M₁ → HeapFrame m₀ m₀' [] → m₀'.next = m₀.next → HInv M E M₁ →
      LeafRel E q pv' → FrB heap L m₀' A (upd S x (.ptr q)) (storePtrMem M₁ sl.b 0 q) →
      I (.stmt .null k A stk (storePtrMem M₁ sl.b 0 q), log) →
      Reach (openLTS L E') I W Q (.stmt .null k A stk (storePtrMem M₁ sl.b 0 q), log)) :
    Reach (openLTS L E') I W Q (.stmt (.expr (.mk (.assign (.mk (.var (.local x)) t .lvalue lx)
      (dropAdd (rd "g" tCWP l) tWP j 8 ty l)) ty' cat loc)) k A stk M, log) :=
  reach_vcg_assignHPtr hIK hF hl hlay hlo hE
    (hfrag_dropAdd (a := rd "g" tCWP l) rfl qualsOnly_dropConst (.conv (.inl rfl) .var) hj)
    ((ptrVal_dropAdd (a := rd "g" tCWP l) hg hc hn).trans hadd) hK hI h

end

end VerifiedCC.Logic.VCG.Examples.HeapDropConstEx
