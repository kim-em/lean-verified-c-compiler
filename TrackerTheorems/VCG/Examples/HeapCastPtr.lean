/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.VCG.HeapAssign
import TrackerTheorems.VCG.ReachPtrCompound

/-!
# A pointer cast to a typedef-identical pointer type, then pointer arithmetic

nauty's `set`, `graph` and `setword` are one 64-bit unsigned word
(`WORDSIZE=64`), so its casts between `set *`, `graph *` and `setword *`
are identity casts: `.conv .cast` with `castSameB` (C17 6.5.4p5, 6.2.7p1),
which keep the pointer (`ptrVal_cast`, `Conv.castPtr`).

* `castAdd`: `(T *)(a) + (i)`, the shape of nauty.h:685's `EMPTYSET0`
  initialisation `es_ = (setword*)(setadd)+(m)` and of nauty.h:686's
  `GRAPHROW0`, `(set*)(g) + (m)*(size_t)(v)`, at naugraph.c:154
  `ph = GRAPHROW(canong,samerows,M)`.
* `hfrag_castAdd`, `ptrVal_castAdd`: it is in the heap view's fragment
  (`HFrag`, by `HConv`'s identity-cast case), and its value in any memory is
  the operand's pointer moved by the scaled index (`addPtr`), in the view
  as in a real memory.
* `castSameB_word`: the cast between two pointers to the 64-bit unsigned word
  is such an identity cast.
* `fixEmpty`: `es_ = (setword*)(s)+(m);` for local pointers `es_` and `s`
  and an integer `m`, through the heap pointer cells (`reach_vcg_assignHPtr`):
  the slot holds a pointer related to the view's `s` moved by `m` words.
* `fixGraphRow`: `i = e, ph = (set*)(canong) + (j);`, naugraph.c:154's
  for-initialisation shape (`reach_vcg_asgIntPtr`), the pure path: the
  slot holds `canong`'s pointer moved by `j` words.

The source spellings, types and positions are free; the frozen trees'
instances are the consumers' work.
-/

namespace VerifiedCC.Logic.VCG.Examples.HeapCastPtrEx

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast
  TrackerTheorems.Run

/-- `x` read as an rvalue. -/
abbrev rd (x : String) (t : QualType) (l : SrcPos) : Ast.Expr :=
  .mk (.conv .lvalue (.mk (.var (.local x)) t .lvalue l) false false []) t .rvalue l

/-- `(T *)(a) + (i)`: an identity cast to `tW`, then `+ i` scaled by `sz`. -/
abbrev castAdd (a : Ast.Expr) (tW : QualType) (i : Ast.Expr) (sz : Nat) (ty : QualType) (l : SrcPos) : Ast.Expr :=
  .mk (.ptrAdd (.mk (.conv .cast a true false []) tW .rvalue l) i sz false) ty .rvalue l

theorem hfrag_castAdd {a i : Ast.Expr} {tW ty : QualType} {sz : Nat} {l : SrcPos}
    (hc : castSameB a.ty.ty tW.ty = true) (ha : HFrag a) (hi : HFrag i) : HFrag (castAdd a tW i sz ty l) :=
  .ptrAdd (.conv (.inr (.inr (.inr (.inr (.inl ⟨rfl, hc⟩))))) ha) hi

/-- **The value of `(T *)(a) + (i)`**: `a`'s pointer moved by `i` elements. -/
theorem ptrVal_castAdd {X : Ctx} {m : Mem} {a i : Ast.Expr} {tW ty : QualType} {sz : Nat} {l : SrcPos}
    (hc : castSameB a.ty.ty tW.ty = true) {p : Ptr} (hp : VerifiedCC.Logic.ptrVal X m a = some p) {n : Int}
    (hn : pureVal X m i = some n) :
    VerifiedCC.Logic.ptrVal X m (castAdd a tW i sz ty l) = addPtr m p (n * sz) := by
  simp [VerifiedCC.Logic.ptrVal, hp, hc, hn]

/-- A pointer to the 64-bit unsigned word. -/
abbrev tWP : QualType := .mk (.pointer (.mk (.int .ulong) {} none)) {} none

theorem castSameB_word : castSameB tWP.ty tWP.ty = true := by decide

section
variable {L : Linked} {E' : EnvSpec} {I : State × List Event → Prop} {K : BlockId → Prop} {W Q : State × List Event → Prop}
  {log : List Event} {m₀ : Mem} {A : Act} {S : List Scope} {M : Mem} {k : Cont} {stk : List Frame} {heap : Bool}

/-- **`es_ = (setword*)(s)+(m);`** (`EMPTYSET0`'s initialisation) through
the heap pointer cells `E`: when the view reads `s` as `pv` and `m` as `n`,
the continuation is given the slot holding a pointer related to `pv` moved
by `n` words, at a real memory of the run. -/
theorem fixEmpty (hIK : IKeep I K) (hF : FrB heap L m₀ A S M) {x : String} {sl : Slot}
    (hl : look S x = some sl) (hlay : sl.lay = .ptr) {t : QualType} {lx : SrcPos} (hlo : LayOK L A t .ptr)
    {tS tW ty tI : QualType} {l : SrcPos} (hc : castSameB tS.ty tW.ty = true)
    {E : List HCell} (hE : HCells M E) {pv pv' : Ptr} {n : Int}
    (hs : VerifiedCC.Logic.ptrVal ⟨L, A⟩ (hview M E) (rd "s" tS l) = some pv)
    (hm : pureVal ⟨L, A⟩ (hview M E) (rd "m" tI l) = some n)
    (hadd : addPtr (hview M E) pv (n * 8) = some pv')
    {ty' : QualType} {cat : ValueCat} {loc : SrcPos} (hK : ∀ b, K b → b < m₀.next)
    (hI : I (.stmt (.expr (.mk (.assign (.mk (.var (.local x)) t .lvalue lx)
      (castAdd (rd "s" tS l) tW (rd "m" tI l) 8 ty l)) ty' cat loc)) k A stk M, log))
    (h : ∀ m₀' M₁ q, FrB heap L m₀' A S M₁ → HeapFrame m₀ m₀' [] → m₀'.next = m₀.next → HInv M E M₁ →
      LeafRel E q pv' → FrB heap L m₀' A (upd S x (.ptr q)) (storePtrMem M₁ sl.b 0 q) →
      I (.stmt .null k A stk (storePtrMem M₁ sl.b 0 q), log) →
      Reach (openLTS L E') I W Q (.stmt .null k A stk (storePtrMem M₁ sl.b 0 q), log)) :
    Reach (openLTS L E') I W Q (.stmt (.expr (.mk (.assign (.mk (.var (.local x)) t .lvalue lx)
      (castAdd (rd "s" tS l) tW (rd "m" tI l) 8 ty l)) ty' cat loc)) k A stk M, log) :=
  reach_vcg_assignHPtr hIK hF hl hlay hlo hE (hfrag_castAdd (a := rd "s" tS l) hc (.conv (.inl rfl) .var) (.conv (.inl rfl) .var))
    ((ptrVal_castAdd (a := rd "s" tS l) hc hs hm).trans hadd) hK hI h

/-- **`i = e, ph = (set*)(canong) + (j);`** (naugraph.c:154's
for-initialisation, `GRAPHROW0`) on the pure path: when every memory of
the frame after `i`'s store reads `canong` as `p` and `j` as `n`, and
moving `p` by `n` words gives `q` there, the continuation is given the
frame with `ph` holding `q`. -/
theorem fixGraphRow (hIK : IKeep I K) (hF : FrB heap L m₀ A S M) {x : String} {s : Slot}
    (hl : look S x = some s) {nb : Nat} {sg : Bool} {al : Nat} (hlay : s.lay = .int nb sg al) {t : QualType}
    {l : SrcPos} (hlo : LayOK L A t (.int nb sg al)) {rhs₁ : Ast.Expr} {v : Int}
    (hv : pureVal ⟨L, A⟩ M rhs₁ = some v) {v' : Int} (hw : wrapInt sg nb v = v') {ty₁ : QualType} {cat₁ : ValueCat}
    {loc₁ : SrcPos} {xp : String} {sp : Slot} (hlp : look (upd S x (.int v')) xp = some sp) (hlayp : sp.lay = .ptr)
    {tp : QualType} {lp : SrcPos} (hlop : LayOK L A tp .ptr)
    {tG tS ty₃ : QualType} {lg : SrcPos} (hc : castSameB tG.ty tS.ty = true) {j : Ast.Expr} {q : Ptr}
    (hq : ∀ M₁, FrB heap L m₀ A (upd S x (.int v')) M₁ → KeptOut [s.b] M M₁ →
      ∃ p n, VerifiedCC.Logic.ptrVal ⟨L, A⟩ M₁ (rd "canong" tG lg) = some p ∧ pureVal ⟨L, A⟩ M₁ j = some n ∧
        addPtr M₁ p (n * 8) = some q)
    {ty₂ : QualType} {cat₂ : ValueCat} {loc₂ : SrcPos} {ty : QualType} {cat : ValueCat} {loc : SrcPos}
    (hK : ∀ b, K b → b < m₀.next)
    (hI : I (.stmt (.expr (.mk (.comma (.mk (.assign (.mk (.var (.local x)) t .lvalue l) rhs₁) ty₁ cat₁ loc₁)
      (.mk (.assign (.mk (.var (.local xp)) tp .lvalue lp) (castAdd (rd "canong" tG lg) tS j 8 ty₃ lg)) ty₂ cat₂ loc₂))
        ty cat loc)) k A stk M, log))
    (h : ∀ M', FrB heap L m₀ A (upd (upd S x (.int v')) xp (.ptr q)) M' → KeptOut [s.b, sp.b] M M' →
      I (.stmt .null k A stk M', log) → Reach (openLTS L E') I W Q (.stmt .null k A stk M', log)) :
    Reach (openLTS L E') I W Q (.stmt (.expr (.mk (.comma (.mk (.assign (.mk (.var (.local x)) t .lvalue l) rhs₁) ty₁ cat₁ loc₁)
      (.mk (.assign (.mk (.var (.local xp)) tp .lvalue lp) (castAdd (rd "canong" tG lg) tS j 8 ty₃ lg)) ty₂ cat₂ loc₂))
        ty cat loc)) k A stk M, log) :=
  reach_vcg_asgIntPtr hIK hF hl hlay hlo hv hw hlp hlayp hlop
    (fun M₁ hF₁ hk₁ => by
      obtain ⟨p, n, hp, hn, ha⟩ := hq M₁ hF₁ hk₁
      exact (ptrVal_castAdd (a := rd "canong" tG lg) hc hp hn).trans ha) hK hI h
end

end VerifiedCC.Logic.VCG.Examples.HeapCastPtrEx
