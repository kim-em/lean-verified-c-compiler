/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.VCG.HeapAssign
import TrackerTheorems.VCG.ReachPtrCompound

/-!
# A pointer cast to a typedef-identical pointer type, then pointer arithmetic

nauty's `set` and `graph` are typedefs of `setword` (nauty.h), and a
typedef is a synonym for its type (C17 6.7.8p3), so its casts between
`set *`, `graph *` and `setword *` are casts to a compatible pointer type
(6.7.6.1p2) that keep the value (6.3p2): `.conv .cast` with `castSameB`,
`ptrVal_cast`, `Conv.castPtr`. That holds whatever type `setword` is; on
the tracked x86-64 Linux build (`WORDSIZE=64`, LP64) it is `unsigned long`,
which `castSameB_word` instantiates.

* `castAdd`: an AST node `(T *)(a) + (i)`, a `.conv .cast` to `tW` then a
  pointer addition scaled by the caller's `sz`; that the cast is an identity
  is `castSameB`'s, separately. Its shape is that of nauty.h:685's `EMPTYSET0`
  initialisation `es_ = (setword*)(setadd)+(m)`, and of nauty.h:686's
  `GRAPHROW0`, `(set*)(g) + (m)*(size_t)(v)`, which the tracked build selects
  for naugraph.c:154's `ph = GRAPHROW(canong,samerows,M)` (with `MAXM == 1`
  and `ONE_WORD_SETS` it would be `GRAPHROW1`, with no multiplication).
* `hfrag_castAdd`: it is in the heap view's fragment (`HFrag`, by `HConv`'s
  identity-cast case) when `a` and `i` are and the cast is an identity.
* `ptrVal_castAdd`: in any memory where `a` evaluates (`ptrVal`) to `p` and
  `i` (`pureVal`) to `n`, the pure value is `addPtr m p (n * sz)`, an
  `Option`: `p` moved by `n * sz` bytes, or `none` where that leaves the
  object. In the real run the result is related to the view's by `LeafRel`
  (`reach_vcg_assignHPtr`), not equal to it.
* `fixEmpty`: `es_ = (setword*)(s)+(m);` for a local pointer slot `es_`, the
  locals `s` and `m`, through the heap pointer cells (`reach_vcg_assignHPtr`):
  when the view reads `s` as `pv`, `m` as `n`, and moving `pv` by `n` words
  succeeds in the view (`pv'`), the slot holds a pointer related to `pv'`.
* `fixGraphRow`: `i = e, ph = (set*)(canong) + (j);`, naugraph.c:154's
  for-initialisation shape, on the pure path (`reach_vcg_asgIntPtr`): in each
  memory of the frame after `i`'s store that keeps the rest of `M`
  (`KeptOut [s.b]`), witnesses `p` for `canong` and `n` for `j`, which may
  depend on that memory, move to the one pointer `q`; `ph` then holds `q`.

These are illustrative trees: the variable names (`s`, `m`, `canong`) are
fixed, one position is shared by a variable, its conversions and the
addition, and the types, the index expression `j` and the remaining
positions are parameters. The frozen trees' instances are the consumers'
work.
-/

namespace VerifiedCC.Logic.VCG.Examples.HeapCastPtrEx

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast
  TrackerTheorems.Run

/-- `x` read as an rvalue. -/
abbrev rd (x : String) (t : QualType) (l : SrcPos) : Ast.Expr :=
  .mk (.conv .lvalue (.mk (.var (.local x)) t .lvalue l) false false []) t .rvalue l

/-- `(T *)(a) + (i)`: a `.conv .cast` of `a` to `tW`, then `+ i` scaled by the
caller's `sz` bytes. Whether the cast is an identity is `castSameB`'s. -/
abbrev castAdd (a : Ast.Expr) (tW : QualType) (i : Ast.Expr) (sz : Nat) (ty : QualType) (l : SrcPos) : Ast.Expr :=
  .mk (.ptrAdd (.mk (.conv .cast a true false []) tW .rvalue l) i sz false) ty .rvalue l

theorem hfrag_castAdd {a i : Ast.Expr} {tW ty : QualType} {sz : Nat} {l : SrcPos}
    (hc : castSameB a.ty.ty tW.ty = true) (ha : HFrag a) (hi : HFrag i) : HFrag (castAdd a tW i sz ty l) :=
  .ptrAdd (.conv (.inr (.inr (.inr (.inr (.inl ⟨rfl, hc⟩))))) ha) hi

/-- **The value of `(T *)(a) + (i)`**: `addPtr` of `a`'s pointer by `n * sz`
bytes, an `Option` (`none` where that leaves the object). -/
theorem ptrVal_castAdd {X : Ctx} {m : Mem} {a i : Ast.Expr} {tW ty : QualType} {sz : Nat} {l : SrcPos}
    (hc : castSameB a.ty.ty tW.ty = true) {p : Ptr} (hp : VerifiedCC.Logic.ptrVal X m a = some p) {n : Int}
    (hn : pureVal X m i = some n) :
    VerifiedCC.Logic.ptrVal X m (castAdd a tW i sz ty l) = addPtr m p (n * sz) := by
  simp [VerifiedCC.Logic.ptrVal, hp, hc, hn]

/-- A pointer to `unsigned long`, the tracked build's `setword`. -/
abbrev tWP : QualType := .mk (.pointer (.mk (.int .ulong) {} none)) {} none

theorem castSameB_word : castSameB tWP.ty tWP.ty = true := by decide

section
variable {L : Linked} {E' : EnvSpec} {I : State × List Event → Prop} {K : BlockId → Prop} {W Q : State × List Event → Prop}
  {log : List Event} {m₀ : Mem} {A : Act} {S : List Scope} {M : Mem} {k : Cont} {stk : List Frame} {heap : Bool}

/-- **`es_ = (setword*)(s)+(m);`** (`EMPTYSET0`'s initialisation) through
the heap pointer cells `E`: when the view reads `s` as `pv` and `m` as `n`,
and moving `pv` by `n` words succeeds in the view (`hadd`, giving `pv'`),
the continuation is given the slot holding a pointer related to `pv'`
(`LeafRel`), at a real memory of the run. -/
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
for-initialisation, `GRAPHROW0` in the tracked build) on the pure path:
when each memory `M₁` of the frame after `i`'s store that keeps the rest of
`M` (`KeptOut [s.b] M M₁`) reads `canong` as some `p` and `j` as some `n`
(witnesses that may depend on `M₁`), and moving `p` by `n` words gives the
one pointer `q` there, the continuation is given the frame with `ph`
holding `q`. -/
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
