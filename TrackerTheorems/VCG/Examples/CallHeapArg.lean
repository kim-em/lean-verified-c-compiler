/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.VCG.CallFrame
import TrackerTheorems.VCG.Arrays

/-!
# Heap reads in call arguments (canonio.c:84, :87)

`putbyte(h[i] >> sh);`: the argument reads an integer array through a
pointer slot `h` of the frame, below the entry memory's `next` (`IntsAt`
of the entry memory, carried to the call's memory by `IntsAt.ofFr`). The
call twins take `argVals` at the call's memory, which `pureVal` computes
through the heap (`pv_ptrIdxI`), so the twin applies unchanged.

The pointer is a literal `.blk` pointer. An ambiguous pointer (`.amb`)
with no choice recorded reads nothing through `pureVal` (one committed
to its upper block reads through `addPtr`); an argument through one needs the
choice-committing evaluation that conditions get from `reach_heap_test`,
which the call rules do not have. An argument expression that passes a
pointer value passes the raw pointer, and the callee's contract can take
it as `PtrTo`; this is unlike an argument that reads through a pointer,
as `h[i]` here. Reads and stores through a
cell holding one, in the statements around the call, run against the view
(`hview`), where `malloc`'d arrays are `.blk` pointers (`reach_heap_pure`,
`reach_vcg_assignHHeapInt`).
-/

namespace VerifiedCC.Logic.VCG.Examples

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast
  TrackerTheorems.Run

section
variable {L : Linked} {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop} {log : List Event}
  {u : Nat} {sym : String} {d : FunctionDecl} {b : FunctionBody} {fty : FunType} {bg : BlockId}
  {f : Ast.Expr} {gen : Bool} {ty : QualType} {cat : ValueCat} {l : SrcPos} {k : Cont} {stk : List Frame}
  {m₀ : Mem} {A : Act} {S : List Scope} {M : Mem}

/-- `h[i]`, as the frontend writes it (`tP` the pointer's type, `tE` the
element's). -/
abbrev hIdx (tP tE tI : QualType) (p : SrcPos) : Ast.Expr :=
  .mk (.conv .lvalue (.mk (.deref (.mk (.ptrAdd (.mk (.conv .lvalue (.mk (.var (.local "h")) tP .lvalue p)
      false false []) tP .rvalue p)
    (.mk (.conv .lvalue (.mk (.var (.local "i")) tI .lvalue p) false false []) tI .rvalue p) 4 false)
    tP .rvalue p) true) tE .lvalue p) false false []) tE .rvalue p

/-- **`putbyte(h[i] >> sh);`** with `h` pointing into the caller's array of
`len` four-byte integers `g`, `i` an element: the argument is
`g i / 2 ^ y` for the shift's value `y`, and the call twin
(`reach_vcg_callGStmt`) runs with it. -/
example (hIK : IKeep I K) (hF : FrB true L m₀ A S M) (hK : ∀ b, K b → b < m₀.next)
    {tP tE tI tr : QualType} {p : SrcPos}
    -- `h`, a pointer slot to the caller's array
    {sh : Slot} (hlh : look S "h" = some sh) (hlayh : sh.lay = .ptr) {bo : BlockId} {off : Nat}
    (hvh : sh.v = .ptr (.blk bo off .whole)) (hloh : LayOK L A tP .ptr)
    {len : Nat} {g : Nat → Int} (hA : IntsAt m₀ bo off 4 true len g)
    -- `i`, an int slot holding an element's index
    {si : Slot} (hli : look S "i" = some si) (hlayi : si.lay = .int 4 true 4) {z : Int} (hvi : si.v = .int z)
    (hloi : LayOK L A tI (.int 4 true 4)) (h0 : 0 ≤ z) (hlt : z < len)
    (htE : intTy tE = true)
    (hvol : volFree ⟨L, A⟩ (.mk (.deref (.mk (.ptrAdd (.mk (.conv .lvalue (.mk (.var (.local "h")) tP .lvalue p)
      false false []) tP .rvalue p)
      (.mk (.conv .lvalue (.mk (.var (.local "i")) tI .lvalue p) false false []) tI .rvalue p) 4 false)
      tP .rvalue p) true) tE .lvalue p) = true)
    (hacc : accessOf L.target (L.enums A.unit) tE = some (.int 4 true, 4))
    -- the shift
    {shE : Ast.Expr} {ak : ArithKind} {sg : Bool} {w : Nat} (hak : arithIntOf ak = some (sg, w))
    (hts : intTy shE.ty = true) {y : Int} (hy : pureVal ⟨L, A⟩ M shE = some y) (hy0 : 0 ≤ y) (hyw : y < w)
    {Pre : List Event → List Val → Mem → Prop} {Post : List Event → List Val → Mem → Val → List Event → Mem → Prop}
    (hS : OpenSpec L E I W u d b Pre Post) (hstk : Internal stk)
    (hk : CallOK L A u sym d b fty bg #[.mk (.arith .shr ak (hIdx tP tE tI p) shE false) tr .rvalue p]
      [.int (g z.toNat / 2 ^ y.toNat)] M)
    (hpre : Pre log [.int (g z.toNat / 2 ^ y.toNat)] M)
    (hsc : ∀ w log' M', Post log [.int (g z.toNat / 2 ^ y.toNat)] M w log' M' → ScalarVal w)
    (hfs : FnG ⟨L, A⟩ M bg f (.src f)) (bs : List BlockId)
    (hPK : ∀ w log' M', Post log [.int (g z.toNat / 2 ^ y.toNat)] M w log' M' → ∃ cs, KeepsOn M M' bs cs)
    (hI : I (.stmt (.expr (callGE f #[.mk (.arith .shr ak (hIdx tP tE tI p) shE false) tr .rvalue p] fty gen ty cat l))
      k A stk M, log))
    (hfin : ∀ w log' M' cs, Post log [.int (g z.toNat / 2 ^ y.toNat)] M w log' M' → KeepsOn M M' bs cs →
      FrB true L (overlay m₀ M' bs cs) A (forget S bs) M' → I (.stmt .null k A stk M', log') →
      Reach (openLTS L E) I W Q (.stmt .null k A stk M', log')) :
    Reach (openLTS L E) I W Q
      (.stmt (.expr (callGE f #[.mk (.arith .shr ak (hIdx tP tE tI p) shE false) tr .rvalue p] fty gen ty cat l))
        k A stk M, log) := by
  have hO := hF.ptrVal hlh hlayh hvh hloh (t' := tP) (l₁ := p) (l₂ := p) (f₁ := false) (f₂ := false) (rp := [])
    (c := .rvalue)
  have hiv := hF.pureVal hli hlayi hvi hloi (t' := tI) (l₁ := p) (l₂ := p) (f₁ := false) (f₂ := false) (rp := [])
    (c := .rvalue)
  have hx : pureVal ⟨L, A⟩ M (hIdx tP tE tI p) = some (g z.toNat) :=
    pv_ptrIdxI hO (hA.ofFr hF) hiv h0 hlt htE hvol hacc
  have hv : argVals ⟨L, A⟩ M
      (#[Ast.Expr.mk (.arith .shr ak (hIdx tP tE tI p) shE false) tr .rvalue p] : Array Ast.Expr).toList =
        some [.int (g z.toNat / 2 ^ y.toNat)] := by
    have htI : intTy (hIdx tP tE tI p).ty = true := htE
    have hpa : ∀ {a c : Ast.Expr} {x x' : Int}, intTy a.ty = true → intTy c.ty = true →
        pureVal ⟨L, A⟩ M a = some x → pureVal ⟨L, A⟩ M c = some x' →
        pureVal ⟨L, A⟩ M (.mk (.arith .shr ak a c false) tr .rvalue p) = intArith .shr sg w x x' := by
      intro a c x x' ha hc hxa hxc; simp [pureVal, ha, hc, hak, hxa, hxc]
    simp only [argVals, argVal, hpa htI hts hx hy, ia_shr hy0 hyw]
  exact reach_vcg_callGStmt hF hS hstk hk hIK hK hI hpre hsc hfs hv bs hPK hfin

end

end VerifiedCC.Logic.VCG.Examples
