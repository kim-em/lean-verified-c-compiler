/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.VCG.CallFrame
import TrackerTheorems.VCG.PermsetRules

/-!
# Heap-mode forms of four frame rules, and the `MemOK` an assignment call returns

Each example applies one rule at the heap mode's frame (`FrB true`). If a
rule went back to the non-heap `Fr`, or lost a premise it now hands on,
these examples would fail to check:

* `Fr.pinc` and `reach_vcg_asgPIncLt` (`++p`, `--p` and `*--p = R;`)
  accept a frame of either mode.
* `FrB.keepOn_overlay` gives the `KeepsOn` half of
  `FrB.overwrite_keepOn` from the callee's `KeepsOn` and a fresh entry
  memory only. It needs no disjointness of the slots from the footprint,
  and no `MemOK` of the return memory.
* `FrB.fnPtrVal` reads a pointer slot's variable whose type's access is
  a function pointer's.
* The continuation of `reach_vcg_asgCallGStmt` gets the return memory's
  `MemOK`, so it can apply `FrB.overwrite_keepOn` there.
-/

namespace VerifiedCC.Logic.VCG.Examples

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast
  TrackerTheorems.Run

section
variable {L : Linked} {m₀ : Mem} {A : Act} {S : List Scope} {M : Mem}

/-- `++p` or `--p` (`inc`) from a pointer slot at the heap mode's frame. -/
example (hF : FrB true L m₀ A S M) {x : String} {s : Slot} (hl : look S x = some s) (hlay : s.lay = .ptr)
    {q : Ptr} (hv : s.v = .ptr q) {t : QualType} (hlo : LayOK L A t .ptr) (hvt : t.quals.volatile = false)
    {l : SrcPos} {inc : Bool} {sz : Nat} {q' : Ptr} (hadd : addPtr M q (incBy inc sz) = some q') :
    PInc ⟨L, A⟩ M (.mk (.var (.local x)) t .lvalue l) inc sz s.b 8 q q' :=
  Fr.pinc hF hl hlay hv hlo hvt hadd

/-- `*--p = R;` at the heap mode's frame: the continuation gets the heap
mode's frame back, over the entry memory with the store. -/
example {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop} {k : Cont} {stk : List Frame}
    {log : List Event} (hIK : IKeep I K) (hF : FrB true L m₀ A S M) {x : String} {s : Slot}
    (hl : look S x = some s) (hlay : s.lay = .ptr) {P : PAS} (hS : P.OK L A M) (hbx : P.bx = s.b)
    (hlt : P.bo < m₀.next) (hst : StoreOK (P.mS M) P.bo P.bs) (hK : ∀ b, K b → b < m₀.next) (ho : ¬ K P.bo)
    (hI : I (.stmt (.expr P.A) k A stk M, log))
    (h : ∀ M', FrB true L (setMem m₀ P.bo P.off P.bs) A (upd S x (.ptr P.q')) M' →
      I (.stmt .null k A stk M', log) → Reach (openLTS L E) I W Q (.stmt .null k A stk M', log))
    (hq : AmbJoin M (BytesAmb (ptrFrags P.q'))) (hbs : AmbJoin (P.mS M) (BytesAmb P.bs)) :
    Reach (openLTS L E) I W Q (.stmt (.expr P.A) k A stk M, log) :=
  reach_vcg_asgPIncLt hIK hF hl hlay hS hbx hlt hst hK ho hI h hq hbs

/-- The overlay keeps the entry memory on the footprint, from the callee's
`KeepsOn` and a fresh entry memory alone. -/
example (hF : FrB true L m₀ A S M) {M' : Mem} {bs : List BlockId} {cs : List PlaceCon}
    (hC : KeepsOn M M' bs cs) (hf₀ : Mem.Fresh m₀) : KeepsOn m₀ (overlay m₀ M' bs cs) bs cs :=
  hF.keepOn_overlay hC hf₀

/-- A function pointer read from a pointer slot at the heap mode's frame. -/
example (hF : FrB true L m₀ A S M) {x : String} {s : Slot} (hl : look S x = some s) (hlay : s.lay = .ptr)
    {q : Ptr} (hv : s.v = .ptr q) {t t' : QualType} (ht : ptrTy t = true)
    (hacc : accessOf L.target (L.enums A.unit) t = some (.fnPtr, 8)) {l₁ l₂ : SrcPos} {f₁ f₂ : Bool}
    {rp : List ConvKind} {c : ValueCat} :
    VerifiedCC.Logic.ptrVal ⟨L, A⟩ M (.mk (.conv .lvalue (.mk (.var (.local x)) t .lvalue l₁) f₁ f₂ rp) t' c l₂) =
      some q :=
  hF.fnPtrVal hl hlay hv ht hacc

end

/-- `x = f(…);`: the continuation uses the return memory's `MemOK` to move
the entry memory (`FrB.overwrite_keepOn`), for a call footprint `bs`
disjoint from the frame's slots and a fresh entry memory. -/
example {L : Linked} {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop} {log : List Event}
    {u : Nat} {sym : String} {d : FunctionDecl} {b : FunctionBody} {fty : FunType} {bg : BlockId}
    {es : Array Ast.Expr} {vs : List Val} {f : Ast.Expr} {gen : Bool} {tyg ty t : QualType} {catg cat : ValueCat}
    {lg loc lx : SrcPos} {k : Cont} {stk : List Frame} {m₀ : Mem} {A : Act} {S : List Scope} {M : Mem}
    {x : String} {s : Slot} {n : Nat} {sg : Bool} {al : Nat}
    {Pre : List Event → List Val → Mem → Prop} {Post : List Event → List Val → Mem → Val → List Event → Mem → Prop}
    (hF : FrB true L m₀ A S M) (hl : look S x = some s) (hlay : s.lay = .int n sg al)
    (hlo : LayOK L A t (.int n sg al)) (hS : OpenSpec L E I W u d b Pre Post)
    (hstk : Internal stk) (hk : CallOK L A u sym d b fty bg es vs M) (hIK : IKeep I K) (hK : ∀ b, K b → b < m₀.next)
    (hI : I (.stmt (.expr (asgGE (.mk (.var (.local x)) t .lvalue lx) f es fty gen tyg catg lg ty cat loc)) k A stk M,
      log)) (hpre : Pre log vs M) (hint : ∀ w log' M', Post log vs M w log' M' → ∃ z : Int, w = .int z)
    (hfs : FnG ⟨L, A⟩ M bg f (.src f)) (hv : argVals ⟨L, A⟩ M es.toList = some vs)
    (bs : List BlockId) (hPK : ∀ w log' M', Post log vs M w log' M' → ∃ cs, KeepsOn M M' bs cs)
    (hd : ∀ s ∈ flat S, s.b ∉ bs) (hf₀ : Mem.Fresh m₀)
    (h : ∀ (z : Int) log' M' cs, Post log vs M (.int z) log' M' →
      (∃ m₁ : Mem, m₁.next = m₀.next ∧ KeepsOn m₀ m₁ bs cs ∧ FrB true L m₁ A S M') →
      I (.stmt .null k A stk (storeMem M' s.b n z), log') →
      Reach (openLTS L E) I W Q (.stmt .null k A stk (storeMem M' s.b n z), log')) :
    Reach (openLTS L E) I W Q
      (.stmt (.expr (asgGE (.mk (.var (.local x)) t .lvalue lx) f es fty gen tyg catg lg ty cat loc)) k A stk M,
        log) :=
  reach_vcg_asgCallGStmt hF hl hlay hlo hS hstk hk hIK hK hI hpre hint hfs hv bs hPK
    fun z log' M' cs hpo hC hok _ hI' => by
      obtain ⟨m₁, hn, -, hko, hF₁⟩ := hF.overwrite_keepOn hC hd hok hf₀
      exact h z log' M' cs hpo ⟨m₁, hn, hko, hF₁⟩ hI'

end VerifiedCC.Logic.VCG.Examples
