/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.NautyCanonIO.Program
import TrackerTheorems.VCG.MemberStatic

/-!
# `stats->numorbits = orbjoin(…);`: a call assignment into a member through a pointer static

* `stats988_eq`, `stats1000_eq`: nauty.c:988 and :1000, in the frontend's tree of nauty
  (`TrackerTheorems.NautyCanonIO.nauty`, function 524, `processnode`; its body's statement 9,
  a `switch` whose body is a block, its statements 5 and 14): each is
  `stats->numorbits = orbjoin(…);`, the destination member 2 of `statsblk` (composite 39, an
  unnamed structure the typedef names), of type `int`, through the static `stats`, the callee
  `orbjoin` with three arguments, on its line. The types of `stats`, of `*stats`, the callee's
  type, the arguments and the source positions are free, except that the callee's variable
  and its decay share one position (`fnD`).
* `fixStatsCall`: that statement for a call the rule supports (`reach_vcg_asgCallGLStmt`:
  `CallOK`, `FnG`, `argVals`) whose postcondition yields an integer, its destination's
  premises `hlv`, `hlvR`, `hagR` from `locVal_memberStatic`, `volFree_memberDerefVar` and
  `allSub_memberStatic`, given that the call keeps the static's block and the block `stats`
  points into (`hkeep`; `KeepsOn` gives it for existing blocks below `M.next` and outside
  the footprint). The block is the caller's `statsblk`, below the frame's entry memory's
  `next` and unshared (`hsh`). That is the caller's invariant: the entry to `densenauty` with
  `&stats` does not itself share the block (an internal call runs no `ExposeClosure`), but a
  later foreign call shares every block reachable from a shared one, so the program must
  keep `&stats` out of shared blocks.
-/

namespace VerifiedCC.Logic.VCG.Examples.MemberStaticCallEx

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast
  TrackerTheorems.Run

/-- `int`, as the frontend writes it. -/
abbrev tI : QualType := .mk (.int .int) {} none

/-- `sym->f`, member `i` of composite `c`, of type `int`, through the static pointer `sym`. -/
abbrev statsM (sym : String) (t dt : QualType) (l l' l₀ l'' : SrcPos) (c : CompositeId) (i : Nat) : Ast.Expr :=
  .mk (.member (.mk (.deref (.mk (.conv .lvalue (.mk (.var (.global sym none)) t .lvalue l) false false []) t .rvalue l')
    false) dt .lvalue l₀) c i) tI .lvalue l''

/-- `g` decayed to a pointer to its function. -/
abbrev fnD (g : String) (ft fpt : QualType) (l : SrcPos) : Ast.Expr :=
  .mk (.conv .functionDecay (.mk (.var (.global g none)) ft .lvalue l) false false []) fpt .rvalue l

/-- Statement `j` of the `switch` in `processnode` in the frontend's tree of nauty
(module documentation). -/
def procStmt (j : Nat) : Option Stmt :=
  match TrackerTheorems.NautyCanonIO.nauty.functions[524]? with
  | some d => if d.symbol = "processnode" then
      match d.body with
      | some b => match b.body with
        | .block _ ss => match ss[9]? with
          | some (Stmt.switch _ (Stmt.block _ ts)) => ts[j]?
          | _ => none
        | _ => none
      | none => none
    else none
  | none => none

set_option maxRecDepth 200000 in
/-- **The frontend's nauty.c:988 is `stats->numorbits = orbjoin(…);`**, on line 988. -/
theorem stats988_eq : ∃ (t dt ft fpt : QualType) (l l' l₀ l'' lf lg loc : SrcPos) (es : Array Ast.Expr)
    (fty : FunType) (ty : QualType) (cat : ValueCat),
    procStmt 5 = some (.expr (asgGE (statsM "stats" t dt l l' l₀ l'' 39 2) (fnD "orbjoin" ft fpt lf) es fty false
      tI .rvalue lg ty cat loc)) ∧ es.size = 3 ∧ loc.line = 988 :=
  ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl, rfl, rfl⟩

set_option maxRecDepth 200000 in
/-- **The frontend's nauty.c:1000 is `stats->numorbits = orbjoin(…);`**, on line 1000. -/
theorem stats1000_eq : ∃ (t dt ft fpt : QualType) (l l' l₀ l'' lf lg loc : SrcPos) (es : Array Ast.Expr)
    (fty : FunType) (ty : QualType) (cat : ValueCat),
    procStmt 14 = some (.expr (asgGE (statsM "stats" t dt l l' l₀ l'' 39 2) (fnD "orbjoin" ft fpt lf) es fty false
      tI .rvalue lg ty cat loc)) ∧ es.size = 3 ∧ loc.line = 1000 :=
  ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl, rfl, rfl⟩

section
variable {L : Linked} {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop} {log : List Event}
  {u : Nat} {sym' : String} {d : FunctionDecl} {b : FunctionBody} {fty : FunType} {bg : BlockId}
  {es : Array Ast.Expr} {vs : List Val} {f : Ast.Expr} {gen : Bool} {tyg : QualType} {catg : ValueCat}
  {lg : SrcPos} {ty : QualType} {cat : ValueCat} {loc : SrcPos} {k : Cont} {stk : List Frame}
  {m₀ : Mem} {A : Act} {S : List Scope} {M : Mem}

/-- **`sym->f = g(…);`** through a pointer static `sym` whose cell holds a block pointer
into the caller's unshared block `bx` below the entry memory's `next`, the call keeping
`sym`'s block and `bx` (module documentation). -/
theorem fixStatsCall (hF : FrB true L m₀ A S M) {Pre : List Event → List Val → Mem → Prop}
    {Post : List Event → List Val → Mem → Val → List Event → Mem → Prop}
    (hS : OpenSpec L E I W u d b Pre Post) (hstk : Internal stk) (hk : CallOK L A u sym' d b fty bg es vs M)
    (hIK : IKeep I K) (hK : ∀ b', K b' → b' < m₀.next)
    {sym : String} {bS bx : BlockId} {off : Nat} {t dt : QualType} {l l' l₀ l'' : SrcPos}
    {c : CompositeId} {i : Nat} {mb : Member} {sz : Nat}
    (hres : L.resolve A.unit sym = some bS) (ht : ptrTy t = true)
    (hd : declVol ⟨L, A⟩ (.global sym none) = false)
    (hacc : accessOf L.target (L.enums A.unit) t = some (.ptr, 8))
    (hc : ptrCellAt M bS 0 8 = some (.blk bx off .whole))
    (hmb : memberOf (L.comps A.unit) c i = some mb) (hsz : compSize (L.comps A.unit) c = some sz)
    (hle : mb.offset ≤ sz) (hadd : (addPtr M (.blk bx off .whole) sz).isSome)
    {n : Nat} {sg : Bool} {al : Nat} (hfa : accessOf L.target (L.enums A.unit) tI = some (.int n sg, al))
    (hs : SlotAt M bx (off + mb.offset) n al)
    (hbx : bx < m₀.next) (hsh : ∀ blk, M.blocks bx = some blk → blk.shared = false) (hkx : ¬ K bx)
    (hI : I (.stmt (.expr (asgGE (statsM sym t dt l l' l₀ l'' c i) f es fty gen tyg catg lg ty cat loc)) k A stk M,
      log))
    (hpre : Pre log vs M) (hint : ∀ w log' M', Post log vs M w log' M' → ∃ z : Int, w = .int z)
    (hfs : FnG ⟨L, A⟩ M bg f (.src f)) (hv : argVals ⟨L, A⟩ M es.toList = some vs)
    (hkeep : ∀ w log' M', Post log vs M w log' M' → M'.blocks bS = M.blocks bS ∧ M'.blocks bx = M.blocks bx)
    (bs : List BlockId) (hPK : ∀ w log' M', Post log vs M w log' M' → ∃ cs, KeepsOn M M' bs cs)
    (h : ∀ (z : Int) log' M' cs, Post log vs M (.int z) log' M' → KeepsOn M M' bs cs →
      FrB true L (setMem (overlay m₀ M' bs cs) bx (off + mb.offset) (asgBytes n z)) A (forget S bs)
        (setMem M' bx (off + mb.offset) (asgBytes n z)) →
      I (.stmt .null k A stk (setMem M' bx (off + mb.offset) (asgBytes n z)), log') →
      Reach (openLTS L E) I W Q (.stmt .null k A stk (setMem M' bx (off + mb.offset) (asgBytes n z)), log')) :
    Reach (openLTS L E) I W Q
      (.stmt (.expr (asgGE (statsM sym t dt l l' l₀ l'' c i) f es fty gen tyg catg lg ty cat loc)) k A stk M, log) := by
  have hloc := locVal_memberStatic (t'' := tI) (l'' := l'') (dt := dt) (l₀ := l₀) (sb := false) (f₁ := false)
    (f₂ := false) (rp := []) (t' := t) (cat := .rvalue) (l' := l') (l := l) hres ht hd hacc hc hmb hsz hle hadd
  have hvol := volFree_memberDerefVar (X := ⟨L, A⟩) (.global sym none) (t := t) (t' := t) (dt := dt) (t'' := tI)
    (l := l) (l' := l') (l₀ := l₀) (l'' := l'') (f₁ := false) (f₂ := false) (rp := []) (cat := .rvalue) (sb := false)
    (c := c) (i := i)
  have hag : ∀ w log' M', Post log vs M w log' M' →
      AllSub (ValsAgree ⟨L, A⟩ M' M) (statsM sym t dt l l' l₀ l'' c i) := fun w log' M' hpo =>
    allSub_memberStatic hres ht hd hacc hc (hkeep w log' M' hpo).1 (hkeep w log' M' hpo).2
  refine reach_vcg_asgCallGLStmt hF hS hstk hk hIK hK hbx hsh hkx hI hpre hint hfs hv
    ⟨hloc, rfl, hvol, hfa, hs⟩ (fun w log' M' hpo => ⟨?_, rfl, hvol, hfa, ?_⟩) hag bs hPK h
  · rw [(hag w log' M' hpo _ .refl).2.2]; exact hloc
  · obtain ⟨blk, h1, h2⟩ := hs
    exact ⟨blk, (hkeep w log' M' hpo).2.trans h1, h2⟩

end

end VerifiedCC.Logic.VCG.Examples.MemberStaticCallEx
