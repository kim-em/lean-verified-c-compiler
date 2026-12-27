/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.VCG.MemberStatic
import TrackerTheorems.VCG.PermsetRules
import TrackerTheorems.VCG.IncLt
import TrackerTheorems.VCG.CompoundLt

/-! # `sp->f = 0;`, `++sp->g;` and `sp->h += x;` through a pointer static

The static `sp` holds a block pointer to a structure in a block `b`
below the frame's entry memory's `next` (nauty's `stats`, pointing to
the caller's `statsblk`): the left operand's premises come from
`locVal_memberStatic` and `volFree_memberDerefVar`, and the statements
from `reach_vcg_assignLtS`, `reach_vcg_incLt` and `reach_vcg_compoundLt`. -/

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast
  TrackerTheorems.Run

namespace VerifiedCC.Logic.VCG.Examples

section
variable {L : Linked} {heap : Bool} {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop}
  {log : List Event} {m₀ : Mem} {A : Act} {S : List Scope} {M : Mem} {k : Cont} {stk : List Frame}
  {sym : String} {bS b : BlockId} {off : Nat} {tp t' dt tf : QualType} {l l' l₀ lf : SrcPos} {f₁ f₂ : Bool} {rp}
  {cat : ValueCat} {sb : Bool} {c : CompositeId} {i : Nat} {mb : Member} {sz : Nat}

/-- The left operand `sp->f`, member `i` of `*sp`. -/
abbrev spF (sym : String) (tp t' dt tf : QualType) (l l' l₀ lf : SrcPos) (f₁ f₂ : Bool) (rp : List ConvKind) (cat : ValueCat)
    (sb : Bool) (c : CompositeId) (i : Nat) : Ast.Expr :=
  .mk (.member (.mk (.deref (.mk (.conv .lvalue (.mk (.var (.global sym none)) tp .lvalue l) f₁ f₂ rp) t' cat l') sb)
    dt .lvalue l₀) c i) tf .lvalue lf

/-- **`sp->f = 0;`** for an integer member `f` (`stats->numnodes = 0;`,
nauty.c:472), the constant converted to the member's type as by
assignment, as the frontend elaborates it (C17 6.5.16.1p2). -/
example (hIK : IKeep I K) (hF : FrB heap L m₀ A S M)
    (hres : L.resolve A.unit sym = some bS) (ht : ptrTy tp = true)
    (hd : declVol ⟨L, A⟩ (.global sym none) = false)
    (hacc : accessOf L.target (L.enums A.unit) tp = some (.ptr, 8))
    (hc : ptrCellAt M bS 0 8 = some (.blk b off .whole))
    (hmb : memberOf (L.comps A.unit) c i = some mb) (hsz : compSize (L.comps A.unit) c = some sz)
    (hle : mb.offset ≤ sz) (hadd : (addPtr M (.blk b off .whole) sz).isSome)
    (hit : intTy tf = true) {n : Nat} {sg : Bool} {al : Nat}
    (hfa : accessOf L.target (L.enums A.unit) tf = some (.int n sg, al)) (hs : SlotAt M b (off + mb.offset) n al)
    (hb : b < m₀.next) (hKb : ¬ K b) (hK : ∀ b, K b → b < m₀.next)
    {t₀ : QualType} {cat' : ValueCat} {loc l₃ : SrcPos} {cf ff : Bool} {rc : List ConvKind}
    (hv : pureVal ⟨L, A⟩ M (.mk (.conv .assign (.mk (.intConst 0) t₀ .rvalue l₃) cf ff rc) tf .rvalue loc) = some 0)
    (hI : I (.stmt (.expr (.mk (.assign (spF sym tp t' dt tf l l' l₀ lf f₁ f₂ rp cat sb c i)
      (.mk (.conv .assign (.mk (.intConst 0) t₀ .rvalue l₃) cf ff rc) tf .rvalue loc)) tf cat' loc)) k A stk M, log))
    (h : ∀ M', FrB heap L (VerifiedCC.Logic.setMem m₀ b (off + mb.offset) ((bytesOfInt n 0).map AByte.int)) A S M' →
      I (.stmt .null k A stk M', log) → Reach (openLTS L E) I W Q (.stmt .null k A stk M', log)) :
    Reach (openLTS L E) I W Q (.stmt (.expr (.mk (.assign (spF sym tp t' dt tf l l' l₀ lf f₁ f₂ rp cat sb c i)
      (.mk (.conv .assign (.mk (.intConst 0) t₀ .rvalue l₃) cf ff rc) tf .rvalue loc)) tf cat' loc)) k A stk M, log) :=
  reach_vcg_assignLtS hIK hF
    (asgL_int (locVal_memberStatic hres ht hd hacc hc hmb hsz hle hadd) (volFree_memberDerefVar _) hit hfa hs hv)
    hb StoreOK.ints hKb hK hI fun M' hF' _ hI' => h M' hF' hI'

/-- **`++sp->g;`** for an integer member `g` holding `x` (`++stats->numnodes;`):
the statement runs on to the memory with `g` written. -/
example (hIK : IKeep I K) (hF : FrB heap L m₀ A S M)
    (hres : L.resolve A.unit sym = some bS) (ht : ptrTy tp = true)
    (hd : declVol ⟨L, A⟩ (.global sym none) = false)
    (hacc : accessOf L.target (L.enums A.unit) tp = some (.ptr, 8))
    (hc : ptrCellAt M bS 0 8 = some (.blk b off .whole))
    (hmb : memberOf (L.comps A.unit) c i = some mb) (hsz : compSize (L.comps A.unit) c = some sz)
    (hle : mb.offset ≤ sz) (hadd : (addPtr M (.blk b off .whole) sz).isSome)
    (hit : intTy tf = true) {kl : IntKind} (hkind : tf.ty = .int kl) {n : Nat} {sg : Bool} {al : Nat}
    (hfa : accessOf L.target (L.enums A.unit) tf = some (.int n sg, al)) (hs : SlotAt M b (off + mb.offset) n al)
    {x r : Int} (hx : cellValAt M b (off + mb.offset) n sg al = some x) {kd : ArithKind} {ct : QualType}
    (har : ∃ kc sg w, ct.ty = .int kc ∧ arithIntOf kd = some (sg, w) ∧
      intArith .add sg w (convInt L.target kc x) 1 = some r)
    (hb : b < m₀.next) (hKb : ¬ K b) (hK : ∀ b, K b → b < m₀.next)
    {pre : Bool} {fe} {ty : QualType} {cat' : ValueCat} {loc : SrcPos}
    (hI : I (.stmt (.expr (.mk (.incDec pre true (spF sym tp t' dt tf l l' l₀ lf f₁ f₂ rp cat sb c i) kd ct fe)
      ty cat' loc)) k A stk M, log))
    (h : I (.stmt .null k A stk (VerifiedCC.Logic.setMem M b (off + mb.offset) (cpdLBytes n (convInt L.target kl r))), log) →
      Reach (openLTS L E) I W Q
        (.stmt .null k A stk (VerifiedCC.Logic.setMem M b (off + mb.offset) (cpdLBytes n (convInt L.target kl r))), log)) :
    Reach (openLTS L E) I W Q (.stmt (.expr (.mk (.incDec pre true (spF sym tp t' dt tf l l' l₀ lf f₁ f₂ rp cat sb c i)
      kd ct fe) ty cat' loc)) k A stk M, log) :=
  reach_vcg_incLt hIK hF
    ⟨locVal_memberStatic hres ht hd hacc hc hmb hsz hle hadd, volFree_memberDerefVar _, hit, hkind, hfa, hs, hx, har⟩
    hb hKb hK hI fun _ _ hI' => h hI'

/-- **`sp->h += e;`** for an integer member `h` holding `x` and `e` of
value `y` (`stats->tctotal += tcellsize;`). -/
example (hIK : IKeep I K) (hF : FrB heap L m₀ A S M)
    (hres : L.resolve A.unit sym = some bS) (ht : ptrTy tp = true)
    (hd : declVol ⟨L, A⟩ (.global sym none) = false)
    (hacc : accessOf L.target (L.enums A.unit) tp = some (.ptr, 8))
    (hc : ptrCellAt M bS 0 8 = some (.blk b off .whole))
    (hmb : memberOf (L.comps A.unit) c i = some mb) (hsz : compSize (L.comps A.unit) c = some sz)
    (hle : mb.offset ≤ sz) (hadd : (addPtr M (.blk b off .whole) sz).isSome)
    (hit : intTy tf = true) {kl : IntKind} (hkind : tf.ty = .int kl) {n : Nat} {sg : Bool} {al : Nat}
    (hfa : accessOf L.target (L.enums A.unit) tf = some (.int n sg, al)) (hs : SlotAt M b (off + mb.offset) n al)
    {x y z : Int} (hx : cellValAt M b (off + mb.offset) n sg al = some x) {rhs : Ast.Expr}
    (hy : pureVal ⟨L, A⟩ M rhs = some y) {o : ArithOp} {kd : ArithKind} {ct : QualType} {tc fc : ConvKind}
    (hcv : intConvKind tc = true ∧ intConvKind fc = true)
    (har : ∃ kc sg w, ct.ty = .int kc ∧ arithIntOf kd = some (sg, w) ∧
      intArith o sg w (convInt L.target kc x) y = some z)
    (hb : b < m₀.next) (hKb : ¬ K b) (hK : ∀ b, K b → b < m₀.next)
    {fe} {ty : QualType} {cat' : ValueCat} {loc : SrcPos}
    (hI : I (.stmt (.expr (.mk (.compoundAssign o kd (spF sym tp t' dt tf l l' l₀ lf f₁ f₂ rp cat sb c i) rhs ct tc fc fe)
      ty cat' loc)) k A stk M, log))
    (h : ∀ M', I (.stmt .null k A stk M', log) → Reach (openLTS L E) I W Q (.stmt .null k A stk M', log)) :
    Reach (openLTS L E) I W Q (.stmt (.expr (.mk (.compoundAssign o kd (spF sym tp t' dt tf l l' l₀ lf f₁ f₂ rp cat sb c i)
      rhs ct tc fc fe) ty cat' loc)) k A stk M, log) :=
  reach_vcg_compoundLt hIK hF
    ⟨locVal_memberStatic hres ht hd hacc hc hmb hsz hle hadd, volFree_memberDerefVar _, hit, hkind, hfa, hs, hx, hy,
      hcv, har⟩
    hb hKb hK hI fun M' _ _ hI' => h M' hI'

end

end VerifiedCC.Logic.VCG.Examples
