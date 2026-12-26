/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.VCG.CallAsgL
import TrackerTheorems.VCG.ReachMember

/-!
# `p->f = g(…);` (`reach_asgCallGLStmt`)

The shape of nauty.c's `stats->numorbits = orbjoin(orbits,workperm,n);`:
the left operand a member through a pointer variable `p`, the right an
internal call with an open specification. `AsgPlace` is built from the
facts about `p` and the structure (`p` holds a pointer to offset `off` of
block `bs`, the member `f` fits, its slot is writable), not assumed; and
from a callee whose postcondition leaves `p`'s block and the structure's
block alone, `hlvR` and `hagR` follow (`AsgPlace.of_blocks`, `va_rdVar`,
`va_deref`, `va_member`).
-/

namespace VerifiedCC.Logic.VCG.Examples

open VerifiedCC VerifiedCC.C VerifiedCC.Sem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast TrackerTheorems.Run

/-- `p->f = g(…);`, `p` a pointer variable read (the conversion `pE`). -/
example {L : Linked} {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop} {log : List Event}
    {u : Nat} {sym : String} {d : FunctionDecl} {b : FunctionBody} {fty : FunType} {bg : BlockId}
    {es : Array Ast.Expr} {vs : List Val} {g : Ast.Expr} {gen : Bool} {tyg ty : QualType} {catg cat : ValueCat}
    {lg loc : SrcPos} {k : Cont} {stk : List Frame} {m₀ : Mem} {A : Act}
    -- `p`, a variable of block `bp`, read
    {r : VarRef} {tv tpp tp t : QualType} {lv lc lp lf : SrcPos} {f₁ f₂ : Bool} {catp : ValueCat} {sb : Bool}
    {bp bs : BlockId} {off : Nat}
    -- the member `f`
    {c : CompositeId} {i : Nat} {mb : Member} {sz n : Nat} {sg : Bool} {al : Nat}
    {Pre : List Event → List Val → Mem → Prop} {Post : List Event → List Val → Mem → Val → List Event → Mem → Prop}
    (hbp : refBlock ⟨L, A⟩ r = some bp)
    (hp : ptrVal ⟨L, A⟩ m₀ (.mk (.conv .lvalue (.mk (.var r) tv .lvalue lv) f₁ f₂ []) tpp catp lc) =
      some (.blk bs off .whole))
    (hmb : memberOf (L.comps A.unit) c i = some mb) (hsz : compSize (L.comps A.unit) c = some sz)
    (hle : mb.offset ≤ sz) (hadd : (addPtr m₀ (.blk bs off .whole) sz).isSome)
    (hit : intTy t = true) (hacc : accessOf L.target (L.enums A.unit) t = some (.int n sg, al))
    (hvol : volFree ⟨L, A⟩ (.mk (.member (.mk (.deref (.mk (.conv .lvalue (.mk (.var r) tv .lvalue lv) f₁ f₂ [])
      tpp catp lc) sb) tp .lvalue lp) c i) t .lvalue lf) = true)
    (hslot : SlotAt m₀ bs (off + mb.offset) n al)
    (hS : OpenSpec L E I W u d b Pre Post) (hstk : Internal stk) (hk : CallOK L A u sym d b fty bg es vs m₀)
    (hIK : IKeep I K) (hK : ∀ b, K b → b < m₀.next) (hkx : ¬ K bs)
    (hpre : Pre log vs m₀) (hint : ∀ w log' M, Post log vs m₀ w log' M → ∃ z : Int, w = .int z)
    (hfs : FnG ⟨L, A⟩ m₀ bg g (.src g)) (hv : argVals ⟨L, A⟩ m₀ es.toList = some vs)
    -- the callee leaves `p` and the structure alone
    (hfr : ∀ w log' M, Post log vs m₀ w log' M → M.blocks bp = m₀.blocks bp ∧ M.blocks bs = m₀.blocks bs)
    (hI : I (.stmt (.expr (asgGE (.mk (.member (.mk (.deref (.mk (.conv .lvalue (.mk (.var r) tv .lvalue lv) f₁ f₂ [])
      tpp catp lc) sb) tp .lvalue lp) c i) t .lvalue lf) g es fty gen tyg catg lg ty cat loc)) k A stk m₀, log))
    (h : ∀ (z : Int) log' M, Post log vs m₀ (.int z) log' M → MemOK M →
      I (.stmt .null k A stk (setMem M bs (off + mb.offset) (asgBytes n z)), log') →
      Reach (openLTS L E) I W Q (.stmt .null k A stk (setMem M bs (off + mb.offset) (asgBytes n z)), log')) :
    Reach (openLTS L E) I W Q
      (.stmt (.expr (asgGE (.mk (.member (.mk (.deref (.mk (.conv .lvalue (.mk (.var r) tv .lvalue lv) f₁ f₂ [])
        tpp catp lc) sb) tp .lvalue lp) c i) t .lvalue lf) g es fty gen tyg catg lg ty cat loc)) k A stk m₀, log) := by
  have hloc : locVal ⟨L, A⟩ m₀ (.mk (.member (.mk (.deref (.mk (.conv .lvalue (.mk (.var r) tv .lvalue lv) f₁ f₂ [])
      tpp catp lc) sb) tp .lvalue lp) c i) t .lvalue lf) = some (.blk bs (off + mb.offset) .whole) := by
    c_val
  have hlv : AsgPlace ⟨L, A⟩ m₀ (.mk (.member (.mk (.deref (.mk (.conv .lvalue (.mk (.var r) tv .lvalue lv) f₁ f₂ [])
      tpp catp lc) sb) tp .lvalue lp) c i) t .lvalue lf) bs (off + mb.offset) n sg al :=
    ⟨hloc, hit, hvol, hacc, hslot⟩
  have hag : ∀ w log' M, Post log vs m₀ w log' M →
      AllSub (ValsAgree ⟨L, A⟩ M m₀) (.mk (.member (.mk (.deref (.mk (.conv .lvalue (.mk (.var r) tv .lvalue lv) f₁ f₂ [])
        tpp catp lc) sb) tp .lvalue lp) c i) t .lvalue lf) := by
    intro w log' M hpo
    obtain ⟨hbpe, hbse⟩ := hfr w log' M hpo
    have hpa := va_rdVar (ty := tpp) (cat := catp) (l' := lc) (f₁ := f₁) (f₂ := f₂) (t := tv) (l := lv) hbp hbpe
    have hda := va_deref (sb := sb) (t := tp) (l := lp) hpa
    exact allSub_member (va_member (b := bs) (off := off) hda (by simp [locVal, hp]) hbse)
      (allSub_deref hda (allSub_conv hpa (allSub_var va_var)))
  exact reach_asgCallGLStmt hS hstk hk hIK hK hkx hI hpre hint hfs hv hlv
    (fun w log' M hpo => hlv.of_blocks (hag w log' M hpo _ .refl).2.2 (hfr w log' M hpo).2)
    hag h

/-- **`p->f = g(…);` over the frame** (`reach_vcg_asgCallGLStmt`): the
callee's postcondition is `KeepsOn` with a footprint `fp` missing `p`'s
block and the structure's, so `hlvR` and `hagR` follow from the footprint
(`KeepsOn.old`) rather than from a separate unchanged-blocks clause; the
structure's block is unshared, below the entry memory's `next`. -/
example {L : Linked} {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop} {log : List Event}
    {u : Nat} {sym : String} {d : FunctionDecl} {b : FunctionBody} {fty : FunType} {bg : BlockId}
    {es : Array Ast.Expr} {vs : List Val} {g : Ast.Expr} {gen : Bool} {tyg ty : QualType} {catg cat : ValueCat}
    {lg loc : SrcPos} {k : Cont} {stk : List Frame} {m₀ M : Mem} {A : Act} {S : List Scope}
    (hF : FrB true L m₀ A S M)
    {r : VarRef} {tv tpp tp t : QualType} {lv lc lp lf : SrcPos} {f₁ f₂ : Bool} {catp : ValueCat} {sb : Bool}
    {bp bs : BlockId} {off : Nat}
    {c : CompositeId} {i : Nat} {mb : Member} {sz n : Nat} {sg : Bool} {al : Nat}
    {Pre : List Event → List Val → Mem → Prop} {R : List Event → List Val → Mem → Val → List Event → Mem → Prop}
    {fp : List BlockId} (hnp : bp ∉ fp) (hns : bs ∉ fp) (hbpn : bp < M.next) (hbsn : bs < m₀.next)
    (hsh : ∀ blk, M.blocks bs = some blk → blk.shared = false)
    (hbp : refBlock ⟨L, A⟩ r = some bp)
    (hp : ptrVal ⟨L, A⟩ M (.mk (.conv .lvalue (.mk (.var r) tv .lvalue lv) f₁ f₂ []) tpp catp lc) =
      some (.blk bs off .whole))
    (hmb : memberOf (L.comps A.unit) c i = some mb) (hsz : compSize (L.comps A.unit) c = some sz)
    (hle : mb.offset ≤ sz) (hadd : (addPtr M (.blk bs off .whole) sz).isSome)
    (hit : intTy t = true) (hacc : accessOf L.target (L.enums A.unit) t = some (.int n sg, al))
    (hvol : volFree ⟨L, A⟩ (.mk (.member (.mk (.deref (.mk (.conv .lvalue (.mk (.var r) tv .lvalue lv) f₁ f₂ []) tpp catp lc) sb) tp .lvalue lp) c i) t .lvalue lf) = true)
    (hslot : SlotAt M bs (off + mb.offset) n al)
    (hS : OpenSpec L E I W u d b Pre fun log vs m w log' M' =>
      KeepsOn m M' fp [] ∧ (∃ z : Int, w = .int z) ∧ R log vs m w log' M')
    (hstk : Internal stk) (hk : CallOK L A u sym d b fty bg es vs M)
    (hIK : IKeep I K) (hK : ∀ b, K b → b < m₀.next) (hkx : ¬ K bs)
    (hpre : Pre log vs M) (hfs : FnG ⟨L, A⟩ M bg g (.src g)) (hv : argVals ⟨L, A⟩ M es.toList = some vs)
    (hI : I (.stmt (.expr (asgGE (.mk (.member (.mk (.deref (.mk (.conv .lvalue (.mk (.var r) tv .lvalue lv) f₁ f₂ []) tpp catp lc) sb) tp .lvalue lp) c i) t .lvalue lf) g es fty gen tyg catg lg ty cat loc)) k A stk M, log))
    (h : ∀ (z : Int) log' M', R log vs M (.int z) log' M' →
      FrB true L (setMem (overlay m₀ M' fp []) bs (off + mb.offset) (asgBytes n z)) A (forget S fp)
        (setMem M' bs (off + mb.offset) (asgBytes n z)) →
      I (.stmt .null k A stk (setMem M' bs (off + mb.offset) (asgBytes n z)), log') →
      Reach (openLTS L E) I W Q (.stmt .null k A stk (setMem M' bs (off + mb.offset) (asgBytes n z)), log')) :
    Reach (openLTS L E) I W Q (.stmt (.expr (asgGE (.mk (.member (.mk (.deref (.mk (.conv .lvalue (.mk (.var r) tv .lvalue lv) f₁ f₂ []) tpp catp lc) sb) tp .lvalue lp) c i) t .lvalue lf) g es fty gen tyg catg lg ty cat loc)) k A stk M, log) := by
  have hloc : locVal ⟨L, A⟩ M (.mk (.member (.mk (.deref (.mk (.conv .lvalue (.mk (.var r) tv .lvalue lv) f₁ f₂ []) tpp catp lc) sb) tp .lvalue lp) c i) t .lvalue lf) = some (.blk bs (off + mb.offset) .whole) := by
    c_val
  have hlv : AsgPlace ⟨L, A⟩ M (.mk (.member (.mk (.deref (.mk (.conv .lvalue (.mk (.var r) tv .lvalue lv) f₁ f₂ []) tpp catp lc) sb) tp .lvalue lp) c i) t .lvalue lf) bs (off + mb.offset) n sg al := ⟨hloc, hit, hvol, hacc, hslot⟩
  have hfr : ∀ w log' M', (KeepsOn M M' fp [] ∧ (∃ z : Int, w = .int z) ∧ R log vs M w log' M') →
      M'.blocks bp = M.blocks bp ∧ M'.blocks bs = M.blocks bs := fun _ _ _ hpo =>
    ⟨hpo.1.old bp hbpn hnp, hpo.1.old bs (Nat.lt_of_lt_of_le hbsn hF.base.chain.next_le) hns⟩
  have hag : ∀ w log' M', (KeepsOn M M' fp [] ∧ (∃ z : Int, w = .int z) ∧ R log vs M w log' M') →
      AllSub (ValsAgree ⟨L, A⟩ M' M) (.mk (.member (.mk (.deref (.mk (.conv .lvalue (.mk (.var r) tv .lvalue lv) f₁ f₂ []) tpp catp lc) sb) tp .lvalue lp) c i) t .lvalue lf) := by
    intro w log' M' hpo
    obtain ⟨hbpe, hbse⟩ := hfr w log' M' hpo
    have hpa := va_rdVar (ty := tpp) (cat := catp) (l' := lc) (f₁ := f₁) (f₂ := f₂) (t := tv) (l := lv) hbp hbpe
    have hda := va_deref (sb := sb) (t := tp) (l := lp) hpa
    exact allSub_member (va_member (b := bs) (off := off) hda (by simp [locVal, hp]) hbse)
      (allSub_deref hda (allSub_conv hpa (allSub_var va_var)))
  refine reach_vcg_asgCallGLStmt hF hS hstk hk hIK hK hbsn hsh hkx hI hpre (fun _ _ _ hpo => hpo.2.1) hfs hv hlv
    (fun w log' M' hpo => hlv.of_blocks (hag w log' M' hpo _ .refl).2.2 (hfr w log' M' hpo).2) hag fp
    (fun _ _ _ hpo => ⟨[], hpo.1⟩) fun z log' M' cs hpo hC hF' hI' => ?_
  have hcs : cs = [] := List.append_cancel_right (hC.cons.symm.trans hpo.1.cons)
  subst hcs
  exact h z log' M' hpo.2.2 hF' hI'

end VerifiedCC.Logic.VCG.Examples
