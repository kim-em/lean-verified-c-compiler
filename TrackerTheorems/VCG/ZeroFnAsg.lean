/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.VCG.ZeroPtrAsg

/-!
# A null function pointer held as zero bytes, assigned (nauty.c:394-399)

`g = options->f;` for a static function pointer `g` and a member `f` of
function pointer type whose 8 bytes are integer zero bytes
(`usernodeproc = options->usernodeproc;` and its four neighbours,
nauty.c:394-397 and 399): all-zero bytes are the null pointer's
representation on the target (C17 6.2.6.1p4, 6.3.2.3p3), and the read gives
`.addr 0` (`load_zeroFn`) with the memory unchanged: the location is a
resolved `.blk`, so nothing is committed; the bytes are integer bytes, so no
fragment's block is revealed; and `NoZeroAddr` rules out a function
candidate at address 0. `g` takes the null pointer's fragments.

* `ZFn.rv`: the read, as an evaluation (`RV`) to `.ptr (.addr 0)`, the
  memory unchanged.
* `reach_vcg_asgZeroFn`: the statement, over a frame of either mode, the
  destination a variable every frame entry of whose block (if any) has
  layout `.obj` (`hobj`; its writable storage is `SlotAt`, a separate
  premise), with `AsgVar` at the chunk `.fnPtr`.
-/

namespace VerifiedCC.Logic.VCG

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast
  TrackerTheorems.Run

/-- **The read of zero bytes as a function pointer** is an evaluation to
`.addr 0`, in the memory it starts from: its one outcome. -/
theorem ZFn.rv {L : Linked} {a : Act} {K : BlockId → Prop} {m : Mem} {lv : Ast.Expr} {b off al : Nat} {cst fe : Bool}
    {rp : List ConvKind} {zty : QualType} {zcat : ValueCat} {zloc : SrcPos} (hz : ZFn ⟨L, a⟩ m lv b off al) :
    RV L a K m (fun r m' => m' = m ∧ ZL ⟨L, a⟩ m lv cst fe rp zty zcat zloc r) (zlW lv)
      (fun q mf => q = .addr 0 ∧ mf = m) where
  kept := by rintro r m' ⟨rfl, -⟩; exact Kept.refl _
  reads := by rintro r m' ⟨-, h⟩; exact h.reads
  not_pend := by rintro st r m' ⟨-, h⟩; exact h.not_pend
  inert := by rintro r m' ⟨rfl, h⟩ r₀ x r' hp; exact h.inert_at hz hp
  inertRet := by rintro r m' ⟨rfl, h⟩ r₀ x r' hp; exact h.inert_ret hz hp
  step := by
    rintro r m' r₀ x r' m'' ⟨rfl, h⟩ hp hr
    obtain ⟨rfl, h', hlt⟩ := h.plug_red hz hp hr
    exact ⟨⟨rfl, h'⟩, hlt⟩
  progress := by rintro r m' ⟨rfl, h⟩ hd; exact h.progress hz hd
  done := by
    rintro r m' ⟨rfl, h⟩ hd
    obtain ⟨fp, rfl, hf⟩ := h.done_val hd
    exact ⟨_, fp, rfl, hf, rfl, rfl⟩
  kept_f := by rintro _ _ ⟨-, rfl⟩; exact Kept.refl _

section
variable {L : Linked} {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop} {log : List Event}
  {heap : Bool} {m₀ : Mem} {A : Act} {S : List Scope} {M : Mem} {k : Cont} {stk : List Frame}

/-- **`g = lv;` for a function pointer variable `g` of a block every
frame entry of which (if any) has layout `.obj`** (`hobj`; a static,
`usernodeproc` at nauty.c:394; the writable storage is `SlotAt`), `lv` a function pointer lvalue whose bytes are zero bytes
(`options->usernodeproc`, NULL): the read gives `.addr 0` and leaves the
memory as it is, and `g` takes `.addr 0`. The continuation runs at exactly
`storePtrMem M ob 0 (.addr 0)`, only `ob` written (`HeapFrame`). -/
theorem reach_vcg_asgZeroFn (hIK : IKeep I K) (hF : FrB heap L m₀ A S M) {gr : VarRef} {gt : QualType}
    {gl : SrcPos} {ob gal : Nat} (hgr : refBlock ⟨L, A⟩ gr = some ob) (hgty : ptrTy gt = true)
    (hgvf : volFree ⟨L, A⟩ (.mk (.var gr) gt .lvalue gl) = true)
    (hgacc : accessOf L.target (L.enums A.unit) gt = some (.fnPtr, gal)) (hsl : SlotAt M ob 0 8 gal)
    (hobj : ∀ s ∈ flat S, s.b = ob → ∃ n al, s.lay = .obj n al) (hKob : ¬ K ob)
    {lv : Ast.Expr} {b off al : Nat} (hty : ptrTy lv.ty = true)
    (hacc : accessOf L.target (L.enums A.unit) lv.ty = some (.fnPtr, al)) (hvf : volFree ⟨L, A⟩ lv = true)
    (hgood : Good ⟨L, A⟩ M lv) {ps : PtrSub} (hloc : locVal ⟨L, A⟩ M lv = some (.blk b off ps))
    (hcell : ZeroCell M b off al) {cst fe : Bool} {rp : List ConvKind} {zty : QualType} {zcat : ValueCat}
    {zloc : SrcPos} {ty : QualType} {cat : ValueCat} {loc : SrcPos}
    (hI : I (.stmt (.expr (.mk (.assign (.mk (.var gr) gt .lvalue gl)
      (.mk (.conv .lvalue lv cst fe rp) zty zcat zloc)) ty cat loc)) k A stk M, log))
    (h : FrB heap L (VerifiedCC.Logic.setMem m₀ ob 0 (ptrFrags (.addr 0))) A S (storePtrMem M ob 0 (.addr 0)) →
      HeapFrame M (storePtrMem M ob 0 (.addr 0)) [ob] →
      ptrCellAt (storePtrMem M ob 0 (.addr 0)) ob 0 gal = some (.addr 0) →
      I (.stmt .null k A stk (storePtrMem M ob 0 (.addr 0)), log) →
      Reach (openLTS L E) I W Q (.stmt .null k A stk (storePtrMem M ob 0 (.addr 0)), log)) :
    Reach (openLTS L E) I W Q
      (.stmt (.expr (.mk (.assign (.mk (.var gr) gt .lvalue gl)
        (.mk (.conv .lvalue lv cst fe rp) zty zcat zloc)) ty cat loc)) k A stk M, log) := by
  have hz : ZFn ⟨L, A⟩ M lv b off al := ⟨hty, hacc, hvf, hgood, ⟨ps, hloc⟩, hcell, hF.base.ok.noZeroAddr⟩
  have hav : AsgVar ⟨L, A⟩ .fnPtr (.mk (.var gr) gt .lvalue gl) ob gal :=
    ⟨⟨gr, gt, gl, rfl, hgr⟩, hgty, hgvf, .inr rfl, hgacc⟩
  have hsh : ∀ b₀, PtrBlock (.addr 0) b₀ → ∃ blk₀, M.blocks b₀ = some blk₀ ∧ blk₀.shared = true ∧
      blk₀.addr.isSome = true := by
    rintro b₀ (⟨_, _, h⟩ | ⟨_, _, _, _, h, -⟩) <;> cases h
  exact reach_assignRStmt hIK hav (hz.rv (K := K) (cst := cst) (fe := fe) (rp := rp) (zty := zty) (zcat := zcat)
    (zloc := zloc)) ⟨rfl, .src⟩ (by rintro _ _ ⟨-, rfl⟩; exact hsl) hKob hI fun _ _ ⟨hq, hmf⟩ => by
    subst hq hmf
    exact h (hF.setMemAt (StoreOK.encode_ptr (hav.encode _) hsh) hobj 0 AmbJoin.addrFrags) (HeapFrame.setMem _ _ _ _)
      (ptrCellAt_storePtrMem hsl.readAt _)

end

end VerifiedCC.Logic.VCG
