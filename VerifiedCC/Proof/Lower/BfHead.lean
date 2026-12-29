/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.ExprOwn
import VerifiedCC.Proof.Lower.BfSim
import VerifiedCC.Proof.Lower.BfReadBack
import VerifiedCC.Proof.Lower.BfSafe

/-!
# One step of a bit-field access's own code: the load and the store

Bit-fields, PR BF-4b-iii-a (docs/design/BITFIELDS.md). The head of a
bit-field load (`OwnAt.bfload`), its designator's code run, has one own
statement, the lowered `bfload` (`HeadOKAt`, `head_bfload`). C catches up
on the designator's operand (`MLAt.catchUp`): the operand goes wrong
(`Wrongs`, carried through the access's context), or it reaches a settled
designator, and then:

* where the lowered `bfload` steps and C has a successful `C.Red`
  reduction, that reduction is `Red.bfLoad` (`red_bfLoad_inv`) with the object the `bfload` resolves
  (`CStep.resolve_det`), and C takes it with the `bfload`'s read
  (`Mem.BFRead` after `Mem.commit`, as the `bfload` reads): the same value
  and the same resulting memory (`step_bfload`);
* where C has no successful `C.Red` reduction at the settled access (a
  null or dead pointer, say), the access is undefined (`RedUB.bitField`,
  a `BFRedex` with no reduction), whether or not the `bfload` steps;
* where the `bfload` has no step, C goes wrong at the settled access:
  either it has no successful `C.Red` reduction there, since one would
  give a step of the `bfload` (`bfload_sim`), given that the units'
  structure tables agree (`hcs`) and that the bytes that hold the field
  at the pointer the operand evaluates to have no volatile bit
  (`NoVolHit`); or the access touches a volatile object (`C.BFTouch`),
  and C has it undefined (`RedUB.volBitField`). The premise is the
  disjunction (`hnv`, `BfLoadVolOK`, BF-4b-iii-a-2). The lowered access
  is checked by whole bytes (`NoVolHit`). C's (`C.BFTouch`) uses the
  lvalue's designation directly only where it names an object of the
  field's structure or union whose range holds the field's bytes, and
  otherwise falls back to `C.VolTouch` under the field's mask; `BfLoadVolOK` is a fact about the
  block the pointer resolves to at run time, which BF-5 discharges (a
  pointer from foreign code may resolve into a `volatile int` block,
  where only the second disjunct holds).

The head of a bit-field store (`OwnAt.bfassign`, PR BF-4b-iii-b) is
alike (`head_bfassign`): C catches up on the designator's operand, then on
the stored value; at the settled store a successful `C.Red` reduction is
`Red.bfAssign` (`red_bfAssign_inv`), which C takes with the `bfstore`'s
write, to the stored field's value `bfWrap bf z` with the read-back still
to run (`MRAt.valBfRead`): the lowered read-back `bfload` of the written
memory is determined (`bfreadback_det`) and steps (`bfreadback_sim`).
With no `C.Red` reduction, or no `bfstore` step, C goes wrong as for the
load. The indeterminate store (`Red.bfAssignIndet`) waits on ledger 236:
until then `head_bfassign` asks that the stored value is no indeterminate
one (`hni`), a temporary untrusted premise.

The typing and the invariant are at any `bf`; at `bf := false` the head
has neither: no typing, by `not_tr_bfKid`, and no invariant, since an
unfolded bit-field child is no `NodeOK` node (`not_nodeOK_bitField`) and
`GRAt.bfd` asks `bf = true`.

Owner: lane A (`Lower.correct`).
-/

namespace VerifiedCC.Proof.Lower

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.IR VerifiedCC.Compile VerifiedCC.Compile.Lower
open VerifiedCC.Proof.CStep VerifiedCC.Proof.Progress VerifiedCC.Frontend

/-- The layout a field's `C.BFAt` gives is the one `bfAcc` reads. -/
theorem bfAt_layout {T : Target} {es : Array EnumInfo} {cs : Array Composite} {c i : Nat} {bty : QualType}
    {xv fl : Bool} {bf sz w s} (hacc : bfAcc T es cs c i bty xv fl = some (bf, sz, w, s))
    {m : C.Mem} {q : C.Ptr} {bf' b o} (hat : C.BFAt cs m c i q bf' b o) : bf' = bf := by
  obtain ⟨-, -, ⟨mb, hm, hb⟩, -⟩ := bfAcc_spec hacc
  obtain ⟨mb', -, -, hm', hb', -⟩ := hat
  rw [hm] at hm'; cases hm'; rw [hb] at hb'; cases hb'; rfl

/-- A field read's value has the IR integer type `.int w s`: a read
integer fits by the caller's range fact (`h`), and an indeterminate read
(`.undef`) has every type. -/
theorem tyOK_bfVal {bf : BitFieldLayout} {w : Bits} {s : Bool} (h : ∀ ints, Sty.IntFits w s (C.bfValue bf ints))
    (o : Option (List (BitVec 8))) : TyOK (.int w s) (C.bfVal bf o) := by
  cases o with
  | some ints => exact TyOK.int (h ints)
  | none => simp [TyOK, C.bfVal]

section
variable {L : C.Linked} {a : C.Act} {X : ECtx} {G : Cfg.Ctx} {Y : Typed.Ctx} {ρ : Cfg.Temps} {m : C.Mem}

/-- **A successful `C.Red` reduction of a bit-field load whose designator
is settled** is `Red.bfLoad`'s: its object, layout and conflict check, and its read
(`Mem.BFRead` after `Mem.commit`). -/
theorem red_bfLoad_inv {e : Ast.Expr} {cf fe : Bool} {rp ty x c i bty q fp r' m'}
    (h : C.Red ⟨L, a⟩ (.op (.conv .lvalue e cf fe rp) ty [.op (.bitField x c i) bty [.loc q fp]]) m r' m') :
    ∃ bf b o v, C.BFAt (L.comps a.unit) m c i q bf b o ∧ ¬ C.BFClash fp bf b o ∧
      (m.commit q true).BFRead bf b o m' v := by
  cases h with
  | bfLoad _ hat hcl hrd => exact ⟨_, _, _, _, hat, hcl, hrd⟩
  | pendLift _ hi => simp at hi

/-- **The lowered `bfload` of a bit-field load** (`OwnAt.bfload`), the
designator's operand caught up (`hk`): the operand goes wrong, or C
reads the same value, held in the IR temporary, with the same resulting
memory (`Red.bfLoad`), or the settled access is undefined
(`RedUB.bitField`). -/
theorem step_bfload (hcs : L.comps a.unit = X.P.composites) {fl cf fe : Bool} {rp ty x c' i bty c₀ l₀ k n₁ p bo sz w s}
    {ρ' m'} (hbk : ∃ kb, bty.ty = .int kb)
    (hb : bfAcc X.T X.P.enums X.P.composites c' i bty x.ty.quals.volatile fl = some (bo, sz, w, s))
    (hk : CUL L a G ρ k m p) (hr : ReadsBelow n₁ p)
    (h : InstrStep G ρ (.bfload (⟨n₁⟩ : Temp (.int w s)) p bo sz) m ρ' m') :
    CUm L a G ρ' (.op (.conv .lvalue (.mk (.bitField x c' i) bty c₀ l₀) cf fe rp) ty [.op (.bitField x c' i) bty [k]])
      m m' (some ⟨.int w s, .temp ⟨n₁⟩⟩) := by
  obtain ⟨hbv, -⟩ := bfAcc_spec hb
  obtain ⟨kb, hkb⟩ := hbk
  have hK : IsCtx (fun z => C.RExpr.op (.conv .lvalue (.mk (.bitField x c' i) bty c₀ l₀) cf fe rp) ty
      [.op (.bitField x c' i) bty [z]]) := (isCtx_one _ _).comp (isCtx_one _ _)
  cases h with
  | @bfload _ _ _ _ _ _ _ q b o _ v _ hfit hp hres _ hrd =>
    have hag : AgreeBelow n₁ ρ (ρ.set ⟨.int w s, ⟨n₁⟩⟩ v) := agree_set (Nat.le_refl _) _
    rcases CUL.agree hk hr hag with ⟨q', fp, hs, hq⟩ | hw
    · rw [← eval_agree hag _ hr, hp] at hq; cases hq
      refine CUm.pre (hs.ctx hK) ?_
      by_cases hC : ∃ r' m'', C.Red ⟨L, a⟩ (.op (.conv .lvalue (.mk (.bitField x c' i) bty c₀ l₀) cf fe rp) ty
          [.op (.bitField x c' i) bty [.loc q fp]]) m r' m''
      · obtain ⟨r', m'', hr'⟩ := hC
        obtain ⟨bf', b', o', -, hat, hcl, -⟩ := red_bfLoad_inv hr'
        have hbf := bfAt_layout hb (hcs ▸ hat); subst hbf
        obtain ⟨mb, sz', kk, hm, hmb, hty, hsz, hres'⟩ := hat
        obtain ⟨-, -, -, hsz₀, -⟩ := bfAcc_spec hb
        rw [hcs, hsz₀] at hsz; cases hsz
        obtain ⟨rfl, rfl⟩ := resolve_det hres hres'
        refine CUm.red (.bfLoad hbv ⟨mb, sz, kk, hm, hmb, hty, hcs ▸ hsz₀, hres⟩ hcl hrd) ?_
        cases hrd with
        | mk _ _ => exact valR_set (tyOK_bfVal hfit _)
      · exact .inr (Wrongs.of_ub (.bitField .refl (.load hbv hkb) hC))
    · exact .inr (hw.ctx hK)

/-- **A successful `C.Red` reduction of a bit-field store whose operands
are settled, of an integer value**, is `Red.bfAssign`'s: its object,
layout, writability, range check, conflict checks and write. -/
theorem red_bfAssign_inv {l r : Ast.Expr} {ty x c i bty q f₁ z f₂ r' m'}
    (h : C.Red ⟨L, a⟩ (.op (.assign l r) ty [.op (.bitField x c i) bty [.loc q f₁], .val (.int z) f₂]) m r' m') :
    ∃ bf b o blk, C.BFAt (L.comps a.unit) m c i q bf b o ∧ m.blocks b = some blk ∧ blk.BFWritable bf o ∧
      (C.bfFromFloat r = true → C.bfWrap bf z = z) ∧ C.NoConflict [f₁, f₂] ∧
      (m.commit q true).BFWrite bf b o z m' ∧ ¬ C.BFClash (f₁ ++ f₂) bf b o ∧
      r' = .val (.int (C.bfWrap bf z)) (f₁ ++ f₂ ++ C.bfFoot bf true b o) := by
  cases h with
  | bfAssign _ hat hb hwr hfl hnc hw hcl => exact ⟨_, _, _, _, hat, hb, hwr, hfl, hnc, hw, hcl, rfl⟩
  | bfAssignIndet _ _ _ _ hi => simp [C.bfIndetVal] at hi
  | @pendLift _ _ _ j _ _ _ _ hi => rcases j with _ | _ | j <;> simp at hi

/-- The designator's bit-field type is an integer one, from the
invariant (`GRAt.bfd`'s `BfDOK`; at `bf := false` there is no
designator). -/
theorem gr_bfInt {bf : Bool} {nd ty x c i bty k ks}
    (hg : GRAt L a bf (.op nd ty (.op (.bitField x c i) bty [k] :: ks))) : ∃ kb, bty.ty = .int kb := by
  cases gr_kid' hg (List.Mem.head _) with
  | op hn => exact (not_nodeOK_bitField hn).elim
  | bfd _ hd => exact hd.2

/-- **The volatile condition of a bit-field access's stuck case**: at the
pointer the lowered operand `p` evaluates to, where C's designator
operand `k` settles to that pointer in the same memory (`RStar` to
`.loc q fp`; the access's own pointer, not any other block's), wherever C resolves the
field `i` of structure or union `c` with layout `bo` (each successful
`C.BFAt`), the bytes that hold the field have no volatile bit
(`NoVolHit`), or the access touches a volatile object (`C.BFTouch`), so
that C has it undefined (`RedUB.volBitField`). The second disjunct is
exactly `RedUB.volBitField`'s side condition beyond the redex itself
(with the `C.BFAt`, the block and `C.BFTouch`). -/
def BfLoadVolOK (L : C.Linked) (a : C.Act) (G : Cfg.Ctx) (ρ : Cfg.Temps) (m : C.Mem) (x : Ast.Expr) (c i : Nat)
    (k : C.RExpr) (p : Expr .ptr) (bo : BitFieldLayout) : Prop :=
  ∀ q fp b o, RStar L a k m (.loc q fp) m → p.eval G ρ = some (.ptr q) → C.BFAt (L.comps a.unit) m c i q bo b o →
    NoVolHit m b (o + C.bfCoverOff bo) (C.bfCoverLen bo) ∨ ∃ blk, m.blocks b = some blk ∧ C.BFTouch ⟨L, a⟩ x c i blk bo o

/-- The volatile condition of a bit-field access at a state
(`BfVolCond`, at every pointer its operand `k` settles to) gives that of
its lowered access, at any lowered pointer and layout. -/
theorem BfVolCond.loadVolOK {L : C.Linked} {a : C.Act} {m : C.Mem} {x : Ast.Expr} {c i : Nat} {k : C.RExpr}
    (h : BfVolCond L a m x c i k) (G : Cfg.Ctx) (ρ : Cfg.Temps) (p : Expr .ptr) (bo : BitFieldLayout) :
    BfLoadVolOK L a G ρ m x c i k p bo :=
  fun q fp b o hs _ hat => h q fp bo b o hs hat

/-- `BfLoadVolOK` along the operand's own steps in the same memory. -/
theorem BfLoadVolOK.settle {L : C.Linked} {a : C.Act} {G : Cfg.Ctx} {ρ : Cfg.Temps} {m : C.Mem} {x : Ast.Expr}
    {c i : Nat} {k k' : C.RExpr} {p : Expr .ptr} {bo : BitFieldLayout} (h : BfLoadVolOK L a G ρ m x c i k p bo)
    (hs : RStar L a k m k' m) : BfLoadVolOK L a G ρ m x c i k' p bo :=
  fun q fp b o hs' => h q fp b o (hs.trans hs')

/-- **The head of a bit-field load** (`OwnAt.bfload`): its one own
statement, the lowered `bfload`, at any `bf`. A step is C's
`Red.bfLoad`, or C goes wrong (`step_bfload`). With no step, C goes
wrong: in the operand, or at the settled access. Where the settled
access has no successful `C.Red` reduction (a short block or a
`BFClash`, say), it is undefined (`RedUB.bitField`). Where it has one,
`hnv` (`BfLoadVolOK`) is consulted: the bytes that hold the field have
no volatile bit, so that the `bfload` would step (`bfload_sim`, given
that the units' structure tables agree, `hcs`), a contradiction; or the
access touches a volatile object, and is undefined
(`RedUB.volBitField`). -/
theorem head_bfload (hA : AtomR X G L a) (hE : X.P.enums = Y.P.enums) (hcs : L.comps a.unit = X.P.composites)
    {bf fl vo am mem cf fe : Bool} {rp ty x c' i bty c₀ l₀ k n p n₁ bo sz w s}
    (hg : GRAt L a bf (.op (.conv .lvalue (.mk (.bitField x c' i) bty c₀ l₀) cf fe rp) ty [.op (.bitField x c' i) bty [k]]))
    (ht : TRAt Y ⟨fl, vo, false, am, mem⟩ (.op (.conv .lvalue (.mk (.bitField x c' i) bty c₀ l₀) cf fe rp) ty
      [.op (.bitField x c' i) bty [k]]) bf)
    (hl : MLAt X G ρ m fl k n [] p n₁)
    (hb : bfAcc X.T X.P.enums X.P.composites c' i bty x.ty.quals.volatile fl = some (bo, sz, w, s))
    (hnv : BfLoadVolOK L a G ρ m x c' i k p bo) :
    HeadOKAt L a X G ρ m fl (.op (.conv .lvalue (.mk (.bitField x c' i) bty c₀ l₀) cf fe rp) ty [.op (.bitField x c' i) bty [k]])
      n (.instr (.bfload (⟨n₁⟩ : Temp (.int w s)) p bo sz)) [] (some ⟨.int w s, .temp ⟨n₁⟩⟩) (n₁ + 1) := by
  have hgd := gr_kid' hg (List.Mem.head _)
  have htd := tr_kid ht (List.Mem.head _)
  have hcu := MLAt.catchUp (m := m) hA hE hl rfl (gr_kid' hgd (List.Mem.head _)) (tr_kid htd (List.Mem.head _))
  have hbd := MLAt.bounds hl
  have hbk := gr_bfInt hg
  have hK : IsCtx (fun z => C.RExpr.op (.conv .lvalue (.mk (.bitField x c' i) bty c₀ l₀) cf fe rp) ty
      [.op (.bitField x c' i) bty [z]]) := (isCtx_one _ _).comp (isCtx_one _ _)
  refine HeadOKAt.instr rfl (fun ρ' m' hi => step_bfload hcs hbk hb hcu hbd.2.2 hi) (rb_temp (by omega)) (by omega) ?_
  intro hno
  obtain ⟨hbv, -⟩ := bfAcc_spec hb
  obtain ⟨kb, hkb⟩ := hbk
  rcases hcu with ⟨q, fp, hs, hq⟩ | hw
  · refine Wrongs.pre (hs.ctx hK) ?_
    by_cases hC : ∃ r' m'', C.Red ⟨L, a⟩ (.op (.conv .lvalue (.mk (.bitField x c' i) bty c₀ l₀) cf fe rp) ty
        [.op (.bitField x c' i) bty [.loc q fp]]) m r' m''
    · obtain ⟨r', m'', hr'⟩ := hC
      obtain ⟨bf', b', o', v, hat, -, hrd⟩ := red_bfLoad_inv hr'
      have hbf := bfAt_layout hb (hcs ▸ hat); subst hbf
      rcases hnv _ _ _ _ hs hq hat with hnv' | ⟨blk, hblk, htch⟩
      · exact (hno ⟨_, _, bfload_sim hb (hcs ▸ hat) hnv' hrd hq _⟩).elim
      · exact Wrongs.of_ub (.volBitField rfl hbv hat hblk htch (.load hbv hkb))
    · exact Wrongs.of_ub (.bitField .refl (.load hbv hkb) hC)
  · exact hw.ctx hK


/-- **The head of a bit-field store** (`OwnAt.bfassign`): its first own
statement, the lowered `bfstore`, at any `bf`, with the read-back
`bfload` after it. The operands caught up (the designator's, then the
right operand's), a step of the `bfstore` is C's `Red.bfAssign` with the
`bfstore`'s write, to the stored value `bfWrap bf z`, whose read-back is
still to run (`MRAt.valBfRead`, the read-back determined,
`bfreadback_det`); or C goes wrong, in an operand, or at the settled
store, undefined where it has no successful `C.Red` reduction
(`RedUB.bitField`: a value out of the field's range from a floating
conversion, say). With no step, C goes wrong: in an operand; at the
settled store with no successful `C.Red` reduction (`RedUB.bitField`);
or, where it has one, `hnv` (`BfLoadVolOK`) gives a step of the
`bfstore` (`bfstore_sim`), a contradiction, or the access touches a
volatile object (`RedUB.volBitField`).

`hni` (**ledger 236**, temporary): a value C settles the right operand
to is no indeterminate one (`C.bfIndetVal`; `BfIndetAt`). The indeterminate store
(`Red.bfAssignIndet`, whose result is `.undef` where the read-back is an
integer) waits on ledger 236's answer; `hni` is discharged at the
expression step from the state's `BfIndetAt` (`exprCode_step`), whose
program-level premise `BfIndetSafe` stays temporary, and goes when that
case is proved here. -/
theorem head_bfassign (hA : AtomR X G L a) (hE : X.P.enums = Y.P.enums) (hcs : L.comps a.unit = X.P.composites)
    {bf fl vo am mem : Bool} {rv ty x c' i bty c₀ l₀ kl kr n p n₁ n₂ bo sz w s} {v : Expr (.int w s)}
    (hg : GRAt L a bf (.op (.assign (.mk (.bitField x c' i) bty c₀ l₀) rv) ty [.op (.bitField x c' i) bty [kl], kr]))
    (ht : TRAt Y ⟨fl, vo, false, am, mem⟩ (.op (.assign (.mk (.bitField x c' i) bty c₀ l₀) rv) ty
      [.op (.bitField x c' i) bty [kl], kr]) bf)
    (hl : MLAt X G ρ m fl kl n [] p n₁)
    (hb : bfAcc X.T X.P.enums X.P.composites c' i bty x.ty.quals.volatile fl = some (bo, sz, w, s))
    (hr : MRAt X G ρ m fl kr n₁ [] (some ⟨.int w s, v⟩) n₂)
    (hnv : BfLoadVolOK L a G ρ m x c' i kl p bo)
    (hni : ∀ u f, RStar L a kr m (.val u f) m → C.bfIndetVal u = false) :
    HeadOKAt L a X G ρ m fl (.op (.assign (.mk (.bitField x c' i) bty c₀ l₀) rv) ty [.op (.bitField x c' i) bty [kl], kr])
      n (.instr (.bfstore p v bo sz false)) [.instr (.bfload (⟨n₂⟩ : Temp (.int w s)) p bo sz)]
      (some ⟨.int w s, .temp ⟨n₂⟩⟩) (n₂ + 1) := by
  have hgd := gr_kid' hg (List.Mem.head _)
  have htd := tr_kid ht (List.Mem.head _)
  have hcl := MLAt.catchUp (m := m) hA hE hl rfl (gr_kid' hgd (List.Mem.head _)) (tr_kid htd (List.Mem.head _))
  have hcr := MRAt.catchUp (m := m) hA hE hr rfl (gr_kid' hg (by simp)) (tr_kid ht (by simp))
  have bl := MLAt.bounds hl
  have br := MRAt.bounds hr
  obtain ⟨hbv, -⟩ := bfAcc_spec hb
  obtain ⟨kb, hkb⟩ := gr_bfInt hg
  have hKl : IsCtx (fun z => C.RExpr.op (.assign (.mk (.bitField x c' i) bty c₀ l₀) rv) ty
      [.op (.bitField x c' i) bty [z], kr]) := (isCtx_two_left _ _ _).comp (isCtx_one _ _)
  -- The operands caught up: the designator to `.loc q f₁`, the right
  -- operand to `.val u f₂`; or C goes wrong in one.
  have key : ∀ (P : Prop), (Wrongs L a (.op (.assign (.mk (.bitField x c' i) bty c₀ l₀) rv) ty
        [.op (.bitField x c' i) bty [kl], kr]) m → P) →
      (∀ q f₁ u f₂, RStar L a kl m (.loc q f₁) m → p.eval G ρ = some (.ptr q) → v.eval G ρ = some u →
        RStar L a kr m (.val u f₂) m →
        RStar L a (.op (.assign (.mk (.bitField x c' i) bty c₀ l₀) rv) ty [.op (.bitField x c' i) bty [kl], kr]) m
          (.op (.assign (.mk (.bitField x c' i) bty c₀ l₀) rv) ty [.op (.bitField x c' i) bty [.loc q f₁], .val u f₂]) m →
        P) → P := by
    intro P hw hk
    rcases hcl with ⟨q, f₁, hs₁, hq⟩ | hw₁
    · have hKr : IsCtx (fun z => C.RExpr.op (.assign (.mk (.bitField x c' i) bty c₀ l₀) rv) ty
          [.op (.bitField x c' i) bty [.loc q f₁], z]) := isCtx_two_right _ _ _
      rcases hcr with ⟨u, f₂, hs₂, hu⟩ | hw₂
      · exact hk q f₁ u f₂ hs₁ hq hu.1 hs₂ ((hs₁.ctx hKl).trans (hs₂.ctx hKr))
      · exact hw (Wrongs.pre (hs₁.ctx hKl) (hw₂.ctx hKr))
    · exact hw (hw₁.ctx hKl)
  refine ⟨fun ρ' m' s' hs => ?_, fun hst => ?_⟩
  · cases hs with
    | instr hi =>
      cases hi with
      | @bfstore _ _ _ _ _ _ _ q b o blk u z _ _ hp hv hsv hres hblk hwr hnvh hw =>
        refine key _ .inl fun q' f₁ u' f₂ _ hq hu hkr hpre => ?_
        rw [hp] at hq; cases hq
        rw [hv] at hu; cases hu
        have hz : u = .int z := by
          rcases hsv with h | ⟨h, -⟩
          · exact h
          · rw [hni _ _ hkr] at h; cases h
        subst hz
        by_cases hC : ∃ r' mr, C.Red ⟨L, a⟩ (.op (.assign (.mk (.bitField x c' i) bty c₀ l₀) rv) ty
            [.op (.bitField x c' i) bty [.loc q f₁], .val (.int z) f₂]) m r' mr
        · obtain ⟨r', mr, hr'⟩ := hC
          obtain ⟨bf', b', o', blk', hat, -, -, hfl, hnc, -, hcl', -⟩ := red_bfAssign_inv hr'
          have hbf := bfAt_layout hb (hcs ▸ hat); subst hbf
          obtain ⟨mb, sz', kk, hm, hmb, hty, hsz, hres'⟩ := hat
          obtain ⟨-, -, -, hsz₀, -, h0, hwd, hsg, -⟩ := bfAcc_spec hb
          rw [hcs, hsz₀] at hsz; cases hsz
          obtain ⟨rfl, rfl⟩ := resolve_det hres' hres
          have hat₀ : C.BFAt (L.comps a.unit) m c' i q bf' b o := ⟨mb, sz, kk, hm, hmb, hty, hcs ▸ hsz₀, hres⟩
          have hred : C.Red ⟨L, a⟩ (.op (.assign (.mk (.bitField x c' i) bty c₀ l₀) rv) ty
              [.op (.bitField x c' i) bty [.loc q f₁], .val (.int z) f₂]) m
              (.val (.int (C.bfWrap bf' z)) (f₁ ++ f₂ ++ C.bfFoot bf' true b o)) m' :=
            .bfAssign hbv hat₀ hblk hwr hfl hnc hw hcl'
          have hat₁ : C.BFAt X.P.composites m c' i q bf' b o := hcs ▸ hat₀
          refine .inr ⟨_, (RStarB.red hred).pre hpre, ?_⟩
          simp only [flatS, List.nil_append]
          refine .valBfRead (fun ρ₂ m₂ h => by
              obtain ⟨rfl, rfl⟩ := bfreadback_det hb hat₁ hnvh hw hp _ h; exact ⟨rfl, eval_temp_set⟩)
            ⟨_, _, bfreadback_sim hb hat₁ hnvh hw hp _⟩ ?_ (by omega) (by omega) (by omega)
          have hl0 : (List.replicate (C.bfCoverLen bf') (0 : BitVec 8)).length = C.bfCoverLen bf' := by simp
          rw [← bfValue_bfMerge bf' _ z hl0]
          exact TyOK.int (bfValue_fits h0 hwd hsg _)
        · exact .inl (Wrongs.pre hpre (Wrongs.of_ub (.bitField .refl (.assign hbv hkb) hC)))
  · have hno : ¬ ∃ ρ' m', InstrStep G ρ (.bfstore p v bo sz false) m ρ' m' := hst.2.of_not_va rfl
    refine key _ id fun q f₁ u f₂ hs₁ hq hu hkr hpre => Wrongs.pre hpre ?_
    by_cases hC : ∃ r' mr, C.Red ⟨L, a⟩ (.op (.assign (.mk (.bitField x c' i) bty c₀ l₀) rv) ty
        [.op (.bitField x c' i) bty [.loc q f₁], .val u f₂]) m r' mr
    · obtain ⟨r', mr, hr'⟩ := hC
      cases hr' with
      | bfAssign _ hat hblk hwr _ _ hw _ =>
        have hbf := bfAt_layout hb (hcs ▸ hat); subst hbf
        rcases hnv _ _ _ _ hs₁ hq hat with hnv' | ⟨blk', hblk', htch⟩
        · exact (hno ⟨_, _, bfstore_sim hb (hcs ▸ hat) hblk hwr hnv' hw hq hu (.inl rfl)⟩).elim
        · exact Wrongs.of_ub (.volBitField rfl hbv hat hblk' htch (.assign hbv hkb))
      | bfAssignIndet _ _ _ _ hi => rw [hni _ _ hkr] at hi; cases hi
      | @pendLift _ _ _ j _ _ _ _ hi => rcases j with _ | _ | j <;> simp at hi
    · exact Wrongs.of_ub (.bitField .refl (.assign hbv hkb) hC)

end

end VerifiedCC.Proof.Lower
