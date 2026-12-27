/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.ExprOverflow
import VerifiedCC.Frontend.CopyFacts
import VerifiedCC.C.OpaqueFacts

/-!
# The `copy` of a structure assignment

`CopyHeadAt.agg` and `CopyHeadAt.aggOp`, at either flag (`copy_aggLocs`,
`copy_aggHead`, `copy_aggHeadOp`).
The operands' code has run: C catches up on the left designator and on
the right one, under its lvalue conversion. Then the lowered `copy` of
the structure's size is C's two steps: `Red.loadAgg`, which reads the
right object's bytes, and `Red.assignAgg`, which stores them into the
left one, taking the store that keeps every member byte and writes 0 at
each padding byte, as the `copy` does (`Compile.aggPad`; `PadStore`
allows it, `padStore_of`, since the offsets are the padding bytes,
`padB_iff`). The two make the same pointer checks
as the `copy` but for alignment, which only C checks, and the same
picks of ambiguous pointers (`commit_comm`, `resolve_commit`). An exact
overlap (`s = s`) is defined in both; an inexact one (`AggSrcOverlap`)
in neither. Accesses that conflict, a misaligned object, or a `copy`
with no step, make C go wrong (`AggStuck`).

Owner: lane A (`Lower.correct`).
-/

namespace VerifiedCC.Proof.Lower

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.IR VerifiedCC.Compile VerifiedCC.Compile.Lower
open VerifiedCC.Proof.CStep VerifiedCC.Proof.Progress VerifiedCC.Frontend

/-! ### Picks of ambiguous pointers -/

/-- Two picks of the second block commute. -/
theorem commit_comm (m : C.Mem) (p q : C.Ptr) :
    (m.commit p true).commit q true = (m.commit q true).commit p true := by
  cases p with
  | amb b₁ b₂ i =>
    cases q with
    | amb c₁ c₂ j =>
      simp only [C.Mem.commit, C.Mem.choiceOf]
      by_cases hij : m.ambRep j = m.ambRep i
      · by_cases hi : m.ambChoice (m.ambRep i) = none <;> simp [hi, hij]
      · have hji : m.ambRep i ≠ m.ambRep j := fun h => hij h.symm
        by_cases hi : m.ambChoice (m.ambRep i) = none <;> by_cases hj : m.ambChoice (m.ambRep j) = none <;>
          simp [hi, hj, hij, hji]
        funext k; by_cases h1 : k = m.ambRep i <;> by_cases h2 : k = m.ambRep j <;> simp_all
    | _ => rfl
  | _ => cases q <;> rfl

/-- `Aligned` reads no pick. -/
theorem aligned_commit {m : C.Mem} {p q : C.Ptr} {s : Bool} {al : Nat} :
    C.Mem.Aligned (m.commit p s) q al ↔ C.Mem.Aligned m q al := by
  unfold C.Mem.commit; split
  · split <;> exact Iff.rfl
  · exact Iff.rfl

/-- `Resolve` reads only the blocks and `Aligned`. -/
theorem resolve_congr {m m' : C.Mem} (hb : m'.blocks = m.blocks)
    (ha : ∀ q al, C.Mem.Aligned m' q al ↔ C.Mem.Aligned m q al) {p : C.Ptr} {n al : Nat} {b : C.BlockId} {off : Nat} :
    C.Mem.Resolve m' p n al b off ↔ C.Mem.Resolve m p n al b off := by
  constructor
  · intro h
    cases h with
    | blk h1 h2 h3 h4 h5 => exact .blk (by rw [← hb]; exact h1) h2 h3 h4 ((ha _ _).1 h5)
    | amb h1 h2 h3 h4 h5 => exact .amb (by rw [← hb]; exact h1) h2 h3 h4 ((ha _ _).1 h5)
  · intro h
    cases h with
    | blk h1 h2 h3 h4 h5 => exact .blk (by rw [hb]; exact h1) h2 h3 h4 ((ha _ _).2 h5)
    | amb h1 h2 h3 h4 h5 => exact .amb (by rw [hb]; exact h1) h2 h3 h4 ((ha _ _).2 h5)

/-- A pick of the second block leaves every other identifier's choice,
and sets none but to the second block. -/
theorem choiceOf_commit (m : C.Mem) (q : C.Ptr) (i : Nat) :
    (m.commit q true).choiceOf i = m.choiceOf i ∨ (m.choiceOf i = none ∧ (m.commit q true).choiceOf i = some true) := by
  cases q with
  | amb c₁ c₂ j =>
    simp only [C.Mem.commit, C.Mem.choiceOf]
    by_cases hj : m.ambChoice (m.ambRep j) = none
    · by_cases h : m.ambRep i = m.ambRep j
      · right; simp [hj, h]
      · left; simp [hj, h]
    · left; simp [hj]
  | _ => left; rfl

/-- **An access of more than 0 bytes resolves alike after a pick of the
second block**: a pointer whose choice the pick sets was either at the
second block already, or it named a dead block, or one past a block. -/
theorem resolve_commit {m : C.Mem} {q p : C.Ptr} {n al : Nat} {b : C.BlockId} {off : Nat} (hn : 0 < n) :
    C.Mem.Resolve (m.commit q true) ((m.commit q true).norm p) n al b off ↔ C.Mem.Resolve m (m.norm p) n al b off := by
  have hb := commit_blocks m q true
  have ha : ∀ q' al', C.Mem.Aligned (m.commit q true) q' al' ↔ C.Mem.Aligned m q' al' := fun _ _ => aligned_commit
  have hal : (m.commit q true).aliveB = m.aliveB := by funext x; simp only [C.Mem.aliveB, hb]
  have hsz : (m.commit q true).blockSize = m.blockSize := by funext x; simp only [C.Mem.blockSize, hb]
  cases p with
  | amb b₁ b₂ i s =>
    rcases choiceOf_commit m q i with h | ⟨h0, h1⟩
    · have : (m.commit q true).norm (.amb b₁ b₂ i s) = m.norm (.amb b₁ b₂ i s) := by
        simp only [C.Mem.norm, h, hal, hsz]
      rw [this]; exact resolve_congr hb ha
    · have : (m.commit q true).norm (.amb b₁ b₂ i s) = .blk b₂ 0 s := by simp only [C.Mem.norm, h1]
      rw [this, resolve_congr hb ha]
      simp only [C.Mem.norm, h0]
      by_cases h2 : m.aliveB b₂ = true
      · by_cases h3 : m.aliveB b₁ = true
        · simp only [h2, h3, ite_true]
          constructor
          · intro h; cases h with
            | blk g1 g2 g3 g4 g5 => exact .amb g1 g2 g3 (by omega) g5
          · intro h; cases h with
            | amb g1 g2 g3 g4 g5 => exact .blk g1 g2 g3 (by omega) g5
        · simp only [h2, h3, ite_true]; exact Iff.rfl
      · simp only [h2]
        constructor
        · intro h; cases h with
          | blk h1 h2' h3 h4 h5 => exact absurd (by simp [C.Mem.aliveB, h1, h2']) h2
        · intro h; cases h with
          | blk h1 h2' h3 h4 h5 => simp [C.Mem.blockSize, h1] at h4; omega
  | _ => exact resolve_congr hb ha

/-- An access aligned for `al` is aligned for 1. -/
theorem resolve_one {m : C.Mem} {p : C.Ptr} {n al : Nat} {b : C.BlockId} {off : Nat}
    (h : C.Mem.Resolve m p n al b off) : C.Mem.Resolve m p n 1 b off := by
  cases h with
  | blk h1 h2 h3 h4 _ => exact .blk h1 h2 h3 h4 fun _ _ => Nat.mod_one _
  | amb h1 h2 h3 h4 _ => exact .amb h1 h2 h3 h4 fun _ _ => Nat.mod_one _

/-! ### The overlap of the two objects -/

theorem aggTouches_length (w : Bool) (b : C.BlockId) (off n : Nat) : (C.aggTouches w b off n).length = n := by
  simp [C.aggTouches]

/-- **An inexact overlap** (`AggSrcOverlap`) of a value just read
(`Red.loadAgg`'s footprint) with the object it is stored into: the same
block, at another offset, the ranges meeting. -/
theorem aggSrcOverlap_read {f : C.Footprint} {m : C.Mem} {e : Ast.Expr} {bs : C.BlockId} {os : Nat} {bd : C.BlockId} {od n : Nat} (hn : 0 < n) :
    C.AggSrcOverlap (f ++ C.aggBitsAt m e false bs os n ++ C.aggTouchesAt m e false bs os n) bd od n ↔
      bs = bd ∧ os ≠ od ∧ os < od + n ∧ od < os + n := by
  have hl : (C.aggTouchesAt m e false bs os n).length = n := by simp [C.aggTouchesAt]
  have hd : (f ++ C.aggBitsAt m e false bs os n ++ C.aggTouchesAt m e false bs os n).drop
      ((f ++ C.aggBitsAt m e false bs os n ++ C.aggTouchesAt m e false bs os n).length - n) =
        C.aggTouchesAt m e false bs os n := by
    rw [List.length_append, hl, Nat.add_sub_cancel]; exact List.drop_left
  unfold C.AggSrcOverlap
  rw [hd, C.aggTouchesAt_base]
  constructor
  · rintro ⟨off', he, h1, h2, h3⟩
    have := congrArg (·[0]?) he
    simp [C.aggTouches, hn] at this
    obtain ⟨rfl, rfl⟩ := this
    exact ⟨rfl, h1, h2, h3⟩
  · rintro ⟨rfl, h1, h2, h3⟩
    exact ⟨os, rfl, h1, h2, h3⟩

/-- No inexact overlap is the `copy`'s condition on its two ranges. -/
theorem not_aggSrcOverlap_read {f : C.Footprint} {m : C.Mem} {e : Ast.Expr} {bs : C.BlockId} {os : Nat} {bd : C.BlockId} {od n : Nat} (hn : 0 < n) :
    ¬ C.AggSrcOverlap (f ++ C.aggBitsAt m e false bs os n ++ C.aggTouchesAt m e false bs os n) bd od n ↔
      (bd ≠ bs ∨ od + n ≤ os ∨ os + n ≤ od ∨ od = os) := by
  rw [aggSrcOverlap_read hn]
  by_cases hb : bs = bd
  · subst hb; simp only [true_and, ne_eq, not_true_eq_false, false_or]; omega
  · simp only [hb, false_and, not_false_eq_true, true_iff]; exact .inl (Ne.symm hb)

/-! ### The head -/

/-- A node of `NodeOK` that is not of `NodeInSlice`, a call,
`__builtin_trap()`, a volatile access (`VolOK`) or an atomic operation
(`AtomOK`) is a structure or union node (`AggOK`). -/
theorem aggOK_of_noSlice {T : Target} {es : Array LeanCFrontend.Ast.EnumInfo} {cs : Array Composite} {nd : ExprNode} {ty : QualType} (h : NodeOK T cs es nd ty)
    (hn : ¬ C.NodeInSlice T es nd ty) (hc : ∀ f args fty gen, nd ≠ .call f args fty gen)
    (ht : ∀ nm fe, nd ≠ .builtin .trap ⟨[]⟩ nm fe) (hv : ¬ VolOK T es nd ty)
    (hat : ¬ AtomOK T es nd := by simp [AtomOK]) : AggOK T cs es nd ty := by
  rcases h with h | ⟨f, args, fty, gen, rfl, -⟩ | ⟨nm, fe, rfl⟩ | h | h | h
  · exact absurd h hn
  · exact absurd rfl (hc f args fty gen)
  · exact absurd rfl (ht nm fe)
  · exact h
  · exact absurd h hv
  · exact absurd h hat

theorem accessOf_comp {T : Target} {es : Array LeanCFrontend.Ast.EnumInfo} {q : QualType} {k : Nat} (h : q.ty = .composite k) : C.accessOf T es q = none := by
  simp [C.accessOf, C.chunkOf, h]

section
variable {L : C.Linked} {a : C.Act} {X : ECtx} {G : Cfg.Ctx} {Y : Typed.Ctx} {ρ : Cfg.Temps} {m : C.Mem}

/-- **The `copy` of a structure assignment on its operands' locations**:
C reads the right object (`Red.loadAgg`), then stores its bytes into the
left one (`Red.assignAgg`), into the memory the `copy` makes; or C is
stuck at one of the two, and goes wrong (`AggStuck`). -/
theorem copy_aggLocs {lv e : Ast.Expr} {cf fe : Bool} {rp} {rty : QualType} {c' : ValueCat} {l' : SrcPos} {ty : QualType}
    {pa pb : Expr .ptr} {ql qe : C.Ptr} {f₁ f₃ : C.Footprint} {k sz : Nat}
    (hpa : pa.eval G ρ = some (.ptr ql)) (hpb : pb.eval G ρ = some (.ptr qe))
    (hk : lv.ty.ty = .composite k) (hek : e.ty.ty = .composite k)
    (hsz : C.objSize L.target (L.comps a.unit) (L.enums a.unit) (.composite k) = some sz) (hsz0 : 0 < sz)
    (hpad : ∀ o, o ∈ Compile.aggPad X.T X.P.composites X.P.enums k sz ↔ o < sz ∧ C.PadAt L.target (L.comps a.unit) (L.enums a.unit) lv.ty.ty o)
    (hagl : AggOK L.target (L.comps a.unit) (L.enums a.unit) (.assign lv (.mk (.conv .lvalue e cf fe rp) rty c' l')) ty)
    (hage : AggOK L.target (L.comps a.unit) (L.enums a.unit) (.conv .lvalue e cf fe rp) rty)
    (hva : VolAccAt L a (.op (.assign lv (.mk (.conv .lvalue e cf fe rp) rty c' l')) ty
      [.loc ql f₁, .op (.conv .lvalue e cf fe rp) rty [.loc qe f₃]]) m) :
    (∀ ρ' m', InstrStep G ρ (.copy pa pb sz (Compile.aggPad X.T X.P.composites X.P.enums k sz)) m ρ' m' →
      CUm L a G ρ' (.op (.assign lv (.mk (.conv .lvalue e cf fe rp) rty c' l')) ty
        [.loc ql f₁, .op (.conv .lvalue e cf fe rp) rty [.loc qe f₃]]) m m' none) ∧
      ((¬ ∃ ρ' m', InstrStep G ρ (.copy pa pb sz (Compile.aggPad X.T X.P.composites X.P.enums k sz)) m ρ' m') →
        Wrongs L a (.op (.assign lv (.mk (.conv .lvalue e cf fe rp) rty c' l')) ty
          [.loc ql f₁, .op (.conv .lvalue e cf fe rp) rty [.loc qe f₃]]) m) := by
  have hK := isCtx_two_right (.assign lv (.mk (.conv .lvalue e cf fe rp) rty c' l')) ty (.loc ql f₁)
  by_cases hL : ¬ ∃ r m₁, C.Red ⟨L, a⟩ (.op (.conv .lvalue e cf fe rp) rty [.loc qe f₃]) m r m₁
  · -- C is stuck at the read.
    have hw : Wrongs L a (.op (.assign lv (.mk (.conv .lvalue e cf fe rp) rty c' l')) ty
        [.loc ql f₁, .op (.conv .lvalue e cf fe rp) rty [.loc qe f₃]]) m :=
      ⟨_, _, m, hK, .refl, .inr ⟨_, _, _, rfl, by simp [C.RExpr.done], aggOK_in hage _, hL⟩⟩
    exact ⟨fun _ _ _ => .inr hw, fun _ => hw⟩
  rw [Classical.not_not] at hL
  obtain ⟨r, m₁, hr⟩ := hL
  cases hr with
  | @loadAgg _ _ _ _ _ _ _ _ _ _ bS oS _ _ _ hv hnv hc hn hal hla hcl => ?_
  | load _ hacc => simp [accessOf_comp hek] at hacc
  | loadNullptr _ ht => rw [hek] at ht; cases ht
  | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
  | defer hs => simp [C.storeLhs] at hs
  cases hla with
  | @mk blkS hres hblkS =>
  have hn' : C.objSize L.target (L.comps a.unit) (L.enums a.unit) e.ty.ty = some _ := hn
  rw [hek, hsz] at hn'; cases hn'
  have hr1 : C.Red ⟨L, a⟩ (.op (.conv .lvalue e cf fe rp) rty [.loc qe f₃]) m
      (.val (.agg (C.Mem.getBytes blkS oS sz)) (f₃ ++ C.aggBitsAt m e false bS oS sz ++ C.aggTouchesAt m e false bS oS sz))
      (m.commit qe true) := .loadAgg hv hnv hc hn hal (.mk hres hblkS) hcl
  have hs1 := RStar.single ((RStep.red hr1).ctx hK)
  by_cases hA : ¬ ∃ r m₂, C.Red ⟨L, a⟩ (.op (.assign lv (.mk (.conv .lvalue e cf fe rp) rty c' l')) ty
      [.loc ql f₁, .val (.agg (C.Mem.getBytes blkS oS sz)) (f₃ ++ C.aggBitsAt m e false bS oS sz ++ C.aggTouchesAt m e false bS oS sz)])
      (m.commit qe true) r m₂
  · -- C is stuck at the store.
    have hw : Wrongs L a (.op (.assign lv (.mk (.conv .lvalue e cf fe rp) rty c' l')) ty
        [.loc ql f₁, .op (.conv .lvalue e cf fe rp) rty [.loc qe f₃]]) m :=
      ⟨id, _, _, IsCtx.id, hs1, .inr ⟨_, _, _, rfl, by simp [C.RExpr.done], aggOK_in hagl _, hA⟩⟩
    exact ⟨fun _ _ _ => .inr hw, fun _ => hw⟩
  rw [Classical.not_not] at hA
  obtain ⟨r₂, m₂, hr₂⟩ := hA
  cases hr₂ with
  | @assignAgg _ _ _ _ _ bs' _ _ _ _ _ _ bD oD _ hvl hnvl hcl' hnl hall hnc hps hst hwc hov => ?_
  | assign _ hacc => simp [accessOf_comp hk] at hacc
  | assignNullptr _ ht => rw [hk] at ht; cases ht
  | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
  | defer hs hnc' => simp only [C.storeLhs, Option.some.injEq] at hs; subst hs; exact absurd hk (hnc' k)
  | compoundRead _ _ _ hd => simp [C.RExpr.done] at hd
  cases hst with
  | @mk blkD hres2 hblkD hwr hlen =>
  have hnl' : C.objSize L.target (L.comps a.unit) (L.enums a.unit) lv.ty.ty = some _ := hnl
  rw [hk, hsz] at hnl'; cases hnl'
  have hlo : C.LaidOut L.target (L.comps a.unit) (L.enums a.unit) lv.ty.ty := hagl.2.2.2.2
  -- The store C takes: the bytes read, each padding byte zeroed.
  have hbl : (C.Mem.getBytes blkS oS sz).length = sz := hps.2.1.symm.trans hlen
  have hps' : C.PadStore L.target (L.comps a.unit) (L.enums a.unit) lv.ty.ty (C.Mem.getBytes blkS oS sz)
      (zeroPad (Compile.aggPad X.T X.P.composites X.P.enums k sz) (C.Mem.getBytes blkS oS sz)) := by
    refine padStore_of hlo (zeroPad_length _ _) fun i hi => ?_
    rw [zeroPad_getElem?, List.getElem?_eq_getElem hi]
    by_cases hp : C.PadAt L.target (L.comps a.unit) (L.enums a.unit) lv.ty.ty i
    · exact .inr ⟨hp, by simp [(hpad i).2 ⟨by omega, hp⟩]⟩
    · exact .inl ⟨hp, by simp [show i ∉ Compile.aggPad X.T X.P.composites X.P.enums k sz from fun h => hp ((hpad i).1 h).2]⟩
  have hr2 := C.Red.assignAgg (r := .mk (.conv .lvalue e cf fe rp) rty c' l') (ty := ty) hvl hnvl hcl' hnl hall hnc hps'
    (.mk hres2 hblkD hwr (by rw [zeroPad_length, hbl])) hwc hov
  have hRd := (resolve_commit hsz0).1 hres2
  have hbD : m.blocks bD = some blkD := by rw [← commit_blocks m qe true]; exact hblkD
  have hdisj := (not_aggSrcOverlap_read hsz0).1 hov
  -- An undefined read or store: C goes wrong; otherwise neither access
  -- hits a volatile byte (`VolAccAt`).
  by_cases huS : C.RedUB ⟨L, a⟩ (.op (.conv .lvalue e cf fe rp) rty [.loc qe f₃]) m
  · have hw : Wrongs L a (.op (.assign lv (.mk (.conv .lvalue e cf fe rp) rty c' l')) ty
        [.loc ql f₁, .op (.conv .lvalue e cf fe rp) rty [.loc qe f₃]]) m := ⟨_, _, m, hK, .refl, .inl (.inr huS)⟩
    exact ⟨fun _ _ _ => .inr hw, fun _ => hw⟩
  by_cases huD : C.RedUB ⟨L, a⟩ (.op (.assign lv (.mk (.conv .lvalue e cf fe rp) rty c' l')) ty
      [.loc ql f₁, .val (.agg (C.Mem.getBytes blkS oS sz)) (f₃ ++ C.aggBitsAt m e false bS oS sz ++ C.aggTouchesAt m e false bS oS sz)])
      (m.commit qe true)
  · have hw : Wrongs L a (.op (.assign lv (.mk (.conv .lvalue e cf fe rp) rty c' l')) ty
        [.loc ql f₁, .op (.conv .lvalue e cf fe rp) rty [.loc qe f₃]]) m := ⟨id, _, _, IsCtx.id, hs1, .inl (.inr huD)⟩
    exact ⟨fun _ _ _ => .inr hw, fun _ => hw⟩
  have hvS := hva _ _ m hK .refl bS oS sz (.agg rfl hv hnv hek hn hal hres) huS
  have hvD := (hva id _ _ IsCtx.id hs1 bD oD sz (.agg rfl hvl hnvl hk hnl hall hres2) huD).of_blocks
    (commit_blocks m qe true).symm
  refine ⟨fun ρ' m' hi => ?_, fun hno => absurd ⟨ρ, _, .copy hsz0 (fun o ho => ((hpad o).1 ho).1) hpa hpb (resolve_one hRd) (resolve_one hres) hbD hwr hblkS hdisj
    hvD hvS⟩ hno⟩
  cases hi with
  | @copy _ _ _ _ _ bd od bs os blkd blks _ _ _ _ hd hs hRd' hRs' hbd _ hbs _ =>
    rw [hpa] at hd; cases hd
    rw [hpb] at hs; cases hs
    obtain ⟨rfl, rfl⟩ := resolve_det hRd hRd'
    obtain ⟨rfl, rfl⟩ := resolve_det hres hRs'
    rw [hbD] at hbd; cases hbd
    rw [hblkS] at hbs; cases hbs
    refine .inl ⟨_, _, ⟨_, _, hs1.trans (RStar.single (RStep.red hr2)), .inl ⟨rfl, ?_⟩⟩, .inr ⟨_, rfl⟩⟩
    rw [commit_comm]
  | copyZero => omega

/-- **The `copy` of a structure assignment, its operands' code run**
(`CopyHeadAt.aggOp`): C catches up on the two designators, then
`copy_aggLocs`. -/
theorem copy_aggSteps {bf : Bool} {am mem : Bool} (hE : X.P.enums = Y.P.enums) {fl : Bool} {vo : Bool} {lv e : Ast.Expr} {cf fe : Bool} {rp} {rty : QualType} {c' : ValueCat} {l' : SrcPos}
    {ty : QualType} {kl ke : C.RExpr} {n n₁ n₂ k sz : Nat} {pa pb : Expr .ptr}
    (henv : NodeEnv X G L a (.op (.assign lv (.mk (.conv .lvalue e cf fe rp) rty c' l')) ty [kl, .op (.conv .lvalue e cf fe rp) rty [ke]]) m)
    (hg : GRAt L a bf (.op (.assign lv (.mk (.conv .lvalue e cf fe rp) rty c' l')) ty [kl, .op (.conv .lvalue e cf fe rp) rty [ke]]))
    (ht : TRAt Y ⟨fl, vo, false, am, mem⟩ (.op (.assign lv (.mk (.conv .lvalue e cf fe rp) rty c' l')) ty [kl, .op (.conv .lvalue e cf fe rp) rty [ke]]) bf)
    (hk : lv.ty.ty = .composite k) (hl : MLAt X G ρ m fl kl n [] pa n₁) (he : MLAt X G ρ m fl ke n₁ [] pb n₂)
    (hz : AggCopy X k sz) :
    (∀ ρ' m', InstrStep G ρ (.copy pa pb sz (Compile.aggPad X.T X.P.composites X.P.enums k sz)) m ρ' m' →
      CUm L a G ρ' (.op (.assign lv (.mk (.conv .lvalue e cf fe rp) rty c' l')) ty
        [kl, .op (.conv .lvalue e cf fe rp) rty [ke]]) m m' none) ∧
      ((¬ ∃ ρ' m', InstrStep G ρ (.copy pa pb sz (Compile.aggPad X.T X.P.composites X.P.enums k sz)) m ρ' m') →
        Wrongs L a (.op (.assign lv (.mk (.conv .lvalue e cf fe rp) rty c' l')) ty
          [kl, .op (.conv .lvalue e cf fe rp) rty [ke]]) m) := by
  have hA := henv.atom
  have hgc : GRAt L a bf (.op (.conv .lvalue e cf fe rp) rty [ke]) := gr_kid hg (by simp)
  have htc : TRAt Y ⟨fl, vo, false, am, mem⟩ (.op (.conv .lvalue e cf fe rp) rty [ke]) bf := tr_kid ht (by simp)
  -- The structure: of the left operand's type, one the slice assigns.
  have hek : e.ty.ty = .composite k := by
    rcases tr_nodeFl ht (fun _ _ => rfl) (fun _ _ => rfl) with ⟨-, hf, -⟩ | h
    · obtain ⟨fk, hfk⟩ := Option.isSome_iff_exists.mp (by simpa [Typed.fltNode, Typed.isFlt, Typed.fltOf] using hf)
      rw [flt?_ty hfk] at hk; cases hk
    · obtain ⟨-, -, h⟩ := node'_assignAgg h hk
      obtain ⟨k', e', cf', fe', rp', rty', c'', lc, hr, hk', -, he', -⟩ := aggAssignOk_spec h
      simp only [Ast.Expr.mk.injEq, ExprNode.conv.injEq] at hr
      obtain ⟨⟨-, rfl, -⟩, -⟩ := hr
      rw [hk] at hk'; cases hk'; exact he'
  have hagl : AggOK L.target (L.comps a.unit) (L.enums a.unit) (.assign lv (.mk (.conv .lvalue e cf fe rp) rty c' l')) ty :=
    aggOK_of_noSlice (gr_op hg).1 (fun h => by simp [C.NodeInSlice, accessOf_comp hk] at h)
      (fun _ _ _ _ h => by cases h) (fun _ _ h => by cases h) (fun h => by simp [VolOK, accessOf_comp hk] at h)
  have hage : AggOK L.target (L.comps a.unit) (L.enums a.unit) (.conv .lvalue e cf fe rp) rty :=
    aggOK_of_noSlice (gr_op hgc).1 (fun h => by simp [C.NodeInSlice, accessOf_comp hek] at h)
      (fun _ _ _ _ h => by cases h) (fun _ _ h => by cases h) (fun h => by simp [VolOK, accessOf_comp hek] at h)
  have hok : Slice.copyOk (L.comps a.unit) (L.enums a.unit) k = true := by rw [henv.comps, henv.enums]; exact hz.1
  obtain ⟨n₀, -, hn₀, h0, -, -, -, hpad, -⟩ := copyOk_facts hok hk hagl.2.2.1
  have hsz : C.objSize L.target (L.comps a.unit) (L.enums a.unit) (.composite k) = some sz := by
    rw [henv.T, henv.comps, henv.enums, ← hA.T]; exact hz.2
  rw [hk, ← henv.T, hsz] at hn₀; cases hn₀
  rw [← henv.T] at hpad
  have hT : X.T = L.target := hA.T.trans henv.T.symm
  have hpad' : ∀ o, o ∈ Compile.aggPad X.T X.P.composites X.P.enums k sz ↔ o < sz ∧ C.PadAt L.target (L.comps a.unit) (L.enums a.unit) lv.ty.ty o := by
    intro o; rw [Compile.mem_aggPad, hT, ← henv.comps, ← henv.enums, ← hk, hpad o]
  have hcl := MLAt.catchUp (m := m) hA hE hl rfl (gr_kid hg (by simp)) (tr_kid ht (by simp))
  have hce := MLAt.catchUp (m := m) hA hE he rfl (gr_kid hgc (by simp)) (tr_kid htc (by simp))
  have hKl := isCtx_two_left (.assign lv (.mk (.conv .lvalue e cf fe rp) rty c' l')) ty (.op (.conv .lvalue e cf fe rp) rty [ke])
  rcases hcl with ⟨ql, f₁, hsl, hql⟩ | hwl
  · have hKe := (isCtx_two_right (.assign lv (.mk (.conv .lvalue e cf fe rp) rty c' l')) ty (.loc ql f₁)).comp
      (isCtx_one (.conv .lvalue e cf fe rp) rty)
    rcases hce with ⟨qe, f₃, hse, hqe⟩ | hwe
    · have hpre := (hsl.ctx hKl).trans (hse.ctx hKe)
      obtain ⟨h1, h2⟩ := copy_aggLocs (f₁ := f₁) (f₃ := f₃) hql hqe hk hek hsz h0 hpad' hagl hage (henv.volAcc.star hpre)
      exact ⟨fun ρ' m' hi => (h1 ρ' m' hi).pre hpre, fun hno => (h2 hno).pre hpre⟩
    · have hw := (hwe.ctx hKe).pre (hsl.ctx hKl)
      exact ⟨fun _ _ _ => .inr hw, fun _ => hw⟩
  · have hw := hwl.ctx hKl
    exact ⟨fun _ _ _ => .inr hw, fun _ => hw⟩

/-- **The own code of a structure assignment**: `CopyHeadAt.aggOp`, and
`CopyHeadAt.agg`, where C first unfolds the right operand's lvalue
conversion (`Red.unfold`). -/
theorem copy_aggHeadOp {bf : Bool} {am mem : Bool} (hE : X.P.enums = Y.P.enums) {fl : Bool} {vo : Bool} {lv e : Ast.Expr} {cf fe : Bool} {rp} {rty : QualType} {c' : ValueCat} {l' : SrcPos}
    {ty : QualType} {kl ke : C.RExpr} {n n₁ n₂ k sz : Nat} {pa pb : Expr .ptr}
    (henv : NodeEnv X G L a (.op (.assign lv (.mk (.conv .lvalue e cf fe rp) rty c' l')) ty [kl, .op (.conv .lvalue e cf fe rp) rty [ke]]) m)
    (hg : GRAt L a bf (.op (.assign lv (.mk (.conv .lvalue e cf fe rp) rty c' l')) ty [kl, .op (.conv .lvalue e cf fe rp) rty [ke]]))
    (ht : TRAt Y ⟨fl, vo, false, am, mem⟩ (.op (.assign lv (.mk (.conv .lvalue e cf fe rp) rty c' l')) ty [kl, .op (.conv .lvalue e cf fe rp) rty [ke]]) bf)
    (hk : lv.ty.ty = .composite k) (hl : MLAt X G ρ m fl kl n [] pa n₁) (he : MLAt X G ρ m fl ke n₁ [] pb n₂)
    (hz : AggCopy X k sz) :
    HeadOKAt L a X G ρ m fl (.op (.assign lv (.mk (.conv .lvalue e cf fe rp) rty c' l')) ty
      [kl, .op (.conv .lvalue e cf fe rp) rty [ke]]) n (.instr (.copy pa pb sz (Compile.aggPad X.T X.P.composites X.P.enums k sz))) [] none n₂ := by
  obtain ⟨h1, h2⟩ := copy_aggSteps hE henv hg ht hk hl he hz
  exact HeadOKAt.instr rfl h1 RB.none (by have := (MLAt.bounds hl).1; have := (MLAt.bounds he).1; omega) h2

theorem copy_aggHead {bf : Bool} {am mem : Bool} (hE : X.P.enums = Y.P.enums) {fl : Bool} {vo : Bool} {lv e : Ast.Expr} {cf fe : Bool} {rp} {rty : QualType} {c' : ValueCat} {l' : SrcPos}
    {ty : QualType} {kl : C.RExpr} {n n₁ n₂ k sz : Nat} {pa pb : Expr .ptr}
    (henv : NodeEnv X G L a (.op (.assign lv (.mk (.conv .lvalue e cf fe rp) rty c' l')) ty
      [kl, .src (.mk (.conv .lvalue e cf fe rp) rty c' l')]) m)
    (hg : GRAt L a bf (.op (.assign lv (.mk (.conv .lvalue e cf fe rp) rty c' l')) ty [kl, .src (.mk (.conv .lvalue e cf fe rp) rty c' l')]))
    (ht : TRAt Y ⟨fl, vo, false, am, mem⟩ (.op (.assign lv (.mk (.conv .lvalue e cf fe rp) rty c' l')) ty [kl, .src (.mk (.conv .lvalue e cf fe rp) rty c' l')]) bf)
    (hk : lv.ty.ty = .composite k) (hl : MLAt X G ρ m fl kl n [] pa n₁) (he : LowLAt X fl e n₁ [] pb n₂)
    (hz : AggCopy X k sz) :
    HeadOKAt L a X G ρ m fl (.op (.assign lv (.mk (.conv .lvalue e cf fe rp) rty c' l')) ty
      [kl, .src (.mk (.conv .lvalue e cf fe rp) rty c' l')]) n (.instr (.copy pa pb sz (Compile.aggPad X.T X.P.composites X.P.enums k sz))) [] none n₂ := by
  obtain ⟨hg', ht'⟩ := assignAgg_unfold hg ht
  have hpre : RStar L a (.op (.assign lv (.mk (.conv .lvalue e cf fe rp) rty c' l')) ty [kl, .src (.mk (.conv .lvalue e cf fe rp) rty c' l')]) m
      (.op (.assign lv (.mk (.conv .lvalue e cf fe rp) rty c' l')) ty [kl, .op (.conv .lvalue e cf fe rp) rty [.src e]]) m :=
    (RStar.single (RStep.red (C.Red.unfold (show C.kidsOf (.conv .lvalue e cf fe rp) = some [e] from rfl)))).ctx
      (isCtx_two_right (.assign lv (.mk (.conv .lvalue e cf fe rp) rty c' l')) ty kl)
  obtain ⟨h1, h2⟩ := copy_aggSteps hE (henv.star hpre) hg' ht' hk hl (.src he) hz
  exact HeadOKAt.instr rfl (fun ρ' m' hi => (h1 ρ' m' hi).pre hpre) RB.none
    (by have := (MLAt.bounds hl).1; have := (MLAt.bounds (MLAt.src (G := G) (ρ := ρ) (m := m) he)).1; omega)
    (fun hno => (h2 hno).pre hpre)

end

end VerifiedCC.Proof.Lower
