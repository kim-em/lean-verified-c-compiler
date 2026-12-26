/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.StepParts

/-!
# The instructions with other external definitions

No instruction other than a call reads the memory's `extCalls`: an
instruction's step from `m` is one from `m.withExt d`, with the memory
after it `withExt d` too (`InstrStep.ext`), and the truth value of a
value is the same (`truth_ext`). So the steps of the lowered code, from
the lowered memory, are steps from the C memory equal to it but for
`extCalls` (`MemEq`), which the node-level lemmas take (`codeStep_memEq`,
`codeStuck_memEq`).

Owner: lane A (`Lower.correct`).
-/

namespace VerifiedCC.C.Mem

open VerifiedCC.IR

variable (d : String → Option (Nat × List ExtCall))

theorem RevealPtr.ext {m m' : Mem} {p} (h : RevealPtr m p m') : RevealPtr (m.withExt d) p (m'.withExt d) := by
  cases h with
  | blk h1 => exact .blk (h1.ext d)
  | addr => exact .addr
  | amb h1 => exact .amb (h1.ext d)

theorem RevealFrags.ext {m m' : Mem} {bs} (h : RevealFrags m bs m') : RevealFrags (m.withExt d) bs (m'.withExt d) := by
  induction h with
  | nil => exact .nil
  | fragLive h1 h2 _ ih => exact .fragLive h1 (h2.ext d) ih
  | fragDead h1 h2 _ ih => exact .fragDead h1 (h2.ext d) ih
  | other h1 _ ih => exact .other h1 ih

theorem Decode.ext {m m' : Mem} {c bs v} (h : Decode m c bs m' v) : Decode (m.withExt d) c bs (m'.withExt d) v := by
  cases h with
  | ptrWhole h1 => exact .ptrWhole h1
  | ptrInts h1 h2 h3 h4 => exact .ptrInts h1 (h2.ext d) h3 (h4.ext d)
  | int h1 h2 => exact .int (h1.ext d) h2
  | bool h1 h2 h3 => exact .bool (h1.ext d) h2 h3
  | flt h1 h2 => exact .flt (h1.ext d) h2
  | cplx h1 h2 => exact .cplx (h1.ext d) h2
  | indet h1 h2 h3 h4 => exact .indet h1 h2 (h3.ext d) h4
  | ptrIndet h1 h2 h3 => exact .ptrIndet h1 (h2.ext d) h3
  | fnWhole h1 => exact .fnWhole h1
  | fnInts h1 h2 h3 h4 => exact .fnInts h1 (h2.ext d) h3 (h4.ext d)
  | fnIndet h1 h2 h3 => exact .fnIndet h1 (h2.ext d) h3

theorem setAt_withExt (m : Mem) (b off : Nat) (bs : List AByte) :
    (m.setAt b off bs).withExt d = (m.withExt d).setAt b off bs := by
  unfold Mem.setAt
  cases h : m.blocks b with
  | none => simp only [show (m.withExt d).blocks b = none from h]
  | some blk => simp only [show (m.withExt d).blocks b = some blk from h]; rfl

theorem setLive_withExt (m : Mem) (b off : Nat) (x : Bool) :
    (m.setLive b off x).withExt d = (m.withExt d).setLive b off x := rfl

theorem BFRead.ext {m m' : Mem} {bf b o v} (h : BFRead m bf b o m' v) : BFRead (m.withExt d) bf b o (m'.withExt d) v := by
  cases h with
  | mk h1 h2 => exact .mk h1 (h2.ext d)

theorem BFWrite.ext {m m' : Mem} {bf b o x} (h : BFWrite m bf b o x m') :
    BFWrite (m.withExt d) bf b o x (m'.withExt d) := by
  cases h with
  | mk h1 h2 h3 h4 =>
    rw [update_ext]
    exact BFWrite.mk (m := m.withExt d) h1 (h2.ext d) h3 h4

theorem _root_.VerifiedCC.C.VaPtrField.ext {m m' : Mem} {bs q} (h : VaPtrField m bs m' q) : VaPtrField (m.withExt d) bs (m'.withExt d) q := by
  cases h with
  | dec h1 => exact .dec (h1.ext d)
  | none h1 =>
    refine .none fun m'' q' h' => h1 (m''.withExt m.extCalls) q' ?_
    have := h'.ext m.extCalls
    simpa using this

theorem _root_.VerifiedCC.C.VaListGet.ext {m m' : Mem} {p b off gp ovf reg} (h : VaListGet m p b off m' gp ovf reg) :
    VaListGet (m.withExt d) p b off (m'.withExt d) gp ovf reg := by
  cases h with
  | mk h1 h2 h3 h4 h5 =>
    refine .mk (h1.ext d) h2 ?_ (h4.ext d) (h5.ext d)
    have := h3.ext d
    rwa [commit_ext] at this

theorem _root_.VerifiedCC.C.VaListGetFp.ext {m m' : Mem} {p b off fo ovf reg} (h : VaListGetFp m p b off m' fo ovf reg) :
    VaListGetFp (m.withExt d) p b off (m'.withExt d) fo ovf reg := by
  cases h with
  | mk h1 h2 h3 h4 h5 =>
    refine .mk (h1.ext d) h2 ?_ (h4.ext d) (h5.ext d)
    have := h3.ext d
    rwa [commit_ext] at this

theorem _root_.VerifiedCC.C.VaCursor.ext {m : Mem} {p bo oo} (h : VaCursor m p bo oo) : VaCursor (m.withExt d) p bo oo := by
  cases h with
  | blk h1 => exact .blk h1
  | ambLo h1 => exact .ambLo h1
  | ambHi h1 => exact .ambHi h1

theorem Load.ext {m m' : Mem} {c al p b off v} (h : Load m c al p b off m' v) :
    Load (m.withExt d) c al p b off (m'.withExt d) v := by
  cases h with
  | mk h1 h2 h3 =>
    refine .mk (h1.ext d) h2 ?_
    have := h3.ext d
    rwa [commit_ext] at this

theorem PickAt.ext {m m' : Mem} {b off xs} (h : PickAt m b off xs m') :
    PickAt (m.withExt d) b off xs (m'.withExt d) := by
  cases h with
  | mk hb ha hr hu => exact .mk hb ha hr hu

theorem LoadV.ext {m m' : Mem} {c al p b off v} (h : LoadV m c al p b off m' v) :
    LoadV (m.withExt d) c al p b off (m'.withExt d) v := by
  cases h with
  | other hc h hw => exact .other hc (h.ext d) hw
  | wide hw h₁ hx hp h => exact .wide hw (h₁.ext d) hx (hp.ext d) (h.ext d)
  | char h =>
    cases h with
    | load h hv => exact .char (.load (h.ext d) hv)
    | regLike h hb hr => exact .char (.regLike (h.ext d) hb hr)
    | undef h hb hu => exact .char (.undef (h.ext d) hb hu)
    | pick h hb hr hu => exact .char (.pick (h.ext d) hb hr hu)

theorem _root_.VerifiedCC.IR.LoadAt.ext {ch : LoadKind} {m m' : Mem} {c al p b off v} (h : IR.LoadAt ch m c al p b off m' v) :
    IR.LoadAt ch (m.withExt d) c al p b off (m'.withExt d) v := by
  cases ch
  · exact Load.ext d h
  · exact LoadV.ext d h
  · revert h
    cases c <;> intro h <;> first | exact LoadV.ext d h | exact Load.ext d h
  · exact LoadV.ext d h

theorem _root_.VerifiedCC.IR.LoadOk.ext {sl : SlotId → Option BlockId} {ch : LoadKind} {m : Mem} {b off n}
    (h : IR.LoadOk sl ch m b off n) : IR.LoadOk sl ch (m.withExt d) b off n := by
  cases ch <;> exact h

theorem PtrAdd.ext {m : Mem} {p k q} (h : PtrAdd m p k q) : PtrAdd (m.withExt d) p k q := by
  cases h with
  | blk h1 h2 h3 h4 h5 h6 => exact .blk h1 h2 h3 h4 h5 h6
  | ambZero h1 => exact .ambZero h1
  | ambUp h1 h2 h3 h4 => exact .ambUp h1 h2 h3 h4
  | ambDown h1 h2 h3 h4 => exact .ambDown h1 h2 h3 h4

theorem commitAdd_ext (m : Mem) (p k) : (m.commitAdd p k).withExt d = (m.withExt d).commitAdd p k := by
  unfold commitAdd; split
  · rfl
  · exact commit_ext d m p _

theorem PtrEq.ext {m : Mem} {p q r} (h : PtrEq m p q r) : PtrEq (m.withExt d) p q r := by
  cases h with
  | sameBlock h1 => exact .sameBlock h1
  | known h1 h2 h3 h4 h5 => exact .known h1 h2 h3 h4 h5
  | unknownNe h1 h2 h3 h4 h5 => exact .unknownNe h1 h2 h3 h4 h5
  | unknownMay h1 h2 h3 h4 h5 h6 => exact .unknownMay h1 h2 h3 h4 h5 h6

theorem observe_ext (m : Mem) (p q r) : (m.observe p q r).withExt d = (m.withExt d).observe p q r := rfl

theorem SameObj.ext {m m' : Mem} {p q bk o₁ o₂} (h : SameObj m p q m' bk o₁ o₂) :
    SameObj (m.withExt d) p q (m'.withExt d) bk o₁ o₂ := by
  cases h with
  | blk h1 => exact .blk h1
  | ambFirst h1 => rw [commit_ext]; exact .ambFirst h1
  | ambSecond h1 => rw [commit_ext]; exact .ambSecond h1
  | firstAmb h1 => rw [commit_ext]; exact .firstAmb h1
  | secondAmb h1 => rw [commit_ext]; exact .secondAmb h1
  | ambSame h1 => exact .ambSame h1
  | ambLink h1 h2 h3 h4 => exact .ambLink h1 h2 h3 h4
  | ambUpLow h1 h2 h3 h4 h5 => rw [commit_ext, commit_ext]; exact .ambUpLow h1 h2 h3 h4 h5
  | ambLowUp h1 h2 h3 h4 h5 => rw [commit_ext, commit_ext]; exact .ambLowUp h1 h2 h3 h4 h5

end VerifiedCC.C.Mem

namespace VerifiedCC.Proof.Lower

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.IR VerifiedCC.Compile VerifiedCC.Compile.Lower
open VerifiedCC.C.Mem

theorem truth_ext (m : C.Mem) (d) (v : C.Val) : C.truth (m.withExt d) v = C.truth m v := by
  cases v <;> rfl

/-- **An instruction's step with other external definitions.** -/
theorem _root_.VerifiedCC.IR.InstrStep.ext {G : Cfg.Ctx} {ρ ρ' : Cfg.Temps} {i : Instr} {m m' : C.Mem} (d)
    (h : InstrStep G ρ i m ρ' m') : InstrStep G ρ i (m.withExt d) ρ' (m'.withExt d) := by
  cases h with
  | set h1 => exact .set h1
  | load h1 h2 h3 => exact .load h1 (h2.ext d) (h3.ext d)
  | store h1 h2 h3 h4 => exact .store h1 h2 (h3.ext d) h4
  | init h1 h2 h3 h4 h5 => exact .init h1 h2 (h3.ext d) h4 h5
  | ptrAdd h1 h2 hw h3 =>
    rw [commitAdd_ext]
    exact .ptrAdd h1 h2 (fun sz h => ⟨(hw sz h).1, (hw sz h).2.1.imp fun _ h => h.ext d, (hw sz h).2.2⟩) (h3.ext d)
  | ptrEq h1 h2 h3 h4 => rw [observe_ext]; exact .ptrEq h1 h2 h3 (h4.ext d)
  | ptrRel h1 h2 h3 h4 => exact .ptrRel h1 h2 h3 (h4.ext d)
  | ptrDiff h1 h2 h3 h4 h5 h6 => exact .ptrDiff h1 h2 (h3.ext d) h4 h5 h6
  | ptrToInt h1 h2 h3 h4 =>
    refine .ptrToInt h1 h2 (h3.ext d) fun m'' a' h' => h4 (m''.withExt m.extCalls) a' ?_
    have := h'.ext m.extCalls
    simpa [norm_ext] using this
  | intToPtr h1 h2 => rw [bumpAmb_ext]; exact .intToPtr h1 (h2.ext d)
  | ptrTruth h1 h2 => exact .ptrTruth h1 (by rw [truth_ext]; exact h2)
  | copy h0 hp h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 =>
    rw [update_ext, commit_ext, commit_ext]
    exact .copy h0 hp h1 h2 (h3.ext d) (h4.ext d) h5 h6 h7 h8 h9 h10
  | copyZero h1 h2 h3 h4 =>
    exact .copyZero h1 h2 (h3.ext d fun _ _ => ZeroDst.ext_iff d) (h4.ext d fun _ _ => ZeroArg.ext_iff d)
  | farith h1 h2 h3 => exact .farith h1 h2 h3
  | fconv h1 h2 => exact .fconv h1 h2
  | ptrAddDyn h1 h2 h3 h4 => rw [commitAdd_ext]; exact .ptrAddDyn h1 h2 h3 (h4.ext d)
  | ptrDiffDyn h1 h2 h3 h4 h5 h6 h7 => exact .ptrDiffDyn h1 h2 h3 (h4.ext d) h5 h6 h7
  | aload h1 h2 h3 => exact .aload h1 (h2.ext d) h3
  | astore h1 h2 h3 h4 => exact .astore h1 h2 (h3.ext d) h4
  | armw h1 h2 h3 h4 h5 h6 => exact .armw h1 h2 (h3.ext d) h4 (h5.ext d) h6
  | afence => exact .afence
  | asfence => exact .asfence
  | vaStart h1 h2 h3 h4 h5 h6 =>
    rw [setLive_withExt, setAt_withExt, commit_ext]
    exact .vaStart h1 h2 (h3.ext d) h4 h5 h6
  | vaEnd h1 h2 h3 h4 h5 =>
    rw [setLive_withExt, commit_ext]
    refine .vaEnd h1 (h2.ext d) h3 h4 ?_
    rcases h5 with h5 | ⟨m₁, gp, ovf, reg, hg, hs⟩
    · exact .inl h5
    · exact .inr ⟨_, gp, ovf, reg, hg.ext d, hs⟩
  | vaCopy h1 h2 h3 h4 h5 h6 h7 h8 h9 =>
    rw [setLive_withExt, setAt_withExt, commit_ext, commit_ext]
    exact .vaCopy h1 h2 (h3.ext d) h4 (h5.ext d) h6 h7 h8 h9
  | vaArgReg h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 =>
    rw [setAt_withExt]
    have h5' := h5.ext d; rw [commitAdd_ext] at h5'
    exact .vaArgReg h0 h1 (h2.ext d) h3 (h4.ext d) h5' h6 h7 h8 h9
  | vaArgOvf h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 =>
    rw [setAt_withExt]
    have h5' := h5.ext d; rw [commit_ext] at h5'
    exact .vaArgOvf h0 h1 (h2.ext d) h3 (h4.ext d) h5' h6 h7 h8 h9 (h10.ext d)
  | vaArgSse h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 =>
    rw [setAt_withExt]
    have h5' := h5.ext d; rw [commitAdd_ext] at h5'
    exact .vaArgSse h0 h1 (h2.ext d) h3 (h4.ext d) h5' h6 h7 h8 h9
  | vaArgSseOvf h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 =>
    rw [setAt_withExt]
    have h5' := h5.ext d; rw [commit_ext] at h5'
    exact .vaArgSseOvf h0 h1 (h2.ext d) h3 (h4.ext d) h5' h6 h7 h8 h9 (h10.ext d)
  | bfload h0 h5 h1 h2 h3 h4 =>
    have h4' := h4.ext d; rw [commit_ext] at h4'
    exact .bfload h0 h5 h1 (h2.ext d) h3 h4'
  | bfstore h0 h1 h2 h3 h4 h5 h6 h7 h8 =>
    have h8' := h8.ext d; rw [commit_ext] at h8'
    exact .bfstore h0 h1 h2 h3 (h4.ext d) h5 h6 h7 h8'
  | bfinit h0 h1 h2 h3 h4 h5 h6 h7 =>
    have h7' := h7.ext d; rw [commit_ext] at h7'
    exact .bfinit h0 h1 h2 h3 (h4.ext d) h5 h6 h7'

/-- The lowered memory's instruction step, from the C memory equal to it
but for `extCalls`. -/
theorem _root_.VerifiedCC.IR.InstrStep.memEq {G : Cfg.Ctx} {ρ ρ' : Cfg.Temps} {i : Instr} {mC mL mL' : C.Mem} (hm : MemEq mC mL)
    (h : InstrStep G ρ i mL ρ' mL') : InstrStep G ρ i mC ρ' (mL'.withExt mC.extCalls) ∧ MemEq (mL'.withExt mC.extCalls) mL' := by
  refine ⟨?_, MemEq.of_withExt _ _ _⟩
  have := h.ext mC.extCalls
  rwa [← hm.eq_withExt] at this

theorem instrStuck_memEq {G : Cfg.Ctx} {ρ : Cfg.Temps} {i : Instr} {mC mL : C.Mem} (hm : MemEq mC mL)
    (h : ¬ ∃ ρ' m', InstrStep G ρ i mL ρ' m') : ¬ ∃ ρ' m', InstrStep G ρ i mC ρ' m' := by
  rintro ⟨ρ', m', hs⟩
  have := hs.ext mL.extCalls
  rw [hm] at this
  exact h ⟨_, _, this⟩

theorem truth_memEq_lc {mC mL : C.Mem} (hm : MemEq mC mL) (v : C.Val) : C.truth mL v = C.truth mC v := by
  rw [← hm, truth_ext]

end VerifiedCC.Proof.Lower
