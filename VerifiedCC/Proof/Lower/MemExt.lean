/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.IR.Lc.Sem

/-!
# Memories equal but for the external definitions

The C semantics records, in `Mem.extDefs`, the definition of each
external function that a call has fixed (`C.ExtCallOK`, `Mem.bindExt`);
`Lc` neither checks nor records it (`Lc.CallStep.external`), so its
memories keep the startup `extDefs`. `Lower.correct` relates memories
equal but for `extDefs` (`MemEq`).

No operation of either semantics other than `bindExt` reads or writes
`extDefs`: each memory relation the environment's steps use holds of
the memories with any other `extDefs` (`withExt`), the same operations
giving the same results but for it (`EnvOps.ext`, `EnvBadOps.ext`,
`OfAbi.ext`, the conversions to ABI values, `ExposeClosure.ext`,
allocation, stores and initialisation).

Owner: lane A (`Lower.correct`).
-/

namespace VerifiedCC.C.Mem

open LeanCFrontend

/-- The memory `m` with the external definitions `d`. -/
def withExt (m : Mem) (d : String → Option (Nat × Ast.FunType × Bool)) : Mem := { m with extDefs := d }

@[simp] theorem withExt_blocks (m : Mem) (d) : (m.withExt d).blocks = m.blocks := rfl
@[simp] theorem withExt_extDefs (m : Mem) (d) : (m.withExt d).extDefs = d := rfl
@[simp] theorem withExt_withExt (m : Mem) (d d') : (m.withExt d).withExt d' = m.withExt d' := rfl
@[simp] theorem withExt_self (m : Mem) : m.withExt m.extDefs = m := rfl
@[simp] theorem withAddrs_withExt (m : Mem) (f d) : (m.withAddrs f).withExt d = (m.withExt d).withAddrs f := rfl
@[simp] theorem withAddrs_extDefs (m : Mem) (f) : (m.withAddrs f).extDefs = m.extDefs := rfl

/-- `mC` and `mL` are equal but for `extDefs`. -/
def MemEq (mC mL : Mem) : Prop := mC.withExt mL.extDefs = mL

theorem MemEq.refl (m : Mem) : MemEq m m := rfl

theorem MemEq.symm {mC mL : Mem} (h : MemEq mC mL) : MemEq mL mC := by
  unfold MemEq at *; rw [← h]; rfl

theorem MemEq.eq_withExt {mC mL : Mem} (h : MemEq mC mL) : mC = mL.withExt mC.extDefs := by
  have := h.symm; unfold MemEq at this; exact this.symm

theorem MemEq.of_withExt (m : Mem) (d d') : MemEq (m.withExt d) (m.withExt d') := rfl

theorem MemEq.blocks {mC mL : Mem} (h : MemEq mC mL) : mC.blocks = mL.blocks := by rw [← h]; rfl

theorem MemEq.shapeAddrs {mC mL : Mem} (h : MemEq mC mL) (f) : mC.ShapeAddrs f ↔ mL.ShapeAddrs f := by
  rw [← h]; exact Iff.rfl

/-- The shared view has no `extDefs` (`Mem.sharedView`). -/
theorem MemEq.sharedView {mC mL : Mem} (h : MemEq mC mL) : mC.sharedView = mL.sharedView := by rw [← h]; rfl

theorem MemEq.argView {mC mL : Mem} (h : MemEq mC mL) : mC.argView = mL.argView := by
  rw [← h]; exact (Mem.argView_extDefs mC _).symm

theorem MemEq.trans {m₁ m₂ m₃ : Mem} (h₁ : MemEq m₁ m₂) (h₂ : MemEq m₂ m₃) : MemEq m₁ m₃ := by
  unfold MemEq at *; rw [← h₂, ← h₁]; rfl

/-- The `extDefs` an execution's calls fix change none of the rest. -/
theorem MemEq.bindExt {mC mL : Mem} (h : MemEq mC mL) (sym u t knr) : MemEq (mC.bindExt sym u t knr) mL := by
  unfold MemEq at *; rw [← h]; rfl

/-- Pushing or popping a view at a handoff (#699) on both sides keeps
`MemEq`. -/
theorem MemEq.pushView {mC mL : Mem} (h : MemEq mC mL) : MemEq mC.pushView mL.pushView := by
  unfold MemEq at *; rw [← h]; rfl

theorem MemEq.popView {mC mL : Mem} (h : MemEq mC mL) : MemEq mC.popView mL.popView := by
  unfold MemEq at *; rw [← h]; rfl

/-! ### The operations, with other external definitions -/

variable (d : String → Option (Nat × Ast.FunType × Bool))

theorem update_ext (m : Mem) (b blk) : (m.update b blk).withExt d = (m.withExt d).update b blk := rfl
theorem alloc_ext (m : Mem) (n al ty k o rl) :
    ((m.alloc n al ty k o rl).1.withExt d, (m.alloc n al ty k o rl).2) = (m.withExt d).alloc n al ty k o rl := rfl
theorem free_ext (m : Mem) (b blk) : (m.free b blk).withExt d = (m.withExt d).free b blk := rfl
theorem bumpAmb_ext (m : Mem) : m.bumpAmb.withExt d = (m.withExt d).bumpAmb := rfl
theorem commit_ext (m : Mem) (p s) : (m.commit p s).withExt d = (m.withExt d).commit p s := by
  unfold commit; split
  · rename_i i _
    by_cases hc : m.choiceOf i = none
    · have : (m.withExt d).choiceOf i = none := hc
      simp only [hc, this, ↓reduceIte]; rfl
    · have : (m.withExt d).choiceOf i ≠ none := hc
      simp only [hc, this, ↓reduceIte]
  · rfl

theorem freeAll_ext : ∀ (bs : List BlockId) (m : Mem), (m.freeAll bs).withExt d = (m.withExt d).freeAll bs
  | [], _ => rfl
  | b :: bs, m => by
    simp only [freeAll, withExt_blocks]
    split
    · rw [freeAll_ext bs]; rfl
    · exact freeAll_ext bs m

theorem norm_ext (m : Mem) (p : Ptr) : (m.withExt d).norm p = m.norm p := rfl

/-- A snapshot of the memory does not depend on `extDefs`. -/
theorem SnapOK.ext {m : Mem} {s : Snapshot} (h : m.SnapOK s) : (m.withExt d).SnapOK s := h

theorem Reveal.ext {m m' : Mem} {b a} (h : Reveal m b m' a) : Reveal (m.withExt d) b (m'.withExt d) a := by
  cases h with
  | known h1 h2 h3 => exact .known h1 h2 h3
  | fresh h1 h2 h3 h4 => exact .fresh h1 h2 h3 h4

theorem _root_.VerifiedCC.C.VaOvfNext.ext {m m' : Mem} {b o np} (h : VaOvfNext m b o m' np) :
    VaOvfNext (m.withExt d) b o (m'.withExt d) np := by
  cases h with
  | inBlock h1 h2 => exact .inBlock h1 h2
  | past h1 h2 h3 => exact .past h1 h2 (h3.ext d)

theorem Expose.ext {m m' : Mem} {b a} (h : Expose m b m' a) : Expose (m.withExt d) b (m'.withExt d) a := by
  cases h with
  | mk h1 h2 => exact .mk (h1.ext d) h2

theorem Share.ext {m m' : Mem} {b a} (h : Share m b m' a) : Share (m.withExt d) b (m'.withExt d) a := by
  cases h with
  | mk h1 h2 => exact .mk (h1.ext d) h2

theorem PtrToInt.ext {m m' : Mem} {p v} (h : PtrToInt m p m' v) : PtrToInt (m.withExt d) p (m'.withExt d) v := by
  cases h with
  | blk h1 h2 h3 => exact .blk h1 h2 (h3.ext d)
  | addr => exact .addr
  | amb h1 => exact .amb (h1.ext d)

theorem RevealDead.ext {m m' : Mem} {p} (h : RevealDead m p m') : RevealDead (m.withExt d) p (m'.withExt d) := by
  cases h with
  | known h1 h2 h3 => exact .known h1 h2 h3
  | fresh h1 h2 h3 h4 => exact .fresh h1 h2 h3 h4
  | none h1 => exact .none h1
  | other h1 => exact .other h1

theorem RevealMore.ext {m m' : Mem} (h : RevealMore m m') : RevealMore (m.withExt d) (m'.withExt d) := by
  induction h with
  | refl => exact .refl
  | step h1 _ ih => exact .step (h1.ext d) ih
  | dead h1 _ ih => exact .dead (h1.ext d) ih

theorem ExposeFrags.ext {m m' : Mem} {bs} (h : ExposeFrags m bs m') : ExposeFrags (m.withExt d) bs (m'.withExt d) := by
  induction h with
  | nil => exact .nil
  | fragLive h1 h2 _ ih => exact .fragLive h1 (h2.ext d) ih
  | fragDead h1 h2 _ ih => exact .fragDead h1 (h2.ext d) ih
  | other h1 _ ih => exact .other h1 ih

theorem ExposeClosure.ext {roots} {m m' : Mem} (h : ExposeClosure roots m m') :
    ExposeClosure roots (m.withExt d) (m'.withExt d) := by
  induction h with
  | done h1 => exact .done h1
  | step h1 _ ih =>
    cases h1 with
    | mk h1 h2 h3 h4 => exact .step (.mk h1 h2 h3 (h4.ext d)) ih

theorem RevealShared.ext {m m' : Mem} (h : RevealShared m m') : RevealShared (m.withExt d) (m'.withExt d) := by
  induction h with
  | done h1 => exact .done h1
  | step h1 h2 _ ih => exact .step h1 (h2.ext d) ih
  | live h1 h2 h3 _ ih => exact .live h1 (by rw [norm_ext]; exact h2) (h3.ext d) ih

theorem ReadOK.ext {m m' : Mem} {a v} (h : ReadOK m a v m') : ReadOK (m.withExt d) a v (m'.withExt d) := by
  obtain ⟨b, blk, base, m₁, h1, h2, h3, h4⟩ := h
  exact ⟨b, blk, base, m₁.withExt d, h1, h2.ext d, h3, h4.ext d⟩

theorem EnvOps.ext {A} {m m' : Mem} {ops} (h : EnvOps A m ops m') : EnvOps A (m.withExt d) ops (m'.withExt d) := by
  induction h with
  | nil => exact .nil
  | read h1 _ ih => exact .read (h1.ext d) ih
  | write h1 h2 _ ih => exact .write h1 h2 ih
  | alloc h1 h2 h3 h4 h5 _ ih => exact .alloc h1 h2 h3 h4 h5 ih
  | free h1 h2 h3 h4 _ ih => exact .free h1 h2 h3 h4 ih
  | output _ ih => exact .output ih
  | input _ ih => exact .input ih
  | loaderWrite h0 h1 h2 h3 h4 h5 _ ih => exact .loaderWrite h0 h1 h2 h3 h4 h5 ih
  | handoff hl h0 _ ih => exact .handoff hl h0 ih

theorem EnvBadOps.ext {A} {m : Mem} {ops} (h : EnvBadOps A m ops) : EnvBadOps A (m.withExt d) ops := by
  induction h with
  | readBad h1 => exact .readBad h1
  | read h1 _ ih => exact .read (h1.ext d) ih
  | writeBad h1 => exact .writeBad h1
  | write h1 h2 _ ih => exact .write h1 h2 ih
  | allocBad h1 => exact .allocBad h1
  | alloc h1 h2 h3 h4 h5 _ ih => exact .alloc h1 h2 h3 h4 h5 ih
  | freeBad h1 => exact .freeBad h1
  | free h1 h2 h3 h4 _ ih => exact .free h1 h2 h3 h4 ih
  | output _ ih => exact .output ih
  | input _ ih => exact .input ih
  | threadStart => exact .threadStart
  | threadExit => exact .threadExit
  | loaderWriteBad h1 => exact .loaderWriteBad h1
  | handoffBad h1 => exact .handoffBad h1
  | loaderWrite h0 h1 h2 h3 h4 h5 _ ih => exact .loaderWrite h0 h1 h2 h3 h4 h5 ih
  | handoff hl h0 _ ih => exact .handoff hl h0 ih

theorem IntToPtr.ext {m : Mem} {v p} (h : IntToPtr m v p) : IntToPtr (m.withExt d) v p := by
  cases h with
  | none h1 => exact .none h1
  | one h1 h2 => exact .one h1 h2
  | two h1 h2 h3 h4 h5 => exact .two h1 h2 h3 h4 h5

theorem IntToFunPtr.ext {m : Mem} {v p} (h : IntToFunPtr m v p) : IntToFunPtr (m.withExt d) v p := by
  cases h with
  | none h1 => exact .none h1
  | one h1 h2 => exact .one h1 h2

theorem Resolve.ext {m : Mem} {p n al b off} (h : Resolve m p n al b off) : Resolve (m.withExt d) p n al b off := by
  cases h with
  | blk h1 h2 h3 h4 h5 => exact .blk h1 h2 h3 h4 h5
  | amb h1 h2 h3 h4 h5 => exact .amb h1 h2 h3 h4 h5

theorem ZeroArg.ext {m : Mem} {p b} (h : ZeroArg m p b) : ZeroArg (m.withExt d) p b := by
  cases h with
  | blk h1 h2 h3 h4 => exact .blk h1 h2 h3 h4
  | ambLo h1 h2 h3 => exact .ambLo h1 h2 h3
  | ambHi h1 h2 h3 => exact .ambHi h1 h2 h3

theorem ZeroArg.ext_iff {m : Mem} {p b} : ZeroArg (m.withExt d) p b ↔ ZeroArg m p b := by
  refine ⟨fun h => ?_, ZeroArg.ext d⟩
  cases h with
  | blk h1 h2 h3 h4 => exact .blk h1 h2 h3 h4
  | ambLo h1 h2 h3 => exact .ambLo h1 h2 h3
  | ambHi h1 h2 h3 => exact .ambHi h1 h2 h3

theorem ZeroDst.ext_iff {m : Mem} {p b} : ZeroDst (m.withExt d) p b ↔ ZeroDst m p b := by
  simp only [ZeroDst, ZeroArg.ext_iff, withExt_blocks]

/-- A zero-length check's pick, under the extended definitions: the same
pick, for a validity predicate that agrees on every pointer. -/
theorem ZeroPick.ext {m m' : Mem} {ok ok' : Ptr → BlockId → Prop} (hok : ∀ q b, ok' q b ↔ ok q b) {p b}
    (h : ZeroPick m ok p b m') : ZeroPick (m.withExt d) ok' p b (m'.withExt d) := by
  cases h with
  | blk h1 => exact .blk ((hok _ _).2 h1)
  | both h1 h2 h3 => exact .both ((hok _ _).2 h1) ((hok _ _).2 h2) h3
  | lo h1 h2 => rw [commit_ext]; exact .lo ((hok _ _).2 h1) (fun h => h2 ((hok _ _).1 h))
  | hi h1 h2 => rw [commit_ext]; exact .hi (fun h => h1 ((hok _ _).1 h)) ((hok _ _).2 h2)

theorem Store.ext {m m' : Mem} {c al p v b off} (h : Store m c al p v b off m') :
    Store (m.withExt d) c al p v b off (m'.withExt d) := by
  cases h with
  | mk h1 h2 h3 h4 =>
    have := Store.mk (m := m.withExt d) (c := c) (al := al) (p := p) (v := v) (h1.ext d) h2 h3 h4
    rwa [← commit_ext] at this

theorem Initialise.ext {m m' : Mem} {c al p v b off} (h : Initialise m c al p v b off m') :
    Initialise (m.withExt d) c al p v b off (m'.withExt d) := by
  cases h with
  | mk h1 h2 h3 =>
    have := Initialise.mk (m := m.withExt d) (c := c) (al := al) (p := p) (v := v) (h1.ext d) h2 h3
    rwa [← commit_ext] at this

end VerifiedCC.C.Mem

namespace VerifiedCC.C

open VerifiedCC.C.Mem

variable (d : String → Option (Nat × LeanCFrontend.Ast.FunType × Bool))

theorem OfAbi.ext {T : LeanCFrontend.Target} {cs es} {m m' : Mem} {t a v} (h : OfAbi T cs es m t a m' v) :
    OfAbi T cs es (m.withExt d) t a (m'.withExt d) v := by
  induction h with
  | int h1 h2 h3 => exact .int h1 h2 h3
  | bool h1 => exact .bool h1
  | ptr h1 h2 => exact .ptr h1 (h2.ext d)
  | funPtr h1 h2 => exact .funPtr h1 (h2.ext d)
  | f32 h1 => exact .f32 h1
  | f64 h1 => exact .f64 h1
  | agg h1 => exact .agg h1
  | enum h1 hc _ ih => exact .enum h1 hc ih

theorem OfAbiList.ext {T : LeanCFrontend.Target} {cs es} {m m' : Mem} {ts as vs} (h : OfAbiList T cs es m ts as m' vs) :
    OfAbiList T cs es (m.withExt d) ts as (m'.withExt d) vs := by
  induction h with
  | nil => exact .nil
  | cons h1 _ ih => exact .cons (h1.ext d) ih

theorem AbiBytes.ext {m : Mem} {bs vs} (h : AbiBytes m bs vs) : AbiBytes (m.withExt d) bs vs := by
  induction h with
  | nil => exact .nil
  | cons h1 _ ih => exact .cons h1 ih

theorem ToAbi.ext {T : LeanCFrontend.Target} {cs es} {m m' : Mem} {t v a} (h : ToAbi T cs es m t v m' a) :
    ToAbi T cs es (m.withExt d) t v (m'.withExt d) a := by
  induction h with
  | int h1 => exact .int h1
  | ptr h1 h2 => exact .ptr h1 (h2.ext d)
  | f32 h1 => exact .f32 h1
  | f64 h1 => exact .f64 h1
  | agg hn h0 h1 h2 => exact .agg hn h0 (h1.ext d) (h2.ext d)
  | enum h1 hc _ ih => exact .enum h1 hc ih

theorem ToAbiList.ext {T : LeanCFrontend.Target} {cs es} {m m' : Mem} {vs as} (h : ToAbiList T cs es m vs m' as) :
    ToAbiList T cs es (m.withExt d) vs (m'.withExt d) as := by
  induction h with
  | nil => exact .nil
  | cons h1 _ ih => exact .cons (h1.ext d) ih

end VerifiedCC.C

namespace VerifiedCC.IR

open VerifiedCC.C VerifiedCC.C.Mem

variable (d : String → Option (Nat × LeanCFrontend.Ast.FunType × Bool))

theorem Cfg.OfAbi.ext {m m' : Mem} {t a v} (h : Cfg.OfAbi m t a m' v) : Cfg.OfAbi (m.withExt d) t a (m'.withExt d) v := by
  cases h with
  | int => exact .int
  | ptr h1 => exact .ptr (h1.ext d)
  | fnPtr h1 => exact .fnPtr (h1.ext d)
  | f32 => exact .f32
  | f64 => exact .f64

theorem Cfg.OfAbiList.ext {m m' : Mem} {ts as vs} (h : Cfg.OfAbiList m ts as m' vs) :
    Cfg.OfAbiList (m.withExt d) ts as (m'.withExt d) vs := by
  induction h with
  | nil => exact .nil
  | cons h1 _ ih => exact .cons (h1.ext d) ih

theorem Cfg.OfAbiRet.ext {m m' : Mem} {t a v} (h : Cfg.OfAbiRet m t a m' v) :
    Cfg.OfAbiRet (m.withExt d) t a (m'.withExt d) v := by
  cases h with
  | void => exact .void
  | val h1 => exact .val (h1.ext d)

theorem Cfg.ToAbi.ext {m m' : Mem} {t v a} (h : Cfg.ToAbi m t v m' a) : Cfg.ToAbi (m.withExt d) t v (m'.withExt d) a := by
  cases h with
  | int => exact .int
  | ptr h1 h2 => exact .ptr h1 (h2.ext d)
  | f32 => exact .f32
  | f64 => exact .f64

theorem Cfg.ToAbiList.ext {m m' : Mem} {vs as} (h : Cfg.ToAbiList m vs m' as) :
    Cfg.ToAbiList (m.withExt d) vs (m'.withExt d) as := by
  induction h with
  | nil => exact .nil
  | cons h1 _ ih => exact .cons (h1.ext d) ih

theorem Cfg.ToAbiRet.ext {m m' : Mem} {t v a} (h : Cfg.ToAbiRet m t v m' a) :
    Cfg.ToAbiRet (m.withExt d) t v (m'.withExt d) a := by
  cases h with
  | void => exact .void
  | val h1 => exact .val (h1.ext d)
  | missing h => exact .missing h
  | missingFlt => exact .missingFlt

theorem BindParams.ext {decls dt σ m ps vs σ' m' bs} (h : BindParams decls dt σ m ps vs σ' m' bs) :
    BindParams decls dt σ (m.withExt d) ps vs σ' (m'.withExt d) bs := by
  induction h with
  | nil => exact .nil
  | cons h1 h2 h3 _ ih => exact .cons h1 h2 (h3.ext d) ih

end VerifiedCC.IR
