/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.C.SemTestsWritable
import VerifiedCC.C.SemTestsR3
import VerifiedCC.C.SemTestsVarargs
import VerifiedCC.C.SemTestsCompLit

/-!
# Regression tests of the C semantics: writability by declared type, with
other test files' fixtures

The tests of `VerifiedCC/C/SemTestsWritable.lean` that use the fixtures of
other test files:

* `va_arg_const_fp`: `va_arg` writes 4 bytes of the `va_list`, and a
  `const` byte past them does not stop it.
* `const_local_inits`, `const_member_inits`, `const_lit_inits`:
  initialisations of a `const` local, a `const` member of a local
  structure and a `const` compound literal step.
-/

namespace VerifiedCC.C.SemTestsWritable

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.C
open VerifiedCC.C.SemTests (T intTy blk0 mem1 fixTy fxCInt gv fd ex L2)
open VerifiedCC.C.SemTestsTyped (cIntTy uintTy cUintTy bfL)

/-! ### 5. `va_arg` writes 4 bytes of the `va_list` -/

/-- Bytes 0 to 3 (`gp_offset`) of the `va_list` structure with a `const`
`fp_offset` may be written. -/
theorem va_gp_writable {blk : Block} (hw : blk.isWritable = true) (hty : blk.ty = .declared (wobj 3)) :
    blk.WritableBytes 0 4 := by
  refine ⟨hw, fun j k _ hj hm hc => ?_⟩
  unfold Block.ConstAt at hc; rw [hty] at hc
  exact not_constAt_member (d := vaCComp) (i := 0) (mb := vaGp) rfl rfl (wobj_scalars 3 _ rfl) rfl
    ⟨4, by decide +kernel, Nat.zero_le _, by simpa [vaGp] using hj⟩ (BitVec.lt_of_getLsbD hm) rfl hc.2

/-- **Byte 4, `fp_offset`'s, is `const`**: a write of the whole `va_list`
(`vaListSize`, 24 bytes), or of 8 bytes from its start, is refused, so
`va_arg_const_fp` fails if `Red.vaArgReg` asks more than 4 bytes. -/
theorem va_fp_const {blk : Block} (hty : blk.ty = .declared (wobj 3)) (hs : 8 ≤ blk.size) :
    ¬ blk.WritableBytes 0 8 ∧ ¬ blk.WritableBytes 0 vaListSize := by
  have hc : blk.ConstAt 4 0 := by
    unfold Block.ConstAt; rw [hty]
    refine ⟨by omega, constAt_members (d := vaCComp) rfl rfl (wobj_scalars 3 _ rfl) rfl (by decide +kernel)
      ⟨1, vaFp, rfl, 4, by decide +kernel, by decide, by decide⟩ (by decide) ?_⟩
    intro i mb hmb hb
    have hm := mem_of_idx hmb
    simp [vaCComp] at hm
    have e4 : (wobj 3).size uintTy.ty = some 4 := by decide +kernel
    have e8 : (wobj 3).size voidPtr.ty = some 8 := by decide +kernel
    rcases hm with rfl | rfl | rfl | rfl
    · obtain ⟨s, hs, -, h2⟩ := hb
      rw [show vaGp.type.ty = uintTy.ty from rfl, e4] at hs; cases hs; simp [vaGp] at h2
    · rfl
    · obtain ⟨s, hs, h1, -⟩ := hb
      rw [show vaOvf.type.ty = voidPtr.ty from rfl, e8] at hs; cases hs; simp [vaOvf] at h1
    · obtain ⟨s, hs, h1, -⟩ := hb
      rw [show vaReg.type.ty = voidPtr.ty from rfl, e8] at hs; cases hs; simp [vaReg] at h1
  exact ⟨Block.not_writableBytes_of_constAt (by decide) (by decide) (by decide) hc,
    Block.not_writableBytes_of_constAt (by decide) (by decide) (by decide) hc⟩

/-- `SemTestsVarargs.base`, with `ap`'s block (0) of the `va_list` type with
a `const` `fp_offset`. -/
def baseC : Mem :=
  { SemTestsVarargs.base with
    blocks := fun b => if b = 0 then some (SemTestsVarargs.blkOf (.declared (wobj 3)) 24 8 16)
      else SemTestsVarargs.base.blocks b }

def apAtC : Mem := SemTestsVarargs.apAt 8 0 (baseC.vaInstall 1 2 SemTestsVarargs.lay)

/-- **`va_arg(ap, int)` steps**, though byte 4 of `ap` is `const`: it
writes `gp_offset` only (`Red.vaArgReg`, `Block.WritableBytes off 4`). -/
theorem va_arg_const_fp :
    Red SemTestsVarargs.X (SemTestsVarargs.argR SemTestsVarargs.intTy SemTestsVarargs.ap) apAtC (.val (.int 5) [])
      (SemTestsVarargs.afterReg apAtC 16) := by
  open SemTestsVarargs in
  exact .vaArgReg (w := 1) rfl rfl (get_ap 8 0 rfl ⟨rfl, rfl⟩ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by decide) (ptrAdd_of 8 rfl ⟨rfl, rfl⟩ (by decide))
    (load_of [5, 0, 0, 0] 5 rfl ⟨rfl, rfl⟩ (by decide) (by decide) (by decide) (by decide) (by decide)) (.inl ⟨.blk rfl, rfl, (ok_compatible _)⟩)
    rfl (va_gp_writable rfl rfl) rfl (by va_shape)

/-! ### 8 to 11. Initialisations of `const` objects step -/

theorem alloc_self (m : Mem) (size align : Nat) (ty : DeclTy) (vol : List (Nat × Nat)) (kind : BlockKind)
    (owner : Owner) (rl : Bool) :
    (m.alloc size align ty vol kind owner rl).1.blocks (m.alloc size align ty vol kind owner rl).2 =
      some { size, align, contents := fun _ => .undef, alive := true, addr := none, exposed := false,
               born := m.clock, died := none, kind, owner, ty, eff := fun _ => none, volatile := vol,
               regLike := rl } := by
  simp [Mem.alloc, Mem.update]

/-- **8. `const int x = 5;` at block scope initialises `x`**: the block
`AllocLocals` gives it (`object true`, `const` by its declared type,
`SemTestsR3.const_local_readonly`) takes the value (`Step.initV`,
`Mem.Initialise`). -/
theorem const_local_inits (E : EnvSpec) (log : List Event) (k : Cont) (stk : List Frame) (m : Mem) (a' : Act)
    (m' : Mem) (bs : List BlockId) (h : AllocLocals L2 SemTestsR3.constAct m ["x"] a' m' bs) :
    ∃ b, bs = [b] ∧ ∃ m'', Step L2 E log (.expr (.val (.int 5) []) (.init b 0 SemTestsR1.constInt) k a' stk m') none
      (.stmt .null k a' stk m'') := by
  cases h with
  | cons hlv hn _ hrest =>
    cases hrest
    have : SemTestsR3.constAct.localVar "x" = some SemTestsR3.constX := rfl
    rw [this] at hlv; cases hlv
    have hn' : objSize L2.target (L2.comps SemTestsR3.constAct.unit) SemTestsR3.constX.type.ty = some 4 := rfl
    rw [hn'] at hn; cases hn
    exact ⟨_, rfl, _, .initV rfl rfl (.mk (.blk (alloc_self ..) rfl rfl (by dsimp only; decide)
      (SemTestsR1.aligned_of _ _ _ 0 4 (alloc_self ..) (by dsimp only; decide) (Nat.dvd_zero 4))) (alloc_self ..) rfl)⟩

/-- A unit with the composites `wcs`, and a `main` with the local
`struct S2 { const int a; int b; } s`. -/
def s2Ty : QualType := .mk (.composite 1) {} none
def sLv : LocalVar := { name := "s", type := s2Ty, align := 4, loc := default }
def sBody : FunctionBody := { params := #[], locals := #[sLv], body := .null }

def unitS : Program where
  target := "x86_64-linux"
  composites := wcs
  enums := #[]
  strings := #[]
  globals := #[]
  functions := #[fd "main" .external .external (some sBody)]

def LSw : Linked := { target := T, profile := fun _ => VerifiedCC.C.Profile.base, units := [unitS] }
def actS : Act := Act.start 0 (fd "main" .external .external (some sBody)) sBody

/-- Bytes 0 to 3 of `struct S2`, `a`, are `const`. -/
theorem s2_a_const {n j k : Nat} (hj : j < 4) (hk : k < 8) : C.ConstAt (wobj 1) n j k := by
  refine constAt_members (d := s2Comp) rfl rfl (wobj_scalars 1 _ rfl) rfl (by decide +kernel)
    ⟨0, s2A, rfl, 4, by decide +kernel, Nat.zero_le _, by simpa [s2A] using hj⟩ hk ?_
  intro i mb hmb hb
  have hm := mem_of_idx hmb
  simp [s2Comp] at hm
  rcases hm with rfl | rfl
  · rfl
  · obtain ⟨s, -, h1, -⟩ := hb
    simp [s2B] at h1; omega

/-- **9. `struct { const int a; int b; } s = {1, 2};` initialises `s.a`**,
in the block `AllocLocals` gives `s` (`Step.initV`, `Mem.Initialise`), a
byte of which no store may write. -/
theorem const_member_inits (E : EnvSpec) (log : List Event) (k : Cont) (stk : List Frame) (m : Mem) (a' : Act)
    (m' : Mem) (bs : List BlockId) (h : AllocLocals LSw actS m ["s"] a' m' bs) :
    ∃ b, bs = [b] ∧ (∃ m'', Step LSw E log (.expr (.val (.int 1) []) (.init b 0 cIntTy) k a' stk m') none
      (.stmt .null k a' stk m'')) ∧
      ∀ c al v b' off m₃, 0 < c.size → ¬ m'.Store c al (.blk b 0) v b' off m₃ := by
  cases h with
  | cons hlv hn _ hrest =>
    cases hrest
    have : actS.localVar "s" = some sLv := rfl
    rw [this] at hlv; cases hlv
    have hn' : objSize LSw.target (LSw.comps actS.unit) sLv.type.ty = some 8 := by decide +kernel
    rw [hn'] at hn; cases hn
    refine ⟨_, rfl, ⟨_, .initV rfl rfl (.mk (.blk (alloc_self ..) rfl rfl (by dsimp only; decide)
      (SemTestsR1.aligned_of _ _ _ 0 4 (alloc_self ..) (by dsimp only; decide) (Nat.dvd_zero 4))) (alloc_self ..) rfl)⟩, ?_⟩
    rintro c al v b' off m₃ hc ⟨hr, hb, hw, -⟩
    cases hr with
    | blk hb₁ _ _ hle =>
      rw [alloc_self] at hb₁; cases hb₁
      rw [alloc_self] at hb; cases hb
      exact absurd hw (Block.not_writableBytes_of_constAt (j := 0) (k := 0) (Nat.zero_le _) (by omega) (by decide)
        ⟨by dsimp only; decide, s2_a_const (by decide) (by decide)⟩)
/-- The memory once `(const int){7}` is initialised: its block of kind
`object true`, as `AllocLocals` gives it. -/
def litInit : Mem :=
  ((SemTestsCompLit.litMem SemTestsCompLit.constIntTy 4).commit (.blk 0 0) true).update 0
    (Mem.setBytes (SemTestsCompLit.litBlk SemTestsCompLit.constIntTy 4 (fun _ => .undef)) 0 ((bytesOfInt 4 7).map .int))

/-- **11. `(const int){7}` initialises its object** (`Step.exprStep` of
`Red.litStore`, `Mem.Initialise`), and no store may write it after. -/
theorem const_lit_inits (E : EnvSpec) (log : List Event) (c : ExprCont) (k : Cont) (stk : List Frame) :
    Step SemTestsCompLit.LS E log
        (.expr (.op (SemTestsCompLit.litN #[SemTestsCompLit.st7]) SemTestsCompLit.constIntTy
          [.val .void [], .val (.int 7) []]) c k (SemTestsCompLit.actOf SemTestsCompLit.constIntTy) stk
          (SemTestsCompLit.litMem SemTestsCompLit.constIntTy 4)) none
        (.expr (.op (SemTestsCompLit.litN ⟨[]⟩) SemTestsCompLit.constIntTy
          [.val .void [⟨true, 0, 0, 4, true, false, false, .plain⟩]]) c k
          (SemTestsCompLit.actOf SemTestsCompLit.constIntTy) stk litInit) ∧
      ∀ ch al v b off m₃, 0 < ch.size → ¬ litInit.Store ch al (.blk 0 0) v b off m₃ := by
  refine ⟨.exprStep (SemTestsR1.noExprConflict_vals _ _ _ (by simp))
    (by simp only [PlugRed, RExpr.isBuiltin]; exact .here)
    (.litStore (c := .int 4 true) (al := 4) rfl rfl rfl rfl rfl rfl
      (.mk (.blk rfl rfl rfl (by decide) (SemTestsCompLit.al4 _ _ true)) rfl rfl) SemTestsCompLit.slots_nil), ?_⟩
  rintro ch al v b off m₃ hc ⟨hr, hb, hw, -⟩
  cases hr with
  | blk hb₁ _ _ hle =>
    rw [hb₁] at hb; cases hb
    simp [litInit, Mem.update, Mem.commit, SemTestsCompLit.litMem, SemTestsCompLit.memOf] at hb₁
    subst hb₁
    exact Block.not_writableBytes_of_constAt (j := 0) (k := 0) (Nat.zero_le _) (by omega) (by decide)
      (Block.constAt_scalar rfl (by intro c h; cases h) (by intro e l h; cases h) (s := 4) rfl rfl (by decide)
        (by decide) (by decide)) hw

end VerifiedCC.C.SemTestsWritable
