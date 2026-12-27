/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.C.SemTestsWritableEdges
import VerifiedCC.C.SemTestsMemcpy
import VerifiedCCSpec.C.Tls

/-!
# Regression tests of the C semantics: writability by declared type, at the
other write rules

Each test can fail: the rule asks `Block.WritableBytes` of exactly the bytes
it writes.

* `memcpy_s1_a`, `no_memcpy_s1_b`: `__builtin_memcpy` into `struct S1 {
  int a; const int b; }` (`Red.memcpy`): a copy of `a`'s 4 bytes steps, and
  one of 5, reaching `b`'s first byte, has no step.
* `memcpy_zero_amb_const_lo`: an empty copy through a pointer ambiguous
  between the end of an object of kind `object true` `const` at every bit
  and the start of a writable one picks the writable one
  (`Mem.ZeroPick`).
* `env_write_s1_a`, `env_write_s1_b_bad`: the environment's write of a byte
  of a shared `struct S1` at address 4096 (`EnvOps.write`,
  `EnvBadOps.writeBad`).
* `tls_const_constAt`, `tlsInstance_constAt`: a `const _Thread_local int`'s
  fresh instance (`Linked.tlsBlockOf`), and any instance (`TlsInstance`),
  keeps its declared type, so every bit is `const`.
* `asm_out_s1_a`, `no_asm_out_s1_b`: a memory output (`AsmArgs.outMem`)
  binds `a`, not `b`.
-/

namespace VerifiedCC.C.SemTestsWritable

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.C
open VerifiedCC.C.SemTests (T intTy mem1 ctxA)
open VerifiedCC.C.SemTestsTyped (cIntTy)

/-! ### `__builtin_memcpy` into a structure with a `const` member -/

/-- `SemTestsMemcpy.mcMem` with the destination, block 1, a `struct S1`. -/
def mcS1 : Mem :=
  { SemTestsMemcpy.mcMem with
    blocks := fun b => if b = 1 then some s1Blk else SemTestsMemcpy.mcMem.blocks b }

/-- **A copy of `a`'s 4 bytes steps.** -/
theorem memcpy_s1_a :
    ∃ r m', Red ctxA (SemTestsMemcpy.mcR (.blk 1 0 .whole) (.blk 0 0 .whole) 4) mcS1 r m' :=
  ⟨_, _, .memcpy SemTestsMemcpy.noConflict_nil3 (by decide)
    (.blk rfl rfl rfl (by decide) (SemTestsMemcpy.aligned_one _ _))
    (.blk rfl rfl rfl (by decide) (SemTestsMemcpy.aligned_one _ _)) rfl
    ⟨rfl, fun j k _ hj hm ⟨_, hc⟩ => s1_a_not_const (by simpa using hj) (BitVec.lt_of_getLsbD hm) hc⟩ rfl
    (.inl (by decide))⟩

/-- **One of 5 bytes, reaching `b`'s first, has no step**, so it is
undefined (C17 6.7.3p6). -/
theorem no_memcpy_s1_b : ¬ ∃ r m', Red ctxA (SemTestsMemcpy.mcR (.blk 1 0 .whole) (.blk 0 0 .whole) 5) mcS1 r m' := by
  rintro ⟨r, m', h⟩
  cases h with
  | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
  | memcpy _ _ hd _ hb hw =>
    cases hd
    simp only [mcS1, ↓reduceIte, Option.some.injEq] at hb; subst hb
    exact Block.not_writableBytes_of_constAt (blk := s1Blk) (j := 4) (k := 0) (by decide) (by decide) (by decide)
      ⟨by decide, s1_b_const (by decide) (by decide) (by decide)⟩ hw
  | memcpyZero _ hn => simp at hn

/-! ### An empty copy through a pointer between a `const` object and a writable one -/

/-- `SemTestsMemcpy.mcMem` with block 1 of kind `object true` whose
declared type is `const unsigned char[16]`, so `const` at every bit;
block 2, after it, writable. -/
def mcC : Mem :=
  { SemTestsMemcpy.mcMem with
    blocks := fun b => if b = 1 then some (SemTestsMemcpy.obj16 (fun _ => .int 0) true (SemTestsMemcpy.buf16 false false))
      else SemTestsMemcpy.mcMem.blocks b }

theorem mcC_lo_bad (p : Ptr) : ¬ Mem.ZeroDst mcC p 1 := by
  rintro ⟨_, _, hb, _, hn⟩
  simp only [mcC, ↓reduceIte, Option.some.injEq] at hb; subst hb
  refine hn ⟨by decide, fun j hj k hk => ⟨hj, ?_⟩⟩
  exact VerifiedCC.C.constAt_array1 (m := 16) (e := .mk (.int .uchar) { const := true } none) (qa := {}) (w := none)
    (by decide +kernel) (by intro c h; cases h) (by intro e l h; cases h) (sz := 1) (by decide +kernel) rfl
    (by simpa [SemTestsMemcpy.obj16] using hj) hk

theorem mcC_norm : mcC.norm (.amb 1 2 0 .whole) = .amb 1 2 0 .whole := by
  simp [Mem.norm, Mem.choiceOf, mcC, SemTestsMemcpy.mcMem, Mem.aliveB, SemTestsMemcpy.obj16]

/-- **An empty copy through `p`, ambiguous between the end of the
`const` block 1 and the start of the writable block 2, picks block 2**
(`Mem.ZeroPick.hi`), in every step: block 1, though of kind `object
true`, is `const` at every bit, so no valid destination
(`Mem.ZeroDst`). -/
theorem memcpy_zero_amb_const_lo :
    (∃ r m', Red ctxA (SemTestsMemcpy.mcR (.amb 1 2 0 .whole) (.blk 0 0 .whole) 0) mcC r m') ∧
      ∀ r m', Red ctxA (SemTestsMemcpy.mcR (.amb 1 2 0 .whole) (.blk 0 0 .whole) 0) mcC r m' → m' = mcC.commit (.amb 1 2 0 .whole) true := by
  refine ⟨⟨_, _, .memcpyZero SemTestsMemcpy.noConflict_nil3 rfl
    (by rw [mcC_norm]; exact .hi (mcC_lo_bad _) ⟨.ambHi rfl rfl rfl, _, rfl, (by zero_dst)⟩)
    (SemTestsMemcpy.zs rfl rfl rfl (by decide))⟩, fun r m' h => ?_⟩
  cases h with
  | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
  | memcpy _ hn => simp at hn
  | memcpyZero _ _ hd hs =>
    rw [mcC_norm] at hd
    cases hd with
    | both h₁ => exact absurd h₁ (mcC_lo_bad _)
    | lo h₁ => exact absurd h₁ (mcC_lo_bad _)
    | hi => cases hs; rfl

/-! ### The environment's writes -/

/-- `struct S1`, shared with the environment at address 4096. -/
def s1Sh : Block := { s1Blk with addr := some 4096, exposed := true, shared := true }

theorem s1Sh_at (a : Nat) (h1 : 4096 ≤ a) (h2 : a < 4104) : Mem.SharedAt (mem1 s1Sh) a 0 s1Sh 4096 :=
  ⟨rfl, rfl, rfl, rfl, rfl, h1, h2⟩

/-- **The environment may write byte 0 of the object, `a`'s.** -/
theorem env_write_s1_a (A : Nat → Prop) :
    Mem.EnvOps A (mem1 s1Sh) [.write 4096 7] ((mem1 s1Sh).update 0 (Mem.setBytes s1Sh 0 [.int 7])) :=
  .write (s1Sh_at 4096 (by decide) (by decide))
    ⟨⟨rfl, fun j k _ hj hm ⟨_, hc⟩ => s1_a_not_const (by omega) (BitVec.lt_of_getLsbD hm) hc⟩, rfl⟩ .nil

/-- **Its write of byte 4, `b`'s first, breaks its contract**
(`EnvBadOps.writeBad`). -/
theorem env_write_s1_b_bad (A : Nat → Prop) : Mem.EnvBadOps A (mem1 s1Sh) [.write 4100 7] := by
  refine .writeBad ?_
  rintro b blk base ⟨hb, -, -, -, ha, -, -⟩
  have hb0 : b = 0 := by
    simp only [mem1] at hb; split at hb
    · assumption
    · cases hb
  subst hb0
  simp only [mem1, ↓reduceIte, Option.some.injEq] at hb; subst hb
  cases ha
  exact fun h => Block.not_writableBytes_of_constAt (blk := s1Sh) (j := 4) (k := 0) (by decide) (by decide) (by decide)
    ⟨by decide, s1_b_const (by decide) (by decide) (by decide)⟩ h.1

/-! ### A `const _Thread_local int` -/

def gT : GlobalVar :=
  { name := "t", symbol := "t", type := cIntTy, linkage := .external, status := .definition, threadLocal := true,
    align := 4, init := some { typed := .scalar (SemTests.ex (.intConst 3)), flat := #[.int 4 3] }, loc := default }

def unitT : Program where
  target := "x86_64-linux"
  composites := #[]
  enums := #[]
  strings := #[]
  globals := #[gT]
  functions := #[]

def LT : Linked := { target := T, profile := fun _ => VerifiedCC.C.Profile.base, units := [unitT] }

/-- **A fresh instance of `const _Thread_local int t = 3;`** is writable
storage (`object true`) whose every bit is `const` by its declared
type. -/
theorem tls_const_constAt (t : Nat) :
    ∃ blk, LT.tlsBlockOf ⟨none, "t"⟩ t = some blk ∧ blk.kind = .object true ∧
      ∀ j k, j < 4 → k < 8 → blk.ConstAt j k := by
  refine ⟨_, rfl, rfl, fun j k hj hk => ?_⟩
  exact Block.constAt_scalar rfl (by intro c h; cases h) (by intro e l h; cases h) (s := 4) (by decide +kernel) rfl
    hj (show j < 4 from hj) hk

/-- **Every instance of a thread-local object has the bits `const` that
its image's are** (`TlsInstance.image`: the same declared type and size). -/
theorem tlsInstance_constAt {L : Linked} {m₀ : Mem} {b : BlockId} {t : Nat} {blk blk₀ : Block}
    (h : TlsInstance L m₀ b t blk) (hb : m₀.blocks b = some blk₀) (j k : Nat) :
    blk.ConstAt j k ↔ blk₀.ConstAt j k := by
  obtain ⟨blk₁, hb₁, hs, -, -, -, -, hty, -⟩ := h.image
  rw [hb] at hb₁; cases hb₁
  unfold Block.ConstAt; rw [hty, hs]

/-! ### A memory output of `asm` -/

/-- A write-only memory output (`"=m"`) of type `int`, at `p`. -/
def itM (p : Ptr) : AsmItem := { output := true, rw := false, reg := false, ty := intTy, res := .loc p [], repr := false, rooted := true }

theorem s1Sh_al (off : Nat) (h : 4 ∣ off) : Mem.Aligned (mem1 s1Sh) (.blk 0 off .whole) 4 :=
  SemTestsR1.aligned_of _ _ _ off 4 rfl (Nat.dvd_refl 4) h

/-- **A memory output binds `a`**, the object's first 4 bytes. -/
theorem asm_out_s1_a :
    ∃ m' ins vals rs ds xs ws roots, AsmArgs T #[] #[] (mem1 s1Sh) [itM (.blk 0 0 .whole)] m' ins vals rs ds xs ws roots :=
  ⟨_, _, _, _, _, _, _, _, .outMem (n := 4) (al := 4) (b := 0) (off := 0) (blk := s1Sh) rfl rfl rfl rfl rfl
    (.blk rfl rfl rfl (by decide) (s1Sh_al 0 (Nat.dvd_zero 4))) rfl
    ⟨rfl, fun j k _ hj hm ⟨_, hc⟩ => s1_a_not_const (by omega) (BitVec.lt_of_getLsbD hm) hc⟩
    (.mk (.known rfl rfl rfl) rfl) .nil⟩

/-- **It does not bind `b`** (C17 6.7.3p6): no `AsmArgs` for the output
at offset 4. -/
theorem no_asm_out_s1_b :
    ¬ ∃ m' ins vals rs ds xs ws roots, AsmArgs T #[] #[] (mem1 s1Sh) [itM (.blk 0 4 .whole)] m' ins vals rs ds xs ws roots := by
  rintro ⟨m', ins, vals, rs, ds, xs, ws, roots, h⟩
  cases h with
  | outW h => exact absurd h (by decide)
  | outRW h => exact absurd h (by decide)
  | outMem _ _ hres hn _ hr hb hw =>
    simp only [itM, RExpr.loc.injEq] at hres; obtain ⟨rfl, -⟩ := hres
    cases hn
    cases hr with
    | blk hb₁ =>
      rw [hb₁] at hb; cases hb
      simp only [mem1, ↓reduceIte, Option.some.injEq] at hb₁; subst hb₁
      exact Block.not_writableBytes_of_constAt (blk := s1Sh) (j := 4) (k := 0) (by decide) (by decide) (by decide)
        ⟨by decide, s1_b_const (by decide) (by decide) (by decide)⟩ hw
  | inVal h => exact absurd h (by decide)
  | inMem h => exact absurd h (by decide)

end VerifiedCC.C.SemTestsWritable
