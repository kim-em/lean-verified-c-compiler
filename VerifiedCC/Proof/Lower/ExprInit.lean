/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.ExprDoneCond
import VerifiedCC.Proof.Lower.VolSim

/-!
# Full-expression steps: an initialiser

Toward `StepPartsAt.done`, for an initialiser (`FullRAt.init`) whose value's
code has run: C catches up on the value or goes wrong. For a subobject
that is not volatile (the plain branch, the lowered store an `init`),
C then initialises the subobject (`C.Step.initV`), or the
initialisation is undefined (`initUB`). The
target has not stepped yet: the state is handed off to the statements
(`HandoffAt`), matched by `StRAt.zero` with the initialising store and any address
computation still to run (`ZeroRun`). Those reach C's memory: the
subobject's address `ptrAdd` (when its offset is not `0`) has a result
because C's initialisation does (`ptrAdd_of_initialise`) and keeps the
memory (`commitAdd_blk`), and the lowered `init` is C's
(`initialise_memEq`, `initialise_det`). The C access of the subobject is
related to the lowered type's chunk (`ChunkR`), its type being a slice
type (`accessOf_slice`) or, at the flag, a floating type `initTy true`
admits (`Slice.QualType.flt?`: with the slice's qualifiers, of default
alignment; a `volatile double` member is not one, `accessOf_initTy`), or
an `_Atomic` one, at its base's chunk and the atomic type's alignment
(`accessOf_initTyA`; it takes the plain branch because the match requires
an atomic destination to be non-volatile, `hav`): the same chunk, but
for `_Bool`, whose C chunk `.bool` initialises as the lowered unsigned
byte does, and a pointer to a function, whose C chunk `.fnPtr` the
lowered `.ptr` stores alike (`ChunkR.init_iff`); a floating type's is
its format's chunk.

For a volatile subobject (the volatile branch, the lowered store a
`vstore`, `initInstr`), C's initialisation is undefined if `Initialise`
fails (`initUB`, before any address step). Otherwise the target's
`vstore` is matched by C's `C.Step.initVol` with the same event
(`initVol_step`, iii-2d-2c), through the store half the assignment shares
(`vstore_half`), at `ty.ty.nonAtomic`, which for the types `initTy`
admits is `ty.ty` (`initTy_vol`); a value with no event value is undefined
in C (`initVolUB`). Where the target's `vstore` has no step, C's
initialisation is undefined too: the subobject's bytes are writable
(`InvAt.initWritable`), so where C initialises, reveals and has an event
value, the `vstore`'s `Store` succeeds as well. At offset `0` the
`vstore` is the target's first step; at a nonzero offset the target
first computes the address, a silent `ptrAdd`, and C waits for the
`vstore` (`InitVolMAt`, `initVolM_step`).
-/

namespace VerifiedCC.Proof.Lower

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.IR VerifiedCC.Compile VerifiedCC.Compile.Lower
open VerifiedCC.Sem VerifiedCC.C.Mem VerifiedCC.Proof.CStep VerifiedCC.Frontend
variable {bf : Bool}

/-! ### Memory facts -/

/-- Initialisation has one result. -/
theorem initialise_det {m m₁ m₂ : C.Mem} {c : C.Chunk} {al : Nat} {p : C.Ptr} {v : C.Val} {b b' : C.BlockId}
    {off off' : Nat} (h : m.Initialise c al p v b off m₁) (h' : m.Initialise c al p v b' off' m₂) :
    b' = b ∧ off' = off ∧ m₂ = m₁ := by
  cases h with
  | mk hr hb he =>
    cases h' with
    | mk hr' hb' he' =>
      obtain ⟨rfl, rfl⟩ := resolve_det hr hr'
      rw [hb] at hb'; cases hb'
      rw [he] at he'; cases he'
      exact ⟨rfl, rfl, rfl⟩

/-- Initialisation in a memory equal but for `extCalls`. -/
theorem initialise_memEq {m mL m' : C.Mem} {c : C.Chunk} {al : Nat} {p : C.Ptr} {v : C.Val} {b : C.BlockId}
    {off : Nat} (hm : MemEq m mL) (h : m.Initialise c al p v b off m') :
    mL.Initialise c al p v b off (m'.withExt mL.extCalls) ∧ MemEq m' (m'.withExt mL.extCalls) := by
  have := h.ext (d := mL.extCalls)
  rw [hm] at this
  exact ⟨this, MemEq.of_withExt m' m'.extCalls mL.extCalls⟩

/-- A store through a block pointer is into its block, at its offset. -/
theorem store_blk {m m' : C.Mem} {c : C.Chunk} {al : Nat} {v : C.Val} {b b' : C.BlockId} {off off' : Nat}
    (h : m.Store c al (.blk b off .whole) v b' off' m') : b' = b ∧ off' = off := by
  cases h with
  | mk hr _ _ _ =>
    cases hr with
    | blk => exact ⟨rfl, rfl⟩

/-- The address of an initialised subobject is pointer arithmetic from
its object's start. -/
theorem ptrAdd_of_initialise {m m' : C.Mem} {c : C.Chunk} {al : Nat} {v : C.Val} {b : C.BlockId} {off : Nat}
    (h : m.Initialise c al (.blk b off .whole) v b off m') : m.PtrAdd (.blk b 0 .whole) off (.blk b off .whole) := by
  cases h with
  | mk hr _ _ =>
    cases hr with
    | blk hb ha ho hs =>
      have := C.Mem.PtrAdd.blk (k := off) (s := .whole) hb ha ho (Nat.zero_le _) (by omega) (by omega)
      simpa using this

/-- Pointer arithmetic on a block pointer commits nothing. -/
theorem commitAdd_blk (m : C.Mem) (b : C.BlockId) (o : Nat) (k : Int) : m.commitAdd (.blk b o .whole) k = m := by
  unfold C.Mem.commitAdd C.Mem.commit; split <;> rfl

/-- The offset of an initialised subobject fits `ptrdiff_t`. -/
theorem off_small {m m' : C.Mem} (hw : C.MInv m) {c : C.Chunk} {al : Nat} {v : C.Val} {b : C.BlockId} {off : Nat}
    (h : m.Initialise c al (.blk b off .whole) v b off m') : off < 2 ^ 63 := by
  cases h with
  | mk hr _ _ =>
    cases hr with
    | blk hb _ _ hs =>
      have := block_size_le hw hb
      have hb' : C.Mem.addrBound = 2 ^ 47 := rfl
      omega

theorem eval_constOf_off {G : Cfg.Ctx} {ρ : Cfg.Temps} {off : Nat} (h : off < 2 ^ 63) :
    (constOf .b64 true (off : Int)).eval G ρ = some (.int off) := by
  simp only [constOf, Expr.eval, constVal, ite_true, Option.some.injEq, C.Val.int.injEq]
  rw [BitVec.toInt_ofInt]
  exact Int.bmod_eq_of_le (by simp [Bits.n] <;> omega) (by simp [Bits.n] <;> omega)

/-- **The C access of a slice-typed subobject** is related to the chunk
of its lowered type (`ChunkR`): the same chunk, but for `_Bool`'s
`.bool`, which initialises as the lowered unsigned byte. -/
theorem accessOf_slice {es : Array LeanCFrontend.Ast.EnumInfo} {vo : Bool} {ty : QualType} {t : Sty} {al : Nat} (hs : (Slice.QualType.sliceAt? es vo ty).isSome = true)
    (ht : styOf? es Target.x86_64_linux ty.ty = some t) (ha : C.alignOf Target.x86_64_linux es ty.ty = some al) :
    ∃ c, C.accessOf Target.x86_64_linux es ty = some (c, al) ∧ ChunkR c t := by
  obtain ⟨τ, hτ⟩ := Option.isSome_iff_exists.1 hs
  obtain ⟨t', qs, w, rfl, ⟨k, hk, rfl | ⟨en, rfl, hen⟩, rfl⟩ | ⟨q, τ', rfl, rfl⟩⟩ := sliceAt_shape hτ
  · change styOf? _ _ (.int k) = some t at ht
    by_cases hb : k = .bool
    · subst hb; rw [styOf_bool] at ht; cases ht
      refine ⟨.bool, ?_, .inr (.inl ⟨rfl, rfl⟩)⟩
      unfold C.accessOf; simp only [QualType.ty] at ha ⊢; rw [ha]; rfl
    rw [styOf?_int hk] at ht
    cases ht
    exact ⟨_, accessOf_int rfl (styOf?_int hk) hb ha, .refl _⟩
  · -- An enumerated type of the slice: as its compatible integer type.
    change styOf? _ _ (.enum en) = some t at ht
    rw [styOf?_enum_int hen, styOf?_int hk] at ht; cases ht
    simp only [QualType.ty] at ha
    rw [Frontend.Slice.accessOf_enum_slice hen]; rw [Frontend.Slice.alignOf_enum_slice hen] at ha
    exact ⟨_, accessOf_int rfl (styOf?_int hk) (Frontend.Slice.enumSliceKind?_ne_bool hen) ha, .refl _⟩
  · cases ht
    obtain ⟨qt, qq, qw⟩ := q
    unfold C.accessOf
    simp only [QualType.ty] at ha ⊢
    rw [ha]
    cases qt
    -- A pointer to a function (fn-ptr F3a): C's `fnPtr` chunk.
    case function f => exact ⟨_, rfl, .inr (.inr ⟨rfl, rfl⟩)⟩
    all_goals exact ⟨_, rfl, .inl rfl⟩

/-- **The C access of a subobject an initialiser's step matches**
(`initTy`): a chunk related to its lowered type's
(`ChunkR`): the same chunk, but for `_Bool`'s `.bool`, which
initialises as the lowered unsigned byte (`ChunkR.init_iff`), and a
pointer to a function's `.fnPtr`, the lowered pointer's marked access; a
floating one's is its format's (`flt_access`). -/
theorem accessOf_initTy {es : Array LeanCFrontend.Ast.EnumInfo} {fl : Bool} {ty : QualType} {t : Sty} {al : Nat} (hi : initTy es fl ty = true)
    (ht : styOf? es Target.x86_64_linux ty.ty fl = some t) (ha : C.alignOf Target.x86_64_linux es ty.ty = some al) :
    ∃ c, C.accessOf Target.x86_64_linux es ty = some (c, al) ∧ ChunkR c t := by
  have hsl : (Slice.QualType.sliceV? es ty).isSome = true →
      ∃ c, C.accessOf Target.x86_64_linux es ty = some (c, al) ∧ ChunkR c t := by
    intro hs
    obtain ⟨τ, hτ⟩ := Option.isSome_iff_exists.1 hs
    have ht' : styOf? es Target.x86_64_linux ty.ty = some t := by
      rwa [styOf?_sliceAtFl (vo := true) hτ, ← styOf?_sliceAt (vo := true) hτ] at ht
    exact accessOf_slice (vo := true) hs ht' ha
  cases fl
  · exact hsl hi
  · simp only [initTy, Bool.or_eq_true] at hi
    rcases hi with hs | hf
    · exact hsl hs
    · obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 hf
      obtain ⟨hq, -, -⟩ := Progress.flt?_inv hk
      exact ⟨_, flt_access hq ht ha, .refl _⟩

/-- An atomic type with an alignment (`atomicScalarOk`) has its base's
chunk, where the base has one (a bit-precise integer base has none). -/
theorem chunkOf_atomic_base {es : Array LeanCFrontend.Ast.EnumInfo} {b : CType} {sz al₀ al : Nat} {c : C.Chunk}
    (ha : C.alignOf Target.x86_64_linux es (.atomic b sz al₀) = some al) (hb : C.chunkOf Target.x86_64_linux es b = some c) :
    C.chunkOf Target.x86_64_linux es (.atomic b sz al₀) = some c := by
  simp only [C.alignOf, C.scalarAlign] at ha
  split at ha
  · rename_i hok
    cases b with
    | int k => cases k <;> simp_all [C.chunkOf]
    | pointer q =>
      obtain ⟨qt, qq, qw⟩ := q
      cases qt <;> simp_all [C.chunkOf, C.atomicScalarOk]
    | float k => simp_all [C.chunkOf]
    | _ => simp [C.atomicScalarOk] at hok
  · cases ha

/-- **The C access of a subobject an initialiser's step matches**, of
a type `initTy` admits at its non-atomic view (`Frontend.Typed.atomBase`), whose
non-atomic type lowers (`styOf?`) and which has an alignment (for an
`_Atomic` type, the atomic type's, which a size other than its base's
lacks): an `_Atomic` subobject is accessed at its base's chunk
(`C.chunkOf`), at the atomic type's alignment. -/
theorem accessOf_initTyA {es : Array LeanCFrontend.Ast.EnumInfo} {fl : Bool} {ty : QualType} {t : Sty} {al : Nat}
    (hi : initTy es fl (Frontend.Typed.atomBase ty) = true)
    (ht : styOf? es Target.x86_64_linux ty.ty.nonAtomic fl = some t) (ha : C.alignOf Target.x86_64_linux es ty.ty = some al) :
    ∃ c, C.accessOf Target.x86_64_linux es ty = some (c, al) ∧ ChunkR c t := by
  obtain ⟨τ, qs, w⟩ := ty
  cases τ with
  | atomic b sz al₀ =>
    have hab : ∃ al', C.alignOf Target.x86_64_linux es b = some al' := by
      simp only [QualType.ty, C.alignOf, C.scalarAlign] at ha
      split at ha
      · rename_i hok
        cases b <;> simp_all [C.alignOf, C.scalarAlign, C.atomicScalarOk]
        exact Option.isSome_iff_exists.mp hok.1
      · cases ha
    obtain ⟨al', hab⟩ := hab
    obtain ⟨c, hc, hcr⟩ := accessOf_initTy (ty := ⟨b, qs, w⟩) hi ht hab
    refine ⟨c, ?_, hcr⟩
    have hc' : C.chunkOf Target.x86_64_linux es b = some c := by
      simp only [C.accessOf, QualType.ty] at hc; split at hc
      · cases hc; assumption
      · cases hc
    simp only [QualType.ty] at ha
    simp only [C.accessOf, QualType.ty, chunkOf_atomic_base ha hc', ha]
  | _ => exact accessOf_initTy hi ht ha

/-- **The type of a volatile subobject an initialiser's step matches**
(`initTy`) is a slice type (`sliceV?`: a volatile floating type is not
`flt?`'s), so an integer, enumerated or pointer type: not `_Atomic`, which discharges
the non-atomic type equality between `C.Step.initVol`'s event type
(`ty.ty.nonAtomic`) and the type of the shared store half
(`vstore_half`), and of a lowered type the volatile store admits
(`volOk`). -/
theorem initTy_vol {es : Array LeanCFrontend.Ast.EnumInfo} {fl : Bool} {ty : QualType} {t : Sty} (hsl : initTy es fl ty = true) (hv : ty.quals.volatile = true)
    (hst : styOf? es Target.x86_64_linux ty.ty fl = some t) : ty.ty.nonAtomic = ty.ty ∧ volOk t .plain = true := by
  have hs : (Slice.QualType.sliceV? es ty).isSome = true := by
    cases fl
    · exact hsl
    · simp only [initTy, Bool.or_eq_true] at hsl
      rcases hsl with h | h
      · exact h
      · obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 h
        obtain ⟨-, -, hq⟩ := Progress.flt?_inv hk
        rw [hv] at hq; cases hq
  obtain ⟨τ, hτ⟩ := Option.isSome_iff_exists.1 hs
  have h2 := styOf?_sliceAtFl (vo := true) (fl := fl) hτ
  rw [hst] at h2; cases h2
  obtain ⟨t', qs, w, rfl, ⟨k, -, rfl | ⟨en, rfl, -⟩, rfl⟩ | ⟨q, τ', rfl, rfl⟩⟩ := sliceAt_shape (vo := true) hτ
  · exact ⟨rfl, by simp [sty, volOk]⟩
  · exact ⟨rfl, by simp [sty, volOk]⟩
  · exact ⟨rfl, rfl⟩

/-! ### The lowered address and store -/

section
variable {G : Cfg.Ctx} {ρ : Cfg.Temps}

/-- The initialising store, from the temporaries `ρ` and the lowered
memory `mL`, reaches C's memory after its initialisation. -/
theorem zeroRun_init {mL m m' : C.Mem} {t : Sty} {v : Expr t} {addr : Expr .ptr} {al : Nat} {x : C.Val}
    {b : C.BlockId} {off : Nat} {s : SlotId} (hsb : G.slot s = some b) (hm : MemEq m mL)
    (ha : addr.eval G ρ = some (.ptr (.blk b off .whole)))
    (hv : v.eval G ρ = some x) (hI : m.Initialise (Cfg.chunkOf t) al (.blk b off .whole) x b off m') (hnv : LocalNoVol m b) :
    ZeroRun G ρ mL [.instr (.init addr v al)] m' := by
  obtain ⟨hI', hm'⟩ := initialise_memEq hm hI
  refine .step rfl rfl rfl ⟨_, _, .init ha hv hI' hsb ((hnv.of_blocks hm.blocks.symm).hit _ _)⟩ fun ρ' mL' hs => ?_
  cases hs with
  | init ha' hv' hI'' _ _ =>
    rw [ha] at ha'; cases ha'
    rw [hv] at hv'; cases hv'
    obtain ⟨-, -, rfl⟩ := initialise_det hI' hI''
    exact .done hm'

/-- **The address and the initialising store of a subobject** reach C's
memory after its initialisation, from the temporaries `ρ` (the value `v`
reading below the address's temporaries) and the lowered memory `mL`. -/
theorem zeroRun_offInit {mL m m' : C.Mem} (hw : C.MInv m) {s : SlotId} {off n : Nat} {co : List St}
    {addr : Expr .ptr} {n₁ : Nat} (ho : OffR (.slot s) off n co addr n₁) {b : C.BlockId} (hb : G.slot s = some b)
    {t : Sty} {v : Expr t} {al : Nat} {x : C.Val} (hm : MemEq m mL) (hr : ReadsBelow n v)
    (hv : v.eval G ρ = some x) (hI : m.Initialise (Cfg.chunkOf t) al (.blk b off .whole) x b off m') (hnv : LocalNoVol m b) :
    ZeroRun G ρ mL (co ++ [.instr (.init addr v al)]) m' := by
  have hs : (Expr.slot s).eval G ρ = some (.ptr (.blk b 0 .whole)) := by simp [Expr.eval, hb]
  cases ho with
  | zero => exact zeroRun_init hb hm hs hv hI hnv
  | pos hoff =>
    have hsm := off_small hw hI
    have hpa' : mL.PtrAdd (mL.norm (.blk b 0 .whole)) ((off : Int) * 1) (.blk b off .whole) := by
      simpa [C.Mem.norm] using ptrAdd_of_initialise (initialise_memEq hm hI).1
    refine .step rfl rfl rfl ⟨_, _, .ptrAdd hs (eval_constOf_off hsm) (fun _ h => by cases h) hpa'⟩ fun ρ' mL' hst => ?_
    cases hst with
    | ptrAdd hs' hk' _ hpa'' =>
      rw [hs] at hs'; cases hs'
      rw [eval_constOf_off hsm] at hk'; cases hk'
      cases ptrAdd_det hpa' hpa''
      rw [commitAdd_blk]
      have hag : AgreeBelow n ρ (ρ.set ⟨.ptr, ⟨n⟩⟩ (.ptr (.blk b off .whole))) := agree_set (Nat.le_refl _) _
      exact zeroRun_init hb hm eval_temp_set (by rw [← eval_agree hag _ hr]; exact hv) hI hnv

end

/-! ### The initialiser's step -/

variable {ps : List Program} [Profiles ps] {us : List Lc.Unit} {E : C.EnvSpec} {log : List C.Event} {fl : Bool}

/-- **The volatile initialisation of a subobject** (S1, iii-2d-2c), once
C has caught up on its value `x` (`hss`) and the lowered code is at its
`vstore` of `v` to the subobject's address: the target's step
(`Lc.Step.vol`) is C's `C.Step.initVol` with the same event, the C
memory being the target's but for `extCalls` (`vstore_half`, the store
half shared with the assignment, at `ty.ty.nonAtomic`, which is `ty.ty`,
`initTy_vol`), and the states then match at the object's remaining
steps (`StRAt.init`); or C's initialisation is undefined: its value has
no event value (`C.Step.initVolUB`). When the target's store has no step
(`Lc.Step.volUB`), C's is undefined too (`initUB`, `initVolUB`): where C
initialises, reveals and has an event value, the lowered store, whose
bytes are writable (`hwr`), does as well (`vstore_of_volAbi`). -/
theorem initVol_step {i S K a' stk' m' a stk m P X l t'} {s₀ : C.State × List C.Event}
    {x : C.Val} {fp : C.Footprint} {b : C.BlockId} {off : Nat} {ty : QualType} {s : SlotId} {t : Sty} {al : Nat}
    {c : C.Chunk} {addr : Expr .ptr} {v : Expr t} {ty₀ : QualType} {rest : List InitStep} {n₂ : Nat}
    {sts : List St} {n₃ : Nat} {k' : C.Cont} {L : List St} {B : Lc.Cont}
    (hx : ExprAtAt fl ps us i S K a' stk' m' a stk m P X (.init b off ty)) (hnc : NotCall S) (hns : NoStutter S K)
    (hss : Star (C.openLTS (srcL ps) E) s₀ [] (.expr (.val x fp) (.init b off ty) (.initRest b ty₀ rest k') a stk m, log))
    (hvol : ty.quals.volatile = true) (hb : (a'.ctx us).slot s = some b)
    (hacc : C.accessOf (srcL ps).target ((srcL ps).enums a.unit) ty = some (c, al)) (hcr : ChunkR c t)
    (hst' : styOf? ((srcL ps).enums a.unit) Target.x86_64_linux ty.ty fl = some t)
    (hsl : initTy ((srcL ps).enums a.unit) fl ty = true)
    (hp : addr.eval (a'.ctx us) a'.temps = some (.ptr (.blk b off .whole)))
    (hv : v.eval (a'.ctx us) a'.temps = some x) (his : LowIsAt fl X s ty₀ rest n₂ sts n₃) (hk : LowKAt fl X k' L B)
    (hT : (cfg S K).1 = .instr (.vstore addr v al) :: (sts.flatMap flatS ++ L)) (hB : (cfg S K).2 = B)
    (hwr : ∀ blk, m.blocks b = some blk → blk.WritableBytes off c.size)
    (hst : Lc.Step us E log (.stmt S K a' stk' m') l t') :
    ReachAt fl (exprMatchAt fl us) ps us E i s₀ l t' := by
  obtain ⟨hτ, hkd⟩ := initTy_vol hsl hvol hst'
  have hs' : styOf? ((srcL ps).enums a.unit) (srcL ps).target ty.ty.nonAtomic fl = some t := by rw [hτ]; exact hst'
  have hcx : ¬ C.IsCplx (srcL ps).target ty.ty := hτ ▸ volOk_notCplx hs' hkd
  obtain ⟨rfl, hK₁⟩ := cfg_consD hT hns
  have hKB : (kflat K).2 = B := by simpa [cfg, flatS] using hB
  rcases lcStep_vol rfl rfl hst with ⟨ev, ρ', mL', hvi, rfl, rfl⟩ | ⟨hnv, rfl, rfl⟩
  · obtain ⟨hvi', hmem'⟩ := hvi.memEq hx.mem
    obtain ⟨rfl, b', off', m₁, base, m₂, bits, hsto, hr, rfl, habi, hback⟩ :=
      vstore_half (es := (srcL ps).enums a.unit) hcr hs' hkd hp hv hvi'
    obtain ⟨rfl, rfl⟩ := store_blk hsto
    have hI := store_initialise hsto
    by_cases hd : VolDef m₂ t x
    · have hcs : (C.openLTS (srcL ps) E).step
          (.expr (.val x fp) (.init b' off' ty) (.initRest b' ty₀ rest k') a stk m, log)
          (some (.vol true (base + off') (.mk t.width bits)))
          (.stmt .null (.initRest b' ty₀ rest k') a (C.recordEv stk (.vol true (base + off') (.mk t.width bits)))
            (mL'.withExt m.extCalls), log ++ [.vol true (base + off') (.mk t.width bits)]) :=
        ⟨C.Step.initVol hacc hvol hI hr (habi hd), by simp⟩
      refine .inr ⟨meas .skip K, _, .inl (by simpa using Star.trans_plus hss (Plus.step hcs (.refl _))), .inl ?_⟩
      exact .stmt (hx.stepActNC hnc hst) hx.ctx hx.vars
        (.init hb his hk (by simp [cfg, flatS, hK₁, hKB]) hmem') (Nat.le_refl _) (hx.stk.recordEv _) (hx.dst.recordEv _)
    · refine .inl ⟨(.wrong, log), hss.trans (cstep_plusD (.initVolUB hacc hvol hcx ?_)).star, .inl trivial⟩
      rintro ⟨m₁', base', m₂', m₃', av, hI', hr', ha⟩
      obtain ⟨-, -, rfl⟩ := initialise_det hI hI'
      exact hd (hback _ _ _ _ hr' ha)
  · by_cases hI : ∃ m₁, m.Initialise c al (.blk b off .whole) x b off m₁
    · obtain ⟨m₁, hI⟩ := hI
      refine .inl ⟨(.wrong, log), hss.trans (cstep_plusD (.initVolUB hacc hvol hcx ?_)).star, .inl trivial⟩
      rintro ⟨m₁', base, m₂, m₃, av, hI', hr, ha⟩
      obtain ⟨-, -, rfl⟩ := initialise_det hI hI'
      obtain ⟨ev, ρ', mL', hvs⟩ := vstore_of_volAbi hcr hs' hkd hp hv (initialise_store hI hwr) hr ha
      exact hnv ⟨_, _, _, (hvs.memEq hx.mem.symm).1⟩
    · exact .inl ⟨(.wrong, log), hss.trans (cstep_plusD (.initUB hacc hI)).star, .inl trivial⟩

/-- **The step of a volatile initialiser between its address and its
store** (`InitVolMAt`): `initVol_step` from the state itself. -/
theorem initVolM_step {am : Bool} {vo : Bool} (hS : SettingAt ⟨fl, vo, false, am, false⟩ ps us bf) {i S K a' stk' m' e c k a stk m P X l t'}
    (hx : ExprAtAt fl ps us i S K a' stk' m' a stk m P X c) (hinv : InvAt ⟨fl, vo, false, am, false⟩ ps (.expr e c k a stk m) bf)
    (hnc : NotCall S) (hns : NoStutter S K) (h : InitVolMAt fl us X e c k m m' (cfg S K).1 (cfg S K).2 a')
    (hst : Lc.Step us E log (.stmt S K a' stk' m') l t') :
    ReachAt fl (exprMatchAt fl us) ps us E i (.expr e c k a stk m, log) l t' := by
  obtain ⟨x, fp, b, off, ty, s, t, al, addr, v, ty₀, rest, n, sts, n₁, k', L, rfl, rfl, rfl, hvol, hb, hst', hal, hsl,
    hp, hv, his, hk, hT, -⟩ := h
  have hA := hx.act.atomR hS.lower
  rw [← hx.ctx] at hA
  rw [← hA.enums] at hal hsl hst'
  obtain ⟨ch, hacc, hcr⟩ := accessOf_initTy hsl (hA.T ▸ hst') (hA.T ▸ hal)
  exact initVol_step hx hnc hns (.refl _) hvol hb hacc hcr (hA.T ▸ hst') hsl hp hv his hk hT rfl
    (fun blk hblk => InvAt.initWritable hS.novol hinv hvol blk hblk ch.size) hst

/-- **An initialiser whose value's code has run**, after C's catch-up
(or C goes wrong on the way). For a subobject that is not volatile, C
initialises it and hands off to the statements, the target's `init` and
any address calculation still to run (`StRAt.zero`), or the
initialisation is undefined (`initUB`). For a volatile one, whose store
is a `vstore` (`initInstr`): if `Initialise` fails, C's initialisation
is undefined (`initUB`); otherwise, at offset `0` the target's step is
the `vstore` (`initVol_step`), and at a nonzero offset it is the
address's silent `ptrAdd`, after which C waits for the `vstore`
(`InitVolMAt`). -/
theorem done_init {am : Bool} {vo : Bool} (hS : SettingAt ⟨fl, vo, false, am, false⟩ ps us bf) {i S K a' stk' m' e k a stk m P X n t v n' l t'}
    {b : C.BlockId} {off : Nat} {ty : QualType} {s : SlotId} {al : Nat} {co : List St} {addr : Expr .ptr}
    {n₁ : Nat} {ty₀ : QualType} {rest : List InitStep} {n₂ : Nat} {sts : List St} {n₃ : Nat} {k' : C.Cont}
    {L : List St} {B : Lc.Cont}
    (hx : ExprAtAt fl ps us i S K a' stk' m' a stk m P X (.init b off ty)) (hinv : InvAt ⟨fl, vo, false, am, false⟩ ps (.expr e (.init b off ty) k a stk m) bf)
    (hnc : NotCall S) (hns : NoStutter S K)
    (hmr : MRAt X.E (a'.ctx us) a'.temps m fl e n [] (some ⟨t, v⟩) n')
    (hb : (a'.ctx us).slot s = some b) (hst : styOf? X.E.P.enums X.E.T ty.ty.nonAtomic fl = some t) (hal : C.alignOf X.E.T X.E.P.enums ty.ty = some al)
    (ho : OffR (.slot s) off n' co addr n₁) (his : LowIsAt fl X s ty₀ rest n₂ sts n₃) (hk : LowKAt fl X k' L B)
    (hsl : initTy X.E.P.enums fl (Frontend.Typed.atomBase ty) = true) (hav : ty.ty.isAtomic = true → ty.quals.volatile = false)
    (hkk : k = .initRest b ty₀ rest k')
    (hT : (cfg S K).1 = co ++ [.instr (initInstr addr v al ty.quals.volatile)] ++ (sts.flatMap flatS ++ L))
    (hB : (cfg S K).2 = B) (hlst : Lc.Step us E log (.stmt S K a' stk' m') l t') :
    StepOutAt fl ps us E i e (.init b off ty) k a stk m log S K a' stk' m' l t' := by
  subst hkk
  have hA := hx.act.atomR hS.lower
  rw [← hx.ctx] at hA
  have hal' := hal
  have hslX := hsl
  have hstX := hst
  rw [← hA.enums] at hal hsl hst
  obtain ⟨c, hacc, hcr⟩ := accessOf_initTyA hsl (hA.T ▸ hst) (hA.T ▸ hal)
  have hw : C.MInv m := hinv.sinv.1.1
  have hrv : ReadsBelow n' v := (MRAt.bounds hmr).2.2 _ rfl
  rcases CU.run (E := E) (K := fun x => x) IsCtx.id (c := .init b off ty) (kk := .initRest b ty₀ rest k')
    (stk := stk) (log := log) (done_cuD hS hx hinv hmr) with ⟨x, fp, hv, hs⟩ | hbad
  rotate_left
  · exact .inl (.inl hbad)
  cases hvol : ty.quals.volatile
  · simp only [hvol, initInstr, Bool.false_eq_true, ↓reduceIte] at hT
    by_cases hI : ∃ m'', m.Initialise (Cfg.chunkOf t) al (.blk b off .whole) x b off m''
    · obtain ⟨m'', hI⟩ := hI
      refine .inr ⟨_, hs.trans (cstep_plusD (.initV hacc hvol (hcr.init_iff.2 hI))).star,
        .stmt hx.act hx.ctx hx.vars (.zero hb his hk ?_ (zeroRun_offInit hw ho hb hx.mem hrv hv.1 hI (hinv.initNoVol hS.novol hvol))) hx.meas
          hx.stk hx.dst, ⟨_, _, _, _, _, rfl⟩, ?_⟩
      · exact Prod.ext (by rw [hT]; simp) hB
      · simp [CMeas, cMeas]
    · exact .inl (.inl ⟨(.wrong, log), hs.trans (cstep_plusD (.initUB hacc fun ⟨m'', h⟩ => hI ⟨m'', hcr.init_iff.1 h⟩)).star, .inl trivial⟩)
  · simp only [hvol, initInstr, ↓reduceIte] at hT
    -- A volatile subobject is not `_Atomic` (`hav`): its view is itself.
    have hna : ty.ty.isAtomic = false := by
      cases h : ty.ty.isAtomic
      · rfl
      · simp [hav h] at hvol
    simp only [Frontend.Typed.atomBase, qual_nonAtomic hna] at hsl hslX
    rw [nonAtomic_eq hna] at hst hstX
    have hwr : ∀ blk, m.blocks b = some blk → blk.WritableBytes off c.size :=
      fun blk hblk => InvAt.initWritable hS.novol hinv hvol blk hblk c.size
    have hst₀ : styOf? ((srcL ps).enums a.unit) Target.x86_64_linux ty.ty fl = some t := hA.T ▸ hst
    by_cases hI : ∃ m'', m.Initialise c al (.blk b off .whole) x b off m''
    rotate_left
    · exact .inl (.inl ⟨(.wrong, log), hs.trans (cstep_plusD (.initUB hacc hI)).star, .inl trivial⟩)
    obtain ⟨m'', hI⟩ := hI
    cases ho with
    | zero =>
      have hp : (Expr.slot s).eval (a'.ctx us) a'.temps = some (.ptr (.blk b 0 .whole)) := by simp [Expr.eval, hb]
      exact .inl (initVol_step hx hnc hns hs hvol hb hacc hcr hst₀ hsl hp hv.1 his hk (by simpa using hT) hB hwr hlst)
    | pos hoff =>
      obtain ⟨rfl, hK₁⟩ := cfg_consD (by simpa using hT) hns
      have hsm := off_small hw hI
      have hs0 : (Expr.slot s).eval (a'.ctx us) a'.temps = some (.ptr (.blk b 0 .whole)) := by simp [Expr.eval, hb]
      have hpa' : m'.PtrAdd (m'.norm (.blk b 0 .whole)) ((off : Int) * 1) (.blk b off .whole) := by
        simpa [C.Mem.norm] using ptrAdd_of_initialise (initialise_memEq hx.mem hI).1
      have hagv : ∀ ρ'', AgreeBelow n' a'.temps ρ'' → v.eval (a'.ctx us) ρ'' = some x := fun ρ'' hag => by
        rw [← eval_agree hag _ hrv]; exact hv.1
      have hlst₀ := hlst
      cases hlst with
      | instr h =>
        cases h with
        | ptrAdd hs' hk' _ hpa'' =>
          rw [hs0] at hs'; cases hs'
          rw [eval_constOf_off hsm] at hk'; cases hk'
          cases ptrAdd_det hpa' hpa''
          rw [commitAdd_blk]
          refine .inl (.inr ⟨meas .skip K, _, .inr ⟨hs, ?_⟩, .inl ?_⟩)
          · have := hx.meas; simp only [meas, stSize] at this ⊢; omega
          · refine .expr (hx.stepActNC hnc hlst₀) hx.ctx hx.vars
              (.inr (.inr ⟨x, fp, b, off, ty, s, t, al, .temp ⟨n'⟩, v, ty₀, rest, n₂, sts, n₃, k', L, rfl, rfl, rfl,
                hvol, hb, hstX, hal', hslX, eval_temp_set, hagv _ (agree_set (Nat.le_refl _) _), his,
                by subst hB; simpa [cfg, flatS] using hk, by simp [cfg, flatS, hK₁], hx.mem⟩)) (Nat.le_refl _) hx.stk hx.dst hx.retRes
      | instrUB _ _ hno =>
        exact absurd ⟨_, _, .ptrAdd hs0 (eval_constOf_off hsm) (fun _ h => by cases h) hpa'⟩ hno
      | vaArgPlacedUB hva => simp [Instr.isVaArg] at hva
      | call h => cases h
      | callUB h => cases h
      | vol hv' => cases hv'
      | atomVol hv' => cases hv'
      | volUB hv' => cases hv'

end VerifiedCC.Proof.Lower
