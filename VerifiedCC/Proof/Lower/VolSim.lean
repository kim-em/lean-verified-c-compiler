/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.ExprExt

/-!
# The volatile accesses of the lowered code, against C's

Volatile part (c), c-2a-iii-2: a volatile load or store of the lowered
code (`VolInstrStep.load`, `.store`) is matched by C's `VolStep.load`,
`.store`, with the same event. This file has the instruction-level
facts, which use no typing:

* `VolInstrStep.ext`, `VolInstrStep.memEq`: no volatile access reads the
  memory's `extCalls`, so the lowered memory's step is one from the C
  memory equal to it but for them (`MemEq`), with the same event;
* `volAbi_of_volVal`, `volVal_of_volAbi`: the event value of `VolVal`
  (Lc) is `C.VolAbi`'s, at the types the lowering admits (`volOk`), and a
  value with no event value in C has `VolVal`'s `indet` case only;
* `vstore_half`, `vstore_of_volAbi`: the memory and event half of a
  lowered volatile store, shared by the assignment (`vstore_sim`) and
  the initialisation of a volatile subobject (`initVol_step`), and its
  converse;
* `vload_sim`, `vstore_sim`, `vload_bool_sim`: the lowered access is C's
  with the same event, or C's is undefined (`VolUBAt`, the premises of
  `C.Step.volUB`): its value has no event value, or C's side conditions
  fail, once the choices the lowered access made are fixed in advance
  (`loadV_placed`); a `_Bool` read of a byte above 1 is undefined too.

Owner: lane A (`Lower.correct`).
-/

namespace VerifiedCC.Proof.Lower

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.IR VerifiedCC.Compile VerifiedCC.Compile.Lower
open VerifiedCC.C.Mem

theorem volDef_ext (m : C.Mem) (d) (t : Sty) (v : C.Val) : VolDef (m.withExt d) t v ↔ VolDef m t v := by
  cases t <;> cases v <;> (try rename_i f; cases f) <;> rfl

/-- **A volatile event value with other external definitions.** -/
theorem _root_.VerifiedCC.IR.VolVal.ext {m m' : C.Mem} {t : Sty} {v : C.Val} {x : BitVec t.width} (d)
    (h : VolVal m t v m' x) : VolVal (m.withExt d) t v (m'.withExt d) x := by
  cases h with
  | int => exact .int
  | ptr h1 h2 h3 => exact .ptr h1 (h2.ext d) h3
  | f32 => exact .f32
  | f64 => exact .f64
  | indet h => exact .indet (by rwa [volDef_ext])

/-- **A volatile access's step with other external definitions**, with
the same event. -/
theorem _root_.VerifiedCC.IR.VolInstrStep.ext {G : Cfg.Ctx} {ρ ρ' : Cfg.Temps} {i : Instr} {m m' : C.Mem}
    {ev : C.Event} (d) (h : VolInstrStep G ρ i m ev ρ' m') :
    VolInstrStep G ρ i (m.withExt d) ev ρ' (m'.withExt d) := by
  cases h with
  | load h0 h1 h2 h3 h4 => exact .load h0 h1 (h2.ext d) (h3.ext d) (h4.ext d)
  | store h1 h2 h3 h4 h5 => exact .store h1 h2 (h3.ext d) (h4.ext d) (h5.ext d)

/-- The lowered memory's volatile access, from the C memory equal to it
but for `extCalls`, with the same event. -/
theorem _root_.VerifiedCC.IR.VolInstrStep.memEq {G : Cfg.Ctx} {ρ ρ' : Cfg.Temps} {i : Instr} {mC mL mL' : C.Mem}
    {ev : C.Event} (hm : MemEq mC mL) (h : VolInstrStep G ρ i mL ev ρ' mL') :
    VolInstrStep G ρ i mC ev ρ' (mL'.withExt mC.extCalls) ∧ MemEq (mL'.withExt mC.extCalls) mL' := by
  refine ⟨?_, MemEq.of_withExt _ _ _⟩
  have := h.ext mC.extCalls
  rwa [← hm.eq_withExt] at this

/-! ### The event's value -/

/-- `styOf?` of an integer or pointer type is the same at either flag. -/
theorem styOf?_scalar_fl {es : Array EnumInfo} {T : Target} {τ : CType} {fl : Bool} {t : Sty} (h : styOf? es T τ fl = some t)
    (hf : ∀ f, t ≠ .flt f) : styOf? es T τ = some t := by
  cases fl
  · exact h
  · cases τ <;> simp only [styOf?] at h ⊢ <;> try exact h
    all_goals first
      | (rename_i k; cases k <;> exact h)
      | (exfalso; rename_i k; cases hk : C.fltFmt T k <;> simp [hk] at h; exact hf _ h.symm)
      | skip

/-- The C type of a volatile access the lowering admits (`volOk`): an
integer type of the lowering's (`_Bool` included), an enumerated type of
the slice as its compatible one (docs/design/ENUMS.md E3-i), or a pointer
type. -/
theorem volOk_cases {T : Target} {es : Array LeanCFrontend.Ast.EnumInfo} {τ : CType} {fl : Bool} {t : Sty} {k : LoadKind} (hs : styOf? es T τ fl = some t)
    (hk : volOk t k = true) :
    (∃ ik w s, (τ = .int ik ∨ ∃ e, τ = .enum e ∧ Frontend.Slice.enumSliceKind? es e = some ik) ∧ t = .int w s ∧
      C.scalarSize T #[] (.int ik) = some (T.intLayout ik).size ∧
      w.n = 8 * (T.intLayout ik).size) ∨ (∃ q, τ = .pointer q ∧ t = .ptr) := by
  have hf : ∀ f, t ≠ .flt f := by rintro f rfl; simp [volOk] at hk
  have hs' := styOf?_scalar_fl hs hf
  have hint : ∀ ik, styOf? es T (.int ik) = some t → ∃ w s, t = .int w s ∧ w.n = 8 * (T.intLayout ik).size := by
    intro ik hs'
    cases t with
    | int w s => obtain ⟨-, h2, -⟩ := styOf_int_size hs'; exact ⟨w, s, rfl, h2⟩
    | ptr => exfalso; cases ik <;> simp [styOf?] at hs' <;> (try split at hs') <;> simp_all [Option.map_eq_some_iff]
    | flt f => exact absurd rfl (hf f)
  cases τ with
  | int ik => obtain ⟨w, s, rfl, h2⟩ := hint ik hs'; exact .inl ⟨ik, w, s, .inl rfl, rfl, rfl, h2⟩
  | enum e =>
    obtain ⟨info, -, -, he, h⟩ := styOf?_enum_inv hs'
    obtain ⟨w, s, rfl, h2⟩ := hint _ h
    exact .inl ⟨_, w, s, .inr ⟨e, rfl, he⟩, rfl, rfl, h2⟩
  | pointer q => simp only [styOf?] at hs'; cases hs'; exact .inr ⟨q, rfl, rfl⟩
  | _ => simp [styOf?] at hs'

/-- **An Lc event value of a defined value is C's** (`C.VolAbi`), at the
types the lowering admits. -/
theorem volAbi_of_volVal {T : Target} {es : Array LeanCFrontend.Ast.EnumInfo} {τ : CType} {fl : Bool} {t : Sty} {k : LoadKind} {m m' : C.Mem} {v : C.Val}
    {x : BitVec t.width} (hs : styOf? es T τ fl = some t) (hk : volOk t k = true) (hv : VolVal m t v m' x)
    (hd : VolDef m t v) : C.VolAbi T es m τ v m' (.mk t.width x) := by
  rcases volOk_cases hs hk with ⟨ik, w, s, hτ, rfl, hsz, hw⟩ | ⟨q, rfl, rfl⟩
  · cases hv with
    | int =>
      simp only [Sty.width]; rw [hw]
      rcases hτ with rfl | ⟨e, rfl, he⟩
      · exact .int hsz
      · exact .enum (Frontend.Slice.enumSliceKind?_enumKind he) (.int hsz)
    | indet h => exact absurd hd h
  · cases hv with
    | ptr h1 h2 h3 => exact .ptr h1 h2 h3
    | indet h => exact absurd hd h

/-- **A C event value is an Lc one**, of a defined value, with the same
bits, at the types the lowering admits. -/
theorem volVal_of_volAbi {T : Target} {es : Array LeanCFrontend.Ast.EnumInfo} {τ : CType} {fl : Bool} {t : Sty} {k : LoadKind} {m m' : C.Mem} {v : C.Val}
    {av : C.AbiVal} (hs : styOf? es T τ fl = some t) (hk : volOk t k = true) (h : C.VolAbi T es m τ v m' av) :
    VolDef m t v ∧ ∃ x : BitVec t.width, av = .mk t.width x ∧ VolVal m t v m' x := by
  rcases volOk_cases hs hk with ⟨ik, w, s, hτ, rfl, hsz, hw⟩ | ⟨q, rfl, rfl⟩
  · have hint : ∀ {av}, C.VolAbi T es m (.int ik) v m' av →
        VolDef m (.int w s) v ∧ ∃ x : BitVec (Sty.int w s).width, av = .mk (Sty.int w s).width x ∧ VolVal m (.int w s) v m' x := by
      intro av h
      cases h with
      | int hn =>
        rw [hsz] at hn; cases hn
        refine ⟨trivial, BitVec.ofInt w.n _, ?_, .int⟩
        simp only [Sty.width]; rw [hw]
    rcases hτ with rfl | ⟨e, rfl, he⟩
    · exact hint h
    · cases h with
      | enum hk' h' =>
        rw [Frontend.Slice.enumSliceKind?_enumKind he] at hk'; cases hk'
        exact hint h'
  · cases h with
    | ptr h1 h2 h3 => exact ⟨h1, _, rfl, .ptr h1 h2 h3⟩

/-! ### The accesses

An Lc volatile access from memory `m` is a C one from `m` with the same
event, given C's own side conditions (no unsettled side effect on the
object, `WriteClash`; for a store, `NoConflict`), when its value has an
event value (`VolDef`); otherwise the Lc step's value has none
(`VolVal.indet`), which the callers show undefined in C. Only the chunk
of the lowered type (`Cfg.chunkOf`), not `_Bool`'s, whose decoding a byte
load does not check. -/

section
variable {L : C.Linked} {a : C.Act} {G : Cfg.Ctx} {ρ ρ' : Cfg.Temps} {m m' : C.Mem} {ev : C.Event}

/-- **A volatile load of the lowered code is C's `VolStep.load`**, with
the same event, the temporary set to C's value and the same memory, or
its value has no event value. -/
theorem vload_volStep {fl : Bool} {e : Ast.Expr} {cst fe : Bool} {rp} {ty : QualType} {q : C.Ptr} {fp : C.Footprint}
    {t : Sty} {x : Temp t} {pa : Expr .ptr} {al : Nat}
    (hv : e.ty.quals.volatile = true) (hacc : C.accessOf L.target (L.enums a.unit) e.ty = some (Cfg.chunkOf t, al))
    (hs : styOf? (L.enums a.unit) L.target e.ty.ty fl = some t) (hk : volOk t (readKind L.target (L.enums a.unit) e.ty) = true)
    (hp : pa.eval G ρ = some (.ptr q))
    (h : VolInstrStep G ρ (.vload x pa al (readKind L.target (L.enums a.unit) e.ty)) m ev ρ' m') :
    ∃ b off m₁ v base m₂ bits, m.LoadV (Cfg.chunkOf t) al q b off m₁ v ∧ m₁.Reveal b m₂ base ∧
      VolVal m₂ t v m' bits ∧ ev = .vol false (base + off) (.mk t.width bits) ∧ ρ' = ρ.set ⟨_, x⟩ v ∧
      (VolDef m₂ t v →
        ¬ C.WriteClash fp ⟨false, b, off, (Cfg.chunkOf t).size, false, false, C.MemberRepr m b off e,
            C.touchKindAt m b off (Cfg.chunkOf t) e⟩ →
        C.VolStep L a (.op (.conv .lvalue e cst fe rp) ty [.loc q fp]) m ev
          (.val v (fp ++ [⟨false, b, off, (Cfg.chunkOf t).size, false, false, C.MemberRepr m b off e,
            C.touchKindAt m b off (Cfg.chunkOf t) e⟩])) m') := by
  cases h with
  | @load _ _ _ _ _ _ q' b off m₁ v base m₂ _ bits _ hp' hl hr hvv =>
    rw [hp] at hp'; cases hp'
    have hlv : m.LoadV (Cfg.chunkOf t) al q b off m₁ v := by
      cases t with
      | flt f => simp [volOk] at hk
      | ptr =>
        simp only [readKind, hacc, Cfg.chunkOf, C.Chunk.picks, C.Chunk.wide, ↓reduceIte] at hl
        exact hl
      | int w s =>
        simp only [Cfg.chunkOf] at hl hacc ⊢
        have hch : readKind L.target (L.enums a.unit) e.ty = .char := by
          cases w <;> simp [readKind, hacc, C.Chunk.picks, Bits.bytes, Bits.n]
        rw [hch] at hl; exact hl
    refine ⟨b, off, m₁, v, base, m₂, bits, hlv, hr, hvv, rfl, rfl, fun hd hwc => ?_⟩
    exact .load hv hacc hlv hwc hr (volAbi_of_volVal hs hk hvv hd)

/-- **A volatile store of the lowered code is C's `VolStep.store`**, with
the same event and memory, or its value has no event value. -/
theorem vstore_volStep {fl : Bool} {l r : Ast.Expr} {ty : QualType} {q : C.Ptr} {v : C.Val} {f₁ f₂ : C.Footprint}
    {t : Sty} {pa : Expr .ptr} {e : Expr t} {al : Nat} {c : C.Chunk}
    (hv : l.ty.quals.volatile = true) (hacc : C.accessOf L.target (L.enums a.unit) l.ty = some (c, al)) (hcr : ChunkR c t)
    (hs : styOf? (L.enums a.unit) L.target l.ty.ty fl = some t) (hk : volOk t (readKind L.target (L.enums a.unit) l.ty) = true)
    (hp : pa.eval G ρ = some (.ptr q)) (he : e.eval G ρ = some v)
    (h : VolInstrStep G ρ (.vstore pa e al) m ev ρ' m') :
    ρ' = ρ ∧ ∃ b off m₁ base m₂ bits, m.Store c al q v b off m₁ ∧ m₁.Reveal b m₂ base ∧
      VolVal m₂ t v m' bits ∧ ev = .vol true (base + off) (.mk t.width bits) ∧
      (VolDef m₂ t v → C.NoConflict [f₁, f₂] →
        ¬ C.WriteClash (f₁ ++ f₂) ⟨true, b, off, c.size, false, false, C.MemberRepr m b off l, C.touchKindAt m b off c l⟩ →
        C.VolStep L a (.op (.assign l r) ty [.loc q f₁, .val v f₂]) m ev
          (.val v (f₁ ++ f₂ ++ [⟨true, b, off, c.size, false, false, C.MemberRepr m b off l, C.touchKindAt m b off c l⟩])) m') := by
  cases h with
  | @store _ _ _ _ _ q' v' b off m₁ base m₂ _ bits hp' he' hst hr hvv =>
    rw [hp] at hp'; cases hp'
    rw [he] at he'; cases he'
    have hst' := hcr.store_iff.2 hst
    exact ⟨rfl, b, off, m₁, base, m₂, bits, hst', hr, hvv, rfl, fun hd hnc hwc =>
      .store hv hacc hnc hst' hwc hr (volAbi_of_volVal hs hk hvv hd)⟩

end

/-! ### Undefined accesses

Where the Lc access's value has no event value (`VolVal.indet`), or C's
side conditions fail (`WriteClash`, `NoConflict`), C's access is
undefined (`C.Step.volUB`): once the choices the Lc access made are
fixed in advance (`loadV_placed`: the addresses its read revealed, or the
byte it picked), C's access has the same result, so no event value
either. A reveal changes no block's size or liveness, so not `VolDef`. -/

/-- A block update that keeps the block's size and liveness keeps `norm`. -/
theorem norm_update_same (m : C.Mem) {b : C.BlockId} {blk B : C.Block} (hb : m.blocks b = some blk)
    (hs : B.size = blk.size) (ha : B.alive = blk.alive) (q : C.Ptr) : (m.update b B).norm q = m.norm q := by
  have hs' : ∀ b', (m.update b B).blockSize b' = m.blockSize b' := fun b' => by
    by_cases e : b' = b
    · subst e; simp only [blockSize, CStep.update_blocks, ↓reduceIte, hb, hs]
    · simp only [blockSize, CStep.update_blocks, e, ↓reduceIte]
  have ha' : ∀ b', (m.update b B).aliveB b' = m.aliveB b' := fun b' => by
    by_cases e : b' = b
    · subst e; simp only [aliveB, CStep.update_blocks, ↓reduceIte, hb, ha]
    · simp only [aliveB, CStep.update_blocks, e, ↓reduceIte]
  cases q with
  | amb b₁ b₂ i =>
    simp only [norm, hs', ha']
    rfl
  | _ => rfl

theorem livePtr_update_same (m : C.Mem) {b : C.BlockId} {blk B : C.Block} (hb : m.blocks b = some blk)
    (ha : B.alive = blk.alive) (q : C.Ptr) : (m.update b B).LivePtr q ↔ m.LivePtr q := by
  have hl : ∀ b', (m.update b B).isAlive b' ↔ m.isAlive b' := fun b' => by
    by_cases e : b' = b
    · subst e; simp only [isAlive, CStep.update_blocks, ↓reduceIte, hb, Option.some.injEq, exists_eq_left', ha]
    · simp only [isAlive, CStep.update_blocks, e, ↓reduceIte]
  cases q <;> simp only [LivePtr, hl]

/-- **A reveal keeps `VolDef`.** -/
theorem reveal_volDef {m m' : C.Mem} {b : C.BlockId} {a : Nat} (h : m.Reveal b m' a) (t : Sty) (v : C.Val) :
    VolDef m' t v ↔ VolDef m t v := by
  cases h with
  | known => exact Iff.rfl
  | @fresh blk a hb _ _ _ =>
    cases t with
    | int => cases v <;> exact Iff.rfl
    | flt f => cases f <;> cases v <;> exact Iff.rfl
    | ptr =>
    cases v <;> try exact Iff.rfl
    show C.Mem.LivePtr _ _ ↔ C.Mem.LivePtr _ _
    rw [norm_update_same (B := { blk with addr := some a }) _ hb rfl rfl]
    exact livePtr_update_same (B := { blk with addr := some a }) _ hb rfl _

/-- C's volatile access `r` is undefined from `m` (`C.Step.volUB`'s
premises but the context): a volatile access (`VolRedex`) with no step
once some choices are fixed (`RevealPick`). -/
def VolUBAt (L : C.Linked) (a : C.Act) (r : C.RExpr) (m : C.Mem) : Prop :=
  C.VolRedex L.target (L.enums a.unit) r ∧ ∃ m₁, C.RevealPick L.target (L.enums a.unit) r m m₁ ∧ ¬ ∃ ev r' m', C.VolStep L a r m₁ ev r' m'

/-- A type the lowering admits for a volatile access (`volOk`) is no
complex type. -/
theorem volOk_notCplx {es : Array EnumInfo} {T : Target} {τ : CType} {fl : Bool} {t : Sty} {k : LoadKind} (hs : styOf? es T τ fl = some t)
    (hk : volOk t k = true) : ¬ C.IsCplx T τ := by
  rcases volOk_cases hs hk with ⟨_, _, _, rfl | ⟨_, rfl, -⟩, -⟩ | ⟨_, rfl, -⟩ <;> exact id

section
variable {L : C.Linked} {a : C.Act} {m : C.Mem}

/-- A volatile load undefined in C, from a memory `m₃` its choices are
fixed in where no load result has an event value with no clash. -/
theorem volUB_load {e : Ast.Expr} {cst fe : Bool} {rp} {ty : QualType} {q : C.Ptr} {fp : C.Footprint}
    {c : C.Chunk} {al : Nat} {m₃ : C.Mem}
    (hv : e.ty.quals.volatile = true) (hacc : C.accessOf L.target (L.enums a.unit) e.ty = some (c, al))
    (hcx : ¬ C.IsCplx L.target e.ty.ty)
    (hrp : C.RevealPick L.target (L.enums a.unit) (.op (.conv .lvalue e cst fe rp) ty [.loc q fp]) m m₃)
    (hno : ∀ b off m₁ v m₄ base m₅ av, m₃.LoadV c al q b off m₁ v →
      ¬ C.WriteClash fp ⟨false, b, off, c.size, false, false, C.MemberRepr m₃ b off e, C.touchKindAt m₃ b off c e⟩ →
      m₁.Reveal b m₄ base → C.VolAbi L.target (L.enums a.unit) m₄ e.ty.ty v m₅ av → False) :
    VolUBAt L a (.op (.conv .lvalue e cst fe rp) ty [.loc q fp]) m :=
  ⟨⟨hv, by rw [hacc]; rfl, hcx⟩, m₃, hrp, fun ⟨_, _, _, h⟩ => by
    cases h with
    | load _ hacc' hl hwc hr ha =>
      rw [hacc] at hacc'; cases hacc'; exact hno _ _ _ _ _ _ _ _ hl hwc hr ha⟩

/-- A volatile store undefined in C, from `m` itself. -/
theorem volUB_store {l r : Ast.Expr} {ty : QualType} {q : C.Ptr} {v : C.Val} {f₁ f₂ : C.Footprint}
    {c : C.Chunk} {al : Nat}
    (hv : l.ty.quals.volatile = true) (hacc : C.accessOf L.target (L.enums a.unit) l.ty = some (c, al))
    (hcx : ¬ C.IsCplx L.target l.ty.ty)
    (hno : ∀ b off m₁ m₄ base m₅ av, C.NoConflict [f₁, f₂] → m.Store c al q v b off m₁ →
      ¬ C.WriteClash (f₁ ++ f₂) ⟨true, b, off, c.size, false, false, C.MemberRepr m b off l, C.touchKindAt m b off c l⟩ →
      m₁.Reveal b m₄ base → C.VolAbi L.target (L.enums a.unit) m₄ l.ty.ty v m₅ av → False) :
    VolUBAt L a (.op (.assign l r) ty [.loc q f₁, .val v f₂]) m :=
  ⟨⟨hv, by rw [hacc]; rfl, hcx⟩, m, .reveal .refl, fun ⟨_, _, _, h⟩ => by
    cases h with
    | store _ hacc' hnc hst hwc hr ha =>
      rw [hacc] at hacc'; cases hacc'; exact hno _ _ _ _ _ _ _ hnc hst hwc hr ha⟩

theorem store_det {c : C.Chunk} {al : Nat} {q : C.Ptr} {v : C.Val} {b b' : C.BlockId} {off off' : Nat}
    {m₁ m₁' : C.Mem} (h : m.Store c al q v b off m₁) (h' : m.Store c al q v b' off' m₁') :
    b' = b ∧ off' = off ∧ m₁' = m₁ := by
  cases h with
  | mk hres hb _ he =>
    cases h' with
    | mk hres' hb' _ he' =>
      obtain ⟨rfl, rfl⟩ := CStep.resolve_det hres hres'
      rw [hb] at hb'; cases hb'; rw [he] at he'; cases he'
      exact ⟨rfl, rfl, rfl⟩

variable {G : Cfg.Ctx} {ρ ρ' : Cfg.Temps} {m' : C.Mem} {ev : C.Event}

/-- **The memory and event half of a lowered volatile store**, at a C
type `τ` of its lowered type `t` the lowering admits (`volOk`), shared by
the assignment (`vstore_sim`, at the lvalue's type) and the
initialisation of a volatile subobject (`initVol_step`, at the
initialised type without `_Atomic`, which for the types it admits is the
type itself): the store, the reveal of its block and the event; where its
value has an event value (`VolDef`), the event's value is C's
(`C.VolAbi`); and any C event value after a reveal of the same block
makes it one. -/
theorem vstore_half {T : Target} {es : Array LeanCFrontend.Ast.EnumInfo} {τ : CType} {fl : Bool} {t : Sty}
    {kd : LoadKind} {q : C.Ptr} {v : C.Val} {pa : Expr .ptr} {e : Expr t} {al : Nat} {c : C.Chunk}
    (hcr : ChunkR c t) (hs : styOf? es T τ fl = some t) (hk : volOk t kd = true)
    (hp : pa.eval G ρ = some (.ptr q)) (he : e.eval G ρ = some v)
    (h : VolInstrStep G ρ (.vstore pa e al) m ev ρ' m') :
    ρ' = ρ ∧ ∃ b off m₁ base m₂ bits, m.Store c al q v b off m₁ ∧ m₁.Reveal b m₂ base ∧
      ev = .vol true (base + off) (.mk t.width bits) ∧
      (VolDef m₂ t v → C.VolAbi T es m₂ τ v m' (.mk t.width bits)) ∧
      (∀ m₄ base' m₅ av, m₁.Reveal b m₄ base' → C.VolAbi T es m₄ τ v m₅ av → VolDef m₂ t v) := by
  cases h with
  | @store _ _ _ _ _ q' v' b off m₁ base m₂ _ bits hp' he' hst hr hvv =>
    rw [hp] at hp'; cases hp'
    rw [he] at he'; cases he'
    exact ⟨rfl, b, off, m₁, base, m₂, bits, hcr.store_iff.2 hst, hr, rfl, fun hd => volAbi_of_volVal hs hk hvv hd,
      fun _ _ _ _ hr' ha => (reveal_volDef hr _ _).2 ((reveal_volDef hr' _ _).1 (volVal_of_volAbi hs hk ha).1)⟩

/-- **A lowered volatile store has a step** where C's store, the reveal of
its block and C's event value do. -/
theorem vstore_of_volAbi {T : Target} {es : Array LeanCFrontend.Ast.EnumInfo} {τ : CType} {fl : Bool} {t : Sty}
    {kd : LoadKind} {q : C.Ptr} {v : C.Val} {pa : Expr .ptr} {e : Expr t} {al : Nat} {c : C.Chunk}
    {b : C.BlockId} {off base : Nat} {m₁ m₂ m₃ : C.Mem} {av : C.AbiVal}
    (hcr : ChunkR c t) (hs : styOf? es T τ fl = some t) (hk : volOk t kd = true)
    (hp : pa.eval G ρ = some (.ptr q)) (he : e.eval G ρ = some v) (hst : m.Store c al q v b off m₁)
    (hr : m₁.Reveal b m₂ base) (ha : C.VolAbi T es m₂ τ v m₃ av) :
    ∃ ev ρ' m', VolInstrStep G ρ (.vstore pa e al) m ev ρ' m' := by
  obtain ⟨-, _, -, hvv⟩ := volVal_of_volAbi hs hk ha
  exact ⟨_, _, _, .store hp he (hcr.store_iff.mp hst) hr hvv⟩

/-- **A volatile load of the lowered code is C's, or C's is undefined**:
C's `VolStep.load` with the same event, temporary and memory, or
`VolUBAt` (the value has no event value, or the designator's evaluation
has an unsettled side effect on the object). -/
theorem vload_sim {fl : Bool} {e : Ast.Expr} {cst fe : Bool} {rp} {ty : QualType} {q : C.Ptr} {fp : C.Footprint}
    {t : Sty} {x : Temp t} {pa : Expr .ptr} {al : Nat} (hw : C.MInv m) (hpos : CStep.ObjPos m)
    (hv : e.ty.quals.volatile = true) (hacc : C.accessOf L.target (L.enums a.unit) e.ty = some (Cfg.chunkOf t, al))
    (hs : styOf? (L.enums a.unit) L.target e.ty.ty fl = some t) (hk : volOk t (readKind L.target (L.enums a.unit) e.ty) = true)
    (hp : pa.eval G ρ = some (.ptr q))
    (h : VolInstrStep G ρ (.vload x pa al (readKind L.target (L.enums a.unit) e.ty)) m ev ρ' m') :
    (∃ v b off, ρ' = ρ.set ⟨_, x⟩ v ∧
      C.VolStep L a (.op (.conv .lvalue e cst fe rp) ty [.loc q fp]) m ev
        (.val v (fp ++ [⟨false, b, off, (Cfg.chunkOf t).size, false, false, C.MemberRepr m b off e,
          C.touchKindAt m b off (Cfg.chunkOf t) e⟩])) m') ∨
      VolUBAt L a (.op (.conv .lvalue e cst fe rp) ty [.loc q fp]) m := by
  obtain ⟨b, off, m₁, v, base, m₂, bits, hlv, hr, -, rfl, rfl, hstep⟩ :=
    vload_volStep (cst := cst) (fe := fe) (rp := rp) (ty := ty) (fp := fp) hv hacc hs hk hp h
  by_cases hok : VolDef m₂ t v ∧ ¬ C.WriteClash fp ⟨false, b, off, (Cfg.chunkOf t).size, false, false,
      C.MemberRepr m b off e, C.touchKindAt m b off (Cfg.chunkOf t) e⟩
  · exact .inl ⟨v, b, off, rfl, hstep hok.1 hok.2⟩
  refine .inr ?_
  obtain ⟨m₃, hfix, hdet⟩ := CStep.loadV_placed hw hpos hlv
  refine volUB_load (m₃ := m₃) hv hacc (volOk_notCplx hs hk) ?_ fun b' off' m₁' v' m₄ base' m₅ av hl hwc hr' ha => ?_
  · rcases hfix with hmore | ⟨m₀, xs, hmore, hpc, hsz, hres, hpick⟩
    · exact .reveal hmore
    · exact .pick hmore ⟨e.ty, q, _, al, rfl, hacc, hpc, hsz, hsz ▸ hres⟩ hpick
  · obtain ⟨rfl, rfl, rfl, rfl⟩ := hdet _ _ _ _ hl
    rw [← Frontend.MemberReprFacts.MemberRepr_congr (CStep.fixed_ty hfix _),
          ← Frontend.MemberReprFacts.touchKindAt_congr (CStep.fixed_ty hfix _)] at hwc
    exact hok ⟨(reveal_volDef hr _ _).2 ((reveal_volDef hr' _ _).1 (volVal_of_volAbi hs hk ha).1), hwc⟩

/-- **A volatile store of the lowered code is C's, or C's is undefined**:
C's `VolStep.store` with the same event and memory, or `VolUBAt` (the
value has no event value, the operands conflict, or their evaluation has
an unsettled side effect on the object). -/
theorem vstore_sim {fl : Bool} {l r : Ast.Expr} {ty : QualType} {q : C.Ptr} {v : C.Val} {f₁ f₂ : C.Footprint}
    {t : Sty} {pa : Expr .ptr} {e : Expr t} {al : Nat} {c : C.Chunk}
    (hv : l.ty.quals.volatile = true) (hacc : C.accessOf L.target (L.enums a.unit) l.ty = some (c, al)) (hcr : ChunkR c t)
    (hs : styOf? (L.enums a.unit) L.target l.ty.ty fl = some t) (hk : volOk t (readKind L.target (L.enums a.unit) l.ty) = true)
    (hp : pa.eval G ρ = some (.ptr q)) (he : e.eval G ρ = some v)
    (h : VolInstrStep G ρ (.vstore pa e al) m ev ρ' m') :
    ρ' = ρ ∧ ((∃ b off, C.VolStep L a (.op (.assign l r) ty [.loc q f₁, .val v f₂]) m ev
        (.val v (f₁ ++ f₂ ++ [⟨true, b, off, c.size, false, false, C.MemberRepr m b off l, C.touchKindAt m b off c l⟩])) m') ∨
      VolUBAt L a (.op (.assign l r) ty [.loc q f₁, .val v f₂]) m) := by
  obtain ⟨rfl, b, off, m₁, base, m₂, bits, hst, hr, rfl, habi, hback⟩ :=
    vstore_half (es := L.enums a.unit) hcr hs hk hp he h
  refine ⟨rfl, ?_⟩
  by_cases hok : VolDef m₂ t v ∧ C.NoConflict [f₁, f₂] ∧ ¬ C.WriteClash (f₁ ++ f₂) ⟨true, b, off, c.size, false,
      false, C.MemberRepr m b off l, C.touchKindAt m b off c l⟩
  · exact .inl ⟨b, off, .store hv hacc hok.2.1 hst hok.2.2 hr (habi hok.1)⟩
  refine .inr (volUB_store hv hacc (volOk_notCplx hs hk) fun b' off' m₁' m₄ base' m₅ av hnc hst' hwc hr' ha => ?_)
  obtain ⟨rfl, rfl, rfl⟩ := store_det hst hst'
  exact hok ⟨hback _ _ _ _ hr' ha, hnc, hwc⟩

/-- What the unsigned byte reads is what C's `_Bool` read reads, or a
byte above 1, which no `_Bool` read gives (C17 6.2.6.1p5). -/
theorem load_int1_bool {m m₁ : C.Mem} {al : Nat} {q : C.Ptr} {b : C.BlockId} {off : Nat} {v : C.Val}
    (h : m.Load (.int 1 false) al q b off m₁ v) :
    m.Load .bool al q b off m₁ v ∨ ∃ y : BitVec 8, v = .int y.toNat ∧ 1 < y.toNat := by
  cases h with
  | mk hres hb hd =>
    cases hd with
    | int he hi =>
      obtain ⟨y, rfl⟩ := intBytes_single hi
      by_cases hle : y.toNat ≤ 1
      · have hd' := C.Mem.Decode.bool he hi hle
        rw [← intOfBytes_byte] at hd'
        exact .inl (.mk hres hb hd')
      · exact .inr ⟨y, by rw [intOfBytes_byte], by omega⟩
    | indet h₁ h₂ he hi => exact .inl (.mk hres hb (.indet (by simp) (by simp) he hi))

/-- **A volatile `_Bool` load of the lowered code is C's, or C's is
undefined**: the lowered load reads the unsigned byte; where it is 0 or
1, or indeterminate, it is C's `_Bool` read, and C's access is as
`vload_sim` has it; where it is above 1, C's read has no value once the
addresses the byte's read revealed are fixed (`load_placed`), so C's
access is undefined (as `RedUB.placed` has it for the ordinary read,
`step_loadBool`). -/
theorem vload_bool_sim {fl : Bool} {e : Ast.Expr} {cst fe : Bool} {rp} {ty : QualType} {q : C.Ptr}
    {fp : C.Footprint} {x : Temp (.int .b8 false)} {pa : Expr .ptr} {al : Nat} (hw : C.MInv m)
    (hpos : CStep.ObjPos m) (hv : e.ty.quals.volatile = true) (hacc : C.accessOf L.target (L.enums a.unit) e.ty = some (.bool, al))
    (hs : styOf? (L.enums a.unit) L.target e.ty.ty fl = some (.int .b8 false))
    (hp : pa.eval G ρ = some (.ptr q))
    (h : VolInstrStep G ρ (.vload x pa al (readKind L.target (L.enums a.unit) e.ty)) m ev ρ' m') :
    (∃ v b off, ρ' = ρ.set ⟨_, x⟩ v ∧
      C.VolStep L a (.op (.conv .lvalue e cst fe rp) ty [.loc q fp]) m ev
        (.val v (fp ++ [⟨false, b, off, C.Chunk.bool.size, false, false, C.MemberRepr m b off e,
          C.touchKindAt m b off .bool e⟩])) m') ∨
      VolUBAt L a (.op (.conv .lvalue e cst fe rp) ty [.loc q fp]) m := by
  have hf : readKind L.target (L.enums a.unit) e.ty = .plain := by unfold readKind; rw [hacc]; rfl
  have hk : volOk (.int .b8 false) (readKind L.target (L.enums a.unit) e.ty) = true := by rw [hf]; rfl
  rw [hf] at h
  cases h with
  | @load _ _ _ _ _ _ q' b off m₁ v base m₂ _ bits _ hp' hl hr hvv =>
    rw [hp] at hp'; cases hp'
    change m.Load (.int 1 false) al q b off m₁ v at hl
    obtain ⟨hmore, hdet⟩ := CStep.load_placed hw hpos hl
    have hub : (m.Load .bool al q b off m₁ v → VolDef m₂ (.int .b8 false) v →
        ¬ C.WriteClash fp ⟨false, b, off, C.Chunk.bool.size, false, false, C.MemberRepr m b off e,
          C.touchKindAt m b off .bool e⟩ → False) →
        (∀ v', (CStep.fillAddr m m₁).Load .bool al q b off m₁ v' → v' = v → m.Load .bool al q b off m₁ v) →
        VolUBAt L a (.op (.conv .lvalue e cst fe rp) ty [.loc q fp]) m := by
      intro hbad hback
      refine volUB_load (m₃ := CStep.fillAddr m m₁) hv hacc (volOk_notCplx hs hk) (.reveal hmore)
        fun b' off' m₁' v' m₄ base' m₅ av hl' hwc hr' ha => ?_
      cases hl' with
      | wide hwd => simp [C.Chunk.wide] at hwd
      | other _ hl' =>
        obtain ⟨rfl, rfl, rfl, rfl⟩ := hdet _ _ _ _ (load_bool_int hl')
        rw [← Frontend.MemberReprFacts.MemberRepr_congr (Frontend.MemberReprFacts.revealMore_ty hmore _),
          ← Frontend.MemberReprFacts.touchKindAt_congr (Frontend.MemberReprFacts.revealMore_ty hmore _)] at hwc
        exact hbad (hback _ hl' rfl)
          ((reveal_volDef hr _ _).2 ((reveal_volDef hr' _ _).1 (volVal_of_volAbi hs hk ha).1)) hwc
    rcases load_int1_bool hl with hbool | ⟨y, rfl, hy⟩
    · by_cases hok : VolDef m₂ (.int .b8 false) v ∧ ¬ C.WriteClash fp ⟨false, b, off, C.Chunk.bool.size, false,
          false, C.MemberRepr m b off e, C.touchKindAt m b off .bool e⟩
      · exact .inl ⟨v, b, off, rfl,
          .load hv hacc (.other (by simp) hbool (fun h => by simp [C.Chunk.wide] at h)) hok.2 hr (volAbi_of_volVal hs hk hvv hok.1)⟩
      · exact .inr (hub (fun _ hd hc => hok ⟨hd, hc⟩) fun _ _ _ => hbool)
    · have hno : ∀ {m₀ : C.Mem}, ¬ m₀.Load .bool al q b off m₁ (.int y.toNat) := fun hb' => by
        rcases load_bool_val hb' with h₀ | ⟨z, hz, hz'⟩
        · cases h₀
        · have : y.toNat = z.toNat := by exact_mod_cast C.Val.int.inj hz
          omega
      exact .inr (hub (fun hb' _ _ => hno hb') fun v' hl' hv' => absurd (hv' ▸ hl') hno)

end

/-- **The target's step at a volatile instruction**: labelled with its
event (`Lc.Step.vol`), or none, and the target goes wrong
(`Lc.Step.volUB`). -/
theorem lcStep_vol {us : List Lc.Unit} {E : C.EnvSpec} {log : List C.Event} {i K a' stk' mL l t'}
    (hv : Cfg.isVol i = true) (hnc : Cfg.isCall i = false)
    (hst : Lc.Step us E log (.stmt (.instr i) K a' stk' mL) l t') :
    (∃ ev ρ' mL', VolInstrStep (a'.ctx us) a'.temps i mL ev ρ' mL' ∧ l = some ev ∧
        t' = .stmt .skip K { a' with temps := ρ' } (Lc.recordEv stk' ev) mL') ∨
      ((¬ ∃ ev ρ' mL', VolInstrStep (a'.ctx us) a'.temps i mL ev ρ' mL') ∧ l = none ∧ t' = .wrong) := by
  cases hst with
  | instr h => have := h.isVol; rw [hv] at this; cases this
  | instrUB _ h => rw [hv] at h; cases h
  | exposeRefused => simp [Cfg.isVol] at hv
  | call h => cases h <;> simp [Cfg.isCall] at hnc
  | callUB h => rw [hnc] at h; cases h
  | vol h => exact .inl ⟨_, _, _, h, rfl, rfl⟩
  | atomVol h => have := h.isVol; rw [hv] at this; cases this
  | volUB _ h => exact .inr ⟨h, rfl, rfl⟩
  | vaArgPlacedUB h _ _ => exfalso; cases i <;> simp_all [Instr.isVaArg, Cfg.isVol]

end VerifiedCC.Proof.Lower
