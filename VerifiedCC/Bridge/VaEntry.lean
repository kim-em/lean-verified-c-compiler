/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Bridge.SlotLemmas
import VerifiedCC.Proof.CStep.VaEntry

/-!
# The memory bridge: the variadic entry (varargs-defs 1a-ii)

The flat variadic entry (`Cfg.FVaEntry`) writes the register save area
`R` in the callee's frame and the overflow area `O` at the caller's
aligned stack pointer; the block one (`IR.VaEntry`) allocates the two
blocks and installs the trailing arguments (`C.vaLayout`,
`C.Mem.vaInstall`). The two layouts agree slot for slot
(`vaLayout_rel`): the call's trailing C types fit the IR types of the
values (`IR.VaTysFit`, read off `IR.SigFits`), so each argument has the
same class, and its chunk's encoding is the flat value's bytes
(`encode_fit`).

Owner: lane C.
-/

namespace VerifiedCC.Bridge.CallStep

open C IR Flat IR.Cfg
open VerifiedCC.Bridge LeanCFrontend.Ast

variable {ta : TA} {m : Mem}

/-! ### The layouts -/

theorem encode_bool_eq (v : Val) : Mem.encode .bool v = Mem.encode (.int 1 false) v := by
  cases v <;> rfl

/-- `encode_rel` at a width given as an equation. -/
theorem encode_rel_n {c : Chunk} (hcb : c ≠ .bool) {n : Nat} (hn : n = 8 * c.size) {v : Val} {x : BitVec n}
    {bs : List AByte} (hv : ValRel ta m n v x) (h : Mem.encode c v = some bs) :
    bs.length = c.size ∧ ∀ i (hi : i < bs.length) w, (bytesOf x c.size)[i]? = some w → ByteRel ta m bs[i] w := by
  subst hn
  obtain ⟨hl, hrel⟩ := encode_rel hcb hv h
  refine ⟨hl, fun i hi w hw => ?_⟩
  rw [List.getElem?_eq_getElem (by rw [length_bytesOf]; omega), Option.some.injEq] at hw
  subst hw; exact hrel i hi

/-- **A chunk that fits an IR type encodes a value as the flat value's
bytes** (`IR.VaChunkFits`). -/
theorem encode_fit {c : Chunk} {t : Sty} (hc : VaChunkFits c t) {v : Val} {x : BitVec t.width} {bs : List AByte}
    (hv : ValRel ta m t.width v x) (h : Mem.encode c v = some bs) :
    bs.length = t.width / 8 ∧ ∀ i (hi : i < bs.length) w, (bytesOf x (t.width / 8))[i]? = some w →
      ByteRel ta m bs[i] w := by
  obtain ⟨c', hcb, henc, hsz⟩ : ∃ c', c' ≠ .bool ∧ Mem.encode c' v = some bs ∧ t.width = 8 * c'.size := by
    cases c with
    | bool =>
      cases t with
      | int w s =>
        refine ⟨.int 1 false, by simp, by rw [← encode_bool_eq]; exact h, ?_⟩
        simp only [VaChunkFits] at hc
        cases w <;> simp_all [Bits.bytes, Bits.n, Sty.width, Chunk.size]
      | _ => simp [VaChunkFits] at hc
    | int n s' =>
      cases t with
      | int w s =>
        refine ⟨_, by simp, h, ?_⟩
        simp only [VaChunkFits] at hc
        subst hc; cases w <;> rfl
      | _ => simp [VaChunkFits] at hc
    | ptr => cases t with
      | ptr => exact ⟨_, by simp, h, rfl⟩
      | _ => simp [VaChunkFits] at hc
    | fnPtr => cases t with
      | ptr => exact ⟨_, by simp, h, rfl⟩
      | _ => simp [VaChunkFits] at hc
    | flt f => cases t with
      | flt f' =>
        simp only [VaChunkFits] at hc
        subst hc; exact ⟨_, by simp, h, by cases f <;> rfl⟩
      | _ => simp [VaChunkFits] at hc
    | cplx f => cases t <;> simp [VaChunkFits] at hc
  obtain ⟨hl, hrel⟩ := encode_rel_n hcb hsz hv henc
  have e : t.width / 8 = c'.size := by omega
  rw [e]; exact ⟨hl, hrel⟩

/-- A block slot and a flat one: the same place, related bytes. -/
def VaSlotRel (ta : TA) (m : Mem) (s : VaSlot) (x : VaPlace × List (BitVec 8)) : Prop :=
  s.place = x.1 ∧ s.bytes.length = x.2.length ∧ ∀ i (hi : i < s.bytes.length) w, x.2[i]? = some w →
    ByteRel ta m s.bytes[i] w

theorem fvaLayout_cons (gp fp o : Nat) (v : FVal) (vs : List FVal) :
    fvaLayout gp fp o (v :: vs) =
      (((vaNext gp fp o (vaClassOfSty v.1)).1, bytesOf v.2 (v.1.width / 8)) ::
        (fvaLayout (vaNext gp fp o (vaClassOfSty v.1)).2.1 (vaNext gp fp o (vaClassOfSty v.1)).2.2.1
          (vaNext gp fp o (vaClassOfSty v.1)).2.2.2 vs).1,
       (fvaLayout (vaNext gp fp o (vaClassOfSty v.1)).2.1 (vaNext gp fp o (vaClassOfSty v.1)).2.2.1
          (vaNext gp fp o (vaClassOfSty v.1)).2.2.2 vs).2) := rfl

/-- **The block and flat layouts of the trailing arguments agree.** -/
theorem vaLayout_rel {u : Nat} : ∀ {tys : List CType} {ts : List Sty} {vs : List Val} {fvs : List FVal}
    {gp fp o : Nat} {lay : List VaSlot} {osz : Nat},
    VaTysFit tys ts → LRel (ArgRel ta m) (ts.zip vs) fvs → ts.length = vs.length →
    vaLayout LeanCFrontend.Target.x86_64_linux gp fp o (vaArgsOf u tys vs) = some (lay, osz) →
    (fvaLayout gp fp o fvs).2 = osz ∧ LRel (VaSlotRel ta m) lay (fvaLayout gp fp o fvs).1
  | [], [], vs, fvs, gp, fp, o, lay, osz, .nil, hl, hlen, h => by
    cases vs with
    | cons => simp at hlen
    | nil =>
      cases hl
      simp only [vaArgsOf, List.zip_nil_left, List.map_nil, vaLayout, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨rfl, .nil⟩
  | c :: cs, t :: ts, [], fvs, gp, fp, o, lay, osz, .cons _ _, hl, hlen, h => by simp at hlen
  | c :: cs, t :: ts, v :: vs, fvs, gp, fp, o, lay, osz, .cons hf hfs, hl, hlen, h => by
    simp only [List.zip_cons_cons] at hl
    cases hl with
    | cons ha hl' =>
    rename_i fv fvs'
    obtain ⟨x, rfl, htr⟩ := ha
    simp only [vaArgsOf, List.zip_cons_cons, List.map_cons, vaLayout] at h
    cases hk : vaClass LeanCFrontend.Target.x86_64_linux c with
    | none => simp [hk] at h
    | some k =>
    cases hch : chunkOf LeanCFrontend.Target.x86_64_linux c with
    | none => simp [hk, hch] at h
    | some ch =>
    simp only [hk, hch] at h
    cases he : Mem.encode ch v with
    | none => simp [he] at h
    | some bs =>
    simp only [he] at h
    obtain ⟨rfl, hfit⟩ := hf k ch hk hch
    obtain ⟨hlb, hrb⟩ := encode_fit hfit htr.1 he
    rcases hq : vaNext gp fp o (vaClassOfSty t) with ⟨pl, gp', fp', o'⟩
    simp only [hq, Option.map_eq_some_iff, Prod.exists] at h
    obtain ⟨r, n, hr, he'⟩ := h
    simp only [Prod.mk.injEq] at he'
    obtain ⟨rfl, rfl⟩ := he'
    obtain ⟨h1, h2⟩ := vaLayout_rel hfs hl' (by simpa using hlen) hr
    rw [fvaLayout_cons]
    simp only [hq]
    refine ⟨h1, .cons ⟨rfl, by rw [hlb, length_bytesOf], hrb⟩ h2⟩

/-! ### Where the flat layout puts the slots -/

/-- A place fits its area: in the register save area, or in an overflow
area of `n` bytes, with room for an eightbyte. -/
def PlaceFits (n : Nat) : VaPlace → Prop
  | .reg off => off + 8 ≤ vaRegSaveSize
  | .ovf off => off + 8 ≤ n

theorem PlaceFits.mono {n n' : Nat} (h : n ≤ n') : ∀ {pl : VaPlace}, PlaceFits n pl → PlaceFits n' pl
  | .reg _, hp => hp
  | .ovf _, hp => by simp only [PlaceFits] at hp ⊢; omega

theorem vaNext_sty (gp fp o : Nat) (t : Sty) :
    o ≤ (vaNext gp fp o (vaClassOfSty t)).2.2.2 ∧
      PlaceFits (vaNext gp fp o (vaClassOfSty t)).2.2.2 (vaNext gp fp o (vaClassOfSty t)).1 := by
  unfold vaClassOfSty
  split
  · simp only [vaNext]
    split
    · refine ⟨Nat.le_refl _, ?_⟩; simp only [PlaceFits, vaFpEnd] at *; omega
    · exact ⟨by simp, by simp [PlaceFits]⟩
  · simp only [vaNext]
    split
    · refine ⟨Nat.le_refl _, ?_⟩; simp only [PlaceFits, vaGpEnd, vaRegSaveSize] at *; omega
    · exact ⟨by simp, by simp [PlaceFits]⟩

theorem sty_width_le (t : Sty) : t.width / 8 ≤ 8 := by
  cases t with
  | int w s => cases w <;> simp [Sty.width, Bits.n]
  | flt f => cases f <;> simp [Sty.width, C.FFmt.bits]
  | _ => simp [Sty.width]

/-- The overflow area only grows. -/
theorem fvaLayout_mono : ∀ (gp fp o : Nat) (vs : List FVal), o ≤ (fvaLayout gp fp o vs).2
  | _, _, _, [] => Nat.le_refl _
  | gp, fp, o, v :: vs => by
    rw [fvaLayout_cons]
    exact Nat.le_trans (vaNext_sty gp fp o v.1).1 (fvaLayout_mono _ _ _ vs)

/-- Each flat slot has at most eight bytes, at a place that fits the
overflow area's final size. -/
theorem fvaLayout_slot : ∀ (gp fp o : Nat) (vs : List FVal), ∀ x ∈ (fvaLayout gp fp o vs).1,
    x.2.length ≤ 8 ∧ PlaceFits (fvaLayout gp fp o vs).2 x.1
  | _, _, _, [], x, hx => by simp [fvaLayout] at hx
  | gp, fp, o, v :: vs, x, hx => by
    rw [fvaLayout_cons] at hx ⊢
    rcases List.mem_cons.1 hx with rfl | hx
    · refine ⟨by rw [length_bytesOf]; exact sty_width_le _, ?_⟩
      exact (vaNext_sty gp fp o v.1).2.mono (fvaLayout_mono _ _ _ vs)
    · exact fvaLayout_slot _ _ _ vs x hx

/-! ### Installing the layout -/

/-- The block and offset a slot is installed at (`C.Mem.vaInstall`). -/
def slotTgt (R O : BlockId) (s : VaSlot) : BlockId × Nat :=
  match s.place with
  | .reg o => (R, o)
  | .ovf o => (O, o)

/-- A block slot can be installed over flat memory `f`: its block is a
live object of `m₀` with room for it, and the flat bytes there are
related to its bytes. -/
def SlotOK (ta : TA) (m₀ : Mem) (f : FMem) (R O : BlockId) (s : VaSlot) : Prop :=
  ∃ b off a blk, ∃ ws : List (BitVec 8), slotTgt R O s = (b, off) ∧ m₀.blocks b = some blk ∧ blk.alive = true ∧ blk.isObject = true ∧
    ta b = some a ∧ off + s.bytes.length ≤ blk.size ∧ ws.length = s.bytes.length ∧
    (∀ i (h : i < ws.length), f (a + off + i) = some ws[i]) ∧
    ∀ i (h : i < s.bytes.length) w, ws[i]? = some w → ByteRel ta m₀ s.bytes[i] w

/-- `mk`'s blocks are `m₀`'s, with other contents. -/
def SameShape (m₀ mk : Mem) : Prop :=
  ∀ b blk, m₀.blocks b = some blk → ∃ c, mk.blocks b = some { blk with contents := c }

theorem SameShape.refl (m : Mem) : SameShape m m := fun _ blk h => ⟨blk.contents, h⟩

/-- **Installing related slots keeps the memory invariant.** -/
theorem vaInstall_inv {ta : TA} {m₀ : Mem} {f : FMem} {R O : BlockId} :
    ∀ {lay : List VaSlot}, (∀ s ∈ lay, SlotOK ta m₀ f R O s) → ∀ mk : Mem, MemInv ta mk f → MemExt ta ta m₀ mk →
      SameShape m₀ mk → MemInv ta (mk.vaInstall R O lay) f ∧ MemExt ta ta m₀ (mk.vaInstall R O lay) ∧
        SameShape m₀ (mk.vaInstall R O lay)
  | [], _, mk, hI, he, hs => ⟨hI, he, hs⟩
  | s :: r, hS, mk, hI, he, hs => by
    obtain ⟨b, off, a, blk, ws, ht, hb, hal, ho, hta, hoff, hwl, hwf, hwr⟩ := hS s List.mem_cons_self
    obtain ⟨c, hbk⟩ := hs b blk hb
    have hta' : ta b = some a := by rw [he.ta_eq b (by simp [hb])]; exact hta
    have hI₁ : MemInv ta (mk.update b (Mem.setBytes { blk with contents := c } off s.bytes)) f := by
      refine hI.setBytes hbk hal ho hta' hwl hoff (fun i hi => he.byteRel (hwr i hi _ ?_)) ?_
      · exact List.getElem?_eq_getElem _
      · intro j
        split
        · rename_i hj
          have := hwf (j - (a + off)) (by omega)
          rw [show a + off + (j - (a + off)) = j by omega] at this
          rw [this, List.getElem?_eq_getElem]
        · rfl
    have he₁ : MemExt ta ta m₀ (mk.update b (Mem.setBytes { blk with contents := c } off s.bytes)) :=
      he.trans (memExt_update hbk rfl id)
    have hs₁ : SameShape m₀ (mk.update b (Mem.setBytes { blk with contents := c } off s.bytes)) := by
      intro b' blk' hb'
      by_cases e : b' = b
      · subst e; rw [hb] at hb'; cases hb'
        exact ⟨_, by rw [VerifiedCC.Proof.CStep.update_self]; rfl⟩
      · rw [VerifiedCC.Proof.CStep.update_ne _ _ e]; exact hs b' blk' hb'
    have hsa : mk.setAt b off s.bytes = mk.update b (Mem.setBytes { blk with contents := c } off s.bytes) := by
      unfold Mem.setAt; rw [hbk]
    have hS' : ∀ s' ∈ r, SlotOK ta m₀ f R O s' := fun s' hs' => hS s' (List.mem_cons_of_mem _ hs')
    obtain ⟨pl, bs, arg, gp, fp, ovf⟩ := s
    cases pl with
    | reg o =>
      simp only [slotTgt, Prod.mk.injEq] at ht
      obtain ⟨rfl, rfl⟩ := ht
      simp only [Mem.vaInstall]
      rw [hsa]
      exact vaInstall_inv hS' _ (hI₁.congr rfl rfl rfl rfl) (he₁.trans (MemExt.ofBlocks rfl))
        (fun b' blk' h => hs₁ b' blk' h)
    | ovf o =>
      simp only [slotTgt, Prod.mk.injEq] at ht
      obtain ⟨rfl, rfl⟩ := ht
      simp only [Mem.vaInstall]
      rw [hsa]
      exact vaInstall_inv hS' _ (hI₁.congr rfl rfl rfl rfl) (he₁.trans (MemExt.ofBlocks rfl))
        (fun b' blk' h => hs₁ b' blk' h)

/-- Changing flat bytes that only undefined bytes of live objects, or no
live object, cover keeps the memory invariant. -/
theorem MemInv.reflash {ta : TA} {m : Mem} {f f' : FMem} (hI : MemInv ta m f)
    (h : ∀ b blk a i, m.blocks b = some blk → blk.alive = true → blk.isObject = true → ta b = some a →
      i < blk.size → f' (a + i) = f (a + i) ∨ (blk.contents i = .undef ∧ (f' (a + i)).isSome)) :
    MemInv ta m f' :=
  { hI with
    contents := fun b blk a i hb hal ho hta hi => by
      rcases h b blk a i hb hal ho hta hi with e | ⟨hu, hs⟩
      · rw [e]; exact hI.contents b blk a i hb hal ho hta hi
      · obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 hs
        exact ⟨w, hw, by rw [hu]; trivial⟩ }

/-- A flat slot: its bytes at its place, related to the block slot's,
and within its area. -/
def FSlotOK (ta : TA) (m : Mem) (rb ob : List (BitVec 8)) (n : Nat) (s : VaSlot) : Prop :=
  ∃ ws : List (BitVec 8), FVaSlotIn rb ob s.place ws ∧ s.bytes.length = ws.length ∧
    (∀ i (hi : i < s.bytes.length) w, ws[i]? = some w → ByteRel ta m s.bytes[i] w) ∧ ws.length ≤ 8 ∧
    PlaceFits n s.place

/-- **The variadic entry's memory**: the register save area allocated at
`xr` and the overflow area at `B`, both clear, and the flat bytes
written there, keep the memory invariant once the layout is installed. -/
theorem va_mem {ta : TA} {m : Mem} {f f₁ f₂ : FMem} {xr B osz : Nat} {rb ob : List (BitVec 8)}
    {lay : List VaSlot} (hI : MemInv ta m f) (hxr : xr % 16 = 0) (hxr0 : 0 < xr) (hB : B % 16 = 0)
    (hRO : xr + vaRegSaveSize ≤ B) (hBb : B + max osz 1 ≤ Mem.addrBound)
    (hcR : Clear ta m xr (xr + vaRegSaveSize)) (hcO : Clear ta m B (B + max osz 1))
    (hmR : ∀ i, i < vaRegSaveSize → (f (xr + i)).isSome) (hmO : ∀ i, i < max osz 1 → (f (B + i)).isSome)
    (hrl : rb.length = vaRegSaveSize) (hol : ob.length = max osz 1)
    (hw₁ : writeBytes f xr rb = some f₁) (hw₂ : writeBytes f₁ B ob = some f₂)
    (hS : ∀ s ∈ lay, FSlotOK ta m rb ob osz s) :
    MemInv (extTa (extTa ta m.next xr) (m.next + 1) B)
        ((vaAlloc m osz).1.vaInstall (vaAlloc m osz).2.1 (vaAlloc m osz).2.2 lay) f₂ ∧
      MemExt ta (extTa (extTa ta m.next xr) (m.next + 1) B) m
        ((vaAlloc m osz).1.vaInstall (vaAlloc m osz).2.1 (vaAlloc m osz).2.2 lay) ∧
      SameShape (vaAlloc m osz).1 ((vaAlloc m osz).1.vaInstall (vaAlloc m osz).2.1 (vaAlloc m osz).2.2 lay) := by
  have hv : vaRegSaveSize = 176 := rfl
  have hI₁ := hI.allocAt (n := vaRegSaveSize) (al := 16) (ty := .untyped) (kind := .object true) (owner := .unit)
    (rl := false) (by decide) hxr hxr0 (by omega) hcR hmR
  have he₁ := hI.memExt_alloc xr vaRegSaveSize 16 .untyped (.object true) .unit (rl := false)
  have hI₂ := hI₁.allocAt (n := max osz 1) (al := 16) (ty := .untyped) (kind := .object true) (owner := .unit)
    (rl := false) (by omega) hB (by omega) hBb (Clear.alloc hcO (Or.inl hRO)) hmO
  have he₂ := hI₁.memExt_alloc B (max osz 1) 16 .untyped (.object true) .unit (rl := false)
  simp only [alloc_next] at hI₂ he₂
  have he := he₁.trans he₂
  -- The flat bytes.
  have hf₂ : ∀ j, f₂ j = if B ≤ j ∧ j < B + ob.length then ob[j - B]? else
      if xr ≤ j ∧ j < xr + rb.length then rb[j - xr]? else f j := by
    intro j; rw [writeBytes_eq hw₂, writeBytes_eq hw₁]
  have hfO : ∀ j, B ≤ j → j < B + ob.length → f₂ j = ob[j - B]? := by
    intro j h1 h2; rw [hf₂]; split
    · rfl
    · omega
  have hfR : ∀ j, xr ≤ j → j < xr + vaRegSaveSize → f₂ j = rb[j - xr]? := by
    intro j h1 h2; rw [hf₂]; split
    · omega
    · split
      · rfl
      · omega
  have hI₃ : MemInv (extTa (extTa ta m.next xr) (m.next + 1) B) (vaAlloc m osz).1 f₂ := by
    refine MemInv.reflash hI₂ fun b blk a i hb hal ho hta hi => ?_
    simp only [vaAlloc, alloc_blocks, alloc_next] at hb
    by_cases e₂ : b = m.next + 1
    · subst e₂; simp at hb; subst hb
      simp only [extTa, ↓reduceIte, Option.some.injEq] at hta; subst hta
      refine .inr ⟨rfl, ?_⟩
      simp only [newBlock] at hi
      rw [hfO _ (by omega) (by omega)]; simp [hol]; omega
    · simp only [e₂, ↓reduceIte] at hb
      by_cases e₁ : b = m.next
      · subst e₁; simp at hb; subst hb
        simp only [extTa, e₂, ↓reduceIte, Option.some.injEq] at hta; subst hta
        refine .inr ⟨rfl, ?_⟩
        simp only [newBlock] at hi
        rw [hfR _ (by omega) (by omega)]; simp [hrl]; omega
      · simp only [e₁, ↓reduceIte] at hb
        simp only [extTa, e₁, e₂, ↓reduceIte] at hta
        refine .inl ?_
        rcases hcR b blk a hb hal hta with h1 | h1 <;> rcases hcO b blk a hb hal hta with h2 | h2 <;>
          · rw [hf₂]; split
            · omega
            · split
              · omega
              · rfl
  have hold : ∀ b blk, m.blocks b = some blk → (vaAlloc m osz).1.blocks b = some blk := by
    intro b blk h
    have := hI.ne_next h
    have h1 : b ≠ m.next + 1 := fun e => by
      have h2 : b < m.next := (hI.alloc b).1 (by simp [h])
      rw [e] at h2; exact Nat.lt_irrefl _ (Nat.lt_of_succ_lt h2)
    simp [vaAlloc, alloc_blocks, this, h1, h]
  obtain ⟨hI₄, he₄, hs₄⟩ := vaInstall_inv (m₀ := (vaAlloc m osz).1) (lay := lay) (fun s hs => by
      obtain ⟨ws, hin, hl, hr, hl8, hpf⟩ := hS s hs
      obtain ⟨pl, bs, arg, gp, fp, ovf⟩ := s
      cases pl with
      | reg o =>
        simp only [PlaceFits] at hpf
        refine ⟨m.next, o, xr, newBlock m vaRegSaveSize 16 .untyped (.object true) .unit false, ws, rfl,
          ?_, rfl, rfl, by simp [extTa], ?_, hl.symm, fun i h => ?_, fun i h w hw => he.byteRel (hr i h w hw)⟩
        · simp [vaAlloc, alloc_blocks]
        · simp only [newBlock]; simp only at hl; omega
        · simp only [FVaSlotIn] at hin
          rw [hfR _ (by omega) (by omega), show xr + o + i - xr = o + i by omega]
          exact hin i h
      | ovf o =>
        simp only [PlaceFits] at hpf
        refine ⟨m.next + 1, o, B, newBlock (m.alloc vaRegSaveSize 16 .untyped (.object true) .unit false).1
          (max osz 1) 16 .untyped (.object true) .unit false, ws, rfl,
          ?_, rfl, rfl, by simp [extTa], ?_, hl.symm, fun i h => ?_, fun i h w hw => he.byteRel (hr i h w hw)⟩
        · simp [vaAlloc, alloc_blocks]
        · simp only [newBlock]; simp only at hl; omega
        · simp only [FVaSlotIn] at hin
          have := hin i h
          have hlt : o + i < ob.length := by
            rcases (List.getElem?_eq_some_iff.1 this) with ⟨hh, -⟩; exact hh
          rw [hfO _ (by omega) (by omega), show B + o + i - B = o + i by omega]
          exact this)
    _ hI₃ (MemExt.refl _ _) (SameShape.refl _)
  exact ⟨hI₄, he.trans he₄, hs₄⟩

/-! ### The flat entry exists -/

/-- A slot is past the cursors `(gp, fp, o)`: an INTEGER register's at
or past `gp` and below `vaGpEnd`, a vector register's at or past `fp`,
an overflow slot at or past `o`. -/
def Fresh (gp fp o : Nat) (x : VaPlace × List (BitVec 8)) : Prop :=
  match x.1 with
  | .reg a => (gp ≤ a ∧ a + 8 ≤ vaGpEnd) ∨ fp ≤ a
  | .ovf a => o ≤ a

/-- Two slots of one area do not meet. -/
def SlotDisj (x y : VaPlace × List (BitVec 8)) : Prop :=
  match x.1, y.1 with
  | .reg a, .reg b => a + x.2.length ≤ b ∨ b + y.2.length ≤ a
  | .ovf a, .ovf b => a + x.2.length ≤ b ∨ b + y.2.length ≤ a
  | _, _ => True

theorem fvaLayout_fresh : ∀ (gp fp o : Nat) (vs : List FVal), vaGpEnd ≤ fp →
    ∀ x ∈ (fvaLayout gp fp o vs).1, Fresh gp fp o x
  | _, _, _, [], _, x, hx => by simp [fvaLayout] at hx
  | gp, fp, o, v :: vs, hfp, x, hx => by
    rw [fvaLayout_cons] at hx
    have hl := sty_width_le v.1
    rcases List.mem_cons.1 hx with rfl | hx
    · unfold vaClassOfSty; split
      · simp only [vaNext]; split
        · simp [Fresh]
        · simp [Fresh]
      · simp only [vaNext, Nat.mul_one, show ¬ ((1:Nat) = 2) from by decide, ↓reduceIte]; split
        · simp only [Fresh, vaGpEnd] at *; omega
        · simp [Fresh]
    · have ih := fvaLayout_fresh _ _ _ vs ?_ x hx
      · revert ih
        unfold vaClassOfSty; split
        · simp only [vaNext]; split
          · simp only [Fresh]; split <;> omega
          · simp only [Fresh]; split <;> omega
        · simp only [vaNext, Nat.mul_one, show ¬ ((1:Nat) = 2) from by decide, ↓reduceIte]; split
          · simp only [Fresh]; split <;> omega
          · simp only [Fresh]; split <;> omega
      · unfold vaClassOfSty; split
        · simp only [vaNext]; split <;> simp only <;> omega
        · simp only [vaNext, Nat.mul_one, show ¬ ((1:Nat) = 2) from by decide, ↓reduceIte]; split <;> simp only <;> omega

theorem fvaLayout_disj : ∀ (gp fp o : Nat) (vs : List FVal), vaGpEnd ≤ fp →
    (fvaLayout gp fp o vs).1.Pairwise SlotDisj
  | _, _, _, [], _ => by simp [fvaLayout]
  | gp, fp, o, v :: vs, hfp => by
    rw [fvaLayout_cons]
    have hl := sty_width_le v.1
    have hfp' : vaGpEnd ≤ (vaNext gp fp o (vaClassOfSty v.1)).2.2.1 := by
      unfold vaClassOfSty; split
      · simp only [vaNext]; split <;> simp only <;> omega
      · simp only [vaNext, Nat.mul_one, show ¬ ((1:Nat) = 2) from by decide, ↓reduceIte]; split <;> simp only <;> omega
    refine List.pairwise_cons.2 ⟨fun y hy => ?_, fvaLayout_disj _ _ _ vs hfp'⟩
    have hf := fvaLayout_fresh _ _ _ vs hfp' y hy
    have hyl := (fvaLayout_slot _ _ _ vs y hy).1
    revert hf
    unfold vaClassOfSty; split
    · simp only [vaNext]; split
      · simp only [Fresh, SlotDisj, length_bytesOf]; split <;> simp_all [vaGpEnd] <;> omega
      · simp only [Fresh, SlotDisj, length_bytesOf]; split <;> simp_all <;> omega
    · simp only [vaNext, Nat.mul_one, show ¬ ((1:Nat) = 2) from by decide, ↓reduceIte]; split
      · simp only [Fresh, SlotDisj, length_bytesOf]; split <;> simp_all [vaGpEnd] <;> omega
      · simp only [Fresh, SlotDisj, length_bytesOf]; split <;> simp_all <;> omega

/-- The register save area's bytes (`sel = regOff`) or the overflow
area's (`sel = ovfOff`) a layout's slots give, `0` elsewhere; the first
slot wins. -/
def fill (sel : VaPlace → Option Nat) : List (VaPlace × List (BitVec 8)) → Nat → BitVec 8
  | [], _ => 0
  | x :: r, j => match sel x.1 with
    | some a => if a ≤ j ∧ j < a + x.2.length then x.2[j - a]?.getD 0 else fill sel r j
    | none => fill sel r j

def regOff : VaPlace → Option Nat
  | .reg a => some a
  | .ovf _ => none

def ovfOff : VaPlace → Option Nat
  | .reg _ => none
  | .ovf a => some a

theorem fill_slot (sel : VaPlace → Option Nat)
    (hsel : ∀ x y a b, SlotDisj x y → sel x.1 = some a → sel y.1 = some b →
      a + x.2.length ≤ b ∨ b + y.2.length ≤ a) :
    ∀ (lay : List (VaPlace × List (BitVec 8))), lay.Pairwise SlotDisj → ∀ x ∈ lay, ∀ a, sel x.1 = some a →
      ∀ i (h : i < x.2.length), fill sel lay (a + i) = x.2[i]
  | [], _, x, hx, _, _, _, _ => by simp at hx
  | y :: r, hp, x, hx, a, ha, i, hi => by
    obtain ⟨hy, hr⟩ := List.pairwise_cons.1 hp
    rcases List.mem_cons.1 hx with rfl | hx
    · simp only [fill, ha]
      simp only [show (a ≤ a + i ∧ a + i < a + x.2.length) from ⟨by omega, by omega⟩]; simp [hi]
    · simp only [fill]
      cases hb : sel y.1 with
      | none => exact fill_slot sel hsel r hr x hx a ha i hi
      | some b =>
        simp only
        have := hsel y x b a (hy x hx) hb ha
        simp only [show ¬ (b ≤ a + i ∧ a + i < b + y.2.length) by omega, ↓reduceIte]
        exact fill_slot sel hsel r hr x hx a ha i hi

theorem regOff_sel : ∀ x y a b, SlotDisj x y → regOff x.1 = some a → regOff y.1 = some b →
    a + x.2.length ≤ b ∨ b + y.2.length ≤ a := by
  intro ⟨px, bx⟩ ⟨py, b'⟩ a b h ha hb
  cases px <;> cases py <;> simp_all [regOff, SlotDisj] <;> (subst_vars; assumption)

theorem ovfOff_sel : ∀ x y a b, SlotDisj x y → ovfOff x.1 = some a → ovfOff y.1 = some b →
    a + x.2.length ≤ b ∨ b + y.2.length ≤ a := by
  intro ⟨px, bx⟩ ⟨py, b'⟩ a b h ha hb
  cases px <;> cases py <;> simp_all [ovfOff, SlotDisj] <;> (subst_vars; assumption)

/-- **The flat variadic entry exists** where the frame is mapped, for
offsets whose vector cursor is past the INTEGER registers. -/
theorem fvaEntry_exists {fl : FrameLayout} {B gp fp o r : Nat} {vs : List FVal} {m : FMem}
    (hr : fl.vaOff = some r) (hfp : vaGpEnd ≤ fp)
    (hmR : ∀ i, i < vaRegSaveSize → (m (B - r + i)).isSome)
    (hmO : ∀ i, i < fvaSize (some (gp, fp, o)) vs → (m (B + i)).isSome)
    (hRO : B - r + vaRegSaveSize ≤ B) :
    ∃ m', FVaEntry fl B (some (gp, fp, o)) vs m m' := by
  let lay := (fvaLayout gp fp o vs).1
  have hd := fvaLayout_disj gp fp o vs hfp
  let rb := (List.range vaRegSaveSize).map (fill regOff lay)
  let ob := (List.range (fvaSize (some (gp, fp, o)) vs)).map (fill ovfOff lay)
  obtain ⟨m₁, hw₁⟩ := writeBytes_some (f := m) (a := B - r) (ws := rb) (by
    intro i hi; simp only [rb, List.length_map, List.length_range] at hi; exact hmR i hi)
  obtain ⟨m₂, hw₂⟩ := writeBytes_some (f := m₁) (a := B) (ws := ob) (by
    intro i hi
    simp only [ob, List.length_map, List.length_range] at hi
    rw [writeBytes_eq hw₁]
    split
    · rename_i h; simp only [rb, List.length_map, List.length_range] at h; omega
    · exact hmO i hi)
  refine ⟨m₂, .va hr (by simp [rb]) (by simp [ob]) (fun x hx => ?_) hw₁ hw₂⟩
  obtain ⟨hl8, hpf⟩ := fvaLayout_slot gp fp o vs x hx
  obtain ⟨pl, ws⟩ := x
  cases pl with
  | reg a =>
    simp only [PlaceFits] at hpf
    intro i hi
    simp only [rb, List.getElem?_map, List.getElem?_range (by simp only at hl8 hi; omega : a + i < vaRegSaveSize),
      Option.map_some, Option.some.injEq]
    exact fill_slot regOff regOff_sel lay hd _ hx a rfl i hi
  | ovf a =>
    simp only [PlaceFits] at hpf
    intro i hi
    have : a + i < fvaSize (some (gp, fp, o)) vs := by
      simp only at hl8 hi; simp only [fvaSize]; omega
    simp only [ob, List.getElem?_map, List.getElem?_range this, Option.map_some, Option.some.injEq]
    exact fill_slot ovfOff ovfOff_sel lay hd _ hx a rfl i hi

/-! ### Lists of related values -/

theorem LRel.mem_left {α β : Type} {R : α → β → Prop} :
    ∀ {xs : List α} {ys : List β}, LRel R xs ys → ∀ x ∈ xs, ∃ y ∈ ys, R x y
  | _, _, .nil, x, hx => by simp at hx
  | _, _, .cons h hr, x, hx => by
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨_, List.mem_cons_self, h⟩
    · obtain ⟨y, hy, h'⟩ := LRel.mem_left hr x hx
      exact ⟨y, List.mem_cons_of_mem _ hy, h'⟩

theorem LRel.zip_take_drop {α β γ : Type} {R : α × β → γ → Prop} :
    ∀ (n : Nat) {xs : List α} {vs : List β} {fvs : List γ}, LRel R (xs.zip vs) fvs → xs.length = vs.length →
      LRel R ((xs.take n).zip (vs.take n)) (fvs.take n) ∧ LRel R ((xs.drop n).zip (vs.drop n)) (fvs.drop n)
  | 0, _, _, _, h, _ => by simpa using ⟨LRel.nil, h⟩
  | n + 1, [], vs, fvs, h, hl => by
    cases vs with
    | cons => simp at hl
    | nil => cases h; exact ⟨.nil, .nil⟩
  | n + 1, x :: xs, [], fvs, h, hl => by simp at hl
  | n + 1, x :: xs, v :: vs, fvs, h, hl => by
    cases h with
    | cons hr h' =>
      obtain ⟨h1, h2⟩ := LRel.zip_take_drop n h' (by simpa using hl)
      exact ⟨.cons hr h1, h2⟩

/-! ### The installation's blocks -/

/-- The installation changes the two areas' blocks only. -/
theorem vaInstall_other {R O b : BlockId} (hR : b ≠ R) (hO : b ≠ O) :
    ∀ (lay : List VaSlot) (m : Mem), (m.vaInstall R O lay).blocks b = m.blocks b
  | [], _ => rfl
  | ⟨pl, bs, arg, gp, fp, ovf⟩ :: r, m => by
    have hset : ∀ (b' : BlockId) (off : Nat), b ≠ b' → (m.setAt b' off bs).blocks b = m.blocks b := by
      intro b' off h
      unfold Mem.setAt; split
      · exact VerifiedCC.Proof.CStep.update_ne _ _ h
      · rfl
    cases pl with
    | reg o =>
      simp only [Mem.vaInstall]
      rw [vaInstall_other hR hO r]; exact hset R o hR
    | ovf o =>
      simp only [Mem.vaInstall]
      rw [vaInstall_other hR hO r]; exact hset O o hO

/-! ### Calls -/

/-- A function making a call through a variadic type keeps the
outgoing argument area (`Cfg.Func.callsOut`, `callsVa` for a direct
call). -/
theorem callsOut_of_va {gs : List Cfg.Unit} {u : Nat} {fn : Func} {dst : Option ATemp} {g : Callee} {sig : Sig}
    {args : List AExpr} {body : List Inst} {term : Term}
    (hc : CodeAt gs u fn (.op (.call dst g sig args) :: body) term) (hv : sig.va = true) :
    fn.callsOut = true := by
  obtain ⟨hmem, l, blk, hlb, hsuf, -⟩ := hc
  have hin := hsuf.subset List.mem_cons_self
  unfold Func.callsOut
  rw [Bool.or_eq_true]
  cases g with
  | indirect p =>
    exact .inl (List.any_eq_true.2 ⟨(l, blk), hlb, List.any_eq_true.2 ⟨_, hin, rfl⟩⟩)
  | direct g' =>
    refine .inr ?_
    unfold Func.callsVa
    exact List.any_eq_true.2 ⟨(l, blk), hlb, List.any_eq_true.2 ⟨_, hin, hv⟩⟩

/-- `run_above`, past the outgoing area: a live block of the stack is
the running activation's (above its outgoing area), or above its frame. -/
theorem run_above_out {FL : FlatLayout} {ta : TA} {m : Mem} {ca : Cfg.Act} {fa : FAct} {stk : List Cfg.Frame}
    {fstk : List FFrame} {C : List ActiveCall} (hown : StackOwn FL ta m (ca.live ++ stkLive stk) C)
    (ha : ActRel FL ta m ca fa) (hs : StackRel FL ta m stk fstk) (hf : Fits FL fa (stkSp FL fstk)) (hn : Nested FL fstk)
    (hva : VaOutStk m stk fstk) (hC : ∀ y, FL.stackLo ≤ y → y < fa.base → ∃ c ∈ C, c.Holds y)
    (hout : fa.fl.outArea ≤ fa.fl.size) :
    ∀ b blk x, m.blocks b = some blk → blk.alive = true → ta b = some x →
      OutStack FL x blk.size ∨ fa.sp + fa.fl.outArea ≤ x := by
  intro b blk x hb hal hx
  have hc := hf.caller; have := hf.sp_eq; have hh := hf.hi; have hlo := hf.lo
  rcases hown b blk x hb hal hx with hout' | hb' | ⟨-, hlo', hpos, hnh⟩
  · exact .inl hout'
  rotate_right
  · refine .inr (Classical.byContradiction fun hlt => ?_)
    obtain ⟨c, hc', hh'⟩ := hC x hlo' (by omega)
    exact hnh 0 hpos c hc' (by simpa using hh')
  · rcases List.mem_append.1 hb' with hb' | hb'
    · rcases live_loc ha (by omega) hf.sp_eq hb' hb hx with h | ⟨_, _, _, rfl, _⟩
      · exact .inr h.2.2.1
      · exact .inr (by omega)
    · have := (stk_avoid hs hn hva b hb' blk x hb hx).1
      exact .inr (by omega)

end VerifiedCC.Bridge.CallStep
