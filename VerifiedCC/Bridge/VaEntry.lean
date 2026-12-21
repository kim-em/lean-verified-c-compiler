/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Bridge.CallLemmas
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

end VerifiedCC.Bridge.CallStep
