/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Bridge.VaArgBack

/-!
# The memory bridge: `va_arg`

`va_arg` (`IR.InstrStep.vaArgReg` ... `vaArgSseOvf`) simulated by the
flat machine's arm (`Cfg.FAct.instr`, `Cfg.fvaArgStep`). The source's
step is taken at the placement `fixA ta S m` of the blocks `S` its
reading of the `va_list` reveals (`vaBlocks`): if there is none there,
the IR goes wrong (`Cfg.Step.vaArgPlacedUB`); otherwise the reading is
one at `m` (`MemInv.vaRead_back`), with the values the flat bytes
spell.
-/

namespace VerifiedCC.Bridge

open C IR Flat

variable {ta : TA} {f : FMem}

/-! ### Flat bytes -/

/-- Writing back the bytes a flat memory holds changes nothing. -/
theorem writeBytes_self {f : FMem} {a : Nat} {ws : List (BitVec 8)} (h : readBytes f a ws.length = some ws) :
    writeBytes f a ws = some f := by
  obtain ⟨hl, hall⟩ := readBytes_spec h
  unfold writeBytes
  rw [if_pos (by simp only [List.all_eq_true, List.mem_range]; intro i hi; rw [hall i hi]; rfl)]
  congr 1; funext j
  split
  · rename_i hj
    have := hall (j - a) (by omega)
    rw [Nat.add_sub_cancel' hj.1] at this
    rw [this, List.getElem?_eq_getElem]
  · rfl

/-! ### Blocks that keep their kind, type and size -/

theorem writable_congr {blk blk' : Block} (hk : blk'.kind = blk.kind) (ht : blk'.ty = blk.ty)
    (hs : blk'.size = blk.size) {off n : Nat} : blk'.WritableBytes off n ↔ blk.WritableBytes off n := by
  unfold Block.WritableBytes Block.WritableAt Block.isWritable Block.ConstAt
  rw [hk, ht, hs]

/-- `NoVolHit` back along `Keeps`. -/
theorem noVolHit_keeps {m m' : Mem} (hk : Keeps m m') {b : BlockId} {off n : Nat}
    (h : NoVolHit m' b off n) : NoVolHit m b off n := by
  intro blk hb hv
  obtain ⟨blk', hb', hs, -, -, -, -, -⟩ := hk.kept b blk hb
  exact h blk' hb' ((volBits_congr (hk.ty b blk blk' hb hb') hs).2 hv)

/-- `NoVolHit` forward along `Keeps`. -/
theorem noVolHit_keeps' {m m' : Mem} (hk : Keeps m m') {b : BlockId} {off n : Nat}
    (h : NoVolHit m b off n) : NoVolHit m' b off n := by
  intro blk' hb' hv
  cases hb : m.blocks b with
  | none => rw [hk.gone b hb] at hb'; cases hb'
  | some blk =>
    obtain ⟨blk'', hb'', hs, -, -, -, -, -⟩ := hk.kept b blk hb
    rw [hb'] at hb''; cases hb''
    exact h blk hb ((volBits_congr (hk.ty b blk blk' hb hb') hs).1 hv)

theorem noVolHit_fixA {S : List BlockId} {m : Mem} {b : BlockId} {off n : Nat}
    (h : NoVolHit (fixA ta S m) b off n) : NoVolHit m b off n := by
  intro blk hb hv
  obtain ⟨a, e⟩ := fixBlk_eq (ta := ta) S b blk
  refine h (fixBlk ta S b blk) (by simp [hb]) ?_
  rw [e]; exact (volBits_congr (blk := blk) rfl rfl).2 hv

/-- A decode keeps every block's kind, type and size. -/
theorem decode_keeps {m m' : Mem} {c : Chunk} {bs : List AByte} {v : Val} (h : Mem.Decode m c bs m' v) : Keeps m m' := by
  cases h with
  | ptrWhole | fnWhole => exact Keeps.refl _
  | ptrInts _ hr => exact (Keeps.ofGrow (revealFrags_grow hr)).trans (Keeps.ofBlocks rfl)
  | fnInts _ hr => exact Keeps.ofGrow (revealFrags_grow hr)
  | ptrIndet _ hr | fnIndet _ hr => exact Keeps.ofGrow (revealFrags_grow hr)
  | int he | bool he | flt he | cplx he => exact Keeps.ofGrow (exposeFrags_grow he)
  | indet _ _ he => exact Keeps.ofGrow (exposeFrags_grow he)

theorem load_keeps {m m' : Mem} {c : Chunk} {al : Nat} {p : Ptr} {b : BlockId} {off : Nat} {v : Val}
    (h : m.Load c al p b off m' v) : Keeps m m' := by
  cases h with
  | mk _ _ hd => exact (Keeps.ofBlocks (by simp)).trans (decode_keeps hd)

/-- A block of the later memory along `Keeps` was there, alike. -/
theorem keeps_back {m m' : Mem} (hk : Keeps m m') {b : BlockId} {blk' : Block} (hb' : m'.blocks b = some blk') :
    ∃ blk, m.blocks b = some blk ∧ blk'.size = blk.size ∧ blk'.alive = blk.alive ∧ blk'.kind = blk.kind ∧
      blk'.ty = blk.ty := by
  cases hb : m.blocks b with
  | none => rw [hk.gone b hb] at hb'; cases hb'
  | some blk =>
    obtain ⟨blk'', hb'', hs, -, hal, hkd, -, -⟩ := hk.kept b blk hb
    rw [hb'] at hb''; cases hb''
    exact ⟨blk, rfl, hs, hal, hkd, hk.ty b blk blk' hb hb'⟩

/-! ### What the reads give -/

namespace MemInv

variable {m : Mem}

/-- A pointer member's reading (`VaPtrField`) of bytes related to the
flat `ws`: no pointer (`VaPtrField.none`), or one whose target `ws`
spell. -/
theorem vaPtrField_tgt (hI : MemInv ta m f) {bs : List AByte} {ws : List (BitVec 8)} (hl : bs.length = 8)
    (hwl : ws.length = 8) (hrel : ∀ i (hi : i < 8), ByteRel ta m (bs[i]'(by omega)) (ws[i]'(by omega)))
    {m' : Mem} {q : Ptr} (h : VaPtrField m bs m' q) (hI' : MemInv ta m' f) :
    q = .addr 0 ∨ ∃ t, PtrTgt ta m' q t ∧ ofBytes 64 ws = BitVec.ofNat 64 t := by
  cases h with
  | none => exact .inl rfl
  | dec hd =>
    right
    generalize hv : (Val.ptr q) = v at hd
    cases hd with
    | ptrWhole hw =>
      cases hv
      have hxs := wholePtr_eq hw
      have h0 := hrel 0 (by omega)
      simp only [hxs, List.getElem_map, List.getElem_range] at h0
      obtain ⟨-, t₀, ht₀, -⟩ := h0
      refine ⟨t₀, ht₀, ?_⟩
      have : ws = bytesOf (BitVec.ofNat 64 t₀) 8 := by
        apply List.ext_getElem (by rw [length_bytesOf, hwl])
        intro i h1 h2
        have hi := hrel i (by omega)
        simp only [hxs, List.getElem_map, List.getElem_range] at hi
        obtain ⟨-, t', ht', he⟩ := hi
        have e := PtrTgt.unique ht₀ ht'
        subst e
        unfold addrByte at he
        rw [List.getElem?_eq_getElem h2] at he
        exact (Option.some.inj he).symm
      rw [this]
      exact ofBytes_bytesOf (n := 8) _
    | @ptrInts _ m₀ ints p hw hr hi hp =>
      cases hv
      have hg := revealFrags_grow hr
      have hI₀ : MemInv ta m₀ f := hI'.congr rfl rfl rfl rfl
      have hints := hI₀.intBytes_eq (xs := bs) (ws := ws) (by omega)
        (fun i hi => (hg.memExt ta).byteRel (hrel i (by omega))) hi
      subst hints
      exact ⟨_, PtrTgt.congr rfl (hI₀.intToPtr_tgt hp), by apply BitVec.eq_of_toNat_eq; simp [ofBytes]⟩
    | ptrIndet => cases hv
    | indet h₁ => exact absurd rfl h₁

/-- An offset member's reading, of bytes related to the flat `ws`: the
value `ws` spell. -/
theorem decodeOff_eq (hI : MemInv ta m f) {bs : List AByte} {ws : List (BitVec 8)} (hl : bs.length = 4)
    (hwl : ws.length = 4) (hrel : ∀ i (hi : i < 4), ByteRel ta m (bs[i]'(by omega)) (ws[i]'(by omega)))
    {m' : Mem} {g : Int} (h : Mem.Decode m (.int 4 false) bs m' (.int g)) (hI' : MemInv ta m' f) :
    g.toNat = (ofBytes 32 ws).toNat := by
  generalize hv : (Val.int g) = v at h
  cases h with
  | int he hi =>
    have hg := exposeFrags_grow he
    have hints := hI'.intBytes_eq (xs := bs) (ws := ws) (by omega)
      (fun i hi => (hg.memExt ta).byteRel (hrel i (by omega))) hi
    subst hints
    cases hv
    rename_i ints
    have hlt := natOfBytes_lt ints
    rw [hwl] at hlt
    simp [C.intOfBytes, ofBytes, Nat.mod_eq_of_lt hlt]
  | indet => split at hv <;> cases hv

/-- The flat bytes of a field of the structure, related to its bytes. -/
theorem field_rel {m' : Mem} {blk : Block} {off : Nat} {ws : List (BitVec 8)} (hwl : ws.length = 24)
    (hrel : ∀ i (hi : i < 24), ByteRel ta m' (blk.contents (off + i)) (ws[i]'(by omega))) {k n : Nat}
    (hk : k + n ≤ 24) :
    ∀ i (hi : i < n), ByteRel ta m' ((Mem.getBytes blk (off + k) n)[i]'(by simp [Mem.getBytes]; omega))
      (((ws.drop k).take n)[i]'(by simp; omega)) := by
  intro i hi
  have := hrel (k + i) (by omega)
  simp only [Mem.getBytes, List.getElem_map, List.getElem_range, List.getElem_take, List.getElem_drop]
  rwa [Nat.add_assoc]

/-- **The reading of the `va_list`** at the placement `fixA ta S m` of
its reveals is one at `m`, at the structure's block and offset, to a
memory with the invariant, and its values are those the flat bytes of
the structure spell. -/
theorem vaGet_sim (hI : MemInv ta m f) {q : Ptr} {tt : Nat} (hq : PtrTgt ta m q tt) {b : BlockId} {off : Nat}
    {blk : Block} (hres : m.Resolve (m.norm q) C.vaListSize 8 b off) (hb : m.blocks b = some blk) {fo : Nat}
    (hfo : fo ≤ 4) {S : List BlockId} (hS : S = vaBlocks (m.commit q true) blk off fo)
    {b' off' : BlockId} {blkM : Block} {M₁ M₂ M₃ : Mem} {g : Int} {ovf reg : Ptr}
    (hRM : (fixA ta S m).Resolve ((fixA ta S m).norm q) C.vaListSize 8 b' off') (hbM : (fixA ta S m).blocks b' = some blkM)
    (hd₁ : Mem.Decode ((fixA ta S m).commit q true) (.int 4 false) (Mem.getBytes blkM (off' + fo) 4) M₁ (.int g))
    (hd₂ : VaPtrField M₁ (Mem.getBytes blkM (off' + 8) 8) M₂ ovf)
    (hd₃ : VaPtrField M₂ (Mem.getBytes blkM (off' + 16) 8) M₃ reg) :
    b' = b ∧ off' = off ∧ ∃ m₁ m₂, Mem.Decode (m.commit q true) (.int 4 false) (Mem.getBytes blk (off + fo) 4) m₁ (.int g) ∧
      VaPtrField m₁ (Mem.getBytes blk (off + 8) 8) m₂ ovf ∧ VaPtrField m₂ (Mem.getBytes blk (off + 16) 8) M₃ reg ∧
      MemInv ta M₃ f ∧ MemExt ta ta m M₃ ∧ Keeps m M₃ ∧
      ∃ a₀ ws, ta b = some a₀ ∧ tt = a₀ + off ∧ blk.alive = true ∧ blk.isObject = true ∧
        off + C.vaListSize ≤ blk.size ∧ readBytes f tt 24 = some ws ∧
        g.toNat = (ofBytes 32 ((ws.drop fo).take 4)).toNat ∧
        (ovf = .addr 0 ∨ ∃ t, PtrTgt ta M₃ ovf t ∧ ofBytes 64 ((ws.drop 8).take 8) = BitVec.ofNat 64 t) ∧
        (reg = .addr 0 ∨ ∃ t, PtrTgt ta M₃ reg t ∧ ofBytes 64 ((ws.drop 16).take 8) = BitVec.ofNat 64 t) := by
  rw [fixA_norm] at hRM
  obtain ⟨rfl, rfl⟩ := resolve_same hRM hres
  obtain ⟨m₁, m₂, m₃, hd₁', hd₂', hd₃', hI₁, hI₂, hI₃, he₁, he₂, he₃, e₃, ha⟩ :=
    hI.vaRead_back hb (hS ▸ fun x hx => hx) hbM hd₁ hd₂ hd₃
  have e : M₃ = m₃ := by
    rw [← e₃]; exact fixA_of_addressed fun x hx blk' hb' => ha x (hS ▸ hx) blk' hb'
  subst e
  have hmc : MemExt ta ta m (m.commit q true) := MemExt.ofBlocks (by simp)
  have hkc : Keeps m (m.commit q true) := Keeps.ofBlocks (by simp)
  obtain ⟨a₀, hal, ho, hta, hoff, rfl⟩ := hI.va_loc hq hres hb
  obtain ⟨ws, hread⟩ := hI.read_some hb hal ho hta hoff
  obtain ⟨hwl, hrel⟩ := hI.read_rel hb hal ho hta hoff hread
  have hwl' : ws.length = 24 := hwl
  have hrelc := fun i hi => hmc.byteRel (hrel i hi)
  have hrel₁ := fun i hi => (he₁.ext ta).byteRel (hrelc i hi)
  have hrel₂ := fun i hi => (he₂.ext ta).byteRel (hrel₁ i hi)
  refine ⟨rfl, rfl, m₁, m₂, hd₁', hd₂', hd₃', hI₃, hmc.trans ((he₁.ext ta).trans ((he₂.ext ta).trans (he₃.ext ta))),
    hkc.trans (he₁.keeps.trans (he₂.keeps.trans he₃.keeps)), a₀, ws, hta, rfl, hal, ho, hoff, hread, ?_, ?_, ?_⟩
  · exact (hI.commit q true).decodeOff_eq (by simp [Mem.getBytes]) (by simp; omega)
      (field_rel hwl' hrelc (by omega)) hd₁' hI₁
  · rcases hI₁.vaPtrField_tgt (by simp [Mem.getBytes]) (by simp; omega) (field_rel hwl' hrel₁ (by omega)) hd₂' hI₂ with
      h | ⟨t, ht, e⟩
    · exact .inl h
    · exact .inr ⟨t, (he₃.ext ta).ptrTgt ht, e⟩
  · rcases hI₂.vaPtrField_tgt (by simp [Mem.getBytes]) (by simp; omega) (field_rel hwl' hrel₂ (by omega)) hd₃' hI₃ with
      h | ⟨t, ht, e⟩
    · exact .inl h
    · exact .inr ⟨t, ht, e⟩

theorem _root_.VerifiedCC.Bridge.aChunk_size (fn : Bool) (t : Sty) : (aChunk fn t).size = t.width / 8 := by
  have h := chunk_size t
  cases fn
  · exact h
  · cases t with
    | ptr => rfl
    | _ => exact h

/-- **The argument's read** (`aChunk`): the flat bytes at the target,
and a related read by the source. -/
theorem aLoad_sim (hI : MemInv ta m f) {fn : Bool} {t : Sty} {al : Nat} {p : Ptr} {tt : Nat} {b : BlockId} {off : Nat}
    {m₀ : Mem} {v₀ : Val} (hp : PtrTgt ta m p tt) (hL : m.Load (aChunk fn t) al p b off m₀ v₀) :
    ∃ ws, readBytes f tt (aChunk fn t).size = some ws ∧ ∃ m' v, m.Load (aChunk fn t) al p b off m' v ∧
      MemInv ta m' f ∧ MemExt ta ta m m' ∧ Keeps m m' ∧ TRel ta m' t v (ofBytes t.width ws) := by
  cases fn with
  | false =>
    obtain ⟨ws, hread, m', v, hL', hI', hext, hk, hv⟩ := hI.load (chunk_ne_bool t) hp hL
    exact ⟨ws, hread, m', v, hL', hI', hext, hk, load_trel hL' hv⟩
  | true =>
    cases t with
    | ptr =>
      have hL : Mem.Load m .fnPtr al p b off m₀ v₀ := hL
      obtain ⟨ws, hread, m', v, hL', hI', hext, hk, hv⟩ := hI.load (c := .fnPtr) (by decide) hp hL
      refine ⟨ws, hread, m', v, hL', hI', hext, hk, ⟨hv, fun i e => ?_, fun _ _ => rfl, ?_⟩⟩
      · subst e; rcases load_fn_val hL' with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
      · rcases load_fn_val hL' with ⟨_, h⟩ | ⟨_, h⟩ <;> subst h <;> trivial
    | int w s' =>
      have hL : Mem.Load m (Cfg.chunkOf (.int w s')) al p b off m₀ v₀ := hL
      obtain ⟨ws, hread, m', v, hL', hI', hext, hk, hv⟩ := hI.load (chunk_ne_bool _) hp hL
      exact ⟨ws, hread, m', v, hL', hI', hext, hk, load_trel (t := .int w s') hL' hv⟩
    | flt fm =>
      have hL : Mem.Load m (Cfg.chunkOf (.flt fm)) al p b off m₀ v₀ := hL
      obtain ⟨ws, hread, m', v, hL', hI', hext, hk, hv⟩ := hI.load (chunk_ne_bool _) hp hL
      exact ⟨ws, hread, m', v, hL', hI', hext, hk, load_trel hL' hv⟩

end MemInv

end VerifiedCC.Bridge

namespace VerifiedCC.Bridge

open C IR Flat

variable {ta : TA} {f : FMem}

/-- What every `va_arg` step reads first: the `va_list` pointer, the
structure's block and offset, and that it has no volatile byte. -/
theorem vaArg_data {X : Cfg.Ctx} {ρ : Cfg.Temps} {t : Sty} {x : Temp t} {p : Expr .ptr} {fn : Bool} {m : Mem}
    {ρ₁ : Cfg.Temps} {m₁ : Mem} (hs : InstrStep X ρ (.vaArg x p fn) m ρ₁ m₁) :
    ∃ q b off blk, p.eval X ρ = some (.ptr q) ∧ m.Resolve (m.norm q) C.vaListSize 8 b off ∧ m.blocks b = some blk ∧
      NoVolHit m b off C.vaListSize := by
  cases hs with
  | vaArgReg _ hp hg _ _ _ _ _ _ hn => cases hg with | mk hR hb => exact ⟨_, _, _, _, hp, hR, hb, hn⟩
  | vaArgOvf _ hp hg _ _ _ _ _ _ hn => cases hg with | mk hR hb => exact ⟨_, _, _, _, hp, hR, hb, hn⟩
  | vaArgSse _ hp hg _ _ _ _ _ _ hn => cases hg with | mk hR hb => exact ⟨_, _, _, _, hp, hR, hb, hn⟩
  | vaArgSseOvf _ hp hg _ _ _ _ _ _ hn => cases hg with | mk hR hb => exact ⟨_, _, _, _, hp, hR, hb, hn⟩

/-- Writing related bytes into a live object's block. -/
theorem MemInv.setAt_rel {m : Mem} (hI : MemInv ta m f) {b : BlockId} {blk : Block} {a off : Nat}
    (hb : m.blocks b = some blk) (hal : blk.alive = true) (ho : blk.isObject = true) (hta : ta b = some a)
    {bs : List AByte} {ws : List (BitVec 8)} (hlen : ws.length = bs.length) (hoff : off + bs.length ≤ blk.size)
    (hrel : ∀ i (h : i < bs.length), ByteRel ta m bs[i] (ws[i]'(hlen ▸ h))) {f' : FMem}
    (hw : writeBytes f (a + off) ws = some f') :
    MemInv ta (m.setAt b off bs) f' ∧ MemExt ta ta m (m.setAt b off bs) ∧ Keeps m (m.setAt b off bs) := by
  have e : m.setAt b off bs = m.update b (Mem.setBytes blk off bs) := by unfold Mem.setAt; rw [hb]
  rw [e]
  refine ⟨hI.setBytes hb hal ho hta hlen hoff hrel (writeBytes_eq hw), ⟨fun _ _ => rfl, fun b' blk' h => ?_⟩,
    Keeps.setBytes hb off bs⟩
  by_cases hbb : b' = b
  · subst hbb; rw [hb] at h; cases h; exact ⟨Mem.setBytes blk off bs, by simp, rfl, id⟩
  · exact ⟨blk', by simp [hbb, h], rfl, id⟩

end VerifiedCC.Bridge
