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

namespace VerifiedCC.Bridge

open C IR Flat

variable {ta : TA} {f : FMem}

/-! ### Flat reads and writes of parts of the structure -/

theorem readBytes_sub {f : FMem} {a n : Nat} {ws : List (BitVec 8)} (h : readBytes f a n = some ws) {k l : Nat}
    (hkl : k + l ≤ n) : readBytes f (a + k) l = some ((ws.drop k).take l) := by
  obtain ⟨hl, hall⟩ := readBytes_spec h
  apply (mapM_eq_some_iff _ _ _).2
  refine ⟨by simp; omega, fun i hi => ?_⟩
  simp only [List.length_range] at hi
  simp only [List.getElem_range, List.getElem_take, List.getElem_drop]
  rw [Nat.add_assoc]; exact hall (k + i) (by omega)

theorem readBytes_writeBytes_of_le {f f' : FMem} {a c n : Nat} {ws : List (BitVec 8)}
    (hw : writeBytes f a ws = some f') (hle : a + ws.length ≤ c) : readBytes f' c n = readBytes f c n := by
  unfold readBytes
  have : (fun i => f' (c + i)) = fun i => f (c + i) := by
    funext i; rw [writeBytes_eq hw, if_neg (by omega)]
  rw [this]

theorem writeBytes_of_read {f : FMem} {a n : Nat} {ws : List (BitVec 8)} (h : readBytes f a n = some ws)
    {k : Nat} {bs : List (BitVec 8)} (hk : k + bs.length ≤ n) : ∃ f', writeBytes f (a + k) bs = some f' := by
  obtain ⟨hl, hall⟩ := readBytes_spec h
  refine writeBytes_some fun i hi => ?_
  rw [Nat.add_assoc, hall (k + i) (by omega)]; rfl

theorem touches_sub {R : Nat → Bool} {a n : Nat} (h : Flat.touches R a n = false) {k l : Nat} (hkl : k + l ≤ n) :
    Flat.touches R (a + k) l = false := by
  simp only [Flat.touches, List.any_eq_false, List.mem_range] at h ⊢
  intro i hi; rw [Nat.add_assoc]; exact h (k + i) (by omega)

/-- A block along `Keeps`, alike. -/
theorem keeps_obj {m m' : Mem} (hk : Keeps m m') {b : BlockId} {blk : Block} (hb : m.blocks b = some blk) :
    ∃ blk', m'.blocks b = some blk' ∧ blk'.size = blk.size ∧ blk'.alive = blk.alive ∧
      blk'.isObject = blk.isObject ∧ ∀ o n, blk'.WritableBytes o n ↔ blk.WritableBytes o n := by
  obtain ⟨blk', hb', hs, -, hal, hkd, -, -⟩ := hk.kept b blk hb
  exact ⟨blk', hb', hs, hal, by unfold Block.isObject; rw [hkd],
    fun o n => writable_congr hkd (hk.ty b blk blk' hb hb') hs⟩

/-- A later block's writable bytes along `Keeps` are the earlier one's. -/
theorem writable_back {m m' : Mem} (hk : Keeps m m') {b : BlockId} {blk blk' : Block} (hb : m.blocks b = some blk)
    (hb' : m'.blocks b = some blk') {o n : Nat} (h : blk'.WritableBytes o n) : blk.WritableBytes o n := by
  obtain ⟨blk₀, h₀, hs, -, hkd, hty⟩ := keeps_back hk hb'
  rw [hb] at h₀; cases h₀
  exact (writable_congr hkd hty hs).1 h

/-- The source's memory after `va_arg`'s cursor write, and the flat
one's: a write of related bytes to the structure's block. -/
theorem MemInv.cursor_write {m m' : Mem} (hk : Keeps m m') (hI' : MemInv ta m' f) {b : BlockId} {blk : Block}
    {a off : Nat} (hb : m.blocks b = some blk) (hal : blk.alive = true) (ho : blk.isObject = true)
    (hta : ta b = some a) {k : Nat} {bs : List AByte} {ws : List (BitVec 8)} (hlen : ws.length = bs.length)
    (hoff : off + k + bs.length ≤ blk.size)
    (hrel : ∀ i (h : i < bs.length), ByteRel ta m' bs[i] (ws[i]'(hlen ▸ h))) {f' : FMem}
    (hw : writeBytes f (a + off + k) ws = some f') :
    MemInv ta (m'.setAt b (off + k) bs) f' ∧ MemExt ta ta m' (m'.setAt b (off + k) bs) ∧
      Keeps m' (m'.setAt b (off + k) bs) := by
  obtain ⟨blk', hb', hs, hal', ho', -⟩ := keeps_obj hk hb
  exact hI'.setAt_rel hb' (hal' ▸ hal) (ho' ▸ ho) hta hlen (by omega) hrel (by rwa [Nat.add_assoc] at hw)

end VerifiedCC.Bridge

namespace VerifiedCC.Bridge

open C IR Flat

variable {ta : TA} {f : FMem}

/-- **The argument's read**, at the memory `L` after the reading of the
structure: the flat machine's, and the source's, rebuilt to a memory
related to the flat one. -/
theorem argRead {m L : Mem} {R V : Nat → Bool} (hR : Avoids ta m R fun _ => true) (hV : VolAt ta m V)
    (hkL : Keeps m L) (hIL : MemInv ta L f) {fn : Bool} {t : Sty} {q' : Ptr} {t' : Nat} (ht' : PtrTgt ta L q' t')
    {bq : BlockId} {oq : Nat} {m₂ : Mem} {v : Val} (hL : L.Load (aChunk fn t) 8 q' bq oq m₂ v)
    (hnv : NoVolHit m₂ bq oq (aChunk fn t).size) :
    ∃ ws m₂' v', Cfg.loadBytes (fun x => R x || V x) f t' (t.width / 8) = some ws ∧
      L.Load (aChunk fn t) 8 q' bq oq m₂' v' ∧ NoVolHit m₂' bq oq (aChunk fn t).size ∧ MemInv ta m₂' f ∧
      MemExt ta ta L m₂' ∧ Keeps L m₂' ∧ TRel ta m₂' t v' (ofBytes t.width ws) := by
  obtain ⟨ws, hread, m₂', v', hL', hI', hext, hk, hv⟩ := hIL.aLoad_sim ht' hL
  obtain ⟨blk, a, hb, hal, ho, hta, hoff, rfl⟩ := hIL.load_loc ht' hL
  have hnvL := noVolHit_keeps (load_keeps hL) hnv
  have hRL := (hR.keeps hkL (fun _ _ => rfl) (selOK_const _)).touches hb hal ho rfl hta hoff
  have hVL := (hV.keeps hkL (fun _ _ => rfl)).touches hb hal ho hta hoff hnvL
  refine ⟨ws, m₂', v', ?_, hL', noVolHit_keeps' hk hnvL, hI', hext, hk, hv⟩
  rw [aChunk_size] at hread hRL hVL
  simp only [Cfg.loadBytes, touches_or, hRL, hVL, Bool.or_false, Bool.false_eq_true, ↓reduceIte, hread]

end VerifiedCC.Bridge

namespace VerifiedCC.Bridge

open C IR Flat

variable {ta : TA} {f : FMem}

/-- The result `va_arg` simulates: the flat step and a source step at
`m` to related states. -/
def VaArgOk (ta : TA) (X : Cfg.Ctx) (ρ : Cfg.Temps) (FL : FlatLayout) (a : Cfg.FAct) (R V W : Nat → Bool)
    (m : Mem) (f : FMem) (i : Instr) : Prop :=
  ∃ ρ' m' temps f', a.instr FL (fun x => R x || V x) W f i = some (temps, f') ∧
    InstrStep X ρ i m ρ' m' ∧ MemInv ta m' f' ∧ MemExt ta ta m m' ∧ Keeps m m' ∧ TempsRel ta m' ρ' temps

/-- **`va_arg` from the register save area** (`vaArgReg`), at the
placement `fixA ta S m`: a step at `m`, and the flat step. -/
theorem vaArgReg_sim {X : Cfg.Ctx} {ρ : Cfg.Temps} {FL : FlatLayout} {a : Cfg.FAct} {R V W : Nat → Bool} {m : Mem}
    (hI : MemInv ta m f) (hρ : TempsRel ta m ρ a.temps) (hR : Avoids ta m R fun _ => true) (hV : VolAt ta m V)
    (hW : Avoids ta m W wSel) {t : Sty} {x : Temp t} {p : Expr .ptr} {fn : Bool} {q : Ptr} {tt : Nat}
    (hpq : p.eval X ρ = some (.ptr q)) (hxa : a.eval FL p = some (BitVec.ofNat 64 tt)) (htt : PtrTgt ta m q tt)
    {b : BlockId} {off : Nat} {blk : Block} (hres : m.Resolve (m.norm q) C.vaListSize 8 b off)
    (hb : m.blocks b = some blk) (hnv : NoVolHit m b off C.vaListSize) {S : List BlockId}
    (hS : S = MemInv.vaBlocks (m.commit q true) blk off 0) (ht : t.isFlt = false)
    {b' off' : BlockId} {M₃ : Mem} {gp : Nat} {ovf reg q' : Ptr} {bq oq : Nat} {m₂ : Mem} {v : Val} {blk₂ : Block}
    (hg : C.VaListGet (fixA ta S m) q b' off' M₃ gp ovf reg) (hle : gp + 8 ≤ C.vaGpEnd)
    (hA : M₃.PtrAdd (M₃.norm reg) gp q') (hL : (M₃.commitAdd reg gp).Load (aChunk fn t) 8 q' bq oq m₂ v)
    (hnv₂ : NoVolHit m₂ bq oq (aChunk fn t).size) (hb₂ : m₂.blocks b' = some blk₂)
    (hwr : blk₂.WritableBytes off' 4) :
    VaArgOk ta X ρ FL a R V W m f (.vaArg x p fn) := by
  cases hg with
  | @mk _ _ g _ _ _ _ hRM hbM hd₁ hd₂ hd₃ =>
  obtain ⟨hbb, hoo, m₁, m₂₀, hd₁', hd₂', hd₃', hI₃, he₃, hk₃, a₀, ws, hta, rfl, hal, ho, hoff, hread, hgp, -, hreg⟩ :=
    hI.vaGet_sim htt hres hb (fo := 0) (by omega) hS hRM hbM hd₁ hd₂ hd₃
  subst b' off'
  have hlt := hI.lt_of_ptrTgt htt
  have hfit : a₀ + off + 24 ≤ 2 ^ 64 := by
    have := hI.lt_of_ptrTgt (p := .blk b (off + 24) .whole) (t := a₀ + (off + 24))
      ⟨blk, a₀, hb, hta, by unfold C.vaListSize at hoff; omega, rfl⟩
    omega
  rcases hreg with rfl | ⟨treg, htreg, hregb⟩
  · cases hA
  obtain ⟨t', ht', he⟩ := hI₃.ptrAdd_tgt htreg.norm hA
  have hmL : (M₃.commitAdd reg g.toNat).blocks = M₃.blocks := by simp
  have hkL : Keeps m (M₃.commitAdd reg g.toNat) := hk₃.trans (Keeps.ofBlocks hmL)
  obtain ⟨ws₂, m₂', v', hld, hL', hnv₂', hI₂, hext₂, hk₂, hv⟩ :=
    argRead hR hV hkL (hI₃.commitAdd _ _) (PtrTgt.congr hmL ht') hL hnv₂
  have hlt' := hI₃.lt_of_ptrTgt ht'
  -- The structure's block, after the read.
  have hk₂m : Keeps m m₂' := hkL.trans hk₂
  obtain ⟨blk', hb', -, -, -, hwiff⟩ := keeps_obj hk₂m hb
  have hwr₀ : blk.WritableBytes off 4 := writable_back (hkL.trans (load_keeps hL)) hb hb₂ hwr
  have hwr' : blk'.WritableBytes off 4 := (hwiff _ _).2 hwr₀
  -- The flat machine's writes.
  have hRs : Flat.touches R (a₀ + off) 24 = false := hR.touches hb hal ho rfl hta hoff
  have hVs : Flat.touches V (a₀ + off) 24 = false := hV.touches hb hal ho hta hoff hnv
  have hWs : Flat.touches W (a₀ + off) 24 = false :=
    hW.touches hb hal ho (wSel_of_writableBytes hwr₀ (by decide) (by unfold C.vaListSize at hoff; omega)) hta hoff
  obtain ⟨f₁, hw₁⟩ := writeBytes_of_read hread (k := 0) (bs := bytesOf (BitVec.ofNat 32 (g.toNat + 8)) 4)
    (by simp [length_bytesOf])
  have hr8 : readBytes f₁ (a₀ + off + 8) 8 = some ((ws.drop 8).take 8) := by
    rw [readBytes_writeBytes_of_le hw₁ (by simp [length_bytesOf])]
    exact readBytes_sub hread (by omega)
  have hb8 : bytesOf (ofBytes 64 ((ws.drop 8).take 8)) 8 = (ws.drop 8).take 8 :=
    bytesOf_ofBytes (n := 8) (by have := (readBytes_spec hread).1; simp; omega)
  have hw₂ : writeBytes f₁ (a₀ + off + 8) (bytesOf (ofBytes 64 ((ws.drop 8).take 8)) 8) = some f₁ := by
    have hl8 : ((ws.drop 8).take 8).length = 8 := by have := (readBytes_spec hread).1; simp; omega
    rw [hb8]; apply writeBytes_self; rw [hl8]; exact hr8
  obtain ⟨hIf, hextf, hkf⟩ := hI₂.cursor_write hk₂m hb hal ho hta (k := 0)
    (bs := (C.bytesOfInt 4 (g.toNat + 8 : Nat)).map AByte.int) (ws := bytesOf (BitVec.ofNat 32 (g.toNat + 8)) 4)
    (by simp [C.bytesOfInt, length_bytesOf]) (by simp [C.bytesOfInt]; unfold C.vaListSize at hoff; omega)
    (byteRel_int4 _) hw₁
  -- The flat step's fields.
  have hst : Cfg.fvaArgStep t.isFlt ws =
      { offAt := 0, src := t', off' := g.toNat + 8, ovf' := ofBytes 64 ((ws.drop 8).take 8) } := by
    have h40 : g.toNat ≤ 40 := by unfold C.vaGpEnd at hle; omega
    have hsrc : (ofBytes 64 ((ws.drop 16).take 8) + BitVec.ofNat 64 g.toNat).toNat = t' := by
      rw [hregb, show BitVec.ofNat 64 g.toNat = BitVec.ofInt 64 (g.toNat : Int) from (BitVec.ofInt_natCast _ _).symm,
        he, ofNat_toNat hlt']
    have hgp' : (ofBytes 32 (ws.take 4)).toNat = g.toNat := by simpa using hgp.symm
    simp only [Cfg.fvaArgStep, ht, Bool.false_eq_true, ↓reduceIte, List.drop_zero, hgp', h40, decide_true, hsrc]
  refine ⟨_, _, a.temps.set x (ofBytes t.width ws₂), f₁, ?_,
    .vaArgReg ht hpq (.mk hres hb hd₁' hd₂' hd₃') hle hA hL' hnv₂' hb' hwr' hnv, hIf,
    he₃.trans ((MemExt.ofBlocks hmL).trans (hext₂.trans hextf)), hk₂m.trans hkf,
    ((hρ.ext (he₃.trans ((MemExt.ofBlocks hmL).trans (hext₂.trans hextf)))).set x (hv.ext hextf))⟩
  have hrd : Cfg.loadBytes (fun x => R x || V x) f (a₀ + off) 24 = some ws := by
    simp only [Cfg.loadBytes, touches_or, hRs, hVs, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
    exact hread
  have hs₁ : Cfg.storeBytes (fun x => R x || V x) W f (a₀ + off + 0) (bytesOf (BitVec.ofNat 32 (g.toNat + 8)) 4) =
      some f₁ := by
    simp only [Cfg.storeBytes, length_bytesOf, touches_or, touches_sub hRs (by decide : 0 + 4 ≤ 24),
      touches_sub hVs (by decide : 0 + 4 ≤ 24), touches_sub hWs (by decide : 0 + 4 ≤ 24), Bool.or_false,
      Bool.false_eq_true, ↓reduceIte, hw₁]
  have hs₂ : Cfg.storeBytes (fun x => R x || V x) W f₁ (a₀ + off + 8) (bytesOf (ofBytes 64 ((ws.drop 8).take 8)) 8) =
      some f₁ := by
    simp only [Cfg.storeBytes, length_bytesOf, touches_or, touches_sub hRs (by decide : 8 + 8 ≤ 24),
      touches_sub hVs (by decide : 8 + 8 ≤ 24), touches_sub hWs (by decide : 8 + 8 ≤ 24), Bool.or_false,
      Bool.false_eq_true, ↓reduceIte, hw₂]
  simp only [Cfg.FAct.instr, hxa, Option.bind_eq_bind, Option.bind_some, ofNat_toNat hlt,
    show a₀ + off + 24 ≤ 2 ^ 64 from hfit, ↓reduceIte, hrd, hst, hld, hs₁, hs₂]
  rfl

/-- **`va_arg` of the SSE class from the register save area**
(`vaArgSse`), as `vaArgReg_sim`. -/
theorem vaArgSse_sim {X : Cfg.Ctx} {ρ : Cfg.Temps} {FL : FlatLayout} {a : Cfg.FAct} {R V W : Nat → Bool} {m : Mem}
    (hI : MemInv ta m f) (hρ : TempsRel ta m ρ a.temps) (hR : Avoids ta m R fun _ => true) (hV : VolAt ta m V)
    (hW : Avoids ta m W wSel) {t : Sty} {x : Temp t} {p : Expr .ptr} {fn : Bool} {q : Ptr} {tt : Nat}
    (hpq : p.eval X ρ = some (.ptr q)) (hxa : a.eval FL p = some (BitVec.ofNat 64 tt)) (htt : PtrTgt ta m q tt)
    {b : BlockId} {off : Nat} {blk : Block} (hres : m.Resolve (m.norm q) C.vaListSize 8 b off)
    (hb : m.blocks b = some blk) (hnv : NoVolHit m b off C.vaListSize) {S : List BlockId}
    (hS : S = MemInv.vaBlocks (m.commit q true) blk off 4) (ht : t.isFlt = true)
    {b' off' : BlockId} {M₃ : Mem} {gp : Nat} {ovf reg q' : Ptr} {bq oq : Nat} {m₂ : Mem} {v : Val} {blk₂ : Block}
    (hg : C.VaListGetFp (fixA ta S m) q b' off' M₃ gp ovf reg) (hle : gp + 16 ≤ C.vaFpEnd)
    (hA : M₃.PtrAdd (M₃.norm reg) gp q') (hL : (M₃.commitAdd reg gp).Load (aChunk fn t) 8 q' bq oq m₂ v)
    (hnv₂ : NoVolHit m₂ bq oq (aChunk fn t).size) (hb₂ : m₂.blocks b' = some blk₂)
    (hwr : blk₂.WritableBytes (off' + 4) 4) :
    VaArgOk ta X ρ FL a R V W m f (.vaArg x p fn) := by
  cases hg with
  | @mk _ _ g _ _ _ _ hRM hbM hd₁ hd₂ hd₃ =>
  obtain ⟨hbb, hoo, m₁, m₂₀, hd₁', hd₂', hd₃', hI₃, he₃, hk₃, a₀, ws, hta, rfl, hal, ho, hoff, hread, hgp, -, hreg⟩ :=
    hI.vaGet_sim htt hres hb (fo := 4) (by omega) hS hRM hbM hd₁ hd₂ hd₃
  subst b' off'
  have hlt := hI.lt_of_ptrTgt htt
  have hfit : a₀ + off + 24 ≤ 2 ^ 64 := by
    have := hI.lt_of_ptrTgt (p := .blk b (off + 24) .whole) (t := a₀ + (off + 24))
      ⟨blk, a₀, hb, hta, by unfold C.vaListSize at hoff; omega, rfl⟩
    omega
  rcases hreg with rfl | ⟨treg, htreg, hregb⟩
  · cases hA
  obtain ⟨t', ht', he⟩ := hI₃.ptrAdd_tgt htreg.norm hA
  have hmL : (M₃.commitAdd reg g.toNat).blocks = M₃.blocks := by simp
  have hkL : Keeps m (M₃.commitAdd reg g.toNat) := hk₃.trans (Keeps.ofBlocks hmL)
  obtain ⟨ws₂, m₂', v', hld, hL', hnv₂', hI₂, hext₂, hk₂, hv⟩ :=
    argRead hR hV hkL (hI₃.commitAdd _ _) (PtrTgt.congr hmL ht') hL hnv₂
  have hlt' := hI₃.lt_of_ptrTgt ht'
  -- The structure's block, after the read.
  have hk₂m : Keeps m m₂' := hkL.trans hk₂
  obtain ⟨blk', hb', -, -, -, hwiff⟩ := keeps_obj hk₂m hb
  have hwr₀ : blk.WritableBytes (off + 4) 4 := writable_back (hkL.trans (load_keeps hL)) hb hb₂ hwr
  have hwr' : blk'.WritableBytes (off + 4) 4 := (hwiff _ _).2 hwr₀
  -- The flat machine's writes.
  have hRs : Flat.touches R (a₀ + off) 24 = false := hR.touches hb hal ho rfl hta hoff
  have hVs : Flat.touches V (a₀ + off) 24 = false := hV.touches hb hal ho hta hoff hnv
  have hWs : Flat.touches W (a₀ + off) 24 = false :=
    hW.touches hb hal ho (wSel_of_writableBytes hwr₀ (by decide) (by unfold C.vaListSize at hoff; omega)) hta hoff
  obtain ⟨f₁, hw₁⟩ := writeBytes_of_read hread (k := 4) (bs := bytesOf (BitVec.ofNat 32 (g.toNat + 16)) 4)
    (by simp [length_bytesOf])
  have hr8 : readBytes f₁ (a₀ + off + 8) 8 = some ((ws.drop 8).take 8) := by
    rw [readBytes_writeBytes_of_le hw₁ (by simp only [length_bytesOf]; omega)]
    exact readBytes_sub hread (by omega)
  have hb8 : bytesOf (ofBytes 64 ((ws.drop 8).take 8)) 8 = (ws.drop 8).take 8 :=
    bytesOf_ofBytes (n := 8) (by have := (readBytes_spec hread).1; simp; omega)
  have hw₂ : writeBytes f₁ (a₀ + off + 8) (bytesOf (ofBytes 64 ((ws.drop 8).take 8)) 8) = some f₁ := by
    have hl8 : ((ws.drop 8).take 8).length = 8 := by have := (readBytes_spec hread).1; simp; omega
    rw [hb8]; apply writeBytes_self; rw [hl8]; exact hr8
  obtain ⟨hIf, hextf, hkf⟩ := hI₂.cursor_write hk₂m hb hal ho hta (k := 4)
    (bs := (C.bytesOfInt 4 (g.toNat + 16 : Nat)).map AByte.int) (ws := bytesOf (BitVec.ofNat 32 (g.toNat + 16)) 4)
    (by simp [C.bytesOfInt, length_bytesOf]) (by simp [C.bytesOfInt]; unfold C.vaListSize at hoff; omega)
    (byteRel_int4 _) hw₁
  -- The flat step's fields.
  have hst : Cfg.fvaArgStep t.isFlt ws =
      { offAt := 4, src := t', off' := g.toNat + 16, ovf' := ofBytes 64 ((ws.drop 8).take 8) } := by
    have h40 : g.toNat ≤ 160 := by unfold C.vaFpEnd C.vaRegSaveSize at hle; omega
    have hsrc : (ofBytes 64 ((ws.drop 16).take 8) + BitVec.ofNat 64 g.toNat).toNat = t' := by
      rw [hregb, show BitVec.ofNat 64 g.toNat = BitVec.ofInt 64 (g.toNat : Int) from (BitVec.ofInt_natCast _ _).symm,
        he, ofNat_toNat hlt']
    have hgp' : (ofBytes 32 ((ws.drop 4).take 4)).toNat = g.toNat := hgp.symm
    simp only [Cfg.fvaArgStep, ht, ↓reduceIte, hgp', h40, decide_true, hsrc]
  refine ⟨_, _, a.temps.set x (ofBytes t.width ws₂), f₁, ?_,
    .vaArgSse ht hpq (.mk hres hb hd₁' hd₂' hd₃') hle hA hL' hnv₂' hb' hwr' hnv, hIf,
    he₃.trans ((MemExt.ofBlocks hmL).trans (hext₂.trans hextf)), hk₂m.trans hkf,
    ((hρ.ext (he₃.trans ((MemExt.ofBlocks hmL).trans (hext₂.trans hextf)))).set x (hv.ext hextf))⟩
  have hrd : Cfg.loadBytes (fun x => R x || V x) f (a₀ + off) 24 = some ws := by
    simp only [Cfg.loadBytes, touches_or, hRs, hVs, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
    exact hread
  have hs₁ : Cfg.storeBytes (fun x => R x || V x) W f (a₀ + off + 4) (bytesOf (BitVec.ofNat 32 (g.toNat + 16)) 4) =
      some f₁ := by
    simp only [Cfg.storeBytes, length_bytesOf, touches_or, touches_sub hRs (by decide : 4 + 4 ≤ 24),
      touches_sub hVs (by decide : 4 + 4 ≤ 24), touches_sub hWs (by decide : 4 + 4 ≤ 24), Bool.or_false,
      Bool.false_eq_true, ↓reduceIte, hw₁]
  have hs₂ : Cfg.storeBytes (fun x => R x || V x) W f₁ (a₀ + off + 8) (bytesOf (ofBytes 64 ((ws.drop 8).take 8)) 8) =
      some f₁ := by
    simp only [Cfg.storeBytes, length_bytesOf, touches_or, touches_sub hRs (by decide : 8 + 8 ≤ 24),
      touches_sub hVs (by decide : 8 + 8 ≤ 24), touches_sub hWs (by decide : 8 + 8 ≤ 24), Bool.or_false,
      Bool.false_eq_true, ↓reduceIte, hw₂]
  simp only [Cfg.FAct.instr, hxa, Option.bind_eq_bind, Option.bind_some, ofNat_toNat hlt,
    show a₀ + off + 24 ≤ 2 ^ 64 from hfit, ↓reduceIte, hrd, hst, hld, hs₁, hs₂]
  rfl

end VerifiedCC.Bridge

namespace VerifiedCC.Bridge

open C IR Flat

variable {ta : TA} {f : FMem}

/-- **The moved overflow cursor** (`C.VaOvfNext`): in the block up to
one past its end, a pointer into it; past that, the address alone, with
the block revealed at its target address (`MemInv.reveal_exists`). Either
way its fragments are related to the bytes of `aO + oo + 8`, which the
flat machine writes. -/
theorem MemInv.ovfNext_sim {m m₂ : Mem} (hk : Keeps m m₂) (hI : MemInv ta m₂ f) {bo : BlockId} {blkO : Block}
    {aO oo : Nat} (hbO : m₂.blocks bo = some blkO) (halO : blkO.alive = true) (htaO : ta bo = some aO)
    {b : BlockId} {blk : Block} {a₀ off : Nat} (hb : m.blocks b = some blk) (hal : blk.alive = true)
    (ho : blk.isObject = true) (hta : ta b = some a₀) (hoff : off + C.vaListSize ≤ blk.size)
    {ws : List (BitVec 8)} (hread : readBytes f (a₀ + off) 24 = some ws) :
    ∃ m₃ np f₂, C.VaOvfNext m₂ bo (oo + 8) m₃ np ∧
      writeBytes f (a₀ + off + 8) (bytesOf (BitVec.ofNat 64 (aO + oo + 8)) 8) = some f₂ ∧
      MemInv ta (m₃.setAt b (off + 8) (C.ptrFrags np)) f₂ ∧ MemExt ta ta m₂ (m₃.setAt b (off + 8) (C.ptrFrags np)) ∧
      Keeps m₂ (m₃.setAt b (off + 8) (C.ptrFrags np)) := by
  obtain ⟨f₂, hw₂⟩ := writeBytes_of_read hread (k := 8) (bs := bytesOf (BitVec.ofNat 64 (aO + oo + 8)) 8)
    (by simp [length_bytesOf])
  by_cases hin : oo + 8 ≤ blkO.size
  · have htc : PtrTgt ta m₂ (.blk bo (oo + 8) .whole) (aO + oo + 8) := ⟨blkO, aO, hbO, htaO, hin, by omega⟩
    obtain ⟨hIf, hextf, hkf⟩ := hI.cursor_write hk hb hal ho hta (k := 8)
      (bs := C.ptrFrags (.blk bo (oo + 8) .whole)) (ws := bytesOf (BitVec.ofNat 64 (aO + oo + 8)) 8)
      (by simp [C.ptrFrags, length_bytesOf]) (by simp [C.ptrFrags]; unfold C.vaListSize at hoff; omega)
      (byteRel_frags htc) hw₂
    exact ⟨m₂, _, f₂, .inBlock hbO hin, hw₂, hIf, hextf, hkf⟩
  · obtain ⟨a, m₃, hta', hRv, hI₃, hG, -⟩ := hI.reveal_exists hbO halO
    rw [htaO] at hta'; cases hta'
    have e : bytesOf (BitVec.ofNat 64 (aO + oo + 8)) 8 =
        bytesOf (BitVec.ofNat 64 (BitVec.ofNat 64 (aO + (oo + 8))).toNat) 8 := by
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, Nat.add_assoc]
    have hw₂' := hw₂
    rw [e] at hw₂'
    obtain ⟨hIf, hextf, hkf⟩ := hI₃.cursor_write (hk.trans (Keeps.ofGrow hG)) hb hal ho hta (k := 8)
      (bs := C.ptrFrags (.addr (BitVec.ofNat 64 (aO + (oo + 8)))))
      (ws := bytesOf (BitVec.ofNat 64 (BitVec.ofNat 64 (aO + (oo + 8))).toNat) 8)
      (by simp [C.ptrFrags, length_bytesOf]) (by simp [C.ptrFrags]; unfold C.vaListSize at hoff; omega)
      (byteRel_frags (p := .addr _) rfl) hw₂'
    exact ⟨m₃, _, f₂, .past hbO (by omega) hRv, hw₂, hIf, (hG.memExt ta).trans hextf, (Keeps.ofGrow hG).trans hkf⟩

/-- The overflow area's cursor (`VaCursor`) of a pointer with a target:
the target is the cursor's. -/
theorem vaCursor_tgt {m : Mem} {p : Ptr} {t : Nat} (hp : PtrTgt ta m p t) {bo : BlockId} {oo : Nat}
    (hc : C.VaCursor m p bo oo) :
    ∃ blk a, m.blocks bo = some blk ∧ ta bo = some a ∧ oo ≤ blk.size ∧ t = a + oo := by
  have hn := hp.norm
  cases hc with
  | blk h => rw [h] at hn; exact hn
  | ambLo h =>
    rw [h] at hn
    obtain ⟨blk₁, blk₂, a₁, h₁, h₂, hta₁, hta₂, rfl, -, -⟩ := hn
    exact ⟨blk₁, a₁, h₁, hta₁, by unfold Mem.blockSize; rw [h₁]; exact Nat.le_refl _, by unfold Mem.blockSize; rw [h₁]⟩
  | ambHi h =>
    rw [h] at hn
    obtain ⟨blk₁, blk₂, a₁, h₁, h₂, hta₁, hta₂, -, -, -⟩ := hn
    exact ⟨blk₂, t, h₂, hta₂, Nat.zero_le _, rfl⟩

end VerifiedCC.Bridge

namespace VerifiedCC.Bridge

open C IR Flat

variable {ta : TA} {f : FMem}

/-- **`va_arg` from the overflow area** (`vaArgOvf`), at the placement
`fixA ta S m`. -/
theorem vaArgOvf_sim {X : Cfg.Ctx} {ρ : Cfg.Temps} {FL : FlatLayout} {a : Cfg.FAct} {R V W : Nat → Bool} {m : Mem}
    (hI : MemInv ta m f) (hρ : TempsRel ta m ρ a.temps) (hR : Avoids ta m R fun _ => true) (hV : VolAt ta m V)
    (hW : Avoids ta m W wSel) {t : Sty} {x : Temp t} {p : Expr .ptr} {fn : Bool} {q : Ptr}
    {tt : Nat} (hpq : p.eval X ρ = some (.ptr q)) (hxa : a.eval FL p = some (BitVec.ofNat 64 tt))
    (htt : PtrTgt ta m q tt) {b : BlockId} {off : Nat} {blk : Block}
    (hres : m.Resolve (m.norm q) C.vaListSize 8 b off) (hb : m.blocks b = some blk)
    (hnv : NoVolHit m b off C.vaListSize) {S : List BlockId}
    (hS : S = MemInv.vaBlocks (m.commit q true) blk off 0) (ht : t.isFlt = false)
    {b' off' : BlockId} {M₃ : Mem} {gp : Nat} {ovf reg : Ptr} {bo oo bq oq : Nat} {m₂ : Mem} {v : Val}
    {blk₂ : Block} (hg : C.VaListGet (fixA ta S m) q b' off' M₃ gp ovf reg) (hle : C.vaGpEnd < gp + 8)
    (hc : C.VaCursor M₃ ovf bo oo) (hL : (M₃.commit ovf true).Load (aChunk fn t) 8 (.blk bo oo .whole) bq oq m₂ v)
    (hnv₂ : NoVolHit m₂ bq oq (aChunk fn t).size) (hb₂ : m₂.blocks b' = some blk₂)
    (hwr : blk₂.WritableBytes (off' + 8) 8) :
    VaArgOk ta X ρ FL a R V W m f (.vaArg x p fn) := by
  cases hg with
  | @mk _ _ g _ _ _ _ hRM hbM hd₁ hd₂ hd₃ =>
  obtain ⟨hbb, hoo, m₁, m₂₀, hd₁', hd₂', hd₃', hI₃, he₃, hk₃, a₀, ws, hta, rfl, hal, ho, hoff, hread, hgp, hovf, -⟩ :=
    hI.vaGet_sim htt hres hb (fo := 0) (by omega) hS hRM hbM hd₁ hd₂ hd₃
  subst b' off'
  have hlt := hI.lt_of_ptrTgt htt
  have hwl : ws.length = 24 := (readBytes_spec hread).1
  have hfit : a₀ + off + 24 ≤ 2 ^ 64 := by
    have := hI.lt_of_ptrTgt (p := .blk b (off + 24) .whole) (t := a₀ + (off + 24))
      ⟨blk, a₀, hb, hta, by unfold C.vaListSize at hoff; omega, rfl⟩
    omega
  rcases hovf with rfl | ⟨tovf, htovf, hovfb⟩
  · cases hc <;> (rename_i h; cases h)
  obtain ⟨blkO, aO, hbO, htaO, hooO, rfl⟩ := vaCursor_tgt htovf hc
  have hltO := hI₃.lt_of_ptrTgt htovf
  have hmL : (M₃.commit ovf true).blocks = M₃.blocks := by simp
  have hkL : Keeps m (M₃.commit ovf true) := hk₃.trans (Keeps.ofBlocks hmL)
  obtain ⟨hbq, hoq⟩ : bq = bo ∧ oq = oo := by
    cases hL with | mk h _ _ => cases h; exact ⟨rfl, rfl⟩
  subst bq oq
  have htL : PtrTgt ta (M₃.commit ovf true) (.blk bo oo .whole) (aO + oo) :=
    PtrTgt.congr hmL ⟨blkO, aO, hbO, htaO, hooO, rfl⟩
  obtain ⟨blkL, -, hbL, halL, -, -, -, -⟩ := (hI₃.commit ovf true).load_loc htL hL
  obtain ⟨ws₂, m₂', v', hld, hL', hnv₂', hI₂, hext₂, hk₂, hv⟩ :=
    argRead hR hV hkL (hI₃.commit _ _) htL hL hnv₂
  -- The moved cursor's target.
  obtain ⟨blkO', hbO', -, halO', -, -⟩ := keeps_obj hk₂ hbL
  -- The structure's block, after the read.
  have hk₂m : Keeps m m₂' := hkL.trans hk₂
  obtain ⟨blk', hb', -, -, -, hwiff⟩ := keeps_obj hk₂m hb
  have hwr₀ : blk.WritableBytes (off + 8) 8 := writable_back (hkL.trans (load_keeps hL)) hb hb₂ hwr
  have hwr' : blk'.WritableBytes (off + 8) 8 := (hwiff _ _).2 hwr₀
  -- The flat machine's writes.
  have hRs : Flat.touches R (a₀ + off) 24 = false := hR.touches hb hal ho rfl hta hoff
  have hVs : Flat.touches V (a₀ + off) 24 = false := hV.touches hb hal ho hta hoff hnv
  have hWs : Flat.touches W (a₀ + off) 24 = false :=
    hW.touches hb hal ho (wSel_of_writableBytes hwr₀ (by decide) (by unfold C.vaListSize at hoff; omega)) hta hoff
  have hb4 : bytesOf (BitVec.ofNat 32 g.toNat) 4 = (ws.drop 0).take 4 := by
    rw [hgp, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    exact bytesOf_ofBytes (n := 4) (by simp; omega)
  have hw₁ : writeBytes f (a₀ + off + 0) (bytesOf (BitVec.ofNat 32 g.toNat) 4) = some f := by
    have hl4 : ((ws.drop 0).take 4).length = 4 := by simp; omega
    rw [hb4]; apply writeBytes_self; rw [hl4]; exact readBytes_sub hread (by omega)
  obtain ⟨m₃, np, f₂, hnext, hw₂, hIf, hextf, hkf⟩ :=
    hI₂.ovfNext_sim hk₂m hbO' (halO' ▸ halL) htaO hb hal ho hta hoff hread (oo := oo)
  -- The flat step's fields.
  have hst : Cfg.fvaArgStep t.isFlt ws =
      { offAt := 0, src := aO + oo, off' := g.toNat, ovf' := BitVec.ofNat 64 (aO + oo + 8) } := by
    have h40 : ¬ g.toNat ≤ 40 := by unfold C.vaGpEnd at hle; omega
    have hgp' : (ofBytes 32 (ws.take 4)).toNat = g.toNat := by simpa using hgp.symm
    have hsrc : (ofBytes 64 ((ws.drop 8).take 8)).toNat = aO + oo := by rw [hovfb, ofNat_toNat hltO]
    have hovf' : ofBytes 64 ((ws.drop 8).take 8) + 8 = BitVec.ofNat 64 (aO + oo + 8) := by
      rw [hovfb]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
    simp only [Cfg.fvaArgStep, ht, Bool.false_eq_true, ↓reduceIte, List.drop_zero, hgp', h40, decide_false, hsrc,
      hovf']
  refine ⟨_, _, a.temps.set x (ofBytes t.width ws₂), f₂, ?_,
    .vaArgOvf ht hpq (.mk hres hb hd₁' hd₂' hd₃') hle hc hL' hnv₂' hb' hwr' hnv hnext, hIf,
    he₃.trans ((MemExt.ofBlocks hmL).trans (hext₂.trans hextf)), hk₂m.trans hkf,
    ((hρ.ext (he₃.trans ((MemExt.ofBlocks hmL).trans (hext₂.trans hextf)))).set x (hv.ext hextf))⟩
  have hrd : Cfg.loadBytes (fun x => R x || V x) f (a₀ + off) 24 = some ws := by
    simp only [Cfg.loadBytes, touches_or, hRs, hVs, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
    exact hread
  have hs₁ : Cfg.storeBytes (fun x => R x || V x) W f (a₀ + off + 0) (bytesOf (BitVec.ofNat 32 g.toNat) 4) =
      some f := by
    simp only [Cfg.storeBytes, length_bytesOf, touches_or, touches_sub hRs (by decide : 0 + 4 ≤ 24),
      touches_sub hVs (by decide : 0 + 4 ≤ 24), touches_sub hWs (by decide : 0 + 4 ≤ 24), Bool.or_false,
      Bool.false_eq_true, ↓reduceIte, hw₁]
  have hs₂ : Cfg.storeBytes (fun x => R x || V x) W f (a₀ + off + 8) (bytesOf (BitVec.ofNat 64 (aO + oo + 8)) 8) =
      some f₂ := by
    simp only [Cfg.storeBytes, length_bytesOf, touches_or, touches_sub hRs (by decide : 8 + 8 ≤ 24),
      touches_sub hVs (by decide : 8 + 8 ≤ 24), touches_sub hWs (by decide : 8 + 8 ≤ 24), Bool.or_false,
      Bool.false_eq_true, ↓reduceIte, hw₂]
  simp only [Cfg.FAct.instr, hxa, Option.bind_eq_bind, Option.bind_some, ofNat_toNat hlt,
    show a₀ + off + 24 ≤ 2 ^ 64 from hfit, ↓reduceIte, hrd, hst, hld, hs₁, hs₂]
  rfl

/-- **`va_arg` of the SSE class from the overflow area**
(`vaArgSseOvf`), as `vaArgOvf_sim`. -/
theorem vaArgSseOvf_sim {X : Cfg.Ctx} {ρ : Cfg.Temps} {FL : FlatLayout} {a : Cfg.FAct} {R V W : Nat → Bool} {m : Mem}
    (hI : MemInv ta m f) (hρ : TempsRel ta m ρ a.temps) (hR : Avoids ta m R fun _ => true) (hV : VolAt ta m V)
    (hW : Avoids ta m W wSel) {t : Sty} {x : Temp t} {p : Expr .ptr} {fn : Bool} {q : Ptr}
    {tt : Nat} (hpq : p.eval X ρ = some (.ptr q)) (hxa : a.eval FL p = some (BitVec.ofNat 64 tt))
    (htt : PtrTgt ta m q tt) {b : BlockId} {off : Nat} {blk : Block}
    (hres : m.Resolve (m.norm q) C.vaListSize 8 b off) (hb : m.blocks b = some blk)
    (hnv : NoVolHit m b off C.vaListSize) {S : List BlockId}
    (hS : S = MemInv.vaBlocks (m.commit q true) blk off 4) (ht : t.isFlt = true)
    {b' off' : BlockId} {M₃ : Mem} {gp : Nat} {ovf reg : Ptr} {bo oo bq oq : Nat} {m₂ : Mem} {v : Val}
    {blk₂ : Block} (hg : C.VaListGetFp (fixA ta S m) q b' off' M₃ gp ovf reg) (hle : C.vaFpEnd < gp + 16)
    (hc : C.VaCursor M₃ ovf bo oo) (hL : (M₃.commit ovf true).Load (aChunk fn t) 8 (.blk bo oo .whole) bq oq m₂ v)
    (hnv₂ : NoVolHit m₂ bq oq (aChunk fn t).size) (hb₂ : m₂.blocks b' = some blk₂)
    (hwr : blk₂.WritableBytes (off' + 8) 8) :
    VaArgOk ta X ρ FL a R V W m f (.vaArg x p fn) := by
  cases hg with
  | @mk _ _ g _ _ _ _ hRM hbM hd₁ hd₂ hd₃ =>
  obtain ⟨hbb, hoo, m₁, m₂₀, hd₁', hd₂', hd₃', hI₃, he₃, hk₃, a₀, ws, hta, rfl, hal, ho, hoff, hread, hgp, hovf, -⟩ :=
    hI.vaGet_sim htt hres hb (fo := 4) (by omega) hS hRM hbM hd₁ hd₂ hd₃
  subst b' off'
  have hlt := hI.lt_of_ptrTgt htt
  have hwl : ws.length = 24 := (readBytes_spec hread).1
  have hfit : a₀ + off + 24 ≤ 2 ^ 64 := by
    have := hI.lt_of_ptrTgt (p := .blk b (off + 24) .whole) (t := a₀ + (off + 24))
      ⟨blk, a₀, hb, hta, by unfold C.vaListSize at hoff; omega, rfl⟩
    omega
  rcases hovf with rfl | ⟨tovf, htovf, hovfb⟩
  · cases hc <;> (rename_i h; cases h)
  obtain ⟨blkO, aO, hbO, htaO, hooO, rfl⟩ := vaCursor_tgt htovf hc
  have hltO := hI₃.lt_of_ptrTgt htovf
  have hmL : (M₃.commit ovf true).blocks = M₃.blocks := by simp
  have hkL : Keeps m (M₃.commit ovf true) := hk₃.trans (Keeps.ofBlocks hmL)
  obtain ⟨hbq, hoq⟩ : bq = bo ∧ oq = oo := by
    cases hL with | mk h _ _ => cases h; exact ⟨rfl, rfl⟩
  subst bq oq
  have htL : PtrTgt ta (M₃.commit ovf true) (.blk bo oo .whole) (aO + oo) :=
    PtrTgt.congr hmL ⟨blkO, aO, hbO, htaO, hooO, rfl⟩
  obtain ⟨blkL, -, hbL, halL, -, -, -, -⟩ := (hI₃.commit ovf true).load_loc htL hL
  obtain ⟨ws₂, m₂', v', hld, hL', hnv₂', hI₂, hext₂, hk₂, hv⟩ :=
    argRead hR hV hkL (hI₃.commit _ _) htL hL hnv₂
  -- The moved cursor's target.
  obtain ⟨blkO', hbO', -, halO', -, -⟩ := keeps_obj hk₂ hbL
  -- The structure's block, after the read.
  have hk₂m : Keeps m m₂' := hkL.trans hk₂
  obtain ⟨blk', hb', -, -, -, hwiff⟩ := keeps_obj hk₂m hb
  have hwr₀ : blk.WritableBytes (off + 8) 8 := writable_back (hkL.trans (load_keeps hL)) hb hb₂ hwr
  have hwr' : blk'.WritableBytes (off + 8) 8 := (hwiff _ _).2 hwr₀
  -- The flat machine's writes.
  have hRs : Flat.touches R (a₀ + off) 24 = false := hR.touches hb hal ho rfl hta hoff
  have hVs : Flat.touches V (a₀ + off) 24 = false := hV.touches hb hal ho hta hoff hnv
  have hWs : Flat.touches W (a₀ + off) 24 = false :=
    hW.touches hb hal ho (wSel_of_writableBytes hwr₀ (by decide) (by unfold C.vaListSize at hoff; omega)) hta hoff
  have hb4 : bytesOf (BitVec.ofNat 32 g.toNat) 4 = (ws.drop 4).take 4 := by
    rw [hgp, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    exact bytesOf_ofBytes (n := 4) (by simp; omega)
  have hw₁ : writeBytes f (a₀ + off + 4) (bytesOf (BitVec.ofNat 32 g.toNat) 4) = some f := by
    have hl4 : ((ws.drop 4).take 4).length = 4 := by simp; omega
    rw [hb4]; apply writeBytes_self; rw [hl4]; exact readBytes_sub hread (by omega)
  obtain ⟨m₃, np, f₂, hnext, hw₂, hIf, hextf, hkf⟩ :=
    hI₂.ovfNext_sim hk₂m hbO' (halO' ▸ halL) htaO hb hal ho hta hoff hread (oo := oo)
  -- The flat step's fields.
  have hst : Cfg.fvaArgStep t.isFlt ws =
      { offAt := 4, src := aO + oo, off' := g.toNat, ovf' := BitVec.ofNat 64 (aO + oo + 8) } := by
    have h40 : ¬ g.toNat ≤ 160 := by unfold C.vaFpEnd C.vaRegSaveSize at hle; omega
    have hgp' : (ofBytes 32 ((ws.drop 4).take 4)).toNat = g.toNat := hgp.symm
    have hsrc : (ofBytes 64 ((ws.drop 8).take 8)).toNat = aO + oo := by rw [hovfb, ofNat_toNat hltO]
    have hovf' : ofBytes 64 ((ws.drop 8).take 8) + 8 = BitVec.ofNat 64 (aO + oo + 8) := by
      rw [hovfb]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
    simp only [Cfg.fvaArgStep, ht, ↓reduceIte, hgp', h40, decide_false, Bool.false_eq_true, hsrc,
      hovf']
  refine ⟨_, _, a.temps.set x (ofBytes t.width ws₂), f₂, ?_,
    .vaArgSseOvf ht hpq (.mk hres hb hd₁' hd₂' hd₃') hle hc hL' hnv₂' hb' hwr' hnv hnext, hIf,
    he₃.trans ((MemExt.ofBlocks hmL).trans (hext₂.trans hextf)), hk₂m.trans hkf,
    ((hρ.ext (he₃.trans ((MemExt.ofBlocks hmL).trans (hext₂.trans hextf)))).set x (hv.ext hextf))⟩
  have hrd : Cfg.loadBytes (fun x => R x || V x) f (a₀ + off) 24 = some ws := by
    simp only [Cfg.loadBytes, touches_or, hRs, hVs, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
    exact hread
  have hs₁ : Cfg.storeBytes (fun x => R x || V x) W f (a₀ + off + 4) (bytesOf (BitVec.ofNat 32 g.toNat) 4) =
      some f := by
    simp only [Cfg.storeBytes, length_bytesOf, touches_or, touches_sub hRs (by decide : 4 + 4 ≤ 24),
      touches_sub hVs (by decide : 4 + 4 ≤ 24), touches_sub hWs (by decide : 4 + 4 ≤ 24), Bool.or_false,
      Bool.false_eq_true, ↓reduceIte, hw₁]
  have hs₂ : Cfg.storeBytes (fun x => R x || V x) W f (a₀ + off + 8) (bytesOf (BitVec.ofNat 64 (aO + oo + 8)) 8) =
      some f₂ := by
    simp only [Cfg.storeBytes, length_bytesOf, touches_or, touches_sub hRs (by decide : 8 + 8 ≤ 24),
      touches_sub hVs (by decide : 8 + 8 ≤ 24), touches_sub hWs (by decide : 8 + 8 ≤ 24), Bool.or_false,
      Bool.false_eq_true, ↓reduceIte, hw₂]
  simp only [Cfg.FAct.instr, hxa, Option.bind_eq_bind, Option.bind_some, ofNat_toNat hlt,
    show a₀ + off + 24 ≤ 2 ^ 64 from hfit, ↓reduceIte, hrd, hst, hld, hs₁, hs₂]
  rfl

end VerifiedCC.Bridge

namespace VerifiedCC.Bridge

open C IR Flat

variable {ta : TA} {f : FMem}

/-- **`va_arg`**: a source step at `m` and the flat step to related
states, or a placement `M` of `m` (`Mem.RevealMore`) with no step, where
the source goes wrong (`Cfg.Step.vaArgPlacedUB`). -/
theorem vaArg_sim {X : Cfg.Ctx} {ρ : Cfg.Temps} {FL : FlatLayout} {a : Cfg.FAct} {R V W : Nat → Bool} {m : Mem}
    (hI : MemInv ta m f) (hsym : AddrRel ta m X.sym (a.symAddr FL)) (hslot : AddrRel ta m X.slot a.slotAddr)
    (hρ : TempsRel ta m ρ a.temps) (hR : Avoids ta m R fun _ => true) (hV : VolAt ta m V)
    (hW : Avoids ta m W wSel) {t : Sty} {x : Temp t} {p : Expr .ptr} {fn : Bool}
    {ρ₁ : Cfg.Temps} {m₁ : Mem} (hs : InstrStep X ρ (.vaArg x p fn) m ρ₁ m₁) :
    VaArgOk ta X ρ FL a R V W m f (.vaArg x p fn) ∨
      ∃ M, C.Mem.RevealMore m M ∧ ¬ ∃ ρ' m', InstrStep X ρ (.vaArg x p fn) M ρ' m' := by
  obtain ⟨q, b, off, blk, hpq, hres, hb, hnv⟩ := vaArg_data hs
  obtain ⟨xa, hxa, hra⟩ := eval_rel hsym hslot hρ p hpq
  obtain ⟨tt, htt, rfl⟩ := ptr_of_trel hra
  have hxa' : a.eval FL p = some (BitVec.ofNat 64 tt) := hxa
  obtain ⟨hRM, -, -⟩ := MemInv.revealMore_fixA (MemInv.vaBlocks (m.commit q true) blk off (if t.isFlt then 4 else 0)) hI
  by_cases hex : ∃ ρ' m', InstrStep X ρ (.vaArg x p fn) (fixA ta (MemInv.vaBlocks (m.commit q true) blk off
      (if t.isFlt then 4 else 0)) m) ρ' m'
  · left
    obtain ⟨ρ₂, M', hM⟩ := hex
    cases hM with
    | vaArgReg ht hp' hg hle hA hL hnv₂ hb₂ hwr _ =>
      rw [hpq] at hp'; cases hp'
      exact vaArgReg_sim hI hρ hR hV hW hpq hxa' htt hres hb hnv (by rw [ht]; rfl) ht hg hle hA hL hnv₂ hb₂ hwr
    | vaArgOvf ht hp' hg hle hc hL hnv₂ hb₂ hwr _ _ =>
      rw [hpq] at hp'; cases hp'
      exact vaArgOvf_sim hI hρ hR hV hW hpq hxa' htt hres hb hnv (by rw [ht]; rfl) ht hg hle hc hL hnv₂ hb₂ hwr
    | vaArgSse ht hp' hg hle hA hL hnv₂ hb₂ hwr _ =>
      rw [hpq] at hp'; cases hp'
      exact vaArgSse_sim hI hρ hR hV hW hpq hxa' htt hres hb hnv (by rw [ht]; rfl) ht hg hle hA hL hnv₂ hb₂ hwr
    | vaArgSseOvf ht hp' hg hle hc hL hnv₂ hb₂ hwr _ _ =>
      rw [hpq] at hp'; cases hp'
      exact vaArgSseOvf_sim hI hρ hR hV hW hpq hxa' htt hres hb hnv (by rw [ht]; rfl) ht hg hle hc hL hnv₂ hb₂
        hwr
  · exact .inr ⟨_, hRM, hex⟩

end VerifiedCC.Bridge

namespace VerifiedCC.Bridge

open C IR Flat

variable {ta : TA} {f : FMem}

/-- **Instructions, with `va_arg`**: `instr_sim` for every instruction
but `va_arg`, which is `vaArg_sim`'s. -/
theorem instr_sim_va {X : Cfg.Ctx} {ρ : Cfg.Temps} {FL : FlatLayout} {a : Cfg.FAct} {R V W : Nat → Bool} {m : Mem}
    (hI : MemInv ta m f) (hsym : AddrRel ta m X.sym (a.symAddr FL)) (hslot : AddrRel ta m X.slot a.slotAddr)
    (hρ : TempsRel ta m ρ a.temps) (hR : Avoids ta m R fun _ => true) (hV : VolAt ta m V)
    (hW : Avoids ta m W wSel)
    (hWs : ∀ s b blk x, X.slot s = some b → m.blocks b = some blk → blk.alive = true → ta b = some x →
      ∀ i, i < blk.size → W (x + i) = false)
    {i : Instr}
    (hVs : i.isEntryLoad = true → ∀ s b blk x, X.slot s = some b → m.blocks b = some blk → blk.alive = true →
      ta b = some x → ∀ i, i < blk.size → V (x + i) = false)
    (hva : VaTgts ta m X a) (hflt : FL.prof.flt.OK) {ρ₁ : Cfg.Temps} {m₁ : Mem}
    (hs : InstrStep X ρ i m ρ₁ m₁) :
    VaArgOk ta X ρ FL a R V W m f i ∨
      (i.isVaArg = true ∧ ∃ M, C.Mem.RevealMore m M ∧ ¬ ∃ ρ' m', InstrStep X ρ i M ρ' m') := by
  cases hva' : i.isVaArg with
  | true =>
    cases i <;> simp only [Instr.isVaArg, reduceCtorEq] at hva'
    rcases vaArg_sim hI hsym hslot hρ hR hV hW hs with h | h
    · exact .inl h
    · exact .inr ⟨rfl, h⟩
  | false =>
    exact .inl (instr_sim hI hsym hslot hρ hR hV hW hWs hVs hva hva' hflt hs)

/-- **Instructions, at the flat machine's reserved bytes**
(`Cfg.instrReserved`): `instr_sim_va` for the bytes `FStep.instr`
checks. Every instruction is checked against `Cfg.accReserved`, which
the source's accesses avoid (`hR`). To that an entry read
(`IR.Instr.isEntryLoad`) adds the static volatile bytes only
(`Cfg.entryReserved`), which its slot misses (`hVs`); every other
instruction the static and the live frames' volatile bytes
(`Cfg.volAllB`, `Cfg.ordReserved`), which an ordinary access the source
makes misses (`hVA`). -/
theorem instr_sim_rsv {X : Cfg.Ctx} {ρ : Cfg.Temps} {FL : FlatLayout} {a : Cfg.FAct} {stk : List Cfg.FFrame}
    {W : Nat → Bool} {m : Mem}
    (hI : MemInv ta m f) (hsym : AddrRel ta m X.sym (a.symAddr FL)) (hslot : AddrRel ta m X.slot a.slotAddr)
    (hρ : TempsRel ta m ρ a.temps) (hR : Avoids ta m (Cfg.accReserved FL a stk) fun _ => true)
    (hVst : VolAt ta m FL.volB) (hVA : VolAt ta m (Cfg.volAllB FL a stk))
    (hW : Avoids ta m W wSel)
    (hWs : ∀ s b blk x, X.slot s = some b → m.blocks b = some blk → blk.alive = true → ta b = some x →
      ∀ i, i < blk.size → W (x + i) = false)
    (hVs : ∀ s b blk x, X.slot s = some b → m.blocks b = some blk → blk.alive = true → ta b = some x →
      ∀ i, i < blk.size → FL.volB (x + i) = false)
    (hva : VaTgts ta m X a) (hflt : FL.prof.flt.OK) {i : Instr} {ρ₁ : Cfg.Temps} {m₁ : Mem}
    (hs : InstrStep X ρ i m ρ₁ m₁) :
    (∃ ρ' m' temps f', a.instr FL (Cfg.instrReserved FL a stk i) W f i = some (temps, f') ∧
      InstrStep X ρ i m ρ' m' ∧ MemInv ta m' f' ∧ MemExt ta ta m m' ∧ Keeps m m' ∧ TempsRel ta m' ρ' temps) ∨
      (i.isVaArg = true ∧ ∃ M, C.Mem.RevealMore m M ∧ ¬ ∃ ρ' m', InstrStep X ρ i M ρ' m') := by
  cases he : i.isEntryLoad with
  | true =>
    rw [Cfg.instrReserved_of_entry he]
    exact instr_sim_va hI hsym hslot hρ hR hVst hW hWs (fun _ => hVs) hva hflt hs
  | false =>
    rw [Cfg.instrReserved_of_not_entry he]
    exact instr_sim_va hI hsym hslot hρ hR hVA hW hWs (fun h => absurd h (by rw [he]; decide)) hva hflt hs

end VerifiedCC.Bridge
