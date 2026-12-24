/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Revcast.MainFacts
import TrackerTheorems.Revcast.ScanSt
import TrackerTheorems.Logic.Call1
import TrackerTheorems.Logic.Internal
import TrackerTheorems.Logic.Observed
import TrackerTheorems.Writes

/-!
# The memory of `main`'s body

`MInv` says what `main`'s body keeps of the memory: it is sound, with
any definition of `putchar` already fixed one the calls agree with
(`ExtInv`); `putchar`'s and `reverse`'s blocks 1 and 2 are live,
`text`'s block 0 a live, writable, private object of 31 bytes
(`TxBlk`), all below `b`; the locals' blocks `b` and `b + 1` (`i`,
`start`) are private cells of 4 bytes. What `text` and the cells hold is
said apart from `MInv` (`TxHas`, `cellVal`). A memory whose blocks
below `b + 2` other than `text`'s are as they were, with `TxBlk`, keeps
it (`MInv.of_low`: so the calls of `reverse`, `MInv.rvRet`, and of
`putchar`, `MInv.recordExt`, and the comparisons a condition records,
`MInv.observed`), as do writes to the locals (`MInv.storeMem`).
`reach_pcReadyM` runs a ready call of `putchar` (`reach_putchar`).
-/

namespace TrackerTheorems.Revcast

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic TrackerTheorems.Run
  TrackerTheorems.Common LeanCFrontend LeanCFrontend.Ast

/-- `putchar`'s block 1, live. -/
abbrev PcBlock (m : Mem) : Prop :=
  ∃ blk, m.blocks 1 = some blk ∧ blk.alive = true ∧ blk.kind = .function none "putchar"

/-- **The memory of `main`'s body**, its locals in the blocks `b` and
`b + 1` (module documentation). -/
structure MInv (L : Linked) (E : EnvSpec) (u : Nat) (b : BlockId) (M : Mem) : Prop where
  target : L.target = Target.x86_64_linux
  ok : MemOK M
  ext : ExtInv L E u pcFty M
  pc : PcBlock M
  rv : RvBlock u 2 M
  tx : TxBlk M
  lt : 3 ≤ b
  next : b + 1 < M.next
  ci : CellAt M b 4 4
  cs : CellAt M (b + 1) 4 4
  priv : ∀ c, b ≤ c → c < b + 2 → ∀ blk, M.blocks c = some blk → blk.shared = false

/-- The blocks below `b + 2` of `M'` other than `text`'s are those of `M`. -/
def Low (b : BlockId) (M M' : Mem) : Prop := ∀ c, c < b + 2 → c ≠ 0 → M'.blocks c = M.blocks c

section
variable {L : Linked} {E : EnvSpec} {u : Nat} {b : BlockId} {M M' : Mem}

/-- **A memory whose blocks below `b + 2` but `text`'s are as they were**,
with `text`'s block still `TxBlk`, keeps `MInv`, given its soundness,
`ExtInv` and a `next` no lower. -/
theorem MInv.of_low (h : MInv L E u b M) (hlow : Low b M M') (htx : TxBlk M') (hn : M.next ≤ M'.next)
    (hok : MemOK M') (hext : ExtInv L E u pcFty M') : MInv L E u b M' := by
  have hb := h.lt
  obtain ⟨blk, hb₁, ha, hk⟩ := h.pc
  obtain ⟨blk', hb₂, ha', hk'⟩ := h.rv
  exact {
    target := h.target
    ok := hok
    ext := hext
    pc := ⟨blk, by rw [hlow _ (by bomega) (by bomega), hb₁], ha, hk⟩
    rv := ⟨blk', by rw [hlow _ (by bomega) (by bomega), hb₂], ha', hk'⟩
    tx := htx
    lt := h.lt
    next := Nat.lt_of_lt_of_le h.next hn
    ci := cellAt_eqB (hlow b (by bomega) (by bomega)) h.ci
    cs := cellAt_eqB (hlow (b + 1) (by bomega) (by bomega)) h.cs
    priv := fun c h1 h2 blk hb' => h.priv c h1 h2 blk (by rw [← hlow c h2 (by bomega)]; exact hb') }

/-- **A call of `reverse`** keeps `MInv` (`RvRet`), and the locals' blocks. -/
theorem MInv.rvRet (h : MInv L E u b M) {o n : Nat} {f : Nat → Int} (hR : RvRet M o n f M') (hok : MemOK M') :
    MInv L E u b M' ∧ Low b M M' := by
  obtain ⟨he, hlow, hn, htx, -⟩ := hR
  have hl : Low b M M' := fun c hc h0 => hlow c (by have := h.next; bomega) h0
  exact ⟨h.of_low hl htx hn hok (h.ext.of_ext he), hl⟩

/-- The binding of `putchar`'s definition by a call of it keeps `MInv`. -/
theorem MInv.recordExt (h : MInv L E u b M) {hh : Nat} {t : FunType} {knr : Bool} {y : Int}
    (hx : ExtCallOK L E M u "putchar" pcFty [.int .int] [.int y] hh t knr) :
    MInv L E u b (M.recordExt "putchar" hh ⟨u, pcFty, [.int .int], [.int y]⟩) :=
  { h with ok := h.ok.recordExt _ _ _, ext := ExtInv.recordExt rfl hx }

/-- The comparisons a condition records keep `MInv`. -/
theorem MInv.observed (h : MInv L E u b M) (ho : Observed M M') : MInv L E u b M' := by
  have hok := h.ok.observed ho
  have htx := h.tx.of_blocks (by rw [ho.blocks])
  obtain ⟨cs, rfl, -⟩ := ho
  exact h.of_low (fun _ _ _ => rfl) htx (Nat.le_refl _) hok (h.ext.of_ext rfl)

/-- **A store to a local's block** keeps `MInv`. -/
theorem MInv.storeMem (h : MInv L E u b M) {c : BlockId} (h1 : b ≤ c) (h2 : c < b + 2) (n : Nat) (v : Int) :
    MInv L E u b (VerifiedCC.Logic.storeMem M c n v) := by
  rw [storeMem_eq_setMem]
  have hb := h.lt
  have hne : ∀ c', c' ≠ c → (VerifiedCC.Logic.setMem M c 0 ((bytesOfInt n v).map VerifiedCC.C.AByte.int)).blocks c' = M.blocks c' :=
    fun c' e => setMem_blocks_ne e
  obtain ⟨blk, hb₁, ha, hk⟩ := h.pc
  obtain ⟨blk', hb₂, ha', hk'⟩ := h.rv
  have hc' : ∀ c', ∀ {n' al}, CellAt M c' n' al →
      CellAt (VerifiedCC.Logic.setMem M c 0 ((bytesOfInt n v).map VerifiedCC.C.AByte.int)) c' n' al := fun c' n' al hc => by
    by_cases e : c' = c
    · subst e; exact cellAt_setMem hc
    · exact cellAt_eqB (hne c' e) hc
  exact {
    target := h.target
    ok := h.ok.setMem (h.priv c h1 h2) _ _
    ext := h.ext.of_ext setMem_extCalls
    pc := ⟨blk, by rw [hne _ (by bomega), hb₁], ha, hk⟩
    rv := ⟨blk', by rw [hne _ (by bomega), hb₂], ha', hk'⟩
    tx := h.tx.of_blocks (hne 0 (by bomega))
    lt := h.lt
    next := by rw [setMem_next]; exact h.next
    ci := hc' b h.ci
    cs := hc' (b + 1) h.cs
    priv := fun c' h1' h2' blk hb' => by
      by_cases e : c' = c
      · subst e
        cases hb₀ : M.blocks c' with
        | none => rw [setMem_none hb₀] at hb'; cases hb'
        | some blk₀ =>
          obtain ⟨blk'', hb'', -, hs⟩ := setMem_flags hb₀ 0 ((bytesOfInt n v).map VerifiedCC.C.AByte.int)
          rw [hb'] at hb''; cases hb''; rw [hs]; exact h.priv _ h1' h2' blk₀ hb₀
      · exact h.priv c' h1' h2' blk (by rw [← hne c' e]; exact hb') }

/-- A store to a local's block keeps `text`'s bytes. -/
theorem TxHas.storeMem {g : Nat → Int} (h : TxHas M g) {c : BlockId} (hc : c ≠ 0) (n : Nat) (v : Int) :
    TxHas (VerifiedCC.Logic.storeMem M c n v) g :=
  h.of_blocks (storeMem_blocks_ne (Ne.symm hc))
end

/-! ### The trace -/

/-- The trace so far is allowed, from the allowed traces of a text `T`
that is `pre ++ seg ++ rest`, `pre` written. -/
theorem seg_pre {P : List Event → Prop} {log₀ : List Event} {T : List Char} (hP : ∀ p, WritesPre T p → P (log₀ ++ p))
    {pre seg rest : List Char} (h : T = pre ++ (seg ++ rest)) {evs log : List Event} (hw : Writes pre evs)
    (hlog : log = log₀ ++ evs) : ∀ p, WritesPre seg p → P (log ++ p) := fun p hp => by
  rw [hlog, List.append_assoc]; exact hP _ (h ▸ (hp.append rest).prepend hw)

theorem seg_nil {P : List Event → Prop} {log₀ : List Event} {T : List Char} (hP : ∀ p, WritesPre T p → P (log₀ ++ p))
    {pre seg rest : List Char} (h : T = pre ++ (seg ++ rest)) {evs log : List Event} (hw : Writes pre evs)
    (hlog : log = log₀ ++ evs) : P log := by
  simpa using seg_pre hP h hw hlog [] ⟨[], seg, [], (List.nil_append _).symm, .nil, .inl rfl⟩

theorem charArg_code (ch : Char) : charArg ch = BitVec.ofInt 32 (ch.toNat : Int) := by
  simp [charArg, BitVec.ofInt_natCast]

/-! ### The calls of `putchar` -/

section
variable {L : Linked} {E : EnvSpec} {u : Nat} {b : BlockId} {M : Mem}
  {P : List Event → Prop} {W Q : State × List Event → Prop} {K : Cont} {log : List Event}

/-- **A ready call of `putchar`**, with the code of `ch`, from a memory
with `MInv`, makes the call for `ch`, back with `MInv` and the blocks
below `b + 2` as they were (`reach_putchar`). -/
theorem reach_pcReadyM (hL : MLink L E u) (hW : ∀ c, PutW c → W c) (hi : MInv L E u b M)
    {t : QualType} {lv : SrcPos} {pT : QualType} {lf : SrcPos} {e : Ast.Expr} (he : e.ty.ty = .int .int) {w : Int}
    {ch : Char} (hch : charArg ch = BitVec.ofInt 32 w) {fpa : Footprint}
    (hP : ∀ p, WritesPre [ch] p → P (log ++ p))
    (hk : ∀ evs M', Writes [ch] evs → MInv L E u b M' → (∀ c, M'.blocks c = M.blocks c) →
      Reach (openLTS L E) (fun c => P c.2) W Q (.stmt .null K (mA u b) [] M', log ++ evs)) :
    Reach (openLTS L E) (fun c => P c.2) W Q
      (.expr (ready1 (.global "putchar" none) t lv pT lf e pcFty false tInt 1 w fpa) .discard K (mA u b) [] M,
        log) := by
  haveI := hL.pre
  have hT := hi.target
  obtain ⟨d₀, hd₀⟩ := hL.d₀
  have hP₀ : P log := by simpa using hP [] ⟨[], [ch], [], rfl, .nil, .inl rfl⟩
  have hok : ∃ h t' knr, ExtCallOK L E M (mA u b).unit "putchar" pcFty [e.ty.ty] [.int w] h t' knr := by
    rw [he]; exact hi.ext.callOK hd₀ rfl _
  refine reach_putchar hW hL.contract hL.noret notAsm_discard hi.pc he (by rw [hT]; rfl)
    (by rw [hT]; rfl) rfl (by rw [hT]; rfl) hok hi.ok.envClosed hi.ok.sharedResolved hP₀ ?_ ?_
  · intro sp
    rw [← hch]
    simpa using hP _ (WritesPre.call (ch := ch) (sp := sp) .nil)
  intro sp h t' knr rv ops hx hr
  rw [← hch] at hr ⊢
  rw [he] at hx
  have hw := Writes.single (sp := sp) hr
  exact reach_of_rule (fun h' => only_discardV.exec h') (hP _ (WritesPre.done hw))
    (hk _ _ hw (hi.recordExt hx) fun _ => rfl)
end

end TrackerTheorems.Revcast
