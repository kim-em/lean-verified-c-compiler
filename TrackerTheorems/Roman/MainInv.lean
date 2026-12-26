/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Roman.MainFacts
import TrackerTheorems.Roman.Print
import TrackerTheorems.Logic.Observed
import TrackerTheorems.Logic.Bits

/-!
# The memory of `main`'s body

`RInv` says what `main`'s body keeps of the memory: it is sound, with no
definition of `putchar` fixed but one the calls may fix (`ExtInv`); the
blocks of `print_ulong`, `putchar` and `roman` are live and `letters`'
holds the letters, all below `b`; the locals' blocks `b` to `b + 5`
(`buf`, `sum`, `n`, `i`, `len`, `shown`) are private cells of 16, 8, 4,
4, 4 and 4 bytes. A memory whose blocks below `b + 6` are as they were
keeps it (`RInv.of_low`: so the calls of `print_ulong` and `putchar`,
`RInv.keepsE`, `RInv.recordExt`, and the comparisons a condition may
record, `RInv.observed`), as do writes to the locals (`RInv.setMem`,
`RInv.storeMem`, `RInv.resetOf`) and a call of `roman`, which writes into
`buf` only (`RInv.rmRet`). What the cells hold is said apart from `RInv`,
by `cellVal`; `Low b M M'` (the blocks below `b + 6` unchanged) carries
it across the calls of `print_ulong` and `putchar`
(`reach_puReadyR`, `reach_pcReadyR`).
-/

namespace TrackerTheorems.Roman

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic TrackerTheorems.Run
  TrackerTheorems.Common LeanCFrontend LeanCFrontend.Ast

/-- **The memory of `main`'s body**, its locals in the blocks `b` to
`b + 5` (module documentation). -/
structure RInv (L : Linked) (E : EnvSpec) (u bl rb bp bc : Nat) (b : BlockId) (M : Mem) : Prop where
  target : L.target = Target.x86_64_linux
  ok : MemOK M
  ext : ExtInv L E u pcFty M
  pb : PBlocks u bp bc M
  rm : RmBlock u rb M
  lb : LetBlock bl M
  lt : bl < b ∧ rb < b ∧ bp < b ∧ bc < b
  next : b + 5 < M.next
  cb : CellAt M b 16 16
  cs : CellAt M (b + 1) 8 8
  cn : CellAt M (b + 2) 4 4
  ci : CellAt M (b + 3) 4 4
  cl : CellAt M (b + 4) 4 4
  csh : CellAt M (b + 5) 4 4
  priv : ∀ c, b ≤ c → c < b + 6 → ∀ blk, M.blocks c = some blk → blk.shared = false

/-- The blocks below `b + 6` of `M'` are those of `M`. -/
def Low (b : BlockId) (M M' : Mem) : Prop := ∀ c, c < b + 6 → M'.blocks c = M.blocks c

theorem Low.refl (b : BlockId) (M : Mem) : Low b M M := fun _ _ => rfl

theorem Low.trans {b : BlockId} {M₁ M₂ M₃ : Mem} (h₁ : Low b M₁ M₂) (h₂ : Low b M₂ M₃) : Low b M₁ M₃ :=
  fun c hc => (h₂ c hc).trans (h₁ c hc)

section
variable {L : Linked} {E : EnvSpec} {u bl rb bp bc : Nat} {b : BlockId} {M M' : Mem}

/-- `buf`'s block, as a call of `roman` needs it. -/
theorem RInv.buf (h : RInv L E u bl rb bp bc b M) : BufBlk b M := by
  obtain ⟨blk, hb, -, ha, hk, hs, -, -, hv, hcf⟩ := h.cb
  exact ⟨blk, hb, ha, hk, hs, hv, h.priv b (Nat.le_refl _) (by bomega) blk hb, hcf⟩

/-- What a call of `roman` needs of the memory. -/
theorem RInv.rmInv (h : RInv L E u bl rb bp bc b M) : RmInv u bl rb b M := ⟨h.rm, h.lb, h.buf⟩

/-- **A memory whose blocks below `b + 6` are as they were** keeps
`RInv`, given its soundness, `ExtInv` and a `next` no lower. -/
theorem RInv.of_low (h : RInv L E u bl rb bp bc b M) (hlow : Low b M M') (hn : M.next ≤ M'.next) (hok : MemOK M')
    (hext : ExtInv L E u pcFty M') : RInv L E u bl rb bp bc b M' := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := h.lt
  obtain ⟨⟨blk, hb, ha, hk⟩, blk', hb', ha', hk'⟩ := h.pb
  obtain ⟨blk₃, hb₃, ha₃, hk₃⟩ := h.rm
  exact {
    target := h.target
    ok := hok
    ext := hext
    pb := ⟨⟨blk, by rw [hlow _ (by bomega), hb], ha, hk⟩, blk', by rw [hlow _ (by bomega), hb'], ha', hk'⟩
    rm := ⟨blk₃, by rw [hlow _ (by bomega), hb₃], ha₃, hk₃⟩
    lb := h.lb.of_blocks (hlow _ (by bomega))
    lt := h.lt
    next := Nat.lt_of_lt_of_le h.next hn
    cb := cellAt_eqB (hlow b (by bomega)) h.cb
    cs := cellAt_eqB (hlow (b + 1) (by bomega)) h.cs
    cn := cellAt_eqB (hlow (b + 2) (by bomega)) h.cn
    ci := cellAt_eqB (hlow (b + 3) (by bomega)) h.ci
    cl := cellAt_eqB (hlow (b + 4) (by bomega)) h.cl
    csh := cellAt_eqB (hlow (b + 5) (by bomega)) h.csh
    priv := fun c h1 h2 blk hb => h.priv c h1 h2 blk (by rw [← hlow c h2]; exact hb) }

/-- A call that keeps the memory but for its external-definition map
(`KeepsE`, as `print_ulong`'s) keeps `RInv`, given its soundness and
`ExtInv`, and the blocks below `b + 6`. -/
theorem RInv.keepsE (h : RInv L E u bl rb bp bc b M) (hk : KeepsE M M') (hok : MemOK M')
    (hext : ExtInv L E u pcFty M') : RInv L E u bl rb bp bc b M' ∧ Low b M M' := by
  have hlow : Low b M M' := fun c hc => hk.old c (by have := h.next; bomega)
  exact ⟨h.of_low hlow hk.next_le hok hext, hlow⟩

/-- The binding of `putchar`'s definition by a call of it keeps `RInv`. -/
theorem RInv.recordExt (h : RInv L E u bl rb bp bc b M) {hh : Nat} {t : FunType} {knr : Bool} {y : Int}
    (hx : ExtCallOK L E M u "putchar" pcFty [.int .int] [.int y] hh t knr) :
    RInv L E u bl rb bp bc b (M.recordExt "putchar" hh ⟨u, pcFty, [.int .int], [.int y]⟩) :=
  { h with ok := h.ok.recordExt _ _ _, ext := ExtInv.recordExt rfl hx }

theorem low_recordExt {b : BlockId} {M : Mem} {s : String} {hh : Nat} {c : ExtCall} :
    Low b M (M.recordExt s hh c) := fun _ _ => rfl

/-- The comparisons a condition records keep `RInv`. -/
theorem RInv.observed (h : RInv L E u bl rb bp bc b M) (ho : Observed M M') : RInv L E u bl rb bp bc b M' := by
  have hok := h.ok.observed ho
  obtain ⟨cs, rfl, -⟩ := ho
  exact h.of_low (fun _ _ => rfl) (Nat.le_refl _) hok (h.ext.of_ext rfl)

theorem Low.observed (ho : Observed M M') : Low b M M' := fun _ _ => by rw [ho.blocks]

/-- **A memory that changes only the bytes of a local's block `c`** keeps
`RInv`, given its soundness and `ExtInv`. -/
theorem RInv.of_local (h : RInv L E u bl rb bp bc b M) {c : BlockId}
    (h1 : b ≤ c) (h2 : c < b + 6) (hne : ∀ c', c' ≠ c → M'.blocks c' = M.blocks c')
    (hflag : ∀ blk', M'.blocks c = some blk' → ∃ blk, M.blocks c = some blk ∧ blk'.shared = blk.shared)
    (hcell : ∀ n al, CellAt M c n al → CellAt M' c n al) (hn : M'.next = M.next) (hok : MemOK M')
    (hext : ExtInv L E u pcFty M') : RInv L E u bl rb bp bc b M' := by
  obtain ⟨g₁, g₂, g₃, g₄⟩ := h.lt
  have hc' : ∀ c', ∀ {n al}, CellAt M c' n al → CellAt M' c' n al := fun c' n al hc => by
    by_cases e : c' = c
    · subst e; exact hcell n al hc
    · exact cellAt_eqB (hne c' e) hc
  obtain ⟨⟨blk, hb, ha, hk⟩, blk', hb', ha', hk'⟩ := h.pb
  obtain ⟨blk₃, hb₃, ha₃, hk₃⟩ := h.rm
  exact {
    target := h.target
    ok := hok
    ext := hext
    pb := ⟨⟨blk, by rw [hne _ (by bomega), hb], ha, hk⟩, blk', by rw [hne _ (by bomega), hb'], ha', hk'⟩
    rm := ⟨blk₃, by rw [hne _ (by bomega), hb₃], ha₃, hk₃⟩
    lb := h.lb.of_blocks (hne _ (by bomega))
    lt := h.lt
    next := by rw [hn]; exact h.next
    cb := hc' b h.cb
    cs := hc' (b + 1) h.cs
    cn := hc' (b + 2) h.cn
    ci := hc' (b + 3) h.ci
    cl := hc' (b + 4) h.cl
    csh := hc' (b + 5) h.csh
    priv := fun c' h1' h2' blk hb => by
      by_cases e : c' = c
      · subst e
        obtain ⟨blk₀, hb₀, hs⟩ := hflag blk hb
        rw [hs]; exact h.priv _ h1' h2' blk₀ hb₀
      · exact h.priv c' h1' h2' blk (by rw [← hne c' e]; exact hb) }

/-- **A write to a local's block** keeps `RInv`. -/
theorem RInv.setMem (h : RInv L E u bl rb bp bc b M) {c : BlockId} (h1 : b ≤ c) (h2 : c < b + 6) (off : Nat)
    (bs : List AByte) (hbs : AmbJoin M (BytesAmb bs) := by amb_none) :
    RInv L E u bl rb bp bc b (VerifiedCC.Logic.setMem M c off bs) :=
  h.of_local h1 h2 (fun c' e => setMem_blocks_ne e)
    (fun blk' hb' => by
      cases hb : M.blocks c with
      | none => rw [setMem_none hb] at hb'; cases hb'
      | some blk =>
        obtain ⟨blk'', hb'', -, hs⟩ := setMem_flags hb off bs
        rw [hb'] at hb''; cases hb''; exact ⟨blk, rfl, hs⟩)
    (fun _ _ hc => cellAt_setMem hc) setMem_next (h.ok.setMem (h.priv c h1 h2) _ _ hbs) (h.ext.of_ext setMem_extCalls)

/-- **A store to a local's block** keeps `RInv`. -/
theorem RInv.storeMem (h : RInv L E u bl rb bp bc b M) {c : BlockId} (h1 : b ≤ c) (h2 : c < b + 6) (n : Nat)
    (v : Int) : RInv L E u bl rb bp bc b (VerifiedCC.Logic.storeMem M c n v) := by
  rw [storeMem_eq_setMem]; exact h.setMem h1 h2 _ _

/-- **A declaration with no initialiser** (`ResetOf`) keeps `RInv`. -/
theorem RInv.resetOf (h : RInv L E u bl rb bp bc b M) {c : BlockId} (h1 : b ≤ c) (h2 : c < b + 6) {n : Nat}
    (hr : ResetOf M c n M') : RInv L E u bl rb bp bc b M' :=
  h.of_local h1 h2 (fun c' e => resetOf_blocks_ne hr e)
    (fun blk' hb' => by
      cases hb : M.blocks c with
      | none =>
        rcases hr with rfl | ⟨blk₀, hb₀, -, -, rfl⟩
        · rw [hb] at hb'; cases hb'
        · rw [hb] at hb₀; cases hb₀
      | some blk =>
        obtain ⟨blk'', hb'', -, hs⟩ := resetOf_flags hr hb
        rw [hb'] at hb''; cases hb''; exact ⟨blk, rfl, hs⟩)
    (fun _ _ hc => resetOf_cellAt hr hc) (resetOf_next hr) (h.ok.resetOf (h.priv c h1 h2) hr)
    (h.ext.of_ext (resetOf_extCalls hr))

/-- **A call of `roman`** keeps `RInv`: it writes into `buf` only, and
keeps the rest (`RmRet`), and the blocks of the other locals. -/
theorem RInv.rmRet (h : RInv L E u bl rb bp bc b M) {k : Nat} (hR : RmRet b k M M') (hok : MemOK M') :
    RInv L E u bl rb bp bc b M' ∧ ∀ c, c < b + 6 → c ≠ b → M'.blocks c = M.blocks c := by
  obtain ⟨⟨mc, hw, hk⟩, -⟩ := hR
  have hokc : MemOK mc := hw.memOK h.ok (h.priv b (Nat.le_refl _) (by bomega))
  have hmc : RInv L E u bl rb bp bc b mc := h.of_local (c := b) (Nat.le_refl _) (by bomega)
    (fun c' e => hw.blocks_ne e)
    (fun blk' hb' => by
      cases hb : M.blocks b with
      | none => rw [hw.none_of hb] at hb'; cases hb'
      | some blk =>
        obtain ⟨blk'', hb'', he⟩ := hw.flags hb
        rw [hb'] at hb''; cases hb''; exact ⟨blk, rfl, by rw [← he]⟩)
    (fun n al hc => by
      obtain ⟨blk, hb, hok'⟩ := hc
      obtain ⟨blk', hb', he⟩ := hw.flags hb
      refine ⟨blk', hb', ?_⟩
      obtain ⟨p1, p2, p3, p4, p5, p6, p7⟩ := hok'
      rw [← he] at p2 p3 p4 p5 p7
      exact ⟨p1, p2, p3, p4, p5, p6, p7⟩)
    hw.next hokc (h.ext.of_ext hw.extCalls)
  have hmn : mc.next = M.next := hw.next
  refine ⟨(hmc.keepsE (KeepsE.of_keeps hk) hok (hmc.ext.of_ext hk.ext)).1, fun c hc hne => ?_⟩
  rw [hk.old c (by rw [hmn]; have := h.next; bomega), hw.blocks_ne hne]
end

/-! ### The calls of `print_ulong` and `putchar` -/

section
variable {L : Linked} {E : EnvSpec} {u bl rb bp bc : Nat} {b : BlockId} {M : Mem}
  {P : List Event → Prop} {W Q : State × List Event → Prop} {K : Cont} {log : List Event}

/-- **A ready call of `print_ulong`**, from a memory with `RInv`, makes
the calls of `putchar` for `v` in decimal, back with `RInv` and the
blocks below `b + 6` as they were (`pu_spec`). -/
theorem reach_puReadyR (hLp : PLink L E u bp bc) (hW : ∀ c, PutW c → W c) (hi : RInv L E u bl rb bp bc b M)
    {t : QualType} {lv : SrcPos} {pT : QualType} {lf : SrcPos} {e : Ast.Expr} (he : e.ty.ty = .int .ulong) {v : Nat}
    (hv : v < 2 ^ 64) {fpa : Footprint} (hfa : Reads fpa) (hP : ∀ p, WritesPre (decimal v) p → P (log ++ p))
    (hk : ∀ evs M', Writes (decimal v) evs → RInv L E u bl rb bp bc b M' → Low b M M' →
      Reach (openLTS L E) (fun c => P c.2) W Q (.stmt .null K (mA u b) [] M', log ++ evs)) :
    Reach (openLTS L E) (fun c => P c.2) W Q
      (.expr (puReady t lv pT lf e bp (v : Int) fpa) .discard K (mA u b) [] M, log) := by
  haveI := hLp.pre
  have hP₀ : P log := by simpa using hP [] ⟨[], decimal v, [], rfl, .nil, .inl rfl⟩
  have h0 : (0 : Int) ≤ v := by omega
  have h1 : (v : Int) < 2 ^ 64 := by exact_mod_cast hv
  refine reach_ready1_internal notAsm_discard (pu_callsInternal hLp hi.pb)
    ⟨_, pu_callStep hLp rfl hi.ok hi.pb he h0 h1 hfa⟩ hP₀ fun st hs => ?_
  rw [pu_callStep_inv hLp hi.pb h0 h1 hs]
  refine pu_spec hLp hW v hv M log _ hi.ok hi.ext hi.pb hP fun evs M₂ hw hk₂ hok₂ hext₂ => ?_
  obtain ⟨hi₂, hl₂⟩ := hi.keepsE hk₂ hok₂ hext₂
  exact reach_of_rule (fun h => exec_retVoid rfl (puDecl_noreturn L) h) (hP _ (WritesPre.done hw))
    (hk evs M₂ hw hi₂ hl₂)

/-- **A ready call of `putchar`**, with the code of `ch`, from a memory
with `RInv`, makes the call for `ch`, back with `RInv` and the blocks
below `b + 6` as they were (`reach_putchar`). -/
theorem reach_pcReadyR (hLp : PLink L E u bp bc) (hW : ∀ c, PutW c → W c) (hi : RInv L E u bl rb bp bc b M)
    {t : QualType} {lv : SrcPos} {pT : QualType} {lf : SrcPos} {e : Ast.Expr} (he : e.ty.ty = .int .int) {w : Int}
    {ch : Char} (hch : charArg ch = BitVec.ofInt 32 w) {fpa : Footprint}
    (hP : ∀ p, WritesPre [ch] p → P (log ++ p))
    (hk : ∀ evs M', Writes [ch] evs → RInv L E u bl rb bp bc b M' → Low b M M' →
      Reach (openLTS L E) (fun c => P c.2) W Q (.stmt .null K (mA u b) [] M', log ++ evs)) :
    Reach (openLTS L E) (fun c => P c.2) W Q
      (.expr (ready1 (.global "putchar" none) t lv pT lf e pcFty false tInt bc w fpa) .discard K (mA u b) [] M,
        log) := by
  haveI := hLp.pre
  have hT := hi.target
  obtain ⟨d₀, hd₀⟩ := hLp.d₀
  obtain ⟨-, blkc, hbc, halc, hkc⟩ := hi.pb
  have hP₀ : P log := by simpa using hP [] ⟨[], [ch], [], rfl, .nil, .inl rfl⟩
  have hok : ∃ h t' knr, ExtCallOK L E M (mA u b).unit "putchar" pcFty [e.ty.ty] [.int w] h t' knr := by
    rw [he]; exact hi.ext.callOK hd₀ rfl _
  refine reach_putchar hW hLp.contract hLp.noret notAsm_discard ⟨blkc, hbc, halc, hkc⟩ he (scalar_int hT)
    (signed_int hT) rfl (by rw [hT]; rfl) hok hi.ok.envClosed hi.ok.sharedResolved hP₀ ?_ ?_
  · intro sp
    rw [← hch]
    simpa using hP _ (WritesPre.call (ch := ch) (sp := sp) .nil)
  intro sp h t' knr rv ops hx hr
  rw [← hch] at hr ⊢
  rw [he] at hx
  have hw := Writes.single (sp := sp) hr
  exact reach_of_rule (fun h' => only_discardV.exec h') (hP _ (WritesPre.done hw))
    (hk _ _ hw (hi.recordExt hx) low_recordExt)
end

end TrackerTheorems.Roman
