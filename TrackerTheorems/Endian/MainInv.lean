/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Endian.MainFacts

/-!
# The memory of `main`'s body, and its first two loops

`MInv` says what `main`'s body keeps of the memory: it is sound, with
any definition of `putchar` already fixed one the calls agree with
(`ExtInv`); the blocks of `sum_bytes` and `putchar` are live, and
`hex`'s holds the digits; `N ≤ b`; the locals' blocks `b` to `b + 3`
(`w`, `total`, `i`, `k`) are private cells of 8, 4, 4 and 4 bytes.
Writes to the locals keep it, and so do calls.

* `reach_putc`: a call `putchar(e)` of a character of the output.
* `loop1`: `for (k = 0; k < 8; k++) { putchar(hex[w.b[k] >> 4]);
  putchar(hex[w.b[k] & 15]); }`, with `w`'s bytes those of `word0`,
  writes `line0To 8`, by induction on the passes left.
* `loop2`: `for (i = 0; i < 1000; i++) { w.n = (unsigned long)i *
  0x9e3779b97f4a7c15UL; total += sum_bytes(w.b, 8); }`, silent, leaves
  `totalTo 1000` in `total`, by induction on the passes left: a pass
  stores `wordOf i` in `w.n` (`asgL_int`), whose bytes `sum_bytes` reads
  through `w.b` (`sbCallee`, `exec_cpdCallR`).
-/

namespace TrackerTheorems.Endian

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic TrackerTheorems.Run
  TrackerTheorems.Common LeanCFrontend LeanCFrontend.Ast

/-- `putchar`'s block, live. -/
abbrev PcBlock (bc : BlockId) (m : Mem) : Prop :=
  ∃ blk, m.blocks bc = some blk ∧ blk.alive = true ∧ blk.kind = .function none "putchar"

/-- **The memory of `main`'s body**, its locals in the blocks `b` to `b + 3`. -/
structure MInv (L : Linked) (E : EnvSpec) (u bs bc bh N : Nat) (b : BlockId) (M : Mem) : Prop where
  target : L.target = Target.x86_64_linux
  ok : MemOK M
  ext : ExtInv L E u hxPcFty M
  sb : SbBlock u bs M
  pc : PcBlock bc M
  table : hxTable bh M
  hN : N ≤ b
  next : b + 3 < M.next
  cw : CellAt M b 8 8
  ct : CellAt M (b + 1) 4 4
  ci : CellAt M (b + 2) 4 4
  ck : CellAt M (b + 3) 4 4
  priv : ∀ c, b ≤ c → c < b + 4 → ∀ blk, M.blocks c = some blk → blk.shared = false

section
variable {L : Linked} {E : EnvSpec} {u bs bc bh N : Nat} {b : BlockId} {M M' : Mem}

theorem MInv.of_low (h : MInv L E u bs bc bh N b M) (hlt : ∀ b', b' ∈ [bs, bc, bh] → b' < N)
    (hlow : ∀ c, c < b + 4 → M'.blocks c = M.blocks c) (hn : M.next ≤ M'.next) (hok : MemOK M')
    (hext : ExtInv L E u hxPcFty M') : MInv L E u bs bc bh N b M' := by
  have hN := h.hN
  have hg : ∀ b', b' ∈ [bs, bc, bh] → M'.blocks b' = M.blocks b' := fun b' hb' =>
    hlow b' (by have := hlt b' hb'; bomega)
  obtain ⟨blk₁, hb₁, ha₁, hk₁⟩ := h.sb
  obtain ⟨blk₃, hb₃, ha₃, hk₃⟩ := h.pc
  exact {
    target := h.target
    ok := hok
    ext := hext
    sb := ⟨blk₁, by rw [hg bs (by simp), hb₁], ha₁, hk₁⟩
    pc := ⟨blk₃, by rw [hg bc (by simp), hb₃], ha₃, hk₃⟩
    table := h.table.of_blocks (hg bh (by simp))
    hN := hN
    next := Nat.lt_of_lt_of_le h.next hn
    cw := cellAt_eqB (hlow b (by bomega)) h.cw
    ct := cellAt_eqB (hlow (b + 1) (by bomega)) h.ct
    ci := cellAt_eqB (hlow (b + 2) (by bomega)) h.ci
    ck := cellAt_eqB (hlow (b + 3) (by bomega)) h.ck
    priv := fun c h1 h2 blk hb => h.priv c h1 h2 blk (by rw [← hlow c h2]; exact hb) }

theorem MInv.keeps (h : MInv L E u bs bc bh N b M) (hlt : ∀ b', b' ∈ [bs, bc, bh] → b' < N)
    (hk : Keeps M M') (hok : MemOK M') : MInv L E u bs bc bh N b M' :=
  h.of_low hlt (fun c hc => hk.old c (by have := h.next; bomega)) hk.next_le hok (h.ext.of_ext hk.ext)

theorem MInv.recordExt (h : MInv L E u bs bc bh N b M) {hh : Nat} {t : FunType} {knr : Bool} {y : Int}
    (hx : ExtCallOK L E M u "putchar" hxPcFty [.int .int] [.int y] hh t knr) :
    MInv L E u bs bc bh N b (M.recordExt "putchar" hh ⟨u, hxPcFty, [.int .int], [.int y]⟩) :=
  { h with ok := h.ok.recordExt _ _ _, ext := ExtInv.recordExt rfl hx }

theorem MInv.of_local (h : MInv L E u bs bc bh N b M) (hlt : ∀ b', b' ∈ [bs, bc, bh] → b' < N) {c : BlockId}
    (h1 : b ≤ c) (h2 : c < b + 4) (hne : ∀ c', c' ≠ c → M'.blocks c' = M.blocks c')
    (hflag : ∀ blk', M'.blocks c = some blk' → ∃ blk, M.blocks c = some blk ∧ blk'.shared = blk.shared)
    (hcell : ∀ n al, CellAt M c n al → CellAt M' c n al) (hn : M'.next = M.next) (hok : MemOK M')
    (hext : ExtInv L E u hxPcFty M') : MInv L E u bs bc bh N b M' := by
  have hN := h.hN
  have hg : ∀ b', b' ∈ [bs, bc, bh] → M'.blocks b' = M.blocks b' := fun b' hb' =>
    hne b' (by have := hlt b' hb'; bomega)
  have hc' : ∀ c', ∀ {n al}, CellAt M c' n al → CellAt M' c' n al := fun c' n al hc => by
    by_cases e : c' = c
    · subst e; exact hcell n al hc
    · exact cellAt_eqB (hne c' e) hc
  obtain ⟨blk₁, hb₁, ha₁, hk₁⟩ := h.sb
  obtain ⟨blk₃, hb₃, ha₃, hk₃⟩ := h.pc
  exact {
    target := h.target
    ok := hok
    ext := hext
    sb := ⟨blk₁, by rw [hg bs (by simp), hb₁], ha₁, hk₁⟩
    pc := ⟨blk₃, by rw [hg bc (by simp), hb₃], ha₃, hk₃⟩
    table := h.table.of_blocks (hg bh (by simp))
    hN := hN
    next := by rw [hn]; exact h.next
    cw := hc' b h.cw
    ct := hc' (b + 1) h.ct
    ci := hc' (b + 2) h.ci
    ck := hc' (b + 3) h.ck
    priv := fun c' h1' h2' blk hb => by
      by_cases e : c' = c
      · subst e
        obtain ⟨blk₀, hb₀, hs⟩ := hflag blk hb
        rw [hs]; exact h.priv _ h1' h2' blk₀ hb₀
      · exact h.priv c' h1' h2' blk (by rw [← hne c' e]; exact hb) }

theorem MInv.setMem (h : MInv L E u bs bc bh N b M) (hlt : ∀ b', b' ∈ [bs, bc, bh] → b' < N) {c : BlockId}
    (h1 : b ≤ c) (h2 : c < b + 4) (off : Nat) (bs' : List AByte)
    (hbs : AmbJoin M (BytesAmb bs') := by amb_none) :
    MInv L E u bs bc bh N b (VerifiedCC.Logic.setMem M c off bs') :=
  h.of_local hlt h1 h2 (fun c' e => setMem_blocks_ne e)
    (fun blk' hb' => by
      cases hb : M.blocks c with
      | none => rw [setMem_none hb] at hb'; cases hb'
      | some blk =>
        obtain ⟨blk'', hb'', -, hs⟩ := setMem_flags hb off bs'
        rw [hb'] at hb''; cases hb''; exact ⟨blk, rfl, hs⟩)
    (fun _ _ hc => cellAt_setMem hc) setMem_next (h.ok.setMem (h.priv c h1 h2) _ _ hbs) (h.ext.of_ext setMem_extCalls)

theorem MInv.storeMem (h : MInv L E u bs bc bh N b M) (hlt : ∀ b', b' ∈ [bs, bc, bh] → b' < N) {c : BlockId}
    (h1 : b ≤ c) (h2 : c < b + 4) (n : Nat) (v : Int) :
    MInv L E u bs bc bh N b (VerifiedCC.Logic.storeMem M c n v) := by
  rw [storeMem_eq_setMem]; exact h.setMem hlt h1 h2 _ _

theorem MInv.resetOf (h : MInv L E u bs bc bh N b M) (hlt : ∀ b', b' ∈ [bs, bc, bh] → b' < N) {c : BlockId}
    (h1 : b ≤ c) (h2 : c < b + 4) {n : Nat} (hr : ResetOf M c n M') : MInv L E u bs bc bh N b M' :=
  h.of_local hlt h1 h2 (fun c' e => resetOf_blocks_ne hr e)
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
end

/-! ### Values of `main`'s scalars -/

section
variable {L : Linked} {u : Nat} {b : BlockId} {M : Mem} (hT : L.target = Target.x86_64_linux)
include hT

theorem pureVal_ltV {x : String} {bx : BlockId} (hx : mNames x) (hb : (mA u b).locals x = some bx) {j : Int}
    (hc : cellVal M bx 4 true 4 = some j) (n : Int) (l l' l'' : SrcPos) :
    pureVal ⟨L, mA u b⟩ M (.mk (.cmp .lt (.signed 32) (rdV x tI l) (.mk (.intConst n) tI .rvalue l') false) tI
      .rvalue l'') = some (if j < n then 1 else 0) := by
  have hr : pureVal ⟨L, mA u b⟩ M (rdV x tI l) = some j :=
    pureVal_rdInt rfl (declVol_mA hx) (by simp [refBlock, hb]) (access_tI hT) hc
  rw [pureVal, hr]
  simp (config := { decide := true }) [cmpNum, cmpIsInt, intTy, Ast.Expr.ty, QualType.ty, QualType.quals, pureVal]

theorem convInt_ulong {x : Int} (h0 : 0 ≤ x) (h1 : x < 2 ^ 64) : convInt L.target .ulong x = x := by
  have hw : L.target.intWidth .ulong = 64 := by rw [hT]; rfl
  exact convInt_unsigned (by decide) (by rw [hT]; rfl) h0 (by rw [hw]; exact h1)

theorem incV {x : String} {bx : BlockId} (hx : mNames x) (hb : (mA u b).locals x = some bx) {j : Nat}
    (hc : cellVal M bx 4 true 4 = some (j : Int)) (hj : j < 2 ^ 31 - 1) (l : SrcPos) :
    Inc ⟨L, mA u b⟩ M (.mk (.var (.local x)) tI .lvalue l) true (.signed 32) tI bx 4 true 4 j (j + 1) .int :=
  ⟨⟨.local x, tI, l, rfl, by simp [refBlock, hb], rfl, declVol_mA hx, access_tI hT, rfl⟩, hc,
    .int, true, 32, rfl, rfl, by rw [convInt_int hT (by omega) (by omega)]; exact intArith_add_signed ⟨by omega, by omega⟩⟩
end

/-! ### The output -/

theorem line0To_succ (j : Nat) : line0To (j + 1) = line0To j ++ hex2 (byteAt word0 j) := by
  simp [line0To, List.range_succ, List.flatMap_append]

theorem line0To_prefix : ∀ n j, ∃ R, line0To (j + n) = line0To j ++ R
  | 0, j => ⟨[], by simp⟩
  | n + 1, j => by
    obtain ⟨R, hR⟩ := line0To_prefix n j
    exact ⟨R ++ hex2 (byteAt word0 (j + n)), by rw [← Nat.add_assoc, line0To_succ, hR, List.append_assoc]⟩

theorem output_split {j : Nat} (hj : j < 8) :
    ∃ R, output = line0To j ++ hexDigit (byteAt word0 j / 16) :: hexDigit (byteAt word0 j % 16) :: R := by
  obtain ⟨R, hR⟩ := line0To_prefix (8 - (j + 1)) (j + 1)
  rw [show j + 1 + (8 - (j + 1)) = 8 by omega, line0To_succ j] at hR
  refine ⟨R ++ ['\n'] ++ (hex8 (totalTo 1000) ++ ['\n']), ?_⟩
  rw [output, line0, hR]
  simp [hex2]

theorem byteAt_word0_lt (k : Nat) : byteAt word0 k < 256 := byteAt_lt _ _

theorem charArg_digit {d : Nat} (hd : d < 16) : charArg (hexDigit d) = BitVec.ofInt 32 ((hexDigit d).toNat : Int) :=
  (hxBytes_digit d hd).2.2.2.symm

/-! ### A call of `putchar` -/

section
variable {L : Linked} {E : EnvSpec} {u bc bh : Nat} {P : List Event → Prop} {W Q : State × List Event → Prop}

/-- **`putchar(e);`** for `e` of value `x`, the code of the character
`ch` (`charArg`) the output has after `done`: the call, then, once it
has returned as the contract allows, the continuation `hk`. -/
theorem reach_putc (hH : HexLink L E u bc bh) (hW : ∀ c, PutW c → W c) {a : Act} (ha : a.unit = u) {M : Mem}
    (hok : MemOK M) (hext : ExtInv L E u hxPcFty M) (hpc : PcBlock bc M)
    {ch : Char} {x : Int} {nd : ExprNode} {lx : SrcPos} (hv : pureVal ⟨L, a⟩ M (.mk nd hxI .rvalue lx) = some x)
    (hx : charArg ch = BitVec.ofInt 32 x)
    {log : List Event} {out done rest : List Char} (hout : out = done ++ ch :: rest)
    (hP : ∀ p, WritesPre out p → P (log ++ p)) {evs : List Event} (hw : Writes done evs)
    {K : Cont} {stk : List Frame}
    (hk : ∀ evs' hh t' knr, Writes (done ++ [ch]) evs' →
      ExtCallOK L E M u "putchar" hxPcFty [.int .int] [.int x] hh t' knr →
      Reach (openLTS L E) (fun c => P c.2) W Q (.stmt .null K a stk (M.recordExt "putchar" hh ⟨u, hxPcFty, [.int .int], [.int x]⟩), log ++ evs'))
    {gnT gT : QualType} {d e f : SrcPos} (hod : a.outDest = none := by rfl) :
    Reach (openLTS L E) (fun c => P c.2) W Q
      (.stmt (.expr (call1E (.global "putchar" none) gnT d gT e (.mk nd hxI .rvalue lx) hxPcFty false hxI .rvalue f))
        K a stk M, log ++ evs) := by
  haveI := hH.pre
  have hT := hH.target
  obtain ⟨d₀, hd₀⟩ := hH.d₀
  subst ha
  have hout' : out = (done ++ [ch]) ++ rest := by rw [hout]; simp
  have hP₀ : P (log ++ evs) := hP _ (by rw [hout]; exact (WritesPre.done hw).append _)
  refine only_exprS.reach hP₀ ?_
  refine Exec.reach (exec_call1 notAsm_discard (show refBlock ⟨L, a⟩ (.global "putchar" none) = some bc from
    hH.resolvePc) hv _ .src) hP₀ ?_
  rintro _ ⟨fpa, -, rfl⟩
  refine reach_putchar hW hH.contract hH.noret notAsm_discard hpc rfl
    (by rw [hT]; rfl) (by rw [hT]; rfl) rfl (by rw [hT]; rfl) (hext.callOK hd₀ rfl _) hok.envClosed hok.sharedResolved hP₀ ?_ ?_ hod
  · intro sp
    rw [List.append_assoc, ← hx]
    exact hP _ (by rw [hout']; exact (WritesPre.call hw).append _)
  intro sp hh t' knr rv ops hxc hr
  rw [← hx] at hr ⊢
  have hw' := hw.append (Writes.single (sp := sp) hr)
  have hPb := hP _ (by rw [hout']; exact (WritesPre.done hw').append rest)
  rw [List.append_assoc]
  exact reach_of_rule (fun h => only_discardV.exec h) hPb (hk _ hh t' knr hw' hxc)
end

/-! ### The loops -/

section
variable {L : Linked} {E : EnvSpec} {u bs bc bh N : Nat} {b : BlockId} {P : List Event → Prop}
  {W Q : State × List Event → Prop}

/-- **The first loop** (module documentation): from the test with `k`
holding `j`, after `j` passes, the loop writes the rest of `line0To 8`. -/
theorem loop1 (hH : HexLink L E u bc bh) (hC : L.comps u = program.composites) (hlt : ∀ b', b' ∈ [bs, bc, bh] → b' < N)
    (hW : ∀ c, PutW c → W c) (log : List Event) (hP : ∀ p, WritesPre output p → P (log ++ p)) {K : Cont} {t : Int}
    (hk : ∀ M evs, MInv L E u bs bc bh N b M → WBytes M b word0 → cellVal M (b + 1) 4 false 4 = some t →
      Writes (line0To 8) evs → Reach (openLTS L E) (fun c => P c.2) W Q (.stmt .null K (mA u b) [] M, log ++ evs)) :
    ∀ n (j : Nat), j + n = 8 → ∀ M evs, MInv L E u bs bc bh N b M → cellVal M (b + 3) 4 true 4 = some (j : Int) →
      WBytes M b word0 → cellVal M (b + 1) 4 false 4 = some t → Writes (line0To j) evs →
      Reach (openLTS L E) (fun c => P c.2) W Q (.stmt mFor1 K (mA u b) [] M, log ++ evs) := by
  have hT := hH.target
  intro n
  induction n with
  | zero =>
    intro j hj M evs hM hk₀ hw ht hwr
    obtain rfl : j = 8 := by omega
    have hP₀ : P (log ++ evs) := hP _ (by
      obtain ⟨R, hR⟩ := line0To_prefix 0 8
      rw [output, line0]; exact (WritesPre.done hwr).append _)
    exact reach_of_rule (fun h => exec_for (pureVal_ltV hT (.inr (.inr (.inr rfl))) (mA_k u b) hk₀ 8 _ _ _)
      (fun h1 => by simp at h1) (fun _ => h)) hP₀ (hk M evs hM hw ht hwr)
  | succ n ih =>
    intro j hj M evs hM hk₀ hw ht hwr
    have hj8 : j < 8 := by omega
    obtain ⟨R, hR⟩ := output_split hj8
    have hP₀ : P (log ++ evs) := hP _ (by rw [hR]; exact (WritesPre.done hwr).append _)
    refine reach_of_rule (fun h => exec_for (pureVal_ltV hT (.inr (.inr (.inr rfl))) (mA_k u b) hk₀ 8 _ _ _)
      (fun _ => h) (fun h0 => by simp at h0; omega)) hP₀ ?_
    refine reach_of_rule (fun h => exec_block_nil (exec_nullSeq h)) hP₀ ?_
    -- `putchar(hex[w.b[k] >> 4]);`
    have hc := byteAt_word0_lt j
    obtain ⟨Pg, g, hu, hg, hgt⟩ := hH.hex
    have hi₁ : ∀ lw lb lk lp l4 la, pureVal ⟨L, mA u b⟩ M (.mk (.arith .shr (.signed 32) (wByteI lw lb lk lp)
        (.mk (.intConst 4) tI .rvalue l4) false) tI .rvalue la) = some ((byteAt word0 j / 16 : Nat) : Int) := by
      intro lw lb lk lp l4 la
      rw [pureVal, pureVal_wByteI hT hC hM.cw hw hk₀ hj8]
      simp only [intTy, Ast.Expr.ty, QualType.ty, QualType.quals, arithIntOf, pureVal]
      simp (config := { decide := true }) only [↓reduceIte]
      exact intArith_shr4
    refine reach_putc hH hW (mA_unit u b) hM.ok hM.ext hM.pc
      (pureVal_hexArg hT hu hg hgt hH.resolveHex hM.table (by omega) (hi₁ _ _ _ _ _ _) _ _)
      (charArg_digit (by omega)) hR hP hwr fun evs₁ hh t' knr hw₁ hx₁ => ?_
    have hM₁ := hM.recordExt hx₁
    have hP₁ : P (log ++ evs₁) := hP _ (by
      rw [hR, show line0To j ++ hexDigit (byteAt word0 j / 16) :: hexDigit (byteAt word0 j % 16) :: R =
        (line0To j ++ [hexDigit (byteAt word0 j / 16)]) ++ (hexDigit (byteAt word0 j % 16) :: R) by simp]
      exact (WritesPre.done hw₁).append _)
    refine reach_of_rule exec_nullSeq hP₁ ?_
    -- `putchar(hex[w.b[k] & 15]);`
    have hi₂ : ∀ lw lb lk lp l4 la, pureVal ⟨L, mA u b⟩ (M.recordExt "putchar" hh (ExtCallOK.record hx₁))
        (.mk (.arith .bitAnd (.signed 32) (wByteI lw lb lk lp) (.mk (.intConst 15) tI .rvalue l4) false) tI .rvalue la) =
        some ((byteAt word0 j % 16 : Nat) : Int) := by
      intro lw lb lk lp l4 la
      rw [pureVal, pureVal_wByteI hT hC hM₁.cw hw hk₀ hj8]
      simp only [intTy, Ast.Expr.ty, QualType.ty, QualType.quals, arithIntOf, pureVal]
      simp (config := { decide := true }) only [↓reduceIte]
      exact intArith_and15 hc
    have hR₂ : output = (line0To j ++ [hexDigit (byteAt word0 j / 16)]) ++ hexDigit (byteAt word0 j % 16) :: R := by
      rw [hR]; simp
    refine reach_putc hH hW (mA_unit u b) hM₁.ok hM₁.ext hM₁.pc
      (pureVal_hexArg hT hu hg hgt hH.resolveHex hM₁.table (by omega) (hi₂ _ _ _ _ _ _) _ _)
      (charArg_digit (by omega)) hR₂ hP hw₁ fun evs₂ hh₂ t₂ knr₂ hw₂ hx₂ => ?_
    have hM₂ := hM₁.recordExt hx₂
    have hw₂' : Writes (line0To (j + 1)) evs₂ := by
      rw [line0To_succ]; simpa [hex2] using hw₂
    have hP₂ : P (log ++ evs₂) := hP _ (by
      obtain ⟨R', hR'⟩ := line0To_prefix (8 - (j + 1)) (j + 1)
      rw [show j + 1 + (8 - (j + 1)) = 8 by omega] at hR'
      rw [output, line0, hR', List.append_assoc, List.append_assoc]; exact (WritesPre.done hw₂').append _)
    refine reach_of_rule (fun h => exec_nullSeqEnd (exec_nullEnd h)) hP₂ ?_
    rw [show ∀ X : Mem, X.freeAll [] = X from fun _ => rfl]
    -- `k++`
    refine reach_of_rule (fun h => exec_nullForIncDec (incV hT (.inr (.inr (.inr rfl))) (mA_k u b) (by exact hk₀) (by omega) _) h)
      hP₂ ?_
    rw [convInt_int hT (by omega) (by omega)]
    refine ih (j + 1) (by omega) _ _ (hM₂.storeMem hlt (by bomega) (by bomega) 4 _) ?_ ?_ ?_ hw₂'
    · rw [cellVal_storeMem' hM₂.ck, (mLV_k_int hT).wrap (by simp only [Fits, ↓reduceIte]; omega)]
      push_cast; rfl
    · intro k hk; rw [cellValAt_storeMem_ne (by bomega)]; exact hw k hk
    · rw [cellVal_storeMem_ne (by bomega)]; exact ht
end

/-! ### The checksum loop -/

theorem wordOf_lt (i : Nat) : wordOf i < 2 ^ 64 := Nat.mod_lt _ (by decide)

theorem totalTo_lt : ∀ n, totalTo n < 2 ^ 32
  | 0 => by simp [totalTo]
  | _ + 1 => Nat.mod_lt _ (by decide)

section
variable {L : Linked} {E : EnvSpec} {log : List Event} {Q : State → Prop} {u bs bc bh N : Nat} {b : BlockId}
  {K : Cont} {stk : List Frame}

theorem pureVal_opU64 {X : Ctx} {M : Mem} {o : ArithOp} {a c : Ast.Expr} {l : SrcPos} {x y : Int}
    (ha : pureVal X M a = some x) (hc : pureVal X M c = some y) (hta : intTy a.ty = true) (htc : intTy c.ty = true) :
    pureVal X M (.mk (.arith o (.unsigned 64) a c false) tUL .rvalue l) = intArith o false 64 x y := by
  rw [pureVal]; simp [ha, hc, hta, htc, arithIntOf]

/-- **`(unsigned long)i * 0x9e3779b97f4a7c15UL`**, `i` holding `j < 1000`: `wordOf j`. -/
theorem pureVal_wordE (hT : L.target = Target.x86_64_linux) {M : Mem} {j : Nat} (hj : j < 1000)
    (hi : cellVal M (b + 2) 4 true 4 = some (j : Int)) (l₁ l₂ l₃ : SrcPos) :
    pureVal ⟨L, mA u b⟩ M (.mk (.arith .mul (.unsigned 64) (.mk (.conv .cast (rdV "i" tI l₁) true false []) tUL
      .rvalue l₁) (.mk (.intConst 11400714819323198485) tUL .rvalue l₂) false) tUL .rvalue l₃) =
      some (wordOf j : Int) := by
  have hr : pureVal ⟨L, mA u b⟩ M (rdV "i" tI l₁) = some (j : Int) :=
    pureVal_rdInt rfl (declVol_mA (.inr (.inr (.inl rfl)))) (by simp [refBlock, mA_i]) (access_tI hT) hi
  have hcast : pureVal ⟨L, mA u b⟩ M (.mk (.conv .cast (rdV "i" tI l₁) true false []) tUL .rvalue l₁) =
      some (j : Int) := by
    simp only [pureVal, intConvKind, intTy, Ast.Expr.ty, QualType.ty, QualType.quals] at hr ⊢
    rw [hr]
    simp (config := { decide := true }) only [↓reduceIte, Option.map_some]
    rw [convInt_ulong hT (by omega) (by omega)]
  rw [pureVal_opU64 hcast (show pureVal ⟨L, mA u b⟩ M (.mk (.intConst 11400714819323198485) tUL .rvalue l₂) =
    some 11400714819323198485 from rfl) rfl rfl, intArith_mul_unsigned, wordOf]
  congr 1

/-- **The checksum loop** (module documentation): from the test with
`i` holding `j` and `total` holding `totalTo j`, after `j` passes, the
loop ends silently with `total` holding `totalTo 1000`. -/
theorem loop2 [E.PreTrue] (hL : SbLink L u) (hC : L.comps u = program.composites)
    (hlt : ∀ b', b' ∈ [bs, bc, bh] → b' < N) (hrs : L.resolve u "sum_bytes" = some bs)
    (hk : ∀ M, MInv L E u bs bc bh N b M → cellVal M (b + 1) 4 false 4 = some (totalTo 1000 : Int) →
      Exec L E log Q (.stmt .null K (mA u b) stk M)) :
    ∀ n (j : Nat), j + n = 1000 → ∀ M, MInv L E u bs bc bh N b M → cellVal M (b + 2) 4 true 4 = some (j : Int) →
      cellVal M (b + 1) 4 false 4 = some (totalTo j : Int) → Exec L E log Q (.stmt mFor2 K (mA u b) stk M) := by
  have hT := hL.target
  intro n
  induction n with
  | zero =>
    intro j hj M hM hi ht
    obtain rfl : j = 1000 := by omega
    exact exec_for (pureVal_ltV hT (.inr (.inr (.inl rfl))) (mA_i u b) hi 1000 _ _ _) (fun h1 => by simp at h1)
      (fun _ => hk M hM ht)
  | succ n ih =>
    intro j hj M hM hi ht
    have hj1 : j < 1000 := by omega
    refine exec_for (pureVal_ltV hT (.inr (.inr (.inl rfl))) (mA_i u b) hi 1000 _ _ _) (fun _ => ?_)
      (fun h0 => by simp at h0; omega)
    refine exec_block_nil (exec_nullSeq ?_)
    -- `w.n = (unsigned long)i * 0x9e3779b97f4a7c15UL;`
    refine exec_assignLStmt (asgL_int (X := ⟨L, mA u b⟩) (locVal_wn hT hC hM.cw _ _) (volFree_wn hT hC _ _) rfl
      (access_tUL hT) (slotAt_of_cellAt hM.cw) (pureVal_wordE hT hj1 hi _ _ _)) (exec_nullSeq ?_)
    generalize hM₁ : VerifiedCC.Logic.setMem M b 0 ((bytesOfInt 8 (wordOf j : Int)).map VerifiedCC.C.AByte.int) = M₁
    have hbw : WBytes M₁ b (wordOf j) := fun k hk => by rw [← hM₁]; exact cellValAt_setMem_byte hM.cw (wordOf_lt j) hk
    have hM₁' : MInv L E u bs bc bh N b M₁ := by rw [← hM₁]; exact hM.setMem hlt (Nat.le_refl _) (by bomega) _ _
    have hb₁ : ∀ c, c ≠ b → M₁.blocks c = M.blocks c := fun c hc => by rw [← hM₁]; exact setMem_blocks_ne hc
    have hi₁ : cellVal M₁ (b + 2) 4 true 4 = some (j : Int) := by rw [cellVal_eqB (hb₁ _ (by bomega))]; exact hi
    have ht₁ : cellVal M₁ (b + 1) 4 false 4 = some (totalTo j : Int) := by
      rw [cellVal_eqB (hb₁ _ (by bomega))]; exact ht
    -- `total += sum_bytes(w.b, 8);`
    refine only_exprS.exec ?_
    have hcs := sbCallee (E := E) (bs := bs) (bw := b) (v := wordOf j) hL log (mA_unit u b) (es := #[wArg (ps 42 24 557) (ps 42 25 558), .mk (.intConst 8) tI .rvalue (ps 42 29 562)]) rfl
    have hcpd : CpdV ⟨L, mA u b⟩ M₁ (.mk (.var (.local "total")) tU .lvalue (ps 42 5 538)) .add (.unsigned 32) tU
        .usualArith .assign (b + 1) 4 false 4 (totalTo j : Int) (sumBytes (wordOf j) : Int) (totalTo (j + 1) : Int)
        .uint :=
      ⟨⟨.local "total", tU, ps 42 5 538, rfl, by simp [refBlock, mA_total], rfl, declVol_mA (.inr (.inl rfl)),
        access_tU hT, rfl⟩, ht₁, ⟨rfl, rfl⟩, ⟨.uint, false, 32, rfl, rfl, by
          rw [convInt_uint hT (by omega) (by exact_mod_cast totalTo_lt j), intArith_add_unsigned]
          rw [show totalTo (j + 1) = (totalTo j + sumBytes (wordOf j)) % 2 ^ 32 from rfl]
          congr 1⟩⟩
    refine (exec_cpdCallR notAsm_discard hcs.toR ⟨hM₁'.sb, hM₁'.cw, hbw⟩ hM₁'.ok hcpd
      (fun M' hk' => hk'.old _ (by have := hM₁'.next; bomega))
      (show refBlock ⟨L, mA u b⟩ (.global "sum_bytes" none) = some bs from hrs) (argVals_sbArgs hT hC hM₁'.cw _ _ _)).bind ?_
    rintro _ ⟨M₂, fp, hk₂, hok₂, rfl⟩
    rw [convInt_uint hT (by omega) (by exact_mod_cast totalTo_lt (j + 1))]
    have hM₂ := hM₁'.keeps hlt hk₂ hok₂
    refine only_discardV.exec (exec_nullSeqEnd (exec_nullEnd ?_))
    rw [show ∀ X : Mem, X.freeAll [] = X from fun _ => rfl]
    have hi₂ : cellVal (VerifiedCC.Logic.storeMem M₂ (b + 1) 4 (totalTo (j + 1) : Int)) (b + 2) 4 true 4 =
        some (j : Int) := by
      rw [cellVal_storeMem_ne (by bomega), cellVal_eqB (hk₂.old _ (by have := hM₁'.next; bomega))]; exact hi₁
    -- `i++`
    refine exec_nullForIncDec (incV hT (.inr (.inr (.inl rfl))) (mA_i u b) hi₂ (by omega) _) ?_
    rw [convInt_int hT (by omega) (by omega)]
    have hM₃ := hM₂.storeMem hlt (c := b + 1) (by bomega) (by bomega) 4 (totalTo (j + 1) : Int)
    refine ih (j + 1) (by omega) _ (hM₃.storeMem hlt (by bomega) (by bomega) 4 _) ?_ ?_
    · rw [cellVal_storeMem' hM₃.ci, (mLV_i_int hT).wrap (by simp only [Fits, ↓reduceIte]; omega)]
      push_cast; rfl
    · rw [cellVal_storeMem_ne (by bomega), cellVal_storeMem' hM₂.ct,
        (mLV_total_int hT).wrap (fits_unsigned (by simpa using totalTo_lt (j + 1)))]
end

end TrackerTheorems.Endian
