/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Digits.PrintVals
import TrackerTheorems.Logic.PutcharCall
import TrackerTheorems.Logic.MemOK
import TrackerTheorems.Writes
import VerifiedCCLogic.DoWhile

/-!
# `print_ulong` makes the calls of `putchar` for its argument in decimal

    static void print_ulong(unsigned long v) {
      len = 0;
      pending = v;
      do
        buf[len++] = next_digit();
      while (pending != 0);
      while (len > 0)
        putchar(buf[--len]);
    }

The first loop writes `dg (v / 10 ^ i)` into byte `i` of `buf` for each
`i` below `J`, the number of `v`'s decimal digits (`exec_digit`, by
`exec_asgIncCall`, in every order the semantics allows for the
increment, the call and the store; `exec_dw`); the second passes them
to `putchar`, last first (`reach_pr`, by `exec_call1Inc` and
`reach_putchar`), which is `v` in decimal (`decimal_pr`). The body
keeps the caller's memory but for the globals' bytes and its external
definitions (`GF`, `pu_spec`).
-/

namespace TrackerTheorems.Digits

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic TrackerTheorems.Run
  TrackerTheorems.Common LeanCFrontend LeanCFrontend.Ast

theorem GCells.privF {bB bL bP : BlockId} {M : Mem} (h : GCells bB bL bP M) {b : BlockId} (hb : b ∈ [bB, bL, bP]) :
    ∀ blk, M.blocks b = some blk → blk.shared = false := by
  obtain ⟨blk, h1, h2⟩ := h.priv b hb
  intro blk' h'; rw [h1] at h'; cases h'; exact h2

/-- What `print_ulong`'s proof uses of its entry memory `m₁`. -/
structure Ent (u bB bL bP bc bn bp : Nat) (m₁ : Mem) : Prop where
  gc : GCells bB bL bP m₁
  db : DBlocks u bp bc bn m₁
  fr : VerifiedCC.Logic.Mem.Fresh m₁
  lt : ∀ b ∈ [bB, bL, bP], b < m₁.next

/-- **A memory of `print_ulong`'s body**, from its entry memory `m₁`:
the globals' frame, sound, with a definition of `putchar` the calls
allow. -/
structure PIn (L : Linked) (E : EnvSpec) (u bB bL bP : Nat) (m₁ M : Mem) : Prop where
  gf : GF bB bL bP m₁ M
  ok : MemOK M
  ext : ExtInv L E u pcFty M

namespace PIn
variable {L : Linked} {E : EnvSpec} {u bB bL bP bc bn bp : Nat} {m₁ M M' : Mem}
  (h : PIn L E u bB bL bP m₁ M) (he : Ent u bB bL bP bc bn bp m₁)
include h he

theorem gc : GCells bB bL bP M := he.gc.gf h.gf
theorem db : DBlocks u bp bc bn M := he.db.gf he.gc he.fr h.gf
theorem lt : ∀ b ∈ [bB, bL, bP], b < M.next := fun b hb => Nat.lt_of_lt_of_le (he.lt b hb) h.gf.next_le

theorem storeMem {c : BlockId} (hc : c ∈ [bB, bL, bP]) (n : Nat) (v : Int) :
    PIn L E u bB bL bP m₁ (VerifiedCC.Logic.storeMem M c n v) :=
  ⟨h.gf.storeMem hc n v, h.ok.storeMem ((h.gc he).privF hc) n v, h.ext.of_ext storeMem_extCalls'⟩

theorem setMem {c : BlockId} (hc : c ∈ [bB, bL, bP]) (off : Nat) (bs : List AByte)
    (hbs : AmbJoin M (BytesAmb bs) := by amb_none) :
    PIn L E u bB bL bP m₁ (VerifiedCC.Logic.setMem M c off bs) :=
  ⟨h.gf.setMem hc off bs, h.ok.setMem ((h.gc he).privF hc) off bs hbs, h.ext.of_ext setMem_extCalls⟩

theorem keeps (hk : Keeps M M') (hok : MemOK M') : PIn L E u bB bL bP m₁ M' :=
  ⟨h.gf.trans (GF.of_keeps hk (h.lt he)), hok, h.ext.of_ext hk.ext⟩
end PIn

/-- A base memory of `buf[len++] = next_digit()`: `buf`'s block `Bj`,
`len` holding `j`. -/
abbrev DBase (L : Linked) (E : EnvSpec) (u bB bL bP : Nat) (m₁ : Mem) (Bj : Block) (j : Nat) (mb : Mem) : Prop :=
  PIn L E u bB bL bP m₁ mb ∧ mb.blocks bB = some Bj ∧ cellVal mb bL 4 true 4 = some (j : Int)

section
variable {L : Linked} {E : EnvSpec} {u bB bL bP bc bn bp : Nat} {log : List Event} {b : BlockId} {m₁ : Mem}
  (hL : DLink L E u bB bL bP bc bn bp) (he : Ent u bB bL bP bc bn bp m₁)
include hL he

omit hL he in
theorem wrap_len {j : Nat} (hj : j < 2 ^ 31) : wrapInt true 4 (j : Int) = j :=
  wrapInt_signed (by simp) (by simp; omega) (by decide)

/-- **`buf[len++] = next_digit();`** (module documentation): from `len`
holding `j < 32` and `pending` holding `p`, it ends with `len` holding
`j + 1`, `pending` `p / 10`, byte `j` of `buf` `dg p`, the bytes below
`j` as they were. -/
theorem exec_digit {Q : State → Prop} {t pT : QualType} {l : List SrcPos} {K : Cont} {stk : List Frame} {M : Mem}
    {j p : Nat} (hp : p < 2 ^ 64) (hj : j < 32) (hM : PIn L E u bB bL bP m₁ M)
    (hl : cellVal M bL 4 true 4 = some (j : Int)) (hpd : cellVal M bP 8 false 8 = some (p : Int))
    (hk : ∀ M', PIn L E u bB bL bP m₁ M' → cellVal M' bL 4 true 4 = some ((j + 1 : Nat) : Int) →
      cellVal M' bP 8 false 8 = some ((p / 10 : Nat) : Int) → cellValAt M' bB j 1 true 1 = some (dg p) →
      (∀ i, i < j → cellValAt M' bB i 1 true 1 = cellValAt M bB i 1 true 1) →
      Exec L E log Q (.stmt .null K (puAct u b) stk M')) :
    Exec L E log Q (.stmt (.expr (storeD t pT l)) K (puAct u b) stk M) := by
  haveI := hL.pre
  have hT := hL.target
  obtain ⟨Bj, hBj, -⟩ := (hM.gc he).buf
  have hne := (hM.gc he).ne
  have hwI : (bufS false true l l[9]! bB bL j (j + 1) j (dg p)).wI L.target = ((j + 1 : Nat) : Int) := by
    show convInt L.target .int ((j : Int) + 1) = _
    rw [convInt_int hT (by omega) (by omega)]; push_cast; rfl
  have hmS : ∀ mb, (bufS false true l l[9]! bB bL j (j + 1) j (dg p)).mS L.target mb =
      VerifiedCC.Logic.storeMem mb bL 4 ((j + 1 : Nat) : Int) := fun mb => by
    show VerifiedCC.Logic.storeMem mb bL 4 _ = _; rw [hwI]
  have hlen₁ : ∀ mb, PIn L E u bB bL bP m₁ mb → cellVal (VerifiedCC.Logic.storeMem mb bL 4 ((j + 1 : Nat) : Int)) bL 4 true 4 =
      some ((j + 1 : Nat) : Int) := fun mb hP => by
    rw [cellVal_storeMem' (hP.gc he).len, wrap_len (by omega)]
  rw [storeD_eq t pT l bB bL j (dg p) bn]
  refine only_exprS.exec <| (exec_asgIncCall (S := bufS false true l l[9]! bB bL j (j + 1) j (dg p))
    (g := gND t pT (l.drop 6) bn) (G := DBase L E u bB bL bP m₁ Bj j)
    (G₀ := fun mb => DBase L E u bB bL bP m₁ Bj j mb ∧ cellVal mb bP 8 false 8 = some (p : Int))
    (G₁ := fun mb => DBase L E u bB bL bP m₁ Bj j mb ∧ cellVal mb bP 8 false 8 = some ((p / 10 : Nat) : Int))
    (I := NdInv u bn bP p) (Rr := NdRet bP p) notAsm_discard ⟨⟨hM, hBj, hl⟩, hpd⟩ (fun _ h => h.1) (fun _ h => h.1)
    ?hOK ?hI ?hne ?hag (rb_nd hL) (ndCallee hL rfl hp) ?hR₀ ?hR₁).bind ?_
  case hOK =>
    rintro mb ⟨hP, -, hl'⟩
    refine ⟨bufS_ok hL (hP.gc he) hl' (by omega) (by omega) (intArith_add_signed ⟨by omega, by omega⟩)
      (by simp [incVal]) hj, hP.ok, ?_⟩
    rw [hmS]; exact (hP.storeMem he (by simp) 4 _).ok
  case hI =>
    rintro mb ⟨⟨hP, -, -⟩, hpd'⟩
    obtain ⟨-, -, ⟨bk, hbk, hak, hkk⟩⟩ := hP.db he
    obtain ⟨bl, hbl, hsl⟩ := (hP.gc he).priv bP (by simp)
    have hnb := (hP.db he).ne (hP.gc he) bn (by simp)
    rw [hmS]
    refine ⟨⟨⟨bk, hbk, hak, hkk⟩, hpd', bl, hbl, hsl⟩, ⟨⟨bk, by rw [storeMem_blocks_ne hnb.2.1, hbk], hak, hkk⟩,
      by rw [cellVal_storeMem_ne hne.2.2.symm]; exact hpd', bl, by rw [storeMem_blocks_ne hne.2.2.symm, hbl], hsl⟩⟩
  case hne =>
    rintro mb ⟨hP, -, hl'⟩ e
    have := hlen₁ mb hP
    rw [← hmS, e, hl'] at this
    have := Option.some.inj this
    omega
  case hag =>
    rintro mb mb' ⟨-, hB, -⟩ ⟨-, hB', -⟩
    exact ⟨allSub_conv (va_decay rfl (rb_buf hL) (hB'.trans hB.symm)) (allSub_var va_var), allSub_var va_var⟩
  case hR₀ =>
    rintro mb M' ⟨⟨hP, hB, hl'⟩, hpd'⟩ hR hok
    have hP₁ := (hP.storeMem he (c := bP) (by simp) 8 ((p / 10 : Nat) : Int)).keeps he hR hok
    have hlt := hP.lt he
    refine ⟨⟨hP₁, ?_, ?_⟩, ?_⟩
    · rw [hR.old bB (by rw [storeMem_next]; exact hlt bB (by simp)), storeMem_blocks_ne hne.2.1, hB]
    · rw [hR.cellVal (by rw [storeMem_next]; exact hlt bL (by simp)), cellVal_storeMem_ne hne.2.2]; exact hl'
    · rw [hR.cellVal (by rw [storeMem_next]; exact hlt bP (by simp)), cellVal_storeMem' (hP.gc he).pend]
      simp [wrapInt]; omega
  case hR₁ =>
    rintro mb M' ⟨⟨hP, hB, hl'⟩, hpd'⟩ hR hok
    rw [hmS] at hR
    have hlt := hP.lt he
    have hP₁ := ((hP.storeMem he (c := bL) (by simp) 4 ((j + 1 : Nat) : Int)).storeMem he (c := bP) (by simp) 8
      ((p / 10 : Nat) : Int)).keeps he hR hok
    have hlM : cellVal M' bL 4 true 4 = some ((j + 1 : Nat) : Int) := by
      rw [hR.cellVal (by rw [storeMem_next, storeMem_next]; exact hlt bL (by simp)), cellVal_storeMem_ne hne.2.2]
      exact hlen₁ mb hP
    refine ⟨VerifiedCC.Logic.storeMem M' bL 4 (j : Int), ⟨⟨hP₁.storeMem he (by simp) 4 _, ?_, ?_⟩, ?_⟩, ?_⟩
    · rw [storeMem_blocks_ne hne.1, hR.old bB (by rw [storeMem_next, storeMem_next]; exact hlt bB (by simp)),
        storeMem_blocks_ne hne.2.1, storeMem_blocks_ne hne.1, hB]
    · rw [cellVal_storeMem' (hP₁.gc he).len, wrap_len (by omega)]
    · rw [cellVal_storeMem_ne hne.2.2.symm, hR.cellVal (by rw [storeMem_next, storeMem_next]; exact hlt bP (by simp)),
        cellVal_storeMem' (by exact cellAt_storeMem_ne hne.2.2.symm (hP.gc he).pend)]
      simp [wrapInt]; omega
    · rw [hmS, storeMem_storeMem, storeMem_self hlM]
  rintro _ ⟨mb, fp, ⟨⟨hP, hB, hl'⟩, hpd'⟩, rfl⟩
  refine only_discardV.exec ?_
  rw [hmS]
  have hP₁ := hP.storeMem he (c := bL) (by simp) 4 ((j + 1 : Nat) : Int)
  refine hk _ (hP₁.setMem he (by simp) _ _) ?_ ?_ ?_ ?_
  · rw [cellVal_setMem_ne hne.1.symm]; exact hlen₁ mb hP
  · rw [cellVal_setMem_ne hne.2.1.symm, cellVal_storeMem_ne hne.2.2.symm]; exact hpd'
  · have hrd : ReadAt (VerifiedCC.Logic.storeMem mb bL 4 ((j + 1 : Nat) : Int)) bB j 1 1 := by
      obtain ⟨blk, hb, ⟨-, ha, hk', hs, -, -, hv, -⟩, -⟩ := (hP₁.gc he).buf
      exact ⟨blk, hb, ⟨by decide, ha, by simp [Block.isObject, hk'], by omega, .inl (Nat.one_dvd _), Nat.one_dvd _,
        by decide, hv⟩⟩
    rw [cellValAt_setMem_self hrd]
    rw [wrapInt_signed (by unfold dg; simp; omega) (by unfold dg; simp; omega) (by decide)]
  · intro i hi
    rw [cellValAt_setMem_disjoint (by simp [bytesOfInt]; omega), cellValAt_storeMem_ne hne.1,
      cellValAt_eqB (hB.trans hBj.symm)]
omit hL he in
theorem div_succ (v j : Nat) : v / 10 ^ j / 10 = v / 10 ^ (j + 1) := by
  rw [Nat.div_div_eq_div_mul, ← Nat.pow_succ]

/-- **The first loop** (module documentation): from `len` holding `j`
and `pending` `v / 10 ^ j`, the first `j` bytes of `buf` written, and
`j = 0` or `v / 10 ^ j ≠ 0`, it ends with `len` holding `J`, `v`'s
number of digits, and the first `J` bytes written. -/
theorem exec_dw {Q : State → Prop} {t pT : QualType} {l lc : List SrcPos} {K : Cont} {stk : List Frame} {v : Nat}
    (hv : v < 2 ^ 64)
    (hk : ∀ (J : Nat) (M' : Mem), PIn L E u bB bL bP m₁ M' → cellVal M' bL 4 true 4 = some (J : Int) →
      (∀ i : Nat, i < J → cellValAt M' bB i 1 true 1 = some (dg (v / 10 ^ i))) → 0 < J → v / 10 ^ J = 0 →
      (J = 1 ∨ v / 10 ^ (J - 1) ≠ 0) → Exec L E log Q (.stmt .null K (puAct u b) stk M')) :
    ∀ (n j : Nat) (M : Mem), 20 - j = n → PIn L E u bB bL bP m₁ M → cellVal M bL 4 true 4 = some (j : Int) →
      cellVal M bP 8 false 8 = some ((v / 10 ^ j : Nat) : Int) → (j = 0 ∨ v / 10 ^ j ≠ 0) →
      (∀ i : Nat, i < j → cellValAt M bB i 1 true 1 = some (dg (v / 10 ^ i))) →
      Exec L E log Q (.stmt (.doWhile (.expr (storeD t pT l)) (condP lc)) K (puAct u b) stk M) := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
  intro j M hn hP hl hpd hj0 hby
  have hj20 : j < 20 := by
    rcases hj0 with rfl | h
    · omega
    · exact lt_20_of_div hv h
  have hq : v / 10 ^ j < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hv
  refine exec_doWhile (exec_digit hL he hq (by omega) hP hl hpd fun M' hP' hl' hpd' hbj hold => ?_)
  rw [div_succ] at hpd'
  have hby' : ∀ i, i < j + 1 → cellValAt M' bB i 1 true 1 = some (dg (v / 10 ^ i)) := by
    intro i hi
    by_cases e : i = j
    · subst e; exact hbj
    · rw [hold i (by omega)]; exact hby i (by omega)
  refine exec_nullDo (pv_condP hL hpd' lc) (fun hne => ?_) (fun h0 => ?_)
  · have hne' : v / 10 ^ (j + 1) ≠ 0 := fun h => by simp [h] at hne
    exact ih (20 - (j + 1)) (by omega) (j + 1) M' rfl hP' hl' hpd' (.inr hne') hby'
  · have h0' : v / 10 ^ (j + 1) = 0 := by
      by_cases h : v / 10 ^ (j + 1) = 0
      · exact h
      · simp [h] at h0
    refine hk (j + 1) M' hP' hl' hby' (by omega) h0' ?_
    rcases hj0 with rfl | h
    · exact .inl rfl
    · exact .inr (by simpa using h)

/-- **The second loop** (module documentation): from `len` holding `j`,
the first `j` bytes of `buf` the digits written, the text `pre` written,
`pre ++ pr v j` is `v` in decimal, it writes `pr v j`. -/
theorem reach_pr {P : List Event → Prop} {W Q : State × List Event → Prop} (hW : ∀ c, PutW c → W c)
    {pcT pcP : QualType} {l₁ l₂ l₃ : SrcPos} {la lc : List SrcPos} {K : Cont} {stk : List Frame} {v : Nat}
    {log₀ : List Event} (hP : ∀ p, WritesPre (decimal v) p → P (log₀ ++ p))
    (hk : ∀ evs M', Writes (decimal v) evs → PIn L E u bB bL bP m₁ M' →
      Reach (openLTS L E) (fun c => P c.2) W Q (.stmt .null K (puAct u b) stk M', log₀ ++ evs)) :
    ∀ (j : Nat) (M : Mem) (pre : List Char) (evs : List Event), PIn L E u bB bL bP m₁ M → cellVal M bL 4 true 4 = some (j : Int) → j ≤ 20 →
      (∀ i : Nat, i < j → cellValAt M bB i 1 true 1 = some (dg (v / 10 ^ i))) → pre ++ pr v j = decimal v →
      Writes pre evs →
      Reach (openLTS L E) (fun c => P c.2) W Q
        (.stmt (.while (condL lc) (.expr (pcCall pcT l₁ pcP l₂ (argB la) l₃))) K (puAct u b) stk M, log₀ ++ evs) := by
  haveI := hL.pre
  have hT := hL.target
  intro j
  induction j with
  | zero =>
    intro M pre evs hP' hl _ _ hpre hw
    simp only [pr, List.append_nil] at hpre
    subst hpre
    have hPa := hP _ (WritesPre.done hw)
    exact reach_of_rule (fun h => exec_while (pv_condL hL hl lc) (fun h1 => by simp at h1) (fun _ => h)) hPa
      (hk evs M hw hP')
  | succ j ih =>
    intro M pre evs hP' hl hj20 hby hpre hw
    have hne := (hP'.gc he).ne
    have hpre' : (pre ++ [((v / 10 ^ j) % 10).digitChar]) ++ pr v j = decimal v := by simpa [pr] using hpre
    have hPa := hP _ (hpre' ▸ ((WritesPre.done hw).append _).append _)
    refine reach_of_rule (fun h => exec_while (pv_condL hL hl lc) (fun _ => h) (fun h0 => by simp at h0)) hPa ?_
    refine only_exprS.reach hPa ?_
    rw [pcCall_eq pcT l₁ pcP l₂ la l₃ bB bL j (dg (v / 10 ^ j)) bc]
    have hS := bufS_ok hL (b := b) (hP'.gc he) hl (pre := true) (inc := false) (l := la) (loc := la[5]!) (r := (j : Int))
      (off := j) (d := dg (v / 10 ^ j)) (by omega) (by omega)
      (by simp only [Bool.false_eq_true, ↓reduceIte]; rw [intArith_sub_signed ⟨by omega, by omega⟩]; simp)
      (by simp only [incVal, ite_true]; exact convInt_int hT (by omega) (by omega)) (by omega)
    have hD : (ldB la).OK L (puAct u b) M (bufS true false la la[5]! bB bL ((j + 1 : Nat) : Int) j j (dg (v / 10 ^ j)))
        1 true 1 (dg (v / 10 ^ j)) .char .int :=
      ⟨rfl, rfl, rfl, rfl, access_char hT, fun M' hM' => by
        rcases hM' with rfl | rfl
        · exact hby j (by omega)
        · rw [IAS.mS, cellValAt_storeMem_ne hne.1]; exact hby j (by omega)⟩
    refine Exec.reach (exec_call1Inc hS hD notAsm_discard (rb_pc hL) _ M .src) hPa ?_
    rintro _ ⟨fpa, -, rfl⟩
    have hdg : convInt L.target .int (dg (v / 10 ^ j)) = dg (v / 10 ^ j) :=
      convInt_int hT (by unfold dg; omega) (by unfold dg; omega)
    rw [hdg]
    have hM₂ := hP'.storeMem he (c := bL) (by simp) 4
      ((bufS true false la la[5]! bB bL ((j + 1 : Nat) : Int) j j (dg (v / 10 ^ j))).wI L.target)
    obtain ⟨d₀, hd₀⟩ := hL.d₀
    obtain ⟨-, ⟨bkc, hbc, hac, hkc⟩, -⟩ := hM₂.db he
    refine reach_putchar hW hL.contract hL.noret notAsm_discard ⟨bkc, hbc, hac, hkc⟩ rfl (scalar_int hT)
      (signed_int hT) rfl (by rw [hT]; rfl) (hM₂.ext.callOK hd₀ rfl _) hM₂.ok.envClosed hM₂.ok.sharedResolved hPa ?_ ?_
    · intro sp
      rw [List.append_assoc, ← charArg_dg]
      exact hP _ (hpre' ▸ (WritesPre.call hw).append _)
    intro sp h t' knr rv ops hx hr
    rw [← charArg_dg] at hr ⊢
    have hw' := hw.append (Writes.single (sp := sp) hr)
    rw [List.append_assoc]
    have hPb := hP _ (hpre' ▸ (WritesPre.done hw').append _)
    refine only_discardV.reach hPb (reach_of_rule (fun h => exec_nullWhile h) hPb ?_)
    refine ih _ _ _ ⟨hM₂.gf.recordExt _ _ _, hM₂.ok.recordExt _ _ _, ExtInv.recordExt rfl hx⟩ ?_ (by omega) ?_ hpre' hw'
    · show cellVal (VerifiedCC.Logic.storeMem M bL 4 _) bL 4 true 4 = _
      rw [cellVal_storeMem' (hP'.gc he).len]
      show some (wrapInt true 4 (convInt L.target .int (j : Int))) = _
      rw [convInt_int hT (by omega) (by omega), wrap_len (by omega)]
    · intro i hi
      show cellValAt (VerifiedCC.Logic.storeMem M bL 4 _) bB i 1 true 1 = _
      rw [cellValAt_storeMem_ne hne.1]; exact hby i (by omega)
end

theorem freeAll_extCalls : ∀ (m : Mem) (bs : List BlockId), (m.freeAll bs).extCalls = m.extCalls
  | _, [] => rfl
  | m, b :: bs => by
    simp only [Mem.freeAll]
    split
    · rw [freeAll_extCalls]; rfl
    · exact freeAll_extCalls m bs

section
variable {L : Linked} {E : EnvSpec} {u bB bL bP bc bn bp : Nat}

/-- **`print_ulong`'s body makes the calls of `putchar` for `v` in
decimal** (module documentation): from its entry for a call in `m`, with
the traces of those calls in progress allowed (`P`), and every state
waiting in a call of `putchar` allowed (`W`), every execution reaches the
return, the calls made (`Writes (decimal v)`), `m` kept but for the
globals' bytes and its external definitions (`GF`), or ends allowed. -/
theorem pu_spec (hL : DLink L E u bB bL bP bc bn bp) {P : List Event → Prop} {W Q : State × List Event → Prop}
    (hW : ∀ c, PutW c → W c) (v : Nat) (hv : v < 2 ^ 64) (m : Mem) (log : List Event) (stk : List Frame)
    (hok : MemOK m) (hext : ExtInv L E u pcFty m) (hdb : DBlocks u bp bc bn m) (hgc : GCells bB bL bP m)
    (hP : ∀ p, WritesPre (decimal v) p → P (log ++ p))
    (hk : ∀ evs m₂, Writes (decimal v) evs → GF bB bL bP m m₂ → MemOK m₂ → ExtInv L E u pcFty m₂ →
      Reach (openLTS L E) (fun c => P c.2) W Q (.ret .void .stop (puAct u m.next) stk m₂, log ++ evs)) :
    Reach (openLTS L E) (fun c => P c.2) W Q
      (.stmt puBody.body (.endBlock [m.next] .stop) (puAct u m.next) stk (puEntry L u m v), log) := by
  haveI := hL.pre
  have hT := hL.target
  obtain ⟨t, pT, pcT, pcP, l, hbody⟩ := puBody_body
  rw [hbody]
  have hlt : ∀ b ∈ [bB, bL, bP], b < m.next := by
    intro b hb
    obtain ⟨blk, h1, -⟩ := hgc.priv b hb
    exact Nat.lt_of_not_le fun h => by rw [hok.fresh b h] at h1; cases h1
  have hne := hgc.ne
  have hgf₀ : GF bB bL bP m (puEntry L u m v) := gf_puEntry v hlt
  have hok₁ := memOK_puEntry (L := L) (u := u) hok v
  have he : Ent u bB bL bP bc bn bp (puEntry L u m v) :=
    ⟨hgc.gf hgf₀, hdb.gf hgc hok.fresh hgf₀, hok₁.fresh,
      fun b hb => Nat.lt_of_lt_of_le (hlt b hb) (by rw [pu_entry_next]; bomega)⟩
  have hP₁ : PIn L E u bB bL bP (puEntry L u m v) (puEntry L u m v) :=
    ⟨GF.refl _, hok₁, hext.of_ext (pu_entry_extCalls _)⟩
  have hP₀ : P log := by simpa using hP [] ⟨[], decimal v, [], rfl, .nil, .inl rfl⟩
  have hv₁ := pu_cell (L := L) (u := u) (m := m) (v := (v : Int)) (by omega) (by exact_mod_cast hv)
  -- `len = 0;` and `pending = v;`
  have hP₂ := hP₁.storeMem he (c := bL) (by simp) 4 0
  have hP₃ := hP₂.storeMem he (c := bP) (by simp) 8 (v : Int)
  refine Exec.reach (R := fun st => ∃ (J : Nat) (M' : Mem),
      st = .stmt .null (.seq [.while (condL (l.drop 22)) (.expr (pcCall pcT l[26]! pcP l[27]! (argB (l.drop 28)) l[36]!))]
        (.endBlock [] (.endBlock [m.next] .stop))) (puAct u m.next) stk M' ∧
      PIn L E u bB bL bP (puEntry L u m v) M' ∧ cellVal M' bL 4 true 4 = some (J : Int) ∧
      (∀ i : Nat, i < J → cellValAt M' bB i 1 true 1 = some (dg (v / 10 ^ i))) ∧ 0 < J ∧ v / 10 ^ J = 0 ∧
      (J = 1 ∨ v / 10 ^ (J - 1) ≠ 0)) ?_ hP₀ ?_
  · refine exec_block_nil (exec_nullSeq (exec_assignStmt (b := bL) (n := 4) (s := true) (al := 4) (v := 0)
      ⟨⟨.global "len" none, tInt, l[0]!, rfl, rb_len hL, rfl, dv_len hL, access_int hT⟩, he.gc.len, rfl⟩
      (exec_nullSeq (exec_assignStmt (b := bP) (n := 8) (s := false) (al := 8) (v := (v : Int))
      ⟨⟨.global "pending" none, tULong, l[3]!, rfl, rb_pend hL, rfl, dv_pend hL, access_ulong hT⟩, (hP₂.gc he).pend,
        pv_v hL (by rw [cellVal_storeMem_ne (show m.next ≠ bL by have := hlt bL (by simp); bomega)]; exact hv₁) _ _⟩
      (exec_nullSeq (exec_dw hL he hv (fun J M' hP' hl' hby hJ0 hJ hJ' => .done ⟨J, M', rfl, hP', hl', hby, hJ0, hJ, hJ'⟩)
        20 0 _ rfl hP₃ ?_ ?_ (.inl rfl) (fun i hi => absurd hi (Nat.not_lt_zero _))))))))
    · rw [cellVal_storeMem_ne hne.2.2, cellVal_storeMem' he.gc.len]; rfl
    · rw [cellVal_storeMem' (hP₂.gc he).pend]
      simp [wrapInt]; omega
  rintro _ ⟨J, M', rfl, hP', hl', hby, hJ0, hJ, hJ'⟩
  refine reach_of_rule (fun h => exec_nullSeq h) hP₀ ?_
  have hdec := decimal_pr J v hJ0 hJ hJ'
  have hJ20 : J ≤ 20 := by
    rcases hJ' with rfl | h
    · omega
    · have := lt_20_of_div hv h; omega
  rw [← List.append_nil log]
  refine reach_pr hL he hW (log₀ := log) hP ?_ J M' [] [] hP' hl' hJ20 hby (by simp [hdec]) .nil
  intro evs M₂ hw hP₂'
  have hPa := hP _ (WritesPre.done hw)
  refine reach_of_rule (fun h => exec_nullSeqEnd (exec_nullEnd (exec_nullEnd (only_nullStop.exec h)))) hPa ?_
  obtain ⟨blkv, hbv, halv⟩ := pu_entry_block (L := L) (u := u) (m := m) (v : Int)
  have hbv' : M₂.blocks m.next = some blkv := by
    rw [hP₂'.gf.old m.next (by rw [pu_entry_next]; bomega) (by have := hlt bB (by simp); bomega)
      (by have := hlt bL (by simp); bomega) (by have := hlt bP (by simp); bomega), hbv]
  refine hk evs _ hw ((hgf₀.trans hP₂'.gf).freeAll hlt (Nat.le_refl _)) (hP₂'.ok.freeAll_one hbv' halv) ?_
  exact hP₂'.ext.of_ext (freeAll_extCalls _ _)
end

end TrackerTheorems.Digits
