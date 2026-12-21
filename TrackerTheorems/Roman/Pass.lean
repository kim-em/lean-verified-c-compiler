/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Roman.Put

/-!
# `roman`'s states, its letters, and `while (d-- > 0) …`

`PS m bd bl D P nv pl un t` is the state of `roman` within a pass of its
loop: the frame `RFr` with `d` pushed at block `D`, and the values `RV`
(`n` holding `nv`, `place` holding `pl`, `unit` holding `un`, the text
`t` written); `LS` the state between passes, `d` not pushed. Each store
into one of the cells keeps the state, with the value changed
(`PS.storeN`, `PS.storeP`, `PS.storeU`, `PS.storeD`), as does the start
of a pass (`LS.startPass`, `d` pushed) and its end (`PS.endPass`, `d`
dead, C17 6.2.4p2).

`exec_putPS` is the statement `out[len++] = letters[i];` in a state, for
`i` either `place` or `place + k` (`idx_place`, `idx_placeK`: the
index's value, and the facts of it `exec_put` needs): the text gains
`letter idx`. `exec_dLoop` is the loop `while (d-- > 0) out[len++] =
letters[place];` from `d` holding `dn ≥ 0`: by induction on `dn`, the
text gains `dn` copies of `letter place` (C17 6.8.5.1, 6.5.2.4p2: the
test reads `d`'s old value, the decrement stored before the body or
the exit).
-/

namespace TrackerTheorems.Roman

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast

/-- **`roman`'s state within a pass** (module documentation). -/
def PS (m : Mem) (bd bl D : BlockId) (P : Mem) (nv pl un : Int) (t : List Char) : Prop :=
  ∃ mc E F M, RFr m bd 1 mc E F M P ∧ M.next = D ∧ RV m.next bd bl P nv pl un t

/-- **`roman`'s state between passes** (module documentation). -/
def LS (m : Mem) (bd bl : BlockId) (P : Mem) (nv pl un : Int) (t : List Char) : Prop :=
  ∃ mc E F, RFr m bd 0 mc E F P P ∧ RV m.next bd bl P nv pl un t

/-- The letters' codes are below 128. -/
theorem letter_lt {i : Nat} (h : i < 7) : (letter i).toNat < 128 := by
  match i, h with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ => decide

namespace PS
variable {m : Mem} {bd bl D : BlockId} {P : Mem} {nv pl un : Int} {t : List Char}

theorem rv (h : PS m bd bl D P nv pl un t) : RV m.next bd bl P nv pl un t := by
  obtain ⟨_, _, _, _, -, -, hv⟩ := h; exact hv

theorem ok (h : PS m bd bl D P nv pl un t) : MemOK P := by
  obtain ⟨_, _, _, _, hf, -, -⟩ := h; exact hf.ok

theorem Dge (h : PS m bd bl D P nv pl un t) : m.next + 5 ≤ D := by
  obtain ⟨_, _, _, M, hf, rfl, -⟩ := h; exact hf.Mn

/-- **A letter written.** -/
theorem put (h : PS m bd bl D P nv pl un t) (htl : t.length < 16) {c : Char} (hc : c.toNat < 128) :
    PS m bd bl D (setMem (storeMem P (m.next + 2) 4 ((t.length : Int) + 1)) bd t.length
      ((bytesOfInt 1 (c.toNat : Int)).map VerifiedCC.Spike.AByte.int)) nv pl un (t ++ [c]) := by
  obtain ⟨mc, E, F, M, hf, hD, hv⟩ := h
  refine ⟨_, _, _, _, (hf.storeL (c := m.next + 2) (by bomega) (by bomega) 4 _).write _ _, ?_, hv.put htl hc⟩
  rw [setMem_next, storeMem_next, hD]

/-- **A store into `d`.** -/
theorem storeD (h : PS m bd bl D P nv pl un t) (v : Int) : PS m bd bl D (storeMem P D 4 v) nv pl un t := by
  obtain ⟨mc, E, F, M, hf, rfl, hv⟩ := h
  exact ⟨mc, E, F, M, hf.storeD 4 v, rfl, hv.of_blocks fun c hc => storeMem_blocks_ne (by have := hf.Mn; bomega)⟩

/-- **A store into `n`.** -/
theorem storeN (h : PS m bd bl D P nv pl un t) {v : Int} (h0 : -2 ^ 31 ≤ v) (h1 : v < 2 ^ 31) :
    PS m bd bl D (storeMem P m.next 4 v) v pl un t := by
  obtain ⟨mc, E, F, M, hf, hD, hv⟩ := h
  exact ⟨_, _, _, _, hf.storeN 4 v, by rw [storeMem_next, hD], hv.storeN h0 h1⟩

/-- **A store into `place`.** -/
theorem storeP (h : PS m bd bl D P nv pl un t) {v : Int} (h0 : -2 ^ 31 ≤ v) (h1 : v < 2 ^ 31) :
    PS m bd bl D (storeMem P (m.next + 3) 4 v) nv v un t := by
  obtain ⟨mc, E, F, M, hf, hD, hv⟩ := h
  exact ⟨_, _, _, _, hf.storeL (by bomega) (by bomega) 4 v, by rw [storeMem_next, hD], hv.storeP h0 h1⟩

/-- **A store into `unit`.** -/
theorem storeU (h : PS m bd bl D P nv pl un t) {v : Int} (h0 : -2 ^ 31 ≤ v) (h1 : v < 2 ^ 31) :
    PS m bd bl D (storeMem P (m.next + 4) 4 v) nv pl v t := by
  obtain ⟨mc, E, F, M, hf, hD, hv⟩ := h
  exact ⟨_, _, _, _, hf.storeL (by bomega) (by bomega) 4 v, by rw [storeMem_next, hD], hv.storeU h0 h1⟩

/-- **The end of a pass**: `d` dies. -/
theorem endPass (h : PS m bd bl D P nv pl un t) : LS m bd bl (P.freeAll (List.range' D 1)) nv pl un t := by
  obtain ⟨mc, E, F, M, hf, rfl, hv⟩ := h
  refine ⟨mc, E, F, hf.endPass, hv.of_blocks fun c hc => freeAll_blocks_notMem _ _ ?_⟩
  have := hf.Mn
  simp only [List.range'_one, List.mem_singleton]
  bomega
end PS

namespace LS
variable {m : Mem} {bd bl : BlockId} {P : Mem} {nv pl un : Int} {t : List Char}

theorem rv (h : LS m bd bl P nv pl un t) : RV m.next bd bl P nv pl un t := by
  obtain ⟨_, _, _, -, hv⟩ := h; exact hv

theorem ok (h : LS m bd bl P nv pl un t) : MemOK P := by
  obtain ⟨_, _, _, hf, -⟩ := h; exact hf.ok

theorem Pge (h : LS m bd bl P nv pl un t) : m.next + 5 ≤ P.next := by
  obtain ⟨_, _, _, hf, -⟩ := h; exact hf.Mn

/-- **The start of a pass**: `d` pushed. -/
theorem startPass (h : LS m bd bl P nv pl un t) {P₁ : Mem} (hp : Pushed P P₁ 1) (hok : MemOK P₁) :
    PS m bd bl P.next P₁ nv pl un t := by
  obtain ⟨mc, E, F, hf, hv⟩ := h
  exact ⟨mc, E, F, P, hf.startPass hp hok, rfl, hv.of_blocks fun c hc => hp.old c (by have := hf.Mn; bomega)⟩
end LS

/-! ### Letters -/

section
variable {L : Linked} {u : Nat} {b bd bl : BlockId} {A : Act} {P : Mem} {nv un : Int} {t : List Char}
  (hT : L.target = Target.x86_64_linux) (hA : RmA u b A)
include hT hA

/-- The index `place`. -/
theorem idx_place {p : Int} (hv : RV b bd bl P nv p un t) (w : Int) (l₁ l₂ : SrcPos) :
    pureVal ⟨L, A⟩ P (rdL "place" l₁ l₂) = some p ∧
      AllSub (ValsAgree ⟨L, A⟩ (storeMem P (b + 2) 4 w) P) (rdL "place" l₁ l₂) ∧
      AllSub (LA ⟨L, A⟩ P (b + 2)) (rdL "place" l₁ l₂) :=
  ⟨pv_rdL hT hA (by simp [rmNames]) hA.place hv.place _ _,
    allSub_conv (va_rdVar (b := b + 3) (by simp [refBlock, hA.place]) (storeMem_blocks_ne (by bomega)))
      (allSub_var va_var),
    allSub_conv (la_rdVar (b := b + 3) (by simp [refBlock, hA.place]) (by bomega))
      (allSub_var (la_other fun _ _ _ _ _ _ _ h => by cases h))⟩

/-- The index `place + k`. -/
theorem idx_placeK {p : Int} (hv : RV b bd bl P nv p un t) {k : Int} (hk : FitsSigned 32 (p + k)) (w : Int)
    (l : List SrcPos) :
    pureVal ⟨L, A⟩ P (placeK k l) = some (p + k) ∧
      AllSub (ValsAgree ⟨L, A⟩ (storeMem P (b + 2) 4 w) P) (placeK k l) ∧
      AllSub (LA ⟨L, A⟩ P (b + 2)) (placeK k l) := by
  obtain ⟨-, hag, hla⟩ := idx_place hT hA hv w l[0]! l[1]!
  exact ⟨pv_placeK hT hA hv.place hk l,
    allSub_arith (va_arith (hag _ .refl) va_const) hag (allSub_const va_const),
    allSub_arith (la_other fun _ _ _ _ _ _ _ h => by cases h) hla
      (allSub_const (la_other fun _ _ _ _ _ _ _ h => by cases h))⟩
end

section
variable {L : Linked} {E : EnvSpec} {log : List Event} {Q : State → Prop} {u : Nat} {m : Mem} {bd bl D : BlockId}
  {A : Act} {nv pl un : Int} {K : Cont} {stk : List Frame}

/-- **`out[len++] = letters[i];` in a state** (module documentation),
`i`'s value `idx < 7`: the text gains `letter idx`, `d` keeps its value. -/
theorem exec_putPS (hL : RmLink L u bl) (hA : RmA u m.next A) {P : Mem} {t : List Char}
    (h : PS m bd bl D P nv pl un t) (htl : t.length < 16) {i : Ast.Expr} {idx : Nat} (hidx : idx < 7)
    (hi : pureVal ⟨L, A⟩ P i = some (idx : Int))
    (hag : AllSub (ValsAgree ⟨L, A⟩ (storeMem P (m.next + 2) 4 ((t.length : Int) + 1)) P) i)
    (hla : AllSub (LA ⟨L, A⟩ P (m.next + 2)) i) {lo li : List SrcPos} {a : SrcPos}
    (hk : ∀ P', PS m bd bl D P' nv pl un (t ++ [letter idx]) →
      (∀ v, cellVal P D 4 true 4 = some v → cellVal P' D 4 true 4 = some v) →
      Exec L E log Q (.stmt .null K A stk P')) :
    Exec L E log Q (.stmt (putS i lo li a) K A stk P) := by
  have hv := h.rv
  have hD := h.Dge
  refine exec_put hL hA hidx (by have := hv.bdb; bomega) (by have := hv.blb; bomega) hv.len htl hv.out hv.lets
    hv.buf hi hag hla (hk _ (h.put htl (letter_lt hidx)) fun v hc => ?_)
  rw [cellVal_setMem_ne (by have := hv.bdb; bomega), cellVal_storeMem_ne (by bomega)]
  exact hc

/-- **`while (d-- > 0) out[len++] = letters[place];`** (module
documentation), `place` holding `p < 7`, `d` holding `dn`, and room for
`dn` more letters. -/
theorem exec_dLoop (hL : RmLink L u bl) (hA : RmA u m.next A) (hdA : A.locals "d" = some D) {p : Nat} (hp : p < 7)
    {lw lw0 lo li : List SrcPos} {a : SrcPos} :
    ∀ (dn : Nat) (P : Mem) (t : List Char), PS m bd bl D P nv p un t → cellVal P D 4 true 4 = some (dn : Int) →
      t.length + dn ≤ 16 →
      (∀ P', PS m bd bl D P' nv p un (t ++ List.replicate dn (letter p)) → Exec L E log Q (.stmt .null K A stk P')) →
      Exec L E log Q (.stmt (.while (cmpK .gt (dDec lw) 0 lw0) (putS (rdL "place" lw[2]! lw[3]!) lo li a)) K A stk P) := by
  have hT := hL.target
  intro dn
  induction dn with
  | zero =>
    intro P t h hd hl hk
    have hinc : Inc ⟨L, A⟩ P (lvL "d" lw[0]!) false (.signed 32) tInt D 4 true 4 0 (0 - 1) .int :=
      ⟨⟨.local "d", tInt, lw[0]!, rfl, by simp [refBlock, hdA], rfl, hA.declVol (by simp [rmNames]), access_int hT,
        rfl⟩, hd, .int, true, 32, rfl, rfl, by
          rw [convInt_int hT (by omega) (by omega)]; exact intArith_sub_signed ⟨by omega, by omega⟩⟩
    refine exec_whileInc hinc rfl (fun h1 => by simp [cmpRes, incVal, cmpNum] at h1) fun _ => ?_
    simp only [List.replicate_zero, List.append_nil] at hk
    exact hk _ (h.storeD _)
  | succ n ih =>
    intro P t h hd hl hk
    have hinc : Inc ⟨L, A⟩ P (lvL "d" lw[0]!) false (.signed 32) tInt D 4 true 4 ((n + 1 : Nat) : Int)
        ((n + 1 : Nat) - 1) .int :=
      ⟨⟨.local "d", tInt, lw[0]!, rfl, by simp [refBlock, hdA], rfl, hA.declVol (by simp [rmNames]), access_int hT,
        rfl⟩, hd, .int, true, 32, rfl, rfl, by
          rw [convInt_int hT (by omega) (by omega)]; exact intArith_sub_signed ⟨by omega, by omega⟩⟩
    refine exec_whileInc hinc rfl (fun _ => ?_) fun h0 => by simp [cmpRes, incVal, cmpNum] at h0
    have hcv : convInt L.target .int (((n + 1 : Nat) : Int) - 1) = (n : Int) := by
      rw [convInt_int hT (by omega) (by omega)]; omega
    rw [hcv]
    have h₁ := h.storeD (n : Int)
    have hd₁ : cellVal (storeMem P D 4 (n : Int)) D 4 true 4 = some (n : Int) := by
      rw [cellVal_storeMem' (cellAt_of_cellVal hd), RV.wrap4 (by omega) (by omega)]
    obtain ⟨hiv, hag, hla⟩ := idx_place hT hA h₁.rv ((t.length : Int) + 1) lw[2]! lw[3]!
    refine exec_putPS hL hA h₁ (by omega) hp hiv hag hla fun P' h' hd' => exec_nullWhile ?_
    refine ih P' _ h' (hd' _ hd₁) (by simp; omega) fun P'' h'' => hk P'' ?_
    simpa [List.replicate_succ, List.append_assoc] using h''
end

end TrackerTheorems.Roman
