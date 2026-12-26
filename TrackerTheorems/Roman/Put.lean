/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Roman.Frame
import VerifiedCCLogic.IncAsg
import TrackerTheorems.Logic.Bits

/-!
# `out[len++] = letters[i];`

The statement each of `roman`'s letters is written by (`exec_put`):
`*(out + len++) = *(letters + i)` (C17 6.5.2.1p2), `i` being `place`,
`place + 1` or `place + 2`. Its left operand designates byte `len` of
the caller's `buf` (`out` points at its start, 6.5.6p8), its right
operand is the letter `letter idx` read from `letters` (`letters_read`;
the codes of `"IVXLCDM"` in the target's execution character set,
`lrBytes`), and the increment stores `len + 1` into `len`. The operands
are unsequenced (6.5.16p3, 6.5p1); `exec_asgInc` covers every order,
given the premises `IAS.OK`: among them that neither operand reads
`len` (`LoadsAvoid`) and that their subexpressions have the same values
before and after the increment's store (`ValsAgree`), proved node by
node (`VerifiedCCLogic/SubVals.lean`) for `out` and `letters[…]`, given
those facts of `i`.
-/

namespace TrackerTheorems.Roman

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast

/-! ### `letters` -/

/-- **The letters**: byte `idx < 7` of `letters`' block, read as a
`char`, is the code of `letter idx`. -/
theorem letters_read {bl : BlockId} {M : Mem} (h : LetBlock bl M) {idx : Nat} (hi : idx < 7) :
    cellValAt M bl idx 1 true 1 = some ((letter idx).toNat : Int) := by
  obtain ⟨blk, hb, ha, hk, hs, -, hv, hg, -⟩ := h
  have hc : blk.contents idx = lrBytes[idx]! := by
    have := congrArg (fun l => l[idx]!) hg
    simpa [Mem.getBytes, show idx < 8 by omega] using this
  have hobj : blk.isObject = true := by simp [Block.isObject, hk]
  match idx, hi, hc with
  | 0, _, hc => rw [cellValAt_oneByte hb ha hobj (by omega) hv hc]; rfl
  | 1, _, hc => rw [cellValAt_oneByte hb ha hobj (by omega) hv hc]; rfl
  | 2, _, hc => rw [cellValAt_oneByte hb ha hobj (by omega) hv hc]; rfl
  | 3, _, hc => rw [cellValAt_oneByte hb ha hobj (by omega) hv hc]; rfl
  | 4, _, hc => rw [cellValAt_oneByte hb ha hobj (by omega) hv hc]; rfl
  | 5, _, hc => rw [cellValAt_oneByte hb ha hobj (by omega) hv hc]; rfl
  | 6, _, hc => rw [cellValAt_oneByte hb ha hobj (by omega) hv hc]; rfl

/-- `letters`' block passes the decay's check (C17 6.3.2.1p3). -/
theorem LetBlock.decay {L : Linked} {A : Act} {bl : BlockId} {M : Mem} (hT : L.target = Target.x86_64_linux)
    (h : LetBlock bl M) (l : SrcPos) : ∃ blk, M.blocks bl = some blk ∧
      DecayOK blk (decayExtent L A M (.mk (.var (.global "letters" none)) tLetters .lvalue l)).1
        (decayExtent L A M (.mk (.var (.global "letters" none)) tLetters .lvalue l)).2 ∧ blk.size = 8 := by
  obtain ⟨blk, hb, ha, hk, hs, hal, -, -⟩ := h
  have he : decayExtent L A M (.mk (.var (.global "letters" none)) tLetters .lvalue l) = (0, 1) := by
    rw [decayExtent_arrayVar rfl]
    have : tLetters.ty = .array tCC (.fixed 8) := rfl
    rw [this, arrayExtent_int (sz := 1) (al := 1) (by rw [hT]; rfl) (by rw [hT]; rfl)]
    rfl
  rw [he]
  exact ⟨blk, hb, ⟨ha, by simp [Block.isObject, hk], by omega, .inl (Nat.one_dvd _)⟩, hs⟩

/-! ### The statement -/

section
variable {L : Linked} {E : EnvSpec} {log : List Event} {Q : State → Prop} {u bl : Nat} {b bd : BlockId} {A : Act}
  {P : Mem}

theorem ptrVal_out (hT : L.target = Target.x86_64_linux) (hA : RmA u b A)
    (hout : ptrCellAt P (b + 1) 0 8 = some (.blk bd 0 .whole)) (l₀ l₁ : SrcPos) :
    ptrVal ⟨L, A⟩ P (.mk (.conv .lvalue (.mk (.var (.local "out")) tPC .lvalue l₀) false false []) tPC .rvalue l₁) =
      some (.blk bd 0 .whole) := by
  simp only [ptrVal, readPtr]
  simp [ptrTy, hA.declVol (L := L) (x := "out") (by simp [rmNames]), refBlock, hA.out, access_pc hT, hout, QualType.ty,
    QualType.quals]

/-- The pointer `letters + idx`. -/
theorem ptrVal_letAdd (hL : RmLink L u bl) (hA : RmA u b A) (hlet : LetBlock bl P) {i : Ast.Expr} {idx : Nat}
    (hidx : idx < 7) (hi : pureVal ⟨L, A⟩ P i = some (idx : Int)) (l : List SrcPos) :
    ptrVal ⟨L, A⟩ P (.mk (.ptrAdd (.mk (.conv .arrayDecay (.mk (.var (.global "letters" none)) tLetters
      .lvalue l[0]!) false false []) tPCC .rvalue l[1]!) i 1 false) tPCC .rvalue l[2]!) = some (.blk bl idx .whole) ∧
    ptrVal ⟨L, A⟩ P (.mk (.conv .arrayDecay (.mk (.var (.global "letters" none)) tLetters .lvalue l[0]!) false false [])
      tPCC .rvalue l[1]!) = some (.blk bl 0 .whole) := by
  obtain ⟨blk, hb, hok, hs⟩ := hlet.decay (A := A) hL.target l[0]!
  have hres : refBlock ⟨L, A⟩ (.global "letters" none) = some bl := by
    simp only [refBlock]; rw [hA.unit]; exact hL.resolveL
  have hd := ptrVal_decay (X := ⟨L, A⟩) (m := P) (f₁ := false) (f₂ := false) (rp := []) (pt := tPCC) (cat := .rvalue)
    (l' := l[1]!) rfl hres hb hok
  have hp := ptrVal_ptrAdd (sz := 1) (pt := tPCC) (cat := .rvalue) (l := l[2]!) hd hi hb hok.1 hok.2.1
    (Nat.zero_le _) (by omega) (by rw [hs]; omega)
  refine ⟨?_, hd⟩
  rw [hp]; simp

/-- **`out[len++] = letters[i];`** (module documentation): `len` holding
the length of `t`, below 16, `out` the start of `buf`, `i`'s value
`idx < 7`, and `i` neither reading `len` nor changing value when `len`
is stored; the statement stores `len + 1` into `len`, and the code of
`letter idx` into byte `len` of `buf`. -/
theorem exec_put (hL : RmLink L u bl) (hA : RmA u b A) {i : Ast.Expr} {idx : Nat} (hidx : idx < 7)
    (hne₁ : bd ≠ b + 2) (hne₂ : bl ≠ b + 2) {t : List Char} (hlen : cellVal P (b + 2) 4 true 4 = some (t.length : Int))
    (htl : t.length < 16) (hout : ptrCellAt P (b + 1) 0 8 = some (.blk bd 0 .whole)) (hlet : LetBlock bl P)
    (hbuf : BufBlk bd P) (hi : pureVal ⟨L, A⟩ P i = some (idx : Int))
    (hag : AllSub (ValsAgree ⟨L, A⟩ (storeMem P (b + 2) 4 ((t.length : Int) + 1)) P) i)
    (hla : AllSub (LA ⟨L, A⟩ P (b + 2)) i) {lo li : List SrcPos} {a : SrcPos} {K : Cont} {stk : List Frame}
    (hk : Exec L E log Q (.stmt .null K A stk (setMem (storeMem P (b + 2) 4 ((t.length : Int) + 1)) bd t.length
      ((bytesOfInt 1 ((letter idx).toNat : Int)).map VerifiedCC.C.AByte.int)))) :
    Exec L E log Q (.stmt (putS i lo li a) K A stk P) := by
  have hT := hL.target
  obtain ⟨hpa, hpd⟩ := ptrVal_letAdd hL hA hlet hidx hi li
  have hres : refBlock ⟨L, A⟩ (.global "letters" none) = some bl := by
    simp only [refBlock]; rw [hA.unit]; exact hL.resolveL
  have hlb : (storeMem P (b + 2) 4 ((t.length : Int) + 1)).blocks bl = P.blocks bl := storeMem_blocks_ne hne₂
  have hob : (storeMem P (b + 2) 4 ((t.length : Int) + 1)).blocks (b + 1) = P.blocks (b + 1) :=
    storeMem_blocks_ne (by bomega)
  have hvol : volFree ⟨L, A⟩ (.mk (.deref (.mk (.ptrAdd (.mk (.conv .arrayDecay (.mk (.var (.global "letters" none))
      tLetters .lvalue li[0]!) false false []) tPCC .rvalue li[1]!) i 1 false) tPCC .rvalue li[2]!) true) tCC .lvalue
      li[3]!) = true := by
    simp only [volFree, namedObj, ptrObj, pendAcc, hA.unit, hL.unit]
    generalize natIdx (constOff L.target false i) = o
    cases o <;> rfl
  have hrv : pureVal ⟨L, A⟩ P (letE i li) = some ((letter idx).toNat : Int) := by
    have := pureVal_derefInt (X := ⟨L, A⟩) (m := P) (p := .mk (.ptrAdd (.mk (.conv .arrayDecay
      (.mk (.var (.global "letters" none)) tLetters .lvalue li[0]!) false false []) tPCC .rvalue li[1]!) i 1 false) tPCC
      .rvalue li[2]!) (sb := true) (l := li[3]!) (f₁ := false) (f₂ := false) (rp := []) (ty := tChar) (cat := .rvalue)
      (l' := li[4]!) rfl hvol hpa (access_cchar hT)
    rw [this, letters_read hlet hidx]
  have hcv : convInt L.target .int ((t.length : Int) + 1) = (t.length : Int) + 1 :=
    convInt_int hT (by omega) (by omega)
  have hS : IAS.OK L A P
      { O := .mk (.conv .lvalue (.mk (.var (.local "out")) tPC .lvalue lo[0]!) false false []) tPC .rvalue lo[1]!
        R := letE i li, lv := lvL "len" lo[2]!, pre := false, inc := true, k := .signed 32, ct := tInt, fe := false,
        tyI := tInt, catI := .rvalue, locI := lo[3]!, sz := 1, sub := false, tP := tPC, catP := .rvalue,
        locP := lo[4]!, sb := true, tL := tChar, lL := lo[5]!, ty := tChar, cat := .rvalue, loc := a, bx := b + 2,
        n := 4, s := true, al := 4, x := t.length, r := (t.length : Int) + 1, kl := .int, bo := bd, o0 := 0,
        off := t.length, c := .int 1 true, alA := 1, w := .int ((letter idx).toNat : Int),
        bs := (bytesOfInt 1 ((letter idx).toNat : Int)).map VerifiedCC.C.AByte.int } := {
    inc := by
      dsimp only
      exact ⟨⟨.local "len", tInt, lo[2]!, rfl, by simp [refBlock, hA.len], rfl, hA.declVol (by simp [rmNames]),
      access_int hT, rfl⟩, hlen, .int, true, 32, rfl, rfl, by
        rw [convInt_int hT (by omega) (by omega)]; exact intArith_add_signed ⟨by omega, by omega⟩⟩
    ptr := ptrVal_out hT hA hout _ _
    add := by
      dsimp only
      obtain ⟨blk, hb, ha, hk', hs, -⟩ := hbuf
      simp [addPtr, incVal, hb, ha, Block.isObject, hk']
      omega
    ne := hne₁
    vol := by simp [volFree, namedObj, ptrObj, pendAcc]
    acc := access_char hT
    slot := hbuf.slot htl
    enc := encode_int _ _ _
    val := .inl ⟨1, true, _, rfl, rfl, rfl, hrv⟩
    agO := by
      show AllSub (ValsAgree ⟨L, A⟩ (storeMem P (b + 2) 4 (convInt L.target .int ((t.length : Int) + 1))) P) _
      rw [hcv]
      exact allSub_conv (va_rdVar (b := b + 1) (by simp [refBlock, hA.out]) hob) (allSub_var va_var)
    agR := by
      show AllSub (ValsAgree ⟨L, A⟩ (storeMem P (b + 2) 4 (convInt L.target .int ((t.length : Int) + 1))) P) _
      rw [hcv]
      have hdA : ValsAgree ⟨L, A⟩ (storeMem P (b + 2) 4 ((t.length : Int) + 1)) P (.mk (.conv .arrayDecay
          (.mk (.var (.global "letters" none)) tLetters .lvalue li[0]!) false false []) tPCC .rvalue li[1]!) :=
        va_decay rfl hres hlb
      have hpA := va_ptrAdd (sz := 1) (sub := false) (t := tPCC) (c := .rvalue) (l := li[2]!) hdA (hag _ .refl) hpd hlb
      exact allSub_conv (va_loadDeref hpA hpa hlb)
        (allSub_deref (va_deref hpA) (allSub_ptrAdd hpA (allSub_conv hdA (allSub_var va_var)) hag))
    avO := loadsAvoid_of (allSub_conv (la_rdVar (b := b + 1) (by simp [refBlock, hA.out]) (show b + 1 ≠ b + 2 by bomega))
      (allSub_var (la_other fun _ _ _ _ _ _ _ h => by cases h)))
    avR := loadsAvoid_of (allSub_conv (la_loadDeref hpa hne₂)
      (allSub_deref (la_other fun _ _ _ _ _ _ _ h => by cases h)
        (allSub_ptrAdd (la_other fun _ _ _ _ _ _ _ h => by cases h)
          (allSub_conv (la_other fun _ _ _ _ _ _ _ h => by cases h) (allSub_var (la_other fun _ _ _ _ _ _ _ h => by cases h)))
          hla))) }
  refine exec_asgIncStmt hS ?_
  simp only [IAS.mS, IAS.wI]
  rw [convInt_int hT (by omega) (by omega)]
  exact hk
end

/-! ### The values of `roman`'s cells -/

/-- **The values of `roman`'s cells** in `P`, its frame at `b`: `n`
holding `nv`, `out` the start of `buf` (block `bd`), `len` the length
of the text `t` written so far, `place` holding `pl`, `unit` holding
`un`; `letters`' block `bl` and `buf` as `roman` needs them, the text in
`buf`'s first bytes, and both blocks the caller's, below the frame. -/
structure RV (b bd bl : BlockId) (P : Mem) (nv pl un : Int) (t : List Char) : Prop where
  n : cellVal P b 4 true 4 = some nv
  out : ptrCellAt P (b + 1) 0 8 = some (.blk bd 0 .whole)
  len : cellVal P (b + 2) 4 true 4 = some (t.length : Int)
  place : cellVal P (b + 3) 4 true 4 = some pl
  unit : cellVal P (b + 4) 4 true 4 = some un
  lets : LetBlock bl P
  buf : BufBlk bd P
  has : BufHas bd P t
  bdb : bd < b
  blb : bl < b

namespace RV
variable {b bd bl : BlockId} {P P' : Mem} {nv pl un : Int} {t : List Char}

/-- The values stay in a memory with the same blocks below `b + 5`:
a block pushed after them, a store into one, a block freed. -/
theorem of_blocks (h : RV b bd bl P nv pl un t) (e : ∀ c, c < b + 5 → P'.blocks c = P.blocks c) :
    RV b bd bl P' nv pl un t where
  n := by rw [cellVal_eqB (e _ (by bomega))]; exact h.n
  out := by rw [ptrCellAt_eqB (e _ (by bomega))]; exact h.out
  len := by rw [cellVal_eqB (e _ (by bomega))]; exact h.len
  place := by rw [cellVal_eqB (e _ (by bomega))]; exact h.place
  unit := by rw [cellVal_eqB (e _ (by bomega))]; exact h.unit
  lets := h.lets.of_blocks (e _ (by have := h.blb; bomega))
  buf := h.buf.of_blocks (e _ (by have := h.bdb; bomega))
  has := fun i hi => by rw [cellValAt_eqB (e _ (by have := h.bdb; bomega))]; exact h.has i hi
  bdb := h.bdb
  blb := h.blb

/-- `letters` is not `buf`: the one's block is of a declared type with a
`const` bit, the other's of one with none. -/
theorem blbd (h : RV b bd bl P nv pl un t) : bl ≠ bd := by
  rintro rfl
  obtain ⟨blk, hb, -, -, -, -, -, -, hc⟩ := h.lets
  obtain ⟨blk', hb', -, -, -, -, -, hc'⟩ := h.buf
  rw [hb] at hb'; cases hb'; rw [hc] at hc'; cases hc'

theorem wrap4 {v : Int} (h0 : -2 ^ 31 ≤ v) (h1 : v < 2 ^ 31) : wrapInt true 4 v = v :=
  wrapInt_signed (by simpa using h0) (by simpa using h1) (by decide)

/-- **A store into `n`.** -/
theorem storeN (h : RV b bd bl P nv pl un t) {v : Int} (h0 : -2 ^ 31 ≤ v) (h1 : v < 2 ^ 31) :
    RV b bd bl (storeMem P b 4 v) v pl un t where
  n := by rw [cellVal_storeMem' (cellAt_of_cellVal h.n), wrap4 h0 h1]
  out := by rw [ptrCellAt_storeMem_ne (by bomega)]; exact h.out
  len := by rw [cellVal_storeMem_ne (by bomega)]; exact h.len
  place := by rw [cellVal_storeMem_ne (by bomega)]; exact h.place
  unit := by rw [cellVal_storeMem_ne (by bomega)]; exact h.unit
  lets := h.lets.of_blocks (storeMem_blocks_ne (by have := h.blb; bomega))
  buf := h.buf.of_blocks (storeMem_blocks_ne (by have := h.bdb; bomega))
  has := fun i hi => by rw [cellValAt_storeMem_ne (by have := h.bdb; bomega)]; exact h.has i hi
  bdb := h.bdb
  blb := h.blb

/-- **A store into `place`.** -/
theorem storeP (h : RV b bd bl P nv pl un t) {v : Int} (h0 : -2 ^ 31 ≤ v) (h1 : v < 2 ^ 31) :
    RV b bd bl (storeMem P (b + 3) 4 v) nv v un t where
  n := by rw [cellVal_storeMem_ne (by bomega)]; exact h.n
  out := by rw [ptrCellAt_storeMem_ne (by bomega)]; exact h.out
  len := by rw [cellVal_storeMem_ne (by bomega)]; exact h.len
  place := by rw [cellVal_storeMem' (cellAt_of_cellVal h.place), wrap4 h0 h1]
  unit := by rw [cellVal_storeMem_ne (by bomega)]; exact h.unit
  lets := h.lets.of_blocks (storeMem_blocks_ne (by have := h.blb; bomega))
  buf := h.buf.of_blocks (storeMem_blocks_ne (by have := h.bdb; bomega))
  has := fun i hi => by rw [cellValAt_storeMem_ne (by have := h.bdb; bomega)]; exact h.has i hi
  bdb := h.bdb
  blb := h.blb

/-- **A store into `unit`.** -/
theorem storeU (h : RV b bd bl P nv pl un t) {v : Int} (h0 : -2 ^ 31 ≤ v) (h1 : v < 2 ^ 31) :
    RV b bd bl (storeMem P (b + 4) 4 v) nv pl v t where
  n := by rw [cellVal_storeMem_ne (by bomega)]; exact h.n
  out := by rw [ptrCellAt_storeMem_ne (by bomega)]; exact h.out
  len := by rw [cellVal_storeMem_ne (by bomega)]; exact h.len
  place := by rw [cellVal_storeMem_ne (by bomega)]; exact h.place
  unit := by rw [cellVal_storeMem' (cellAt_of_cellVal h.unit), wrap4 h0 h1]
  lets := h.lets.of_blocks (storeMem_blocks_ne (by have := h.blb; bomega))
  buf := h.buf.of_blocks (storeMem_blocks_ne (by have := h.bdb; bomega))
  has := fun i hi => by rw [cellValAt_storeMem_ne (by have := h.bdb; bomega)]; exact h.has i hi
  bdb := h.bdb
  blb := h.blb

/-- **A letter written** (`exec_put`'s memory): `len` one more, the
letter's code at byte `len` of `buf`. -/
theorem put (h : RV b bd bl P nv pl un t) (htl : t.length < 16) {c : Char} (hc : c.toNat < 128) :
    RV b bd bl (setMem (storeMem P (b + 2) 4 ((t.length : Int) + 1)) bd t.length
      ((bytesOfInt 1 (c.toNat : Int)).map VerifiedCC.C.AByte.int)) nv pl un (t ++ [c]) where
  n := by rw [cellVal_setMem_ne (by have := h.bdb; bomega), cellVal_storeMem_ne (by bomega)]; exact h.n
  out := by rw [ptrCellAt_setMem_ne (by have := h.bdb; bomega), ptrCellAt_storeMem_ne (by bomega)]; exact h.out
  len := by
    rw [cellVal_setMem_ne (by have := h.bdb; bomega), cellVal_storeMem' (cellAt_of_cellVal h.len),
      wrap4 (by omega) (by omega)]
    simp
  place := by rw [cellVal_setMem_ne (by have := h.bdb; bomega), cellVal_storeMem_ne (by bomega)]; exact h.place
  unit := by rw [cellVal_setMem_ne (by have := h.bdb; bomega), cellVal_storeMem_ne (by bomega)]; exact h.unit
  lets := h.lets.of_blocks (by
    rw [setMem_blocks_ne h.blbd, storeMem_blocks_ne (by have := h.blb; bomega)])
  buf := (h.buf.of_blocks (storeMem_blocks_ne (by have := h.bdb; bomega))).wrIn (.set .refl (AmbJoin.noFrag (by rintro _ hx _ _ rfl; simp at hx)))
  has := by
    intro i hi
    have hbs : ((bytesOfInt 1 (c.toNat : Int)).map VerifiedCC.C.AByte.int).length = 1 := by simp [bytesOfInt]
    rcases Nat.lt_or_ge i t.length with hi' | hi'
    · rw [cellValAt_setMem_disjoint (by rw [hbs]; omega), cellValAt_storeMem_ne (by have := h.bdb; bomega),
        h.has i hi']
      simp [List.getElem_append_left hi']
    · obtain rfl : i = t.length := by simp at hi; omega
      rw [cellValAt_setMem_self ((h.buf.of_blocks (storeMem_blocks_ne (by have := h.bdb; bomega))).slot htl).readAt]
      simp only [List.getElem_append_right (Nat.le_refl _), Nat.sub_self, List.getElem_cons_zero]
      congr 1
      exact wrapInt_signed (n := 1) (by simp) (by simp; omega) (by decide)
  bdb := h.bdb
  blb := h.blb
end RV

end TrackerTheorems.Roman
