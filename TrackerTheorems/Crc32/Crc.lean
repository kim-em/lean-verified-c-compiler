/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Crc32.Table
import TrackerTheorems.Logic.CastCall

/-!
# `crc32(p, n)` returns the CRC of the `n` bytes at `p`

From its entry for a call `crc32(p, n)`, with `p` the start of a block
whose first `n` bytes are `bs` (`Bytes1`) and `table` filled
(`TblTo … 256`), `crc32`'s body returns `crcBytes bs`, silently, the
caller's memory kept once its frame dies (`cr_body`). The proof is by a
loop invariant (`cr_loop`, by induction on the passes left): after `j`
passes `c` holds `crcFold 0xffffffff (bs.take j)` and `i` holds `j`
(`CrF`); a pass reads `p[i]` (C17 6.5.2.1p2, 6.5.6p8: the byte `j` of the
block, an `unsigned char` promoted to `int`, 6.3.1.1p2, then converted
to `unsigned`, 6.3.1.8p1), reads the table at `(c ^ p[i]) & 0xffu`, and
stores `crcStep` of them (`pv_crcStep`); the loop's test is `i < n` on
`unsigned long`s (6.5.8p6). The call meets the generic callee interface
(`crCallee`).
-/

namespace TrackerTheorems.Crc32

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic TrackerTheorems.Common LeanCFrontend
  LeanCFrontend.Ast

/-! ### The bytes -/

/-- **The block `bp` holds the bytes `bs` from its start**: a live
object of at least `bs.length` bytes whose byte `k` reads, as an
`unsigned char`, as `bs[k]`, each below 256. -/
def Bytes1 (bp : BlockId) (bs : List Nat) (m : Mem) : Prop :=
  (∃ blk, m.blocks bp = some blk ∧ blk.alive = true ∧ blk.isObject = true ∧ bs.length ≤ blk.size) ∧
    ∀ k (hk : k < bs.length), bs[k] < 256 ∧ cellValAt m bp k 1 false 1 = some (bs[k] : Int)

theorem Bytes1.of_blocks {bp : BlockId} {bs : List Nat} {m m' : Mem} (h : Bytes1 bp bs m)
    (he : m'.blocks bp = m.blocks bp) : Bytes1 bp bs m' := by
  obtain ⟨⟨blk, hb, hr⟩, hc⟩ := h
  exact ⟨⟨blk, he.trans hb, hr⟩, fun k hk => by rw [cellValAt_eqB he]; exact hc k hk⟩

theorem crcFold_take {bs : List Nat} {j : Nat} (hj : j < bs.length) (c : Nat) :
    crcFold c (bs.take (j + 1)) = crcStep (crcFold c (bs.take j)) bs[j] := by
  rw [List.take_succ_eq_append_getElem hj, crcFold_snoc]

/-! ### The activation and the entry -/

/-- `crc32`'s activation at entry, its parameters `p` and `n` in the
blocks `b` and `b + 1`. -/
abbrev crcPA (u : Nat) (b : BlockId) : Act := bindFrom (Act.start u crcDecl crcBody) ["p", "n"] b

/-- The activation of `crc32`'s block: `c` and `i` in `b + 2` and `b + 3`. -/
abbrev crcA (u : Nat) (b : BlockId) : Act := bindFrom (crcPA u b) ["c", "i"] (b + 2)

/-- `crc32`'s local `x`. -/
def crcLV (x : String) : LocalVar := ((Act.start 0 crcDecl crcBody).localVar x).get!

/-- The memory at `crc32`'s entry from the caller's `m`, for the call
`crc32(p, n)` with `p` the start of block `bp`. -/
abbrev crcEntry (L : Linked) (u : Nat) (m : Mem) (bp : BlockId) (n : Nat) : Mem :=
  pushArgs (L.declTy u) m crcBody.params.toList [.ptr (.blk bp 0 .whole), .int (n : Int)]

section
variable {L : Linked} {u : Nat} {b : BlockId}

theorem crcA_lv {x : String} (hx : x = "p" ∨ x = "n" ∨ x = "c" ∨ x = "i") :
    (crcA u b).localVar x = some (crcLV x) := by
  rcases hx with rfl | rfl | rfl | rfl <;> rfl

theorem crcPA_lv {x : String} (hx : x = "c" ∨ x = "i") : (crcPA u b).localVar x = some (crcLV x) := by
  rcases hx with rfl | rfl <;> rfl

theorem crcA_p : (crcA u b).locals "p" = some b := by simp [Act.bind, bindFrom]
theorem crcA_n : (crcA u b).locals "n" = some (b + 1) := by simp [Act.bind, bindFrom]
theorem crcA_c : (crcA u b).locals "c" = some (b + 2) := by simp [Act.bind, bindFrom]
theorem crcA_i : (crcA u b).locals "i" = some (b + 3) := by simp [Act.bind, bindFrom]

theorem crcA_declVol {x : String} (hx : x = "p" ∨ x = "n" ∨ x = "c" ∨ x = "i") :
    declVol ⟨L, crcA u b⟩ (.local x) = false := by
  rcases hx with rfl | rfl | rfl | rfl <;> rfl

theorem crcLV_c (hT : L.target = Target.x86_64_linux) : IntVar L.target (crcLV "c") 4 false := by
  rw [hT]; exact IntVar.x86 rfl rfl (by simp [x86Ints])
theorem crcLV_i (hT : L.target = Target.x86_64_linux) : IntVar L.target (crcLV "i") 8 false := by
  rw [hT]; exact IntVar.x86 rfl rfl (by simp [x86Ints])

variable (hT : L.target = Target.x86_64_linux)
include hT

theorem crcArgs_fit (bp : BlockId) {n : Nat} (hn : n < 2 ^ 64) :
    ArgsFit L.target crcBody.params.toList [.ptr (.blk bp 0 .whole), .int (n : Int)] := by
  obtain ⟨p₁, p₂, he, h₁, h₂⟩ := crcBody_params
  rw [he, hT]; exact .ptr h₁ (.int h₂ (fits_unsigned (by simpa using hn)) .nil)

/-- The facts of the entry memory the proof uses. -/
theorem crcEntry_facts (m : Mem) (bp : BlockId) {n : Nat} (hn : n < 2 ^ 64) :
    Pushed m (crcEntry L u m bp n) 2 ∧ (crcEntry L u m bp n).next = m.next + 2 ∧
      ptrCellAt (crcEntry L u m bp n) m.next 0 8 = some (.blk bp 0 .whole) ∧
      cellVal (crcEntry L u m bp n) (m.next + 1) 8 false 8 = some (n : Int) := by
  have hf := crcArgs_fit hT bp hn
  refine ⟨pushArgs_pushed hf m, pushArgs_next hf m, ?_, ?_⟩
  · simpa using (pushArgs_ptr (dt := L.declTy u) hf m 0 (by simp) rfl).1
  · obtain ⟨p₁, p₂, he, h₁, h₂⟩ := crcBody_params
    have hf' : ArgsFit L.target [p₁, p₂] [.ptr (.blk bp 0 .whole), .int (n : Int)] := he ▸ hf
    have h₂' : IntParam L.target p₂ 8 false := hT ▸ h₂
    have := pushArgs_cell (dt := L.declTy u) hf' m 1 (by simp) (x := (n : Int)) rfl (n := 8) (sg := false) h₂'
    simp only [crcEntry, he]
    simpa using this
end

/-! ### Values -/

/-- An integer conversion other than an lvalue's (a promotion, the usual
arithmetic conversions, a cast) of an integer operand. -/
theorem pv_conv {X : Ctx} {M : Mem} {k : ConvKind} {e : Ast.Expr} {ty : QualType} {cat : ValueCat} {l : SrcPos}
    {f₁ f₂ : Bool} {k₂ : IntKind} {x : Int} (hk : k = .intPromotion ∨ k = .usualArith ∨ k = .cast)
    (he : intTy e.ty = true) (hty : ty.ty = .int k₂) (hx : pureVal X M e = some x) :
    pureVal X M (.mk (.conv k e f₁ f₂ []) ty cat l) = some (convInt X.L.target k₂ x) := by
  rcases hk with rfl | rfl | rfl <;>
  · rw [pureVal]
    · simp [intConvKind, he, hty, hx]
    · intro _ _ _ h; cases h
    · intro _ _ _ _ h; cases h
    · intro _ _ _ _ _ h; cases h

section
variable {L : Linked} {u : Nat} {b : BlockId} {M : Mem} (hT : L.target = Target.x86_64_linux)
include hT

theorem pv_crC {v : Nat} (hc : cellVal M (b + 2) 4 false 4 = some (v : Int)) (l₁ l₂ : SrcPos) :
    pureVal ⟨L, crcA u b⟩ M (rdV "c" tU l₁ l₂) = some (v : Int) :=
  pv_rd rfl (crcA_declVol (.inr (.inr (.inl rfl)))) crcA_c (access_tU hT) hc

theorem pv_crI {v : Nat} (hc : cellVal M (b + 3) 8 false 8 = some (v : Int)) (l₁ l₂ : SrcPos) :
    pureVal ⟨L, crcA u b⟩ M (rdV "i" tUL l₁ l₂) = some (v : Int) :=
  pv_rd rfl (crcA_declVol (.inr (.inr (.inr rfl)))) crcA_i (access_tUL hT) hc

theorem pv_crN {v : Nat} (hc : cellVal M (b + 1) 8 false 8 = some (v : Int)) (l₁ l₂ : SrcPos) :
    pureVal ⟨L, crcA u b⟩ M (rdV "n" tUL l₁ l₂) = some (v : Int) :=
  pv_rd rfl (crcA_declVol (.inr (.inl rfl))) crcA_n (access_tUL hT) hc

/-- **`p[i]`**, promoted and converted to `unsigned`: byte `j` of `p`'s
block, for `p` holding its start and `i` holding `j`. -/
theorem pv_byteE {bp : BlockId} {bs : List Nat} (hD : Bytes1 bp bs M) (hp : ptrCellAt M b 0 8 = some (.blk bp 0 .whole))
    {j : Nat} (hi : cellVal M (b + 3) 8 false 8 = some (j : Int)) (hj : j < bs.length) (lb : List SrcPos) :
    pureVal ⟨L, crcA u b⟩ M (byteE lb) = some (bs[j] : Int) := by
  obtain ⟨⟨blk, hb, hal, hobj, hsz⟩, hc⟩ := hD
  obtain ⟨h256, hcj⟩ := hc j hj
  have hpp : ptrVal ⟨L, crcA u b⟩ M (rdV "p" tPcUC lb[0]! lb[1]!) = some (.blk bp 0 .whole) :=
    ptrVal_rdLocal rfl (crcA_declVol (.inl rfl)) crcA_p (access_tPcUC hT) hp
  have hpa := ptrVal_ptrAdd (sz := 1) (pt := tPcUC) (cat := .rvalue) (l := lb[4]!) hpp (pv_crI hT hi lb[2]! lb[3]!) hb
    hal hobj (Nat.zero_le _) (by omega) (by omega)
  have hd : pureVal ⟨L, crcA u b⟩ M (.mk (.conv .lvalue (.mk (.deref (.mk (.ptrAdd (rdV "p" tPcUC lb[0]! lb[1]!)
      (rdV "i" tUL lb[2]! lb[3]!) 1 false) tPcUC .rvalue lb[4]!) true) tcUC .lvalue lb[5]!) false false []) tUC .rvalue
      lb[6]!) = some (bs[j] : Int) := by
    rw [pureVal_derefInt rfl (by simp [volFree, namedObj, ptrObj]) hpa (access_tcUC hT)]
    rw [show ((0 : Nat) + (j : Int) * (1 : Nat)).toNat = j by omega]; exact hcj
  have h1 := pv_conv (k₂ := .int) (ty := tI) (cat := .rvalue) (l := lb[7]!) (f₁ := false) (f₂ := false) (.inl rfl) rfl
    rfl hd
  rw [convInt_int hT (by omega) (by omega)] at h1
  have h2 := pv_conv (k₂ := .uint) (ty := tU) (cat := .rvalue) (l := lb[8]!) (f₁ := false) (f₂ := false)
    (.inr (.inl rfl)) rfl rfl h1
  rw [convInt_uint hT (by omega) (by omega)] at h2
  exact h2

/-- **`table[(c ^ p[i]) & 0xffu] ^ (c >> 8)`** is `crcStep c bs[j]`. -/
theorem pv_crcStep (hu : L.units[u]? = some program) {bt : BlockId} (hres : L.resolve u "table" = some bt)
    (hA : ArrBlk bt 1024 M) (htb : TblTo bt M 256) {bp : BlockId} {bs : List Nat} (hD : Bytes1 bp bs M)
    (hp : ptrCellAt M b 0 8 = some (.blk bp 0 .whole)) {j c : Nat} (hi : cellVal M (b + 3) 8 false 8 = some (j : Int))
    (hj : j < bs.length) (hc : cellVal M (b + 2) 4 false 4 = some (c : Int)) (hc32 : c < 2 ^ 32)
    (lt li lb ls : List SrcPos) :
    pureVal ⟨L, crcA u b⟩ M (crcStepE lt li lb ls) = some (crcStep c bs[j] : Int) := by
  have h256 := (hD.2 j hj).1
  have hb32 : bs[j] < 2 ^ 32 := by omega
  have hx := pv_opU (o := .bitXor) (l := li[2]!) (pv_crC (u := u) hT hc li[0]! li[1]!) (pv_byteE (u := u) hT hD hp hi hj lb) rfl rfl
  rw [intArith_bitXor_u32 hc32 hb32] at hx
  have hxl : c ^^^ bs[j] < 2 ^ 32 := Nat.xor_lt_two_pow hc32 hb32
  have hidx := pv_opU (o := .bitAnd) (l := li[4]!) hx (show pureVal _ M (cU 255 li[3]!) = some ((255 : Nat) : Int) from rfl)
    rfl rfl
  rw [intArith_bitAnd_u32 hxl (by decide)] at hidx
  have hlt : (c ^^^ bs[j]) &&& 255 < 256 := Nat.lt_succ_of_le Nat.and_le_right
  obtain ⟨blk, hbk, hok, hsz⟩ := hA.decay (n' := 1024) (al := 4) (Nat.le_refl _) (by decide)
  have ht := pureVal_globalElem (X := ⟨L, crcA u b⟩) (m := M) (g := staticDef "table") (s := "table") (t := tTbl)
    (el := tU) (len := .fixed 256) (q := {}) (an := none) (pt := tPU) (pt' := tPU) (ty := tU) (cat := .rvalue)
    (l := lt[0]!) (l₁ := lt[1]!) (l₂ := lt[2]!) (l₃ := lt[3]!) (l₄ := lt[4]!) (f₁ := false) (f₂ := false)
    (f₃ := false) (f₄ := false) (rp := []) (rp₂ := []) (sb := true) (sz := 4) hu rfl rfl rfl rfl rfl hres hbk
    (by rw [decayExtent_tbl hT]; exact ⟨hok.1, hok.2.1, Nat.zero_le _, hok.2.2.2⟩) hidx (by omega) (by rw [hsz]; omega) rfl (access_tU hT)
  rw [show (((c ^^^ bs[j]) &&& 255 : Nat) * (4 : Nat) : Int).toNat = 4 * ((c ^^^ bs[j]) &&& 255) by omega,
    htb _ hlt] at ht
  have hs := pv_opU (o := .shr) (l := ls[3]!) (pv_crC (u := u) hT hc ls[0]! ls[1]!)
    (show pureVal _ M (cI 8 ls[2]!) = some ((8 : Nat) : Int) from rfl) rfl rfl
  rw [intArith_shr_u32 c (by decide)] at hs
  have hs32 : c >>> 8 < 2 ^ 32 := by rw [Nat.shiftRight_eq_div_pow]; omega
  have hr := pv_opU (o := .bitXor) (l := ls[4]!) ht hs rfl rfl
  rw [intArith_bitXor_u32 (tableE_lt (by omega)) hs32] at hr
  exact hr
end

/-! ### The loop -/

/-- **The memory of `crc32`'s loop after `j` passes**, from the entry
memory `En`: the blocks of `c` and `i` pushed onto it, the memory
sound, `c` holding `cv` and `i` holding `j`. -/
structure CrF (En : Mem) (b : BlockId) (j cv : Nat) (M : Mem) : Prop where
  pushed : Pushed En M 2
  ok : MemOK M
  cc : cellVal M (b + 2) 4 false 4 = some (cv : Int)
  ci : cellVal M (b + 3) 8 false 8 = some (j : Int)

section
variable {L : Linked} {E : EnvSpec} {log : List Event} {Q : State → Prop} {u : Nat} {I : Ids}

/-- **`crc32`'s loop**, after `j` passes, makes the rest, then the
continuation `hk` goes on with `c` holding the fold over all the bytes. -/
theorem cr_loop (hL : CLink L E u I) {m : Mem} (hok : MemOK m) (hA : ArrBlk I.tbl 1024 m) (htb : TblTo I.tbl m 256)
    {bp : BlockId} {bs : List Nat} (hD : Bytes1 bp bs m) (hn : bs.length < 2 ^ 64) {stk : List Frame} {K : Cont}
    {lc li lt lx lb ls : List SrcPos} {a b : SrcPos}
    (hk : ∀ M, CrF (crcEntry L u m bp bs.length) m.next bs.length (crcFold 0xffffffff bs) M →
      Exec L E log Q (.stmt .null K (crcA u m.next) stk M)) :
    ∀ (n j : Nat), j + n = bs.length → ∀ M,
      CrF (crcEntry L u m bp bs.length) m.next j (crcFold 0xffffffff (bs.take j)) M →
      Exec L E log Q (.stmt (crcFor lc li lt lx lb ls a b) K (crcA u m.next) stk M) := by
  have hT := hL.target
  obtain ⟨hE, hEn, hEp, hEn8⟩ := crcEntry_facts (u := u) hT m bp hn
  have hfr : ∀ {c' blk}, m.blocks c' = some blk → c' < m.next := fun h =>
    Nat.lt_of_not_le fun h' => by rw [hok.fresh _ h'] at h; cases h
  have hbt : I.tbl < m.next := by obtain ⟨blk, hb, -⟩ := hA; exact hfr hb
  have hbp : bp < m.next := by obtain ⟨⟨blk, hb, -⟩, -⟩ := hD; exact hfr hb
  have hold : ∀ {M}, Pushed (crcEntry L u m bp bs.length) M 2 → ∀ c', c' < m.next → M.blocks c' = m.blocks c' :=
    fun hp c' hc' => by rw [hp.old c' (by rw [hEn]; bomega), hE.old c' hc']
  have hcond : ∀ M j, CrF (crcEntry L u m bp bs.length) m.next j (crcFold 0xffffffff (bs.take j)) M →
      pureVal ⟨L, crcA u m.next⟩ M (.mk (.cmp .lt (.unsigned 64) (rdV "i" tUL lc[0]! lc[1]!) (rdV "n" tUL lc[2]! lc[3]!)
        false) tI .rvalue lc[4]!) = some (if (j : Int) < bs.length then 1 else 0) := by
    intro M j hF
    refine pv_ltU (pv_crI hT hF.ci _ _) (pv_crN hT ?_ _ _) rfl rfl
    rw [cellVal_eqB (hF.pushed.old _ (by rw [hEn]; bomega)), hEn8]
  intro n
  induction n with
  | zero =>
    intro j hj M hF
    obtain rfl : j = bs.length := by omega
    rw [List.take_length] at hF
    exact exec_for (hcond M _ (by rwa [List.take_length])) (fun h1 => by simp at h1) (fun _ => hk M hF)
  | succ n ih =>
    intro j hj M hF
    have hjl : j < bs.length := by omega
    refine exec_for (hcond M j hF) (fun _ => ?_) (fun h0 => by simp at h0; omega)
    have hc32 := crcFold_lt (bs.take j) (c := 0xffffffff) (by decide)
    have hp : ptrCellAt M m.next 0 8 = some (.blk bp 0 .whole) := by
      rw [ptrCellAt_eqB (hF.pushed.old _ (by rw [hEn]; bomega)), hEp]
    have hstep := pv_crcStep (u := u) hT hL.unit hL.rTbl (hA.of_blocks (hold hF.pushed _ hbt))
      (htb.of_blocks (hold hF.pushed _ hbt)) (hD.of_blocks (hold hF.pushed _ hbp)) hp hF.ci hjl hF.cc hc32 lt lx lb ls
    rw [← crcFold_take hjl] at hstep
    have hpriv : ∀ {X : Mem}, Pushed (crcEntry L u m bp bs.length) X 2 → ∀ c', m.next + 2 ≤ c' → c' < m.next + 4 →
        ∀ blk, X.blocks c' = some blk → blk.shared = false := by
      intro X hX c' h1 h2 blk hb
      obtain ⟨blk', hb', hs, -⟩ := hX.new c' (by rw [hEn]; exact h1) (by rw [hEn]; bomega)
      rw [hb] at hb'; cases hb'; exact hs
    refine exec_assignStmt ⟨⟨.local "c", tU, a, rfl, crcA_c, rfl, crcA_declVol (.inr (.inr (.inl rfl))),
      access_tU hT⟩, cellAt_of_cellVal hF.cc, hstep⟩ ?_
    generalize hv : ((crcFold 0xffffffff (bs.take (j + 1)) : Nat) : Int) = v at *
    have hci₁ : cellVal (storeMem M (m.next + 2) 4 v) (m.next + 3) 8 false 8 = some (j : Int) := by
      rw [cellVal_storeMem_ne (by bomega)]; exact hF.ci
    have hinc : Inc ⟨L, crcA u m.next⟩ (storeMem M (m.next + 2) 4 v) (lvV "i" tUL li[0]!) true (.unsigned 64) tUL
        (m.next + 3) 8 false 8 (j : Int) ((j : Int) + 1) .ulong :=
      ⟨⟨.local "i", tUL, li[0]!, rfl, crcA_i, rfl, crcA_declVol (.inr (.inr (.inr rfl))), access_tUL hT, rfl⟩, hci₁,
        .ulong, false, 64, rfl, rfl, by
          simp only [↓reduceIte]
          rw [convInt_ulong hT (by omega) (by omega), intArith_add_unsigned, Int.emod_eq_of_lt (by omega) (by omega)]⟩
    refine exec_nullForIncDec hinc ?_
    rw [convInt_ulong hT (by omega) (by omega)]
    have hp₁ := hF.pushed.store (b := m.next + 2) (by rw [hEn]; bomega) 4 v
    have hok₁ := hF.ok.storeMem (hpriv hF.pushed (m.next + 2) (by bomega) (by bomega)) 4 v
    refine ih (j + 1) (by omega) _ ⟨hp₁.store (b := m.next + 3) (by rw [hEn]; bomega) 8 _,
      hok₁.storeMem (hpriv hp₁ (m.next + 3) (by bomega) (by bomega)) 8 _, ?_, ?_⟩
    · rw [cellVal_storeMem_ne (by bomega), cellVal_storeMem' (cellAt_of_cellVal hF.cc), ← hv,
        wrapInt_unsigned (by omega) (by have := crcFold_lt (bs.take (j + 1)) (c := 0xffffffff) (by decide); simp; omega)]
    · rw [cellVal_storeMem' (cellAt_of_cellVal hci₁), wrapInt_unsigned (by omega) (by simp; omega)]; push_cast; rfl

/-- **`crc32(p, n)` reaches its return of `crcBytes bs`** (module
documentation): from its entry for the call with `p` the start of the
block `bp` holding `bs` and `n = bs.length`, with the caller's memory
`m` sound and `table` filled, the body reaches its `return` of
`crcBytes bs` (C17 6.8.6.4p3), silently, and the continuation `hk` is
given that return state, with the memory after its scopes are freed
sound and keeping the caller's (C17 6.2.4p2). -/
theorem cr_body (hL : CLink L E u I) {m : Mem} (hok : MemOK m) (hA : ArrBlk I.tbl 1024 m) (htb : TblTo I.tbl m 256)
    {bp : BlockId} {bs : List Nat} (hD : Bytes1 bp bs m) (hn : bs.length < 2 ^ 64) {stk : List Frame}
    (hk : ∀ (k : Cont) m₂ (a' : Act), a'.fn = crcDecl → Keeps m (m₂.freeAll k.scopes) → MemOK (m₂.freeAll k.scopes) →
      Exec L E log Q (.ret (.int (crcBytes bs : Int)) k a' stk m₂)) :
    Exec L E log Q (.stmt crcBody.body (.endBlock (List.range' m.next 2) .stop) (crcPA u m.next) stk
      (crcEntry L u m bp bs.length)) := by
  have hT := hL.target
  obtain ⟨hE, hEn, -, -⟩ := crcEntry_facts (u := u) hT m bp hn
  have hokE : MemOK (crcEntry L u m bp bs.length) := MemOK.pushArgs (crcArgs_fit hT bp hn) hok
  obtain ⟨l₀, lz, lc, li, lt, lx, lb, ls, a, b, lr, hbody⟩ := crcBody_body
  rw [hbody]
  have hloc : ∀ x ∈ ["c", "i"], ∃ lv n al, (crcPA u m.next).localVar x = some lv ∧
      LocalObj L.target (L.comps (crcPA u m.next).unit) (L.enums (crcPA u m.next).unit) lv n al := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact ⟨_, 4, 4, crcPA_lv (.inl rfl), (crcLV_c hT).obj.local _ _⟩
    · exact ⟨_, 8, 8, crcPA_lv (.inr rfl), (crcLV_i hT).obj.local _ _⟩
  obtain ⟨M₁, hal, hp₁, hc₁, hok₁⟩ := allocLocals_memOK hloc hokE
  rw [hEn] at hal hc₁
  refine exec_block hal ?_
  have hcc₁ : CellAt M₁ (m.next + 2) 4 4 := by
    simpa using hc₁ 0 (by decide) (crcPA_lv (.inl rfl)) ((crcLV_c hT).obj.local _ _)
  have hci₁ : CellAt M₁ (m.next + 3) 8 8 := by
    have := hc₁ 1 (by decide) (crcPA_lv (.inr rfl)) ((crcLV_i hT).obj.local _ _)
    simpa [Nat.add_assoc] using this
  have hpriv : ∀ {X : Mem}, Pushed (crcEntry L u m bp bs.length) X 2 → ∀ c', m.next + 2 ≤ c' → c' < m.next + 4 →
      ∀ blk, X.blocks c' = some blk → blk.shared = false := by
    intro X hX c' h1 h2 blk hb
    obtain ⟨blk', hb', hs, -⟩ := hX.new c' (by rw [hEn]; exact h1) (by rw [hEn]; bomega)
    rw [hb] at hb'; cases hb'; exact hs
  -- `unsigned c = 0xffffffffu;`
  refine exec_nullSeq (exec_initInt crcA_c (crcA_lv (.inr (.inr (.inl rfl)))) (crcLV_c hT) hcc₁
    (show pureVal _ _ (cU 4294967295 l₀) = some 4294967295 from rfl) ?_)
  have hp₂ := hp₁.store (b := m.next + 2) (by rw [hEn]; bomega) 4 4294967295
  have hok₂ := hok₁.storeMem (hpriv hp₁ (m.next + 2) (by bomega) (by bomega)) 4 4294967295
  -- `unsigned long i;`
  refine exec_nullSeq (exec_initNone (n := 8) crcA_i (crcA_lv (.inr (.inr (.inr rfl)))) rfl (by rw [hT]; rfl)
    fun R hR => ?_)
  have hpR := hp₂.resetOf (b := m.next + 3) (by rw [hEn]; bomega) hR
  have hokR := hok₂.resetOf (hpriv hp₂ (m.next + 3) (by bomega) (by bomega)) hR
  have hciR : CellAt R (m.next + 3) 8 8 := resetOf_cellAt hR (cellAt_storeMem_ne (by bomega) hci₁)
  -- `for (i = 0; …)`
  refine exec_nullSeq (exec_block_nil (exec_nullSeq ?_))
  refine exec_assignStmt (v := 0) ⟨⟨.local "i", tUL, lz[2]!, rfl, crcA_i, rfl,
    crcA_declVol (.inr (.inr (.inr rfl))), access_tUL hT⟩, hciR, pv_cAsUL hT (by decide) (by decide) _ _⟩
    (exec_nullSeq ?_)
  have hF₀ : CrF (crcEntry L u m bp bs.length) m.next 0 (crcFold 0xffffffff (bs.take 0))
      (storeMem R (m.next + 3) 8 0) := by
    refine ⟨hpR.store (b := m.next + 3) (by rw [hEn]; bomega) 8 0, hokR.storeMem (hpriv hpR (m.next + 3) (by bomega) (by bomega)) 8 0, ?_, ?_⟩
    · rw [cellVal_storeMem_ne (by bomega), resetOf_cellVal_ne hR (by bomega), cellVal_storeMem' hcc₁,
        wrapInt_unsigned (by decide) (by decide)]
      rfl
    · rw [cellVal_storeMem' hciR, wrapInt_unsigned (by decide) (by decide)]; rfl
  refine cr_loop hL hok hA htb hD hn (fun M hF => ?_) bs.length 0 (by omega) _ hF₀
  -- `return c ^ 0xffffffffu;`
  refine exec_nullSeqEnd (exec_nullEnd0 (exec_nullSeq ?_))
  have hx := pv_opU (o := .bitXor) (l := lr[3]!) (pv_crC (u := u) hT hF.cc lr[0]! lr[1]!)
    (show pureVal _ M (cU 4294967295 lr[2]!) = some ((4294967295 : Nat) : Int) from rfl) rfl rfl
  rw [intArith_bitXor_u32 (crcFold_lt bs (by decide)) (by decide)] at hx
  refine exec_ret hx ?_
  -- The frame dies.
  have hsc : ∀ M' : Mem, M'.freeAll (Cont.seq [] (.endBlock (List.range' (m.next + 2) ["c", "i"].length)
      (.endBlock (List.range' m.next 2) .stop))).scopes =
      (M'.freeAll (List.range' (crcEntry L u m bp bs.length).next 2)).freeAll (List.range' m.next 2) := fun M' => by
    simp only [Cont.scopes, List.append_nil, freeAll_append, hEn, List.length_cons, List.length_nil]
  have hK := Keeps.frame hok.fresh hokE.fresh hE hF.pushed (Keeps.refl hF.ok.fresh)
  obtain ⟨pl, hpl⟩ := hF.ok.minv.consistent
  have hC := Keeps.frame_consistent hokE.fresh hE hF.pushed (Keeps.refl hF.ok.fresh) hpl
  refine hk _ M _ rfl ?_ ?_
  · rw [hsc]; exact hK
  · rw [hsc]; exact hok.keeps hK ⟨_, hC⟩
end

/-! ### The call -/

/-- `crc32`'s block, live, of unit `u`. -/
abbrev CrBlock (u bc : Nat) (m : Mem) : Prop :=
  ∃ blk, m.blocks bc = some blk ∧ blk.alive = true ∧ blk.kind = .function (some u) "crc32"

/-- **What a call `crc32(p, n)` needs of the memory**: `crc32`'s block
live, `table` a writable array holding the table, and `p`'s block `bp`
holding the bytes `bs`. -/
def CrInv (u : Nat) (I : Ids) (bp : BlockId) (bs : List Nat) (m : Mem) : Prop :=
  CrBlock u I.cr m ∧ ArrBlk I.tbl 1024 m ∧ TblTo I.tbl m 256 ∧ Bytes1 bp bs m

section
variable {L : Linked} {E : EnvSpec} {u : Nat} {I : Ids} {log : List Event} {a : Act} {m : Mem}

/-- **`crc32`'s parameters bound**: a pointer cell and an `unsigned long`
cell, at the next two blocks. -/
theorem bindParams_cr (hT : L.target = Target.x86_64_linux) {bp : BlockId} {n : Nat} (hn : n < 2 ^ 64)
    {pl : BlockId → Nat} {X : Nat} (hs : CallSlot m pl X) :
    BindParams L (Act.start u crcDecl crcBody) m crcBody.params.toList [.ptr (.blk bp 0 .whole), .int (n : Int)]
      (crcPA u m.next) (crcEntry L u m bp n) (List.range' m.next 2) := by
  have := bindParams_args (crcArgs_fit hT bp hn) (a := Act.start u crcDecl crcBody) hs
  rwa [crcBody_names] at this

theorem bindParams_cr_inv (hT : L.target = Target.x86_64_linux) {bp : BlockId} {n : Nat} (hn : n < 2 ^ 64)
    {a' : Act} {m' : Mem} {bs' : List BlockId}
    (h : BindParams L (Act.start u crcDecl crcBody) m crcBody.params.toList [.ptr (.blk bp 0 .whole), .int (n : Int)] a' m' bs') :
    bs' = List.range' m.next 2 ∧ a' = crcPA u m.next ∧ m' = crcEntry L u m bp n := by
  have := bindParams_args_inv (crcArgs_fit hT bp hn) h
  rwa [crcBody_names] at this

/-- **A call `crc32(p, n)` returns `crcBytes bs`**, as the generic callee
interface says (`CalleeSpec`): the call is made from an activation of
unit `u`, with argument expressions of types `const unsigned char *`
and `unsigned long` whose values are the start of the block `bp` and
`bs.length`, from a memory with `CrInv`. -/
theorem crCallee (hL : CLink L E u I) (log : List Event) (ha : a.unit = u) {bp : BlockId} {bs : List Nat}
    (hn : bs.length < 2 ^ 64) {es : Array Ast.Expr} (hty : es.toList.map (·.ty.ty) = [tPcUC.ty, .int .ulong]) :
    CalleeSpec L E log a (CrInv u I bp bs) I.cr es crcFty [.ptr (.blk bp 0 .whole), .int (bs.length : Int)]
      (.int (crcBytes bs : Int)) where
  internal hok hI hb := by
    obtain ⟨⟨blk', hb', -, hkd⟩, -⟩ := hI
    rw [hb] at hb'; cases hb'
    exact ⟨u, "crc32", crcDecl, crcBody, hkd, hL.defnCr, crcDecl_variadic, crcBody_hasVolParam, rfl⟩
  step hok hI hp hargs := by
    obtain ⟨fps, hv, hfps⟩ := hargs.valsOf
    obtain ⟨pl, X, hs, -⟩ := CallSlot.of_memOK hok
    obtain ⟨⟨blk, hblk, hal, hkd⟩, -, -, ⟨blkD, hbD, halD, -⟩, -⟩ := hI
    obtain ⟨e'', hp'⟩ := VerifiedCC.Logic.Plug.any hp (.hole ([] :: fps).flatten)
    have hc₁ : L.CompatTy a.unit u tPcUC.ty tPcUC.ty := by rw [ha]; exact hL.argP
    have hc₂ : L.CompatTy a.unit u (.int .ulong) (.int .ulong) := by rw [ha]; exact hL.argUL
    refine ⟨_, .internal hp' (show valsOf _ = some (Val.ptr (.blk I.cr 0 .whole) :: [Val.ptr (.blk bp 0 .whole), .int (bs.length : Int)],
      [] :: fps) by simp [valsOf, hv]) (noConflict_reads ?_) rfl hblk hal hkd hL.defnCr crcDecl_variadic
      (by rw [ha, crcDecl_type]; exact hL.compatCr) ?_ ?_ crcBody_hasVolParam rfl (bindParams_cr hL.target hn hs)⟩
    · intro f hf
      simp only [List.mem_cons] at hf
      rcases hf with rfl | hf
      · exact reads_nil
      · exact hfps f hf
    · rw [hty, crcBody_incoming]
      exact .cons (.inl hc₁) (.cons (.inl hc₂) .nil)
    · intro w hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl
      · simpa [Passable, Val.Indet, Mem.norm, LivePtr, Mem.isAlive, hbD] using halD
      · simp [Passable, Val.Indet]
  ret hok hI hb hkd hdef hbind hex hk := by
    obtain ⟨⟨blk', hb', -, hkd'⟩, hA, htb, hD⟩ := hI
    rw [hb] at hb'; cases hb'
    rw [hkd'] at hkd; cases hkd
    rw [hL.defnCr] at hdef; cases hdef
    obtain ⟨rfl, rfl, rfl⟩ := bindParams_cr_inv hL.target hn hbind
    refine cr_body hL hok hA htb hD hn fun k m₂ a' hfn hk₂ hok₂ => ?_
    have hnr : ¬ L.NoreturnFn a'.fn := by rw [hfn]; exact crcDecl_noreturn L
    exact exec_retInternal (by rw [hfn]; rfl) (by simp [Passable, Val.Indet]) hnr hex fun fp e' hpr => hk _ fp e' hk₂ hok₂ hpr
end

end TrackerTheorems.Crc32
