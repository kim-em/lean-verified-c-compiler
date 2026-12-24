/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Bytes.FnCall
import TrackerTheorems.Bytes.Print
import TrackerTheorems.Logic.CallCond

/-!
# The memory of `main`'s body

`main`'s locals `acc` (`unsigned`) and `k` (`unsigned long`), in the
blocks `b` and `b + 1` of the activation `mA u b`; the values of its pure
expressions (`pv_*`); and `MInv`, what `main` keeps of the memory from
its declarations on: it is sound, the blocks of `print_hex`, `putchar`,
`hex` and `fnv1a` are live, and `acc` and `k` hold `acc` and `k`. Calls
keep `MInv`, and so do the stores to the locals.
-/

namespace TrackerTheorems.Bytes

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast

/-! ### The locals and the activation -/

/-- `main`'s local `x`. -/
def mLV (x : String) : LocalVar := ((Act.start 0 mainDecl mainBody).localVar x).get!

/-- `main`'s activation, `acc` in `b` and `k` in `b + 1`. -/
abbrev mA (u : Nat) (b : BlockId) : Act := bindFrom (Act.start u mainDecl mainBody) ["acc", "k"] b

/-- Its context. -/
abbrev mX (L : Linked) (u : Nat) (b : BlockId) : Ctx := ⟨L, mA u b⟩

section
variable {L : Linked} {u : Nat} {b : BlockId}

theorem mA_acc : (mA u b).locals "acc" = some b := by simp [bindFrom, Act.bind]
theorem mA_k : (mA u b).locals "k" = some (b + 1) := by simp [bindFrom, Act.bind]
theorem mA_lvAcc : (mA u b).localVar "acc" = some (mLV "acc") := rfl
theorem mA_lvK : (mA u b).localVar "k" = some (mLV "k") := rfl
theorem mStart_lv {x : String} (hx : x = "acc" ∨ x = "k") :
    (Act.start u mainDecl mainBody).localVar x = some (mLV x) := by
  rcases hx with rfl | rfl <;> rfl
theorem mLV_acc_type : (mLV "acc").type = tU := rfl
theorem mLV_k_type : (mLV "k").type = tUL := rfl

theorem mLV_acc_int (hT : L.target = Target.x86_64_linux) : IntVar L.target (mLV "acc") 4 false := by
  rw [hT]; exact IntVar.x86 rfl rfl (by simp [x86Ints])
theorem mLV_k_int (hT : L.target = Target.x86_64_linux) : IntVar L.target (mLV "k") 8 false := by
  rw [hT]; exact IntVar.x86 rfl rfl (by simp [x86Ints])

theorem declVol_mA {x : String} (hx : x = "acc" ∨ x = "k") : declVol (mX L u b) (.local x) = false := by
  rcases hx with rfl | rfl <;> rfl

theorem refBlock_global_m {s : String} {b' : BlockId} (h : L.resolve u s = some b') :
    refBlock (mX L u b) (.global s none) = some b' := h

/-- The blocks `main`'s variables name: its locals' and the globals'. -/
theorem refBlock_mA {x : VarRef} {b' : BlockId} (h : refBlock (mX L u b) x = some b') :
    b ≤ b' ∧ b' < b + 2 ∨ ∃ s, L.resolve u s = some b' := by
  match x with
  | .local y =>
    simp only [refBlock] at h
    by_cases ha : y = "acc"
    · subst ha; rw [mA_acc] at h; cases h; exact .inl (by bomega)
    by_cases hk : y = "k"
    · subst hk; rw [mA_k] at h; cases h; exact .inl (by bomega)
    rw [bindFrom_locals_not _ (by simp [ha, hk])] at h
    simp [Act.start] at h
  | .global s none => exact .inr ⟨s, h⟩
  | .global _ (some _) => simp [refBlock] at h
end

/-! ### Values -/

theorem intTy_tUL : intTy tUL = true := rfl

section
variable {L : Linked} {u : Nat} {b : BlockId} {M : Mem} (hT : L.target = Target.x86_64_linux)
include hT

theorem pv_rdA {v : Int} (hc : cellVal M b 4 false 4 = some v) (l₁ l₂ : SrcPos) :
    pureVal (mX L u b) M (rdV "acc" tU l₁ l₂) = some v := by
  simp only [pureVal]
  rw [readVal_eq rfl (declVol_mA (.inl rfl)) mA_acc (access_tU hT), hc]

theorem pv_rdK {v : Int} (hc : cellVal M (b + 1) 8 false 8 = some v) (l₁ l₂ : SrcPos) :
    pureVal (mX L u b) M (rdV "k" tUL l₁ l₂) = some v := by
  simp only [pureVal]
  rw [readVal_eq rfl (declVol_mA (.inr rfl)) mA_k (access_tUL hT), hc]

theorem convInt_ulong' {x : Int} (h0 : 0 ≤ x) (h1 : x < 2 ^ 64) : convInt L.target .ulong x = x := by
  have hw : L.target.intWidth .ulong = 64 := by rw [hT]; rfl
  exact convInt_unsigned (by decide) (by rw [hT]; rfl) h0 (by rw [hw]; exact h1)

theorem pv_cUA {n : Int} (h0 : 0 ≤ n) (h1 : n < 2 ^ 31) (l₁ l₂ : SrcPos) :
    pureVal (mX L u b) M (cUA n l₁ l₂) = some n := by
  rw [pv_convInt (kd := .ulong) (by decide) rfl rfl rfl rfl, convInt_ulong' hT h0 (by omega)]

/-- `k < n`, for `k` holding `v`. -/
theorem pv_ltK {v : Nat} (hc : cellVal M (b + 1) 8 false 8 = some (v : Int)) {n : Int} (h0 : 0 ≤ n)
    (h1 : n < 2 ^ 31) (l : List SrcPos) :
    pureVal (mX L u b) M (ltK n l) = some (if (v : Int) < n then 1 else 0) := by
  rw [pureVal, pv_rdK hT hc, pv_cUA hT h0 h1]
  simp [cmpNum, cmpIsInt, Ast.Expr.ty, intTy_tUL]

/-- `k == 7`, for `k` holding `v`. -/
theorem pv_eq7 {v : Nat} (hc : cellVal M (b + 1) 8 false 8 = some (v : Int)) (l : List SrcPos) :
    pureVal (mX L u b) M (.mk (.cmp .eq (.unsigned 64) (rdV "k" tUL l[0]! l[1]!) (cUA 7 l[2]! l[3]!) false) tI
      .rvalue l[4]!) = some (if v = 7 then 1 else 0) := by
  rw [pureVal, pv_rdK hT hc, pv_cUA hT (by decide) (by decide)]
  simp [cmpNum, cmpIsInt, Ast.Expr.ty, intTy_tUL]
  by_cases h : v = 7 <;> simp [h] <;> omega

/-- `k * 2654435761UL`, for `k` holding `v`. -/
theorem pv_keyE {v : Nat} (hc : cellVal M (b + 1) 8 false 8 = some (v : Int)) (l : List SrcPos) :
    pureVal (mX L u b) M (keyE l) = some (((v * 2654435761) % 2 ^ 64 : Nat) : Int) := by
  rw [pureVal]
  simp only [pv_rdK hT hc]
  simp [Ast.Expr.ty, arithIntOf, intArith_mul_unsigned, pureVal, intTy_tUL]
end

/-! ### The link and the invariant -/

/-- **What the proof of `main` assumes of the link and the environment**:
`print_hex`'s, `putchar`'s and `hex`'s (`PhLink`), `fnv1a`'s (`FLink`),
and the globals' blocks below `N`. -/
structure MLink (L : Linked) (E : EnvSpec) (u bp bc bh bf N : Nat) : Prop where
  ph : PhLink L E u bp bc bh
  fl : FLink L u bf
  globals : ∀ s b, L.resolve u s = some b → b < N

theorem MLink.lt {L : Linked} {E : EnvSpec} {u bp bc bh bf N : Nat} (h : MLink L E u bp bc bh bf N) :
    ∀ b', b' ∈ [bp, bc, bh, bf] → b' < N := by
  intro b' hb'
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb'
  rcases hb' with rfl | rfl | rfl | rfl
  · exact h.globals _ _ h.ph.resolve
  · exact h.globals _ _ h.ph.hex.resolvePc
  · exact h.globals _ _ h.ph.hex.resolveHex
  · exact h.globals _ _ h.fl.resolve

/-- The blocks of the functions and of `hex`, carried to a memory where
they are unchanged. -/
theorem blocks_of_eq {u bp bc bh bf : Nat} {M M' : Mem} (hpb : PhBlocks u bp bc bh M) (hfb : FBlock u bf M)
    (he : ∀ c, c ∈ [bp, bc, bh, bf] → M'.blocks c = M.blocks c) : PhBlocks u bp bc bh M' ∧ FBlock u bf M' := by
  obtain ⟨⟨blk, hb, ha, hk⟩, ⟨blk', hb', ha', hk'⟩, ht⟩ := hpb
  obtain ⟨blk'', hb'', ha'', hk''⟩ := hfb
  exact ⟨⟨⟨blk, by rw [he _ (by simp), hb], ha, hk⟩, ⟨blk', by rw [he _ (by simp), hb'], ha', hk'⟩,
    ht.of_blocks (he _ (by simp))⟩, ⟨blk'', by rw [he _ (by simp), hb''], ha'', hk''⟩⟩

/-- **The memory of `main`'s body**, `acc` (block `b`) holding `x` and
`k` (block `b + 1`) holding `k`. -/
structure MInv (L : Linked) (E : EnvSpec) (u bp bc bh bf N : Nat) (b : BlockId) (x k : Nat) (M : Mem) : Prop where
  target : L.target = Target.x86_64_linux
  ok : MemOK M
  ext : ExtInv L E u pcFty M
  pb : PhBlocks u bp bc bh M
  fb : FBlock u bf M
  hN : N ≤ b
  next : b + 1 < M.next
  ca : cellVal M b 4 false 4 = some (x : Int)
  ck : cellVal M (b + 1) 8 false 8 = some (k : Int)
  blk : ∀ i, i < 2 → ∃ blk, M.blocks (b + i) = some blk ∧ blk.alive = true ∧ blk.shared = false

section
variable {L : Linked} {E : EnvSpec} {u bp bc bh bf N : Nat} {b : BlockId} {x k : Nat} {M M' : Mem}

theorem MInv.refBlock_lt (h : MInv L E u bp bc bh bf N b x k M) (hg : ∀ s b', L.resolve u s = some b' → b' < N)
    {r : VarRef} {b' : BlockId} (hr : refBlock (mX L u b) r = some b') : b' < M.next := by
  have hn := h.next; have hN := h.hN
  rcases refBlock_mA hr with ⟨-, h'⟩ | ⟨s', hs'⟩
  · bomega
  · have := hg s' b' hs'; bomega

theorem MInv.keepsE (h : MInv L E u bp bc bh bf N b x k M) (hk : KeepsE M M') (hok : MemOK M')
    (hext : ExtInv L E u pcFty M') : MInv L E u bp bc bh bf N b x k M' where
  target := h.target
  ok := hok
  ext := hext
  pb := h.pb.keeps hk h.ok.fresh
  fb := by obtain ⟨blk, hb, ha, hkd⟩ := h.fb; exact ⟨blk, hk.blocks_of h.ok.fresh hb, ha, hkd⟩
  hN := h.hN
  next := Nat.lt_of_lt_of_le h.next hk.next_le
  ca := by rw [hk.cellVal (b := b) (by have := h.next; bomega)]; exact h.ca
  ck := by rw [hk.cellVal (b := b + 1) (by have := h.next; bomega)]; exact h.ck
  blk i hi := by obtain ⟨blk, hb, ha, hs⟩ := h.blk i hi; exact ⟨blk, hk.blocks_of h.ok.fresh hb, ha, hs⟩

theorem MInv.keeps (h : MInv L E u bp bc bh bf N b x k M) (hk : Keeps M M') (hok : MemOK M') :
    MInv L E u bp bc bh bf N b x k M' :=
  h.keepsE (KeepsE.of_keeps hk) hok (h.ext.of_ext hk.ext)

theorem MInv.recordExt (h : MInv L E u bp bc bh bf N b x k M) {hh : Nat} {t : FunType} {knr : Bool} {y : Int}
    (hx : ExtCallOK L E M u "putchar" pcFty [.int .int] [.int y] hh t knr) :
    MInv L E u bp bc bh bf N b x k (M.recordExt "putchar" hh ⟨u, pcFty, [.int .int], [.int y]⟩) where
  target := h.target
  ok := h.ok.recordExt _ _ _
  ext := ExtInv.recordExt rfl hx
  pb := h.pb
  fb := h.fb
  hN := h.hN
  next := h.next
  ca := h.ca
  ck := h.ck
  blk := h.blk

/-- **A store to `acc`**, `v < 2 ^ 32`. -/
theorem MInv.storeA (h : MInv L E u bp bc bh bf N b x k M) (hlt : ∀ b', b' ∈ [bp, bc, bh, bf] → b' < N)
    {v : Nat} (hv : v < 2 ^ 32) : MInv L E u bp bc bh bf N b v k (storeMem M b 4 v) := by
  have hN := h.hN
  obtain ⟨hpb, hfb⟩ := blocks_of_eq (M' := storeMem M b 4 v) h.pb h.fb fun c hc => by
    have := hlt c hc; rw [storeMem_blocks_ne (by bomega)]
  obtain ⟨blk₀, hb₀, -, hs₀⟩ := h.blk 0 (by decide)
  simp only [Nat.add_zero] at hb₀
  exact {
    target := h.target
    ok := h.ok.storeMem (fun blk hb => by rw [hb] at hb₀; cases hb₀; exact hs₀) _ _
    ext := h.ext.of_ext storeMem_extCalls'
    pb := hpb
    fb := hfb
    hN := h.hN
    next := by rw [storeMem_next]; exact h.next
    ca := by rw [cellVal_storeMem' (cellAt_of_cellVal h.ca), (mLV_acc_int h.target).wrap (fits_unsigned hv)]
    ck := by rw [cellVal_storeMem_ne (by bomega)]; exact h.ck
    blk := fun i hi => by
      obtain ⟨blk, hb, ha, hs⟩ := h.blk i hi
      by_cases e : i = 0
      · subst e
        obtain ⟨blk', hb', ha', hs'⟩ := storeMem_flags hb 4 (v : Int)
        exact ⟨blk', hb', ha'.trans ha, hs'.trans hs⟩
      · exact ⟨blk, by rw [storeMem_blocks_ne (show b + i ≠ b by bomega), hb], ha, hs⟩ }

/-- **A store to `k`**, `v < 2 ^ 64`. -/
theorem MInv.storeK (h : MInv L E u bp bc bh bf N b x k M) (hlt : ∀ b', b' ∈ [bp, bc, bh, bf] → b' < N)
    {v : Nat} (hv : v < 2 ^ 64) : MInv L E u bp bc bh bf N b x v (storeMem M (b + 1) 8 v) := by
  have hN := h.hN
  obtain ⟨hpb, hfb⟩ := blocks_of_eq (M' := storeMem M (b + 1) 8 v) h.pb h.fb fun c hc => by
    have := hlt c hc; rw [storeMem_blocks_ne (by bomega)]
  obtain ⟨blk₁, hb₁, -, hs₁⟩ := h.blk 1 (by decide)
  exact {
    target := h.target
    ok := h.ok.storeMem (fun blk hb => by rw [hb] at hb₁; cases hb₁; exact hs₁) _ _
    ext := h.ext.of_ext storeMem_extCalls'
    pb := hpb
    fb := hfb
    hN := h.hN
    next := by rw [storeMem_next]; exact h.next
    ca := by rw [cellVal_storeMem_ne (by bomega)]; exact h.ca
    ck := by rw [cellVal_storeMem' (cellAt_of_cellVal h.ck), (mLV_k_int h.target).wrap (fits_unsigned hv)]
    blk := fun i hi => by
      obtain ⟨blk, hb, ha, hs⟩ := h.blk i hi
      by_cases e : i = 1
      · subst e
        obtain ⟨blk', hb', ha', hs'⟩ := storeMem_flags hb 8 (v : Int)
        exact ⟨blk', hb', ha'.trans ha, hs'.trans hs⟩
      · exact ⟨blk, by rw [storeMem_blocks_ne (show b + i ≠ b + 1 by bomega), hb], ha, hs⟩ }
end

end TrackerTheorems.Bytes
