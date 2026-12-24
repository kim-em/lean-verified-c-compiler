/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Bytes.FnFacts
import TrackerTheorems.Logic.PushedE

/-!
# `fnv1a(key)` returns `fnv key`

From its entry for the call `fnv1a(key)`, `key < 2 ^ 64`, `fnv1a`
returns `fnv key`, silently, the caller's memory kept once its frame
dies (`fnSpecOK`). The proof is by a loop invariant (`f_loop`, by
induction on the passes left): after `j` passes the memory is the entry
memory with the blocks of `h` and `i` pushed (`Pushed`), `h` holding
`fnvTo key j` and `i` holding `j` (`FFrame`). A pass reads byte `j` of
`key`'s cell (`pv_byteE`, `cellValAt_storeMem_byte`: the cell is never
written after the entry), stores `h ^ byte` then `(h ^ byte) *
16777619` modulo `2 ^ 32` in `h` (C17 6.5.11, 6.5.5, 6.2.5p9), and
`i++`.
-/

namespace TrackerTheorems.Bytes

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast

theorem byteAt_lt (k i : Nat) : byteAt k i < 256 := Nat.mod_lt _ (by bomega)

theorem fnvStep_lt (h c : Nat) : fnvStep h c < 2 ^ 32 := Nat.mod_lt _ (Nat.two_pow_pos 32)

theorem fnvTo_lt (k : Nat) : ∀ n, fnvTo k n < 2 ^ 32
  | 0 => by simp only [fnvTo]; omega
  | n + 1 => fnvStep_lt _ _

theorem fnv_lt (k : Nat) : fnv k < 2 ^ 32 := fnvTo_lt k 8

/-- **The state of `fnv1a`'s loop after `j` passes**, from the caller's
`m`: `h`'s and `i`'s blocks pushed onto the entry memory, `h` holding
`fnvTo key j`, `i` holding `j`. -/
structure FFrame (L : Linked) (u : Nat) (m : Mem) (key j : Nat) (F : Mem) : Prop where
  pushed : Pushed (fnEntry L u m key) F 2
  ok : MemOK F
  ch : cellVal F (m.next + 1) 4 false 4 = some (fnvTo key j : Int)
  ci : cellVal F (m.next + 2) 4 true 4 = some (j : Int)

section
variable {L : Linked} {u : Nat} {m : Mem} {key : Nat} (hT : L.target = Target.x86_64_linux) (hk : key < 2 ^ 64)
include hT hk

omit hT hk in
/-- The entry memory is a store of `key` into its cell. -/
theorem fnEntry_store : fnEntry L u m key = storeMem (fnEntry L u m key) m.next 8 key := by
  have hX : fnEntry L u m key = storeMem (m.alloc 8 8 (L.declTy u fnParam.var.type) (.object true) .unit false).1
      m.next 8 key := by
    simp only [fnEntry, fnBody_params', pushArgs, pushVal, pushCell, fnParam_align]
  rw [hX, storeMem_storeMem]

/-- The bytes of `key`'s cell at the entry. -/
theorem fnEntry_byte {i : Nat} (hi : i < 8) :
    cellValAt (fnEntry L u m key) m.next i 1 false 1 = some (byteAt key i : Int) := by
  have hc : CellAt (fnEntry L u m key) m.next 8 8 :=
    cellAt_of_cellVal (fnEntry_facts (u := u) hT hk m).2.2
  rw [fnEntry_store]
  exact cellValAt_storeMem_byte hc hk hi

theorem FFrame.keyB {j : Nat} {F : Mem} (h : FFrame L u m key j F) : F.blocks m.next = (fnEntry L u m key).blocks m.next :=
  h.pushed.old _ (by rw [(fnEntry_facts (u := u) hT hk m).2.1]; bomega)

theorem FFrame.priv {j : Nat} {F : Mem} (h : FFrame L u m key j F) {c : BlockId} (h1 : m.next + 1 ≤ c)
    (h2 : c < m.next + 3) : ∀ blk, F.blocks c = some blk → blk.shared = false := by
  have hEn := (fnEntry_facts (u := u) hT hk m).2.1
  intro blk hb
  obtain ⟨blk', hb', hs, -⟩ := h.pushed.new c (by rw [hEn]; exact h1) (by rw [hEn]; bomega)
  rw [hb] at hb'; cases hb'; exact hs
end

/-! ### The loop -/

section
variable {L : Linked} {E : EnvSpec} {log : List Event} {Q : State → Prop} {u : Nat}

theorem f_loop (hT : L.target = Target.x86_64_linux) {m : Mem} {key : Nat} (hk : key < 2 ^ 64) {stk : List Frame}
    {K : Cont} {lc li lx lb lm : List SrcPos}
    (hkont : ∀ F, FFrame L u m key 8 F → Exec L E log Q (.stmt .null K (fBAct u m.next) stk F)) :
    ∀ n j, j + n = 8 → ∀ F, FFrame L u m key j F →
      Exec L E log Q (.stmt (fnLoop lc li lx lb lm) K (fBAct u m.next) stk F) := by
  have hEn := (fnEntry_facts (u := u) hT hk m).2.1
  intro n
  induction n with
  | zero =>
    intro j hj F hF
    obtain rfl : j = 8 := by omega
    exact exec_for (pv_ltI8 hT hF.ci lc) (fun h1 => by simp at h1) (fun _ => hkont F hF)
  | succ n ih =>
    intro j hj F hF
    have hj8 : j < 8 := by omega
    refine exec_for (pv_ltI8 hT hF.ci lc) (fun _ => ?_) (fun h0 => by simp at h0; omega)
    refine exec_block_nil (exec_nullSeq ?_)
    -- `h ^= ((const unsigned char *)&key)[i];`
    have hcK : CellAt F m.next 8 8 :=
      cellAt_eqB (hF.keyB hT hk) (cellAt_of_cellVal (fnEntry_facts (u := u) hT hk m).2.2)
    have hbK : cellValAt F m.next j 1 false 1 = some (byteAt key j : Int) := by
      rw [cellValAt_eqB (hF.keyB hT hk)]; exact fnEntry_byte hT hk hj8
    have hx32 := fnvTo_lt key j
    have hb256 := byteAt_lt key j
    have hxor : (fnvTo key j ^^^ byteAt key j) < 2 ^ 32 := Nat.xor_lt_two_pow hx32 (by bomega)
    have hcpd₁ : Cpd ⟨L, fBAct u m.next⟩ F (lvV "h" tU lx[0]!) (byteE lb) .bitXor (.unsigned 32) tU .usualArith .assign
        (m.next + 1) 4 false 4 (fnvTo key j : Int) (byteAt key j : Int) ((fnvTo key j ^^^ byteAt key j : Nat) : Int)
        .uint :=
      ⟨⟨.local "h", tU, lx[0]!, rfl, by simpa [refBlock] using fB_h, rfl, fB_declVol (.inr (.inl rfl)), access_tU hT, rfl⟩,
        hF.ch, pv_byteE hT hF.ci hj8 hcK hbK hb256 lb, ⟨rfl, rfl⟩,
        ⟨.uint, false, 32, rfl, rfl, by
          rw [convInt_uint hT (by bomega) (by bomega)]; exact intArith_bitXor_u32 hx32 (by bomega)⟩⟩
    refine exec_compoundStmt hcpd₁ (exec_nullSeq ?_)
    rw [convInt_uint hT (by bomega) (by bomega)]
    -- `h *= 16777619u;`
    have hch₁ : CellAt F (m.next + 1) 4 4 := cellAt_of_cellVal hF.ch
    have hcpd₂ : Cpd ⟨L, fBAct u m.next⟩ (storeMem F (m.next + 1) 4 ((fnvTo key j ^^^ byteAt key j : Nat) : Int))
        (lvV "h" tU lm[0]!) (cU 16777619 lm[1]!) .mul (.unsigned 32) tU .usualArith .assign
        (m.next + 1) 4 false 4 ((fnvTo key j ^^^ byteAt key j : Nat) : Int) 16777619
        ((fnvTo key (j + 1) : Nat) : Int) .uint :=
      ⟨⟨.local "h", tU, lm[0]!, rfl, by simpa [refBlock] using fB_h, rfl, fB_declVol (.inr (.inl rfl)), access_tU hT, rfl⟩,
        by rw [cellVal_storeMem' hch₁, (fLV_h_int hT).wrap (fits_unsigned (n := 4) hxor)], rfl, ⟨rfl, rfl⟩,
        ⟨.uint, false, 32, rfl, rfl, by
          rw [convInt_uint hT (by bomega) (by bomega), intArith_mul_unsigned]
          simp only [fnvTo, fnvStep]; congr 1⟩⟩
    refine exec_compoundStmt hcpd₂ (exec_nullSeqEnd (exec_nullEnd ?_))
    have hf32 := fnvTo_lt key (j + 1)
    rw [convInt_uint hT (by bomega) (by bomega), storeMem_storeMem]
    generalize hF₁ : (storeMem F (m.next + 1) 4 ((fnvTo key (j + 1) : Nat) : Int)).freeAll [] = F₁
    have hF₁' : F₁ = storeMem F (m.next + 1) 4 ((fnvTo key (j + 1) : Nat) : Int) := by rw [← hF₁]; rfl
    -- `i++`
    have hiF₁ : cellVal F₁ (m.next + 2) 4 true 4 = some (j : Int) := by
      rw [hF₁', cellVal_storeMem_ne (by bomega)]; exact hF.ci
    have hinc : Inc ⟨L, fBAct u m.next⟩ F₁ (lvV "i" tI li[0]!) true (.signed 32) tI (m.next + 2) 4 true 4 j
        (j + 1) .int :=
      ⟨⟨.local "i", tI, li[0]!, rfl, by simpa [refBlock] using fB_i, rfl, fB_declVol (.inr (.inr rfl)), access_tI hT,
        rfl⟩, hiF₁, .int, true, 32, rfl, rfl, by
          rw [convInt_int hT (by bomega) (by bomega)]; exact intArith_add_signed ⟨by omega, by bomega⟩⟩
    refine exec_nullForIncDec hinc ?_
    rw [convInt_int hT (by bomega) (by bomega)]
    refine ih (j + 1) (by bomega) _ ⟨?_, ?_, ?_, ?_⟩
    · rw [hF₁']
      exact (hF.pushed.store (by rw [hEn]; bomega) 4 _).store (by rw [hEn]; bomega) 4 _
    · rw [hF₁']
      have hok₁ := hF.ok.storeMem (hF.priv hT hk (c := m.next + 1) (by bomega) (by bomega)) 4
        ((fnvTo key (j + 1) : Nat) : Int)
      exact hok₁.storeMem (fun blk hb => hF.priv hT hk (c := m.next + 2) (by bomega) (by bomega) blk
        (by rw [storeMem_blocks_ne (by bomega)] at hb; exact hb)) 4 _
    · rw [cellVal_storeMem_ne (by bomega), hF₁', cellVal_storeMem' hch₁,
        (fLV_h_int hT).wrap (fits_unsigned (n := 4) hf32)]
    · rw [cellVal_storeMem' (cellAt_of_cellVal hiF₁), (fLV_i_int hT).wrap (by simp only [Fits, ↓reduceIte]; omega)]
      push_cast; rfl
end

/-! ### The specification -/

/-- **`fnv1a(key)` returns `fnv key`**: from `fnv1a`'s entry, its
parameter bound on the caller's sound `m` (`fnEntry`) to `key < 2 ^ 64`,
a silent segment to its return of `fnv key`, the continuation receiving
the activation it returns in and the continuation `k`, whose scopes die
at the return, leaving a memory that keeps `m` and is sound. -/
def FnSpec (L : Linked) (E : EnvSpec) (u : Nat) : Prop :=
  ∀ {Q : State → Prop} (key : Nat), key < 2 ^ 64 →
    ∀ (m : Mem) (log : List Event) (stk : List Frame), MemOK m →
    (∀ (k : Cont) m₂ (a' : Act), a'.fn = fnDecl → Keeps m (m₂.freeAll k.scopes) → MemOK (m₂.freeAll k.scopes) →
      Exec L E log Q (.ret (.int (fnv key : Nat)) k a' stk m₂)) →
    Exec L E log Q (.stmt fnBody.body (.endBlock (List.range' m.next 1) .stop) (fAct u m.next) stk (fnEntry L u m key))

/-- `2166136261u` converted for `h`'s initialisation. -/
theorem pv_basis {X : Ctx} {M : Mem} (l : SrcPos) : pureVal X M (cU 2166136261 l) = some 2166136261 := rfl

/-- **`fnv1a`'s specification holds** at every x86-64 link. -/
theorem fnSpecOK {L : Linked} {E : EnvSpec} {u : Nat} (hT : L.target = Target.x86_64_linux) : FnSpec L E u := by
  intro Q key hk m log stk hok hkont
  obtain ⟨hE, hEn, -⟩ := fnEntry_facts (u := u) hT hk m
  have hokE : MemOK (fnEntry L u m key) := MemOK.pushArgs (fArgs_fit hT hk) hok
  obtain ⟨l₀, lz, lc, li, lx, lb, lm, r₁, r₂, hbody⟩ := fnBody_body
  rw [hbody]
  have hloc : ∀ x ∈ ["h", "i"], ∃ lv n al, (fAct u m.next).localVar x = some lv ∧
      LocalObj L.target (L.comps (fAct u m.next).unit) (L.enums (fAct u m.next).unit) lv n al := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact ⟨_, 4, 4, rfl, (fLV_h_int hT).obj.local _ _⟩
    · exact ⟨_, 4, 4, rfl, (fLV_i_int hT).obj.local _ _⟩
  obtain ⟨M₁, hal, hp₁, hc₁, hok₁⟩ := allocLocals_memOK hloc hokE
  rw [hEn] at hal hc₁
  refine exec_block hal ?_
  have hch₁ : CellAt M₁ (m.next + 1) 4 4 := by
    simpa using hc₁ 0 (by decide) rfl ((fLV_h_int hT).obj.local _ _)
  have hci₁ : CellAt M₁ (m.next + 2) 4 4 := by
    have := hc₁ 1 (by decide) rfl ((fLV_i_int hT).obj.local _ _)
    simpa [Nat.add_assoc] using this
  have hpriv : ∀ {X : Mem}, Pushed (fnEntry L u m key) X 2 → ∀ c', m.next + 1 ≤ c' → c' < m.next + 3 →
      ∀ blk, X.blocks c' = some blk → blk.shared = false := by
    intro X hX c' h1 h2 blk hb
    obtain ⟨blk', hb', hs, -⟩ := hX.new c' (by rw [hEn]; exact h1) (by rw [hEn]; bomega)
    rw [hb'] at hb; cases hb; exact hs
  -- `unsigned h = 2166136261u;`
  refine exec_nullSeq (exec_initInt fB_h (fB_lv (.inr (.inl rfl))) (fLV_h_int hT) hch₁ (pv_basis l₀) ?_)
  have hp₂ : Pushed (fnEntry L u m key) (storeMem M₁ (m.next + 1) 4 2166136261) 2 := hp₁.store (b := m.next + 1) (by rw [hEn]; exact Nat.le_refl _) 4 _
  have hok₂ : MemOK (storeMem M₁ (m.next + 1) 4 2166136261) :=
    hok₁.storeMem (hpriv hp₁ (m.next + 1) (by bomega) (by bomega)) 4 _
  -- `int i;`
  refine exec_nullSeq (exec_initNone (n := 4) fB_i (fB_lv (.inr (.inr rfl))) rfl (by rw [hT]; rfl) fun R hR => ?_)
  have hpR : Pushed (fnEntry L u m key) R 2 := hp₂.resetOf (b := m.next + 2) (by rw [hEn]; bomega) hR
  have hokR : MemOK R := hok₂.resetOf (hpriv hp₂ (m.next + 2) (by bomega) (by bomega)) hR
  have hciR : CellAt R (m.next + 2) 4 4 := resetOf_cellAt hR (cellAt_storeMem_ne (b := m.next + 1) (by bomega) hci₁)
  -- `for (i = 0; ...)`
  refine exec_nullSeq (exec_block_nil (exec_nullSeq ?_))
  have hasg : Asg ⟨L, fBAct u m.next⟩ R (lvV "i" tI lz[0]!) (cI 0 lz[1]!) (m.next + 2) 4 true 4 0 :=
    ⟨⟨.local "i", tI, lz[0]!, rfl, by simpa [refBlock] using fB_i, rfl, fB_declVol (.inr (.inr rfl)), access_tI hT⟩,
      hciR, by simp [pureVal]⟩
  refine exec_assignStmt hasg (exec_nullSeq ?_)
  have hF₀ : FFrame L u m key 0 (storeMem R (m.next + 2) 4 0) := by
    refine ⟨hpR.store (b := m.next + 2) (by rw [hEn]; bomega) 4 0, hokR.storeMem (hpriv hpR (m.next + 2) (by bomega) (by bomega)) 4 0, ?_, ?_⟩
    · rw [cellVal_storeMem_ne (by bomega), resetOf_cellVal_ne hR (by bomega), cellVal_storeMem' hch₁,
        (fLV_h_int hT).wrap (by simp [Fits])]
      rfl
    · rw [cellVal_storeMem' hciR, (fLV_i_int hT).wrap (by simp [Fits])]
      rfl
  refine f_loop hT hk (fun F hF => ?_) 8 0 rfl _ hF₀
  -- `return h;`
  refine exec_nullSeqEnd (exec_nullEnd (exec_nullSeq ?_))
  have e₀ : F.freeAll [] = F := rfl
  rw [e₀]
  refine exec_ret (pv_rdI (.inr (.inl rfl)) fB_h rfl (access_tU hT) hF.ch r₁ r₂) ?_
  -- The frame dies.
  have hsc : ∀ M' : Mem, M'.freeAll (Cont.seq [] (.endBlock (List.range' (m.next + 1) ["h", "i"].length)
      (.endBlock (List.range' m.next 1) .stop))).scopes =
      (M'.freeAll (List.range' (fnEntry L u m key).next 2)).freeAll (List.range' m.next 1) := fun M' => by
    simp only [Cont.scopes, List.append_nil, freeAll_append, hEn, List.length_cons, List.length_nil]
  have hK := Keeps.frame hok.fresh hokE.fresh hE hF.pushed (Keeps.refl hF.ok.fresh)
  obtain ⟨pl, hpl⟩ := hF.ok.minv.consistent
  have hC := Keeps.frame_consistent hokE.fresh hE hF.pushed (Keeps.refl hF.ok.fresh) hpl
  refine hkont _ F _ rfl ?_ ?_
  · rw [hsc]; exact hK
  · rw [hsc]; exact hok.keeps hK ⟨_, hC⟩

end TrackerTheorems.Bytes
