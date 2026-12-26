/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Crc32.Facts
import TrackerTheorems.Logic.AsgCond
import TrackerTheorems.Logic.PushedE
import TrackerTheorems.Logic.Statics
import TrackerTheorems.Logic.Internal

/-!
# `make_table` fills `table`

From its entry, with `table`'s block a writable array (`ArrBlk`),
`make_table`'s body reaches its return of no value, silently, in a
memory that keeps `tblMem bt m 256` (`mt_body`): the entry memory with
the `unsigned` `tableE k` written at byte `4 k` of `table`'s block, for
each `k < 256`, in which entry `k` of `table` reads as `tableE k`
(`tblTo_tblMem`). The proof is by two loop invariants:

* the outer one (`mt_outer`, by induction on the passes left): after
  `j` passes the memory is `tblMem bt m j` with the three locals' blocks
  pushed (`MtF`), `i` holding `j`;
* the inner one (`mt_inner`, on `k`): after `k` passes `c` holds
  `polyN k j`, each pass storing `polyStep c` (`condOK_step`: the
  conditional's operands, C17 6.5.15p4, 6.5.10, 6.5.11, 6.5.7p5, on
  `unsigned` values) and incrementing `k`;

so the store `table[i] = c;` (C17 6.5.16.1p2, 6.5.2.1p2) writes
`polyN 8 j = tableE j` at byte `4 j`.
-/

namespace TrackerTheorems.Crc32

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic TrackerTheorems.Common LeanCFrontend
  LeanCFrontend.Ast

/-! ### The table's memory -/

/-- The bytes of the `unsigned` `tableE k`. -/
def tblBytes (k : Nat) : List AByte := (bytesOfInt 4 (tableE k : Int)).map VerifiedCC.C.AByte.int

/-- **`m` with the first `j` entries of the table written** in block
`bt`, entry `k` at byte `4 k`. -/
def tblMem (bt : BlockId) (m : Mem) : Nat → Mem
  | 0 => m
  | j + 1 => setMem (tblMem bt m j) bt (4 * j) (tblBytes j)

/-- **Entries below `j` of the table** in block `bt` read as `tableE`. -/
def TblTo (bt : BlockId) (m : Mem) (j : Nat) : Prop :=
  ∀ k, k < j → cellValAt m bt (4 * k) 4 false 4 = some (tableE k : Int)

theorem TblTo.of_blocks {bt : BlockId} {m m' : Mem} {j : Nat} (h : TblTo bt m j) (he : m'.blocks bt = m.blocks bt) :
    TblTo bt m' j := fun k hk => by rw [cellValAt_eqB he]; exact h k hk

section
variable {bt : BlockId} {m : Mem}

theorem tblMem_next : ∀ j, (tblMem bt m j).next = m.next
  | 0 => rfl
  | j + 1 => by rw [tblMem, setMem_next, tblMem_next j]

theorem tblMem_blocks_ne {b : BlockId} (hb : b ≠ bt) : ∀ j, (tblMem bt m j).blocks b = m.blocks b
  | 0 => rfl
  | j + 1 => by rw [tblMem, setMem_blocks_ne hb, tblMem_blocks_ne hb j]

theorem ArrBlk.tblMem {n : Nat} (h : ArrBlk bt n m) : ∀ j, ArrBlk bt n (tblMem bt m j)
  | 0 => h
  | j + 1 => (ArrBlk.tblMem h j).setMem _ _ _

theorem memOK_tblMem {n : Nat} (hok : MemOK m) (h : ArrBlk bt n m) : ∀ j, MemOK (tblMem bt m j)
  | 0 => hok
  | j + 1 => (memOK_tblMem hok h j).setMem ((h.tblMem j).shared) _ _ (AmbJoin.noFrag (by simp [tblBytes]))

theorem tblMem_extCalls : ∀ j, (tblMem bt m j).extCalls = m.extCalls
  | 0 => rfl
  | j + 1 => by rw [tblMem, setMem_extCalls, tblMem_extCalls j]

/-- A value in range is stored as itself. -/
theorem wrapInt_unsigned {n : Nat} {x : Int} (h0 : 0 ≤ x) (h1 : x < 2 ^ (8 * n)) : wrapInt false n x = x := by
  simp only [wrapInt, Bool.false_eq_true, ↓reduceIte]
  rw [BitVec.toNat_ofInt]
  have : (2 : Int) ^ (8 * n) = ((2 ^ (8 * n) : Nat) : Int) := by push_cast; rfl
  rw [← this, Int.emod_eq_of_lt h0 h1]
  exact Int.toNat_of_nonneg h0

/-- **The written entries read back**: in `tblMem bt m j`, entry `k < j`
is `tableE k`. -/
theorem tblTo_tblMem (h : ArrBlk bt 1024 m) : ∀ j, j ≤ 256 → TblTo bt (tblMem bt m j) j
  | 0, _ => fun k hk => absurd hk (Nat.not_lt_zero _)
  | j + 1, hj => by
    intro k hk
    rw [tblMem]
    by_cases e : k < j
    · rw [cellValAt_setMem_disjoint (.inl (by omega))]
      exact tblTo_tblMem h j (by omega) k e
    · obtain rfl : k = j := by omega
      have hr : ReadAt (tblMem bt m k) bt (4 * k) 4 4 :=
        ((h.tblMem k).slot (by decide) (by omega) (by decide) (Nat.dvd_mul_right 4 k) (by decide)).readAt
      rw [tblBytes, cellValAt_setMem_self hr]
      congr 1
      exact wrapInt_unsigned (by omega) (by have := tableE_lt (i := k) (by omega); simp; omega)
end

/-! ### The activation -/

/-- `make_table`'s activation, its locals `i`, `k` and `c` in the blocks
`b`, `b + 1` and `b + 2`. -/
abbrev mtA (u : Nat) (b : BlockId) : Act := bindFrom (Act.start u mtDecl mtBody) ["i", "k", "c"] b

/-- `make_table`'s local `x`. -/
def mtLV (x : String) : LocalVar := ((Act.start 0 mtDecl mtBody).localVar x).get!

section
variable {L : Linked} {u : Nat} {b : BlockId}

theorem mtA_lv {x : String} (hx : x = "i" ∨ x = "k" ∨ x = "c") : (mtA u b).localVar x = some (mtLV x) := by
  rcases hx with rfl | rfl | rfl <;> rfl

theorem mtLV_int (hT : L.target = Target.x86_64_linux) {x : String} (hx : x = "i" ∨ x = "k" ∨ x = "c") :
    IntVar L.target (mtLV x) 4 false := by
  rw [hT]; rcases hx with rfl | rfl | rfl <;> exact IntVar.x86 rfl rfl (by simp [x86Ints])

theorem mtA_i : (mtA u b).locals "i" = some b := by simp [Act.bind, bindFrom]
theorem mtA_k : (mtA u b).locals "k" = some (b + 1) := by simp [Act.bind, bindFrom]
theorem mtA_c : (mtA u b).locals "c" = some (b + 2) := by simp [Act.bind, bindFrom]

theorem mtA_declVol {x : String} (hx : x = "i" ∨ x = "k" ∨ x = "c") : declVol ⟨L, mtA u b⟩ (.local x) = false := by
  rcases hx with rfl | rfl | rfl <;> rfl

end

/-! ### Values -/

section
variable {L : Linked} {u : Nat} {b : BlockId} {M : Mem} (hT : L.target = Target.x86_64_linux)
include hT

theorem pv_mtI {v : Nat} (hc : cellVal M b 4 false 4 = some (v : Int)) (l₁ l₂ : SrcPos) :
    pureVal ⟨L, mtA u b⟩ M (rdV "i" tU l₁ l₂) = some (v : Int) :=
  pv_rd rfl (mtA_declVol (.inl rfl)) mtA_i (access_tU hT) hc

theorem pv_mtK {v : Nat} (hc : cellVal M (b + 1) 4 false 4 = some (v : Int)) (l₁ l₂ : SrcPos) :
    pureVal ⟨L, mtA u b⟩ M (rdV "k" tU l₁ l₂) = some (v : Int) :=
  pv_rd rfl (mtA_declVol (.inr (.inl rfl))) mtA_k (access_tU hT) hc

theorem pv_mtC {v : Nat} (hc : cellVal M (b + 2) 4 false 4 = some (v : Int)) (l₁ l₂ : SrcPos) :
    pureVal ⟨L, mtA u b⟩ M (rdV "c" tU l₁ l₂) = some (v : Int) :=
  pv_rd rfl (mtA_declVol (.inr (.inr rfl))) mtA_c (access_tU hT) hc

/-- `c >> 1`. -/
theorem pv_half {c : Nat} (hc : cellVal M (b + 2) 4 false 4 = some (c : Int)) (l : List SrcPos) :
    pureVal ⟨L, mtA u b⟩ M (half l) = some ((c >>> 1 : Nat) : Int) := by
  rw [pv_opU (pv_mtC hT hc _ _) (show pureVal _ M (cI 1 l[2]!) = some ((1 : Nat) : Int) from rfl) rfl rfl]
  exact intArith_shr_u32 c (by decide)

/-- **The conditional's operands**: `c & 1u` is `c &&& 1`, and the
operand it picks is `polyStep c`. -/
theorem condOK_step {c : Nat} (hc : cellVal M (b + 2) 4 false 4 = some (c : Int)) (hc32 : c < 2 ^ 32)
    (lo lp lh lh' : List SrcPos) :
    CondOK ⟨L, mtA u b⟩ M (odd lo) (polyE lp lh) (half lh') tU (((c &&& 1 : Nat) : Int) != 0)
      (polyStep c : Int) := by
  have ho : pureVal ⟨L, mtA u b⟩ M (odd lo) = some ((c &&& 1 : Nat) : Int) := by
    rw [pv_opU (pv_mtC hT hc _ _) (show pureVal _ M (cU 1 lo[2]!) = some ((1 : Nat) : Int) from rfl) rfl rfl]
    exact intArith_bitAnd_u32 hc32 (by decide)
  have hh : c >>> 1 < 2 ^ 32 := by rw [Nat.shiftRight_eq_div_pow]; omega
  refine ⟨⟨_, ho, rfl⟩, ?_, ⟨.uint, rfl⟩⟩
  by_cases e : c &&& 1 = 0
  · have : (((c &&& 1 : Nat) : Int) != 0) = false := by simp [e]
    rw [this]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [pv_half hT hc lh']
    simp only [polyStep, e, ne_eq, not_true_eq_false, ↓reduceIte]
  · have : (((c &&& 1 : Nat) : Int) != 0) = true := by simp only [bne_iff_ne, ne_eq]; exact_mod_cast e
    rw [this]
    simp only [↓reduceIte]
    rw [pv_opU (show pureVal _ M (cU 3988292384 lp[0]!) = some ((poly : Nat) : Int) from rfl) (pv_half hT hc lh) rfl rfl,
      intArith_bitXor_u32 (by decide) hh]
    simp only [polyStep, ne_eq, e, not_false_eq_true, ↓reduceIte]
end

/-- The extent the decay of `table` checks: no bytes, at `unsigned`'s
alignment. -/
theorem decayExtent_tbl {L : Linked} (hT : L.target = Target.x86_64_linux) (a : Act) (M : Mem) (l : SrcPos) :
    decayExtent L a M (.mk (.var (.global "table" none)) tTbl .lvalue l) = (0, 4) := by
  rw [decayExtent_arrayVar rfl]
  have e := arrayExtent_int (T := L.target) (P := L.prog a.unit) (k := .uint) (q := {}) (an := none)
    (n := 256) (sz := 4) (al := 4) (by rw [hT]; rfl) (by rw [hT]; rfl)
  simp only [QualType.ty, QualType.quals] at e ⊢
  rw [e]; rfl

/-- **`table + i`**, for `i` holding `j < 256`: the pointer `4 j` bytes
into `table`'s block. -/
theorem ptrVal_tblAdd {L : Linked} {a : Act} {M : Mem} (hT : L.target = Target.x86_64_linux) {bt : BlockId}
    (hres : L.resolve a.unit "table" = some bt) (hA : ArrBlk bt 1024 M) {e : Ast.Expr} {j : Nat}
    (he : pureVal ⟨L, a⟩ M e = some (j : Int)) (hj : j < 256) (l : List SrcPos) :
    ptrVal ⟨L, a⟩ M (.mk (.ptrAdd (decayG "table" tTbl tPU l[0]! l[1]!) e 4 false) tPU .rvalue l[2]!) =
      some (.blk bt (4 * j) .whole) := by
  obtain ⟨blk, hb, hok, hs⟩ := hA.decay (n' := 1024) (al := 4) (Nat.le_refl _) (by decide)
  have hd : ptrVal ⟨L, a⟩ M (decayG "table" tTbl tPU l[0]! l[1]!) = some (.blk bt 0 .whole) :=
    ptrVal_decay rfl hres hb (by rw [decayExtent_tbl hT]; exact ⟨hok.1, hok.2.1, Nat.zero_le _, hok.2.2.2⟩)
  rw [ptrVal_ptrAdd hd he hb hok.1 hok.2.1 (Nat.zero_le _) (by omega) (by rw [hs]; omega)]
  congr 2; omega

/-- **The store `table[i] = c;`**, for `i` holding `j < 256` and `c`
holding `v`: the bytes of `v`, at byte `4 j` of `table`'s block. -/
theorem asgL_tbl {L : Linked} {u : Nat} {b : BlockId} {M : Mem} (hT : L.target = Target.x86_64_linux)
    (hu : L.units[u]? = some program) {bt : BlockId} (hres : L.resolve u "table" = some bt) (hA : ArrBlk bt 1024 M)
    {j v : Nat} (hi : cellVal M b 4 false 4 = some (j : Int)) (hj : j < 256)
    (hc : cellVal M (b + 2) 4 false 4 = some (v : Int)) (lt : List SrcPos) :
    AsgL ⟨L, mtA u b⟩ M (tblAt (rdV "i" tU lt[4]! lt[5]!) lt) (rdV "c" tU lt[6]! lt[7]!) bt (4 * j) (.int 4 false) 4
      (.int (v : Int)) ((bytesOfInt 4 (v : Int)).map VerifiedCC.C.AByte.int) := by
  refine asgL_int ?_ (volFree_globalElem (g := staticDef "table") hu rfl rfl rfl rfl) rfl (access_tU hT)
    (hA.slot (by decide) (by omega) (by decide) (Nat.dvd_mul_right 4 j) (by decide)) (pv_mtC hT hc _ _)
  rw [locVal_deref]
  exact ptrVal_tblAdd hT hres hA (pv_mtI hT hi _ _) hj lt

/-! ### The loops -/

/-- **The memory of `make_table`'s loops after `j` outer passes**, for
the call from `m`: the first `j` entries written (`tblMem bt m j`), the
three locals' blocks pushed, the memory sound, `i` holding `j`, the
cells of `k` and `c` there. -/
structure MtF (bt : BlockId) (m : Mem) (j : Nat) (M : Mem) : Prop where
  pushed : Pushed (tblMem bt m j) M 3
  ok : MemOK M
  ci : cellVal M m.next 4 false 4 = some (j : Int)
  ck : CellAt M (m.next + 1) 4 4
  cc : CellAt M (m.next + 2) 4 4

section
variable {bt : BlockId} {m : Mem} {j : Nat} {M : Mem}

theorem MtF.priv (h : MtF bt m j M) {c : BlockId} (h1 : m.next ≤ c) (h2 : c < m.next + 3) :
    ∀ blk, M.blocks c = some blk → blk.shared = false := by
  intro blk hb
  obtain ⟨blk', hb', hs, -⟩ := h.pushed.new c (by rw [tblMem_next]; exact h1) (by rw [tblMem_next]; exact h2)
  rw [hb] at hb'; cases hb'; exact hs

theorem MtF.old (h : MtF bt m j M) {c : BlockId} (hc : c < m.next) : M.blocks c = (tblMem bt m j).blocks c :=
  h.pushed.old c (by rw [tblMem_next]; exact hc)

theorem MtF.store_pushed (h : MtF bt m j M) {c : BlockId} (h1 : m.next ≤ c) (v : Int) :
    Pushed (tblMem bt m j) (storeMem M c 4 v) 3 :=
  h.pushed.store (by rw [tblMem_next]; exact h1) 4 v

theorem MtF.store_ok (h : MtF bt m j M) {c : BlockId} (h1 : m.next ≤ c) (h2 : c < m.next + 3) (v : Int) :
    MemOK (storeMem M c 4 v) :=
  h.ok.storeMem (h.priv h1 h2) 4 v

/-- A store to `k` or `c` keeps `MtF`. -/
theorem MtF.storeKC (h : MtF bt m j M) {c : BlockId} (hc : c = m.next + 1 ∨ c = m.next + 2) (v : Int) :
    MtF bt m j (storeMem M c 4 v) := by
  have h1 : m.next ≤ c := by bomega
  have h2 : c < m.next + 3 := by bomega
  refine ⟨h.store_pushed h1 v, h.store_ok h1 h2 v, ?_, ?_, ?_⟩
  · rw [cellVal_storeMem_ne (by bomega)]; exact h.ci
  · rcases hc with rfl | rfl
    · exact cellAt_storeMem h.ck
    · exact cellAt_storeMem_ne (by bomega) h.ck
  · rcases hc with rfl | rfl
    · exact cellAt_storeMem_ne (by bomega) h.cc
    · exact cellAt_storeMem h.cc
end

/-- `exec_nullEnd` for a block with no locals, stated with the memory `m`
itself: `exec_nullEnd (bs := [])` leaves `m.freeAll []` in the goal, which
the proofs' later `generalize` of the memory then fails to match. -/
theorem exec_nullEnd0 {L : Linked} {E : EnvSpec} {log : List Event} {Q : State → Prop} {k : Cont} {a : Act}
    {stk : List Frame} {m : Mem} (h : Exec L E log Q (.stmt .null k a stk m)) :
    Exec L E log Q (.stmt .null (.endBlock [] k) a stk m) := exec_nullEnd h

section
variable {L : Linked} {E : EnvSpec} [E.PreTrue] {log : List Event} {Q : State → Prop} {u : Nat} {I : Ids}

/-- **The inner loop** after `k` passes, `c` holding `polyN k j`, makes
the rest, then the continuation `hk` goes on with `c` holding
`tableE j`. -/
theorem mt_inner (hL : CLink L E u I) {m : Mem} {j : Nat} {stk : List Frame} {K : Cont}
    {lc li lo lp lh lh' : List SrcPos} {l a b : SrcPos}
    (hk : ∀ M, MtF I.tbl m j M → cellVal M (m.next + 2) 4 false 4 = some (tableE j : Int) →
      Exec L E log Q (.stmt .null K (mtA u m.next) stk M)) (hj : j < 256) :
    ∀ (n k : Nat), k + n = 8 → ∀ M, MtF I.tbl m j M → cellVal M (m.next + 1) 4 false 4 = some (k : Int) →
      cellVal M (m.next + 2) 4 false 4 = some (polyN k j : Int) →
      Exec L E log Q (.stmt (innerFor lc li lo lp lh lh' l a b) K (mtA u m.next) stk M) := by
  have hT := hL.target
  intro n
  induction n with
  | zero =>
    intro k hk8 M hF hck hcc
    obtain rfl : k = 8 := by omega
    have hcond := pv_ltU (ty := tI) (cat := .rvalue) (l := lc[2]!) (w := 32) (pv_mtK hT hck lc[0]! lc[1]!)
      (pv_cUAU hT (M := M) (X := ⟨L, mtA u m.next⟩) (v := 8) (by decide) (by decide) lc[3]! lc[4]!) rfl rfl
    exact exec_for hcond (fun h1 => by simp at h1) (fun _ => hk M hF hcc)
  | succ n ih =>
    intro k hk8 M hF hck hcc
    have hcond := pv_ltU (ty := tI) (cat := .rvalue) (l := lc[2]!) (w := 32) (pv_mtK hT hck lc[0]! lc[1]!)
      (pv_cUAU hT (M := M) (X := ⟨L, mtA u m.next⟩) (v := 8) (by decide) (by decide) lc[3]! lc[4]!) rfl rfl
    refine exec_for hcond (fun _ => ?_) (fun h0 => by simp at h0; omega)
    have hc32 : polyN k j < 2 ^ 32 := polyN_lt (by omega) k
    refine exec_asgCondStmt (n := 4) (sg := false) (al := 4)
      ⟨⟨.local "c", tU, a, rfl, mtA_c, rfl, mtA_declVol (.inr (.inr rfl)), access_tU hT⟩, hF.cc⟩
      (condOK_step hT hcc hc32 lo lp lh lh') ?_
    have hF₁ := hF.storeKC (.inr rfl) (polyStep (polyN k j) : Int)
    have hck₁ : cellVal (storeMem M (m.next + 2) 4 (polyStep (polyN k j) : Int)) (m.next + 1) 4 false 4 =
        some (k : Int) := by rw [cellVal_storeMem_ne (by bomega)]; exact hck
    have hinc : Inc ⟨L, mtA u m.next⟩ (storeMem M (m.next + 2) 4 (polyStep (polyN k j) : Int)) (lvV "k" tU li[0]!)
        true (.unsigned 32) tU (m.next + 1) 4 false 4 (k : Int) ((k : Int) + 1) .uint :=
      ⟨⟨.local "k", tU, li[0]!, rfl, mtA_k, rfl, mtA_declVol (.inr (.inl rfl)), access_tU hT, rfl⟩, hck₁,
        .uint, false, 32, rfl, rfl, by
          simp only [↓reduceIte]
          rw [convInt_uint hT (by omega) (by omega), intArith_add_unsigned, Int.emod_eq_of_lt (by omega) (by omega)]⟩
    refine exec_nullForIncDec hinc ?_
    rw [convInt_uint hT (by omega) (by omega)]
    refine ih (k + 1) (by omega) _ (hF₁.storeKC (.inl rfl) _) ?_ ?_
    · rw [cellVal_storeMem' hF₁.ck, wrapInt_unsigned (by omega) (by simp; omega)]; push_cast; rfl
    · rw [cellVal_storeMem_ne (by bomega), cellVal_storeMem' hF.cc,
        wrapInt_unsigned (by omega) (by have := polyStep_lt hc32; simp; omega)]
      rfl

/-- **The outer loop** after `j` passes makes the rest, then the
continuation `hk` goes on from `MtF` at 256. -/
theorem mt_outer (hL : CLink L E u I) {m : Mem} (hbt : I.tbl < m.next) (hA : ArrBlk I.tbl 1024 m)
    {stk : List Frame} {K : Cont} {lc li lci lk lc' li' lo lp lh lh' : List SrcPos} {l a b : SrcPos}
    {lt : List SrcPos} (hk : ∀ M, MtF I.tbl m 256 M → Exec L E log Q (.stmt .null K (mtA u m.next) stk M)) :
    ∀ (n j : Nat), j + n = 256 → ∀ M, MtF I.tbl m j M →
      Exec L E log Q (.stmt (outerFor lc li lci lk lc' li' lo lp lh lh' l a b lt) K (mtA u m.next) stk M) := by
  have hT := hL.target
  intro n
  induction n with
  | zero =>
    intro j hj M hF
    obtain rfl : j = 256 := by omega
    have hcond := pv_ltU (ty := tI) (cat := .rvalue) (l := lc[2]!) (w := 32) (pv_mtI hT hF.ci lc[0]! lc[1]!)
      (pv_cUAU hT (M := M) (X := ⟨L, mtA u m.next⟩) (v := 256) (by decide) (by decide) lc[3]! lc[4]!) rfl rfl
    exact exec_for hcond (fun h1 => by simp at h1) (fun _ => hk M hF)
  | succ n ih =>
    intro j hj M hF
    have hj256 : j < 256 := by omega
    have hcond := pv_ltU (ty := tI) (cat := .rvalue) (l := lc[2]!) (w := 32) (pv_mtI hT hF.ci lc[0]! lc[1]!)
      (pv_cUAU hT (M := M) (X := ⟨L, mtA u m.next⟩) (v := 256) (by decide) (by decide) lc[3]! lc[4]!) rfl rfl
    refine exec_for hcond (fun _ => ?_) (fun h0 => by simp at h0; omega)
    refine exec_block_nil (exec_nullSeq ?_)
    -- `c = i;`
    refine exec_assignStmt (v := (j : Int)) ⟨⟨.local "c", tU, lci[2]!, rfl, mtA_c, rfl,
      mtA_declVol (.inr (.inr rfl)), access_tU hT⟩, hF.cc, pv_mtI hT hF.ci _ _⟩ (exec_nullSeq ?_)
    have hF₁ := hF.storeKC (.inr rfl) (j : Int)
    -- `k = 0;`
    refine exec_block_nil (exec_nullSeq ?_)
    refine exec_assignStmt (v := 0) ⟨⟨.local "k", tU, lk[2]!, rfl, mtA_k, rfl,
      mtA_declVol (.inr (.inl rfl)), access_tU hT⟩, hF₁.ck, pv_cAsU hT (by decide) (by decide) _ _⟩
      (exec_nullSeq ?_)
    have hF₂ := hF₁.storeKC (.inl rfl) 0
    refine mt_inner hL (fun M₃ hF₃ hc₃ => ?_) hj256 8 0 rfl _ hF₂ ?_ ?_
    rotate_left
    · rw [cellVal_storeMem' hF₁.ck, wrapInt_unsigned (by omega) (by decide)]; rfl
    · rw [cellVal_storeMem_ne (by bomega), cellVal_storeMem' hF.cc,
        wrapInt_unsigned (by omega) (by simp; omega)]; rfl
    -- `table[i] = c;`
    refine exec_nullSeqEnd (exec_nullEnd0 (exec_nullSeq ?_))
    have hAM : ArrBlk I.tbl 1024 M₃ := (hA.tblMem j).of_blocks (hF₃.old hbt)
    refine exec_assignLStmt (asgL_tbl hT hL.unit hL.rTbl hAM hF₃.ci hj256 hc₃ lt) ?_
    refine exec_nullSeqEnd (exec_nullEnd0 ?_)
    -- `i++`
    generalize hM₄ : setMem M₃ I.tbl (4 * j) ((bytesOfInt 4 (tableE j : Int)).map VerifiedCC.C.AByte.int) = M₄
    have hp₄ : Pushed (tblMem I.tbl m (j + 1)) M₄ 3 := by
      rw [← hM₄]; exact hF₃.pushed.setMem (by rw [tblMem_next]; exact hbt) _ _
    have hok₄ : MemOK M₄ := by rw [← hM₄]; exact hF₃.ok.setMem hAM.shared _ _
    have hci₄ : cellVal M₄ m.next 4 false 4 = some (j : Int) := by
      rw [← hM₄, cellVal_setMem_ne (by bomega)]; exact hF₃.ci
    have hinc : Inc ⟨L, mtA u m.next⟩ M₄ (lvV "i" tU li[0]!) true (.unsigned 32) tU m.next 4 false 4 (j : Int)
        ((j : Int) + 1) .uint :=
      ⟨⟨.local "i", tU, li[0]!, rfl, mtA_i, rfl, mtA_declVol (.inl rfl), access_tU hT, rfl⟩, hci₄,
        .uint, false, 32, rfl, rfl, by
          simp only [↓reduceIte]
          rw [convInt_uint hT (by omega) (by omega), intArith_add_unsigned, Int.emod_eq_of_lt (by omega) (by omega)]⟩
    refine exec_nullForIncDec hinc ?_
    rw [convInt_uint hT (by omega) (by omega)]
    have hpriv : ∀ c, m.next ≤ c → c < m.next + 3 → ∀ blk, M₄.blocks c = some blk → blk.shared = false := by
      intro c h1 h2 blk hb
      obtain ⟨blk', hb', hs, -⟩ := hp₄.new c (by rw [tblMem_next]; exact h1) (by rw [tblMem_next]; exact h2)
      rw [hb] at hb'; cases hb'; exact hs
    refine ih (j + 1) (by omega) _ ⟨hp₄.store (by rw [tblMem_next]; exact Nat.le_refl _) 4 _,
      hok₄.storeMem (hpriv _ (Nat.le_refl _) (by bomega)) 4 _, ?_, ?_, ?_⟩
    · rw [cellVal_storeMem' (cellAt_of_cellVal hci₄), wrapInt_unsigned (by omega) (by simp; omega)]; push_cast; rfl
    · rw [← hM₄] at *
      exact cellAt_storeMem_ne (by bomega) (cellAt_setMem hF₃.ck)
    · rw [← hM₄] at *
      exact cellAt_storeMem_ne (by bomega) (cellAt_setMem hF₃.cc)

/-- **`make_table`'s body fills the table** (module documentation): from
its entry in `m` (sound, `table`'s block `I.tbl` below `m.next` a
writable array), the body reaches its return of no value, silently, its
locals freed, in a sound memory keeping `tblMem I.tbl m 256`. -/
theorem mt_body (hL : CLink L E u I) {m : Mem} (hok : MemOK m) (hbt : I.tbl < m.next) (hA : ArrBlk I.tbl 1024 m)
    {stk : List Frame}
    (hk : ∀ M₂, Keeps (tblMem I.tbl m 256) M₂ → MemOK M₂ → Exec L E log Q (.ret .void .stop (mtA u m.next) stk M₂)) :
    Exec L E log Q (.stmt mtBody.body (.endBlock [] .stop) (Act.start u mtDecl mtBody) stk m) := by
  have hT := hL.target
  obtain ⟨lz, lc, li, lci, lk, lc', li', lo, lp, lh, lh', l, a, b, lt, hbody⟩ := mtBody_body
  rw [hbody]
  have hloc : ∀ x ∈ ["i", "k", "c"], ∃ lv n al, (Act.start u mtDecl mtBody).localVar x = some lv ∧
      LocalObj L.target (L.comps (Act.start u mtDecl mtBody).unit) (L.enums (Act.start u mtDecl mtBody).unit) lv n al := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    exact ⟨_, 4, 4, mtA_lv (u := u) (b := 0) hx, (mtLV_int hT hx).obj.local _ _⟩
  obtain ⟨M₁, hal, hp₁, hc₁, hok₁⟩ := allocLocals_memOK hloc hok
  refine exec_block hal ?_
  have hc0 : CellAt M₁ m.next 4 4 := by
    simpa using hc₁ 0 (by decide) (mtA_lv (u := u) (b := 0) (.inl rfl)) ((mtLV_int hT (.inl rfl)).obj.local _ _)
  have hc1 : CellAt M₁ (m.next + 1) 4 4 :=
    hc₁ 1 (by decide) (mtA_lv (u := u) (b := 0) (.inr (.inl rfl))) ((mtLV_int hT (.inr (.inl rfl))).obj.local _ _)
  have hc2 : CellAt M₁ (m.next + 2) 4 4 :=
    hc₁ 2 (by decide) (mtA_lv (u := u) (b := 0) (.inr (.inr rfl))) ((mtLV_int hT (.inr (.inr rfl))).obj.local _ _)
  have hpriv : ∀ {X : Mem}, Pushed m X 3 → ∀ c, m.next ≤ c → c < m.next + 3 →
      ∀ blk, X.blocks c = some blk → blk.shared = false := by
    intro X hX c h1 h2 blk hb
    obtain ⟨blk', hb', hs, -⟩ := hX.new c h1 h2
    rw [hb] at hb'; cases hb'; exact hs
  -- `unsigned i, k, c;`
  refine exec_nullSeq (exec_initNone (n := 4) mtA_i (mtA_lv (.inl rfl)) rfl (by rw [hT]; rfl) fun R₁ hr₁ => ?_)
  have hp₂ := hp₁.resetOf (Nat.le_refl _) hr₁
  have hok₂ := hok₁.resetOf (hpriv hp₁ _ (Nat.le_refl _) (by bomega)) hr₁
  refine exec_nullSeq (exec_initNone (n := 4) mtA_k (mtA_lv (.inr (.inl rfl))) rfl (by rw [hT]; rfl) fun R₂ hr₂ => ?_)
  have hp₃ := hp₂.resetOf (by bomega) hr₂
  have hok₃ := hok₂.resetOf (hpriv hp₂ _ (by bomega) (by bomega)) hr₂
  refine exec_nullSeq (exec_initNone (n := 4) mtA_c (mtA_lv (.inr (.inr rfl))) rfl (by rw [hT]; rfl) fun R₃ hr₃ => ?_)
  have hp₄ := hp₃.resetOf (by bomega) hr₃
  have hok₄ := hok₃.resetOf (hpriv hp₃ _ (by bomega) (by bomega)) hr₃
  have hc0' : CellAt R₃ m.next 4 4 := resetOf_cellAt hr₃ (resetOf_cellAt hr₂ (resetOf_cellAt hr₁ hc0))
  have hc1' : CellAt R₃ (m.next + 1) 4 4 := resetOf_cellAt hr₃ (resetOf_cellAt hr₂ (resetOf_cellAt hr₁ hc1))
  have hc2' : CellAt R₃ (m.next + 2) 4 4 := resetOf_cellAt hr₃ (resetOf_cellAt hr₂ (resetOf_cellAt hr₁ hc2))
  -- `for (i = 0; …)`
  refine exec_nullSeq (exec_block_nil (exec_nullSeq ?_))
  refine exec_assignStmt (v := 0) ⟨⟨.local "i", tU, lz[2]!, rfl, mtA_i, rfl, mtA_declVol (.inl rfl), access_tU hT⟩,
    hc0', pv_cAsU hT (by decide) (by decide) _ _⟩ (exec_nullSeq ?_)
  have hF₀ : MtF I.tbl m 0 (storeMem R₃ m.next 4 0) :=
    ⟨hp₄.store (Nat.le_refl _) 4 0, hok₄.storeMem (hpriv hp₄ _ (Nat.le_refl _) (by bomega)) 4 0,
      by rw [cellVal_storeMem' hc0', wrapInt_unsigned (by bomega) (by decide)]; rfl,
      cellAt_storeMem_ne (by bomega) hc1', cellAt_storeMem_ne (by bomega) hc2'⟩
  refine mt_outer hL hbt hA (fun M hF => ?_) 256 0 rfl _ hF₀
  -- The end of the body: the locals die.
  refine exec_nullSeqEnd (exec_nullEnd0 (exec_nullSeqEnd (exec_nullEnd (exec_nullEnd0 (only_nullStop.exec ?_)))))
  have hfT : VerifiedCC.Logic.Mem.Fresh (tblMem I.tbl m 256) := (memOK_tblMem hok hA 256).fresh
  have hK := Keeps.callN hfT hF.pushed (Keeps.refl hF.ok.fresh)
  obtain ⟨pl, hpl⟩ := hF.ok.minv.consistent
  have hC := Keeps.callN_consistent hF.pushed (Keeps.refl hF.ok.fresh) hpl
  rw [tblMem_next] at hK hC
  exact hk _ hK ((memOK_tblMem hok hA 256).keeps hK ⟨_, hC⟩)
end

/-! ### The call -/

/-- `make_table`'s block, live, of unit `u`. -/
abbrev MtBlock (u bm : Nat) (m : Mem) : Prop :=
  ∃ blk, m.blocks bm = some blk ∧ blk.alive = true ∧ blk.kind = .function (some u) "make_table"

section
variable {L : Linked} {E : EnvSpec} [E.PreTrue] {log : List Event} {Q : State → Prop} {u : Nat} {I : Ids}

/-- **The call statement `make_table();`** from an activation of unit
`u`, in a sound memory with `make_table`'s block live and `table`'s a
writable array below `m.next`: every execution goes on to the caller's
continuation after the call, silently, in a sound memory keeping
`tblMem I.tbl m 256`. -/
theorem exec_mtCall (hL : CLink L E u I) {a : Act} (ha : a.unit = u) {m : Mem} (hok : MemOK m)
    (hbt : I.tbl < m.next) (hA : ArrBlk I.tbl 1024 m) (hmb : MtBlock u I.mt m) {fnT pT : QualType} {lv lf l : SrcPos}
    {K : Cont} {stk : List Frame}
    (hk : ∀ M, Keeps (tblMem I.tbl m 256) M → MemOK M → Exec L E log Q (.stmt .null K a stk M)) :
    Exec L E log Q
      (.stmt (.expr (callNE (.global "make_table" none) fnT lv pT lf #[] mtFty false tVoid .rvalue l)) K a stk m) := by
  refine only_exprS.exec ((exec_callN (vs := []) notAsm_discard (by simp only [refBlock, ha]; exact hL.rMt) rfl _
    .src).bind ?_)
  rintro _ ⟨kas, hav, rfl⟩
  obtain ⟨blk, hblk, hal, hkd⟩ := hmb
  obtain ⟨fps, hvk, hfps⟩ := hav.valsOf
  have hint : CallsInternal L m (readyN (.global "make_table" none) fnT lv pT lf #[] mtFty false tVoid I.mt kas) := by
    intro fn args fty gen ty kids x e' p vs fps' b' blk' hplug hv' hnorm hb'
    rcases readyN_plug hav hplug with ⟨he, -⟩ | ⟨w, fp, he⟩ <;> cases he
    simp only [VerifiedCC.C.valsOf, hvk, Option.map_some, Option.some.injEq, Prod.mk.injEq, List.cons.injEq,
      Val.ptr.injEq] at hv'
    obtain ⟨⟨rfl, -⟩, -⟩ := hv'
    simp [Mem.norm] at hnorm; subst hnorm
    rw [hblk] at hb'; cases hb'
    exact ⟨u, "make_table", mtDecl, mtBody, hkd, hL.defnMt, mtDecl_variadic, mtBody_hasVolParam, rfl⟩
  have hvk' : VerifiedCC.C.valsOf (.val (.ptr (.blk I.mt 0 .whole)) [] :: kas) = some ([.ptr (.blk I.mt 0 .whole)], [] :: fps) := by
    simp [VerifiedCC.C.valsOf, hvk]
  refine exec_readyN_internal notAsm_discard hav hint ⟨_, .internal .here hvk'
    (noConflict_reads (by simpa using ⟨reads_nil, hfps⟩)) (by simp [Mem.norm]; rfl) hblk hal hkd hL.defnMt mtDecl_variadic
    (by rw [ha, mtDecl_type]; exact hL.compatMt) (by rw [show mtBody.params.toList = [] from mtBody_params]; exact .nil)
    (by intro w hw; simp at hw) mtBody_hasVolParam rfl (by rw [mtBody_params]; exact .nil)⟩ ?_
  intro st hst
  obtain ⟨-, fn, args, fty, gen, ty, kids, e', p, vs, fps', b', blk', u', sym, dd, body, a', m'', bs, hplug, hv',
    hnorm, hb', hkd', hdef, hbind, rfl⟩ := callStep_internal hint hst
  rcases readyN_plug hav hplug with ⟨he, rfl⟩ | ⟨w, fp, he⟩ <;> cases he
  rw [hvk'] at hv'
  simp only [Option.some.injEq, Prod.mk.injEq, List.cons.injEq, Val.ptr.injEq] at hv'
  obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩ := hv'
  simp [Mem.norm] at hnorm; subst hnorm
  rw [hblk] at hb'; cases hb'
  rw [hkd] at hkd'; cases hkd'
  rw [hL.defnMt] at hdef; cases hdef
  rw [mtBody_params] at hbind
  cases hbind
  refine mt_body hL hok hbt hA fun M₂ hK hok₂ => ?_
  exact exec_retVoid rfl (mtDecl_noreturn L) (hk _ hK hok₂)
end

end TrackerTheorems.Crc32
