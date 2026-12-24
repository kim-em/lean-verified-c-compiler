/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Endian.Body
import TrackerTheorems.Endian.Model
import TrackerTheorems.Logic.CallVal
import TrackerTheorems.Logic.Bits
import TrackerTheorems.Logic.PushedE
import VerifiedCCLogic.Arrays
import VerifiedCCLogic.IncCmp

/-!
# `sum_bytes` returns the checksum of the caller's bytes

From its entry for the call `sum_bytes(w.b, 8)`, with `w.b` the start
of a block whose byte `k` is `byteAt v k` (`ByteBlock`), `sum_bytes`
returns `sumBytes v`, silently, the caller's memory kept once its frame
dies (`sbSpec`). The loop `while (k-- > 0) s = s * 31u + p[k];` is
proved by induction on the passes left (`sb_loop`): after `j` passes
`k` holds `8 - j` and `s` holds `sumFrom v j` (`SbFrame`). `sbCallee`
packages it as the generic callee interface (`CalleeSpec`).
-/

namespace TrackerTheorems.Endian

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic TrackerTheorems.Common LeanCFrontend
  LeanCFrontend.Ast

/-! ### The link and the caller's bytes -/

/-- **What the proof of `sum_bytes` assumes of the link**: unit `u`
defines `sum_bytes`, with its type and parameter types compatible with
themselves (what a call checks). -/
structure SbLink (L : Linked) (u : Nat) : Prop where
  target : L.target = Target.x86_64_linux
  defnSb : L.funDefIn u "sum_bytes" = some (sbDecl, sbBody)
  compatSb : L.CompatTy u u (.function sbDecl.type) (.function sbFty)
  argCompatP : L.CompatTy u u tPcUC.ty tPcUC.ty
  argCompatI : L.CompatTy u u (.int .int) (.int .int)

/-- `sum_bytes`'s block, live, of unit `u`. -/
abbrev SbBlock (u : Nat) (bs : BlockId) (m : Mem) : Prop :=
  ∃ blk, m.blocks bs = some blk ∧ blk.alive = true ∧ blk.kind = .function (some u) "sum_bytes"

/-- **The caller's bytes**: block `bw` a live, writable object of at
least 8 bytes aligned to 8 with no volatile bytes (`CellAt`), its byte
`k` the byte `k` of `v`, for `k < 8`. -/
def ByteBlock (bw : BlockId) (v : Nat) (m : Mem) : Prop :=
  CellAt m bw 8 8 ∧ ∀ k, k < 8 → cellValAt m bw k 1 false 1 = some (byteAt v k : Int)

theorem ByteBlock.of_blocks {bw : BlockId} {v : Nat} {m m' : Mem} (h : ByteBlock bw v m)
    (he : m'.blocks bw = m.blocks bw) : ByteBlock bw v m' :=
  ⟨cellAt_eqB he h.1, fun k hk => by rw [cellValAt_eqB he]; exact h.2 k hk⟩

/-- **What a call of `sum_bytes` needs of the memory**: its block live
and the caller's bytes. -/
def SbInv (u bs bw v : Nat) (m : Mem) : Prop := SbBlock u bs m ∧ ByteBlock bw v m

/-! ### The activations and values -/

/-- `sum_bytes`'s activation, its parameters `p` and `k` in `b` and `b + 1`. -/
abbrev sbAct (u : Nat) (b : BlockId) : Act := bindFrom (Act.start u sbDecl sbBody) ["p", "k"] b

/-- The activation of `sum_bytes`'s block: `s` in `b + 2`. -/
abbrev sbBAct (u : Nat) (b : BlockId) : Act := bindFrom (sbAct u b) ["s"] (b + 2)

/-- The memory at `sum_bytes`'s entry from the caller's `m`. -/
abbrev sbEntry (L : Linked) (u : Nat) (m : Mem) (bw : BlockId) : Mem :=
  pushArgs (L.declTy u) m sbBody.params.toList [.ptr (.blk bw 0 .whole), .int 8]

/-- `sum_bytes`'s local `x`. -/
def sbLV (x : String) : LocalVar := ((Act.start 0 sbDecl sbBody).localVar x).get!

section
variable {L : Linked} {u : Nat} {b : BlockId}

theorem sbB_p : (sbBAct u b).locals "p" = some b := by simp [Act.bind, bindFrom]
theorem sbB_k : (sbBAct u b).locals "k" = some (b + 1) := by simp [Act.bind, bindFrom]
theorem sbB_s : (sbBAct u b).locals "s" = some (b + 2) := by simp [Act.bind, bindFrom]

theorem sbB_lv {x : String} (hx : x = "p" ∨ x = "k" ∨ x = "s") : (sbBAct u b).localVar x = some (sbLV x) := by
  rcases hx with rfl | rfl | rfl <;> rfl

theorem sbB_declVol {x : String} (hx : x = "p" ∨ x = "k" ∨ x = "s") :
    VerifiedCC.Logic.declVol ⟨L, sbBAct u b⟩ (.local x) = false := by
  rcases hx with rfl | rfl | rfl <;> rfl

theorem sbLV_s_int (hT : L.target = Target.x86_64_linux) : IntVar L.target (sbLV "s") 4 false := by
  rw [hT]; exact IntVar.x86 rfl rfl (by simp [x86Ints])
theorem sbLV_k_int (hT : L.target = Target.x86_64_linux) : IntVar L.target (sbLV "k") 4 true := by
  rw [hT]; exact IntVar.x86 rfl rfl (by simp [x86Ints])

theorem access_tI {es : Array LeanCFrontend.Ast.EnumInfo} (hT : L.target = Target.x86_64_linux) : accessOf L.target es tI = some (.int 4 true, 4) := by
  rw [hT]; rfl
theorem access_tU {es : Array LeanCFrontend.Ast.EnumInfo} (hT : L.target = Target.x86_64_linux) : accessOf L.target es tU = some (.int 4 false, 4) := by
  rw [hT]; rfl
theorem access_tcUC {es : Array LeanCFrontend.Ast.EnumInfo} (hT : L.target = Target.x86_64_linux) : accessOf L.target es tcUC = some (.int 1 false, 1) := by
  rw [hT]; rfl
theorem access_tPcUC {es : Array LeanCFrontend.Ast.EnumInfo} (hT : L.target = Target.x86_64_linux) : accessOf L.target es tPcUC = some (.ptr, 8) := by
  rw [hT]; rfl

theorem convInt_uint (hT : L.target = Target.x86_64_linux) {x : Int} (h0 : 0 ≤ x) (h1 : x < 2 ^ 32) :
    convInt L.target .uint x = x := by
  have hw : L.target.intWidth .uint = 32 := by rw [hT]; rfl
  exact convInt_unsigned (by decide) (by rw [hT]; rfl) h0 (by rw [hw]; exact h1)

theorem convInt_int (hT : L.target = Target.x86_64_linux) {x : Int} (h0 : -2 ^ 31 ≤ x) (h1 : x < 2 ^ 31) :
    convInt L.target .int x = x := by
  have hw : L.target.intWidth .int = 32 := by rw [hT]; rfl
  exact convInt_signed (by decide) (by rw [hT]; rfl) (by rw [hw]; decide) (by rw [hw]; simpa using h0)
    (by rw [hw]; simpa using h1)
end

theorem pureVal_rdInt {X : Ctx} {m : Mem} {x : String} {t : QualType} {l₁ l₂ : SrcPos} {bx : BlockId} {n : Nat}
    {s : Bool} {al : Nat} {v : Int} (ht : intTy t = true) (hd : declVol X (.local x) = false)
    (hb : refBlock X (.local x) = some bx) (ha : accessOf X.L.target (X.L.enums X.act.unit) t = some (.int n s, al))
    (hc : cellVal m bx n s al = some v) :
    pureVal X m (.mk (.conv .lvalue (.mk (.var (.local x)) t .lvalue l₁) false false []) t .rvalue l₂) = some v := by
  simp only [pureVal]; rw [readVal_eq ht hd hb ha, hc]

theorem byteAt_lt (v k : Nat) : byteAt v k < 256 := Nat.mod_lt _ (by decide)

theorem sumFrom_lt (v : Nat) : ∀ j, sumFrom v j < 2 ^ 32
  | 0 => by simp [sumFrom]
  | _ + 1 => Nat.mod_lt _ (by decide)

/-- **`s * 31u + p[k]`**, for `s` holding `s`, `p` the start of the
caller's bytes and `k` holding `i < 8`: `sumStep s (byteAt v i)`. -/
theorem pureVal_step {L : Linked} {u : Nat} {b : BlockId} {M : Mem} (hT : L.target = Target.x86_64_linux)
    {s v i : Nat} {bw : BlockId} (hs : cellVal M (b + 2) 4 false 4 = some (s : Int)) (hs32 : s < 2 ^ 32)
    (hp : ptrCellAt M b 0 8 = some (.blk bw 0 .whole)) (hk : cellVal M (b + 1) 4 true 4 = some (i : Int)) (hi : i < 8)
    (hD : ByteBlock bw v M) :
    pureVal ⟨L, sbBAct u b⟩ M (match sbWhile with
      | .while _ (.expr (.mk (.assign _ r) _ _ _)) => r
      | _ => .mk (.intConst 0) tI .rvalue (ps 0 0 0)) = some ((sumStep s (byteAt v i) : Nat) : Int) := by
  dsimp only [sbWhile]
  obtain ⟨⟨blk, hb, hok⟩, hbytes⟩ := hD
  have hrs : pureVal ⟨L, sbBAct u b⟩ M (.mk (.conv .lvalue (.mk (.var (.local "s")) tU .lvalue (ps 24 9 160))
      false false []) tU .rvalue (ps 24 9 160)) = some (s : Int) :=
    pureVal_rdInt rfl (sbB_declVol (by simp)) (by simp [refBlock, sbB_s]) (access_tU hT) hs
  have hpp : ptrVal ⟨L, sbBAct u b⟩ M (.mk (.conv .lvalue (.mk (.var (.local "p")) tPcUC .lvalue (ps 24 19 170))
      false false []) tPcUC .rvalue (ps 24 19 170)) = some (.blk bw 0 .whole) :=
    ptrVal_rdLocal rfl (sbB_declVol (by simp)) (by simp [refBlock, sbB_p]) (access_tPcUC hT) hp
  have hrk : pureVal ⟨L, sbBAct u b⟩ M (.mk (.conv .lvalue (.mk (.var (.local "k")) tI .lvalue (ps 24 21 172))
      false false []) tI .rvalue (ps 24 21 172)) = some (i : Int) :=
    pureVal_rdInt rfl (sbB_declVol (by simp)) (by simp [refBlock, sbB_k]) (access_tI hT) hk
  have hpa := ptrVal_ptrAdd (sz := 1) (pt := tPcUC) (cat := .rvalue) (l := ps 24 20 171) hpp hrk hb hok.2.1
    (by simp [Block.isObject, hok.2.2.1]) (Nat.zero_le _) (by bomega) (by have := hok.2.2.2.1; bomega)
  have hpa' : ptrVal ⟨L, sbBAct u b⟩ M (.mk (.ptrAdd (.mk (.conv .lvalue (.mk (.var (.local "p")) tPcUC .lvalue
      (ps 24 19 170)) false false []) tPcUC .rvalue (ps 24 19 170)) (.mk (.conv .lvalue (.mk (.var (.local "k")) tI
      .lvalue (ps 24 21 172)) false false []) tI .rvalue (ps 24 21 172)) 1 false) tPcUC .rvalue (ps 24 20 171)) =
      some (.blk bw i .whole) := by
    rw [hpa]; congr 2; bomega
  have hby : pureVal ⟨L, sbBAct u b⟩ M (.mk (.conv .lvalue (.mk (.deref (.mk (.ptrAdd (.mk (.conv .lvalue
      (.mk (.var (.local "p")) tPcUC .lvalue (ps 24 19 170)) false false []) tPcUC .rvalue (ps 24 19 170))
      (.mk (.conv .lvalue (.mk (.var (.local "k")) tI .lvalue (ps 24 21 172)) false false []) tI .rvalue
      (ps 24 21 172)) 1 false) tPcUC .rvalue (ps 24 20 171)) true) tcUC .lvalue (ps 24 20 171)) false false [])
      (.mk (.int .uchar) {} none) .rvalue (ps 24 20 171)) = some (byteAt v i : Int) := by
    rw [pureVal_derefInt rfl (by simp [volFree, namedObj, ptrObj]) hpa' (access_tcUC hT)]; exact hbytes i hi
  have hb256 := byteAt_lt v i
  simp only [pureVal, intConvKind, intTy, Ast.Expr.ty, QualType.ty, QualType.quals, arithIntOf] at hby hrs ⊢
  simp (config := { decide := true }) only [↓reduceIte, Option.map_some, hby, hrs]
  rw [convInt_int hT (by bomega) (by bomega), convInt_uint hT (by bomega) (by bomega), intArith_mul_unsigned]
  show intArith .add false 32 _ _ = _
  rw [intArith_add_unsigned, sumStep]
  congr 1
  omega

/-! ### The entry and the loop -/

section
variable {L : Linked} {u : Nat} (hT : L.target = Target.x86_64_linux)
include hT

theorem sbArgs_fit (bw : BlockId) : ArgsFit L.target sbBody.params.toList [.ptr (.blk bw 0 .whole), .int 8] := by
  obtain ⟨p₁, p₂, he, h₁, h₂⟩ := sbBody_params
  rw [he, hT]; exact .ptr h₁ (.int h₂ (by simp [Fits]) .nil)

/-- The facts of the entry memory the proof uses. -/
theorem sbEntry_facts (m : Mem) (bw : BlockId) :
    Pushed m (sbEntry L u m bw) 2 ∧ (sbEntry L u m bw).next = m.next + 2 ∧
      ptrCellAt (sbEntry L u m bw) m.next 0 8 = some (.blk bw 0 .whole) ∧
      cellVal (sbEntry L u m bw) (m.next + 1) 4 true 4 = some 8 := by
  have hf := sbArgs_fit hT bw
  refine ⟨pushArgs_pushed hf m, pushArgs_next hf m, ?_, ?_⟩
  · simpa using (pushArgs_ptr (dt := L.declTy u) hf m 0 (by simp) rfl).1
  · obtain ⟨p₁, p₂, he, h₁, h₂⟩ := sbBody_params
    have hf' : ArgsFit L.target [p₁, p₂] [.ptr (.blk bw 0 .whole), .int 8] := he ▸ hf
    have h₂' : IntParam L.target p₂ 4 true := hT ▸ h₂
    have := pushArgs_cell (dt := L.declTy u) hf' m 1 (by simp) (x := 8) rfl (n := 4) (sg := true) h₂'
    simp only [sbEntry, he]
    simpa using this
end

/-- **The memory of `sum_bytes`'s loop after `j` passes**, from the
caller's `m`: the parameters' two blocks pushed (`E`, holding the stores
to `k` so far), then `s`'s block (`M`), both sound, `p` holding the start
of the caller's bytes and `s` holding `sumFrom v j`. -/
structure SbFrame (m : Mem) (bw : BlockId) (v j : Nat) (E M : Mem) : Prop where
  pE : Pushed m E 2
  pM : Pushed E M 1
  okE : MemOK E
  ok : MemOK M
  cp : ptrCellAt M m.next 0 8 = some (.blk bw 0 .whole)
  cs : cellVal M (m.next + 2) 4 false 4 = some (sumFrom v j : Int)

section
variable {m : Mem} {bw : BlockId} {v j : Nat} {E M : Mem}

theorem SbFrame.enext (h : SbFrame m bw v j E M) : E.next = m.next + 2 := h.pE.next

theorem SbFrame.old (h : SbFrame m bw v j E M) {c : BlockId} (hc : c < m.next) : M.blocks c = m.blocks c := by
  rw [h.pM.old c (by rw [h.enext]; bomega), h.pE.old c hc]

theorem SbFrame.privE (h : SbFrame m bw v j E M) {c : BlockId} (h1 : m.next ≤ c) (h2 : c < m.next + 2) :
    ∀ blk, E.blocks c = some blk → blk.shared = false := by
  intro blk hb
  obtain ⟨blk', hb', hs, -⟩ := h.pE.new c h1 h2
  rw [hb'] at hb; cases hb; exact hs

theorem SbFrame.priv (h : SbFrame m bw v j E M) {c : BlockId} (h1 : m.next ≤ c) (h2 : c < m.next + 3) :
    ∀ blk, M.blocks c = some blk → blk.shared = false := by
  intro blk hb
  by_cases hc : c < m.next + 2
  · rw [h.pM.old c (by rw [h.enext]; exact hc)] at hb; exact h.privE h1 hc blk hb
  · obtain ⟨blk', hb', hs, -⟩ := h.pM.new c (by rw [h.enext]; bomega) (by rw [h.enext]; bomega)
    rw [hb'] at hb; cases hb; exact hs
end

section
variable {L : Linked} {E : EnvSpec} {log : List Event} {Q : State → Prop} {u : Nat}

/-- **`sum_bytes`'s loop** (module documentation), after `j` passes, with
`k` holding `8 - j`, makes the rest; then the continuation `hk` goes on
from the memory after 8 passes. -/
theorem sb_loop (hT : L.target = Target.x86_64_linux) {m : Mem} {bw : BlockId} {v : Nat} (hok : MemOK m)
    (hD : ByteBlock bw v m) {stk : List Frame} {K : Cont}
    (hk : ∀ E' M, SbFrame m bw v 8 E' M → Exec L E log Q (.stmt .null K (sbBAct u m.next) stk M)) :
    ∀ n j, j + n = 8 → ∀ E' M, SbFrame m bw v j E' M →
      cellVal M (m.next + 1) 4 true 4 = some ((8 - j : Nat) : Int) →
      Exec L E log Q (.stmt sbWhile K (sbBAct u m.next) stk M) := by
  have hfr : ∀ {c' blk}, m.blocks c' = some blk → c' < m.next := fun h =>
    Nat.lt_of_not_le fun h' => by rw [hok.fresh _ h'] at h; cases h
  have hbw : bw < m.next := by obtain ⟨⟨blk, hb, -⟩, -⟩ := hD; exact hfr hb
  intro n
  induction n with
  | zero =>
    intro j hj E' M hF hkc
    obtain rfl : j = 8 := by bomega
    have hinc : Inc ⟨L, sbBAct u m.next⟩ M (.mk (.var (.local "k")) tI .lvalue (ps 23 10 143)) false (.signed 32) tI
        (m.next + 1) 4 true 4 0 (0 - 1) .int :=
      ⟨⟨.local "k", tI, ps 23 10 143, rfl, by simp [refBlock, sbB_k], rfl, sbB_declVol (by simp), access_tI hT, rfl⟩,
        by simpa using hkc, .int, true, 32, rfl, rfl, by
          rw [convInt_int hT (by bomega) (by bomega)]; exact intArith_sub_signed ⟨by bomega, by bomega⟩⟩
    refine exec_whileInc hinc rfl (fun h1 => by simp [cmpRes, incVal, cmpNum] at h1) fun _ => ?_
    have hsh := hF.priv (c := m.next + 1) (by bomega) (by bomega)
    refine hk (storeMem E' (m.next + 1) 4 (convInt L.target .int (0 - 1))) _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact hF.pE.store (by bomega) 4 _
    · exact hF.pM.storeMem (by rw [hF.enext]; bomega) 4 _
    · exact hF.okE.storeMem (hF.privE (by bomega) (by bomega)) 4 _
    · exact hF.ok.storeMem hsh 4 _
    · rw [ptrCellAt_eqB (storeMem_blocks_ne (by bomega))]; exact hF.cp
    · rw [cellVal_storeMem_ne (by bomega)]; exact hF.cs
  | succ n ih =>
    intro j hj E' M hF hkc
    have hj8 : j < 8 := by bomega
    have hinc : Inc ⟨L, sbBAct u m.next⟩ M (.mk (.var (.local "k")) tI .lvalue (ps 23 10 143)) false (.signed 32) tI
        (m.next + 1) 4 true 4 ((8 - j : Nat) : Int) (((8 - j : Nat) : Int) - 1) .int :=
      ⟨⟨.local "k", tI, ps 23 10 143, rfl, by simp [refBlock, sbB_k], rfl, sbB_declVol (by simp), access_tI hT, rfl⟩,
        hkc, .int, true, 32, rfl, rfl, by
          rw [convInt_int hT (by bomega) (by bomega)]; exact intArith_sub_signed ⟨by bomega, by bomega⟩⟩
    refine exec_whileInc hinc rfl (fun _ => ?_) fun h0 => by simp [cmpRes, incVal, cmpNum] at h0; bomega
    have hcv : convInt L.target .int (((8 - j : Nat) : Int) - 1) = ((7 - j : Nat) : Int) := by
      rw [convInt_int hT (by bomega) (by bomega)]; bomega
    rw [hcv]
    -- `s = s * 31u + p[k];`
    generalize hM₁ : storeMem M (m.next + 1) 4 ((7 - j : Nat) : Int) = M₁
    have hb₁ : ∀ c, c ≠ m.next + 1 → M₁.blocks c = M.blocks c := fun c hc => by
      rw [← hM₁]; exact storeMem_blocks_ne hc
    have hck₁ : cellVal M₁ (m.next + 1) 4 true 4 = some ((7 - j : Nat) : Int) := by
      rw [← hM₁, cellVal_storeMem' (cellAt_of_cellVal hkc), (sbLV_k_int hT).wrap (by simp only [Fits, ↓reduceIte]; bomega)]
    have hcs₁ : cellVal M₁ (m.next + 2) 4 false 4 = some (sumFrom v j : Int) := by
      rw [cellVal_eqB (hb₁ _ (by bomega))]; exact hF.cs
    have hcp₁ : ptrCellAt M₁ m.next 0 8 = some (.blk bw 0 .whole) := by
      rw [ptrCellAt_eqB (hb₁ _ (by bomega))]; exact hF.cp
    have hD₁ : ByteBlock bw v M₁ := hD.of_blocks ((hb₁ _ (by bomega)).trans (hF.old hbw))
    have hst := pureVal_step (u := u) hT hcs₁ (sumFrom_lt v j) hcp₁ hck₁ (by bomega) hD₁
    have hsf : sumStep (sumFrom v j) (byteAt v (7 - j)) = sumFrom v (j + 1) := rfl
    rw [hsf] at hst
    refine exec_assignStmt ⟨⟨.local "s", tU, ps 24 5 156, rfl, by simp [refBlock, sbB_s], rfl,
      sbB_declVol (by simp), access_tU hT⟩, cellAt_of_cellVal hcs₁, hst⟩ (exec_nullWhile ?_)
    -- The invariant after the pass.
    have hshk := hF.priv (c := m.next + 1) (by bomega) (by bomega)
    have hshs : ∀ blk, M₁.blocks (m.next + 2) = some blk → blk.shared = false := by
      rw [hb₁ _ (by bomega)]; exact hF.priv (by bomega) (by bomega)
    refine ih (j + 1) (by bomega) (storeMem E' (m.next + 1) 4 ((7 - j : Nat) : Int)) _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ ?_
    · exact hF.pE.store (by bomega) 4 _
    · rw [← hM₁]
      exact (hF.pM.storeMem (by rw [hF.enext]; bomega) 4 _).store (by rw [storeMem_next, hF.enext]; bomega) 4 _
    · exact hF.okE.storeMem (hF.privE (by bomega) (by bomega)) 4 _
    · rw [← hM₁] at hshs ⊢
      exact (hF.ok.storeMem hshk 4 _).storeMem hshs 4 _
    · rw [ptrCellAt_eqB (storeMem_blocks_ne (by bomega))]; exact hcp₁
    · rw [cellVal_storeMem' (cellAt_of_cellVal hcs₁),
        (sbLV_s_int hT).wrap (fits_unsigned (by simpa using sumFrom_lt v (j + 1)))]
    · rw [cellVal_storeMem_ne (by bomega), hck₁]; congr 2; bomega
end

/-! ### The body -/

section
variable {L : Linked} {E : EnvSpec} [E.PreTrue] {log : List Event} {Q : State → Prop} {u : Nat}

/-- **`sum_bytes(w.b, 8)` reaches its return of `sumBytes v`**: from its
entry, with the caller's memory `m` sound and `w.b` the start of the
caller's bytes of `v` (`ByteBlock`), the body reaches its `return` of
`sumBytes v`, silently, and the continuation `hk` is given that return
state, with the memory after its scopes are freed sound and keeping the
caller's. -/
theorem sbSpec (hL : SbLink L u) {m : Mem} {bw : BlockId} {v : Nat} (hok : MemOK m) (hD : ByteBlock bw v m)
    {stk : List Frame}
    (hk : ∀ (k : Cont) m₂ (a' : Act), a'.fn = sbDecl → Keeps m (m₂.freeAll k.scopes) → MemOK (m₂.freeAll k.scopes) →
      Exec L E log Q (.ret (.int ((sumBytes v : Nat) : Int)) k a' stk m₂)) :
    Exec L E log Q (.stmt sbBody.body (.endBlock (List.range' m.next 2) .stop) (sbAct u m.next) stk
      (sbEntry L u m bw)) := by
  have hT := hL.target
  obtain ⟨hE, hEn, hEp, hEk⟩ := sbEntry_facts (u := u) hT m bw
  have hokE : MemOK (sbEntry L u m bw) := MemOK.pushArgs (sbArgs_fit hT bw) hok
  rw [sbBody_body]
  have hloc : ∀ x ∈ ["s"], ∃ lv n al, (sbAct u m.next).localVar x = some lv ∧
      LocalObj L.target (L.comps (sbAct u m.next).unit) (L.enums (sbAct u m.next).unit) lv n al := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact ⟨_, 4, 4, rfl, (sbLV_s_int hT).obj.local _ _⟩
  obtain ⟨M₁, hal, hp₁, hc₁, hok₁⟩ := allocLocals_memOK hloc hokE
  rw [hEn] at hal hc₁
  refine exec_block hal ?_
  have hcs₁ : CellAt M₁ (m.next + 2) 4 4 := by
    simpa using hc₁ 0 (by decide) rfl ((sbLV_s_int hT).obj.local _ _)
  -- `unsigned s = 0;`
  have hv0 : pureVal ⟨L, sbBAct u m.next⟩ M₁ (.mk (.conv .assign (.mk (.intConst 0) tI .rvalue (ps 22 16 131))
      false false []) tU .rvalue (ps 22 16 131)) = some 0 := by
    simp only [pureVal, intConvKind, intTy, Ast.Expr.ty, QualType.ty, QualType.quals, Option.map_some]
    simp (config := { decide := true }) only [↓reduceIte]
    rw [convInt_uint hT (by decide) (by decide)]
  refine exec_nullSeq (exec_initInt sbB_s (sbB_lv (by simp)) (sbLV_s_int hT) hcs₁ hv0 ?_)
  have hF₀ : SbFrame m bw v 0 (sbEntry L u m bw) (storeMem M₁ (m.next + 2) 4 0) := by
    refine ⟨hE, hp₁.store (by rw [hEn]; exact Nat.le_refl _) 4 0, hokE, hok₁.storeMem ?_ 4 0, ?_, ?_⟩
    · intro blk hb
      obtain ⟨blk', hb', hs, -⟩ := hp₁.new (m.next + 2) (by rw [hEn]; exact Nat.le_refl _) (by simp [hEn])
      rw [hb'] at hb; cases hb; exact hs
    · rw [ptrCellAt_eqB (storeMem_blocks_ne (by bomega)), ptrCellAt_eqB (hp₁.old _ (by rw [hEn]; bomega)), hEp]
    · rw [cellVal_storeMem' hcs₁, (sbLV_s_int hT).wrap (by simp [Fits])]; rfl
  have hk₀ : cellVal (storeMem M₁ (m.next + 2) 4 0) (m.next + 1) 4 true 4 = some ((8 - 0 : Nat) : Int) := by
    rw [cellVal_storeMem_ne (by bomega), cellVal_eqB (hp₁.old _ (by rw [hEn]; bomega)), hEk]; rfl
  refine exec_nullSeq (sb_loop (u := u) hT hok hD (fun E' M hF => ?_) 8 0 rfl _ _ hF₀ hk₀)
  -- `return s;`
  refine exec_nullSeq ?_
  have hret : pureVal ⟨L, sbBAct u m.next⟩ M (.mk (.conv .lvalue (.mk (.var (.local "s")) tU .lvalue
      (ps 25 10 185)) false false []) tU .rvalue (ps 25 10 185)) = some ((sumBytes v : Nat) : Int) :=
    pureVal_rdInt rfl (sbB_declVol (by simp)) (by simp [refBlock, sbB_s]) (access_tU hT) hF.cs
  refine exec_ret hret ?_
  -- The frame dies.
  have hsc : ∀ M' : Mem, M'.freeAll (Cont.seq [] (.endBlock (List.range' (m.next + 2) ["s"].length)
      (.endBlock (List.range' m.next 2) .stop))).scopes =
      (M'.freeAll (List.range' E'.next 1)).freeAll (List.range' m.next 2) := fun M' => by
    simp only [Cont.scopes, List.append_nil, freeAll_append, hF.enext, List.length_cons, List.length_nil]
  have hK := Keeps.frame hok.fresh hF.okE.fresh hF.pE hF.pM (Keeps.refl hF.ok.fresh)
  obtain ⟨pl, hpl⟩ := hF.ok.minv.consistent
  have hC := Keeps.frame_consistent hF.okE.fresh hF.pE hF.pM (Keeps.refl hF.ok.fresh) hpl
  refine hk _ M (sbBAct u m.next) rfl ?_ ?_
  · rw [hsc]; exact hK
  · rw [hsc]; exact hok.keeps hK ⟨_, hC⟩
end

/-! ### The call -/

section
variable {L : Linked} {E : EnvSpec} {u bs bw v : Nat} {log : List Event} {a : Act} {m : Mem}

theorem bindParams_sb (hT : L.target = Target.x86_64_linux) {pl : BlockId → Nat} {X : Nat} (hs : CallSlot m pl X) :
    BindParams L (Act.start u sbDecl sbBody) m sbBody.params.toList [.ptr (.blk bw 0 .whole), .int 8] (sbAct u m.next)
      (sbEntry L u m bw) (List.range' m.next 2) := by
  have := bindParams_args (sbArgs_fit hT bw) (a := Act.start u sbDecl sbBody) hs
  rwa [sbBody_names] at this

theorem bindParams_sb_inv (hT : L.target = Target.x86_64_linux) {a' : Act} {m' : Mem} {bs' : List BlockId}
    (h : BindParams L (Act.start u sbDecl sbBody) m sbBody.params.toList [.ptr (.blk bw 0 .whole), .int 8] a' m' bs') :
    bs' = List.range' m.next 2 ∧ a' = sbAct u m.next ∧ m' = sbEntry L u m bw := by
  have := bindParams_args_inv (sbArgs_fit hT bw) h
  rwa [sbBody_names] at this

/-- **A ready call of `sum_bytes` has a step** into the body. -/
theorem callStep_sb (hL : SbLink L u) (ha : a.unit = u) {pl : BlockId → Nat} {X : Nat}
    (hs : CallSlot m pl X) (hI : SbInv u bs bw v m) {r : RExpr} {c : ExprCont} {k : Cont}
    {stk : List Frame} {fn : Ast.Expr} {args : Array Ast.Expr} {gen : Bool} {ty : QualType} {kids : List RExpr}
    {x e' : RExpr} {fps : List Footprint} (hplug : Plug r (.op (.call fn args sbFty gen) ty kids) x e')
    (hv : valsOf kids = some (.ptr (.blk bs 0 .whole) :: [.ptr (.blk bw 0 .whole), .int 8], fps))
    (hfps : ∀ f ∈ fps, Reads f) (hty : args.toList.map (·.ty.ty) = [tPcUC.ty, .int .int]) :
    ∃ s, CallStep L E log r c k a stk m none s := by
  obtain ⟨e'', hp'⟩ := VerifiedCC.Logic.Plug.any hplug (.hole fps.flatten)
  obtain ⟨⟨blk, hblk, hal, hkd⟩, ⟨blkD, hbD, hokD⟩, -⟩ := hI
  have hc₁ : L.CompatTy a.unit u tPcUC.ty tPcUC.ty := by rw [ha]; exact hL.argCompatP
  have hc₂ : L.CompatTy a.unit u (.int .int) (.int .int) := by rw [ha]; exact hL.argCompatI
  refine ⟨_, .internal hp' hv (noConflict_reads hfps) rfl hblk hal hkd hL.defnSb sbDecl_variadic
    (by rw [ha, sbDecl_type]; exact hL.compatSb) ?_ ?_ sbBody_hasVolParam rfl (bindParams_sb hL.target hs)⟩
  · rw [hty, sbBody_incoming]
    exact .cons (.inl hc₁) (.cons (.inl hc₂) .nil)
  · intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · simpa [Passable, Val.Indet, Mem.norm, LivePtr, Mem.isAlive, hbD] using hokD.2.1
    · simp [Passable, Val.Indet]

variable [E.PreTrue]

/-- **A call of `sum_bytes(w.b, 8)` returns `sumBytes v`**, as the
generic callee interface says (`CalleeSpec`). -/
theorem sbCallee (hL : SbLink L u) (log : List Event) (ha : a.unit = u) {es : Array Ast.Expr}
    (hty : es.toList.map (·.ty.ty) = [tPcUC.ty, .int .int]) :
    CalleeSpec L E log a (SbInv u bs bw v) bs es sbFty [.ptr (.blk bw 0 .whole), .int 8] (.int ((sumBytes v : Nat) : Int)) where
  internal hok hI hb := by
    obtain ⟨⟨blk', hb', -, hkd⟩, -⟩ := hI
    rw [hb] at hb'; cases hb'
    exact ⟨u, "sum_bytes", sbDecl, sbBody, hkd, hL.defnSb, sbDecl_variadic, sbBody_hasVolParam, rfl⟩
  step hok hI hp hargs := by
    obtain ⟨fps, hv, hfps⟩ := hargs.valsOf
    obtain ⟨pl, X, hs, -⟩ := CallSlot.of_memOK hok
    refine callStep_sb hL ha hs hI hp (fps := [] :: fps) (by simp [valsOf, hv]) ?_ hty
    intro f hf
    simp only [List.mem_cons] at hf
    rcases hf with rfl | hf
    · exact reads_nil
    · exact hfps f hf
  ret hok hI hb hkd hdef hbind hex hk := by
    obtain ⟨⟨blk', hb', -, hkd'⟩, hD⟩ := hI
    rw [hb] at hb'; cases hb'
    rw [hkd'] at hkd; cases hkd
    rw [hL.defnSb] at hdef; cases hdef
    obtain ⟨rfl, rfl, rfl⟩ := bindParams_sb_inv hL.target hbind
    refine sbSpec hL hok hD fun k m₂ a' hfn hk₂ hok₂ => ?_
    have hnr : ¬ L.NoreturnFn a'.fn := by rw [hfn]; exact sbDecl_noreturn L
    exact exec_retInternal (by rw [hfn]; rfl) (by simp [Passable, Val.Indet]) hnr hex fun fp e' hpr => hk _ fp e' hk₂ hok₂ hpr
end

end TrackerTheorems.Endian
