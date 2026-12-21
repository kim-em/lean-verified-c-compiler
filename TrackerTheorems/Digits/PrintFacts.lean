/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Digits.Next
import TrackerTheorems.Digits.Frame
import TrackerTheorems.Decimal
import TrackerTheorems.Logic.Internal
import VerifiedCCLogic.Arrays
import VerifiedCCLogic.SubVals

/-!
# Facts about `print_ulong`

Its activation and its entry memory for a call `print_ulong(v)`
(`puEntry`), the call itself (`pu_callStep`), the values of its pure
expressions, the layout of `buf` (its decay, a byte of it), and the
text its second loop prints: the digits `dg (v / 10 ^ i)` the first
wrote, last first, which are `v` in decimal (`decimal_pr`).
-/

namespace TrackerTheorems.Digits

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic TrackerTheorems.Run
  TrackerTheorems.Common LeanCFrontend LeanCFrontend.Ast

/-! ### The text -/

/-- **The characters of `pr v j`**: the decimal digits of `v / 10 ^ i`
for `i` from `j - 1` down to 0. -/
def pr (v : Nat) : Nat → List Char
  | 0 => []
  | j + 1 => ((v / 10 ^ j) % 10).digitChar :: pr v j

theorem pr_succ' (v : Nat) : ∀ j, pr v (j + 1) = pr (v / 10) j ++ [(v % 10).digitChar]
  | 0 => by simp [pr]
  | j + 1 => by
    rw [pr, pr_succ' v j, pr, Nat.div_div_eq_div_mul, ← Nat.pow_succ']
    rfl

/-- **The digits written are `v` in decimal**: `J` of them, the first
`J` with `v / 10 ^ J = 0`. -/
theorem decimal_pr : ∀ (J v : Nat), 0 < J → v / 10 ^ J = 0 → (J = 1 ∨ v / 10 ^ (J - 1) ≠ 0) → decimal v = pr v J
  | 0, _, h, _, _ => absurd h (by decide)
  | 1, v, _, h, _ => by
    have : v < 10 := by
      simp at h; omega
    rw [decimal_lt this]; simp [pr, Nat.mod_eq_of_lt this]
  | K + 2, v, _, h, h' => by
    have hne : v / 10 ^ (K + 1) ≠ 0 := by
      rcases h' with h' | h'
      · omega
      · simpa using h'
    have hge : 10 ≤ v := by
      refine Nat.le_of_not_lt fun hlt => hne (Nat.div_eq_of_lt ?_)
      have : 10 ≤ 10 ^ (K + 1) := Nat.le_self_pow (by omega) _
      omega
    rw [decimal_ge hge, pr_succ' v (K + 1), decimal_pr (K + 1) (v / 10) (by omega)]
    · rw [Nat.div_div_eq_div_mul, ← Nat.pow_succ']; exact h
    · right; rw [Nat.div_div_eq_div_mul, ← Nat.pow_succ']; simpa using hne

/-- A digit's code: `charArg` of `(q % 10).digitChar` is `dg q`. -/
theorem charArg_dg (q : Nat) : charArg ((q % 10).digitChar) = BitVec.ofInt 32 (dg q) :=
  charArg_digit (Nat.mod_lt _ (by decide))

/-- A number below `2 ^ 64` has fewer than 21 digits. -/
theorem lt_20_of_div {v j : Nat} (hv : v < 2 ^ 64) (h : v / 10 ^ j ≠ 0) : j < 20 := by
  refine Nat.lt_of_not_le fun hj => h (Nat.div_eq_of_lt ?_)
  have : 10 ^ 20 ≤ 10 ^ j := Nat.pow_le_pow_right (by decide) (by omega)
  have : (2 : Nat) ^ 64 < 10 ^ 20 := by decide
  omega

/-! ### The entry -/

/-- `print_ulong`'s activation, its parameter in the block `b`. -/
abbrev puAct (u : Nat) (b : BlockId) : Act := (Act.start u puDecl puBody).bind "v" b

/-- The memory at `print_ulong`'s entry from `m`: its parameter
allocated and holding `v`'s bytes. -/
abbrev puEntry (L : Linked) (u : Nat) (m : Mem) (v : Int) : Mem :=
  storeMem (paramAlloc L (Act.start u puDecl puBody) m puParam 8).1 m.next 8 v

section
variable {L : Linked} {u : Nat} {m : Mem} (hT : L.target = Target.x86_64_linux)
include hT

theorem pu_cellAt : CellAt (paramAlloc L (Act.start u puDecl puBody) m puParam 8).1 m.next 8 8 := by
  simp only [paramAlloc, puParam_type, puParam_align, volRanges_ulong hT]
  exact cellAt_alloc (by decide) (by decide) (by decide) (by decide)

theorem pu_cell {v : Int} (h0 : 0 ≤ v) (h1 : v < 2 ^ 64) :
    cellVal (puEntry L u m v) m.next 8 false 8 = some v := by
  rw [puEntry, cellVal_storeMem' (pu_cellAt hT)]
  simp [wrapInt]
  omega

theorem pu_entryVal {v : Int} (h0 : 0 ≤ v) (h1 : v < 2 ^ 64) :
    entryVal L.target puParam.incoming.ty puParam.var.type.ty (.int v) = .int v := by
  rw [puParam_incoming, puParam_type]
  show Val.int (convInt L.target .ulong v) = _
  rw [convInt_ulong hT h0 h1]

theorem bindParams_pu {v : Int} (h0 : 0 ≤ v) (h1 : v < 2 ^ 64)
    (hpl : ∃ pl, Mem.Consistent (paramAlloc L (Act.start u puDecl puBody) m puParam 8).1 pl) :
    BindParams L (Act.start u puDecl puBody) m puBody.params.toList [.int v] (puAct u m.next) (puEntry L u m v)
      [m.next] := by
  rw [puBody_params]
  have := bindParams_one_exists (by rw [puParam_type]; exact size_ulong hT) (by rw [puParam_type]; exact access_ulong hT)
    (pu_entryVal hT h0 h1) (pu_cellAt hT) hpl
  rwa [puParam_name] at this

theorem bindParams_pu_inv {v : Int} {a' : Act} {m'' : Mem} {bs : List BlockId} (h0 : 0 ≤ v)
    (h1 : v < 2 ^ 64) (h : BindParams L (Act.start u puDecl puBody) m puBody.params.toList [.int v] a' m'' bs) :
    bs = [m.next] ∧ a' = puAct u m.next ∧ m'' = puEntry L u m v := by
  rw [puBody_params] at h
  obtain ⟨rfl, rfl, rfl⟩ := bindParams_one h (by rw [puParam_type]; exact size_ulong hT)
    (by rw [puParam_type]; exact access_ulong hT) (pu_entryVal hT h0 h1) (pu_cellAt hT)
  exact ⟨rfl, by rw [puParam_name], rfl⟩
end

section
variable {L : Linked} {u : Nat} {m : Mem}

theorem pu_entry_blocks_ne (v : Int) {b : BlockId} (hb : b ≠ m.next) : (puEntry L u m v).blocks b = m.blocks b := by
  simp [puEntry, storeMem_blocks_ne hb, alloc_blocks_ne hb]

theorem pu_entry_next (v : Int) : (puEntry L u m v).next = m.next + 1 := by
  simp [puEntry, storeMem_next]

theorem pu_entry_extDefs (v : Int) : (puEntry L u m v).extDefs = m.extDefs := by
  simp only [puEntry, storeMem]; split <;> rfl

theorem pu_entry_block (v : Int) : ∃ blk, (puEntry L u m v).blocks m.next = some blk ∧ blk.alive = true := by
  simp [puEntry, storeMem, Mem.alloc, Mem.update, Mem.setBytes]

theorem memOK_puEntry (h : MemOK m) (v : Int) : MemOK (puEntry L u m v) := by
  have h₁ := h.alloc (size := 8) (align := puParam.var.align)
    (ty := L.declTy (Act.start u puDecl puBody).unit puParam.var.type) (vr := volRanges L.target (L.comps (Act.start u puDecl puBody).unit) 8 puParam.var.type)
    (kd := localKind puParam.var.type) (o := .unit) (rl := false) (by rw [puParam_align]; decide)
    (by rw [puParam_align]; decide)
  refine h₁.storeMem (fun blk hb => ?_) 8 v
  simp [Mem.alloc, Mem.update] at hb; rw [← hb]

/-- The caller's blocks are kept at the entry. -/
theorem gf_puEntry {bB bL bP : BlockId} (v : Int)
    (hG : ∀ b ∈ [bB, bL, bP], b < m.next) : GF bB bL bP m (puEntry L u m v) :=
  GF.of_old (by rw [pu_entry_next]; bomega) (fun b hb => pu_entry_blocks_ne v (by bomega)) hG
end

/-! ### The functions' blocks and the call -/

/-- The function blocks of `print_ulong`, `putchar` and `next_digit`,
alive. -/
def DBlocks (u bp bc bn : Nat) (m : Mem) : Prop :=
  (∃ blk, m.blocks bp = some blk ∧ blk.alive = true ∧ blk.kind = .function (some u) "print_ulong") ∧
    (∃ blk, m.blocks bc = some blk ∧ blk.alive = true ∧ blk.kind = .function none "putchar") ∧
    ∃ blk, m.blocks bn = some blk ∧ blk.alive = true ∧ blk.kind = .function (some u) "next_digit"

/-- The functions' blocks are none of the globals'. -/
theorem DBlocks.ne {u bp bc bn : Nat} {bB bL bP : BlockId} {m : Mem} (h : DBlocks u bp bc bn m)
    (hg : GCells bB bL bP m) : ∀ b ∈ [bp, bc, bn], b ≠ bB ∧ b ≠ bL ∧ b ≠ bP := by
  obtain ⟨⟨b₁, h₁, -, k₁⟩, ⟨b₂, h₂, -, k₂⟩, ⟨b₃, h₃, -, k₃⟩⟩ := h
  obtain ⟨⟨bl, hbl, hl⟩, ⟨bpp, hbp, hp⟩, ⟨bb, hbb, hb, -⟩, -, -⟩ := hg
  have hk : ∀ {c : BlockId} {blk blk' : Block} {s : Option Nat} {f : String}, m.blocks c = some blk →
      blk.kind = .function s f → ∀ {c'}, m.blocks c' = some blk' → blk'.kind = .object true → c ≠ c' := by
    intro c blk blk' s f h hk c' h' hk' e
    subst e; rw [h] at h'; cases h'; rw [hk] at hk'; cases hk'
  intro b hb
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl
  · exact ⟨hk h₁ k₁ hbb hb.2.2.1, hk h₁ k₁ hbl hl.2.2.1, hk h₁ k₁ hbp hp.2.2.1⟩
  · exact ⟨hk h₂ k₂ hbb hb.2.2.1, hk h₂ k₂ hbl hl.2.2.1, hk h₂ k₂ hbp hp.2.2.1⟩
  · exact ⟨hk h₃ k₃ hbb hb.2.2.1, hk h₃ k₃ hbl hl.2.2.1, hk h₃ k₃ hbp hp.2.2.1⟩

/-- The functions' blocks survive the globals' frame. -/
theorem DBlocks.gf {u bp bc bn : Nat} {bB bL bP : BlockId} {m M : Mem} (h : DBlocks u bp bc bn m)
    (hg : GCells bB bL bP m) (hf : VerifiedCC.Logic.Mem.Fresh m) (hF : GF bB bL bP m M) : DBlocks u bp bc bn M := by
  have hne := h.ne hg
  have hlt : ∀ {c : BlockId} {blk : Block}, m.blocks c = some blk → c < m.next := fun {c blk} hc =>
    Nat.lt_of_not_le fun hle => by rw [hf c hle] at hc; cases hc
  obtain ⟨⟨b₁, h₁, a₁, k₁⟩, ⟨b₂, h₂, a₂, k₂⟩, ⟨b₃, h₃, a₃, k₃⟩⟩ := h
  have e₁ := hne bp (by simp); have e₂ := hne bc (by simp); have e₃ := hne bn (by simp)
  exact ⟨⟨b₁, by rw [hF.old _ (hlt h₁) e₁.1 e₁.2.1 e₁.2.2, h₁], a₁, k₁⟩,
    ⟨b₂, by rw [hF.old _ (hlt h₂) e₂.1 e₂.2.1 e₂.2.2, h₂], a₂, k₂⟩,
    ⟨b₃, by rw [hF.old _ (hlt h₃) e₃.1 e₃.2.1 e₃.2.2, h₃], a₃, k₃⟩⟩

section
variable {L : Linked} {E : EnvSpec} {u bB bL bP bc bn bp : Nat} {log : List Event} {a : Act} {m : Mem}
  {t : QualType} {lv : SrcPos} {pT : QualType} {lf : SrcPos} {e : Ast.Expr} {x : Int} {fpa : Footprint}
  {c : ExprCont} {kk : Cont} {stk : List Frame}

/-- The ready call of `print_ulong`. -/
abbrev puReady (t : QualType) (lv : SrcPos) (pT : QualType) (lf : SrcPos) (e : Ast.Expr) (bp : BlockId) (x : Int)
    (fpa : Footprint) : RExpr :=
  ready1 (.global "print_ulong" none) t lv pT lf e puFty false tVoid bp x fpa

theorem pu_callsInternal (hL : DLink L E u bB bL bP bc bn bp) (hb : DBlocks u bp bc bn m) :
    CallsInternal L m (puReady t lv pT lf e bp x fpa) := by
  intro fn args fty gen ty kids x' e' p vs fps b blk hplug hv hn hb'
  obtain ⟨⟨blk₀, hb₀, -, hk₀⟩, -⟩ := hb
  rcases ready1_plug hplug with ⟨he, -⟩ | ⟨w, fp, he⟩ <;> cases he
  simp [valsOf] at hv; obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hv
  simp [Mem.norm] at hn; subst hn
  rw [hb₀] at hb'; cases hb'
  exact ⟨u, "print_ulong", puDecl, puBody, hk₀, hL.defPu, rfl, rfl⟩

/-- **The call of `print_ulong`** enters its body. -/
theorem pu_callStep (hL : DLink L E u bB bL bP bc bn bp) (hu : a.unit = u) (hok : MemOK m)
    (hb : DBlocks u bp bc bn m) (he : e.ty.ty = .int .ulong) (h0 : 0 ≤ x) (h1 : x < 2 ^ 64) (hfa : Reads fpa) :
    CallStep L E log (puReady t lv pT lf e bp x fpa) c kk a stk m none
      (.stmt puBody.body (.endBlock [m.next] .stop) (puAct u m.next)
        (.internal (.hole [[], fpa].flatten) c kk a :: stk) (puEntry L u m x)) := by
  obtain ⟨⟨blk, hblk, hal, hkd⟩, -⟩ := hb
  have hok₁ := (hok.alloc (size := 8) (align := puParam.var.align)
    (ty := L.declTy (Act.start u puDecl puBody).unit puParam.var.type) (vr := volRanges L.target (L.comps (Act.start u puDecl puBody).unit) 8 puParam.var.type)
    (kd := localKind puParam.var.type) (o := .unit) (rl := false) (by rw [puParam_align]; decide)
    (by rw [puParam_align]; decide))
  refine .internal .here rfl (noConflict_reads (by simp; exact ⟨reads_nil, hfa⟩)) rfl hblk hal hkd hL.defPu rfl
    (hu ▸ hL.compatPu) ?_ (fun v hv => by simp at hv; subst hv; simp [Passable, Val.Indet]) rfl
    (bindParams_pu hL.target h0 h1 hok₁.minv.consistent)
  rw [hu]
  simp only [List.map, he]
  exact .cons (.inl hL.argCompat) .nil

theorem pu_callStep_inv (hL : DLink L E u bB bL bP bc bn bp) (hb : DBlocks u bp bc bn m) (h0 : 0 ≤ x)
    (h1 : x < 2 ^ 64) {s : State} (hs : CallStep L E log (puReady t lv pT lf e bp x fpa) c kk a stk m none s) :
    s = .stmt puBody.body (.endBlock [m.next] .stop) (puAct u m.next)
        (.internal (.hole [[], fpa].flatten) c kk a :: stk) (puEntry L u m x) := by
  obtain ⟨-, fn, args, fty, gen, ty, kids, e', p, vs, fps, b', blk, u', sym, d, body, a', m'', bs, hplug, hv,
    hnorm, hb', hkd, hdef, hbind, rfl⟩ := callStep_internal (pu_callsInternal hL hb) hs
  obtain ⟨⟨blk₀, hb₀, -, hk₀⟩, -⟩ := hb
  rcases ready1_plug hplug with ⟨he, rfl⟩ | ⟨w, fp, he⟩ <;> cases he
  simp [valsOf] at hv; obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hv
  simp [Mem.norm] at hnorm; subst hnorm
  rw [hb₀] at hb'; cases hb'
  rw [hk₀] at hkd; cases hkd
  rw [hL.defPu] at hdef; cases hdef
  obtain ⟨rfl, rfl, rfl⟩ := bindParams_pu_inv hL.target h0 h1 hbind
  rfl
end

end TrackerTheorems.Digits
