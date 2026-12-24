/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Bytes.FnFacts
import TrackerTheorems.Logic.PushedE
import TrackerTheorems.Logic.Internal
import TrackerTheorems.Writes

/-!
# `print_hex(v)` makes the calls of `putchar` for `hex8 v`

From its entry for a call with an `unsigned` argument `v`, every
execution of `print_hex`'s body makes the calls of `putchar` for the 8
hexadecimal digits of `v` (`Common.Writes (hex8 v)`, each answered as the
contract allows) and returns no value, the caller's memory kept but for
the record of the external calls (`KeepsE`), or the environment, in
control during a call of `putchar`, idles there or breaks its contract
(`ph_spec`). The loop is the generic hexadecimal loop (`hexLoop_spec`),
its invariant `PhInv`: the frame (the parameter's block `m.next` and
`k`'s, `m.next + 1`) pushed onto the caller's memory up to the
definitions bound, `k` holding the shift. A ready call `print_hex(x)`
makes a silent step into the body (`ph_callStep`), its only one
(`ph_callStep_inv`).
-/

namespace TrackerTheorems.Bytes

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic TrackerTheorems.Run
  TrackerTheorems.Common LeanCFrontend LeanCFrontend.Ast

/-! ### The definition's parts -/

/-- `print_hex`'s parameter `v`. -/
def phParam : Param := phBody.params[0]!

theorem phBody_params : phBody.params.toList = [phParam] := by rfl
theorem phBody_names : phBody.params.toList.map (·.var.name) = ["v"] := by rfl
theorem phBody_incoming : phBody.params.toList.map (·.incoming.ty.nonAtomic) = [.int .uint] := by rfl

theorem phParam_int {L : Linked} (hT : L.target = Target.x86_64_linux) : IntParam L.target phParam 4 false := by
  rw [hT]; exact IntParam.x86 rfl rfl rfl (by simp [x86Ints])

/-- `print_hex`'s activation, `v` in the block `b`. -/
abbrev phAct (u : Nat) (b : BlockId) : Act := bindFrom (Act.start u phDecl phBody) ["v"] b

/-- The memory at `print_hex`'s entry: one `unsigned` cell at `m.next`
holding `v`. -/
abbrev phEntry (L : Linked) (u : Nat) (m : Mem) (v : Nat) : Mem :=
  pushArgs (L.declTy u) m phBody.params.toList [.int (v : Int)]

/-- `print_hex`'s local `k`. -/
def kLV : LocalVar := ((Act.start 0 phDecl phBody).localVar "k").get!

theorem kLV_eq (u : Nat) (b : BlockId) : (phAct u b).localVar "k" = some kLV := by rfl
theorem kLV_type : kLV.type = tI := by rfl

/-- The activation of `print_hex`'s block: `k` in `b + 1`. -/
abbrev phBAct (u : Nat) (b : BlockId) : Act := (phAct u b).bind "k" (b + 1)

theorem phBAct_k (u : Nat) (b : BlockId) : (phBAct u b).locals "k" = some (b + 1) := by simp [Act.bind]
theorem phBAct_v (u : Nat) (b : BlockId) : (phBAct u b).locals "v" = some b := by simp [Act.bind, bindFrom]
theorem phBAct_localVar (u : Nat) (b : BlockId) : (phBAct u b).localVar "k" = some kLV := by rfl

theorem hexVars_ph {L : Linked} (u : Nat) (b : BlockId) : HexVars L (phBAct u b) "v" "k" b (b + 1) where
  bi := phBAct_k u b
  bv := phBAct_v u b
  voli := rfl
  volv := rfl

/-- `k`'s block, allocated in `M`. -/
abbrev kAlloc (L : Linked) (u : Nat) (M : Mem) : Mem × BlockId :=
  M.alloc 4 (localAlign L.target (L.comps u) (L.enums u) kLV) (L.declTy u kLV.type)
    (.object true) .unit (regLikeIn phBody kLV)

section
variable {L : Linked} {u : Nat} (hT : L.target = Target.x86_64_linux)
include hT

theorem kAlloc_eq (M : Mem) :
    kAlloc L u M = M.alloc 4 4 (L.declTy u kLV.type) (.object true) .unit (regLikeIn phBody kLV) := by
  simp only [kAlloc, kLV_type]
  rw [hT]; rfl

theorem allocLocals_ph {b : BlockId} {M : Mem} (hpl : ∃ pl, Consistent (kAlloc L u M).1 pl) :
    AllocLocals L (phAct u b) M ["k"] ((phAct u b).bind "k" M.next) (kAlloc L u M).1 [M.next] := by
  have h : AllocLocals L (phAct u b) M ["k"] ((phAct u b).bind "k" (kAlloc L u M).2) (kAlloc L u M).1
      [(kAlloc L u M).2] :=
    AllocLocals.cons (kLV_eq u b) (by rw [kLV_type, hT]; rfl) hpl .nil
  have e : (kAlloc L u M).2 = M.next := by simp [Mem.alloc]
  rwa [e] at h

theorem kAlloc_cellAt (M : Mem) : CellAt (kAlloc L u M).1 M.next 4 4 := by
  rw [kAlloc_eq hT]
  exact cellAt_alloc (by decide) (by decide) (by decide) (by decide) (tyVolFree_declared rfl rfl)
    (tyConstFree_declared rfl rfl)
end

/-! ### What the proof assumes -/

/-- **What the proof of `print_hex` assumes of the link and the
environment**: unit `u` declares `hex` as the source does and defines
`print_hex`, whose block is `bp`; `putchar` resolves to `bc`, with its
contract, and some definition of `putchar` agrees with the calls; `hex`
resolves to `bh`. -/
structure PhLink (L : Linked) (E : EnvSpec) (u bp bc bh : Nat) : Prop where
  hex : HexLink L E u bc bh
  defn : L.funDefIn u "print_hex" = some (phDecl, phBody)
  compat : L.CompatTy u u (.function phDecl.type) (.function phFty)
  argCompat : L.CompatTy u u (.int .uint) (.int .uint)
  resolve : L.resolve u "print_hex" = some bp

/-- **The blocks `print_hex` uses**, alive: its own, `putchar`'s, and
`hex`'s, holding the digits. -/
def PhBlocks (u bp bc bh : Nat) (m : Mem) : Prop :=
  (∃ blk, m.blocks bp = some blk ∧ blk.alive = true ∧ blk.kind = .function (some u) "print_hex") ∧
    (∃ blk, m.blocks bc = some blk ∧ blk.alive = true ∧ blk.kind = .function none "putchar") ∧ hxTable bh m

theorem PhBlocks.of_old {u bp bc bh : Nat} {m M : Mem} (h : PhBlocks u bp bc bh m) (hf : VerifiedCC.Logic.Mem.Fresh m)
    (ho : ∀ b, b < m.next → M.blocks b = m.blocks b) : PhBlocks u bp bc bh M := by
  have hlt : ∀ {b blk}, m.blocks b = some blk → b < m.next := fun hb =>
    Nat.lt_of_not_le fun h' => by rw [hf _ h'] at hb; cases hb
  obtain ⟨⟨blk, hb₁, ha, hk⟩, ⟨blk', hb₂, ha', hk'⟩, ht⟩ := h
  have ⟨blk'', hb₃, _⟩ := ht
  exact ⟨⟨blk, by rw [ho _ (hlt hb₁), hb₁], ha, hk⟩, ⟨blk', by rw [ho _ (hlt hb₂), hb₂], ha', hk'⟩,
    ht.of_blocks (ho _ (hlt hb₃))⟩

theorem PhBlocks.keeps {u bp bc bh : Nat} {m m₂ : Mem} (h : PhBlocks u bp bc bh m) (hk : KeepsE m m₂)
    (hf : VerifiedCC.Logic.Mem.Fresh m) : PhBlocks u bp bc bh m₂ :=
  h.of_old hf fun b hb => by
    have := hk.cellVal hb; unfold KeepsE at hk; exact (show Keeps _ _ from hk).old b hb

/-! ### The loop's invariant -/

/-- **The memory of `print_hex`'s loop after `j` passes**: sound, with
no definition of `putchar` but one the calls fix; the frame pushed onto
the entry memory up to the definitions bound; `k` holding the shift, its
block live and private. -/
structure PhInv (L : Linked) (E : EnvSpec) (u : Nat) (m : Mem) (v j : Nat) (M : Mem) : Prop where
  ok : MemOK M
  ext : ExtInv L E u pcFty M
  pe : PushedE (phEntry L u m v) M 1
  ci : cellVal M (m.next + 1) 4 true 4 = some (hexI 8 j)
  iblk : ∃ blk, M.blocks (m.next + 1) = some blk ∧ blk.alive = true ∧ blk.shared = false

/-- The facts of the entry memory the proof uses. -/
structure PhEntryOK (L : Linked) (u : Nat) (m : Mem) (v : Nat) : Prop where
  pushed : Pushed m (phEntry L u m v) 1
  cv : cellVal (phEntry L u m v) m.next 4 false 4 = some (v : Int)
  vblk : ∃ blk, (phEntry L u m v).blocks m.next = some blk ∧ blk.alive = true

section
variable {L : Linked} {E : EnvSpec} {u : Nat} {m : Mem} {v j : Nat} {M : Mem}

theorem PhInv.old (h : PhInv L E u m v j M) (he : PhEntryOK L u m v) {b : BlockId} (hb : b < m.next) :
    M.blocks b = m.blocks b := by
  rw [h.pe.old (b := b) (by rw [he.pushed.next]; bomega), he.pushed.old b hb]

theorem PhInv.cv (h : PhInv L E u m v j M) (he : PhEntryOK L u m v) : cellVal M m.next 4 false 4 = some (v : Int) := by
  rw [← he.cv]; simp only [cellVal, h.pe.old (b := m.next) (by rw [he.pushed.next]; bomega)]

/-- A pass: the call of `putchar`, whose definition it may fix, then `k -= 4`. -/
theorem PhInv.step (h : PhInv L E u m v j M) (he : PhEntryOK L u m v) {hh : Nat} {t : FunType} {knr : Bool} {x : Int}
    (hx : ExtCallOK L E M u "putchar" pcFty [.int .int] [.int x] hh t knr) (hj : j < 8) :
    PhInv L E u m v (j + 1) (storeMem (M.recordExt "putchar" hh ⟨u, pcFty, [.int .int], [.int x]⟩) (m.next + 1) 4 (hexI 8 (j + 1))) where
  ok := (h.ok.recordExt _ _ _).storeMem
    (fun blk hb => by
      obtain ⟨blk', hb', -, hs⟩ := h.iblk; change M.blocks _ = _ at hb; rw [hb'] at hb; cases hb; exact hs) _ _
  ext := (ExtInv.recordExt rfl hx).of_ext storeMem_extCalls'
  pe := (h.pe.recordExt _ _ _).store (by rw [he.pushed.next]; exact Nat.le_refl _) _ _
  ci := by
    rw [cellVal_storeMem' (cellAt_of_cellVal (m := M.recordExt "putchar" hh ⟨u, pcFty, [.int .int], [.int x]⟩) h.ci)]
    rw [wrapInt_signed (by simp only [hexI]; omega) (by simp only [hexI]; omega) (by decide)]
  iblk := by
    obtain ⟨blk, hb, ha, hs⟩ := h.iblk
    obtain ⟨blk', hb', ha', hs'⟩ := storeMem_flags (m := M.recordExt "putchar" hh _) hb 4 (hexI 8 (j + 1))
    exact ⟨blk', hb', ha'.trans ha, hs'.trans hs⟩
end

/-! ### The body -/

section
variable {L : Linked} {E : EnvSpec} {u bp bc bh : Nat}

theorem phEntryOK {m : Mem} {v : Nat} (hT : L.target = Target.x86_64_linux) (hv : v < 2 ^ 32) :
    PhEntryOK L u m v := by
  have hargs : ArgsFit L.target phBody.params.toList [.int (v : Int)] := by
    rw [phBody_params]; exact .int (phParam_int hT) (fits_unsigned (by simpa using hv)) .nil
  refine ⟨pushArgs_pushed hargs m, ?_, ?_⟩
  · have := pushArgs_cell (dt := L.declTy u) hargs m 0 (by simp) rfl (n := 4) (sg := false) (phParam_int hT)
    simpa using this
  · simp [phEntry, phBody_params, pushArgs, pushVal, pushCell, storeMem, Mem.alloc, Mem.update, Mem.setBytes]

theorem phEntry_eq (m : Mem) (v : Nat) : phEntry L u m v = pushCell m 4 (L.declTy u phParam.var.type) (v : Int) := by
  simp only [phEntry, phBody_params, pushArgs, pushVal]; rfl

theorem hex8_text (v : Nat) : [] ++ hexText (hexShifts 8) v ++ [] = hex8 v := by
  rw [hex8, hexShifts_eight]; simp

/-- **`print_hex`'s body makes the calls of `putchar` for `hex8 v`**
(module documentation). -/
theorem ph_spec (hL : PhLink L E u bp bc bh) {P : List Event → Prop} {W Q : State × List Event → Prop}
    (hW : ∀ c, PutW c → W c) (v : Nat) (hv : v < 2 ^ 32) (m : Mem) (log : List Event) (stk : List Frame)
    (hok : MemOK m) (hext : ExtInv L E u pcFty m) (hblk : PhBlocks u bp bc bh m)
    (hP : ∀ p, WritesPre (hex8 v) p → P (log ++ p))
    (hk : ∀ evs m₂ (a' : Act), Writes (hex8 v) evs → a'.fn = phDecl → KeepsE m m₂ → MemOK m₂ →
      ExtInv L E u pcFty m₂ → Reach (openLTS L E) (fun c => P c.2) W Q (.ret .void .stop a' stk m₂, log ++ evs)) :
    Reach (openLTS L E) (fun c => P c.2) W Q
      (.stmt phBody.body (.endBlock (List.range' m.next 1) .stop) (phAct u m.next) stk (phEntry L u m v), log) := by
  have hH := hL.hex
  have hT := hH.target
  obtain ⟨lz, gnT, gT, lc, ls, ld, d, e, f, hbody⟩ := phBody_body
  rw [hbody]
  have he := phEntryOK (L := L) (u := u) (m := m) hT hv
  have hnE : (phEntry L u m v).next = m.next + 1 := by rw [he.pushed.next]
  have hokE : MemOK (phEntry L u m v) := by
    rw [phEntry_eq]
    exact (hok.alloc (by decide) (by decide)).storeMem (fun blk hb => by
      simp [Mem.alloc, Mem.update] at hb; rw [← hb]) 4 _
  have hextE : ExtInv L E u pcFty (phEntry L u m v) := hext.of_ext he.pushed.ext
  have hP₀ : P log := by simpa using hP [] ⟨[], hex8 v, [], rfl, .nil, .inl rfl⟩
  -- The block: `k` allocated.
  have hok₁ : MemOK (kAlloc L u (phEntry L u m v)).1 := by
    rw [kAlloc_eq hT]; exact hokE.alloc (by decide) (by decide)
  refine reach_of_rule (exec_block (allocLocals_ph hT (b := m.next) hok₁.minv.consistent)) hP₀ ?_
  rw [hnE]
  refine reach_of_rule exec_nullSeq hP₀ ?_
  -- `int k;`
  refine Exec.reach (exec_initNone_post (phBAct_k u m.next) (phBAct_localVar u m.next)
    (by rw [kLV_type]; rfl) (by rw [kLV_type, hT]; rfl)) hP₀ ?_
  rintro _ ⟨M₂, hr, rfl⟩
  have hpe₁ : PushedE (phEntry L u m v) (kAlloc L u (phEntry L u m v)).1 1 := by
    rw [kAlloc_eq hT]; exact PushedE.of_pushed ((Pushed.refl _).alloc _ _ _ _ _ _)
  have hpe₂ : PushedE (phEntry L u m v) M₂ 1 := hpe₁.resetOf (by rw [hnE]; exact Nat.le_refl _) hr
  have hblk₁ : ∃ blk, (kAlloc L u (phEntry L u m v)).1.blocks (m.next + 1) = some blk ∧ blk.alive = true ∧
      blk.shared = false := by
    rw [kAlloc_eq hT, ← hnE]; simp [Mem.alloc, Mem.update]
  obtain ⟨blk₁, hb₁, ha₁, hs₁⟩ := hblk₁
  have hok₂ : MemOK M₂ := hok₁.resetOf (fun blk hb => by rw [hb₁] at hb; cases hb; exact hs₁) hr
  have hext₂ : ExtInv L E u pcFty M₂ := hextE.of_ext (by rw [resetOf_extCalls hr]; rfl)
  obtain ⟨blk₂, hb₂, ha₂, hs₂⟩ := resetOf_flags hr hb₁
  have hcell₂ : CellAt M₂ (m.next + 1) 4 4 := resetOf_cellAt hr (by rw [← hnE]; exact kAlloc_cellAt hT _)
  -- `k = 28;`
  refine reach_of_rule exec_nullSeq hP₀ ?_
  refine reach_of_rule (fun h => exec_block_nil (exec_nullSeq
    (exec_assignStmt (v := 28) ⟨⟨.local "k", tI, lz[0]!, rfl, phBAct_k u m.next, rfl, rfl, access_tI hT⟩, hcell₂, rfl⟩
      (exec_nullSeq h)))) hP₀ ?_
  -- The loop.
  have hi₀ : PhInv L E u m v 0 (storeMem M₂ (m.next + 1) 4 28) := {
    ok := hok₂.storeMem (fun blk hb => by rw [hb₂] at hb; cases hb; rw [hs₂, hs₁]) _ _
    ext := hext₂.of_ext storeMem_extCalls'
    pe := hpe₂.store (by rw [hnE]; exact Nat.le_refl _) _ _
    ci := by
      rw [cellVal_storeMem' hcell₂]
      rw [wrapInt_signed (by decide) (by decide) (by decide)]; rfl
    iblk := by
      obtain ⟨blk₃, hb₃, ha₃, hs₃⟩ := storeMem_flags hb₂ 4 28
      exact ⟨blk₃, hb₃, ha₃.trans (ha₂.trans ha₁), hs₃.trans (hs₂.trans hs₁)⟩ }
  have hfacts : ∀ j M, PhInv L E u m v j M → HexFacts L E u bc bh m.next (m.next + 1) 8 v j M := by
    intro j M hi
    obtain ⟨-, hpc, htab⟩ := hblk.of_old hok.fresh fun b hb => hi.old he hb
    exact ⟨hi.ok, hi.ext, hi.ci, hi.cv he, hpc, htab⟩
  rw [show log = log ++ ([] : List Event) from (List.append_nil _).symm]
  refine hexLoop_spec hH hW rfl rfl (hexVars_ph u m.next) (n := 8) (v := v) (by decide) (PhInv L E u m v) hfacts
    (fun j M hh t knr y hj hi hx => hi.step he hx hj) log (pre := []) (rest := [])
    (fun p hp => hP p (by rw [← hex8_text]; exact hp)) (fun evs M hw hi => ?_) 8 0 rfl _ []
    hi₀ (by simpa [hexPreN] using Writes.nil)
  -- The end: the frame's blocks die.
  have hw' : Writes (hex8 v) evs := by rw [← hex8_text]; exact hw
  have hPe : P (log ++ evs) := hP evs (WritesPre.done hw')
  refine reach_of_rule (fun h => exec_nullSeqEnd (exec_nullEnd (exec_nullSeqEnd (exec_nullEnd (exec_nullEnd
    (only_nullStop.exec h)))))) hPe ?_
  obtain ⟨blki, hbi, hai, -⟩ := hi.iblk
  obtain ⟨blkv, hbv, hav⟩ := he.vblk
  have hbv' : (M.freeAll [m.next + 1]).blocks m.next = some blkv := by
    have : M.blocks m.next = some blkv := by rw [hi.pe.old (by rw [hnE]; bomega), hbv]
    simp [Mem.freeAll, hbi, Mem.free, Mem.update, this]
  have hkp := KeepsE.frame hok.fresh hokE.fresh he.pushed hi.pe hi.ok.fresh
  rw [hnE] at hkp
  exact hk evs _ _ hw' rfl hkp ((hi.ok.freeAll_one hbi hai).freeAll_one hbv' hav)
    (hi.ext.of_ext (by simp only [extCalls_freeAll]))
end

/-! ### A call of `print_hex` -/

section
variable {L : Linked} {E : EnvSpec} {u bp bc bh : Nat} {log : List Event} {a : Act} {m : Mem} {t : QualType}
  {lv : SrcPos} {pT : QualType} {lf : SrcPos} {e : Ast.Expr} {x : Nat} {fpa : Footprint} {c : ExprCont}
  {kk : Cont} {stk : List Frame}

/-- The ready call of `print_hex`. -/
abbrev phReady (t : QualType) (lv : SrcPos) (pT : QualType) (lf : SrcPos) (e : Ast.Expr) (bp : BlockId) (x : Int)
    (fpa : Footprint) : RExpr :=
  ready1 (.global "print_hex" none) t lv pT lf e phFty false tVoid bp x fpa

theorem phArgs_fit (hT : L.target = Target.x86_64_linux) (hx : x < 2 ^ 32) :
    ArgsFit L.target phBody.params.toList [.int (x : Int)] := by
  rw [phBody_params]
  exact .int (phParam_int hT) (fits_unsigned hx) .nil

theorem bindParams_ph (hT : L.target = Target.x86_64_linux) (hx : x < 2 ^ 32) {pl : BlockId → Nat} {X : Nat}
    (hs : CallSlot m pl X) :
    BindParams L (Act.start u phDecl phBody) m phBody.params.toList [Val.int (x : Int)] (phAct u m.next)
      (phEntry L u m x) (List.range' m.next 1) := by
  have := bindParams_args (phArgs_fit hT hx) (a := Act.start u phDecl phBody) hs
  rwa [phBody_names] at this

theorem ph_callsInternal (hL : PhLink L E u bp bc bh) (hb : PhBlocks u bp bc bh m) {y : Int} :
    CallsInternal L m (phReady t lv pT lf e bp y fpa) := by
  intro fn args fty gen ty kids x' e' p vs fps b blk hplug hv hn hb'
  obtain ⟨⟨blk₀, hb₀, -, hk₀⟩, -⟩ := hb
  rcases ready1_plug hplug with ⟨he, -⟩ | ⟨w, fp, he⟩ <;> cases he
  simp [valsOf] at hv; obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hv
  simp [Mem.norm] at hn; subst hn
  rw [hb₀] at hb'; cases hb'
  exact ⟨u, "print_hex", phDecl, phBody, hk₀, hL.defn, phDecl_variadic, phBody_hasVolParam, rfl⟩

/-- **The call of `print_hex`** enters its body, in the frame `ph_spec`
starts from. -/
theorem ph_callStep (hL : PhLink L E u bp bc bh) (hu : a.unit = u) (hok : MemOK m) (hb : PhBlocks u bp bc bh m)
    (he : e.ty.ty = .int .uint) (hx : x < 2 ^ 32) (hfa : Reads fpa) :
    CallStep L E log (phReady t lv pT lf e bp x fpa) c kk a stk m none
      (.stmt phBody.body (.endBlock (List.range' m.next 1) .stop) (phAct u m.next)
        (.internal (.hole [[], fpa].flatten) c kk a :: stk) (phEntry L u m x)) := by
  obtain ⟨⟨blk, hblk, hal, hkd⟩, -⟩ := hb
  obtain ⟨pl, X, hs, -⟩ := CallSlot.of_memOK hok
  refine .internal .here rfl (noConflict_reads (by simp; exact ⟨reads_nil, hfa⟩)) rfl hblk hal hkd hL.defn
    phDecl_variadic (by rw [hu, phDecl_type]; exact phDecl_type ▸ hL.compat) ?_
    (fun v hv => by simp at hv; subst hv; simp [Passable, Val.Indet]) phBody_hasVolParam rfl
    (bindParams_ph hL.hex.target hx hs)
  rw [hu, phBody_incoming]
  simp only [List.map, he]
  exact .cons (.inl hL.argCompat) .nil

/-- The call step of `print_hex` is the one `ph_callStep` makes. -/
theorem ph_callStep_inv (hL : PhLink L E u bp bc bh) (hb : PhBlocks u bp bc bh m) (hx : x < 2 ^ 32)
    {s : State} (hs : CallStep L E log (phReady t lv pT lf e bp x fpa) c kk a stk m none s) :
    s = .stmt phBody.body (.endBlock (List.range' m.next 1) .stop) (phAct u m.next)
        (.internal (.hole [[], fpa].flatten) c kk a :: stk) (phEntry L u m x) := by
  obtain ⟨-, fn, args, fty, gen, ty, kids, e', p, vs, fps, b', blk, u', sym, d, body, a', m'', bs, hplug, hv,
    hnorm, hb', hkd, hdef, hbind, rfl⟩ := callStep_internal (ph_callsInternal hL hb) hs
  obtain ⟨⟨blk₀, hb₀, -, hk₀⟩, -⟩ := hb
  rcases ready1_plug hplug with ⟨he, rfl⟩ | ⟨w, fp, he⟩ <;> cases he
  simp [valsOf] at hv; obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hv
  simp [Mem.norm] at hnorm; subst hnorm
  rw [hb₀] at hb'; cases hb'
  rw [hk₀] at hkd; cases hkd
  rw [hL.defn] at hdef; cases hdef
  have := bindParams_args_inv (phArgs_fit hL.hex.target hx) hbind
  rw [phBody_names] at this
  obtain ⟨rfl, rfl, rfl⟩ := this
  rfl
end

end TrackerTheorems.Bytes
