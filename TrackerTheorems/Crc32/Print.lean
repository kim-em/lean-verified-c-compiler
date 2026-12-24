/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Crc32.Facts
import TrackerTheorems.Logic.PushedE
import TrackerTheorems.Logic.Internal
import TrackerTheorems.Logic.Observed

/-!
# `print_hex(v)` makes the calls of `putchar` for `v` in hexadecimal

From its entry for a call `print_hex(v)`, every execution of the body
makes the calls of `putchar` for the eight hexadecimal digits of `v`
(`hex8 v`), then for a newline (each answered as the contract allows,
`Common.Writes`), and returns, or the environment, in control during a
call of `putchar`, idles there for ever or breaks its contract; on a
return, the caller's memory kept but for its external-definition map
(`KeepsE`; `ph_spec`). The loop is the hexadecimal printer's of
`TrackerTheorems/Logic/HexLoop.lean` (`hexLoop_spec`, with `n = 8`), its
invariant `PhInv`. A ready call of `print_hex` enters the body
(`ph_callStep`), and so makes those calls (`reach_phReady`).
-/

namespace TrackerTheorems.Crc32

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic TrackerTheorems.Run
  TrackerTheorems.Common LeanCFrontend LeanCFrontend.Ast

/-- `putchar`'s block, live, the environment's. -/
abbrev PcBlock (bc : BlockId) (m : Mem) : Prop :=
  ∃ blk, m.blocks bc = some blk ∧ blk.alive = true ∧ blk.kind = .function none "putchar"

/-- `print_hex`'s block, live, of unit `u`. -/
abbrev PhBlock (u bp : Nat) (m : Mem) : Prop :=
  ∃ blk, m.blocks bp = some blk ∧ blk.alive = true ∧ blk.kind = .function (some u) "print_hex"

/-- The text `print_hex(v)` passes to `putchar`. -/
abbrev phText (v : Nat) : List Char := hex8 v ++ ['\n']

theorem phText_eq (v : Nat) : [] ++ hexText (hexShifts 8) v ++ ['\n'] = phText v := by
  rw [phText, hex8, hexShifts_eight]; rfl

theorem charArg_nl : charArg '\n' = BitVec.ofInt 32 10 := by decide

/-! ### The activation and the entry -/

/-- `print_hex`'s activation at entry, its parameter `v` in the block `b`. -/
abbrev phPA (u : Nat) (b : BlockId) : Act := bindFrom (Act.start u phDecl phBody) ["v"] b

/-- The activation of `print_hex`'s block: `k` in `b + 1`. -/
abbrev phA (u : Nat) (b : BlockId) : Act := bindFrom (phPA u b) ["k"] (b + 1)

/-- `print_hex`'s local `k`. -/
def phLVk : LocalVar := ((Act.start 0 phDecl phBody).localVar "k").get!

/-- The memory at `print_hex`'s entry from the caller's `m`. -/
abbrev phEntry (L : Linked) (u : Nat) (m : Mem) (v : Nat) : Mem :=
  pushArgs (L.declTy u) m phBody.params.toList [.int (v : Int)]

section
variable {L : Linked} {u : Nat} {b : BlockId}

theorem phPA_k : (phPA u b).localVar "k" = some phLVk := rfl
theorem phA_k : (phA u b).localVar "k" = some phLVk := rfl
theorem phLVk_int (hT : L.target = Target.x86_64_linux) : IntVar L.target phLVk 4 true := by
  rw [hT]; exact IntVar.x86 rfl rfl (by simp [x86Ints])

theorem phA_vars : HexVars L (phA u b) "v" "k" b (b + 1) where
  bi := by simp [refBlock, Act.bind, bindFrom]
  bv := by simp [refBlock, Act.bind, bindFrom]
  voli := rfl
  volv := rfl

theorem phArgs_fit (hT : L.target = Target.x86_64_linux) {v : Nat} (hv : v < 2 ^ 32) :
    ArgsFit L.target phBody.params.toList [.int (v : Int)] := by
  rw [phBody_params]
  exact .int (phParam_int hT) (fits_unsigned (by simpa using hv)) .nil

theorem phEntry_facts (hT : L.target = Target.x86_64_linux) (m : Mem) {v : Nat} (hv : v < 2 ^ 32) :
    Pushed m (phEntry L u m v) 1 ∧ (phEntry L u m v).next = m.next + 1 ∧
      cellVal (phEntry L u m v) m.next 4 false 4 = some (v : Int) := by
  have hf := phArgs_fit hT hv
  refine ⟨pushArgs_pushed hf m, pushArgs_next hf m, ?_⟩
  have hf' : ArgsFit L.target [phParam] [.int (v : Int)] := phBody_params ▸ hf
  have := pushArgs_cell (dt := L.declTy u) hf' m 0 (by simp) (x := (v : Int)) rfl (n := 4) (sg := false)
    (phParam_int hT)
  simp only [phEntry, phBody_params]
  simpa using this
end

/-! ### The loop's invariant -/

/-- **The memory of `print_hex`'s loop after `j` passes**, for the call
`print_hex(v)` from `m`: sound, with no definition of `putchar` fixed
but one the calls may fix; `k`'s block pushed onto the entry memory
(definitions bound set aside, `PushedE`); `k` holding `hexI 8 j`, `v`
holding `v`; `putchar`'s block live and `hex`'s holding the digits. -/
structure PhInv (L : Linked) (E : EnvSpec) (u : Nat) (I : Ids) (m : Mem) (v j : Nat) (M : Mem) : Prop where
  ok : MemOK M
  ext : ExtInv L E u pcFty M
  pushed : PushedE (phEntry L u m v) M 1
  ck : cellVal M (m.next + 1) 4 true 4 = some (hexI 8 j)
  cv : cellVal M m.next 4 false 4 = some (v : Int)
  pc : PcBlock I.pc M
  table : hxTable I.hex M

theorem PushedE.priv {m M : Mem} {k : Nat} (h : PushedE m M k) {c : BlockId} (h1 : m.next ≤ c) (h2 : c < m.next + k) :
    ∀ blk, M.blocks c = some blk → blk.shared = false := by
  intro blk hb
  obtain ⟨blk', hb', hs, -⟩ := Pushed.new h c h1 h2
  simp only at hb'
  rw [hb] at hb'; cases hb'; exact hs

section
variable {L : Linked} {E : EnvSpec} {u : Nat} {I : Ids}

/-- **`print_hex`'s body makes the calls of `putchar` for `phText v`**
(module documentation): from its entry for a call in `m` (sound, with
no definition of `putchar` fixed but one the calls may fix, `putchar`'s
block live and `hex`'s holding the digits), with the traces of those
calls in progress allowed (`P`), and every state waiting in a call of
`putchar` allowed (`W`), every execution reaches the return, the calls
made, `m` kept but for its external-definition map, or ends allowed. -/
theorem ph_spec (hL : CLink L E u I) {P : List Event → Prop} {W Q : State × List Event → Prop}
    (hW : ∀ c, PutW c → W c) (v : Nat) (hv : v < 2 ^ 32) (m : Mem) (log : List Event) (stk : List Frame)
    (hok : MemOK m) (hext : ExtInv L E u pcFty m) (hpc : PcBlock I.pc m) (htb : hxTable I.hex m)
    (hP : ∀ p, WritesPre (phText v) p → P (log ++ p))
    (hk : ∀ evs m₂, Writes (phText v) evs → KeepsE m m₂ → MemOK m₂ → ExtInv L E u pcFty m₂ →
      Reach (openLTS L E) (fun c => P c.2) W Q (.ret .void .stop (phA u m.next) stk m₂, log ++ evs)) :
    Reach (openLTS L E) (fun c => P c.2) W Q
      (.stmt phBody.body (.endBlock (List.range' m.next 1) .stop) (phPA u m.next) stk (phEntry L u m v), log) := by
  haveI := hL.pre
  have hT := hL.target
  obtain ⟨d₀, hd₀⟩ := hL.d₀
  obtain ⟨hE, hEn, hEv⟩ := phEntry_facts (u := u) hT m hv
  have hokE : MemOK (phEntry L u m v) := MemOK.pushArgs (phArgs_fit hT hv) hok
  have hfr : ∀ {c blk}, m.blocks c = some blk → c < m.next := fun h =>
    Nat.lt_of_not_le fun h' => by rw [hok.fresh _ h'] at h; cases h
  have hbc : I.pc < m.next := by obtain ⟨blk, hb, -⟩ := hpc; exact hfr hb
  have hbh : I.hex < m.next := by obtain ⟨blk, hb, -⟩ := htb; exact hfr hb
  obtain ⟨l₁, l₂, l₃, gnT, gT, lc, ls, ld, d, e, f, nT, nP, n₁, n₂, n₃, n₄, hbody⟩ := phBody_body
  rw [hbody]
  have hP₀ : P log := by simpa using hP [] ⟨[], phText v, [], rfl, .nil, .inl rfl⟩
  have hloc : ∀ x ∈ ["k"], ∃ lv n al, (phPA u m.next).localVar x = some lv ∧
      LocalObj L.target (L.comps (phPA u m.next).unit) (L.enums (phPA u m.next).unit) lv n al := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact ⟨_, 4, 4, phPA_k, (phLVk_int hT).obj.local _ _⟩
  obtain ⟨M₁, hal, hp₁, hc₁, hok₁⟩ := allocLocals_memOK hloc hokE
  rw [hEn] at hal hc₁
  refine reach_of_rule (exec_block hal) hP₀ ?_
  have hck₁ : CellAt M₁ (m.next + 1) 4 4 := by simpa using hc₁ 0 (by decide) phPA_k ((phLVk_int hT).obj.local _ _)
  have hpE₁ : PushedE (phEntry L u m v) M₁ 1 := PushedE.of_pushed hp₁
  -- `int k;`
  refine reach_of_rule exec_nullSeq hP₀ ?_
  refine Exec.reach (exec_initNone_post (n := 4) (by simp [Act.bind, bindFrom] : (phA u m.next).locals "k" = some (m.next + 1))
    phA_k rfl (by rw [hT]; rfl)) hP₀ ?_
  rintro _ ⟨R, hR, rfl⟩
  have hpR := PushedE.resetOf hpE₁ (b := m.next + 1) (by rw [hEn]; exact Nat.le_refl _) hR
  have hokR := hok₁.resetOf (PushedE.priv hpE₁ (c := m.next + 1) (by rw [hEn]; exact Nat.le_refl _) (by rw [hEn]; bomega)) hR
  have hckR : CellAt R (m.next + 1) 4 4 := resetOf_cellAt hR hck₁
  have holdR : ∀ c, c < m.next → R.blocks c = m.blocks c := fun c hc => by
    rw [PushedE.old hpR (by rw [hEn]; bomega), hE.old c hc]
  -- `for (k = 28; …)`
  refine reach_of_rule exec_nullSeq hP₀ (reach_of_rule exec_block_nil hP₀ (reach_of_rule exec_nullSeq hP₀ ?_))
  refine reach_of_rule (exec_assignStmt (v := 28) ⟨⟨.local "k", tI, l₁, rfl,
    (by simp [refBlock, Act.bind, bindFrom] : refBlock ⟨L, phA u m.next⟩ (.local "k") = some (m.next + 1)), rfl, rfl,
    access_tI hT⟩, hckR, rfl⟩) hP₀ (reach_of_rule exec_nullSeq hP₀ ?_)
  have hInv₀ : PhInv L E u I m v 0 (storeMem R (m.next + 1) 4 28) := by
    refine ⟨hokR.storeMem (PushedE.priv hpR (c := m.next + 1) (by rw [hEn]; exact Nat.le_refl _) (by rw [hEn]; bomega)) 4 28, ?_, PushedE.store hpR (b := m.next + 1) (by rw [hEn]; exact Nat.le_refl _) 4 28,
      ?_, ?_, ?_, ?_⟩
    · refine hext.of_ext ?_
      rw [storeMem_extCalls, resetOf_extCalls hR, hp₁.ext, hE.ext]
    · rw [cellVal_storeMem' hckR, (phLVk_int hT).wrap (by simp [Fits])]; rfl
    · rw [cellVal_storeMem_ne (by bomega), cellVal_eqB (PushedE.old hpR (by rw [hEn]; bomega)), hEv]
    · obtain ⟨blk, hb, hr⟩ := hpc
      exact ⟨blk, by rw [storeMem_blocks_ne (by bomega), holdR _ hbc, hb], hr⟩
    · exact htb.of_blocks (by rw [storeMem_blocks_ne (by bomega), holdR _ hbh])
  rw [show log = log ++ ([] : List Event) from (List.append_nil _).symm]
  refine hexLoop_spec hL.hex hW rfl rfl phA_vars (n := 8) (v := v) (by decide) (PhInv L E u I m v)
    (fun j M hi => ⟨hi.ok, hi.ext, hi.ck, hi.cv, hi.pc, hi.table⟩)
    (fun j M hh t knr y hj hi hx => ?_)
    log (pre := []) (rest := ['\n']) (fun p hp => hP p (by rw [← phText_eq]; exact hp))
    (fun evs M hw hi => ?_) 8 0 rfl _ [] hInv₀ (by simpa [hexPreN] using Writes.nil)
  · have hpB := PushedE.recordExt hi.pushed "putchar" hh (ExtCallOK.record hx)
    refine ⟨(hi.ok.recordExt _ _ _).storeMem (PushedE.priv hpB (c := m.next + 1) (by rw [hEn]; exact Nat.le_refl _) (by rw [hEn]; bomega)) _ _,
      (ExtInv.recordExt rfl hx).of_ext (storeMem_extCalls _ _ _ _), PushedE.store hpB (b := m.next + 1) (by rw [hEn]; exact Nat.le_refl _) 4 _, ?_, ?_, ?_, ?_⟩
    · rw [cellVal_storeMem' (m := M.recordExt "putchar" hh (ExtCallOK.record hx)) (cellAt_of_cellVal hi.ck),
        (phLVk_int hT).wrap (by simp only [Fits, hexI, ↓reduceIte]; omega)]
    · rw [cellVal_storeMem_ne (by bomega)]; exact hi.cv
    · obtain ⟨blk, hb, hr⟩ := hi.pc
      exact ⟨blk, by rw [storeMem_blocks_ne (by bomega)]; exact hb, hr⟩
    · exact hi.table.of_blocks (storeMem_blocks_ne (by bomega))
  -- `putchar('\n');`
  have hw₁ : Writes (hexText (hexShifts 8) v) evs := by simpa using hw
  have hPa : P (log ++ evs) := hP _ (by rw [← phText_eq]; exact (WritesPre.done hw).append _)
  refine reach_of_rule (fun h => exec_nullSeqEnd (exec_nullEnd (exec_nullSeq h))) hPa ?_
  rw [show M.freeAll [] = M from rfl]
  refine only_exprS.reach hPa ?_
  refine Exec.reach (exec_call1 notAsm_discard
    (show refBlock ⟨L, phA u m.next⟩ (.global "putchar" none) = some I.pc from hL.rPc) (v := 10) rfl _ .src) hPa ?_
  rintro _ ⟨fpa', -, rfl⟩
  refine reach_putchar hW hL.contract hL.noret notAsm_discard hi.pc rfl
    (by rw [hT]; rfl) (by rw [hT]; rfl) rfl (by rw [hT]; rfl) (hi.ext.callOK hd₀ rfl _) hi.ok.envClosed hi.ok.sharedResolved hPa ?_ ?_
  · intro sp
    rw [List.append_assoc, ← charArg_nl]
    exact hP _ (by rw [← phText_eq]; simpa using WritesPre.call (ch := '\n') (sp := sp) hw₁)
  intro sp hh t' knr rv ops hx hr'
  rw [← charArg_nl] at hr' ⊢
  have hw' : Writes (phText v) (evs ++ [.extCall "putchar" [.mk 32 (charArg '\n')] sp, .extRet (some (.mk 32 rv)) ops]) := by
    rw [← phText_eq]; simpa using hw₁.append (Writes.single hr')
  have hPc := hP _ (WritesPre.done hw')
  rw [List.append_assoc]
  refine reach_of_rule exec_bodyEnd hPc ?_
  -- The frame dies.
  have hpB := PushedE.recordExt hi.pushed "putchar" hh (ExtCallOK.record hx)
  have hokB := hi.ok.recordExt "putchar" hh (ExtCallOK.record hx)
  have hK := KeepsE.frame hok.fresh hokE.fresh hE hpB hokB.fresh
  rw [hEn] at hK
  have hal₂ : ∀ c ∈ [m.next + 1, m.next], (M.recordExt "putchar" hh (ExtCallOK.record hx)).isAlive c := by
    intro c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · obtain ⟨blk, hb', hok'⟩ := cellAt_of_cellVal hi.ck; exact ⟨blk, hb', hok'.2.1⟩
    · obtain ⟨blk, hb', hok'⟩ := cellAt_of_cellVal hi.cv; exact ⟨blk, hb', hok'.2.1⟩
  have hokF := hokB.freeAll_alive (by simp) hal₂
  rw [show [m.next + 1, m.next] = [m.next + 1] ++ [m.next] from rfl, freeAll_append] at hokF
  refine hk _ _ hw' (by simpa [ExtCallOK.record, cI, tI, Ast.Expr.ty, QualType.ty] using hK) (by simpa [ExtCallOK.record, cI, tI, Ast.Expr.ty, QualType.ty] using hokF) ?_
  refine (ExtInv.recordExt rfl hx).of_ext ?_
  rw [extCalls_freeAll, extCalls_freeAll]
end

/-! ### A call of `print_hex` -/

section
variable {L : Linked} {E : EnvSpec} {u : Nat} {I : Ids} {log : List Event} {a : Act} {m : Mem} {t : QualType}
  {lv : SrcPos} {pT : QualType} {lf : SrcPos} {e : Ast.Expr} {x : Int} {fpa : Footprint} {c : ExprCont} {kk : Cont}
  {stk : List Frame}

/-- The ready call of `print_hex`, its function `bp`, its argument `x`. -/
abbrev phReady (t : QualType) (lv : SrcPos) (pT : QualType) (lf : SrcPos) (e : Ast.Expr) (bp : BlockId) (x : Int)
    (fpa : Footprint) : RExpr :=
  ready1 (.global "print_hex" none) t lv pT lf e phFty false tVoid bp x fpa

theorem ph_callsInternal (hL : CLink L E u I) (hb : PhBlock u I.ph m) :
    CallsInternal L m (phReady t lv pT lf e I.ph x fpa) := by
  intro fn args fty gen ty kids x' e' p vs fps b blk hplug hv hn hb'
  obtain ⟨blk₀, hb₀, -, hk₀⟩ := hb
  rcases ready1_plug hplug with ⟨he, -⟩ | ⟨w, fp, he⟩ <;> cases he
  simp [valsOf] at hv; obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hv
  simp [Mem.norm] at hn; subst hn
  rw [hb₀] at hb'; cases hb'
  exact ⟨u, "print_hex", phDecl, phBody, hk₀, hL.defnPh, phDecl_variadic, phBody_hasVolParam, rfl⟩

theorem bindParams_ph (hT : L.target = Target.x86_64_linux) {v : Nat} (hv : v < 2 ^ 32)
    {pl : BlockId → Nat} {X : Nat} (hs : CallSlot m pl X) :
    BindParams L (Act.start u phDecl phBody) m phBody.params.toList [.int (v : Int)]
      (phPA u m.next) (phEntry L u m v) (List.range' m.next 1) := by
  have := bindParams_args (phArgs_fit hT hv) (a := Act.start u phDecl phBody) hs
  rwa [phBody_names] at this

theorem bindParams_ph_inv (hT : L.target = Target.x86_64_linux) {v : Nat} (hv : v < 2 ^ 32)
    {a' : Act} {m' : Mem} {bs' : List BlockId}
    (h : BindParams L (Act.start u phDecl phBody) m phBody.params.toList [.int (v : Int)] a' m' bs') :
    bs' = List.range' m.next 1 ∧ a' = phPA u m.next ∧ m' = phEntry L u m v := by
  have := bindParams_args_inv (phArgs_fit hT hv) h
  rwa [phBody_names] at this

/-- **The call of `print_hex`** enters its body. -/
theorem ph_callStep (hL : CLink L E u I) (hu : a.unit = u) (hok : MemOK m) (hb : PhBlock u I.ph m)
    (he : e.ty.ty = .int .uint) {v : Nat} (hv : v < 2 ^ 32) (hfa : Reads fpa) :
    CallStep L E log (phReady t lv pT lf e I.ph (v : Int) fpa) c kk a stk m none
      (.stmt phBody.body (.endBlock (List.range' m.next 1) .stop) (phPA u m.next)
        (.internal (.hole [[], fpa].flatten) c kk a :: stk) (phEntry L u m v)) := by
  obtain ⟨blk, hblk, hal, hkd⟩ := hb
  obtain ⟨pl, X, hs, -⟩ := CallSlot.of_memOK hok
  refine .internal .here rfl (noConflict_reads (by simp; exact ⟨reads_nil, hfa⟩)) rfl hblk hal hkd hL.defnPh
    phDecl_variadic (by rw [hu, phDecl_type]; exact hL.compatPh) ?_
    (fun w hw => by simp at hw; subst hw; simp [Passable, Val.Indet]) phBody_hasVolParam rfl
    (bindParams_ph hL.target hv hs)
  rw [phBody_incoming]
  simp only [List.map, he]
  exact .cons (.inl (hu ▸ hL.argU)) .nil

theorem ph_callStep_inv (hL : CLink L E u I) (hb : PhBlock u I.ph m) {v : Nat} (hv : v < 2 ^ 32)
    {s : State} (hs : CallStep L E log (phReady t lv pT lf e I.ph (v : Int) fpa) c kk a stk m none s) :
    s = .stmt phBody.body (.endBlock (List.range' m.next 1) .stop) (phPA u m.next)
        (.internal (.hole [[], fpa].flatten) c kk a :: stk) (phEntry L u m v) := by
  obtain ⟨-, fn, args, fty, gen, ty, kids, e', p, vs, fps, b', blk, u', sym, d, body, a', m'', bs, hplug, hv',
    hnorm, hb', hkd, hdef, hbind, rfl⟩ := callStep_internal (ph_callsInternal hL hb) hs
  obtain ⟨blk₀, hb₀, -, hk₀⟩ := hb
  rcases ready1_plug hplug with ⟨he, rfl⟩ | ⟨w, fp, he⟩ <;> cases he
  simp [valsOf] at hv'; obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hv'
  simp [Mem.norm] at hnorm; subst hnorm
  rw [hb₀] at hb'; cases hb'
  rw [hk₀] at hkd; cases hkd
  rw [hL.defnPh] at hdef; cases hdef
  obtain ⟨rfl, rfl, rfl⟩ := bindParams_ph_inv hL.target hv hbind
  rfl

/-- **A ready call `print_hex(v)`** makes the calls of `putchar` for
`phText v` and returns to the caller, whose memory is kept but for its
external-definition map, or ends allowed. -/
theorem reach_phReady (hL : CLink L E u I) {P : List Event → Prop} {W Q : State × List Event → Prop} {K : Cont}
    (hW : ∀ c, PutW c → W c) (hu : a.unit = u) (he : e.ty.ty = .int .uint) {v : Nat} (hv : v < 2 ^ 32)
    (hfa : Reads fpa) (hok : MemOK m) (hext : ExtInv L E u pcFty m) (hpc : PcBlock I.pc m) (htb : hxTable I.hex m)
    (hph : PhBlock u I.ph m) (hP : ∀ p, WritesPre (phText v) p → P (log ++ p))
    (hk : ∀ evs m₂, Writes (phText v) evs → KeepsE m m₂ → MemOK m₂ → ExtInv L E u pcFty m₂ →
      Reach (openLTS L E) (fun c => P c.2) W Q (.stmt .null K a stk m₂, log ++ evs)) :
    Reach (openLTS L E) (fun c => P c.2) W Q
      (.expr (phReady t lv pT lf e I.ph (v : Int) fpa) .discard K a stk m, log) := by
  haveI := hL.pre
  have hP₀ : P log := by simpa using hP [] ⟨[], phText v, [], rfl, .nil, .inl rfl⟩
  refine reach_ready1_internal notAsm_discard (ph_callsInternal hL hph)
    ⟨_, ph_callStep hL hu hok hph he hv hfa⟩ hP₀ fun s hs => ?_
  rw [ph_callStep_inv hL hph hv hs]
  refine ph_spec hL hW v hv m log _ hok hext hpc htb hP fun evs m₂ hw hk₂ hok₂ hext₂ => ?_
  exact reach_of_rule (fun h => exec_retVoid rfl (phDecl_noreturn L) h) (hP _ (WritesPre.done hw))
    (hk evs m₂ hw hk₂ hok₂ hext₂)
end

end TrackerTheorems.Crc32
