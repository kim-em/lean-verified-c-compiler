/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Hanoi.Proof
import TrackerTheorems.Hanoi.Print

/-!
# `main` makes the calls of `putchar` for `output`

From its entry, every execution of `main`'s body makes the call
`hanoi(27, 0, 2, 1)` (`body_spec`, silent), which leaves `moves` holding
`run.length` and `check` the checksum of `run` (`Ends`); then makes the
calls of `putchar` for `output`, the two numbers in decimal (`pu_spec`)
separated by a space and followed by a newline; and reaches its
`return 0`, or the environment, in control during each call of
`putchar`, idles there for ever or breaks its contract (`main_spec`).
-/

namespace TrackerTheorems.Hanoi

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic TrackerTheorems.Run
  TrackerTheorems.Common LeanCFrontend LeanCFrontend.Ast

/-- `main`'s activation. -/
abbrev mAct (u : Nat) : Act := Act.start u mainDecl mainBody

/-! ### The output -/

theorem length_moves : ∀ n s d v, (moves n s d v).length + 1 = 2 ^ n
  | 0, _, _, _ => rfl
  | n + 1, s, d, v => by
    have h₁ := length_moves n s v d
    have h₂ := length_moves n v d s
    simp only [moves, List.length_append, List.length_singleton, Nat.pow_succ]
    omega

theorem run_length : run.length = 2 ^ 27 - 1 := by
  have := length_moves 27 0 2 1
  show (moves 27 0 2 1).length = _
  omega

theorem toList_out (r : List (Nat × Nat)) :
    (toString r.length ++ " " ++ toString (r.foldl step 0) ++ "\n").toList =
      (digits r.length ++ [' ']) ++ (digits (r.foldl step 0) ++ ['\n']) := by
  simp [digits, String.toList_append]

/-- The output's characters: the number of moves, a space, the checksum,
a newline. -/
theorem output_toList :
    output.toList = (digits run.length ++ [' ']) ++ (digits (run.foldl step 0) ++ ['\n']) :=
  toList_out run

/-! ### Memories `main` calls in -/

/-- The end of the block `b` as `pl` places it, if any. -/
def blkEnd (m : Mem) (pl : BlockId → Nat) (b : BlockId) : Nat :=
  match m.blocks b with
  | some blk => pl b + blk.size
  | none => 0

/-- The blocks below `n` end below some bound. -/
theorem bound_below (m : Mem) (pl : BlockId → Nat) :
    ∀ n, ∃ B, ∀ b blk, b < n → m.blocks b = some blk → pl b + blk.size ≤ B
  | 0 => ⟨0, fun _ _ h => absurd h (Nat.not_lt_zero _)⟩
  | n + 1 => by
    obtain ⟨B, hB⟩ := bound_below m pl n
    refine ⟨B + blkEnd m pl n, fun b blk hb h => ?_⟩
    by_cases e : b = n
    · subst e
      have : blkEnd m pl b = pl b + blk.size := by simp [blkEnd, h]
      omega
    · have := hB b blk (by bomega) h; omega

theorem exists_below {m : Mem} (hf : VerifiedCC.Logic.Mem.Fresh m) (pl : BlockId → Nat) :
    ∃ X, Below m pl X ∧ X % 16 = 0 ∧ 0 < X := by
  obtain ⟨B, hB⟩ := bound_below m pl m.next
  refine ⟨16 * (B + 1), fun b blk h _ => ?_, by omega, by omega⟩
  have hb : b < m.next := Nat.lt_of_not_le fun hle => by rw [hf b hle] at h; cases h
  have := hB b blk hb h; omega

/-- The live block of `hanoi`. -/
abbrev HBlock (u : Nat) (bh : BlockId) (m : Mem) : Prop :=
  ∃ blk, m.blocks bh = some blk ∧ blk.alive = true ∧ blk.kind = .function (some u) "hanoi"

/-- **A memory that is `MemOK`, with a live block of `hanoi` and
`N ≤ m.next`, is one to call `hanoi` in** (`Pre`). -/
theorem pre_of_memOK {L : Linked} {u bh bm bk N : Nat} (hL : Link L u bh bm bk N) {m : Mem} (hok : MemOK m)
    (hhb : HBlock u bh m) (hN : N ≤ m.next) : ∃ pl X, Pre u bh N m pl X := by
  obtain ⟨pl, hc⟩ := hok.minv.consistent
  obtain ⟨X, hb, h16, h0⟩ := exists_below hok.fresh pl
  exact ⟨pl, X, hc, hok.fresh, hok.clocked, hb, hok.cons, hN, hhb, hL.globals _ _ hL.resolve, h16, h0⟩

theorem storeMem_shared {m : Mem} {b b' : BlockId} {n : Nat} {v : Int} {blk' : Block}
    (h : (storeMem m b n v).blocks b' = some blk') : ∃ blk, m.blocks b' = some blk ∧ blk.shared = blk'.shared := by
  rw [storeMem_blocks] at h
  by_cases e : b' = b
  · subst e
    simp only [↓reduceIte] at h
    cases hb : m.blocks b' with
    | none => rw [hb] at h; cases h
    | some blk => rw [hb] at h; cases h; exact ⟨blk, rfl, rfl⟩
  · simp only [e, ↓reduceIte] at h; exact ⟨blk', h, rfl⟩

/-- Stores into private blocks keep a memory the proofs start from. -/
theorem stores_memOK {S : List BlockId} {m m' : Mem} (h : Stores S m m') (hok : MemOK m)
    (hpriv : ∀ b ∈ S, ∀ blk, m.blocks b = some blk → blk.shared = false) :
    MemOK m' ∧ ∀ b ∈ S, ∀ blk, m'.blocks b = some blk → blk.shared = false := by
  induction h with
  | refl => exact ⟨hok, hpriv⟩
  | @store m' b n v _ _ ih =>
    obtain ⟨hok', hpriv'⟩ := ih
    refine ⟨hok'.storeMem (hpriv' b ‹_›) n v, fun b' hb' blk' hblk' => ?_⟩
    obtain ⟨blk, hblk, hsh⟩ := storeMem_shared hblk'
    rw [← hsh]; exact hpriv' b' hb' blk hblk

theorem stores_extDefs {S : List BlockId} {m m' : Mem} (h : Stores S m m') : m'.extDefs = m.extDefs := by
  induction h with
  | refl => rfl
  | store _ _ ih => rw [storeMem_extDefs', ih]

/-! ### The statements of `main` -/

theorem refBlock_m {L : Linked} {u : Nat} {s : String} {b : BlockId} (h : L.resolve u s = some b) :
    refBlock ⟨L, mAct u⟩ (.global s none) = some b := h

section
variable {L : Linked} {E : EnvSpec} {u bh bm bk bp bc N : Nat} {P : List Event → Prop}
  {W Q : State × List Event → Prop} {K : Cont} {log : List Event} {m : Mem}

/-- **`print_ull(s);`** of a static `s` (`moves` or `check`) holding `v`: the calls of
`putchar` for `v` in decimal, then, once each has returned as the
contract allows, the caller's continuation after the call (`.stmt .null
K`, `hk`); a state waiting in one of
the calls is allowed (`W`), from which the environment may idle or
break its contract. -/
theorem reach_print (hL : Link L u bh bm bk N) (hLp : PLink L E u bp bc) (hW : ∀ c, PutW c → W c) {s : String}
    (hs : s = "moves" ∨ s = "check") {bs : BlockId} (hr : L.resolve u s = some bs) {v : Nat} (hv : v < 2 ^ 64)
    (hc : cellVal m bs 8 false 8 = some (v : Int)) (hok : MemOK m) (hext : ExtInv L E u pcFty m)
    (hpb : PBlocks u bp bc m) (hP : ∀ p, WritesPre (digits v) p → P (log ++ p))
    (hk : ∀ evs m₂, Writes (digits v) evs → KeepsE m m₂ → MemOK m₂ → ExtInv L E u pcFty m₂ →
      Reach (openLTS L E) (fun c => P c.2) W Q (.stmt .null K (mAct u) [] m₂, log ++ evs))
    {gnT gT : QualType} {d e f g h : SrcPos} :
    Reach (openLTS L E) (fun c => P c.2) W Q
      (.stmt (.expr (call1E (.global "print_ull" none) gnT d gT e (lvS s f g) puFty false tVoid .rvalue h)) K
        (mAct u) [] m, log) := by
  haveI := hLp.pre
  have hT := hL.target
  have hP₀ : P log := by simpa using hP [] ⟨[], digits v, [], rfl, .nil, .inl rfl⟩
  have h1 : (v : Int) < 2 ^ 64 := by exact_mod_cast hv
  refine only_exprS.reach hP₀ ?_
  refine Exec.reach (exec_call1 notAsm_discard (refBlock_m hLp.resolve)
    (pv_static hT hL (a := mAct u) rfl hs hr hc) _ .src) hP₀ ?_
  rintro _ ⟨fpa, hfa, rfl⟩
  refine reach_ready1_internal notAsm_discard hfa (pu_callsInternal hLp hpb)
    ⟨_, pu_callStep hLp rfl hok hpb rfl (by omega) h1 hfa⟩ hP₀ fun st hst => ?_
  rw [pu_callStep_inv hLp hpb (by omega) h1 hst]
  refine pu_spec hLp hW v hv m log _ hok hext hpb hP fun evs m₂ hw hk₂ hok₂ hext₂ => ?_
  exact reach_of_rule (fun h => exec_retVoid (puDecl_noreturn L) h) (hP _ (WritesPre.done hw))
    (hk evs m₂ hw hk₂ hok₂ hext₂)

/-- **`putchar(c);`**, its argument's 32-bit value that of the character
`ch` (`charArg`): the call, then, once it has returned as the
contract allows, the caller's continuation after the call (`.stmt .null
K`, `hk`); the state waiting in it is
allowed (`W`), from which the environment may idle or break its
contract. -/
theorem reach_putc (hLp : PLink L E u bp bc) (hW : ∀ c, PutW c → W c) {ch : Char} {x : Int}
    (hx : charArg ch = BitVec.ofInt 32 x) (hok : MemOK m) (hext : ExtInv L E u pcFty m) (hpb : PBlocks u bp bc m)
    (hP : P log) (hP₁ : ∀ sp, P (log ++ [.extCall "putchar" [.mk 32 (charArg ch)] sp]))
    (hP₂ : ∀ sp rv ops, PutcharRet (charArg ch) rv ops →
      P (log ++ [.extCall "putchar" [.mk 32 (charArg ch)] sp, .extRet (some (.mk 32 rv)) ops]))
    (hk : ∀ sp h t' knr rv ops, PutcharRet (charArg ch) rv ops →
      ExtCallOK L E m u "putchar" pcFty [.int .int] [.int x] h t' knr →
      Reach (openLTS L E) (fun c => P c.2) W Q
        (.stmt .null K (mAct u) [] (m.bindExt "putchar" h t' knr),
          log ++ [.extCall "putchar" [.mk 32 (charArg ch)] sp, .extRet (some (.mk 32 rv)) ops]))
    {hnT hT' : QualType} {i j k p : SrcPos} :
    Reach (openLTS L E) (fun c => P c.2) W Q
      (.stmt (.expr (call1E (.global "putchar" none) hnT i hT' j (cI x k) pcFty false tInt .rvalue p)) K
        (mAct u) [] m, log) := by
  haveI := hLp.pre
  have hT := hLp.target
  obtain ⟨d₀, hd₀⟩ := hLp.d₀
  refine only_exprS.reach hP ?_
  obtain ⟨-, blkc, hbc, halc, hkc⟩ := hpb
  refine Exec.reach (exec_call1 notAsm_discard (refBlock_m hLp.resolvePc) (v := x) pv_const _ .src)
    hP ?_
  rintro _ ⟨fpa, hfa, rfl⟩
  refine reach_putchar hW hLp.contract hLp.noret notAsm_discard hfa ⟨blkc, hbc, halc, hkc⟩ rfl (scalar_int hT)
    (signed_int hT) rfl (by rw [hT]; rfl) (hext.callOK hd₀ rfl _) hok.envClosed hok.sharedResolved hP (fun sp => by rw [← hx]; exact hP₁ sp) ?_
  intro sp h t' knr rv ops hok' hr
  rw [← hx] at hr ⊢
  exact reach_of_rule (fun h => only_discardV.exec h) (hP₂ sp rv ops hr) (hk sp h t' knr rv ops hr hok')
end

/-! ### `main` -/

section
variable {L : Linked} {E : EnvSpec} {u bh bm bk bp bc N : Nat} {P : List Event → Prop}
  {W Q : State × List Event → Prop}

theorem charArg_sp : charArg ' ' = BitVec.ofInt 32 32 := by decide
theorem charArg_nl : charArg '\n' = BitVec.ofInt 32 10 := by decide

/-- **`main` makes the calls of `putchar` for `output`** (module
documentation): from its entry in `m₀`, `moves` and `check` holding
zero in private blocks, with the traces of those calls in progress
allowed (`P`) and every state waiting in a call of `putchar` allowed
(`W`), a derivation of `Reach` from its entry to its `return 0`, with
the calls made (`Writes output.toList`), each having returned as the
contract allows, from which the continuation `hk` goes on; the states
waiting in a call (where the environment may idle, or break its
contract) are its allowed waits. -/
theorem main_spec (hL : Link L u bh bm bk N) (hLp : PLink L E u bp bc) (hW : ∀ c, PutW c → W c)
    (log₀ : List Event) (m₀ : Mem) (hok₀ : MemOK m₀) (hext₀ : ExtInv L E u pcFty m₀) (hpb₀ : PBlocks u bp bc m₀)
    (hhb₀ : HBlock u bh m₀) (hN₀ : N ≤ m₀.next)
    (hpriv : ∀ b ∈ [bm, bk], ∀ blk, m₀.blocks b = some blk → blk.shared = false) (hbp : bp ∉ [bm, bk])
    (hbc : bc ∉ [bm, bk]) (hz₁ : cellVal m₀ bm 8 false 8 = some 0) (hz₂ : cellVal m₀ bk 8 false 8 = some 0)
    (hP : ∀ p, WritesPre output.toList p → P (log₀ ++ p))
    (hk : ∀ evs m k, Writes output.toList evs → k.scopes = [] → MemOK m →
      Reach (openLTS L E) (fun c => P c.2) W Q (.ret (.int 0) k (mAct u) [] m, log₀ ++ evs)) :
    Reach (openLTS L E) (fun c => P c.2) W Q (.stmt mainBody.body (.endBlock [] .stop) (mAct u) [] m₀, log₀) := by
  haveI := hLp.pre
  have hT := hL.target
  rw [output_toList] at hP hk
  obtain ⟨fnT, pT, gnT, gT, hnT, hT', inT, iT, jnT, jT, l, a, b, c, d, e, f, g, h, i, j, k, p, q, r, s, t, w, y, z,
    hbody⟩ := mainBody_body
  rw [hbody]
  have hP₀ : P log₀ := by
    have := hP [] ⟨[], (digits run.length ++ [' ']) ++ (digits (run.foldl step 0) ++ ['\n']), [],
      (List.nil_append _).symm, .nil, .inl rfl⟩
    rwa [List.append_nil] at this
  refine reach_of_rule (fun h => exec_block_nil (exec_nullSeq h)) hP₀ ?_
  -- `hanoi(27, 0, 2, 1)`
  obtain ⟨pl, X, hpre⟩ := pre_of_memOK hL hok₀ hhb₀ hN₀
  have hes : argVals ⟨L, mAct u⟩ m₀ (mainArgs l).toList = some [.int ((27 : Nat) : Int), .int ((0 : Nat) : Int),
      .int ((2 : Nat) : Int), .int ((1 : Nat) : Int)] := by
    rw [show (mainArgs l).toList = [cI 27 l[0]!, cI 0 l[1]!, cI 2 l[2]!, cI 1 l[3]!] from rfl]
    simp only [argVals, argVal, pv_const]; rfl
  refine Exec.reach (exec_hanoiCall (n := 27) (s := 0) (d := 2) (v := 1) (A := 0) (C := 0)
    (Q := fun st => ∃ M, st = .stmt .null _ (mAct u) [] M ∧ Ends bm bk m₀ pl 27 0 2 1 0 0 M) hL
    (body_spec hL E log₀ 27 (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl
    hpre (by simpa using hz₁) (by simpa using hz₂) hes rfl (fun M he => .done ⟨M, rfl, he⟩)) hP₀ ?_
  rintro _ ⟨M, rfl, ⟨⟨m', hs', hk'⟩, hcm, hck, pl₂, hc₂, -⟩⟩
  obtain ⟨hok', -⟩ := stores_memOK hs' hok₀ hpriv
  have hokM : MemOK M := hok'.keeps hk' ⟨pl₂, hc₂⟩
  have hextM : ExtInv L E u pcFty M := hext₀.of_ext (by rw [hk'.ext, stores_extDefs hs'])
  have hpb' : PBlocks u bp bc m' := by
    obtain ⟨⟨blk, hb, ha, hkd⟩, blk', hb', ha', hkd'⟩ := hpb₀
    exact ⟨⟨blk, by rw [hs'.blocks_notMem hbp, hb], ha, hkd⟩, blk', by rw [hs'.blocks_notMem hbc, hb'], ha', hkd'⟩
  have hpbM : PBlocks u bp bc M := hpb'.keeps (KeepsE.of_keeps hk') (hs'.fresh hok₀.fresh)
  have hrun : run = moves 27 0 2 1 := by unfold run discs; rfl
  have hrl : (0 + (moves 27 0 2 1).length) % 2 ^ 64 = run.length := by
    have := run_length; rw [← hrun]; omega
  rw [hrl] at hcm
  rw [← hrun] at hck
  have hbkM : bk < M.next := by
    have := hk'.next_le; rw [hs'.next] at this
    exact Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hL.bk_lt hN₀) this
  refine reach_of_rule exec_nullSeq hP₀ ?_
  -- `print_ull(moves)`
  have hlen : run.length < 2 ^ 64 := by rw [run_length]; decide
  refine reach_print hL hLp hW (.inl rfl) hL.rMoves hlen hcm hokM hextM hpbM
    (fun p hp => hP p ((hp.append [' ']).append _)) fun evs₁ M₁ hw₁ hk₁ hok₁ hext₁ => ?_
  have hpb₁ := hpbM.keeps hk₁ hokM.fresh
  have hPa : P (log₀ ++ evs₁) := hP _ (((WritesPre.done hw₁).append [' ']).append _)
  refine reach_of_rule exec_nullSeq hPa ?_
  -- `putchar(' ')`
  refine reach_putc hLp hW (ch := ' ') charArg_sp hok₁ hext₁ hpb₁ hPa
    (fun sp => by rw [List.append_assoc]; exact hP _ ((WritesPre.call hw₁).append _))
    (fun sp rv ops hr => by
      rw [List.append_assoc]; exact hP _ (WritesPre.done (hw₁.append (Writes.single (sp := sp) hr)) |>.append _))
    fun sp₁ h₁ t₁ knr₁ rv₁ ops₁ hr₁ hx₁ => ?_
  have hw₂ : Writes (digits run.length ++ [' ']) (evs₁ ++ [.extCall "putchar" [.mk 32 (charArg ' ')] sp₁,
      .extRet (some (.mk 32 rv₁)) ops₁]) := hw₁.append (Writes.single hr₁)
  have hPb : P (log₀ ++ evs₁ ++ [.extCall "putchar" [.mk 32 (charArg ' ')] sp₁, .extRet (some (.mk 32 rv₁)) ops₁]) := by
    rw [List.append_assoc]; exact hP _ ((WritesPre.done hw₂).append _)
  refine reach_of_rule exec_nullSeq hPb ?_
  -- `print_ull(check)`
  have hck₁ : cellVal (M₁.bindExt "putchar" h₁ t₁ knr₁) bk 8 false 8 = some ((run.foldl step 0 : Nat) : Int) := by
    show cellVal M₁ bk 8 false 8 = _
    rw [hk₁.cellVal hbkM]; exact hck
  have hchk : run.foldl step 0 < 2 ^ 64 := foldl_step_lt run (by decide)
  refine reach_print hL hLp hW (.inr rfl) hL.rCheck hchk hck₁ (hok₁.bindExt _ _ _ _) (ExtInv.bindExt rfl hx₁) hpb₁
    (fun p hp => by
      have := hP _ (WritesPre.prepend hw₂ (hp.append ['\n']))
      simpa only [List.append_assoc] using this) fun evs₃ M₃ hw₃ hk₃ hok₃ hext₃ => ?_
  have hpb₃ : PBlocks u bp bc M₃ := PBlocks.keeps (m := M₁.bindExt "putchar" h₁ t₁ knr₁) hpb₁ hk₃ hok₁.fresh
  have hPc : P (log₀ ++ evs₁ ++ [.extCall "putchar" [.mk 32 (charArg ' ')] sp₁, .extRet (some (.mk 32 rv₁)) ops₁] ++
      evs₃) := by
    have := hP _ (WritesPre.prepend hw₂ ((WritesPre.done hw₃).append ['\n']))
    simpa only [List.append_assoc] using this
  refine reach_of_rule exec_nullSeq hPc ?_
  -- `putchar('\n')`
  refine reach_putc hLp hW (ch := '\n') charArg_nl hok₃ hext₃ hpb₃ hPc
    (fun sp => by
      have := hP _ (WritesPre.prepend hw₂ (WritesPre.call (sp := sp) hw₃))
      simpa only [List.append_assoc] using this)
    (fun sp rv ops hr => by
      have := hP _ (WritesPre.prepend hw₂ (WritesPre.done (hw₃.append (Writes.single (sp := sp) hr))))
      simpa only [List.append_assoc] using this)
    fun sp₄ h₄ t₄ knr₄ rv₄ ops₄ hr₄ hx₄ => ?_
  -- `return 0`
  have hw : Writes ((digits run.length ++ [' ']) ++ (digits (run.foldl step 0) ++ ['\n']))
      ((evs₁ ++ [.extCall "putchar" [.mk 32 (charArg ' ')] sp₁, .extRet (some (.mk 32 rv₁)) ops₁]) ++
        (evs₃ ++ [.extCall "putchar" [.mk 32 (charArg '\n')] sp₄, .extRet (some (.mk 32 rv₄)) ops₄])) :=
    hw₂.append (hw₃.append (Writes.single hr₄))
  have hPd := hP _ (WritesPre.done hw)
  have hfin := hk _ _ (.seq [.ret (some (cI 0 l[7]!))] (.endBlock [] (.endBlock [] .stop))) hw
    (by simp [Cont.scopes]) (hok₃.bindExt "putchar" h₄ t₄ knr₄)
  simp only [List.append_assoc] at hPd hfin ⊢
  exact reach_of_rule (fun h => exec_nullSeq (exec_ret pv_const h)) hPd hfin
end

end TrackerTheorems.Hanoi
