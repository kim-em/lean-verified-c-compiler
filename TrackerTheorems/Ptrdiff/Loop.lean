/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Ptrdiff.MainInv
import TrackerTheorems.Ptrdiff.MainSpec
import TrackerTheorems.Ptrdiff.PrintCall
import TrackerTheorems.Logic.CallCond

/-!
# `main`'s loop passes `output` to `putchar`

    for (v = 0; v < 10; v++) {
      long at = find(table, end, v) - table;
      putchar('0' + v);
      putchar(' ');
      print_long(at == 12 ? -1 : at);
      putchar('\n');
    }

After `j` passes, `v` holds `j` and the calls of `putchar` for the first
`j` lines of `output` are made (`out j`). The loop runs by induction on
the passes left (`loop_spec`). In each pass:

* the body's block allocates `at`'s cell (`allocLocals_at`);
* `find` returns `table + scan j`, silently, and `at` is set to the
  distance `scan j` (`exec_initDiffCall`, `findCallee`);
* `putchar` is passed the digit and the space (`reach_putchar`);
* `print_long` passes `reported j`'s text to `putchar` (`exec_call1Cond`,
  `PrintSpec`, `reported_eq`), then `putchar` is passed the newline;
* the block ends, freeing `at`'s cell, then `v++`.

The activation the body runs in binds `at` to the pass's block; after the
first pass the loop's own activation is the last pass's (`MAct`).
-/

namespace TrackerTheorems.Ptrdiff

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic TrackerTheorems.Run
  TrackerTheorems.Common LeanCFrontend LeanCFrontend.Ast

/-! ### The text of the first passes -/

/-- The first `j` lines of `output`, for `j ≤ 10` (past 10 it goes on
with lines the loop never attempts). -/
def out (j : Nat) : List Char := ((List.range j).map line).flatten

theorem out_succ (j : Nat) : out (j + 1) = out j ++ line j := by
  simp [out, List.range_succ]

theorem out_prefix {j n : Nat} (h : j ≤ n) : ∃ rest, out n = out j ++ rest := by
  induction n with
  | zero => obtain rfl : j = 0 := by omega
            exact ⟨[], by simp⟩
  | succ n ih =>
    by_cases e : j = n + 1
    · subst e; exact ⟨[], by simp⟩
    · obtain ⟨rest, hr⟩ := ih (by omega)
      exact ⟨rest ++ line n, by rw [out_succ, hr, List.append_assoc]⟩

theorem output_out : output = out 10 := rfl

theorem digit_arg : ∀ j : Nat, j < 10 → BitVec.ofInt 32 (48 + (j : Int)) = charArg j.digitChar := by decide

theorem charArg_sp : charArg ' ' = BitVec.ofInt 32 32 := by decide

theorem charArg_nl : charArg '\n' = BitVec.ofInt 32 10 := by decide

/-- The reported index is a `long` `print_long` accepts. -/
theorem reported_bounds (v : Int) : -1 ≤ reported v ∧ reported v < 12 := by
  rw [reported_eq]
  have := scan_le v
  split
  · omega
  · omega

/-! ### The loop's activations -/

/-- **The activations `main`'s loop runs in**: `main`'s, or a pass's
body's, `at` bound to a block `c`. -/
def MAct (u : Nat) (b : BlockId) (a : Act) : Prop := a = mA u b ∨ ∃ c, a = mAt u b c

namespace MAct
variable {L : Linked} {u : Nat} {b : BlockId} {a : Act}

theorem v (h : MAct u b a) : a.locals "v" = some (b + 1) := by
  rcases h with rfl | ⟨c, rfl⟩
  · exact mA_v u b
  · exact mAt_v u b c

theorem declVol (h : MAct u b a) {x : String} (hx : x = "end" ∨ x = "v" ∨ x = "at") :
    VerifiedCC.Logic.declVol (mX L a) (.local x) = false := by
  rcases h with rfl | ⟨c, rfl⟩
  · exact declVol_mA hx
  · exact declVol_mAt hx

theorem localVar (h : MAct u b a) {x : String} (hx : x = "end" ∨ x = "v" ∨ x = "at") :
    a.localVar x = some (mLV x) := by
  rcases h with rfl | ⟨c, rfl⟩
  · exact mA_localVar u b hx
  · exact mAt_localVar u b c hx

theorem unit (h : MAct u b a) : a.unit = u := by rcases h with rfl | ⟨c, rfl⟩ <;> rfl
theorem fn (h : MAct u b a) : a.fn = mainDecl := by rcases h with rfl | ⟨c, rfl⟩ <;> rfl
theorem resDest (h : MAct u b a) : a.resDest = none := by rcases h with rfl | ⟨c, rfl⟩ <;> rfl
theorem body (h : MAct u b a) : a.body = mainBody := by rcases h with rfl | ⟨c, rfl⟩ <;> rfl

/-- A pass's block binds `at` afresh. -/
theorem bind (h : MAct u b a) (c : BlockId) : a.bind "at" c = mAt u b c := by
  rcases h with rfl | ⟨c₀, rfl⟩
  · rfl
  · simp only [Act.bind]
    congr 1
    funext y
    by_cases hy : y = "at" <;> simp [hy]

/-- `v < 10`. -/
theorem pv_cond (h : MAct u b a) (hT : L.target = Target.x86_64_linux) {M : Mem} {x : Int}
    (hc : cellVal M (b + 1) 4 true 4 = some x) (l : List SrcPos) :
    pureVal (mX L a) M (condM l) = some (if x < 10 then 1 else 0) := by
  rw [pureVal, pv_rdV hT h.v (h.declVol (.inr (.inl rfl))) hc]
  simp (config := { decide := true }) [cmpNum, cmpIsInt, intTy, Ast.Expr.ty, QualType.ty, QualType.quals, pureVal]

/-- **The body's block allocates `at`'s cell** at the next block. -/
theorem allocLocals_at (h : MAct u b a) (hT : L.target = Target.x86_64_linux) {M : Mem}
    (hpl : ∃ pl, Consistent (lAlloc L u "at" 8 M).1 pl) :
    AllocLocals L a M ["at"] (mAt u b M.next) (lAlloc L u "at" 8 M).1 [M.next] := by
  have hn : objSize L.target (L.comps a.unit) (L.enums a.unit) (mLV "at").type.ty = some 8 := by rw [mLV_at, hT]; rfl
  have hal := AllocLocals.cons (L := L) (a := a) (m := M) (xs := []) (h.localVar (.inr (.inr rfl))) hn
    (by rw [h.unit, h.body]; exact hpl) .nil
  rw [h.unit, h.body, lAlloc_next, h.bind] at hal
  exact hal
end MAct

/-! ### The memory during a pass -/

/-- **The memory during a pass**, after `at`'s cell `c` is set: `MInv`,
`c` past `main`'s locals, live, holding `s`. -/
structure AInv (L : Linked) (E : EnvSpec) (u bt bf bp bc N : Nat) (b c : BlockId) (x s : Int) (M : Mem) :
    Prop where
  inv : MInv L E u bt bf bp bc N b x M
  hc : b + 2 ≤ c
  cn : c < M.next
  ca : cellVal M c 8 true 8 = some s
  cblk : ∃ blk, M.blocks c = some blk ∧ blk.alive = true

section
variable {L : Linked} {E : EnvSpec} {u bt bf bp bc N : Nat} {b c : BlockId} {x s : Int} {M M' : Mem}

theorem AInv.keepsE (h : AInv L E u bt bf bp bc N b c x s M) (hlt : ∀ b', b' ∈ [bt, bf, bp, bc] → b' < N)
    (hk : KeepsE M M') (hok : MemOK M') (hext : ExtInv L E u pcFty M') : AInv L E u bt bf bp bc N b c x s M' where
  inv := h.inv.keepsE hlt hk hok hext
  hc := h.hc
  cn := Nat.lt_of_lt_of_le h.cn hk.next_le
  ca := by rw [hk.cellVal h.cn]; exact h.ca
  cblk := by obtain ⟨blk, hb, ha⟩ := h.cblk; exact ⟨blk, hk.blocks_of h.inv.ok.fresh hb, ha⟩

theorem AInv.recordExt (h : AInv L E u bt bf bp bc N b c x s M) {hh : Nat} {t : FunType} {knr : Bool} {y : Int}
    (hx : ExtCallOK L E M u "putchar" pcFty [.int .int] [.int y] hh t knr) :
    AInv L E u bt bf bp bc N b c x s (M.recordExt "putchar" hh ⟨u, pcFty, [.int .int], [.int y]⟩) :=
  { h with inv := h.inv.recordExt hx }

theorem freeAll_one_blocks_ne {c c' : BlockId} (hne : c' ≠ c) : (M.freeAll [c]).blocks c' = M.blocks c' := by
  simp only [Mem.freeAll]
  split
  · simp [Mem.free, Mem.update, hne]
  · rfl

/-- **The end of the pass's block**, `at`'s cell freed: `MInv`. -/
theorem AInv.free (h : AInv L E u bt bf bp bc N b c x s M) (hlt : ∀ b', b' ∈ [bt, bf, bp, bc] → b' < N) :
    MInv L E u bt bf bp bc N b x (M.freeAll [c]) := by
  obtain ⟨blk, hb, ha⟩ := h.cblk
  have hc := h.hc
  refine h.inv.of_low hlt (fun c' hc' => freeAll_one_blocks_ne (by bomega)) (by simp [Mem.freeAll, hb, Mem.free,
    Mem.update]) (h.inv.ok.freeAll_one hb ha) (h.inv.ext.of_ext (by simp [Mem.freeAll, hb, Mem.free, Mem.update]))
end

/-! ### The loop -/

section
variable {L : Linked} {E : EnvSpec} {u bt bf bp bc N : Nat} {b : BlockId} {P : List Event → Prop}
  {W Q : State × List Event → Prop} {K : Cont}
  {fT fP cT cP pT pP : QualType} {lc lst la lf ld ld' lsp lnl lp ls : List SrcPos}

/-- A small integer is in `long`'s range. -/
theorem inRange_long {T : Target} (hT : T = Target.x86_64_linux) {v : Int} (h0 : -1 ≤ v) (h1 : v ≤ 12) :
    InRange T .long v := by
  subst hT
  have e₁ : (Target.x86_64_linux.intMin .long : Int) = -2 ^ 63 := rfl
  have e₂ : (Target.x86_64_linux.intMax .long : Int) = 2 ^ 63 - 1 := rfl
  unfold InRange; rw [e₁, e₂]; omega

/-- The distance `find`'s result is from the table's start, in
elements. -/
theorem diff_scan (s : Nat) : (((4 * s : Nat) : Int) - ((0 : Nat) : Int)) / ((4 : Nat) : Int) = (s : Int) := by
  omega

/-- **`main`'s loop**, after `j` passes, makes the calls of `putchar`
for the rest of `output`, or the environment idles or breaks its
contract during one; then the continuation `hk` goes on, with `v`
holding 10, in an activation of `main`. -/
theorem loop_spec (hL : MainLink L E u bt bf bp bc N) (hp : PrintSpec L E u bp bc) (hf : FindSpec L E u bt)
    (hlt : ∀ b', b' ∈ [bt, bf, bp, bc] → b' < N) (hW : ∀ c, PutW c → W c) (log₀ : List Event)
    (hP : ∀ p, WritesPre (out 10) p → P (log₀ ++ p))
    (hk : ∀ evs M a, MAct u b a → Writes (out 10) evs → MInv L E u bt bf bp bc N b 10 M →
      Reach (openLTS L E) (fun c => P c.2) W Q (.stmt .null K a [] M, log₀ ++ evs)) :
    ∀ n j : Nat, j + n = 10 → ∀ M evs a, MAct u b a → MInv L E u bt bf bp bc N b (j : Int) M → Writes (out j) evs →
      Reach (openLTS L E) (fun c => P c.2) W Q
        (.stmt (forM fT fP cT cP pT pP lc lst la lf ld ld' lsp lnl lp ls) K a [] M, log₀ ++ evs) := by
  haveI := hL.pl.pre
  have hT := hL.pl.target
  obtain ⟨d₀, hd₀⟩ := hL.pl.d₀
  intro n
  induction n with
  | zero =>
    intro j hj M evs a ha hi hw
    obtain rfl : j = 10 := by omega
    have hP₀ : P (log₀ ++ evs) := by simpa using hP evs (WritesPre.done hw)
    exact reach_of_rule (fun h => exec_for (ha.pv_cond hT hi.cv lc) (fun h1 => by simp at h1) (fun _ => h)) hP₀
      (hk evs M a ha hw hi)
  | succ n ih =>
    intro j hj M evs a ha hi hw
    have hj9 : j ≤ 9 := by omega
    obtain ⟨rest, hrest⟩ := out_prefix (show j + 1 ≤ 10 by omega)
    rw [out_succ j] at hrest
    have hPl : ∀ p, WritesPre (line j) p → P (log₀ ++ evs ++ p) := fun p hp' => by
      rw [List.append_assoc]; refine hP _ ?_
      rw [hrest, List.append_assoc]; exact (hp'.append rest).prepend hw
    have hPre : ∀ cs ds p, line j = cs ++ ds → WritesPre cs p → P (log₀ ++ evs ++ p) :=
      fun cs ds p he hp' => hPl p (he ▸ hp'.append ds)
    have hP₀ : P (log₀ ++ evs) := by simpa using hPl [] ⟨[], line j, [], rfl, .nil, .inl rfl⟩
    refine reach_of_rule (fun h => exec_for (ha.pv_cond hT hi.cv lc) (fun _ => h)
      (fun h0 => by simp at h0; omega)) hP₀ ?_
    -- The body's block: `at` allocated at `c`.
    have hN := hi.hN
    have hnx := hi.next
    obtain ⟨c, hc⟩ : ∃ c, M.next = c := ⟨_, rfl⟩
    have hok₁ : MemOK (lAlloc L u "at" 8 M).1 := lAlloc_memOK hT (.inr (.inr ⟨rfl, rfl⟩)) hi.ok
    refine reach_of_rule (exec_block (ha.allocLocals_at hT hok₁.minv.consistent)) hP₀ ?_
    rw [hc]
    have hi₁ : MInv L E u bt bf bp bc N b (j : Int) (lAlloc L u "at" 8 M).1 :=
      hi.of_low hlt (fun c' hc' => lAlloc_blocks_ne M (by bomega)) (by rw [lAlloc_next']; exact Nat.le_succ _) hok₁
        (hi.ext.of_ext (lAlloc_extCalls _ _ _))
    have hcell₁ : CellAt (lAlloc L u "at" 8 M).1 c 8 8 := hc ▸ lAlloc_cellAt hT (.inr (.inr ⟨rfl, rfl⟩)) M
    obtain ⟨blkA, hbA, haA, hsA⟩ := lAlloc_blk (L := L) (u := u) hT (.inr (.inr ⟨rfl, rfl⟩)) M
    rw [hc] at hbA
    have hnx₁ : (lAlloc L u "at" 8 M).1.next = c + 1 := by rw [lAlloc_next', hc]
    generalize (lAlloc L u "at" 8 M).1 = M₁ at hok₁ hi₁ hcell₁ hbA hnx₁
    refine reach_of_rule exec_nullSeq hP₀ ?_
    -- `long at = find(table, end, v) - table;`
    have hvf : Fits true 4 (j : Int) := by simp only [Fits, ↓reduceIte]; omega
    have hlive : M₁.isLiveObject bt := by
      obtain ⟨blk, hb, hin, hk', -⟩ := hi₁.tb
      exact ⟨blk, hb, hin.alive, by simp [Block.isObject, hk']⟩
    have hbt : bt < M₁.next := by have := hlt bt (by simp); bomega
    refine Exec.reach (R := fun st => ∃ M₂, KeepsP M₁ M₂ ∧ MemOK M₂ ∧
        st = .stmt .null (.seq [pcS cT cP (digitV ld') ld, pcS cT cP (.mk (.intConst 32) tI .rvalue lsp[3]!) lsp,
          plS pT pP lp ls, pcS cT cP (.mk (.intConst 10) tI .rvalue lnl[3]!) lnl]
          (.endBlock [c] (.loopFor (some (condM lc)) (some (stepM lst))
            (loopBody fT fP cT cP pT pP la lf ld ld' lsp lnl lp ls) .expr K))) (mAt u b c) []
          (storeMem M₂ c 8 (scan j)))
      (exec_initDiffCall (findCallee hL.fd hf (log₀ ++ evs) (a := mAt u b c) rfl hvf (es := findArgs lf) rfl)
        (fun M' hk' _ => by
          obtain ⟨blk, hb, ha', hkd⟩ := hi₁.fb
          obtain ⟨blk', hb', hrest⟩ := hi₁.tb
          exact ⟨⟨blk, hk'.blocks_of hi₁.ok.fresh hb, ha', hkd⟩, blk', hk'.blocks_of hi₁.ok.fresh hb', hrest⟩)
        hi₁.ok (mAt_at u b c) (mAt_localVar u b c (.inr (.inr rfl))) (mLV_at_int hT) hcell₁ (by bomega)
        (refBlock_global hL.fd.resolve) (argVals_findArgs hT hL.resolveTable hi₁.tb hi₁.ce hi₁.cv lf)
        (ptrVal_tableE hT (refBlock_global hL.resolveTable) hi₁.tb la[0]! la[1]!) hbt hlive (show 0 < 4 by decide)
        (show (((4 * scan j : Nat) : Int) - ((0 : Nat) : Int)) % ((4 : Nat) : Int) = 0 by omega) rfl (by rw [diff_scan]; exact inRange_long hT (by omega) (by have := scan_le (j : Int); omega))
        (fun M₂ hk₂ hok₂ => .done ⟨M₂, hk₂, hok₂, by rw [diff_scan]⟩)) hP₀ ?_
    rintro _ ⟨M₂, hk₂, hok₂, rfl⟩
    -- The memory with `at` set: `AInv`.
    have hi₂ := hi₁.keepsP hlt hk₂ hok₂
    have hbA₂ : M₂.blocks c = some blkA := by rw [hk₂.old (by bomega), hbA]
    have hcell₂ : CellAt M₂ c 8 8 := by obtain ⟨blk, hb, hok'⟩ := hcell₁; exact ⟨blk, by rw [hk₂.old (by bomega), hb], hok'⟩
    have hs8 : Fits true 8 (scan j : Int) := by
      simp only [Fits, ↓reduceIte]; have := scan_le (j : Int); omega
    obtain ⟨blkA₃, hbA₃, haA₃, -⟩ := storeMem_flags hbA₂ 8 (scan j)
    have hi₃ : AInv L E u bt bf bp bc N b c j (scan j) (storeMem M₂ c 8 (scan j)) := {
      inv := hi₂.of_low hlt (fun c' hc' => storeMem_blocks_ne (by bomega)) (by rw [storeMem_next]; exact Nat.le_refl _)
        (hok₂.storeMem (fun blk h => by rw [hbA₂] at h; cases h; exact hsA) _ _) (hi₂.ext.of_ext storeMem_extCalls')
      hc := by bomega
      cn := by rw [storeMem_next]; have := hk₂.next_le; bomega
      ca := by rw [cellVal_storeMem' hcell₂, (mLV_at_int hT).wrap hs8]
      cblk := ⟨blkA₃, hbA₃, haA₃.trans haA⟩ }
    generalize storeMem M₂ c 8 (scan j) = M₃ at hi₃
    have hline : line j = [j.digitChar] ++ ([' '] ++ (longText (reported j) ++ ['\n'])) := rfl
    -- `putchar('0' + v);`
    refine reach_of_rule exec_nullSeq hP₀ ?_
    refine only_exprS.reach hP₀ ?_
    obtain ⟨-, ⟨blkc, hbc, halc, hkc⟩⟩ := hi₃.inv.pb
    refine Exec.reach (exec_call1 notAsm_discard (refBlock_global (a := mAt u b c) hL.pl.resolvePc)
      (pv_digitV hT hi₃.inv.cv (by omega) (by omega) ld') _ .src) hP₀ ?_
    rintro _ ⟨fpa, -, rfl⟩
    refine reach_putchar hW hL.pl.contract hL.pl.noret notAsm_discard ⟨blkc, hbc, halc, hkc⟩ rfl
      (by rw [hT]; rfl) (by rw [hT]; rfl) rfl (by rw [hT]; rfl) (hi₃.inv.ext.callOK hd₀ rfl _) hi₃.inv.ok.envClosed hi₃.inv.ok.sharedResolved hP₀
      ?_ ?_
    · intro sp
      rw [digit_arg j (by omega)]
      have := WritesPre.call (cs := []) (ch := j.digitChar) (sp := sp) Writes.nil
      simp only [List.nil_append] at this
      exact hPre [j.digitChar] _ _ rfl this
    intro sp₁ hh₁ t₁ knr₁ rv₁ ops₁ hx₁ hr₁
    rw [digit_arg j (by omega)] at hr₁ ⊢
    have hw₁ := Writes.single (sp := sp₁) hr₁
    have hi₄ := hi₃.recordExt hx₁
    have hPa : P (log₀ ++ evs ++ [.extCall "putchar" [.mk 32 (charArg j.digitChar)] sp₁,
        .extRet (some (.mk 32 rv₁)) ops₁]) := hPre _ _ _ hline (WritesPre.done hw₁)
    refine reach_of_rule (fun h => only_discardV.exec (exec_nullSeq h)) hPa ?_
    -- `putchar(' ');`
    refine only_exprS.reach hPa ?_
    obtain ⟨-, ⟨blkc, hbc, halc, hkc⟩⟩ := hi₄.inv.pb
    refine Exec.reach (exec_call1 notAsm_discard (refBlock_global (a := mAt u b c) hL.pl.resolvePc) (v := 32) rfl _
      .src) hPa ?_
    rintro _ ⟨fpa, -, rfl⟩
    refine reach_putchar hW hL.pl.contract hL.pl.noret notAsm_discard ⟨blkc, hbc, halc, hkc⟩ rfl
      (by rw [hT]; rfl) (by rw [hT]; rfl) rfl (by rw [hT]; rfl) (hi₄.inv.ext.callOK hd₀ rfl _) hi₄.inv.ok.envClosed hi₄.inv.ok.sharedResolved hPa
      ?_ ?_
    · intro sp
      rw [← charArg_sp]
      have := hPre ([j.digitChar] ++ [' ']) _ _ rfl (WritesPre.call (sp := sp) hw₁)
      simpa only [List.append_assoc] using this
    intro sp₂ hh₂ t₂ knr₂ rv₂ ops₂ hx₂ hr₂
    rw [← charArg_sp] at hr₂ ⊢
    have hw₂ := hw₁.append (Writes.single (sp := sp₂) hr₂)
    have hi₅ := hi₄.recordExt hx₂
    have hPb : P (log₀ ++ evs ++ ([.extCall "putchar" [.mk 32 (charArg j.digitChar)] sp₁,
        .extRet (some (.mk 32 rv₁)) ops₁] ++ [.extCall "putchar" [.mk 32 (charArg ' ')] sp₂,
        .extRet (some (.mk 32 rv₂)) ops₂])) := hPre ([j.digitChar] ++ [' ']) _ _ rfl (WritesPre.done hw₂)
    rw [← List.append_assoc] at hPb
    refine reach_of_rule (fun h => only_discardV.exec (exec_nullSeq h)) hPb ?_
    -- `print_long(at == 12 ? -1 : at);`
    refine only_exprS.reach hPb ?_
    have hz := reported_bounds (j : Int)
    have hcond : CondOK (mX L (mAt u b c)) ((M₃.recordExt "putchar" hh₁ (ExtCallOK.record hx₁)).recordExt "putchar" hh₂ (ExtCallOK.record hx₂))
        (.mk (.cmp .eq (.signed 64) (rdAt ls[0]! ls[1]!) (cL 12 ls[2]! ls[3]!) false) tI .rvalue ls[4]!)
        (.mk (.conv .usualArith (.mk (.unary .neg (.signed 32) (.mk (.intConst 1) tI .rvalue ls[5]!)) tI .rvalue
          ls[6]!) false false []) tL .rvalue ls[7]!)
        (rdAt ls[8]! ls[9]!) tL ((if (scan j : Int) = 12 then 1 else 0 : Int) != 0) (reported j) := by
      refine ⟨⟨_, pv_atEq hT hi₅.ca ls, rfl⟩, ?_, ⟨.long, rfl⟩⟩
      rw [reported_eq]
      by_cases h12 : (scan j : Int) = 12
      · have h12' : scan (j : Int) = 12 := by exact_mod_cast h12
        simp (config := { decide := true }) only [h12', ↓reduceIte]
        exact pv_negOne hT _ _ _
      · have h12' : scan (j : Int) ≠ 12 := fun h => h12 (by exact_mod_cast h)
        simp (config := { decide := true }) only [h12, h12', ↓reduceIte]
        exact pv_rdAt hT hi₅.ca _ _
    refine Exec.reach (exec_call1Cond notAsm_discard (refBlock_global (a := mAt u b c) hL.pl.resolve) hcond _ .src)
      hPb ?_
    rintro _ ⟨fpa, hfa, rfl⟩
    have hz0 : -2 ^ 63 ≤ reported j := by omega
    have hz1 : reported j < 2 ^ 63 := by omega
    refine reach_ready1_internal notAsm_discard (pl_callsInternal hL.pl hi₅.inv.pb)
      ⟨_, pl_callStep hL.pl rfl hi₅.inv.ok hi₅.inv.pb rfl hz0 hz1 hfa⟩ hPb fun st hs => ?_
    rw [pl_callStep_inv hL.pl hi₅.inv.pb hz0 hz1 hs]
    refine hp hW (reported j) ⟨by omega, by omega⟩ _ _ _ hi₅.inv.ok hi₅.inv.ext hi₅.inv.pb (fun p hp' => ?_)
      fun evs₃ M₄ a' hw₃ hfn hk₃ hok₃ hext₃ => ?_
    · have := hPre ([j.digitChar] ++ [' '] ++ longText (reported j)) ['\n'] _ (by rw [hline]; simp)
        (WritesPre.prepend hw₂ hp')
      simpa only [List.append_assoc] using this
    have hi₆ := hi₅.keepsE hlt hk₃ hok₃ hext₃
    have hw₃' := hw₂.append hw₃
    have hPc : P (log₀ ++ evs ++ ([.extCall "putchar" [.mk 32 (charArg j.digitChar)] sp₁,
        .extRet (some (.mk 32 rv₁)) ops₁] ++ [.extCall "putchar" [.mk 32 (charArg ' ')] sp₂,
        .extRet (some (.mk 32 rv₂)) ops₂] ++ evs₃)) :=
      hPre ([j.digitChar] ++ [' '] ++ longText (reported j)) ['\n'] _ (by rw [hline]; simp) (WritesPre.done hw₃')
    simp only [List.append_assoc] at hPc
    refine reach_of_rule (fun h => exec_retVoid (by rw [hfn]; rfl) (by rw [hfn]; exact plDecl_noreturn L) h)
      (by simpa only [List.append_assoc] using hPc) ?_
    refine reach_of_rule exec_nullSeq (by simpa only [List.append_assoc] using hPc) ?_
    -- `putchar('\n');`
    refine only_exprS.reach (by simpa only [List.append_assoc] using hPc) ?_
    obtain ⟨-, ⟨blkc, hbc, halc, hkc⟩⟩ := hi₆.inv.pb
    refine Exec.reach (exec_call1 notAsm_discard (refBlock_global (a := mAt u b c) hL.pl.resolvePc) (v := 10) rfl _
      .src) (by simpa only [List.append_assoc] using hPc) ?_
    rintro _ ⟨fpa, -, rfl⟩
    refine reach_putchar hW hL.pl.contract hL.pl.noret notAsm_discard ⟨blkc, hbc, halc, hkc⟩ rfl
      (by rw [hT]; rfl) (by rw [hT]; rfl) rfl (by rw [hT]; rfl) (hi₆.inv.ext.callOK hd₀ rfl _) hok₃.envClosed hok₃.sharedResolved
      (by simpa only [List.append_assoc] using hPc) ?_ ?_
    · intro sp
      rw [← charArg_nl]
      have := hPre ([j.digitChar] ++ [' '] ++ longText (reported j) ++ ['\n']) [] _ (by rw [hline]; simp)
        (WritesPre.call (sp := sp) hw₃')
      simpa only [List.append_assoc] using this
    intro sp₄ hh₄ t₄ knr₄ rv₄ ops₄ hx₄ hr₄
    rw [← charArg_nl] at hr₄ ⊢
    have hw₄ := hw₃'.append (Writes.single (sp := sp₄) hr₄)
    have hi₇ := hi₆.recordExt hx₄
    have hlj : [j.digitChar] ++ [' '] ++ longText (reported j) ++ ['\n'] = line j := by rw [hline]; simp
    rw [hlj] at hw₄
    have hwl := hw₄
    have hPd := hPl _ (WritesPre.done hwl)
    -- The end of the block, then `v++`.
    have hm := hi₇.free hlt
    have hj1 : -2 ^ 31 ≤ (j : Int) + 1 := by omega
    have hj2 : (j : Int) + 1 < 2 ^ 31 := by omega
    have hinc : Inc (mX L (mAt u b c)) ((M₄.recordExt "putchar" hh₄ (ExtCallOK.record hx₄)).freeAll [c]) (lvI "v" lst[0]!) true
        (.signed 32) tI (b + 1) 4 true 4 (j : Int) ((j : Int) + 1) .int :=
      ⟨⟨.local "v", tI, lst[0]!, rfl, mAt_v u b c, rfl, declVol_mAt (.inr (.inl rfl)), access_tI hT, rfl⟩, hm.cv,
        ⟨.int, true, 32, rfl, rfl, by
          rw [convInt_int hT (by omega) (by omega)]; exact intArith_add_signed ⟨by simp; omega, by simp; omega⟩⟩⟩
    refine reach_of_rule (fun h => only_discardV.exec (exec_nullSeqEnd (exec_nullEnd (exec_nullForIncDec hinc h))))
      (by simpa only [List.append_assoc] using hPd) ?_
    rw [convInt_int hT hj1 hj2]
    have hw' := hw.append hwl
    rw [← out_succ] at hw'
    have := ih (j + 1) (by omega) _ _ (mAt u b c) (.inr ⟨c, rfl⟩)
      (by have := hm.storeV hlt (x' := (j : Int) + 1) ⟨hj1, hj2⟩; push_cast; exact this) hw'
    simp only [List.append_assoc] at this ⊢
    exact this
end

end TrackerTheorems.Ptrdiff
