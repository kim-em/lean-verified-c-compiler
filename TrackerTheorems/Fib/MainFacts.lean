/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Fib.MainCall

/-!
# Facts about `main`'s definition and the lines it attempts

Its local `i`, its block's allocation and initialisation, the memory
facts its loop keeps, and the lines it passes to `putchar` (`outL`, the
characters it attempts, whatever the calls return): `output` is the 39
lines.
-/

namespace TrackerTheorems.Fib

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast

/-- `main`'s local `i`. -/
def mainLV : LocalVar := ((Act.start 0 mainDecl mainBody).localVar "i").get!

theorem mainLV_eq (u : Nat) : (Act.start u mainDecl mainBody).localVar "i" = some mainLV := by rfl

theorem mainLV_type : mainLV.type = tInt := by rfl

theorem mainAct_localVar (u : Nat) (bi : BlockId) : (mainAct u bi).localVar "i" = some mainLV := by rfl

theorem mainAct_locals (u : Nat) (bi : BlockId) : (mainAct u bi).locals "i" = some bi := by
  simp [mainAct, Act.bind]

/-- `i`'s block, allocated in `m`. -/
abbrev iAlloc (L : Linked) (u : Nat) (m : Mem) : Mem × BlockId :=
  m.alloc 4 (localAlign L.target (L.comps u) mainLV) (volRanges L.target (L.comps u) 4 mainLV.type)
    (localKind mainLV.type) (regLike := regLikeIn mainBody mainLV)

theorem iAlloc_snd {L : Linked} {u : Nat} (m : Mem) : (iAlloc L u m).2 = m.next := by simp [Mem.alloc]

section
variable {L : Linked} {u : Nat} (hT : L.target = Target.x86_64_linux)
include hT

theorem localAlign_i : localAlign L.target (L.comps u) mainLV = 4 := by rw [hT]; rfl

theorem iAlloc_eq (m : Mem) : iAlloc L u m = m.alloc 4 4 [] (.object true) .unit (regLikeIn mainBody mainLV) := by
  simp only [iAlloc, localAlign_i hT, mainLV_type, volRanges_int hT]; rfl

theorem allocLocals_main {m : Mem} (hpl : ∃ pl, Consistent (iAlloc L u m).1 pl) :
    AllocLocals L (Act.start u mainDecl mainBody) m ["i"] (mainAct u m.next) (iAlloc L u m).1 [m.next] := by
  have h : AllocLocals L (Act.start u mainDecl mainBody) m ["i"]
      ((Act.start u mainDecl mainBody).bind "i" (iAlloc L u m).2) (iAlloc L u m).1 [(iAlloc L u m).2] :=
    AllocLocals.cons (mainLV_eq u) (by rw [mainLV_type, hT]; rfl) hpl .nil
  rwa [iAlloc_snd] at h

theorem iAlloc_cellAt (m : Mem) : CellAt (iAlloc L u m).1 m.next 4 4 := by
  rw [iAlloc_eq hT]; exact cellAt_alloc (by decide) (by decide) (by decide) (by decide)
end

/-! ### Memory -/

theorem _root_.VerifiedCC.Logic.MemOK.resetOf {m m' : Mem} (h : MemOK m) {b : BlockId} {n : Nat}
    (hb : ∀ blk, m.blocks b = some blk → blk.shared = false) (hr : ResetOf m b n m') : MemOK m' := by
  rcases hr with rfl | ⟨blk, hblk, -, -, rfl⟩
  · exact h
  have hsh := hb blk hblk
  refine h.of_flags ((VerifiedCC.Proof.CStep.pres_update (blk' := Mem.setBytes blk 0 (List.replicate n .undef)) hblk
    ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl) h.minv).1 ?_ (fun c hc => h.cons c (by simpa [Mem.update] using hc))
    (fun b' blk' hb' => ?_)
    (fun b' blk₀ hb' hs => ?_)
  · intro b' blk' d hb' hd
    by_cases e : b' = b
    · subst e; simp [Mem.update] at hb'; subst hb'
      have := h.clocked b' blk d hblk (by simpa [Mem.setBytes] using hd); simpa [Mem.update] using this
    · simp [Mem.update, e] at hb'; have := h.clocked b' blk' d hb' hd; simpa [Mem.update] using this
  · by_cases e : b' = b
    · subst e; simp [Mem.update] at hb'; subst hb'
      exact .inr ⟨blk, hblk, rfl, rfl, rfl, fun hs => by rw [hsh] at hs; cases hs⟩
    · simp [Mem.update, e] at hb'; exact .inr ⟨blk', hb', rfl, rfl, rfl, fun _ => rfl⟩
  · by_cases e : b' = b
    · subst e; rw [hblk] at hb'; cases hb'; rw [hsh] at hs; cases hs
    · exact ⟨blk₀, by simp [Mem.update, e, hb'], hs⟩

theorem resetOf_extDefs {m m' : Mem} {b : BlockId} {n : Nat} (hr : ResetOf m b n m') : m'.extDefs = m.extDefs := by
  rcases hr with rfl | ⟨blk, -, -, -, rfl⟩ <;> rfl

theorem storeMem_extDefs (m : Mem) (b : BlockId) (n : Nat) (v : Int) : (storeMem m b n v).extDefs = m.extDefs := by
  unfold storeMem; split <;> rfl

theorem alloc_extDefs (m : Mem) {size align vr kd o rl} : (m.alloc size align vr kd o rl).1.extDefs = m.extDefs := rfl

/-- A block's flags, alive and not shared, survive a store to it. -/
theorem storeMem_flags {m : Mem} {b : BlockId} {blk : Block} (hb : m.blocks b = some blk) (n : Nat) (v : Int) :
    ∃ blk', (storeMem m b n v).blocks b = some blk' ∧ blk'.alive = blk.alive ∧ blk'.shared = blk.shared := by
  simp [storeMem, hb, Mem.update, Mem.setBytes]

theorem resetOf_flags {m m' : Mem} {b : BlockId} {n : Nat} {blk : Block} (hr : ResetOf m b n m')
    (hb : m.blocks b = some blk) :
    ∃ blk', m'.blocks b = some blk' ∧ blk'.alive = blk.alive ∧ blk'.shared = blk.shared := by
  rcases hr with rfl | ⟨blk₀, hb₀, -, -, rfl⟩
  · exact ⟨blk, hb, rfl, rfl⟩
  · rw [hb] at hb₀; cases hb₀; simp [Mem.update, Mem.setBytes]

/-! ### The loop's memory -/

/-- **The memory of `main`'s loop** with `i` equal to `j`. -/
structure LInv (L : Linked) (E : EnvSpec) (u bf bp bc N : Nat) (bi : BlockId) (j : Nat) (m : Mem) : Prop where
  ok : MemOK m
  ext : ExtInv L E u pcFty m
  pb : PBlocks u bp bc m
  fb : FibBlock u bf m
  hN : N ≤ m.next
  bi_lt : bi < m.next
  lt : bf < bi ∧ bp < bi ∧ bc < bi
  cell : cellVal m bi 4 true 4 = some (j : Int)
  iblk : ∃ blk, m.blocks bi = some blk ∧ blk.alive = true ∧ blk.shared = false

section
variable {L : Linked} {E : EnvSpec} {u bf bp bc N : Nat} {bi : BlockId} {j : Nat} {m m' : Mem}

theorem LInv.keeps (h : LInv L E u bf bp bc N bi j m) (hk : KeepsE m m') (hok : MemOK m')
    (hext : ExtInv L E u pcFty m') : LInv L E u bf bp bc N bi j m' where
  ok := hok
  ext := hext
  pb := h.pb.keeps hk h.ok.fresh
  fb := by obtain ⟨blk, hb, ha, hkd⟩ := h.fb; exact ⟨blk, hk.blocks_of h.ok.fresh hb, ha, hkd⟩
  hN := Nat.le_trans h.hN hk.next_le
  bi_lt := Nat.lt_of_lt_of_le h.bi_lt hk.next_le
  lt := h.lt
  cell := by rw [hk.cellVal h.bi_lt]; exact h.cell
  iblk := by obtain ⟨blk, hb, ha, hs⟩ := h.iblk; exact ⟨blk, hk.blocks_of h.ok.fresh hb, ha, hs⟩

theorem LInv.bindExt (h : LInv L E u bf bp bc N bi j m) {hh : Nat} {t : FunType} {knr : Bool} {x : Int}
    (hx : ExtCallOK L E m u "putchar" pcFty [.int .int] [.int x] hh t knr) :
    LInv L E u bf bp bc N bi j (m.bindExt "putchar" hh t knr) where
  ok := h.ok.bindExt _ _ _ _
  ext := ExtInv.bindExt rfl hx
  pb := h.pb
  fb := h.fb
  hN := h.hN
  bi_lt := h.bi_lt
  lt := h.lt
  cell := h.cell
  iblk := h.iblk

theorem LInv.incr (h : LInv L E u bf bp bc N bi j m) (hj : j ≤ 38) :
    LInv L E u bf bp bc N bi (j + 1) (storeMem m bi 4 ((j : Int) + 1)) where
  ok := h.ok.storeMem (fun blk hb => by obtain ⟨blk', hb', -, hs⟩ := h.iblk; rw [hb] at hb'; cases hb'; exact hs) _ _
  ext := h.ext.of_ext (storeMem_extDefs _ _ _ _)
  pb := by
    obtain ⟨⟨blk, hb, ha, hk⟩, blk', hb', ha', hk'⟩ := h.pb
    exact ⟨⟨blk, by rw [storeMem_blocks_ne (by have := h.lt.2.1; bomega), hb], ha, hk⟩,
      blk', by rw [storeMem_blocks_ne (by have := h.lt.2.2; bomega), hb'], ha', hk'⟩
  fb := by
    obtain ⟨blk, hb, ha, hk⟩ := h.fb
    exact ⟨blk, by rw [storeMem_blocks_ne (by have := h.lt.1; bomega), hb], ha, hk⟩
  hN := by rw [storeMem_next]; exact h.hN
  bi_lt := by rw [storeMem_next]; exact h.bi_lt
  lt := h.lt
  cell := by
    rw [cellVal_storeMem' (cellAt_of_cellVal h.cell)]
    rw [wrapInt_signed (by omega) (by omega) (by decide)]; push_cast; rfl
  iblk := by
    obtain ⟨blk, hb, ha, hs⟩ := h.iblk
    obtain ⟨blk', hb', ha', hs'⟩ := storeMem_flags hb 4 ((j : Int) + 1)
    exact ⟨blk', hb', ha'.trans ha, hs'.trans hs⟩
end

/-! ### The lines `main` attempts -/

/-- The line `main` passes to `putchar` for `i`. -/
def lineL (i : Nat) : List Char := digits (fib i) ++ ['\n']

/-- The first `j` lines. -/
def outL (j : Nat) : List Char := (List.range j).flatMap lineL

theorem output_toList : output.toList = outL (fibMax + 1) := by
  simp only [output, outL, String.toList_join, List.flatMap_map]
  congr 1; funext i; simp [lineL, digits]

theorem outL_succ (j : Nat) : outL (j + 1) = outL j ++ lineL j := by
  simp [outL, List.range_succ, List.flatMap_append]

theorem outL_prefix {j n : Nat} (h : j ≤ n) : ∃ rest, outL n = outL j ++ rest := by
  induction n with
  | zero => obtain rfl : j = 0 := by omega
            exact ⟨[], by simp⟩
  | succ n ih =>
    by_cases e : j = n + 1
    · subst e; exact ⟨[], by simp⟩
    · obtain ⟨rest, hr⟩ := ih (by omega)
      exact ⟨rest ++ lineL n, by rw [outL_succ, hr, List.append_assoc]⟩

theorem charArg_nl : Common.charArg '\n' = BitVec.ofInt 32 10 := by decide

theorem _root_.TrackerTheorems.Common.WritesPre.prepend {cs ds : List Char} {evs p : List Event} (hw : Common.Writes cs evs)
    (h : Common.WritesPre ds p) : Common.WritesPre (cs ++ ds) (evs ++ p) := by
  obtain ⟨ds₁, ds₂, e₂, rfl, hw₂, hp⟩ := h
  refine ⟨cs ++ ds₁, ds₂, evs ++ e₂, by simp, hw.append hw₂, ?_⟩
  rcases hp with rfl | ⟨ch, rest, sp, rfl, rfl⟩
  · exact .inl rfl
  · exact .inr ⟨ch, rest, sp, rfl, by simp⟩

end TrackerTheorems.Fib
