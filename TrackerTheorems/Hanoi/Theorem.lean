/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Hanoi.Whole
import TrackerTheorems.Top.Program

/-!
# hanoi: the C theorem

`c_spec : CSpec`, from the full description `c_run` (every behaviour
has the outcome `Common.Outcome output`) and the first number of
`output` (`output_first`: the number of moves for 27 discs,
`2 ^ 27 - 1 = 134217727`). `c_run` is `Top.c_run` of the program's
facts (`facts`): its link (`TrackerTheorems/Hanoi/Whole.lean`), the
memory at `main`'s entry (`MainPre`, `mainPre_start`: the environment's
operations before the call in, which read no modeled memory
(`Libc.NoReads`), keep the function blocks, and keep the statics
private and zero, `static_after`), and `main`'s proof (`main_spec`,
which makes the calls of `hanoi` and of `putchar` for `output`, each
answered as the contract allows, and returns 0).
-/

namespace TrackerTheorems.Hanoi

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Main VerifiedCC.Logic LeanCFrontend
  LeanCFrontend.Ast TrackerTheorems.Run TrackerTheorems.Common

section
variable {o : Compile.Opts} {A : Nat → Prop}

/-- A static's block at startup reads as 0. -/
theorem StaticBlk.cellVal {m : Mem} {b : BlockId} {blk : Block} (hb : m.blocks b = some blk) (h : StaticBlk blk) :
    cellVal m b 8 false 8 = some 0 := by
  have hok : CellOK blk 8 8 := ⟨by decide, h.alive, h.kind, by simp [h.size], by simp [h.align], by decide, h.vol⟩
  have hg : Mem.getBytes blk 0 8 = List.replicate 8 (.int 0) := by
    simp [Mem.getBytes, h.zero, List.range_succ]
  simp only [VerifiedCC.Logic.cellVal, hb, hok, ↓reduceIte, hg]
  rfl

/-- A static's block, kept private and reading 0 by the environment's
operations that read nothing. -/
theorem static_after {m m₁ : Mem} {cs : List PlaceCon} {ops : List EnvOp} (hm : InitMem (linked o) m)
    (hok : MemOK { m with constraints := cs }) (he : Mem.EnvOps A { m with constraints := cs } ops m₁)
    (hr : Libc.NoReads ops) {b : Nat} (h2 : b < 2) :
    (∀ blk, m₁.blocks b = some blk → blk.shared = false) ∧ cellVal m₁ b 8 false 8 = some 0 := by
  obtain ⟨blk, hb, hst⟩ := init_static hm h2
  have hsh := (static_private hm hb h2).1
  have hb₁ : m₁.blocks b = some blk := Top.keep_after hok he hr hb (.inr hsh) (by rw [hst.owner]; simp)
  exact ⟨fun blk' hb' => by rw [hb₁] at hb'; cases hb'; exact hsh, hst.cellVal hb₁⟩

end

/-- **`main`'s precondition at its entry**: no definition of `putchar`
fixed, the blocks of `print_ull`, `putchar` and `hanoi` alive, the next
block id past the symbols', and the statics `moves` and `check` (blocks
0 and 1) private and zero. -/
def MainPre (o : Compile.Opts) (A : Nat → Prop) (m : Mem) : Prop :=
  ExtInv (linked o) (Common.env A) 0 pcFty m ∧ PBlocks 0 4 2 m ∧ HBlock 0 3 m ∧ 6 ≤ m.next ∧
    (∀ b ∈ [0, 1], ∀ blk, m.blocks b = some blk → blk.shared = false) ∧
    cellVal m 0 8 false 8 = some 0 ∧ cellVal m 1 8 false 8 = some 0

/-- The environment's operations on a startup memory before the call in
leave `main`'s precondition. -/
theorem mainPre_start {o : Compile.Opts} {A : Nat → Prop} {m : Mem} {cs : List PlaceCon} {ops : List EnvOp} {m₁ : Mem}
    (hm : InitMem (linked o) m) (hok : MemOK { m with constraints := cs })
    (hops : Mem.EnvOps A { m with constraints := cs } ops m₁) (hr : Libc.NoReads ops) : MainPre o A m₁ := by
  obtain ⟨hp₀, hz₀⟩ := static_after hm hok hops hr (b := 0) (by omega)
  obtain ⟨hp₁, hz₁⟩ := static_after hm hok hops hr (b := 1) (by omega)
  refine ⟨Top.extInv_after hm hok hops hr,
    ⟨Top.defBlock_after hm hok hops hr (b := 4) (by rw [linked_syms]; rfl) (by rfl) (funDefs_pu o),
      Top.extBlock_after hm hok hops hr (b := 2) (by rw [linked_syms]; rfl) (by rfl) (funDefs_putchar o)⟩,
    Top.defBlock_after hm hok hops hr (b := 3) (by rw [linked_syms]; rfl) (by rfl) (funDefs_hanoi o), ?_,
    fun b hb => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> assumption,
    hz₀, hz₁⟩
  have := Top.next_after hm hok hops hr; rw [linked_syms, linked_strs] at this; simpa using this

/-- **The program's facts**, from which its full descriptions follow
(`Top.Facts`). -/
def facts : Top.Facts program output where
  mainDecl := mainDecl
  mainBody := mainBody
  blocks := 6
  blocks_eq o := by rw [linked_syms, linked_strs]; rfl
  ret_int := rfl
  params := mainBody_params
  vol := mainBody_vol
  noreturn := mainDecl_noreturn
  funDefIn_main o _ _ _ _ h hp _ := funDefIn_main o h hp
  startupOK := startupOK
  wf := linked_wf
  memOK_start _ _ _ hm hcs hpl := memOK_start hm hcs hpl
  Pre := MainPre
  start _ _ _ _ _ _ hm hok hops hr := mainPre_start hm hok hops hr
  main o A _ log₀ _ _ _ hpre hok hW hP hk :=
    main_spec (link_hanoi o) (link_pu o A) hW log₀ _ hok hpre.1 hpre.2.1 hpre.2.2.1 hpre.2.2.2.1 hpre.2.2.2.2.1
      (by decide) (by decide) hpre.2.2.2.2.2.1 hpre.2.2.2.2.2.2 hP
      fun evs m k hw hsc hok₂ => hk evs m k _ hw rfl rfl (by rw [hsc]; exact hok₂)

/-! ### The theorem -/

/-- **The full description**: no undefined behaviour, and every
behaviour is the run attempting every character of `output`, in order
(each call answered as the contract allows, `EOF` included), or one of the environment's
stops, breaches and idles after a prefix of it (`Common.Outcome`). -/
theorem c_run : Common.CSpecOf program (Common.Outcome output) := Top.c_run facts

/-- The decimal digits of a number include no space. -/
theorem space_not_mem_digits (n : Nat) : ' ' ∉ digits n := by
  rw [digits_eq]; intro h
  exact absurd (Nat.isDigit_of_mem_toDigits (by decide) (by decide) h) (by decide)

/-- The decimal digits of a number are bytes. -/
theorem digits_bytes (n : Nat) : Common.Bytes (digits n) := by
  intro c hc
  rw [digits_eq] at hc
  have h := Nat.isDigit_of_mem_toDigits (by decide) (by decide) hc
  simp only [Char.isDigit, Bool.and_eq_true, decide_eq_true_eq] at h
  have : c.val ≤ '9'.val := h.2
  simp only [Char.toNat]
  have : c.val.toNat ≤ 57 := by simpa [UInt32.le_iff_toNat_le] using this
  omega

/-- **The first field of `output`**, up to its first space, is the
decimal representation of `run.length`, `2 ^ 27 - 1`: `134217727`. -/
theorem output_first : Common.Piece ' ' 0 "134217727" output.toList := by
  unfold Common.Piece
  rw [output_toList, run_length]
  generalize run.foldl step 0 = c
  rw [List.append_assoc, List.singleton_append, List.splitOn_append_cons_self_of_not_mem (space_not_mem_digits _)]
  simp only [List.getElem?_cons_zero, Option.some.injEq]
  rw [digits_eq]
  decide +kernel

/-- `output`'s characters are bytes (ASCII digits, a space and a newline). -/
theorem output_bytes : Common.Bytes output.toList := by
  rw [output_toList]
  generalize run.foldl step 0 = c
  generalize run.length = n
  intro ch hch
  simp only [List.mem_append, List.mem_singleton] at hch
  rcases hch with (h | rfl) | (h | rfl)
  · exact digits_bytes n ch h
  · decide
  · exact digits_bytes c ch h
  · decide

/-- **The C theorem** (`Spec.lean`, `CSpec`), from the full description. -/
theorem c_spec : CSpec := c_run.mono (Common.says_of_outcome output_bytes output_first)

end TrackerTheorems.Hanoi
