/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Ssa.Rename

/-!
# Consistent certificates

docs/design/SSA.md, section 3.3. `Ssa.Consistent f₀ c` is what the
simulation needs of the certificate `c` of the function `f₀` (the input
with its fresh entry, `Ssa.pre`), the output being exactly `rwBlocks c
f₀.blocks`: every temporary of `f₀`'s blocks (`Func.vars`) is below
the modulus (C1; `Ssa.modulus` also bounds the temp entry parameter,
`Func.resParam`, which the blocks may not mention, for the output's
single definitions, `Form`), each block's original and new parameters
are distinct and the new ones below the modulus (C3), and along every
edge each temporary live at the target that is neither an original nor
a new parameter there keeps its version (C4). The rewriting itself (C2,
C6) is the definition of the output. Of C5 the simulation uses the
entry part (`eenv`): the entry gives every temporary but its parameters
version 0, the temporary itself, so that a temporary set when the
activation starts (the temp entry parameter, whose value need not be
indeterminate) is read where it was set (`entry_run`,
`StartAt.runAt`).

Also here: the shape of `Ssa.func`'s output (`func_block`,
`func_entry`), and of `Ssa.pre`'s (`pre_block`, `pre_entry`).
-/

namespace VerifiedCC.Proof.Ssa

open VerifiedCC.IR VerifiedCC.IR.Cfg VerifiedCC.Compile.Ssa

/-- **The certificate's conditions** (docs/design/SSA.md, 3.3). -/
structure Consistent (f₀ : Func) (c : Cert) : Prop where
  bound : ∀ x ∈ f₀.vars, x.2.idx < c.N
  nodup : ∀ l b, f₀.block l = some b → (b.params ++ c.phiOf l).Nodup
  phiBound : ∀ l, ∀ x ∈ c.phiOf l, x.2.idx < c.N
  edge : ∀ l b, f₀.block l = some b → ∀ e ∈ b.term.edges, ∀ cb, f₀.block e.target = some cb →
    ∀ x ∈ liveIn f₀ e.target, x ∉ cb.params → x ∉ c.phiOf e.target →
      (c.env e.target).get x = (envAfter (c.env l) (c.baseOf l) b.body).get x
  /-- The entry gives version 0, the temporary itself, to every temporary
  other than its parameters, so that a temporary set at the entry (the
  temp entry parameter, `Func.resParam`) is read where it was set. -/
  eenv : ∀ eb, f₀.block f₀.entry = some eb → ∀ x, x ∉ eb.params → (c.env f₀.entry).get x = 0

/-! ### Lookups -/

theorem lookup_map_snd {g : Label → Block → Block} :
    ∀ (bs : List (Label × Block)) (l : Label),
      (bs.map fun lb => (lb.1, g lb.1 lb.2)).lookup l = (bs.lookup l).map (g l)
  | [], _ => rfl
  | (l', b) :: bs, l => by
    simp only [List.map_cons, List.lookup_cons]
    by_cases h : l = l'
    · subst h; simp
    · have : (l == l') = false := by simpa using h
      simp only [this]; exact lookup_map_snd bs l

theorem lookup_append_some {bs cs : List (Label × Block)} {l : Label} {b : Block}
    (h : bs.lookup l = some b) : (bs ++ cs).lookup l = some b := by
  induction bs with
  | nil => cases h
  | cons p bs ih =>
    obtain ⟨l', b'⟩ := p
    simp only [List.cons_append, List.lookup_cons] at h ⊢
    split at h
    · exact h
    · exact ih h

theorem lookup_append_none {bs cs : List (Label × Block)} {l : Label}
    (h : bs.lookup l = none) : (bs ++ cs).lookup l = cs.lookup l := by
  induction bs with
  | nil => rfl
  | cons p bs ih =>
    obtain ⟨l', b'⟩ := p
    simp only [List.cons_append, List.lookup_cons] at h ⊢
    split at h
    · cases h
    · exact ih h

theorem block_rwBlocks (c : Cert) (bs : List (Label × Block)) (l : Label) :
    (rwBlocks c bs).lookup l = (bs.lookup l).map (rwBlock c l) := lookup_map_snd bs l

/-! ### `Ssa.func` -/

theorem body_ok {f : Func} (h : ok f = true) :
    body f = ((pre f).entry, rwBlocks (cert (pre f)) (pre f).blocks) := by
  simp [body, h]

theorem func_entry {f : Func} (h : ok f = true) : (func f).entry = (pre f).entry := by
  simp [func, body_ok h]

theorem func_block {f : Func} (h : ok f = true) (l : Label) :
    (func f).block l = ((pre f).block l).map (rwBlock (cert (pre f)) l) := by
  simp only [Func.block, func, body_ok h]; exact block_rwBlocks _ _ l

theorem func_slotDecl (f : Func) : (func f).slotDecl = f.slotDecl := rfl
@[simp] theorem func_params (f : Func) : (func f).params = f.params := rfl
@[simp] theorem func_va (f : Func) : (func f).va = f.va := rfl
@[simp] theorem func_sig (f : Func) : (func f).sig = f.sig := rfl
@[simp] theorem func_name (f : Func) : (func f).name = f.name := rfl
@[simp] theorem func_slots (f : Func) : (func f).slots = f.slots := rfl

/-! ### `Ssa.pre` -/

theorem pre_block {f : Func} {l : Label} {b : Block} (h : f.block l = some b) : (pre f).block l = some b := by
  unfold pre
  split
  · exact lookup_append_some h
  · exact h

theorem le_maxLabel {f : Func} {l : Label} {b : Block} (h : (l, b) ∈ f.blocks) : l ≤ maxLabel f := by
  have : ∀ (ls : List Label) (n : Label), l ∈ ls ∨ l ≤ n → l ≤ ls.foldl max n := by
    intro ls
    induction ls with
    | nil => intro n h; simpa using h
    | cons k ls ih =>
      intro n h
      apply ih
      rcases h with h | h
      · rcases List.mem_cons.mp h with rfl | h
        · exact .inr (Nat.le_max_right _ _)
        · exact .inl h
      · exact .inr (Nat.le_trans h (Nat.le_max_left _ _))
  exact this _ 0 (.inl (List.mem_map.mpr ⟨(l, b), h, rfl⟩))

theorem block_fresh (f : Func) : f.block (maxLabel f + 1) = none := by
  cases h : f.block (maxLabel f + 1) with
  | none => rfl
  | some b => exact absurd (le_maxLabel (Func.block_mem h)) (Nat.not_succ_le_self _)

/-- The entry block `Ssa.pre` adds. -/
def entryBlock (f : Func) : Block := { params := [], body := [], term := .jump ⟨f.entry, []⟩ }

/-- **The entry of `Ssa.pre`'s output**: the input's, or a fresh block
jumping to it. -/
theorem pre_entry {f : Func} {eb : Block} (he : f.block f.entry = some eb) :
    (pre f).entry = f.entry ∨
    (pre f).entry ≠ f.entry ∧ (pre f).block (pre f).entry = some (entryBlock f) ∧
      f.block (pre f).entry = none := by
  unfold pre
  split
  · right
    have hf := block_fresh f
    refine ⟨?_, ?_, hf⟩
    · intro h
      have := le_maxLabel (Func.block_mem he); simp only [addEntry] at h
      exact absurd (h ▸ this) (Nat.not_succ_le_self _)
    · simp only [addEntry, Func.block]
      rw [lookup_append_none hf]; simp [entryBlock]
  · left; rfl

end VerifiedCC.Proof.Ssa
