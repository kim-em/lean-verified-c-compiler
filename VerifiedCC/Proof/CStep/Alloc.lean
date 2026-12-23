/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.CStep.Mem
import VerifiedCC.Proof.CStep.Size

/-!
# Allocating automatic objects

Shared C-step helper lemmas about `AllocLocals` (entering a block) and
`BindParams` (entering a function): they keep the memory invariant, bind
exactly the names they allocate, to fresh, distinct, live blocks of the
units, of the sizes of the objects' types (`allocLocals_facts`,
`bindParams_facts`).
-/

namespace VerifiedCC.Proof.CStep

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.C VerifiedCC.C.Mem

/-- Every local the activation binds has a block of its object's size. -/
def BoundOK (L : Linked) (a : Act) (m : Mem) : Prop :=
  ∀ x b, a.locals x = some b → ∃ lv blk, a.localVar x = some lv ∧ m.blocks b = some blk ∧
    objSize L.target (L.comps a.unit) (L.enums a.unit) lv.type.ty = some blk.size

theorem BoundOK.keep {L : Linked} {a : Act} {m m' : Mem} (h : BoundOK L a m) (hk : Keep m m') : BoundOK L a m' := by
  intro x b hx
  obtain ⟨lv, blk, hlv, hb, hs⟩ := h x b hx
  obtain ⟨blk', hb', hs', -⟩ := hk b blk hb
  exact ⟨lv, blk', hlv, hb', by rw [hs']; exact hs⟩

/-- The activation binds distinct locals to distinct blocks. -/
def LocInj (a : Act) : Prop := ∀ x y b, a.locals x = some b → a.locals y = some b → x = y

/-- What allocating the objects `names` of an activation does. -/
structure AllocFacts (L : Linked) (a : Act) (m : Mem) (names : List String) (a' : Act) (m' : Mem)
    (bs : List BlockId) : Prop where
  minv : MInv m'
  keep : Keep m m'
  unit : a'.unit = a.unit
  fn : a'.fn = a.fn
  body : a'.body = a.body
  resDest : a'.resDest = a.resDest
  outDest : a'.outDest = a.outDest
  va : a'.va = a.va
  other : ∀ x, x ∉ names → a'.locals x = a.locals x
  bound : ∀ x ∈ names, ∃ b ∈ bs, a'.locals x = some b
  nodup : bs.Nodup
  fresh : ∀ b ∈ bs, m.next ≤ b
  next : m.next ≤ m'.next
  live : ∀ b ∈ bs, ∃ blk, m'.blocks b = some blk ∧ blk.alive = true ∧ blk.owner = .unit
  boundOK : BoundOK L a m → BoundOK L a' m'
  inj : LocInj a → (∀ x b, a.locals x = some b → b < m.next) → LocInj a'
  onto : names.Nodup → ∀ b ∈ bs, ∃ x ∈ names, a'.locals x = some b

theorem bind_locals (a : Act) (x : String) (b : BlockId) (y : String) :
    (a.bind x b).locals y = if y = x then some b else a.locals y := rfl

theorem keep_alive_unit {m m' : Mem} (h : Keep m m') {b : BlockId}
    (hb : ∃ blk, m.blocks b = some blk ∧ blk.alive = true ∧ blk.owner = .unit) :
    ∃ blk, m'.blocks b = some blk ∧ blk.alive = true ∧ blk.owner = .unit := by
  obtain ⟨blk, hb, ha, ho⟩ := hb
  obtain ⟨blk', hb', -, ho', ha'⟩ := h b blk hb
  exact ⟨blk', hb', ha' ha (by rw [ho]; nofun), ho'.trans ho⟩

theorem AllocFacts.nil {L : Linked} {a : Act} {m : Mem} (hw : MInv m) : AllocFacts L a m [] a m [] where
  minv := hw
  keep := Keep.refl m
  unit := rfl
  fn := rfl
  body := rfl
  resDest := rfl
  outDest := rfl
  va := rfl
  other _ _ := rfl
  bound _ h := by cases h
  nodup := List.nodup_nil
  fresh _ h := by cases h
  next := Nat.le_refl _
  live _ h := by cases h
  boundOK := id
  inj h _ := h
  onto _ _ h := by cases h

theorem next_of_pres {m m' : Mem} (h : Keep m m') (hw : MInv m') : ∀ b blk, m.blocks b = some blk → b < m'.next :=
  fun b blk hb => by obtain ⟨blk', hb', -⟩ := h b blk hb; exact hw.lt_next hb'

/-- One allocation, of a block of `n` bytes for `x`, then whatever `m₁`
does to it (a store, for a parameter), then the rest. -/
theorem AllocFacts.cons {L : Linked} {a : Act} {m : Mem} {x : String} {xs : List String} {n al : Nat}
    {ty : DeclTy} {kd : BlockKind} {rl : Bool} {a' : Act} {m₁ m' : Mem} {bs : List BlockId} (hw : MInv m)
    (hc : ∃ pl, Consistent (m.alloc n al ty kd .unit rl).1 pl) (hm₁ : Pres (m.alloc n al ty kd .unit rl).1 m₁)
    (hn₁ : m₁.next = (m.alloc n al ty kd .unit rl).1.next)
    (hlv : ∃ lv, a.localVar x = some lv ∧ objSize L.target (L.comps a.unit) (L.enums a.unit) lv.type.ty = some n)
    (ih : MInv m₁ → AllocFacts L (a.bind x m.next) m₁ xs a' m' bs) :
    AllocFacts L a m (x :: xs) a' m' (m.next :: bs) := by
  obtain ⟨hw₀, hk₀⟩ := alloc_pres hc hw
  obtain ⟨hw₁, hk₁⟩ := hm₁ hw₀
  have ih := ih hw₁
  have hn : m₁.next = m.next + 1 := by rw [hn₁]; rfl
  have hk := hk₀.trans (hk₁.trans ih.keep)
  have hnew : ∃ blk, m₁.blocks m.next = some blk ∧ blk.alive = true ∧ blk.owner = .unit ∧ blk.size = n := by
    obtain ⟨blk', hb', hs, ho, ha⟩ := hk₁ m.next _ (alloc_new m n al _ _)
    exact ⟨blk', hb', ha rfl (by simp [newBlock]), by simpa [newBlock] using ho, by simpa [newBlock] using hs⟩
  refine ⟨ih.minv, hk, ih.unit, ih.fn, ih.body, ih.resDest, ih.outDest, ih.va, fun y hy => ?_, fun y hy => ?_, ?_, fun b hb => ?_, ?_,
    fun b hb => ?_, fun hbo => ih.boundOK fun y b hy => ?_, fun hi hlt => ih.inj ?_ ?_, fun hnd b hb => ?_⟩
  · have hne : y ≠ x := fun h => hy (by rw [h]; exact List.mem_cons_self ..)
    rw [ih.other y (fun h => hy (List.mem_cons_of_mem _ h))]
    simp only [bind_locals, hne, ↓reduceIte]
  · by_cases hyx : y ∈ xs
    · obtain ⟨b, hb, he⟩ := ih.bound y hyx
      exact ⟨b, List.mem_cons_of_mem _ hb, he⟩
    · rcases List.mem_cons.1 hy with rfl | hy
      · exact ⟨m.next, List.mem_cons_self .., by rw [ih.other y hyx]; simp [bind_locals]⟩
      · exact absurd hy hyx
  · have hle : m.next ≤ m₁.next := by rw [hn]; exact Nat.le_succ _
    exact List.nodup_cons.2 ⟨fun h => by
      have := ih.fresh _ h
      rw [hn] at this; exact Nat.not_succ_le_self _ this, ih.nodup⟩
  · rcases List.mem_cons.1 hb with rfl | hb
    · exact Nat.le_refl _
    · exact Nat.le_trans (by rw [hn]; exact Nat.le_succ _) (ih.fresh b hb)
  · exact Nat.le_trans (by rw [hn]; exact Nat.le_succ _) ih.next
  · rcases List.mem_cons.1 hb with rfl | hb
    · obtain ⟨blk, h1, h2, h3, -⟩ := hnew
      exact keep_alive_unit ih.keep ⟨blk, h1, h2, h3⟩
    · exact ih.live b hb
  · rw [bind_locals] at hy
    have hbody : (a.bind x m.next).localVar = a.localVar := rfl
    rw [hbody]
    split at hy
    · rename_i hyx; subst hyx; cases hy
      obtain ⟨lv, hlv, hsz⟩ := hlv
      obtain ⟨blk, h1, -, -, h4⟩ := hnew
      exact ⟨lv, blk, hlv, h1, by rw [h4]; exact hsz⟩
    · exact (hbo.keep (hk₀.trans hk₁)) y b hy
  · intro y z b hy hz
    rw [bind_locals] at hy hz
    split at hy <;> split at hz
    · rename_i h1 h2; rw [h1, h2]
    · cases hy; exact absurd (hlt z _ hz) (Nat.lt_irrefl _)
    · cases hz; exact absurd (hlt y _ hy) (Nat.lt_irrefl _)
    · exact hi y z b hy hz
  · intro y b hy
    rw [bind_locals] at hy
    rw [hn]
    split at hy
    · cases hy; exact Nat.lt_succ_self _
    · exact Nat.lt_succ_of_lt (hlt y b hy)
  · obtain ⟨hx, hnd'⟩ := List.nodup_cons.1 hnd
    rcases List.mem_cons.1 hb with rfl | hb
    · exact ⟨x, List.mem_cons_self .., by rw [ih.other x hx]; simp [bind_locals]⟩
    · obtain ⟨y, hy, he⟩ := ih.onto hnd' b hb
      exact ⟨y, List.mem_cons_of_mem _ hy, he⟩

/-- **Entering a block**. -/
theorem allocLocals_facts {L : Linked} {a : Act} {m : Mem} {xs : List String} {a' : Act} {m' : Mem}
    {bs : List BlockId} (h : AllocLocals L a m xs a' m' bs) (hw : MInv m) : AllocFacts L a m xs a' m' bs := by
  induction h with
  | nil => exact AllocFacts.nil hw
  | @cons a m x xs lv n a' m' bs hlv hn hc _ ih =>
    exact AllocFacts.cons hw hc (Pres.refl _) rfl ⟨lv, hlv, hn⟩ ih

theorem initialise_pres {m m' : Mem} {c : Chunk} {al : Nat} {p : Ptr} {v : Val} {b : BlockId} {off : Nat}
    (h : Initialise m c al p v b off m') : Pres m m' := by
  cases h with
  | @mk blk bs _ hb _ =>
    exact (commit_pres m p true).trans
      (pres_update (blk := blk) (blk' := setBytes blk off bs) (by rw [commit_blocks]; exact hb) ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl)

theorem initialise_next {m m' : Mem} {c : Chunk} {al : Nat} {p : Ptr} {v : Val} {b : BlockId} {off : Nat}
    (h : Initialise m c al p v b off m') : m'.next = m.next := by
  cases h; simp only [update_next, commit_next]

theorem initAgg_pres {m m' : Mem} {n al : Nat} {p : Ptr} {bs : List AByte} {b : BlockId} {off : Nat}
    (h : InitAgg m n al p bs b off m') : Pres m m' := by
  cases h with
  | @mk blk _ hb _ =>
    exact (commit_pres m p true).trans
      (pres_update (blk := blk) (blk' := setBytes blk off bs) (by rw [commit_blocks]; exact hb) ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl)

theorem initAgg_next {m m' : Mem} {n al : Nat} {p : Ptr} {bs : List AByte} {b : BlockId} {off : Nat}
    (h : InitAgg m n al p bs b off m') : m'.next = m.next := by
  cases h; simp only [update_next, commit_next]

theorem store_next {m m' : Mem} {c : Chunk} {al : Nat} {p : Ptr} {v : Val} {b : BlockId} {off : Nat}
    (h : Store m c al p v b off m') : m'.next = m.next := by
  cases h; simp only [update_next, commit_next]

/-- **Entering a function**: binding its parameters (whose names find
them in the activation). -/
theorem bindParams_facts {L : Linked} {a : Act} {m : Mem} {ps : List Param} {vs : List Val} {a' : Act} {m' : Mem}
    {bs : List BlockId} (h : BindParams L a m ps vs a' m' bs) (hw : MInv m)
    (hlv : ∀ p ∈ ps, a.localVar p.var.name = some p.var) : AllocFacts L a m (ps.map (·.var.name)) a' m' bs := by
  induction h with
  | nil => exact AllocFacts.nil hw
  | @cons a m p ps v vs n c al m₂ a' m' bs hn _ hc hs _ ih =>
    exact AllocFacts.cons hw hc (initialise_pres hs) (initialise_next hs)
      ⟨p.var, hlv p (List.mem_cons_self ..), objSize_of_sizeOf hn⟩
      fun hw₂ => ih hw₂ fun q hq => hlv q (List.mem_cons_of_mem _ hq)
  | @consFlt a m p ps v vs n c al m₂ a' m' bs _ _ _ _ _ hn _ hc _ _ _ _ _ _ hs _ ih =>
    exact AllocFacts.cons hw hc (initialise_pres hs) (initialise_next hs)
      ⟨p.var, hlv p (List.mem_cons_self ..), objSize_of_sizeOf hn⟩
      fun hw₂ => ih hw₂ fun q hq => hlv q (List.mem_cons_of_mem _ hq)
  | @consAgg a m p ps c bs ws vs n m₂ a' m' bs' _ _ hn _ hc _ hs _ ih =>
    exact AllocFacts.cons hw hc (initAgg_pres hs) (initAgg_next hs)
      ⟨p.var, hlv p (List.mem_cons_self ..), hn⟩
      fun hw₂ => ih hw₂ fun q hq => hlv q (List.mem_cons_of_mem _ hq)

/-- In a list with distinct names, an object is found by its name. -/
theorem find_name {vs : List LocalVar} (hnd : (vs.map (·.name)).Nodup) {v : LocalVar} (hv : v ∈ vs) :
    vs.find? (·.name == v.name) = some v := by
  induction vs with
  | nil => cases hv
  | cons w vs ih =>
    rw [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.1 hv with rfl | hv
    · simp
    · have hne : w.name ≠ v.name := fun h => hnd.1 (h ▸ List.mem_map_of_mem hv)
      rw [List.find?_cons, show (w.name == v.name) = false by simpa using hne]
      exact ih hnd.2 hv

end VerifiedCC.Proof.CStep
