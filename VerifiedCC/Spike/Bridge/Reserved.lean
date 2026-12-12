/-
Copyright (c) 2026 the lean-verified-c-compiler contributors.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Spike.Bridge.Access

/-!
# The memory bridge: reserved bytes and the environment's use of the stack

Reserved stack bytes (frame overheads, and the pad of a pending external
call) hold no live block, so a source access there is through an invalid
pointer and an environment access there is outside exposed memory. The
environment's use of the free stack below the wait-state stack pointer
touches no live block either.
-/

namespace VerifiedCC.Spike.Bridge

open VerifiedCC.Sem Flat

variable {ta : TA} {lo top sp : Nat} {m : Mem} {f : FMem}

/-- No live block contains address `a`. -/
def NoLive (ta : TA) (m : Mem) (a : Nat) : Prop :=
  ∀ b blk t, m.blocks b = some blk → blk.alive = true → ta b = some t → ¬ (t ≤ a ∧ a < t + blk.size)

theorem Clear.noLive {x y a : Nat} (hc : Clear ta m x y) (h1 : x ≤ a) (h2 : a < y) : NoLive ta m a := by
  intro b blk t hb ha hta ht
  rcases hc b blk t hb ha hta with h | h <;> omega

theorem Clear.mono {x y x' y' : Nat} (hc : Clear ta m x y) (hx : x ≤ x') (hy : y' ≤ y) : Clear ta m x' y' := by
  intro b blk t hb ha hta
  rcases hc b blk t hb ha hta with h | h
  · exact Or.inl (by omega)
  · exact Or.inr (by omega)

theorem ContRel.frame {sp base : Nat} {k : Cont} {k' : FCont} (h : ContRel ta m sp base k k') :
    sp ≤ k'.frame.1 ∧ k'.frame.1 ≤ k'.frame.2 ∧ k'.frame.2 ≤ base ∧ k'.base = base ∧
      Clear ta m k'.frame.1 base := by
  induction h with
  | stop h₁ h₂ _ hc => exact ⟨Nat.le_refl _, h₁, h₂, rfl, hc⟩
  | seq _ ih | loop _ ih => exact ih
  | endScope _ _ _ _ _ ih =>
    obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := ih
    exact ⟨Nat.le_trans (Nat.le_add_right _ _) h₁, h₂, h₃, h₄, h₅⟩

/-- The frame of the activation above a pending call covers that call's pad. -/
theorem PadOK.clear {sp base : Nat} {k : Cont} {k' : FCont} {stk' : List FFrame} (hK : ContRel ta m sp base k k')
    (hP : PadOK k' stk') : ∀ x k₁ env s, stk' = .pending x k₁ env :: s → Clear ta m (base - 16) base := by
  intro x k₁ env s hs
  obtain ⟨-, h₂, -, h₄, h₅⟩ := hK.frame
  have := hP x k₁ env s hs
  exact h₅.mono (by omega) (Nat.le_refl _)

theorem StackRel.reserved {a : Nat} {sp : Nat} {stk : List Frame} {stk' : List FFrame}
    (h : StackRel ta m top sp stk stk')
    (hpad : ∀ x k env s, stk' = .pending x k env :: s → Clear ta m (sp - 16) sp)
    (hr : StackReserved stk' sp a) : NoLive ta m a := by
  induction h with
  | nil => exact hr.elim
  | internal hK _ hP _ ih =>
    obtain ⟨-, -, h₃, h₄, h₅⟩ := hK.frame
    rcases hr with hr | hr
    · exact h₅.noLive hr.1 (by omega)
    · rw [h₄] at hr; exact ih (hP.clear hK) hr
  | pending hK _ hP _ ih =>
    obtain ⟨-, -, h₃, h₄, h₅⟩ := hK.frame
    rcases hr with hr | hr | hr
    · exact (hpad _ _ _ _ rfl).noLive hr.1 hr.2
    · exact h₅.noLive hr.1 (by omega)
    · rw [h₄] at hr; exact ih (hP.clear hK) hr

theorem run_reserved {a sp base : Nat} {k : Cont} {k' : FCont} {stk : List Frame} {stk' : List FFrame}
    (hK : ContRel ta m sp base k k') (hP : PadOK k' stk') (hS : StackRel ta m top base stk stk')
    (hr : RunReserved k' stk' a) : NoLive ta m a := by
  obtain ⟨-, -, h₃, h₄, h₅⟩ := hK.frame
  rcases hr with hr | hr
  · exact h₅.noLive hr.1 (by omega)
  · rw [h₄] at hr; exact hS.reserved (hP.clear hK) hr

/-- At a wait state, the pad below the stack pointer holds no live block. -/
theorem Inv.padClear (hI : Inv ta lo top sp m f) : Clear ta m (sp - 16) sp := by
  intro b blk t hb ha hta
  have := hI.loLe
  rcases hI.stackFree b blk t hb ha hta with h | h
  · exact Or.inl (by omega)
  · exact Or.inr h

theorem wait_reserved (hI : Inv ta lo top sp m f) {a : Nat} {stk : List Frame} {stk' : List FFrame}
    (hS : StackRel ta m top sp stk stk') (hr : StackReserved stk' sp a) : NoLive ta m a :=
  hS.reserved (fun _ _ _ _ _ => hI.padClear) hr

/-- A region `[x, sp)` with `lo ≤ x` holds no live block. -/
theorem Inv.clear (hI : Inv ta lo top sp m f) {x : Nat} (h : lo ≤ x) : Clear ta m x sp := by
  intro b blk t hb ha hta
  rcases hI.stackFree b blk t hb ha hta with h' | h'
  · exact Or.inl (by omega)
  · exact Or.inr h'

/-- A source access through a well-formed pointer touches only live bytes. -/
theorem Inv.resolve_live (hI : Inv ta lo top sp m f) {p : Ptr} {t n : Nat} {b : BlockId} {off : Nat}
    (hp : PtrTgt ta m p t) (h : Mem.Resolve m p n b off) {i : Nat} (hi : i < n) (hn : NoLive ta m (t + i)) :
    False := by
  obtain ⟨blk, a, hb, hal, hta, hoff, rfl⟩ := hI.resolve hp h
  exact hn b blk a hb hal hta ⟨by omega, by omega⟩

/-! ### The environment -/

theorem applyWrites_live : ∀ {m m' : Mem} {w : Writes}, Mem.ApplyWrites m w m' → ∀ aw ∈ w,
    ∃ b blk base, m.blocks b = some blk ∧ blk.alive = true ∧ blk.addr = some base ∧
      base ≤ aw.1 ∧ aw.1 < base + blk.size
  | _, _, _, .nil, _, h => by cases h
  | m, _, _, @Mem.ApplyWrites.cons _ _ a v w b blk base he hrest, aw, hmem => by
    obtain ⟨hb, hal, -, hadd, h1, h2⟩ := he
    rcases List.mem_cons.1 hmem with rfl | hmem
    · exact ⟨b, blk, base, hb, hal, hadd, h1, h2⟩
    · obtain ⟨b', blk', base', hb', hal', hadd', h1', h2'⟩ := applyWrites_live hrest aw hmem
      by_cases hbb : b' = b
      · subst hbb
        simp at hb'; subst hb'
        exact ⟨b', blk, base', hb, hal', hadd', h1', h2'⟩
      · simp [hbb] at hb'
        exact ⟨b', blk', base', hb', hal', hadd', h1', h2'⟩

/-- Writing a block's bytes keeps bytes free of live blocks. -/
theorem NoLive.setBytes {R : Nat → Prop} (hR : ∀ a, R a → NoLive ta m a) {b : BlockId} {blk : Block}
    (hb : m.blocks b = some blk) (off : Nat) (bs : List AByte) :
    ∀ a, R a → NoLive ta (m.update b (Mem.setBytes blk off bs)) a := by
  intro a hr b' blk' t hb' hal hta
  by_cases h : b' = b
  · subst h; simp [Mem.update] at hb'; subst hb'; exact hR a hr b' blk t hb hal hta
  · simp [Mem.update, h] at hb'; exact hR a hr b' blk' t hb' hal hta

theorem Inv.not_exposedAt (hI : Inv ta lo top sp m f) {a : Nat} (hn : NoLive ta m a) :
    ∀ b blk base, ¬ Mem.ExposedAt m a b blk base := by
  intro b blk base he
  obtain ⟨hb, hal, -, hadd, h1, h2⟩ := he
  exact hn b blk base hb hal (hI.revealed b blk base hb hadd) ⟨h1, h2⟩

/-- A flat environment response whose first violation is an access to a
byte that holds no live block breaks the source contract (at that access,
or earlier). -/
theorem Inv.envBadAccess (hI : Inv ta lo top sp m f) {R : Nat → Prop} (hR : ∀ a, R a → NoLive ta m a)
    {r : Reads} {w : Writes} (h : Flat.EnvBadAccess R f r w) : Mem.EnvBadAccess m r w := by
  induction h generalizing m with
  | readBad hr => exact .readBad (hI.not_exposedAt (hR _ hr))
  | @read f₀ a v r w _ hv _ ih =>
    by_cases hex : ∃ b blk base, Mem.ExposedAt m a b blk base
    · obtain ⟨b, blk, base, he⟩ := hex
      exact .read (hI.readOK hv he) (ih hI hR)
    · exact .readBad fun b blk base h => hex ⟨b, blk, base, h⟩
  | writeBad hr => exact .writeBad (hI.not_exposedAt (hR _ hr))
  | @write f₀ f₁ a v w _ hwb _ ih =>
    by_cases hex : ∃ b blk base, Mem.ExposedAt m a b blk base
    · obtain ⟨b, blk, base, he⟩ := hex
      exact .write he (ih (hI.envWrite hwb he) (NoLive.setBytes hR he.1 _ _))
    · exact .writeBad fun b blk base h => hex ⟨b, blk, base, h⟩

/-- The environment's use of the free stack below `sp` touches no live block. -/
theorem Inv.envMem (hI : Inv ta lo top sp m f) {f₀ f' : FMem}
    (hmap : ∀ a, lo ≤ a → a < top → (f₀ a).isSome) (he : EnvMem lo sp f₀ f f') : Inv ta lo top sp m f' :=
  { hI with
    contents := fun b blk a i hb hal hta hi => by
      obtain ⟨w, hw, hr⟩ := hI.contents b blk a i hb hal hta hi
      refine ⟨w, ?_, hr⟩
      have : ¬ (lo ≤ a + i ∧ a + i < sp) := by
        rcases hI.stackFree b blk a hb hal hta with h | h <;> omega
      rw [(he (a + i)).2 this, hw]
    mapped := fun a h1 h2 => by
      by_cases h : lo ≤ a ∧ a < sp
      · rw [(he a).1 h]; exact hmap a h1 h2
      · rw [(he a).2 h]; exact hI.mapped a h1 h2 }

/-- A returning activation's use of its frame overhead touches no live block. -/
theorem Inv.frameMem (hI : Inv ta lo top sp m f) {f' : FMem} {x y : Nat} (hc : Clear ta m x y)
    (he : FrameMem x y f f') : Inv ta lo top sp m f' :=
  { hI with
    contents := fun b blk a i hb hal hta hi => by
      obtain ⟨w, hw, hr⟩ := hI.contents b blk a i hb hal hta hi
      refine ⟨w, ?_, hr⟩
      have : ¬ (x ≤ a + i ∧ a + i < y) := by
        rcases hc b blk a hb hal hta with h | h <;> omega
      rw [(he (a + i)).2 this, hw]
    mapped := fun a h1 h2 => by
      by_cases h : x ≤ a ∧ a < y
      · rw [(he a).1 h]; exact hI.mapped a h1 h2
      · rw [(he a).2 h]; exact hI.mapped a h1 h2 }

theorem FrameMem.refl (x y : Nat) (f : FMem) : FrameMem x y f f := fun _ => ⟨fun _ => rfl, fun _ => rfl⟩

end VerifiedCC.Spike.Bridge
