/-
Copyright (c) 2026 the lean-verified-c-compiler contributors.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Spike.Bridge
import VerifiedCC.Spike.Bridge.Basic

/-!
# The memory bridge: the simulation invariant

Flat states are related to source states through `ta : TA`, the target
address of every block (fixed once the block exists; a `scope` block gets
the new stack pointer).

* Values: `undef` is related to anything, `int v` to `v`, a pointer to its
  target address (`PtrTgt`, which also says the pointer is well formed), a
  partly indeterminate value to a word with related bytes.
* Bytes: `undef` to anything, `int v` to `v`, the fragment `frag p j` to
  byte `j` of the target address of `p`.
* Memory (`Inv`): every block is placed (aligned, positive, not wrapping);
  revealed addresses are target addresses; exposed blocks are revealed;
  blocks whose lifetimes overlap are disjoint in the target; the bytes of
  live blocks are mapped and related; timestamps are consistent; the stack
  region `[lo, top)` is mapped; no live block lies in `[lo - 16, sp)`; blocks
  of size zero lie outside `(lo - 16, top)`; `lo ≤ sp`.
* Continuations (`ContRel`): `endScope b` is related to `endScope sp₀` when
  `b` is alive, positive-sized, placed at the stack pointer `sp` of its
  scope, and `sp₀ = sp + alignUp (size b)`; `stop` to `stop base sp hi`
  when `sp` (the stack pointer at entry) `≤ hi ≤ base` and no live block
  meets `[sp, base)` (the frame overhead and alignment padding).
* Reserved bytes: frame overheads are covered by `ContRel`; a pending
  external call's pad lies inside the frame of the activation above it
  (`PadOK`), or, at a wait state, in `[lo - 16, sp)` (it is
  `[frameBase sp, sp)`), which holds no live
  block (`stackFree` keeps 16 bytes below `lo` clear).
-/

namespace VerifiedCC.Spike.Bridge

open VerifiedCC.Sem Flat

section Rel
variable (ta : TA) (m : Mem)

/-- `t` is the target address of the pointer `p`, and `p` is well formed:
its block exists and the offset is in bounds or one past the end; an
ambiguous pointer names two adjacent exposed blocks. -/
def PtrTgt : Ptr → Nat → Prop
  | .blk b off, t => ∃ blk a, m.blocks b = some blk ∧ ta b = some a ∧ off ≤ blk.size ∧ t = a + off
  | .addr a, t => t = a.toNat
  | .amb b₁ b₂ _, t => ∃ blk₁ blk₂ a₁, m.blocks b₁ = some blk₁ ∧ m.blocks b₂ = some blk₂ ∧
      ta b₁ = some a₁ ∧ ta b₂ = some t ∧ t = a₁ + blk₁.size ∧ blk₁.exposed = true ∧ blk₂.exposed = true

def ByteRel : AByte → BitVec 8 → Prop
  | .undef, _ => True
  | .int v, w => w = v
  | .frag p j, w => j < 8 ∧ ∃ t, PtrTgt ta m p t ∧ (Mem.bytesOf (BitVec.ofNat 64 t))[j]? = some w

/-- A partly indeterminate value is related to a word whose bytes are
related to its bytes. -/
def ValRel : Val → BitVec 64 → Prop
  | .undef, _ => True
  | .int v, w => w = v
  | .ptr p, w => ∃ t, PtrTgt ta m p t ∧ w = BitVec.ofNat 64 t
  | .mixed bs, w => bs.length = 8 ∧ ∀ i, i < 8 → ByteRel ta m (bs.getD i .undef) ((Mem.bytesOf w).getD i 0)

def LocRel (env : Locals) (env' : FLocals) : Prop := ∀ x, ValRel ta m (env x) (env' x)

end Rel

/-- No live block of `m` meets `[lo, hi)`. -/
def Clear (ta : TA) (m : Mem) (lo hi : Nat) : Prop :=
  ∀ b blk a, m.blocks b = some blk → blk.alive = true → ta b = some a → a + blk.size ≤ lo ∨ hi ≤ a

/-- The memory invariant. `lo` is the lowest stack address, `top` the
initial stack pointer, `sp` the current one. -/
structure Inv (ta : TA) (lo top sp : Nat) (m : Mem) (f : FMem) : Prop where
  alloc : ∀ b, (m.blocks b).isSome ↔ b < m.next
  placed : ∀ b blk, m.blocks b = some blk →
    ∃ a, ta b = some a ∧ a % 8 = 0 ∧ 0 < a ∧ a + blk.size < 2 ^ 64
  revealed : ∀ b blk a, m.blocks b = some blk → blk.addr = some a → ta b = some a
  exposed : ∀ b blk, m.blocks b = some blk → blk.exposed = true → blk.addr.isSome
  disjoint : ∀ b b' blk blk' a a', b ≠ b' → m.blocks b = some blk → m.blocks b' = some blk' →
    ta b = some a → ta b' = some a' → Overlap blk blk' → a + blk.size ≤ a' ∨ a' + blk'.size ≤ a
  contents : ∀ b blk a i, m.blocks b = some blk → blk.alive = true → ta b = some a → i < blk.size →
    ∃ w, f (a + i) = some w ∧ ByteRel ta m (blk.contents i) w
  born : ∀ b blk, m.blocks b = some blk → blk.born < m.clock
  died : ∀ b blk d, m.blocks b = some blk → blk.died = some d → d < m.clock
  aliveIff : ∀ b blk, m.blocks b = some blk → (blk.alive = true ↔ blk.died = none)
  mapped : ∀ a, lo ≤ a → a < top → (f a).isSome
  stackFree : ∀ b blk a, m.blocks b = some blk → blk.alive = true → ta b = some a →
    a + blk.size + 16 ≤ lo ∨ sp ≤ a
  zeroSize : ∀ b blk a, m.blocks b = some blk → ta b = some a → blk.size = 0 → a + 16 ≤ lo ∨ top ≤ a
  loLe : lo ≤ sp
  /-- The recorded comparisons hold of the target addresses (flat
  comparisons are real). -/
  cons : ∀ c ∈ m.constraints, ∃ t₁ t₂, PtrTgt ta m c.p t₁ ∧ PtrTgt ta m c.q t₂ ∧ decide (t₁ = t₂) = c.eq

/-- Continuations. `ContRel ta m sp base k k'`: `k'` resumes with stack
pointer `sp`, and the activation returns to stack pointer `base`. Between
the stack pointer at entry and `base` lies the function's frame overhead
(and alignment padding), which holds no live block. -/
inductive ContRel (ta : TA) (m : Mem) : Nat → Nat → Cont → FCont → Prop
  | stop {sp base hi} : sp ≤ hi → hi ≤ base → base % 8 = 0 → Clear ta m sp base →
      ContRel ta m sp base .stop (.stop base sp hi)
  | seq {sp base s k k'} : ContRel ta m sp base k k' → ContRel ta m sp base (.seq s k) (.seq s k')
  | loop {sp base c body k k'} : ContRel ta m sp base k k' →
      ContRel ta m sp base (.loop c body k) (.loop c body k')
  | endScope {sp base b blk k k'} : m.blocks b = some blk → blk.alive = true → 0 < blk.size →
      ta b = some sp → ContRel ta m (sp + alignUp blk.size) base k k' →
      ContRel ta m sp base (.endScope b k) (.endScope (sp + alignUp blk.size) k')

/-- If the call stack below the activation with continuation `k` is a
pending external call, the activation's frame lies below that call's pad
`[frameBase base, base)` (it may cover the call's return slot, just below
the pad, which the callee may have popped; twenty-third review). -/
def PadOK (k : FCont) (stk : List FFrame) : Prop :=
  ∀ x k₁ env s, stk = .pending x k₁ env :: s → k.frame.2 ≤ frameBase k.base

/-- Call stacks. `StackRel ta m top sp stk stk'`: the top frame resumes with
stack pointer `sp`. -/
inductive StackRel (ta : TA) (m : Mem) (top : Nat) : Nat → List Frame → List FFrame → Prop
  | nil {sp} : sp ≤ top → StackRel ta m top sp [] []
  | internal {sp base x k k' env env' stk stk'} : ContRel ta m sp base k k' → LocRel ta m env env' →
      PadOK k' stk' → StackRel ta m top base stk stk' →
      StackRel ta m top sp (.internal x k env :: stk) (.internal x k' env' :: stk')
  | pending {sp base x k k' env env' stk stk'} : ContRel ta m sp base k k' → LocRel ta m env env' →
      PadOK k' stk' → StackRel ta m top base stk stk' →
      StackRel ta m top sp (.pending x k env :: stk) (.pending x k' env' :: stk')

/-- The fixed facts about the layout. -/
structure LayoutOK (L : Layout) (top : Nat) : Prop where
  lo_pos : 0 < L.stackLo
  lo_align : L.stackLo % 8 = 0
  top_lt : top < 2 ^ 64
  ovh_align : ∀ g, L.overhead g % 8 = 0

/-- Globals stay where the layout put them. -/
def GlobOK (genv : String → Option BlockId) (L : Layout) (ta : TA) (m : Mem) : Prop :=
  ∀ g b, genv g = some b → ∃ blk a, m.blocks b = some blk ∧ ta b = some a ∧ L.globalAddr g = some a

/-- Flat states related to source states. The flat machine may fault
whatever the source does; anything is related to a source in UB or after
an environment contract violation. -/
inductive StateRel (genv : String → Option BlockId) (L : Layout) (top : Nat) : FState → State → Prop
  | run {ta s k k' env env' stk stk' m f sp base} : Inv ta L.stackLo top sp m f → sp % 8 = 0 →
      GlobOK genv L ta m → ContRel ta m sp base k k' → LocRel ta m env env' → PadOK k' stk' →
      StackRel ta m top base stk stk' → StateRel genv L top (.run s k' env' stk' f sp) (.run s k env stk m)
  | ret {ta v w stk stk' m f sp} : Inv ta L.stackLo top sp m f → sp % 8 = 0 → GlobOK genv L ta m →
      ValRel ta m v w → StackRel ta m top sp stk stk' → StateRel genv L top (.ret w stk' f sp) (.ret v stk m)
  | wait {ta stk stk' m f sp} : Inv ta L.stackLo top sp m f → sp % 8 = 0 → GlobOK genv L ta m →
      StackRel ta m top sp stk stk' → (∀ x k env s, stk ≠ .internal x k env :: s) →
      StateRel genv L top (.wait stk' f sp) (.wait stk m)
  | fault {s} : StateRel genv L top .fault s
  | wrong {t} : StateRel genv L top t .wrong
  | envWrong {t} : StateRel genv L top t .envWrong

/-! ### Alignment arithmetic -/

theorem alignUp_eq (n : Nat) : alignUp n = (n + 7) / 8 * 8 := rfl

theorem le_alignUp (n : Nat) : n ≤ alignUp n := by rw [alignUp_eq]; omega

theorem alignUp_mod (n : Nat) : alignUp n % 8 = 0 := by rw [alignUp_eq]; omega

theorem alignUp_pos {n : Nat} (h : 0 < n) : 0 < alignUp n := by rw [alignUp_eq]; omega

theorem alignUp_lt (n : Nat) : alignUp n < n + 8 := by rw [alignUp_eq]; omega

/-- An aligned address at or above the end of an aligned object of size `n`
is at or above the end of its aligned slot. -/
theorem le_add_alignUp {x n a : Nat} (hx : x % 8 = 0) (ha : a % 8 = 0) (h : x + n ≤ a) :
    x + alignUp n ≤ a := by rw [alignUp_eq]; omega

theorem ContRel.le {ta : TA} {m : Mem} {sp base : Nat} {k : Cont} {k' : FCont}
    (h : ContRel ta m sp base k k') : sp ≤ base := by
  induction h with
  | stop h₁ h₂ _ _ => omega
  | seq _ ih | loop _ ih => exact ih
  | endScope _ _ _ _ _ ih => omega

theorem ContRel.aligned {ta : TA} {m : Mem} {sp base : Nat} {k : Cont} {k' : FCont}
    (h : ContRel ta m sp base k k') (hsp : sp % 8 = 0) : base % 8 = 0 := by
  induction h with
  | stop _ _ h _ => exact h
  | seq _ ih | loop _ ih => exact ih hsp
  | endScope _ _ _ _ _ ih => exact ih (by have := alignUp_mod ‹Block›.size; omega)

theorem StackRel.le {ta : TA} {m : Mem} {top sp : Nat} {stk : List Frame} {stk' : List FFrame}
    (h : StackRel ta m top sp stk stk') : sp ≤ top := by
  induction h with
  | nil h => exact h
  | internal hk _ _ _ ih | pending hk _ _ _ ih => exact Nat.le_trans hk.le ih

/-! ### Monotonicity of the relations in the memory -/

/-- `m'` extends `m`: the target addresses of existing blocks are unchanged,
blocks keep their size and exposure, and live blocks placed at or above
`lo` stay alive, and every other live block of `m'` was live in `m` or lies
below `lo`. -/
structure MemLe (ta ta' : TA) (lo : Nat) (m m' : Mem) : Prop where
  ta_eq : ∀ b, (m.blocks b).isSome → ta' b = ta b
  blk : ∀ b blk, m.blocks b = some blk → ∃ blk', m'.blocks b = some blk' ∧ blk'.size = blk.size ∧
    (blk.exposed = true → blk'.exposed = true)
  alive : ∀ b blk a, m.blocks b = some blk → blk.alive = true → ta b = some a → lo ≤ a →
    ∃ blk', m'.blocks b = some blk' ∧ blk'.alive = true
  back : ∀ b blk' a, m'.blocks b = some blk' → blk'.alive = true → ta' b = some a →
    (∃ blk, m.blocks b = some blk ∧ blk.alive = true) ∨ a + blk'.size ≤ lo

namespace MemLe
variable {ta ta' ta'' : TA} {lo lo' : Nat} {m m' m'' : Mem}

theorem refl (ta : TA) (lo : Nat) (m : Mem) : MemLe ta ta lo m m :=
  ⟨fun _ _ => rfl, fun _ blk h => ⟨blk, h, rfl, id⟩, fun _ blk _ h ha _ _ => ⟨blk, h, ha⟩,
    fun _ blk _ h ha _ => Or.inl ⟨blk, h, ha⟩⟩

theorem trans (h₁ : MemLe ta ta' lo m m') (h₂ : MemLe ta' ta'' lo m' m'') : MemLe ta ta'' lo m m'' where
  ta_eq b hb := by
    obtain ⟨blk, hblk⟩ := Option.isSome_iff_exists.1 hb
    obtain ⟨blk', h', -, -⟩ := h₁.blk b blk hblk
    rw [h₂.ta_eq b (by simp [h']), h₁.ta_eq b hb]
  blk b blk h := by
    obtain ⟨blk', h', hs', he'⟩ := h₁.blk b blk h
    obtain ⟨blk'', h'', hs'', he''⟩ := h₂.blk b blk' h'
    exact ⟨blk'', h'', by rw [hs'', hs'], fun h => he'' (he' h)⟩
  alive b blk a h ha hta hlo := by
    obtain ⟨blk', h', ha'⟩ := h₁.alive b blk a h ha hta hlo
    exact h₂.alive b blk' a h' ha' (by rw [h₁.ta_eq b (by simp [h])]; exact hta) hlo
  back b blk'' a h'' ha'' hta := by
    rcases h₂.back b blk'' a h'' ha'' hta with ⟨blk', h', ha'⟩ | hlt
    · obtain ⟨blk₂, h₂', hs, -⟩ := h₂.blk b blk' h'
      rw [h''] at h₂'; cases h₂'
      rcases h₁.back b blk' a h' ha' (by rw [← h₂.ta_eq b (by simp [h'])]; exact hta) with h | hlt
      · exact Or.inl h
      · exact Or.inr (by rw [hs]; exact hlt)
    · exact Or.inr hlt

theorem mono_lo (h : MemLe ta ta' lo m m') (hle : lo ≤ lo') : MemLe ta ta' lo' m m' :=
  ⟨h.ta_eq, h.blk, fun b blk a hb ha hta hlo => h.alive b blk a hb ha hta (Nat.le_trans hle hlo),
    fun b blk' a hb ha hta => (h.back b blk' a hb ha hta).imp_right fun h => Nat.le_trans h hle⟩

theorem clear (h : MemLe ta ta' lo m m') {x y : Nat} (hc : Clear ta m x y) (hlo : lo ≤ x) :
    Clear ta' m' x y := by
  intro b blk' a hb' ha' hta'
  rcases h.back b blk' a hb' ha' hta' with ⟨blk, hb, ha⟩ | hlt
  · obtain ⟨blk₂, h₂, hs, -⟩ := h.blk b blk hb
    rw [hb'] at h₂; cases h₂
    rw [hs]
    exact hc b blk a hb ha (by rw [← h.ta_eq b (by simp [hb])]; exact hta')
  · exact Or.inl (Nat.le_trans hlt hlo)

theorem ptrTgt (h : MemLe ta ta' lo m m') {p : Ptr} {t : Nat} (hp : PtrTgt ta m p t) :
    PtrTgt ta' m' p t := by
  cases p with
  | blk b off =>
    obtain ⟨blk, a, hb, hta, hoff, rfl⟩ := hp
    obtain ⟨blk', hb', hs, -⟩ := h.blk b blk hb
    exact ⟨blk', a, hb', by rw [h.ta_eq b (by simp [hb]), hta], by omega, rfl⟩
  | addr a => exact hp
  | amb b₁ b₂ _ =>
    obtain ⟨blk₁, blk₂, a₁, h₁, h₂, hta₁, hta₂, rfl, he₁, he₂⟩ := hp
    obtain ⟨blk₁', h₁', hs₁, he₁'⟩ := h.blk b₁ blk₁ h₁
    obtain ⟨blk₂', h₂', -, he₂'⟩ := h.blk b₂ blk₂ h₂
    exact ⟨blk₁', blk₂', a₁, h₁', h₂', by rw [h.ta_eq b₁ (by simp [h₁]), hta₁],
      by rw [h.ta_eq b₂ (by simp [h₂]), hta₂], by rw [hs₁], he₁' he₁, he₂' he₂⟩

theorem byteRel (h : MemLe ta ta' lo m m') {v : AByte} {w : BitVec 8} (hv : ByteRel ta m v w) :
    ByteRel ta' m' v w := by
  cases v with
  | undef => trivial
  | int => exact hv
  | frag p j => obtain ⟨hj, t, ht, hw⟩ := hv; exact ⟨hj, t, h.ptrTgt ht, hw⟩

theorem valRel (h : MemLe ta ta' lo m m') {v : Val} {w : BitVec 64} (hv : ValRel ta m v w) :
    ValRel ta' m' v w := by
  cases v with
  | undef => trivial
  | int => exact hv
  | ptr p => obtain ⟨t, ht, rfl⟩ := hv; exact ⟨t, h.ptrTgt ht, rfl⟩
  | mixed bs => exact ⟨hv.1, fun i hi => h.byteRel (hv.2 i hi)⟩

theorem locRel (h : MemLe ta ta' lo m m') {env : Locals} {env' : FLocals} (hv : LocRel ta m env env') :
    LocRel ta' m' env env' := fun x => h.valRel (hv x)

theorem contRel (h : MemLe ta ta' lo m m') {sp base : Nat} {k : Cont} {k' : FCont}
    (hk : ContRel ta m sp base k k') (hlo : lo ≤ sp) : ContRel ta' m' sp base k k' := by
  induction hk with
  | stop h₁ h₂ h₃ hc => exact .stop h₁ h₂ h₃ (h.clear hc hlo)
  | seq _ ih => exact .seq (ih hlo)
  | loop _ ih => exact .loop (ih hlo)
  | @endScope sp base b blk k k' hb ha hs hta _ ih =>
    obtain ⟨blk', hb', hs', -⟩ := h.blk b blk hb
    obtain ⟨blk'', hb'', ha''⟩ := h.alive b blk sp hb ha hta hlo
    rw [hb'] at hb''; cases hb''
    have := ContRel.endScope (ta := ta') (m := m') (k := k) (base := base) hb' ha'' (by omega)
      (by rw [h.ta_eq b (by simp [hb]), hta]) (by rw [hs']; exact ih (by omega))
    rwa [hs'] at this

theorem stackRel (h : MemLe ta ta' lo m m') {top sp : Nat} {stk : List Frame} {stk' : List FFrame}
    (hs : StackRel ta m top sp stk stk') (hlo : lo ≤ sp) : StackRel ta' m' top sp stk stk' := by
  induction hs with
  | nil h => exact .nil h
  | internal hk hl hp _ ih =>
    exact .internal (h.contRel hk hlo) (h.locRel hl) hp (ih (Nat.le_trans hlo (ContRel.le hk)))
  | pending hk hl hp _ ih =>
    exact .pending (h.contRel hk hlo) (h.locRel hl) hp (ih (Nat.le_trans hlo (ContRel.le hk)))

theorem globOK (h : MemLe ta ta' lo m m') {genv : String → Option BlockId} {L : Layout}
    (hg : GlobOK genv L ta m) : GlobOK genv L ta' m' := by
  intro g b hb
  obtain ⟨blk, a, h₁, h₂, h₃⟩ := hg g b hb
  obtain ⟨blk', h₁', -⟩ := h.blk b blk h₁
  exact ⟨blk', a, h₁', by rw [h.ta_eq b (by simp [h₁]), h₂], h₃⟩

theorem cons (h : MemLe ta ta' lo m m') (hcs : m'.constraints = m.constraints)
    (hc : ∀ c ∈ m.constraints, ∃ t₁ t₂, PtrTgt ta m c.p t₁ ∧ PtrTgt ta m c.q t₂ ∧ decide (t₁ = t₂) = c.eq) :
    ∀ c ∈ m'.constraints, ∃ t₁ t₂, PtrTgt ta' m' c.p t₁ ∧ PtrTgt ta' m' c.q t₂ ∧ decide (t₁ = t₂) = c.eq := by
  intro c hmem
  rw [hcs] at hmem
  obtain ⟨t₁, t₂, h₁, h₂, h₃⟩ := hc c hmem
  exact ⟨t₁, t₂, h.ptrTgt h₁, h.ptrTgt h₂, h₃⟩

/-- Memories with the same blocks (they differ only in the bookkeeping of
ambiguous pointers). -/
theorem ofBlocks {ta : TA} {lo : Nat} {m m' : Mem} (h : m'.blocks = m.blocks) : MemLe ta ta lo m m' where
  ta_eq _ _ := rfl
  blk b blk hb := ⟨blk, by rw [h]; exact hb, rfl, id⟩
  alive b blk _ hb ha _ _ := ⟨blk, by rw [h]; exact hb, ha⟩
  back b blk' _ hb ha _ := Or.inl ⟨blk', by rw [← h]; exact hb, ha⟩

end MemLe

/-- The invariant depends on the memory only through its blocks, `next`,
`clock` and `constraints`. -/
theorem Inv.congr {ta : TA} {lo top sp : Nat} {m m' : Mem} {f : FMem} (hI : Inv ta lo top sp m f)
    (hb : m'.blocks = m.blocks) (hn : m'.next = m.next) (hc : m'.clock = m.clock)
    (hcs : m'.constraints = m.constraints) : Inv ta lo top sp m' f := by
  obtain ⟨B, N, C, A, X, K⟩ := m
  obtain ⟨B', N', C', A', X', K'⟩ := m'
  simp only at hb hn hc hcs; subst hb hn hc hcs
  exact ⟨hI.1, hI.2, hI.3, hI.4, hI.5, hI.6, hI.7, hI.8, hI.9, hI.10, hI.11, hI.12, hI.13, hI.14⟩

/-- The target placement as a total function (`0` for identifiers with no block). -/
def taTot (ta : TA) : BlockId → Nat := fun b => (ta b).getD 0

/-- The target address of a pointer is its address under the target placement. -/
theorem PtrTgt.locOf {ta : TA} {m : Mem} {p : Ptr} {t : Nat} (h : PtrTgt ta m p t) :
    Mem.locOf (taTot ta) p = t := by
  cases p with
  | blk b off =>
    obtain ⟨blk, a, -, hta, -, rfl⟩ := h
    simp [Mem.locOf, taTot, hta]
  | addr a => exact h.symm
  | amb b₁ b₂ i =>
    obtain ⟨-, -, -, -, -, -, hta, -⟩ := h
    simp [Mem.locOf, taTot, hta]

/-- A resolved ambiguous pointer has the target address of the unresolved one. -/
theorem PtrTgt.norm {ta : TA} {m : Mem} {p : Ptr} {t : Nat} (h : PtrTgt ta m p t) : PtrTgt ta m (m.norm p) t := by
  cases p with
  | amb b₁ b₂ i =>
    obtain ⟨blk₁, blk₂, a₁, h₁, h₂, hta₁, hta₂, rfl, -, -⟩ := id h
    simp only [Mem.norm]
    split
    · exact ⟨blk₁, a₁, h₁, hta₁, by simp [Mem.blockSize, h₁], by simp [Mem.blockSize, h₁]⟩
    · exact ⟨blk₂, a₁ + blk₁.size, h₂, hta₂, Nat.zero_le _, rfl⟩
    · split
      · split
        · exact h
        · exact ⟨blk₂, a₁ + blk₁.size, h₂, hta₂, Nat.zero_le _, rfl⟩
      · exact ⟨blk₁, a₁, h₁, hta₁, by simp [Mem.blockSize, h₁], by simp [Mem.blockSize, h₁]⟩
  | _ => exact h

/-- The relations depend on the memory only through its blocks. -/
theorem PtrTgt.congr {ta : TA} {m m' : Mem} (h : m'.blocks = m.blocks) {p : Ptr} {t : Nat}
    (hp : PtrTgt ta m p t) : PtrTgt ta m' p t := (MemLe.ofBlocks (lo := 0) h).ptrTgt hp

@[simp] theorem Mem.commit_blocks (m : Mem) (p : Ptr) (c : Bool) : (m.commit p c).blocks = m.blocks := by
  unfold Mem.commit; split <;> (try split) <;> rfl
@[simp] theorem Mem.commit_next (m : Mem) (p : Ptr) (c : Bool) : (m.commit p c).next = m.next := by
  unfold Mem.commit; split <;> (try split) <;> rfl
@[simp] theorem Mem.commit_clock (m : Mem) (p : Ptr) (c : Bool) : (m.commit p c).clock = m.clock := by
  unfold Mem.commit; split <;> (try split) <;> rfl
@[simp] theorem Mem.commitAdd_blocks (m : Mem) (p : Ptr) (k : Int) : (m.commitAdd p k).blocks = m.blocks := by
  unfold Mem.commitAdd; split <;> simp
@[simp] theorem Mem.commitAdd_next (m : Mem) (p : Ptr) (k : Int) : (m.commitAdd p k).next = m.next := by
  unfold Mem.commitAdd; split <;> simp
@[simp] theorem Mem.commitAdd_clock (m : Mem) (p : Ptr) (k : Int) : (m.commitAdd p k).clock = m.clock := by
  unfold Mem.commitAdd; split <;> simp
@[simp] theorem Mem.commit_constraints (m : Mem) (p : Ptr) (c : Bool) :
    (m.commit p c).constraints = m.constraints := by
  unfold Mem.commit; split <;> (try split) <;> rfl
@[simp] theorem Mem.commitAdd_constraints (m : Mem) (p : Ptr) (k : Int) :
    (m.commitAdd p k).constraints = m.constraints := by
  unfold Mem.commitAdd; split <;> simp
@[simp] theorem Mem.bumpAmb_constraints (m : Mem) : m.bumpAmb.constraints = m.constraints := rfl
@[simp] theorem Mem.update_constraints (m : Mem) (b : BlockId) (blk : Block) :
    (m.update b blk).constraints = m.constraints := rfl
@[simp] theorem Mem.bumpAmb_blocks (m : Mem) : m.bumpAmb.blocks = m.blocks := rfl
@[simp] theorem Mem.bumpAmb_next (m : Mem) : m.bumpAmb.next = m.next := rfl
@[simp] theorem Mem.bumpAmb_clock (m : Mem) : m.bumpAmb.clock = m.clock := rfl

end VerifiedCC.Spike.Bridge
