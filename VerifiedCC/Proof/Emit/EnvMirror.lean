/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Emit.Correct

/-!
# The source's environment mirrors the target's

While the environment has control, the open process lets it change the
free stack and its private bytes unlisted (`Open.Scribble`) and run its
listed operations (`Open.Ops`); `Mx` lets its environment do the same
(`Mx.EnvResp`: `Flat.Scribble` over `FlatLayout.Private`, `Flat.EnvOps`),
or counts the operations as a contract violation (`Mx.EnvRespBad`) when
one touches a byte the units reserve or writes one of their read-only
objects. `envMirror` builds the source's response from the target's.

The free stack, the bytes the environment may change unlisted, is a
parameter on both sides: the target's response is stated over any free
stack (`TEnvMem`, of which `Open.EnvMem` at a bound `b` is the instance
`Open.FreeStack` at `b`: `[stackLo, b)` outside the live recorded
allocations, `envMem_below`; the open process's rules supply
`Open.envBound`) and the source's over any share of the stack
(`Mx.EnvStack`). `envMirror` needs, outside the reserved bytes, the
target's free stack inside the source's, and the bytes of the source's
outside the target's not private to the target's environment;
`envMirror_windows` is today's instance, the source's
`Mx.EnvStack.windows` (the free stack `[stackLo, sp)` and the pending
calls' argument windows, outside its live allocations, a sublist of the
target's).

What it assumes (`EnvAgree`):

* the layout's bottom and top of the stack are the image's;
* the layout's room for a call in is x86-64's return address
  (`envSlot`: `Bridge.FlatProfile.envSlot = 8`);
* every byte private to the open process's environment is private to the
  layout's (`Open.Private ⊆ FlatLayout.Private`). The two differ: the
  layout's excludes the stack and the profile's exclusion below it (16
  bytes on x86-64), and the extent
  of every symbol of the units (as the units declare it), while the open
  process's excludes the code, the guard and the stack, our units'
  pieces and the extent of every object symbol of the link's symbol table
  (with its `.size`). The containment needs the guard to cover the 16
  bytes below the stack, the units' functions to lie in the code, and
  every object the units declare to lie in `Image.visible` with at least
  its declared size (a foreign object with a smaller `.size` in the
  symbol table than the units' declaration is not covered);
* the image lists no loader data objects (`noLoader`,
  `Open.Image.loaderObjs = []`), so the target performs neither loader
  operation, and `ops_mirror`'s handoff and loader-write cases are empty.

And of the state (premises): the reserved bytes lie at or above the
guard's bottom
and below the top (`guardLo ≤ y < top`), and are mapped in the source's
memory.
-/

namespace VerifiedCC.Proof.Emit

open VerifiedCC.Sem VerifiedCC.IR VerifiedCC.Target VerifiedCC.Target.X64 VerifiedCC.Backend.X64

/-- What emission needs of the layout (a hypothesis, owed by the link):
the environment's mirror (see the module documentation) all but `flt`,
and the bodies' floating instructions `flt`. -/
structure EnvAgree (E : ECtx) : Prop where
  stackLo : E.FL.stackLo = E.I.base.stackLo
  top : E.FL.top = E.I.base.top
  priv : ∀ h x, Open.Private E.I h x → E.FL.Private (Mx.symsOf E.P) h x
  /-- The layout's room for a call in is x86-64's return address
  (`Bridge.FlatProfile.envSlot`): the environment's `call` pushes 8 bytes. -/
  envSlot : E.FL.prof.envSlot = 8
  /-- The layout's floating operations are x86-64's (`IR.FltOps.x86_64`:
  `addss`, `cvtss2sd`, …, the instructions emission writes for `Mx`'s
  `fbin` and `fcvt`). -/
  flt : E.FL.prof.flt = .x86_64
  /-- The image lists no loader data objects (`Open.Image.loaderObjs`,
  ledger 195 T a), so the target's environment performs neither loader
  operation (`Open.Ops.loaderWrite`, `Open.Ops.handoff`); its ordinary
  writes keep their own rules. -/
  noLoader : E.I.loaderObjs = []

/-! ## The source's environment keeps its stack mapped -/

theorem writeBytes_isSome {m m' : Mx.FMem} {a : Nat} {bs : List (BitVec 8)}
    (hw : Bridge.Flat.writeBytes m a bs = some m') : ∀ x, (m' x).isSome = (m x).isSome := by
  unfold Bridge.Flat.writeBytes at hw
  split at hw
  · next hc =>
    cases hw
    intro x
    simp only [List.all_eq_true, List.mem_range] at hc
    show (if a ≤ x ∧ x < a + bs.length then bs[x - a]? else m x).isSome = _
    split
    · next hx =>
      have h1 : (bs[x - a]?).isSome := by
        rw [List.getElem?_eq_getElem (by omega)]; rfl
      have h2 := hc (x - a) (by omega)
      rw [show a + (x - a) = x by omega] at h2
      rw [h1, h2]
    · rfl
  · cases hw

theorem envOps_isSome {R O W : Nat → Prop} :
    ∀ {m : Mx.FMem} {ops : List C.EnvOp} {m' : Mx.FMem}, Bridge.Flat.EnvOps R O W m ops m' →
      ∀ x, (m' x).isSome = (m x).isSome
  | _, _, _, .nil => fun _ => rfl
  | _, _, _, .read _ _ h => envOps_isSome h
  | _, _, _, .write _ _ hw h => fun x => by rw [envOps_isSome h x, writeBytes_isSome hw x]
  | _, _, _, .alloc _ h => envOps_isSome h
  | _, _, _, .free h => envOps_isSome h
  | _, _, _, .output h => envOps_isSome h
  | _, _, _, .input h => envOps_isSome h

theorem scribble_stackMapped {E : ECtx} (hEA : EnvAgree E) {syms : List (C.Sym × Nat)} {h : Bridge.Flat.Heap}
    {F : Nat → Prop} {m m' : Mx.FMem} (hs : Bridge.Flat.Scribble (E.FL.Private syms h) F m m')
    (hm : StackMapped E m) : StackMapped E m' := by
  intro x h1 h2
  by_cases hx : F x
  · rw [(hs x).1 hx]; exact hm x h1 h2
  · rw [(hs x).2 hx fun hp => hp.2.1 ⟨by rw [hEA.stackLo]; omega, by rw [hEA.top]; exact h2⟩]
    exact hm x h1 h2

/-- **The source's environment keeps the stack mapped**, whatever its
share of the stack `O`. -/
theorem envResp_stackMapped {E : ECtx} (hEA : EnvAgree E) {O : Mx.EnvStack} {stk : List Mx.Frame} {sp : Nat}
    {m : Mx.FMem} {h : Bridge.Flat.Heap} {ops : List C.EnvOp} {m' : Mx.FMem}
    (hr : Mx.EnvResp E.P E.FL O stk sp m h ops m') (hm : StackMapped E m) : StackMapped E m' := by
  obtain ⟨m₁, m₂, hs1, ho, hs2⟩ := hr
  have h1 := scribble_stackMapped hEA hs1 hm
  have h2 : StackMapped E m₂ := fun x hx1 hx2 => by rw [envOps_isSome ho x]; exact h1 x hx1 hx2
  exact scribble_stackMapped hEA hs2 h2

theorem byte_insert' (m : DataMem) {a : Nat} (ha : a < 2 ^ 64) (v : BitVec 8) (b : Nat) :
    byte (m.insert (BitVec.ofNat 64 a) (UInt8.ofBitVec v)) b = if b = a then some v else byte m b := by
  unfold byte
  by_cases hb : b < 2 ^ 64
  · simp only [hb, ↓reduceIte, Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_insert]
    by_cases hab : b = a
    · subst hab; simp
    · have : (BitVec.ofNat 64 a == BitVec.ofNat 64 b) = false := by
        simp only [beq_eq_false_iff_ne, ne_eq]
        intro h; apply hab
        have := congrArg BitVec.toNat h
        simp only [BitVec.toNat_ofNat] at this
        rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this; omega
      simp [this, hab]
  · rw [if_neg hb, if_neg hb, if_neg (by omega)]

theorem byte_lt_isSome {m : DataMem} {a : Nat} (h : (byte m a).isSome) : a < 2 ^ 64 := by
  unfold byte at h
  by_cases ha : a < 2 ^ 64
  · exact ha
  · rw [if_neg ha] at h; cases h

theorem unrecord_eq (a : Nat) : ∀ h : Open.Heap, Open.unrecord a h = Bridge.Flat.unrecord a h
  | [] => rfl
  | r :: rs => by
    simp only [Open.unrecord, Bridge.Flat.unrecord]
    split
    · rfl
    · rw [unrecord_eq a rs]

theorem ops_heap {I : Open.Image} : ∀ {M : DataMem} {h : Open.Heap} {ops : List C.EnvOp} {M₂ : DataMem} {h' : Open.Heap},
    Open.Ops I M h ops M₂ h' → h' = Bridge.Flat.heapAfter h ops
  | _, _, _, _, _, .nil => rfl
  | _, _, _, _, _, .read _ hops => by rw [ops_heap hops]; rfl
  | _, _, _, _, _, .write _ hops => by rw [ops_heap hops]; rfl
  | _, _, _, _, _, .alloc _ hops => by rw [ops_heap hops]; rfl
  | _, _, _, _, _, .free hops => by rw [ops_heap hops, unrecord_eq]; rfl
  | _, _, _, _, _, .output hops => by rw [ops_heap hops]; rfl
  | _, _, _, _, _, .input hops => by rw [ops_heap hops]; rfl
  | _, _, _, _, _, .loaderWrite _ _ _ hops => by rw [ops_heap hops]; rfl
  | _, _, _, _, _, .handoff _ hops => by rw [ops_heap hops]; rfl

/-! ## The source's live allocations: a sublist of the target's -/

theorem unrecord_sublist_self (a : Nat) : ∀ h : Bridge.Flat.Heap, (Bridge.Flat.unrecord a h).Sublist h
  | [] => .slnil
  | r :: h => by
    simp only [Bridge.Flat.unrecord]
    split
    · exact .cons _ (List.Sublist.refl h)
    · exact (unrecord_sublist_self a h).cons_cons _

theorem unrecord_sublist (a : Nat) {hs h : Bridge.Flat.Heap} (hsub : hs.Sublist h) :
    (Bridge.Flat.unrecord a hs).Sublist (Bridge.Flat.unrecord a h) := by
  induction hsub with
  | slnil => exact .slnil
  | cons r hsub ih =>
    simp only [Bridge.Flat.unrecord]
    split
    · exact (unrecord_sublist_self a _).trans hsub
    · exact ih.cons _
  | cons_cons r hsub ih =>
    simp only [Bridge.Flat.unrecord]
    split
    · exact hsub
    · exact ih.cons_cons _

theorem heapAfter_sublist : ∀ (ops : List C.EnvOp) {hs h : Bridge.Flat.Heap}, hs.Sublist h →
    (Bridge.Flat.heapAfter hs ops).Sublist (Bridge.Flat.heapAfter h ops)
  | [], _, _, hsub => hsub
  | .alloc _ _ :: ops, _, _, hsub => heapAfter_sublist ops (hsub.cons_cons _)
  | .free a :: ops, _, _, hsub => heapAfter_sublist ops (unrecord_sublist a hsub)
  | .read .. :: ops, _, _, hsub | .write .. :: ops, _, _, hsub | .output .. :: ops, _, _, hsub
  | .input .. :: ops, _, _, hsub | .threadStart .. :: ops, _, _, hsub | .threadExit :: ops, _, _, hsub
  | .loaderWrite .. :: ops, _, _, hsub | .handoff :: ops, _, _, hsub =>
    heapAfter_sublist ops hsub

theorem inRanges_sublist {hs h : Bridge.Flat.Heap} (hsub : hs.Sublist h) {x : Nat}
    (hx : Bridge.Flat.InRanges hs x) : Bridge.Flat.InRanges h x := by
  obtain ⟨r, hr, h1, h2⟩ := hx; exact ⟨r, hsub.subset hr, h1, h2⟩

theorem inHeap_sublist {hs h : Bridge.Flat.Heap} (hsub : hs.Sublist h) {x : Nat}
    (hx : Bridge.Flat.inHeap hs x = true) : Bridge.Flat.inHeap h x = true := by
  simp only [Bridge.Flat.inHeap, List.any_eq_true] at hx ⊢
  obtain ⟨r, hr, h1⟩ := hx; exact ⟨r, hsub.subset hr, h1⟩

theorem private_sublist {FL : Bridge.FlatLayout} {syms : List (C.Sym × Nat)} {hs h : Bridge.Flat.Heap}
    (hsub : hs.Sublist h) {x : Nat} (hp : FL.Private syms h x) : FL.Private syms hs x :=
  ⟨hp.1, hp.2.1, hp.2.2.1, fun hr => hp.2.2.2 (inRanges_sublist hsub hr)⟩

/-- **The listed operations**: the target's, from memory agreeing with the
source's outside the reserved bytes `R`, are the source's, or the source's
break their contract; the target keeps the reserved bytes. -/
theorem ops_mirror {I : Open.Image} (hL : I.loaderObjs = []) (R W : Nat → Bool) :
    ∀ {M : DataMem} {h : Open.Heap} {ops : List C.EnvOp} {M₂ : DataMem} {h' : Open.Heap},
      Open.Ops I M h ops M₂ h' → ∀ (m : Mx.FMem), (∀ x, R x = false → byte M x = m x) →
      (∀ y, R y = true → (m y).isSome) →
      (∃ m₂, Bridge.Flat.EnvOps (fun x => R x = true) (fun _ => False) (fun x => W x = true) m ops m₂ ∧
          (∀ x, R x = false → byte M₂ x = m₂ x) ∧ (∀ y, R y = true → byte M₂ y = byte M y) ∧
          (∀ y, R y = true → (m₂ y).isSome)) ∨
        Bridge.Flat.EnvBadOps (fun x => R x = true) (fun _ => False) (fun x => W x = true) m ops
  | _, _, _, _, _, .nil, m, hA, hR => .inl ⟨m, .nil, hA, fun _ _ => rfl, hR⟩
  | M, h, _, _, _, .read (a := a) (v := v) hv hops, m, hA, hR => by
    by_cases hra : R a = true
    · exact .inr (.readBad (.inl hra))
    · have hma : m a = some v := by rw [← hA a (by simpa using hra)]; exact hv
      rcases ops_mirror hL R W hops m hA hR with ⟨m₂, h1, h2, h3, h4⟩ | hb
      · exact .inl ⟨m₂, .read hra hma h1, h2, h3, h4⟩
      · exact .inr (.read hra hma hb)
  | M, h, _, _, _, .write (a := a) (v := v) hv hops, m, hA, hR => by
    have ha : a < 2 ^ 64 := byte_lt_isSome hv
    by_cases hbad : R a = true ∨ W a = true
    · exact .inr (.writeBad (by rcases hbad with h | h <;> simp [h]))
    · simp only [not_or, Bool.not_eq_true] at hbad
      have hma : (m a).isSome := by rw [← hA a hbad.1]; exact hv
      let m₁ : Mx.FMem := fun j => if a ≤ j ∧ j < a + 1 then [v][j - a]? else m j
      have hw : Bridge.Flat.writeBytes m a [v] = some m₁ := by
        simp [Bridge.Flat.writeBytes, hma, m₁]
      have hA' : ∀ x, R x = false →
          byte (M.insert (BitVec.ofNat 64 a) (UInt8.ofBitVec v)) x = m₁ x := by
        intro x hx
        rw [byte_insert' M ha v x]
        simp only [m₁]
        by_cases hxa : x = a
        · subst hxa; simp
        · rw [if_neg hxa, if_neg (by omega)]; exact hA x hx
      have hR' : ∀ y, R y = true → (m₁ y).isSome := by
        intro y hy
        have hya : y ≠ a := by rintro rfl; rw [hbad.1] at hy; cases hy
        simp only [m₁]; rw [if_neg (by omega)]; exact hR y hy
      rcases ops_mirror hL R W hops m₁ hA' hR' with ⟨m₂, h1, h2, h3, h4⟩ | hb
      · refine .inl ⟨m₂, .write (by simp [hbad.1]) (by simp [hbad.2]) hw h1, h2, fun y hy => ?_, h4⟩
        have hya : y ≠ a := by rintro rfl; rw [hbad.1] at hy; cases hy
        rw [h3 y hy, byte_insert' M ha v y, if_neg hya]
      · exact .inr (.write (by simp [hbad.1]) (by simp [hbad.2]) hw hb)
  | M, h, _, _, _, .alloc (a := a) (n := n) hv hops, m, hA, hR => by
    have hmap : ∀ i, i < n → ¬ False ∧ (m (a + i)).isSome := by
      intro i hi
      refine ⟨id, ?_⟩
      cases hr : R (a + i)
      · rw [← hA _ hr]; exact (hv _ (by omega) (by omega)).1
      · exact hR _ hr
    rcases ops_mirror hL R W hops m hA hR with ⟨m₂, h1, h2, h3, h4⟩ | hb
    · exact .inl ⟨m₂, .alloc hmap h1, h2, h3, h4⟩
    · exact .inr (.alloc hmap hb)
  | M, h, _, _, _, .free (a := a) hops, m, hA, hR => by
    rcases ops_mirror hL R W hops m hA hR with ⟨m₂, h1, h2, h3, h4⟩ | hb
    · exact .inl ⟨m₂, .free h1, h2, h3, h4⟩
    · exact .inr (.free hb)
  | M, h, _, _, _, .output hops, m, hA, hR => by
    rcases ops_mirror hL R W hops m hA hR with ⟨m₂, h1, h2, h3, h4⟩ | hb
    · exact .inl ⟨m₂, .output h1, h2, h3, h4⟩
    · exact .inr (.output hb)
  | M, h, _, _, _, .input hops, m, hA, hR => by
    rcases ops_mirror hL R W hops m hA hR with ⟨m₂, h1, h2, h3, h4⟩ | hb
    · exact .inl ⟨m₂, .input h1, h2, h3, h4⟩
    · exact .inr (.input hb)
  | _, _, _, _, _, .loaderWrite hs _ _ _, _, _, _ => by rw [hL] at hs; cases hs
  | _, _, _, _, _, .handoff hl _, _, _, _ => absurd hL hl

/-- The open process's unlisted changes while the environment has
control, over a free stack `F` (the bytes it may change unlisted): `F`'s bytes
may hold anything, with the mapping unchanged; the environment's private
bytes (`Open.Private`) outside `F` anything, and may be mapped or
unmapped; every other byte is unchanged.
`Open.Scribble` is this over `Open.FreeStack`, the range
`[stackLo, bound)` outside the live allocations (`scribble_below`); the
mirror below is stated for any `F`. -/
def TScribble (I : Open.Image) (h : Open.Heap) (F : Nat → Prop) (M M' : DataMem) : Prop :=
  ∀ a, (F a → (byte M' a).isSome = (byte M a).isSome) ∧ (¬ F a → ¬ Open.Private I h a → byte M' a = byte M a)

theorem scribble_below {I : Open.Image} {h : Open.Heap} {b : Nat} {M M' : DataMem} :
    Open.Scribble I h b M M' ↔ TScribble I h (Open.FreeStack I h b) M M' := Iff.rfl

/-- Memory after the environment had control (as `Open.EnvMem`), with
free stack `F h` for the live allocations `h`: its unlisted changes
(`TScribble`), its listed operations (`Open.Ops`), and its unlisted
changes again, with the free stack and private bytes as the operations
left the allocations. -/
def TEnvMem (I : Open.Image) (F : Open.Heap → Nat → Prop) (M : DataMem) (h : Open.Heap) (ops : List C.EnvOp)
    (M' : DataMem) (h' : Open.Heap) : Prop :=
  ∃ M₁ M₂, TScribble I h (F h) M M₁ ∧ Open.Ops I M₁ h ops M₂ h' ∧ TScribble I h' (F h') M₂ M'

theorem envMem_below {I : Open.Image} {b : Nat} {M : DataMem} {h : Open.Heap} {ops : List C.EnvOp}
    {M' : DataMem} {h' : Open.Heap} :
    Open.EnvMem I b M h ops M' h' ↔ TEnvMem I (fun hh => Open.FreeStack I hh b) M h ops M' h' :=
  Iff.rfl

/-- **The unlisted changes**: the target's, over its free stack `Ft`
with its live allocations `h`, mirrored on the source's memory outside
the reserved bytes `R` (which lie in `[guardLo, top)`), over the source's
free stack `Fm` with its live allocations `hs`, some of the target's
(`hsub`: the source forgets some). Outside `R`, `Ft ⊆ Fm` (`hF`), and a
byte of `Fm \ Ft` is not private to the target's environment (`hFP`).
Reserved bytes in `Ft` the source keeps, and the relation asks nothing
of them; the target keeps the reserved bytes outside `Ft`. A byte of
`Fm \ Ft` outside `R` the target keeps, as it is not private (`hFP`);
the source's `Scribble` copies the target's byte there. -/
theorem scribble_mirror {E : ECtx} (hEA : EnvAgree E) (R : Nat → Bool) {h hs : Open.Heap} (hsub : hs.Sublist h)
    {Ft Fm : Nat → Prop} {M M₁ : DataMem} {m : Mx.FMem}
    (hres : ∀ y, R y = true → E.I.base.guardLo ≤ y ∧ y < E.I.base.top)
    (hF : ∀ x, R x = false → Ft x → Fm x) (hFP : ∀ x, R x = false → Fm x → ¬ Ft x → ¬ Open.Private E.I h x)
    (hsc : TScribble E.I h Ft M M₁) (hA : WaitAgree E R Fm M m) :
    Bridge.Flat.Scribble (E.FL.Private (Mx.symsOf E.P) hs) Fm m
        (fun x => if R x = true then m x else byte M₁ x) ∧
      (∀ x, R x = false → byte M₁ x = (fun x => if R x = true then m x else byte M₁ x) x) ∧
      (∀ y, R y = true → ¬ Ft y → byte M₁ y = byte M y) := by
  have hkeep : ∀ y, R y = true → ¬ Ft y → byte M₁ y = byte M y := by
    intro y hy h1
    obtain ⟨h2, h3⟩ := hres y hy
    exact (hsc y).2 h1 fun hp => hp.2.2.1 ⟨h2, h3⟩
  refine ⟨fun x => ⟨fun hx => ?_, fun hx hnp => ?_⟩, fun x hx => by simp [hx], hkeep⟩
  · by_cases hr : R x = true
    · simp [hr]
    · have hr' : R x = false := by simpa using hr
      simp only [hr', Bool.false_eq_true, ↓reduceIte]
      rw [← (hA x hr').1 hx]
      by_cases ht : Ft x
      · exact (hsc x).1 ht
      · rw [(hsc x).2 ht (hFP x hr' hx ht)]
  · by_cases hr : R x = true
    · simp [hr]
    · have hr' : R x = false := by simpa using hr
      simp only [hr', Bool.false_eq_true, ↓reduceIte]
      rw [← (hA x hr').2 hx]
      exact (hsc x).2 (fun ht => hx ((hF x hr') ht)) fun hp => hnp (private_sublist hsub (hEA.priv h x hp))

/-- **The source's environment mirrors the target's** (`EnvMirror`, from
`EnvAgree`): the target's, over its free stack `Ft` (`TEnvMem`) with its
live allocations `h`, is the source's over its share of the stack `O`
(`Mx.EnvResp`) with its live allocations `hs`, some of the target's in
order (`hsub`), when outside the bytes the source's reads and writes
may not touch (`Mx.envReserved`) `Ft` is included in `O.free` (`hF`) and a byte
of `O.free` outside `Ft` is not private to the target's environment
(`hFP`), each for every pair of allocations, the source's some of the
target's (the two `Scribble`s see the heaps before and after the
operations); in the response branch (`Mx.EnvResp`, not the violation
`Mx.EnvRespBad`), the target keeps a reserved byte that lies outside
`Ft` for every heap. -/
theorem envMirror {E : ECtx} (hEA : EnvAgree E) {O : Mx.EnvStack} {Ft : Open.Heap → Nat → Prop}
    {stk : List Mx.Frame} {m : Mx.FMem} {sp : Nat} {M : DataMem}
    {h hs : Open.Heap} (hsub : hs.Sublist h) {ops : List C.EnvOp} {M' : DataMem} {h' : Open.Heap}
    (hres : ∀ y, Mx.envReserved E.FL stk y = true → E.I.base.guardLo ≤ y ∧ y < E.I.base.top)
    (hF : ∀ hh hh', hh'.Sublist hh → ∀ x, Mx.envReserved E.FL stk x = false → Ft hh x → O.free stk sp hh' x)
    (hFP : ∀ hh hh', hh'.Sublist hh → ∀ x, Mx.envReserved E.FL stk x = false → O.free stk sp hh' x →
      ¬ Ft hh x → ¬ Open.Private E.I hh x)
    (hmap : ∀ y, Mx.envReserved E.FL stk y = true → (m y).isSome)
    (hMA : WaitAgree E (Mx.envReserved E.FL stk) (O.free stk sp hs) M m) (hEnv : TEnvMem E.I Ft M h ops M' h') :
    h' = Bridge.Flat.heapAfter h ops ∧
      ((∃ m', Mx.EnvResp E.P E.FL O stk sp m hs ops m' ∧
          (∀ y, Mx.envReserved E.FL stk y = true → (∀ hh, ¬ Ft hh y) → byte M' y = byte M y) ∧
          MemAgree E h' (Mx.envReserved E.FL stk) M' m' ∧
          (∀ y, Mx.envReserved E.FL stk y = true → (m' y).isSome)) ∨
        Mx.EnvRespBad E.P E.FL O stk sp m hs ops) := by
  obtain ⟨M₁, M₂, hs1, hops, hs2⟩ := hEnv
  have hh := ops_heap hops
  refine ⟨hh, ?_⟩
  have hsub' : (Bridge.Flat.heapAfter hs ops).Sublist h' := hh ▸ heapAfter_sublist ops hsub
  obtain ⟨hm1, hA1, hk1⟩ := scribble_mirror hEA (Mx.envReserved E.FL stk) hsub hres (hF h hs hsub) (hFP h hs hsub)
    hs1 hMA
  have hmap1 : ∀ y, Mx.envReserved E.FL stk y = true →
      ((fun x => if Mx.envReserved E.FL stk x = true then m x else byte M₁ x) y).isSome := by
    intro y hy; simp only [hy, ↓reduceIte]; exact hmap y hy
  generalize (fun x => if Mx.envReserved E.FL stk x = true then m x else byte M₁ x) = m₁ at hm1 hA1 hmap1
  rcases ops_mirror hEA.noLoader (Mx.envReserved E.FL stk) (Mx.readOnly E.P E.FL) hops m₁ hA1 hmap1 with
    ⟨m₂, ho, hA2, hk2, hmap2⟩ | hb
  · have hmap₁ : StackMapped E m₁ := scribble_stackMapped hEA hm1 hMA.mapped
    have hmap₂ : StackMapped E m₂ := fun x hx1 hx2 => by rw [envOps_isSome ho x]; exact hmap₁ x hx1 hx2
    obtain ⟨hm3, hA3, hk3⟩ := scribble_mirror hEA (Mx.envReserved E.FL stk) hsub' hres
      (hF h' _ hsub') (hFP h' _ hsub') hs2 (MemAgree.wait (E := E) (h := h') ⟨hA2, hmap₂⟩ _)
    have hresp : Mx.EnvResp E.P E.FL O stk sp m hs ops _ := ⟨m₁, m₂, hm1, ho, hm3⟩
    refine .inl ⟨_, hresp, fun y hy hy2 => ?_, ⟨hA3, envResp_stackMapped hEA hresp hMA.mapped⟩, fun y hy => ?_⟩
    · rw [hk3 y hy (hy2 h'), hk2 y hy, hk1 y hy (hy2 h)]
    · simp only [hy, ↓reduceIte]; exact hmap2 y hy
  · exact .inr ⟨m₁, hm1, hb⟩

/-- **`envMirror` at the open process's free stacks**: the target's
below a bound `B` (`Open.EnvMem`; its rules supply `Open.envBound`), the
source's share of the stack (`ECtx.O`, `Mx.EnvStack.windows`: the free
stack below the wait state's bound `sp` and the pending calls' argument
windows), where the bytes in `[sp, B)` lie in a pending call's
argument window (`hwin`; the current callers use the innermost
call's), and the windows at or above the
guard's bottom (`hwlo`). In the response branch (`Mx.EnvResp`), the
target keeps the bytes at `B` and above that are `Mx.envReserved` (an
older pending call's window above `B` may still change). -/
theorem envMirror_windows {E : ECtx} (hEA : EnvAgree E) {stk : List Mx.Frame} {m : Mx.FMem} {sp : Nat}
    {M : DataMem} {h hs : Open.Heap} (hsub : hs.Sublist h) {ops : List C.EnvOp} {M' : DataMem} {h' : Open.Heap}
    (hres : ∀ y, Mx.envReserved E.FL stk y = true → E.I.base.guardLo ≤ y ∧ y < E.I.base.top)
    (hmap : ∀ y, Mx.envReserved E.FL stk y = true → (m y).isSome)
    {B : Nat} (hwin : ∀ y, sp ≤ y → y < B → Bridge.Flat.inWindows E.FL.top (Mx.pendSps stk) y = true)
    (hwlo : ∀ y, Bridge.Flat.inWindows E.FL.top (Mx.pendSps stk) y = true → E.I.base.guardLo ≤ y)
    (hglo : E.I.base.guardLo ≤ E.I.base.stackLo) (hsp : sp ≤ E.I.base.top)
    (hMA : WaitAgree E (Mx.envReserved E.FL stk) (E.O.free stk sp hs) M m)
    (hEnv : Open.EnvMem E.I B M h ops M' h') :
    h' = Bridge.Flat.heapAfter h ops ∧
      ((∃ m', Mx.EnvResp E.P E.FL E.O stk sp m hs ops m' ∧
          (∀ y, Mx.envReserved E.FL stk y = true → B ≤ y → byte M' y = byte M y) ∧
          MemAgree E h' (Mx.envReserved E.FL stk) M' m' ∧
          (∀ y, Mx.envReserved E.FL stk y = true → (m' y).isSome)) ∨
        Mx.EnvRespBad E.P E.FL E.O stk sp m hs ops) := by
  have hF : ∀ (hh hh' : Open.Heap), hh'.Sublist hh → ∀ x, Mx.envReserved E.FL stk x = false →
      Open.FreeStack E.I hh B x → E.O.free stk sp hh' x := by
    intro hh hh' hsb x _ ⟨h1, h2, h3⟩
    simp only [ECtx.O, Mx.EnvStack.windows_free, Bridge.Flat.EnvFree, hEA.stackLo, Bridge.Flat.below]
    refine ⟨?_, ?_⟩
    · by_cases hs : x < sp
      · exact .inl ⟨h1, hs⟩
      · exact .inr (hwin x (by omega) h2)
    · cases hx : Bridge.Flat.inHeap hh' x
      · rfl
      · exact absurd (inHeap_sublist hsb hx) fun hx' => h3 (by
          simp only [Bridge.Flat.inHeap, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hx'
          obtain ⟨r, hr, h4, h5⟩ := hx'; exact ⟨r, hr, h4, h5⟩)
  have hFP : ∀ (hh hh' : Open.Heap), hh'.Sublist hh → ∀ x, Mx.envReserved E.FL stk x = false →
      E.O.free stk sp hh' x → ¬ Open.FreeStack E.I hh B x → ¬ Open.Private E.I hh x := by
    intro _ _ _ x _ hx _ hp
    simp only [ECtx.O, Mx.EnvStack.windows_free, Bridge.Flat.EnvFree, hEA.stackLo, Bridge.Flat.below] at hx
    apply hp.2.2.1
    rcases hx.1 with ⟨h1, h2⟩ | hw
    · exact ⟨by omega, by omega⟩
    · refine ⟨hwlo x hw, ?_⟩
      have := Bridge.Flat.inWindows_top hw
      rw [hEA.top] at this; exact this
  obtain ⟨hh, hr⟩ := envMirror hEA (Ft := fun hh => Open.FreeStack E.I hh B) hsub hres hF hFP hmap hMA
    (envMem_below.1 hEnv)
  refine ⟨hh, ?_⟩
  rcases hr with ⟨m', h1, h2, h3, h4⟩ | hb
  · exact .inl ⟨m', h1, fun y hy hby => h2 y hy fun _ hf => by have := hf.2.1; omega, h3, h4⟩
  · exact .inr hb

end VerifiedCC.Proof.Emit
