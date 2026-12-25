/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.C.WritableTactics
import VerifiedCC.C.SemTestsVolatile
import VerifiedCC.IR.Instr.LoadV

/-!
# Semantics tests of multi-event steps and volatile read-modify-write

One or more tests per rule of docs/C-SEMANTICS.md, *Multi-event steps*
and *Volatile read-modify-write* (`State.emit`, `Step.emitCons`,
`Step.emitNil`, `VolRMW`, `Step.volRMW`, `Step.volRMWUB`). They reuse
the fixtures of `SemTestsVolatile`: an 8-byte block revealed at 16, the
`volatile int v` at offset 4 (address 20), holding 7.
-/

namespace VerifiedCC.C.SemTestsVolRMW

variable {P : LeanCFrontend.Ast.Program}

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.Sem
open VerifiedCC.C.SemTestsVolatile

/-! ### The pending events: `Step.emitCons`, `Step.emitNil` -/

/-- **A drain makes the events one per step, in order, then resumes**
the state the step reached: from `.emit evs s` the open semantics makes
exactly the trace `evs` and reaches `s`. -/
theorem emit_drain (L' : Linked) (E : EnvSpec) (s : State) :
    ∀ (evs log : List Event), Star (openLTS L' E) (.emit evs s, log) evs (s, log ++ evs)
  | [], log => by simpa using Star.single (L := openLTS L' E) (l := none) ⟨.emitNil, by simp⟩
  | ev :: evs, log => by
    have h := emit_drain L' E s evs (log ++ [ev])
    simp only [List.append_assoc, List.singleton_append] at h
    exact Star.step (l := some ev) ⟨.emitCons, rfl⟩ h

/-- **A drain never interleaves with anything:** the only step of a
state with pending events is the next event, and the events left
pending are the rest. -/
theorem emit_cons_only (L' : Linked) (E : EnvSpec) (log : List Event) (ev : Event) (evs : List Event) (s : State)
    (l : Option Event) (s' : State) (h : Step L' E log (.emit (ev :: evs) s) l s') :
    l = some ev ∧ s' = .emit evs s := by
  cases h; exact ⟨rfl, rfl⟩

/-- **Once the events are made, the state the step reached is resumed,**
silently, and nothing else happens. -/
theorem emit_nil_only (L' : Linked) (E : EnvSpec) (log : List Event) (s : State) (l : Option Event) (s' : State)
    (h : Step L' E log (.emit [] s) l s') : l = none ∧ s' = s := by
  cases h; exact ⟨rfl, rfl⟩

/-- **A state with pending events is not final, nor undefined:** the
events come first, even before undefined behaviour. -/
theorem emit_not_final (L' : Linked) (E : EnvSpec) (log evs : List Event) (s : State) :
    ¬ (openLTS L' E).final (.emit evs s, log) ∧ ¬ (openLTS L' E).ub (.emit evs s, log) :=
  ⟨id, id⟩

/-! ### `v += 3` with `v` holding 7 -/

def addN : ExprNode := .compoundAssign .add (.signed 32) (lv vintTy) (rv intTy) intTy .usualArith .assign false

def vadd (y : Int) (loc : Ptr := .blk 0 4 .whole) : RExpr := .op addN intTy [.loc loc [], .val (.int y) []]

def rd : Touch := ⟨false, 0, 4, 4, false, false, false, .plain⟩
def wr : Touch := ⟨true, 0, 4, 4, false, false, false, .plain⟩

def rdEv : Event := .vol false 20 (.mk 32 7)

/-- Footprints of reads only do not conflict. -/
theorem noConflict_reads (fs : List Footprint) (h : ∀ f ∈ fs, ∀ t ∈ f, t.write = false) : NoConflict fs := by
  rintro i j f g - hf hg ⟨x, hx, y, hy, -, hw⟩
  have h₁ := h f (List.mem_of_getElem? hf) x hx
  have h₂ := h g (List.mem_of_getElem? hg) y hy
  rcases hw with hw | hw <;> simp_all

theorem noConflict_rd : NoConflict [[rd], []] := noConflict_reads _ (by decide)

/-- The conflict check of a compound assignment holds when its read,
taken as part of the left operand, conflicts with nothing in the right
one (`CompoundNoConflict` only also lets the read pass the accesses a
call settled). -/
theorem compoundNC_of {f₁ f₂ : Footprint} {t : Touch} (h : NoConflict [f₁ ++ [t], f₂]) :
    CompoundNoConflict f₁ t f₂ := by
  refine ⟨fun i j f g hij hf hg ⟨x, hx, y, hy, hs⟩ => ?_, ?_⟩
  · match i, j, hf, hg with
    | 0, 1, hf, hg =>
      cases hf; cases hg; exact h 0 1 _ _ (by decide) rfl rfl ⟨x, List.mem_append_left _ hx, y, hy, hs⟩
    | 1, 0, hf, hg =>
      cases hf; cases hg; exact h 1 0 _ _ (by decide) rfl rfl ⟨x, hx, y, List.mem_append_left _ hy, hs⟩
    | 0, 0, _, _ => exact hij rfl
    | 1, 1, _, _ => exact hij rfl
    | _ + 2, _, hf, _ => cases hf
    | _, _ + 2, _, hg => cases hg
  · rintro ⟨x, hx, y, hy, hs⟩
    simp only [List.mem_singleton] at hx; subst hx
    exact h 0 1 _ _ (by decide) rfl rfl ⟨_, by simp, y, (List.mem_filter.1 hy).1, hs⟩

/-- The conversions of these tests, from `int` to `int`, keep the value. -/
theorem conv_int_int {m m' : Mem} {k : ConvKind} {x : Int} {v : Val} (hk : k = .usualArith ∨ k = .assign)
    (h : Conv T P m k (.int .int) (.int .int) (.int x) m' v) : v = .int (convInt T .int x) ∧ m' = m := by
  rcases hk with rfl | rfl <;>
  · cases h with
    | int _ h₁ h₂ => cases h₁; cases h₂; exact ⟨rfl, rfl⟩
    | intToFlt _ _ _ h => cases h
    | fltToInt _ h => cases h
    | fltToFlt _ h => cases h
    | intToCplx _ _ _ h => cases h
    | fltToCplx _ h => cases h
    | cplxToCplx _ h => cases h
    | cplxToFlt _ h => cases h
    | cplxToInt _ h => cases h
    | wideToCplx _ _ _ h => cases h
    | cplxToWide _ h => cases h
    | wideToFlt _ _ _ h => cases h
    | fltToWide _ h => cases h
    | toBoolEnum _ h => rcases h with h | h <;> cases h

/-- Likewise from any integer type to `int`. -/
theorem conv_to_int {m m' : Mem} {k₁ : IntKind} {x : Int} {v : Val}
    (h : Conv T P m .usualArith (.int k₁) (.int .int) (.int x) m' v) : v = .int (convInt T .int x) ∧ m' = m := by
  cases h with
  | int _ h₁ h₂ => cases h₁; cases h₂; exact ⟨rfl, rfl⟩
  | intToFlt _ _ _ h => cases h
  | fltToInt _ h => cases h
  | fltToFlt _ h => cases h
  | intToCplx _ _ _ h => cases h
  | fltToCplx _ h => cases h
  | cplxToCplx _ h => cases h
  | cplxToFlt _ h => cases h
  | cplxToInt _ h => cases h
  | wideToCplx _ _ _ h => cases h
  | cplxToWide _ h => cases h
  | wideToFlt _ _ _ h => cases h
  | fltToWide _ h => cases h
  | toBoolEnum h => rcases h with h | h <;> cases h

/-- A memory whose blocks all have addresses has no more to reveal. -/
theorem revealMore_fixed {m m₁ : Mem} (hm : ∀ b blk, m.blocks b = some blk → blk.addr.isSome)
    (h : Mem.RevealMore m m₁) : m₁ = m := by
  induction h with
  | refl => rfl
  | step hr _ ih =>
    cases hr with
    | known => exact ih hm
    | fresh hb _ hn => have := hm _ _ hb; rw [hn] at this; cases this
  | dead hr _ ih =>
    cases hr with
    | fresh hb _ hn _ => have := hm _ _ hb; rw [hn] at this; cases this
    | _ => exact ih hm

theorem mem_addrs {size : Nat} {contents : Nat → AByte} {ty : DeclTy} :
    ∀ b blk, (mem size contents ty).blocks b = some blk → blk.addr.isSome := by
  intro b blk h
  simp only [mem] at h
  split at h
  · cases h; rfl
  · cases h

/-- A memory of one block none of whose bytes is `.undef` has no pick
(`Mem.PickAt` needs an `.undef` byte). -/
theorem mem_noPick {size : Nat} {contents : Nat → AByte} {ty : DeclTy} (hc : ∀ i, contents i ≠ .undef)
    {b off : Nat} {xs : List (BitVec 8)} {m₀ : Mem} (hp : (mem size contents ty).PickAt b off xs m₀) : False := by
  cases hp with
  | mk hb _ _ hex =>
    obtain ⟨i, -, hu⟩ := hex
    simp only [mem] at hb
    split at hb
    · cases hb; exact hc _ hu
    · cases hb

/-- A pointer `LoadV` through `.blk b₀ off₀` of bytes none of which is
`.undef` makes no pick: it is the `Load`. -/
theorem loadV_ptr_noPick {m m' : Mem} {al : Nat} {b₀ off₀ : Nat} {s : PtrSub} {b off : Nat} {v : Val}
    (h : m.LoadV .ptr al (.blk b₀ off₀ s) b off m' v)
    (hw : ∀ blk, m.blocks b₀ = some blk → ∀ i < 8, blk.contents (off₀ + i) ≠ .undef) :
    m.Load .ptr al (.blk b₀ off₀ s) b off m' v := by
  cases h with
  | wide _ hl₁ hx hp _ =>
    cases hl₁ with
    | mk hr _ _ =>
      cases hr
      cases hp with
      | mk hb _ _ hex =>
        obtain ⟨i, hi, hu⟩ := hex
        exact absurd hu (hw _ hb i (by rw [hx] at hi; exact hi))
  | other _ hl => exact hl

theorem seven_def : ∀ i, seven i ≠ .undef := by intro i; simp only [seven]; split <;> simp
theorem zeros_def : ∀ i, zeros i ≠ .undef := by intro i; simp [zeros]

/-- A value has no conflict: it has no node. -/
theorem noConflict_val {v : Val} {fp : Footprint} : ¬ ExprConflict (.val v fp) := by
  rintro ⟨_, _, _, _, _, hp, -⟩; cases hp

theorem noClash_nil (t : Touch) : ¬ WriteClash [] t := by rintro ⟨x, hx, -⟩; simp at hx

/-- Reads clash with no store. -/
theorem noClash_reads (fp : Footprint) (h : ∀ t ∈ fp, t.write = false) (t : Touch) : ¬ WriteClash fp t := by
  rintro ⟨x, hx, hw, -⟩; rw [h x hx] at hw; cases hw

/-- **`v += 3` reads `v` once and writes it once, in that order** (C11
6.5.16.2p3: `v` is evaluated once): the events are the read of 7 and the
write of 10, both at 20; the value is the stored value, 10 (6.5.16p3),
not read again, and the object then holds 10. -/
theorem vol_add_events :
    ∃ m', VolRMW T #[] P (vadd 3) (mem 8 seven vI2) [rdEv, .vol true 20 (.mk 32 10)] (.val (.int 10) [rd, wr]) m' ∧
      ∀ blk', m'.blocks 0 = some blk' → Mem.getBytes blk' 4 4 = [.int 10, .int 0, .int 0, .int 0] := by
  refine ⟨_, .compound (c := .int 4 true) (al := 4) (b := 0) (off := 4) (base := 16) rfl rfl (compoundNC_of noConflict_rd)
    (.ofLoad (.mk (resolve4 (Nat.le_refl _)) rfl decode7) (by simp)) (reveal16 (off := 4)) (.int rfl)
    (.int (k₂ := .int) (.inr (.inl rfl)) rfl rfl) rfl rfl (.int (k₂ := .int) (.inr (.inr (.inr (.inl rfl)))) rfl rfl)
    (.mk (resolve4 (Nat.le_refl _)) rfl (by writable_bytes) rfl) (noClash_nil _) (.int rfl), ?_⟩
  intro blk' h
  simp only [Mem.update, Mem.commit, ↓reduceIte, Option.some.injEq] at h
  subst h
  decide

/-- **The read sees the value stored, and the write's value follows:**
`v += 3` with `v` holding 7 makes no other events than the read of 7
and the write of 10, both at the same address. -/
theorem vol_add_only (evs : List Event) (r' : RExpr) (m' : Mem) (h : VolRMW T #[] P (vadd 3) (mem 8 seven vI2) evs r' m') :
    ∃ addr, evs = [.vol false addr (.mk 32 7), .vol true addr (.mk 32 10)] := by
  cases h with
  | compound _ hacc _ hl _ ha hc₁ hk ha' hc₂ _ _ hb =>
    cases hacc
    cases hl with
    | wide _ _ _ hp _ => exact (mem_noPick (by first | exact seven_def | exact zeros_def) hp).elim
    | other _ hl =>
    cases hl with
    | mk hres hbk hd =>
      cases hres
      simp only [mem, ↓reduceIte, Option.some.injEq] at hbk
      subst hbk
      have hd' : Mem.Decode _ (.int 4 true) (([7, 0, 0, 0] : List (BitVec 8)).map .int) _ _ := hd
      cases hd' with
      | indet _ _ _ hi => simp [Mem.intBytes, Mem.intByte] at hi
      | int _ hi =>
        simp [Mem.intBytes, Mem.intByte] at hi; subst hi
        simp only [show intOfBytes true [7#8, 0#8, 0#8, 0#8] = 7 from by decide] at *
        rw [volAbi_int ha]
        obtain ⟨h₁, rfl⟩ := conv_int_int (.inl rfl) hc₁
        cases h₁; cases hk
        rw [show intArith .add true 32 (convInt T .int 7) 3 = some 10 by decide] at ha'
        cases ha'
        obtain ⟨h₂, rfl⟩ := conv_int_int (.inr rfl) hc₂
        subst h₂
        rw [volAbi_int hb]
        exact ⟨_, rfl⟩

/-- **No redex rule makes `v += 3` silently** (`Red.compound` asks a
non-volatile lvalue): it has its events or no step. -/
theorem vol_add_not_silent (a : Act) (r' : RExpr) (m' : Mem) : ¬ Red ⟨L, a⟩ (vadd 3) (mem 8 seven vI2) r' m' := by
  refine VerifiedCC.C.noStep_of_imm (by simp [RExpr.done]) (by simp) (fun r' m' h hnp => ?_) _ _
  cases h with
  | defer => exact hnp _ _ rfl
  | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
  | compoundRead _ _ _ hd => simp [RExpr.done] at hd
  | compound hv => revert hv; decide
  | fcompound hv => revert hv; decide

/-! ### `Step.volRMW`: the events pending, in order, recorded in order -/

/-- **`Step.volRMW` makes the events pending, and the trace is the read,
then the write:** after `v += 3` in a callback during the external call
`f`, the open semantics makes the trace `[read, write]` and reaches the
value 10, with both events in the call's history, in that order (they
go to the nearest pending frame, `recordEv`: an `asm` block's, in a
callback from a block). -/
theorem vol_add_step_trace (E : EnvSpec) (log : List Event) (a : Act) (k : Cont) (f : String) (args : List AbiVal)
    (rt : QualType) (e : RExpr) (c : ExprCont) (k' : Cont) (a' : Act) :
    ∃ m', Star (openLTS L E) (.expr (vadd 3) .discard k a [.pending f args [] rt e c k' a'] (mem 8 seven vI2), log)
      [rdEv, .vol true 20 (.mk 32 10)]
      (.expr (.val (.int 10) [rd, wr]) .discard k a
        [.pending f args [rdEv, .vol true 20 (.mk 32 10)] rt e c k' a'] m',
        log ++ [rdEv, .vol true 20 (.mk 32 10)]) := by
  obtain ⟨m', hv, -⟩ := vol_add_events
  refine ⟨m', ?_⟩
  have h₁ : (openLTS L E).step (.expr (vadd 3) .discard k a [.pending f args [] rt e c k' a'] (mem 8 seven vI2), log) none
      (.emit [rdEv, .vol true 20 (.mk 32 10)] (.expr (.val (.int 10) [rd, wr]) .discard k a
        [.pending f args [rdEv, .vol true 20 (.mk 32 10)] rt e c k' a'] m'), log) :=
    ⟨.volRMW (noConflict_le1 _ (by decide)) .here hv noConflict_val nofun, by simp⟩
  simpa using Star.step h₁ (emit_drain L E _ _ log)

/-- **A volatile read-modify-write steps under a pending store**
(`Plug2.pend`): with the store `st` of an unrelated assignment pending
over it (`Red.defer`, `Red.pendLift`), `v += 3` makes its read and its
write without the store being made first, as C17 allows the store after
both (6.5.16p3). -/
theorem vol_add_under_pend (E : EnvSpec) (log : List Event) (a : Act) (k : Cont) (st : PendStore) :
    ∃ m', Step L E log (.expr (.pend st (vadd 3)) .discard k a [] (mem 8 seven vI2)) none
      (.emit [rdEv, .vol true 20 (.mk 32 10)] (.expr (.pend st (.val (.int 10) [rd, wr])) .discard k a [] m')) := by
  obtain ⟨m', hv, -⟩ := vol_add_events
  exact ⟨m', .volRMW (noConflict_le1 _ (by simp [RExpr.touched]; decide)) (.pend .here) hv
    (noConflict_le1 _ (by simp [RExpr.touched, rmwAfterRead])) nofun⟩

/-! ### `v++` and `--v` -/

def incN (pre inc : Bool) : ExprNode := .incDec pre inc (lv vintTy) (.signed 32) intTy false

def vinc (pre inc : Bool) : RExpr := .op (incN pre inc) intTy [.loc (.blk 0 4 .whole) []]

/-- **`v++` reads 7 and writes 8, and its value is the value read**
(6.5.2.4p2). -/
theorem vol_postinc_events :
    ∃ m', VolRMW T #[] P (vinc false true) (mem 8 seven vI2) [rdEv, .vol true 20 (.mk 32 8)] (.val (.int 7) [rd, wr]) m' :=
  ⟨_, .incDec (pre := false) (inc := true) (r := 8) (c := .int 4 true) (al := 4) (b := 0) (off := 4) (base := 16) (kl := .int) (kc := .int) rfl rfl rfl rfl
    rfl (.ofLoad (.mk (resolve4 (Nat.le_refl _)) rfl decode7) (by simp)) (reveal16 (off := 4)) (.int rfl) rfl
    (.mk (resolve4 (Nat.le_refl _)) rfl (by writable_bytes) rfl) (noClash_nil _) (.int rfl)⟩

/-- **`--v` reads 7 and writes 6, and its value is the new value**
(6.5.3.1p2). -/
theorem vol_predec_events :
    ∃ m', VolRMW T #[] P (vinc true false) (mem 8 seven vI2) [rdEv, .vol true 20 (.mk 32 6)] (.val (.int 6) [rd, wr]) m' :=
  ⟨_, .incDec (pre := true) (inc := false) (r := 6) (c := .int 4 true) (al := 4) (b := 0) (off := 4) (base := 16) (kl := .int) (kc := .int) rfl rfl rfl rfl
    rfl (.ofLoad (.mk (resolve4 (Nat.le_refl _)) rfl decode7) (by simp)) (reveal16 (off := 4)) (.int rfl) rfl
    (.mk (resolve4 (Nat.le_refl _)) rfl (by writable_bytes) rfl) (noClash_nil _) (.int rfl)⟩

/-! ### `p++` and `p += 1` for `int *volatile p` pointing to `x`

Block 0 is `p` (revealed at 16), holding the pointer to block 1, `x`
(4 bytes, revealed at 32): the read's value is `x`'s address, 32, and
the write's one past its end, 36. -/

def pincN : ExprNode := .ptrIncDec false true (lv vptrTy) 4

def pinc : RExpr := .op pincN ptrTy [.loc (.blk 0 0 .whole) []]

def paddN : ExprNode := .ptrCompoundAssign (lv vptrTy) (rv intTy) 4 false

def padd : RExpr := .op paddN ptrTy [.loc (.blk 0 0 .whole) [], .val (.int 1) []]

theorem memP_load : memP.Load .ptr 8 (.blk 0 0 .whole) 0 0 memP (.ptr (.blk 1 0 .whole)) :=
  .mk (.blk rfl rfl rfl (by decide) (aligned0 rfl rfl (by decide))) rfl (.ptrWhole (by decide))

theorem memP_loadV : memP.LoadV .ptr 8 (.blk 0 0 .whole) 0 0 memP (.ptr (.blk 1 0 .whole)) :=
  .ofLoad memP_load (by simp)

theorem memP_volAbi {es : Array LeanCFrontend.Ast.EnumInfo} : VolAbi T es memP vptrTy.ty (.ptr (.blk 1 0 .whole)) memP (.mk 64 32) :=
  .ptr (show memP.LivePtr (.blk 1 0 .whole) from ⟨_, rfl, rfl⟩) (.blk (.known rfl rfl rfl)) rfl

/-- **`p++` reads the pointer and writes it advanced by one element,**
two events, and its value is the pointer read; `p` then holds the
advanced pointer, with its provenance (a reload gives `x`'s block). -/
theorem vol_ptr_postinc_events :
    ∃ m', VolRMW T #[] P pinc memP [.vol false 16 (.mk 64 32), .vol true 16 (.mk 64 36)]
      (.val (.ptr (.blk 1 0 .whole)) [⟨false, 0, 0, 8, false, false, false, .plain⟩, ⟨true, 0, 0, 8, false, false, false, .plain⟩]) m' ∧
      ∃ m'', m'.Load .ptr 8 (.blk 0 0 .whole) 0 0 m'' (.ptr (.blk 1 4 .whole)) :=
  ⟨_, .ptrIncDec (al := 8) (b := 0) (off := 0) (base := 16) (q' := .blk 1 4 .whole) rfl rfl memP_loadV
    (.known rfl rfl rfl) memP_volAbi (.blk rfl rfl rfl (by decide) (by decide) (by decide))
    (.mk (.blk rfl rfl rfl (by decide) (aligned0 rfl rfl (by decide))) rfl (by writable_bytes) rfl) (noClash_nil _)
    (.ptr ⟨_, rfl, rfl⟩ (.blk (.known rfl rfl rfl)) rfl),
    _, .mk (.blk rfl rfl rfl (by decide) (aligned0 rfl rfl (by decide))) rfl (.ptrWhole (by decide))⟩

/-- **`p += 1` likewise, and its value is the stored pointer,** which a
reload of `p` gives. -/
theorem vol_ptr_add_events :
    ∃ m', VolRMW T #[] P padd memP [.vol false 16 (.mk 64 32), .vol true 16 (.mk 64 36)]
      (.val (.ptr (.blk 1 4 .whole)) [⟨false, 0, 0, 8, false, false, false, .plain⟩, ⟨true, 0, 0, 8, false, false, false, .plain⟩]) m' ∧
      ∃ m'', m'.Load .ptr 8 (.blk 0 0 .whole) 0 0 m'' (.ptr (.blk 1 4 .whole)) :=
  ⟨_, .ptrCompound (al := 8) (b := 0) (off := 0) (base := 16) (q' := .blk 1 4 .whole) rfl rfl
    (compoundNC_of (noConflict_reads _ (by decide))) memP_loadV
    (.known rfl rfl rfl) memP_volAbi (.blk rfl rfl rfl (by decide) (by decide) (by decide))
    (.mk (.blk rfl rfl rfl (by decide) (aligned0 rfl rfl (by decide))) rfl (by writable_bytes) rfl) (noClash_nil _)
    (.ptr ⟨_, rfl, rfl⟩ (.blk (.known rfl rfl rfl)) rfl),
    _, .mk (.blk rfl rfl rfl (by decide) (aligned0 rfl rfl (by decide))) rfl (.ptrWhole (by decide))⟩

/-! ### After a call: `v += f(v = 7)`, `p += f(p = q)` -/

/-- A write to `v` that a call's return settled (`Footprint.settleCall`). -/
def wrCall : Touch := ⟨true, 0, 4, 4, true, true, false, .plain⟩

/-- **`v += f(v = 7)` is defined** (C17 6.5.16.2p3, 6.5.2.2p10), with `f`
returning 3: the argument's write comes before the call and the
compound assignment after it, so its read does not conflict with the
write (`CompoundNoConflict`); it reads 7 and writes 10. -/
theorem vol_add_after_call_ok :
    ∃ m', VolRMW T #[] P (.op addN intTy [.loc (.blk 0 4 .whole) [], .val (.int 3) [wrCall]]) (mem 8 seven vI2)
      [rdEv, .vol true 20 (.mk 32 10)] (.val (.int 10) [wrCall, rd, wr]) m' :=
  ⟨_, .compound (c := .int 4 true) (al := 4) (b := 0) (off := 4) (base := 16) rfl rfl
    ⟨by rintro (_ | _ | i) (_ | _ | j) a b hne hi hj ⟨x, hx, y, hy, -⟩ <;> simp_all,
      by unfold Conflict Touch.Same; decide⟩
    (.ofLoad (.mk (resolve4 (Nat.le_refl _)) rfl decode7) (by simp)) (reveal16 (off := 4)) (.int rfl)
    (.int (k₂ := .int) (.inr (.inl rfl)) rfl rfl) rfl rfl (.int (k₂ := .int) (.inr (.inr (.inr (.inl rfl)))) rfl rfl)
    (.mk (resolve4 (Nat.le_refl _)) rfl (by writable_bytes) rfl) (by unfold WriteClash Touch.Same; decide) (.int rfl)⟩

/-- **`p += f(p = q)` likewise on a pointer**, with `f` returning 1. -/
theorem vol_ptr_add_after_call_ok :
    ∃ m', VolRMW T #[] P (.op paddN ptrTy [.loc (.blk 0 0 .whole) [], .val (.int 1) [⟨true, 0, 0, 8, true, true, false, .plain⟩]]) memP
      [.vol false 16 (.mk 64 32), .vol true 16 (.mk 64 36)]
      (.val (.ptr (.blk 1 4 .whole)) [⟨true, 0, 0, 8, true, true, false, .plain⟩, ⟨false, 0, 0, 8, false, false, false, .plain⟩,
        ⟨true, 0, 0, 8, false, false, false, .plain⟩]) m' :=
  ⟨_, .ptrCompound (al := 8) (b := 0) (off := 0) (base := 16) (q' := .blk 1 4 .whole) rfl rfl
    ⟨by rintro (_ | _ | i) (_ | _ | j) a b hne hi hj ⟨x, hx, y, hy, -⟩ <;> simp_all,
      by unfold Conflict Touch.Same; decide⟩ memP_loadV
    (.known rfl rfl rfl) memP_volAbi (.blk rfl rfl rfl (by decide) (by decide) (by decide))
    (.mk (.blk rfl rfl rfl (by decide) (aligned0 rfl rfl (by decide))) rfl (by writable_bytes) rfl)
    (by unfold WriteClash Touch.Same; decide)
    (.ptr ⟨_, rfl, rfl⟩ (.blk (.known rfl rfl rfl)) rfl)⟩

/-- **`v += (v = 7, 3)` has no step**: the same redex as
`vol_add_after_call_ok` with the write settled by the comma, not a call,
so it is unsequenced with the read of `v` (C17 6.5p2). -/
theorem vol_add_comma_ub (evs : List Event) (r' : RExpr) (m' : Mem) :
    ¬ VolRMW T #[] P (.op addN intTy [.loc (.blk 0 4 .whole) [], .val (.int 3) [⟨true, 0, 4, 4, true, false, false, .plain⟩]]) (mem 8 seven vI2) evs
      r' m' := by
  intro h
  cases h with
  | compound _ hacc hnc hl =>
    cases hacc
    cases hl with
    | wide _ _ _ hp _ => exact (mem_noPick (by first | exact seven_def | exact zeros_def) hp).elim
    | other _ hl =>
    cases hl with
    | mk hres _ _ =>
      cases hres
      exact hnc.2 (by unfold Conflict Touch.Same; decide)

/-- **`p += (p = q, 1)` has no step** likewise, on the memory where
`vol_ptr_add_after_call_ok` steps. -/
theorem vol_ptr_add_comma_ub (evs : List Event) (r' : RExpr) (m' : Mem) :
    ¬ VolRMW T #[] P (.op paddN ptrTy [.loc (.blk 0 0 .whole) [], .val (.int 1) [⟨true, 0, 0, 8, true, false, false, .plain⟩]]) memP evs
      r' m' := by
  intro h
  cases h with
  | ptrCompound _ _ hnc hl =>
    obtain ⟨_, _, hl⟩ := hl.toLoad
    cases hl with
    | mk hres _ _ =>
      cases hres
      exact hnc.2 (by unfold Conflict Touch.Same; decide)

/-! ### Undefined behaviour: `Step.volRMWUB` -/

def intMax : Int := 2147483647

/-- `v += INT_MAX` with `v` holding 7 overflows (C11 6.5p5): no step. -/
theorem vol_add_overflow_no_step : ¬ ∃ evs r' m', VolRMW T #[] P (vadd intMax) (mem 8 seven vI2) evs r' m' := by
  rintro ⟨evs, r', m', h⟩
  cases h with
  | compound _ hacc _ hl _ _ hc₁ hk ha' =>
    cases hacc
    cases hl with
    | wide _ _ _ hp _ => exact (mem_noPick (by first | exact seven_def | exact zeros_def) hp).elim
    | other _ hl =>
    cases hl with
    | mk hres hbk hd =>
      cases hres
      simp only [mem, ↓reduceIte, Option.some.injEq] at hbk
      subst hbk
      have hd' : Mem.Decode _ (.int 4 true) (([7, 0, 0, 0] : List (BitVec 8)).map .int) _ _ := hd
      cases hd' with
      | indet _ _ _ hi => simp [Mem.intBytes, Mem.intByte] at hi
      | int _ hi =>
        simp [Mem.intBytes, Mem.intByte] at hi; subst hi
        simp only [show intOfBytes true [7#8, 0#8, 0#8, 0#8] = 7 from by decide] at *
        obtain ⟨h₁, rfl⟩ := conv_int_int (.inl rfl) hc₁
        cases h₁; cases hk
        rw [show intArith .add true 32 (convInt T .int 7) intMax = none by decide] at ha'
        cases ha'

/-- **An undefined read-modify-write whose read is made has the read's
event before its undefined behaviour:** `v += INT_MAX` steps to
`.emit [read] .wrong`. -/
theorem vol_add_overflow_step (E : EnvSpec) (log : List Event) (a : Act) (k : Cont) :
    Step L E log (.expr (vadd intMax) .discard k a [] (mem 8 seven vI2)) none (.emit [rdEv] .wrong) :=
  .volRMWUB (r' := .hole []) (e' := .hole []) (noConflict_le1 _ (by decide)) .here
    ⟨rfl, rfl, rfl, ⟨_, rfl⟩, _, rfl⟩ (.reveal .refl)
    (.inl ⟨_, .mk rfl rfl (.ofLoad (.mk (resolve4 (Nat.le_refl _)) rfl decode7) (by simp)) (reveal16 (off := 4)) (.int rfl), rfl⟩) (by
      exact vol_add_overflow_no_step)

/-- **The read is in the trace before the undefined behaviour:** the
execution of `v += INT_MAX` reaches undefined behaviour after the trace
`[read of 7]` (PLAN.md, *The correctness theorems*: a target may deviate
only after that prefix). -/
theorem vol_add_overflow_trace (E : EnvSpec) (log : List Event) (a : Act) (k : Cont) :
    Behaves (openLTS L E) (.expr (vadd intMax) .discard k a [] (mem 8 seven vI2), log) (.ub [rdEv]) := by
  have h₁ : (openLTS L E).step (.expr (vadd intMax) .discard k a [] (mem 8 seven vI2), log) none
      (.emit [rdEv] .wrong, log) := ⟨vol_add_overflow_step E log a k, by simp⟩
  exact Behaves.ub (s' := (.wrong, log ++ [rdEv])) (by simpa using Star.step h₁ (emit_drain L E .wrong [rdEv] log))
    trivial

/-- **Every undefined step of `v += INT_MAX` has the read's event:**
whatever placement it is taken in, the read of `v` is made, so the
semantics has no execution that is undefined before the read. -/
theorem vol_add_overflow_has_read (E : EnvSpec) (log : List Event) (a : Act) (k : Cont) (evs : List Event)
    (h : Step L E log (.expr (vadd intMax) .discard k a [] (mem 8 seven vI2)) none (.emit evs .wrong)) :
    evs.length = 1 := by
  cases h with
  | volRMWUB _ hp hr hm he =>
    cases hp with
    | here =>
      rcases hm with hm | ⟨hrm, -, hpk⟩
      · cases revealMore_fixed mem_addrs hm
        rcases he with ⟨_, _, rfl⟩ | ⟨hn, -⟩
        · rfl
        · exact absurd ⟨_, .mk rfl rfl (.ofLoad (.mk (resolve4 (Nat.le_refl _)) rfl decode7) (by simp)) (reveal16 (off := 4)) (.int rfl)⟩ hn
      · cases revealMore_fixed mem_addrs hrm
        exact (mem_noPick seven_def hpk).elim
    | @kid _ _ _ i _ _ _ _ hk hp =>
      exfalso
      match i, hk with
      | 0, hk => cases hk; cases hp; exact hr
      | 1, hk => cases hk; cases hp; exact hr
  | volRMWReadConflictUB _ hp hv =>
    exfalso
    cases hp.plug with
    | here => exact vol_add_overflow_no_step ⟨_, _, _, hv⟩
    | @kid _ _ _ i _ _ _ _ hk hp =>
      match i, hk with
      | 0, hk => cases hk; cases hp; cases hv
      | 1, hk => cases hk; cases hp; cases hv
  | call _ hc => cases hc

/-- The redexes of `v += y`: itself, or one of its operands. -/
theorem plug_vadd {y : Int} {r r' e' : RExpr} (h : Plug (vadd y) r r' e') :
    r = vadd y ∨ (∃ p fp, r = .loc p fp) ∨ ∃ v fp, r = .val v fp := by
  cases h with
  | here => exact .inl rfl
  | kid hk hp =>
    rename_i i _ _
    match i, hk with
    | 0, hk => cases hk; cases hp; exact .inr (.inl ⟨_, _, rfl⟩)
    | 1, hk => cases hk; cases hp; exact .inr (.inr ⟨_, _, rfl⟩)

/-- The same for a position found by `PlugRet`. -/
theorem plugRet_vadd {y : Int} {r r' e' : RExpr} (h : PlugRet (vadd y) r r' e') :
    r = vadd y ∨ (∃ p fp, r = .loc p fp) ∨ ∃ v fp, r = .val v fp := by
  cases h with
  | here => exact .inl rfl
  | kid hk hp =>
    rename_i i _ _
    match i, hk with
    | 0, hk => cases hk; cases hp; exact .inr (.inl ⟨_, _, rfl⟩)
    | 1, hk => cases hk; cases hp; exact .inr (.inr ⟨_, _, rfl⟩)

/-- Every step of `v += INT_MAX` is silent, to undefined behaviour after
one pending event (the read). -/
theorem vol_add_overflow_steps (E : EnvSpec) (log : List Event) (a : Act) (k : Cont) (l : Option Event) (s' : State)
    (h : Step L E log (.expr (vadd intMax) .discard k a [] (mem 8 seven vI2)) l s') :
    l = none ∧ ∃ ev, s' = .emit [ev] .wrong := by
  cases h with
  | exprStep _ hp hr =>
    obtain ⟨_, hp⟩ := hp.plug
    rcases plug_vadd hp with rfl | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> cases hr
    all_goals first
      | exact absurd ‹(lv vintTy).ty.quals.volatile = false› (by decide)
      | exact absurd (List.mem_of_getElem? ‹_ = some (RExpr.pend _ _)›) (by simp)
      | (simp_all [RExpr.done]; done)
      | (cases ‹Red _ (.op _ _ _) _ (.val _ _) _› <;> exact absurd ‹(lv vintTy).ty.quals.volatile = false› (by decide))
  | exprUB hp hin =>
    rcases plug_vadd hp with rfl | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
    · exact absurd hin.2.1 (by decide)
    · simp [RedInSlice] at hin
    · simp [RedInSlice] at hin
  | exprUBSome hp hub =>
    cases hub with
    | ptrToIntRange => rcases plug_vadd hp with h | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h
    | volCplxLoad _ hc | volCplxStore _ hc =>
      rcases plug_vadd hp with h | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h <;> exact hc
    | sqrtOperand => rcases plug_vadd hp with h | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h
    | nullptrAccess hn =>
      rcases plug_vadd hp with rfl | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> simp [NullptrRedex, vadd, addN] at hn
    | bitField _ hb _ => rcases plug_vadd hp with rfl | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> cases hb
    | bitFieldAt => rcases plug_vadd hp with h | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h
    | volBitField ha =>
      rcases plug_vadd hp with rfl | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> simp [bfAccessed, vadd, addN] at ha
    | volVa ha =>
      rcases plug_vadd hp with rfl | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> simp [vaAccessed, vadd, addN] at ha
    | volAgg ha _ _ hc =>
      rcases plug_vadd hp with rfl | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> simp [accessed, vadd, addN] at ha
      obtain ⟨-, rfl, -⟩ := ha
      cases hc
    | bfFcompoundBack => rcases plug_vadd hp with h | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h
    | held => rcases plug_vadd hp with h | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h
    | earlyRead hl hv =>
      rcases plug_vadd hp with h | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h
      all_goals first | exact absurd hv (by decide) | simp_all [compoundLhs, RExpr.done]
    | earlyVolObj hl hv =>
      rcases plug_vadd hp with h | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h
      all_goals first | exact absurd hv (by decide) | simp_all [compoundLhs, RExpr.done]
    | placed _ hin _ | picked _ _ _ hin _ =>
      rcases plug_vadd hp with rfl | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
      · exact absurd hin.2.1 (by decide)
      · simp [RedInSlice] at hin
      · simp [RedInSlice] at hin
    | fcompoundBack _ hv =>
      rcases plug_vadd hp with h | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h
      exact absurd hv (by decide)
    | volObj hacc hv =>
      rcases plug_vadd hp with rfl | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> simp [accessed, vadd, addN] at hacc
      obtain ⟨-, rfl, -⟩ := hacc
      exact absurd hv (by decide)
    | volCopy => rcases plug_vadd hp with h | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h
    | volVaArg | vaArgBad => rcases plug_vadd hp with h | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h
    | litStoreUB => rcases plug_vadd hp with h | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h
    | litStoreBFUB => rcases plug_vadd hp with h | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h
    | litZeroBFUB => rcases plug_vadd hp with h | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h
  | exprAggUB hp _ hn _ _ =>
    rcases plug_vadd hp with h | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h
    simp [AggNodeIn, addN] at hn
  | exprConflictUB hx =>
    obtain ⟨_, _, _, _, _, hp, hk⟩ := hx
    rcases plug_vadd hp with h | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h
    obtain ⟨i, j, ki, kj, -, hi, -, x, hx, -⟩ := hk
    have := List.mem_of_getElem? (unseqKids_getElem? hi)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with rfl | rfl <;> simp [RExpr.touched] at hx
  | call _ hc =>
    cases hc <;> (rcases plug_vadd ‹Plug _ _ _ _› with h | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h)
  | trap _ hp => rcases plug_vadd hp with h | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h
  | vol _ hp hv => rcases plug_vadd hp with rfl | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> cases hv
  | volUB hp hvr =>
    rcases plug_vadd hp with rfl | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> simp [VolRedex, vadd, addN] at hvr
  | callUB hp => rcases plug_vadd hp with h | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h
  | callPreUB hp | callPreCompUB hp => rcases plug_vadd hp with h | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h
  | stmtExprS _ hp => rcases plug_vadd hp with h | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h
  | stmtExprUB _ hp => rcases plug_vadd hp with h | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h
  | volRMW _ hp hv =>
    rcases plug_vadd hp.plug with rfl | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
    · exact absurd ⟨_, _, _, hv⟩ vol_add_overflow_no_step
    · cases hv
    · cases hv
  | volRMWUB hnc hp hr hm he hno =>
    have := vol_add_overflow_has_read E log a k _ (.volRMWUB hnc hp hr hm he hno)
    obtain ⟨ev, rfl⟩ := List.length_eq_one_iff.mp this
    exact ⟨rfl, ev, rfl⟩
  | volRMWReadConflictUB _ hp hv =>
    rcases plug_vadd hp.plug with rfl | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
    · exact absurd ⟨_, _, _, hv⟩ vol_add_overflow_no_step
    · cases hv
    · cases hv
  | alloca _ _ _ hp _ =>
    -- `first`: `Plug` instead of `PlugRet` is the `vla-alloca-plugret` mutant.
    have hp' := by first | exact plugRet_plug hp | exact plug_ex hp
    obtain ⟨_, hp⟩ := hp'
    rcases plug_vadd hp with h | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h
  | allocaUB _ hp _ _ _ => rcases plug_vadd hp with h | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h
  | atomic _ hp _ ha => rcases plugRet_vadd hp with rfl | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> cases ha
  | atomicVol _ hp hv => rcases plugRet_vadd hp with rfl | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> cases hv
  | atomicUB hp har | atomicVolUB hp har | atomicHitUB hp har =>
    rcases plug_vadd hp with rfl | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> simp [AtomicRedex, AtomicNodeIn, vadd, addN] at har
  | atomicUBSome hp hu => rcases plug_vadd hp with rfl | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> cases hu

/-- **`v += INT_MAX` is not undefined before the read:** it has no
execution that is undefined with the empty trace, whatever path. -/
theorem vol_add_overflow_not_ub_before_read (E : EnvSpec) (log : List Event) (a : Act) (k : Cont) :
    ¬ Behaves (openLTS L E) (.expr (vadd intMax) .discard k a [] (mem 8 seven vI2), log) (.ub []) := by
  have key : ∀ tr s', Star (openLTS L E) (.expr (vadd intMax) .discard k a [] (mem 8 seven vI2), log) tr s' →
      tr = [] → (openLTS L E).ub s' → False := by
    intro tr s' hs
    cases hs with
    | refl => intro _ hu; exact hu
    | @step _ c₁ _ _ _ h₁ hs' =>
      intro htr hu
      obtain ⟨rfl, ev, hs1⟩ := vol_add_overflow_steps E log a k _ _ h₁.1
      simp only [Option.toList, List.nil_append] at htr
      obtain ⟨c₁s, c₁l⟩ := c₁
      simp only at hs1
      subst hs1
      cases hs' with
      | refl => exact hu
      | step h₂ _ =>
        obtain ⟨l₂, -⟩ := emit_cons_only L E _ _ _ _ _ _ h₂.1
        subst l₂
        simp at htr
  intro h
  cases h with
  | ub hs hu => exact key _ _ hs rfl hu

/-- **A read-modify-write whose read cannot be made is undefined with no
event:** `v += 1` at a misaligned address (offset 1) steps to
`.emit [] .wrong`. -/
theorem vol_add_misaligned_ub (E : EnvSpec) (log : List Event) (a : Act) (k : Cont) :
    Step L E log (.expr (vadd 1 (.blk 0 1 .whole)) .discard k a [] (mem 8 zeros vI2)) none (.emit [] .wrong) := by
  have hno : ∀ {c al b off m₁ x}, accessOf T #[] vintTy = some (c, al) → ¬ (mem 8 zeros vI2).LoadV c al (.blk 0 1 .whole) b off m₁ x := by
    intro c al b off m₁ x hacc hl
    have : accessOf T #[] vintTy = some (.int 4 true, 4) := rfl
    rw [this] at hacc; cases hacc
    cases hl with
    | wide _ _ _ hp _ => exact (mem_noPick (by first | exact seven_def | exact zeros_def) hp).elim
    | other _ hl =>
    cases hl with
    | mk hres =>
      cases hres with
      | blk _ _ _ _ hal => exact absurd (hal _ placement16) (by decide)
  refine .volRMWUB (r' := .hole []) (e' := .hole []) (noConflict_le1 _ (by decide)) .here
    ⟨rfl, rfl, rfl, ⟨_, rfl⟩, _, rfl⟩ (.reveal .refl) (.inr ⟨?_, rfl⟩) ?_
  · rintro ⟨ev, hr⟩
    cases hr with
    | mk ht hacc hl =>
      cases ht
      exact hno hacc hl
  · rintro ⟨evs, r', m', h⟩
    cases h with
    | compound _ hacc _ hl => exact hno hacc hl

/-- **An indeterminate right operand is undefined, after the read:**
`v += x` with `x` uninitialised (its value `.undef`) has no step, so
`Step.volRMWUB` makes it undefined, after the read's event (the
arithmetic on the indeterminate value is the undefined part). -/
theorem vol_add_indet_ub (E : EnvSpec) (log : List Event) (a : Act) (k : Cont) :
    Step L E log (.expr (.op addN intTy [.loc (.blk 0 4 .whole) [], .val .undef []]) .discard k a [] (mem 8 seven vI2)) none
      (.emit [rdEv] .wrong) :=
  .volRMWUB (r' := .hole []) (e' := .hole []) (noConflict_le1 _ (by decide)) .here
    ⟨rfl, rfl, rfl, ⟨_, rfl⟩, _, rfl⟩ (.reveal .refl)
    (.inl ⟨_, .mk rfl rfl (.ofLoad (.mk (resolve4 (Nat.le_refl _)) rfl decode7) (by simp)) (reveal16 (off := 4)) (.int rfl), rfl⟩) (by
      rintro ⟨evs, r', m', h⟩; cases h)

/-! ### `v += w` for two volatile objects: `w` is read first

`w` is the `volatile int` at offset 0 of the block (address 16, holding
0). C17 leaves the read of `v` and the evaluation of `w` unsequenced
(6.5p2, 6.5.16.2p3); the semantics evaluates the right operand first, as
GCC does, so the trace is the read of `w`, then the read and the write
of `v`. -/

def wload : RExpr := .op (.conv .lvalue (lv vintTy) false false []) intTy [.loc (.blk 0 0 .whole) []]

def vaddW : RExpr := .op addN intTy [.loc (.blk 0 4 .whole) [], wload]

def rdW : Touch := ⟨false, 0, 0, 4, false, false, false, .plain⟩

def wEv : Event := .vol false 16 (.mk 32 0)

theorem resolve0 : (mem 8 seven vI2).Resolve (.blk 0 0 .whole) 4 4 0 0 :=
  .blk rfl rfl rfl (by simp [blk]) (aligned0 rfl rfl (by decide))

theorem decode0 : Mem.Decode ((mem 8 seven vI2).commit (.blk 0 0 .whole) true) (.int 4 true) (Mem.getBytes (blk 8 seven vI2) 0 4)
    (mem 8 seven vI2) (.int 0) := by
  rw [show Mem.getBytes (blk 8 seven vI2) 0 4 = ([0, 0, 0, 0] : List (BitVec 8)).map .int from rfl]
  exact .int (exposeInts _ [0, 0, 0, 0]) rfl

/-- **`v += w` reads `w`, then reads and writes `v`.** -/
theorem vol_add_volatile_rhs_trace (E : EnvSpec) (log : List Event) (a : Act) (k : Cont) :
    ∃ m', Star (openLTS L E) (.expr vaddW .discard k a [] (mem 8 seven vI2), log)
      [wEv, rdEv, .vol true 20 (.mk 32 7)]
      (.expr (.val (.int 7) [rdW, rd, wr]) .discard k a [] m', log ++ [wEv, rdEv, .vol true 20 (.mk 32 7)]) := by
  have hw : VolStep L a wload (mem 8 seven vI2) wEv (.val (.int 0) [rdW]) (mem 8 seven vI2) :=
    .load (c := .int 4 true) (al := 4) (b := 0) (off := 0) (base := 16) rfl rfl (.ofLoad (.mk resolve0 rfl decode0) (by simp)) (by simp [WriteClash])
      (reveal16 (off := 0)) (.int rfl)
  have h₁ : (openLTS L E).step (.expr vaddW .discard k a [] (mem 8 seven vI2), log) (some wEv)
      (.expr (.op addN intTy [.loc (.blk 0 4 .whole) [], .val (.int 0) [rdW]]) .discard k a [] (mem 8 seven vI2),
        log ++ [wEv]) :=
    ⟨.vol (noConflict_le1 _ (by decide)) (.kid (i := 1) rfl .here) hw, rfl⟩
  have hv : ∃ m', VolRMW T #[] (L.prog a.unit) (.op addN intTy [.loc (.blk 0 4 .whole) [], .val (.int 0) [rdW]]) (mem 8 seven vI2)
      [rdEv, .vol true 20 (.mk 32 7)] (.val (.int 7) [rdW, rd, wr]) m' :=
    ⟨_, .compound (c := .int 4 true) (al := 4) (b := 0) (off := 4) (base := 16) rfl rfl
      (compoundNC_of (noConflict_reads _ (by decide))) (.ofLoad (.mk (resolve4 (Nat.le_refl _)) rfl decode7) (by simp)) (reveal16 (off := 4)) (.int rfl)
      (.int (k₂ := .int) (.inr (.inl rfl)) rfl rfl) rfl rfl (.int (k₂ := .int) (.inr (.inr (.inr (.inl rfl)))) rfl rfl)
      (.mk (resolve4 (Nat.le_refl _)) rfl (by writable_bytes) rfl) (noClash_reads _ (by decide) _) (.int rfl)⟩
  obtain ⟨m', hv⟩ := hv
  refine ⟨m', ?_⟩
  have h₂ : (openLTS L E).step
      (.expr (.op addN intTy [.loc (.blk 0 4 .whole) [], .val (.int 0) [rdW]]) .discard k a [] (mem 8 seven vI2), log ++ [wEv])
      none (.emit [rdEv, .vol true 20 (.mk 32 7)] (.expr (.val (.int 7) [rdW, rd, wr]) .discard k a [] m'),
        log ++ [wEv]) :=
    ⟨.volRMW (noConflict_le1 _ (by decide)) .here hv noConflict_val nofun, by simp⟩
  have := Star.step h₁ (Star.step h₂ (emit_drain L E _ _ (log ++ [wEv])))
  simpa using this

/-! ### A read that conflicts: `(v = 4) + v++`

The state once the assignment `v = 4` is made, its write in the left
operand's footprint (the fixture's memory, with `v` holding 7): the
read of `v++` is unsequenced with that write (C11 6.5p2). -/

def plusN : ExprNode := .arith .add (.signed 32) (rv intTy) (rv intTy) false

def confE : RExpr := .op plusN intTy [.val (.int 4) [wr], vinc false true]

theorem confE_read_conflicts (v : Val) : ExprConflict (.op plusN intTy [.val (.int 4) [wr], .val v [rd]]) :=
  ⟨_, _, _, .hole [], _, .here, ⟨0, 1, _, _, by decide, rfl, rfl,
    ⟨wr, by simp [RExpr.touched], rd, by simp [RExpr.touched], ⟨rfl, rfl, rfl, .inl ⟨rfl, rfl, by decide, by decide⟩⟩, .inl rfl⟩⟩⟩

/-- The redexes of `v++`: itself, or its lvalue's location. -/
theorem plug_vinc {r r' e' : RExpr} (h : Plug (vinc false true) r r' e') :
    (r = vinc false true ∧ e' = r') ∨ ∃ p fp, r = .loc p fp := by
  cases h with
  | here => exact .inl ⟨rfl, rfl⟩
  | kid hk hp =>
    rename_i i _ _
    match i, hk with
    | 0, hk => cases hk; cases hp; exact .inr ⟨_, _, rfl⟩

/-- **A read-modify-write whose read conflicts is undefined after the
read, without the write** (`Step.volRMWReadConflictUB`). -/
theorem vol_rmw_read_conflict_ub (E : EnvSpec) (log : List Event) (a : Act) (k : Cont) :
    Step L E log (.expr confE .discard k a [] (mem 8 seven vI2)) none (.emit [rdEv] .wrong) := by
  obtain ⟨m', hv⟩ := vol_postinc_events
  have hp : Plug2 confE (vinc false true) (.val (.int 7) [rd, wr])
      (.op plusN intTy [.val (.int 4) [wr], .val (.int 7) [rd, wr]]) (rmwAfterRead (.val (.int 7) [rd, wr]))
      (.op plusN intTy [.val (.int 4) [wr], .val (.int 7) [rd]]) := .kid (i := 1) rfl .here
  exact .volRMWReadConflictUB (L := L) (noConflict_le1 confE (by decide)) hp hv (confE_read_conflicts _)

/-- **Nor is the write made:** `(v = 4) + v++` has no step that makes both
events of `v++` (`Step.volRMW` asks the read to conflict with nothing). -/
theorem vol_rmw_read_conflict_no_write (E : EnvSpec) (log : List Event) (a : Act) (k : Cont) (evs : List Event)
    (e' : RExpr) (stk' : List Frame) (m' : Mem) :
    ¬ Step L E log (.expr confE .discard k a [] (mem 8 seven vI2)) none (.emit evs (.expr e' .discard k a stk' m')) := by
  intro h
  cases h with
  | volRMW _ hp hv hnc hac =>
    cases hp with
    | here => cases hv
    | kid hk hp =>
      rename_i i _ _ _
      match i, hk with
      | 0, hk => cases hk; cases hp; cases hv
      | 1, hk =>
        cases hk
        cases hp with
        | kid hk₂ hp₂ =>
          rename_i j _ _ _
          match j, hk₂ with
          | 0, hk₂ => cases hk₂; cases hp₂; cases hv
        | here =>
          cases hv with
          | incDec _ hacc _ _ _ hl =>
            cases hacc
            cases hl with
            | wide _ _ _ hp _ => exact (mem_noPick (by first | exact seven_def | exact zeros_def) hp).elim
            | other _ hl =>
            cases hl with
            | mk hres =>
              cases hres
              exact hnc (confE_read_conflicts _)
  | call _ hc => cases hc

/-! ### The read is checked where the step is: `(v = 4, v++) + v++`

With one `v++` node in both places (the frontend may share it), once
`v = 4` is made: the left increment is after the comma's sequence point,
so its read conflicts with nothing, and the right one's read conflicts
with the write (C11 6.5p2). The right increment's write is not made,
although the same redex at the left position could be (`Plug2`: the
check is at the position stepped). -/

def wrS : Touch := ⟨true, 0, 4, 4, true, false, false, .plain⟩

def sharedE : RExpr := .op plusN intTy [.seqd commaN intTy [wrS] (vinc false true), vinc false true]

theorem shared_right_conflicts (v : Val) :
    ExprConflict (.op plusN intTy [.seqd commaN intTy [wrS] (vinc false true), .val v [rd]]) :=
  ⟨_, _, _, .hole [], _, .here, ⟨0, 1, _, _, by decide, rfl, rfl,
    ⟨wrS, by simp [RExpr.touched, vinc, touchedList], rd, by simp [RExpr.touched], ⟨rfl, rfl, rfl, .inl ⟨rfl, rfl, by decide, by decide⟩⟩, .inl rfl⟩⟩⟩

/-- **The right increment's write is not made.** -/
theorem vol_rmw_conflict_at_position (E : EnvSpec) (log : List Event) (a : Act) (k : Cont) (evs : List Event)
    (v : Val) (fp : Footprint) (stk' : List Frame) (m' : Mem) :
    ¬ Step L E log (.expr sharedE .discard k a [] (mem 8 seven vI2)) none
      (.emit evs (.expr (.op plusN intTy [.seqd commaN intTy [wrS] (vinc false true), .val v fp]) .discard k a stk' m')) := by
  intro h
  generalize hT : RExpr.op plusN intTy [.seqd commaN intTy [wrS] (vinc false true), .val v fp] = tgt at h
  cases h with
  | volRMW _ hp hv hnc hac =>
    cases hp with
    | here => cases hv
    | kid hk hp =>
      rename_i i _ _ _
      match i, hk with
      | 0, hk =>
        cases hk
        simp only [List.set, RExpr.op.injEq, List.cons.injEq] at hT
        cases hT.2.2.2.1
      | 1, hk =>
        cases hk
        cases hp with
        | kid hk₂ hp₂ =>
          rename_i j _ _ _
          match j, hk₂ with
          | 0, hk₂ => cases hk₂; cases hp₂; cases hv
        | here =>
          cases hv with
          | incDec _ hacc _ _ _ hl =>
            cases hacc
            cases hl with
            | wide _ _ _ hp _ => exact (mem_noPick (by first | exact seven_def | exact zeros_def) hp).elim
            | other _ hl =>
            cases hl with
            | mk hres =>
              cases hres
              exact hnc (shared_right_conflicts _)
  | call _ hc => cases hc

/-! ### A conflict made by the write alone: `v++ + v`

Once the right operand has read `v` (7, footprint `[rd]`), the
increment's read conflicts with nothing (two reads), so `Step.volRMW`
makes both events; only then does the write conflict with the right
operand's read, and the expression is undefined (`Step.exprConflictUB`,
C11 6.5p2). -/

def wrConfE : RExpr := .op plusN intTy [vinc false true, .val (.int 7) [rd]]

def wrConfAfter : RExpr := .op plusN intTy [.val (.int 7) [rd, wr], .val (.int 7) [rd]]

theorem rds_no_conflict : ¬ ExprConflict (.op plusN intTy [.val (.int 7) [rd], .val (.int 7) [rd]]) := by
  rintro ⟨n, ty, kids, r', e', hp, i, j, ki, kj, -, hi, hj, x, hx, y, hy, -, hw⟩
  replace hi := unseqKids_getElem? hi; replace hj := unseqKids_getElem? hj
  cases hp with
  | here =>
    have hki := List.mem_of_getElem? hi
    have hkj := List.mem_of_getElem? hj
    simp only [List.mem_cons, List.mem_nil_iff, or_false, or_self] at hki hkj
    subst hki hkj
    simp only [RExpr.touched, List.mem_singleton] at hx hy
    subst hx hy
    cases hw <;> contradiction
  | kid hk hp' =>
    have hk' := List.mem_of_getElem? hk
    simp only [List.mem_cons, List.mem_nil_iff, or_false, or_self] at hk'
    subst hk'
    cases hp'

/-- **Both events are made** (the read does not conflict). -/
theorem vol_rmw_write_conflict_events (E : EnvSpec) (log : List Event) (a : Act) (k : Cont) :
    ∃ m', Step L E log (.expr wrConfE .discard k a [] (mem 8 seven vI2)) none
      (.emit [rdEv, .vol true 20 (.mk 32 8)]
        (.expr wrConfAfter .discard k a ([rdEv, .vol true 20 (.mk 32 8)].foldl recordEv []) m')) := by
  obtain ⟨m', hv⟩ := vol_postinc_events
  exact ⟨m', .volRMW (noConflict_le1 _ (by decide)) (.kid (i := 0) rfl .here) hv rds_no_conflict nofun⟩

/-- **Then the write conflicts, and the expression is undefined.** -/
theorem vol_rmw_write_conflict_ub (E : EnvSpec) (log : List Event) (a : Act) (k : Cont) (stk : List Frame) (m : Mem) :
    Step L E log (.expr wrConfAfter .discard k a stk m) none .wrong :=
  .exprConflictUB ⟨_, _, _, .hole [], _, .here, 0, 1, _, _, by decide, rfl, rfl,
    ⟨wr, by simp [RExpr.touched], rd, by simp [RExpr.touched], ⟨rfl, rfl, rfl, .inl ⟨rfl, rfl, by decide, by decide⟩⟩, .inl rfl⟩⟩

/-! ### The lvalue is evaluated once: `*p++ += 3`

`p` (block 0, not volatile) points to `volatile int x` (block 1, at 32,
holding 0). The lvalue `*p++` is evaluated first, to `x`'s location,
incrementing `p` once (`Red.ptrIncDec`, `Red.deref`); the read-modify-
write then reads and writes `x`, the element `p` designated before the
increment, at 32: the lvalue is a location from then on, and `VolRMW`
asks a location (C11 6.5.16.2p3: `E1` is evaluated only once). -/

def pincN0 : ExprNode := .ptrIncDec false true (lv ptrTy) 4

def derefN : ExprNode := .deref (rv ptrTy) false

def onceE : RExpr := .op addN intTy [.op derefN vintTy [.op pincN0 ptrTy [.loc (.blk 0 0 .whole) []]], .val (.int 3) []]

def pTouches : Footprint := [⟨false, 0, 0, 8, false, false, false, .plain⟩, ⟨true, 0, 0, 8, false, false, false, .plain⟩]

theorem kids_nil_right {k₁ k₂ : RExpr} (h : k₂.touched = []) : ¬ KidsConflict [k₁, k₂] := by
  rintro ⟨i, j, ki, kj, hij, hi, hj, x, hx, y, hy, -⟩
  match i, j, hi, hj with
  | 0, 0, _, _ => exact hij rfl
  | 1, 1, _, _ => exact hij rfl
  | 0, 1, _, hj => cases hj; simp [h] at hy
  | 1, 0, hi, _ => cases hi; simp [h] at hx
  | _ + 2, _, hi, _ => simp at hi
  | _, _ + 2, _, hj => simp at hj

theorem kids_single {k₁ : RExpr} : ¬ KidsConflict [k₁] := by
  rintro ⟨i, j, ki, kj, hij, hi, hj, -⟩
  match i, j, hi, hj with
  | 0, 0, _, _ => exact hij rfl
  | _ + 1, _, hi, _ => simp at hi
  | _, _ + 1, _, hj => simp at hj

/-- `*p++ += 3` at each stage has no unsequenced conflict: only the
lvalue has touched anything. -/
theorem onceE_no_conflict (l : RExpr) (hl : ∀ n ty kids r' e', Plug l (.op n ty kids) r' e' → ¬ KidsConflict kids) :
    ¬ ExprConflict (.op addN intTy [l, .val (.int 3) []]) := by
  rintro ⟨n, ty, kids, r', e', hp, hk⟩
  replace hk := hk.of_unseq
  cases hp with
  | here => exact kids_nil_right rfl hk
  | kid hi hp' =>
    rename_i i _ _
    match i, hi with
    | 0, hi => cases hi; exact hl _ _ _ _ _ hp' hk
    | 1, hi => cases hi; cases hp'

theorem deref_no_conflict (k : RExpr) (hk : ∀ n ty kids r' e', Plug k (.op n ty kids) r' e' → ¬ KidsConflict kids) :
    ∀ n ty kids r' e', Plug (.op derefN vintTy [k]) (.op n ty kids) r' e' → ¬ KidsConflict kids := by
  intro n ty kids r' e' hp
  cases hp with
  | here => exact kids_single
  | kid hi hp' =>
    rename_i i _ _
    match i, hi with
    | 0, hi => cases hi; exact hk _ _ _ _ _ hp'

theorem noConflict_nil_right (f : Footprint) : NoConflict [f, []] := by
  rintro i j g g' hij hg hg' ⟨x, hx, y, hy, -⟩
  match i, j, hg, hg' with
  | 1, _, hg, _ => cases hg; cases hx
  | _, 1, _, hg' => cases hg'; cases hy
  | 0, 0, _, _ => exact hij rfl
  | _ + 2, _, hg, _ => cases hg
  | _, _ + 2, _, hg' => cases hg'

theorem vol_rmw_lvalue_once (E : EnvSpec) (log : List Event) (a : Act) (k : Cont) :
    ∃ m₁ m₂ stk' m₃, Step L E log (.expr onceE .discard k a [] memP) none
        (.expr (.op addN intTy [.op derefN vintTy [.val (.ptr (.blk 1 0 .whole)) pTouches], .val (.int 3) []]) .discard k a [] m₁) ∧
      Step L E log (.expr (.op addN intTy [.op derefN vintTy [.val (.ptr (.blk 1 0 .whole)) pTouches], .val (.int 3) []]) .discard k a [] m₁) none
        (.expr (.op addN intTy [.loc (.blk 1 0 .whole) pTouches, .val (.int 3) []]) .discard k a [] m₂) ∧
      Step L E log (.expr (.op addN intTy [.loc (.blk 1 0 .whole) pTouches, .val (.int 3) []]) .discard k a [] m₂) none
        (.emit [.vol false 32 (.mk 32 0), .vol true 32 (.mk 32 3)]
          (.expr (.val (.int 3) (pTouches ++ [⟨false, 1, 0, 4, false, false, false, .plain⟩, ⟨true, 1, 0, 4, false, false, false, .plain⟩])) .discard k a stk' m₃)) ∧
      ∀ blk', m₂.blocks 0 = some blk' → blk'.contents 0 = .frag (.blk 1 4 .whole) 0 := by
  refine ⟨_, _, _, _, .exprStep
      (onceE_no_conflict _ (deref_no_conflict _ (by
        intro n ty kids r' e' hp
        cases hp with
        | here => exact kids_single
        | kid hi hp' =>
          rename_i i _ _
          match i, hi with
          | 0, hi => cases hi; cases hp')))
      (.of_plug (by rfl) (.kid (i := 0) rfl (.kid (i := 0) rfl .here)))
      (.ptrIncDec (pre := false) (inc := true) (al := 8) (b := 0) (off := 0) (q' := .blk 1 4 .whole) rfl rfl memP_loadV
        (.blk rfl rfl rfl (by decide) (by decide) (by decide))
        (.mk (.blk rfl rfl rfl (by decide) (aligned0 rfl rfl (by decide))) rfl (by writable_bytes) rfl) (noClash_nil _)),
    .exprStep (onceE_no_conflict _ (deref_no_conflict _ (fun _ _ _ _ _ h => nomatch h)))
      (.of_plug (by rfl) (.kid (i := 0) rfl .here)) .deref,
    .volRMW (onceE_no_conflict _ (fun _ _ _ _ _ h => nomatch h)) .here
      (.compound (c := .int 4 true) (al := 4) (b := 1) (off := 0) (base := 32) rfl rfl (compoundNC_of (noConflict_nil_right _))
        (.ofLoad (.mk (.blk rfl rfl rfl (by decide) (fun _ hc => by simp only [Mem.locOf, Ptr.loc, placed (b := 1) (a := 32) rfl rfl hc.1])) rfl
          (.int (exposeInts _ [0, 0, 0, 0]) rfl)) (by simp))
        (.known rfl rfl rfl) (.int rfl)
        (.int (k₂ := .int) (.inr (.inl rfl)) rfl rfl) rfl rfl (.int (k₂ := .int) (.inr (.inr (.inr (.inl rfl)))) rfl rfl)
        (.mk (.blk rfl rfl rfl (by decide) (fun _ hc => by simp only [Mem.locOf, Ptr.loc, placed (b := 1) (a := 32) rfl rfl hc.1])) rfl (by writable_bytes) rfl)
        (by rintro ⟨x, hx, -, -, hs⟩; simp only [pTouches, List.append_nil, List.mem_cons, List.mem_nil_iff, or_false] at hx
            rcases hx with rfl | rfl <;> exact absurd hs.2.2.1 (by decide))
        (.int rfl))
      noConflict_val nofun, ?_⟩
  intro blk' h
  simp only [Mem.update, Mem.commit, Mem.commitAdd, ↓reduceIte, Option.some.injEq] at h
  subst h
  rfl

/-! ### `c += 200` on `volatile unsigned char c` holding 100

The byte at offset 4 (address 20, member `c` of `ucAt 4`) holds 100:
`c += 200` computes 300 in
`int` and stores it converted back to `unsigned char`, 44 (C11
6.3.1.3p2); the events are 8-bit, the value is 44. -/

def ucharTy : QualType := .mk (.int .uchar) {} none
def vucharTy : QualType := .mk (.int .uchar) { volatile := true } none

def caddN : ExprNode := .compoundAssign .add (.signed 32) (lv vucharTy) (rv intTy) intTy .usualArith .assign false

def cadd : RExpr := .op caddN ucharTy [.loc (.blk 0 4 .whole) [], .val (.int 200) []]

def hundred : Nat → AByte := fun i => if i = 4 then .int 100 else .int 0

/-- The block's declaration: an eight-byte structure whose member `c`, a
`volatile unsigned char`, is at offset `o` (address `16 + o`), the
other bytes `unsigned char` arrays before and after it. -/
def ucAtComp (o : Nat) : Composite :=
  let pre : Member := { name := some "pre", type := .mk (.array ucharTy (.fixed o)) {} none, offset := 0, align := 1 }
  let c : Member := { name := some "c", type := vucharTy, offset := o, align := 1 }
  let post : Member :=
    { name := some "post", type := .mk (.array ucharTy (.fixed (7 - o))) {} none, offset := o + 1, align := 1 }
  { tag := none, isUnion := false, size := 8, align := 1, complete := true, hasFlexibleArray := false, packed := false,
    members := if o = 0 then #[c, post] else #[pre, c, post] }
def ucAt (o : Nat) : DeclTy :=
  .declared { target := .x86_64_linux, unit := 0, comps := #[ucAtComp o], enums := #[], type := .mk (.composite 0) {} none }

theorem resolveC : (mem 8 hundred (ucAt 4)).Resolve (.blk 0 4 .whole) 1 1 0 4 :=
  .blk rfl rfl rfl (by simp [blk]) (aligned0 rfl rfl (by decide))

theorem decode100 : Mem.Decode ((mem 8 hundred (ucAt 4)).commit (.blk 0 4 .whole) true) (.int 1 false)
    (Mem.getBytes (blk 8 hundred (ucAt 4)) 4 1) (mem 8 hundred (ucAt 4)) (.int 100) := by
  rw [show Mem.getBytes (blk 8 hundred (ucAt 4)) 4 1 = ([100] : List (BitVec 8)).map .int from rfl]
  exact .int (exposeInts _ [100]) rfl

/-- **The events have the object's width, and the write the converted
value:** an 8-bit read of 100, an 8-bit write of 44; the value is 44,
and the byte holds 44. -/
theorem vol_uchar_add_events :
    ∃ m', VolRMW T #[] P cadd (mem 8 hundred (ucAt 4)) [.vol false 20 (.mk 8 100), .vol true 20 (.mk 8 44)]
        (.val (.int 44) [⟨false, 0, 4, 1, false, false, false, .plain⟩, ⟨true, 0, 4, 1, false, false, false, .plain⟩]) m' ∧
      ∀ blk', m'.blocks 0 = some blk' → Mem.getBytes blk' 4 1 = [.int 44] := by
  refine ⟨_, .compound (c := .int 1 false) (al := 1) (b := 0) (off := 4) (base := 16) rfl rfl
    (compoundNC_of (noConflict_reads _ (by decide))) (.ofLoad (.mk resolveC rfl decode100) (by simp)) (reveal16 (off := 4)) (.int rfl)
    (.int (k₂ := .int) (.inr (.inl rfl)) rfl rfl) rfl rfl (.int (k₂ := .uchar) (.inr (.inr (.inr (.inl rfl)))) rfl rfl)
    (.mk resolveC rfl (by writable_bytes) rfl) (noClash_nil _) (.int rfl), ?_⟩
  intro blk' h
  simp only [Mem.update, Mem.commit, ↓reduceIte, Option.some.injEq] at h
  subst h
  decide

/-! ### Undefined behaviour that depends on the placement: `c += INT_MAX`

`volatile signed char c` (block 0 of `SemTestsVolatile.bmem scTy`, at 16)
holds the low byte of a pointer to block 1, whose address is not
revealed. `c += INT_MAX` reads that byte: with block 1 at 256 it reads
0, and the sum fits in `int`; with block 1 at 25 it reads 25, and the
sum overflows (C11 6.5p5). The placement is the implementation's choice,
so the read-modify-write is undefined after the read (`Step.volRMWUB`
with `Mem.RevealMore`), although it has a step in `bmem`. -/

def vscharTy : QualType := .mk (.int .schar) { volatile := true } none
def scharTy : QualType := .mk (.int .schar) {} none

def saddN : ExprNode := .compoundAssign .add (.signed 32) (lv vscharTy) (rv intTy) intTy .usualArith .assign false

def sadd : RExpr := .op saddN scharTy [.loc (.blk 0 0 .whole) [], .val (.int intMax) []]

/-- `c`'s declared type. -/
def scTy : DeclTy := SemTests.fixTy vscharTy

theorem bmem_resolve {ty} (m : Mem) (hb : m.blocks 0 = some (bBlk0 ty)) : m.Resolve (.blk 0 0 .whole) 1 1 0 0 :=
  .blk hb rfl rfl (by simp [bBlk0]) (fun _ _ => Nat.mod_one _)

/-- **`c += INT_MAX` has a step** in `bmem`: with block 1 placed at 256,
`c` reads 0. -/
theorem sadd_step : ∃ evs r' m', VolRMW T #[] P sadd (bmem scTy) evs r' m' :=
  ⟨_, _, _, .compound (c := .int 1 true) (al := 1) (b := 0) (off := 0) (base := 16) rfl rfl (compoundNC_of (noConflict_nil_right _))
    (.ofLoad (.mk (bmem_resolve _ rfl) rfl
      (.int (.fragLive ⟨_, rfl, rfl⟩ (.blk rfl (by decide) (.mk (bmem_reveal 256 (by decide) (by decide)) rfl)) .nil) rfl)) (by simp))
    (.known rfl rfl rfl) (.int rfl)
    (.int (k₂ := .int) (.inr (.inl rfl)) rfl rfl) rfl rfl (.int (k₂ := .schar) (.inr (.inr (.inr (.inl rfl)))) rfl rfl)
    (.mk (bmem_resolve _ rfl) rfl (by writable_bytes) rfl) (noClash_nil _) (.int rfl)⟩

/-- With block 1 at 25, `c` reads 25, and `25 + INT_MAX` overflows: no step. -/
theorem sadd_no_step_at25 : ¬ ∃ evs r' m', VolRMW T #[] P sadd (bmemAt 25 scTy) evs r' m' := by
  rintro ⟨evs, r', m', h⟩
  cases h with
  | compound _ hacc _ hl _ _ hc₁ hk ha' =>
    cases hacc
    rcases Mem.loadV_cases hl with ⟨hl, -⟩ | ⟨_, _, _, _, -, hl₀, hb, -, hu, -⟩ | ⟨_, _, _, _, hw, -⟩
    rotate_left
    · cases hl₀ with
      | mk hres _ _ =>
        cases hres
        simp only [bmemAt, bmem, Mem.update, ↓reduceIte, Option.some.injEq, show (0 : Nat) ≠ 1 from by decide] at hb
        subst hb; simp [bBlk0] at hu
    · exact absurd hw (by decide)
    cases hl with
    | mk hres hbk hd =>
      cases hres
      simp only [bmemAt, bmem, Mem.update, ↓reduceIte, Option.some.injEq,
        show (0 : Nat) ≠ 1 from by decide] at hbk
      subst hbk
      have hd' : Mem.Decode _ (.int 1 true) [.frag (.blk 1 0 .whole) 0] _ _ := hd
      cases hd' with
      | indet _ _ he hi =>
        cases he with
        | fragLive _ hp hr =>
          cases hr
          cases hp with
          | blk _ _ hx =>
            cases hx with
            | mk hr' hb' =>
              cases hr' with
              | known hb1 =>
                simp only [bmemAt, bmem, Mem.update, Mem.commit, ↓reduceIte, Option.some.injEq] at hb1 hb'
                subst hb1; subst hb'
                simp [Mem.intBytes, Mem.intByte, Mem.fragAddr, Mem.norm, Mem.update, Mem.commit, bmemAt, bmem, bBlk1] at hi
              | fresh hb1 _ hn =>
                simp only [bmemAt, bmem, Mem.update, Mem.commit, ↓reduceIte, Option.some.injEq] at hb1
                subst hb1; cases hn
        | fragDead hn => exact absurd ⟨_, rfl, rfl⟩ hn
        | other hn => exact absurd rfl (hn _ _)
      | int he hi =>
        cases he with
        | fragLive _ hp hr =>
          cases hr
          cases hp with
          | blk _ _ hx =>
            cases hx with
            | mk hr' hb' =>
              cases hr' with
              | known hb1 =>
                simp only [bmemAt, bmem, Mem.update, Mem.commit, ↓reduceIte, Option.some.injEq] at hb1 hb'
                subst hb1; subst hb'
                simp [Mem.intBytes, Mem.intByte, Mem.fragAddr, Mem.norm, Mem.update, Mem.commit, bmemAt, bmem, bBlk1] at hi
                subst hi
                obtain ⟨h₁, rfl⟩ := conv_to_int hc₁
                cases h₁; cases hk
                rw [show intArith .add true 32 (convInt T .int (intOfBytes true [(bytesOfInt 8 25)[0]?.getD 0#8]))
                  intMax = none by decide] at ha'
                cases ha'
              | fresh hb1 _ hn =>
                simp only [bmemAt, bmem, Mem.update, Mem.commit, ↓reduceIte, Option.some.injEq] at hb1
                subst hb1; cases hn
        | fragDead hn => exact absurd ⟨_, rfl, rfl⟩ hn
        | other hn => exact absurd rfl (hn _ _)

/-- **`c += INT_MAX` is undefined after the read of 25** (the read is made,
then the overflow): from the same `bmem`, in the placement with block 1
at 25. -/
theorem sadd_placed_ub (E : EnvSpec) (log : List Event) (a : Act) (k : Cont) :
    Step L E log (.expr sadd .discard k a [] (bmem scTy)) none (.emit [.vol false 16 (.mk 8 25)] .wrong) :=
  .volRMWUB (r' := .hole []) (e' := .hole []) (noConflict_le1 _ (by decide)) .here
    ⟨rfl, rfl, rfl, ⟨_, rfl⟩, _, rfl⟩ (.reveal (.step (bmem_reveal 25 (by decide) (by decide)) .refl))
    (.inl ⟨_, .mk rfl rfl (.ofLoad (.mk (bmem_resolve _ rfl) rfl
      (.int (.fragLive ⟨_, rfl, rfl⟩ (.blk rfl (by decide) (.mk (.known rfl rfl rfl) rfl)) .nil) rfl)) (by simp)) (.known rfl rfl rfl) (.int rfl), rfl⟩)
    sadd_no_step_at25

/-! ### Undefined behaviour that depends on a pick: `c += INT_MAX` on a never-written `c`

`volatile signed char c` (block 0 of `mem 8 undefs vsc8`, at 16), never
written. `c += INT_MAX` reads `c`, which picks a byte
(`Mem.LoadChar.pick`): with 1 the sum overflows (C17 6.5p5), so the
read-modify-write is undefined after the read of 1 (`Step.volRMWUB`
through `RevealPick.pick`), with no write. -/

/-- The block's declared type for `c`: eight `volatile signed char`s. -/
def vsc8 : DeclTy := SemTests.fixTy (SemTests.fxArr vscharTy 8)

/-- `mem 8 undefs ty` once byte 0 is picked as `x`. -/
def upick (x : BitVec 8) (ty : DeclTy := ucAt 0) : Mem := (mem 8 undefs ty).update 0 (Mem.setBytes (blk 8 undefs ty) 0 [.int x])

theorem upick_resolve {ty : DeclTy} (x : BitVec 8) : (upick x ty).Resolve (.blk 0 0 .whole) 1 1 0 0 :=
  .blk (blk := Mem.setBytes (blk 8 undefs ty) 0 [.int x]) (by simp [upick, Mem.update]) rfl rfl
    (by simp [Mem.setBytes, blk, Chunk.size]) (fun _ _ => Nat.mod_one _)

theorem upick_load {ty : DeclTy} : (upick 1 ty).Load (.int 1 true) 1 (.blk 0 0 .whole) 0 0 (upick 1 ty) (.int (intOfBytes true [1])) :=
  .mk (blk := Mem.setBytes (blk 8 undefs ty) 0 [.int 1]) (upick_resolve 1) (by simp [upick, Mem.update])
    (show Mem.Decode _ (.int 1 true) [.int 1] _ _ from .int (.other (fun _ _ h => by cases h) .nil) rfl)

/-- With `c` picked as 1, `1 + INT_MAX` overflows: no step. -/
theorem sadd_no_step_pick1 : ¬ ∃ evs r' m', VolRMW T #[] P sadd (upick 1 vsc8) evs r' m' := by
  rintro ⟨evs, r', m', h⟩
  cases h with
  | compound _ hacc _ hl _ _ hc₁ hk ha' =>
    cases hacc
    rcases Mem.loadV_cases hl with ⟨hl, -⟩ | ⟨_, _, _, _, -, hl₀, hb, -, hu, -⟩ | ⟨_, _, _, _, hw, -⟩
    rotate_left
    · cases hl₀ with
      | mk hres _ _ =>
        cases hres
        simp only [upick, Mem.update, ↓reduceIte, Option.some.injEq] at hb
        subst hb; simp [Mem.setBytes] at hu
    · exact absurd hw (by decide)
    cases hl with
    | mk hres hbk hd =>
      cases hres
      simp only [upick, Mem.update, ↓reduceIte, Option.some.injEq] at hbk
      subst hbk
      have hd' : Mem.Decode _ (.int 1 true) [.int 1] _ _ := hd
      cases hd' with
      | int _ hi =>
        simp [Mem.intBytes, Mem.intByte] at hi
        subst hi
        obtain ⟨h₁, rfl⟩ := conv_to_int hc₁
        cases h₁; cases hk
        have hov : intArith .add true 32 (convInt T .int (intOfBytes true [1#8])) intMax = none := by decide
        rw [hov] at ha'
        cases ha'
      | indet _ _ he hn => cases he <;> simp_all [Mem.intBytes, Mem.intByte]

/-- **`c += INT_MAX` on a never-written `c` is undefined after the read of
1** (the read is made, then the overflow, and nothing is written). -/
theorem sadd_pick_ub (E : EnvSpec) (log : List Event) (a : Act) (k : Cont) :
    Step L E log (.expr sadd .discard k a [] (mem 8 undefs vsc8)) none (.emit [.vol false 16 (.mk 8 1)] .wrong) :=
  .volRMWUB (r' := .hole []) (e' := .hole []) (noConflict_le1 _ (by decide)) .here
    ⟨rfl, rfl, rfl, ⟨_, rfl⟩, _, rfl⟩
    (.pick (xs := [1]) .refl ⟨_, _, .int 1 true, 1, rfl, rfl, rfl, rfl,
        .blk rfl rfl rfl (by simp [blk, Chunk.size]) (fun _ _ => Nat.mod_one _)⟩
      (.mk rfl rfl rfl ⟨0, by decide, rfl⟩))
    (.inl ⟨_, .mk rfl rfl (.ofLoad upick_load (by simp)) (.known (blk := Mem.setBytes (blk 8 undefs vsc8) 0 [.int 1])
      (by simp [upick, Mem.update, Mem.commit]) rfl rfl) (.int rfl), rfl⟩)
    sadd_no_step_pick1

/-! ### Defined read-modify-writes of a never-written volatile character

`volatile unsigned char c` (member `c` of block 0 of `mem 8 undefs (ucAt 0)`,
at 16), never written and not `register`-like (its address is taken, as a volatile
object's is for its events). The read picks (`Mem.LoadV`, C1), so
`c += 1` and `c++` take their steps from the picked byte. -/

def ucharQT : QualType := .mk (.int .uchar) {} none

/-- The read of `c` picks `x`. -/
theorem undefs_pick {ty : DeclTy} (s : Bool) (x : BitVec 8) :
    (mem 8 undefs ty).LoadV (.int 1 s) 1 (.blk 0 0 .whole) 0 0 (upick x ty) (.int (intOfBytes s [x])) :=
  .char (.pick (.mk (.blk rfl rfl rfl (by simp [blk, Chunk.size]) (fun _ _ => Nat.mod_one _)) rfl
    (.indet (by simp) (by simp [Chunk.isByte, Chunk.size])
      (.other (fun _ _ h => by simp [Mem.getBytes, blk, undefs, Chunk.size] at h) .nil) rfl)) rfl rfl rfl)

theorem upick_reveal {ty : DeclTy} (x : BitVec 8) : (upick x ty).Reveal 0 (upick x ty) 16 :=
  .known (blk := Mem.setBytes (blk 8 undefs ty) 0 [.int x]) (by simp [upick, Mem.update]) rfl rfl

/-- `c += 1`. -/
def uaddN : ExprNode := .compoundAssign .add (.signed 32) (lv vucharTy) (rv intTy) intTy .usualArith .assign false
def uadd : RExpr := .op uaddN ucharQT [.loc (.blk 0 0 .whole) [], .val (.int 1) []]

/-- **`c += 1` on a never-written volatile `c` reads the pick and writes
the sum** (`VolRMW.compound`, whose read is `Mem.LoadV`): with 255
picked, `255 + 1` is 256 in `int`, converted back to `unsigned char` as
0 (C17 6.3.1.3p2, 6.5.16.2p3); the events are the read of 255 and the
write of 0, and `c`'s byte is 0 after it. -/
theorem uadd_pick_steps : ∃ fp m', VolRMW T #[] P uadd (mem 8 undefs (ucAt 0))
    [.vol false 16 (.mk 8 255), .vol true 16 (.mk 8 0)] (.val (.int 0) fp) m' ∧
    (m'.blocks 0).map (·.contents 0) = some (.int 0) := by
  refine ⟨_, _, .compound (c := .int 1 false) (al := 1) (b := 0) (off := 0) (base := 16) (x := .int 255) (a := 255)
    (s := true) (w := 32) (z := 256) (z' := .int 0) (m₁ := upick 255) (m₂ := upick 255) (m₃ := upick 255)
    (m₄ := upick 255) (m₅ := upick 255)
    rfl rfl (compoundNC_of (noConflict_nil_right _)) (undefs_pick false 255) (upick_reveal 255) (.int rfl)
    ?_ rfl (by decide) ?_
    (.mk (blk := Mem.setBytes (blk 8 undefs (ucAt 0)) 0 [.int 255]) (upick_resolve 255) (by simp [upick, Mem.update]) (by writable_bytes) rfl)
    (noClash_nil _) (.int rfl), ?_⟩
  · exact .int (k₂ := .int) (.inr (.inl rfl)) rfl rfl
  · exact .int (k₂ := .uchar) (.inr (.inr (.inr (.inl rfl)))) rfl rfl
  · simp [Mem.update, Mem.commit, Mem.setBytes, upick, mem, blk]; decide

/-- `c++`. -/
def uinc : RExpr := .op (.incDec false true (lv vucharTy) (.signed 32) intTy false) ucharQT [.loc (.blk 0 0 .whole) []]

/-- **`c++` on a never-written volatile `c` reads the pick and writes
its successor** (`VolRMW.incDec`, whose read is `Mem.LoadV`): with 255
picked, the events are the read of 255 and the write of 0, the
expression's value is 255 (postfix, C17 6.5.2.4p2), and `c`'s byte is 0
after it (6.3.1.3p2). -/
theorem uinc_pick_steps : ∃ fp m', VolRMW T #[] P uinc (mem 8 undefs (ucAt 0))
    [.vol false 16 (.mk 8 255), .vol true 16 (.mk 8 0)] (.val (.int 255) fp) m' ∧
    (m'.blocks 0).map (·.contents 0) = some (.int 0) := by
  refine ⟨_, _, .incDec (pre := false) (inc := true) (kl := .uchar) (kc := .int) (c := .int 1 false) (al := 1)
    (b := 0) (off := 0) (base := 16) (s := true) (w := 32) (x := 255) (r := 256)
    (m₁ := upick 255) (m₂ := upick 255) (m₃ := upick 255) (m₄ := upick 255 |>.update 0 (Mem.setBytes (Mem.setBytes (blk 8 undefs (ucAt 0)) 0 [.int 255]) 0 [.int 0]))
    rfl rfl rfl rfl rfl (undefs_pick false 255) (upick_reveal 255) (.int rfl) (by decide)
    (.mk (blk := Mem.setBytes (blk 8 undefs (ucAt 0)) 0 [.int 255]) (upick_resolve 255) (by simp [upick, Mem.update]) (by writable_bytes) rfl)
    (noClash_nil _) (.int rfl), ?_⟩
  simp [Mem.update, Mem.setBytes, upick, mem, blk]

/-- `c /= 0`. -/
def udivN : ExprNode := .compoundAssign .div (.signed 32) (lv vucharTy) (rv intTy) intTy .usualArith .assign false
def udiv : RExpr := .op udivN ucharQT [.loc (.blk 0 0 .whole) [], .val (.int 0) []]

/-- **The read of `c /= 0` is made before its undefined division**
(`VolRMWRead`, whose read is `Mem.LoadV`): in the memory as it is, with
`c` never written, the read picks and has its event, so the events
`Step.volRMWUB` gives before `wrong` (`VolRMWReadEvs`) are that read's,
never the empty prefix (C17 6.5.5p5; *Volatile read-modify-write*). -/
theorem udiv_read_event (x : BitVec 8) :
    VolRMWRead T #[] udiv (mem 8 undefs (ucAt 0)) (.vol false 16 (.mk 8 (BitVec.ofInt 8 (intOfBytes false [x])))) :=
  .mk (b := 0) (off := 0) (m₁ := upick x) (base := 16) rfl rfl (undefs_pick false x) (upick_reveal x) (.int rfl)

theorem udiv_not_empty : ¬ VolRMWReadEvs T #[] udiv (mem 8 undefs (ucAt 0)) [] := by
  rintro (⟨_, _, h⟩ | ⟨hn, -⟩)
  · cases h
  · exact hn ⟨_, .mk (b := 0) (off := 0) (m₁ := upick 0) (base := 16) rfl rfl (undefs_pick false 0) (upick_reveal 0)
      (.int rfl)⟩

/-- `c += INT_MAX` steps from any memory whose read of `c` gives 0 and
leaves `upick 0`: `0 + INT_MAX` fits `int`. -/
theorem sadd_steps_of {m : Mem} (hl : m.LoadV (.int 1 true) 1 (.blk 0 0 .whole) 0 0 (upick 0 vsc8) (.int (intOfBytes true [0]))) :
    ∃ evs r' m', VolRMW T #[] P sadd m evs r' m' :=
  ⟨_, _, _, .compound (c := .int 1 true) (al := 1) (b := 0) (off := 0) (base := 16) rfl rfl
    (compoundNC_of (noConflict_nil_right _)) hl (upick_reveal 0) (.int rfl)
    (.int (k₂ := .int) (.inr (.inl rfl)) rfl rfl) rfl rfl (.int (k₂ := .schar) (.inr (.inr (.inr (.inl rfl)))) rfl rfl)
    (.mk (blk := Mem.setBytes (blk 8 undefs vsc8) 0 [.int 0]) (upick_resolve 0) (by simp [upick, Mem.update]) (by writable_bytes) rfl)
    (noClash_nil _) (.int rfl)⟩

/-- The read of `upick x`'s `c` as a `signed char` is `x`'s value. -/
theorem upick_loadV_inv {x : BitVec 8} {m₁ : Mem} {v : Val} {b off : Nat}
    (h : (upick x vsc8).LoadV (.int 1 true) 1 (.blk 0 0 .whole) b off m₁ v) : v = .int (intOfBytes true [x]) := by
  rcases Mem.loadV_cases h with ⟨hl, -⟩ | ⟨_, _, _, _, -, hl₀, hb, -, hu, -⟩ | ⟨_, _, _, _, hw, -⟩
  rotate_right
  · exact absurd hw (by decide)
  · cases hl with
    | mk hres hbk hd =>
      cases hres
      simp only [upick, Mem.update, ↓reduceIte, Option.some.injEq] at hbk
      subst hbk
      have hd' : Mem.Decode _ (.int 1 true) [.int x] _ _ := hd
      cases hd' with
      | int _ hi => simp [Mem.intBytes, Mem.intByte] at hi; exact hi ▸ rfl
      | indet _ _ he hn => cases he <;> simp_all [Mem.intBytes, Mem.intByte]
  · cases hl₀ with
    | mk hres _ _ =>
      cases hres
      simp only [upick, Mem.update, ↓reduceIte, Option.some.injEq] at hb
      subst hb; simp [Mem.setBytes] at hu

/-- **`c += INT_MAX` on a never-written volatile `c` has no `read 0 →
wrong` trace** (`Step.volRMWUB` reads its event from the memory it
judges, `RevealPick`'s): a read of 0 leaves the sum `INT_MAX`, which
fits `int` (C17 6.5p5), so the redex then has a step, and only a read
whose arithmetic fails (`sadd_pick_ub`: 1) comes before `wrong`. -/
theorem sadd_no_read0_ub (E : EnvSpec) (log : List Event) (a : Act) (k : Cont) :
    ¬ Step L E log (.expr sadd .discard k a [] (mem 8 undefs vsc8)) none (.emit [.vol false 16 (.mk 8 0)] .wrong) := by
  suffices ∀ evs, evs = [.vol false 16 (.mk 8 0)] →
      ¬ Step L E log (.expr sadd .discard k a [] (mem 8 undefs vsc8)) none (.emit evs .wrong) from this _ rfl
  intro evs hevs0 h
  cases h with
  | volRMWReadConflictUB _ hp hv hc =>
    cases hp with
    | here => cases hv <;> exact noConflict_val hc
    | kid hk hp' =>
      rcases List.mem_iff_getElem?.2 ⟨_, hk⟩ with _ | ⟨_, _ | ⟨_, h⟩⟩
      · cases hp'; cases hv
      · cases hp'; cases hv
      · cases h
  | call _ hc _ => cases hc
  | volRMWUB _ hp hr hrp hevs hn =>
    cases hp with
    | kid hk hp' =>
      rcases List.mem_iff_getElem?.2 ⟨_, hk⟩ with _ | ⟨_, _ | ⟨_, h⟩⟩
      · cases hp'; exact hr.elim
      · cases hp'; exact hr.elim
      · cases h
    | here =>
    rcases hevs with ⟨ev, hrd, rfl⟩ | ⟨_, rfl⟩
    · cases hrd with
      | mk ht hacc hl hrv hva =>
        simp only [rmwTarget, sadd] at ht
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj ht)
        cases hacc
        cases hrp with
        | reveal hm =>
          obtain rfl := revealMore_fixed mem_addrs hm
          exact hn (sadd_steps_of (undefs_pick true 0))
        | @pick m₀ b off xs m₁ hm hc hpk =>
          obtain rfl := revealMore_fixed mem_addrs hm
          obtain ⟨t, p, c, al, ht', hac, -, hsz, hres⟩ := hc
          simp only [readTarget, sadd, Option.some.injEq, Prod.mk.injEq] at ht'
          obtain ⟨rfl, rfl⟩ := ht'
          cases hac
          change 1 = _ at hsz
          rcases xs with _ | ⟨x, _ | ⟨_, _⟩⟩
          · simp at hsz
          rotate_left
          · simp at hsz
          cases hres
          cases hpk with
          | @mk blk hb _ _ _ =>
            simp only [mem, ↓reduceIte, Option.some.injEq] at hb; subst hb
            have hv := upick_loadV_inv (x := x) hl
            subst hv
            cases hva with
            | @int _ _ n hsz =>
              obtain rfl := Option.some.inj ((show scalarSize T #[] (.int .schar) = some 1 from rfl).symm.trans hsz)
              have hx : x = 0 := by
                simp only [List.cons.injEq, Event.vol.injEq, AbiVal.mk.injEq, and_true, true_and] at hevs0
                have hz : BitVec.ofInt 8 (intOfBytes true [x]) = 0 := eq_of_heq hevs0.2
                revert hz
                generalize x = y
                revert y
                decide
              subst hx
              exact hn (sadd_steps_of (.ofLoad (.mk (blk := Mem.setBytes (blk 8 undefs vsc8) 0 [.int 0]) (upick_resolve 0)
                rfl
                (show Mem.Decode _ (.int 1 true) [.int 0] _ _ from .int (.other (fun _ _ h => by cases h) .nil) rfl))
                (by simp)))
    · cases hevs0

/-! ### Pointer read-modify-write exposes nothing

`p++` and `p += 1` reveal `x`'s address (it is in the events), but do not
expose or share `x` (`SemTestsVolatile.Private`), so no later external
call can reach it. -/

theorem private_commitAdd {m : Mem} (h : Private m) (p : Ptr) (n : Int) : Private (m.commitAdd p n) := by
  unfold Mem.commitAdd; split
  · exact h
  · exact private_commit h p _

/-- A pointer-typed `LoadV` exposes nothing: a pick only writes bytes. -/
theorem private_loadV_ptr {m m' : Mem} {al : Nat} {p : Ptr} {b off v} (h : Private m)
    (hl : m.LoadV .ptr al p b off m' v) : Private m' := by
  cases hl with
  | wide _ _ _ hp hl =>
    cases hp with
    | mk hb => exact private_load_ptr (private_update h hb _ _) hl
  | other _ hl => exact private_load_ptr h hl

theorem vol_ptr_rmw_private (r : RExpr) (hr : r = pinc ∨ r = padd) (evs : List Event) (r' : RExpr) (m' : Mem)
    (h : VolRMW T #[] P r memP evs r' m') : Private m' := by
  rcases hr with rfl | rfl
  · cases h with
    | ptrIncDec _ _ hl hrv ha _ hs _ hb =>
      exact private_volAbi (private_store (private_commitAdd (private_volAbi (private_reveal
        (private_loadV_ptr memP_private hl) hrv) ha) _ _) hs) hb
  · cases h with
    | ptrCompound _ _ _ hl hrv ha _ hs _ hb =>
      exact private_volAbi (private_store (private_commitAdd (private_volAbi (private_reveal
        (private_loadV_ptr memP_private hl) hrv) ha) _ _) hs) hb

/-! ### `p++` and `p += 1` on a pointer to a variable length array

The frontend's `vmPtrIncDec` and `vmPtrCompoundAssign`: the element size
is an operand evaluated at run time (here 12, `szE`, as if a saved bound
3 times `sizeof(int)`: a row of `int x[2][n]`, a stride no fixed `int *`
has), started once the other operands are values
(`Red.vmCompoundStride`, `Red.vmIncDecStride`), then the update is one
read-modify-write, as `ptrIncDec` and `ptrCompound` (`Red.vmPtrIncDec`,
`Red.vmPtrCompound`), or, of a `volatile` pointer, one volatile
read-modify-write with its two events (`VolRMW.vmPtrIncDec`,
`VolRMW.vmPtrCompound`). Block 0 is `p` (`memR`), holding the pointer to
block 1, `x`, two rows of 12 bytes (revealed at 32). -/

def szE : Ast.Expr := .mk (.intConst 12) (.mk (.int .ulong) {} none) .rvalue default

/-- `p`: `int (*volatile p)[n]`, its saved length 3. -/
def blkPR : Block := { blkP with ty := SemTests.fixTy (.mk (.pointer (SemTests.fxArr intTy 3)) { volatile := true } none) }

/-- `x`: `int x[2][3]`, 24 bytes. -/
def blkX2 : Block := { blkX with size := 24, ty := SemTests.fixTy (SemTests.fxArr (SemTests.fxArr intTy 3) 2) }

def memR : Mem :=
  { blocks := fun b => if b = 0 then some blkPR else if b = 1 then some blkX2 else none, next := 2, clock := 1, retMasks := [], handoffViews := [],
    vaSlots := fun _ _ => none, ambRep := id, vaLive := fun _ _ => false }

theorem memR_load : memR.Load .ptr 8 (.blk 0 0 .whole) 0 0 memR (.ptr (.blk 1 0 .whole)) :=
  .mk (.blk rfl rfl rfl (by decide) (aligned0 rfl rfl (by decide))) rfl (.ptrWhole (by decide))

theorem memR_loadV : memR.LoadV .ptr 8 (.blk 0 0 .whole) 0 0 memR (.ptr (.blk 1 0 .whole)) :=
  .ofLoad memR_load (by simp)

theorem memR_volAbi {es : Array LeanCFrontend.Ast.EnumInfo} : VolAbi T es memR vptrTy.ty (.ptr (.blk 1 0 .whole)) memR (.mk 64 32) :=
  .ptr (show memR.LivePtr (.blk 1 0 .whole) from ⟨_, rfl, rfl⟩) (.blk (.known rfl rfl rfl)) rfl

/-- `p`'s bytes after an update: those of a pointer to `x`'s row at `o`. -/
def holdsRow (m : Mem) (o : Nat) : Prop :=
  ∃ blk, m.blocks 0 = some blk ∧ Mem.getBytes blk 0 8 = (List.range 8).map fun i => .frag (.blk 1 o .whole) i
def vmIncN (pre : Bool) (l : Ast.Expr) : ExprNode := .vmPtrIncDec pre true l szE
def vmAddN (l : Ast.Expr) : ExprNode := .vmPtrCompoundAssign l (rv intTy) szE false

def rdP : Touch := ⟨false, 0, 0, 8, false, false, false, .plain⟩
def wrP : Touch := ⟨true, 0, 0, 8, false, false, false, .plain⟩

/-- The element size is started after the operands. -/
theorem vm_rmw_stride (X : Ctx) (m : Mem) :
    Red X (.op (vmAddN (lv ptrTy)) ptrTy [.loc (.blk 0 0 .whole) [], .val (.int 1) []]) m
        (.op (vmAddN (lv ptrTy)) ptrTy [.loc (.blk 0 0 .whole) [], .val (.int 1) [], .src szE]) m ∧
      Red X (.op (vmIncN false (lv ptrTy)) ptrTy [.loc (.blk 0 0 .whole) []]) m
        (.op (vmIncN false (lv ptrTy)) ptrTy [.loc (.blk 0 0 .whole) [], .src szE]) m :=
  ⟨.vmCompoundStride rfl rfl, .vmIncDecStride rfl⟩

/-- **`p++` advances `p` by the run-time element size, 12, and its value
is the pointer read; `++p`'s is the pointer stored.** `p` then holds the
advanced pointer, to the next row. -/
theorem vm_ptr_inc (a : Act) :
    (∃ m', Red ⟨L, a⟩ (.op (vmIncN false (lv ptrTy)) ptrTy [.loc (.blk 0 0 .whole) [], .val (.int 12) []]) memR
        (.val (.ptr (.blk 1 0 .whole)) [rdP, wrP]) m' ∧ holdsRow m' 12) ∧
      ∃ m', Red ⟨L, a⟩ (.op (vmIncN true (lv ptrTy)) ptrTy [.loc (.blk 0 0 .whole) [], .val (.int 12) []]) memR
        (.val (.ptr (.blk 1 12 .whole)) [rdP, wrP]) m' ∧ holdsRow m' 12 :=
  ⟨⟨_, .vmPtrIncDec (al := 8) (b := 0) (off := 0) (q' := .blk 1 12 .whole) rfl rfl memR_loadV
      (.blk rfl rfl rfl (by decide) (by decide) (by decide))
      (.mk (.blk rfl rfl rfl (by decide) (aligned0 rfl rfl (by decide))) rfl (by writable_bytes) rfl) (noClash_nil _),
    _, rfl, by decide⟩,
   _, .vmPtrIncDec (al := 8) (b := 0) (off := 0) (q' := .blk 1 12 .whole) rfl rfl memR_loadV
      (.blk rfl rfl rfl (by decide) (by decide) (by decide))
      (.mk (.blk rfl rfl rfl (by decide) (aligned0 rfl rfl (by decide))) rfl (by writable_bytes) rfl) (noClash_nil _),
    _, rfl, by decide⟩

/-- **`p++`'s store may be deferred** (`Red.defer`, as `i++`'s): the
node gives its value, the pointer read, with the store pending, a
read-modify-write's (`rmwNode`, so `RExpr.rmwOpen` holds every call back
until it is made, `Step.call`), and `p` still holds the pointer to `x`
until the store is made (`Red.pendFire`), which leaves it at the next
row, 12 bytes on. -/
theorem vm_ptr_inc_defers (a : Act) :
    ∃ st m₁, Red ⟨L, a⟩ (.op (vmIncN false (lv ptrTy)) ptrTy [.loc (.blk 0 0 .whole) [], .val (.int 12) []]) memR
        (.pend st (.val (.ptr (.blk 1 0 .whole)) [rdP, wrP])) m₁ ∧
      st.rmw = true ∧ st.blk = 0 ∧ holdsRow m₁ 0 ∧
      ∃ m₂, Red ⟨L, a⟩ (.pend st (.val (.ptr (.blk 1 0 .whole)) [rdP, wrP])) m₁ (.val (.ptr (.blk 1 0 .whole)) [rdP, wrP]) m₂ ∧
        holdsRow m₂ 12 :=
  ⟨_, _, .defer rfl (fun _ h => by cases h)
      (.vmPtrIncDec (al := 8) (b := 0) (off := 0) (q' := .blk 1 12 .whole) rfl rfl memR_loadV
        (.blk rfl rfl rfl (by decide) (by decide) (by decide))
        (.mk (.blk rfl rfl rfl (by decide) (aligned0 rfl rfl (by decide))) rfl (by writable_bytes) rfl) (noClash_nil _))
      rfl rfl rfl rfl rfl,
    rfl, rfl, ⟨_, rfl, by decide⟩, _, .pendFire rfl rfl, _, rfl, by decide⟩

/-- **`p += 2` advances `p` by two run-time elements,** to one past `x`'s
end, and its value is the pointer stored, which `p` then holds. -/
theorem vm_ptr_add (a : Act) :
    ∃ m', Red ⟨L, a⟩ (.op (vmAddN (lv ptrTy)) ptrTy [.loc (.blk 0 0 .whole) [], .val (.int 2) [], .val (.int 12) []]) memR
      (.val (.ptr (.blk 1 24 .whole)) [rdP, wrP]) m' ∧ holdsRow m' 24 :=
  ⟨_, .vmPtrCompound (al := 8) (b := 0) (off := 0) (q' := .blk 1 24 .whole) rfl rfl
    (compoundNC_of (noConflict_reads _ (by decide))) memR_loadV
    (.blk rfl rfl rfl (by decide) (by decide) (by decide))
    (.mk (.blk rfl rfl rfl (by decide) (aligned0 rfl rfl (by decide))) rfl (by writable_bytes) rfl) (noClash_nil _),
   _, rfl, by decide⟩

/-- `p`'s bytes, as `memR` has them, are the pointer to `x`. -/
theorem memR_whole : Mem.wholePtr (Mem.getBytes blkPR 0 Chunk.ptr.size) = some (.blk 1 0 .whole) := by decide

theorem memR_noUndef : ∀ blk, memR.blocks 0 = some blk → ∀ i < 8, blk.contents (0 + i) ≠ .undef := by
  intro blk hb i hi
  simp only [memR, ↓reduceIte, Option.some.injEq] at hb; subst hb
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- **`p += 3` steps out of `x`** (three rows of 12 bytes past a 24-byte
array, C17 6.5.6p8): no step (`Mem.PtrAdd`), so undefined
(`Step.exprUB`: the node is of the slice, `vm_rmw_inSlice`). -/
theorem vm_ptr_add_oob (a : Act) (r' : RExpr) (m' : Mem) :
    ¬ Red ⟨L, a⟩ (.op (vmAddN (lv ptrTy)) ptrTy [.loc (.blk 0 0 .whole) [], .val (.int 3) [], .val (.int 12) []]) memR r' m' := by
  suffices H : ∀ r' m', Red ⟨L, a⟩ (.op (vmAddN (lv ptrTy)) ptrTy [.loc (.blk 0 0 .whole) [], .val (.int 3) [], .val (.int 12) []])
      memR r' m' → (∀ st e, r' ≠ .pend st e) → False by
    intro h
    by_cases hp : ∃ st e, r' = .pend st e
    · cases h with
      | defer _ _ hi => exact H _ _ hi (fun _ _ h => by cases h)
      | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
      | _ => obtain ⟨_, _, hp⟩ := hp; cases hp
    · exact H _ _ h fun st e he => hp ⟨st, e, he⟩
  intro r' m' h hnp
  cases h with
  | defer => exact hnp _ _ rfl
  | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
  | vmPtrCompound _ hacc _ hl hn =>
    rw [show accessOf L.target (L.enums a.unit) (lv ptrTy).ty = some (.ptr, 8) from rfl] at hacc
    cases hacc
    replace hl := loadV_ptr_noPick hl memR_noUndef
    cases hl with
    | mk hr hb hd =>
      cases hr with
      | blk hb₀ =>
        simp [memR] at hb; subst hb
        cases hd with
        | ptrWhole hw =>
          rw [memR_whole] at hw; cases hw
          cases hn with
          | blk hb₁ _ _ _ _ hhi =>
            simp [Mem.commit, Mem.norm, memR] at hb₁; subst hb₁; exact absurd hhi (by decide)
        | ptrInts hw => rw [memR_whole] at hw; cases hw

/-- **`p += (p = q, 1)`-like: an index whose evaluation wrote `p`,
unsettled,** conflicts with the update's read of `p` (C17 6.5p2,
6.5.16.2p3: the read is unsequenced with the index's side effects), so
no step (`CompoundNoConflict`), and undefined (`Step.exprUB`). -/
theorem vm_ptr_add_conflict (a : Act) (r' : RExpr) (m' : Mem) :
    ¬ Red ⟨L, a⟩ (.op (vmAddN (lv ptrTy)) ptrTy [.loc (.blk 0 0 .whole) [], .val (.int 1) [wrP], .val (.int 12) []]) memR r' m' := by
  suffices H : ∀ r' m', Red ⟨L, a⟩ (.op (vmAddN (lv ptrTy)) ptrTy [.loc (.blk 0 0 .whole) [], .val (.int 1) [wrP], .val (.int 12) []])
      memR r' m' → (∀ st e, r' ≠ .pend st e) → False by
    intro h
    by_cases hp : ∃ st e, r' = .pend st e
    · cases h with
      | defer _ _ hi => exact H _ _ hi (fun _ _ h => by cases h)
      | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
      | _ => obtain ⟨_, _, hp⟩ := hp; cases hp
    · exact H _ _ h fun st e he => hp ⟨st, e, he⟩
  intro r' m' h hnp
  cases h with
  | defer => exact hnp _ _ rfl
  | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
  | vmPtrCompound _ hacc hnc hl =>
    rw [show accessOf L.target (L.enums a.unit) (lv ptrTy).ty = some (.ptr, 8) from rfl] at hacc
    cases hacc
    replace hl := loadV_ptr_noPick hl memR_noUndef
    cases hl with
    | mk hr hb hd =>
      cases hr with
      | blk hb₀ =>
        simp [memR] at hb; subst hb
        exact hnc.2 ⟨_, List.mem_singleton_self _, wrP, by simp [wrP, show touchKindAt memR 0 0 Chunk.ptr (lv ptrTy) = .plain from rfl],
          ⟨rfl, rfl, rfl, .inl ⟨rfl, rfl, by simp [wrP, show touchKindAt memR 0 0 Chunk.ptr (lv ptrTy) = .plain from rfl]⟩⟩, .inr rfl⟩

/-- Of a `volatile` pointer, `p += 3` out of `x` has no volatile step
(`VolRMW.vmPtrCompound`, `Mem.PtrAdd`) ... -/
theorem vol_vm_ptr_add_oob_no_step :
    ¬ ∃ evs r' m', VolRMW T #[] P (.op (vmAddN (lv vptrTy)) ptrTy [.loc (.blk 0 0 .whole) [], .val (.int 3) [], .val (.int 12) []])
      memR evs r' m' := by
  rintro ⟨evs, r', m', h⟩
  cases h with
  | vmPtrCompound _ hacc _ hl hrv hva hn =>
    rw [show accessOf T #[] (lv vptrTy).ty = some (.ptr, 8) from rfl] at hacc
    cases hacc
    replace hl := loadV_ptr_noPick hl memR_noUndef
    cases hl with
    | mk hr hb hd =>
      cases hr with
      | blk hb₀ =>
        simp [memR] at hb; subst hb
        cases hd with
        | ptrWhole hw =>
          rw [memR_whole] at hw; cases hw
          cases hrv with
          | fresh hb' _ ha => simp [Mem.commit, Mem.norm, memR] at hb'; subst hb'; simp [blkPR, blkP] at ha
          | known =>
            cases hva with
            | ptr _ hrp =>
              cases hrp with
              | blk hrv' =>
                cases hrv' with
                | fresh hb' _ ha => simp [Mem.commit, Mem.norm, memR] at hb'; subst hb'; simp [blkX2, blkX] at ha
                | known =>
                  cases hn with
                  | blk hb₁ _ _ _ _ hhi => simp [Mem.commit, Mem.norm, memR] at hb₁; subst hb₁; exact absurd hhi (by decide)
        | ptrInts hw => rw [memR_whole] at hw; cases hw

/-- ... so it is undefined once its read is made: the read's event, then
`.wrong`, and no write (`Step.volRMWUB`). -/
theorem vol_vm_ptr_add_oob_step (E : EnvSpec) (log : List Event) (a : Act) (k : Cont) :
    Step L E log (.expr (.op (vmAddN (lv vptrTy)) ptrTy [.loc (.blk 0 0 .whole) [], .val (.int 3) [], .val (.int 12) []])
      .discard k a [] memR) none (.emit [.vol false 16 (.mk 64 32)] .wrong) :=
  .volRMWUB (r' := .hole []) (e' := .hole []) (noConflict_le1 _ (by decide)) .here ⟨rfl, rfl⟩ (.reveal .refl)
    (.inl ⟨_, .mk rfl rfl (.ofLoad memR_load (by simp)) (.known rfl rfl rfl) memR_volAbi, rfl⟩) vol_vm_ptr_add_oob_no_step

/-- `int (*p)[9]`'s rows: 36 bytes, the element size as written. -/
def szE36 : Ast.Expr := .mk (.intConst 36) (.mk (.int .ulong) {} none) .rvalue default

/-- **`p++` by a row of 36 bytes steps out of the 24-byte `x`** (a
synthetic fixture: `p` pointing to rows of 9 `int`s, its element size `szE36`; C17 6.5.6p8): no step, so undefined (`Step.exprUB`, `vm_rmw_inSlice`); of a
`volatile` pointer, no volatile step either, so the read's event, then
`.wrong`, and no write (`Step.volRMWUB`). -/
theorem vm_ptr_inc_oob (a : Act) (r' : RExpr) (m' : Mem) :
    ¬ Red ⟨L, a⟩ (.op (.vmPtrIncDec false true (lv ptrTy) szE36) ptrTy [.loc (.blk 0 0 .whole) [], .val (.int 36) []]) memR r' m' := by
  suffices H : ∀ r' m', Red ⟨L, a⟩ (.op (.vmPtrIncDec false true (lv ptrTy) szE36) ptrTy [.loc (.blk 0 0 .whole) [], .val (.int 36) []])
      memR r' m' → (∀ st e, r' ≠ .pend st e) → False by
    intro h
    by_cases hp : ∃ st e, r' = .pend st e
    · cases h with
      | defer _ _ hi => exact H _ _ hi (fun _ _ h => by cases h)
      | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
      | _ => obtain ⟨_, _, hp⟩ := hp; cases hp
    · exact H _ _ h fun st e he => hp ⟨st, e, he⟩
  intro r' m' h hnp
  cases h with
  | defer => exact hnp _ _ rfl
  | pendLift _ hi => exact absurd (List.mem_of_getElem? hi) (by simp)
  | compoundRead _ _ _ hd => simp [RExpr.done] at hd
  | vmPtrIncDec _ hacc hl hn =>
    rw [show accessOf L.target (L.enums a.unit) (lv ptrTy).ty = some (.ptr, 8) from rfl] at hacc
    cases hacc
    replace hl := loadV_ptr_noPick hl memR_noUndef
    cases hl with
    | mk hr hb hd =>
      cases hr with
      | blk hb₀ =>
        simp [memR] at hb; subst hb
        cases hd with
        | ptrWhole hw =>
          rw [memR_whole] at hw; cases hw
          cases hn with
          | blk hb₁ _ _ _ _ hhi =>
            simp [Mem.commit, Mem.norm, memR] at hb₁; subst hb₁; exact absurd hhi (by decide)
        | ptrInts hw => rw [memR_whole] at hw; cases hw

theorem vol_vm_ptr_inc_oob_no_step :
    ¬ ∃ evs r' m', VolRMW T #[] P (.op (.vmPtrIncDec false true (lv vptrTy) szE36) ptrTy [.loc (.blk 0 0 .whole) [], .val (.int 36) []])
      memR evs r' m' := by
  rintro ⟨evs, r', m', h⟩
  cases h with
  | vmPtrIncDec _ hacc hl hrv hva hn =>
    rw [show accessOf T #[] (lv vptrTy).ty = some (.ptr, 8) from rfl] at hacc
    cases hacc
    replace hl := loadV_ptr_noPick hl memR_noUndef
    cases hl with
    | mk hr hb hd =>
      cases hr with
      | blk hb₀ =>
        simp [memR] at hb; subst hb
        cases hd with
        | ptrWhole hw =>
          rw [memR_whole] at hw; cases hw
          cases hrv with
          | fresh hb' _ ha => simp [Mem.commit, Mem.norm, memR] at hb'; subst hb'; simp [blkPR, blkP] at ha
          | known =>
            cases hva with
            | ptr _ hrp =>
              cases hrp with
              | blk hrv' =>
                cases hrv' with
                | fresh hb' _ ha => simp [Mem.commit, Mem.norm, memR] at hb'; subst hb'; simp [blkX2, blkX] at ha
                | known =>
                  cases hn with
                  | blk hb₁ _ _ _ _ hhi => simp [Mem.commit, Mem.norm, memR] at hb₁; subst hb₁; exact absurd hhi (by decide)
        | ptrInts hw => rw [memR_whole] at hw; cases hw

theorem vol_vm_ptr_inc_oob_step (E : EnvSpec) (log : List Event) (a : Act) (k : Cont) :
    Step L E log (.expr (.op (.vmPtrIncDec false true (lv vptrTy) szE36) ptrTy [.loc (.blk 0 0 .whole) [], .val (.int 36) []])
      .discard k a [] memR) none (.emit [.vol false 16 (.mk 64 32)] .wrong) :=
  .volRMWUB (r' := .hole []) (e' := .hole []) (noConflict_le1 _ (by decide)) .here ⟨rfl, rfl⟩ (.reveal .refl)
    (.inl ⟨_, .mk rfl rfl (.ofLoad memR_load (by simp)) (.known rfl rfl rfl) memR_volAbi, rfl⟩) vol_vm_ptr_inc_oob_no_step

/-- The update is a redex of the slice once its operands are values
(`NodeInSlice`: a non-volatile pointer object), so with no step it is
undefined (`Step.exprUB`). -/
theorem vm_rmw_inSlice :
    RedInSlice T #[] (.op (vmAddN (lv ptrTy)) ptrTy [.loc (.blk 0 0 .whole) [], .val (.int 3) [], .val (.int 12) []]) ∧
      RedInSlice T #[] (.op (vmIncN false (lv ptrTy)) ptrTy [.loc (.blk 0 0 .whole) [], .val (.int 12) []]) :=
  ⟨⟨by simp [RExpr.done], ⟨rfl, rfl⟩⟩, ⟨by simp [RExpr.done], ⟨rfl, rfl⟩⟩⟩

/-! #### The early read of `p += n` on a pointer to a VLA

As for `ptrCompound` (`Red.compoundRead`), `p += n` may read `p` while
`n` is being evaluated and hold the bytes; with `n` a value its element
size is then started after the held read (`Red.vmCompoundStrideHeld`),
and the update is the one on the held bytes (`Red.vmCompoundHeld`). A
call ready in the element size gives the held read up
(`Red.vmCompoundDrop`), as `compoundDrop` does. -/

def vmSubN (l : Ast.Expr) : ExprNode := .vmPtrCompoundAssign l (rv intTy) szE true

/-- The bytes of a pointer to `x`'s second row, read early. -/
def heldP4 : List AByte := (List.range 8).map fun i => .frag (.blk 1 12 .whole) i

/-- `p -= n` reads `p` early, while `n` is still to be evaluated
(`Red.compoundRead`), holding its bytes. -/
theorem vm_rmw_early_read (a : Act) :
    Red ⟨L, a⟩ (.op (vmSubN (lv ptrTy)) ptrTy [.loc (.blk 0 0 .whole) [], .src (rv intTy)]) memR
      (.op (vmSubN (lv ptrTy)) ptrTy [.loc (.blk 0 0 .whole) [], .src (rv intTy), .val (.agg (Mem.getBytes blkPR 0 8)) []]) memR :=
  .compoundRead (blk := blkPR) rfl rfl rfl rfl rfl (by rintro (⟨_, _, _, _, _, _, _, _, hp, _⟩ | ⟨_, _, _, _, _, _, _, _, _, hp, _⟩) <;> cases hp) (.ofLoad memR_load (by simp)) rfl rfl
    (by decide)

/-- The element size starts after the held read. -/
theorem vm_rmw_held_stride (X : Ctx) (m : Mem) :
    Red X (.op (vmSubN (lv ptrTy)) ptrTy [.loc (.blk 0 0 .whole) [], .val (.int 1) [], .val (.agg heldP4) []]) m
      (.op (vmSubN (lv ptrTy)) ptrTy [.loc (.blk 0 0 .whole) [], .val (.int 1) [], .val (.agg heldP4) [], .src szE]) m :=
  .vmCompoundStrideHeld

/-- **`p -= 1` with `p` read early, holding `x + 1` (the second row)**
while the memory now holds `x`: the update is that of the held pointer,
`x + 1 - 1`, so `x` (read now it would be `x - 1`, out of bounds), which
`p` then holds. -/
theorem vm_ptr_sub_held (a : Act) :
    ∃ m', Red ⟨L, a⟩ (.op (vmSubN (lv ptrTy)) ptrTy
        [.loc (.blk 0 0 .whole) [], .val (.int 1) [], .val (.agg heldP4) [], .val (.int 12) []]) memR
      (.val (.ptr (.blk 1 0 .whole)) [rdP, wrP]) m' ∧ holdsRow m' 0 :=
  ⟨_, .vmCompoundHeld (c := .ptr) (al := 8) (b := 0) (off := 0) rfl
    (.blk rfl rfl rfl (by decide) (aligned0 rfl rfl (by decide))) rfl
    (.vmPtrCompound (al := 8) (b := 0) (off := 0) (q := .blk 1 12 .whole) (q' := .blk 1 0 .whole) rfl rfl
      (compoundNC_of (noConflict_reads _ (by decide)))
      (.ofLoad (.mk (.blk rfl rfl rfl (by decide) (aligned0 rfl rfl (by decide))) rfl (.ptrWhole (by decide))) (by simp))
      (.blk rfl rfl rfl (by decide) (by decide) (by decide))
      (.mk (.blk rfl rfl rfl (by decide) (aligned0 rfl rfl (by decide))) rfl (by writable_bytes) rfl) (noClash_nil _)),
   _, rfl, by decide⟩

/-- A call with no operands, ready. -/
def readyC : RExpr := .op (.call (rv intTy) #[] (.mk intTy [] false true) false) intTy []

/-- A call ready in the element size gives the held read up. -/
theorem vm_rmw_held_drop (X : Ctx) (m : Mem) :
    Red X (.op (vmSubN (lv ptrTy)) ptrTy [.loc (.blk 0 0 .whole) [], .val (.int 1) [], .val (.agg heldP4) [], readyC]) m
      (.op (vmSubN (lv ptrTy)) ptrTy [.loc (.blk 0 0 .whole) [], .val (.int 1) [], readyC]) m :=
  .vmCompoundDrop (.inl ⟨_, _, _, _, _, _, .hole [], .hole [], .here, by simp⟩)

/-- `__builtin_alloca(1)` with its operand evaluated: the frontend's
native node (`IsAlloca`), a call ready (`CallReadyIn`). -/
def readyA : RExpr :=
  .op (.builtin (.alloca none none) #[rv (.mk (.int .ulong) {} none)] "__builtin_alloca" false)
    (.mk (.pointer (.mk .void {} none)) {} none) [.val (.int 1) []]

/-- `p -= 1` with its read held, and with the held read given up, its
element size a ready `alloca`. -/
def heldA : RExpr := .op (vmSubN (lv ptrTy)) ptrTy [.loc (.blk 0 0 .whole) [], .val (.int 1) [], .val (.agg heldP4) [], readyA]
def droppedA : RExpr := .op (vmSubN (lv ptrTy)) ptrTy [.loc (.blk 0 0 .whole) [], .val (.int 1) [], readyA]

/-- **A ready `alloca` in the element size gives the held read up**
(`Red.vmCompoundDrop`, by `CallReadyIn`'s `alloca` case), and the
allocation comes after: while the read is held the read-modify-write is
open (`RExpr.rmwOpen`, which `Step.alloca` asks to be false); once it is
given up, `alloca` allocates its block, added to the function's
outermost block (`Step.alloca`), wherever a placement holds it (C17
6.5.16.2p3, 6.5.2.2p10: the read comes after the call). -/
theorem vm_rmw_held_drop_alloca (L' : Linked) (E : EnvSpec) (log : List Event) (a : Act) (stk : List Frame) (m : Mem)
    (hpl : ∃ pl, Mem.Consistent (m.alloc (vlaBytes 1) allocaAlign .untyped (.object true) .unit false).1 pl) :
    RExpr.rmwOpen heldA = true ∧ Red ⟨L', a⟩ heldA m droppedA m ∧ RExpr.rmwOpen droppedA = false ∧
      Step L' E log (.expr droppedA .discard (.endBlock [0] .stop) a stk m) none
        (.expr (.op (vmSubN (lv ptrTy)) ptrTy [.loc (.blk 0 0 .whole) [], .val (.int 1) [], .val (.ptr (.blk m.next 0 .whole)) []])
          .discard (.endBlock [0, m.next] .stop) a stk
          (m.alloc (vlaBytes 1) allocaAlign .untyped (.object true) .unit false).1) :=
  ⟨rfl, .vmCompoundDrop (.inr ⟨_, _, _, _, _, _, .hole [], .hole [], rfl, .here, by simp [RExpr.done]⟩), rfl,
    .alloca (noConflict_le1 _ (by simp [droppedA, readyA, RExpr.touched, touchedList])) rfl rfl (.kid (i := 2) rfl .here) hpl⟩

/-- The held read is a read-modify-write in progress, with its element
size started too (`heldRead`): no call starts then. -/
theorem vm_rmw_held_open :
    RExpr.rmwOpen (.op (vmSubN (lv ptrTy)) ptrTy [.loc (.blk 0 0 .whole) [], .val (.int 1) [], .val (.agg heldP4) [], .src szE]) = true :=
  rfl

/-- **Of a `volatile` pointer, `p++` is one volatile read-modify-write**:
the read's event and the write's (`x`'s address 32, then the next row's,
44), consecutive, and the value is the pointer read; `p` then holds the
next row's. -/
theorem vol_vm_ptr_postinc_events :
    ∃ m', VolRMW T #[] P (.op (vmIncN false (lv vptrTy)) ptrTy [.loc (.blk 0 0 .whole) [], .val (.int 12) []]) memR
      [.vol false 16 (.mk 64 32), .vol true 16 (.mk 64 44)] (.val (.ptr (.blk 1 0 .whole)) [rdP, wrP]) m' ∧ holdsRow m' 12 :=
  ⟨_, .vmPtrIncDec (al := 8) (b := 0) (off := 0) (base := 16) (q' := .blk 1 12 .whole) rfl rfl memR_loadV
    (.known rfl rfl rfl) memR_volAbi (.blk rfl rfl rfl (by decide) (by decide) (by decide))
    (.mk (.blk rfl rfl rfl (by decide) (aligned0 rfl rfl (by decide))) rfl (by writable_bytes) rfl) (noClash_nil _)
    (.ptr ⟨_, rfl, rfl⟩ (.blk (.known rfl rfl rfl)) rfl),
   _, rfl, by decide⟩

/-- **`p += 1` likewise, by the run-time element size,** and its value
is the stored pointer, which `p` then holds. -/
theorem vol_vm_ptr_add_events :
    ∃ m', VolRMW T #[] P (.op (vmAddN (lv vptrTy)) ptrTy [.loc (.blk 0 0 .whole) [], .val (.int 1) [], .val (.int 12) []]) memR
      [.vol false 16 (.mk 64 32), .vol true 16 (.mk 64 44)] (.val (.ptr (.blk 1 12 .whole)) [rdP, wrP]) m' ∧ holdsRow m' 12 :=
  ⟨_, .vmPtrCompound (al := 8) (b := 0) (off := 0) (base := 16) (q' := .blk 1 12 .whole) rfl rfl
    (compoundNC_of (noConflict_reads _ (by decide))) memR_loadV
    (.known rfl rfl rfl) memR_volAbi (.blk rfl rfl rfl (by decide) (by decide) (by decide))
    (.mk (.blk rfl rfl rfl (by decide) (aligned0 rfl rfl (by decide))) rfl (by writable_bytes) rfl) (noClash_nil _)
    (.ptr ⟨_, rfl, rfl⟩ (.blk (.known rfl rfl rfl)) rfl),
   _, rfl, by decide⟩

/-- The volatile forms are `VolRMWRedex`es once the element size is a
value, so one with no step is undefined (`Step.volRMWUB`). -/
theorem vol_vm_rmw_redex :
    VolRMWRedex T #[] (.op (vmIncN false (lv vptrTy)) ptrTy [.loc (.blk 0 0 .whole) [], .val (.int 12) []]) ∧
      VolRMWRedex T #[] (.op (vmAddN (lv vptrTy)) ptrTy [.loc (.blk 0 0 .whole) [], .val (.int 1) [], .val (.int 12) []]) :=
  ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩

end VerifiedCC.C.SemTestsVolRMW
