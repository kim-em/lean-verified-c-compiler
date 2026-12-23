/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.Activation
import VerifiedCC.Proof.Lower.MemExt

/-!
# Entering the path of a `switch`'s jump

Along related paths (`PathRAt`), the lowered `switch`'s entry
(`Lc.Enter`, from the `block` around the body) is C's (`C.Enter`, from
`C.Cont.endSwitch`): each `scope` allocates its slots as C's block
allocates its objects (`allocSlots_allocLocals`), the entered
continuations are related (`LowKAt`), the memories equal but for
`extCalls` (`enterR`); and C's entry has a lowered one (`enterR_c`).
These transfer the existence of an entry; that a missing entry is
undefined in C (`switchEnterUB`) takes `PathSized` besides, which
`done_switch` gets from the progress invariant. Each takes premises
beyond the related paths. `enterR`: the slots the context gives the
objects (`SlotsOK`, `SlotR`), a declaration in the activation's body of
each block object (`a.localVar`; the entry itself allocates its live
instance, C17 6.2.4p6), the memories equal but for `extCalls` (`MemEq`), the continuations
related (`LowKAt`) and a lowered entry. `enterR_c`: `SlotsOK`, `MemEq`
(likewise) and C's entry, which gives a lowered entry with any target
continuation.

Owner: lane A (`Lower.correct`).
-/

namespace VerifiedCC.Proof.Lower

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.IR VerifiedCC.Compile VerifiedCC.Compile.Lower
open VerifiedCC.C.Mem

/-- C's allocation of a block's objects keeps the activation's function,
body and unit. -/
theorem allocLocals_keeps {L : C.Linked} {a a' : C.Act} {m m' : C.Mem} {xs bs} (h : C.AllocLocals L a m xs a' m' bs) :
    a'.fn = a.fn ∧ a'.body = a.body ∧ a'.unit = a.unit := by
  induction h with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons _ _ _ _ ih => exact ih

/-- C's allocation of a block's objects, with other outside definitions
(`C.AllocLocals.ext`). -/
theorem allocLocals_withExt {L : C.Linked} {a a' : C.Act} {m m₁ : C.Mem} {xs bs}
    (h : C.AllocLocals L a m xs a' m₁ bs) (d : String → Option (Nat × List C.ExtCall)) :
    C.AllocLocals L a (m.withExt d) xs a' (m₁.withExt d) bs := by
  induction h with
  | nil => exact .nil
  | cons hlv hsz hpl _ ih => exact .cons hlv hsz hpl ih

/-- `Lc`'s entry changes only the activation's slots. -/
theorem lc_enter_act {a : Lc.Act} {m : C.Mem} {fs : List Lc.PathFrame} {k : Lc.Cont} {a' : Lc.Act} {m' : C.Mem}
    {k' : Lc.Cont} (h : Lc.Enter a m fs k a' m' k') : a' = { a with slots := a'.slots } := by
  induction h with
  | nil => rfl
  | seq _ ih | block _ ih | loop _ ih => exact ih
  | scope _ _ ih => rw [ih]

theorem localVar_congr {a a₁ : C.Act} (hb : a₁.body = a.body) (x : String) : a₁.localVar x = a.localVar x := by
  unfold C.Act.localVar; rw [hb]

variable {fl : Bool}

/-- **The lowered entry is C's.** -/
theorem enterR {L : C.Linked} {X : SCtx} {fs : List C.PathFrame} {fs' : List Lc.PathFrame} {Y : SCtx}
    (hp : PathRAt fl X fs fs' Y) :
    ∀ {a : C.Act} {a' : Lc.Act} {m mL : C.Mem} {k : C.Cont} {K : Lc.Cont} {a₂' : Lc.Act} {mL₂ : C.Mem}
      {K₂ : Lc.Cont},
      ((∀ t, a'.fn.tables.declTy a'.unit t = L.declTy a.unit t) ∧
        SlotsOK L.target (L.comps a.unit) (L.enums a.unit) X.E.slotOf a'.fn.slots a) → SlotR X.E.slotOf a'.slots a.locals →
      (∀ xs, C.PathFrame.block xs ∈ fs → ∀ x ∈ xs, ∃ lv, a.localVar x = some lv) → MemEq m mL →
      LowKAt fl X k (kflat K).1 (kflat K).2 → Lc.Enter a' mL fs' K a₂' mL₂ K₂ →
      ∃ a₂ m₂ k₂, C.Enter L a m fs k a₂ m₂ k₂ ∧ SlotR X.E.slotOf a₂'.slots a₂.locals ∧ a₂.fn = a.fn ∧
        a₂.body = a.body ∧ a₂.unit = a.unit ∧ MemEq m₂ mL₂ ∧ LowKAt fl Y k₂ (kflat K₂).1 (kflat K₂).2 := by
  induction hp with
  | nil =>
    intro a a' m mL k K a₂' mL₂ K₂ _ hr _ hm hk he
    cases he
    exact ⟨a, m, k, .nil, hr, rfl, rfl, rfl, hm, hk⟩
  | @last X₀ _ _ _ _ ih =>
    intro a a' m mL k K a₂' mL₂ K₂ hok hr hlv hm hk he
    have hk' : LowKAt fl X₀ (.seq [] k) (kflat K).1 (kflat K).2 := by
      simpa using LowKAt.seq (LowSLAt.nil (n := 0)) hk
    obtain ⟨a₂, m₂, k₂, he', h⟩ := ih hok hr (fun xs hx => hlv xs (List.mem_cons_of_mem _ hx)) hm hk' he
    exact ⟨a₂, m₂, k₂, .seq he', h⟩
  | @seq X₀ rest _ st sts _ _ _ _ hsl _ ih =>
    intro a a' m mL k K a₂' mL₂ K₂ hok hr hlv hm hk he
    cases he with
    | seq he =>
    have hk' : LowKAt fl X₀ (.seq rest k) (kflat (.seq (seqList (st :: sts)) K)).1
        (kflat (.seq (seqList (st :: sts)) K)).2 := by
      simp only [kflat, flatS_seqList]; exact .seq hsl hk
    obtain ⟨a₂, m₂, k₂, he', h⟩ := ih hok hr (fun xs hx => hlv xs (List.mem_cons_of_mem _ hx)) hm hk' he
    exact ⟨a₂, m₂, k₂, .seq he', h⟩
  | @block X xs ss _ _ _ hxs _ ih =>
    intro a a' m mL k K a₂' mL₂ K₂ hok hr hlv hm hk he
    cases he with
    | @scope _ _ _ _ _ σ₁ m₁ bs _ _ _ hal he =>
    obtain ⟨a₁, hal', hr₁, hfn, hbd, hu⟩ :=
      allocSlots_allocLocals (L := L) hok.1 hok.2 hr hxs (hlv xs (List.mem_cons_self ..)) hal
    have hal'' := allocLocals_withExt hal' m.extCalls
    rw [← hm.eq_withExt] at hal''
    have hk' : LowKAt fl X (.endBlock bs k) (kflat (.scope bs K)).1 (kflat (.scope bs K)).2 := .endBlock hk
    obtain ⟨a₂, m₂, k₂, he', hr₂, hfn₂, hbd₂, hu₂, hm₂, hk₂⟩ :=
      ih (a := a₁) (a' := { a' with slots := σ₁ }) (m := m₁.withExt m.extCalls) (mL := m₁)
        ⟨by rw [hu]; exact hok.1, by rw [hu]; exact hok.2.congr hbd⟩ hr₁ (fun ys hy x hx => by
          rw [localVar_congr hbd]; exact hlv ys (List.mem_cons_of_mem _ hy) x hx) rfl hk' he
    exact ⟨a₂, m₂, k₂, .block hal'' he', hr₂, hfn₂.trans hfn, hbd₂.trans hbd, hu₂.trans hu, hm₂, hk₂⟩
  | loopWhile ht hb _ ih =>
    intro a a' m mL k K a₂' mL₂ K₂ hok hr hlv hm hk he
    cases he with
    | loop he =>
    cases he with
    | block he =>
    obtain ⟨a₂, m₂, k₂, he', h⟩ := ih hok hr (fun xs hx => hlv xs (List.mem_cons_of_mem _ hx)) hm
      (.loopWhile hk ht hb rfl) he
    exact ⟨a₂, m₂, k₂, .loopWhile he', h⟩
  | loopDo hb ht _ ih =>
    intro a a' m mL k K a₂' mL₂ K₂ hok hr hlv hm hk he
    cases he with
    | loop he =>
    cases he with
    | seq he =>
    cases he with
    | block he =>
    obtain ⟨a₂, m₂, k₂, he', h⟩ := ih hok hr (fun xs hx => hlv xs (List.mem_cons_of_mem _ hx)) hm
      (.loopDo hk hb ht (by simp [kflat])) he
    exact ⟨a₂, m₂, k₂, .loopDo he', h⟩
  | loopForTest ht hb hs _ ih =>
    intro a a' m mL k K a₂' mL₂ K₂ hok hr hlv hm hk he
    cases he with
    | loop he =>
    cases he with
    | seq he =>
    cases he with
    | block he =>
    obtain ⟨a₂, m₂, k₂, he', h⟩ := ih hok hr (fun xs hx => hlv xs (List.mem_cons_of_mem _ hx)) hm
      (.loopForTest hk ht hb hs (by simp [kflat])) he
    exact ⟨a₂, m₂, k₂, .loopFor he', h⟩
  | loopForNone hb hs _ ih =>
    intro a a' m mL k K a₂' mL₂ K₂ hok hr hlv hm hk he
    cases he with
    | loop he =>
    cases he with
    | seq he =>
    cases he with
    | block he =>
    obtain ⟨a₂, m₂, k₂, he', h⟩ := ih hok hr (fun xs hx => hlv xs (List.mem_cons_of_mem _ hx)) hm
      (.loopForNone hk hb hs (by simp [kflat])) he
    exact ⟨a₂, m₂, k₂, .loopFor he', h⟩
  | switch _ ih =>
    intro a a' m mL k K a₂' mL₂ K₂ hok hr hlv hm hk he
    cases he with
    | block he =>
    obtain ⟨a₂, m₂, k₂, he', h⟩ := ih hok hr (fun xs hx => hlv xs (List.mem_cons_of_mem _ hx)) hm
      (.endSwitch hk) he
    exact ⟨a₂, m₂, k₂, .endSwitch he', h⟩

/-- **C's entry has a lowered one.** -/
theorem enterR_c {L : C.Linked} {X : SCtx} {fs : List C.PathFrame} {fs' : List Lc.PathFrame} {Y : SCtx}
    (hp : PathRAt fl X fs fs' Y) :
    ∀ {a : C.Act} {a' : Lc.Act} {m mL : C.Mem} {k : C.Cont} {K : Lc.Cont} {a₂ : C.Act} {m₂ : C.Mem} {k₂ : C.Cont},
      ((∀ t, a'.fn.tables.declTy a'.unit t = L.declTy a.unit t) ∧
        SlotsOK L.target (L.comps a.unit) (L.enums a.unit) X.E.slotOf a'.fn.slots a) → MemEq m mL → C.Enter L a m fs k a₂ m₂ k₂ →
      ∃ a₂' mL₂ K₂, Lc.Enter a' mL fs' K a₂' mL₂ K₂ := by
  induction hp with
  | nil => intros; exact ⟨_, _, _, .nil⟩
  | last _ ih =>
    intro a a' m mL k K a₂ m₂ k₂ hok hm he
    cases he with
    | seq he => exact ih hok hm he
  | seq _ _ ih =>
    intro a a' m mL k K a₂ m₂ k₂ hok hm he
    cases he with
    | seq he =>
    obtain ⟨a₂', mL₂, K₂, he'⟩ := ih (K := .seq _ K) hok hm he
    exact ⟨a₂', mL₂, K₂, .seq he'⟩
  | @block X xs ss _ _ _ hxs _ ih =>
    intro a a' m mL k K a₂ m₂ k₂ hok hm he
    cases he with
    | @block _ _ _ _ _ a₁ m₁ bs _ _ _ hal he =>
    have hal' := allocLocals_withExt hal mL.extCalls
    rw [hm] at hal'
    obtain ⟨σ', h'⟩ := allocLocals_allocSlots (σ := a'.slots) hal' hok.1 hok.2 hxs
    obtain ⟨_, hbd, hu⟩ := allocLocals_keeps hal
    obtain ⟨a₂', mL₂, K₂, he'⟩ := ih (a' := { a' with slots := σ' }) (mL := m₁.withExt mL.extCalls) (K := .scope bs K)
      ⟨by rw [hu]; exact hok.1, by rw [hu]; exact hok.2.congr hbd⟩ (MemEq.of_withExt m₁ m₁.extCalls mL.extCalls) he
    exact ⟨a₂', mL₂, K₂, .scope h' he'⟩
  | loopWhile _ _ _ ih =>
    intro a a' m mL k K a₂ m₂ k₂ hok hm he
    cases he with
    | loopWhile he =>
    obtain ⟨a₂', mL₂, K₂, he'⟩ := ih (K := .block (.loop _ K)) hok hm he
    exact ⟨a₂', mL₂, K₂, .loop (.block he')⟩
  | loopDo _ _ _ ih =>
    intro a a' m mL k K a₂ m₂ k₂ hok hm he
    cases he with
    | loopDo he =>
    obtain ⟨a₂', mL₂, K₂, he'⟩ := ih (K := .block (.seq _ (.loop _ K))) hok hm he
    exact ⟨a₂', mL₂, K₂, .loop (.seq (.block he'))⟩
  | loopForTest _ _ _ _ ih | loopForNone _ _ _ ih =>
    intro a a' m mL k K a₂ m₂ k₂ hok hm he
    cases he with
    | loopFor he =>
    obtain ⟨a₂', mL₂, K₂, he'⟩ := ih (K := .block (.seq _ (.loop _ K))) hok hm he
    exact ⟨a₂', mL₂, K₂, .loop (.seq (.block he'))⟩
  | switch _ ih =>
    intro a a' m mL k K a₂ m₂ k₂ hok hm he
    cases he with
    | endSwitch he =>
    obtain ⟨a₂', mL₂, K₂, he'⟩ := ih (K := .block K) hok hm he
    exact ⟨a₂', mL₂, K₂, .block he'⟩

end VerifiedCC.Proof.Lower
