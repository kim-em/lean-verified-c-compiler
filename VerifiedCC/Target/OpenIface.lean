/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.Target.X64.Open
import VerifiedCC.Frontend.IntKindFacts

/-!
# The interface of linked C units: what it says about the units

Facts about `Open.ifaceOf` (not part of the trusted base: proofs about
its definitions), for the lanes that relate the target's boundary to the
units' calls:

* `extOf_lookup`: the signature the target intercepts a foreign function
  with (`Image.ext`, the slots of the `extCall` event's arguments) is the
  one every prototyped declaration of it in the linked units gives, for
  well-formed linked units (`C.Linked.WF.sameFunType`: the declarations
  of one function are compatible, so their parameter and result types
  have the same slots).

Owner: lane G.
-/

namespace VerifiedCC.Target.Open

open LeanCFrontend LeanCFrontend.Ast

/-- Atomics: compatible bases are accessed alike. -/
theorem atomicScalarOk_of_compat (T : LeanCFrontend.Target) {a b : CType} (sz : Nat) (h : C.tyCompat a b = true) :
    C.atomicScalarOk T a sz = C.atomicScalarOk T b sz := by
  cases a <;> cases b <;> simp only [C.tyCompat, Bool.false_eq_true] at h <;> first | rfl | skip
  all_goals first
    | (obtain rfl := IntKind.eq_of_beq' h; rfl)
    | (rename_i a b; cases a <;> cases b <;> first | rfl | exact absurd h (by decide))

/-- Compatible types have the same scalar size. -/
theorem scalarSize_of_compat (T : LeanCFrontend.Target) {t t' : CType} (h : C.tyCompat t t' = true) :
    C.scalarSize T t = C.scalarSize T t' := by
  cases t <;> cases t' <;> simp only [C.tyCompat, Bool.false_eq_true] at h <;>
    first | rfl | skip
  all_goals first
    | (obtain rfl := IntKind.eq_of_beq' h; rfl)
    | (rename_i a b; cases a <;> cases b <;> first | rfl | exact absurd h (by decide))
    | (rename_i a sz _ b sz' _
       simp only [Bool.and_eq_true, beq_iff_eq] at h
       obtain ⟨h, rfl⟩ := h
       simp only [C.scalarSize, atomicScalarOk_of_compat T sz h])

/-- Compatible types have the same ABI width. -/
theorem abiWidth_of_compat (T : LeanCFrontend.Target) {t t' : CType} (h : C.tyCompat t t' = true) :
    C.abiWidth T t = C.abiWidth T t' := by
  cases t <;> cases t' <;> simp only [C.tyCompat, Bool.false_eq_true] at h <;>
    first | rfl | skip
  all_goals first
    | (obtain rfl := IntKind.eq_of_beq' h; rfl)
    | (rename_i a b; cases a <;> cases b <;> first | rfl | exact absurd h (by decide))

/-- Compatible types have the same ABI slot. -/
theorem abiSlot_of_compat (T : LeanCFrontend.Target) {t t' : CType} (h : C.tyCompat t t' = true) :
    abiSlot T t = abiSlot T t' := by
  cases t <;> cases t' <;> simp only [C.tyCompat, Bool.false_eq_true] at h <;>
    first | rfl | skip
  all_goals first
    | (obtain rfl := IntKind.eq_of_beq' h; rfl)
    | (rename_i a b; cases a <;> cases b <;> first | rfl | exact absurd h (by decide))

/-- A type compatible with `void` is `void`. -/
theorem void_of_compat {t t' : CType} (h : C.tyCompat t t' = true) : t = .void ↔ t' = .void := by
  cases t <;> cases t' <;> simp_all [C.tyCompat]

/-- Compatible parameter lists have the same widths. -/
theorem widths_of_paramsCompat (T : LeanCFrontend.Target) :
    ∀ {ps ps' : List QualType}, C.paramsCompat ps ps' = true →
      (ps.map (·.ty)).mapM (abiSlot T) = (ps'.map (·.ty)).mapM (abiSlot T)
  | [], [], _ => rfl
  | .mk t _ _ :: qs, .mk t' _ _ :: qs', h => by
    simp only [C.paramsCompat, Bool.and_eq_true] at h
    rw [List.map_cons, List.map_cons, List.mapM_cons, List.mapM_cons, widths_of_paramsCompat T h.2]
    simp only [QualType.ty, abiSlot_of_compat T h.1]
  | [], _ :: _, h | _ :: _, [], h => by simp [C.paramsCompat] at h

/-- Two compatible prototyped function types have the same signature. -/
theorem abiSig_of_compat (T : LeanCFrontend.Target) {f f' : FunType} (h : C.funCompat f f' = true)
    (hp : f.prototyped = true) (hp' : f'.prototyped = true) :
    abiSig T (f.params.map (·.ty)) f.ret.ty = abiSig T (f'.params.map (·.ty)) f'.ret.ty := by
  obtain ⟨⟨r, rq, rw⟩, ps, v, p⟩ := f
  obtain ⟨⟨r', rq', rw'⟩, ps', v', p'⟩ := f'
  simp only [FunType.prototyped] at hp hp'
  subst hp hp'
  simp only [C.funCompat, C.qtCompat, Bool.and_self, ite_true, Bool.and_eq_true] at h
  have hr := h.1.2
  have hw : (ps.map (·.ty)).mapM (abiSlot T) = (ps'.map (·.ty)).mapM (abiSlot T) :=
    widths_of_paramsCompat T h.2.2
  show abiSig T (ps.map (·.ty)) r = abiSig T (ps'.map (·.ty)) r'
  unfold abiSig
  rw [hw]
  have hv := void_of_compat hr
  have hs := abiSlot_of_compat T hr
  by_cases hr0 : r = .void
  · subst hr0; rw [hv.mp rfl]
  · have hr0' : r' ≠ .void := fun e => hr0 (hv.mpr e)
    have e1 : (match r with | .void => (pure none : Option (Option AbiSlot)) | t => (abiSlot T t).map some) =
        (abiSlot T r).map some := by cases r <;> first | exact absurd rfl hr0 | rfl
    have e2 : (match r' with | .void => (pure none : Option (Option AbiSlot)) | t => (abiSlot T t).map some) =
        (abiSlot T r').map some := by cases r' <;> first | exact absurd rfl hr0' | rfl
    have e3 : (abiSlot T r).map some = (abiSlot T r').map some := by rw [hs]
    simp only [e3]

/-! Across units an enumerated type is compatible with its compatible
integer type (C17 6.7.2.2p4, `C.tyCompatIn`), and has no scalar size,
ABI width or slot where that type has one. So these facts are of two
compatible types that both have one. -/

/-- Compatible types that both have a scalar size have the same one. -/
theorem scalarSize_of_compatIn (T : LeanCFrontend.Target) {R : Nat → Nat → Bool} {E : C.EnumCmp} {t t' : CType}
    (h : C.tyCompatIn R E t t' = true) {x y : Nat} (hx : C.scalarSize T t = some x) (hy : C.scalarSize T t' = some y) :
    x = y := by
  suffices e : C.scalarSize T t = C.scalarSize T t' by rw [hx, hy] at e; exact Option.some.inj e
  cases t <;> cases t' <;> simp only [C.tyCompatIn, Bool.false_eq_true] at h <;>
    first | rfl | skip
  all_goals first
    | (simp [C.scalarSize] at hx hy; done)
    | (obtain rfl := IntKind.eq_of_beq' h; rfl)
    | (rename_i a b; cases a <;> cases b <;> first | rfl | exact absurd h (by decide))
    | (rename_i a sz _ b sz' _
       -- Both atomic bases are accessed (`atomicScalarOk`), so neither is
       -- a structure, and the sizes agree.
       simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
       simp only [C.scalarSize] at hx hy ⊢
       split at hx
       · split at hy
         · rename_i ha hb
           obtain ⟨-, hs | hs⟩ := h
           · subst hs; simp [ha, hb]
           · cases a <;> simp at hs; simp [C.atomicScalarOk] at ha
         · cases hy
       · cases hx)

/-- Compatible types that both have an ABI width have the same one. -/
theorem abiWidth_of_compatIn (T : LeanCFrontend.Target) {R : Nat → Nat → Bool} {E : C.EnumCmp} {t t' : CType}
    (h : C.tyCompatIn R E t t' = true) {x y : Nat} (hx : C.abiWidth T t = some x) (hy : C.abiWidth T t' = some y) :
    x = y := by
  suffices e : C.abiWidth T t = C.abiWidth T t' by rw [hx, hy] at e; exact Option.some.inj e
  cases t <;> cases t' <;> simp only [C.tyCompatIn, Bool.false_eq_true] at h <;>
    first | rfl | skip
  all_goals first
    | (simp [C.abiWidth] at hx hy; done)
    | (obtain rfl := IntKind.eq_of_beq' h; rfl)
    | (rename_i a b; cases a <;> cases b <;> first | rfl | exact absurd h (by decide))

/-- Compatible types that both have an ABI slot have the same one. -/
theorem abiSlot_of_compatIn (T : LeanCFrontend.Target) {R : Nat → Nat → Bool} {E : C.EnumCmp} {t t' : CType}
    (h : C.tyCompatIn R E t t' = true) {x y : AbiSlot} (hx : abiSlot T t = some x) (hy : abiSlot T t' = some y) :
    x = y := by
  suffices e : abiSlot T t = abiSlot T t' by rw [hx, hy] at e; exact Option.some.inj e
  cases t <;> cases t' <;> simp only [C.tyCompatIn, Bool.false_eq_true] at h <;>
    first | rfl | skip
  all_goals first
    | (simp [abiSlot, C.abiWidth] at hx hy; done)
    | (obtain rfl := IntKind.eq_of_beq' h; rfl)
    | (rename_i a b; cases a <;> cases b <;> first | rfl | exact absurd h (by decide))

/-- A type compatible with `void` is `void`. -/
theorem void_of_compatIn {R : Nat → Nat → Bool} {E : C.EnumCmp} {t t' : CType} (h : C.tyCompatIn R E t t' = true) : t = .void ↔ t' = .void := by
  cases t <;> cases t' <;> simp_all [C.tyCompatIn]

/-- Compatible parameter lists whose types all have ABI slots have the
same ones. -/
theorem widths_of_paramsCompatIn (T : LeanCFrontend.Target) {R : Nat → Nat → Bool} {E : C.EnumCmp} :
    ∀ {ps ps' : List QualType}, C.paramsCompatIn R E ps ps' = true → ∀ {xs ys : List AbiSlot},
      (ps.map (·.ty)).mapM (abiSlot T) = some xs → (ps'.map (·.ty)).mapM (abiSlot T) = some ys → xs = ys
  | [], [], _, _, _, hx, hy => by simp_all
  | .mk t _ _ :: qs, .mk t' _ _ :: qs', h, xs, ys, hx, hy => by
    simp only [C.paramsCompatIn, Bool.and_eq_true] at h
    simp only [List.map_cons, List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq, QualType.ty] at hx hy
    obtain ⟨x, hx1, xs', hx2, rfl⟩ := hx
    obtain ⟨y, hy1, ys', hy2, rfl⟩ := hy
    rw [abiSlot_of_compatIn T h.1 hx1 hy1, widths_of_paramsCompatIn T h.2 hx2 hy2]
  | [], _ :: _, h, _, _, _, _ | _ :: _, [], h, _, _, _, _ => by simp [C.paramsCompatIn] at h

/-- Two compatible prototyped function types that both have an ABI
signature have the same one. -/
theorem abiSig_of_compatIn (T : LeanCFrontend.Target) {R : Nat → Nat → Bool} {E : C.EnumCmp} {f f' : FunType} (h : C.funCompatIn R E f f' = true)
    (hp : f.prototyped = true) (hp' : f'.prototyped = true) {s s' : AbiSig}
    (hs : abiSig T (f.params.map (·.ty)) f.ret.ty = some s) (hs' : abiSig T (f'.params.map (·.ty)) f'.ret.ty = some s') :
    s = s' := by
  obtain ⟨⟨r, rq, rw⟩, ps, v, p⟩ := f
  obtain ⟨⟨r', rq', rw'⟩, ps', v', p'⟩ := f'
  simp only [FunType.prototyped] at hp hp'
  subst hp hp'
  simp only [C.funCompatIn, C.qtCompatIn, Bool.and_self, ite_true, Bool.and_eq_true] at h
  have hr := h.1.2
  simp only [abiSig, FunType.params, FunType.ret, QualType.ty, Option.bind_eq_bind, Option.bind_eq_some_iff] at hs hs'
  obtain ⟨xs, hxs, hs⟩ := hs
  obtain ⟨ys, hys, hs'⟩ := hs'
  obtain rfl := widths_of_paramsCompatIn T h.2.2 hxs hys
  have hv := void_of_compatIn hr
  by_cases hr0 : r = .void
  · subst hr0
    obtain rfl := hv.mp rfl
    rw [← Option.some.inj (hs.symm.trans hs')]
  · have hr0' : r' ≠ .void := fun e => hr0 (hv.mpr e)
    split at hs
    · exact absurd rfl hr0
    split at hs'
    · exact absurd rfl hr0'
    simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff, Option.pure_def, Option.some.injEq] at hs hs'
    obtain ⟨_, ⟨x, hx, rfl⟩, rfl⟩ := hs
    obtain ⟨_, ⟨y, hy, rfl⟩, rfl⟩ := hs'
    rw [abiSlot_of_compatIn T hr hx hy]

/-! ### Integer-only signatures (the floats slice, the ABI)

The compiler's units have INTEGER slots only (the intake refuses
floating point), and on those the lifting reads what it read before the
SSE slots: the INTEGER argument registers in order, and `rax`. -/

/-- The arguments of INTEGER slots are read from the INTEGER argument
registers alone. -/
theorem argValsIn_int : ∀ (ws : List Nat) (rs : List (BitVec 64)) (xs : List (BitVec 512)),
    argValsIn (ws.map .int) rs xs = (ws.zip rs).map fun (w, x) => abiOf w x
  | [], _, _ => by simp [argValsIn]
  | _ :: _, [], _ => by simp [argValsIn]
  | w :: ws, r :: rs, xs => by simp [argValsIn, argValsIn_int ws rs xs]

theorem argVals_int (ws : List Nat) (d : MachineData) :
    argVals (ws.map .int) d = (ws.zip (X64.argRegs d.regs)).map fun (w, x) => abiOf w x :=
  argValsIn_int ws _ _

/-- An INTEGER result is read from `rax`. -/
theorem retVal_int (r : Option Nat) (d : MachineData) :
    retVal (r.map .int) d = r.map (abiOf · d.regs.rax.toBitVec) := by
  cases r <;> rfl

theorem sum_gprs_int : ∀ ws : List Nat, ((ws.map AbiSlot.int).map (·.gprs)).sum = ws.length
  | [] => rfl
  | _ :: ws => by
    have := sum_gprs_int ws
    simp only [List.map_cons, List.sum_cons, List.length_cons] at this ⊢
    simp only [AbiSlot.gprs] at this ⊢
    omega

theorem sum_xmms_int : ∀ ws : List Nat, ((ws.map AbiSlot.int).map (·.xmms)).sum = 0
  | [] => rfl
  | _ :: ws => by
    have := sum_xmms_int ws
    simp only [List.map_cons, List.sum_cons] at this ⊢
    simp only [AbiSlot.xmms] at this ⊢
    omega

/-- An INTEGER-only signature fits the registers when it has at most six
arguments, each argument and the result of at most 64 bits. -/
theorem fitsRegs_int (ws : List Nat) (r : Option Nat) :
    (AbiSig.mk (ws.map .int) (r.map .int)).fitsRegs = true ↔
      ws.length ≤ 6 ∧ ∀ w ∈ ws ++ r.toList, w ≤ 64 := by
  have hr : ((r.map AbiSlot.int).toList) = r.toList.map .int := by cases r <;> rfl
  simp only [AbiSig.fitsRegs, sum_gprs_int, sum_xmms_int, hr, ← List.map_append, List.all_map,
    Bool.and_eq_true, decide_eq_true_eq, Nat.zero_le, and_true, List.all_eq_true, Function.comp_def,
    AbiSlot.ok]

/-- A signature of INTEGER arguments that fits the registers has at most
six of them. -/
theorem length_le_of_fitsRegs {sig : AbiSig} {ws : List Nat} (h : sig.fitsRegs = true)
    (ha : sig.args = ws.map .int) : ws.length ≤ 6 := by
  simp only [AbiSig.fitsRegs, ha, sum_gprs_int, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1

/-- `lookup` finds `v` when every entry at `k` holds `v` and there is one. -/
theorem lookup_of_all {α β : Type} [BEq α] [LawfulBEq α] {k : α} {v : β} :
    ∀ {l : List (α × β)}, (∀ p ∈ l, p.1 = k → p.2 = v) → (∃ p ∈ l, p.1 = k) → l.lookup k = some v
  | [], _, ⟨_, hp, _⟩ => nomatch hp
  | (a, b) :: l, hall, ⟨p, hp, hk⟩ => by
    by_cases hak : a = k
    · subst hak
      simp only [List.lookup, beq_self_eq_true]
      exact congrArg some (hall _ List.mem_cons_self rfl)
    · have hka : (k == a) = false := by simp [Ne.symm hak]
      simp only [List.lookup, hka]
      refine lookup_of_all (fun q hq => hall q (List.mem_cons_of_mem _ hq)) ⟨p, ?_, hk⟩
      rcases List.mem_cons.mp hp with rfl | hp
      · exact absurd hk hak
      · exact hp

theorem linkage_beq {l : Linkage} : (l == .external) = true ↔ l = .external := by
  cases l <;> decide

/-- A function of a unit, declared with external linkage, is a declaration
of the external symbol of its name. -/
theorem mem_funDecls {S : C.Linked} {P : Ast.Program} {u : Nat} (hP : S.units[u]? = some P) {f : FunctionDecl}
    (hf : f ∈ P.functions.toList) (hl : f.linkage = .external) : (u, f) ∈ S.funDecls ⟨none, f.symbol⟩ := by
  simp only [C.Linked.funDecls, C.Linked.unitsOf, List.mem_flatMap, List.mem_map, List.mem_filter]
  refine ⟨(u, P), ⟨(P, u), List.mem_zipIdx_iff_getElem?.mpr hP, rfl⟩, f, ⟨hf, ?_⟩, rfl⟩
  simp [C.symOf, hl]

/-- **The signature of a foreign function at the target is its
declarations'**: for well-formed linked units, a function `name` that no
unit defines, with a prototyped declaration `f` in a unit that uses it,
of signature `sig` that fits the argument registers, is intercepted with
`sig` (`Image.ext` of `ifaceOf`). -/
theorem extOf_lookup {S : C.Linked} (hwf : S.WF) {name : String} (hs : (⟨none, name⟩ : C.Sym) ∈ S.syms)
    {u : Nat} {f : FunctionDecl} (hf : (u, f) ∈ S.funDecls ⟨none, name⟩) (hp : f.type.prototyped = true)
    (hv : f.type.variadic = false) (hnd : S.funDefs ⟨none, name⟩ = []) {sig : AbiSig}
    (hsig : abiSig S.target (f.type.params.map (·.ty)) f.type.ret.ty = some sig)
    (hu : ∀ P, S.units[u]? = some P → (C.usedSyms P).contains name = true) (hlen : sig.fitsRegs = true) :
    (extOf S).lookup name = some sig := by
  -- The declarations of `name` among the units' functions.
  have decl : ∀ g P, P ∈ S.units → g ∈ P.functions.toList → g.linkage = .external → g.symbol = name →
      ∃ u', (u', g) ∈ S.funDecls ⟨none, name⟩ := by
    intro g P hP hg hl hn
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hP
    exact ⟨i, hn ▸ mem_funDecls hi hg hl⟩
  apply lookup_of_all
  · intro p hp' hk
    simp only [extOf, List.mem_filterMap, List.mem_flatMap] at hp'
    obtain ⟨P, hP, g, hg, hgp⟩ := hp'
    split at hgp
    · rename_i hc
      simp only [Bool.and_eq_true, linkage_beq] at hc
      obtain ⟨s', hs', hgp⟩ := Option.bind_eq_some_iff.mp hgp
      split at hgp
      · cases hgp
        simp only at hk ⊢
        obtain ⟨u', hu'⟩ := decl g P hP hg hc.1.1.1.1 hk
        obtain ⟨R, -, -, hc'⟩ := hwf.sameFunType _ hs (u, f) hf (u', g) hu'
        simp only [C.tyCompatIn] at hc'
        exact (abiSig_of_compatIn S.target hc' hp hc.1.1.1.2 hsig hs').symm
      · cases hgp
    · cases hgp
  · refine ⟨(name, sig), ?_, rfl⟩
    simp only [C.Linked.funDecls, C.Linked.unitsOf, List.mem_flatMap, List.mem_map] at hf
    obtain ⟨_, ⟨⟨P, u₂⟩, hP, rfl⟩, hf⟩ := hf
    simp only [List.mem_filter, Prod.mk.injEq] at hf
    obtain ⟨g, ⟨hg, hsym⟩, rfl, rfl⟩ := hf
    have hP := List.mem_zipIdx_iff_getElem?.mp hP
    have hl : g.linkage = .external := by
      by_cases e : g.linkage = .external
      · exact e
      · simp [C.symOf, e] at hsym
    have hn : g.symbol = name := by simpa [C.symOf, hl] using hsym
    simp only [extOf, List.mem_filterMap, List.mem_flatMap]
    refine ⟨P, List.mem_of_getElem? hP, g, hg, ?_⟩
    have hp' : g.type.prototyped = true := hp
    have hu' := hu P (by simpa using hP)
    have hv' : g.type.variadic = false := hv
    simpa [hl, hp', hv', hn, hnd, hsig, hlen, linkage_beq] using hu'

end VerifiedCC.Target.Open
