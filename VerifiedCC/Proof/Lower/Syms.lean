/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Compile.Lower
import VerifiedCC.IR.Lc.Sem
import VerifiedCC.Frontend.TypedFacts
import VerifiedCC.Proof.Progress.Flags

/-!
# Symbols of lowered units

The lowering keeps the C semantics' symbols (`Lower.unitRefs`,
`C.unitSyms`), so the linked `Lc` units have the symbols of their C
sources in the same order (`lower_syms`), every reference resolves to the
block the C semantics gives it (`resolve_refOfAt`, `resolve_strAt`), and
the function a unit's symbol looks up in the lowered units is the
lowering of the definition it looks up in the C units
(`funcIn_of_funDefInAt`). Together with equal
startup memories, this is the part of `Lower.correct` that is about
linking.

The units may retain declarations (`C.Linked.retained`, the commons'
rewrites of the linked source, docs/design/COMMONS.md, section 3): the
link's retained lists are `Profiles.retained`, which `srcL` reads (none
for the units as elaborated: the composition's `profilesOfUnits`, as
`srcOf`), and the lowering keeps them (`lowerKAt`, `LowersAt`;
`lowerAt` retains nothing, as the compiler). The symbol and resolution
facts hold at any retained lists (`lower_symsAt`, `resolve_refOfAt`).

Owner: lane A (`Lower.correct`).
-/

namespace VerifiedCC.Proof.Lower

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.IR VerifiedCC.Compile

variable {bf : Bool}

/-! ### Lists of results -/

/-- Two lists related pointwise. -/
inductive Pw {α β : Type} (R : α → β → Prop) : List α → List β → Prop
  | nil : Pw R [] []
  | cons {a b l r} : R a b → Pw R l r → Pw R (a :: l) (b :: r)

/-- `l.mapM f = .ok r` relates the lists pointwise. -/
theorem forall₂_of_mapM {α β ε : Type} {f : α → Except ε β} :
    ∀ {l : List α} {r : List β}, l.mapM f = .ok r → Pw (fun a b => f a = .ok b) l r
  | [], r, h => by
    simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at h; subst h; exact .nil
  | a :: l, r, h => by
    rw [List.mapM_cons] at h
    cases ha : f a with
    | error e => rw [ha] at h; cases h
    | ok b =>
      rw [ha] at h
      cases hl : l.mapM f with
      | error e => rw [hl] at h; cases h
      | ok bs =>
        rw [hl] at h
        simp only [bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h
        subst h
        exact .cons ha (forall₂_of_mapM hl)

/-! ### The symbols of one unit -/

theorem symOfRef_refOf (u : Nat) (s : String) (l : Linkage) :
    Lc.symOfRef u (Lower.refOf s l) = C.symOf u s l := by
  unfold Lc.symOfRef Lower.refOf C.symOf
  cases l <;> rfl

theorem unitRefs_syms (u : Nat) (P : Program) (k : List String := []) :
    (Lower.unitRefs P k).map (Lc.symOfRef u) = C.unitSyms u P k := by
  simp [Lower.unitRefs, C.unitSyms, List.map_map, Function.comp_def, symOfRef_refOf]

/-- A unit's symbols with nothing retained are among its symbols
retaining `k`. -/
theorem unitSyms_mono {u : Nat} {P : Program} {k : List String} {s : C.Sym} (h : s ∈ C.unitSyms u P) :
    s ∈ C.unitSyms u P k := by
  unfold C.unitSyms at h ⊢
  rcases List.mem_append.1 h with h | h
  · obtain ⟨g, hg, rfl⟩ := List.mem_map.1 h
    obtain ⟨hgm, hk⟩ := List.mem_filter.1 hg
    rw [List.contains_nil, Bool.or_false] at hk
    exact List.mem_append_left _ (List.mem_map.2 ⟨g, List.mem_filter.2 ⟨hgm, by rw [hk, Bool.true_or]⟩, rfl⟩)
  · exact List.mem_append_right _ h

/-- The symbols of a lowered unit are `Lower.unitRefs` of its source. -/
theorem unit_syms {T : Target} {P : Program} {U : Lc.Unit} {fl : Bool} {k : List String}
    (h : Lower.unit T P fl k = .ok U) : U.syms = Lower.unitRefs P k := by
  unfold Lower.unit at h
  simp only [bind, Except.bind] at h
  split at h
  · cases h
  · split at h
    · cases h
    · simp only [pure, Except.pure, Except.ok.injEq] at h; subst h; rfl

/-- What the intake's decision accepts: the source predicates, `Typed`
and `Scoped`. -/
theorem sourceCheck_ok {p : Program} (h : sourceCheck p = .ok ()) :
    (sourceRejections p).isEmpty = true ∧ Frontend.Typed p ∧ Proof.Progress.Scoped p := by
  unfold sourceCheck at h
  dsimp only at h
  split at h
  · rename_i hr
    split at h
    · rename_i ht
      rw [Bool.and_eq_true] at ht
      exact ⟨hr, ht.1, ht.2⟩
    · cases h
  · cases h


/-! ### The intake and the lowering at the flag -/

/-- The source predicates at the flag `fl` (with the floats slice at
`true`): `sourceRejections` with the first slice's check at the flag
(`Slice.checkAt`). -/
def sourceRejectionsAt (fl : Bool) (p : Program) : Array Frontend.Slice.Rejection :=
  Frontend.Slice.checkAt fl p ++ Frontend.Bounds.check p ++ Frontend.Names.check p

/-- **The intake's decision at the flag** `fl`: `sourceCheck` with the
source predicates and `Typed` at the flag (`sourceRejectionsAt`,
`Typed.checkAt`), and `Scoped`. `Typed.checkAt` is read at `F.fl`,
`F.va`, `F.vo`, `F.am` and `bf`, its typing of bit-field designators
(BF-3; docs/design/BITFIELDS.md, BF-4b-iv-c-1); its `mem` takes its
default, `false`. At `F = ⟨true, true, false, false, false⟩` and
`bf := false` it is `sourceCheck` (`sourceCheckAt_true`), since the pin
flip (#692, S3b): the compiler's `Typed.check` pins `bf := false` until
BF-5.

As for `sourceCheck`, a caller must check the frontend's `WellTyped`
judgement first (`LeanCFrontend.Check.checkWellTyped`), at either flag:
`TypedAt` does not check all of C's constraints on `switch` (`case` and
`default` only inside a `switch`, C17 6.8.1p2, among others; docs/TRUST.md,
*Callers of the AST API check `WellTyped` first*), so an AST violating
one is accepted here, and by `lowerAt`. -/
def sourceCheckAt (F : Progress.Flags) (p : Program) (bf : Bool) : Except CompileError Unit :=
  let rs := sourceRejectionsAt F.fl p
  if rs.isEmpty then
    if Frontend.Typed.checkAt F.fl p F.va F.vo F.am bf && Proof.Progress.Scoped.check p then .ok ()
    else .error (.internal "lower" "the unit does not have the facts of Typed and Scoped")
  else .error (.rejected rs)

/-- The intake's decision at the flag accepts every unit with the source
predicates, `TypedAt` and `Scoped`. -/
theorem sourceCheckAt_of {F : Progress.Flags} {p : Program} {bf : Bool} (hr : (sourceRejectionsAt F.fl p).isEmpty = true)
    (ht : Frontend.Typed.checkAt F.fl p F.va F.vo F.am bf = true) (hs : Proof.Progress.Scoped p) : sourceCheckAt F p bf = .ok () := by
  unfold sourceCheckAt
  simp only [hr, ite_true, ht,
    show Proof.Progress.Scoped.check p = true from hs, Bool.and_self]

theorem sourceCheckAt_true : (sourceCheckAt ⟨true, true, false, false, false⟩ · false) = sourceCheck := rfl

/-- **The lowering of a unit at the flag** `fl` and the flag `vo` of
volatile lvalues, retaining the declarations `keep` (`Lower.unit`'s,
`C.Linked.retained`): the intake's decision at the flags
(`sourceCheckAt`, at `bf`), then `Lower.unit` at the flag. With none
retained, at `F = ⟨fl, vo, false, false, false⟩` and at `bf := false`,
it is `lowerAt fl · vo`. Its caller checks `WellTyped` first, as `sourceCheckAt`'s
does. -/
def lowerKAt (F : Progress.Flags) (keep : List String) (p : Program) (bf : Bool) : Except CompileError Lc.Unit :=
  match sourceCheckAt F p bf with
  | .ok () => Lower.unit Target.x86_64_linux p F.fl keep
  | .error e => .error e

/-- **The lowering of a unit at the flags** `fl` and `vo`, as the
compiler lowers it (retaining nothing, `lowerKAt`, at `bf := false`, as
the compiler's `Typed.check` pins it until BF-5). At `true` and `true`
it is `lower` (`lowerAt_true`). -/
abbrev lowerAt (fl : Bool) (p : Program) (vo : Bool := false) : Except CompileError Lc.Unit := lowerKAt ⟨fl, vo, false, false, false⟩ [] p false

theorem lowerAt_true : (lowerAt true · true) = lower := rfl

/-- **The units `ps` lower at the flags `F` to `us`**, at
`bf`, unit `u` (counted from `n`) retaining `R u` (`lowerKAt`;
`C.Linked.retained`). -/
inductive LowersFrom (F : Progress.Flags) (R : Nat → List String) (bf : Bool) : Nat → List Program → List Lc.Unit → Prop
  | nil {n : Nat} : LowersFrom F R bf n [] []
  | cons {n : Nat} {p : Program} {U : Lc.Unit} {ps : List Program} {us : List Lc.Unit} :
      lowerKAt F (R n) p bf = .ok U → LowersFrom F R bf (n + 1) ps us → LowersFrom F R bf n (p :: ps) (U :: us)

/-- **The units `ps` lower at the flags `F` to `us`**, unit `u` retaining
`R u`, at `bf`. With none retained, at `F = ⟨fl, vo, false, false, false⟩`
and at `bf := false`, it is `ps.mapM (lowerAt fl · vo) = .ok us`
(`lowersAt_iff_mapM`). -/
abbrev LowersAt (F : Progress.Flags) (R : Nat → List String) (ps : List Program) (us : List Lc.Unit) (bf : Bool) : Prop :=
  LowersFrom F R bf 0 ps us

theorem LowersFrom.getElem? {F : Progress.Flags} {R : Nat → List String} :
    ∀ {n : Nat} {ps : List Program} {us : List Lc.Unit}, LowersFrom F R bf n ps us → ∀ i : Nat,
      (ps[i]? = none ∧ us[i]? = none) ∨ ∃ P U, ps[i]? = some P ∧ us[i]? = some U ∧ lowerKAt F (R (n + i)) P bf = .ok U
  | _, [], [], .nil, _ => .inl ⟨rfl, rfl⟩
  | _, _ :: _, _ :: _, .cons h _, 0 => .inr ⟨_, _, rfl, rfl, h⟩
  | n, _ :: _, _ :: _, .cons _ hs, i + 1 => by
    have := LowersFrom.getElem? hs i
    rw [show n + 1 + i = n + (i + 1) by omega] at this
    simpa using this

/-- Unit `i` of units that lower lowers, retaining `R i`. -/
theorem LowersAt.getElem? {F : Progress.Flags} {R : Nat → List String} {ps : List Program} {us : List Lc.Unit}
    (h : LowersAt F R ps us bf) (i : Nat) :
    (ps[i]? = none ∧ us[i]? = none) ∨ ∃ P U, ps[i]? = some P ∧ us[i]? = some U ∧ lowerKAt F (R i) P bf = .ok U := by
  simpa using LowersFrom.getElem? h i

/-- Each unit of units that lower has a successful lowering with some
keep list, possibly empty. -/
theorem LowersFrom.pw {F : Progress.Flags} {R : Nat → List String} :
    ∀ {n : Nat} {ps : List Program} {us : List Lc.Unit}, LowersFrom F R bf n ps us →
      Pw (fun p U => ∃ k, lowerKAt F k p bf = .ok U) ps us
  | _, [], [], .nil => .nil
  | _, _ :: _, _ :: _, .cons h hs => .cons ⟨_, h⟩ (LowersFrom.pw hs)

theorem lowersFrom_of_mapM {fl vo : Bool} {R : Nat → List String} (hR : ∀ u, R u = []) :
    ∀ {n : Nat} {ps : List Program} {us : List Lc.Unit}, ps.mapM (lowerAt fl · vo) = .ok us → LowersFrom ⟨fl, vo, false, false, false⟩ R false n ps us
  | n, ps, us, h => by
    have hpw := forall₂_of_mapM h
    clear h
    induction hpw generalizing n with
    | nil => exact .nil
    | cons hab _ ih => exact .cons (by rw [hR]; exact hab) (ih (n + 1))

theorem mapM_of_lowersFrom {fl vo : Bool} {R : Nat → List String} (hR : ∀ u, R u = []) :
    ∀ {n : Nat} {ps : List Program} {us : List Lc.Unit}, LowersFrom ⟨fl, vo, false, false, false⟩ R false n ps us → ps.mapM (lowerAt fl · vo) = .ok us
  | _, [], [], .nil => rfl
  | n, _ :: _, _ :: _, .cons h hs => by
    rw [hR] at h
    simp only [List.mapM_cons, h, mapM_of_lowersFrom hR hs, bind, Except.bind, pure, Except.pure]

/-- With none retained, the units lower as the compiler lowers them. -/
theorem lowersAt_iff_mapM {fl vo : Bool} {ps : List Program} {us : List Lc.Unit} :
    LowersAt ⟨fl, vo, false, false, false⟩ (fun _ => []) ps us false ↔ ps.mapM (lowerAt fl · vo) = .ok us :=
  ⟨mapM_of_lowersFrom (fun _ => rfl), lowersFrom_of_mapM (fun _ => rfl)⟩

/-- What the intake's decision at the flag accepts: the source
predicates, `TypedAt` and `Scoped`. -/
theorem sourceCheckAt_ok {F : Progress.Flags} {p : Program} (h : sourceCheckAt F p bf = .ok ()) :
    (sourceRejectionsAt F.fl p).isEmpty = true ∧ Frontend.Typed.checkAt F.fl p F.va F.vo F.am bf = true ∧
      Proof.Progress.Scoped p := by
  unfold sourceCheckAt at h
  dsimp only at h
  split at h
  · rename_i hr
    split at h
    · rename_i ht
      rw [Bool.and_eq_true] at ht
      exact ⟨hr, ht.1, ht.2⟩
    · cases h
  · cases h

/-- The intake, at any flags `F`, accepts only units whose recorded target
name is x86-64 Linux's, `Target.x86_64_linux.name` (`Slice.checkAt F.fl`'s
`slice.target`). -/
theorem sourceCheckAt_target {F : Progress.Flags} {p : Program} (h : sourceCheckAt F p bf = .ok ()) :
    p.target = Target.x86_64_linux.name := by
  have hs := congrArg Array.size (Array.isEmpty_iff.1 (sourceCheckAt_ok h).1)
  unfold sourceRejectionsAt at hs
  simp only [Array.size_append, List.size_toArray, List.length_nil] at hs
  cases hb : p.target == Frontend.Slice.targetName with
  | true => exact (beq_iff_eq.1 hb).trans rfl
  | false =>
    unfold Frontend.Slice.checkAt at hs
    simp only [hb, Bool.false_eq_true, ite_false, Array.size_append] at hs
    simp at hs

/-- The compiler's intake accepts only units whose recorded target name
is `Target.x86_64_linux.name` (`sourceCheckAt_target`), so `lowerFor`'s
name check never fails at `Target.x86_64_linux` (`lowerFor_x86_64`). -/
theorem sourceCheck_target {p : Program} (h : sourceCheck p = .ok ()) :
    p.target = Target.x86_64_linux.name :=
  sourceCheckAt_target (F := ⟨true, true, false, false, false⟩) h

/-- `lowerFor` at x86-64 is `lower`: its target check never fails on a
unit the intake accepts (`sourceCheck_target`). -/
theorem lowerFor_x86_64 : lowerFor Target.x86_64_linux = lower := by
  funext p
  unfold lowerFor lower
  cases hc : sourceCheck p with
  | ok u => cases u; simp [sourceCheck_target hc]
  | error e => rfl

/-- What a successful lowering at the flag gives: the source predicates,
`TypedAt`, and the lowered unit. -/
theorem lowerAt_ok {F : Progress.Flags} {k : List String} {p : Program} {U : Lc.Unit} (h : lowerKAt F k p bf = .ok U) :
    (sourceRejectionsAt F.fl p).isEmpty = true ∧ Frontend.Typed.checkAt F.fl p F.va F.vo F.am bf = true ∧
      Lower.unit Target.x86_64_linux p F.fl k = .ok U := by
  unfold lowerKAt at h
  split at h
  · rename_i hc
    exact ⟨(sourceCheckAt_ok hc).1, (sourceCheckAt_ok hc).2.1, h⟩
  · cases h

/-- A unit that lowers at the flag is `Scoped`. -/
theorem lowerAt_scoped {F : Progress.Flags} {k : List String} {p : Program} {U : Lc.Unit} (h : lowerKAt F k p bf = .ok U) :
    Proof.Progress.Scoped p := by
  unfold lowerKAt at h
  split at h
  · rename_i hc
    exact (sourceCheckAt_ok hc).2.2
  · cases h

/-- What a successful lowering gives: the source predicates, `Typed`, and
the lowered unit. -/
theorem lower_ok {p : Program} {U : Lc.Unit} (h : lower p = .ok U) :
    (sourceRejections p).isEmpty = true ∧ Frontend.Typed p ∧ Lower.unit Target.x86_64_linux p true = .ok U := by
  unfold lower at h
  split at h
  · rename_i hc
    exact ⟨(sourceCheck_ok hc).1, (sourceCheck_ok hc).2.1, h⟩
  · cases h

/-- The string literals of a unit that lowers at the flag are as the
compiler emits them (the intake's `slice.string`,
`Frontend.Slice.InSliceAt.strings`). -/
theorem lowerAt_strings {F : Progress.Flags} {k : List String} {p : Program} {U : Lc.Unit} (h : lowerKAt F k p bf = .ok U) :
    Frontend.Slice.stringsOk p = true := by
  have hs := congrArg Array.size (Array.isEmpty_iff.1 (lowerAt_ok h).1)
  unfold sourceRejectionsAt at hs
  simp only [Array.size_append, List.size_toArray, List.length_nil] at hs
  apply Frontend.Slice.InSliceAt.strings (fl := F.fl)
  rw [Array.isEmpty_iff, ← Array.size_eq_zero_iff]; omega

/-- `strOk` of the literal at index `i` of a unit whose literals are
`stringsOk`. -/
theorem strOk_of {p : Program} (h : Frontend.Slice.stringsOk p = true) {i : Nat} {d : StringData}
    (hd : p.strings.toList[i]? = some d) : Frontend.Slice.strOk p i d = true :=
  Frontend.Slice.strOk_of_stringsOk h hd

/-- The literals' symbols of a lowered unit (`Lc.Unit.strs`). -/
theorem unit_strs {T : Target} {P : Program} {U : Lc.Unit} {fl : Bool} {k : List String} (h : Lower.unit T P fl k = .ok U) :
    U.strs = P.strings.toList.map (·.symbol) := by
  unfold Lower.unit at h
  simp only [bind, Except.bind] at h
  split at h
  · cases h
  · split at h
    · cases h
    · simp only [pure, Except.pure, Except.ok.injEq] at h; subst h; rfl

theorem lowerAt_strs {F : Progress.Flags} {k : List String} {p : Program} {U : Lc.Unit} (h : lowerKAt F k p bf = .ok U) :
    U.strs = p.strings.toList.map (·.symbol) :=
  unit_strs (lowerAt_ok h).2.2

/-! ### The literals' globals -/

theorem lower_strings {p : Program} {U : Lc.Unit} (h : lower p = .ok U) : Frontend.Slice.stringsOk p = true :=
  lowerAt_strings (F := ⟨true, true, false, false, false⟩) h

theorem strGlobal_name (T : Target) (d : StringData) : (Lower.strGlobal T d).name = ⟨d.symbol, true⟩ := rfl
theorem strGlobal_init (T : Target) (d : StringData) : (Lower.strGlobal T d).init.isSome = true := rfl
theorem strGlobal_readOnly (T : Target) (d : StringData) : (Lower.strGlobal T d).readOnly = true := rfl

/-- A literal of a unit whose literals are `stringsOk` names nothing the
unit declares. -/
theorem str_declLinkage {p : Program} (h : Frontend.Slice.stringsOk p = true) {d : StringData}
    (hd : d ∈ p.strings.toList) : C.declLinkage p d.symbol = none := by
  obtain ⟨i, hi⟩ := List.getElem?_of_mem hd
  have hk := Frontend.Slice.strOk_of_stringsOk h hi
  simp only [Frontend.Slice.strOk, Bool.and_eq_true, Option.isNone_iff_eq_none] at hk
  exact hk.1.1.1.1

theorem str_ne_global {p : Program} (h : Frontend.Slice.stringsOk p = true) {d : StringData}
    (hd : d ∈ p.strings.toList) {g : GlobalVar} (hg : g ∈ p.globals.toList) : g.symbol ≠ d.symbol := by
  intro e
  have hl := str_declLinkage h hd
  unfold C.declLinkage at hl
  cases hf : p.globals.toList.find? (·.symbol == d.symbol) with
  | some _ => rw [hf] at hl; cases hl
  | none => exact absurd (by simp [e]) (List.find?_eq_none.1 hf g hg)

theorem str_ne_fun {p : Program} (h : Frontend.Slice.stringsOk p = true) {d : StringData}
    (hd : d ∈ p.strings.toList) {f : FunctionDecl} (hf : f ∈ p.functions.toList) : f.symbol ≠ d.symbol := by
  intro e
  have hl := str_declLinkage h hd
  unfold C.declLinkage at hl
  cases hg : p.globals.toList.find? (·.symbol == d.symbol) with
  | some _ => rw [hg] at hl; cases hl
  | none =>
    rw [hg] at hl
    simp only [Option.map_eq_none_iff, List.find?_eq_none] at hl
    exact hl f hf (by simp [e])

/-- Two literals of a unit with one symbol are one (`strOk`). -/
theorem str_unique {p : Program} (h : Frontend.Slice.stringsOk p = true) {d d' : StringData}
    (hd : d ∈ p.strings.toList) (hd' : d' ∈ p.strings.toList) (e : d.symbol = d'.symbol) : d = d' := by
  obtain ⟨i, hi⟩ := List.getElem?_of_mem hd
  obtain ⟨j, hj⟩ := List.getElem?_of_mem hd'
  have key : ∀ {i j : Nat} {d d' : StringData}, p.strings.toList[i]? = some d → p.strings.toList[j]? = some d' →
      d.symbol = d'.symbol → i < j → False := by
    intro i j d d' hi hj e hij
    have hk := Frontend.Slice.strOk_of_stringsOk h hj
    simp only [Frontend.Slice.strOk, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false, beq_iff_eq] at hk
    have hjl := (List.getElem?_eq_some_iff.1 hj).1
    have := Array.length_toList (xs := p.strings)
    have hm : d ∈ p.strings.toList.take j := by
      rw [List.mem_iff_getElem]
      refine ⟨i, by simp; omega, ?_⟩
      simp only [List.getElem_take]; exact (List.getElem?_eq_some_iff.1 hi).2
    exact hk.1.1.1.2 _ hm e
  rcases Nat.lt_trichotomy i j with hij | rfl | hij
  · exact (key hi hj e hij).elim
  · rw [hi] at hj; cases hj; rfl
  · exact (key hj hi e.symm hij).elim

/-! ### Removing duplicates -/

theorem mem_foldl_dedup {α : Type} [DecidableEq α] : ∀ (l acc : List α) {x : α},
    x ∈ l.foldl (fun acc a => if a ∈ acc then acc else acc ++ [a]) acc → x ∈ acc ∨ x ∈ l
  | [], _, _, h => .inl h
  | a :: l, acc, x, h => by
    simp only [List.foldl_cons] at h
    rcases mem_foldl_dedup l _ h with h | h
    · split at h
      · exact .inl h
      · rcases List.mem_append.1 h with h | h
        · exact .inl h
        · exact .inr (List.mem_cons.2 (.inl (List.mem_singleton.1 h)))
    · exact .inr (List.mem_cons_of_mem _ h)

theorem foldl_dedup_fresh {α : Type} [DecidableEq α] : ∀ (B acc : List α), B.Nodup → (∀ b ∈ B, b ∉ acc) →
    B.foldl (fun acc a => if a ∈ acc then acc else acc ++ [a]) acc = acc ++ B
  | [], acc, _, _ => by simp
  | b :: B, acc, hn, hf => by
    simp only [List.foldl_cons, if_neg (hf b List.mem_cons_self)]
    rw [foldl_dedup_fresh B (acc ++ [b]) (List.nodup_cons.1 hn).2 ?_]
    · simp
    · intro x hx hm
      rcases List.mem_append.1 hm with hm | hm
      · exact hf x (List.mem_cons_of_mem _ hx) hm
      · rw [List.mem_singleton] at hm; subst hm; exact (List.nodup_cons.1 hn).1 hx

/-- Removing the duplicates of `A ++ B`, for `B` without any and none of
`A`'s. -/
theorem dedup_append_fresh {α : Type} [DecidableEq α] {A B : List α} (hB : B.Nodup) (hd : ∀ b ∈ B, b ∉ A) :
    C.dedup (A ++ B) = C.dedup A ++ B := by
  unfold C.dedup
  rw [List.foldl_append]
  apply foldl_dedup_fresh B _ hB
  intro b hb hm
  rcases mem_foldl_dedup A [] hm with h | h
  · cases h
  · exact hd b hb h

/-! ### The literals' symbols -/

/-- The literals' symbols of a unit, each of its unit `n`. -/
def strSyms (n : Nat) (P : Program) : List C.Sym := P.strings.toList.map fun d => ⟨some n, d.symbol⟩

theorem strSyms_nodup {n : Nat} {P : Program} (h : Frontend.Slice.stringsOk P = true) : (strSyms n P).Nodup := by
  unfold strSyms
  rw [List.nodup_iff_pairwise_ne, List.pairwise_map, List.pairwise_iff_getElem]
  intro i j hi hj hij e
  have hk := strOk_of h (List.getElem?_eq_getElem hj)
  simp only [Frontend.Slice.strOk, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false,
    beq_iff_eq] at hk
  injection e with _ e
  have hm : P.strings.toList[i] ∈ P.strings.toList.take j := by
    have := Array.length_toList (xs := P.strings)
    rw [List.mem_iff_getElem]; exact ⟨i, by simp; omega, by simp⟩
  exact hk.1.1.1.2 _ hm e

/-- The literals' symbols of a unit are distinct. -/
theorem strNames_nodup {P : Program} (h : Frontend.Slice.stringsOk P = true) :
    (P.strings.toList.map (·.symbol)).Nodup := by
  have := strSyms_nodup (n := 0) h
  unfold strSyms at this
  rw [List.nodup_iff_pairwise_ne, List.pairwise_map] at this ⊢
  exact this.imp fun hne e => hne (by rw [e])

/-- A symbol of unit `u'` qualified by a unit is of `u'`, and names a
global or function of it. -/
theorem unitSyms_some {u' : Nat} {P : Program} {k : List String} {x : C.Sym} {w : Nat} (hx : x ∈ C.unitSyms u' P k)
    (hw : x.unit = some w) :
    w = u' ∧ (C.declLinkage P x.name).isSome := by
  unfold C.unitSyms at hx
  rcases List.mem_append.1 hx with hx | hx
  · obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hx
    have hg := (List.mem_filter.1 hg).1
    unfold C.symOf at hw ⊢
    split at hw
    · cases hw
    · rename_i hne
      cases hw
      refine ⟨rfl, ?_⟩
      simp only [hne, ↓reduceIte]
      unfold C.declLinkage
      cases hf : P.globals.toList.find? (·.symbol == g.symbol) with
      | none => rw [List.find?_eq_none] at hf; exact absurd (beq_self_eq_true _) (hf g hg)
      | some _ => simp
  · obtain ⟨f, hg, rfl⟩ := List.mem_map.1 hx
    have hg := (List.mem_filter.1 hg).1
    unfold C.symOf at hw ⊢
    split at hw
    · cases hw
    · rename_i hne
      cases hw
      refine ⟨rfl, ?_⟩
      simp only [hne, ↓reduceIte]
      unfold C.declLinkage
      cases hf : P.globals.toList.find? (·.symbol == f.symbol) with
      | none =>
        cases hf' : P.functions.toList.find? (·.symbol == f.symbol) with
        | none => rw [List.find?_eq_none] at hf'; exact absurd (beq_self_eq_true _) (hf' f hg)
        | some _ => simp
      | some _ => simp

/-- A literal's symbol is no symbol of the units (`strOk`: no declaration
of its unit takes its name). -/
theorem strSyms_fresh {ps : List Program} {R : Nat → List String} {n : Nat} {P : Program} (hP : ps[n]? = some P)
    (h : Frontend.Slice.stringsOk P = true) {x : C.Sym} (hx : x ∈ strSyms n P) :
    x ∉ ps.zipIdx.flatMap fun (P, u) => C.unitSyms u P (R u) := by
  intro hm
  obtain ⟨⟨P', u'⟩, hu, hm⟩ := List.mem_flatMap.1 hm
  obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hx
  obtain ⟨rfl, hl⟩ := unitSyms_some hm rfl
  have hP' := List.mk_mem_zipIdx_iff_getElem?.1 hu
  rw [hP] at hP'; cases hP'
  obtain ⟨i, hi⟩ := List.getElem?_of_mem hd
  have hk := strOk_of h hi
  simp only [Frontend.Slice.strOk, Bool.and_eq_true, Option.isNone_iff_eq_none] at hk
  simp [hk.1.1.1.1] at hl

theorem strSyms_unit {n : Nat} {P : Program} {x : C.Sym} (hx : x ∈ strSyms n P) : x.unit = some n := by
  obtain ⟨_, _, rfl⟩ := List.mem_map.1 hx; rfl

/-- The literals' symbols of units from `n` on, each of its unit. -/
theorem strs_nodup : ∀ {ps : List Program} (n : Nat), (∀ p ∈ ps, Frontend.Slice.stringsOk p = true) →
    ((ps.zipIdx n).flatMap fun (P, u) => strSyms u P).Nodup ∧
      ∀ x ∈ (ps.zipIdx n).flatMap (fun (P, u) => strSyms u P), ∃ k, x.unit = some k ∧ n ≤ k
  | [], _, _ => ⟨List.nodup_nil, fun _ h => by cases h⟩
  | P :: ps, n, h => by
    obtain ⟨ih1, ih2⟩ := strs_nodup (ps := ps) (n + 1) fun p hp => h p (List.mem_cons_of_mem _ hp)
    simp only [List.zipIdx_cons, List.flatMap_cons]
    refine ⟨List.nodup_append.2 ⟨strSyms_nodup (h P List.mem_cons_self), ih1, ?_⟩, ?_⟩
    · intro a ha b hb e; subst e
      obtain ⟨k, hk, hle⟩ := ih2 a hb
      rw [strSyms_unit ha] at hk; cases hk; omega
    · intro x hx
      rcases List.mem_append.1 hx with hx | hx
      · exact ⟨n, strSyms_unit hx, Nat.le_refl _⟩
      · obtain ⟨k, hk, hle⟩ := ih2 x hx; exact ⟨k, hk, by omega⟩

theorem flatMap_zipIdx_strs {F : Progress.Flags} :
    ∀ {ps : List Program} {us : List Lc.Unit}, Pw (fun p U => ∃ k, lowerKAt F k p bf = .ok U) ps us →
      ∀ n, (us.zipIdx n).flatMap (fun (U, u) => U.strs.map fun s => (⟨some u, s⟩ : C.Sym)) =
        (ps.zipIdx n).flatMap (fun (P, u) => strSyms u P)
  | [], [], .nil, _ => rfl
  | p :: ps, U :: us, .cons ⟨_, h⟩ hs, n => by
    simp only [List.zipIdx_cons, List.flatMap_cons]
    rw [flatMap_zipIdx_strs hs (n + 1), lowerAt_strs h, strSyms, List.map_map]; rfl

theorem strs_eq_strSyms (T : Target) (pf : Nat → C.Profile) (ps : List Program) {R : Nat → List String} :
    ({ target := T, units := ps, profile := pf, retained := R } : C.Linked).strs.map (fun x => (⟨some x.1, x.2.symbol⟩ : C.Sym)) =
      ps.zipIdx.flatMap fun (P, u) => strSyms u P := by
  simp [C.Linked.strs, strSyms, List.map_flatMap, List.map_map, Function.comp_def]

theorem lowerAt_all_strings {F : Progress.Flags} {R : Nat → List String} {ps : List Program} {us : List Lc.Unit}
    (h : LowersAt F R ps us bf) : ∀ p ∈ ps, Frontend.Slice.stringsOk p = true := by
  have hpw := h.pw
  clear h
  induction hpw with
  | nil => intro p hp; cases hp
  | cons hab _ ih =>
    intro p hp
    rcases List.mem_cons.1 hp with rfl | hp
    · obtain ⟨_, hab⟩ := hab; exact lowerAt_strings hab
    · exact ih p hp

theorem lower_syms_unit {F : Progress.Flags} {k : List String} {p : Program} {U : Lc.Unit} (h : lowerKAt F k p bf = .ok U) :
    U.syms = Lower.unitRefs p k :=
  unit_syms (lowerAt_ok h).2.2

/-! ### The symbols of linked units -/

theorem flatMap_zipIdx_syms {F : Progress.Flags} {R : Nat → List String} :
    ∀ {n : Nat} {ps : List Program} {us : List Lc.Unit}, LowersFrom F R bf n ps us →
      (us.zipIdx n).flatMap (fun (U, u) => U.syms.map (Lc.symOfRef u)) =
        (ps.zipIdx n).flatMap (fun (P, u) => C.unitSyms u P (R u))
  | _, [], [], .nil => rfl
  | n, p :: ps, U :: us, .cons h hs => by
    simp only [List.zipIdx_cons, List.flatMap_cons]
    rw [flatMap_zipIdx_syms hs, lower_syms_unit h, unitRefs_syms n p (R n)]

/-- **The linked lowered units have the C units' static objects, in
order** (`C.Linked.statics`): their symbols, then their literals'. -/
theorem lower_symsAt {T : Target} {pf : Nat → C.Profile} {F : Progress.Flags} {R : Nat → List String} {ps : List Program}
    {us : List Lc.Unit} (h : LowersAt F R ps us bf) :
    Lc.syms us = ({ target := T, units := ps, profile := pf, retained := R } : C.Linked).statics := by
  have hall := lowerAt_all_strings h
  unfold Lc.syms C.Linked.statics C.Linked.syms
  rw [flatMap_zipIdx_syms h, flatMap_zipIdx_strs h.pw 0,
    strs_eq_strSyms, dedup_append_fresh (strs_nodup 0 hall).1]
  intro x hx
  obtain ⟨⟨P, n⟩, hn, hx⟩ := List.mem_flatMap.1 hx
  have hP := List.mk_mem_zipIdx_iff_getElem?.1 hn
  exact strSyms_fresh hP (hall P (List.mem_of_getElem? hP)) hx

/-- `lower_symsAt` for the units as the compiler lowers them (retaining
nothing). -/
theorem lower_syms {T : Target} {pf : Nat → C.Profile} {fl vo : Bool} {ps : List Program} {us : List Lc.Unit}
    (h : ps.mapM (lowerAt fl · vo) = .ok us) :
    Lc.syms us = ({ target := T, units := ps, profile := pf } : C.Linked).statics :=
  lower_symsAt (lowersFrom_of_mapM (R := fun _ => []) (fun _ => rfl) h)

/-- The static objects' list begins with the symbols. -/
theorem statics_getElem?_syms {L : C.Linked} {b : Nat} {s : C.Sym} (h : L.syms[b]? = some s) :
    L.statics[b]? = some s := by
  unfold C.Linked.statics; rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 h).1]; exact h

/-- A string literal of the linked units is a unit's. -/
theorem strs_mem {L : C.Linked} {x : Nat × StringData} (hx : x ∈ L.strs) :
    ∃ P, L.units[x.1]? = some P ∧ x.2 ∈ P.strings.toList := by
  unfold C.Linked.strs at hx
  obtain ⟨⟨P, u⟩, hm, hx⟩ := List.mem_flatMap.1 hx
  obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hx
  exact ⟨P, List.mk_mem_zipIdx_iff_getElem?.1 hm, hd⟩

/-- A static object past the symbols is a string literal. -/
theorem statics_lit {L : C.Linked} {b : Nat} (hb : L.syms[b]? = none) :
    L.statics[b]? = (L.strs[b - L.syms.length]?).map fun x => (⟨some x.1, x.2.symbol⟩ : C.Sym) := by
  unfold C.Linked.statics
  rw [List.getElem?_append_right (List.getElem?_eq_none_iff.1 hb), List.getElem?_map]

/-! ### Resolution -/

/-- A static object other than a literal has the block of its symbol. -/
theorem statics_block {L : C.Linked} {x : C.Sym}
    (hx : x ∉ L.strs.map fun x => (⟨some x.1, x.2.symbol⟩ : C.Sym)) :
    (if x ∈ L.statics then some (L.statics.idxOf x) else none) =
      (if x ∈ L.syms then some (L.syms.idxOf x) else none) := by
  unfold C.Linked.statics
  by_cases h : x ∈ L.syms
  · simp [h, List.idxOf_append]
  · simp [h, hx]

/-- A symbol a unit declares is no literal's (`strOk`). -/
theorem symOf_not_strs {T : Target} {pf : Nat → C.Profile} {R : Nat → List String} {ps : List Program}
    (hall : ∀ p ∈ ps, Frontend.Slice.stringsOk p = true) {u : Nat} {P : Program} (hP : ps[u]? = some P)
    {s : String} {l : Linkage} (hl : C.declLinkage P s = some l) :
    C.symOf u s l ∉ ({ target := T, units := ps, profile := pf, retained := R } : C.Linked).strs.map fun x => (⟨some x.1, x.2.symbol⟩ : C.Sym) := by
  rw [strs_eq_strSyms]
  intro hm
  obtain ⟨⟨P', n⟩, hn, hm⟩ := List.mem_flatMap.1 hm
  obtain ⟨d, hd, e⟩ := List.mem_map.1 hm
  have hP' := List.mk_mem_zipIdx_iff_getElem?.1 hn
  unfold C.symOf at e
  split at e
  · cases e
  · obtain ⟨rfl, rfl⟩ : n = u ∧ d.symbol = s := by simpa using e
    rw [hP] at hP'; cases hP'
    obtain ⟨i, hi⟩ := List.getElem?_of_mem hd
    have hk := strOk_of (hall P (List.mem_of_getElem? hP)) hi
    simp only [Frontend.Slice.strOk, Bool.and_eq_true, Option.isNone_iff_eq_none] at hk
    rw [hk.1.1.1.1] at hl; cases hl

/-- A reference the lowering makes to the global `s` of unit `u`, declared
there with linkage `l`, resolves to the block the C semantics gives `s`
(`C.Linked.resolve`). -/
theorem resolve_refOfAt {T : Target} {pf : Nat → C.Profile} {R : Nat → List String} {F : Progress.Flags} {ps : List Program} {us : List Lc.Unit}
    (h : LowersAt F R ps us bf)
    {u : Nat} {P : Program} (hP : ps[u]? = some P) {s : String} {l : Linkage} (hl : C.declLinkage P s = some l) :
    Lc.resolve us u (Lower.refOf s l) = ({ target := T, units := ps, profile := pf, retained := R } : C.Linked).resolve u s := by
  unfold Lc.resolve C.Linked.resolve C.Linked.blockOf
  simp only [hP, hl, symOfRef_refOf, lower_symsAt (T := T) (pf := pf) h]
  exact statics_block (symOf_not_strs (lowerAt_all_strings h) hP hl)

/-- A string literal of unit `u`, whose symbol it does not declare,
resolves to the literal's block (`C.Linked.strBlock`). -/
theorem resolve_strAt {T : Target} {pf : Nat → C.Profile} {R : Nat → List String} {F : Progress.Flags} {ps : List Program} {us : List Lc.Unit}
    (h : LowersAt F R ps us bf)
    {u : Nat} {P : Program} (hP : ps[u]? = some P) {s : String} (hs : P.strings.any (·.symbol == s) = true) :
    Lc.resolve us u ⟨s, true⟩ = ({ target := T, units := ps, profile := pf, retained := R } : C.Linked).strBlock u s := by
  have hall := lowerAt_all_strings h
  obtain ⟨d, hd, hds⟩ := List.any_eq_true.1 (Array.any_toList ▸ hs)
  rw [beq_iff_eq] at hds; subst hds
  have hB : (⟨some u, d.symbol⟩ : C.Sym) ∈ ({ target := T, units := ps, profile := pf, retained := R } : C.Linked).strs.map fun x => (⟨some x.1, x.2.symbol⟩ : C.Sym) := by
    rw [strs_eq_strSyms]
    exact List.mem_flatMap.2 ⟨(P, u), List.mk_mem_zipIdx_iff_getElem?.2 hP, List.mem_map.2 ⟨d, hd, rfl⟩⟩
  have hA : (⟨some u, d.symbol⟩ : C.Sym) ∉ ({ target := T, units := ps, profile := pf, retained := R } : C.Linked).syms := by
    intro hm
    rcases mem_foldl_dedup _ [] hm with hm | hm
    · cases hm
    · exact strSyms_fresh hP (hall P (List.mem_of_getElem? hP)) (List.mem_map.2 ⟨d, hd, rfl⟩) hm
  unfold Lc.resolve C.Linked.strBlock
  simp only [Lc.symOfRef, ite_true, lower_symsAt (T := T) (pf := pf) h]
  unfold C.Linked.statics
  rw [if_pos (List.mem_append_right _ hB), List.idxOf_append, if_neg hA]
  obtain ⟨⟨u', d'⟩, hm, e⟩ := List.mem_map.1 hB
  have hex : ∃ x, x ∈ ({ target := T, units := ps, profile := pf, retained := R } : C.Linked).strs ∧ (x.1 == u && x.2.symbol == d.symbol) = true :=
    ⟨(u', d'), hm, by simp only [C.Sym.mk.injEq, Option.some.injEq] at e; simp [e.1, e.2]⟩
  rw [List.findIdx?_eq_some_of_exists hex, Option.map_some, List.idxOf, List.findIdx_map, Nat.add_comm]
  congr 1
  refine congrArg (fun q => _ + List.findIdx q _) ?_
  funext x
  simp only [Function.comp_def]
  cases hx : x.1 == u <;> cases hy : x.2.symbol == d.symbol <;> simp_all

theorem resolve_refOf {T : Target} {pf : Nat → C.Profile} {ps : List Program} {us : List Lc.Unit} (h : ps.mapM lower = .ok us)
    {u : Nat} {P : Program} (hP : ps[u]? = some P) {s : String} {l : Linkage} (hl : C.declLinkage P s = some l) :
    Lc.resolve us u (Lower.refOf s l) = ({ target := T, units := ps, profile := pf } : C.Linked).resolve u s :=
  resolve_refOfAt (F := ⟨true, true, false, false, false⟩) (lowersFrom_of_mapM (R := fun _ => []) (fun _ => rfl) h) hP hl

/-! ### Functions -/

/-- The functions of a lowered unit: the lowerings of the definitions,
in order. -/
inductive FuncsOfAt (T : Target) (P : Program) (fl : Bool) : List FunctionDecl → List Lc.Func → Prop
  | nil : FuncsOfAt T P fl [] []
  | body {f b fn l fs} : f.body = some b → Lower.func T P.view f b fl = .ok fn → FuncsOfAt T P fl l fs →
      FuncsOfAt T P fl (f :: l) (fn :: fs)
  | decl {f l fs} : f.body = none → FuncsOfAt T P fl l fs → FuncsOfAt T P fl (f :: l) fs

/-- `FuncsOfAt` without the floats slice. -/
abbrev FuncsOf (T : Target) (P : Program) := FuncsOfAt T P false

/-- `l.filterMapM g = .ok r`, pointwise. -/
inductive FMRel {α β ε : Type} (g : α → Except ε (Option β)) : List α → List β → Prop
  | nil : FMRel g [] []
  | some {a b l r} : g a = .ok (some b) → FMRel g l r → FMRel g (a :: l) (b :: r)
  | none {a l r} : g a = .ok none → FMRel g l r → FMRel g (a :: l) r

theorem fmRel_of_filterMapM {α β ε : Type} {g : α → Except ε (Option β)} :
    ∀ {l : List α} {r : List β}, l.filterMapM g = .ok r → FMRel g l r
  | [], r, h => by
    simp only [List.filterMapM_nil, pure, Except.pure, Except.ok.injEq] at h; subst h; exact .nil
  | a :: l, r, h => by
    rw [List.filterMapM_cons] at h
    cases ha : g a with
    | error e => rw [ha] at h; cases h
    | ok o =>
      rw [ha] at h
      cases hl : l.filterMapM g with
      | error e =>
        cases o <;> (simp only [bind, Except.bind] at h; rw [hl] at h; cases h)
      | ok r' =>
        cases o with
        | none =>
          simp only [bind, Except.bind] at h; rw [hl] at h
          cases h
          exact .none ha (fmRel_of_filterMapM hl)
        | some b =>
          simp only [bind, Except.bind] at h; rw [hl] at h
          cases h
          exact .some ha (fmRel_of_filterMapM hl)

theorem funcsOf_of_filterMapM {T : Target} {P : Program} {fl : Bool} {l : List FunctionDecl} {fs : List Lc.Func}
    (h : l.filterMapM (fun f => match f.body with
        | some b => some <$> Lower.func T P.view f b fl
        | none => pure none) = .ok fs) : FuncsOfAt T P fl l fs := by
  have key : ∀ {l fs}, FMRel (fun f : FunctionDecl => match f.body with
        | some b => some <$> Lower.func T P.view f b fl
        | none => (pure none : Except CompileError (Option Lc.Func))) l fs → FuncsOfAt T P fl l fs := by
    intro l fs hr
    induction hr with
    | nil => exact .nil
    | @some f fn l fs hg _ ih =>
      cases hb : f.body with
      | none => simp only [hb, pure, Except.pure] at hg; cases hg
      | some b =>
        simp only [hb] at hg
        cases hf : Lower.func T P.view f b fl with
        | error e => rw [hf] at hg; cases hg
        | ok fn' =>
          rw [hf] at hg
          simp only [Functor.map, Except.map, Except.ok.injEq, Option.some.injEq] at hg
          subst hg
          exact .body hb hf ih
    | @none f l fs hg _ ih =>
      cases hb : f.body with
      | none => exact .decl hb ih
      | some b =>
        simp only [hb] at hg
        cases hf : Lower.func T P.view f b fl with
        | error e => rw [hf] at hg; cases hg
        | ok fn' => rw [hf] at hg; simp [Functor.map, Except.map] at hg
  exact key (fmRel_of_filterMapM h)

theorem bind_ok {ε α β : Type} {x : Except ε α} {g : α → Except ε β} {r : β} (h : (x >>= g) = .ok r) :
    ∃ a, x = .ok a ∧ g a = .ok r := by
  cases hx : x with
  | error e => rw [hx] at h; cases h
  | ok a => rw [hx] at h; exact ⟨a, rfl, h⟩

/-- A definition whose result is not returned in memory is lowered by
`Lower.funcScalar`. -/
theorem func_eq_scalar {T : Target} {P : Lower.UnitView} {f : FunctionDecl} {b : FunctionBody} {fl : Bool}
    (hm : C.retInMem T P.composites P.enums f.type.ret.ty = false) :
    Lower.func T P f b fl = Lower.funcScalar T P f b fl := by
  simp [Lower.func, hm]

/-- A definition whose result is returned in memory is lowered by
`Lower.funcMem`. -/
theorem func_eq_mem {T : Target} {P : Lower.UnitView} {f : FunctionDecl} {b : FunctionBody} {fl : Bool}
    (hm : C.retInMem T P.composites P.enums f.type.ret.ty = true) :
    Lower.func T P f b fl = Lower.funcMem T P f b fl := by
  simp [Lower.func, hm]

theorem func_name {T : Target} {P : Program} {fl : Bool} {f : FunctionDecl} {b : FunctionBody} {fn : Lc.Func}
    (h : Lower.func T P.view f b fl = .ok fn) : fn.name = Lower.refOf f.symbol f.linkage := by
  cases hm : C.retInMem T P.composites P.enums f.type.ret.ty
  · rw [func_eq_scalar hm] at h; unfold Lower.funcScalar at h
    obtain ⟨_, -, h⟩ := bind_ok h
    obtain ⟨_, -, h⟩ := bind_ok h
    obtain ⟨_, -, h⟩ := bind_ok h
    obtain ⟨_, -, h⟩ := bind_ok h
    obtain ⟨_, -, h⟩ := bind_ok h
    cases h; rfl
  · rw [func_eq_mem hm] at h; unfold Lower.funcMem at h
    obtain ⟨_, -, h⟩ := bind_ok h
    obtain ⟨_, -, h⟩ := bind_ok h
    obtain ⟨_, -, h⟩ := bind_ok h
    split at h
    · cases h
    obtain ⟨_, -, h⟩ := bind_ok h
    cases h; rfl

/-- The functions of a lowered unit. -/
theorem unit_funcs {T : Target} {P : Program} {fl : Bool} {k : List String} {U : Lc.Unit} (h : Lower.unit T P fl k = .ok U) :
    FuncsOfAt T P fl P.functions.toList U.funcs := by
  unfold Lower.unit at h
  obtain ⟨_, -, h⟩ := bind_ok h
  obtain ⟨_, hf, h⟩ := bind_ok h
  cases h
  exact funcsOf_of_filterMapM hf

theorem find?_pos {α : Type} {p : α → Bool} {a : α} {l : List α} (h : p a = true) :
    (a :: l).find? p = some a := by simp [h]

theorem find?_neg {α : Type} {p : α → Bool} {a : α} {l : List α} (h : ¬ p a = true) :
    (a :: l).find? p = l.find? p := by simp [h]

theorem find_funcsOf {T : Target} {P : Program} {fl : Bool} {sym : String} {f : FunctionDecl} {b : FunctionBody} :
    ∀ {l : List FunctionDecl} {fs : List Lc.Func}, FuncsOfAt T P fl l fs → l.find? (·.symbol == sym) = some f →
      f.body = some b → ∃ fn, fs.find? (·.name.name == sym) = some fn ∧ Lower.func T P.view f b fl = .ok fn
  | _, _, .nil, h, _ => by cases h
  | g :: l, fn :: fs, .body (b := bg) hb hf hr, h, hfb => by
    have hn := func_name hf
    by_cases hg : (g.symbol == sym) = true
    · rw [find?_pos (p := fun x : FunctionDecl => x.symbol == sym) hg] at h
      cases h
      rw [hb] at hfb; cases hfb
      refine ⟨fn, ?_, hf⟩
      rw [find?_pos (p := fun x : Lc.Func => x.name.name == sym) (by rw [hn]; exact hg)]
    · rw [find?_neg (p := fun x : FunctionDecl => x.symbol == sym) hg] at h
      obtain ⟨fn', h1, h2⟩ := find_funcsOf hr h hfb
      refine ⟨fn', ?_, h2⟩
      rw [find?_neg (p := fun x : Lc.Func => x.name.name == sym) (by rw [hn]; exact hg), h1]
  | g :: l, fs, .decl hb hr, h, hfb => by
    by_cases hg : (g.symbol == sym) = true
    · rw [find?_pos (p := fun x : FunctionDecl => x.symbol == sym) hg] at h
      cases h; rw [hb] at hfb; cases hfb
    · rw [find?_neg (p := fun x : FunctionDecl => x.symbol == sym) hg] at h
      exact find_funcsOf hr h hfb

theorem find_funcsOf' {T : Target} {P : Program} {fl : Bool} {sym : String} {fn : Lc.Func} :
    ∀ {l : List FunctionDecl} {fs : List Lc.Func}, FuncsOfAt T P fl l fs → (l.map (·.symbol)).Nodup →
      fs.find? (·.name.name == sym) = some fn →
      ∃ f b, l.find? (·.symbol == sym) = some f ∧ f.body = some b ∧ Lower.func T P.view f b fl = .ok fn
  | _, _, .nil, _, h => by cases h
  | g :: l, fn' :: fs, .body (b := bg) hb hf hr, hnd, h => by
    have hn := func_name hf
    by_cases hg : (g.symbol == sym) = true
    · rw [find?_pos (p := fun x : Lc.Func => x.name.name == sym) (by rw [hn]; exact hg)] at h
      cases h
      exact ⟨g, bg, find?_pos (p := fun x : FunctionDecl => x.symbol == sym) hg, hb, hf⟩
    · rw [find?_neg (p := fun x : Lc.Func => x.name.name == sym) (by rw [hn]; exact hg)] at h
      obtain ⟨f, b, h1, h2, h3⟩ := find_funcsOf' hr (List.nodup_cons.mp hnd).2 h
      exact ⟨f, b, by rw [find?_neg (p := fun x : FunctionDecl => x.symbol == sym) hg, h1], h2, h3⟩
  | g :: l, fs, .decl hb hr, hnd, h => by
    obtain ⟨f, b, h1, h2, h3⟩ := find_funcsOf' hr (List.nodup_cons.mp hnd).2 h
    by_cases hg : (g.symbol == sym) = true
    · exfalso
      have hm := List.mem_of_find?_eq_some h1
      have hs := List.find?_some h1
      simp only [beq_iff_eq] at hg hs
      have : g.symbol ∈ l.map (·.symbol) := by rw [hg, ← hs]; exact List.mem_map_of_mem hm
      exact (List.nodup_cons.mp hnd).1 this
    · exact ⟨f, b, by rw [find?_neg (p := fun x : FunctionDecl => x.symbol == sym) hg, h1], h2, h3⟩

theorem pw_getElem? {α β : Type} {R : α → β → Prop} :
    ∀ {l : List α} {r : List β}, Pw R l r → ∀ i : Nat, (l[i]? = none ∧ r[i]? = none) ∨
      ∃ a b, l[i]? = some a ∧ r[i]? = some b ∧ R a b
  | [], [], .nil, _ => .inl ⟨rfl, rfl⟩
  | _ :: _, _ :: _, .cons h _, 0 => .inr ⟨_, _, rfl, rfl, h⟩
  | _ :: _, _ :: _, .cons _ hs, i + 1 => by simpa using pw_getElem? hs i

/-- The profiles of the units `ps` (`C.Linked.profile`): each unit's
edition, which selects the library contracts the C semantics checks its
calls and their responses against. The lowering's proofs hold at every
assignment of profiles (`Lc` checks no library contract), so they take
it as an instance argument beside `ps` rather than pass it explicitly;
the composition supplies the units' own (`Lower.profilesOfUnits`). -/
class Profiles (ps : List Program) where
  profile : Nat → C.Profile
  /-- The declarations each unit retains (`C.Linked.retained`): none for
  the units as elaborated; the commons' rewrites of the linked source
  retain the common definitions they make declarations
  (docs/design/COMMONS.md, section 3), which the lowering then keeps
  (`lowerKAt`, `LowersAt`). -/
  retained : Nat → List String := fun _ => []

/-- The linked C units of the sources (`C.openLTS`'s argument), each at
its profile and retaining its retained list (`Profiles`). -/
abbrev srcL (ps : List Program) [Profiles ps] : C.Linked :=
  { target := Target.x86_64_linux, units := ps, profile := Profiles.profile ps, retained := Profiles.retained ps }

/-- The linked sources of units that retain nothing (`Profiles.retained`)
are the link without retention. -/
theorem srcL_of_nil {ps : List Program} [Profiles ps] (hr : Profiles.retained ps = fun _ => []) :
    srcL ps = { target := Target.x86_64_linux, units := ps, profile := Profiles.profile ps } := by
  unfold srcL; rw [hr]

/-- **The function a unit's symbol looks up in the lowered units**
(`Lc.funcIn`) **is the lowering of the definition it looks up in the C
units** (`C.Linked.funDefIn`). Which block a symbol names is for the
resolution facts (`resolve_refOfAt`). -/
theorem funcIn_of_funDefInAt {F : Progress.Flags} {ps : List Program} [Profiles ps] {R : Nat → List String} {us : List Lc.Unit} (h : LowersAt F R ps us bf) {u : Nat}
    {sym : String} {d : FunctionDecl} {body : FunctionBody} (hd : (srcL ps).funDefIn u sym = some (d, body)) :
    ∃ P fn, ps[u]? = some P ∧ Lc.funcIn us u sym = some fn ∧ Lower.func Target.x86_64_linux P.view d body F.fl = .ok fn := by
  unfold C.Linked.funDefIn at hd
  rcases h.getElem? u with ⟨h1, -⟩ | ⟨P, U, h1, h2, hl⟩
  · rw [h1] at hd; cases hd
  · rw [h1] at hd
    simp only at hd
    split at hd
    · rename_i f hf
      cases hb : f.body with
      | none => rw [hb] at hd; cases hd
      | some b =>
        rw [hb] at hd; cases hd
        obtain ⟨fn, h3, h4⟩ := find_funcsOf (unit_funcs (lowerAt_ok hl).2.2) hf hb
        exact ⟨P, fn, h1, by unfold Lc.funcIn; rw [h2]; exact h3, h4⟩
    · cases hd

/-- The converse, for `Typed` units (whose function symbols are
distinct). -/
theorem funDefIn_of_funcInAt {F : Progress.Flags} {ps : List Program} [Profiles ps] {R : Nat → List String} {us : List Lc.Unit} (h : LowersAt F R ps us bf) {u : Nat}
    {sym : String} {fn : Lc.Func} (hf : Lc.funcIn us u sym = some fn) :
    ∃ P d body, ps[u]? = some P ∧ (srcL ps).funDefIn u sym = some (d, body) ∧
      Lower.func Target.x86_64_linux P.view d body F.fl = .ok fn := by
  unfold Lc.funcIn at hf
  rcases h.getElem? u with ⟨-, h2⟩ | ⟨P, U, h1, h2, hl⟩
  · rw [h2] at hf; cases hf
  · rw [h2] at hf
    simp only at hf
    have ht := (lowerAt_ok hl).2.1
    obtain ⟨f, b, h3, h4, h5⟩ := find_funcsOf' (unit_funcs (lowerAt_ok hl).2.2) (Frontend.Typed.checkAt_funcsNodup ht) hf
    refine ⟨P, f, b, h1, ?_, h5⟩
    unfold C.Linked.funDefIn
    simp only [h1, h3, h4, Option.map_some]

/-! ### The declarations of the lowered units -/

/-- The declarations of a lowered unit are those of `Lower.unit`. -/
theorem unit_decls {T : Target} {P : Program} {U : Lc.Unit} {fl : Bool} {k : List String} (h : Lower.unit T P fl k = .ok U) :
    U.decls = P.functions.toList.filterMap fun f =>
      if f.body.isNone && (C.usedSyms P).contains f.symbol then
        (Lower.sigOf? P.enums T f.type fl).map fun sig =>
          ({ name := Lower.refOf f.symbol f.linkage, sig, variadic := Lower.declVariadic f.type } : Lc.FuncDecl)
      else none := by
  unfold Lower.unit at h
  simp only [bind, Except.bind] at h
  split at h
  · cases h
  · split at h
    · cases h
    · simp only [pure, Except.pure, Except.ok.injEq] at h; subst h; rfl

/-- **Every external declaration of the lowered units is a C declaration
of its symbol, prototyped or with no parameter list, of its signature**
(the premise of `Proof.Common.extSigOK_of_extCallOK`): `Lower.unit`
lowers the used declarations, which `Typed` asks to be prototyped or to
have no parameter list (`T f();`), the latter lowered as variadic
(`Lower.declVariadic`). -/
theorem decls_protoAt {F : Progress.Flags} {ps : List Program} [Profiles ps] {R : Nat → List String} {us : List Lc.Unit} (h : LowersAt F R ps us bf) (sym : String) :
    ∀ ds ∈ us.map (·.decls), ∀ d ∈ ds, d.name = { name := sym, internal := false } →
      ∃ x ∈ (srcL ps).funDecls ⟨none, sym⟩, (x.2.type.prototyped = true ∨ x.2.type.params = []) ∧
        Lower.sigOf? ((srcL ps).enums x.1) Target.x86_64_linux x.2.type F.fl = some d.sig ∧ d.variadic = Lower.declVariadic x.2.type := by
  intro ds hds d hd hn
  obtain ⟨U, hU, rfl⟩ := List.mem_map.1 hds
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hU
  rcases h.getElem? i with ⟨-, h2⟩ | ⟨P, U', h1, h2, hl⟩
  · rw [h2] at hi; cases hi
  · rw [h2] at hi; cases hi
    obtain ⟨-, ht, hu⟩ := lowerAt_ok hl
    rw [unit_decls hu] at hd
    simp only [List.mem_filterMap] at hd
    obtain ⟨f, hf, hfd⟩ := hd
    by_cases hc : (f.body.isNone && (C.usedSyms P).contains f.symbol) = true
    · simp only [hc, ite_true] at hfd
      obtain ⟨sig, hsig, rfl⟩ := Option.map_eq_some_iff.1 hfd
      simp only [Lower.refOf, SymRef.mk.injEq] at hn
      obtain ⟨rfl, hlk⟩ := hn
      have hlk' : f.linkage = .external := by revert hlk; cases f.linkage <;> decide
      simp only [Bool.and_eq_true] at hc
      have hp := Frontend.Typed.checkAt_funcs ht f hf
      have hb : f.body = none := Option.isNone_iff_eq_none.1 hc.1
      rw [hb, hc.2] at hp
      refine ⟨(i, f), ?_, by
        simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true, List.isEmpty_iff] at hp
        rcases hp with (hp | hp) | ⟨hp, -⟩
        · simp at hp
        · exact .inl hp
        · exact .inr hp, by simp only [C.Linked.enums, srcL, h1]; exact hsig, rfl⟩
      simp only [C.Linked.funDecls, C.Linked.unitsOf, List.mem_flatMap, List.mem_map, List.mem_filter]
      refine ⟨(i, P), ⟨(P, i), List.mk_mem_zipIdx_iff_getElem?.2 h1, rfl⟩, f, ⟨hf, ?_⟩, rfl⟩
      simp [C.symOf, hlk']
    · simp only [hc, Bool.false_eq_true, ite_false] at hfd
      simp at hfd

theorem funcIn_of_funDefIn {ps : List Program} [Profiles ps] {us : List Lc.Unit} (h : ps.mapM lower = .ok us) {u : Nat}
    {sym : String} {d : FunctionDecl} {body : FunctionBody} (hd : (srcL ps).funDefIn u sym = some (d, body)) :
    ∃ P fn, ps[u]? = some P ∧ Lc.funcIn us u sym = some fn ∧ Lower.func Target.x86_64_linux P.view d body true = .ok fn :=
  funcIn_of_funDefInAt (F := ⟨true, true, false, false, false⟩) (lowersFrom_of_mapM (R := fun _ => []) (fun _ => rfl) h) hd

theorem funDefIn_of_funcIn {ps : List Program} [Profiles ps] {us : List Lc.Unit} (h : ps.mapM lower = .ok us) {u : Nat}
    {sym : String} {fn : Lc.Func} (hf : Lc.funcIn us u sym = some fn) :
    ∃ P d body, ps[u]? = some P ∧ (srcL ps).funDefIn u sym = some (d, body) ∧
      Lower.func Target.x86_64_linux P.view d body true = .ok fn :=
  funDefIn_of_funcInAt (F := ⟨true, true, false, false, false⟩) (lowersFrom_of_mapM (R := fun _ => []) (fun _ => rfl) h) hf

theorem decls_proto {ps : List Program} [Profiles ps] {us : List Lc.Unit} (h : ps.mapM lower = .ok us) (sym : String) :
    ∀ ds ∈ us.map (·.decls), ∀ d ∈ ds, d.name = { name := sym, internal := false } →
      ∃ x ∈ (srcL ps).funDecls ⟨none, sym⟩, (x.2.type.prototyped = true ∨ x.2.type.params = []) ∧
        Lower.sigOf? ((srcL ps).enums x.1) Target.x86_64_linux x.2.type true = some d.sig ∧ d.variadic = Lower.declVariadic x.2.type :=
  decls_protoAt (F := ⟨true, true, false, false, false⟩) (lowersFrom_of_mapM (R := fun _ => []) (fun _ => rfl) h) sym

end VerifiedCC.Proof.Lower
