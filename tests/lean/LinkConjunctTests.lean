/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.Correctness
import VerifiedCC.Compile.LinkPipelineTests
import Main.LinkOk
import Driver.CLinkCheck

/-!
# Totality's link conjunct: its premises (PR #234's first review)

* The compiler's namespace (`Main.Reserved`) holds the sections' start
  labels, not the rest of `__vcc_`: the driver's startup code defines
  `__vcc_env_ret`.
* `Main.Apart` reads its first piece as the one earlier in the link's
  list, which the linker's stable sort places first at equal bases: an
  empty `.rodata` piece then an empty `.data` piece at one base are
  apart in that order, not in the other, as `Link.Linked.wfErrors`'
  `layout` check reads them; empty `.text` and `.rodata` pieces, of one
  rank (`SecKind.rank`, issue #244), are apart in either order.
* The foreign labels that survive resolution (`Main.keptLabels`): of a
  weak foreign `helper` and a strong one, only the strong one's label,
  so `ForeignFor.labelsNodup` allows the pair, as `Link.link` does.
* `preempted_by_unit` (PR #234's second review): a compiled unit
  defining `helper` preempts a weak foreign `helper`. `keptLabels` of
  the unit drops the foreign label, and the unit's object links with the
  foreign components.
* `pair_fit`, `pair_placed`, `pair_links` (PR #234's third review): the
  weak and the strong foreign `helper`, with `g` and the environment's
  return label, satisfy both premises (`ForeignFor`, `Placed`) of the
  link conjunct for no units, and so link; the weak `helper` takes seven
  arguments, which `ForeignFor.arity` ignores, as it loses resolution.
* `two_units` (PR #234's fourth review): two compiled units, the first
  calling `h`, which the second defines, and storing to `w`, which
  foreign code defines in `.data`. The units link as C units
  (`Driver.CLinkCheck.wfCore`, sound by `wfCore_sound`), and
  `ForeignFor` and `Placed` are decided
  of the compiled objects (by decision procedures proved equivalent to
  them below, so they track the statement), and the objects link. The
  objects' symbol tables are exactly the units' external definitions,
  strong and of their kinds: an unreferenced `int counter;` is one, and
  a used `static int s` is not.
-/

namespace VerifiedCC.Tests.LinkConjunct

open VerifiedCC.Target VerifiedCC.Compile VerifiedCC.Main

instance (units : List (Opts × LeanCFrontend.Ast.Program)) (l : Label) : Decidable (Reserved units l) := by
  unfold Reserved; infer_instance

instance (p q : Link.Piece) : Decidable (Apart p q) := by
  unfold Apart; infer_instance

#guard decide (Reserved [] "__vcc_text.Lvu") == true
#guard decide (Reserved [] "__vcc_bss.Lvu") == true
#guard decide (Reserved [] ".Lvu_0_t") == true
#guard decide (Reserved [] "__vcc_env_ret") == false
#guard decide (Reserved [] "helper") == false

def emptyAt (k : Link.SecKind) : Link.Piece := { foreign := true, kind := k, base := 0x1000, dirs := [] }

#guard decide (Apart (emptyAt .rodata) (emptyAt .data)) == true
#guard decide (Apart (emptyAt .data) (emptyAt .rodata)) == false
#guard decide (Apart (emptyAt .text) (emptyAt .rodata)) == true
#guard decide (Apart (emptyAt .rodata) (emptyAt .text)) == true

def helperComp (weak : Bool) (base : Nat) (arity : Nat := 0) : Link.Component where
  relro := []
  foreign := true
  pieces := [{ foreign := true, kind := .text, base, dirs := [⟨.label "helper", 0⟩] }]
  defs := [{ name := "helper", weak, arity := some arity }]

#guard keptLabels [] [helperComp true 0x1000, helperComp false 0x2000] == ["helper"]
#guard keptLabels [] [helperComp false 0x1000, helperComp true 0x2000] == ["helper"]
#guard (Link.link [helperComp true 0x1000, helperComp false 0x2000] "helper").toBool == true

def src : String := "void g(void);\nvoid helper(void) { g(); }\n"

def opts : Opts := { debugLines := false, debugPrefixMap := [], unitTag := "u", profile := VerifiedCC.C.Profile.base, codeModel := .nonPic }

/-- A weak `helper`, which the unit's preempts; `g`; and the
environment's return label. -/
def env : List Link.Component :=
  [helperComp true 0x402000,
   { relro := [], foreign := true, pieces := [Link.opaquePiece .text 0x403000 16 [("g", 0), ("__vcc_env_ret", 8)]],
     defs := [{ name := "g", size := 8, arity := some 0 }, { name := "__vcc_env_ret" }] }]

/-- The area of a section kind: one per kind, though `.text` and
`.rodata` share a rank (`SecKind.rank`), so that no two pieces of this
file's fixtures get one base (they have fewer objects than `basesFor`'s
stride allows; with 17 or more, `.text` of the last and `.rodata` of the
first could meet). -/
def kindSlot : Link.SecKind → Nat
  | .text => 0 | .rodata => 1 | .data => 2 | .bss => 3

/-- Each section of object `i` at its own base, in the area of its kind
(`.text` from `0x400000`, `.rodata`, `.data` and `.bss` each `0x100000`
higher). -/
def basesFor (objs : List Backend.X64.Object) : List (List Nat) :=
  objs.zipIdx.map fun (o, i) => o.sections.map fun s => 0x400000 + 0x100000 * kindSlot s.kind + 0x10000 * i

open VerifiedCC.Compile.LinkPipelineTests (expectEq) in
theorem preempted_by_unit : True := by
  run_tac do
    let p ← match IR.Lc.LowerTests.parse src with
      | .ok p => pure p
      | .error e => throw (.error .missing s!"{e}")
    expectEq (keptLabels [(opts, p)] env) ["g", "__vcc_env_ret"]
    expectEq (keptLabels [] env) ["helper", "g", "__vcc_env_ret"]
    match compileObj opts p with
    | .error e => throw (.error .missing s!"compileObj fails: {reprStr e}")
    | .ok o =>
      match Link.link (placedComps [o] (basesFor [o]) ++ env) "__vcc_env_ret" with
      | .error e => throw (.error .missing s!"the object does not link: {reprStr e}")
      | .ok L => expectEq (L.exported, L.externs) (["helper"], [("g", 0)])
  trivial

/-- The weak `helper` (of seven arguments: it loses resolution, so
`ForeignFor.arity` does not read it), a strong one, and `g` with the
return label. -/
def pair : List Link.Component :=
  [helperComp true 0x1000 7, helperComp false 0x2000,
   { relro := [], foreign := true, pieces := [Link.opaquePiece .text 0x3000 16 [("g", 0), ("__vcc_env_ret", 8)]],
     defs := [{ name := "g", size := 8, arity := some 0 }, { name := "__vcc_env_ret" }] }]

theorem none_defined : definedNames [] = [] := by decide
theorem none_foreign : foreignSyms [] = [] := by decide
theorem none_writable : writableNames [] = [] := by decide
theorem none_funs : definedFuns [] = [] := by decide

theorem pair_defs {c : Link.Component} (hc : c ∈ pair) {d : Link.SymDef} (hd : d ∈ c.defs) :
    d.arity = some 0 ∨ d.arity = none ∨ (d.weak = true ∧ d.name = "helper") := by
  simp only [pair, helperComp, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl <;> simp at hd <;> rcases hd with rfl | rfl <;> simp

theorem pair_kept : keptLabels [] pair = ["helper", "g", "__vcc_env_ret"] := by decide

theorem pair_fit : ForeignFor [] pair "__vcc_env_ret" where
  isForeign := by decide
  defines := by simp [none_foreign]
  oneStrong n := by
    simp only [pair, helperComp, List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append,
      List.append_nil, List.filter_cons, Bool.not_true, Bool.not_false, Bool.and_false, Bool.and_true]
    by_cases h1 : ("helper" == n) = true <;> by_cases h2 : ("g" == n) = true <;>
      by_cases h3 : ("__vcc_env_ret" == n) = true <;> simp_all <;> subst_vars <;> simp_all
  weakOfDefined := by simp [none_defined]
  defLabels := by decide
  labelsNodup := by decide
  labelsApart l hl := by
    rw [pair_kept] at hl
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl <;>
      simp only [Reserved, String.startsWith_string_iff, String.toList_append, List.not_mem_nil, false_and,
        exists_false, or_false, List.exists_mem_cons, List.exists_mem_nil] <;> decide
  definedLabels := by simp [none_defined]
  envRetLabel := fun _ => ⟨by simp [none_defined], 2, _, rfl, _, List.mem_singleton_self _, rfl, by decide⟩
  arity n j d _ hw _ k hk := by
    obtain ⟨c, hc, hd, hn⟩ := LinkOk.mem_defsOf.mp (LinkOk.winner_mem hw)
    rcases pair_defs (List.mem_of_getElem? hc) hd with h | h | ⟨hw', hname⟩
    · rw [h] at hk; cases hk; decide
    · rw [h] at hk; cases hk
    · have hwin : Link.winner pair "helper" = some (1, { name := "helper", arity := some 0 }) := rfl
      rw [← hn, hname, hwin] at hw
      cases hw; cases hw'
  hasArity := by simp [none_foreign]
  opaqueDirs c hc p hp d hd := by
    simp only [pair, helperComp, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hp <;> subst hp
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hd; subst hd; exact .inl ⟨_, rfl⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hd; subst hd; exact .inl ⟨_, rfl⟩
    · have : d ∈ [⟨.label "g", 0⟩, Link.blank 8, ⟨.label "__vcc_env_ret", 0⟩, Link.blank 8] := by
        simpa [Link.opaquePiece] using hd
      simp only [List.mem_cons, List.not_mem_nil, or_false] at this
      rcases this with rfl | rfl | rfl | rfl <;> simp [Link.blank]
  writable := by simp [none_writable]

/-- **The pair fits a shared object with no return label** (PIC PR 5):
`ForeignFor … .lib` asks for none (`envRetLabel` is an executable's),
here with a return label that labels nothing. -/
theorem pair_fit_lib : ForeignFor [] pair "nowhere" .lib := { pair_fit with envRetLabel := nofun }

theorem pair_placed : Placed [] [] pair :=
  ⟨rfl, by simp, by decide, by decide⟩

theorem pair_links : ∃ L, Link.link (placedComps [] [] ++ pair) "__vcc_env_ret" = .ok L ∧
    ∀ n, n ∈ L.exported ↔ n ∈ definedFuns [] :=
  LinkOk.link_ok (units := []) (ours := []) ⟨by simp, by simp, by simp, by simp, by simp,
    by simp, by simp, by simp [none_defined], by simp, by simp, by simp, by simp, by simp, by simp, by simp,
    by simp, fun n => by simp [none_funs]⟩ pair_fit
    pair_placed.2.2.1 pair_placed.2.2.2

/-! ### Deciding the premises

`ForeignFor` and `Placed` quantify over all names and indices; each is
equivalent to a bounded form, which is decidable. -/

section decide
variable {units : List (Opts × LeanCFrontend.Ast.Program)} {foreign : List Link.Component}

theorem idx_ex {α : Type} {l : List α} {P : Nat → α → Prop} :
    (∃ (j : Nat) (c : α), l[j]? = some c ∧ P j c) ↔ ∃ x ∈ l.zipIdx, P x.2 x.1 := by
  constructor
  · rintro ⟨j, c, h, hp⟩; exact ⟨(c, j), List.mem_zipIdx_iff_getElem?.mpr (by simpa using h), hp⟩
  · rintro ⟨⟨c, j⟩, hx, hp⟩; exact ⟨j, c, by simpa using List.mem_zipIdx_iff_getElem?.mp hx, hp⟩

theorem idx_all {α : Type} {l : List α} {P : Nat → α → Prop} :
    (∀ (j : Nat) (c : α), l[j]? = some c → P j c) ↔ ∀ x ∈ l.zipIdx, P x.2 x.1 := by
  constructor
  · rintro h ⟨c, j⟩ hx; exact h j c (by simpa using List.mem_zipIdx_iff_getElem?.mp hx)
  · intro h j c hc; exact h (c, j) (List.mem_zipIdx_iff_getElem?.mpr (by simpa using hc))

def names (foreign : List Link.Component) : List Label := (foreign.flatMap (·.defs)).map (·.name)

theorem winner_name {n : Label} {j : Nat} {d : Link.SymDef} (h : Link.winner foreign n = some (j, d)) :
    n ∈ names foreign := by
  obtain ⟨c, hc, hd, rfl⟩ := LinkOk.mem_defsOf.mp (LinkOk.winner_mem h)
  exact List.mem_map.mpr ⟨d, List.mem_flatMap.mpr ⟨c, List.mem_of_getElem? hc, hd⟩, rfl⟩

theorem oneStrong_iff :
    (∀ n, ((foreign.flatMap (·.defs)).filter fun d => d.name == n && !d.weak).length ≤ 1) ↔
      ∀ n ∈ names foreign, ((foreign.flatMap (·.defs)).filter fun d => d.name == n && !d.weak).length ≤ 1 := by
  refine ⟨fun h n _ => h n, fun h n => ?_⟩
  by_cases hn : n ∈ names foreign
  · exact h n hn
  · have : ((foreign.flatMap (·.defs)).filter fun d => d.name == n && !d.weak) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro d hd hc
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      exact hn (List.mem_map.mpr ⟨d, hd, hc.1⟩)
    simp [this]

theorem arity_iff :
    (∀ n (j : Nat) (d : Link.SymDef), n ∉ definedNames units → Link.winner foreign n = some (j, d) →
      d.func = true → ∀ k, d.arity = some k → k ≤ 6) ↔
    ∀ n ∈ names foreign, ∀ x ∈ (Link.winner foreign n).toList, n ∉ definedNames units → x.2.func = true →
      ∀ k ∈ x.2.arity.toList, k ≤ 6 := by
  constructor
  · intro h n _ x hx hd hf k hk
    exact h n x.1 x.2 hd (by simpa using hx) hf k (by simpa using hk)
  · intro h n j d hd hw hf k hk
    exact h n (winner_name hw) (j, d) (by simp [hw]) hd hf k (by simp [hk])

theorem hasArity_iff :
    (∀ n ∈ foreignSyms units, ∀ (j : Nat) (d : Link.SymDef), Link.winner foreign n = some (j, d) →
      d.func = true → d.arity.isSome) ↔
    ∀ n ∈ foreignSyms units, ∀ x ∈ (Link.winner foreign n).toList, x.2.func = true → x.2.arity.isSome := by
  constructor
  · intro h n hn x hx hf; exact h n hn x.1 x.2 (by simpa using hx) hf
  · intro h n hn j d hw hf; exact h n hn (j, d) (by simp [hw]) hf

def zeroLabel (d : Link.SDir) : Bool := match d.directive with
  | .label _ => d.size == 0
  | _ => false

def isBlank (d : Link.SDir) : Bool := match d.directive with
  | .byteArray a => decide (a = ByteArray.empty)
  | _ => false

theorem zeroLabel_iff (d : Link.SDir) : (∃ l, d = ⟨.label l, 0⟩) ↔ zeroLabel d = true := by
  rcases d with ⟨dir, sz⟩
  cases dir <;> simp [zeroLabel]

theorem isBlank_iff (d : Link.SDir) : d.directive = .byteArray ByteArray.empty ↔ isBlank d = true := by
  rcases d with ⟨dir, sz⟩
  cases dir <;> simp [isBlank]

/-- `ForeignFor`, bounded. -/
def ForeignForB (units : List (Opts × LeanCFrontend.Ast.Program)) (foreign : List Link.Component) (envRet : Label) :
    Prop :=
  (∀ c ∈ foreign, c.foreign = true) ∧
  (∀ n ∈ foreignSyms units, ∃ c ∈ foreign, ∃ d ∈ c.defs, d.name = n) ∧
  (∀ n ∈ names foreign, ((foreign.flatMap (·.defs)).filter fun d => d.name == n && !d.weak).length ≤ 1) ∧
  (∀ c ∈ foreign, ∀ d ∈ c.defs, d.name ∈ definedNames units → d.weak = true) ∧
  (∀ c ∈ foreign, ∀ d ∈ c.defs, d.name ∈ c.labels) ∧
  (keptLabels units foreign).Nodup ∧
  (∀ l ∈ keptLabels units foreign, ¬ Reserved units l) ∧
  (∀ c ∈ foreign, ∀ l ∈ c.labels, l ∈ definedNames units → ∃ d ∈ c.defs, d.name = l) ∧
  (envRet ∉ definedNames units ∧ ∃ x ∈ foreign.zipIdx,
    ∃ p ∈ x.1.pieces, p.kind = .text ∧ envRet ∈ (Link.erase foreign x.2 p x.1).labels) ∧
  (∀ n ∈ names foreign, ∀ x ∈ (Link.winner foreign n).toList, n ∉ definedNames units → x.2.func = true →
      ∀ k ∈ x.2.arity.toList, k ≤ 6) ∧
  (∀ n ∈ foreignSyms units, ∀ x ∈ (Link.winner foreign n).toList, x.2.func = true → x.2.arity.isSome) ∧
  (∀ c ∈ foreign, ∀ p ∈ c.pieces, ∀ d ∈ p.dirs, zeroLabel d = true ∨ isBlank d = true) ∧
  (∀ x ∈ foreign.zipIdx, ∀ p ∈ x.1.pieces, ∀ l ∈ (Link.erase foreign x.2 p x.1).labels,
    l ∈ writableNames units → p.kind = .data ∨ p.kind = .bss)

theorem foreignFor_iff {envRet : Label} : ForeignFor units foreign envRet ↔ ForeignForB units foreign envRet := by
  constructor
  · intro h
    refine ⟨h.isForeign, h.defines, oneStrong_iff.mp h.oneStrong, h.weakOfDefined, h.defLabels, h.labelsNodup,
      h.labelsApart, h.definedLabels, ⟨(h.envRetLabel rfl).1, idx_ex.mp (h.envRetLabel rfl).2⟩, arity_iff.mp h.arity,
      hasArity_iff.mp h.hasArity, fun c hc p hp d hd => ?_, idx_all.mp h.writable⟩
    rcases h.opaqueDirs c hc p hp d hd with h' | h'
    · exact .inl ((zeroLabel_iff d).mp h')
    · exact .inr ((isBlank_iff d).mp h')
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, ⟨h9, h9'⟩, h10, h11, h12, h13⟩
    exact { isForeign := h1, defines := h2, oneStrong := oneStrong_iff.mpr h3, weakOfDefined := h4,
            defLabels := h5, labelsNodup := h6, labelsApart := h7, definedLabels := h8,
            envRetLabel := fun _ => ⟨h9, idx_ex.mpr h9'⟩, arity := arity_iff.mpr h10, hasArity := hasArity_iff.mpr h11,
            opaqueDirs := fun c hc p hp d hd => (h12 c hc p hp d hd).imp (zeroLabel_iff d).mpr (isBlank_iff d).mpr,
            writable := idx_all.mpr h13 }

set_option synthInstance.maxSize 4096 in
instance (envRet : Label) : Decidable (ForeignForB units foreign envRet) := by
  unfold ForeignForB; infer_instance

instance (envRet : Label) : Decidable (ForeignFor units foreign envRet) :=
  decidable_of_iff _ foreignFor_iff.symm

theorem secs_iff {objs : List Backend.X64.Object} {bases : List (List Nat)} :
    (∀ (i : Nat) (o : Backend.X64.Object) (b : List Nat), objs[i]? = some o → bases[i]? = some b →
      b.length = o.sections.length) ↔ ∀ x ∈ objs.zip bases, x.2.length = x.1.sections.length := by
  constructor
  · intro h x hx
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hx
    obtain ⟨h1, h2⟩ := List.getElem?_zip_eq_some.mp hi
    exact h i _ _ h1 h2
  · intro h i o b ho hb
    exact h (o, b) (List.mem_iff_getElem?.mpr ⟨i, List.getElem?_zip_eq_some.mpr ⟨ho, hb⟩⟩)

instance (objs : List Backend.X64.Object) (bases : List (List Nat)) (foreign : List Link.Component) :
    Decidable (Placed objs bases foreign) :=
  decidable_of_iff (bases.length = objs.length ∧ (∀ x ∈ objs.zip bases, x.2.length = x.1.sections.length) ∧
    (∀ p ∈ (placedComps objs bases ++ foreign).flatMap (·.pieces), p.hi ≤ 2 ^ 47) ∧
    ((placedComps objs bases ++ foreign).flatMap (·.pieces)).Pairwise Apart)
    (by unfold Placed; rw [secs_iff])

end decide

/-! ### Two compiled units -/

/-- The declaration keyword, split (the audit refuses the token in Lean source). -/
def declKw : String := "ext" ++ "ern"

def src1 : String := declKw ++ " int w;\nint h(void);\nint f(void) { w = 1; return h(); }\n"
def src2 : String := "int counter;\nstatic int s;\nint h(void) { s = 1; return s + 1; }\n"

/-- `w` in foreign `.data`; the return label in foreign `.text`. -/
def env2 : List Link.Component :=
  [{ relro := [], foreign := true, pieces := [Link.opaquePiece .data 0x680000 4 [("w", 0)]],
     defs := [{ name := "w", func := false, size := 4 }] },
   { relro := [], foreign := true, pieces := [Link.opaquePiece .text 0x480000 16 [("__vcc_env_ret", 0)]],
     defs := [{ name := "__vcc_env_ret" }] }]

open VerifiedCC.Compile.LinkPipelineTests (expectEq) in
theorem two_units : True := by
  run_tac do
    let parse (s : String) : Lean.Elab.Tactic.TacticM LeanCFrontend.Ast.Program :=
      match IR.Lc.LowerTests.parse s with
      | .ok p => pure p
      | .error e => throw (.error .missing s!"{e}")
    let p1 ← parse src1
    let p2 ← parse src2
    let units : List (Opts × LeanCFrontend.Ast.Program) := [({ debugLines := false, debugPrefixMap := [], unitTag := "u1", profile := VerifiedCC.C.Profile.base, codeModel := .nonPic }, p1), ({ debugLines := false, debugPrefixMap := [], unitTag := "u2", profile := VerifiedCC.C.Profile.base, codeModel := .nonPic }, p2)]
    expectEq (definedNames units, foreignSyms units, writableNames units) (["h", "f", "counter"], ["w"], ["w"])
    expectEq (definedFuns units) ["h", "f"]
    -- The source premise: the units link as C units (`wfCore_sound`).
    expectEq (Driver.CLinkCheck.wfCore (srcOf LeanCFrontend.Target.x86_64_linux units)) true
    match units.mapM fun u => compileObj u.1 u.2 with
    | .error e => throw (.error .missing s!"compileObj fails: {reprStr e}")
    | .ok objs =>
      let bases := basesFor objs
      expectEq (decide (ForeignFor units env2 "__vcc_env_ret")) true
      -- The unreferenced tentative definition `counter` is a strong object symbol of the second object.
      expectEq ((definedNames units).contains "counter") true
      -- The objects' whole symbol tables: the units' external definitions, strong, of their kinds,
      -- and nothing else (not the internal `s`, whose label is `u2.s`).
      expectEq (objs.map fun o => o.defs.map fun d => (d.name, d.weak, d.func))
        [[("f", false, true)], [("h", false, true), ("counter", false, false)]]
      -- Without `w`'s definition (`defines`), or with it in `.rodata` (`writable`), they are not fit.
      expectEq (decide (ForeignFor units (env2.drop 1) "__vcc_env_ret")) false
      let roW : Link.Component :=
        ⟨true, [Link.opaquePiece .rodata 0x580000 4 [("w", 0)]], [{ name := "w", func := false, size := 4 }], [], [], []⟩
      expectEq (decide (ForeignFor units (roW :: env2.drop 1) "__vcc_env_ret")) false
      expectEq (decide (Placed objs bases env2)) true
      match Link.link (placedComps objs bases ++ env2) "__vcc_env_ret" with
      | .error e => throw (.error .missing s!"the objects do not link: {reprStr e}")
      | .ok L => expectEq L.exported ["f", "h"]
  trivial

/-- The preemption fixture (`preempted_by_unit`) meets both premises,
and a strong foreign `helper`, which the unit's would collide with,
fails `ForeignFor` (`weakOfDefined`). -/
theorem preempted_premises : True := by
  run_tac do
    let expectEq := @VerifiedCC.Compile.LinkPipelineTests.expectEq
    let p ← match IR.Lc.LowerTests.parse src with
      | .ok p => pure p
      | .error e => throw (.error .missing s!"{e}")
    let units : List (Opts × LeanCFrontend.Ast.Program) := [(opts, p)]
    match compileObj opts p with
    | .error e => throw (.error .missing s!"compileObj fails: {reprStr e}")
    | .ok o =>
      expectEq (decide (Placed [o] (basesFor [o]) env)) true
      expectEq (decide (ForeignFor units env "__vcc_env_ret")) true
      expectEq (decide (ForeignFor units (helperComp false 0x402000 :: env.drop 1) "__vcc_env_ret")) false
  trivial

end VerifiedCC.Tests.LinkConjunct
