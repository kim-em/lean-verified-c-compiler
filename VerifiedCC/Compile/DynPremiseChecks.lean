/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.Correctness
import VerifiedCC.C.SemTestsLinkAttrs

/-!
# Two of Theorem 2D's source premises, checked (draft evidence)

Boolean checks of two source-side premises of `Main.RefinesDynAt`,
`C.Linked.ImagesOK` and the well-formed admitted resolution (`∃ L',
ResolvesIn … L' ∧ L'.WF`), each with a kernel proof that it implies the
statement's proposition, generic over the units, as
`DynLinkTests.dynLink_sound` is for `DynLinkedFrom`. `DynLinkTests`
evaluates these two checks on its compiled program in `run_tac`; the
kernel cannot evaluate the frontend or the compiler, so what ties the
evaluation to the propositions is these lemmas. The other source-side
premises are not checked here. Where each is tested:

* `DynNamesFresh`: proved of the witness program
  (`DynWitnessTests.w_fresh`), and decided in `run_tac` on the
  `DynLocalTests` fixtures, with the negatives `refused_fresh` and
  `refused_fresh_extSyms`.
* `DynNoInlineOnly`: proved of the witness program
  (`DynWitnessTests.w_noInline`), and decided in `run_tac` in
  `DynLocalTests.refused_inline`, a negative with a control.
* `PreHandoffFree`: proved of the witness program
  (`DynWitnessTests.w_prehandoff`), and decided on the compiled program
  of `DynLinkTests`.
* `OnlyLoaderNames`: proved of the witness program
  (`DynWitnessTests.w_onlyLoader`), with the negative
  `DynWitnessTests.extSyms_loaderName_refused` and the `ldso` exemption
  `DynWitnessTests.ldso_exempt`.

* `imagesOKB` decides `C.Linked.ImagesOK` (`imagesOKB_iff`, both
  directions, so a `false` is a refusal), given a list of image numbers
  that covers every image with a foreign definition. Its clauses that
  quantify over names range over the names the units give an entry
  (`entryNames`): every name a unit defines is one (`mem_entryNames`),
  and each such clause asks something only of a name some unit
  defines.
* `wfB` implies `C.Linked.WF` (`wfB_sound`). Most fields are decided as
  stated. The compatibility fields (`sameObjType`, `sameFunType`, and
  `knrProto`'s parameters) are existential over a relation of the units'
  structure tables (`Linked.CompatBy`); `wfB` checks them with the empty
  relation (`Linked.compatBy_none`), which is sound. For declarations
  naming a structure or union type it may refuse a pair that C17 6.2.7p1
  makes compatible, which 6.2.7p2 then allows. The limit covers
  declarations in separate units, two declarations in one unit, and a
  declaration compared with itself, since the pairwise check includes
  the self-pair: `struct S { int n; }; struct S *p;` can fail
  `sameObjType` with one declaration in one unit, and a lone function
  definition with a `struct S *` parameter can fail `sameFunType`. `wfB` is not complete in general: a `false` is not a proof
  that `WF` fails.
* `resolveOKB` implies `C.Linked.ResolveOK` (`resolveOKB_sound`) given
  two facts about the link environment that no finite check gives:
  that it never both leaves undefined and overrides a name, and a list
  of names covering every name it overrides. `dynEnv` meets both, for
  every pair of images (`dynEnv_env`, `dynEnv_overrides`). Its field
  `goneDecls`, outside `WF`, compares types with the empty relation
  too, with the same limit.
* `dynSrcOK` combines them on the statement's expressions:
  `dynSrcOK_sound` gives `ImagesOK` and the existential of a well-formed
  admitted resolution, the resolution calling no inline copy
  (`Main.extChoice`).
-/

namespace VerifiedCC.Compile.DynPremiseChecks

open VerifiedCC.C LeanCFrontend.Ast
open LeanCFrontend

/-! ## Units by index -/

theorem mem_zipIdx_of {L : List Ast.Program} {u : Nat} {P : Ast.Program} (h : L[u]? = some P) : (P, u) ∈ L.zipIdx :=
  List.mem_zipIdx_iff_getElem?.mpr h

/-- A Boolean over the units with their indices. -/
def uAll (L : List Ast.Program) (p : Ast.Program → Nat → Bool) : Bool := L.zipIdx.all fun x => p x.1 x.2

theorem units_all {L : List Ast.Program} {p : Ast.Program → Nat → Bool}
    (h : uAll L p = true) : ∀ u P, L[u]? = some P → p P u = true :=
  fun _ _ hu => List.all_eq_true.mp h _ (mem_zipIdx_of hu)

theorem units_all_iff {L : List Ast.Program} {p : Ast.Program → Nat → Bool} :
    uAll L p = true ↔ ∀ u P, L[u]? = some P → p P u = true := by
  refine ⟨units_all, fun h => List.all_eq_true.mpr fun x hx => ?_⟩
  exact h x.2 x.1 (List.mem_zipIdx_iff_getElem?.mp hx)

/-! ## The names a unit defines -/

/-- The names unit `P` gives an entry, objects and functions. -/
def entryNames (P : Ast.Program) : List String :=
  P.globals.toList.map (·.symbol) ++ P.functions.toList.map (·.symbol)

/-- **Every name a unit defines is one of its entries' names.** -/
theorem mem_entryNames {P : Ast.Program} {s : String} {w : Bool} (h : defsExt P s w = true) : s ∈ entryNames P := by
  simp only [defsExt, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  simp only [entryNames, List.mem_append, List.mem_map]
  rcases h with ⟨g, hg, ⟨⟨⟨_, rfl⟩, _⟩, _⟩⟩ | ⟨f, hf, ⟨⟨⟨_, rfl⟩, _⟩, _⟩⟩
  · exact .inl ⟨g, hg, rfl⟩
  · exact .inr ⟨f, hf, rfl⟩

theorem mem_entryNames_of_definesExt {P : Ast.Program} {s : String} (h : definesExt P s = true) :
    s ∈ entryNames P := by
  simp only [definesExt, Bool.or_eq_true] at h
  rcases h with h | h <;> exact mem_entryNames h

/-! ## `ImagesOK` -/

section ImagesOK
variable (D : Images) (LE : LinkEnv) (L : Linked) (imgs : List Nat)

/-- `ImagesOK.sorted`. -/
def sortedB : Bool :=
  (List.range L.units.length).all fun v => (List.range (v + 1)).all fun u => decide (D.image u ≤ D.image v)

/-- `ImagesOK.shared`, over the names the first unit gives an entry. -/
def sharedB : Bool :=
  uAll L.units fun P u => uAll L.units fun Q v => (entryNames P).all fun s =>
    !(definesExt P s && definesExt Q s && D.image u != D.image v) ||
      (D.exports (D.image u) s && L.units.all fun R => plainVis R s)

/-- `ImagesOK.crossRef`, over each unit's references. -/
def crossRefB : Bool :=
  uAll L.units fun P u => (unitRefs P).all fun s => uAll L.units fun Q v =>
    !(definesExt Q s && uAll L.units fun R w => !definesExt R s || D.image w != D.image u) ||
      (plainVis P s && D.exports (D.image v) s)

/-- `ImagesOK.loserOne`, over the names the first unit gives an entry. -/
def loserOneB : Bool :=
  uAll L.units fun P u => uAll L.units fun Q v => (entryNames P).all fun s =>
    !(u != v && D.image u == D.image v && L.loses D u s && defsExt P s false && defsExt Q s false)

/-- `ImagesOK.aliasLoser`. -/
def aliasLoserB : Bool :=
  uAll L.units fun P u =>
    P.globals.toList.all (fun g => g.attrs.aliasOf.all fun t => !L.loses D u t) &&
      P.functions.toList.all (fun f => f.attrs.aliasOf.all fun t => !L.loses D u t)

/-- `ImagesOK.envOne`, over the names the first unit gives an entry. -/
def envOneB : Bool :=
  uAll L.units fun P u => uAll L.units fun Q v => (entryNames P).all fun s =>
    !(LE.overrides s && definesExt P s && definesExt Q s) || D.image u == D.image v

/-- `ImagesOK.foreignOne`, over the names the unit gives an entry and the
images `imgs`. -/
def foreignOneB : Bool :=
  uAll L.units fun P u => (entryNames P).all fun s => imgs.all fun i =>
    !(D.foreign i s && definesExt P s) || D.image u == i

/-- **`C.Linked.ImagesOK`, decided**, clause by clause:
`(sorted, shared, crossRef, loserOne, aliasLoser, envOne, foreignOne)`. -/
def imagesOKClauses : List Bool :=
  [sortedB D L, sharedB D L, crossRefB D L, loserOneB D L, aliasLoserB D L, envOneB D LE L, foreignOneB D L imgs]

def imagesOKB : Bool := (imagesOKClauses D LE L imgs).all id

end ImagesOK

section
variable {D : Images} {LE : LinkEnv} {L : Linked} {imgs : List Nat}

theorem sortedB_iff : sortedB D L = true ↔ ∀ u v, u ≤ v → v < L.units.length → D.image u ≤ D.image v := by
  simp only [sortedB, List.all_eq_true, List.mem_range, decide_eq_true_eq]
  exact ⟨fun h u v huv hv => h v hv u (by omega), fun h v hv u hu => h u v (by omega) hv⟩

theorem sharedB_iff : sharedB D L = true ↔ ∀ u v P Q s, L.units[u]? = some P → L.units[v]? = some Q →
    definesExt P s = true → definesExt Q s = true → D.image u ≠ D.image v →
    D.exports (D.image u) s = true ∧ ∀ R ∈ L.units, plainVis R s = true := by
  unfold sharedB
  rw [units_all_iff]
  refine ⟨fun h u v P Q s hP hQ hp hq hne => ?_, fun h u P hP => ?_⟩
  · have := List.all_eq_true.mp (units_all (h u P hP) v Q hQ) s (mem_entryNames_of_definesExt hp)
    simp only [hp, hq, Bool.true_and, Bool.or_eq_true, Bool.not_eq_true', bne_eq_false_iff_eq,
      Bool.and_eq_true, List.all_eq_true] at this
    rcases this with h1 | h1
    · exact absurd h1 hne
    · exact h1
  · rw [units_all_iff]
    intro v Q hQ
    refine List.all_eq_true.mpr fun s _ => ?_
    cases hp : definesExt P s <;> cases hq : definesExt Q s <;> simp only [Bool.false_and, Bool.true_and,
      Bool.not_false, Bool.true_or]
    by_cases he : D.image u = D.image v
    · simp [he]
    · have := h u v P Q s hP hQ hp hq he
      have h2 : (L.units.all fun R => plainVis R s) = true := List.all_eq_true.mpr this.2
      simp [this.1, h2]

theorem crossRefB_iff : crossRefB D L = true ↔ ∀ u P s v Q, L.units[u]? = some P → s ∈ unitRefs P →
    L.units[v]? = some Q → definesExt Q s = true →
    (∀ w R, L.units[w]? = some R → definesExt R s = true → D.image w ≠ D.image u) →
    plainVis P s = true ∧ D.exports (D.image v) s = true := by
  have key : ∀ (s : String) (u : Nat), (uAll L.units fun R w => !definesExt R s || D.image w != D.image u) = true ↔
      ∀ w R, L.units[w]? = some R → definesExt R s = true → D.image w ≠ D.image u := by
    intro s u
    rw [units_all_iff]
    refine forall_congr' fun w => forall_congr' fun R => imp_congr_right fun _ => ?_
    cases definesExt R s <;> simp
  unfold crossRefB
  rw [units_all_iff]
  refine ⟨fun h u P s v Q hP hs hQ hq hno => ?_, fun h u P hP => ?_⟩
  · have := units_all (List.all_eq_true.mp (h u P hP) s hs) v Q hQ
    have hk := (key s u).mpr hno
    simp only [hq, hk, Bool.and_true, Bool.not_true, Bool.false_or, Bool.and_eq_true] at this
    exact this
  · refine List.all_eq_true.mpr fun s hs => ?_
    rw [units_all_iff]
    intro v Q hQ
    cases hq : definesExt Q s
    · simp
    · cases hk : (uAll L.units fun R w => !definesExt R s || D.image w != D.image u)
      · simp
      · have := h u P s v Q hP hs hQ hq ((key s u).mp hk)
        simp [this.1, this.2]

theorem loserOneB_iff : loserOneB D L = true ↔ ∀ u v P Q s, L.units[u]? = some P → L.units[v]? = some Q → u ≠ v →
    D.image u = D.image v → L.loses D u s = true → defsExt P s false = true → defsExt Q s false = true → False := by
  unfold loserOneB
  rw [units_all_iff]
  refine ⟨fun h u v P Q s hP hQ hne he hl hp hq => ?_, fun h u P hP => ?_⟩
  · have := List.all_eq_true.mp (units_all (h u P hP) v Q hQ) s (mem_entryNames hp)
    simp [hne, he, hl, hp, hq] at this
  · rw [units_all_iff]
    intro v Q hQ
    refine List.all_eq_true.mpr fun s _ => ?_
    by_cases hne : u = v
    · simp [hne]
    by_cases he : D.image u = D.image v
    · cases hl : L.loses D u s <;> cases hp : defsExt P s false <;> cases hq : defsExt Q s false <;>
        simp only [Bool.and_false, Bool.not_false, Bool.and_true] <;>
        exact absurd (h u v P Q s hP hQ hne he hl hp hq) id
    · simp [he]

theorem aliasLoserB_iff : aliasLoserB D L = true ↔ ∀ u P, L.units[u]? = some P →
    (∀ g ∈ P.globals.toList, ∀ t, g.attrs.aliasOf = some t → L.loses D u t = false) ∧
    (∀ f ∈ P.functions.toList, ∀ t, f.attrs.aliasOf = some t → L.loses D u t = false) := by
  unfold aliasLoserB
  rw [units_all_iff]
  refine forall_congr' fun u => forall_congr' fun P => imp_congr_right fun _ => ?_
  simp only [Bool.and_eq_true, List.all_eq_true, Option.all_eq_true_iff_get, Bool.not_eq_true']
  refine and_congr (forall_congr' fun g => imp_congr_right fun _ => ?_)
    (forall_congr' fun f => imp_congr_right fun _ => ?_)
  · cases g.attrs.aliasOf <;> simp
  · cases f.attrs.aliasOf <;> simp

theorem envOneB_iff : envOneB D LE L = true ↔ ∀ s, LE.overrides s = true → ∀ u v P Q, L.units[u]? = some P →
    L.units[v]? = some Q → definesExt P s = true → definesExt Q s = true → D.image u = D.image v := by
  unfold envOneB
  rw [units_all_iff]
  refine ⟨fun h s ho u v P Q hP hQ hp hq => ?_, fun h u P hP => ?_⟩
  · have := List.all_eq_true.mp (units_all (h u P hP) v Q hQ) s (mem_entryNames_of_definesExt hp)
    simpa [ho, hp, hq] using this
  · rw [units_all_iff]
    intro v Q hQ
    refine List.all_eq_true.mpr fun s _ => ?_
    cases ho : LE.overrides s <;> cases hp : definesExt P s <;> cases hq : definesExt Q s <;> simp only [Bool.and_false,
      Bool.false_and, Bool.not_false, Bool.true_or, Bool.and_self, Bool.not_true, Bool.false_or, beq_iff_eq]
    exact h s ho u v P Q hP hQ hp hq

theorem foreignOneB_iff (himgs : ∀ i s, D.foreign i s = true → i ∈ imgs) : foreignOneB D L imgs = true ↔
    ∀ i s, D.foreign i s = true → ∀ u P, L.units[u]? = some P → definesExt P s = true → D.image u = i := by
  unfold foreignOneB
  rw [units_all_iff]
  refine ⟨fun h i s hf u P hP hp => ?_, fun h u P hP => ?_⟩
  · have := List.all_eq_true.mp (List.all_eq_true.mp (h u P hP) s (mem_entryNames_of_definesExt hp)) i
      (himgs i s hf)
    simpa [hf, hp] using this
  · refine List.all_eq_true.mpr fun s _ => List.all_eq_true.mpr fun i _ => ?_
    cases hf : D.foreign i s <;> cases hp : definesExt P s <;> simp only [Bool.and_false, Bool.false_and,
      Bool.not_false, Bool.true_or, Bool.and_self, Bool.not_true, Bool.false_or, beq_iff_eq]
    exact h i s hf u P hP hp

/-- **`imagesOKB` decides `ImagesOK`**, for a list of images covering
every image with a foreign definition. -/
theorem imagesOKB_iff (himgs : ∀ i s, D.foreign i s = true → i ∈ imgs) :
    imagesOKB D LE L imgs = true ↔ L.ImagesOK D LE := by
  simp only [imagesOKB, imagesOKClauses, List.all_cons, List.all_nil, id, Bool.and_true, Bool.and_eq_true]
  rw [sortedB_iff, sharedB_iff, crossRefB_iff, loserOneB_iff, aliasLoserB_iff, envOneB_iff, foreignOneB_iff himgs]
  exact ⟨fun ⟨a, b, c, d, e, f, g⟩ => ⟨a, b, c, d, e, f, g⟩, fun ⟨a, b, c, d, e, f, g⟩ => ⟨a, b, c, d, e, f, g⟩⟩

end

/-! ## `WF` -/

/-- **`C.Linked.WF`'s fields, checked**, by name. Each is the field as
stated, decided, except: `sameObjType`, `sameFunType` and `knrProto`
compare types with the empty relation of structure tables
(`Linked.compatBy_none`), so a declaration naming a structure or union
can be refused, even one compared with itself; `objTypes` reads `DeclUsed`'s existential as the unit
at its index; `tlsNoAddr` and `tlsNoRef` ask that no object be
thread-local at all (the slice refuses `_Thread_local`). -/
def wfFields (L : Linked) : List (String × Bool) := [
    ("target", decide (
      ∀ (P : Ast.Program), P ∈ L.units → P.target = L.target.name)),
    ("oneDef", decide (
      ∀ (s : Sym), s ∈ L.syms → (L.objDefs s).length + (L.funDefs s).length ≤ 1)),
    ("oneKind", decide (
      ∀ (s : Sym), s ∈ L.syms → L.objDecls s = [] ∨ L.funDecls s = [])),
    ("sameObjType", decide (
      ∀ (s : Sym), s ∈ L.syms → ∀ (d : Nat × GlobalVar), d ∈ L.objDecls s → ∀ (d' : Nat × GlobalVar),
              d' ∈ L.objDecls s → d.snd.type.quals.cvr = d'.snd.type.quals.cvr ∧
                tyCompatIn (fun _ _ => false) (L.enumRel d.fst d'.fst) d.snd.type.ty d'.snd.type.ty = true)),
    ("sameFunType", decide (
      ∀ (s : Sym), s ∈ L.syms → ∀ (d : Nat × FunctionDecl), d ∈ L.funDecls s → ∀ (d' : Nat × FunctionDecl),
              d' ∈ L.funDecls s → tyCompatIn (fun _ _ => false) (L.enumRel d.fst d'.fst) (CType.function d.snd.type)
                (CType.function d'.snd.type) = true)),
    ("knrProto", decide (
      ∀ (s : Sym), s ∈ L.syms → ∀ (d : Nat × FunctionDecl × FunctionBody), d ∈ L.funDefs s →
              d.snd.snd.knr = true ∨ d.snd.fst.type.prototyped = false → ∀ (d' : Nat × FunctionDecl), d' ∈ L.funDecls s →
                d'.snd.type.prototyped = true → d'.snd.type.variadic = false ∧
                  paramsCompatIn (fun _ _ => false) (L.enumRel d'.fst d.fst) d'.snd.type.params
                    (List.map (fun x => x.incoming) d.snd.snd.params.toList) = true ∧
                  (d.snd.snd.params.all fun p => !(p.incoming.ty.isAtomic && promoChanges p.incoming.ty)) = true)),
    ("localDef", decide (
      ∀ (s : Sym), s ∈ L.syms → s.unit.isSome = true → (L.objDefs s).length + (L.funDefs s).length = 1)),
    ("objTypes", decide (
      ∀ (s : Sym), s ∈ L.syms → ∀ (d : Nat × GlobalVar), d ∈ L.objDecls s →
              (d.snd.status ≠ .declaration ∨ (L.units[d.fst]?.any fun P => (usedSyms P).contains d.snd.symbol) = true) →
                (objSize L.target (L.comps d.fst) (L.enums d.fst) d.snd.type.ty).isSome = true)),
    ("defTypes", decide (
      ∀ (s : Sym),
        s ∈ L.syms →
          ∀ (d : Nat × GlobalVar),
            d ∈ L.objDefs s → (objSize L.target (L.comps d.fst) (L.enums d.fst) d.snd.type.ty).isSome = true)),
    ("sameSize", decide (
      ∀ (s : Sym), s ∈ L.syms → ∀ (d : Nat × GlobalVar), d ∈ L.objDecls s → ∀ (d' : Nat × GlobalVar),
              d' ∈ L.objDecls s → ((objSize L.target (L.comps d.fst) (L.enums d.fst) d.snd.type.ty).all fun n =>
                (objSize L.target (L.comps d'.fst) (L.enums d'.fst) d'.snd.type.ty).all fun n' => n == n') = true)),
    ("tlsAgree", decide (
      ∀ (s : Sym),
        s ∈ L.syms →
          ∀ (d : Nat × GlobalVar),
            d ∈ L.objDecls s →
              ∀ (d' : Nat × GlobalVar), d' ∈ L.objDecls s → d.snd.threadLocal = d'.snd.threadLocal)),
    ("tlsNoAddr", decide (
      ∀ (s : Sym), s ∈ L.syms → ∀ (d : Nat × GlobalVar), d ∈ L.objDecls s → d.snd.threadLocal = false)),
    ("tlsNoRef", decide (
      ∀ (P : Ast.Program), P ∈ L.units → P.globals.toList.all (fun g => !g.threadLocal) = true)),
    ("noObjAttrs", decide (
      ∀ (s : Sym), s ∈ L.syms → ∀ (d : Nat × GlobalVar), d ∈ L.objDecls s → d.snd.attrs.visOnly = true)),
    ("noFunAttrs", decide (
      ∀ (s : Sym), s ∈ L.syms → ∀ (d : Nat × FunctionDecl), d ∈ L.funDecls s → d.snd.attrs.visOnly = true)),
    ("visDef", decide (
      ∀ (s : Sym),
        s ∈ L.syms →
          s.unit = none →
            (((L.objDecls s).any fun d =>
                    d.snd.attrs.visibility == some Visibility.hidden && L.unitUses d.fst s.name) ||
                  (L.funDecls s).any fun d =>
                    d.snd.attrs.visibility == some Visibility.hidden && L.unitUses d.fst s.name) =
                true →
              L.objDefs s ≠ [] ∨ L.funDefs s ≠ [])),
    ("noInlineOnly", decide (
      ∀ (s : Sym),
        s ∈ L.syms →
          ∀ (d : Nat × FunctionDecl),
            d ∈ L.funDecls s → d.snd.definition ≠ FunctionDef.inlineOnly)),
    ("alignDef", decide (
      ∀ (s : Sym),
        s ∈ L.syms →
          ∀ (d : Nat × GlobalVar),
            d ∈ L.objDefs s → ∀ (d' : Nat × GlobalVar), d' ∈ L.objDecls s → d'.snd.align ∣ d.snd.align)),
    ("initOK", decide (
      ∀ (s : Sym),
        s ∈ L.syms →
          ∀ (d : Nat × GlobalVar),
            d ∈ L.objDefs s →
              ∀ (n : Nat),
                objSize L.target (L.comps d.fst) (L.enums d.fst) d.snd.type.ty = some n →
                  ∃ bs, initBytes L d.fst d.snd n = some bs ∧ bs.length = n)),
    ("commons", decide (
      ∀ (s : Sym),
        s ∈ L.syms →
          ∀ (d : Nat × GlobalVar),
            d ∈ L.objDecls s →
              d.snd.common = true →
                d.snd.status = DefStatus.tentative ∧
                  d.snd.init = none ∧
                    ldAssigned.contains d.snd.symbol = false ∧
                      (∀ (P : Ast.Program),
                          P ∈ L.units[d.fst]? →
                            ∀ (g : GlobalVar),
                              g ∈ P.sharedGlobals.toList → g.symbol = d.snd.symbol → g.attrs.weak = false) ∧
                        ∃ n,
                          objSize L.target (L.comps d.fst) (L.enums d.fst) d.snd.type.ty = some n ∧
                            ∀ (d' : Nat × GlobalVar),
                              d' ∈ L.objDecls s →
                                d'.snd.common = true →
                                  d'.snd.align = d.snd.align ∧
                                    volRanges L.target (L.comps d'.fst) (L.enums d'.fst) n d'.snd.type =
                                      volRanges L.target (L.comps d.fst) (L.enums d.fst) n d.snd.type)),
    ("noreturnNames", decide (
      L.noreturnNamesOK = true)),
    ("flexLevel", decide (
      ∀ u < L.units.length, ∀ u' < L.units.length,
        (L.profile u).flexArrays = (L.profile u').flexArrays))]

def wfB (L : Linked) : Bool := (wfFields L).all (·.2)

/-- **`wfB` implies `Linked.WF`.** -/
theorem wfB_sound {L : Linked} (h : wfB L = true) : L.WF := by
  simp only [wfB, wfFields, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at h
  obtain ⟨htarget, honeDef, honeKind, hsameObjType, hsameFunType, hknrProto, hlocalDef, hobjTypes, hdefTypes,
    hsameSize, htlsAgree, htlsNoAddr, htlsNoRef, hnoObjAttrs, hnoFunAttrs, hvisDef, hnoInlineOnly, halignDef,
    hinitOK, hcommons, hnoreturnNames, hflexLevel⟩ := h
  refine { target := of_decide_eq_true htarget
           oneDef := of_decide_eq_true honeDef
           oneKind := of_decide_eq_true honeKind
           localDef := of_decide_eq_true hlocalDef
           defTypes := of_decide_eq_true hdefTypes
           tlsAgree := of_decide_eq_true htlsAgree
           noObjAttrs := of_decide_eq_true hnoObjAttrs
           noFunAttrs := of_decide_eq_true hnoFunAttrs
           visDef := of_decide_eq_true hvisDef
           noInlineOnly := of_decide_eq_true hnoInlineOnly
           alignDef := of_decide_eq_true halignDef
           initOK := of_decide_eq_true hinitOK
           commons := of_decide_eq_true hcommons
           noreturnNames := of_decide_eq_true hnoreturnNames
           flexLevel := of_decide_eq_true hflexLevel
           sameObjType := fun s hs d hd d' hd' => ?_
           sameFunType := fun s hs d hd d' hd' => ?_
           knrProto := fun s hs d hd hk d' hd' hp => ?_
           objTypes := fun s hs d hd hu => ?_
           sameSize := fun s hs d hd d' hd' n n' h1 h2 => ?_
           tlsNoAddr := fun s hs d _ _ _ _ _ _ b s' _ hb d' hd' => ?_
           tlsNoRef := SemTestsLinkAttrs.tlsNoRef_of (of_decide_eq_true htlsNoRef) }
  · have := of_decide_eq_true hsameObjType s hs d hd d' hd'
    exact ⟨this.1, Linked.compatTy_none this.2⟩
  · exact Linked.compatTy_none (of_decide_eq_true hsameFunType s hs d hd d' hd')
  · have := of_decide_eq_true hknrProto s hs d hd hk d' hd' hp
    exact ⟨this.1, Linked.compatBy_none this.2.1, this.2.2⟩
  · refine of_decide_eq_true hobjTypes s hs d hd ?_
    rcases hu with hu | ⟨P, hP, hu⟩
    · exact .inl hu
    · exact .inr (by rw [hP]; simpa using hu)
  · have := of_decide_eq_true hsameSize s hs d hd d' hd'
    rw [h1, h2] at this
    simpa using this
  · exact of_decide_eq_true htlsNoAddr s' (List.mem_of_getElem? hb) d' hd'

/-! ## `ResolveOK` -/

/-- The data items of a list that are addresses, checked. -/
def addrAll (l : List DataItem) (q : String → Int → Bool) : Bool :=
  l.all fun it => match it with
    | .addr s off => q s off
    | _ => true

theorem addrAll_spec {l : List DataItem} {q : String → Int → Bool} (h : addrAll l q = true) :
    ∀ s off, DataItem.addr s off ∈ l → q s off = true :=
  fun s off hm => by have := List.all_eq_true.mp h _ hm; simpa using this

/-- A statement over the units by index, from one over the indices below
their number. -/
theorem idx_of {α : Type} {L : List α} {X : Nat → α → Prop}
    (h : ∀ u, u ∈ List.range L.length → ∀ P, L[u]? = some P → X u P) : ∀ u P, L[u]? = some P → X u P :=
  fun u P hP => h u (List.mem_range.mpr (List.getElem?_eq_some_iff.mp hP).1) P hP

/-- The external names a resolution's name-indexed fields can be about:
the symbols' names and the units' function names (`Linked.funAliasDef`). -/
def symNames (L : Linked) : List String :=
  L.syms.map (·.name) ++ L.units.flatMap fun P => P.functions.toList.map (·.symbol)

theorem mem_symNames {L : Linked} {s : String}
    (h : { unit := none, name := s } ∈ L.syms ∨ L.funAliasDef s = true) : s ∈ symNames L := by
  simp only [symNames, List.mem_append, List.mem_map, List.mem_flatMap]
  rcases h with h | h
  · exact .inl ⟨_, h, rfl⟩
  · simp only [Linked.funAliasDef, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨P, hP, f, hf, ⟨⟨rfl, _⟩, _⟩⟩ := h
    exact .inr ⟨P, hP, f, hf, rfl⟩

instance (LE : LinkEnv) (L : Linked) (u : Nat) (P : Ast.Program) (t : String) :
    Decidable (L.aliasable LE u P t) := by
  unfold Linked.aliasable; infer_instance

instance (LE : LinkEnv) (L : Linked) (u : Nat) (P : Ast.Program) (s : String) (l : Linkage) (a : SymbolAttrs) :
    Decidable (L.AliasOK LE u P s l a) := by
  unfold Linked.AliasOK; infer_instance

/-- `InlineRefsOK`, with its address items checked by `addrAll`. -/
def InlineRefsB (P : Ast.Program) (f : String) (b : FunctionBody) : Prop :=
  (∀ s ∈ stmtRefs b.body, declLinkage P s ≠ some .internal ∧
    (declLinkage P s = some .none → ∃ g ∈ P.globals.toList, g.symbol = s ∧ constObj g.type = true)) ∧
  ∀ g ∈ P.globals.toList, ownedBy P f g = true → constObj g.type = true ∧
    ∀ i, g.init = some i → addrAll i.flat.toList (fun s _ => decide (declLinkage P s ≠ some .internal)) = true ∧
      ∀ e ∈ staticScalars i.typed, ∀ s ∈ exprRefs e, declLinkage P s ≠ some .internal

instance (P : Ast.Program) (f : String) (b : FunctionBody) : Decidable (InlineRefsB P f b) := by
  unfold InlineRefsB; infer_instance

theorem inlineRefsB_sound {P : Ast.Program} {f : String} {b : FunctionBody} (h : InlineRefsB P f b) :
    InlineRefsOK P f b := by
  refine ⟨h.1, fun g hg ho => ⟨(h.2 g hg ho).1, fun i hi => ⟨fun s off hm => ?_, ((h.2 g hg ho).2 i hi).2⟩⟩⟩
  have := addrAll_spec ((h.2 g hg ho).2 i hi).1 s off hm
  simpa using this

/-- **`C.Linked.ResolveOK`'s fields, checked**, by name, over the names
`N` for `envStrong`. Each is the field as stated, decided, except:
the fields over the units by index range over the indices below their
number (`idx_of`); `goneKind`, `goneDecls` and `extKept`, over every
name, range over `symNames` (`mem_symNames`); `goneDecls` compares types
with the empty relation (`Linked.compatTy_none`); `nullItems` and
`inlineRefs` read their address items through `addrAll`. `env` is not
here: it quantifies over every name, and `resolveOKB_sound` takes it as
a hypothesis. -/
def resolveOKFields (LE : LinkEnv) (L : Linked) (ch : LinkChoice) (N : List String) : List (String × Bool) := [
    ("commonWeak", decide (
      ∀ (P : Ast.Program),
        P ∈ L.units →
          ∀ (g : GlobalVar),
            g ∈ P.globals.toList →
              g.common = true →
                g.attrs.weak = false ∧
                  (∀ (g' : GlobalVar),
                      g' ∈ P.sharedGlobals.toList → g'.symbol = g.symbol → g'.attrs.weak = false) ∧
                    ∀ (Q : Ast.Program),
                      Q ∈ L.units →
                        ∀ (h : GlobalVar),
                          h ∈ Q.globals.toList →
                            h.symbol = g.symbol →
                              h.status ≠ DefStatus.declaration →
                                h.attrs.weak = true → (h.ownAttrs.getD h.attrs).weak = true)),
    ("objSection", decide (
      ∀ (P : Ast.Program),
        P ∈ L.units →
          ∀ (g : GlobalVar),
            g ∈ P.globals.toList →
              emittedObj P g = true →
                g.status ≠ DefStatus.declaration →
                  ∀ (n : String),
                    g.attrs.sectionName = some n → g.threadLocal = false ∧ sectionOK false (constObj g.type) n = true)),
    ("funSection", decide (
      ∀ (P : Ast.Program),
        P ∈ L.units →
          ∀ (f : FunctionDecl),
            f ∈ P.functions.toList →
              f.definition ≠ FunctionDef.none →
                ∀ (n : String), f.attrs.sectionName = some n → sectionOK true false n = true)),
    ("blockAttrs", decide (
      ∀ (u : Nat), u ∈ List.range L.units.length → ∀ (P : Ast.Program),
        L.units[u]? = some P →
          (∀ (g : GlobalVar),
              g ∈ P.globals.toList →
                L.inertObj u P g = false →
                  g.linkage ≠ Linkage.none →
                    blockDecl g.declLocs = true → g.attrs.aliasOf = none ∧ g.attrs.sectionName = none) ∧
            ∀ (f : FunctionDecl),
              f ∈ P.functions.toList →
                L.inertFun u P f = false → blockDecl f.declLocs = true → f.attrs.aliasOf = none ∧ f.attrs.sectionName = none)),
    ("sectionSyms", decide (
      ∀ (P : Ast.Program),
        P ∈ L.units →
          ∀ (n : String),
            n ∈ sectionNames P →
              (∀ (g : GlobalVar), g ∈ P.globals.toList → emittedObj P g = true → g.symbol ≠ n) ∧
                ∀ (f : FunctionDecl), f ∈ P.functions.toList → f.symbol ≠ n)),
    ("sectionKinds", decide (
      ∀ (P : Ast.Program),
        P ∈ L.units →
          ∀ (x : String × Nat), x ∈ sectionUses P → ∀ (y : String × Nat), y ∈ sectionUses P → x.fst = y.fst → x.snd = y.snd)),
    ("objAlias", decide (
      ∀ (u : Nat), u ∈ List.range L.units.length → ∀ (P : Ast.Program),
        L.units[u]? = some P →
          ∀ (g : GlobalVar), g ∈ P.globals.toList → Linked.AliasOK LE L u P g.symbol g.linkage g.attrs)),
    ("funAlias", decide (
      ∀ (u : Nat), u ∈ List.range L.units.length → ∀ (P : Ast.Program),
        L.units[u]? = some P →
          ∀ (f : FunctionDecl), f ∈ P.functions.toList → Linked.AliasOK LE L u P f.symbol f.linkage f.attrs)),
    ("aliasLocal", decide (
      ∀ (P : Ast.Program),
        P ∈ L.units →
          (∀ (g : GlobalVar),
              g ∈ P.globals.toList → ∀ (t : String), g.attrs.aliasOf = some t → aliasDefIn P t false = true) ∧
            ∀ (f : FunctionDecl),
              f ∈ P.functions.toList → ∀ (t : String), f.attrs.aliasOf = some t → aliasDefIn P t true = true)),
    ("aliasNoreturn", decide (
      ∀ (u : Nat), u ∈ List.range L.units.length → ∀ (P : Ast.Program),
        L.units[u]? = some P →
          ∀ (f : FunctionDecl),
            f ∈ P.functions.toList →
              ∀ (t : String),
                f.attrs.aliasOf = some t →
                  Linked.dropped LE L u f.symbol f.linkage f.attrs = false →
                    (L.units.any fun Q =>
                          Q.functions.toList.any fun g =>
                            g.symbol == f.symbol && g.linkage == Linkage.external && g.noreturn) =
                        true →
                      (P.functions.toList.any fun g => g.symbol == t && g.noreturn) = true)),
    ("envStrong", decide (
      ∀ s ∈ N, LE.overrides s = true → L.strongDef s = false)),
    ("weakRefs", decide (
      ∀ (u : Nat), u ∈ List.range L.units.length → ∀ (P : Ast.Program),
        L.units[u]? = some P →
          ∀ (s : String),
            s ∈ liveUsedSyms P ++ liveTypedRefs P →
              declLinkage P s = some Linkage.external →
                Linked.nullSym LE L s = true → Option.map (fun x => x.weak) (declAttrs P s) = some true)),
    ("noBounds", decide (
      ∀ (P : Ast.Program), P ∈ L.units → Linked.boundsFree LE L P = true)),
    ("asmPlain", decide (
      (L.units.any fun P => (asmTemplates P).any fun x => x != "") = true → L.plain = true)),
    ("visDef", decide (
      ∀ (u : Nat), u ∈ List.range L.units.length → ∀ (P : Ast.Program), L.units[u]? = some P → L.visOK u P = true)),
    ("nullTls", decide (
      ∀ (P : Ast.Program),
        P ∈ L.units →
          ∀ (g : GlobalVar),
            g ∈ P.globals.toList →
              g.threadLocal = true →
                g.linkage = Linkage.external →
                  L.liveExtRef g.symbol = true → Linked.nullSym LE L g.symbol = false)),
    ("aliasStrings", decide (
      ∀ (P : Ast.Program),
        P ∈ L.units →
          (∀ (g : GlobalVar),
              g ∈ P.globals.toList →
                ∀ (t : String),
                  g.attrs.aliasOf = some t →
                    ∀ (Q : Ast.Program),
                      Q ∈ L.units → ∀ (d : StringData), d ∈ Q.strings.toList → d.symbol ≠ t) ∧
            ∀ (f : FunctionDecl),
              f ∈ P.functions.toList →
                ∀ (t : String),
                  f.attrs.aliasOf = some t →
                    ∀ (Q : Ast.Program),
                      Q ∈ L.units → ∀ (d : StringData), d ∈ Q.strings.toList → d.symbol ≠ t)),
    ("nullItems", decide (
      ∀ (P : Ast.Program), P ∈ L.units → ∀ (g : GlobalVar), g ∈ P.globals.toList → emittedObj P g = true →
              ∀ (i : GlobalInit), g.init = some i → addrAll i.flat.toList (fun s off =>
                !(decide (declLinkage P s = some Linkage.external) && Linked.nullSym LE L s) || decide (off = 0)) = true)),
    ("nullTyped", decide (
      ∀ (u : Nat), u ∈ List.range L.units.length → ∀ (P : Ast.Program),
        L.units[u]? = some P →
          ∀ (g : GlobalVar),
            g ∈ P.globals.toList →
              emittedObj P g = true →
                ∀ (i : GlobalInit),
                  g.init = some i →
                    ∀ (e : Expr),
                      e ∈ staticScalars i.typed →
                        (exprRefs e).any (Linked.refMap LE L ch u P).null = true →
                          nullInitOK (Linked.refMap LE L ch u P) e = true)),
    ("envBounds", decide (
      ∀ (Q : Ast.Program), Q ∈ L.units → ∀ (n : String), n ∈ sectionNames Q → LE.bounds n = false)),
    ("typedKept", decide (
      ∀ (u : Nat), u ∈ List.range (Linked.resolveWith LE ch L).units.length → ∀ (P' : Ast.Program),
        (Linked.resolveWith LE ch L).units[u]? = some P' →
          ∀ (s : String), s ∈ typedRefs P' → L.resolve u s ≠ none → (Linked.resolveWith LE ch L).resolve u s ≠ none)),
    ("goneKind", decide (
      ∀ s ∈ symNames L,
        { unit := none, name := s } ∈ L.syms ∨ L.funAliasDef s = true →
          ¬{ unit := none, name := s } ∈ (Linked.resolveWith LE ch L).syms →
            L.objDecls { unit := none, name := s } = [] ∨ L.funDecls { unit := none, name := s } = [])),
    ("goneDecls", decide (
      ∀ s ∈ symNames L,
        { unit := none, name := s } ∈ L.syms ∨ L.funAliasDef s = true →
          ¬{ unit := none, name := s } ∈ (Linked.resolveWith LE ch L).syms →
            (∀ (d : Nat × GlobalVar),
                d ∈ L.objDecls { unit := none, name := s } →
                  ∀ (d' : Nat × GlobalVar),
                    d' ∈ L.objDecls { unit := none, name := s } →
                      d.snd.type.quals.cvr = d'.snd.type.quals.cvr ∧
                        tyCompatIn (fun _ _ => false) (L.enumRel d.fst d'.fst) d.snd.type.ty d'.snd.type.ty = true ∧
                          d.snd.threadLocal = d'.snd.threadLocal) ∧
              ∀ (d : Nat × FunctionDecl),
                d ∈ L.funDecls { unit := none, name := s } →
                  ∀ (d' : Nat × FunctionDecl),
                    d' ∈ L.funDecls { unit := none, name := s } →
                      tyCompatIn (fun _ _ => false) (L.enumRel d.fst d'.fst) (CType.function d.snd.type)
                        (CType.function d'.snd.type) = true)),
    ("weakExt", decide (
      ∀ (u : Nat), u ∈ List.range L.units.length → ∀ (P : Ast.Program),
        L.units[u]? = some P →
          (∀ (g : GlobalVar),
              g ∈ P.globals.toList →
                L.inertObj u P g = false → g.attrs.weak = true → g.linkage = Linkage.external) ∧
            ∀ (f : FunctionDecl),
              f ∈ P.functions.toList →
                L.inertFun u P f = false → f.attrs.weak = true → f.linkage = Linkage.external)),
    ("localKept", decide (
      ∀ (s : Sym), s ∈ L.syms → s.unit.isSome = true → L.deadSym s = false → s ∈ (Linked.resolveWith LE ch L).syms)),
    ("extKept", decide (
      ∀ s ∈ symNames L,
        { unit := none, name := s } ∈ L.syms ∨ L.funAliasDef s = true →
          L.anyDef s = true ∨ L.usedExt s = true →
            Linked.nullSym LE L s = false →
              Linked.aliasOf? LE L s = none → { unit := none, name := s } ∈ (Linked.resolveWith LE ch L).syms)),
    ("inlineNoreturn", decide (
      ∀ (P : Ast.Program),
        P ∈ L.units →
          ∀ (f : FunctionDecl),
            f ∈ P.functions.toList →
              f.definition = FunctionDef.inlineOnly →
                ∀ (Q : Ast.Program),
                  Q ∈ L.units →
                    ∀ (g : FunctionDecl),
                      g ∈ Q.functions.toList → Linked.inlineSameFn LE L f g = true → g.noreturn = false)),
    ("inlineExt", decide (
      ∀ (u : Nat), u ∈ List.range L.units.length → ∀ (P : Ast.Program),
        L.units[u]? = some P →
          ∀ (f : FunctionDecl),
            f ∈ P.functions.toList →
              f.definition = FunctionDef.inlineOnly →
                inlineUsable P f.symbol = true →
                  Linked.directlyCalled LE L u P f.symbol = true → L.anyDef f.symbol = true ∧ LE.overrides f.symbol = false)),
    ("weakInline", decide (
      ∀ (u : Nat), u ∈ List.range L.units.length → ∀ (P : Ast.Program),
        L.units[u]? = some P →
          ∀ (f : FunctionDecl),
            f ∈ P.functions.toList → L.inertFun u P f = false → f.isInline = true → f.attrs.weak = false)),
    ("weakProto", decide (
      ∀ (u : Nat), u ∈ List.range L.units.length → ∀ (P : Ast.Program),
        L.units[u]? = some P →
          ∀ (f : FunctionDecl),
            f ∈ P.functions.toList →
              f.definition ≠ FunctionDef.none →
                Linked.dropped LE L u f.symbol f.linkage f.attrs = true →
                  f.type.prototyped = true ∧ ∀ (b : FunctionBody), f.body = some b → b.knr = false)),
    ("inlineAttrs", decide (
      ∀ (P : Ast.Program),
        P ∈ L.units →
          ∀ (f : FunctionDecl),
            f ∈ P.functions.toList → f.definition = FunctionDef.inlineOnly → f.attrs = { })),
    ("inlineAsm", decide (
      ∀ (P : Ast.Program),
        P ∈ L.units →
          ∀ (f : FunctionDecl),
            f ∈ P.functions.toList → f.definition = FunctionDef.inlineOnly → f.name = f.symbol)),
    ("inlineRefs", decide (
      ∀ (P : Ast.Program), P ∈ L.units → ∀ (f : FunctionDecl), f ∈ P.functions.toList →
              f.definition = FunctionDef.inlineOnly → ∀ (b : FunctionBody), f.body = some b → InlineRefsB P f.symbol b)),
    ("inlineProto", decide (
      ∀ (P : Ast.Program),
        P ∈ L.units →
          ∀ (f : FunctionDecl),
            f ∈ P.functions.toList →
              f.definition = FunctionDef.inlineOnly →
                f.type.prototyped = true ∧ ∀ (b : FunctionBody), f.body = some b → b.knr = false)),
    ("fresh", decide (
      ∀ (u : Nat), u ∈ List.range L.units.length → ∀ (P : Ast.Program),
        L.units[u]? = some P →
          ∀ (f : FunctionDecl),
            f ∈ P.functions.toList →
              f.definition = FunctionDef.inlineOnly →
                ∀ (Q : Ast.Program),
                  Q ∈ L.units →
                    (∀ (g : GlobalVar), g ∈ Q.globals.toList → g.symbol ≠ ch.copy u f.symbol) ∧
                      (∀ (g : FunctionDecl), g ∈ Q.functions.toList → g.symbol ≠ ch.copy u f.symbol) ∧
                        ∀ (d : StringData), d ∈ Q.strings.toList → d.symbol ≠ ch.copy u f.symbol)),
    ("copyInj", decide (
      ∀ (u : Nat), u ∈ List.range L.units.length → ∀ (P : Ast.Program),
        L.units[u]? = some P →
          ∀ (f : FunctionDecl),
            f ∈ P.functions.toList →
              ∀ (f' : FunctionDecl),
                f' ∈ P.functions.toList →
                  f.definition = FunctionDef.inlineOnly →
                    f'.definition = FunctionDef.inlineOnly →
                      ch.copy u f.symbol = ch.copy u f'.symbol → f.symbol = f'.symbol)),
    ("symSpell", decide (
      L.plain = false →
        ∀ (P : Ast.Program),
          P ∈ L.units →
            (∀ (g : GlobalVar),
                g ∈ P.globals.toList → emittedObj P g = true → symLinkOK g.linkage g.symbol = true) ∧
              ∀ (f : FunctionDecl), f ∈ P.functions.toList → symLinkOK f.linkage f.symbol = true)),
    ("ldAssign", decide (
      L.plain = false →
        ∀ (P : Ast.Program),
          P ∈ L.units →
            (∀ (g : GlobalVar),
                g ∈ P.globals.toList → emittedObj P g = true → ldAssigned.contains g.symbol = false) ∧
              ∀ (f : FunctionDecl), f ∈ P.functions.toList → ldAssigned.contains f.symbol = false)),
    ("ldEnv", decide (
      ∀ s ∈ ldAssigned ++ ldProvided, L.usedExt s = true → L.anyDef s = false → LE.undefined s = false)),
    ("ldRefs", decide (
      L.plain = false →
        ∀ (P : Ast.Program),
          P ∈ L.units →
            (∀ (g : GlobalVar),
                g ∈ P.globals.toList → g.linkage = Linkage.external → L.ldRefOK LE g.symbol = true) ∧
              ∀ (f : FunctionDecl),
                f ∈ P.functions.toList → f.linkage = Linkage.external → L.ldRefOK LE f.symbol = true)),
    ("droppedInit", decide (
      ∀ (u : Nat), u ∈ List.range L.units.length → ∀ (P : Ast.Program),
        L.units[u]? = some P →
          ∀ (g : GlobalVar),
            g ∈ P.globals.toList →
              g.status ≠ DefStatus.declaration →
                Linked.dropped LE L u g.symbol g.linkage g.attrs = true →
                  ∀ (i : GlobalInit),
                    g.init = some i → ∀ (e : Expr), e ∈ staticScalars i.typed → litInit e = true)),
    ("deadInit", decide (
      ∀ (P : Ast.Program),
        P ∈ L.units →
          ∀ (g : GlobalVar),
            g ∈ P.globals.toList →
              deadStatic P g = true →
                ∀ (i : GlobalInit),
                  g.init = some i → ∀ (e : Expr), e ∈ staticScalars i.typed → litInit e = true)),
    ("aliasSeen", decide (
      ∀ (P : Ast.Program), P ∈ L.units → Linked.aliasSeen LE L P = true)),
    ("aliasTls", decide (
      ∀ (P : Ast.Program),
        P ∈ L.units →
          ∀ (g : GlobalVar),
            g ∈ P.globals.toList →
              ∀ (t : String),
                g.attrs.aliasOf = some t →
                  ∀ (h : GlobalVar), h ∈ P.globals.toList → h.symbol = t → h.threadLocal = g.threadLocal)),
    ("sectionLib", decide (
      ∀ (P : Ast.Program), P ∈ L.units → ∀ (n : String), n ∈ sectionNames P → compilerCalls n = false))]

def resolveOKB (LE : LinkEnv) (L : Linked) (ch : LinkChoice) (N : List String) : Bool :=
  (resolveOKFields LE L ch N).all (·.2)

/-- **`resolveOKB` implies `Linked.ResolveOK`**, for a link environment
that never both leaves undefined and overrides a name and whose
overridden names are among `N`. -/
theorem resolveOKB_sound {LE : LinkEnv} {L : Linked} {ch : LinkChoice} {N : List String}
    (henv : ∀ s, ¬ (LE.undefined s = true ∧ LE.overrides s = true))
    (hov : ∀ s, LE.overrides s = true → s ∈ N) (h : resolveOKB LE L ch N = true) : L.ResolveOK LE ch := by
  simp only [resolveOKB, resolveOKFields, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at h
  obtain ⟨hcommonWeak, hobjSection, hfunSection, hblockAttrs, hsectionSyms, hsectionKinds, hobjAlias,
    hfunAlias, haliasLocal, haliasNoreturn, henvStrong, hweakRefs, hnoBounds, hasmPlain, hvisDef,
    hnullTls, haliasStrings, hnullItems, hnullTyped, henvBounds, htypedKept, hgoneKind, hgoneDecls,
    hweakExt, hlocalKept, hextKept, hinlineNoreturn, hinlineExt, hweakInline, hweakProto, hinlineAttrs,
    hinlineAsm, hinlineRefs, hinlineProto, hfresh, hcopyInj, hsymSpell, hldAssign, hldEnv, hldRefs,
    hdroppedInit, hdeadInit, haliasSeen, haliasTls, hsectionLib⟩ := h
  refine { env := henv
           commonWeak := of_decide_eq_true hcommonWeak
           objSection := of_decide_eq_true hobjSection
           funSection := of_decide_eq_true hfunSection
           blockAttrs := idx_of (of_decide_eq_true hblockAttrs)
           sectionSyms := of_decide_eq_true hsectionSyms
           sectionKinds := of_decide_eq_true hsectionKinds
           objAlias := idx_of (of_decide_eq_true hobjAlias)
           funAlias := idx_of (of_decide_eq_true hfunAlias)
           aliasLocal := of_decide_eq_true haliasLocal
           aliasNoreturn := idx_of (of_decide_eq_true haliasNoreturn)
           envStrong := fun s ho => of_decide_eq_true henvStrong s (hov s ho) ho
           weakRefs := idx_of (of_decide_eq_true hweakRefs)
           noBounds := of_decide_eq_true hnoBounds
           asmPlain := of_decide_eq_true hasmPlain
           visDef := idx_of (of_decide_eq_true hvisDef)
           nullTls := of_decide_eq_true hnullTls
           aliasStrings := of_decide_eq_true haliasStrings
           nullItems := fun P hP g hg he i hi s off hm hl hn => ?_
           nullTyped := idx_of (of_decide_eq_true hnullTyped)
           envBounds := of_decide_eq_true henvBounds
           typedKept := idx_of (of_decide_eq_true htypedKept)
           goneKind := fun s hs => of_decide_eq_true hgoneKind s (mem_symNames hs) hs
           goneDecls := fun s hs hg => ?_
           weakExt := idx_of (of_decide_eq_true hweakExt)
           localKept := of_decide_eq_true hlocalKept
           extKept := fun s hs => of_decide_eq_true hextKept s (mem_symNames hs) hs
           inlineNoreturn := of_decide_eq_true hinlineNoreturn
           inlineExt := idx_of (of_decide_eq_true hinlineExt)
           weakInline := idx_of (of_decide_eq_true hweakInline)
           weakProto := idx_of (of_decide_eq_true hweakProto)
           inlineAttrs := of_decide_eq_true hinlineAttrs
           inlineAsm := of_decide_eq_true hinlineAsm
           inlineRefs := fun P hP f hf hd b hb => inlineRefsB_sound (of_decide_eq_true hinlineRefs P hP f hf hd b hb)
           inlineProto := of_decide_eq_true hinlineProto
           fresh := idx_of (of_decide_eq_true hfresh)
           copyInj := idx_of (of_decide_eq_true hcopyInj)
           symSpell := of_decide_eq_true hsymSpell
           ldAssign := of_decide_eq_true hldAssign
           ldEnv := fun s hs => of_decide_eq_true hldEnv s hs
           ldRefs := of_decide_eq_true hldRefs
           droppedInit := idx_of (of_decide_eq_true hdroppedInit)
           deadInit := of_decide_eq_true hdeadInit
           aliasSeen := of_decide_eq_true haliasSeen
           aliasTls := of_decide_eq_true haliasTls
           sectionLib := of_decide_eq_true hsectionLib }
  · have := addrAll_spec (of_decide_eq_true hnullItems P hP g hg he i hi) s off hm
    simpa [hl, hn] using this
  · have := of_decide_eq_true hgoneDecls s (mem_symNames hs) hs hg
    exact ⟨fun d hd d' hd' => ⟨(this.1 d hd d' hd').1, Linked.compatTy_none (this.1 d hd d' hd').2.1,
      (this.1 d hd d' hd').2.2⟩, fun d hd d' hd' => Linked.compatTy_none (this.2 d hd d' hd')⟩

/-! ## On the statement's expressions -/

section Dyn
open VerifiedCC.Main

/-- The names the foreign components of both images define, on the
joint names (`dynForeign`). -/
def foreignNames (exe lib : DynImage) : List String :=
  (dynForeign exe lib).flatMap fun c => c.defs.map (·.name)

/-- **`dynEnv` never both leaves undefined and overrides a name.** -/
theorem dynEnv_env (exe lib : DynImage) :
    ∀ s, ¬ ((dynEnv exe lib).undefined s = true ∧ (dynEnv exe lib).overrides s = true) := by
  intro s ⟨hu, ho⟩
  simp only [dynEnv, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false, List.any_eq_true,
    beq_iff_eq] at hu ho
  obtain ⟨c, hc, d, hd, rfl, _⟩ := ho
  exact hu.2 c hc (by simpa using ⟨d, hd, rfl⟩)

/-- **What `dynEnv` overrides, a foreign component defines.** -/
theorem dynEnv_overrides (exe lib : DynImage) :
    ∀ s, (dynEnv exe lib).overrides s = true → s ∈ foreignNames exe lib := by
  intro s ho
  simp only [dynEnv, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at ho
  obtain ⟨c, hc, d, hd, rfl, _⟩ := ho
  simp only [foreignNames, List.mem_flatMap, List.mem_map]
  exact ⟨c, hc, d, hd, rfl⟩

/-- **Only images `0` and `1` have foreign definitions** in `dynImages`. -/
theorem dynImages_foreign (exe lib : DynImage) :
    ∀ i s, (dynImages exe lib).foreign i s = true → i ∈ [0, 1] := by
  intro i s h
  simp only [dynImages] at h
  by_cases h0 : i = 0
  · simp [h0]
  by_cases h1 : i = 1
  · simp [h1]
  simp [h0, h1] at h

/-- **Two of Theorem 2D's source premises, checked, field by field**:
`ImagesOK` of the units across the images (`imagesOKB`), `ResolveOK` of
their resolution calling no inline copy (`Main.extChoice`,
`resolveOKB`), and `WF` of that resolution (`wfB`). Not here:
`DynNamesFresh`, `DynNoInlineOnly`, `PreHandoffFree`, `OnlyLoaderNames`. -/
def dynSrcChecks (T : Target) (exe lib : DynImage) : List (String × Bool) :=
  let L := srcOf T (dynUnits exe lib)
  let D := dynImages exe lib
  let LE := dynEnv exe lib
  (imagesOKClauses D LE L [0, 1]).zipIdx.map (fun (b, k) => (s!"ImagesOK.{k}", b)) ++
    (resolveOKFields LE (L.demoteLosers D) extChoice (foreignNames exe lib)).map (fun x => ("ResolveOK." ++ x.1, x.2)) ++
    (wfFields ((L.demoteLosers D).resolveWith LE extChoice)).map (fun x => ("WF." ++ x.1, x.2))

/-- The checks that fail. -/
def failing (cs : List (String × Bool)) : List String := cs.filterMap fun x => if x.2 then none else some x.1

def dynSrcOK (T : Target) (exe lib : DynImage) : Bool :=
  let L := srcOf T (dynUnits exe lib)
  let D := dynImages exe lib
  let LE := dynEnv exe lib
  imagesOKB D LE L [0, 1] && resolveOKB LE (L.demoteLosers D) extChoice (foreignNames exe lib) &&
    wfB ((L.demoteLosers D).resolveWith LE extChoice)

/-- **`dynSrcOK` gives two of Theorem 2D's source premises**:
`ImagesOK` of the units across the images, and `∃ L', ResolvesIn … L' ∧
L'.WF`, witnessed by the resolution calling no inline copy. -/
theorem dynSrcOK_sound {T : Target} {exe lib : DynImage} (h : dynSrcOK T exe lib = true) :
    (srcOf T (dynUnits exe lib)).ImagesOK (dynImages exe lib) (dynEnv exe lib) ∧
      ∃ L', (srcOf T (dynUnits exe lib)).ResolvesIn (dynImages exe lib) (dynEnv exe lib) L' ∧ L'.WF := by
  simp only [dynSrcOK, Bool.and_eq_true] at h
  obtain ⟨⟨hi, hr⟩, hw⟩ := h
  have hI := (imagesOKB_iff (dynImages_foreign exe lib)).mp hi
  exact ⟨hI, _, ⟨hI, extChoice, resolveOKB_sound (dynEnv_env exe lib) (dynEnv_overrides exe lib) hr, rfl⟩,
    wfB_sound hw⟩

/-- **A refusal of `imagesOKB` is a refusal of `ImagesOK`.** -/
theorem not_imagesOK {T : Target} {exe lib : DynImage}
    (h : imagesOKB (dynImages exe lib) (dynEnv exe lib) (srcOf T (dynUnits exe lib)) [0, 1] = false) :
    ¬ (srcOf T (dynUnits exe lib)).ImagesOK (dynImages exe lib) (dynEnv exe lib) := fun h' => by
  rw [(imagesOKB_iff (dynImages_foreign exe lib)).mpr h'] at h; cases h

end Dyn

end VerifiedCC.Compile.DynPremiseChecks
